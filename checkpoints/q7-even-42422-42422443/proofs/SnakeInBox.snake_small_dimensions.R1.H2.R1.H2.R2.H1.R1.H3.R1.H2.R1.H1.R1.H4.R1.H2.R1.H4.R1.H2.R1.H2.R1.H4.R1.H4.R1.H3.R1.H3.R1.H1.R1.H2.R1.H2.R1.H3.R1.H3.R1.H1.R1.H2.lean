import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1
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
private def s33570 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 117653515763717) (lf 155653) (lf 155653)) (node (lf 11611218085) (lf 8855355984270085161004) (lf 11611218085) (lf 11611218085)) (node (lf 100344827939109294114947140) (lf 936826794463068174) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 974965) (lf 122055857782806) (lf 974965) (lf 974965))) (node (node (lf 1646761) (lf 131948911968261) (lf 1646761) (lf 1646761)) (node (lf 1062946280693858444) (lf 126450682937390) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 48934106587159) (lf 7969849200743446724620) (lf 48934106587159) (lf 48934106587159)) (node (lf 14093884496544365527102) (lf 96768029491236) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 1812127763) (lf 918828887084204060) (lf 1812127763) (lf 1812127763)) (node (lf 93696104730988573316399126) (lf 102261024309302) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 6376054863) (lf 936826793187835918) (lf 6376054863) (lf 6376054863)) (node (lf 3309873) (lf 118759604551736) (lf 3309873) (lf 3309873))) (node (node (lf 33537051025421) (lf 139646433083420) (lf 33537051025421) (lf 33537051025421)) (node (lf 12752126112) (lf 1080976068271784012) (lf 12752126112) (lf 12752126112)) (node (lf 9150666052579047833768) (lf 7674728321559367811092) (lf 9150666052579047833768) (lf 9150666052579047833768)) (lf 3539303))) (node (node (node (lf 1335431) (lf 810742499852582956) (lf 1335431) (lf 1335431)) (node (lf 7046766631) (lf 8855473077860397006892) (lf 7046766631) (lf 7046766631)) (node (lf 130306960629901) (lf 8117206980551277395980) (lf 130306960629901) (lf 130306960629901)) (node (lf 8121147495) (lf 8117360110635189665818) (lf 8121147495) (lf 8121147495))) (node (node (lf 7453250302387237781643) (lf 112159246368844) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 62125695672337) (lf 1144046255204073518) (lf 62125695672337) (lf 62125695672337)) (node (lf 122609976533143) (lf 6124985643284297842702) (lf 122609976533143) (lf 122609976533143)) (node (lf 3547567) (lf 828753594928267302) (lf 3547567) (lf 3547567))) (node (node (lf 810731505810817156) (lf 126450682675228) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 1116994424494424216) (lf 117654187327542) (lf 1116994424494424216) (lf 1116994424494424216)) (node (lf 12986944728738600517664) (lf 8191345238716696985614) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 3506491) (lf 14764703804) (lf 3506491) (lf 3506491))) (node (node (lf 2214813719) (lf 1117024657037197340) (lf 2214813719) (lf 2214813719)) (node (lf 1646789) (lf 9150666036628746534988) (lf 1646789) (lf 1646789)) (node (lf 8389533805) (lf 8117261029244364079126) (lf 8389533805) (lf 8389533805)) (lf 3195253))) (node (node (node (lf 1351813) (lf 102263641554990) (lf 1351813) (lf 1351813)) (node (lf 15637881001) (lf 1080962874132037678) (lf 15637881001) (lf 15637881001)) (node (lf 53331750412365) (lf 7010438364923710062604) (lf 53331750412365) (lf 53331750412365)) (node (lf 2039929) (lf 118757591285786) (lf 2039929) (lf 2039929))) (node (node (lf 1171471) (lf 131950321729614) (lf 1171471) (lf 1171471)) (node (lf 12148170915) (lf 8855274923874838855732) (lf 12148170915) (lf 12148170915)) (node (lf 12691900407449987383320) (lf 82472901722126) (lf 12691900407449987383320) (lf 12691900407449987383320)) (node (lf 3277077) (lf 122056931524646) (lf 3277077) (lf 3277077))) (node (node (lf 2214797335) (lf 112155286749212) (lf 2214797335) (lf 2214797335)) (node (lf 33539064504365) (lf 1144052852273938486) (lf 33539064504365) (lf 33539064504365)) (node (lf 108203214782563847118798886) (lf 6493974571253223391252) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3391821) (lf 120959433146436) (lf 3391821) (lf 3391821))) (node (node (lf 4228046863) (lf 810742494550982700) (lf 4228046863) (lf 4228046863)) (node (lf 5973286983) (lf 1135033558256894030) (lf 5973286983) (lf 5973286983)) (node (lf 1957999) (lf 7674593214670058078230) (lf 1957999) (lf 1957999)) (lf 3539325))) (node (node (node (lf 598041) (lf 1035926879402246196) (lf 598041) (lf 598041)) (node (lf 33538124849165) (lf 102261024309294) (lf 33538124849165) (lf 33538124849165)) (node (lf 114912656949392) (lf 7674584201973245181964) (lf 114912656949392) (lf 114912656949392)) (node (lf 1040507) (lf 8191210140623480274976) (lf 1040507) (lf 1040507))) (node (node (lf 5436088337) (lf 1080990363332509798) (lf 5436088337) (lf 5436088337)) (node (lf 99517816152213) (lf 9150548929844295155764) (lf 99517816152213) (lf 99517816152213)) (node (lf 1810525) (lf 8117288046444081840142) (lf 1810525) (lf 1810525)) (node (lf 3424547) (lf 118759067680816) (lf 3424547) (lf 3424547))) (node (node (lf 12416458905) (lf 1135009369000722460) (lf 12416458905) (lf 12416458905)) (node (lf 4228341807) (lf 9298122885732774887482) (lf 4228341807) (lf 4228341807)) (node (lf 13282196222757367775272) (lf 8117360107336654782484) (lf 13282196222757367775272) (lf 13282196222757367775272)) (node (lf 3227993) (lf 122059750096976) (lf 3227993) (lf 3227993))) (node (node (lf 1335331) (lf 1116987273641377836) (lf 1335331) (lf 1335331)) (node (lf 15638077641) (lf 1135033558256894048) (lf 15638077641) (lf 15638077641)) (node (lf 62129722499121) (lf 7674701301061115166742) (lf 62129722499121) (lf 62129722499121)) (lf 8925855772)))) (node (node (node (node (lf 548871) (lf 9060483100) (lf 548871) (lf 548871)) (node (lf 1368103) (lf 1080958476085739564) (lf 1368103) (lf 1368103)) (node (lf 100344827939109294114897932) (lf 11811971120) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 974931) (lf 7010483408616565243930) (lf 974931) (lf 974931))) (node (node (lf 2885787659) (lf 136348368306230) (lf 2885787659) (lf 2885787659)) (node (lf 26941189316623) (lf 139646433083438) (lf 26941189316623) (lf 26941189316623)) (node (lf 52232641372183) (lf 107761535320076) (lf 52232641372183) (lf 52232641372183)) (node (lf 140204310257855) (lf 999889283538452516) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 12013707411) (lf 1035922479140667420) (lf 12013707411) (lf 12013707411)) (node (lf 66524279136297) (lf 1144016568389681206) (lf 66524279136297) (lf 66524279136297)) (node (lf 17047478486) (lf 7305766415188206534670) (lf 17047478486) (lf 17047478486)) (node (lf 3408183) (lf 990896377800671292) (lf 3408183) (lf 3408183))) (node (node (lf 33537319477269) (lf 1117010363385823260) (lf 33537319477269) (lf 33537319477269)) (node (lf 4765294659) (lf 963882476886474828) (lf 4765294659) (lf 4765294659)) (node (lf 909387) (lf 8191291198819703324692) (lf 909387) (lf 909387)) (lf 3391851))) (node (node (node (lf 1597579) (lf 94566926106668) (lf 1597579) (lf 1597579)) (node (lf 3825606697) (lf 9298239971626505338924) (lf 3825606697) (lf 3825606697)) (node (lf 8707854109071898132620) (lf 5903624713299868942348) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 8523800663) (lf 855768595756974106) (lf 8523800663) (lf 8523800663))) (node (node (lf 81000833945388945089052676) (lf 1035940073541779532) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 11879686313) (lf 837768490630168628) (lf 11879686313) (lf 11879686313)) (node (lf 999917878962077846) (lf 8191020979543525720078) (lf 999917878962077846) (lf 999917878962077846)) (node (lf 3227913) (lf 855775192826740774) (lf 3227913) (lf 3227913))) (node (node (lf 5838675991) (lf 139646432821276) (lf 5838675991) (lf 5838675991)) (node (lf 94905178124558541550665754) (lf 126450683084854) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 811043) (lf 5903633724897170210836) (lf 811043) (lf 811043)) (node (lf 3350935) (lf 8191246185913173721150) (lf 3350935) (lf 3350935))) (node (node (lf 2214780943) (lf 1144050653250650140) (lf 2214780943) (lf 2214780943)) (node (lf 98530627489893313900199942) (lf 9372081008709192351820) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 8389500973) (lf 7010483406417541988374) (lf 8389500973) (lf 8389500973)) (lf 3424633))) (node (node (node (lf 319495) (lf 8926265390) (lf 319495) (lf 319495)) (node (lf 3959791659) (lf 102258474139694) (lf 3959791659) (lf 3959791659)) (node (lf 53331750412305) (lf 82472767504396) (lf 53331750412305) (lf 53331750412305)) (node (lf 13872496543863466033208) (lf 90170691190816) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 79174434898054) (lf 138547525812302) (lf 79174434898054) (lf 79174434898054)) (node (lf 837768498751226002) (lf 918833285265195060) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 136903762043081) (lf 693632411967373326) (lf 136903762043081) (lf 136903762043081)) (node (lf 3211543) (lf 101166881374256) (lf 3211543) (lf 3211543))) (node (node (lf 3825410069) (lf 126450682740764) (lf 3825410069) (lf 3825410069)) (node (lf 68723570860077) (lf 8486421110491804434490) (lf 68723570860077) (lf 68723570860077)) (node (lf 128108608413863) (lf 8117288049742616723476) (lf 128108608413863) (lf 128108608413863)) (node (lf 3440975) (lf 8191327255104513048646) (lf 3440975) (lf 3440975))) (node (node (lf 10551960982613844508694) (lf 7896017206044386557996) (lf 10551960982613844508694) (lf 10551960982613844508694)) (node (lf 7047028805) (lf 1135043453861691470) (lf 7047028805) (lf 7047028805)) (node (lf 7584210991) (lf 7010555464011580047382) (lf 7584210991) (lf 7584210991)) (lf 3441023))) (node (node (node (lf 1253511) (lf 1116991671687872519) (lf 1253511) (lf 1253511)) (node (lf 97318390292645) (lf 1135009369000722478) (lf 97318390292645) (lf 97318390292645)) (node (lf 1080978823225868432) (lf 7010510422517748121612) (lf 1080978823225868432) (lf 1080978823225868432)) (node (lf 14020088513050675347516) (lf 108862389141536) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 11879456911) (lf 1135039056553410672) (lf 11879456911) (lf 11879456911)) (node (lf 828761849185206420) (lf 1116991671688233012) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 68725718491165) (lf 7674584203072756809742) (lf 68725718491165) (lf 68725718491165)) (node (lf 3309861) (lf 855785088431390776) (lf 3309861) (lf 3309861))) (node (node (lf 1269787) (lf 112156629106716) (lf 1269787) (lf 1269787)) (node (lf 69823216672815) (lf 1135009369001033786) (lf 69823216672815) (lf 69823216672815)) (node (lf 16712016103) (lf 8191183112428646236180) (lf 16712016103) (lf 16712016103)) (node (lf 3318163) (lf 127557845188696) (lf 3318163) (lf 3318163))) (node (node (lf 11476967587) (lf 837764093925867564) (lf 11476967587) (lf 11476967587)) (node (lf 13758980291) (lf 1135043453861691488) (lf 13758980291) (lf 13758980291)) (node (lf 13577312605488510795824) (lf 104463671476246) (lf 13577312605488510795824) (lf 13577312605488510795824)) (lf 3624108037)))) (node (node (node (node (lf 548883) (lf 136347495137287) (lf 548883) (lf 548883)) (node (lf 1035920284480454790) (lf 8486466138791496826924) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 121509793849485) (lf 14898978910) (lf 121509793849485) (lf 121509793849485)) (node (lf 2023603) (lf 87971265249306) (lf 2023603) (lf 2023603))) (node (node (lf 10403029131) (lf 918836587625283642) (lf 10403029131) (lf 10403029131)) (node (lf 91277957943850287122169870) (lf 131948912312366) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 103367511432038389123694614) (lf 118756651761676) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 140204243140798) (lf 7674728330355460833316) (lf 140204243140798) (lf 140204243140798))) (node (node (lf 801725406134829203) (lf 1144008871808172060) (lf 801725406134829203) (lf 801725406134829203)) (node (lf 11511308765289750265880) (lf 1080976068271767606) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 53332690018385) (lf 8191210130727875624974) (lf 53332690018385) (lf 53332690018385)) (node (lf 3211577) (lf 999906875724562492) (lf 3211577) (lf 3211577))) (node (node (lf 51131384602653) (lf 131948912312348) (lf 51131384602653) (lf 51131384602653)) (node (lf 111063963566275) (lf 9298122895628379537484) (lf 111063963566275) (lf 111063963566275)) (node (lf 1958125) (lf 120956211920916) (lf 1958125) (lf 1958125)) (lf 3408241))) (node (node (node (lf 7158066364012550996100) (lf 1116987274514333740) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 11879653543) (lf 9372080991117006307372) (lf 11879653543) (lf 11879653543)) (node (lf 44535523106831) (lf 7010429357724455305228) (lf 44535523106831) (lf 44535523106831)) (node (lf 7986667575) (lf 7305766421785276301338) (lf 7986667575) (lf 7986667575))) (node (node (lf 112709673787531) (lf 1117004866834595916) (lf 112709673787531) (lf 112709673787531)) (node (lf 16174686377) (lf 1080962874132054068) (lf 16174686377) (lf 16174686377)) (node (lf 1777753) (lf 6124994650483552600078) (lf 1777753) (lf 1777753)) (node (lf 3195149) (lf 11140562982) (lf 3195149) (lf 3195149))) (node (node (lf 84023517546404981246148614) (lf 98961281417244) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 105015911276715) (lf 139646433230902) (lf 105015911276715) (lf 105015911276715)) (node (lf 15839592644) (lf 8191029990041315360788) (lf 15839592644) (lf 15839592644)) (node (lf 3293509) (lf 8191291221909447508030) (lf 3293509) (lf 3293509))) (node (node (lf 6375612431) (lf 837764092583591980) (lf 6375612431) (lf 6375612431)) (node (lf 963880284776317062) (lf 1144031961552699470) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 16175177933) (lf 8117288050842128351254) (lf 16175177933) (lf 16175177933)) (lf 3187075))) (node (node (node (lf 1368199) (lf 138547391594542) (lf 1368199) (lf 1368199)) (node (lf 11611234443) (lf 6442893358) (lf 11611234443) (lf 11611234443)) (node (lf 62128917192781) (lf 8191048000041778364428) (lf 62128917192781) (lf 62128917192781)) (node (lf 136905775325369) (lf 101165807632416) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 1140973581) (lf 1080981567239487574) (lf 1140973581) (lf 1140973581)) (node (lf 33538930286613) (lf 9150503893848021368884) (lf 33538930286613) (lf 33538930286613)) (node (lf 1117012018962432152) (lf 8117261024846317568014) (lf 1117012018962432152) (lf 1117012018962432152)) (node (lf 3490077) (lf 999895880608219184) (lf 3490077) (lf 3490077))) (node (node (lf 5973155865) (lf 139646432886812) (lf 5973155865) (lf 5973155865)) (node (lf 68723570810909) (lf 9371864826031473524794) (lf 68723570810909) (lf 68723570810909)) (node (lf 1071984270166769830) (lf 6493992585651732906004) (lf 1071984270166769830) (lf 1071984270166769830)) (node (lf 3244369) (lf 122059079008326) (lf 3244369) (lf 3244369))) (node (node (lf 1318945) (lf 9297969755648862617644) (lf 1318945) (lf 1318945)) (node (lf 13490512069) (lf 1144031961552781398) (lf 13490512069) (lf 13490512069)) (node (lf 8523735119) (lf 828744798835245078) (lf 8523735119) (lf 8523735119)) (lf 9060139013))) (node (node (node (lf 1253509) (lf 102263507337270) (lf 1253509) (lf 1253509)) (node (lf 130304007577765) (lf 112156629106734) (lf 130304007577765) (lf 130304007577765)) (node (lf 14832672917) (lf 96766418878476) (lf 14832672917) (lf 14832672917)) (node (lf 2072812) (lf 118757993938976) (lf 2072812) (lf 2072812))) (node (node (lf 14026940557) (lf 1135043454599921784) (lf 14026940557) (lf 14026940557)) (node (lf 34638441930791) (lf 9150666023434607001652) (lf 34638441930791) (lf 34638441930791)) (node (lf 1826911) (lf 91268994875406) (lf 1826911) (lf 1826911)) (node (lf 3457325) (lf 7674701319752812838968) (lf 3457325) (lf 3457325))) (node (node (lf 102264984453258) (lf 1135019264605519900) (lf 102264984453258) (lf 102264984453258)) (node (lf 17047216314) (lf 9150666026733141884986) (lf 17047216314) (lf 17047216314)) (node (lf 136904835915945) (lf 990873288056471572) (lf 136904835915945) (lf 136904835915945)) (lf 3473761)) (node (node (lf 801734203301724323) (lf 8855274919476792344620) (lf 801734203301724323) (lf 801734203301724323)) (node (lf 1663115) (lf 9298240003512342544486) (lf 1663115) (lf 1663115)) (node (lf 132507057660081) (lf 7969930271034297679894) (lf 132507057660081) (lf 132507057660081)) (lf 102258473926661)))) (node (node (node (node (lf 1335429) (lf 138547525812252) (lf 1335429) (lf 1335429)) (node (lf 1384489) (lf 1035922479141093420) (lf 1384489) (lf 1384489)) (node (lf 121510062301325) (lf 6124958620587021942796) (lf 121510062301325) (lf 121510062301325)) (node (lf 8389566517) (lf 7010510430214329516058) (lf 8389566517) (lf 8389566517))) (node (node (lf 11476787339) (lf 1080966174076698682) (lf 11476787339) (lf 11476787339)) (node (lf 26941189365777) (lf 1080990361923141678) (lf 26941189365777) (lf 26941189365777)) (node (lf 135804250415303) (lf 127552744914956) (lf 135804250415303) (lf 135804250415303)) (node (lf 3416479) (lf 6789194543922755797030) (lf 3416479) (lf 3416479))) (node (node (lf 10182836929063844724740) (lf 112155286683676) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 16711622837) (lf 131948912164918) (lf 16711622837) (lf 16711622837)) (node (lf 53332555800609) (lf 8117504219226196017166) (lf 53332555800609) (lf 53332555800609)) (node (lf 3359035) (lf 999913472794427452) (lf 3359035) (lf 3359035))) (node (node (lf 51131384569869) (lf 1080990361923141660) (lf 51131384569869) (lf 51131384569869)) (node (lf 13490495683) (lf 1135019264605683788) (lf 13490495683) (lf 13490495683)) (node (lf 1958059) (lf 693636810013884438) (lf 1958059) (lf 1958059)) (lf 3506545))) (node (node (node (lf 303109) (lf 98964972404782) (lf 303109) (lf 303109)) (node (lf 12416524453) (lf 98961281417262) (lf 12416524453) (lf 12416524453)) (node (lf 100949364644900102929465358) (lf 81373255860236) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 17114783975) (lf 8191210137324945391642) (lf 17114783975) (lf 17114783975))) (node (node (lf 918813498284261508) (lf 1144026464598868044) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 3691421747) (lf 7527109350565335220276) (lf 3691421747) (lf 3691421747)) (node (lf 66526963769417) (lf 7674521152677973508110) (lf 66526963769417) (lf 66526963769417)) (node (lf 3326221) (lf 108862791794726) (lf 3326221) (lf 3326221))) (node (node (lf 117657945956486) (lf 1116991671687872540) (lf 117657945956486) (lf 117657945956486)) (node (lf 104466155454618) (lf 1135039055815114806) (lf 104466155454618) (lf 104466155454618)) (node (lf 15839297700) (lf 693635710502256660) (lf 15839297700) (lf 15839297700)) (node (lf 3227975) (lf 120959030493246) (lf 3227975) (lf 3227975))) (node (node (lf 6375563287) (lf 1080958476085477420) (lf 6375563287) (lf 6375563287)) (node (lf 1035945575395639430) (lf 138546787385422) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1941677) (lf 90170020102166) (lf 1941677) (lf 1941677)) (lf 3416479))) (node (node (node (lf 598023) (lf 918833289090400308) (lf 598023) (lf 598023)) (node (lf 1417261) (lf 139646432886830) (lf 1417261) (lf 1417261)) (node (lf 101553901350691461164236816) (lf 8117288045344570212364) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 136905708208312) (lf 10737909792) (lf 136905708208312) (lf 136905708208312))) (node (node (lf 2214731789) (lf 136348502524000) (lf 2214731789) (lf 2214731789)) (node (lf 93091568025198314593337364) (lf 1116991671688085556) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 14899970250) (lf 720654009731645454) (lf 14899970250) (lf 14899970250)) (node (lf 3522847) (lf 7674728336952530599984) (lf 3522847) (lf 3522847))) (node (node (lf 14563877015) (lf 102261024309276) (lf 14563877015) (lf 14563877015)) (node (lf 1564735) (lf 1116994970222968890) (lf 1564735) (lf 1564735)) (node (lf 66528037642343) (lf 91269397528596) (lf 66528037642343) (lf 66528037642343)) (node (lf 3473751) (lf 118761215164496) (lf 3473751) (lf 3473751))) (node (node (lf 53328528777241) (lf 94563234922540) (lf 53328528777241) (lf 53328528777241)) (node (lf 14027399365) (lf 9372026971011221946454) (lf 14027399365) (lf 14027399365)) (node (lf 17114734831) (lf 855766396733718550) (lf 17114734831) (lf 17114734831)) (lf 94566925828124))) (node (node (node (lf 1384593) (lf 9060335670) (lf 1384593) (lf 1384593)) (node (lf 1062946280693907620) (lf 1135019264605519918) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 14497120404) (lf 990868890009960460) (lf 14497120404) (lf 14497120404)) (node (lf 2089087) (lf 127554087092256) (lf 2089087) (lf 2089087))) (node (node (lf 7674638256168252850316) (lf 94561087356956) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 93696104730989123407855654) (lf 9372062981116543303732) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 69825498701903) (lf 7674674275065304383502) (lf 69825498701903) (lf 69825498701903)) (node (lf 3440943) (lf 8117459206319666413624) (lf 3440943) (lf 3440943))) (node (node (lf 51129505521691) (lf 126450682937372) (lf 51129505521691) (lf 51129505521691)) (node (lf 12416589985) (lf 9372062984415078187066) (lf 12416589985) (lf 12416589985)) (node (lf 16712016073) (lf 7969849205141493235732) (lf 16712016073) (lf 16712016073)) (lf 3408231)) (node (node (lf 99517413499043) (lf 918828887218683948) (lf 99517413499043) (lf 99517413499043)) (node (lf 51132727140421) (lf 9372063014101892137072) (lf 51132727140421) (lf 51132727140421)) (node (lf 8892402629997261095088) (lf 8191327228716233981974) (lf 8892402629997261095088) (lf 8892402629997261095088)) (lf 112159246352412))))) (node (node (node (node (node (lf 548869) (lf 117653515763719) (lf 548869) (lf 548869)) (node (lf 12148088997) (lf 9150503889449974857772) (lf 12148088997) (lf 12148088997)) (node (lf 100344237589254090412032012) (lf 1044913185855660046) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 958563) (lf 127553416003606) (lf 958563) (lf 958563))) (node (node (lf 7379454317793767374980) (lf 131950321729590) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 26941189349415) (lf 131948912164910) (lf 26941189349415) (lf 26941189349415)) (node (lf 52232775720983) (lf 8117423153333391573004) (lf 52232775720983) (lf 52232775720983)) (node (lf 115457101795695841518534718) (lf 7674674287159932289060) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 5570224147) (lf 94563234840604) (lf 5570224147) (lf 5570224147)) (node (lf 1515577) (lf 1080966172666970166) (lf 1515577) (lf 1515577)) (node (lf 8523604055) (lf 990869989521588238) (lf 8523604055) (lf 8523604055)) (node (lf 3391797) (lf 120958627840056) (lf 3391797) (lf 3391797))) (node (node (lf 51129237069837) (lf 117654187327516) (lf 51129237069837) (lf 51129237069837)) (node (lf 104465954111648) (lf 1117004865827618892) (lf 104465954111648) (lf 104465954111648)) (node (lf 909421) (lf 107762072190996) (lf 909421) (lf 909421)) (lf 3260777))) (node (node (node (lf 1597575) (lf 94566925910060) (lf 1597575) (lf 1597575)) (node (lf 3288670245) (lf 9150620983040286703660) (lf 3288670245) (lf 3288670245)) (node (lf 8707854109071898132676) (lf 8190993956846249820172) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 8121147479) (lf 96767358402586) (lf 8121147479) (lf 8121147479))) (node (node (lf 1155085) (lf 963882479369502796) (lf 1155085) (lf 1155085)) (node (lf 11215841098488869093392) (lf 1135043453861691438) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 135804653068439) (lf 666610814203101198) (lf 135804653068439) (lf 135804653068439)) (node (lf 3383707) (lf 7674674288259443916838) (lf 3383707) (lf 3383707))) (node (node (lf 1237015) (lf 131948911902748) (lf 1237015) (lf 1237015)) (node (lf 1531963) (lf 1035945568885194806) (lf 1531963) (lf 1531963)) (node (lf 12986944728738600452128) (lf 120955809267726) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 3522875) (lf 14898937916) (lf 3522875) (lf 3522875))) (node (node (lf 2214813711) (lf 1135039055815114780) (lf 2214813711) (lf 2214813711)) (node (lf 1679557) (lf 9298239989218691383372) (lf 1679557) (lf 1679557)) (node (lf 7584194637) (lf 8191048005539336503318) (lf 7584194637) (lf 7584194637)) (lf 3252619))) (node (node (node (lf 1613957) (lf 112159112134702) (lf 1613957) (lf 1613957)) (node (lf 8560118009301034123428) (lf 1116991671687872558) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 62127843434573) (lf 7674521151578461880332) (lf 62127843434573) (lf 62127843434573)) (node (lf 66527500640313) (lf 120956614574106) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 3154255887) (lf 136347495546887) (lf 3154255887) (lf 3154255887)) (node (lf 12148170899) (lf 9150422829054728552500) (lf 12148170899) (lf 12148170899)) (node (lf 14564384969) (lf 5903651735997144842254) (lf 14564384969) (lf 14564384969)) (node (lf 3293461) (lf 127554489745446) (lf 3293461) (lf 3293461))) (node (node (lf 3825410071) (lf 5234933788) (lf 3825410071) (lf 3825410071)) (node (lf 33539064504349) (lf 918836583800078394) (lf 33539064504349) (lf 33539064504349)) (node (lf 108203214782563297027211302) (lf 720657308266528788) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3457357) (lf 122058944790596) (lf 3457357) (lf 3457357))) (node (node (lf 6375530511) (lf 6862999537914772619308) (lf 6375530511) (lf 6375530511)) (node (lf 7047028807) (lf 1117024657037197390) (lf 7047028807) (lf 7047028807)) (node (lf 7584211047) (lf 8191102048734865047574) (lf 7584211047) (lf 7584211047)) (lf 3359103))) (node (node (node (lf 598057) (lf 1080962875541815348) (lf 598057) (lf 598057)) (node (lf 90673421238059478307651620) (lf 1035930175722176558) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 1080978823225868432) (lf 90169349013516) (lf 1080978823225868432) (lf 1080978823225868432)) (node (lf 1007675) (lf 104464342564896) (lf 1007675) (lf 1007675))) (node (node (lf 5436219409) (lf 1135033558861054054) (lf 5436219409) (lf 5436219409)) (node (lf 101716973625493) (lf 9298122882434240004148) (lf 101716973625493) (lf 101716973625493)) (node (lf 68725987057741) (lf 8191075022739054264334) (lf 68725987057741) (lf 68725987057741)) (node (lf 3195173) (lf 120958090969136) (lf 3195173) (lf 3195173))) (node (node (lf 14563942553) (lf 1144016568389681180) (lf 14563942553) (lf 14563942553)) (node (lf 69823216705583) (lf 1035930175722487866) (lf 69823216705583) (lf 69823216705583)) (node (lf 108807751488355205487591464) (lf 8191147083631627206676) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (node (lf 3277145) (lf 127557308317776) (lf 3277145) (lf 3277145))) (node (node (lf 2617548835) (lf 1135001672419295276) (lf 2617548835) (lf 2617548835)) (node (lf 15638143177) (lf 1117024657037197408) (lf 15638143177) (lf 15638143177)) (node (lf 62129454063665) (lf 7969849206241004863510) (lf 62129454063665) (lf 62129454063665)) (lf 3087237127)))) (node (node (node (node (lf 155659) (lf 126452897726492) (lf 155659) (lf 155659)) (node (lf 56628540203047) (lf 1116987273641574444) (lf 56628540203047) (lf 56628540203047)) (node (lf 114912724082885) (lf 11812167728) (lf 114912724082885) (lf 114912724082885)) (node (lf 974899) (lf 7674566195271317061658) (lf 974899) (lf 974899))) (node (node (lf 5033271307) (lf 138547391594550) (lf 5033271307) (lf 5033271307)) (node (lf 34637904994319) (lf 1080981565829988398) (lf 34637904994319) (lf 34637904994319)) (node (lf 103367511432038939215151174) (lf 108861046964236) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 140203773386943) (lf 11006345252) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 10403111059) (lf 1080958476085461020) (lf 10403111059) (lf 10403111059)) (node (lf 66524279119913) (lf 112155421147190) (lf 66524279119913) (lf 66524279119913)) (node (lf 53332690051161) (lf 7674701296663068655630) (lf 53332690051161) (lf 53332690051161)) (node (lf 3424567) (lf 999903577189630012) (lf 3424567) (lf 3424567))) (node (node (lf 51129505521685) (lf 1135024762163740700) (lf 51129505521685) (lf 51129505521685)) (node (lf 5033746499) (lf 8486466156383682871372) (lf 5033746499) (lf 5033746499)) (node (lf 909355) (lf 114359142055956) (lf 909355) (lf 909355)) (lf 3457387))) (node (node (node (lf 1335443) (lf 94566926254124) (lf 1335443) (lf 1335443)) (node (lf 7046832169) (lf 9372026947921477763116) (lf 7046832169) (lf 7046832169)) (node (lf 8707854107422429315212) (lf 6051198665889813790732) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 8523800631) (lf 990876586591354906) (lf 8523800631) (lf 8523800631))) (node (node (lf 81000834017453136196747268) (lf 1080976069681348684) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 132503030833321) (lf 98961281433652) (lf 132503030833321) (lf 132503030833321)) (node (lf 1108007568621101206) (lf 81373390077966) (lf 1108007568621101206) (lf 1108007568621101206)) (node (lf 3260681) (lf 936839987327369254) (lf 3260681) (lf 3260681))) (node (node (lf 3691175955) (lf 98959670804508) (lf 3691175955) (lf 3691175955)) (node (lf 94905178124558541550600218) (lf 131948912312374) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 15906709701) (lf 675621311992741908) (lf 15906709701) (lf 15906709701)) (node (lf 3547567) (lf 108864402407486) (lf 3547567) (lf 3547567))) (node (node (lf 4228128791) (lf 1144052852273938460) (lf 4228128791) (lf 4228128791)) (node (lf 98531217821732469624815622) (lf 117654187327566) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7315497005) (lf 7231844335302459260950) (lf 7315497005) (lf 7315497005)) (lf 3449251))) (node (node (node (lf 581639) (lf 131948911902725) (lf 581639) (lf 581639)) (node (lf 3959808043) (lf 112155286749230) (lf 3959808043) (lf 3959808043)) (node (lf 62127843434513) (lf 693631312455745548) (lf 62127843434513) (lf 62127843434513)) (node (lf 113643491687329514818043960) (lf 91270202834976) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 9664848006) (lf 139646903238734) (lf 9664848006) (lf 9664848006)) (node (lf 1482805) (lf 7896125296833490157620) (lf 1482805) (lf 1482805)) (node (lf 136903762043033) (lf 7010456380421731205134) (lf 136903762043033) (lf 136903762043033)) (node (lf 3227927) (lf 855780690384879664) (lf 3227927) (lf 3227927))) (node (node (lf 5972893717) (lf 131948911968284) (lf 5972893717) (lf 5972893717)) (node (lf 68723570860061) (lf 8855355991966666555450) (lf 68723570860061) (lf 68723570860061)) (node (lf 135805189808295) (lf 8191075026037589147668) (lf 135805189808295) (lf 135805189808295)) (node (lf 3457359) (lf 118760544075846) (lf 3457359) (lf 3457359))) (node (node (lf 10551960982613844508686) (lf 810742497369554988) (lf 10551960982613844508686) (lf 10551960982613844508686)) (node (lf 5973352521) (lf 1080981565830070358) (lf 5973352521) (lf 5973352521)) (node (lf 8523735143) (lf 7674638250666331865110) (lf 8523735143) (lf 8523735143)) (lf 3473791))) (node (node (node (lf 1384583) (lf 1116991672695062580) (lf 1384583) (lf 1384583)) (node (lf 97318390292621) (lf 1144016568389681198) (lf 97318390292621) (lf 97318390292621)) (node (lf 14832836805) (lf 7010555458514021908492) (lf 14832836805) (lf 14832836805)) (node (lf 14020088513050675216444) (lf 8117504229121800667168) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 14026940559) (lf 1144046255673950320) (lf 14026940559) (lf 14026940559)) (node (lf 99517749035156) (lf 1135006070466150452) (lf 99517749035156) (lf 99517749035156)) (node (lf 1810637) (lf 90169483231246) (lf 1810637) (lf 1810637)) (node (lf 3309863) (lf 936849882932019256) (lf 3309863) (lf 3309863))) (node (node (lf 3959660571) (lf 1035940071326973980) (lf 3959660571) (lf 3959660571)) (node (lf 8523341879) (lf 1144016568389992506) (lf 8523341879) (lf 8523341879)) (node (lf 136905372803303) (lf 101165002326036) (lf 136905372803303) (lf 136905372803303)) (node (lf 3375457) (lf 122060555403356) (lf 3375457) (lf 3375457))) (node (node (lf 12013838499) (lf 7896044227642150830124) (lf 12013838499) (lf 12013838499)) (node (lf 1679563) (lf 1144050653250650208) (lf 1679563) (lf 1679563)) (node (lf 132507192074417) (lf 107762206408726) (lf 132507192074417) (lf 132507192074417)) (lf 8925921308)))) (node (node (node (node (lf 77978150488493595035746308) (lf 138546786828293) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1035920284480454790) (lf 8855401020266358947884) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 121510062301381) (lf 5460875833932270125068) (lf 121510062301381) (lf 121510062301381)) (node (lf 2015410) (lf 7010501423015074758682) (lf 2015410) (lf 2015410))) (node (node (lf 11476770955) (lf 102263641718842) (lf 11476770955) (lf 11476770955)) (node (lf 91277957943850287122137102) (lf 136347495694382) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 122610110881991) (lf 8191345237617185357836) (lf 122610110881991) (lf 122610110881991)) (node (lf 140203706269886) (lf 108862657576996) (lf 140203706269886) (lf 140203706269886))) (node (node (lf 1220629) (lf 98959536537628) (lf 1220629) (lf 1220629)) (node (lf 11511308765289616048152) (lf 1135019264605519926) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 53332690018337) (lf 104463134605326) (lf 53332690018337) (lf 53332690018337)) (node (lf 3227961) (lf 13153894460) (lf 3227961) (lf 3227961))) (node (node (lf 33537050976269) (lf 136347495694364) (lf 33537050976269) (lf 33537050976269)) (node (lf 1613893) (lf 9371909871923351961676) (lf 1613893) (lf 1613893)) (node (lf 1941707) (lf 122055723565076) (lf 1941707) (lf 1941707)) (lf 3441009))) (node (node (node (lf 1089541) (lf 1135001673023848492) (lf 1089541) (lf 1089541)) (node (lf 12416524455) (lf 98959670804526) (lf 12416524455) (lf 12416524455)) (node (lf 52232238784527) (lf 7674512144379207122956) (lf 52232238784527) (lf 52232238784527)) (node (lf 17114800375) (lf 7674701303260138422298) (lf 17114800375) (lf 17114800375))) (node (node (lf 112711552835723) (lf 1135019265209892940) (lf 112711552835723) (lf 112711552835723)) (node (lf 16174686353) (lf 1116991671687888948) (lf 16174686353) (lf 16174686353)) (node (lf 53332287348809) (lf 675618013457858574) (lf 53332287348809) (lf 53332287348809)) (node (lf 3244301) (lf 7674701309857208188966) (lf 3244301) (lf 3244301))) (node (node (lf 83573018345606) (lf 963869282075574300) (lf 83573018345606) (lf 83573018345606)) (node (lf 105015911276699) (lf 1080990361923141686) (lf 105015911276699) (lf 105015911276699)) (node (lf 15839592612) (lf 82473304375316) (lf 15839592612) (lf 15839592612)) (node (lf 3342661) (lf 114361960628286) (lf 3342661) (lf 3342661))) (node (node (lf 6375858209) (lf 918828887084220460) (lf 6375858209) (lf 6375858209)) (node (lf 1035937878814244998) (lf 126450683084878) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 16175177901) (lf 8191075027137100775446) (lf 16175177901) (lf 16175177901)) (lf 3219847))) (node (node (node (lf 1630343) (lf 138547525812270) (lf 1630343) (lf 1630343)) (node (lf 12550758563) (lf 131948911968302) (lf 12550758563) (lf 12550758563)) (node (lf 62127843418129) (lf 84671790792716) (lf 62127843418129) (lf 62127843418129)) (node (lf 136904835801273) (lf 855771894291857440) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 2214731791) (lf 1135024762902249558) (lf 2214731791) (lf 2214731791)) (node (lf 31339638464533) (lf 9298077846437966217268) (lf 31339638464533) (lf 31339638464533)) (node (lf 14967087307) (lf 8191048001141289992206) (lf 14967087307) (lf 14967087307)) (node (lf 3522845) (lf 11811651632) (lf 3522845) (lf 3522845))) (node (node (lf 10268893333) (lf 918836583665713180) (lf 10268893333) (lf 10268893333)) (node (lf 68723570745373) (lf 102261024473146) (lf 68723570745373) (lf 68723570745373)) (node (lf 1108013067185733798) (lf 7674584206371291693076) (lf 1108013067185733798) (lf 1108013067185733798)) (node (lf 3260753) (lf 127556637229126) (lf 3260753) (lf 3260753))) (node (node (lf 6509830173) (lf 9371756731943835041836) (lf 6509830173) (lf 6509830173)) (node (lf 14027399367) (lf 8855473100950141190230) (lf 14027399367) (lf 14027399367)) (node (lf 8523735087) (lf 7674674279463350894614) (lf 8523735087) (lf 8523735087)) (lf 131950321729543))) (node (node (node (lf 1384581) (lf 102263641554998) (lf 1384581) (lf 1384581)) (node (lf 130304007577741) (lf 1035940071326973998) (lf 130304007577741) (lf 130304007577741)) (node (lf 14765719748) (lf 828739301277106188) (lf 14765719748) (lf 14765719748)) (node (lf 2072796) (lf 8191345248612301635616) (lf 2072796) (lf 2072796))) (node (node (lf 11879587985) (lf 1144050653250650119) (lf 11879587985) (lf 11879587985)) (node (lf 34638441930775) (lf 9298239976024551850036) (lf 34638441930775) (lf 34638441930775)) (node (lf 53332690001999) (lf 7674638246268285353998) (lf 53332690001999) (lf 53332690001999)) (node (lf 3522861) (lf 8191210153817619808312) (lf 3522861) (lf 3522861))) (node (node (lf 18143888236565) (lf 1144026463994478620) (lf 18143888236565) (lf 18143888236565)) (node (lf 12819308721) (lf 9298239979323086733370) (lf 12819308721) (lf 12819308721)) (node (lf 16712081641) (lf 999880487445430292) (lf 16712081641) (lf 16712081641)) (lf 3490145)) (node (node (lf 1351717) (lf 9150422824656682041388) (lf 1351717) (lf 1351717)) (node (lf 1679437) (lf 9372026979807314968678) (lf 1679437) (lf 1679437)) (node (lf 132506789224625) (lf 8117504223624242528278) (lf 132506789224625) (lf 132506789224625)) (lf 102263507337244)))) (node (node (node (node (lf 1597573) (lf 139647037456412) (lf 1597573) (lf 1597573)) (node (lf 2751782949) (lf 1080958476085887020) (lf 2751782949) (lf 2751782949)) (node (lf 130306155323533) (lf 6493893502061884063756) (lf 130306155323533) (lf 130306155323533)) (node (lf 1675407239156768820) (lf 91269800181786) (lf 1675407239156768820) (lf 1675407239156768820))) (node (node (lf 13624270987) (lf 1116994971095728186) (lf 13624270987) (lf 13624270987)) (node (lf 62125695688749) (lf 1135033558256893998) (lf 62125695688749) (lf 62125695688749)) (node (lf 119311441649815) (lf 5534689832924518449166) (lf 119311441649815) (lf 119311441649815)) (node (lf 3449251) (lf 792724797909237798) (lf 3449251) (lf 3449251))) (node (node (lf 10182836931263069331460) (lf 5234868252) (lf 10182836931263069331460) (lf 10182836931263069331460)) (node (lf 136901614280857) (lf 136347495546934) (lf 136901614280857) (lf 136901614280857)) (node (lf 53332555735073) (lf 114358739402766) (lf 53332555735073) (lf 53332555735073)) (node (lf 3391803) (lf 13959299132) (lf 3391803) (lf 3391803))) (node (node (lf 85837127537679366701088780) (lf 1117019159478976540) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 13758931139) (lf 1144026463994642508) (lf 13758931139) (lf 13758931139)) (node (lf 1663147) (lf 7010456384819777716246) (lf 1663147) (lf 1663147)) (lf 3359091))) (node (node (node (lf 565253) (lf 8925921326) (lf 565253) (lf 565253)) (node (lf 15637749925) (lf 963869282075574318) (lf 15637749925) (lf 15637749925)) (node (lf 100949364644900102929432590) (lf 5903633720499123699724) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 17114783959) (lf 104463939911706) (lf 17114783959) (lf 17114783959))) (node (node (lf 7527046280383705464964) (lf 117656804573262) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 3959857203) (lf 837768491972378676) (lf 3959857203) (lf 3959857203)) (node (lf 12691792317210438467608) (lf 7969669057857863204878) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 3178773) (lf 8191291208715307974694) (lf 3178773) (lf 3178773))) (node (node (lf 117657878806662) (lf 1135006070465789980) (lf 117657878806662) (lf 117657878806662)) (node (lf 104466155389082) (lf 1144046255204073526) (lf 104466155389082) (lf 104466155389082)) (node (lf 1892455) (lf 7010456383720266088468) (lf 1892455) (lf 1892455)) (node (lf 3260743) (lf 122058542137406) (lf 3260743) (lf 3260743))) (node (node (lf 4228079631) (lf 1116987273641312300) (lf 4228079631) (lf 4228079631)) (node (lf 1646665) (lf 139646433230926) (lf 1646665) (lf 1646665)) (node (lf 16980484301) (lf 6789149499130388987926) (lf 16980484301) (lf 16980484301)) (lf 3441021))) (node (node (node (lf 335889) (lf 98964972617780) (lf 335889) (lf 335889)) (node (lf 33538393350181) (lf 918836583665713198) (lf 33538393350181) (lf 33538393350181)) (node (lf 132505178579145) (lf 8191075021639542636556) (lf 132505178579145) (lf 132505178579145)) (node (lf 1121531562716496056) (lf 7674701306558673305632) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 3288473613) (lf 138547525812320) (lf 3288473613) (lf 3288473613)) (node (lf 93091568007182266614972436) (lf 1135006070466002996) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 14899970202) (lf 7010483402019495477262) (lf 14899970202) (lf 14899970202)) (node (lf 3211553) (lf 107763951239216) (lf 3211553) (lf 3211553))) (node (node (lf 10805780629) (lf 1035930175722176540) (lf 10805780629) (lf 10805780629)) (node (lf 34638576148527) (lf 1135009369000886330) (lf 34638576148527) (lf 34638576148527)) (node (lf 66527500755017) (lf 6789194534027151147028) (lf 66527500755017) (lf 66527500755017)) (node (lf 3490135) (lf 8191345275000580702288) (lf 3490135) (lf 3490135))) (node (node (lf 53328528777233) (lf 963864884029079596) (lf 53328528777233) (lf 53328528777233)) (node (lf 14564270277) (lf 9298276023513268551766) (lf 14564270277) (lf 14564270277)) (node (lf 17114718439) (lf 936831191234347030) (lf 17114718439) (lf 17114718439)) (lf 94560953008135))) (node (node (node (lf 1646737) (lf 117656670355510) (lf 1646737) (lf 1646737)) (node (lf 8707655931444491223180) (lf 1144026463994478638) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 14765555860) (lf 999876089398919180) (lf 14765555860) (lf 14765555860)) (node (lf 14093884496544902529118) (lf 747687702123823140) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 1204243) (lf 810742494416699420) (lf 1204243) (lf 1204243)) (node (lf 93696104730989123407855638) (lf 9372080995515052818484) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 6510338127) (lf 8191183109130111352846) (lf 6510338127) (lf 6510338127)) (node (lf 3457327) (lf 108863999754296) (lf 3457327) (lf 3457327))) (node (node (lf 15944730714125) (lf 131948912164892) (lf 15944730714125) (lf 15944730714125)) (node (lf 104465954111648) (lf 9372080998813587701818) (lf 104465954111648) (lf 104465954111648)) (node (lf 16712016041) (lf 8117423157731438084116) (lf 16712016041) (lf 16712016041)) (lf 3424615)) (node (node (lf 11611185315) (lf 7896125292435443646508) (lf 11611185315) (lf 11611185315)) (node (lf 44535388872717) (lf 9372081028500401651824) (lf 44535388872717) (lf 44535388872717)) (node (lf 1085498367919390896) (lf 118757322850326) (lf 1085498367919390896) (lf 1085498367919390896)) (lf 5234720773))))) (node (node (node (node (node (lf 90119) (lf 6442680325) (lf 90119) (lf 90119)) (node (lf 12148121765) (lf 9298077842039919706156) (lf 12148121765) (lf 12148121765)) (node (lf 100344827885064449117683724) (lf 9530269710) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 958547) (lf 6493974574551758274586) (lf 958547) (lf 958547))) (node (node (lf 1006739467) (lf 131948911968263) (lf 1006739467) (lf 1006739467)) (node (lf 26941189349391) (lf 136347495546926) (lf 26941189349391) (lf 26941189349391)) (node (lf 48934106488855) (lf 8191210129628363997196) (lf 48934106488855) (lf 48934106488855)) (node (lf 140204310388959) (lf 855774093315112996) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 10134659219) (lf 963864884028997660) (lf 10134659219) (lf 10134659219)) (node (lf 31339772813353) (lf 1116994970222805046) (lf 31339772813353) (lf 31339772813353)) (node (lf 8523604047) (lf 999877188910546958) (lf 8523604047) (lf 8523604047)) (node (lf 3424565) (lf 122058139484216) (lf 3424565) (lf 3424565))) (node (node (lf 51131384569883) (lf 1035945568885194780) (lf 51131384569883) (lf 51131384569883)) (node (lf 12349472928) (lf 1135019264605536332) (lf 12349472928) (lf 12349472928)) (node (lf 893003) (lf 8191246162823429537812) (lf 893003) (lf 893003)) (lf 3309929))) (node (node (node (lf 1204363) (lf 837764097616855084) (lf 1204363) (lf 1204363)) (node (lf 3825541157) (lf 9298194935630231552044) (lf 3825541157) (lf 3825541157)) (node (lf 8117504253868195217548) (lf 78074720927756) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 8121147447) (lf 7010591495007622332442) (lf 8121147447) (lf 8121147447))) (node (node (lf 42334217805837) (lf 963882479503720524) (lf 42334217805837) (lf 42334217805837)) (node (lf 11216124826914795094032) (lf 1144050653250650158) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 135804116066455) (lf 7010429358823966933006) (lf 135804116066455) (lf 135804116066455)) (node (lf 3178761) (lf 8560118003799113007142) (lf 3178761) (lf 3178761))) (node (node (lf 1677910035) (lf 136347495284764) (lf 1677910035) (lf 1677910035)) (node (lf 34638710399003) (lf 1080981565829988406) (lf 34638710399003) (lf 34638710399003)) (node (lf 12986944728738332016672) (lf 122055320911886) (lf 12986944728738332016672) (lf 12986944728738332016672)) (node (lf 3244349) (lf 15570108476) (lf 3244349) (lf 3244349))) (node (node (lf 4228128795) (lf 1144046255204073500) (lf 4228128795) (lf 4228128795)) (node (lf 1630279) (lf 9372026965513663807564) (lf 1630279) (lf 1630279)) (node (lf 7584194605) (lf 84672461881366) (lf 7584194605) (lf 7584194605)) (lf 3375481))) (node (node (node (lf 122887) (lf 8926117934) (lf 122887) (lf 122887)) (node (lf 1400875) (lf 1135006070465789998) (lf 1400875) (lf 1400875)) (node (lf 53331750412361) (lf 8117243009348296425484) (lf 53331750412361) (lf 53331750412361)) (node (lf 13872496543863466164312) (lf 122056126218266) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 5301985295) (lf 136348502523982) (lf 5301985295) (lf 5301985295)) (node (lf 12550824099) (lf 9297996781644673400884) (lf 12550824099) (lf 12550824099)) (node (lf 16711885015) (lf 6125012664882062114830) (lf 16711885015) (lf 16711885015)) (node (lf 3326229) (lf 828759092486406192) (lf 3326229) (lf 3326229))) (node (node (lf 5972893719) (lf 117653515976732) (lf 5972893719) (lf 5972893719)) (node (lf 68723570860085) (lf 7896125300132025040954) (lf 68723570860085) (lf 68723570860085)) (node (lf 131407277777095) (lf 7010483405318030360596) (lf 131407277777095) (lf 131407277777095)) (node (lf 3359055) (lf 8117504250012521594950) (lf 3359055) (lf 3359055))) (node (node (lf 6375858199) (lf 7527082324569524437036) (lf 6375858199) (lf 6375858199)) (node (lf 5436416069) (lf 1135039055815114830) (lf 5436416069) (lf 5436416069)) (node (lf 8523751535) (lf 91269531746326) (lf 8523751535) (lf 8523751535)) (lf 3383707))) (node (node (node (lf 79791760605869320014184452) (lf 1116991671687872517) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 90673421184014633310388236) (lf 1080966172666970158) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 131955422757008) (lf 6494001588452941152268) (lf 131955422757008) (lf 131955422757008)) (node (lf 2072701) (lf 107762877497376) (lf 2072701) (lf 2072701))) (node (node (lf 9731956877) (lf 1135033558995271782) (lf 9731956877) (lf 9731956877)) (node (lf 101167217918116) (lf 1035926877187604532) (lf 101167217918116) (lf 101167217918116)) (node (lf 53332555702301) (lf 87970459942926) (lf 53332555702301) (lf 53332555702301)) (node (lf 3227941) (lf 122057602613296) (lf 3227941) (lf 3227941))) (node (node (lf 14564139161) (lf 112155421147164) (lf 14564139161) (lf 14564139161)) (node (lf 8523341883) (lf 1080966172667281466) (lf 8523341883) (lf 8523341883)) (node (lf 13282196226605859799080) (lf 96766955749396) (lf 13282196226605859799080) (lf 13282196226605859799080)) (node (lf 3293529) (lf 120960775323736) (lf 3293529) (lf 3293529))) (node (node (lf 87650737709102135901454371) (lf 1144008871808253996) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 1663051) (lf 1135039055815114848) (lf 1663051) (lf 1663051)) (node (lf 13577312605488510992464) (lf 8117423158830949711894) (lf 13577312605488510992464) (lf 13577312605488510992464)) (lf 9060073500)))) (node (node (node (node (lf 286731) (lf 131950321729564) (lf 286731) (lf 286731)) (node (lf 88859811120682653817520134) (lf 1135001672419491884) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 114912724082829) (lf 12751495230) (lf 114912724082829) (lf 114912724082829)) (node (lf 679987) (lf 7969714100451206758426) (lf 679987) (lf 679987))) (node (node (lf 5033287691) (lf 138547525812278) (lf 5033287691) (lf 5033287691)) (node (lf 34637770711055) (lf 1135024762163740718) (lf 34637770711055) (lf 34637770711055)) (node (lf 103367511432038939215151126) (lf 8117504218126684389388) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 140204243271902) (lf 8191210142822503530532) (lf 140204243271902) (lf 140204243271902))) (node (node (lf 12013723795) (lf 1116987273641295900) (lf 12013723795) (lf 12013723795)) (node (lf 11511025036863824265240) (lf 963882476215304246) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 53332690051153) (lf 7969849201842958352398) (lf 53332690051153) (lf 53332690051153)) (node (lf 3473719) (lf 12751192124) (lf 3473719) (lf 3473719))) (node (node (lf 33537319477261) (lf 1144031961552699420) (lf 33537319477261) (lf 33537319477261)) (node (lf 13356277955) (lf 8855401037858544992332) (lf 13356277955) (lf 13356277955)) (node (lf 614443) (lf 118757188632596) (lf 614443) (lf 614443)) (lf 3285391))) (node (node (node (lf 1597587) (lf 1035922481221517356) (lf 1597587) (lf 1597587)) (node (lf 7046897705) (lf 9298276000423524368428) (lf 7046897705) (lf 7046897705)) (node (lf 8707854109071898083468) (lf 6124985642184786214924) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 7986798679) (lf 999883785980313626) (lf 7986798679) (lf 7986798679))) (node (node (lf 81000834017453136398098436) (lf 1080976069815566412) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 11879686289) (lf 963869282075590708) (lf 11879686289) (lf 11879686289)) (node (lf 1108004270018969750) (lf 5682272792713718054926) (lf 1108004270018969750) (lf 1108004270018969750)) (node (lf 3293449) (lf 990883183661121574) (lf 3293449) (lf 3293449))) (node (node (lf 5838659603) (lf 837768490630152220) (lf 5838659603) (lf 5838659603)) (node (lf 94905178115550791936065562) (lf 136347495694390) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 15906709669) (lf 7010438369321756573716) (lf 15906709669) (lf 15906709669)) (node (lf 3195205) (lf 7969930293024530235454) (lf 3195205) (lf 3195205))) (node (node (lf 6375612439) (lf 810742494416715820) (lf 6375612439) (lf 6375612439)) (node (lf 98531217821735768226848774) (lf 1080981565829988430) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 1974509) (lf 7674566193072293806102) (lf 1974509) (lf 1974509)) (lf 3473785))) (node (node (node (lf 1171591) (lf 131950321729582) (lf 1171591) (lf 1171591)) (node (lf 11611234467) (lf 5234933806) (lf 11611234467) (lf 11611234467)) (node (lf 53331750395977) (lf 7010456379322219577356) (lf 53331750395977) (lf 53331750395977)) (node (lf 136905775456473) (lf 8117360113933724549152) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 9597698182) (lf 139647037456462) (lf 9597698182) (lf 9597698182)) (node (lf 33538661834773) (lf 918833286473154612) (lf 33538661834773) (lf 33538661834773)) (node (lf 16711885001) (lf 7674539167076483022862) (lf 16711885001) (lf 16711885001)) (node (lf 3277079) (lf 936845484885508144) (lf 3277079) (lf 3277079))) (node (node (lf 3825475609) (lf 136347495350300) (lf 3825475609) (lf 3825475609)) (node (lf 33538661785629) (lf 9150503897146556252218) (lf 33538661785629) (lf 33538661785629)) (node (lf 1108016365787996358) (lf 8560009907512451268628) (lf 1108016365787996358) (lf 1108016365787996358)) (node (lf 3490127) (lf 8191345269503022563398) (lf 3490127) (lf 3490127))) (node (node (lf 10551960982613844475918) (lf 8855247897879028072492) (lf 10551960982613844475918) (lf 10551960982613844475918)) (node (lf 7047094345) (lf 1117010363385905238) (lf 7047094345) (lf 7047094345)) (node (lf 7449927759) (lf 8191147084731138834454) (lf 7449927759) (lf 7449927759)) (lf 3506559))) (node (node (node (lf 1646727) (lf 1135006071070359604) (lf 1646727) (lf 1646727)) (node (lf 95119232770189) (lf 112155421147182) (lf 95119232770189) (lf 95119232770189)) (node (lf 14832836757) (lf 7674638245168773726220) (lf 14832836757) (lf 14832836757)) (node (lf 14020088513050138345532) (lf 114359947362336) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 10805715085) (lf 1144046255808168048) (lf 10805715085) (lf 10805715085)) (node (lf 101167217803412) (lf 8855473082258443518004) (lf 101167217803412) (lf 101167217803412)) (node (lf 2072797) (lf 7010510423617259749390) (lf 2072797) (lf 2072797)) (node (lf 3375405) (lf 999900278654730296) (lf 3375405) (lf 3375405))) (node (node (lf 12550627475) (lf 1080976068271767580) (lf 12550627475) (lf 12550627475)) (node (lf 8523341871) (lf 8855473085556978401338) (lf 8523341871) (lf 8523341871)) (node (lf 132506789404873) (lf 855765297222090772) (lf 132506789404873) (lf 132506789404873)) (node (lf 3408225) (lf 127558113624156) (lf 3408225) (lf 3408225))) (node (node (lf 11476983971) (lf 837764095133827116) (lf 11476983971) (lf 11476983971)) (node (lf 13758980235) (lf 1144052852273938528) (lf 13758980235) (lf 13758980235)) (node (lf 132507191877809) (lf 8191246163922941165590) (lf 132507191877809) (lf 132507191877809)) (lf 3624108039)))) (node (node (node (node (lf 1138821) (lf 138547391594524) (lf 1138821) (lf 1138821)) (node (lf 126455112851590) (lf 9150548925446248644652) (lf 126455112851590) (lf 126455112851590)) (node (lf 130306155323589) (lf 5903597691702104670220) (lf 130306155323589) (lf 130306155323589)) (node (lf 8389599349) (lf 90170288537626) (lf 8389599349) (lf 8389599349))) (node (node (lf 13624254603) (lf 1035930177802911802) (lf 13624254603) (lf 13624254603)) (node (lf 91277957943849737030778894) (lf 138546787385390) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 135804653084887) (lf 120955675049996) (lf 135804653084887) (lf 135804653084887)) (node (lf 1148553160883421374) (lf 114360215797796) (lf 1148553160883421374) (lf 1148553160883421374))) (node (node (lf 83417800140907063963435012) (lf 3624255516) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 12416622761) (lf 1144026463994478646) (lf 12416622761) (lf 12416622761)) (node (lf 53332689952801) (lf 107761669537806) (lf 53332689952801) (lf 53332689952801)) (node (lf 3277113) (lf 999907975236206652) (lf 3277113) (lf 3277113))) (node (node (lf 51129237020685) (lf 138546787385372) (lf 51129237020685) (lf 51129237020685)) (node (lf 11953832472922519257092) (lf 1080976068271931468) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 1941675) (lf 127553281785876) (lf 1941675) (lf 1941675)) (lf 3457393))) (node (node (node (lf 106501) (lf 1144008872278605868) (lf 106501) (lf 106501)) (node (lf 15637749927) (lf 837768490630152238) (lf 15637749927) (lf 15637749927)) (node (lf 52232104501263) (lf 8117234002149041668108) (lf 52232104501263) (lf 52232104501263)) (node (lf 16712130791) (lf 7969849208440028119066) (lf 16712130791) (lf 16712130791))) (node (node (lf 112711552868493) (lf 1135019265344110668) (lf 112711552868493) (lf 112711552868493)) (node (lf 1080961228892078224) (lf 1135006070465806388) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 66526963769431) (lf 7010438366023221690382) (lf 66526963769431) (lf 66526963769431)) (node (lf 3260685) (lf 8191210143922015158310) (lf 3260685) (lf 3260685))) (node (node (lf 963853893275631750) (lf 98962489376796) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 105015911211163) (lf 1135033558256894006) (lf 105015911211163) (lf 105015911211163)) (node (lf 129757942939812) (lf 5903651739295679725588) (lf 129757942939812) (lf 129757942939812)) (node (lf 3162439) (lf 8117540274411494113342) (lf 3162439) (lf 3162439))) (node (node (lf 1812127759) (lf 963864884029014060) (lf 1812127759) (lf 1812127759)) (node (lf 8486466154191170060422) (lf 131948912312398) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 2072813) (lf 87970996813846) (lf 2072813) (lf 2072813)) (lf 3375485))) (node (node (node (lf 204807) (lf 139646903238702) (lf 204807) (lf 204807)) (node (lf 12550758539) (lf 136347495350318) (lf 12550758539) (lf 12550758539)) (node (lf 62128917192721) (lf 720652910220017676) (lf 62128917192721) (lf 62128917192721)) (node (lf 136905708339416) (lf 990879885126238240) (lf 136905708339416) (lf 136905708339416))) (node (node (lf 3288473615) (lf 131950321729632) (lf 3288473615) (lf 3288473615)) (node (lf 33538661720085) (lf 98962489589812) (lf 33538661720085) (lf 33538661720085)) (node (lf 14967087259) (lf 84671925010446) (lf 14967087259) (lf 14967087259)) (node (lf 3408159) (lf 8191210149419573297200) (lf 3408159) (lf 3408159))) (node (node (lf 10805780631) (lf 102259816349724) (lf 10805780631) (lf 10805780631)) (node (lf 11658617006051033448476) (lf 1035930175722340410) (lf 11658617006051033448476) (lf 11658617006051033448476)) (node (lf 1108016365720617126) (lf 90169885884436) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3408215) (lf 8117540284307098763344) (lf 3408215) (lf 3408215))) (node (node (lf 6509830169) (lf 837764092583657516) (lf 6509830169) (lf 6509830169)) (node (lf 14564270279) (lf 9298194958719975735382) (lf 14564270279) (lf 14564270279)) (node (lf 7449731119) (lf 8191183113528157863958) (lf 7449731119) (lf 7449731119)) (lf 136348368306183))) (node (node (node (lf 1646725) (lf 112159112134710) (lf 1646725) (lf 1646725)) (node (lf 130303739076749) (lf 1080976068271767598) (lf 130303739076749) (lf 130303739076749)) (node (lf 120960776175764) (lf 101164465455116) (lf 120960776175764) (lf 120960776175764)) (node (lf 16980476124) (lf 120957017227296) (lf 16980476124) (lf 16980476124))) (node (node (lf 14027071633) (lf 1144052852743716988) (lf 14027071633) (lf 14027071633)) (node (lf 31339772698647) (lf 9372026952319524274228) (lf 31339772698647) (lf 31339772698647)) (node (lf 69825498701911) (lf 8191147080333092323342) (lf 69825498701911) (lf 69825498701911)) (node (lf 3359023) (lf 104465953177656) (lf 3359023) (lf 3359023))) (node (node (lf 18143888236557) (lf 117653516173340) (lf 18143888236557) (lf 18143888236557)) (node (lf 12819308705) (lf 9372026955618059157562) (lf 12819308705) (lf 12819308705)) (node (lf 16175145161) (lf 9932603412) (lf 16175145161) (lf 16175145161)) (lf 3514795)) (node (node (lf 88253503491431971867082756) (lf 9297996777246626889772) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 51132727140427) (lf 9298276032309361573990) (lf 51132727140427) (lf 51132727140427)) (node (lf 1085498367919587536) (lf 8191291199919214952470) (lf 1085498367919587536) (lf 1085498367919587536)) (lf 102258473926663)))) (node (node (node (node (lf 1138823) (lf 94566925844524) (lf 1138823) (lf 1138823)) (node (lf 3288670247) (lf 1116987273641721900) (lf 3288670247) (lf 3288670247)) (node (lf 121509793800333) (lf 639588116927201292) (lf 121509793800333) (lf 121509793800333)) (node (lf 2023543) (lf 7010555466210603302938) (lf 2023543) (lf 2023543))) (node (node (lf 11476885643) (lf 1135009369605242938) (lf 11476885643) (lf 11476885643)) (node (lf 62125695688745) (lf 1117024657037197358) (lf 62125695688745) (lf 62125695688745)) (node (lf 135804250415255) (lf 5682263785514463297550) (lf 135804250415255) (lf 135804250415255)) (node (lf 3482023) (lf 8560081975002093977638) (lf 3482023) (lf 3482023))) (node (node (lf 12147925139) (lf 117653515911196) (lf 12147925139) (lf 12147925139)) (node (lf 16711622825) (lf 138546787237942) (lf 16711622825) (lf 16711622825)) (node (lf 53332287299617) (lf 8191327224318187470862) (lf 53332287299617) (lf 53332287299617)) (node (lf 3440955) (lf 14496235580) (lf 3440955) (lf 3440955))) (node (node (lf 85837127663781805736280084) (lf 1135033558256893980) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 1614019) (lf 8855473095452583051340) (lf 1614019) (lf 1614019)) (node (lf 130857723052202) (lf 7674539171474529533974) (lf 130857723052202) (lf 130857723052202)) (lf 3391859))) (node (node (node (lf 1155205) (lf 9060139054) (lf 1155205) (lf 1155205)) (node (lf 12416589993) (lf 98962489376814) (lf 12416589993) (lf 12416589993)) (node (lf 100949364644899552838074382) (lf 6051207673089068548108) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 16577781975) (lf 108861986488346) (lf 16577781975) (lf 16577781975))) (node (node (lf 918828891447050372) (lf 8926265422) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 3959873587) (lf 837768493180338228) (lf 3959873587) (lf 3959873587)) (node (lf 12691900403601495359512) (lf 8117243010447808053262) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 3195157) (lf 118758396592166) (lf 3195157) (lf 3195157))) (node (node (lf 1253401) (lf 1144013269854748700) (lf 1253401) (lf 1253401)) (node (lf 102816283967642) (lf 1135043453861691446) (lf 102816283967642) (lf 102816283967642)) (node (lf 57731273252903) (lf 8191048004439824875540) (lf 57731273252903) (lf 57731273252903)) (node (lf 3342663) (lf 127556100358206) (lf 3342663) (lf 3342663))) (node (node (lf 6375563279) (lf 1135001672419229740) (lf 6375563279) (lf 6375563279)) (node (lf 4899528773) (lf 1080990361923141710) (lf 4899528773) (lf 4899528773)) (node (lf 16980484269) (lf 747680005542428694) (lf 16980484269) (lf 16980484269)) (lf 3473789))) (node (node (node (lf 598033) (lf 98965106835508) (lf 598033) (lf 598033)) (node (lf 26941055082509) (lf 102259816349742) (lf 26941055082509) (lf 26941055082509)) (node (lf 132505178579089) (lf 87970325725196) (lf 132505178579089) (lf 132505178579089)) (node (lf 136904768684216) (lf 7969849211738563002400) (lf 136904768684216) (lf 136904768684216))) (node (node (lf 5435957261) (lf 139646903238752) (lf 5435957261) (lf 5435957261)) (node (lf 101716973740197) (lf 1144013269854961716) (lf 101716973740197) (lf 101716973740197)) (node (lf 14765605018) (lf 7674566188674247294990) (lf 14765605018) (lf 14765605018)) (node (lf 3244321) (lf 108863462883376) (lf 3244321) (lf 3244321))) (node (node (lf 12416393365) (lf 1080966172666970140) (lf 12416393365) (lf 12416393365)) (node (lf 4228341815) (lf 963872581281824826) (lf 4228341815) (lf 4228341815)) (node (lf 66528037642313) (lf 792714902304587796) (lf 66528037642313) (lf 66528037642313)) (node (lf 3178841) (lf 120960238452816) (lf 3178841) (lf 3178841))) (node (node (lf 10625756950164750401552) (lf 94564442882092) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 15638012101) (lf 1080990361923141728) (lf 15638012101) (lf 15638012101)) (node (lf 139654084813030) (lf 999881586957058070) (lf 139654084813030) (lf 139654084813030)) (lf 94567060045852))) (node (node (node (lf 1384601) (lf 8926265398) (lf 1384601) (lf 1384601)) (node (lf 1062946280693907596) (lf 117653516173358) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 1761367) (lf 9395732492) (lf 1761367) (lf 1761367)) (node (lf 14093884496544902529086) (lf 6789194542823244169252) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 1543675923) (lf 94561624227868) (lf 1543675923) (lf 1543675923)) (node (lf 93696104703966975552176150) (lf 918836583665713206) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 8523620447) (lf 101164599672846) (lf 8523620447) (lf 8523620447)) (node (lf 3506479) (lf 8191291218610912624696) (lf 3506479) (lf 3506479))) (node (node (lf 33537051025429) (lf 136347495546908) (lf 33537051025429) (lf 33537051025429)) (node (lf 12752191664) (lf 963882476215320652) (lf 12752191664) (lf 12752191664)) (node (lf 136905372803273) (lf 8191210134026410508308) (lf 136905372803273) (lf 136905372803273)) (lf 3457383)) (node (node (lf 12148056227) (lf 918828888426643500) (lf 12148056227) (lf 12148056227)) (node (lf 51132727140365) (lf 9372081032898448162936) (lf 51132727140365) (lf 51132727140365)) (node (lf 1085498367650955440) (lf 8191345243114743496726) (lf 1085498367650955440) (lf 1085498367650955440)) (lf 5234720775))))) (node (node (node (node (node (lf 155655) (lf 8926265372) (lf 155655) (lf 155655)) (node (lf 6641602578041397330052) (lf 94564443078700) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 100344827939109294114947084) (lf 936845486160740400) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 958515) (lf 720660606801412122) (lf 958515) (lf 958515))) (node (node (lf 1812045835) (lf 131950455947318) (lf 1812045835) (lf 1812045835)) (node (lf 34637904994343) (lf 138546787237934) (lf 34637904994343) (lf 34637904994343)) (node (lf 47834326425623) (lf 104463000387596) (lf 47834326425623) (lf 47834326425623)) (node (lf 140204310388927) (lf 936838887815741476) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 10403094675) (lf 94564442800156) (lf 10403094675) (lf 10403094675)) (node (lf 66524279136309) (lf 1135009369000722486) (lf 66524279136309) (lf 66524279136309)) (node (lf 17114587351) (lf 9529950222) (lf 17114587351) (lf 17114587351)) (node (lf 3359031) (lf 127555697705016) (lf 3359031) (lf 3359031))) (node (node (lf 18143888187405) (lf 1080981565829988380) (lf 18143888187405) (lf 18143888187405)) (node (lf 1597507) (lf 1144026463994495052) (lf 1597507) (lf 1597507)) (node (lf 892971) (lf 108861583835156) (lf 892971) (lf 892971)) (lf 3359083))) (node (node (node (lf 1335435) (lf 918828890909671468) (lf 1335435) (lf 1335435)) (node (lf 7046766629) (lf 9150666019036560490540) (lf 7046766629) (lf 7046766629)) (node (lf 8707800064226900869260) (lf 5682263784414951669772) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 8523800679) (lf 101165404979226) (lf 8523800679) (lf 8523800679))) (node (node (lf 80999653353768227677749252) (lf 112159246516300) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 11216124826914660876304) (lf 1144052852273938478) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 1108007568621101254) (lf 8117234003248553295886) (lf 1108007568621101254) (lf 1108007568621101254)) (node (lf 3211529) (lf 101166210285606) (lf 3211529) (lf 3211529))) (node (node (lf 3691192343) (lf 138546786975772) (lf 3691192343) (lf 3691192343)) (node (lf 94905178124558541550665770) (lf 1135024762163740726) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 843875) (lf 127552879132686) (lf 843875) (lf 843875)) (node (lf 3309885) (lf 7674737351848366751806) (lf 3309885) (lf 3309885))) (node (node (lf 6375612443) (lf 1135043453861691420) (lf 6375612443) (lf 6375612443)) (node (lf 56630687948871) (lf 9298276018015710412876) (lf 56630687948871) (lf 56630687948871)) (node (lf 8389501005) (lf 720658407778156566) (lf 8389501005) (lf 8389501005)) (lf 3408249))) (node (node (node (lf 188423) (lf 117656670355502) (lf 188423) (lf 188423)) (node (lf 3154485291) (lf 1144013269854748718) (lf 3154485291) (lf 3154485291)) (node (lf 62128917192783) (lf 8191029985643268849676) (lf 62128917192783) (lf 62128917192783)) (node (lf 13872496543863466164280) (lf 127553684439066) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 79174434898054) (lf 138547391594574) (lf 79174434898054) (lf 79174434898054)) (node (lf 12550824083) (lf 9371783757939645825076) (lf 12550824083) (lf 12550824083)) (node (lf 14564384921) (lf 6493947546356924235790) (lf 14564384921) (lf 14564384921)) (node (lf 3162391) (lf 8560118009296671146032) (lf 3162391) (lf 3162391))) (node (node (lf 2214797333) (lf 6442893340) (lf 2214797333) (lf 2214797333)) (node (lf 33539064438813) (lf 918836585008037946) (lf 33539064438813) (lf 33539064438813)) (node (lf 131407277777063) (lf 7674566191972782178324) (lf 131407277777063) (lf 131407277777063)) (node (lf 3408207) (lf 114362497499206) (lf 3408207) (lf 3408207))) (node (node (lf 6375858191) (lf 810742496161595436) (lf 6375858191) (lf 6375858191)) (node (lf 5973286981) (lf 1144046255204073550) (lf 5973286981) (lf 5973286981)) (node (lf 7584211023) (lf 792716001816215574) (lf 7584211023) (lf 7584211023)) (lf 3408255))) (node (node (node (lf 1187975) (lf 1116991672560844852) (lf 1187975) (lf 1187975)) (node (lf 90673421238059478307651596) (lf 1116994970222805038) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 131955422724240) (lf 747674507984289804) (lf 131955422724240) (lf 131955422724240)) (node (lf 14020088513050675347548) (lf 8117459193125526880288) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 10805715087) (lf 1135039056419192944) (lf 10805715087) (lf 10805715087)) (node (lf 101167217918100) (lf 1080962874132398132) (lf 101167217918100) (lf 101167217918100)) (node (lf 68725987057693) (lf 738668408241160206) (lf 68725987057693) (lf 68725987057693)) (node (lf 3260709) (lf 127555160834096) (lf 3260709) (lf 3260709))) (node (node (lf 7969822190145161576596) (lf 963882476215304220) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 4228309039) (lf 1116994970223116346) (lf 4228309039) (lf 4228309039)) (node (lf 16175145191) (lf 7674674278363839266836) (lf 16175145191) (lf 16175145191)) (node (lf 3342681) (lf 122060286967896) (lf 3342681) (lf 3342681))) (node (node (lf 11208532131) (lf 7527109346167288709164) (lf 11208532131) (lf 11208532131)) (node (lf 5302231115) (lf 1144046255204073568) (lf 5302231115) (lf 5302231115)) (node (lf 13577312605488510992432) (lf 8191210135125922136086) (lf 13577312605488510992432) (lf 13577312605488510992432)) (lf 98965106622492)))) (node (node (node (node (lf 548875) (lf 136347495137285) (lf 548875) (lf 548875)) (node (lf 92370185240710) (lf 963864884700430380) (lf 92370185240710) (lf 92370185240710)) (node (lf 112713566560397) (lf 13959454800) (lf 112713566560397) (lf 112713566560397)) (node (lf 111830139851395718072385586) (lf 8191075029336124031002) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 9597722763) (lf 918836587491065914) (lf 9597722763) (lf 9597722763)) (node (lf 91277957943850287122169894) (lf 126450683084846) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 103367511432038939215052822) (lf 114358605185036) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 140204243271870) (lf 104464611000356) (lf 140204243271870) (lf 140204243271870))) (node (node (lf 12013756563) (lf 1135001672419213340) (lf 12013756563) (lf 12013756563)) (node (lf 94300641405253634983526424) (lf 112156629106742) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 53332690051105) (lf 8117423154432903200782) (lf 53332690051105) (lf 53332690051105)) (node (lf 3522871) (lf 936856480001851452) (lf 3522871) (lf 3522871))) (node (node (lf 51129505521677) (lf 126450683084828) (lf 51129505521677) (lf 51129505521677)) (node (lf 13624729795) (lf 9150548943038434689100) (lf 13624729795) (lf 13624729795)) (node (lf 109412288176133264657432618) (lf 8191345242015231868948) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (lf 3375473))) (node (node (node (lf 1597603) (lf 1035922481355735084) (lf 1597603) (lf 1597603)) (node (lf 11342766245) (lf 9372062976718496792620) (lf 11342766245) (lf 11342766245)) (node (lf 52232238784583) (lf 666609714691473420) (lf 52232238784583) (lf 52232238784583)) (node (lf 7986798647) (lf 10335256602) (lf 7986798647) (lf 7986798647))) (node (node (lf 95117487743115) (lf 1117004866700378188) (lf 95117487743115) (lf 95117487743115)) (node (lf 16174686381) (lf 1035926877187260468) (lf 16174686381) (lf 16174686381)) (node (lf 1108007568553853078) (lf 5903633721598635327502) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 3326217) (lf 999890383050080294) (lf 3326217) (lf 3326217))) (node (node (lf 5838921751) (lf 918833285130780700) (lf 5838921751) (lf 5838921751)) (node (lf 94905178124557991190806554) (lf 138546787385398) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 15637979301) (lf 8117243013746342936596) (lf 15637979301) (lf 15637979301)) (node (lf 3227973) (lf 8117504245614475083838) (lf 3227973) (lf 3227973))) (node (node (lf 4228128783) (lf 94561624244268) (lf 4228128783) (lf 4228128783)) (node (lf 127008023060679) (lf 1135024762163740750) (lf 127008023060679) (lf 127008023060679)) (node (lf 16980517101) (lf 7969714098252183502870) (lf 16980517101) (lf 16980517101)) (lf 3506553))) (node (node (node (lf 1237127) (lf 131948911902727) (lf 1237127) (lf 1237127)) (node (lf 12550774955) (lf 117653515976750) (lf 12550774955) (lf 12550774955)) (node (lf 62127843418185) (lf 8117261023746805940236) (lf 62127843418185) (lf 62127843418185)) (node (lf 136905775456441) (lf 96767761055776) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 1187857) (lf 117656670437462) (lf 1187857) (lf 1187857)) (node (lf 33538930286629) (lf 8855355988668131672116) (lf 33538930286629) (lf 33538930286629)) (node (lf 16711884953) (lf 7969687072256372719630) (lf 16711884953) (lf 16711884953)) (node (lf 3293463) (lf 990888681219260464) (lf 3293463) (lf 3293463))) (node (node (lf 5972959257) (lf 138546787041308) (lf 5972959257) (lf 5972959257)) (node (lf 68723570810925) (lf 9298077849736501100602) (lf 68723570810925) (lf 68723570810925)) (node (lf 1108016365787996326) (lf 87970862596116) (lf 1108016365787996326) (lf 1108016365787996326)) (node (lf 3211601) (lf 120959567364166) (lf 3211601) (lf 3211601))) (node (node (lf 10551960982613441822734) (lf 9150395803058917769260) (lf 10551960982613441822734) (lf 10551960982613441822734)) (node (lf 7047159881) (lf 1135024762163822678) (lf 7047159881) (lf 7047159881)) (node (lf 7449927727) (lf 96767089967126) (lf 7449927727) (lf 7449927727)) (lf 3539327))) (node (node (node (lf 1187973) (lf 1135006071204577332) (lf 1187973) (lf 1187973)) (node (lf 97318390243469) (lf 963882476215304238) (lf 97318390243469) (lf 97318390243469)) (node (lf 14564237461) (lf 8191147079233580695564) (lf 14564237461) (lf 14564237461)) (node (lf 114852565098911132447113276) (lf 8191327234213792120864) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 11879456909) (lf 1135043454465704056) (lf 11879456909) (lf 11879456909)) (node (lf 31339772796967) (lf 9150620987438333214772) (lf 31339772796967) (lf 31339772796967)) (node (lf 16980353229) (lf 7674593210272011567118) (lf 16980353229) (lf 16980353229)) (node (lf 3391789) (lf 12348522552) (lf 3391789) (lf 3391789))) (node (node (lf 12550627467) (lf 1117004865827602460) (lf 12550627467) (lf 12550627467)) (node (lf 17114325179) (lf 9298194943326812946490) (lf 17114325179) (lf 17114325179)) (node (lf 132506789404841) (lf 936830091722719252) (lf 132506789404841) (lf 132506789404841)) (node (lf 3440993) (lf 127558247841886) (lf 3440993) (lf 3440993))) (node (node (lf 12013854883) (lf 8486340038001930223660) (lf 12013854883) (lf 12013854883)) (node (lf 1663171) (lf 9150666050922397696102) (lf 1663171) (lf 1663171)) (node (lf 132507057856689) (lf 108861718052886) (lf 132507057856689) (lf 132507057856689)) (lf 9060139036)))) (node (node (node (node (lf 1204357) (lf 138546786828295) (lf 1204357) (lf 1204357)) (node (lf 126455045701766) (lf 9298122878036193493036) (lf 126455045701766) (lf 126455045701766)) (node (lf 114912724033677) (lf 6051171644292049518604) (lf 114912724033677) (lf 114912724033677)) (node (lf 8121131061) (lf 6494001596149522546714) (lf 8121131061) (lf 8121131061))) (node (node (lf 10403045515) (lf 1035930177937129530) (lf 10403045515) (lf 10403045515)) (node (lf 1450033) (lf 139646433230894) (lf 1450033) (lf 1450033)) (node (lf 122610110881943) (lf 122055186694156) (lf 122610110881943) (lf 122610110881943)) (node (lf 3162371) (lf 122056797306916) (lf 3162371) (lf 3162371))) (node (node (lf 10182728842672787832836) (lf 102258474074140) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 12416622745) (lf 6443089974) (lf 12416622745) (lf 12416622745)) (node (lf 53332555800657) (lf 108861181181966) (lf 53332555800657) (lf 53332555800657)) (node (lf 3309881) (lf 13288128572) (lf 3309881) (lf 3309881))) (node (node (lf 51131384569877) (lf 139646433230876) (lf 51131384569877) (lf 51131384569877)) (node (lf 1459205866317692932) (lf 1117004865827766348) (lf 1459205866317692932) (lf 1459205866317692932)) (node (lf 1958091) (lf 5903651740395191353366) (lf 1958091) (lf 1958091)) (lf 3482023))) (node (node (node (lf 172037) (lf 98959536537605) (lf 172037) (lf 172037)) (node (lf 11879653541) (lf 918833285130780718) (lf 11879653541) (lf 11879653541)) (node (lf 100949364644900102929465414) (lf 8191020978444014092300) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 16712130775) (lf 8117423161029972967450) (lf 16712130775) (lf 16712130775))) (node (node (lf 774698310208405636) (lf 1144026464464650316) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 1466419) (lf 1144013269854765108) (lf 1466419) (lf 1466419)) (node (lf 53332287348761) (lf 7305586271203111387150) (lf 53332287348761) (lf 53332287348761)) (node (lf 3293453) (lf 104464745218086) (lf 3293453) (lf 3293453))) (node (node (lf 963853893275631750) (lf 1080962874132037660) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 104466155454634) (lf 1117024657037197366) (lf 104466155454634) (lf 104466155454634)) (node (lf 15570862244) (lf 6493947549655459119124) (lf 15570862244) (lf 15570862244)) (node (lf 3211591) (lf 118760007204926) (lf 3211591) (lf 3211591))) (node (node (lf 4228079639) (lf 94564442816556) (lf 4228079639) (lf 4228079639)) (node (lf 1035945575462789254) (lf 136347495694414) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 1941709) (lf 738672806287671318) (lf 1941709) (lf 1941709)) (lf 3391869))) (node (node (node (lf 335879) (lf 918833288956182580) (lf 335879) (lf 335879)) (node (lf 837764100167843978) (lf 138546787041326) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 101553310987325458780586000) (lf 7010483400919983849484) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 136905708339384) (lf 999887084515196960) (lf 136905708339384) (lf 136905708339384))) (node (node (lf 5435957263) (lf 136348368306272) (lf 5435957263) (lf 5435957263)) (node (lf 93091568025198314593337380) (lf 1080962874132250676) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 14966939803) (lf 6125039686479826386958) (lf 14966939803) (lf 14966939803)) (node (lf 3490079) (lf 104465416306736) (lf 3490079) (lf 3490079))) (node (node (lf 12416393367) (lf 963872580610506780) (lf 12416393367) (lf 12416393367)) (node (lf 11658900734477227884572) (lf 1080966172667134010) (lf 11658900734477227884572) (lf 11658900734477227884572)) (node (lf 1908841) (lf 7010510426915794632724) (lf 1908841) (lf 1908841)) (node (lf 3424599) (lf 8191327260602071187536) (lf 3424599) (lf 3424599))) (node (node (lf 6509830161) (lf 918828887084285996) (lf 6509830161) (lf 6509830161)) (node (lf 15638012103) (lf 9298239994716249522262) (lf 15638012103) (lf 15638012103)) (node (lf 16175194343) (lf 101165136543766) (lf 16175194343) (lf 16175194343)) (lf 94560953008133))) (node (node (node (lf 1253521) (lf 112159246352438) (lf 1253521) (lf 1253521)) (node (lf 792728653582860428) (lf 1117004865827602478) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 14765719700) (lf 855760899175579660) (lf 14765719700) (lf 14765719700)) (node (lf 16980476124) (lf 122056528871456) (lf 16980476124) (lf 16980476124))) (node (node (lf 14027202705) (lf 1144052852877934716) (lf 14027202705) (lf 14027202705)) (node (lf 34638307581975) (lf 9298276004821570879540) (lf 34638307581975) (lf 34638307581975)) (node (lf 6510338135) (lf 96766553096206) (lf 6510338135) (lf 6510338135)) (node (lf 3408175) (lf 7674737348549831868472) (lf 3408175) (lf 3408175))) (node (node (lf 33537319477275) (lf 6443089948) (lf 33537319477275) (lf 33537319477275)) (node (lf 12819243169) (lf 9298276008120105762874) (lf 12819243169) (lf 12819243169)) (node (lf 16175145129) (lf 7674701299961603538964) (lf 16175145129) (lf 16175145129)) (lf 3359079)) (node (node (lf 10773132750418941878276) (lf 9371783753541599313964) (lf 10773132750418941878276) (lf 10773132750418941878276)) (node (lf 42336231399437) (lf 9298276037806919712880) (lf 42336231399437) (lf 42336231399437)) (node (lf 1085498367919587504) (lf 114359276273686) (lf 1085498367919587504) (lf 1085498367919587504)) (lf 102263641554972)))) (node (node (node (node (lf 1204359) (lf 94567060062252) (lf 1204359) (lf 1204359)) (node (lf 3825541159) (lf 1135001672419639340) (lf 3825541159) (lf 3825541159)) (node (lf 130305886822541) (lf 7010402336126691033100) (lf 130305886822541) (lf 130305886822541)) (node (lf 8523817079) (lf 7674638252865355120666) (lf 8523817079) (lf 8523817079))) (node (node (lf 13624369291) (lf 1135009369739460666) (lf 13624369291) (lf 13624369291)) (node (lf 62125695688721) (lf 1135039055815114798) (lf 62125695688721) (lf 62125695688721)) (node (lf 135804653068487) (lf 5903624714399380570126) (lf 135804653068487) (lf 135804653068487)) (node (lf 3514795) (lf 96768163708966) (lf 3514795) (lf 3514795))) (node (node (lf 12147957909) (lf 6442827804) (lf 12147957909) (lf 12147957909)) (node (lf 16711622809) (lf 139646433083446) (lf 16711622809) (lf 16711622809)) (node (lf 12986944728738600517712) (lf 118756785979406) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3473723) (lf 999920069864292412) (lf 3473723) (lf 3473723))) (node (node (lf 85837127663781805736280076) (lf 1144040757645852700) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 13758963909) (lf 9298194953222417596492) (lf 13758963909) (lf 13758963909)) (node (lf 1941613) (lf 7969687076654419230742) (lf 1941613) (lf 1941613)) (lf 3424627))) (node (node (node (lf 1220741) (lf 102263507337262) (lf 1220741) (lf 1220741)) (node (lf 15637815465) (lf 1035926877187244078) (lf 15637815465) (lf 15637815465)) (node (lf 1712209) (lf 675616913946230796) (lf 1712209) (lf 1712209)) (node (lf 1144050661371723990) (lf 114359544709146) (lf 1144050661371723990) (lf 1144050661371723990))) (node (node (lf 918828891648401540) (lf 9060483150) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 12550840499) (lf 8486340042399976734772) (lf 12550840499) (lf 12550840499)) (node (lf 103972048137830297584074776) (lf 8191029986742780477454) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 3227925) (lf 120957419880486) (lf 3227925) (lf 3227925))) (node (node (lf 1677910037) (lf 102258474139676) (lf 1677910037) (lf 1677910037)) (node (lf 855786745484361882) (lf 1144050653250650166) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 108203214782563847118798918) (lf 84672327663636) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3375437) (lf 114362363281476) (lf 3375437) (lf 3375437))) (node (node (lf 6375858203) (lf 1144008871808188460) (lf 6375858203) (lf 6375858203)) (node (lf 5436416071) (lf 1117019159478976590) (lf 5436416071) (lf 5436416071)) (node (lf 15906480301) (lf 7010510428015306260502) (lf 15906480301) (lf 15906480301)) (lf 3506557))) (node (node (node (lf 335897) (lf 98964972765236) (lf 335897) (lf 335897)) (node (lf 33538393350157) (lf 963872580610506798) (lf 33538393350157) (lf 33538393350157)) (node (lf 131955422757064) (lf 738667308729532428) (lf 131955422757064) (lf 131955422757064)) (node (lf 1024123) (lf 8117423164328507850784) (lf 1024123) (lf 1024123))) (node (node (lf 3288604689) (lf 139647037456480) (lf 3288604689) (lf 3288604689)) (node (lf 101716973740181) (lf 8855401024664405458996) (lf 101716973740181) (lf 101716973740181)) (node (lf 14899822746) (lf 7969714093854136991758) (lf 14899822746) (lf 14899822746)) (node (lf 3277089) (lf 114361021104176) (lf 3277089) (lf 3277089))) (node (node (lf 14563877013) (lf 1116994970222805020) (lf 14563877013) (lf 14563877013)) (node (lf 69823216705591) (lf 8855401027962940342330) (lf 69823216705591) (lf 69823216705591)) (node (lf 66528037642281) (lf 7010555462912068419604) (lf 66528037642281) (lf 66528037642281)) (node (lf 3211609) (lf 8560289163674697580624) (lf 3211609) (lf 3211609))) (node (node (lf 10805772432) (lf 1080958476085542956) (lf 10805772432) (lf 10805772432)) (node (lf 14564335817) (lf 1117019159478976608) (lf 14564335817) (lf 14564335817)) (node (lf 1974385) (lf 10066821142) (lf 1974385) (lf 1974385)) (lf 3087237125))) (node (node (node (lf 1646745) (lf 9060483126) (lf 1646745) (lf 1646745)) (node (lf 1062944631225090188) (lf 6443089966) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 48934106587207) (lf 7674701295563557027852) (lf 48934106587207) (lf 48934106587207)) (node (lf 14093884496544902398014) (lf 792723698397610020) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 1812111379) (lf 837764092583575580) (lf 1812111379) (lf 1812111379)) (node (lf 93696104730989123407757334) (lf 102259816349750) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 69825364418639) (lf 855761998687207438) (lf 69825364418639) (lf 69825364418639)) (node (lf 3244337) (lf 114361557975096) (lf 3244337) (lf 3244337))) (node (node (lf 51129237069845) (lf 138546787237916) (lf 51129237069845) (lf 51129237069845)) (node (lf 12752191648) (lf 112156629123148) (lf 12752191648) (lf 12752191648)) (node (lf 136905372803241) (lf 104463537258516) (lf 136905372803241) (lf 136905372803241)) (lf 3506535)) (node (node (lf 99517413531813) (lf 8486421102795223040044) (lf 99517413531813) (lf 99517413531813)) (node (lf 51132458639373) (lf 792711606386950158) (lf 51132458639373) (lf 51132458639373)) (node (lf 1085497268139327664) (lf 120956346138646) (lf 1085497268139327664) (lf 1085497268139327664)) (lf 9060335644))))))
set_option maxRecDepth 524288 in
private def p33570 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xc02852c3a70a7d3eee1628473073600c2340c68114853e1e2d786708d3f13942d580a51f0d1a061b685d30cc240047dd86d70d3e1f34340509f9af6062472f4fbba13e0db40b4893920022ba456c81d31f75428e0628438a1430f74041509f86da174c330900110d6219c82284e10d021f0c351876b09d62ba449c8ad103a6148c2208ad8a13b0fac27584dca08b426419e84dd058a411284dcff500c942662cd84dca12f1b74389c7a30e2542560628d248f131e243dc8746a1271d9438bc7690e2d424635186eca11f184419b508d8b8a19ea845c16106411e2e3c5858ea11317643465087825e3802842c63b0d19420e1d38f50a07f0b14163903f09bd42061f584d8a0ff1a643db507d888617a283dc3a30845414e8298756a0f3184434a50778ba63ed2831c16f07e2137a830d06109da418a83ac6610d0141ce12a816f067941c603d807f03bd41be3a086990eda148a831d06320023daa836d065156541a62e88680a0c74184574893909ca2b441f58f72a0c32ba457b905f20d22bdc57490632002418479d506b8bb21a4a830c65f200221a4432836f15f22acc8328e770f860ddc1ba86a31dca3c143b59060a0d33ffc5745067818a3442832c62b0cfd1dce34f8772a0c7290c1b38ab2a0c308a4291852101c60f2c0a88ff780ca3fdc189505f89ce24e282ec10b0275416e1058ab2a09716a4825867aa0b33ff437a5057825e36fe1b3820b1b7d40068008ae10a022b62800d00115f213c431d836f0d2141562e986610c560da433e50538f561f22828c6610cce4064827c6610c4e172c33e504d8a4e150a825d0190cd9412611a822f0a651e1e35187870b1d411e337858f0f6a1f143c35045858e410e1f8903ea083027c0b6903f87de00c281ec3ed07d200c281dc4e9127140e680a87c8a06f18a427f867a8e871e5c3a150358b4a110c1f380a5080d40ce2f390318f6e1ee43c8502f9ef61e3a816c5a52022179c815c6f50f8a1e3a814c5bf1fc1409e2e290258cc219f2811c5b50a6540860f78216a03f16e47f0501d853617a280dc36b156540667fe87c2a003400456c50178a821be480ac7ab0ef5404e125828ea023091c14d828ea01f166419b4f819f02163a806c3a70a85402e3be87970eb140263418ffb051d401e15e8326850b161c2c685e9050a10e2802c24b057a0cba801c1590265400627c8ae88cf7198433d4fff83a624e27fec7c50f691bee3cb86fa9ff71bec3cb87ca826b0334065802500ee04d27fcc31100ca3fde38a8ff58f1a1aaa7f9c38d07650846028854704213fc60288231041d3fbe08486129fdb0afc19b4feb8c22129a7f4c4950c253f9e2a483d71fa93f960298fe3871e0ec27f0c24f0b393f560288fd49fbf041c0904fdd82e23f6e19a8fd989ae16727ebc10702ba04827eac213005e0ed27e9c49f0c253f461e984669f9f014c1eb80829f9b39e42f18e6c9f8f00f47e34fcb86e6393a7e4c6390c253f1e08382e302413f1605b80b90b7e09e205bc03d016d3f0e1ba83791dad1b8e3d986e29f8308bc02881e704253efe028823104291cd63d887348e370cbc0e786d58e361ee436a4fbd86c23eee06281ca9f73093c13f8279067a024407780b89f6f0c7418f80829f6b1984315836b0d053ebe1f080829f57137c7d0c3ef07653e463e287189f1f198415e862b065e3e9c33e44658d42147a22fc45f00f611927c3c44107ce101a7bbc59b09bd2fce220852297e3093c19d4bef857e0baa510c31905cd1b4e1ed865483372fcc7bb8bf10ce613844cc81d31f0e2fbc5f98f7717e213f47d08f91033619c2350cf7b0ed5066e7c78b6d0cc216542dd85bd173a2884052834d15da0c6415f82e7067a044c0b48b33033618ac369867f0d421f3a7d0c99903a62fcc7bb8bf10ce2266447085bb0b7a2e745108e59014a31f407680be9f2b04bc0e44f8f868e28847c6c5bd0ce13dde7bb8b6d06ca3e3c7d54f7983fe020a7bbc4fd0cc23e447bb87b50d461f0c7d04f779eee19847d78f951ef228847c6866b0cda18642cf85a715da2e747d9c2051f630e8c29c4f8d8cc23ec47ca8f79144216e47c64fb1867a166c1278a211ef2138426e4faf857e0ccc57686191f5e19ac1a889989f5f13842718b9d1f5b0fac26e4f898c3216a47d64f778cc23ddc1278a991442174c34087c30d461ed47c44fad869e19a27c4cf951ef13dde3308337057e3ddc57687c30c321a8c3da8f951f1219aa7d5cfa913313e8e3308faa9f2719847d186a30f6a3e4c38d86990f8e3eae33f86810c02160c3344f938652181c7c94fa989fa19840b584e71f461a8c3da866b0c02181c33f83291f4f1f1c7d2c7b90e353e8e33087190f860ca4305867e9f431a047cfc5d117793e7615d83269f0f3e1c7cdcbf11f3313b47cbc5b50ced3e1e7c38f9589ce26627c9c32b0b0e19a27c3cbf30c3e13f43308f870f6a1a8c3e1867f1f230dac5994f878c2a2fcc33086670cd6167c2d48a211f0e2db47c7c34b13313e1e1278f8d1f0e0cf27c6c24f1f120ccc4cc835115da08147c5c27906e60b927c4c3371f0f0afc4cc835115d93e160e985209f0719842e982470cfa163c3e38f818f721e227bfc6150b4e19a27bec2bd06593dee3e287c29ef316a4336835313313dde599862b06d619fa7bac69f0f993dce27684d89ee313cc1f383a7086d) (ReplayFast.packedGroup 6 0x322c4ef825d1d250fd63c4858e840301e478340c78b3e2ccc592862d0a4e197c529888302722cec1b687190f861f143da87570aae150c10480c7166e185433385b70b72080458889df01063e0c2ad83f51dbd031e599853d018d150e3e587970efa18b42e785270a8622061d38b188eaf197c599852714a62cec31685cf0e321f2c3cb877d1109090e12f825b18c5080e3ab8fe30bb9080632f8243040608044404fe394a62c9459983b716321a5c28083a700f23b747a882150d163ae41438f2a910b429458c488193be3e24558475794a62c9459983b7163203141d38d17225e033238cc36d0a06446a355c4b51a3d1a5e5298b2516660edc58c80cb018a0e9c68b40138d2e004a063c0c7076e3b72063c5570cba12c43208b330a7a0884592862d14a6197c14482870d522cec281911b0f861f243e687c50f561dd43b587570dae123c59580c70e32074407381cb0a42345c0b484e11fc61372063cb2b164a04a44428881018e1aac38cc719209f074c4a54719876e39a2355c1d10a4a0f340718ff88d5318cc32b40c799fa3bec06380290769156e599855b164a08ac067853d05120a1c899904f0d5205340948db48d53221444080650d521aac3d1878d0dfe1c5438c504f81ce0edc68b47198cbe0a9c18683831f120d3c3da87c50e321f0c7ce904f16060dbc59d5133876e3bea783c2150b023c1c5298ec30512349c07383849e0f08542c08f06a263031c897c0992257026c2ce4f079d863c1c17a8e0320ba04e40aa813b00ee44ac73c512d9c36392c0d18cf0a257009406391299a4e068c7235127896a37ea892ce591e36147478e4f758b9615023a6c6610ba210e43418f750e99448e07591218136032288fc5d30a0a03147da8ffb052944762b98654a237173c3138682a2330f9c2208438a22f133c32c51159d820a2469251139a260a2475b46d38da614c2888c637098a1962887cc831af6061c72f510d87aa0f6c1c8510b82b2055c32c4c37a216062c0c78c36a217363c0c38c929e63315c6a281951cbd3ca66888f3108623ca2884c4cd0ca9441e3da87c50e3221aa873c823103a0d6c412482d8a4e173c31791068f6f20b4411881d104a149c2e7862f0416092c873469d8d3a1eda883c20b0a8119f632f867ca20b05247fc5091a1221c62881c20b1d5119a632f8668a20318cc87146f18f2e1bc287fce8b1aea0b4c77750fd807e01045f7466b8cbe19aa7cec24b1f3943ee2b5863521c143e614b828ea1ef353c62e817b1c2143d62b58ffd8bae17da33ec6691ffa19f23a5c7970e9543ce8788c5502f6381a878c173030e312a86dc03f0082436a877c2c90c2543b6331824b06b60c9a875c31905d943a61578280a1cf150485f8326a1cb16642fd50cb8df61c7a80bc3cb21950a4e2e7862f0416405c14946f58f8a1bd2865d0cb00c9438e2ec868ea1c3175c2a750df807e010c23c847b0962138428f477b8ef61eac3a450dd8ae614c286dc31905d1436626284a6a1af172c29f50d58f461aa403246e380ca1b8c0fa50d382ae020a861d0c3097d1b1e3d886c68f3b1ee43ce860ea1a31d7c35ec7b30d79433e1a289eca19b274c1a289f6a1971ac435347618ec21e8c864c6dd03b9431e3e4870b8f561c2a3cfc7ab0f3e183a381c7b90e0543163d18760a1871d843d186dca183189c2e584ad095613c41d28683207214fa85fc9cf0e3d402e316848b201614fa3a7c74f0d631ecc35850bd82c603cc04150bb86be0d8c52b482186920d1441050b981ea020a371c6e30d4d42de7d28708a16b13047fac0651fea1d8a3a8c7610f461d42372c7a30dc942ce0758082a163059404150af85660ac404150a789ce074c291508f871a11ca837c6390bb61a3a830c631214d417e847868e8d331eac3ab46818d322b0c2ca86808d331a642da8af6a0b7171c221858f0f1210da81dc7750e9940d60b2823d200f03dc041469b8e561c8a34cc69b0d31400638689cf8f2e1df234dc9cf0f8a1ed434d85b720762b424e7c3490e32273a577c66306be401a4e7c249156621ae33182bd06ba0c9a33ec7c30e32198433e860b064d1d160b589388e0f3e443da469b8cc6167c33683490d3316e44e746818d362bdc383868109c219da340d06110d6219c85887070d022be456c8ae90d462bc422386988d4717642ce46998d022be48308ae90d362bdc49c81d32002148c3b686990e821dac35187450e0e141c5708ad915de2b447ffc4ef0ce52bbe2e3868115f23dc481a8aef139e176c7f047078d362bdc56c8ae9200216ec2d785bd20b62b4457889cf1272074c272906f20691a763dc876c8d372ba4857869b20be2ba456c905b0b3e16442d68af10d3a16dc568469d8d022be4830850715c22b64574900107ce1c1c3518745086e3dc41d28aef0c721a72383cae920021dac7ff85228d3b197c2aa854d0412155c2f2878f0f221e5435186990d3a1c1c3a287b70ee210e433385230352180430381af06022aca82dc44708822bc42d88ad08d3742bc3408af920c2141c5708ad915d2400452180c5216616742ec85db15e22bbc2238527074e18b421d87490d361dec82d8542a167418443588672163134c26b9044a15f2b642ea8a42a15b1ed4836c7c50e894036293900ca0371a8c3e1901b20d942ae31385cb0cf541b6330906ca15303a406450a7825e)) (q (ReplayFast.packedGroup 6 0x39040da905aa2830f541ef8f4722823d3a7a5c08100fe01ec7e783e31e95451606384c3227e2cdc30a8b33165613c42838b3b21561f1c83f90d716220e7c2758472a28739c473484851b6944fe5998b2b227e2c94063808100fe01ec4418b190a120e9c31984cd22120f847e783dd1e8e11cc8a0c44109d62c4289fc0c711061322891c5790da5132631b84c9010201fc03d91091f9e0f74891512f899a1962891c479095a0414099505da0fe1e9a71ec10b1563055c09940c79656429406388879632294c82e80c500ee032c69240c789e2031c5998b2b1c7a2cec85587c720fe2ac4443888095632ccc85587c720fe1f24399862706062cdc440861521ae448c323488786322ac444188871f6e150c30c89df21ae2c441f5913f016a16fc27083a3085538f659580c71666141c5928e3d166e12d48a08b19076e44bc1d3807709a23d2a8a0c2410b0138f62838b25018e2ccc58c83b7074e2c644438883063e3edc5298139018a37bc68b80e7227239a40d08e3ca27f0c6455886190cd6199c2a1859f13be221c4418319063e3edc558904b016a0d1413e824f16051bae37586aca27b0574090513b8592009c0b85139812e033289bcfef024144d673c8e710c863942152c6ad0dd60a92899c20505c944c66f484851e6d1eae116821f0f5544be5928b2b16662c641db8467074e3d1c7a98441224742a4588509589d61a5e1d18472818f42540638077110e1a5a890c1310d8e1a9284acb2b018e01f403b9121166e1604852912314a6032c84a8b18a2472c645998a53042a032c0628cf119fa349c29e86431a2e124c68f51218c6e132c32c507b8b6e41ea88fc0971d25446e04b80c8a1e3042c0b850e98c661a32873c62d0f961f244e786990f36122c2ab84b10cb943761f584eb09b1435e27190c18b4e199a854c557204316dc81047b188821ec2852c4fb163141a607580caa0cb03d40ef47a989261342063c7a9018d413e3b9851e8f532cac5298467163203d407580c5209e3392063c0c7163213ec59540c7818e1ea4283905d94a62c640628d25019603340738025012e39dc0998e450342380282dc59f0b6e199c58887bd0e964462828cce503563302825c2ad0552020a81bc10d026540b601681328f532cec3d485051631402e2559009821604ca440cf9916711ea64408b3714a62cec1b68b330f521f1c83f90090b3e16d459c86150cd216e44ef8353129540268048671167140264408b3714a62cec1b68b330c2a402c5959009162240861d18530a0231ab437582a6a0172cdc30a836d1666160411d8b2b0a720e8c58890098b4e138c8284881a222031e0638b3314a6221c44083b716321a5c06280e91a2d22064408b24a00b12d4322500384960cba7f9c23f0b013f9e07480ca9fc73af429e8f4a9fbf0e341da40c7910e3e6406347b7a1ce1eda7ebc66121813eee1638fba9f970f9c82d42858baa0a127e2c66120113eae32f904a8e37198c38d4fa9809a44c27cec52720153e3e14d902c9efb00f47e24f7586ce447a149c52705253dc631690a48f8b014c7d547b986963ea23d9c35f1f1d1ec62e68f708f57149c7ba47a98cc2446a3d1c18921e11e863318f9c8f37149c86b47978b6643a23cac5c9202104d602781348f1b0d6c802478b8cc241923c2c3df08c11e0e1ba8fca8657198c1954115806e045229fc5270a7d07d601c81f4872b00ec1ca439780760e5a055c0350155029e01a80a6815300d405440ad806a02b2098c0470261046601b8118841b0124106411b806e046a0fbc03903ed045e01b81168eef198c7be43ab80960eaa1d4c04b07510eb602583ac8cff198433f45418a4e1502377c7b90ddd1d063dc87408c1f1f1430747758f8a1dda373c78d0dcd1ad63c686b48ea71e343c1473b8f1a1d4a39cc78d0e751cbe3d1872e8d971e8c36546bf8f461afa395c7a30e711c3e395870e8de71cac37946d98e561b623adc7750eb51b5e3ba86d68da31dd436847698f2e1e2a3b3c7970f2907963d581e48e671eac3d447058f561c12394c7290e651cf639487668e5b1ca439e47278ed21e12380c7690e4d1bae3b487008dd31da437546e18ed21ba230dc7b30c351abe3d9872c80271ec4009461b8f42186a307c79b0c1d079637081e480cb1abc03246ad8d5a0192353c6a700c91a9635280648e471c8c39587cf0d053f1e3309068864f198c193432f8cc60cba194c66306510cb6331832c8ccf197c333466f8cbe19ba336c65f0cd93dfe32f8f7e8d0719843414fa180a63e827c4c04d22413c1e02790029d2701348544c6380a24082442c23104211f0e0298ff28f13013c82e477d8ba240da3abc03f1fad1c6611a8fe68b1f00fc7ef455b82ba3f1a107c051041d084e0288212842f014410b43b580a60ed21dcc05307710ece02983b28763014c1d843b780a60eda10ac051042902f601e80bc817300f405c4121807e0482066c04d019904de02781368277013c09d4139809e04e2065c04d0195032602680c8817700f405d40bf807a02fa099c04f0265081e02082068a87197c7c44203809a448a100c5ad21b9031e09c8b3916662c945298203018e08042ab86a9166e0edc58c8697074e01e476e82150ab63ae2100c0c70a861a5c03c82010b023b9a2a1ca53164a2ccc35483b716321a5c06283a71dba345c07285b90a5a) (ReplayFast.packedGroup 6 0x119a941c4f714f94a061eb83b6a4ff16442cb8428a4fb1ca4362527b82c6134293cc5e31edd49de040807908cd49d63298580a4e7042c7835271821a0cf2819c5a1206549be1e190d4a4db04bc5158dfaa4d7164c2cd8278a4d3103420d859ca4cf089401c80470286426a932c4d10c6a184a931c10f0c25498607e81168dc30b840904061845e083a02ec06100ba018c0fa86e10d861adc92fc1150016029a92ec49b026d496e3298320a4b31b8435b5257a44e045a92ac0ff02f6045a929c4a10761494604880b8a49f1b84361524d8c761a3a925c08f01ca0322924d025248f3e9c19352458126490e07880b8a06740cc33350a180864282396d09b00ca1b34396813100220ea2305c60b064d159635687270ac93f7e1e88fdea4831ccc3e4523f83c607d291ec36104963ef436a832aa47741d4919c6a10a453dd61058f74a45f0d4c903c5a90cd9132627684c8a3cf40643364fb9858e0cf2264d22f0a12132426a80c723ce1f1c83f84e11f722f945da8991152213ac5ca85a71e962b9c15f833d0c26091431e8f7504162f727dcc4c909aa031c8f387c720fe1f2c3a5923b247a13ac7dc923317893ee627091c1240e0afc7dc833d0cce19b4127861506a6289a91ec4c9018e479c3e4870b0f96273c3a5862b06d648bc31b84eb2222131418183190caa155c90382b905f6048c25683a50f3615a40cd5207a40e290291dd1e70f961d2c4bd8923223213ac4b644c9a45e13242844af581da02fa515c1550271132691784d5178e26945f381d317f6031c5508367018a13245fc923b15ea0afc19e9073049e033451583531a0d48ee1a883071cb223b678683751ddd13265fd86370c262f1c5f389a511da23ac15f8af506a213ac88884c9098a2e9422f8fb7088244940738d00a473039c06552378ba61a0a91ac1b519b50b6638282d8a4672e8c88c8a9ea46311045c6522f89aa48b61b79228a4571854335522986720cec30885990d1d489e35a86c0a44b426c3b184bca447169c3365221821604da90fc2b905f5487612391baa43704bc17d521996ae11045a552178c3e47ea7e2c5d31f8948561b5878a8f3f0ae43cf521386da19fa907c36d241d48461a287a0a41f174c83a519d86de4674338520d8c421e7a905c0f303bd48262c3866ea3ab169c8ea5207959e446456b5205840a0baa7dcc59f0b4e16a44558a01040a3ee2901cacf08822b5a900c30305fd419e89c9066a3ff082c83051fd8dfe1c4c18951fb8cce406433f51f9898a18dc81bd1110956184c18f9036a01f1a443498611201d47de31e8612a39f18642d491cea3eb169c5ca51f38c661a428f8c36f23ba1a4a8f7c63523bd47b631b91de9e9718647a551eb840a3e2c19b51e98c5618945fc51e79f6a47942e98a82a3cb17447da51e38c66477a8f0c3672375477e18c8658a3bb16647f651db82a604ca8ecc2bf0679475e1028532a3ab16a450051d3a07220b28e8c62f041620b480082f8a39f0d3c33751cd857e0ce28e5c35115e947261ae8b74a38f095419d51c58aae153a8e1c2050a7147061a886190cd546fe124834910d546f63998648a37703142ea8290a37306840d28de2a36f04ec3c4810d0671183e30787b4a36b0c0c88851b3871a11e28d8c20b1d6d446606285d5223146be30a90d6a35b166c13e51ab86ba46a615e8328a34f056409c51a586ce0d7453251a3a3462bcc1a18b72a3470d441a58ac0a34308cc10a519f80f201f40ef519d8b22165482f49cd939a0d441a68a28939b2bcc1a989cca33705848ccc1df00f20c828cbc3350b3946561cd8472a32701dc234519182d60ca28c7c2bf05cd46360aa8132a3171af43535189840a461e2dc8538a30b0dbc8bb518384920caa8c0c47b02c60f6c26847b986ca1ee27ddd09d09d605bc7dd517f849e0cda8bec2bf0c2545ee3e3907f0ccd45e604c80cca2ef093c7f650a5812602da58cc1f904f1221e31a8b18833f1b440cf40c7965642940638886a2eb45a429051738ad240827b9cf730b2619c28b8c6390bb61a328b7d0190cf545b618c8656a2d712d42905053a0a612328b4c76d0ed641fc7bd86670b0619ea8b3c5570ca945962ab9159874a153258cc5691631453e0628d12963315342a9859114a741248ac820e818f2c648a78b3b0ba213c40638b370c3e19ec3e5874b1656459459c8fff162244640628a52a2cb174430f867b0f8e41fc3e487330c2a435c588861522c7408484a855722bf12c432240c7818e18d48a7850922be184a8b0d0190cd1457e31a85690caa124c2a685530b2241248a4515d83d6081a8acc1e70a65453e58c914f22b222028adc38d076145662838b2516562cdc25a84f10c2a4554588915789d6425481083a307c613440af847aa2ab138c86b8441209f413c3df5153834212328a7c507229e031a8a8c6690e0e0ca28a7c6390ad2453c32a85db0c720f541f1854ca29f176c31c85690cae15342a78233076200bc107514d834237a28a5c235041d45260f7820ea28f3fbc16f81209e970d4433740c7965642947a580c700fe01ec4a581df228b074c73b513f872a1ca40324f4b910244fc59b8b2b228a2c9425a80c700fe04e430a8b330c42149c58c85cd074e3d2c2718b11215245067b8864520b71dd43d24f4b91063d2c59985cd166e185427891411bf63d941d084d50a62))) (q (q (ReplayFast.packedGroup 6 0x177c27d92f1a1ba117c7b052ef86de47ca81fc4df07e240fa864d0d521914bb62dc827c80cb019448f52bf87ce10da032d2bf0b8a13f433d87c720fe019496552eb81220cea973d19d125145be262891f123a4b9c97589290b8a0194314916ea5d745c4278891f09623e7448d915522e62462973c4c5099e133497352e986de1a3a8b7c4f522dd4b9e48a891d027204bc972c921123a246c1db92e3874e37ba970c69b0f9e409296fc2af049e09f413c8915040a244c18389250ae6080420b85fea5bb04bc6ec52db8d66029a96cc2c31fde0baa96bd0250b160c9a96ac5d921094b4e0b484dca5a3490481252cfa27a19627cecf9d123d4ace2b4865aa1070e4c2004f9d9f32249c95989290c2a249431986191226181418c91df0cae44bc88884b10aae15cc2b4891d124624842e1908309e23e74966c3a71235420e490891d12360edc2799082a5674acc965cf99124d4b262e285a308a2179295dc249064d4ace95d86150c32138c2d3892512264b243e3907f00ca19b449185ad040215cc299820525660afc18c865d08de0b9a964c615124a180427e90ab211a248449185690b5a294c87d52bb92324aec3e392c7124e18544929173124242ac27a891d098a4252963cfff12314aee95d8918a58b092447c52c38aae0a5c2f352bba0fe4aec7ff8926a57718540328925255b248c8e1c3a304013e5613c827f055a02e27c5c36b1f2902be05780651f160d2c53050738c220b927c5c0650b4219b433484e109d2185430c8a3d14e20e8c81085b7212a14e423d82e1254e2a4a057c0650b4202bc27084e91f1619a430c8a3d14e20afc1d185b723860fac839842b084603c405b4f8b89d20d4c1a88f8b147947ae36b81c89f173e2c2db83a3238626da7c5c2bf13664aec8bf824f0b723e2a057c0650b4219b433391c106a618540578a3c8fc714bc23c40af815e26dc15f87e2947708142dc82788fc708143efc31905c902be15f87e3137501962d08065015e139c95e866d0cce0d4c30a87df1376299c51bc2bf0fc7093c2dc91ea815f16842e287e30c3e185433390d709c224641f584d909e219ec3e587c90ece1ccc85480ae8fc7019449247df8c2a186452140af8bca145c3224065946e435c30085a109c619b430c860708a228ec2e28065257a0d4c057883f108228d44d88319040a16e4176853905ca047c08e839d07420b04018904b04a209e2057c7df146613f405792148fbf0afc18c82e5057e0d4c10286130c6e26d427a867b015f1f343b990a680cb02bc2d085c5122629cc81287cb0ece17942ab85e904561f343b987c90e160afc18c82e50cb6081431b88f9123a4ab415084f50966148c539814f0c821f7c3f1806521361cf438a8915097a0c4c90d40af815e244c95982050b7214e418c90a188e20bb2057c9130fca1f8495985b9040a470c23b8533073a0e8418c811f023a15ec85082e520960b0496180af00614b062db8423085614c4078857b0af2020a51bca371476168484a92c0a5870a0413e81f904a200c2960ca5b12324af6273834b0cd928de51d85a1257a4b043338619212a28da960ca3b25814af651d85a1257a19b4960c4e7212a246295eca3b257a0d4c15f831905ca425495d52bd94e628ec2e292bd0f96409495fc62b12294af64e783190b8a47b48f7865d123a24842ab85271ee2246a95dc20513654ade7bd867a94fb18641a286689477131425885a10b8a28ec27386670c0229f433d87cd0ee63e1251dca7314753de6817867a94e70dac48a4a3b898a12c42e28a7d20ea1f343b992b714e6139c48c8a3b099e3de416592af0b1e42727bcc5c5098a29f483a87cb0ece3de42d090210aae4a9c2f282bf088e28e2539c4b1098a28ec53e85c520ea1f343b992b70f921a647bc85a10cce147c30286010c3210fc53992af08de16dc1f5842294e712c45378a7309154ad629e8f6c94e728dc15f84cd099e4ad493292a708de29cc29b8f6d0a7a3f0475f52b788a2138c28f4a3b9ef2131425885a10b8a1384235846d0cda199c3008619204a1f2c3e687670ee64adc1a984eb256a11442f2851f0aae13d451d89b5040a14da95cc2bf14414ade23684e109624ab422892b512260afc9539020a56b28dc15f86132563194417352ad8a3e13d448e4f79898a1684956866d0cce180430c85c5204a1f343b984b114fa147c2288f7906960d4c52d8a3513623ece2df8fb294fb13d427c8a7c9ef3245c9598f7912314ab62d085c509ce138c95692b12567245c1a488f8a56324649588345122d4ac648b8f798b8a42740b484cd099e3de412287b312293de62df87e50fc2244c825827d04f202d47bc52ad8cd2180430390250f8e3e949568916a55f0e8c23d52ad865205a484e8918a3af16e48eb52aba05e17920cdc19b17b94526416820b0f021c3c18045718ae245242aa52a99e0e0434953c64d0c254a9616981f4a547055c32892a1826e4a7e0868612a4bb056492e442d81fa0462212c42d0b26109294ec4210822167294dc2c504a60cf294cc115061a4a5e38b86c2a52b16e4299405f82ae08cc190405b80c6017c02d87618ec212ea949c3d70a920eca948c38907291a562ed8694a51f14747b346b9872a1ca435c528d8b024a2e03e84d0a50713ec941528981ee11a27f1c07709a13da67f18f68a50f1064234528581e2) (ReplayFast.packedGroup 6 0x4c761ef84d0a4df012c937531b83d60b2298cc015003a020a98bc2dd0c254a5e94b811aa62b0ffc05443b58c6e18d41da5313812602542ce5311892e4962849c4c121260c4a92ec03724b949660ac92208e6f00f4076808287530ef41c483a9072a1abc39b40ab8156496491f530f80fa01fc2a48580a61b056424b8136a6171ab4374c7170619083602483c30a7a1ab4374820ca1a3052c08b90d109754c161db83b900f64c0e01480c88e73131423c40038e72426c00183a8a547119c23085b10855456e1e8915a9f5f03dc7d752878426009c0644c2780760f1c84d47a38f46309c0bb8c2ea4bf0b440a48114a4bb426c36081169feb426c321871506251b8e20c80b883c7078c37146d18da21a9a7ead0d50d4e1acc35e925e8da31af408d4329803a019c05c419d86520674368872080ab054c02a4bab81be4042393c7270d5923ce15582410bed1f561ec80f1082e11a23a9c0f1250d1bae37582a28ac303c4230454b8a0a2eaa24dc3e10be60ebe07b846680bf171430f9024800f011c0038cc080b33fd425d40078096012468b8cf1075e15242a580070caa195c24d92a2800f0124678804b1a2e0ebc2a5929f000e497468f4007800e0124678805f19fa012c68b83af0a964a7c2a48d270a76016402b86430ac21d4c3b187d5260604da461c5b90a610ebe0248cf10096345c1d78213005607bc4798fd5026d0ebe0248cf11f8233ac0258d17010201f41d78d1f09360ed40168136875f0124678823319fa08d4693807d000e12c4321865d10d20b4c6558055820a0482003c04b1a2e001c252929f02660124678804b1a2e001c47981ef093601f44618212800f0124678804b1a2e001c1d7815702b23f5467e8d1f0a92190c69340078596001c02a83af023e4c0c655875f0d7a04621d7c3af009233c402593051a2d4c0e02a805902aa05646728d1f260613023eac04b1a2e015402c847d093612f468f43af875e012c68b83d507a211e21d7c07f0096345c08283af19fa0b7c3ea43af8096345c1ea808100fe01ec1d75305826e00b494f854b07690ebe0248cf10096345c1d78213005607bc3eac8f3026d0ebe68f804919e2012c68b804f0a92152c9828d27253e190c09b87d5075e020a479c4a50c25230e0258d1709423494252929f1a3e01246788549260a45c469388c30c862ac467e48c391e614144614fd580fe01f47ea53098466084a983c10502a604da982c5490a961952981c04919e2012c68b851d0a26346c69283d324a61284016802f026e01f410752ff81de02da97ccc6705ee30fa974c2c504a60cda973c15b02414b7e2aa914b0a993a1629c823b0a6129b6228844714d9006e84e84eb003539ee2df827e9b6f3a1473d82f71b6d3eee0b791c68037006c15f8fbb073611ec963c15f0b1d4ade31992e8a55b03d407b83809d1331ec744825d1da1421e2d8845d01da10a2539c0e722351e962f885ed0b39132e28284fd14fd0196032892309961e9448e90811252140c3d2891d099629cc84384da94e713843d2891d0c524b9c4938f9d09d624642d38a7323f5421e48a8789210d46f68de87c8a1030dbc83547a58f4a247a3f0c62b20491e9697c892909fa1e943da8f7b258d1e963f0891325f224a427e92e7124e132c7ce90d712324ab4492861f2102199c96f8583256e1e92840c4e121014ab697389271f3a435c48c806525591f863f0892522df18dc8be47e1857e4be449484fd25ce249c7ce861f22de41fc8d7891925fe155c3f087c90e66191425890948fc34be449484fd057e1f8297fd16f20fe46bc8108918a2df1f1c3f0d0ab23ee2482369c63d22f9132e032892309963e1c49344cba2de247426586d3124a0afc9829303123d1b4e8b7891d099613148f644cb922645bc48e806512461f843f292ff124a18dc2d68573223a14cc32b86d31fd2132c11c82c50106081c157824f04fa03c42fe52ff923e4b9c49393050f8e41fc3e4873325fe24a496fcf9d21ae246403289230a8623e42d9861f25be42a43235305a5fe24a427892c6a6073e743e3907f235e24647d983a31fd223e423985a909c2199a980c479083a11da97fd16f123a4be631d806512464bce2ec92e88bff458433d45fd8bfe16442fe4f718a4e3dc28b7c47d22de1422973c06525cb3e1c49152c7a42a24528b7c47d22de04e40ab815506de0dfa8b7c06512462454097891b123e11f41b7910120de249449084b5074e4b946fd83d51bdd4566333905da0ba19128a0c53f0c8a0e9425884a68ae300ac107406580ca4bcc48a86311239019603285a10b464b1c493406580ca24a448f916f25e64be48a0891d09e2246c2e384470ae217942ab92ff00ca24a4319891f1236111c2e38f9d12320f9c973892721ae1ef43a587b1086e456449052e780ca4b9a2b8c6330f1e41b497f891907ce1ec421b8921074a15342b88612a5ff18cc84e861306661a3a8a0c91f123624747ce8925096a4504490806512520dbc837516f80ca24a448d891f25e624747ce85db124245bc49284b5228145be032892925e64be448f891b088e4674493891d0d0a177c3f087e50c2645bc1638fbb122a04ec22f812f1bed45062e385270ab2450297ec15702714bee3ba87b4a5f3019449492f786de403a97ac7bd0ece1792979c91f25e6111c48d52f39236247c03289290a0e)) (q (ReplayFast.packedGroup 6 0x13c48fd545f8a0e137aa2ec5d322c1516e105904ca8b3174c812454b8a06152aa2bc5c50b424582a2ac66b0f41514e68381b11cb1514604f9416a89f18ec2838690a89b347c0d48dfaa47b05ac91e544b8a0e4212a24cf231a0e511e0e18ddea88b031468345f98ace17e268ec0c50a023472a21cd0f1bca06a472f54418bb61532a1fc4f10d2950f602180410a7150ee0738fa8a8730fc405e543787d610a2906c527241950d630990438582410aa19d37f0c2550c62db8426a85f0f3486a521b8c62486aa16c6350a9950ae1f38768a85301440298554a84f166c13d53f38b864fcaa12c20b0f291d3e3a78456a847170c2ac86210a81508631d84a6a83f16e429a458988a603642f48589080d50762ac86210c8d506e2e385e6a1df00b401790eea833110c9ba5417a4c605c29c9c5d7272550562e384430bc9504e37d8767051e179c8e2c209238950462ab91d6a81f176c31c854ea81b432c8dd540b8b26166c13f5409808200f413b54078412153aa02c029005a05c23cfc6250f3d500e31e90e09cab02942d582669abf03bc05d4c6b9abe38740bd8c6a9ae335c463c81871ca950062d58768a7ff33646d381c31cad4ff60c981951ca94fee6708db1038639ca659d3fb1bba06c465953fb835a06a468253f99a52352c0e18c9ea7ef093c8ec507d8b8e41f29fac20b20b54fce2ac85e6a7e315641494f779eee40fc19e440f881e107c2ce4f95a62602e2702cf95012209fa6b0c0ef017d34de6b08d3703163812887c5c90bcd3cc62b486350a9d381669b817f1c0939368878f310316063c6184d379a6e05e46a04e218aae07cc2994d619c9a35840b98e20a7df165c26f53ed81e24d7a3bac7750f1d04de0ac8136a7d73fac78384aea0b718842e185590a82416c32353e98b4a099a742c5391d0a081a9f3c9cf20994f9604880bc8f0f1e1c3c753e3855e4f862d985faa7bf082c17c828f27bb1bec3864b19849a2c629edc5570bcd026689c80cd01320cf29ecc1a31a0d4f5e97e813902a60b9a9eac3eb0b62465a821c2c32086137a9e9c3f100614f461f784d8a79f0fac81453cd8062014c9d853cba20e19a29e4c5b3278f093c13c53c58c661a3a9d3c7b50b164e9a9e1c3d707614f06334901924294efe2a19019241d4d962e98505018a4d9434153bd804e09347ca52eb817a024c975524186d24edc920805e8de71bcc3e05161a2c240929ddca7d0e0e48429dcc2bb0686464295dc2bb06824aea9dbc3070c4a191a99fc241267d424e0a890928d9b011c3664fd78a4e3f5a8bdc5a122f54ebe2d093ae8e5b01ec39640ab843602aa106c2210419000e0258002a533052494c4fcb8b463f2a970c62b25c10c460a883108167187c05946d98a061b629dac10523b54a361f1928ca29318bc8a44f8f8b923e3a9d9c2bd27654ec62ed93b08fc317143f050b9809e42e2108c23504214a1e074928691e716cc479539f82b64192948c3c125214e0e0a2842ca54b08949525275848249d2264c4f10991446627e92148a5313ec88c41e58a5207929c0c159273d4cee1eb938287db0f849c040a187da028292dc24124b5494e11a933aa47f086c91f4f718b9a3dc28f2c3d324a51eae31387aaa3ab16848ea4fa18a0a47923cdc6270f351e36331878c922f019448b4007808a001a34ac6390d291f0e1e98fa087a30f443e152e186be4b8457753b384920d7c19353b18c724b7a8bdd17b0fc14dfe161937ea75f45843f053ad9ff646ea9d5c3cf21a119ae34d87c10cd54ea63199088a74f3e44193505f86de417a9d2c50725a94e8e2c18587249142c611e90b0a74308dc103539f893a04da9cec0f1017d4e6e1e983b68e5b0ed423984991fc50c4632183108aa718f42a946cd8e5a000c00086cd02614e66023814521a94e5e075911aa72b054486a53938b6617e29c8c03b0e5e4354004c00907294e3e077935ea71b03c420c9250a7170fcc23053898b22166413c4faf847e3eba04fc09f013a16729c3c0f7047e17cc15a538581ea11a29c1c54507654e062f98ff2a69703c49a5537f858200c2030c1e700c14df626f937b82da00c285cc155217142de15e8301216e0c9a9bcc63b21c54dde0748fa8a6eb0f9c2005373a06217a29b8c3d307653f8e03d8fe2a35317241484f8b8f8e3e948d446d99f161b643e78fb4a6b34d6421153678a064d9a9b7c34912b14d969b281caa6db0554804536ba44213729b4c50709b14d9e90a8f8b26cb1b5c3e65363888e4d729b0c0ed26bf024405b535d818a346a2ffc5a114f902ce30a85fe814302cc12880a0a6b7092c3d94f499a3a3d5c2188f48a6b316fc05b8424a4c304fc9304763894204da25fd09b0ec612fa9abc5ad0a654d561fe819526a702149a94fb18b6e3ec29a9c0d1015109b6136859ca6a349a405c534f80760f1484d534d87aa020a9a5c41701714d262ef845e8dc703c4371534781d603229a2c2d306250a0638b831284ef09dc2ca8280a6870b2c08c534182c61cda99fd25b0fc54cf629d8212a4b7059492d533b8a92084a99cc3d307614cde0bd9328a66b230c103533381da107405c50c3a1860772998c0ed01714cbe07680b6a65b105c230532b81ba0fec0545329810e02a2993c24101054c9638b86cea64715cc2d685f6a6430f541d8531f8db60772072c3f90729023e04780e50171) (q (ReplayFast.packedGroup 6 0x2e1414d907388a2168c2f44b9f8b4628122a9c5d12801100ea8b935a880313c429141018b72154c08087cd0ee61f1c7d287c90e661f2c02f879f1f32189495d91d723123ecc1c990730c06155c3b389cf0e860d7c15e840324924d6c4169133030a05dc2008b85173e13e42b3852317e7111c5d1440188024afc27c8bf2a57f2f042b38bc4a26725c44bf899d07ce159ca8985a31345100e4938a79150e139427c844107ce4dd42018523031a4e8a839d189073a475c2ab82050b7250f43238645060612c425a913305da41cc08f92bf009e014c25688d2a57f46248eb83dd26fe412ca8652bb948a538c49d455380be3e641af86250897539481241018c2e0c1c02f879f1f320d7c31282bd0f961f243a587050e161ccc96182fb05f24edc3248145041208842ab84b9096a543c4c589272042174c9ad820b0a6625c4080899d03e6154ca0182db12fe0e944d1925d09f20f9c2254b9988824afa02fc79f06be189430a94fb2a2a0d2c02f8b991202169c27191fb09f2240a5ccc6150c4a0fac95d84eb17314aee1f594fb0696545431284e12932092c47c45f98bae17e25ccc35f2771017ea7d8345069618543cf835f0c4a017c5cc84e125765184a7b95190b06169c81291d70f96155c2b38919139e5162a8cc4e109fa47eaa7bc92f0b4e47ec27c8930a8c325b42d391fb09f225ea95dc4eb173318543cf835f0c4a0af45cc85a709c6435c8fd87b509e23dec7c890250b1653dc1974b99a576017ca7d834b0c4a51844b682af040a28ec9358b98a8c33ecc95d5459905a25aa9dcd49909b2161ca3052bba9f60d2c1a2892f07d61894a4c824b1225457e81083a30aae457c2394b99848a526202fc62506be1e7c30a949f00be1f2439987cb0ece138c27085a10b8a53ec1a2834b2a32458c497479f9f320d7c31282bd0cc651642ef805f0f921f1c382870b0e6641fc961951b060e185c95d93b705f619242ab855f0aba05149dc85ff143e16e481085330a622e640f983a105b603f492e90d1019e114c2408469181e1e7aa8dc35f28b2017c3e38fa51f32546ca8e8a1f295e2652a8ed51b28b20d7c30a93af2a2a0d2c483551b9f3254744ca816b1f32546ca8ec62506be516402f87cb0ece171430a93af0b42527c1a584e1126a546692282450b365262225c44b086d4b0e0248047060149168eb92c314750e7e2398477073e49129dcc7c71f4a4ee2a2cd51929f60d2c4c8951929f60d141a595150c2a18944838935055e247c125945926b61f1c0b4907f213a25a486084e12932166c51d542b8b4e50aaa8ccf992a31546e9ad8a94aa332654a718a94aa2f05a484e5515869253eaa89c6630ba6092c3b455118c2e4eda204c1f9277910062e2835f057a168c22885e50aae14c41c98409080216349708181065d543e3e38fa506be4ee2850c20521424622a86c2511475542e0e9845109ca148a564c451159154261ed847aaa0f52047e05505857a0cbc3c682491379491608f8082a48716cc157859b0b2e0fc413e924327c509e62d982af04ee4e2413c924527c5540e0b5890eaa0312d428f54ff879e43521e8c4ab0c7a0f42a7ec3d108f153ee312861529a553e62b3898ea9ef05a426d54f3849253ca27fc5d109fe1a0aa72c5d329c9534e15e835f274619a4a699160a9eb53b41c254f38b8a4b82a78c343148953bea0283b2a9db01e403b8320a9d70d1c49354e984d209c42ce54e783023172a72c5d1150d538e0b5935aa9c30dc41be54df9fe20e12a6ec5d70aa1536e8ad8550a6b7174c9ad54d99a8a06446b6521d85364872976c24f25d9535e31e84aaa9ab0d2c4a3521f860e487aa34d46928954fa61258347014a0a6c193909127d145869d19160a9a71ed42c58f9115dd3e3e2ac820b1f1d53460b59150a99f08148c4841d04ed53361c99374a99744e469184d51a4915362eb863d0ace1532a64c10d0275531e2d985f6a98b530419354c3869246fca60c7070cdd52062eb94808b7b16f433a53af8b8a4ebaa03c5db0c72501aa5fc5a10ccd4786123829b23c152f679c8dff05ee3afaa5dc077056952e6163816d067152de0b081dea96b031467f54b3869e511216cc2d90f7551661b49458a9630c1c9fa52bba576017aa57c347276552661af82bd09b213742788169293219faa56c24925c123ce11c938911e552ae105871d0e160be2a54c02b02e145961f385e522ca10da9f3d3e70eb1529ea0e82f1284548267d2907f24120c9aa52c5590f1a42fc41654a3869e45827bac2471ee952869259397085152062d69480a93f17148bd549d8a0e5082a4dcfed0b2a19c2a00c3e7280152667d3832ea92f49cc2575495846a0852a49c20b284552462ac853ea91f187c846548d86c21e82a45c0912661454e2819152a4930d8c2e9824b2491522604f8170a90f0a6c2f35485a49a165c9b45483836233fa95dc7c71f4a4aeaa40c5670bed51fe1578380a8fb166413e547b8b5a14c29e9d3d127a61362a3cc5d10a0a19eaa3bc5b304f941362e5904ca8eb0fac9b4547386c203146865455868a5152307c2bb0c1e29f2943c231250d51c61b093baa8df039c064546797322ee42218be4959b519c566546da6d2165ca25546b9e3a3c943218eeea8d3165ca2f546795ce110c56a54658a0e4222a31c63b0c25505e31d850726d2136c1f89416a8c3) (ReplayFast.packedGroup 6 0x2f343c48503025e14246ee426596da287496e8a93048e0dbc5f58b2d18be07cc4c98353275e2fa45cb8f870b5602945f1829b04ca4e9c3764c5fa5ba0ccc4c9816d02de2db450e9551172e4f940528c5f069a2ba482f82e498bf2cb4aaa8c7318be476c61f9553025e0bd48cf8bcd18ce47dc10a4c5f98e6317c1768c2f05a62ba2aaacab106ea554a82fd2dd02da2ac45b68a1d13262e5c05293e502de0dd4aa9835320bd554e62a8c3f0352033460e5551a5ba0ccca8a554daa9a2eda9d7c3531ffe2fa296ed5511ffe4ba496e8b2d1326490c5b68a1d172e4f940528c77069a2ba43698a9317be085c9d7555193262db450e8be906a6490c786554d9eea2f7a96ecb2d25ba2fac9218bcd0f12140ca42c12f0a12379a96ec99324862db450e92dd0bb249345e68b2d0f1204bc8ce8be906a6376296ed54d25ba2ba48ce8be915262f8c9218b6d143a52145db84e1243a41648e7554d965a2db450e8be315260a6c9218bcd0f1204bc6e4911f196a03145db52dd93262db450e919d17d20d4c9218fed0b324934596878925ba2f32a5acddf0352341a881cbdf042e440a9d7c20b18d140362e6900ca4872a4c1b38b2ca1530e747424b6d96da417e7cc8be8a03f176482f4b6d96da2ba44c98351165a186480f8be32a9a4ebc5f5836f1f762a4c06694b5176d407e8548beb0bb2407c9e79242a1532edc4c98b2d16da2ba47d087cb0f8e273c83f8f4b172e4f3c2eb8a9317be42a44164f4b89d2169c7a5554f9f1a2fa2aa6c36715254e9e7bd92459f422eda5b6cf8d22ee2db45f48be30b42093c1b78a93165a2fac2e990550f961d9c9224b6da74e23642d988d72a9a2db29d3c5d917d6175c5ef8627176e2a4c28280c524261f2c4e78b2d04164e9c416554da2ee4f549fb53a78ba6484c3e585570df60db414a824723ae2872391c62b16591826306860906c61c8c8015161a74645849d38668aa970d7459651c58e0e112a3cac5c90b42199c3de86fb05361e548e2903299bf337c0e08daeaa9333f46eb81a91ca1551e02481e296db2db49fb5545825e54e2a68c34b29a140163119004aa87173c29f5541848e05ac1a3832a83ab07540eb930aaa7f05ac19651418c424502a9ec26b25fd2db65b69176aa7703dc23050138df6404a68ec4b51a3954e60628cc0a2d7074c8b5553786d6292aa9acf7b20a92c4e02f8b12aa6705340ee9097061954c61a389e2aa5f017c4a7552d89fa483aa94c62913110cae1b0832a9d9f0d8c83a4ead8696264a681cecf1a060a2475654d394aa0d7c53354a181de4942305c2471f01162e83a867f0b16182aa11c7cb241d4f9e9f38490a7970d7c59652fb8b8a41d28d4c247232f0a6c8d4514f84920d249e550f1825e1c6a81ac4fb088e429a5b7c62b29a52db619a91971c0a07e482045ef8bde16725b1d139229d2d5631085a10ab245625a4c5a128464bec33347278bb218cc81a45638e4e158a531d48f08a211924adc1af1a45225e04b90f0912b171428186290cf51a7e5aa8b632a522dbc44a8b6d0b42256c27381d309f6111c34f852316921dc43b390a9257d22565b1889509d654b45a4489596aa54bc5a485b107d64274a508b6312b654a45b784e703a6225444b953119c203145315531a33e41c4843808302b6058c23b552f96c654b65aa84fb0d3f2d8c220952916de169c4ad90a70d3e1db2a95c09702e154a67c38b6d09da2d8c4ad81d31ffe2d2427284511cea3d748389384a5571714955908ca2470abca3b50358b5a15cc991911d224617d481a8656a4c3489c9304fc78a0a3f1a993c3e1264d549e69281a91c01549627a86292119548e34e866693df187c33d469f89c61d0483f93750d3e47041c989ee957f131425549ef93de462455f55218462547e0f6820e84371d2c21e41e38436078aa8ec139026618dc94f551b82b6163aa8cc6c1023134de05e80bf27ca358457a802500ee048469b5515a1ba455c7f49094aa2702f49f282550679543e01280770241040e081920c8c971d9c38f44818902192a9fec0fd24b923ce15588f28623061c9fe4023845a0c4200dc023003517e62d685f889ff18a427f504d8c4e413293ac3e324e954362d885f6a983159c8104e73a982464262dca8d15360e9c5434c37986e39cc6a5819518b542fe2a990bf292552ae15e94ab0aa554162cb84d8aa0704bc5d652c584964b12a20c63928811b560e9816b09f61e3436a8fbca98716a4a6154fb868228c28c9c07f232553de0f68216a9cb17649f154e3846e0e122c4c0df0b11537698982af25fd52be1ae832ea9330af41ae81a1065d518606284fb19c516d62da943ca8b30abc9c4d189040a28ec9c4879704a24d2c9f145358ace14d2a00c07708c14ee62209374a76f13ec8aa52c38e0e154a8c8c2bd06ba464295fc5c7088e1792899c35b148d43b62ed854f288208241d28295087641f681d86fc9fd73fac607c1590f3f4a7c0994553857a43b2225c24b064d04062d1907c80bf017c7cc835f0c4a112c1af805f1f3204043e38fa52a0a05a484e835f00be3e6408087c71f4a54143e5879f0cc6540c12494af124e174c4b8874b12fe303c27c855308820f9c2d68527086e26741d2856714a6537280ec4512039303ea72876708be44cc6078a7917460a6c2d292bb888e17a2607c5530882303a899ca87178a))))) (q (q (q (ReplayFast.packedGroup 6 0x9ac852557786d624faabac01f024155ce1a5892aaae3033c064556f8786426a08dc11b0d7a4c7aab6c6a70d6205d4994556b82e603fc92e5569890a12ea3a8c3cb08ae1d4425d556787fa4d4aab2c94500be255aab1c0ed2ab1558649c892b00be24b2aafc6b5014d4ff609f93fca72b0f049ca555d95762b6c1a489c6a4430554910555b81ea55660b181deaaaf135423b555581da077aaa9d3b5095955460ad81de907b0bdc41e554f82be4c72aa6c4192739552e07381deaa83021c06d80a6aa6b012411086a6a9f7155c32b54c58bce40c462f54c184925312a55cb7b15f62b1c1a5893c96f752ac1a8834316f552ae4d5834512c543368668b7b29f62beaa51d45f122144ce8998ac6a92f2d0455b8345161127dea2f8a3112220d2c4fb545fa8be2dec1a98962a8bf0d241a389aaa6334c6405b50cda19a0d3c1a48ac6a8730a240e654358c863fe2a19c2bb068a0b5a980d301011d50b62ca85990bed4fa69f48d4f031e30e29f4c18b27d150a625584ad09e20e949f550b387be42ca9f5d0ab207241329f4c19518b94f7673a8f5d0a2a3daa9e9ce751eca14747ae53cb9dbe4ef674a825d191d4ebe40a834d10d94e9e2dc85690a654d9628d85191eb14d362628654a5cf169c30a855925ea43022bfc57d0afe020a7adc171004e4f4a7a6cf5b1a4210c47a652dd9a3610d47a34b558c2a2d5296bcf611ea210c46924e058c763812926cc8f1c7e49260bd8d8a93df17444f752478bb618e4a145129a25239e2922c1a91cce10c473551838ad650b2851c35118bd182e2d4860aa01700b41d84c8d8b7207ec9de4ba197423232702c04f00a612ba646cc8d09fa14145da4c8d97ce2fe627d8bc697ef18449f54a539e6216e42b48a5297432e842788b570a022d7c5e1c63b22e242142cb945f280a460c1d9807f07aa402a5d0c36f174213c48074ba1974214045ab4ba1a89e2d7a5cbc36d26c92dc605c80bf0b664c4a59bc2df23ed2bc6029934c953b53b41bd4a2786d60db452a49a1934209940e98a27174243748518b71099226845788bf7172e0dbc5e18a9d227203146878367166d2e5e5fc8b97191a2a725fbca27174209942738fff17ed32365fc8af102d22cdc8f4936517852bc6513909d1741289e8518b7104ca289c2648c8d1341289e5788a27248a381405289a0a48b2bc41f993e52872137a702d245192d32360e98af1144e2684052826509ca0fcc5e1845f0882323457a8e6a95e30fcc8518b7104ca49147029177166e26842728fbb2972074c9238af109923984785933125ce32140c98d7c95e3428c5b889a122ee2bc478483510b7a2fda923c3671539320e7848c83032635ea702cf8d166e0d6492290a316e2093c1f9826517ee169c271836f17f247a48fd861915e216e49fb82051c09491613284fb17852eae1148baaa48741849ee8294a38f517c2cb924ca1e30af4878471b818a1c6a8c1c63b2197525ca4e50a3a1462a72862c44109c63d72851cbc304ca2cdc36a89a0a01b0d1c8c14f93a18a13022d5c5cf0b55319e2e9867c97d308f415a4be38b52528a337c5a906a619ba5b3c16b16cd2e5e1b58b3696cf0d2c7c94a93830e31da50ec0c92236471a4c9c1a31a212366515838284cb09945b3954b152640345f188d917d2264c1328b67214628747ff8b9718ce4fa2851c8d92a9d403646c8f8717d123664c9826516ce0d2c39188d9143a16a454995410d361f0433684e109d2505c8654c738aae3dc25e6c6070cd12ede09790b695d318b480648d995262edc4c9826516ce0d2c0b5947106562ba434d87c111b12ede3918c732076160c2c285a117c6176454993a527c62edc5e6843f0a02428a8a7c3f12865425e283863b28693ab62d4914e97d718bca554101853604025efc7b50cd90cae125832a965b425c0ee47238e46169c5cb85a9143a3ecc5748a9304ca2d9c1a282bb0e46169c5cb8b2d17c62fac924862729822f7a391c26516ce3ab439151dbaa6a1ed2391cbeb04ca2d9c9e58beb0e4617445db472397d609945b3867d23b61ed47bd87232049476e1328b670492287453e91db15d119f633e92430c0e491a921d0250c0219f2596cbeb165a17142d0826516ce0d7c31590250f8e3e9483f85ff15d2467450e91db932609945b3834b11b146761a493b2a2070d7c3f04c7384ca2d9c6398be91d5a2a4c390826516ce154c59650cba2ae2e5a639c99318e61c841328b671f1a2874124834724860c9a639c26516ce319e15e8b2c98bf16843344b6d8c564b5a46cc66d09d23ecc5cb48d78c0e0cb21c7c5550a9e0e3c9e145ab86b6154c10590cb051d15462d093ba84cb236446b8b6d143a490c132929b15262cb42a88beb06de467419c8be9057e2ba462f834f220515465b68a1d15262cb4aa68a9316da287492185ab0f961bec6398ae9057e47dc9eb8c6704ca0afc19e82550b32165446b88d92536159c299853100c215441c6803120bf04740884c738b561f2c639905f052e520282fc5ad0ace1bc45b68a1d1526091c7c3853317d207cc2d4834f04c531ce54985ab0f961bec5b68a1d2486319e5f1921d176d317e94d83390676184416385950b32095474292df071a00c2376c2c504a60cfa2d5d2451659099696e8a93165a0dbc5f5833316da28741328bb71eea47dc5ef4265a5ba0dbc5f58265165a) (ReplayFast.packedGroup 6 0xd2422690db056e01c42e4829b0a6a1e447d2907f0dde154c196866d04ce060c3f54535802a436c308831929f6179a038c033069201c4225444d80660d24225844d0f2214d4038c59f06b6154c34d87c100e219a22cfc5ad110514d62e4829b0a6911360198fa520fe154c33486151111112e00a8041008614e495191890b3e210c40e844d00660d2441d910700660d2433684e310910fde270958083b70104021859f0a7101d6270866c80e3010402185370aae14e42d680330c0e185422589a10e3e15a44e78883105a238201fd0fd002900ce00a90fd006616d495188b310a22274125888b007e154c38f86f1281220cc0388e55102901c62da8033281220cc428829b2b1a239a01fc5b5113a00cc01e804104ee20cc1a38814806700540198043231100ce14b85b5254622cc4288015106643f444e888b102a091c1a38e552122154a00bc0171a4d005600a8041008614da00ac033002a41bcac68019008601cc03a8581230e4f142c88e84802f3cf41468ec2802b19841fb82b9006601c400b813306de0d640ed801500de0324ac685b500ea119c01f8851108a212441f86190b42111c1a28df722a206d468d403f80de01d4ac6846700660fdc1b781db007a010cac7803f0cc216d445987d3111d0fde019836f03b619842da888b1076201c43841db915600fe406958d118200fc22888bc807f20341fb8829007e0a5ca04403f80de01d4ac683f308c6198401f80410086076c7488d8105aa3c3a0edc80d0b6a231c330958d00de01d41f98463106a1e4483f81da906b2034422958d118217242da88c70b4e17a21fbc80d108a563446085c90b6a231c2d386610c32197c037807507e6118c01e804300e60964123834f05360ad46368ed9180e0ffc1fb9046901b01bc03a958d07e6118c01e804100e620344268443106a0ad49e5881c906b5634406884d0886171c2da88510b4e01bc03a83f308c6198441c81db0f7a1d9c41a85e49073010c79f41db8b4e1864334866707fe076a41ac0410086155ca0f480dab1a203441a844111a920d6ac6806f00ea0fcc231801501924d72406c06f00ea56341f98463002a03240208443101a0314674480d807e362c33082d51e35076e01f803d008230cc16a8c6080671984ac685b5006601bc03a885511ea23ac46585c90c32168446e8467088e076c45b90d70f7a1d9c40685e883b716d401988f50b4221542e4803d0082010c21284e1297e1ef43b385e9052e0a6c41a85bf03b520ae30c94be901b00cc42a82970536502441a48078b4251c23e9c5a10e470d6c9dd4661802a01bc064885f2b1a218c41c807508ce4d8c42d45ab849616aa226c24b049220720f1ce8118e2098476940338b6a00cc22688e703c6198414b829b0e451e5e0bd8e228cc300cc330918710651986019844d11ce078c2e9866100de00f4021807304b2091c2d282b51db631c4604853525461e4445983f71f011c8ea0488328a6b0104021943d0a6e167c9ed444d8a6a113401e87230f2e097463e4797889a14d43cb8723807a010412145359f0e00cc01f80410a6a21b41768bef11160c6444e805f11dd14d60198535089a0b2c9d7453583c6113412385df00661c8c7c395990a6a238c01988ef0c3e21b42e9888b2afa0da415c93de8f2f010474547239f0e078c22682470ba600cc87e888b25c22272226c0331f0e00f402087971065078e01985b510a1076ea13842683b30d8c633403383b200cc3da8f7b2546210c82a887480670764ac084e1006616842e28041297e18640ed87cb0ece3ec402080431086215c29b91890aae521c41341db808600fc0ec80332b021384a5f8615115e1ce4300908d09e243740f1952511450766ac084e1006616842ef806f007a0104021807507e611a40ed845103b23a54647844d0f7a46bc86b866d10ce09848c48830889b00cc0ed8451008601042e285a1089907660ed80330b8a1c8ca92803f00861ce40ec472388a2168402080430f9611363b395890bc9076eac084e10066168433c803f0086076c3918739100e078c3e3907f1e9619b442f8353231220aa0f1c8cf0c5200cc281908c83b72124ac084e100661854a5f87b51ef6415443e41d9908e415443d4033ab1a00cc43186191156235486b87b51ef6213482a88828067563401989a10c2a22ac46a90d70f6a3decac888c080670b2cac6884d0fa622ac2d3803f007a00cc00c8041008601cc39c820f1106234482a87c70f9a41fc3b9847b08f2235440684e1096213d4290866d21be06240c681db03b20d4c2268c2b03c630b2875c5d72305319e1258c6691570104ac68fb1115519f61a4867c915f4a8c45748678c2a186443345358b5a14d2410c03f008243ac41045358082010c29a559fa11a567680c94bea2f717141b5917a8b173e447bd84fd06ca162aacdc5c50bcd461e0208043230d5666021820111cd4ff602393fcab2f18d4acac56b0ca90b5e18382b905ad44860239120ab27564480c91aeab2313e44f7558f89d61092951c06f007a010c03a84eb07d64a8c212558d8082010cac5c5ad0a7156262ab8536ab0f16843365585837a06d46d9558399c606e46575581807e010c23d52359c1248d46d4557f985e350c0ba8d38aafb222c436830711dd53062d494c08e9f4d4c218874eaaf754bc4d3557792be187cabb867eaaf3)) (q (ReplayFast.packedGroup 6 0x20c2616c5930b2e104498993308d734cac1fd86b8982f1844a8a90210c9a4252603c363246d2fbe1be823705c92fae31a85690cad2d4e64282611d1916be2d785fa96934c4c05d4af187c211a253ec29b221d27a61ce811d00610fa61f4839091ef048447ac02b040d23c61b7910091df0dbc8ee92b691d716848f3952491d318cc32c48e78ae6475a471cc491922121464548e1812205c246ec503025e414c46e48df81de0ad2445c369111523762818fb491b7194c1c2432b86960caa46bd1af215a14a246ac2d12531234e10a8217010200bc1d94015802a42ca2bfc0150afd234600a9096919f00548a748cd802a2bc2465c0151eb51c9e00a8726873f00541cf48c9802a3dda463c0152085231600a93cc9183005485c48bf802a4dfa45ec01526f922ee00a90b0917300547d748b7802a4b0245ac015207d22ce00a904a9163005485748af802a4112456c015208122ae00a903c915300547e74031802a00c2041c015010522661ba8899114f288430885730cad222e105888a914700d4450c25f202122661ba8898913f097c12d8c16913b27a4506834b1205226644c889b8ae6197244cc46f0401224e13e8251049e05c2448cc7d04ba3a2a447d4d306d20d8c582488b95d240e427f4889842a468411a865c9107176c109487d802a0f7c803487ba0a207040d78db490ef051424284310ea121d61ae90f08b13168c2c4487186ce47fa3f5c5a90fd51bbe0b186ee90df012c9ca460b8cbe182a436c0392a8d1fce04e87f28307110c0c148678c3250ca431c15503bd0e3e2cb838e90bf186485146098ba6182242ec6151691216e1ad8bea801f04fc00747d981fe1f6242cc2bf05c9215e2838e0490ab0abc9e448518c7243b2426c09f1fb921263149152908f185c920484588fa49b2421c65f285520fe30c94549077168ca0c4115802a0f8c11f90bc801f03f408a400587f64e4435980a9000a003c00c483984de4e3a41ac8351cc639dc0e38ce4906b20d479d81af1a4920d60d981b11a2520ce1a9834f127920c683f8fa5057629f42c383269053476c860481b86964642195c16b065520366ff8d23035239d23fcc4c508ed15362a688df119a1fe447b806900ce077c40d81d309ce20323fcc54d0ff23ffc45c47f98a9a233446f84410ff2139440d48278a124372406c04d10192076034806703bd20364188ce0901306bc0e08dac8ff3013441c454d90122074414854d10ba18643fc87c720fe435c41088a08ff313f490a88788a9b207441388090a9a139c41087f88a9b209c40484f910522074026880d0a1220e42a6882110b1153622384f900a62084456854d115242ac3e3907f23821fe2414c81d106620242718829009a20d4220883990623462419c82910122074419883591261ee43ff4833901213e44148053009a20cc28492d690672084448887700be2094458483180a63d742188f4e9053202440e806900ce014c0268829106622840ef87f909ce074c4188e6708623382419c2bf1012207402784e30b4e209c27e88330a1222ec6fe812f10f120ce30988790c3a18dc1b591fb0c2a2312418c06900ce01340278df31a3206a40ef8e6a904f207440484e300d2019c029804d009e11046f98d1903be491240ec809103a3e5c46484f9104e0afc41488b508820f9c429836d018a1d3430e86129053019c00e85b7286e3ecc05b482790123e5c46484f900a6227c446805f11e2221c47288251192014c027850911a604bc1d38dec903b20747cb88f11012209c010806b105223a42b9803d0bfa0abc1034829809a111c68d80c510a5207640e88279f2e232240ec8092b221f24399870b09f2187c320806900a6013c0358f9710de185c40e8827095a18f4446832111ca0dac18395110572192417c853d1dee145c77c48278c2e12c4324830711192076320806900a60134036850911a6134425a8f48901322fc40e850910422094132861f28f21f1c83f882504ca229c4048f9711b6185427490c0904b014c02784c50c6e12b2411c14f029a1922410c3eb20f520762828053009a4b5a40ac1af035632fa406c053009a3d323f9c01504a64dea3f5c2490692235c33447d982fa497a3e9c497234d1ede0ab81330272128c94f4799a0761e622b7c56f1ff91dee12f81812a811c1e00a8fb68de3005499340ad81b2063c05646efa0e21342371c0352ad90e5e1c483bd072d19869a586e308e916d63e187a48b3f03640708c8e8a6b18dc86c444d80f601e42c0444b8c46171c1d3855907ef14fc3bd8436865b171c3b3874b08864592133c7330e161894183951105f2155ca03418387ce171c21b407380e62fb427289aa80e7138c274899680e318dc9a6406f9aea061c63e404385860baa020c45108862d4a01fc015010642c411f8656807b16b42b985328067005402790d2803300ec1fd83c5227d005601f801500de00f400c8041008601cc038883f0a724a8c29b91890b5a083c438888f104a0ad444c829b0066226c2b487f30d3e02941058c64806700fc038883f008600548c48825008214e42d688990536172429b8557006618541fb903280e3005402191890082010c29c844b006601c49518823104e060c41881db06961f620edc5530e0e3dfa0c1c823057a010402185370aae00fc019865f104215a43db407183b6112c1258033002a) (q (ReplayFast.packedGroup 6 0x6840d581ad1c71353611f91fa9a8335042f18d4c99630b44822404580920114658529980a208c404150138b92404a94bccf71c4606d46e7528f9c9e33dc0d48dcea4db393c0d08dcea08f21ec6898e63035237a228ac515208d1b4601b86d09feb08b47fa52379b3e06ac71a4489891239b2070c0e1246d1ae61e286b8a4c31b0435a9336a0a3013482847f18f2e1fc40d781ab195929661ae8a58861f0bd41874f63a4c23d8c1e18f46a4c30f341df8f52a4bf06d46e5423d846e08f41765241a4823372922ce1119ca06d46da52419012396a244cd1b035237da1d4c489075148de0698d1a8237051c08d523387c6134290cc51b1dbd48362d08615298947fe1ee838d0ad20eca870c1431a653d0e7a18f511a4a3c8c7b08d93192e0e2487051fd9c7e39b40d08df6918b176c04f88c4a08b052494b8312854747f41514a6d8bbe29b48228a70a3f716049238082a3cf0c8c1aa4c439886097c6ed51dd8352367265bc045196d476e07e8130a3a7380c0d48d26a30f06c40d48d308077012cab7400980760c4c38887150d5e002484d4ff5879e3fd2650c28705163282234c0f108d11d4e3a987d507be11e289fc4a102753b1e01d913e97df0c545f74ea5878a0e2435c4e9d85c2184a6afc26f1abd3a6674e8e99045608747524e999d3a3a641108ec69d3b087c11682291d39454e753821d1d9143ce0f38ff0a1c30f140c980850d7142ce1688354872f49f41cb501daaf625827c1c15911993cfe116942e9d2308949a24c89a64a0c3246ec62911b91fd61b695368f471fd40c687a29707268422884471705224631e84ac8feb43ccabf47f19b3638240d48cca8f2f1e5c0dd81a5036e32ba3cbd2350346068465a46a58b1a42cc0d081a7197d16362c690b32b0516366618d970386383a1ffd261014d0fe61ff858d192a0fe4644458d87f60ff47a043ff9e7e323c1ff8f5c8acb33dc2188edc87174b5c219842f1a2d090e11282291d0100161e2800483c7078c121889085f31e5c638429980be269214ac979105a246a009c2bf002607967cc896082070e4c9dc4013857e004c4ac408d873600c2009c2bf127e16344b191190f961d9c48b901d12ba004c2ab85670e1a1a7a009c2bf058216344b1910f127e44643e58767122e40744ae85ad1d22174c3e4870b139e1bec315865f0fe21fd430882b721c2475c9ab869f11fe07cc293820b105a41342d4824703ca3e0c18082f9051e0a541e1838b0f56050c14c808d0aca1a940098615020540762e985a122a6155c81091d712a6407447f515394fa4b2447f8fb312a5163615f895512b224fc160858d22e21a7c10b8917041613ec760458d857e163428389568b1b0afc49f82c308fa04ec09782bf12aa2564279847d22a624fc88782c10c220adc700868b122e086c34f93b1074a16328c1d40f0d3d086e1058501074e086a8a9c917057e24fc88782c122a6176c34f9165842e46c28a9c6110d1d33b61058ceca2a31e4c95f514f89d620828a0c35d12a1443e887913386c20d7448a510f857e24fc1b38916a20f39d40cc8c5ca1fb39d40bf8d4e979b0d2412485a9179a0c9a878c559228140a64559028a1db058407a86f09eb716e42ce467d849219f25b6cf911ef60af41af8b6c8e1b474c82a458d818a04bc10d8209281e3d6c2aa421b818a175483092430e1a163410d4015809a005286fc14301fa0b4408c50db801a029a0f4c1e9040d03961c480e49fab00dc7ea50d98332559a869c0e726060ec285ec0f107b24cb2307c65f0c1d08d60308235191542e60638307134142ce0d19584a16301f4a5d50af9a7638240c38c4c8593009c16450ad83de084a851c4411411425e27686710b261372591c62b0c4e18a4591503d88a240f258ac35b06c62c52848c29b0b55414e0bd81751a8941460748082a0973944780851d1dfd0b2601282c8a093014411a8082a07311b49674ed988ca4bea746c5c90b8e170c5404b539afa3c2c64281931afa3c2c7468b5320711d36062874c95272a4c62b8e5303263512549ca9303123b62823d28f1ec14116548844314fd410e228844112f541064c88969088625da596c22d029a2cb4189503f86d2245a3bbd0910eed40f62218a06a0730b5447d4e8980f6020415a4abf8c6e2afa723ce8904863b92673c04124322d92020c041168e111c5a14c1d9c4638fc2f18e46913f33dc44f8ce704ba307228ac5150a263d625b5c36b06da28ca598d03916d62cc41ad8a96a07340e45308369160140e61b1835f14a12c261b0836d1611401e535836b14913ff631582f8976313ec27b8bb08a9713f42a54fdd899e020a7e7c029005e095a7e5c36d14693ede22892329f5f18641a28b6e9f3f13f497d4a93952635b27c5c3ef07e200c27bbca2b1bd13d6e1eb83b1005200b4066813b19813d3606680cb004e01e41074f4b845243227a4c3ef119d3c3e7c591029df3188c80a8733241a14fc23f86449def173ca2d4b3b96762c542288b309db335140c68c309d870c1c31286489d2b083c11982350cad3a46824820e9cd720b40324e679bee0fec6244e05847609041744dedab3a54926c0d50908ed346626282648b97172c2e28f9e99d344cc1af83691469322e17282c1041d31b607e925e98cf4c4c9a84c65806a036c84d4c61828a0f04ab44c338a4e0e9c7e54831868a) (ReplayFast.packedGroup 6 0x117c1fc81e313f627e44eb89ff043626ca6aed4b51cb115ee6a8841f03d611bc319868f0b22184c170c57b0a720b848ae4d518c66195c18c81eb258e04da20fc1eb083e1a2c09b81eb020e16e4426441f8c661a3c2c88d4283d74b3c92581ea87b735446ae41e983d216720f5c13709aa4d440f58fe3259e04dc1ed86890d1646b420f43db83d604dc988847b07b649ec823535183d604dc7f19251259d4d367f1911aa59f4b3c0f59156a68b474c73c52cf83d63f8c09b86ef0bbe4c9498884d52236410682093e9259d4c9e62e8e7507fa39b297dcfcd23a64a3c2f18488a5eb06446ba52a3832e3962945c0d301b2309293fc2f51bdd07ae09b81eb0c66177c93f81eb07be177c9568466a4ff1a2c1b784d508f6117c20a9450a3bb184c19988e09837037407180d7183507ae0f5813723ba135431992630d1611ec295884ca3bb04dc98891dd03d6194c26781df01e60df2924c2c5006107ae31981370cae0c64309926303d60dbc89d41eb826e07ac98891dda272411a10dc367043546b69e7935ea08339d464a8f5d208236420f5c633026e058caaa81eb23ba1a3c26a927e83d718cc8d681eaa3bb18cc8d6c3750cad43f658b80c514a107ae09b863309aa195c1bc847b0d1e498c2c8816303be467ca458067063207ac8d64e7d9ca236d417a8e4a9ba30f8c2c0823b1f6137060b981891c5d356e09f81491bad354673e8d5b059e35426a9d54f08de10926a6c12f229104de84e81369a73353469c93449a9b43f47084cf988d6109a679c17b02fa31f2677c5bf04f933762f18f3c999b0bdc17a8ef491eb37a46e282f11bad236e66e88db0346477246dcccd034232e2467ccb919f20bd4677446988d2367466681c11c6511a623492a3197111a60dd81b51bc105e60778d4c826f04dc46784690bbe4c9475992f4826f233c0bc84691fc611b43d1808f0172009409b9244919f1bbc234c17908da177c31984cd099e117c23488cf1d66236c7f391a70bc1236e1c28653234e4cb2467c7a325f60e14329932688d3177c22f81df01e603b407391a708d23acc2f0cd1b1c7e06d46fb446988d20dbc2ef845f249a01040b58e2f1a7e064c62944698bbe117c837922906fa4a2c93a8c1d249232620bcc5df02f24c947f184dd0dde37020bcc5df0c66133c0bc84dd1ba2117c75983f1234e0dbc06691fd07de077c1bb837500ce03b46178cf30cae233c47a9137277a354c47d4179899e133431985e102f20c4426e85931a8505e62ef846925f6236c0bc45e1899e18cc33984dd1ba2077c2c9859b07de469c1bb836f2472019c076827d119e44dc2ef845f252e178492652f5a34e47f20bccfcd183a05e49814dc19b82164c2cb8f9525ea312e62591071cb14d1679081771c854cde89b82df0c2500fe077803ea65b3f3460e81a123fa49b42f18e02a64f3f3460e817702e635d28a6d14d1c2236d40db8e62993331c464c85e3191d45368a68e3b035636928a6c1a52299362e6c58d64a64b0f7c8c984d09b1736542f18d8aa637068c6894dd19ba21a3a97aceb31cda4bd471f53039eba3b8c2f18f6ca5f703bc194803ea5eb068c68d5245a48a4bd497d4dd18b2e137247acdd1047623d297dccd50352369297ac1a303423302970c0e9007d382e47e882d11f133766d68cdd036a382a967ceb3091149b69368e22a58339b46c581731c7d497e92f8e4ea54706dc685528b9d6629b4020816b06c238ea92fcd6502e6388a7e6cfcd1c9d34e60c5819102f234e2715d17d1c3d31e66d881c119c1313e72d8dad036e382a05dc0910175312e6278c4b18f205d47154c4f82ee06446274ca78aaa4ec40f78fc898433084653441f88f6107ca28408d915602346b3523584aa00c28d6c53322ba184a87bc8bf05cd42b655c8451157939f66ae82d505a239f2820c1871d6532de0238cb69107079c4414ff782ca0c823d1c7a321ed3e2687783b09de30d0c1a88b069a5f02049454c4b831e05e46254c4f831a313a622cc45030e34ba775c935132a0d144ac4ee9934e257c1a289389d8b238426e4d718dc209da6a4c14d1fed350e23786e10a71316613582730b391b860af8fef0dc2184a62ac01d02e130d69ac80b8985f164c8d64c298b2251f2188cc2f18aa0c4461481991a9130be617818d0312064461a4c2f9ae2062c0c78c2e8623065c1888c5898ab31541888d429d67177c8209043088e259273fc3d5076d387e0af9136885316fc2144c21830e062c6104d5d9cfe3b141698d5c83d709dc30981eb0b720e74018809d04f9292e525845114a133ce70f925f19e53a862238b1a9d0f2cbc2238b1c9ba34c6c30942759ba23ba417b8ea084db09d41364d6f960a2cf4559947114a92e0e5c182649acf0e440184d539aa6359c6b782d31d0d354e6b382d1059e354a5cfc5a10b4a2e7a751c5a125ea3a0a74cc1472ad53a0e30c8c5e9acf3a0c6b382d51dd508ce11990ac9ba706ac0d48d0a996f012c65b4dc19f121372564c5df159a111c5644c2b8432085474c4039806e00e401a8c2a8f530f543d449c5892615523f8c7f11de2378417a8eb28fe31fc46e982f11b811fc617982f71d451e5e3f887968bc317840208a6d053640f45029471138947ee74490b109a1351e0db8e06808b011c0224809997220246f04797a46a1e5c66181c11b2d35066a08d46a08b)))) (q (q (ReplayFast.packedGroup 6 0x6446a052e1a34624dc4d1834512b9397e0789250998b2e1c66247f588a21fd2584c367161131a663492e09cb74fa472f85170a32396aa04c1ab035e32ea52cca59200d501e5b58ce9156d3fd60a88ff496472c8c33f54019d124a229ffc36712a14fee5bd893ca7df0f641e98390a7d3397c796851b1cb94bee2f983849e6b0d4c4e14ba7869244ea496c349069e24b2589cb4f16262e9a797c96125f6269a72fcf351e5e147472f50bba1764fa290bc615242d4fa61b68a68a7bf249ca788a68a7a72e1c5f3451389ca2e42287c50f27a5142e2858512a7bb3e9483f8bcca7b715fc32a445b88ba116c04153cd80fe50027b5c24d0061144e73a8f650a263daa9b2c50909b5143e9b28e710a2e39b2285c50b0a1d2d260788b488a1f39dc28c8f668a17142c2878e7097db2fb45b453cb99c607046d953bd8b26165c2fd535f9c7235f40bd8c8485330a644d04db19b26325c0c38e76988b31146d8429992ba0a644a54ce19c8a325c0bd8d929843308467052fbaa5e26aa5f6d35f17d9410e821896c96572f9c5b2805f1655355e4a3805f12b133165d28441178d31a61b292fa98333314634828705163062634cc69183d331658a817b19433284143828b1989328666582891c312c566508d570512329253dca7b162a2d429d7ccab051235629cac5b71d0948d608886ed246a0cfa9bfc5d927c137be6f78e030a7a37127b7cf511ede14f47604da1837607046d0537da6fa06ac0d48d0ea6fb37940d78cbca6f733041448dc4a6e70f8c1ef85fca37b187c30b9119060e46f29afc05f165d4ad67a792b51d7d4d7627391c08d3b139c34e8520a6b305ac4ca53518726080234ec69d23814d361b7944e980f3e9c6035337804e52a297dc36d14c94b865ba83611541457602692e0973739dc69281a31c892e1e97d8b9b088e2e1a6fec2f31ad514369ee850d1cda143c7b0450d8a1a146c73b4d21a7f645746fe81a91a414cb62d093732b0d4c960de8cdaa6270d741b49006a5f711445cd5113a2260a1c1458cf0a5eb07140e38cc0a4f337a493c8f3aa5cf35fc643817b1c750be617c8d649b4b4b9c6d281b7037633026d2ccd503823692973cd131bd206d471d52dd930225f44aa805f12854b5e1149152a59f07bc74a52bf80520332951c17b18393d0e2068f42a51b4ed4188527f930213f44bb527983860714689440d881a549a935cf391bfe070469152618c2a40ca002c0dd00091d3e1df874e996732cc9ff4dd1a3423742748c1491d212ec627e8bb094fb169453e524382aa552a8edc5a1257d10b609f842c91a304fc8ed488382b6555242bc85711a108be1178882a3f71724a0948518baa21422e6c36724850fde2e683f68033037400c46e381b21b8a3a7c0dd0e9d47c62e192e697372eec2218b9aa3bb392c6e281a919e146b61b68365200d45760d681b11979337666e8f32a277243447f805f11f9441607a846698bf185462f4d2998760654694502f982a065464f4c69851231a2813c3bf1ff13e2e06e92609ef33d8493c8ee496f34c0c6c581951931223e4478f7916f20d6c59f4f79911e2a927a0d027205e566a6e8c061042e0b041724d5f86660dc220dc41b262602da6a8cf8b09b9315601b91049367171459188cb9ef217a2231cbf1214a0cea20fc3a91c2236d40dc8e76875326cc0d081a71c0102ee7ae8dff1ed63d3c7a0842f075100fe01f80bb08da057c26d81070b1e47c4170cc55119507ae18c8384826f22cc97f40bba34e02ec275841f03d603bc928913b007e3f9c2c640bb9aa200fc0f582e1083e03bc8b885df251a04dc04880bb1abe4a52206c1b1035a33020f5d13b083e177c0f5840d08c6492c01f91710bbe491497d80911ba2113405c440d881a00fc20f81eb227645c42ef928d24964bea231c419264910361ef803f083e07ac7f185df08c6103426c41eb807e107c31991f303d6498c8ee42e1807e0b8289dd563083d0e2e1c592dd25ad410682092f51a9d41060c592a29d8b2da41a18aea9aa7035c0718cf6883f107c6a8c03f21b9107e8d3841f1aa635442ef803f22e24a348fd846b1185354676285df1aa635447f390409d8b354c0b1920a9aa700fc8b8841f0bbe4a346a9841f0bbe4c947624f439b6a39dc0e18ce49d8b4cb489c92fa9aa7107c3774d5187be4a2261ac0db01ba3b7a037c06f1cb12e7e6fb8f610386346a4ffd27f1d711a960c68189187116362c686a5136736940d68e448a6f390c6c8817b1929107e01f90dd007e45c473f863303d6496420f913905c211ac8be8f732312177c22f8f43289214dc68d857b838637da29bc5df08be0104759838b068e227220fc03f03d618cc93191f30c260ccc89d42e1aa0a43a20f5c03f27de43a209bc4db007f04dc0f5815f020e00fc09082e108de02442368fe32a9e135c61a42e18c6645f4470403f807e07ac2368d5303d611b401f846f084a177c26683af0c664e7c0af9337070900fe01f8137269a107c34482e0883f07ac01f815f246611bc370853685c300fc09b93110dde411a01fc13703d611b4083815f0c660b84090832927ca133401f93370dc221649358ec485c304dc89c81370af635442ab841f03d611bc319846d262205a42b48f970c262e7c15b833305c214b44d9829706ee177c22f8359091201047468a6d0bce192c80149b38bbe) (ReplayFast.packedGroup 6 0x1a966e0817d1c2119d6352806e8b7716f433a85bb1a6d1a963528c5d0326353a945d28b1b3e3172ac2c2651d8a51aaac1c1771a7d56062238ada9c873644721817d1e4155fe6b28e4f03163b8a148c5d30521288e4f089f3137616ac511557d88c217f2a84d50914b9534e8898ed71d3e0a3467b541989aa0c42568cccd1d6d1dde56883470eed4fa62c7939380ee421a8e4c9d11d0d15be2b7820ea1cb1654872509f8a223b822b7c56f042d3cd60778f349b7b09d417982f11b793cd6ab78f949c67427c7844e1f892a387a6c7c1951ad9324e6c781931925304e0c7818b182533a68a59393042d319e0788c668ea30fec3a847c5895212ac31e87c4911f223c9f4830719d1343e25484ab0c7a0eca56dd4d328322b6a09bc13706f5044616381108933126430949d39a1e152422649d193a2274c79a4c3f987e369a59dce33030231fa53dca7b16622cec22891c8aaf7394c71481731ad934ae0358069064130fe6958187187d4f4e2a285dc998b33149e954fda9fa5082901c05508da12aa664c3cb00b1328e651817319912b369018acc95b7534c56d52039592480aabcc3d9220955be0779579253931d66b58e2702f631d2743ce871c5d07a611d85b703d148c60ad91369d0f33cc6ba4b399d0e2ce2289c4e70a25454680a858522a12c2e2238b0a9f6f13d47db95249e8b3d145be845117593d1622392309be73d142428df29d8712d476150318ab252fc81891daa963456ca20509185364cb25f9c44117e527be27389ee97eb2ddc51689a115462cf48488bf4a7bf0d44970834327be3bc45bb94b10d3d55b630b8ec2a73b187c30a959e9e6b0d2c79a40a588a202947ac939d192155ae2e98faa94634f7c1a8834b146927464e989d11589274e1a6834306a227d2419ca3110660d444e955698af20e844615565817a543c05f4ef98ab23be2a58c6172961558e5ed8307164d551e2d685faa5f31854a5f4c77a5f231da57dc7571de528c657d834d1461283656d834d14192a761568a9caa83280c02f89d6aa6f396463e81751c5d325664a8f21032636424e8c343068e2742a97d30708f1549e30a86449cab22cc0f5477784921ddc72a415782ae4a824f7c9ef203248aaa84ca89150a017c52653a7840a4e9aa82c7c720fe02baa78c5571185534e1a8834b157553163ba93f284cf0ae41334ef9a9261dd453e42efa83a0bbc77c54bb8eea1792a3ec71f0bb647ea17ed40f04120bf2a3cc6110cb1120e78e8ddf09063c8aa19cb0f08862c5a196c5a306590fde1d383f6a6fb07cc7d85205a31211c4902530f96560992959c5570e194a8e1d38f2a8c1f186430744238c6a4aca207c0bf016e106c94e840f0b620254211505d8c2a417491552279fee0dfa603cd751cb205cc71747a186c6301c3d042a384520a8a45bc3a3116d46e663e94bb1e4142be7d39478a0a71a6c3e09586a08342bc8298c5702e630c2779d04128663c8275acef31d6a379a843d0dd24a202e404a84de99f3421c2d88cf89d6b0bd475a518b8b26165c2fa419f8f7e028c0cf50cf8c22195a824ce291ada05ec63b4e5d9c6a137271cc1430031337666e8ed698d7362c9518c98972b13a45ca4c19983231aa71ac5930b2e0fac7ca4e0d9c0e06e46d34de59c7246e47304de3a6de38240e28d969b5f00dc8c587d89b43087c1148e9e9b3f4a2c0688ce49b3b0abca634d0f87ae4c3c8244d0d8472081a668c07f00ee119a627cd9d189d32f665e8d0f1bca06d471b4cbd9b4233440db8cbc999f433c7068e5d036e36ba65dcccf1976378c0da8d0c997706dc0dd8cba8a2b14546cf4cbfa44e34440db8cbe8a2b14549be4d9f8a2a39c23bdc77b1c81228611488a08aef15dc2ba8082999f333c71a81c11b3d1dee7708f1d1e0232443bd8d8ca44f06ec688477b8fb2489c3bd4e39a37251f2688cd111c7206d46f3532398524c8aa04cf330a2e3ce266fd40919bd4ce69a3802926713abe7688d0505123aba4c9d4c5034a264aa62ce39035e334a8dcd1b9208a368c0d98d9aa3eb16848fa4af181ee17cc57854438c9e184a9bece770a2239b29b7c1b9037e36a291bce1119ca06ec7314d9d9b3a06940d08de09b3b38cc0d58d9c969317b45a451b9834a06846f350cfa37248da81ecf3b03563802575d18719510b8617088af05c214243c4903c93972bac4e590cea07b05bc0668f429dd7093c8914bd19a22379c0d48e6085c30b849b24bbb918e0b9a170c50908ee041c170454b8a962f442808bba93972bac1a88353139527b69b78eeb06a60d2c4f64eeb943e0d1c5b44c79a6fa31e4a214ec59dd63b14775834b06a22af24fec9fd207a286aa5dc18f1cb14dbe4ca936f120d52d61cf80b8a19f24d41a7890695d7287c4ca834d15d50d06a5a8341069e433aa5acaeb157a0d244e54341943e0d045b4526f845a49ba136c26d083703c420d939ca953243425a8904a92f443c17354879eca37fc2428f4ea8fb383c0db8db2969317c41578b48a8f30d8c801545b92c224ec1a0890ea0873acc821545586d60d9449f5107a20e06340c88c94a87b238413b5433a08239d40c48d90a7ff44cc9ff542faaca26229ffc91706da4ffaa15c6290c562512a13c5a10b4a243aa0fc9ab10662442a0cc34316b54fa6a4b8ef127d20d8c519541396f62b1c1a58afaa7d33bc45544d41832e)) (q (ReplayFast.packedGroup 6 0x2fe92592448143163c135929b065200e405f841d272a0ca401c80bf0842104420e826b0b1e4a6c9258bf1049e028405a833d058e04443529071233e1fd41bb886311224cd49e341118b1e09ac05f8329049e00e420884210a12106494d82af19d221542ef833d058e184405a924b0142096420e83f30bfa08ec2ba86a525a21fd408881df095a04f46b6838703490a9e6d09152834b01142f092971aa64b5c15386ff0e5e06941e59011072a00dc6c141a59e3a36340be8e40817f00e40d28af5017e3584a7a41a58652134c13580390b1e30e4925824f034a1d4c3529071233e03b41bb88632ab222442f185e091e733f41448ea68bc7132494b8c1d1b16178c0be8f24834b163c135803910aa0abc0d2838520e203b4aac87e32af90696479933f29da3fdc72185fc826f48dc0d781a519a902c603d806700ee02c407694ed026d0ca6194858f1f5930e65f892ea865300e42c7826b065222ba610c1d3039117ee2fd93e10b624f92527d3ed1cbe093c934458f89aa163c01c955502c62836a8d84768b1f00e4925858f06fe38f4823458f807209ac1998fcb0b1e01dca8a92508fe334cc0d48caa807300e43f8826b141a539c0ad8121058e00ac976833d0b2a42642388e84941b00e43f880552a1e491201cc7f104d648b401c47f5a0e21fd493d4039941a467c3f8826b233600e45278bf106fa306e07982b4949f1fc40e8835906ee425c13592ed192a132464a84e10fe23a1c27888331396171491d8447138d00e601c87f1245a09aa3fad559092611ac0338d668ef7295452784b514a10be62d68e8480731fc41358c210072539c0ad812120ca0b1c872833c8073142413587f12536308401c833906761fd430882c704aa0acc431955903be12b403491b3006100e613587f1233e41c41bb81111f3200e2088c8c102aa43947dc813280731fc41358eeb06ee4a6c8cf8207041e177c27881111a8e0d6401c919b18ea074466692391d0e011461c8833138e36840f182f90ef6356c2e8923b18360f2c8084d47aab2019c6a8846b2b1533364e58e8698431fc46294c1380fe0eca506c7a30fe313543f849c7941a0d441a989c6911f03d47e847f5a33e422c1be47f19b8216ee88391b889df3084609902e881f39747c48d471b4d09d675b8ccd1bd109ae13584ef04ea559420794e718a513be13a826b2a3654dc26a8f9713a246e213ac26b00aa103c156955109de492c13a924489df09ac20782ad2aa2314c13ac26b081e0ab4aa882af0b1e4b1ca9b84d500fe3e5c233850f1d8a46e2135c40f04ea29ec079886304d6492c1bb8da484eb09d42078a7b06f209ac079955910c60ddc8cf907109de41bc06591050b023a1c7cc90e1234513be13a8c95081e09ac53d837906ee41c42dd84ef270a4b9c92687f5214916ee2078a7b06f209ac63a837725ce223c7434275881e09ac1578f87239109ae53d840f01e65564431837906ee467c838829709aa4cdc2b0938f012216ec15780c904d641bc8828581042609d4ac28c07146242e49ef80171eb21fc477f8643156509ae2078561271e29ec07982af04d60a5c26a85bb09ae5564431837906ee467c838910511225614a048c6b180f3c8478e85171e3529ee7e586a5980e1a94ac18d4e8b5f50643d1440f881e16bc96895810eae427453d5581881e560428392fd0b5e492c7e59244ab030dc41c0537f80fe020419050b9ab023b12651cca319b13f2e26a8ef29f1306ac0d28d989cbb394c6ec81a11c51390e84e847907b211822d7c40f233616ba635d4131f9628c22d7cc53081e1d5c2b0c4d51929103e1c285611106103ca70850720e249ecace85af265e2bd40148027076241c4882919f1ffe4ec42c08e428b5f0e142b080ed10c6492cace8da529c21a2c1c2856101da56742dc909d1f2915861be856129c20e14ace8689212e568a2b0d4e1070a41c420791050a0e49ec8cf959d1f321584838906f233e16048828a2b21725664aa845618d161a2413b80610b5e48c42b045af8b023e242aa456198d6468a207c38520e25674a7085d90b5e03b472e856126fe103a2d7c37d29c256741c285d90d1256849bf85af2b4727449188e86ab43419484e93ccab3f106422f550f819a543c065559da9c20e14a8d84d506fa1a2464a926311c13d6e64c8199260515c62b881329c87468c6c58c1d02fa390a448c581112215147ad489191221422acdc0ed10c6492c6d2559981ce36928d1c9a1234651aaa04d4091e6d42ee67f8dd9036a38a22b0c4190ac13f2e1b190bb06a23f2aac7d3cd20c950de0488660975316c4a1b4b1396262ea2ac6d51b0709562623e8508aacb4274ab25537820e2382a73c0f32aa14c3e1bb87a298a7314ca9b50b998d6429663a90b925cd103e852840ea5a303b4a5b50e19d8a2b6c223846884eb468c13a80c694f744f401290e08feb2cc43fa8a7aa17342e4063835d15814386a7680b89e13187c96886488a6b1ce48ff85349d5314549874e439e363b4c2f18f249ab7356c8704e1185ee3a9a629cc5329ce3842629c177031a314a6b6c5fd0bf60f5c2eb83b29ad735ac777417f9ada38a40bf8f089b83546c64acc951b8230e60cc8197187136f66de8e43030a065c69f4dc198fa06546ba4dbd9c5e35d40bf8f209ad739440c48d6a9a6f4e3433a42759b7a09d46ec82f51d51) (q (ReplayFast.packedGroup 6 0x2e247cc8513172222945869185168a0d2c3359190914b3e644528b9091f3259c5c48f990a262e4447c8b450f722e4c58694c3114b18545c788a523c523e653789671f322e441a98b890a2645f430e88f917262464ab548f994de0dbc58692e906ce23e248cc4fd1711245e1b4862b28b9244e27e8365068a162c41887b50f8e3e8a47cca6f161a41bc8b28b8a914b2294393803f17191e768bc912b01991e069d18b6d17bd1c3e31b86128b7b12d43ac4481939e1eb43c0870f0ef2185c18390b309021e72154c24b0c5a082c5db427d8aae3672122c9171242091447c8349259509164908917048a244c1a28f8d124d091652989230eaa24a448b8f9d048a3e6449394bf0f6a3dec48e4245923e13842de892709c6246484e81690b7e294c49187551252171403289170fca245402f87b3124a091418c8371055209f41bd80b52a6e556423b42a985520ab41cf84cd1fb9294e49087551252019448b8f87124e0d241a288f912260abc48a805f124a0c64a7049218eaa24a448b8f9d1f32249c5b78914923b440c48a491ba12a350c9574755923e1d5448d84fb123a248c223850725e124769d28754908b077c9224755923e3e7448e84f70eaa249425a88451242249c48d915522ae2462490c03f25c9211648f891d0eaa249425a89150eb304bc6fd88450f1204d47388e410346347a3aac915123a04bc48b913314a624843aa86330c62245c15e88e90caa246c181855705f640047b847558eaa3e9448e8915122e294c490812f0c62247c27b84b1007e248c2ec891b1f320e9c493848f237e1d6447c89cf18e636723aac91d122a294c490812f0c62247c27b8755193e12c4966848e993f24540978917057a18c4899870905f60c0c4744a53922e2454899891d0c6204bc2ed8915122e15a45298f3111f24b141048061216e408c64f503380260b9a0fcc2c103f1322e0308c8a9ed70c648194d4b86f2411a16cc6190a860d3c16c4d358b5219a2654d5051bc5327e1a494ea993b09447b548ff91fe516a20ac4151a96327c0de8d34882b105465481a31a7910560d881a71939102e20a840b0b39450630a9158a1c3447c1c25083a106107a195cf91065540b69258f4299ab515466a4de59e76398c0d68de894b32c2452c4cc38cca274447f4c159bca330c60a4fe18b663f820fcc1f905c912ae2539371205a12aa85cc9fb239e2b2a859c625243d42462e490909d0f3a1c4a950a5aa82279a69bcd370d49422e0978dee9ab7356c7165083a2363d0a1fbc62d07ed4116a028e0ca07f137c71a87a2a0670abc1c2474d86da1d32818c025156136c61f38743210530fe7bd8de3112a2512549ca93187e36c2817c373066d39ce1a58e72a02303141258874a01b0d9c8d84fd383fa562a7e5c20b23b93ee61b394249f1350ac33d4f598b42169c4b64e879282017c4b74e8586be40fa72fc61f0c56253272ec8fd025e2412721c5950b3217d2706c3ef09bd30fe0e28c3e8feb1fd45494de386d61f82484c60d1211328e3d1808f194524b62d485a7120123fe49688ff068a23ea6e0c957068a24ca6d9c789208d36b615c821a9b57047c0b34b119622017c5a54da18c2a52fc3dd87330f7a1d9c2d08b5510ba47c49f9941d009208742298da09b4f04bc3c48db28b8718842ac94c52a850bbe30a94bf0f761ccc32f85c30ab20bbc42e4da182a233220aec15d228e510a61dcc3b1b5a0fec6d54aeb95d64fe26cfc67927fd36662e194909b033f9c46d47f58fea36c26b6c679235935867f392449ab738340d381ad1b3130566f28c151bc641146cd4d57960e278c0b5900c9aa71a54a7791c68feb06cc0e387f49a8f187ca9447f58fea3362661c1b31bc5264e6a38993037e06cc0e38cc29327351c4c98e0f0376338a6a3cd471aa64c947044d53834e06c46654d4793263982674c619206533568a08962999b09cc6b0413786b204da2b7cff10add32fe0b48cbe98eb53249eb4c398606356a60ac1a726dd2dc60518d9e949f0af4a57430f82860c3a484c62d27cd21de06b887691770624859467d8b5219f2187c21f061d22466ab82648dff03dc1ef88ba8bf71a7c48483491339156e1a494c0855701a4aba426d894204e211dc23b05c907c6046803903e24ed43db918e83e302349da81f10d4a09ae08588e083e3178c26a928c811b1bfc04685d903e203bc5b885b129b907c60f8813d011907c604685d90dfe03c45b8909d007217640f88a4f0bb222442fd41f1812217640b8953709ae0b0c175883904da17ea046c08d0dfe00e40f882bf27ee4274a8941f1811a1bfc92583710f2d023601c826b057e1bfc2848fe909aa0244239934b0a9a02349c780ef055652d2046c6ff04d63f2c08384d5012200e428482bf1fd211cc9a5854d0da63f4c6e883850ab64f249f2839b011a1fcc0f84891855e4e3a135c6ff012200e426a8171280a54dc00f82c321ee11dc6c0816504d51fd664f819318291bfe37f8c528ea70f3c9cc46ff89aa16ea2f7ca2b1b4917ae8c084768bc74ed43d14575a70649f49484421894645f220ecf330a3a3cda208c61520610ca62f585ee84d73fa426841a5828605346da413d8bb2551a088d1a5018d02c615985990b2a22c42bb85f507b251ea050c4d5248900e62c7803904d602841b78bf108c602c497540a18b1e00e4050888300aa) (ReplayFast.packedGroup 6 0x3e641b780ef047e2dcc5348b691d123f9c1d7936316b508fe055854106e618cc11f426d807e196211fc6570cb20f8c88b88b282f302ac319854106e60ddc8f1865707c605e488b8e5482f302ac1b986330cae478c077823f11be4e1c2ab92a906de0ddc1ac817905ce0adc5f5869f222200fc5328d4d16bd05e68f1911102f109368b885db138905e601f846f16ca2d7c2368425025e25745a581d3187503be2a080ab06e618cc49140ab86e60dbc1bb80ab055e03bc34f8179274a059a0fdd3b5248905e68b894df0a0e00ac09d93371ac1059e31c85d9281e15541c7856d07623f3c19440ef8a763efc05582af01de0dbc0b38a6713e6257c10583531d61059e0b3853b1f7e02ac15780ef06e60dbc1bb81790416173c7258ea7060e07ec12384870df2405441686431d7a469c8ee8dc5223e20ba0fdc9eb138604bc63a8dc482f329745308a5f096a18549db915714b5059e9d280ab81de0dbc1bb80ab0d3e059c14b81791fce07ec27d8e771a4a074c062875482f32d94132817914c107ee52e8b5916ae05e62d0817882cf1a2ca25836f01de0ddc1b980ab1f7e059c74490b10d3e04e47f383af0499059e1bb836f06e603bc0558fbf0d161a240b3944b1fce1a7c12687d302721e2409d807f005a3fcc1d881fb1ed109368ee8e7d0912082c5338a6114ca297c28d82ee83f744b4894853d04163bec3218a6682cf0ab41f6906902ce33443cf41ef99a204e20b3c69f1fa255248ee93450a7a27fa055c37706de0dcc8b88fe701565104a0794df005644fc99b924481570ddc1b7837301de02ac2ed91711fce059c858938703de07eca6f9521005604cc7ec924483f718e42ed91710cca155413687a91aba55248ee8e7d09120d0417a851d1bf507be31c85db22e216dc29681ef0aaa09b421341ef8c72537c0f7861282cf16e41bb836f06e602ac2ed91711fce0a4c12689d302ce07ec31c9171084e4a7c89f44279aba55248ee848905ea36e4167887283f70f5c13494e91fca3f642508ce711b5059e11f82ad11520f5c31c85db22e215041b983770a72109ca7481fb1fca22ac25084931fde059a213c23f055a22a431c85db22e215041b9836f06ee502c13f8427071a514464e8fef253e19cc0b3895d1083124c01f453987d63162126c6390bb64ec42aa8061049a09fc1568fb11f290a4e2ed8293276207ec1268c6704fd0a4e1568fd0815718e42ed8fe70462155442082ed25b20b949da82c1015616e414940ab90820b9416082ed276a18e496c8231281e176c2aa823f05963f9c46f9387052614ac6ae954923ba39f417a8cc11b7237ac6248e6704c2063404280aa852714e41c68292908308c4a07823f040a237c42086752065210631c8e9c8527231492242318462322a0bcd4c5292503be1b781790c721a7c31d86890c3a0dcc1bb835901de0abc1598f8713ea2ddc5348b61048e082c2e7812f090e1be4385921f158a31d484140ef86de05e431c869f1f7e0ddc1ac80ef1f320a5c5bb8a6916e63f2c2ac80c1052503be0bc86870c760dbc1bb8359276a1e2409c90b11f1a03ba0bcc36f06ee0a5c1ac884102f245c434f8f9916ee29a45b98b5b018a4fc20bccf9902f119ce1bb8d39261e09ce79a956f199905e6339868b06b20ddc1b78841276a05e4077c9611a724c3c79a827301dd05e6a25878881df03bc5b98a6916ee3a2485889f502f24a647c79182908342247cc81f112c119ce1b7837710821a7c8b8867316ee214c046895e90a73f9c4d082651ffe2d34228848925120f841e994408ce70ddc1b788410d3e214c43091711ffe339c22f8d8109aa19ca439d0ad158121862ed8b73289600fc5b08b69025e449a429c36f1fce214c7c393a516c255145ad484186de2104429cf9914d1210629d8fbf06ee3f9c7e5482f8342386a2a0c36f06ee013c0268051248e150434f88411f9621ca2a0c37306ee0d6449285411f3222341a587ee8a83491c2a08853068a0d241a58755105e0abc430482f80a201340278fcb105d21860338051009a013c035806d056a3fcc8eb8fcb10c1214e033806b11ca249c494885291cb019c03588e512533e1c7c682b4924f092c15e862f0416173c24386f90dee1c2c7d283012006014402689268a830af49238051009a3e642a088e510a618bc10585cf0496121c37c86f70e163e941809003124f52640da8cd68a830d2c3aa834b0c66092c493862f0416173c24386f9202a53ec2a04927a48e202a492c04f06ee01346ae4923a22e44bc45849219fde40e2379d10b2541098e2d48d350de6098a243c37f070a0d6487c447f890e11fc6fd491fa53e04ea48ec4390e96508a48cc03f23c523c6062836719d9229630a861f28ad19ae1b593ad1f41144e4b38b891f32144c5c8866b15960d4445289fb21721ed47bd8f9112322d144788b9322322c32478cf991722259c56583511712144c1b788f1171e00e48408695171a2e2c2088b7c91e3259c5c48f990a262e444788a6f171a3d14848491985760924a9f48a59f322e444b38acb06a222945c98919168a2b2c4b38b891f322e449ae87b51f22206c586491992ce2e247cc85131722093c80f8b8d2b0e1efc5be8f450ee623e627d90a6914b3e645c88967171224649ae87b51ef64854586466b92ce2e247cc8b9111f227ec3358b930f7228dc5a2466b92ce)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x388c0858ab103a20e120ebc1d103ae4ed4abf84d524bd075e2858ee103ae388c10885190957135477142118a163b8429c847d09423b749da8d65006e12ac1e0804b028e084402c44ab81b2034c2558c708423075c711821909a63b24153822d0486079c77382112a3e14b47ec44d38a1a2ac20ebc50b0a72128476e84a308fa1434558854709a63b841e0804b0ada075c74c456d9dc20f042adc0ff21a1151e7648219054e08b412181e704263b9c2a392de8a7304ec286c10b1c46068c67b81d1020a497c6b280fb004a142c77080c900ee03ac76f851d079604e423e90d08a171f4c0ac8ee5034e402471141478282051c6e784d3a76a3592255d24b19ed121e07e926705a65462213c4eb29150fb609782b922910f760e884890a3a51321c7c247053647ea1a0c5c90ab252eca49432995120d9c58f42ef929e26ac4c5897f111626720b3cdf51dfa0bd475d40ef99e20bd466040ab81de02ac2a0837306ee0d640b386332222445c8978923027223a48ae88b3007e3e6414b83411ac205a4194834905dd0ca6504832913710d0614b8bc5153e0ca40b48d608653092ca06878c8527165c26990e882cf3e6405580ef02ce0a4c278850706520ddc14b835907ba0fb40b4909d06820e3a1f6c24b057a400c38f87210df61b5c8dd8baf12fe04bc61043dd86ee02ac07781670526141c278832906e61d5401c81d3046231d473e438f975e25fc097803902d6074c63a8d968683092c36a91bb12e21bf481d852886533e6454a8bb9179e092c062935910e90a4e7f3816701de02ac1b9836f06ee45c4149832904ca3d0c7b9834117c22a545f28ec5217d0ca67f3829321ba117c1bb85151e86469c939946885270acc1bb90831f0e4e942ec8167276a469c3c4867313161d544d389951a3a25fa0edc9d111fd059e0b3832928da00fc1498c7506ee0dcc2a081db1fce08c42ef866501de0dbc7a191dd1cfa55241c782f504ca37ec6d584730c8627b445983dd23a50ca61bb837305263f9c1b7832918ea3d0c26a8d608653141c1a08f4285df514c19485071e450a4e0b380ab01de0dcc1b7837705de138414995870f6a3e4440d855304890a4e2d083450526177c14b944b28d2141c7f385db1e8640249398cd1293a14541d28265147a170c57242efa8da076c149c34b007e19946e08ee90b7a3b120edd46d03b635840b490e105dd076ea36813b0272009403b80c90651059e14993b502ce51b48d3847682cf0dbc05580ef02ce0a4c1f6829709c2121c0ed94c30c2a24e4275816b0eed076e1b780ab01de0fb424384eb084e268452081db159d109e9da85d9055e4e94139842711f5121e27093b5024602ac07782bd06b218642ad92090e1242cc4d085d9055e4e94139890d084f1e2498743ed8cca4b841578cc285270ddc1498fe71e850a4e0b380ef01560dbc1bb85071fce0a4c6ae834515be2904aa28ad6852713c4157924502d23574332834506920a4caae90111391059e055837306de0ddc7f38167069635741a0d3b518ea0b9ca2594690a0e0b0c5fb85db20125014609416786ee3f9c0b3868b0bb61a1c7a193b518ea303ca7e416786ee0dcc7f3823101de02ac1b78359289631d415e87550496059c3c681692489059e14b871f0e3a1bec38591bb12ea25ec43882af02ce25e2194ce5927b20bbe71787891ab90a4e1a28349135903be1b982ef01de18cc9d480c70cb2444401f40ef81de02ac1498fe706810a4e177917106ee3f9c14983290a2a0fb431d93a519a212aa1f6c37718ea3d0a194c29305de0dcc1bb8329007e3f8c06390dd21121e1430882e708da1432194cfe705de0ddc1f642939fce0bbc07780ab06e60dbc1bb835906520a4c1f6d46924e63d0a149cfe7007e031c2ec82af1fc643743c283ed2466057c286846b052640fc99b82f887db16b42fa43299fce45c414b850b0a2a138424d83ed018e0abc9d28329057618641a2855b28d6288a194c32915650fb621f84e11d1a4cb41a2957285df03bc33280ab06e60dbc34485071fce0bbc06385a1007e19641a0838f1ade0ca41a288070ef63c72194caad06521aaa1c7cfe70a0e15041bb8c750a0e00fc92284d50a1e03dc93b839f08bd0d0687e94d51a0d0bbe344854106e6248c17743299466031455542ef815603bc7f382af06ee07c4149c91511fa250c1a4944481df02ac1b7835901de3e1c157829714ae092c58e91bb0dee3e946ab894e81df03bc0f7cf99165d03be055829706b203bc2c385830b0a3e6452b8b1d167213ec06291bb20fa10e2077c2971f32031c52b8b1d1672092c2e491bb205617a2055c54106e60dbc1bb8359015603bc0bccf99160d03be524829701de0abc4ea82470b5205e42708727160a185433387bd0df646ec57f417981de0abc4ea8b0102f23c841a9893e82f3139c49f40ef9602292414b8b030b9203bc582817903de138c57e823fa8ea455a0f7d2611e06155c2ac86430d3e3d948b88841288105e630a85a11492172414b84e124c2199c2ab85590f7a1a7c3b385db0c721e54a07907313aa0184a908afd253a39ea077cb0301de13845818b0114923f9c57f84fb018a111ca658d1b28d207bc92240ef960251b401f865d0936143a055c37306de02ac0778179047e0a4c7f382ef04db444413642ef94ca27c456094b316ad09b6319826c8527) (ReplayFast.packedGroup 6 0x2be413280e515861ee449c428184ca039456185d928962acc57084f714861d140728ac3049621d40628ad881cb290c49c80391f324bdc57b893904ca139c0e9803910ca21a457c84fd06da174c80d8e771e7648ec3b5837506ee1484782808902a208a4071828101c90f4625483d108e5134e0a680df1e9512ae9208dd3101111667288e27034e3c1222bcd6d14b1107620e8e628833398c98d8e3a882b0e7464e439f81ce55421cbce2b2aa50c3e1b58946861716349da841485f3383c7168189031a34f462893b524961632121cd5b1c0e38b49da8242859b4634515863b253d0aae8b894fc84c3303c24e91a6848706c46514211898a00fa0ebd1c50cd1061e283803e82830afc3ef412d8e4e455a029c031073a0be2028c155276a04cc16182e680430e5c08b4001800233f40278cc100ce007c00e80210172014c683805119ca05040c481911956348c89e812d030d01460008cfd00a233c40278cc106f20dd40448d13222620f2029cd0700d2000467e80531a2e0144678804f1982007c0eb81210fce32ac1668d2b0fde221c17b880b0a7a474412241d780d201b4035806700424c6412c800119fa0144678804f1982007c16587ef05ee344c1b983750112339406f8141030e32ac00786c3248a1c048f388e0830f0b2c034806d00d6019c010931904b2000467e80531a2e014467882e303ae21b4675412d88320382010c12d19ca30940008cfd00a233c40278cc100d2007c010806b0422048465581870fce341c16a8ceb040e3e6440c83450fee4bb43f7837305ee344a108c00119fa013c660812d19ca30940288cf11a0e06343f782f71a260dcc044825f0fba06de1028276825b30940008cfd00a2007c0968cab227a0b8c6758d0704c20de41ba808904ee444c40f412d800233f4028837906ea341c044819322261f92000c1b7000232ac0278cc1025a014407788d1028633c410f8c88800308440968051009e03bc678821f1982050c0298d1700ce007400380b903ae0fcc12186cf0e6204c400080110d5a0e544418d1519ca4d2c0704243836e014402780ef19e2087c66081430dd108460298d1700d2019c61281d703be00d40db8051009e03bc678821f1982050c0038b712615075e1de83c11a2a11bc68f41b7836e0842096c12d03ae084665582d11a0d075e09681b785960aaa096c04f1982014c68b84851a3e11f40288cf100d201b409681b70e2a0c3c32084d0836f014c68b8d1b077e014402780ef0fa23304678821f0286001c84d887f089221e2096c051009e03bc66080531a2e121468f847d19e201a498e887f0c820c3c38886bd0d5e10b4655846f08da345469187ef077a0e242728394824b087c17a912081cb0f2c0a886ac815b492c62940898112393c1088dcf015a4a5c71181b71dae0dd4764814301ce011caa89559249641a47698d651dc231c476f8c3505a200dc7fa83cb1dce36bc153824303ce452a056c0891c9e08446e780ad0112393c0728a7319ed039626a8ee30112393c76980e5032e06646b2888318e1039626a8ee303ae3b740448e4f024a3594441939f18e23b7c1df83fd2ace1d3c35985170e5e3b84072830a824b022472782111b9e07047e18ec902861354771812503ae3b7408981170d8204b4a45839f01da55641f98edf1dc2145c43b439f8122556c330412d8d6a00dc0448e4f0422373c0a18c71010a03441ff93150076078c76d852f1dcd04960eb8edd0112393c1088dcf024a03f4095812d1aca55449cf80cf01ce3b7c67b8565077e07043668fc3054e3b24030824283af022472782111b9e29cc67b84d51dc60e7c005801101fa3594441939f1da631c476f81d703321ae476d439f8112393c1088dcf14e633dc0e08ed700a63b8c22b8c7101da220ca45809106ea55648cf8d651d923b84769819705a219841cf8edf0a2e24d222bcee30112393c1088dcf14e633dc0e0808501a23f0c7698ec90332050c22b8d652aa24e7c76f83fd21b21acc0eb8edb078a4e4435c8243070e11cc39686e083af00d40448e4f0422373c02381c11f863b240a18edf01a23b8c86c86b31e7e3b9c237838d1dc2075c94982a688af3b8c76981990112393c1088dcf027e045c0a386c11dbe1ad407a83d327164d4a1d6c54525010c2e2378eda844f053ca7f421182aa08448328ede84234db471193b51aca05540e88ed3044e1e0c76481490fb21aec39a8133145600ac23e830b0942125c76e8ee100960f048cf81df20e2033c07382111b5e0eb499e82a6861705549b68e231dca06f4aa58cf6844f0df476b936d02aa04cc515810d0672184ca3187b7093a2cc484f8ee4842333dc21985651dca1d8c250900a83af034401a901721b1063e36e830b1f2500ee116803a8103020410c83b1070e3b1a0a3c19524ae4d52056cee5038606e467b8a731c4502a689d891081174e04309408983a2075c6e7926d251e06b47728089249631c40c784aa811307440eb926d251e134c6e781ad1dca4e5c76f8211012e55c40238147181630242868ee32432432428581dd044e31c436d86df07fa1ac439d80ad0152115c22c85a501160224a0d85c70f0d14360eb8dcf03a249b40d684d51dc9089e11382211d02018474f450b83ae0744925928e89a700d49258c7084230f2c1df83c51dc23b7476d849322b5075e0eb8ee5034e)) (q (ReplayFast.packedGroup 6 0x3e644c5843b130e251440189890c2a1c0c75689048e07260c4c489450bb236742ab94591266544418387a720fe1c0c8d7886726fa144a401c6ad131a10ec366898688771ab44c68755087625d2356cf991006261c4ab898b0d5a50bc473885112651ab6482895713160d2435648519f5e251221dc43b0f333e644c5443b92ae200c4c6803f0b4203141b08983088e13ec403893323c626244ab824b0baa25141a089850bb621442de8557074a17943cc843a9007260c400c80110063e3448248039002200c7ff85129007200c3e587670b8a41cc422c29b048919f61b2867c9003262c40085130cf2209a401c4fd0b8a3e22400c4fd1002200c61f876b89c64e7422885a30b8a1dac3c7851f0a4617a42f283cf029e037c11592249083261c22384fb1ec120f61638612903f324c78f476f9e461db66c98193192d1bc62ac949314fa275a34ec4470c4e13e495546719f322dda276c615096a13b2337cf9916c113b62799154814b091441e84ed14be19c453084b50cde29a47c38a65014a29ac7cb84e114c61bc2052c67114c220f43378a691f0e29942768a5f096a3e3401f8fff1362029452d466f8cde2984273867109da45ac52f466f94c2139c33886150d3a13b452f876f0eda1ccc83f90050cde155c40f469d89da297c3388a61096a28d412284f703a6210434e8a6890830914338864100723dca41ec4ed14be140452e46f19ffe296a276c6f114d213b43788f9714d120be27e948e8de319c43788a650c2a20bc52d84eb21ba51d42788a6b0c3e523c3e4873322bd20be53086710de229948d784e308a21ef43da91f11ef61a7c31e8a5d2b2229ac2ed84fb06591bc63788a60903f475c4d846f18de24e9453546f18ce2187c30a86f10f921f1c399907f235e458c52d46f18ce2564452e467194ce3e64534854714d629843788a65103e3e7c3e3907f0ce1209651882448de31bc4533481f8a8e401a378c54714d635b42a383710a8e29ac53084fd1e76142431b84c5223919c605782448a8f151c5328a5d0d02297c3198a49025e184c37992cf21f61a7c28592e28a8f151c3408633007e19c41ba86588ce31a0401f85df14c2297c31991df149204bc3ac86130de60b246da804d268e146422f84eb1019151e5308a5d0d0219c48808a65007e297c2a3906f083a1a7c9cd92a28ce32974530910114ca111c340803f0a8e18cc79986590caa334407a86f08a8f1a041ac910114ca00fc52f8a610c66297422385c720de1a3c34f8591074e18b43388a690caa16842ab8546871f05bc1c744ef89de071c61b481d82fa395a3efd0af0fbd20660cb8cb28c97192c339480b9c1205f46a2480989fa45123ffcd9d07c24f8a13fc0a304fd1fde68d9239026a44e48fe426386920924131470990621c2217ed3fd05f91fce872878728591fbe30b861f17c51f9e2cc85950fcb03ac7d447df8ba63b3a1e8d3b507a11f7631b86618cc201c200dd09d02de006c0004327857a0c9a3e8c15d08ed1ea627583eb0d9a453c66887828cc344440ae87f8800300043304415800210522c1c0010b0514e60008538825b000409640538002014a3cfc00119391e560008bba8dff000437f40b1800202c23c3c00121d91e0e00088b68aef00042bb477b80024f6a170c00105c1116e000845a8eef000491a474f800235423a2c00121ed1cee0008d668e6f00048144735800227a2398c0010fe51c9e000887c8e0f00049a0411580020452378c0010de115fe000857e8def00047a446cd80021c9a35cc0011191153600088c68a83000445f438f800222f205cc0010e6d02de00088b88143000445a408d800222ca041c001116101b600088ae80d700044564069800222aa018c0010061019e0008082809f0004383404d9bf636d428e8df6803f16941c7401d9a6e3bca000c06900ce077c046806b009a0ad41c0800100ce007402680b700da1b3403481df0dee007c344917d024216ba026c04d0d7201b437b868b0d9a019c00e93cf01724bb2026c6cd00da01a4000806703be007c026804f0a8246143cb81210e623bca036c08d00ce01b4233806900ce077c37b804d009e02842a6473189aa1bda38ac17124891bde40e86f68dfb07046d1408d903a023437bc04d009e3d0a31fc63f22f9023637b8001009e023441285088df306b466d46f780d2019c026804f03be4914000804f0dee01a403381df011a4404319801f003a05c419986128def01a403381df009a013c2c6801f003a42040b846e98b8a232a350cdc51d72121475e45258a4a1a84a96446588ca19ea092c1430249005e2ac80168d9f145c66f40018ffe091402680008d9b01a4033801f003a0134027817110891ae6034806703be013402790468003031400046ad8b52076412245e38bc6107a355d04f0cd91a1e8ed879903051a06283863b098a40da33bcf5508ee11cc983915b1be519ce2e392ba8c5f18bc77b4661821e49240b845f5a8a63c8a2e1c567281d16ae2d5899a8b7b18e46534415882a46222c1c8bf0c2515b61a592c325791596124834920a60c9a2a3d4bb0a7d151627382448a7b0d4c8484539941a0b82221c5c707ce110c21c450d8a0a1744062891c8a1739fc940865485030a040728af70d0219da140c0e509da2bda072ca43050226842d0826501ca2b0c49c832ba57a0cac3da42818502) (q (ReplayFast.packedGroup 6 0x37446df8244825700ec4cb92f30c76260c31c898f128e24d41228dad12ed00ee17f830f04ca0cb44ac803b126a04ac7e389768257003c30a87c90f8e1c14385873320fe150c4838855128e07cc15c830721665444ab682db025604bc9d5403b865a2564122894720aa1f1c83f839d001e099430a86790076138427590c112d10e764a3898f146e241c7ba8976865b0c8c448864106ca0c8c33c800f065a260c28186290cfe1f1c7d2907f10622f3449a890706320abca70432d84ca18dc68c911100e2565c18f8557131e54747eb42ff85fe13c428191f913050bfe4a3862b0c8209142e982d324260bfc3e587c90c1a0adc15c89cf0d321c3c3098935130618d418c812f11ba12444c78dd127ae36ec1e087ab21250bfe1b5862b05a6484c3e4870b20c23ff48da898285a7082410590fb131d0aae25891de8027265c12290550f9a1b5c742864105964d6c4ac80130e1e260c281812f26ce073c06982ab131e18d48be42aba0aa1f24385862b0e1a082c59682fe8187199403984e909c200ec18c80c3050a2642061c6350ad6195a01dc9470c56201413288910c2a1b4c03682451d0a260c0b485d320aa140c9b3812f0f921f340e886990e661b5c1708823039e12c40618f09091e19140ee803b0dbd09fe810896880bb3e64072805d087226aa080c3d108ed017616983a11f32039414282d300ba0fcc4d4861504fe155c19684070f761c1408082ab23ae4a54270893d03e60e7416b8950820326a4196891102020912203c61507e63dfc86084e1073a2444080806528bd0e7646191d7191a0e749fd806d02da10160b78030865b1e4483f91af132d09fe0728285135218547cc82d307ce171c02e85a3282a1e4c3c8874120fe3dfc86084e104fe2444a0f945f057e091404c80c50536182c6018bff270e300213fc7331352168c4a886252a22549c49e84b108ee11cc08e8393082a10142dc820504fd0aae30a85c70b4652fc3de87430ece4dd42f2839329e10a160728f9905a60f9c02e832d080e12c426282ab0cbe0f9c2e385a3132e01cc4c684f322aa147c30187710ed21d2c3b38284880f0cb40728f9905a6017421c899709f601cc4cb8407074a110c4c68637095a47b403985a3127a015441584791b621ef2203c3e70b8e168c21b86870e8e41b42ab874120fe1e3c41d84070cda17a41c9825f11862442221c3a5074e221c4cf443985a60e861f3805d05550cb602e82d31f3203944d583e70557143412240e581ca0844169805d07e6177c1d0845f0c66196432a91711ec2155c196815d05550cb61f3832d09e621021d0c4f101ca084431982d307ce171c02e85a307e6177c22f85070caa155ca0a878f20da10e406086330caa19640ae86f308ee13542f0432d9306263c28083f681cb0e847cc89a708960b4c02e875501ca141c4c440e58cbe13c41f385c70b4603944cd8c33074e10dc3a4906d202a1e3c57482830bd1039632f84f107ce171c2d186390bb60cb43de826509c6435c294882b0c061d1c0728fc91f02092c00943a18eaa112c16983a111ae13c416985c700ba168c062844320da1e3c2f281010aae15644838507118652c44c743a1889613c416980c5088641b43c78f9905a6171c02e85a30bca04042ab8559121e230c4ce83a1073a510428383b0889745c422586ab28423e6402e82d307e6177c22f8621048a266c38182648d57112c31d8f9900ba0b4c1f985df08be1884122899b04ca269c2d186ab095e1c0e4a688d3041613ec75d46ab898e09143559009238d1aae1b7927312be215ca3880e48c4318ec23e86ab001e20144c78da10c4213841d290cb09b51aae31d86ab09621c0c31083a5095e3faca314703933a18549db46ab87ce171ca1083a50c4226748d787bd0e9613ec21b46218c421aaa225c3f30bbe117c16983e700ba00fc3819171089621044c1444b8a02112c7ab84b5131d1c0e1f985df08be0b4c02e898904ca13cc7b046ad843604bc28083a712111aae2d185591b321dd4a0a44a7894e1edc2564285850a0912169c2d30cef3e644bf4669896a3cb2169c66912fa01744bb91af09c61efc3b9867709e2540416946778cd225f402e897709c647c44bc867722e2260233bc66912fa25dc8d787b51ef620ba334c677130219a402e83f30bbe117c4bb86ab12ea13d47b046ab8cd247e233bc68112ea19a402e83f30bbe117c4bb84f71ec119a6334897709c60fcc2ef845f05a611f401f863300ba19dc26a88e90de647f40b0954b0bc119a6ac482d389e21ff43fd89750a0e25dc4c0876b1ef644644a1405d87e63aca007cf9913290036023822505a63f54007805d0d820034aaf4481989230940d48c5c84c7176432f843b04c636743558669128e0af41ae86ad0c46155ca2c8567126a263c240882d04891ab629394f88cd3185431185d91b3a155c25a905d0c8a138c3d38fa520fe19a42c3886b025a2502355c43b04c61ab435582648d5b1864a2c82808d571ab486b86aa8d5b25343da8f910aa61d52131c263121a09944a685a90d5a1ed47c891be8d5b19b427186ab825a25ba131c61504c63dfc69a812d1201098e3da8f9104c6251c8df890684c71ed47c887bb0e6618542ec84b5200a155c122855311fa16a413185fd2a1a10fc4a084e309ee1aaa131c5570c2a0a5c13181f326ad10ee4ab86ad131a) (ReplayFast.packedGroup 6 0xd400382291cb2053406f9009227e01fc03b8f17078207b4152912505fb177c23340a382164c3478e8e590112021405180350452037c804913f1e2e21bc0f686b3224a4d4c05383f303c6541c8c9406980d250c216eceef045a14bc79242db8096456c78b42d987820f1c78b838d1e250b4e7c5925485530c54a7182e4850b0e241de8394849b127430941ed80960f0426941bd871a4cec29592530a9207b43e1859c831735f469681c3194905de7858dd9038633fa0bad4d90316065c729412b825605d40d681b11882492c65a417597a2492c642412b9cc236a462b81c32496336a032c6370a1100ee007803b0c8205d40bb812b1b36011c03288832aa2539c62680cf01ea039c70e803508d206f465d81450796093423e8637097e48c411483191c49093601d817700ca003c0ba812b049a06f428491e30c6648c20ded55101ce220c626846d197a0664714406582ea04ac6cd817720e2467c01d86411a7606f492592d10e0e090c7128cbb00ca0a147188c61090a1d94590871705ea3a4470c80611c250a16076924b04860194838919f0e0e4b4471a865d075a1374139837c837b05d469d800f189a064c714412b807604ac0bbc175001e05dc9da81f282ef003c7048797249631340c68e2882eb06f4007817720824ed473181a102ea310213cc4c916c906f60bb803b0256003c6d280e72aa206f4618817d209106f60c0904882ef566c925817703e6003a0bbd3b511061e5a01dc00f037a00e401d91cd18ea09e40b58b5d160204bc6ec818102fa05dc6208d2d110636a213cc00f1c5209e49258c4d031a064c704839f1a7509e600781bd007200ec63a8da4837b003c1268279050a264c8cf907102aa02e49af8e3b037a32940bd8c1e850b0934007924b2486410213cc24324964b9a126d3b5182a554407382439a2206e612181bd037232d2121cccb0386366a01dc2650076003c01c9097239a2fb412193b5229a4ed48e694e71106554407390bb036e27b2121c00f0072473484b80650d4a039ca5b88632ab20b9c98084790c220b0c8249069095a2cec4f6834b071a1e7c891909d19cd019600780650d4907ceabd880b02ee062469d406580ca3694095c1552a390196007803900ca128c6d240658c260b0c8c68da48077513c032836f0c76141c844946d21ba3e64095885724063b1401d412b80ca141c1b79045015618ec84490dd1f3244e40958ec513da160c0ecc091036d04ae01d93b519650196283836f208a18ec838946922e20ecc9b684ae807702ac1b7800f007644e4659810b15620e1201dc45f04864b040b58ce680273e6454a400f80262564122824b03b207cc007803b132201944a38a4f0d361f0409582650c2a09e4a5f412b80ca004c4ac8245049607640958947149e1c7c4e781f30c760c648f18657046a155c126882d131d09e6270941683e700ec4c8805d12d2545c4c189770a02004c4ac89472266091415e812f04961c6a0ecc245002625644cb81d926b6251a0eccf99002625644cb803b001e26442d081d913da092c095816900ba25dc4a389690cd63eb414b94ce825724d4007803b1322004c7cc8ec51d061ed47c88959128e46ac032c1690076264484e81f2802700ec4c8800f128e04ac483801304f224d48e787bd0df601941b3921d12ed09e6061828504f2260c009812b120e030c4a3803b1322003c2e2889522f60dac3e5860506321bec46e8245284a12c4211898e850b23bc4cb4279818600ec4c882790e720e8c142427984f2030c31b917d124109e6061863722fa20f43fc8121227a445a009c0c300762644270805d12d2004c26286968027260c01d899100ba25a4061801b0026184c3198996802713840958907007626440078679112a1f1c83f8543126a01b40b4801282570aa413c803b132204ac8bf82c725d201744b485dd0e6d0aa60619173007626440618285850a25a213cc9470256265c315803b13221714061800f06b240943e3907f146e24d441584e104f218d43098d5f00d909fe00d861284fb05bc0004279807626440958997146e24d412285c5128e18ac1ac902505721f2438580c3131e082c43883011306048c31b84c52851004e0618013128d04ae1b780c30c66251c95b8bf125d209142ed8e9512ee44e4478898e8187030c4838a370186241c00782650c2a00ec4c88947126a0c1c12293f5131e04ac4cb85db06de45fc97482c70e6e07ce02e8968825700ec4c882650256211a061c0c3048904ae2ab805d04fd030e4a382650c4a003c30a803b1322168414d8ef9131e04ac1b381f3132e527c7a080c30aae09fa0f9c63922f904ae007803b1322099477c898f0536172412c86250b423e6449a89cb060e150c15c920d0f7a1eec3da82d90aae157c2ae87670e163dec13f85e920aa114c17e89968137349489c80cd0136137a01dcf99001e00ec4cb8947025625641ae8245049609f40f989831d8a18c4097826305a642da0f9c03b132e251c0958959057a17647cc800f049607cc4c791710c7213c413e898312ee175406288750b9a05a410482d30a9e098c84e89ed0c2609e49f182dd279a419497d427d80764e944cb41f38256256401d8997128e17647cc81f32896260a0f9c2bd06ba176409782a9229209f44f6412b8076265c4a392f306de184431c863b131e260c097812b27ae)))) (q (q (ReplayFast.packedGroup 6 0x4a442ba86af05961d7c01c8641097900860028ddf001235d407e813f004102de01b92250c82063a051c3d90432053c0b0806680df016402580051bbe48e472c80fb22490166004814500b202dc0a5806f001235d49258a73014502de0258f1d000a377c2428f1708fa0f1c05b414b828a016423e804b000a120c0438d071e3a377c2428f17001235d409f8037008e052c77784871d1606d471784d5192a522c41c83f3011208a48ad90b51e2651ac76383872785052e002814b1bbd01660a280051bbe01640dd8d071aba052e0e0814a837706ec0a8c0e7296d051e96884d5014501660a2801d00963c740028ddf001235d409f8037008e0164777804b1e3a00146ef80091aea04fc25d875d0ebe1b1c35e88d1060a4e0a00ec04b1e3a00146ef80091aea03f409f83cb078e0f3c1e08f1b1e263c9478b801d0f0e3bbc0a381310d921af429790ff0859051e0028ddf05ea06f47584145828a051a0a5c3751e19051e0258f1d000a377c0048d7501fa04fc868811707960f1c1e783c105b21aec78d8f131e4a3c5c29586c7267623440de8eb105ea3bbc3f287871ab905160258f1d000a377c0048d7501fa04fc023847d090a3c5c08b86c1028a309c05b4145800a377c0048d7501fa04fc08b86c50e7a012c78e84851e2e120c23e80630982051472c81471dde51ac10f807e828f08640a38f2504560de4769414782c200146ef80091aea03f409f878707ae3c6c86980b91a0e31f40da814702a105160e880051bbe35740d091391c5d016e17a807e8097012c0a28f1b000a377c0048d7501fa04fc0f6805b02c629ccaaa8d0718fa051c0a541ed800a377c71781ed034239620f6ce2f000a377c0da92391a0d06ee004806fa49601ba0c7c03724ba426c01c86c1268505461808f20829713547904145828a38bc0028ddf036a07b20a2d55b000a4e5c6ae400980b600249cf8f1a81bf3c9403fc7191d61002606f805b2aa2016c03f8f212a360b2c00c80051bbe01ec06780f301ce03b40448d0718fa0ff40a2846f1e261bbc1e2864106323bbc0a182290011051621f80051bbe3c7460388771e2e423c1d840ff81da421a03fc46d000a01fc26a848280ff016c2388f13110631f41fd801909d6144a00cc05b02b6037c03f801908e6419478d842718fa00146ef8f1d028a3c4c23e81df01ce341c07f84d51e4503fe068851108661d4206fc0ff1c5d006603f8f130096124c78b83891fd212540028ddf1c3e1b8416f8e8b1dde050c112805b000a377c023939f11063c6c00c8c7c8097016c06f804b1a0d037e7918005288d01fe237807f18fa11f478e80051bbe052c0a88e2f036a037c6834151806a00146ef814500b6011ca8d939f1e36539c06e8cc90112053c11182e31d15052e02d939f08e2301a07fc05b000a377c0da955101ce341a06fc39f00b501fe441805b80fe00146ef8e5901be03fc26a805a81ff3c8472c800501fe146c78d90691ab903fe2dd800e81f74e5c06fc1a11c5d02de8ad8f12810f00146ae407f800a492c6ae405b800a377c72c81ad1e45001602d8e59000a3c8ca2981a71c5e38f4870405ba76a016c0438d75249601fa051ccf31c5d016e02d8f1b000a3c8c0038d0701ae028c0e38f0c8147098478e8d75029600dc02d8f1b079600147918511145611f41ba83771dde0224114805880ff33cc03f408784c228ac23e8f1d00b63c6c1e580051e4614446ba936d0ab638ba02dc0f510c5012e0739558800b1f4c025800518fa034406e8d0700af41a478d400581be0012025cf1d00b631f49da81bb1c5e35d407f80571dde05440c780871e2e012c1e0925d029e00847894087837638bc07f800501da015c7778151031e055492580a3000e497410c822d11523c9202dc0571dde3c740a881bb031e38bc002815500b63c5c25080a30ec64c1c01680fb1aea479478d82d307f63c4c16d814f24b9016e02b8eef1e3a05441e080350096016c84d86c1037638bc92a93b51ae9016e0dd8e2f010e063c02b8eef000a0554114822d029e3b4c792805b016e3c6a0ddd36d0009063e00293b51aea38bc67980df81da218a02bc0571a0e00141ba8f0d037601fe9b68e2e80b73a947894057800a40c4a37400580b61e2472c80050fa6449471781a303d9001602d92fd031e3c5c02d8e5905fe037c777814d050a3c7405182dd22b64ce492593071e263c6c63e807f00ae001216ec18f1e2e0a1478e80a31cb2016c17f80df000e4c1c03f4285831e3c5c1ea805b20164c320c7c7d300b64c1c78e83c11cb2012c02d82ff01be4bf403fcd7500fe3c720a7ceef044a0a1203fce59006e053c8648eef1cb2053c0ee818f0235016e72c82ff01be11f424b84a11e3a3c5c0a7804b07824ed46ba80370f6e0c3c63e807f00b60162142c2dd1d1501fe78e83c1009639640a791250a323c8403f9069065a341c1f9841326a63c4c359872f050901fe72c8f1d224a3bbc6ba814f011201fc1148c65272e1b0492a8e2e865b3bbc6ba80371e3a2bc4792946b045a4892187c4971e3a128478b8e5905fe037c18791250a32492c7908d07271a068c717430f9e3a0f0472c814f08fa1d82180c4d51c5d0bfe06c80d318fa492c68341eda0d2341a06fd3b514f5028e1e582d923ca3c6a03fcd071cb23bbc04481a31aba17d471780a31d620a24085930d1e3a) (ReplayFast.packedGroup 6 0x3440f5423d89f649fa111c3e70cc6092c29485d507e908761b8814e81fb03f446a40d185660ac406880df113507360a581cc8433176c2de41e986e6352a0dac833283d063e1af8f0e82eb05d4719411788ba045a0c5c61705ad01ae035838e82ab17646ce414f86fa016c1bf414581b6228208bc0ed19f1043e157932281df03bc67e40df899a133c03340d18566013c2be80d11c86462c18f837301be4ba419b833b0c22043c3bd910d0809037e18c82af01010346159804f063e0c641b980d10562016c39385f10bda0f649bb952f08f21d5c3cb40d185664444027857d00e102067cc80de80b70ddc00bc08120de002402d80f306f241c48cf81171f322524068894f25d2063c0f48245042628744a6892b069e23f415780c71fe6005a08bc08106f20ddc08b900f031e07a401c4117822e03ccaa8808106f20ddc0a282ed05ce20e43088c9509aa1a420a2c00900b63e647788ab506962aa208bc37701e6077c0aa807e81a302041bb837901e6077c0aa95510012016c7cc8145037a525c08b40819f3203440f4837725d202040a7800900b60de40c58bf11fe2546c9ff81179dea045c1688d7e831703440c581e90102002402d81b5043107a61bc81e902b6463a10cc08100b624aa0dac34f11f9062e040805b129d0346040814f00b60de41bb80d1059600241188457022f03cc77a8de91d6e050c10f830d0e221af463695511afd0346040800900b606f2040c14f0012016c079837906ee55447cc811702960abc22b80d11afe29cc0cb808124f213540c541179f3203ccaa8814f0012016c1bc8377231e045c8bf8bf1143a06d42c7927903da2d041a88ab6822f0de40799551231e3e64004805b06ee045c41980b703db0db452b835116d507a61bb91771fda0afc5f780b11835073649f894f069223f20dec93f12560d144a7418b9e72501c6c882d11e05052e0a5834b2a61052e4ea8353160d0526673805f1989016ea73805a828b0ddc8378fbe80b70de41bb818b00b64ba407d8ff104e903ee9b680fa80b705140c5837906ee3bd400481bd0316052c1bc837700b607a41688abd05a20524563906f1f7e46c434f414985a20744315911909fa1f3436b81491d6e0bd40e680c51575052614b820900c23fc47e28e8f00560784123918d254a37a492790de80b7052c1688149037a062c0798377057a07b410e805b041201847f88e8f00560784112918d1bd2086436086c30dce1c5c952831304b2017c866405b85a2052475b805b043e4db48c68e3b004a1f6406486c31a261c5c189805f018a2b7210ed06f1f7e016ca278a2a84330b4414b87d918da400c4e8834b0e3e0abc8098af283db062c1bc837703d106f60c5837906ee06f40a28009104a07a6118805100b505168cf8144837b062c1bc83771de9062e079837906ee062c0de800903d24db48c68025021a032419c8ea71c4e33f4192828d014907a61bb8379031606f40f4418f8c66063c47441e99c22375a0decff11f7e4ba483781bba62629620dad4790c22063e08a86568317052c0c582d10011062e17882f306f20ddc0bb918f25d22dac7f88367148e48a49b68dc482ef0d741b380a48297052c0a7c0f310c5052e1bb8d7f1a660de46fe414786da0d9c59f41459f1a3e1c60d405b80b637a208ccef51e6e190c79e4117a6c2118a07dc339058e463206fc1db0011034671d817d1afd02de64381931afd028e0bb818b0326021e6428c1f03863102040c2ed047a081415a407f9fce3692037c8f506ce2b4202dc2f51d6d01667978ba72945015e02e8e86804300841a58347145100864f8835316e500769258537073e312a004c0050096002400e8d0701ae034406a8f1b18fa3b4c01090bd08e9008613985ed2b3d0076925800518fa037402b400580963c7402c801d1e36144479183cb000a377c0048d7501fa04fc023802108fa121425a8f1700de045c08c82cb00720204777865d00fe016c62a408180b2012c00e9125000a377c0048d7501fa04fc03781171e3a3c6c2888f23028e301a03fc04b0606087c03f865c80df012c78e80051bbe00842428f17003a3c6c1e580091aea04fc01b80470d82426c0378eef090e087c1168e8b1d623c940f3925280df00146ef8047001235d401b813f00963c7400e8f1b07961b0484d8021090a3c5c23e8059224a0de4044822b043a037a010c04b1e3a016400e8f1b0a223c8c1e5912500de341c0028ddf001235d407e813f008e02dc01086bb0d8a1b1c39e88d1097a070418488ec804300146ef8047001235d409f80fd00963c7402c801d1e360f2c2888f23016e44940378d07022e046416580390c8212f43ae86c711a2070418288ec803b01bc002944900de00146ae805900423c5c1e9804b1e3a00146ef80091aea03f409f804701ea223c23085b107e6007423e84b322b60ec49cd8fe51e260e1c2eb80811d8e0e542ce80670e5205843628eef023208a411682cb21fe3b4c792826903d100760108f1707a603d423083f300de341c02580051bbe00246ba80fd027e007408b81b50d8238bc35a9353286e31f200ec0211e2e223c07a804b1e3a00146ef80091aea03f409f8047003a02dca5b8eef045208b476985f31e4900860378d0700963c740028ddf001235d407e813f008e0f0424281c31e4602dc04380f501463c4c010958f07e6)) (q (ReplayFast.packedGroup 6 0x334a126c26f046e237c5a485f1082e14c2082c1650ca648ca045c1050115002e00592da847703145ab40db81b6097c151415388a2428a08fd043001d015e02b83fd053103e66508e17051a331a05ec509074101ae00a806b017a02c487283ff062e36aa05eca37057e005405890e5067a17f42bb913901f20afc00a80b121ca0cf4048914f017901ae00a80b100d611b413993bd09b20afc00a815f0bfa3fa4919406b81624dcc13982bf002a439419e85fd277a0b9c1758e0502ca019c7f18fe9093214bc0fe839100d503c60c48394816303c408f80f1276a0afc17c82b304e60054058833d22360c2c154850f018503c615f82e7205e0c5c058401582a603c41268015057e31d411d82e7062e094c17082e3067a18fc058948085c74e5c154c4d51e85094e02d83750fe63fb211dd39f20d203c463a81530a123d0a0ffc317062a019a0a9c2bf06de407c8e6814f17de4ab42cd831700ce4fbc39840f184a60afc11d833d02a6215489181ff01e2116c9284253857e09340a9823b04a603d407880eb01ee3e1c19e90091e8607c426a800f0012203418983d084a7054c15f825320ca0aa2129c153057e08ec19e9009002a019c1ec83d309521354239423b82a602c415f85990b2a054c18d83e104a603d41ba8067047650b2129c2bf04a6095400a942d070a0b8c17587352b150b8e17187e287c30f842fb431b82a641941c04153862e053c18d87e7066a0c5c8c7815302b6491218dc2bf0636018418b82e486370afc1ff833d002a0c5c8c7815b25f60e14a0187a50b6a0c6a1ffc2bf067a38f40a9918e8637135c254424d849a0c6c8c7815b04e5093618c824d002a15fc32e424d81ea09ca00ac2bf07fe28841ef82bf07fe0b9c0b282eb0472019c07a801509a23fa41268f4287ff0afc1ff846d2a9e11bc08e8fe90932101c19e93d11fa601aa203c59b04aa094c39d43ffa73e09ca02bc0570531058633c864107fe058402d919906ea02247c68f87293602a4422829887ff467c320800902c2016c0448375001e19e419082cb03be4b4427e8d9f019e039c79d8c871a261edc12f80851bd2029c35b83ff0e0235fc1aa82e3064609dc02c4405861e25ca1fec05d12e50b566bf82d51d1d0fd6a698244815b02b492240718c6e01c426291ff02ba11e21f3c57f0bf904de09b841887ab1c3c31982e087a30c3c48784e312010ece9da8d3884bb131431b95530ff1028e0b080a283db016c04441bf8a2e32420dcc433085e34220cac1b9038a071c0df8cac81f7207c6b9819518f5028eaaa906500b6028c07d85fd03da09741d1d51b2aad0976329803883db028c1e8805b06ea41ac1d980fb2a364db41d140a387a203eca8d837523324db412e91f303da115c05141ed86ea03eca8d83d123323e649b6825d23e6016c1d081ec87473e640f6425da332097407d951b00b6419426a8b790ca611da0f6c009014607b4419425d81f64db48cf8f9907a2546c1ba805b07aa0f9c1fa92e907463434264825c87eb4cdc26a820f1a1a09721f3cf9907aa031c13b8c2900c24f1463b92ed18d213546c78c8287ab273497692e087a329cc07d41099942387207dd2d101f63e641ba805b021200240ed827700c228c41e880e729a503ee1e880e7233e0c847cc837500b600241ea80fb1b490f560ed8a3104ee30a403093c518d630621e8d19f06423e641ba805b00ce0f541f3800907a230a45f893c518d64b9a1f3d56911ed0f5602d827700120f467cc837507a109760638c771b6e0f5412e89b9162a065468143d59d96371c17b8e9a83db0dac0f643d183b603ec50e8da4876730a4a63878727c50e8e1ba92e9041d0e8607f92ec873b0d44004438f98520dbc1c74395a7f2461c64d81ad15d50e3e83c917e82131d5c89e810906710c2e02d8083260e0c2c28480ab208d0c2e1598083260e016c8414083898e130c04142f980b603440f882b305f24ed484142f985f2016c157938f0ce90be602d80d103e23f9c2c693b500b61a920b9c2f9061605cc40e438d81a20e0a1c4ce8712e5037606e902686fb463c1bbc2d100350cb6083953711250c9681083a30b6e41ec21583e125090c4e240825f01110c3e275830d982e16dc48d430592be0d244d3423f8f5213ac11f4301807e4252164c35f057a18ac3c0401b80363e6449d401b861a24cc18283010592006ca8a4301860224f4ab082c98c6e13ac84e870f098a09fc8ca82c900010c161868933060a24c44978313061e0a02189c92f060224f44989593001d0c3e2d38301127a174431b82010ae6003c262865b072613e427184a727720e9439f906d17310c361828931060224f4007877d0f961d0c186892f09da169c27193b926a20a02186c301061311f44134305926e017449784eb213a425496392ae86030c1449b8301007e003c4988245018a24dc02e892f1266140422387f719a241a48328ce51a3e1464a65909c860b003c1808933125604bc3668281060a24bc25a8759234e3f8c84e82451262446ca9c4305860224cc7cc86cd12760a0400784ed12610c0618093a5126d0c061228931018a003c27d84470a0e3d848348d2485ff0fac3c184cf21290b7e181814e85bb25c402e89a285b718cc32a42d98aaa4f0c2a742d7966200ea169c34500110a167558ecd0512340213ac31901a20e1444c814e84e7) (q (ReplayFast.packedGroup 6 0xfc25a84f71ecd13361b781190c6618ec27b812f03a613341b384c10a1a00fc25a8df9059a39ba266cde7059a398225cd4f720ad046631d8611023212e4507849786de45fa08cc4970c7218cc31d861d0c220dbc8bf8119097210b450a8a11142626d425dc5590b42524c1a0820b139e21743d685172a4d12e624b84b906a6002225cc6330c76262431c863b130a18ec4a281190c76091477c8986823318cc1b78017210200e431c863b131209144c2894504160d9c75b91a1292a08546978118892f18cc31d858f092e12ec30b86c50972131c84080390f3112e631c863b099a182c319858f27ea17ca24bc63b0c220dbc8bf84870c72133430586330b1e17cc00b8ef9098d005e1b78fed002a439400b806a86d3064457e42118586417a0c8c95303221a7c5a1849706d20d4c1a889e7157251645a58b47092e16841088b5128221a72249d1d7256602921b4c21116a218ac5a181910d3e124c5a58b4704222d442e8849709f2139c1b490ab1f562d343e389e720fe47044738ab8892712e43da8f7b092512e624b85a109a1124e1088de316a10da627c89ee832308445a880a506d2124c5a58191169a254c1088b51092e1f843e3907f0b42217c55c84b909a3101c5a344b9892e0d4c9d389e683230844052849316962d0c320838904222d4424b83690c2a527c452862b030a06445cb44938ace175c2d6947b0a660184a0194da842308445a343f98416173c356421184222d341fc8513096a2bf43ac83f90a262bf409784f7234e38041fc803f169608444a986ef03e110963498ef50f6e37a2108c6cd04210fe69d2821196962d1c5a185df088e117c05280c51a361fdc89c946881e708448f1408baaa201ec0ad808b09a102ee68a81c31bd5022e236955101da03d4237842501e6022c71583f91ae21b8400481e31202279c1a58492811755443268611011611b423786330a1203cc07a85fd01da109407393d10e5a0e2c1fc84ad08a62dfc27380ba843715744b6898709da25ea08dcbb517ba2a4410d8bca80c7018c1688cb10972046a179c1c30df10bc69c98120810f4ba410782f11e163b5475a808704be10b2178c72f05e637746e68dc31baa097c178842c85e7070467a8cfb1a0a097c179842c8e5f311c0e08c22847b08f400740db9e0a325c06d8e008e4f057c393406787c605940334729897a0af444043d19f320f42182cf9906091c6e7cc94a28e333e644fb40599f3201620e6cf99039906f67cc81bc85bb3e6416e40219f320082177cf9905dd1c5e7cc8f2e83b73e640ed45fb9f3217ea0dacf9903691c467cc94aa8e1b3e6458947059f324072381cf9914611bf67cc8ada8ddb3e645f946e79f32504a367cf9910651b267cc89c68d8f3e645fa46c59f32558a361cf9913d91b067cc94668d7b3e6497046bb9f32509a35acf9913951abe7cc8ee88d573e6476246879f322272039cf9900e519b67cc8b7a8ccb3e6462d465b9f322732322cf99102518867cc8b348c173e6459345f79f322a6a2facf99148917ce7cc8a8c8be33e645ad45c79f322eba2decf99134d16de7cc8a2c8b6b3e645e4458f9f322f6a2bfcf9917c915f67cc890e8aef3e644a745759f3226722afcf9912e115767cc89a28ab73e6440b454f9f322f822a5cf99135515267cc8a568a6f3e6458e451f9f322d02288cf99167914367cc8aa28a033e645fe44f39f322ee226bcf991781134e7cc8a86899f3e6455344cd9f322f52263cf9917ad130e7cc8bc489833e6454f44bf9f322fea25ecf9916e512ee7cc8ae2895b3e645c244ab9f322e8a251cf9914f112767cc8ad2892f3e645a744939f322812247cf991379121e7cc8a1689073e6450f44759f3227d2238cf99144911a684c86ed09ba0cfc1f783f1058e00c2233c993182a0e0474980251562053a22ec15b1106482ca3b4093a1ca024ca9e401d94e60072216c9dd0297052c216863b08ba51944ef445d88ba052e7cc89e313ca052c4ea87b911f9052e4f284fd1f32278c23387c70f9a41fc3b9814b13ae23f4853843f229d052e7cc814b13b6278c8d790d713c2186431b917d1381119e4f2952d135d052e23e814b11f910b6216845d13bd10b64ec8f9913b6278c21684ed025a275a0a5cf9913ca278c4ed84e713b21df43e587c70e9641fc9ae84631382052c8be8c1713ae14a44d74463a40e48ac911958713c2275c8e189de88bb3e644ec844713c611743df877311f223f222ecf9913c6168422e89c111fa139c95e866713aa185447789e088bb3e644f1885f11f9114e4b2805d12f5036e0a180da87f70fec289444b89ea0ffa148cffb0521110e1878900887300bc013858286270c4c4d0415393fa054c4fc8447140110d65d8854a83731844958415982b24a82084cf290372342c21a8f2681f303e40844437a9da03d497d44338e4204bc27b816b03a647aa217c5a7174a0bfe27582fe885b1b344f0442789ce1066271830f1281105e82391392299101e273866c87ff0d7c9d98fa70f150f862558e5b0d9e31e218dc5db05b10c560b49366862701744b7418b8e661c14a888e2103150bae1a5923c8277016c1d0407d827204ec03e802d0056083c16c42e3a76a4b9a151c2a3207a39da151c1c5036636d213dcc8518fe144464042539af235dc2888d7c845f1664117928704f5090e65f82430dfa) (ReplayFast.packedGroup 6 0x330203dc1352272032c0669239229a01ec03c8029004e1a2c1d8820f018e155410b422381ca031423e8223096a26842ec8263129a0d24357812f121a31d42d9879d1981088e23e80e5018a13347f1830d0196169c6028222899b11f43ac84cc861b11f47f186ef234e032c6609245025e1354186894089d351cc09a91392472333a25cc4e312dd1126319828e884b186421244118aa61a6c3e087cf20aa470c4b980732445101e2a5857d0aee174ca56428f851e043e366854b0aee18ac122827500361b34068800f01ca0dc427e87a103b60e040a792d1021d0a3e36680e5051e10ec1228cd504ea006c41f84e10cc10a3e1478406881309d4391801a880f1b344a880d101ca15cca4082450cae45b44cf83030e22216a147c6cd001e039427a81e50f8e3e942b9824519aa45b4908801a83cb18a41b2867e825b11f40978f7681cb003c1478963025a257c07286cd12b90396147896301ca101a096c95503ca04b44a988d701490c06208869e825b0a3c4b18409025a0c044ae412d88120a3c096896288130fac147896309d64da2147c28f12be07941878953235e1ed47bd84fd2aee0a3e4aa81e5061e254c2d3840909c60a3c2e884f90cf61f2c3a1935127711026147861d0c52189c21d869f098a5652147c28f12b9101e1878368873b01741828369069224042ef84530c2a088400d839d297e1ef43b3800f2822476a1cec05d128219042ef805709c2003c22f8eb30442006ca0b843b007e31d409784b51be10e3e27e939c86b711f4097803f18ea449a182c5df05b908861108345051f0c3c02e8952844308842ef857503ca0a3c1ac83050cda15dc122826704961c745278169213a0b72182c6410e090a3e11085750596076c320871703ca003c2ed86950bbe141c16e86770f3200fc2df84b5048a1e74a39422185960884165861720b6091410581bc84430c1c0de41ed9fce492c13b419f808601740f68297049e010c4b78cef249616fc9e38061033e0a042de8619044213841864221929a16f48bd89a906de0fd20cfca3703d905de3698508808707b4021819f051e05dc11081ed00861404315830527ee05a413281d3172e16d2182c28f0a0207b4021829704ca00e41d08808851f05dc1108367008607b414b828f230a0dbc13280390742074c73084fb0b690a3e02181ed230a010c110817703da0a041a88367052e099401c81d307420dbc7294221808607b4288819f873a28dc140404383da0a5c0218221033d08c61b3812f09ee50e48304221873a0a020cfc1770ce2144413286d50b6905de28681ed052e05dc203918506de099401c828117e20e3c27381d326ba0d440b4819e82ef295428680a5069616848c88177057a1a6ca6887c10c32561c14084e91f6629da021c5b9147646241028fb30812094420a8735008507b60a381ed145e16dc486826509ce26ec2e4836d03a61124228830f140507b61328147121a16dc0f6800522fa0a049ae87bf14161dcc81a41ed84ca051c48685b70b4226ec4f9856d0859051e1ad884504b2051c0f68089029e177c5f480e9106a1edc823414783da0c141b8800906b602241b984b9060a051c1ad85a5135209144a685bd101e20442e28e5f20aa3d04123834f0f960a0437d87670462465c14785e91cfa03040698221079a3524aa444b9a76a463c140834f0b79051e51381471549101e552850d195229521adc30500120d4c288850d0a020a6c123866b0b690c16203832309da0a6c13285a504b2177c1ad8639060a0d1c19586c6860b0c8c4a683050b550d6e203832309da091c14d82650b4a12e44a6830512fa0d6c32583268973101c27682650b4a0d1c25c84e70ada3a8429e44b9880e0c8c27682470536169412c85df0a221b1c1ad947d064d101e27684b904ca101c5ac800522fa153a203c29b0b4a19cc3c8907f080e16f44af8543000a45f4140440785361694339878f0dea1e4483f840723c21442203c353080d153e14082650a9e25f42ac80390d29153e123829b0b4a19cc06287910f1e41fc37a85430a9e465a2acc5a512fa16d458d8bbf06a6101c82c8fb88a9f0d9c28844ed848a143413285a506a6101c3df87730a1a099481a8a84897302ac1b780890536143405283490011118e00292f2889313f491d421792f626644c383f9048907be73a895b1e71046626380c70982130c1fc8f9a818736cc09b40178bde04da002c633000a099408c86150c721844061836f092e4bdc01c80170012053c1a9830313ba286450d93f5136d0466002863b0c720464308836f03de153c19b91b70972004a002c00509da0dbc2c74005842e15640a581190c6612d44a6851106a6139c23187bf0ee613dc8538b1b089200122c7c63b236e184419c8f371bf606ac0e08e7114e6347a2acc611092d13b6319863b1fc600fc10b80c709da4204aac81f10aed13b610b863b007e031c10b81190c66420400b8039099b2534187894309da250216fc38114e6534a10bc4cd06de11a4266861106de0b7c31c863b0f124ba40a78099042e52f427381e907e913469b08c94899b0dbc97b84d50c220ce2212d0d70a86110a16fc4cd0d121a1408c84d105be04bc21244d18c6613441b3850c89a3133430881190c6618ec25a84d125fa0264097887b0dde37ea268c689029d133684081190c6618ec266855d0b7a))))) (q (q (q (ReplayFast.packedGroup 6 0x47348d082de81c7058c90580890bfa3ccc79e8cdd04c2038c1e6822b018e37a4023920b0112049caaa88a3190d02e604485fd017204547998f3d19ba098407183cd0456031c425884f1bd2049c152411588ae473415f8fe9093229cc1c58a4d06d60ca205cc63b0d1e164498b8532816f028c0b1920b06ea556407394ed0ca20fd4967870e81370da41a5870c80cf090403380e707c6058c05c8653020a04541ba811724ea0c8431e809b07ea10e4107409b8da60024837863d262e2cdc0f18277016e026c21641178482019c0b1865307c6041408a837526f24ef408b80b90fe60224004947706423fb438c86c3039a06ec7998c8704be1a1c22090a484933abc6828f191e2a10c454142239bba3c647888c7b025e0fea10bc6110ca20f52104c047006a050c0a241eb8632028a0ebc7891bfd07569bb813683970b5400441bd8632053a0d3c4e706960b220c5cf61031639b40d68df7034e496471f418baab2039c68d91a70af5052e1518de4825b15e41cc85308253463c00d411d9a3e147468d401f803e10ea04dc36b0e3101ee00f843b00f613148f1406f80de26a403dc319043901be2a5801f0876039430a806f12221c6c1248d350f7a1eec3da89cf0e663e444a88327294e443c8fb899e80df152c30a85a10252039200fc01f013601bc03d89a9025a269408e80091f660e7208ec11d025b01bc00f80e5048a0d8404d82af12a20dc40968380825309144a88cd5057a3ecc1ce81d6823b01bc00f89a500f626a42a5809b01ca006c38885ff0f7616e40c5895080f7007c0378951003e03941ae812f00f6087206bc0e50036201c122407b8c62039415e801f00de152c181831905f61c2400d406f80de039403d82dd048a100c2bb407b80de035c00f807b08fa0bbc122406f8c52007c072806f023a006c0de82bb0c3233548b0411d803e0c2406b806f128209d402e894a821f00c408e874480df035c0728faf0036026c9d380d701ca3ebc00d8dd1048a0c6400f847d18ea0dc403740d7801e035c27a862901ca09141b185d3204a1f1c00f847d0e2e0dc414c8831003631d46f4812f129a109c9ce40d7801e18a4072824506c6174c81287cd0dae1f2438587c70136007c23e85df055e043c418801b18ea0dc406b809b04b2039425a84b709662534408880f057a04bc17d8dc9175608c206bc0e5048a0d8c31485d3204a1f1c0878831001e13d43e686d70f921ccc34c824b02961ecc3ef8609129a1fa43f68607091a122ca93864902520f0c11681d52616149406b81ca829705a400f847d01ca09141b186290ba640943e3810f1062006c1b88c75001e13d483f814b290a25320a5d1af213a0e22087c01f0e2d026e00f80e50296026c087854b03cb26a430a8216821f026c0a5810f001e03940f5834903ca18544d0820911d507ae00f87170137052c087800f003e026c2a5855d0d7654943e58767048a0a6c33986768137026c0a5810f003e039410b81e5869234d43da8f7b001e2dbca92894a813703940a58249021e007c04d854b0aba17140f581e5001e007c04d854b021e1574072814b0446076ca798576844754943e486990d7613d430086050632088c24684910962108c2ba83a70ced088e18c82cb2a4a1f2c4e784f50c8a1814320847d0c36088c25884b7096612142118575209a1e6ca9a82a108aa26ca111d5250f9a1dcc3e4869909ea212429041e5821e026c2ae86bb01ca198c301814b0492007c2a585c5001e54943e587690f8e3e9430381e483d71ecc2bb41e589c20f9426e816906ca0cba04dc6070c0603940a58249021e003c33183490b52026c27a83ff03ca138427181eb0b8a54943e587c70ed23e9483f83e525a61faa0f5c30f12d90796475894a813703940a5810f003e026c4d28cd50ac9052e087800f003e15f448587db0fae24442e285a12a4a18a427a84430f961f241e884510e861d9c385939d1f6e37b447584650dd2179448685890c0e076c25884b7096608ac18c84230dd610b443885fa821f043c0a58244821f043c3028223001e007c23e80e503ca1c6402c81cd03b613d414780d106be1e2c18c808903d6184431a825f144217ec028808b21ce220c1d288e283cb007c07281e504ea02020f2c94d089626a2087c223001e007c07282450296043c20381e50b5226a42048950821f09140a5801f01ca01641a4810e8297088c007801f01ca15f40a5890d082209d40ed41e589ea0ffc2bb81e5203234d2111c00f003e039432087170152016430a8d350f6a162c10bc09b29862542104c30f0971026e039840480f718d4147401f88fa039403d809b003e2464122801b06c215442bb401f801e026c2bb807b01360394122880700360d842d0894d084e185431184b516aa4504a5f894928221ef42ed8639003e10b204dc07b01ca082412288070036085c03d820901ca09141ae8223001e09142ef84f7049625f404d83128447168423e89192776006a10bc35b001d0826072807b048a003c27b824b0bbe19dc16e809b818a545c43a407b80f615740728245049615dc15e86770baa03141fc85cd0aea08242e1407b848a003c03d80e508fa25ec22485d904c6250c1a283490d0e04bc00d82af0b6631d458c80890f3a15bc9bd407b89ee031404d80e5018a0d8423e82230c661b3403d8d130d16031c097821700fa) (ReplayFast.packedGroup 6 0x1367288f0508b206c402640c39bae3944aa481a1223e389a026d11f19f900fe0af808c805f1fc46a74017a0de4404319944f005e005c01f8a8b17a62c94082900c802f18cc02691df289e47cc0c7841724720e8c00b404d80b6513c061402f809a00bc088906f11124034017812d074e013431991df1556002429b8351128504b6026906f111204440968f2b1d720a1c14680891fce345a082d4952342195a026d44f0c6605640508416805f513c026802f020a053a017d44f009a18cc8379101007e2ef47cd84b1005e47cc278916d15da18648aa90211739047608e8ce4809b18cc32a85570cb204b40178111289e1a3c2e0910120de477c09a815703760a1c044849b00b6143c02684e105ee2ccc3108ce9155d04d60ab88890d4100bea27863320de142c837802f022204d40b28f2a826b513c8379101005e2f7401f8bb3022203140b28f371a26121409a8de882cb0d9c594402f8222513c319868f0b8247cc278910120de00bc2bf84f3007e0e9c0968f2b05b6155c7b8877f202a40ec3c98a7d090605942f38585087a0a340c141658b220a1c1458eb91a2e492c117412da89e18cc347859120de0ee409683b6805f513c319906f0a1600bc270816511d218cc3e8865482cb0594088944f0c664404837803f176a0e9c7958f53020a0f8c88b818b0307525475c41658222513c319910120de155c0d583a703063cac0c986570c66155c0c181652212062c75c82330c25062e143828d0112457468b4183a2120eda017c111289e18cc34785c10b324404837818b1e72060c2ab81ab074e3d3c98283b91cfe348c017865d051a4c2475f41839eda4a047a783a7176a16840c1418b8222513c319868f0b8216648f984f1220241bc27591f50316142c0e08bb50307060c3bc901520fe1e4c41585e714fa2b5414b8a3b140d070622f862d074e3dc47a387790efe41fc3ad86670c0a186424582ab1599062ea27855703164404319944f0356155c08891f30caa0e9c8378e7f1e560d8413c41ab8aae2ed40c5c03f05b5060e4168b168223513c8f984f120de044401f818b151e29fc1d381931ee21dfc81d818314e20b6c94081ab09d63d3a0d5d44f022200fc319818b0d1e165c8378a8f14fe064c7b891f309e20e9c3bf903b030629c488084e10649062ea278111007e18cc34785c123e613c4837818b014a06ac0e481df22ce07020efc4470bee28fc1a291671d450726a2789190221070622383f722a23dc20d5c63303160294a2781110d1e17048378a810356246451c41bba2623caa0d5c03f032618b429384d30b4218cc2ff860f0f7a273c29f86f308fd064e2ab82da83170444a2786330d1e16648f9906f03561994269844703161354122819309ca09fc25141ab822218cc2a281ab04fe29b20d5c1110c6647cca27803f0d1e165c2cc910120de06ac26a818b867e53240c541ab9eba33449cd936b290d062e00b92390315064e7a7939b1eb90446a2791f322022a442608111014a13242349139048a139c0f7922124d50446191863322022a0c8378a99074e513c28581111e55063e97e88d8831741a489c8c4e82fb05fc6bd817d1c6d058ea5b814e828b44e4629413f89fa1b3a09bc36b06ce26fa093d11f0701045e6ee8f0b0356395a03ccf4d00923b0203bc07900ee15c208ac38328f2444405040fb81662532071c05b01873f9c06140dfa08e4c4409b40b780b6119c88f88348143022c02d804b02c6021c00f918f00361bbc83281df20e2467c06780e701da469c12280a1041e4bb410383db03c639749bd40a1848a007c8d3802f058a4a9c309926518560ed410a8f6301124dec9fe93ae810f012c043850901420dbc0a740a18dde021c284863300961aa495392cf0d9a00fc06391a709e2058c0ef80e720ca016c0e88111016e0bfc05040b7919e02dc11d82850696037606284c2816f029454584c1025e0d2c6ed40a199ce05ac05080b71506110454840b78f1a1c8436b8fbd2a060722050cb8114ea0bac25540878dde02dc9778435234e012c0b181df01da039c8cf907100b602841f793d11c1a11ac1c88e7f24ca0ccc976808681431bbc05b92ef086a058c0ef80ed01ce467c838906500b64c8405092a71ef20372050c27d0141037697784350096022c8c7805b02c64a9c93285fd01ba4bb432d40dd80b6085412440b78dde058c0ef80ed01ce419402d804b016e4cdca0290dd2642037435486cd007e18cc95380c70d1a452c10c82b71852046401091d504922e8408d832b2505037621a80b72442058c0ef80e7280a41949908cb721ba05a4377864101da033c045804b01be038c0c58f051b26325c7a88041170e30e411480370326063c06e40e38116037c071872f06e23212071ccb70c82022c0258035022a038c07d81931ad236246c283bf028903ee07d8f151dda3c6423583bf0452088c7fc41159a62064c6ee40e3828604fc6b440df80b6358c63781931da102e679d8d250382380205bc6ef02c6077c076808b09b6137c149843519c1019e2688dbc8097556c02586ef00ce058c905804b01160dd418c831d03d6037c073801b07ea4ffc03081ca80cf012c01f837520de019c0b1920b0bfa48e473f8a2b2342031ca698a9921162a2a025c0b702c6482c0338375009602e408a80e320de468491c94d281c72c2407141158da6)) (q (ReplayFast.packedGroup 6 0xbe402d801f08c6004400c82e10006135405b40198006002c06882b100b6489a008c00305f2007c19d85990b2a016c0ea400b855e0be406882b30006016c0a780b103fe002c37f83d9003e11e49bc80e5003e016400c400b80b602c417c800b0106007a005c00300b602c415782f901a2003c00f80e5224a513c02c4007a31e0dc2001cfe70016098402d8009009a030c00580ab06e6000c9da837106fa353a001c009009a000c08982d1018602ac1b9812906e1000e005800700064ed46c64007809a002c01290f3043e4ed46ac4003805e06c40d180d3009a0534061800b004a001c1b980111a7e364c0858111231e1e2489f847d1b0e0f0401a81dd2192430c36f802300060c1c0628836806b146426a8d9080471b7436f8713184e008c6c1852f1b2900be0268025001643cc678821f00b633940a6802f018600240558373006e4ed41b88cab231e0b449d0803500563c1c68f4037a51604b40704035806e001c7fa8d270a5e34541e386d0805f013402d8ce5029a001c0058025046e030c0048259055a09bc9458c2500c233c410f802f1a2e3e0c68f93b519560b440318fd4805f0134012806119e2087c1378c2500b64a2c12c8ce5029a030c004801119560b440038fd507860ef40c18d2680234ed4005c025046e030c026800906e6016c0248259055a09bc046801103523f9c005928b09024d14030822d006a011c0d291dd01de03f4017803f1a2e021468f83cf286902160af88cc807f00d4937820d0d66436a005c08d002206a402d8049055a420c012826f055e096402681a50186002405583731fce4a2c922848100c24774077821f01fa00bc01f80d91a3e345c10f8035008e0f04242812521aa002a008c05b00920ab4841808d004a09bc1578259009a069411b80c3001202ac1b980e918ba3f9c01a928b248a339404280a70d661cac35f86cb18da353c0648e79007e39c406781310022036473483c110de0eac10f853b1f82392a06cd3d3020e09c442640cf88fa450c1eb83ad1fca53a201fc3e3007d0326023822d1e7e1d4c73687271ce1023602d8db5004a01241378c4901b200d41578259009a0694061800901563f9c0038cc1010a029c35986b70d621c0436d81dd0192079c6e2821f0119032602d8025009209c415690831fce49141348fd900b601340d28db501860094024826f1892036412c8fe71982021405386b10db6077435b87010d66001c01a82af001202ac064808da1aa0eec0468371064622ec699815f075e0f72064c22d043e380c4428dc480933f9c02680cf023a371410f804900b636d40648c4901b200d40d280c3198203dc35390c90d624d4c1f98135270e5004a9d8e030bbe0f7c1e98dfb1bde190c2b14135a48a3d0c6da84890a3613546ff40f781560dc402d9245019e36d40648c4901b201340d2802501860cd40ac86b10db607740b280f7026a122207bc23701ee4e1c15a81571c0617b420583c91bd505966fd816507b9056602d80cf198203246248025018600249a983f302b204d40ab8df71bf605969c383cf1c05056602d8f43198203dc159848921b2113c2648dfe82af04d43c28df6823b018401240cf804a018402680cf043e016c7f391dc819f055c02380c900b601340d28025046e030c004815921623a2415a9051019e03dc0b280fd03521204244802f006a062c0ee811d0a3611b4691418b834a1b7436f8f3f269e4d140c1c52f1a29059617a806123b9056602d804d004a0acc0ac82f500c2032c8ee415982ae011c064805b009a0694061800901fa056494581652a6606a4240802f006a0c2c9858d1f023a0f3c9c3934482cb055c00480ab06b20a5c216834f0a92147c0d481ad241e091c14841598566032a0abc0c900b601340d2802506e603a47f3805b004a01340ab821f00c2392a0abc05b18ba00d494581571cda33940428047004a030c026800901fa353c0ac8e7902ca0f2c1e28e7108de39920b2c0350d4e1ac4995852f1cc9056602d8e6d18ba33949458035018601341b98557079a3cfc7fc86b3226a4d4c236932682af011c012823701860134004837300b603dc9c382b51cf208b407e8d4f061639c489a83cf1ff104d61e683c5268a14bc6f5412da70e0932064c05b24960322074d0f31cf90096074804d00b600947248009059e030c00d4025818601340048025059e006c074c37305ca0afc08840c9a71e4912012c12d01560dc40128fe719d6056402d806b009a030c00493b503050096858813519d603a488f80c91c2a00940d081331b7104d60d48db92012068c70a412d81860134004837300b60964088832310b207b409a812d02ae05940c1c3771aa905969da8159835236e20abc009059e08941aa87250dca07da096c00919d60b3c1aa87250dca04b491f81e129be33c209ac0091c920b3c1aa87250dca04b491f81e129be392a096c2cf044a07d2088c0ab06e1030e02d80c3020b314c92581fb0d49030e02d80c30cea3bcca5084d521b9030e88f80ab06e6016c0618105022213542dd82e1107221649634111a76a3d0a082d3b5020e447c004805b11c20aa488340c380b6447c0618009220e4ed415440c386e620e4048810702e221641789111007101361b9805b009a35ac9da80c2809b0dcc02d8e51001e030c02687d320963c0428c8f0320d233f40d184d51c4d) (q (ReplayFast.packedGroup 6 0x206c5d0916b16bd00fe0168021003e01340148019002e268430a80c71ce62d92016c017003200b41918ba100522684010803f002e2684010821a807f1854273952309ce45ac7a290a6805b005c01080c7005a2f9c002917d15ce0ae41b7800f00721a5408d402d86462e8401480171342031c00c836b242e0134007402980320c3c2d380210a26011c0638029005a0642014c0190b4e0c3c02380210a2613dc8ea8017134218540638a37159e3b0c3d780291eb100de002917c805b0d74041402989ce1dcc8b54017802e00840178029007e4d92014c02d0c6a005c0b780c700421e24017802906462e8401b800300ea0284838919f06ea546c23c8539042a197499984eb099214bc97693851c8e054c0b34075806e000c00b802d0c2200bc31a819b02da008401483231742012426483850ca244f4a2191a108f23f7c7b74049842e0e1201bc02d0c22005c8bf802925d20cdc3988595215100b600b802f00520c8c5d08021018e09fc3098333005a016c0509231291611e432a853925da14bc2648e47026e2d4a016c0170c260ccc06380210f1200bc0148323174200b42648117006e0dac6f3812b1cc204bc0c68986805b005c309833304fe031c0108789005e00a400c85391c5600b44c3800f12da04bc2718dfe805b0134188924b18f100a600b917d0c6a00141918ba10042031c00c802917b22f2c4c3836b1646139c3e3907f245e28dc5094029802e45f400286350336031c0a0806100424ae4983832317420064097802917ce2a844d284e7041637fc2648dc28053031c097801722fa18d401092b9260e187415f8323174200641b585cb0d061f1c83f8029048a2a44273922f1bfe48144dc4029802e45f431a85cb0c3a0c8c5d080c706d61a0c3e4870b0f96273c097800503360504030802125724c1c18c82cb0c82082c416862f10e2370c6dd83c30c1a13243d588dd26ca37fc84985190629005e03a8019002e0c64014854705a62902014c049002e0c6403a80c70c6600845af8b570c260fe487792cf06361a7a00bc075018e18cc010801716be2d5c05286130cb20fe448f92cf01421a7c2ed82d9005200b40668714802f01d4063801706b2008400c80491516020c5484049818e0af402480c7004201d43198bcb025e005c00180890c26046c967807c8093008400c8085175a012400f4085804200640638075002e0d64041407d8bb601f416c92bf26f501ee27b85091e7501d601080c7003201ec5d08b7516ca48543e3907f003e139c9ae922f158201d44f8407b818e31a4010801900f62f645f38083803e0206219881a80f731a4010801900f62f2c2818b67003d01ee06380210032069c00f407589264e9c34f40638b52245a010c0c700ea0c3c010806300f62684040804d007245f436982bf084213247f48473093e066c2ee8dd1297a01b47ed852b2569020600c896d134a003cac9897a80f7008403d84c90ff101ee31b84c50caa00841cb91ff099211ca03ac0c7061e02040318c69004213c400c80830f161f343b980750d7a01ec1a58b6519ce429a03ac01900c600842788c6901061e2c3e38fa500ea161c2d38aef0321020e04086370c260adc0318c6900322f9c5d28bc716ea10bc4d284e703a60d2c0b59191033a1c7c089874302061ce203ac081098a18dc32a855700c631a401084f100321e2c3e3907f0ad2066c7eb84a100ea0972040c06318d20c3c4d08b2b0032020402f8b112b262d5a040c019134218545d28b750b4e0af4a68829880434374031801908be008425884c5134247a430a808106462e847b08cc5023e0dac026921722d23e148fa40819342117c595808102923d82040c4fd17f1008686e845f00c604042708021157e535c25489a103360e9404090451d5241c4687408188be00641918ba11ec233141b5921727d6169c1058a748043437408084e108be018c00c93b501022684010832317423d84662836b242e3cec8fa91d500060e8428a4021a76a020486e845f1d524db401084de810318dc29a865480430fc486e805b231a4cc4086870f05320024617802080ff38f40a74063a69a01662838bc2809b00642738b948093074c27d82ea808f006418791f4806f00648e589a48047008c1c240358b7e10a4abc842a805f0dbc00b402581be20d200cc57f003213ec2614019805e12fc26180c70c5600640b4857f0aba074c5cb84c080330064261857f005e12fc01284c909ba3eb41f286ed018e18ac3a684c0803300bc25f84c30ba2031c7da857f0f961d2c00c84df07d612ac29484c0803313040b4857f005e12fc063862b098600645cb402f804a00bc28384c1018e0d9c1b791c720ce130a017c881098e00d425f857f09ee00bc1b7906f023100be01784bc806b00d42638037098100d626385030c62130490987c71f4a0dac25e8729006a400a01bc03702d201b401fc4c90d7100de281863124261f3436b836b025e03740e7402f818e131c017803582d61572017c4c10496037443a4025818e12f4260855d09861b542bf401983a61572008c011003234140d78f0a8023394c66c81c71cad002e005800305620acc0088033029d0046008800300fd008e001814e8017002c068800326fe053a00cc1b329050046001801126f2016c1bf800b055e0be400d82450eae002404081b525d24e841b681ca8023) (ReplayFast.packedGroup 6 0x1a9206bc20301ad03c670683f100624ed455880f102731ae400840f187e215040fe82e881af035c2c9859b0b2e319c1f593cd20ca178a06bc3eb279a41942c685970272421411e8b9a807f069401f8cb5036236a205bc1950485026606b8bd0806703c401984f100064bb492580b7049e008c0a680990b19053651b80b7004653b401984f11c7a420a078c0b7006613c451b8bf1153a446c41a40b7806613c409d4033806628dc01c80f1000602da078ca37006600e41d092ed249605cc9f48e77029a03c4659414da7264022065c7572b1900ce0078a37003601f41228033029a53b49bf82fd01964d8c4a18677130225f40c6838f237a13842588696829b01f4122800f146e006c0a7802300060674838813501124d8c0cf89430cee26048de8307071e145c77f4033848a28dc00d824f021a0494030924b0066048e00580090112008c0c793af05a223ca019c24f024a492c0868061001609140078a3729da4dfc11c92d11fee00cc04491dd248a0a2467294cb0a32347a08cc8191a4103ee2e285a101f5040603e850881ff2dac55b8367148d035e40a93ca81a7004406980d725a2081417640d781a60044838812504a2035c07a81ff0e8a501484e846081af002c614811881a7002c0ad818f20ca166408c407984b6097c723889f038630f203bc0c50ba214140018359011241d46928c111e0a39dc11487cb249641a489c80cb00f2167c0a683a90bc6325c7b08e4500ee3b04141884326521b8c3588445263d018e001824500c6022414d8903049e067408083a11e8638f404cd2711561018e4a1898100060914031801b057e005c00a806b013225f4042816100a20e8411a8903001202249bd80ff01de097c0e18c9680c709144c089430cee000c30c80d30202240c1a7806281a7250c15c8981000609141ac81230f961f244e7870b01a6035a091c943130208f483b41018742008a06bc9810c560d64181837505f6048c7a140d3848a174c925906902520214069855701860a5201bc4cb006d034e33b89030fde25f2043c08706a20d342474087935a0d4c2fa401181ae0044051907102aa064401c800903b6059437380d30202021c07a909508c105960b2867906e1055600880090d56035c838815514e61c0c37e813526c506be66e808482cb059400841a989aa11dc3fc80a0802306a40aa80d7035e004435581d30366447c38194610df906ce0d48380835f055406b84d515f6008a0d6c00b07010046008952b112e492c0838a928353055406b81a9035a16bc3ab8022835b0554a9b81a909aa3bcc06b41a982aa06a4135902c835306a40aa80d72a5606ae08386748353000c06b867502aa015465981db0b720cb20a2d24b0289069e7268c37034e07140d988971a5231120d3c4ef1c99069601f81b3038e32ba0d1d25b01090686284934901d1059606b80a3029d055600480d703420554051816500720646074821c82cb035c37e86ab09f605543819239018a334c0c080ff1845055606b81db0342068c08080b101d20554834802302ca06441208033028616320d0c0d70dfa1aac27d80d7213a0684a8587710e9614a438141a386e2047a0d0c36906960d0c24e40d781ae007c0d080e50036035c0d1819b001e244c4d48981048a235c20241a3803e068c069819b0e2d068e0cd801f0a0e1c5a06bc01f0036039406b81a30a96141c31d86810b7a091430b822106c21724a46871f0e3a273c39990f10aea099c2bb41a38036039400784fd0576068c0b487df0489068e84e83048337007c31b819a834302c4a2540e1802a002c070863e833b000c92592ec8027177c009402f8bbe00ba01ac5df0069005e13a801683370a3c00b402d805a005a0c9d389002d064621b8016831f117400b418d8bbe114a049c093002d062e3f98016802b005400b41838d46005a0b6c38d002d01ae035801682d70f9c00b40578bbe015a0b3c8a7002d05963ff801682ab055400b415f9fc2005a029c053002d05767b5801682b309cc00b400b8016005a0abc5df111d04f609e8016805300a400b41539752005a0a4d547002d050e0f88016826f439400b41358bbe4412098c5df1e8904b6835801682574ef400b41299dd6005a092d123002d047ea3f8016823b116c00b411b8bbe1b0208cd3e1002d045e2ef93848227177c5c141118bbe42c2086c855002d00f601e80168217177c22641039132005a080d4e5002d03f6a16801681ef43ac00b40e98d9a005a071d459002d03862fc801681bf4f5400b40dda1c6005a06cc5df0fa9034e96a801681a3080400b40cfa1f6005a066c5df0b0103262b38016818f15cc00b40c38ad6005a058c5d9002d02be2eb8016815716cc00b40a78b62005a046c5ad002d02162fe80168107185430c828080fb118c0174075826e10b2009c01700ea01f427e801280fb091405787b51ef613f46f18a5080eb00bc01bca9709f62a22017c037048a00bc1b780050d2201768be8038809b0f440074037805e4d3401b836f092e41bc5f88c63029e1e2489c81e905bd00de01b934d002e00141b786910072017402680890536110a026c36f01c5011e1ba80a10cb100fe0e282f2805b002c87a4029801604f2010c5071aa500360a1800c8033193c0ae4017861e00b4010801f009a006401480171342185401f86670f7e1dcc3da8f91018e)))) (q (q (ReplayFast.packedGroup 6 0x473419c82c706b2005c03a80ff069e103c0998ab1005900f61ac8035024e0d6403f887b006b00d403e8009001e005c1ac80a306a645dc03a403586b2053a016c11106f500960f5814e803f00e4007401b801e04447dd94b925fe006c2d781bd0241006e0078029276a1fd200bc0b1099e0d9c28f400f802e00b42a58035003600f4016800f002e152c2de861f0cee14142e886830f961d2c1228529213a157a00dc00f0036005c33b8b630489006e00b802d0a9600f42de861f0cee14142e886830f961d2c00f801b0afa009412285770a523dd42af8575015e037a01ec01f0036009401e80c700921c3c15f82c51a1a433a024c017005a152c3cc800f004a034433b915b0a1213fc07b87cb0aea1d2c3d890dd0abd00d61b58576805b0094002401b8036007e012819b002e001438b401b804a02ac00b8033000a00b4122807105dd005e0078049003e00d433c80250016013c05e80350012009402b80170036091430c834f009a10b4414844280af013c02481d1004a002400f80350cf2038402480351a8e13f400d8083069e0134a54917480a7002c0c58375296e3fb4a76404f8012013c012800b006a012400f806b00460e0400d830306b20d3c122842d120a54b415c90c72435013e01a8049003e19e4012811f0a120914031805325fa01da024c00f006a13f401286790092013c008819b01ca515472f867f0f8e4f7407180a8809f013c21680710065013e01a84fd0b52013c00d93bf0489013e01a84fd004a005c6cf894d0832485a024c03509fa009490a87c71f4a0124072804f00ae006c00b8245061e1b4c02c890d13363dd44be4059925a00d427e92150f8e41fc1b59217235e01344b58f7512c9015e01a84fd242a1f1c83f8424809f00d427e92150f8e41fc3e4870b06d6009400580ab0066093c094810d002e00b49258061048a006c091861905720c0c18e831f21ae3ff4105896b016a04740b54049806a0094005832300be4674008819b0326243201ac025000a00d40388025006a005c00d8951131a01242ab80c3133e4ffc1f68244809326340248613004a002c042898d12a2005c007804f0cba0284011404f863a0c7c97e8651023a419402b804f07b211e40d087570055015e27b80eb034210346d3802a809300940cd8951058a433c18e820f048a033c4c083f9133d00d60248011006a504402b80a8806b26a4024801112a2189401a800f09d625cc8d787bb0e661854323830300ae42840544057809207940724049935200d400784eb12e646bc3de89cf0e86169c270802500ae01244a880c91cd6267a02bc035001e26a42758973235e1ef43a185a709c2155c024c025011a14c41c993b9130100d601a87dd1302003c02490c5080901264d486151302003c21f830f12e601cc2d390c1276e1ef42588743299a11ca01ac03500e6209c4b94035931a254400f812f03ae01b2012c035003e003c05985c5100254943e587c70df61d9c83f804900661aec02c805709c201342a1801b18ea367c122829b235202242f480c10006016c21f802507c10126059800f006a2004a9287cb0ece13f42e2801f005e0c8c045855b0c8a15dc1b5807b00060914044829d053e0a6c00483570e4a012427084eb0abe11447db92c9044e3b62024c00326ca05a419986d90c260744024408b806a007c059800f100254943e686d70f921c2c31484fd0b8a00bc04584e101ae04bc1b5807b00060914044806d02d21b640e781d10512480401140d7801e022c2718035003e00bc4138940811700d400f80b3001e2004a9287cd0dae1f1c83f87c90e161f2c4e78ded1056181c00d8319257206f412280230116000c0e891ef0cba02241188949146e155c14d8e0a80af02cc00784f5006a007c019939d00ad02ce01a80b3003d01be9b680b8806b00d402cc30f060900d603880350166004402c806e816700bc18783fc80e318dc88884c500e2129a01ac5a1001e13f401a80110036020c01980b3121a0d3c9e080fa816717142d0939d01660d3c0264035801e13f472f908d0f961f1c4e7876720fe00d401986d3061e091402b91af0de225aa02bc147121900d633c85c501ca19f4054800f09fa397c84687cb1b3e168432f824506e2092c79d8c0d029e1da43db831707ca015c20b84eb2aaa00d205fd303010902e605c92f51a26070c6f440b186da0dac2a4409d96162c3a04cc3b3017e312a029cf432272107a01fc379031500a601f8098800b014c01486890c7600143088011005644e43c48f4300160dd4173939f0279014e014863b000a18cc058801f00a64274005812d0286563c0a4405380a613540964053805218ec00286330162023460b801f2912041c23b85eb1fc6050c7ca81a680530374309808d01d202c402980110dee0b041618183082a095c04680b101d2014c00886f7030608fc309809d10ae153400f81432b1e00a2029c613011a45f4019883d058a0cc402983f10b3902de19f85950b3250ea018c37500a100ae26f814d0272035c1f88e0d233e016c838946f0d72136c00886f7185a150401887c5059a47dc2528637276a03c4015821308ae0dc416b810904f6094ca8492dd02f603e2018c6b900220fc4a378e0d1456150405b821106ea00c40fe82e4827304e426d846d029a012c3ca414d829a098420f414d883e035c28a800f276a) (ReplayFast.packedGroup 6 0x4d40668f5e804f009400f801d005e00d401381790a0e061c30584b509d21522013c025003e004c8388135003a00bc1668035088e141c01380a50cde031409792391971009e1ae8f32803f007401780130be2007c00680270a0e28ac2e39071025e0d7409a8de0804f0074006869521ba135c25685a30682134a012c021003a00bc1a5802515fe009c015801d005e00d427392f90f7e1dcc008801303a213c42918fb30081009e009805b0c4a00740178011006a029425d869f0c720814931943c804b0074017803509ce4be43df877300260744223802d287e148a010c01d005e00d400981d1004e111c01084e725f200b43df86950ee61002010c01d005e00d40098025004e4d849b681cd008e11d4223805b005e41c409a8049025e19bc283863b004212ba024cc431b95011e00e802f039a0d1c0b480350026009c22380470a0e061c838848706ba04d433440478d2a11c4a52848e805b0074017803509ce0d2c1804025803a004c1668014803b000c0098007006a41c400e802b004a04d49b6802c8003001c008809701ce0e7c00094b705cd00b62708a73173e13ac01640258026001c00e802b26da00245398047008900760098007006e00940048047003a0112023c0030026001c01a84e5061e026a022c37124d500f60cc8477110606fc6474037800e00443db8050804b004c00384d506e200560a781511b49004e012802300261edc26a8014804b00ac0118e3d028a3d0a009c5bb0132000c009803327ca4fb44104003804a008c0128003063201543ab8014804b07ac136800706e20092001c003000e00440f582e70c2200dc8888046806f0094001c6a5001200dc275831108ee11ec048839b01b200f400880010e624a9c19b80031a8202fa01ec1b90b0500de9a486a50012008c18c8011002e0ccc0019443006d00ee08c8394806f3f340c48d8a806b004401a8037006200f201bc035276a00ec01b86a4807700d49da802b04d619d201ac30f007600d4022802b1e8654ac04781aa808b00aca0293370022016c1ba8009021e0764361403580760c3c0088035008a41c402d8375001207e406981170092501426a948b021e3d6c13b8c290a5a027a024c03b006a0114008837503f20844850874e808b00dc00a403b807600f602d80110012053c36192d1036d00ee0a5914d006f135400940358d860022016cb8709fa044c2288447170e4e742564027801e1a1c1a983470be1007e29b834b15fd0056056800e802716eca9b8ef2801b0c3c002800d08a20274006801309c200142288447095a005408992f90f6a3e4401780411036003a00ac005005e03cc008400d800a00bc020811b001a2b2400794330696464434d87c118be0994079800480270014a36813108a2111c256802f0082003c04e835d01010036002802f05960042003c01700060dd40138033002a001c42c80890012004c9b68a7326c2546c03c801f1a4a3c1464b8e010ede364c74b80d50019007e00b800906ea001c42c8027006601f4007813f0d69004e00a802a800f005c0308015004e00cc1ba800300fa001c9da906328de4e7c83890dd0112002400f80131a4a3b047b0828914d9004e009829b26f610b40e180ee803f01841538089276a01144418085025614bc26c846d003e00dc21a80bb26f6343c0e18387184a33f471c8d1a803f3c1464b8e011ec23d9c1e58208800f005c1ba807d000e0054013803300121ae49b0800f0d6a04fc3b64015804e00cc0169361002e0ccc1ba8003001e0054004801f231e21649cf919f20e213547ad852f019a47dc0508472802b003c013801706ea005442c8038802b003c00b802d004e000c01c8015010a003c01c84d522fa14bc23984950ddd00b60078017004e0dd4001807d0072467c83882bf231e0cf4441815b20ca04dc004802d02ee0332016cc1d03023262013c0270056005c1ba91110201009e00b83330e1e009c0a0951b002e003c001807d086a00b41d093610edd00b600b80270282546c0078335000613540b78c9501da3df2013d071233e009c00b8375000601f40168007040e0e84976870700ca1962016c017004e467c1078a7326da19041ba800300fa546c083939f11060b2c081916f014210d432e852f08e601a426a802d006a4454044403581b60222016cf191d5e088c5254027804e546c0fe8140804f009c00b8003005a4cbc0d483a0805b003c00b807d066600b42b0813a805b003c387843500121db426a8066802f00d400b8025001d005e00b838080534e5c00dd4430109005e01a802d0016005c8bb911f0035005e01680170076003c0a78e3d0eae05d426a80288077447c0164035805a00d40a78e3d223e07a201ac381006a014c0a74035806a00b41c0936d00fa005c07a80e7035e02e4007810b00ba18f4284403582c60e02016c469001e47340158039006a002c01680a3022a0ce2016c02b239a003c01a800b0072005c01d8bf1005a05b40d1841c806b003c8e68bf1002e00d402d833903e604443089136806b003c8e6802b00722fc400b8035005a028c8cf907120ca556c0ab81171182056ca3c841307d21dda01ac00f002e00ec0e991cd005600e45f880350146045419f80b704aa369499782e2806b053c20e925b1f9900b6007954d20824ed48348796802f00d41ac81ad06b201f401a803d17e2)) (q (ReplayFast.packedGroup 4 0x8c00580cb2272049471e801500761c3c2844015801a000c9c6801a8027000c006806b002600e4011800b019653b471e911b0029004e0098003001a005c03583330046002c0658e3d002a135418893ed0035005665983950d6a04fc043818919c6031436440138006003400b8333223e00a4011400d820a000c006802127ee034a006c019003e4764006801d06e10036009800d0f4600ac01b8014801b006400f91d90026000c0828af5265e029c04a81830012073438c836b06e213ac006401f8026004400386a4803300642cc8003003e106c049401f803e314a00cc01f0032166c2cc800302be0574008401f8032004c00f8021800e004200fc003007e059a00cc0130006002c00c802b007204dc0c580fd01ea0bb4297955908f1006600181430055004e009802b0006007c0a1801d004211b483485091fce18dc00c865880434ed4922801f800e0e7c9da80031b4a00141b840198006006404240138026026200ec0030009004e26e800302b6016c832812a801b05fc0be8185032e34ea001c0030012004c00e802f002200c400f9071006a00340c39239026a178426a803d1eb9007e838802b14e6003409a8b9e8007004c02d8003003e010c044401f80120084001801d005e00d40088013004a007c01386952822111c838919f09f6) (q (ReplayFast.packedGroup 2 0xc64081814e8003000c0028371001a5014004800100dd002600680150122025c26a936d0006001464a8009273e054c04d803509ca011200ac00d280a13540088171020e1d1402584768027001400180130286002c0ac80108027002c1b8814b001a38f40a783710017004c0198003001a005c03583350666) (ReplayFast.packedGroup 0 0x1e0004001807d0015000e00380018006004c00880010006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33570 : (runProg 6 (evenMask 217) (s33570,get4 s33570 0) p33570).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1.H2 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z181 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z182 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z188 := (m.upC 4 0 [6, 0, 36] (by decide))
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
  have Z253 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z257 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z258 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z289 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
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
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z494 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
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
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z662 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z668 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z671 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z672 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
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
  have Z730 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z731 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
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
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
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
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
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
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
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
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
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
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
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
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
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
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2410 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2419 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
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
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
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
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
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
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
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
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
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
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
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
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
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
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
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
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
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
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3481 := (m.bitC 16 2 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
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
  have Z3843 := (m.bitC 57 1 (by decide))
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
  have Z3914 := (m.poolC true [26] [1, 2] 0 1 (by decide))
  have Z3959 := (m.poolC true [55] [1, 2] 1 0 (by decide))
  have Z3963 := (m.poolC true [59] [1, 2] 1 0 (by decide))
  have Z3977 := (m.poolC true [13, 21] [1] 0 0 (by decide))
  have Z3978 := (m.poolC true [13, 21] [1] 1 0 (by decide))
  have Z3979 := (m.poolC true [13, 21] [2] 0 0 (by decide))
  have Z3980 := (m.poolC true [13, 21] [2] 0 1 (by decide))
  have Z3981 := (m.poolC true [13, 22] [1] 0 0 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3983 := (m.poolC true [13, 22] [2] 0 0 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z3989 := (m.poolC true [13, 26] [1] 0 0 (by decide))
  have Z3990 := (m.poolC true [13, 26] [1] 1 0 (by decide))
  have Z3991 := (m.poolC true [13, 26] [2] 0 0 (by decide))
  have Z3992 := (m.poolC true [13, 26] [2] 0 1 (by decide))
  have Z3993 := (m.poolC true [13, 28] [1] 0 0 (by decide))
  have Z3994 := (m.poolC true [13, 28] [1] 1 0 (by decide))
  have Z3995 := (m.poolC true [13, 28] [2] 0 0 (by decide))
  have Z3996 := (m.poolC true [13, 28] [2] 0 1 (by decide))
  have Z4004 := (m.poolC true [13, 37] [2] 0 1 (by decide))
  have Z4005 := (m.poolC true [13, 38] [1] 0 0 (by decide))
  have Z4007 := (m.poolC true [13, 38] [2] 0 0 (by decide))
  have Z4008 := (m.poolC true [13, 38] [2] 0 1 (by decide))
  have Z4013 := (m.poolC true [13, 42] [1] 0 0 (by decide))
  have Z4015 := (m.poolC true [13, 42] [2] 0 0 (by decide))
  have Z4021 := (m.poolC true [13, 47] [1] 0 0 (by decide))
  have Z4022 := (m.poolC true [13, 47] [1] 1 0 (by decide))
  have Z4024 := (m.poolC true [13, 47] [2] 0 1 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4034 := (m.poolC true [13, 55] [1] 1 0 (by decide))
  have Z4037 := (m.poolC true [13, 59] [1] 0 0 (by decide))
  have Z4039 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4041 := (m.poolC true [13, 61] [1] 0 0 (by decide))
  have Z4042 := (m.poolC true [13, 61] [1] 1 0 (by decide))
  have Z4043 := (m.poolC true [13, 61] [2] 0 0 (by decide))
  have Z4044 := (m.poolC true [13, 61] [2] 0 1 (by decide))
  have Z4048 := (m.poolC true [13, 62] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4124 := (m.poolC true [21, 22] [2] 0 1 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4146 := (m.poolC true [21, 38] [1] 1 0 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4172 := (m.poolC true [21, 50] [2] 0 1 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4189 := (m.poolC true [22, 25] [1] 0 0 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4200 := (m.poolC true [22, 28] [2] 0 1 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4226 := (m.poolC true [22, 47] [1] 1 0 (by decide))
  have Z4237 := (m.poolC true [22, 55] [1] 0 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4239 := (m.poolC true [22, 55] [2] 0 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4268 := (m.poolC true [25, 37] [2] 0 1 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4272 := (m.poolC true [25, 38] [2] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [2] 0 1 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4301 := (m.poolC true [25, 59] [1] 0 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 59] [2] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [2] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 37] [2] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [1] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4353 := (m.poolC true [26, 55] [1] 0 0 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4355 := (m.poolC true [26, 55] [2] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 55] [2] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 37] [2] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [2] 0 1 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4500 := (m.poolC true [37, 55] [2] 0 1 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4504 := (m.poolC true [37, 59] [2] 0 1 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4526 := (m.poolC true [38, 47] [1] 1 0 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4543 := (m.poolC true [38, 59] [2] 0 0 (by decide))
  have Z4544 := (m.poolC true [38, 59] [2] 0 1 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [1] 1 0 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4662 := (m.poolC true [47, 59] [1] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [2] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4727 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4751 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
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
  have Z4775 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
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
  have Z4790 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [13, 38, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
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
  have Z5057 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [22, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [22, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [22, 37, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 38, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [38, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [38, 50, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [38, 50, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z6053 := (m.poolC false [6, 23] [48] 0 0 (by decide))
  have Z6077 := (m.poolC false [6, 39] [48] 0 0 (by decide))
  have Z6093 := (m.poolC false [6, 51] [48] 0 0 (by decide))
  have Z6097 := (m.poolC false [6, 63] [48] 0 0 (by decide))
  have Z6469 := (m.poolC false [23, 39] [48] 0 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [60] 0 0 (by decide))
  have Z6597 := (m.poolC false [30, 63] [48] 0 0 (by decide))
  have Z6669 := (m.poolC false [39, 63] [48] 0 0 (by decide))
  have Z6705 := (m.poolC false [46, 63] [48] 0 0 (by decide))
  have Z6713 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [5, 10, 29] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [6, 18, 30] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [6, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [6, 30, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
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
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 29] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 30] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 23] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 63] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 30, 34] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 29, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h15 h64 h78 h79 h87 h91 h94 h96 h103 h106 h109 h112 h114 h128
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u32 := (R u96 Z1606 96)
  have u42 := (R u106 Z2136 106)
  have u50 := (R u114 Z2560 114)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u121 (R u114 (R u106 Z2980 106) 114) 121)
  have u125 := (R u121 (R u117 (R u109 Z3148 109) 117) 121)
  have u105 := (R u121 (R u109 (R u106 Z2115 106) 109) 121)
  have u113 := (R u121 (R u117 (R u114 Z2538 114) 117) 121)
  have good : Claims4 f s33570 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4013 u78 78),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u114 Z903 114),Z5134,(R u114 Z903 114),(R u114 Z903 114)⟩,⟨Z1945,Z6077,Z1945,Z1945⟩,⟨(R u57 Z2914 57),(R (R Z7291 u64 64) u128 128),(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u68 Z173 68),(R Z4353 u91 91),(R u68 Z173 68),(R u68 Z173 68)⟩,⟨(R Z1128 u94 94),(R (R Z5263 u87 87) u103 103),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z2193,Z6851,Z2193,Z2193⟩,⟨(R Z3235 u64 64),(R (R Z7511 u64 64) u128 128),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4756 u78 78),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1367,(R (R Z5424 u91 91) u112 112),Z1367,Z1367⟩,⟨(R u15 Z2419 15),(R Z6995 u94 94),(R u15 Z2419 15),(R u15 Z2419 15)⟩,⟨Z3550,(R (R Z7726 u64 64) u128 128),Z3550,Z3550⟩⟩,⟨⟨Z660,(R (R Z4858 u78 78) u103 103),Z660,Z660⟩,⟨(R (R u96 (R Z1656 u94 94) 96) u128 128),(R Z5659 u103 103),(R (R u96 (R Z1656 u94 94) 96) u128 128),(R (R u96 (R Z1656 u94 94) 96) u128 128)⟩,⟨Z2717,Z7146,Z2717,Z2717⟩,Z3792⟩⟩,⟨⟨⟨(R u65 Z26 65),Z4126,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u4 Z980 4),Z5183,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1970,Z6727,Z1970,Z1970⟩,⟨(R u57 Z3001 57),Z7339,(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨Z225,(R Z4472 u103 103),Z225,Z225⟩,⟨Z1198,(R Z5309 u87 87),Z1198,Z1198⟩,⟨Z2233,Z6888,Z2233,Z2233⟩,⟨Z3339,(R Z7578 u94 94),Z3339,Z3339⟩⟩,⟨⟨(R Z487 u78 78),(R (R Z4779 u78 78) u87 87),(R Z487 u78 78),(R Z487 u78 78)⟩,⟨(R Z1444 u91 91),(R (R Z5474 u91 91) u112 112),(R Z1444 u91 91),(R Z1444 u91 91)⟩,⟨(R Z2477 u64 64),Z7031,(R Z2477 u64 64),(R Z2477 u64 64)⟩,⟨Z3595,(R (R (R Z7765 u64 64) u94 94) u128 128),Z3595,Z3595⟩⟩,⟨⟨(R u15 Z706 15),(R Z4898 u78 78),(R u15 Z706 15),(R u15 Z706 15)⟩,⟨(R u114 (R u106 Z1752 106) 114),Z5702,(R u114 (R u106 Z1752 106) 114),(R u114 (R u106 Z1752 106) 114)⟩,⟨(R u53 Z2755 53),Z7184,(R u53 Z2755 53),(R u53 Z2755 53)⟩,Z3843⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R Z4200 u87 87),(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u68 Z1016 68),(R Z5204 u87 87),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z2032,Z6755,Z2032,Z2032⟩,⟨Z3052,(R (R Z7391 u64 64) u128 128),Z3052,Z3052⟩⟩,⟨⟨Z281,(R Z4538 u103 103),Z281,Z281⟩,⟨(R u121 Z1270 121),Z5336,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R Z2268 u42 42),(R (R Z6916 u64 64) u128 128),(R Z2268 u42 42),(R Z2268 u42 42)⟩,⟨Z3417,(R (R Z7631 u64 64) u128 128),Z3417,Z3417⟩⟩,⟨⟨(R u4 Z551 4),(R (R Z4801 u78 78) u91 91),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1505,(R Z5508 u91 91),Z1505,Z1505⟩,⟨Z2635,Z7070,Z2635,Z2635⟩,⟨Z3672,(R (R Z7814 u64 64) u128 128),Z3672,Z3672⟩⟩,⟨⟨(R u15 Z722 15),(R Z5073 u91 91),(R u15 Z722 15),(R u15 Z722 15)⟩,⟨(R u4 Z1827 4),(R Z5745 u103 103),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2806,Z7221,Z2806,Z2806⟩,Z3879⟩⟩,⟨⟨⟨(R u4 Z156 4),Z4296,(R u4 Z156 4),(R u4 Z156 4)⟩,⟨Z1093,(R (R Z5228 u87 87) u112 112),Z1093,Z1093⟩,⟨(R (R Z2078 u103 103) u112 112),Z6800,(R (R Z2078 u103 103) u112 112),(R (R Z2078 u103 103) u112 112)⟩,⟨(R u57 (R u53 Z3116 53) 57),Z7458,(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R u4 Z352 4),Z4694,(R u4 Z352 4),(R u4 Z352 4)⟩,⟨Z1322,Z5387,Z1322,Z1322⟩,⟨Z2348,Z6942,Z2348,Z2348⟩,⟨Z3481,(R (R Z7681 u64 64) u128 128),Z3481,Z3481⟩⟩,⟨⟨(R u68 Z589 68),(R Z4824 u78 78),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R u15 Z1567 15),Z5557,(R u15 Z1567 15),(R u15 Z1567 15)⟩,⟨(R Z2690 u50 50),Z7114,(R Z2690 u50 50),(R Z2690 u50 50)⟩,⟨Z3727,(R (R Z7841 u64 64) u128 128),Z3727,Z3727⟩⟩,⟨⟨Z811,(R Z5099 u91 91),Z811,Z811⟩,⟨(R u68 Z1863 68),(R Z5845 u112 112),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨Z2875,Z7259,Z2875,Z2875⟩,(R (R Z3982 u78 78) u87 87)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R (R Z4024 u78 78) u112 112),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z917,(R Z5144 u103 103),Z917,Z917⟩,⟨Z1950,(R (R Z6489 u64 64) u128 128),Z1950,Z1950⟩,⟨(R u57 Z2921 57),Z7298,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u1 Z181 1),(R Z4358 u91 91),(R u1 Z181 1),(R u1 Z181 1)⟩,⟨Z1135,(R (R Z5267 u87 87) u103 103),Z1135,Z1135⟩,⟨Z2207,(R (R Z6862 u64 64) u128 128),Z2207,Z2207⟩,⟨Z3256,(R Z7528 u94 94),Z3256,Z3256⟩⟩,⟨⟨(R u65 Z421 65),(R Z4763 u78 78),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1403,(R Z5430 u91 91),Z1403,Z1403⟩,⟨(R (R (R Z2452 u79 79) u103 103) u112 112),Z7002,(R (R (R Z2452 u79 79) u103 103) u112 112),(R (R (R Z2452 u79 79) u103 103) u112 112)⟩,⟨Z3574,(R Z7737 u94 94),Z3574,Z3574⟩⟩,⟨⟨Z664,(R Z4873 u78 78),Z664,Z664⟩,⟨(R u1 Z1663 1),(R Z5673 u112 112),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u53 Z2728 53),Z7160,(R u53 Z2728 53),(R u53 Z2728 53)⟩,Z3803⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4146 u103 103),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u4 Z987 4),Z5188,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1974,Z6733,Z1974,Z1974⟩,⟨(R u57 Z3011 57),(R Z7353 u94 94),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨Z250,Z4496,Z250,Z250⟩,⟨(R u96 Z1219 96),(R Z5313 u91 91),(R u96 Z1219 96),(R u96 Z1219 96)⟩,⟨(R Z2237 u105 105),Z6898,(R Z2237 u105 105),(R Z2237 u105 105)⟩,⟨Z3353,(R Z7588 u94 94),Z3353,Z3353⟩⟩,⟨⟨(R u15 Z500 15),(R (R Z4783 u78 78) u87 87),(R u15 Z500 15),(R u15 Z500 15)⟩,⟨Z1470,(R (R Z5489 u91 91) u112 112),Z1470,Z1470⟩,⟨(R u57 (R u53 Z2525 53) 57),Z7038,(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,⟨Z3613,Z7779,Z3613,Z3613⟩⟩,⟨⟨(R u15 Z710 15),(R Z4902 u78 78),(R u15 Z710 15),(R u15 Z710 15)⟩,⟨Z1787,Z5707,Z1787,Z1787⟩,⟨(R u53 Z2762 53),Z7193,(R u53 Z2762 53),(R u53 Z2762 53)⟩,Z3860⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R (R Z4226 u87 87) u112 112),(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u53 Z1032 53),(R (R Z5208 u87 87) u91 91),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z2039,(R (R Z6763 u64 64) u128 128),Z2039,Z2039⟩,⟨(R Z3075 u64 64),(R (R Z7410 u64 64) u128 128),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R (R Z329 u79 79) u103 103),(R Z4548 u103 103),(R (R Z329 u79 79) u103 103),(R (R Z329 u79 79) u103 103)⟩,⟨(R Z1282 u91 91),(R Z5352 u103 103),(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨Z2276,(R Z6922 u94 94),Z2276,Z2276⟩,⟨Z3424,(R (R Z7642 u64 64) u128 128),Z3424,Z3424⟩⟩,⟨⟨(R u4 Z560 4),(R (R Z4808 u78 78) u91 91),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1509,Z5527,Z1509,Z1509⟩,⟨Z2649,Z7078,Z2649,Z2649⟩,⟨Z3683,Z7824,Z3683,Z3683⟩⟩,⟨⟨(R u15 Z728 15),Z5079,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u4 Z1834 4),(R Z5750 u103 103),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u53 Z2810 53),Z7229,(R u53 Z2810 53),(R u53 Z2810 53)⟩,Z3883⟩⟩,⟨⟨⟨(R u68 Z161 68),Z4303,(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z1103,(R Z5233 u87 87),Z1103,Z1103⟩,⟨(R Z2082 u112 112),Z6809,(R Z2082 u112 112),(R Z2082 u112 112)⟩,⟨(R Z3180 u64 64),(R (R Z7473 u64 64) u128 128),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R u68 Z366 68),Z4716,(R u68 Z366 68),(R u68 Z366 68)⟩,⟨(R Z1338 u122 122),(R Z5400 u112 112),(R Z1338 u122 122),(R Z1338 u122 122)⟩,⟨Z2368,Z6953,Z2368,Z2368⟩,⟨Z3495,(R Z7688 u94 94),Z3495,Z3495⟩⟩,⟨⟨Z599,(R (R Z4842 u78 78) u112 112),Z599,Z599⟩,⟨Z1571,(R Z5570 u112 112),Z1571,Z1571⟩,⟨(R u114 Z2694 114),Z7125,(R u114 Z2694 114),(R u114 Z2694 114)⟩,⟨Z3756,(R (R Z7848 u64 64) u128 128),Z3756,Z3756⟩⟩,⟨⟨(R u65 Z843 65),(R Z5104 u103 103),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u117 Z1903 117),(R Z5850 u112 112),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R Z2883 u64 64),(R (R Z7264 u64 64) u128 128),(R Z2883 u64 64),(R Z2883 u64 64)⟩,(R (R Z3989 u78 78) u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4039 u78 78),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R Z966 u87 87),Z5160,(R Z966 u87 87),(R Z966 u87 87)⟩,⟨Z1959,(R (R Z6705 u64 64) u128 128),Z1959,Z1959⟩,⟨(R u121 Z2938 121),(R (R Z7306 u64 64) u128 128),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u65 Z206 65),Z4376,(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1153,(R (R Z5294 u87 87) u112 112),Z1153,Z1153⟩,⟨Z2215,(R (R Z6877 u64 64) u128 128),Z2215,Z2215⟩,⟨(R (R Z3260 u125 125) u128 128),Z7540,(R (R Z3260 u125 125) u128 128),(R (R Z3260 u125 125) u128 128)⟩⟩,⟨⟨(R Z436 u105 105),(R Z4767 u78 78),(R Z436 u105 105),(R Z436 u105 105)⟩,⟨(R Z1419 u32 32),(R Z5450 u91 91),(R Z1419 u32 32),(R Z1419 u32 32)⟩,⟨Z2459,Z7006,Z2459,Z2459⟩,⟨Z3582,(R Z7745 u94 94),Z3582,Z3582⟩⟩,⟨⟨Z668,(R (R Z4885 u78 78) u112 112),Z668,Z668⟩,⟨(R (R Z1706 u105 105) u113 113),Z5678,(R (R Z1706 u105 105) u113 113),(R (R Z1706 u105 105) u113 113)⟩,⟨(R u117 Z2737 117),(R (R Z7169 u64 64) u128 128),(R u117 Z2737 117),(R u117 Z2737 117)⟩,Z3827⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4178,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u68 Z1002 68),Z5192,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z1984,Z6739,Z1984,Z1984⟩,⟨(R u57 Z3015 57),Z7363,(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨Z258,Z4504,Z258,Z258⟩,⟨(R u96 Z1226 96),(R Z5323 u91 91),(R u96 Z1226 96),(R u96 Z1226 96)⟩,⟨Z2242,Z6904,Z2242,Z2242⟩,⟨Z3373,(R (R (R Z7596 u64 64) u94 94) u128 128),Z3373,Z3373⟩⟩,⟨⟨Z517,(R (R Z4788 u78 78) u103 103),Z517,Z517⟩,⟨Z1484,(R (R Z5493 u91 91) u112 112),Z1484,Z1484⟩,⟨(R (R u114 (R Z2607 u113 113) 114) u122 122),Z7050,(R (R u114 (R Z2607 u113 113) 114) u122 122),(R (R u114 (R Z2607 u113 113) 114) u122 122)⟩,⟨Z3639,Z7784,Z3639,Z3639⟩⟩,⟨⟨(R u15 Z714 15),(R Z5059 u87 87),(R u15 Z714 15),(R u15 Z714 15)⟩,⟨(R Z1813 u103 103),(R Z5724 u103 103),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u117 Z2782 117),Z7198,(R u117 Z2782 117),(R u117 Z2782 117)⟩,Z3866⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R Z4246 u87 87),(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u117 Z1059 117),(R (R (R Z5215 u87 87) u91 91) u112 112),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨Z2044,Z6776,Z2044,Z2044⟩,⟨Z3088,(R (R Z7443 u64 64) u128 128),Z3088,Z3088⟩⟩,⟨⟨(R u4 Z335 4),Z4606,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1300,Z5360,Z1300,Z1300⟩,⟨(R Z2293 u112 112),Z6928,(R Z2293 u112 112),(R Z2293 u112 112)⟩,⟨Z3456,(R Z7649 u94 94),Z3456,Z3456⟩⟩,⟨⟨(R u4 Z566 4),(R (R Z4812 u78 78) u91 91),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1519,Z5531,Z1519,Z1519⟩,⟨(R Z2662 u113 113),Z7083,(R Z2662 u113 113),(R Z2662 u113 113)⟩,⟨Z3691,(R (R Z7831 u64 64) u128 128),Z3691,Z3691⟩⟩,⟨⟨Z758,Z5086,Z758,Z758⟩,⟨(R u68 Z1848 68),(R Z5801 u112 112),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u53 Z2820 53),(R Z7238 u94 94),(R u53 Z2820 53),(R u53 Z2820 53)⟩,(R Z3914 u91 91)⟩⟩,⟨⟨⟨(R u68 Z165 68),(R Z4314 u91 91),(R u68 Z165 68),(R u68 Z165 68)⟩,⟨Z1115,(R (R Z5251 u87 87) u112 112),Z1115,Z1115⟩,⟨(R u106 Z2180 106),(R (R Z6828 u64 64) u128 128),(R u106 Z2180 106),(R u106 Z2180 106)⟩,⟨(R (R (R (R Z3206 u94 94) u122 122) u125 125) u128 128),(R (R Z7482 u64 64) u128 128),(R (R (R (R Z3206 u94 94) u122 122) u125 125) u128 128),(R (R (R (R Z3206 u94 94) u122 122) u125 125) u128 128)⟩⟩,⟨⟨(R u68 Z373 68),Z4724,(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1346,Z5412,Z1346,Z1346⟩,⟨Z2401,(R (R Z6970 u64 64) u128 128),Z2401,Z2401⟩,⟨Z3531,Z7699,Z3531,Z3531⟩⟩,⟨⟨(R (R Z646 u78 78) u79 79),(R Z4847 u78 78),(R (R Z646 u78 78) u79 79),(R (R Z646 u78 78) u79 79)⟩,⟨(R (R (R Z1605 u79 79) u87 87) u91 91),Z5581,(R (R (R Z1605 u79 79) u87 87) u91 91),(R (R (R Z1605 u79 79) u87 87) u91 91)⟩,⟨Z2701,(R Z7133 u94 94),Z2701,Z2701⟩,Z3761⟩,⟨⟨(R Z859 u113 113),Z5111,(R Z859 u113 113),(R Z859 u113 113)⟩,⟨(R u117 (R u109 Z1917 109) 117),Z5864,(R u117 (R u109 Z1917 109) 117),(R u117 (R u109 Z1917 109) 117)⟩,⟨Z2901,Z7278,Z2901,Z2901⟩,(R Z3993 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4044 u78 78),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z970,(R Z5173 u112 112),Z970,Z970⟩,⟨Z1965,Z6718,Z1965,Z1965⟩,⟨(R u57 Z2953 57),Z7323,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u65 Z213 65),Z4406,(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1185,(R Z5303 u87 87),Z1185,Z1185⟩,⟨Z2223,(R (R Z6883 u64 64) u128 128),Z2223,Z2223⟩,⟨Z3331,Z7567,Z3331,Z3331⟩⟩,⟨⟨(R Z464 u42 42),(R (R Z4772 u78 78) u87 87),(R Z464 u42 42),(R Z464 u42 42)⟩,⟨(R u96 Z1433 96),(R (R Z5460 u91 91) u103 103),(R u96 Z1433 96),(R u96 Z1433 96)⟩,⟨Z2467,Z7023,Z2467,Z2467⟩,⟨Z3589,(R Z7756 u94 94),Z3589,Z3589⟩⟩,⟨⟨Z672,(R Z4894 u78 78),Z672,Z672⟩,⟨(R u114 Z1741 114),(R Z5691 u112 112),(R u114 Z1741 114),(R u114 Z1741 114)⟩,⟨(R u117 Z2745 117),(R Z7178 u94 94),(R u117 Z2745 117),(R u117 Z2745 117)⟩,Z3831⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R Z4190 u87 87),(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u68 Z1010 68),(R (R Z5197 u87 87) u103 103),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z2001,(R (R Z6747 u64 64) u128 128),Z2001,Z2001⟩,⟨(R u121 Z3036 121),Z7367,(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R Z276 u78 78),Z4512,(R Z276 u78 78),(R Z276 u78 78)⟩,⟨(R u57 Z1239 57),Z5328,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2259,Z6911,Z2259,Z2259⟩,⟨Z3380,(R (R Z7617 u64 64) u128 128),Z3380,Z3380⟩⟩,⟨⟨(R (R Z544 u79 79) u91 91),(R Z4796 u78 78),(R (R Z544 u79 79) u91 91),(R (R Z544 u79 79) u91 91)⟩,⟨(R (R Z1496 u94 94) u125 125),(R Z5504 u91 91),(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨(R (R u114 (R Z2611 u113 113) 114) u122 122),(R Z7058 u94 94),(R (R u114 (R Z2611 u113 113) 114) u122 122),(R (R u114 (R Z2611 u113 113) 114) u122 122)⟩,⟨Z3645,(R (R Z7793 u64 64) u128 128),Z3645,Z3645⟩⟩,⟨⟨(R u15 Z718 15),(R Z5069 u87 87),(R u15 Z718 15),(R u15 Z718 15)⟩,⟨(R Z1817 u103 103),(R (R Z5736 u103 103) u112 112),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u117 (R u114 Z2786 114) 117),(R (R Z7214 u64 64) u128 128),(R u117 (R u114 Z2786 114) 117),(R u117 (R u114 Z2786 114) 117)⟩,Z3875⟩⟩,⟨⟨⟨(R u4 Z147 4),Z4268,(R u4 Z147 4),(R u4 Z147 4)⟩,⟨Z1076,(R (R Z5221 u87 87) u91 91),Z1076,Z1076⟩,⟨Z2056,Z6789,Z2056,Z2056⟩,⟨(R (R Z3101 u122 122) u128 128),(R (R (R Z7452 u64 64) u94 94) u128 128),(R (R Z3101 u122 122) u128 128),(R (R Z3101 u122 122) u128 128)⟩⟩,⟨⟨(R u4 Z345 4),(R Z4664 u112 112),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨Z1311,(R Z5370 u103 103),Z1311,Z1311⟩,⟨(R (R u109 (R Z2342 u105 105) 109) u125 125),(R Z6936 u94 94),(R (R u109 (R Z2342 u105 105) 109) u125 125),(R (R u109 (R Z2342 u105 105) 109) u125 125)⟩,⟨Z3467,Z7661,Z3467,Z3467⟩⟩,⟨⟨(R u68 Z581 68),(R (R Z4819 u78 78) u112 112),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1553,(R Z5539 u103 103),Z1553,Z1553⟩,⟨Z2671,(R (R Z7106 u64 64) u128 128),Z2671,Z2671⟩,⟨Z3721,(R (R Z7836 u64 64) u128 128),Z3721,Z3721⟩⟩,⟨⟨Z771,(R (R Z5091 u91 91) u103 103),Z771,Z771⟩,⟨(R u68 Z1857 68),Z5813,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u117 Z2834 117),(R Z7248 u94 94),(R u117 Z2834 117),(R u117 Z2834 117)⟩,(R Z3978 u78 78)⟩⟩,⟨⟨⟨(R u68 Z169 68),(R (R Z4328 u91 91) u103 103),(R u68 Z169 68),(R u68 Z169 68)⟩,⟨(R Z1124 u94 94),(R Z5256 u87 87),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R (R u106 (R Z2186 u105 105) 106) u122 122),(R Z6844 u94 94),(R (R u106 (R Z2186 u105 105) 106) u122 122),(R (R u106 (R Z2186 u105 105) 106) u122 122)⟩,⟨Z3211,(R (R Z7488 u64 64) u128 128),Z3211,Z3211⟩⟩,⟨⟨Z384,(R (R Z4751 u78 78) u87 87),Z384,Z384⟩,⟨Z1363,Z5416,Z1363,Z1363⟩,⟨Z2409,Z6986,Z2409,Z2409⟩,⟨Z3539,Z7714,Z3539,Z3539⟩⟩,⟨⟨Z656,(R (R Z4854 u78 78) u103 103),Z656,Z656⟩,⟨(R u96 Z1649 96),Z5585,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u114 Z2706 114),Z7140,(R u114 Z2706 114),(R u114 Z2706 114)⟩,Z3786⟩,⟨⟨Z895,(R Z5127 u103 103),Z895,Z895⟩,⟨Z1935,Z5870,Z1935,Z1935⟩,⟨Z2908,Z7284,Z2908,Z2908⟩,(R Z4004 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4015 u78 78),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u114 Z905 114),Z5135,(R u114 Z905 114),(R u114 Z905 114)⟩,⟨Z1946,Z6093,Z1946,Z1946⟩,⟨(R u57 Z2916 57),(R (R Z7292 u64 64) u128 128),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u68 Z174 68),(R Z4354 u91 91),(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1130,(R (R Z5264 u87 87) u103 103),Z1130,Z1130⟩,⟨Z2196,Z6852,Z2196,Z2196⟩,⟨Z3237,Z7516,Z3237,Z3237⟩⟩,⟨⟨(R u1 Z402 1),(R (R Z4757 u78 78) u103 103),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨Z1394,(R Z5427 u91 91),Z1394,Z1394⟩,⟨(R u15 Z2420 15),(R Z6997 u94 94),(R u15 Z2420 15),(R u15 Z2420 15)⟩,⟨Z3564,(R (R Z7729 u64 64) u128 128),Z3564,Z3564⟩⟩,⟨⟨Z661,(R (R Z4869 u78 78) u112 112),Z661,Z661⟩,⟨(R (R u96 Z1657 96) u128 128),(R Z5660 u103 103),(R (R u96 Z1657 96) u128 128),(R (R u96 Z1657 96) u128 128)⟩,⟨(R u53 Z2721 53),(R (R Z7151 u64 64) u128 128),(R u53 Z2721 53),(R u53 Z2721 53)⟩,Z3797⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4130 u91 91),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u4 Z982 4),Z5184,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1971,Z6728,Z1971,Z1971⟩,⟨(R u57 Z3002 57),(R (R Z7342 u64 64) u128 128),(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨Z228,Z4478,Z228,Z228⟩,⟨(R Z1203 u32 32),(R Z5310 u87 87),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨Z2234,(R Z6891 u94 94),Z2234,Z2234⟩,⟨Z3341,Z7582,Z3341,Z3341⟩⟩,⟨⟨Z493,(R (R Z4780 u78 78) u87 87),Z493,Z493⟩,⟨Z1447,(R Z5476 u91 91),Z1447,Z1447⟩,⟨(R Z2478 u64 64),(R (R Z7033 u64 64) u128 128),(R Z2478 u64 64),(R Z2478 u64 64)⟩,⟨Z3596,(R (R (R Z7767 u64 64) u94 94) u128 128),Z3596,Z3596⟩⟩,⟨⟨(R u15 Z707 15),(R Z4899 u78 78),(R u15 Z707 15),(R u15 Z707 15)⟩,⟨(R u114 (R u106 Z1755 106) 114),Z5703,(R u114 (R u106 Z1755 106) 114),(R u114 (R u106 Z1755 106) 114)⟩,⟨(R u53 Z2756 53),Z7185,(R u53 Z2756 53),(R u53 Z2756 53)⟩,Z3854⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R Z4206 u87 87),(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1018,(R Z5205 u87 87),Z1018,Z1018⟩,⟨Z2033,Z6758,Z2033,Z2033⟩,⟨Z3072,(R (R Z7394 u64 64) u128 128),Z3072,Z3072⟩⟩,⟨⟨(R u15 Z289 15),(R Z4543 u103 103),(R u15 Z289 15),(R u15 Z289 15)⟩,⟨(R u121 Z1271 121),Z5337,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u106 Z2270 106),Z6917,(R u106 Z2270 106),(R u106 Z2270 106)⟩,⟨Z3418,(R (R Z7632 u64 64) u128 128),Z3418,Z3418⟩⟩,⟨⟨(R u4 Z554 4),(R (R (R Z4802 u78 78) u91 91) u103 103),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1506,(R Z5521 u103 103),Z1506,Z1506⟩,⟨Z2639,(R Z7072 u94 94),Z2639,Z2639⟩,⟨Z3675,(R (R Z7816 u64 64) u128 128),Z3675,Z3675⟩⟩,⟨⟨(R u15 Z723 15),Z5074,(R u15 Z723 15),(R u15 Z723 15)⟩,⟨(R u4 Z1828 4),(R Z5747 u103 103),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u53 Z2807 53),Z7224,(R u53 Z2807 53),(R u53 Z2807 53)⟩,Z3880⟩⟩,⟨⟨⟨(R u4 Z157 4),Z4298,(R u4 Z157 4),(R u4 Z157 4)⟩,⟨Z1098,(R Z5230 u87 87),Z1098,Z1098⟩,⟨(R Z2079 u103 103),(R (R Z6805 u64 64) u128 128),(R Z2079 u103 103),(R Z2079 u103 103)⟩,⟨(R u57 (R u53 Z3123 53) 57),(R (R Z7460 u64 64) u128 128),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R u4 Z353 4),Z4702,(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1328,Z5388,Z1328,Z1328⟩,⟨Z2362,Z6943,Z2362,Z2362⟩,⟨Z3489,(R (R Z7684 u64 64) u128 128),Z3489,Z3489⟩⟩,⟨⟨(R u68 Z590 68),(R Z4825 u78 78),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1568,(R Z5567 u112 112),Z1568,Z1568⟩,⟨Z2691,Z7115,Z2691,Z2691⟩,⟨Z3729,(R (R Z7842 u64 64) u128 128),Z3729,Z3729⟩⟩,⟨⟨(R u1 Z814 1),(R Z5100 u91 91),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u68 Z1864 68),(R Z5847 u112 112),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨Z2878,Z7260,Z2878,Z2878⟩,(R (R Z3983 u78 78) u87 87)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4032 u78 78),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z935,(R Z5145 u103 103),Z935,Z935⟩,⟨Z1951,(R (R Z6491 u64 64) u128 128),Z1951,Z1951⟩,⟨(R u57 Z2922 57),Z7301,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u1 Z182 1),(R Z4362 u91 91),(R u1 Z182 1),(R u1 Z182 1)⟩,⟨Z1137,(R Z5281 u87 87),Z1137,Z1137⟩,⟨Z2210,(R (R Z6868 u64 64) u128 128),Z2210,Z2210⟩,⟨Z3257,(R (R (R Z7530 u64 64) u94 94) u128 128),Z3257,Z3257⟩⟩,⟨⟨(R u65 Z424 65),(R Z4764 u78 78),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1409,(R (R Z5443 u91 91) u103 103),Z1409,Z1409⟩,⟨Z2455,Z7003,Z2455,Z2455⟩,⟨Z3575,(R Z7738 u94 94),Z3575,Z3575⟩⟩,⟨⟨Z665,(R Z4874 u78 78),Z665,Z665⟩,⟨(R u1 Z1672 1),Z5675,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u53 Z2729 53),(R (R Z7162 u64 64) u128 128),(R u53 Z2729 53),(R u53 Z2729 53)⟩,Z3806⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4162 u112 112),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u4 Z989 4),Z5189,(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z1975,Z6734,Z1975,Z1975⟩,⟨(R u57 Z3012 57),(R Z7358 u94 94),(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨Z253,Z4498,Z253,Z253⟩,⟨Z1221,(R (R Z5316 u91 91) u103 103),Z1221,Z1221⟩,⟨(R Z2238 u105 105),(R (R Z6900 u64 64) u128 128),(R Z2238 u105 105),(R Z2238 u105 105)⟩,⟨Z3355,(R Z7591 u94 94),Z3355,Z3355⟩⟩,⟨⟨(R u15 Z505 15),(R (R Z4784 u78 78) u91 91),(R u15 Z505 15),(R u15 Z505 15)⟩,⟨Z1471,(R (R Z5490 u91 91) u112 112),Z1471,Z1471⟩,⟨(R u114 Z2598 114),(R Z7043 u94 94),(R u114 Z2598 114),(R u114 Z2598 114)⟩,⟨Z3620,(R (R Z7781 u64 64) u128 128),Z3620,Z3620⟩⟩,⟨⟨(R u15 Z711 15),(R Z4903 u78 78),(R u15 Z711 15),(R u15 Z711 15)⟩,⟨Z1789,(R (R Z5718 u103 103) u112 112),Z1789,Z1789⟩,⟨(R u53 Z2763 53),Z7194,(R u53 Z2763 53),(R u53 Z2763 53)⟩,Z3861⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R Z4237 u87 87),(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u53 Z1038 53),(R (R Z5210 u87 87) u91 91),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z2040,(R Z6769 u94 94),Z2040,Z2040⟩,⟨Z3076,(R (R Z7422 u64 64) u128 128),Z3076,Z3076⟩⟩,⟨⟨(R (R (R Z332 u79 79) u87 87) u103 103),(R Z4550 u103 103),(R (R (R Z332 u79 79) u87 87) u103 103),(R (R (R Z332 u79 79) u87 87) u103 103)⟩,⟨Z1288,Z5354,Z1288,Z1288⟩,⟨Z2278,Z6923,Z2278,Z2278⟩,⟨Z3425,(R Z7643 u94 94),Z3425,Z3425⟩⟩,⟨⟨(R u4 Z561 4),(R (R Z4809 u78 78) u91 91),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1510,Z5528,Z1510,Z1510⟩,⟨Z2659,Z7079,Z2659,Z2659⟩,⟨Z3684,(R (R Z7826 u64 64) u128 128),Z3684,Z3684⟩⟩,⟨⟨(R u15 Z729 15),(R Z5081 u112 112),(R u15 Z729 15),(R u15 Z729 15)⟩,⟨(R u4 Z1836 4),(R Z5798 u112 112),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u53 Z2817 53),Z7232,(R u53 Z2817 53),(R u53 Z2817 53)⟩,Z3884⟩⟩,⟨⟨⟨(R u68 Z162 68),Z4304,(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z1105,(R Z5234 u87 87),Z1105,Z1105⟩,⟨(R u106 Z2173 106),Z6820,(R u106 Z2173 106),(R u106 Z2173 106)⟩,⟨(R Z3181 u64 64),Z7475,(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨(R u68 Z367 68),Z4718,(R u68 Z367 68),(R u68 Z367 68)⟩,⟨(R (R Z1339 u94 94) u122 122),(R Z5401 u112 112),(R (R Z1339 u94 94) u122 122),(R (R Z1339 u94 94) u122 122)⟩,⟨(R u109 (R u106 Z2379 106) 109),(R (R Z6958 u64 64) u128 128),(R u109 (R u106 Z2379 106) 109),(R u109 (R u106 Z2379 106) 109)⟩,⟨Z3505,(R Z7691 u94 94),Z3505,Z3505⟩⟩,⟨⟨(R u15 Z602 15),(R Z4844 u78 78),(R u15 Z602 15),(R u15 Z602 15)⟩,⟨(R u15 Z1572 15),(R Z5571 u112 112),(R u15 Z1572 15),(R u15 Z1572 15)⟩,⟨Z2697,(R (R Z7127 u64 64) u128 128),Z2697,Z2697⟩,⟨Z3758,(R (R Z7850 u64 64) u128 128),Z3758,Z3758⟩⟩,⟨⟨(R u65 Z845 65),Z5106,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u117 (R u109 Z1905 109) 117),(R Z5851 u112 112),(R u117 (R u109 Z1905 109) 117),(R u117 (R u109 Z1905 109) 117)⟩,⟨Z2892,(R (R Z7271 u64 64) u128 128),Z2892,Z2892⟩,(R (R Z3990 u78 78) u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4041 u78 78),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z967 u91 91),Z5161,(R Z967 u91 91),(R Z967 u91 91)⟩,⟨Z1961,Z6713,Z1961,Z1961⟩,⟨(R (R (R u121 (R (R Z2945 u105 105) u113 113) 121) u122 122) u125 125),Z7311,(R (R (R u121 (R (R Z2945 u105 105) u113 113) 121) u122 122) u125 125),(R (R (R u121 (R (R Z2945 u105 105) u113 113) 121) u122 122) u125 125)⟩⟩,⟨⟨(R u65 Z207 65),(R Z4380 u103 103),(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1154,(R (R Z5295 u87 87) u112 112),Z1154,Z1154⟩,⟨Z2220,Z6878,Z2220,Z2220⟩,⟨(R (R Z3261 u125 125) u128 128),(R (R Z7551 u64 64) u128 128),(R (R Z3261 u125 125) u128 128),(R (R Z3261 u125 125) u128 128)⟩⟩,⟨⟨Z440,(R (R Z4768 u78 78) u87 87),Z440,Z440⟩,⟨(R Z1420 u32 32),(R Z5452 u91 91),(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨Z2461,(R (R Z7008 u64 64) u128 128),Z2461,Z2461⟩,⟨Z3583,(R (R (R Z7747 u64 64) u94 94) u128 128),Z3583,Z3583⟩⟩,⟨⟨Z669,(R (R Z4886 u78 78) u112 112),Z669,Z669⟩,⟨Z1712,Z5679,Z1712,Z1712⟩,⟨(R u117 Z2740 117),(R (R Z7171 u64 64) u128 128),(R u117 Z2740 117),(R u117 Z2740 117)⟩,Z3828⟩⟩,⟨⟨⟨Z35,Z4182,Z35,Z35⟩,⟨(R u68 Z1004 68),(R (R Z5193 u87 87) u91 91),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z1986,Z6742,Z1986,Z1986⟩,⟨(R u121 Z3026 121),Z7364,(R u121 Z3026 121),(R u121 Z3026 121)⟩⟩,⟨⟨Z264,Z4506,Z264,Z264⟩,⟨(R u96 Z1228 96),(R Z5324 u91 91),(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨Z2247,(R Z6907 u94 94),Z2247,Z2247⟩,⟨Z3375,Z7599,Z3375,Z3375⟩⟩,⟨⟨(R (R Z540 u79 79) u91 91),(R Z4790 u78 78),(R (R Z540 u79 79) u91 91),(R (R Z540 u79 79) u91 91)⟩,⟨Z1485,(R Z5499 u91 91),Z1485,Z1485⟩,⟨(R (R u114 (R Z2608 u113 113) 114) u122 122),(R (R Z7052 u64 64) u128 128),(R (R u114 (R Z2608 u113 113) 114) u122 122),(R (R u114 (R Z2608 u113 113) 114) u122 122)⟩,⟨Z3641,(R (R Z7786 u64 64) u128 128),Z3641,Z3641⟩⟩,⟨⟨(R u15 Z715 15),(R Z5061 u87 87),(R u15 Z715 15),(R u15 Z715 15)⟩,⟨(R Z1814 u103 103),(R (R Z5733 u103 103) u112 112),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u117 Z2783 117),Z7199,(R u117 Z2783 117),(R u117 Z2783 117)⟩,Z3868⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R Z4248 u87 87),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u117 Z1067 117),(R (R Z5218 u87 87) u91 91),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z2046,(R (R Z6778 u64 64) u128 128),Z2046,Z2046⟩,⟨Z3098,(R Z7444 u94 94),Z3098,Z3098⟩⟩,⟨⟨(R u4 Z339 4),Z4616,(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1302,Z5361,Z1302,Z1302⟩,⟨(R u109 Z2323 109),Z6929,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3458,(R (R (R Z7651 u64 64) u94 94) u128 128),Z3458,Z3458⟩⟩,⟨⟨(R u68 Z574 68),(R Z4814 u78 78),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1520,(R (R Z5535 u103 103) u112 112),Z1520,Z1520⟩,⟨(R Z2663 u113 113),Z7089,(R Z2663 u113 113),(R Z2663 u113 113)⟩,⟨Z3692,(R (R Z7832 u64 64) u128 128),Z3692,Z3692⟩⟩,⟨⟨(R u15 Z762 15),Z5087,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R u68 Z1851 68),Z5807,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u53 Z2821 53),Z7242,(R u53 Z2821 53),(R u53 Z2821 53)⟩,Z3959⟩⟩,⟨⟨⟨(R u68 Z166 68),(R Z4316 u91 91),(R u68 Z166 68),(R u68 Z166 68)⟩,⟨Z1118,(R Z5253 u87 87),Z1118,Z1118⟩,⟨(R (R u106 (R Z2183 u105 105) 106) u122 122),(R Z6829 u94 94),(R (R u106 (R Z2183 u105 105) 106) u122 122),(R (R u106 (R Z2183 u105 105) 106) u122 122)⟩,⟨(R (R (R (R Z3207 u94 94) u122 122) u125 125) u128 128),Z7483,(R (R (R (R Z3207 u94 94) u122 122) u125 125) u128 128),(R (R (R (R Z3207 u94 94) u122 122) u125 125) u128 128)⟩⟩,⟨⟨(R u68 Z377 68),Z4727,(R u68 Z377 68),(R u68 Z377 68)⟩,⟨Z1347,Z5413,Z1347,Z1347⟩,⟨Z2406,Z6976,Z2406,Z2406⟩,⟨Z3534,Z7702,Z3534,Z3534⟩⟩,⟨⟨Z653,(R Z4848 u78 78),Z653,Z653⟩,⟨(R u96 Z1637 96),Z5582,(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨(R u114 Z2703 114),(R Z7134 u94 94),(R u114 Z2703 114),(R u114 Z2703 114)⟩,Z3762⟩,⟨⟨Z864,Z5112,Z864,Z864⟩,⟨Z1924,Z5865,Z1924,Z1924⟩,⟨Z2904,Z7279,Z2904,Z2904⟩,(R Z3994 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4048 u78 78),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u4 Z973 4),(R Z5174 u112 112),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1966,Z6719,Z1966,Z1966⟩,⟨(R (R Z2972 u42 42) u50 50),(R (R Z7331 u64 64) u128 128),(R (R Z2972 u42 42) u50 50),(R (R Z2972 u42 42) u50 50)⟩⟩,⟨⟨(R u65 Z214 65),Z4410,(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1186,(R Z5305 u87 87),Z1186,Z1186⟩,⟨Z2224,Z6884,Z2224,Z2224⟩,⟨Z3333,(R Z7568 u94 94),Z3333,Z3333⟩⟩,⟨⟨(R Z466 u42 42),(R (R (R Z4773 u78 78) u87 87) u103 103),(R Z466 u42 42),(R Z466 u42 42)⟩,⟨Z1436,(R (R Z5461 u91 91) u103 103),Z1436,Z1436⟩,⟨Z2469,(R (R Z7026 u64 64) u128 128),Z2469,Z2469⟩,⟨Z3591,(R (R (R Z7758 u64 64) u94 94) u128 128),Z3591,Z3591⟩⟩,⟨⟨Z674,(R Z4895 u78 78),Z674,Z674⟩,⟨(R u106 Z1743 106),(R Z5692 u112 112),(R u106 Z1743 106),(R u106 Z1743 106)⟩,⟨(R u117 Z2751 117),Z7179,(R u117 Z2751 117),(R u117 Z2751 117)⟩,Z3833⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R (R Z4194 u87 87) u91 91),(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u68 Z1012 68),(R Z5199 u87 87),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z2002,Z6749,Z2002,Z2002⟩,⟨(R u121 Z3037 121),(R (R Z7369 u64 64) u128 128),(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨Z277,(R Z4520 u103 103),Z277,Z277⟩,⟨(R u57 Z1242 57),(R Z5329 u103 103),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R Z2264 u42 42),Z6912,(R Z2264 u42 42),(R Z2264 u42 42)⟩,⟨Z3412,Z7620,Z3412,Z3412⟩⟩,⟨⟨(R (R Z545 u79 79) u91 91),(R Z4797 u78 78),(R (R Z545 u79 79) u91 91),(R (R Z545 u79 79) u91 91)⟩,⟨(R (R Z1497 u94 94) u125 125),(R Z5505 u91 91),(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨Z2613,Z7059,Z2613,Z2613⟩,⟨Z3647,(R (R Z7795 u64 64) u128 128),Z3647,Z3647⟩⟩,⟨⟨(R u15 Z719 15),(R Z5070 u87 87),(R u15 Z719 15),(R u15 Z719 15)⟩,⟨Z1818,(R (R Z5737 u103 103) u112 112),Z1818,Z1818⟩,⟨(R u117 Z2787 117),Z7216,(R u117 Z2787 117),(R u117 Z2787 117)⟩,Z3876⟩⟩,⟨⟨⟨(R u4 Z153 4),(R Z4270 u103 103),(R u4 Z153 4),(R u4 Z153 4)⟩,⟨Z1087,(R Z5223 u87 87),Z1087,Z1087⟩,⟨Z2068,Z6790,Z2068,Z2068⟩,⟨(R Z3102 u122 122),Z7455,(R Z3102 u122 122),(R Z3102 u122 122)⟩⟩,⟨⟨(R u4 Z346 4),(R Z4668 u112 112),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1312,(R Z5371 u103 103),Z1312,Z1312⟩,⟨(R (R u109 (R Z2344 u105 105) 109) u125 125),Z6937,(R (R u109 (R Z2344 u105 105) 109) u125 125),(R (R u109 (R Z2344 u105 105) 109) u125 125)⟩,⟨Z3470,(R (R Z7666 u64 64) u128 128),Z3470,Z3470⟩⟩,⟨⟨(R u68 Z583 68),(R Z4821 u78 78),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨Z1564,(R Z5540 u103 103),Z1564,Z1564⟩,⟨Z2674,Z7107,Z2674,Z2674⟩,⟨Z3722,Z7837,Z3722,Z3722⟩⟩,⟨⟨Z773,(R Z5093 u91 91),Z773,Z773⟩,⟨(R u68 Z1859 68),Z5814,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u117 Z2843 117),(R Z7251 u94 94),(R u117 Z2843 117),(R u117 Z2843 117)⟩,(R Z3979 u78 78)⟩⟩,⟨⟨⟨(R u68 Z170 68),(R Z4334 u91 91),(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1125,(R Z5257 u87 87),Z1125,Z1125⟩,⟨(R (R u106 (R Z2187 u105 105) 106) u122 122),(R Z6845 u94 94),(R (R u106 (R Z2187 u105 105) 106) u122 122),(R (R u106 (R Z2187 u105 105) 106) u122 122)⟩,⟨(R Z3232 u64 64),(R Z7491 u94 94),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨Z387,(R Z4752 u78 78),Z387,Z387⟩,⟨Z1364,Z5417,Z1364,Z1364⟩,⟨(R u15 Z2410 15),Z6989,(R u15 Z2410 15),(R u15 Z2410 15)⟩,⟨Z3540,(R (R Z7717 u64 64) u128 128),Z3540,Z3540⟩⟩,⟨⟨Z657,(R (R Z4855 u78 78) u103 103),Z657,Z657⟩,⟨(R u96 (R Z1653 u94 94) 96),Z5586,(R u96 (R Z1653 u94 94) 96),(R u96 (R Z1653 u94 94) 96)⟩,⟨(R u114 Z2707 114),Z7141,(R u114 Z2707 114),(R u114 Z2707 114)⟩,Z3787⟩,⟨⟨(R u114 Z897 114),Z5129,(R u114 Z897 114),(R u114 Z897 114)⟩,⟨Z1937,Z5871,Z1937,Z1937⟩,⟨(R Z2909 u128 128),(R (R Z7286 u64 64) u128 128),(R Z2909 u128 128),(R Z2909 u128 128)⟩,(R (R Z4005 u78 78) u103 103)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R (R Z4021 u78 78) u112 112),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u114 Z908 114),Z5136,(R u114 Z908 114),(R u114 Z908 114)⟩,⟨Z1947,(R (R Z6097 u64 64) u128 128),Z1947,Z1947⟩,⟨(R u57 Z2917 57),Z7295,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u1 Z176 1),(R Z4355 u91 91),(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1132,(R (R Z5265 u87 87) u103 103),Z1132,Z1132⟩,⟨Z2198,Z6853,Z2198,Z2198⟩,⟨Z3254,(R Z7522 u94 94),Z3254,Z3254⟩⟩,⟨⟨(R u65 Z415 65),(R Z4759 u78 78),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1396,(R Z5428 u91 91),Z1396,Z1396⟩,⟨(R u15 Z2421 15),(R Z6998 u94 94),(R u15 Z2421 15),(R u15 Z2421 15)⟩,⟨Z3566,(R (R Z7731 u64 64) u128 128),Z3566,Z3566⟩⟩,⟨⟨Z662,(R Z4871 u78 78),Z662,Z662⟩,⟨(R (R u96 (R Z1658 u94 94) 96) u128 128),(R Z5661 u103 103),(R (R u96 (R Z1658 u94 94) 96) u128 128),(R (R u96 (R Z1658 u94 94) 96) u128 128)⟩,⟨(R u53 Z2724 53),Z7155,(R u53 Z2724 53),(R u53 Z2724 53)⟩,Z3799⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4134,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u4 Z984 4),Z5185,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1972,(R (R Z6730 u64 64) u128 128),Z1972,Z1972⟩,⟨(R u57 Z3003 57),Z7344,(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨Z248,Z4480,Z248,Z248⟩,⟨(R Z1207 u32 32),(R Z5311 u87 87),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨Z2235,Z6892,Z2235,Z2235⟩,⟨Z3351,Z7586,Z3351,Z3351⟩⟩,⟨⟨(R u15 Z494 15),(R (R Z4781 u78 78) u87 87),(R u15 Z494 15),(R u15 Z494 15)⟩,⟨Z1450,(R Z5477 u91 91),Z1450,Z1450⟩,⟨(R Z2479 u64 64),(R (R Z7035 u64 64) u128 128),(R Z2479 u64 64),(R Z2479 u64 64)⟩,⟨Z3601,(R (R (R Z7768 u64 64) u94 94) u128 128),Z3601,Z3601⟩⟩,⟨⟨(R u15 Z708 15),(R Z4900 u78 78),(R u15 Z708 15),(R u15 Z708 15)⟩,⟨Z1765,Z5704,Z1765,Z1765⟩,⟨(R u53 Z2757 53),(R (R Z7187 u64 64) u128 128),(R u53 Z2757 53),(R u53 Z2757 53)⟩,Z3858⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R (R Z4210 u87 87) u103 103),(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1023,(R Z5206 u87 87),Z1023,Z1023⟩,⟨Z2035,Z6760,Z2035,Z2035⟩,⟨(R Z3073 u64 64),(R (R Z7396 u64 64) u128 128),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R u15 Z301 15),(R Z4544 u103 103),(R u15 Z301 15),(R u15 Z301 15)⟩,⟨(R u121 Z1279 121),Z5338,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u106 Z2271 106),Z6919,(R u106 Z2271 106),(R u106 Z2271 106)⟩,⟨Z3420,(R Z7633 u94 94),Z3420,Z3420⟩⟩,⟨⟨(R u4 Z555 4),(R (R Z4804 u78 78) u91 91),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1507,Z5523,Z1507,Z1507⟩,⟨Z2645,Z7073,Z2645,Z2645⟩,⟨Z3680,Z7819,Z3680,Z3680⟩⟩,⟨⟨(R u15 Z724 15),Z5076,(R u15 Z724 15),(R u15 Z724 15)⟩,⟨(R u4 Z1831 4),(R Z5748 u103 103),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u53 Z2808 53),(R (R Z7226 u64 64) u128 128),(R u53 Z2808 53),(R u53 Z2808 53)⟩,Z3881⟩⟩,⟨⟨⟨(R u4 Z158 4),Z4301,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z1099,(R Z5231 u87 87),Z1099,Z1099⟩,⟨(R (R Z2080 u103 103) u112 112),Z6806,(R (R Z2080 u103 103) u112 112),(R (R Z2080 u103 103) u112 112)⟩,⟨Z3158,(R (R Z7467 u64 64) u128 128),Z3158,Z3158⟩⟩,⟨⟨(R u68 Z361 68),Z4704,(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R (R Z1336 u94 94) u122 122),(R Z5398 u112 112),(R (R Z1336 u94 94) u122 122),(R (R Z1336 u94 94) u122 122)⟩,⟨Z2363,(R (R Z6945 u64 64) u128 128),Z2363,Z2363⟩,⟨Z3491,(R (R Z7686 u64 64) u128 128),Z3491,Z3491⟩⟩,⟨⟨(R u68 Z592 68),(R (R Z4838 u78 78) u103 103),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R u15 Z1569 15),(R Z5568 u112 112),(R u15 Z1569 15),(R u15 Z1569 15)⟩,⟨(R Z2692 u50 50),(R (R Z7117 u64 64) u128 128),(R Z2692 u50 50),(R Z2692 u50 50)⟩,⟨Z3730,(R (R Z7845 u64 64) u128 128),Z3730,Z3730⟩⟩,⟨⟨Z833,(R Z5101 u91 91),Z833,Z833⟩,⟨Z1871,(R Z5848 u112 112),Z1871,Z1871⟩,⟨(R Z2880 u64 64),Z7261,(R Z2880 u64 64),(R Z2880 u64 64)⟩,(R (R Z3984 u78 78) u87 87)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4034 u78 78),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z941,(R Z5146 u103 103),Z941,Z941⟩,⟨Z1954,(R (R Z6597 u64 64) u128 128),Z1954,Z1954⟩,⟨(R u57 Z2928 57),Z7302,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u1 Z188 1),(R Z4364 u91 91),(R u1 Z188 1),(R u1 Z188 1)⟩,⟨Z1146,(R Z5283 u87 87),Z1146,Z1146⟩,⟨Z2212,Z6870,Z2212,Z2212⟩,⟨(R (R Z3258 u125 125) u128 128),Z7536,(R (R Z3258 u125 125) u128 128),(R (R Z3258 u125 125) u128 128)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4765 u78 78),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R Z1415 u32 32),(R Z5445 u91 91),(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨Z2456,Z7004,Z2456,Z2456⟩,⟨Z3577,(R (R (R Z7740 u64 64) u94 94) u128 128),Z3577,Z3577⟩⟩,⟨⟨Z666,(R Z4875 u78 78),Z666,Z666⟩,⟨(R u65 Z1689 65),Z5676,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u53 Z2735 53),(R (R Z7166 u64 64) u128 128),(R u53 Z2735 53),(R u53 Z2735 53)⟩,Z3823⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4170,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u4 Z990 4),Z5190,(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z1976,Z6735,Z1976,Z1976⟩,⟨(R u57 Z3013 57),(R Z7359 u94 94),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨Z254,Z4500,Z254,Z254⟩,⟨(R u96 Z1222 96),(R Z5318 u91 91),(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨(R Z2239 u105 105),Z6901,(R Z2239 u105 105),(R Z2239 u105 105)⟩,⟨Z3357,(R Z7593 u94 94),Z3357,Z3357⟩⟩,⟨⟨(R u15 Z506 15),(R Z4785 u78 78),(R u15 Z506 15),(R u15 Z506 15)⟩,⟨Z1472,(R (R Z5491 u91 91) u112 112),Z1472,Z1472⟩,⟨(R u114 Z2599 114),Z7044,(R u114 Z2599 114),(R u114 Z2599 114)⟩,⟨Z3633,Z7782,Z3633,Z3633⟩⟩,⟨⟨(R u15 Z712 15),(R Z5057 u87 87),(R u15 Z712 15),(R u15 Z712 15)⟩,⟨Z1790,(R Z5721 u103 103),Z1790,Z1790⟩,⟨(R u117 (R u114 Z2780 114) 117),Z7196,(R u117 (R u114 Z2780 114) 117),(R u117 (R u114 Z2780 114) 117)⟩,Z3862⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R Z4238 u87 87),(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u117 Z1056 117),(R (R (R Z5211 u87 87) u91 91) u103 103),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z2041,Z6770,Z2041,Z2041⟩,⟨Z3086,Z7430,Z3086,Z3086⟩⟩,⟨⟨(R (R (R Z333 u79 79) u87 87) u103 103),(R Z4552 u103 103),(R (R (R Z333 u79 79) u87 87) u103 103),(R (R (R Z333 u79 79) u87 87) u103 103)⟩,⟨Z1294,(R Z5356 u112 112),Z1294,Z1294⟩,⟨(R u106 Z2282 106),Z6926,(R u106 Z2282 106),(R u106 Z2282 106)⟩,⟨Z3427,(R Z7646 u94 94),Z3427,Z3427⟩⟩,⟨⟨(R u4 Z563 4),(R (R Z4810 u78 78) u91 91),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1517,Z5529,Z1517,Z1517⟩,⟨(R Z2660 u113 113),Z7080,(R Z2660 u113 113),(R Z2660 u113 113)⟩,⟨Z3686,Z7827,Z3686,Z3686⟩⟩,⟨⟨(R u15 Z730 15),Z5084,(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R u4 Z1837 4),(R Z5799 u112 112),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u53 Z2818 53),Z7235,(R u53 Z2818 53),(R u53 Z2818 53)⟩,Z3885⟩⟩,⟨⟨⟨(R u68 Z163 68),Z4306,(R u68 Z163 68),(R u68 Z163 68)⟩,⟨Z1108,(R (R Z5247 u87 87) u103 103),Z1108,Z1108⟩,⟨(R u106 Z2175 106),Z6823,(R u106 Z2175 106),(R u106 Z2175 106)⟩,⟨(R Z3182 u64 64),(R (R Z7478 u64 64) u128 128),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨(R u68 Z371 68),Z4720,(R u68 Z371 68),(R u68 Z371 68)⟩,⟨(R (R Z1340 u94 94) u122 122),Z5408,(R (R Z1340 u94 94) u122 122),(R (R Z1340 u94 94) u122 122)⟩,⟨(R u109 (R u106 Z2380 106) 109),Z6962,(R u109 (R u106 Z2380 106) 109),(R u109 (R u106 Z2380 106) 109)⟩,⟨Z3527,(R Z7694 u94 94),Z3527,Z3527⟩⟩,⟨⟨(R u109 Z644 109),(R Z4845 u78 78),(R u109 Z644 109),(R u109 Z644 109)⟩,⟨(R u15 Z1573 15),Z5577,(R u15 Z1573 15),(R u15 Z1573 15)⟩,⟨Z2698,(R Z7128 u94 94),Z2698,Z2698⟩,⟨Z3759,(R (R Z7851 u64 64) u128 128),Z3759,Z3759⟩⟩,⟨⟨(R u65 Z849 65),(R Z5108 u112 112),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u117 Z1907 117),(R Z5852 u112 112),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨Z2895,Z7275,Z2895,Z2895⟩,(R (R Z3991 u78 78) u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4042 u78 78),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R (R Z968 u87 87) u91 91),Z5162,(R (R Z968 u87 87) u91 91),(R (R Z968 u87 87) u91 91)⟩,⟨Z1962,Z6716,Z1962,Z1962⟩,⟨(R u57 Z2947 57),(R (R Z7319 u64 64) u128 128),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u65 Z208 65),Z4402,(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1155,(R (R Z5296 u87 87) u112 112),Z1155,Z1155⟩,⟨Z2221,(R (R Z6880 u64 64) u128 128),Z2221,Z2221⟩,⟨(R Z3263 u125 125),(R (R Z7556 u64 64) u128 128),(R Z3263 u125 125),(R Z3263 u125 125)⟩⟩,⟨⟨Z461,(R (R (R Z4769 u78 78) u87 87) u91 91),Z461,Z461⟩,⟨(R u96 Z1431 96),(R Z5453 u91 91),(R u96 Z1431 96),(R u96 Z1431 96)⟩,⟨Z2463,(R (R Z7015 u64 64) u128 128),Z2463,Z2463⟩,⟨Z3585,(R Z7751 u94 94),Z3585,Z3585⟩⟩,⟨⟨Z670,(R (R Z4887 u78 78) u112 112),Z670,Z670⟩,⟨(R Z1734 u42 42),(R Z5689 u112 112),(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R u117 Z2741 117),(R (R Z7172 u64 64) u128 128),(R u117 Z2741 117),(R u117 Z2741 117)⟩,Z3829⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z4186,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u68 Z1006 68),(R Z5194 u87 87),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z1995,Z6744,Z1995,Z1995⟩,⟨(R u121 Z3027 121),Z7365,(R u121 Z3027 121),(R u121 Z3027 121)⟩⟩,⟨⟨Z270,Z4508,Z270,Z270⟩,⟨(R Z1231 u87 87),(R Z5325 u91 91),(R Z1231 u87 87),(R Z1231 u87 87)⟩,⟨Z2248,Z6908,Z2248,Z2248⟩,⟨Z3376,Z7602,Z3376,Z3376⟩⟩,⟨⟨(R Z541 u79 79),(R (R Z4792 u78 78) u112 112),(R Z541 u79 79),(R Z541 u79 79)⟩,⟨Z1487,(R Z5501 u91 91),Z1487,Z1487⟩,⟨(R u114 (R Z2609 u113 113) 114),Z7053,(R u114 (R Z2609 u113 113) 114),(R u114 (R Z2609 u113 113) 114)⟩,⟨Z3642,Z7787,Z3642,Z3642⟩⟩,⟨⟨(R u15 Z716 15),(R Z5064 u87 87),(R u15 Z716 15),(R u15 Z716 15)⟩,⟨Z1815,(R (R Z5734 u103 103) u112 112),Z1815,Z1815⟩,⟨(R u117 (R u114 Z2784 114) 117),(R (R Z7201 u64 64) u128 128),(R u117 (R u114 Z2784 114) 117),(R u117 (R u114 Z2784 114) 117)⟩,Z3873⟩⟩,⟨⟨⟨(R u4 Z145 4),(R Z4250 u87 87),(R u4 Z145 4),(R u4 Z145 4)⟩,⟨(R u117 Z1069 117),(R (R Z5219 u87 87) u91 91),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z2050,(R Z6783 u94 94),Z2050,Z2050⟩,⟨(R (R Z3099 u122 122) u128 128),(R Z7449 u94 94),(R (R Z3099 u122 122) u128 128),(R (R Z3099 u122 122) u128 128)⟩⟩,⟨⟨(R u4 Z340 4),(R Z4658 u112 112),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1305,(R (R Z5366 u103 103) u112 112),Z1305,Z1305⟩,⟨(R u109 Z2325 109),(R (R Z6931 u64 64) u128 128),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3462,Z7657,Z3462,Z3462⟩⟩,⟨⟨(R u68 Z577 68),(R (R Z4815 u78 78) u103 103),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R Z1521 u32 32),(R Z5537 u103 103),(R Z1521 u32 32),(R Z1521 u32 32)⟩,⟨(R Z2665 u113 113),(R (R Z7094 u64 64) u128 128),(R Z2665 u113 113),(R Z2665 u113 113)⟩,⟨Z3718,Z7833,Z3718,Z3718⟩⟩,⟨⟨(R u15 Z765 15),(R Z5088 u91 91),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R u68 Z1853 68),Z5809,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u53 Z2822 53),Z7245,(R u53 Z2822 53),(R u53 Z2822 53)⟩,Z3963⟩⟩,⟨⟨⟨(R u68 Z167 68),(R Z4322 u91 91),(R u68 Z167 68),(R u68 Z167 68)⟩,⟨Z1121,(R Z5254 u87 87),Z1121,Z1121⟩,⟨(R u106 (R Z2184 u105 105) 106),(R (R Z6838 u64 64) u128 128),(R u106 (R Z2184 u105 105) 106),(R u106 (R Z2184 u105 105) 106)⟩,⟨(R (R (R Z3208 u94 94) u125 125) u128 128),(R (R Z7485 u64 64) u128 128),(R (R (R Z3208 u94 94) u125 125) u128 128),(R (R (R Z3208 u94 94) u125 125) u128 128)⟩⟩,⟨⟨(R u68 Z378 68),Z4730,(R u68 Z378 68),(R u68 Z378 68)⟩,⟨Z1349,Z5414,Z1349,Z1349⟩,⟨Z2407,Z6979,Z2407,Z2407⟩,⟨Z3536,(R (R Z7704 u64 64) u128 128),Z3536,Z3536⟩⟩,⟨⟨Z654,(R (R Z4850 u78 78) u103 103),Z654,Z654⟩,⟨(R u96 Z1638 96),Z5583,(R u96 Z1638 96),(R u96 Z1638 96)⟩,⟨(R u114 Z2704 114),(R (R (R Z7136 u64 64) u94 94) u128 128),(R u114 Z2704 114),(R u114 Z2704 114)⟩,Z3763⟩,⟨⟨Z885,Z5113,Z885,Z885⟩,⟨Z1926,Z5866,Z1926,Z1926⟩,⟨(R Z2906 u128 128),Z7280,(R Z2906 u128 128),(R Z2906 u128 128)⟩,(R Z3995 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4122 u87 87),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u4 Z976 4),(R Z5175 u112 112),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1968,(R Z6721 u94 94),Z1968,Z1968⟩,⟨Z2999,Z7334,Z2999,Z2999⟩⟩,⟨⟨(R u65 Z218 65),Z4414,(R u65 Z218 65),(R u65 Z218 65)⟩,⟨Z1189,(R Z5307 u87 87),Z1189,Z1189⟩,⟨Z2225,Z6885,Z2225,Z2225⟩,⟨Z3335,Z7576,Z3335,Z3335⟩⟩,⟨⟨(R u106 Z476 106),(R (R Z4775 u78 78) u87 87),(R u106 Z476 106),(R u106 Z476 106)⟩,⟨(R u96 Z1438 96),(R (R Z5462 u91 91) u103 103),(R u96 Z1438 96),(R u96 Z1438 96)⟩,⟨Z2472,Z7028,Z2472,Z2472⟩,⟨Z3593,(R (R (R Z7762 u64 64) u94 94) u128 128),Z3593,Z3593⟩⟩,⟨⟨Z675,(R Z4896 u78 78),Z675,Z675⟩,⟨(R u114 (R u106 Z1746 106) 114),Z5698,(R u114 (R u106 Z1746 106) 114),(R u114 (R u106 Z1746 106) 114)⟩,⟨(R (R u117 (R Z2752 u113 113) 117) u125 125),Z7182,(R (R u117 (R Z2752 u113 113) 117) u125 125),(R (R u117 (R Z2752 u113 113) 117) u125 125)⟩,Z3835⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R (R Z4196 u87 87) u91 91),(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u68 Z1013 68),(R (R Z5201 u87 87) u112 112),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z2003,Z6750,Z2003,Z2003⟩,⟨(R u121 Z3039 121),(R (R Z7382 u64 64) u128 128),(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R Z279 u78 78),(R (R Z4526 u103 103) u112 112),(R Z279 u78 78),(R Z279 u78 78)⟩,⟨(R u57 Z1248 57),(R Z5333 u112 112),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R Z2266 u42 42),Z6913,(R Z2266 u42 42),(R Z2266 u42 42)⟩,⟨Z3413,(R (R Z7626 u64 64) u128 128),Z3413,Z3413⟩⟩,⟨⟨Z546,(R Z4798 u78 78),Z546,Z546⟩,⟨(R (R Z1498 u94 94) u125 125),(R Z5506 u91 91),(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨Z2623,Z7065,Z2623,Z2623⟩,⟨Z3651,(R (R Z7796 u64 64) u128 128),Z3651,Z3651⟩⟩,⟨⟨(R u15 Z720 15),(R Z5071 u87 87),(R u15 Z720 15),(R u15 Z720 15)⟩,⟨(R u4 Z1822 4),(R Z5743 u103 103),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u117 Z2788 117),(R Z7217 u94 94),(R u117 Z2788 117),(R u117 Z2788 117)⟩,Z3877⟩⟩,⟨⟨⟨(R u4 Z154 4),(R Z4272 u103 103),(R u4 Z154 4),(R u4 Z154 4)⟩,⟨Z1088,(R (R Z5224 u87 87) u103 103),Z1088,Z1088⟩,⟨Z2072,(R (R Z6792 u64 64) u128 128),Z2072,Z2072⟩,⟨(R (R Z3104 u122 122) u128 128),Z7456,(R (R Z3104 u122 122) u128 128),(R (R Z3104 u122 122) u128 128)⟩⟩,⟨⟨(R u4 Z347 4),(R Z4670 u112 112),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1316,(R Z5372 u103 103),Z1316,Z1316⟩,⟨(R (R u109 (R Z2346 u105 105) 109) u125 125),Z6940,(R (R u109 (R Z2346 u105 105) 109) u125 125),(R (R u109 (R Z2346 u105 105) 109) u125 125)⟩,⟨Z3471,(R (R Z7672 u64 64) u128 128),Z3471,Z3471⟩⟩,⟨⟨(R u68 Z586 68),(R Z4822 u78 78),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R u15 Z1565 15),(R Z5552 u112 112),(R u15 Z1565 15),(R u15 Z1565 15)⟩,⟨Z2683,(R Z7108 u94 94),Z2683,Z2683⟩,⟨Z3725,(R (R Z7839 u64 64) u128 128),Z3725,Z3725⟩⟩,⟨⟨(R Z784 u32 32),(R (R Z5095 u91 91) u112 112),(R Z784 u32 32),(R Z784 u32 32)⟩,⟨(R u68 Z1860 68),(R Z5843 u112 112),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R (R Z2857 u87 87) u103 103),(R Z7254 u94 94),(R (R Z2857 u87 87) u103 103),(R (R Z2857 u87 87) u103 103)⟩,(R Z3980 u78 78)⟩⟩,⟨⟨⟨(R u68 Z171 68),(R (R Z4342 u91 91) u112 112),(R u68 Z171 68),(R u68 Z171 68)⟩,⟨(R Z1126 u94 94),(R (R Z5259 u87 87) u103 103),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z2189,(R (R (R Z6847 u64 64) u94 94) u128 128),Z2189,Z2189⟩,⟨(R Z3233 u64 64),Z7501,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4753 u78 78) u91 91),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1365,(R Z5419 u91 91),Z1365,Z1365⟩,⟨(R u15 Z2411 15),(R (R Z6991 u64 64) u128 128),(R u15 Z2411 15),(R u15 Z2411 15)⟩,⟨Z3542,Z7720,Z3542,Z3542⟩⟩,⟨⟨Z658,(R (R Z4856 u78 78) u103 103),Z658,Z658⟩,⟨(R (R u96 (R Z1654 u94 94) 96) u128 128),(R Z5654 u103 103),(R (R u96 (R Z1654 u94 94) 96) u128 128),(R (R u96 (R Z1654 u94 94) 96) u128 128)⟩,⟨Z2709,Z7142,Z2709,Z2709⟩,Z3789⟩,⟨⟨(R u114 Z899 114),(R Z5131 u112 112),(R u114 Z899 114),(R u114 Z899 114)⟩,⟨Z1939,Z5872,Z1939,Z1939⟩,⟨(R Z2910 u128 128),Z7287,(R Z2910 u128 128),(R Z2910 u128 128)⟩,(R (R Z4007 u78 78) u103 103)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R Z4022 u78 78) u112 112),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z911,(R (R Z5141 u103 103) u112 112),Z911,Z911⟩,⟨Z1948,Z6469,Z1948,Z1948⟩,⟨(R u57 Z2918 57),(R Z7297 u94 94),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u1 Z180 1),(R Z4356 u91 91),(R u1 Z180 1),(R u1 Z180 1)⟩,⟨Z1134,(R (R Z5266 u87 87) u103 103),Z1134,Z1134⟩,⟨Z2204,(R (R Z6855 u64 64) u128 128),Z2204,Z2204⟩,⟨Z3255,(R Z7525 u94 94),Z3255,Z3255⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4761 u78 78) u112 112),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1398,(R Z5429 u91 91),Z1398,Z1398⟩,⟨(R u109 Z2439 109),(R (R (R Z7000 u64 64) u94 94) u128 128),(R u109 Z2439 109),(R u109 Z2439 109)⟩,⟨Z3572,(R (R Z7732 u64 64) u128 128),Z3572,Z3572⟩⟩,⟨⟨Z663,(R Z4872 u78 78),Z663,Z663⟩,⟨Z1659,(R Z5662 u103 103),Z1659,Z1659⟩,⟨(R u53 Z2725 53),(R (R Z7157 u64 64) u128 128),(R u53 Z2725 53),(R u53 Z2725 53)⟩,Z3801⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4142,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u4 Z986 4),Z5187,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z1973,Z6732,Z1973,Z1973⟩,⟨(R u57 Z3010 57),(R (R Z7352 u64 64) u128 128),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨Z249,(R Z4488 u112 112),Z249,Z249⟩,⟨(R Z1208 u32 32),(R Z5312 u87 87),(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨(R Z2236 u105 105),Z6897,(R Z2236 u105 105),(R Z2236 u105 105)⟩,⟨Z3352,(R (R Z7587 u64 64) u128 128),Z3352,Z3352⟩⟩,⟨⟨(R u15 Z499 15),(R (R Z4782 u78 78) u87 87),(R u15 Z499 15),(R u15 Z499 15)⟩,⟨Z1469,(R Z5479 u91 91),Z1469,Z1469⟩,⟨(R u57 (R u53 Z2518 53) 57),(R (R Z7036 u64 64) u128 128),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3603,Z7776,Z3603,Z3603⟩⟩,⟨⟨(R u15 Z709 15),(R Z4901 u78 78),(R u15 Z709 15),(R u15 Z709 15)⟩,⟨Z1782,Z5705,Z1782,Z1782⟩,⟨(R u53 Z2761 53),(R Z7192 u94 94),(R u53 Z2761 53),(R u53 Z2761 53)⟩,Z3859⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R Z4218 u87 87),(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u53 Z1027 53),(R Z5207 u87 87),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z2038,Z6761,Z2038,Z2038⟩,⟨(R Z3074 u64 64),(R (R Z7397 u64 64) u128 128),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨(R (R Z328 u79 79) u87 87),(R Z4546 u103 103),(R (R Z328 u79 79) u87 87),(R (R Z328 u79 79) u87 87)⟩,⟨(R u121 Z1280 121),Z5339,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u106 Z2272 106),Z6920,(R u106 Z2272 106),(R u106 Z2272 106)⟩,⟨Z3422,Z7641,Z3422,Z3422⟩⟩,⟨⟨(R u4 Z557 4),(R (R (R Z4806 u78 78) u91 91) u112 112),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1508,(R Z5525 u112 112),Z1508,Z1508⟩,⟨Z2646,Z7076,Z2646,Z2646⟩,⟨Z3682,(R (R Z7822 u64 64) u128 128),Z3682,Z3682⟩⟩,⟨⟨(R u15 Z725 15),(R Z5077 u103 103),(R u15 Z725 15),(R u15 Z725 15)⟩,⟨(R u4 Z1833 4),(R Z5749 u103 103),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u53 Z2809 53),(R Z7228 u94 94),(R u53 Z2809 53),(R u53 Z2809 53)⟩,Z3882⟩⟩,⟨⟨⟨(R u68 Z160 68),Z4302,(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z1100,(R Z5232 u87 87),Z1100,Z1100⟩,⟨(R (R Z2081 u103 103) u112 112),(R Z6808 u94 94),(R (R Z2081 u103 103) u112 112),(R (R Z2081 u103 103) u112 112)⟩,⟨(R Z3179 u64 64),Z7470,(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨(R u68 Z365 68),Z4714,(R u68 Z365 68),(R u68 Z365 68)⟩,⟨(R (R Z1337 u94 94) u122 122),(R Z5399 u112 112),(R (R Z1337 u94 94) u122 122),(R (R Z1337 u94 94) u122 122)⟩,⟨Z2364,(R Z6949 u94 94),Z2364,Z2364⟩,⟨Z3493,(R (R Z7687 u64 64) u128 128),Z3493,Z3493⟩⟩,⟨⟨Z595,(R Z4840 u78 78),Z595,Z595⟩,⟨(R u15 Z1570 15),(R Z5569 u112 112),(R u15 Z1570 15),(R u15 Z1570 15)⟩,⟨(R u114 Z2693 114),Z7122,(R u114 Z2693 114),(R u114 Z2693 114)⟩,⟨Z3732,(R (R Z7847 u64 64) u128 128),Z3732,Z3732⟩⟩,⟨⟨(R u65 Z840 65),Z5103,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u53 Z1874 53),(R Z5849 u112 112),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R Z2881 u64 64),Z7262,(R Z2881 u64 64),(R Z2881 u64 64)⟩,(R Z3988 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4037 u78 78),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R (R Z964 u87 87) u91 91),(R Z5158 u112 112),(R (R Z964 u87 87) u91 91),(R (R Z964 u87 87) u91 91)⟩,⟨Z1957,(R (R Z6669 u64 64) u128 128),Z1957,Z1957⟩,⟨(R u57 Z2929 57),Z7304,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u65 Z202 65),Z4374,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1151,(R (R Z5293 u87 87) u112 112),Z1151,Z1151⟩,⟨Z2214,(R (R Z6873 u64 64) u128 128),Z2214,Z2214⟩,⟨(R (R Z3259 u125 125) u128 128),(R (R Z7538 u64 64) u128 128),(R (R Z3259 u125 125) u128 128),(R (R Z3259 u125 125) u128 128)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4766 u78 78),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1418,(R (R Z5447 u91 91) u112 112),Z1418,Z1418⟩,⟨Z2458,Z7005,Z2458,Z2458⟩,⟨Z3579,(R Z7742 u94 94),Z3579,Z3579⟩⟩,⟨⟨Z667,(R (R Z4884 u78 78) u112 112),Z667,Z667⟩,⟨(R u65 Z1698 65),Z5677,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u53 Z2736 53),Z7167,(R u53 Z2736 53),(R u53 Z2736 53)⟩,Z3826⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4172,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u68 Z999 68),Z5191,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1982,(R Z6738 u94 94),Z1982,Z1982⟩,⟨(R u57 Z3014 57),(R (R (R Z7361 u64 64) u94 94) u128 128),(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨Z257,Z4502,Z257,Z257⟩,⟨(R u96 Z1223 96),(R Z5322 u91 91),(R u96 Z1223 96),(R u96 Z1223 96)⟩,⟨(R Z2241 u105 105),Z6902,(R Z2241 u105 105),(R Z2241 u105 105)⟩,⟨Z3359,(R Z7594 u94 94),Z3359,Z3359⟩⟩,⟨⟨(R u15 Z512 15),(R Z4787 u78 78),(R u15 Z512 15),(R u15 Z512 15)⟩,⟨Z1473,(R (R Z5492 u91 91) u112 112),Z1473,Z1473⟩,⟨(R u114 Z2602 114),Z7049,(R u114 Z2602 114),(R u114 Z2602 114)⟩,⟨Z3635,Z7783,Z3635,Z3635⟩⟩,⟨⟨(R u15 Z713 15),(R (R Z5058 u87 87) u91 91),(R u15 Z713 15),(R u15 Z713 15)⟩,⟨Z1799,(R Z5723 u103 103),Z1799,Z1799⟩,⟨(R u117 Z2781 117),Z7197,(R u117 Z2781 117),(R u117 Z2781 117)⟩,Z3863⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R Z4239 u87 87),(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u117 Z1058 117),(R (R Z5213 u87 87) u91 91),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z2042,Z6775,Z2042,Z2042⟩,⟨Z3087,(R (R Z7433 u64 64) u128 128),Z3087,Z3087⟩⟩,⟨⟨Z334,(R Z4594 u112 112),Z334,Z334⟩,⟨Z1299,Z5359,Z1299,Z1299⟩,⟨(R u106 Z2284 106),Z6927,(R u106 Z2284 106),(R u106 Z2284 106)⟩,⟨Z3428,(R Z7648 u94 94),Z3428,Z3428⟩⟩,⟨⟨(R u4 Z564 4),(R (R Z4811 u78 78) u91 91),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1518,Z5530,Z1518,Z1518⟩,⟨(R Z2661 u113 113),(R (R Z7081 u64 64) u128 128),(R Z2661 u113 113),(R Z2661 u113 113)⟩,⟨Z3690,(R (R Z7829 u64 64) u128 128),Z3690,Z3690⟩⟩,⟨⟨(R u15 Z731 15),Z5085,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u4 Z1838 4),(R Z5800 u112 112),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u53 Z2819 53),(R (R Z7237 u64 64) u128 128),(R u53 Z2819 53),(R u53 Z2819 53)⟩,Z3886⟩⟩,⟨⟨⟨(R u68 Z164 68),Z4308,(R u68 Z164 68),(R u68 Z164 68)⟩,⟨Z1114,(R Z5249 u87 87),Z1114,Z1114⟩,⟨(R u106 Z2177 106),Z6826,(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨Z3183,Z7480,Z3183,Z3183⟩⟩,⟨⟨(R u68 Z372 68),Z4722,(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1343,Z5409,Z1343,Z1343⟩,⟨(R u109 Z2382 109),Z6965,(R u109 Z2382 109),(R u109 Z2382 109)⟩,⟨Z3528,(R (R (R Z7696 u64 64) u94 94) u128 128),Z3528,Z3528⟩⟩,⟨⟨(R u109 Z645 109),(R Z4846 u78 78),(R u109 Z645 109),(R u109 Z645 109)⟩,⟨(R u96 Z1583 96),Z5579,(R u96 Z1583 96),(R u96 Z1583 96)⟩,⟨Z2699,(R Z7131 u94 94),Z2699,Z2699⟩,⟨Z3760,(R (R Z7852 u64 64) u128 128),Z3760,Z3760⟩⟩,⟨⟨(R u65 Z851 65),Z5110,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u117 (R u109 Z1914 109) 117),Z5863,(R u117 (R u109 Z1914 109) 117),(R u117 (R u109 Z1914 109) 117)⟩,⟨Z2898,(R (R Z7277 u64 64) u128 128),Z2898,Z2898⟩,(R (R Z3992 u78 78) u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4043 u78 78),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R Z969 u87 87) u91 91),Z5163,(R (R Z969 u87 87) u91 91),(R (R Z969 u87 87) u91 91)⟩,⟨Z1963,Z6717,Z1963,Z1963⟩,⟨(R u57 Z2950 57),Z7320,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u65 Z212 65),Z4404,(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1182,(R (R Z5297 u87 87) u112 112),Z1182,Z1182⟩,⟨Z2222,(R (R Z6882 u64 64) u128 128),Z2222,Z2222⟩,⟨Z3317,(R (R Z7565 u64 64) u128 128),Z3317,Z3317⟩⟩,⟨⟨(R Z462 u42 42),(R (R Z4770 u78 78) u87 87),(R Z462 u42 42),(R Z462 u42 42)⟩,⟨(R u96 Z1432 96),(R (R (R Z5457 u91 91) u103 103) u112 112),(R u96 Z1432 96),(R u96 Z1432 96)⟩,⟨Z2465,(R (R Z7021 u64 64) u128 128),Z2465,Z2465⟩,⟨Z3586,(R (R (R Z7753 u64 64) u94 94) u128 128),Z3586,Z3586⟩⟩,⟨⟨Z671,(R (R Z4888 u78 78) u112 112),Z671,Z671⟩,⟨(R (R Z1736 u42 42) u50 50),(R Z5690 u112 112),(R (R Z1736 u42 42) u50 50),(R (R Z1736 u42 42) u50 50)⟩,⟨(R u117 Z2744 117),Z7173,(R u117 Z2744 117),(R u117 Z2744 117)⟩,Z3830⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R Z4189 u87 87),(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u68 Z1008 68),(R Z5196 u87 87),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z1998,Z6745,Z1998,Z1998⟩,⟨(R u121 Z3028 121),Z7366,(R u121 Z3028 121),(R u121 Z3028 121)⟩⟩,⟨⟨(R Z275 u78 78),Z4510,(R Z275 u78 78),(R Z275 u78 78)⟩,⟨Z1235,(R Z5326 u91 91),Z1235,Z1235⟩,⟨Z2249,Z6910,Z2249,Z2249⟩,⟨Z3378,(R (R Z7604 u64 64) u128 128),Z3378,Z3378⟩⟩,⟨⟨(R Z543 u91 91),(R Z4795 u78 78),(R Z543 u91 91),(R Z543 u91 91)⟩,⟨(R (R Z1495 u94 94) u125 125),(R Z5503 u91 91),(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨(R (R u114 (R Z2610 u113 113) 114) u122 122),Z7056,(R (R u114 (R Z2610 u113 113) 114) u122 122),(R (R u114 (R Z2610 u113 113) 114) u122 122)⟩,⟨Z3644,(R (R Z7790 u64 64) u128 128),Z3644,Z3644⟩⟩,⟨⟨(R u15 Z717 15),(R (R Z5066 u87 87) u112 112),(R u15 Z717 15),(R u15 Z717 15)⟩,⟨(R Z1816 u103 103),(R (R Z5735 u103 103) u112 112),(R Z1816 u103 103),(R Z1816 u103 103)⟩,⟨(R u117 (R u114 Z2785 114) 117),(R Z7205 u94 94),(R u117 (R u114 Z2785 114) 117),(R u117 (R u114 Z2785 114) 117)⟩,Z3874⟩⟩,⟨⟨⟨(R u4 Z146 4),Z4266,(R u4 Z146 4),(R u4 Z146 4)⟩,⟨(R Z1070 u87 87),(R (R Z5220 u87 87) u91 91),(R Z1070 u87 87),(R Z1070 u87 87)⟩,⟨Z2052,Z6784,Z2052,Z2052⟩,⟨(R (R Z3100 u122 122) u128 128),(R Z7450 u94 94),(R (R Z3100 u122 122) u128 128),(R (R Z3100 u122 122) u128 128)⟩⟩,⟨⟨(R u4 Z341 4),(R Z4662 u112 112),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1310,(R Z5369 u103 103),Z1310,Z1310⟩,⟨(R u109 Z2336 109),Z6933,(R u109 Z2336 109),(R u109 Z2336 109)⟩,⟨Z3465,(R (R Z7659 u64 64) u128 128),Z3465,Z3465⟩⟩,⟨⟨(R u68 Z580 68),(R Z4817 u78 78),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R Z1524 u32 32),(R Z5538 u103 103),(R Z1524 u32 32),(R Z1524 u32 32)⟩,⟨Z2666,Z7098,Z2666,Z2666⟩,⟨Z3719,Z7834,Z3719,Z3719⟩⟩,⟨⟨(R u15 Z767 15),(R Z5090 u91 91),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u68 Z1854 68),Z5812,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u117 Z2833 117),(R (R Z7247 u64 64) u128 128),(R u117 Z2833 117),(R u117 Z2833 117)⟩,(R Z3977 u78 78)⟩⟩,⟨⟨⟨(R u68 Z168 68),(R Z4324 u91 91),(R u68 Z168 68),(R u68 Z168 68)⟩,⟨(R Z1123 u94 94),(R Z5255 u87 87),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R (R u106 (R Z2185 u105 105) 106) u122 122),(R Z6839 u94 94),(R (R u106 (R Z2185 u105 105) 106) u122 122),(R (R u106 (R Z2185 u105 105) 106) u122 122)⟩,⟨(R (R (R Z3209 u94 94) u122 122) u125 125),(R (R Z7487 u64 64) u128 128),(R (R (R Z3209 u94 94) u122 122) u125 125),(R (R (R Z3209 u94 94) u122 122) u125 125)⟩⟩,⟨⟨(R u68 Z379 68),Z4732,(R u68 Z379 68),(R u68 Z379 68)⟩,⟨Z1358,Z5415,Z1358,Z1358⟩,⟨(R u15 Z2408 15),(R (R Z6981 u64 64) u128 128),(R u15 Z2408 15),(R u15 Z2408 15)⟩,⟨Z3538,Z7712,Z3538,Z3538⟩⟩,⟨⟨Z655,(R (R (R Z4852 u78 78) u103 103) u112 112),Z655,Z655⟩,⟨(R u96 Z1640 96),Z5584,(R u96 Z1640 96),(R u96 Z1640 96)⟩,⟨(R u114 Z2705 114),Z7139,(R u114 Z2705 114),(R u114 Z2705 114)⟩,Z3784⟩,⟨⟨(R Z890 u50 50),Z5114,(R Z890 u50 50),(R Z890 u50 50)⟩,⟨Z1931,Z5869,Z1931,Z1931⟩,⟨(R Z2907 u128 128),(R (R Z7282 u64 64) u128 128),(R Z2907 u128 128),(R Z2907 u128 128)⟩,(R Z3996 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4124 u87 87),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u4 Z978 4),(R Z5176 u112 112),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1969,Z6722,Z1969,Z1969⟩,⟨(R u57 Z3000 57),Z7337,(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R u65 Z219 65),Z4416,(R u65 Z219 65),(R u65 Z219 65)⟩,⟨Z1192,(R Z5308 u87 87),Z1192,Z1192⟩,⟨Z2232,Z6886,Z2232,Z2232⟩,⟨Z3337,(R (R Z7577 u64 64) u128 128),Z3337,Z3337⟩⟩,⟨⟨(R u106 Z482 106),(R (R (R Z4777 u78 78) u87 87) u112 112),(R u106 Z482 106),(R u106 Z482 106)⟩,⟨(R u96 Z1439 96),(R (R Z5463 u91 91) u103 103),(R u96 Z1439 96),(R u96 Z1439 96)⟩,⟨(R Z2475 u64 64),(R (R Z7030 u64 64) u128 128),(R Z2475 u64 64),(R Z2475 u64 64)⟩,⟨Z3594,(R Z7763 u94 94),Z3594,Z3594⟩⟩,⟨⟨Z676,(R Z4897 u78 78),Z676,Z676⟩,⟨(R u106 Z1749 106),Z5700,(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨Z2753,Z7183,Z2753,Z2753⟩,Z3837⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R Z4198 u87 87),(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u68 Z1015 68),(R Z5203 u87 87),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z2030,(R Z6754 u94 94),Z2030,Z2030⟩,⟨(R Z3050 u91 91),(R (R Z7387 u64 64) u128 128),(R Z3050 u91 91),(R Z3050 u91 91)⟩⟩,⟨⟨(R Z280 u78 78),(R (R Z4528 u103 103) u112 112),(R Z280 u78 78),(R Z280 u78 78)⟩,⟨(R u121 Z1268 121),Z5335,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2267,Z6914,Z2267,Z2267⟩,⟨Z3415,(R (R Z7629 u64 64) u128 128),Z3415,Z3415⟩⟩,⟨⟨(R u4 Z548 4),(R (R Z4799 u78 78) u91 91),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R Z1499 u125 125),(R Z5507 u91 91),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨Z2634,(R (R Z7067 u64 64) u128 128),Z2634,Z2634⟩,⟨Z3671,(R (R Z7807 u64 64) u128 128),Z3671,Z3671⟩⟩,⟨⟨(R u15 Z721 15),(R Z5072 u87 87),(R u15 Z721 15),(R u15 Z721 15)⟩,⟨(R u4 Z1825 4),(R Z5744 u103 103),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u117 Z2789 117),Z7218,(R u117 Z2789 117),(R u117 Z2789 117)⟩,Z3878⟩⟩,⟨⟨⟨(R u4 Z155 4),(R Z4286 u112 112),(R u4 Z155 4),(R u4 Z155 4)⟩,⟨Z1090,(R Z5226 u87 87),Z1090,Z1090⟩,⟨(R (R Z2077 u103 103) u112 112),(R Z6796 u94 94),(R (R Z2077 u103 103) u112 112),(R (R Z2077 u103 103) u112 112)⟩,⟨(R u57 (R u53 Z3110 53) 57),Z7457,(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R u4 Z351 4),(R Z4672 u112 112),(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1317,Z5386,Z1317,Z1317⟩,⟨(R (R u109 (R Z2347 u105 105) 109) u125 125),Z6941,(R (R u109 (R Z2347 u105 105) 109) u125 125),(R (R u109 (R Z2347 u105 105) 109) u125 125)⟩,⟨Z3472,(R (R Z7677 u64 64) u128 128),Z3472,Z3472⟩⟩,⟨⟨(R u68 Z587 68),(R Z4823 u78 78),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1566,Z5555,Z1566,Z1566⟩,⟨Z2684,Z7109,Z2684,Z2684⟩,⟨Z3726,Z7840,Z3726,Z3726⟩⟩,⟨⟨(R (R (R Z806 u78 78) u79 79) u112 112),(R Z5098 u91 91),(R (R (R Z806 u78 78) u79 79) u112 112),(R (R (R Z806 u78 78) u79 79) u112 112)⟩,⟨(R u68 Z1862 68),(R Z5844 u112 112),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨Z2859,(R (R (R Z7256 u64 64) u94 94) u128 128),Z2859,Z2859⟩,(R (R Z3981 u78 78) u87 87)⟩⟩,⟨⟨⟨(R u68 Z172 68),(R (R Z4344 u91 91) u112 112),(R u68 Z172 68),(R u68 Z172 68)⟩,⟨(R Z1127 u94 94),(R (R (R Z5261 u87 87) u103 103) u112 112),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2191,Z6850,Z2191,Z2191⟩,⟨(R Z3234 u64 64),(R Z7502 u94 94),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4754 u78 78),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1366,(R (R Z5420 u91 91) u103 103),Z1366,Z1366⟩,⟨Z2418,(R Z6992 u94 94),Z2418,Z2418⟩,⟨Z3547,(R (R Z7722 u64 64) u128 128),Z3547,Z3547⟩⟩,⟨⟨Z659,(R (R Z4857 u78 78) u103 103),Z659,Z659⟩,⟨(R (R u96 (R Z1655 u94 94) 96) u128 128),(R (R Z5656 u103 103) u112 112),(R (R u96 (R Z1655 u94 94) 96) u128 128),(R (R u96 (R Z1655 u94 94) 96) u128 128)⟩,⟨Z2710,(R (R Z7144 u64 64) u128 128),Z2710,Z2710⟩,Z3791⟩,⟨⟨Z901,Z5133,Z901,Z901⟩,⟨Z1942,Z6053,Z1942,Z1942⟩,⟨(R Z2911 u128 128),(R (R Z7289 u64 64) u128 128),(R Z2911 u128 128),(R Z2911 u128 128)⟩,(R (R Z4008 u78 78) u103 103)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33570 ok33570)
