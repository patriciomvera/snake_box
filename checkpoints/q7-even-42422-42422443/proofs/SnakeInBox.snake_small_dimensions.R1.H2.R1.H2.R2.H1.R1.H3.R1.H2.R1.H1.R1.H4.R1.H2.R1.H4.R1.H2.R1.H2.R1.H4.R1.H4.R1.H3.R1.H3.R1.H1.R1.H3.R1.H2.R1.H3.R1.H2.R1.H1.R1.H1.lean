import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1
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
private def s34481 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3408215) (lf 90117) (lf 90117)) (node (lf 10846892702916925472774) (lf 981880382318559276) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 14027399365) (lf 8486529214475047567450) (lf 14027399365) (lf 14027399365)) (node (lf 7315497005) (lf 1153025967741452302) (lf 7315497005) (lf 7315497005))) (node (node (lf 1646745) (lf 95666437472284) (lf 1646745) (lf 1646745)) (node (lf 97318524477583) (lf 9297996778346138517550) (lf 97318524477583) (lf 97318524477583)) (node (lf 1712209) (lf 1022435872601735188) (lf 1712209) (lf 1712209)) (node (lf 2007219) (lf 1153018271696814102) (lf 2007219) (lf 2007219))) (node (node (lf 1204243) (lf 1080966174076698682) (lf 1204243) (lf 1204243)) (node (lf 9002857885867424645268) (lf 8043744285419708792884) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 53332287332425) (lf 124809335144496) (lf 53332287332425) (lf 53332287332425)) (node (lf 17249067199) (lf 7674701306558673305632) (lf 17249067199) (lf 17249067199))) (node (node (lf 10404224881745549475850) (lf 360476) (lf 10404224881745549475850) (lf 10404224881745549475850)) (node (lf 4228325425) (lf 9371927886321861476428) (lf 4228325425) (lf 4228325425)) (node (lf 8707908163813707907236) (lf 6493974566855176880140) (lf 8707908163813707907236) (lf 8707908163813707907236)) (node (lf 3227941) (lf 990906279042613296) (lf 3227941) (lf 3227941)))) (node (node (node (lf 1204359) (lf 3375457) (lf 1204359) (lf 1204359)) (node (lf 3288670245) (lf 981886979388424236) (lf 3288670245) (lf 3288670245)) (node (lf 13893198019) (lf 139653278580836) (lf 13893198019) (lf 13893198019)) (node (lf 8523735087) (lf 846764700808249364) (lf 8523735087) (lf 8523735087))) (node (node (lf 13624369291) (lf 229383) (lf 13624369291) (lf 13624369291)) (node (lf 62125695688749) (lf 1135002771931168814) (lf 62125695688749) (lf 62125695688749)) (node (lf 1080978823360118984) (lf 1022407285701640218) (lf 1080978823360118984) (lf 1080978823360118984)) (node (lf 7852433461) (lf 1153009475872096282) (lf 7852433461) (lf 7852433461))) (node (node (lf 46731190542357) (lf 1089620) (lf 46731190542357) (lf 46731190542357)) (node (lf 1107989974287270054) (lf 9372026952319524274228) (lf 1107989974287270054) (lf 1107989974287270054)) (node (lf 14832853195) (lf 108864268427334) (lf 14832853195) (lf 14832853195)) (node (lf 3326211) (lf 140752253616160) (lf 3326211) (lf 3326211))) (node (node (lf 12819112091) (lf 12482723868) (lf 12819112091) (lf 12819112091)) (node (lf 8338874188302428700867) (lf 117661569302606) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 62129454243941) (lf 1153022669072302092) (lf 62129454243941) (lf 62129454243941)) (node (lf 3408175) (lf 990910677626060856) (lf 3408175) (lf 3408175)))) (node (node (node (lf 1613957) (lf 3391851) (lf 1613957) (lf 1613957)) (node (lf 1400875) (lf 139646433132588) (lf 1400875) (lf 1400875)) (node (lf 112713566560397) (lf 1022408384273760268) (lf 112713566560397) (lf 112713566560397)) (node (lf 13577312605488510795824) (lf 7969822183543728963604) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 9961593089371192508422) (lf 837765197128482862) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 3959857203) (lf 126455514972206) (lf 3959857203) (lf 3959857203)) (node (lf 48933972369429) (lf 1022425977802244128) (lf 48933972369429) (lf 48933972369429)) (node (lf 1007675) (lf 1153025968546758682) (lf 1007675) (lf 1007675))) (node (node (lf 10268893331) (lf 1135026961791287386) (lf 10268893331) (lf 10268893331)) (node (lf 11585104749883086422042) (lf 1144016568389894202) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 2089179) (lf 124809335324742) (lf 2089179) (lf 2089179)) (node (lf 3326221) (lf 990910676283883556) (lf 3326221) (lf 3326221))) (node (node (lf 1564815) (lf 117653516222492) (lf 1564815) (lf 1564815)) (node (lf 47834057990211) (lf 1144031961552699476) (lf 47834057990211) (lf 47834057990211)) (node (lf 909421) (lf 1153040261258608652) (lf 909421) (lf 909421)) (node (lf 3375425) (lf 17181671612) (lf 3375425) (lf 3375425)))) (node (node (node (lf 335897) (lf 3219847) (lf 335897) (lf 335897)) (node (lf 11068532857727317475340) (lf 15435874348) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 44535523106831) (lf 1022413881966198798) (lf 44535523106831) (lf 44535523106831)) (node (lf 9445818463007429755056) (lf 1153035863748902932) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 3288473613) (lf 927840488210939956) (lf 3288473613) (lf 3288473613)) (node (lf 103916265447603) (lf 8855355988668131672116) (lf 103916265447603) (lf 103916265447603)) (node (lf 14564384919) (lf 1044959919126413348) (lf 14564384919) (lf 14564384919)) (node (lf 139104664527037) (lf 7674638256163890004000) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 5973155865) (lf 15435874309) (lf 5973155865) (lf 5973155865)) (node (lf 16912982196) (lf 9298239979323086733370) (lf 16912982196) (lf 16912982196)) (node (lf 1876195) (lf 7010402336126691033100) (lf 1876195) (lf 1876195)) (node (lf 3293463) (lf 1153022671488221232) (lf 3293463) (lf 3293463))) (node (node (lf 12013854883) (lf 1144034160575987740) (lf 12013854883) (lf 12013854883)) (node (lf 8486466157489704943750) (lf 119861129461846) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1958091) (lf 1153009475066789902) (lf 1958091) (lf 1958091)) (node (lf 3293511) (lf 990910678565584966) (lf 3293511) (lf 3293511))))) (node (node (node (node (lf 155659) (lf 3211609) (lf 155659) (lf 155659)) (node (lf 10847144907794593103878) (lf 1135002771930857516) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 15638077641) (lf 131956025983066) (lf 15638077641) (lf 15638077641)) (node (lf 16980484325) (lf 140752253468686) (lf 16980484325) (lf 16980484325))) (node (node (lf 1006739467) (lf 112159112134684) (lf 1006739467) (lf 1006739467)) (node (lf 131403519221903) (lf 918829987938271278) (lf 131403519221903) (lf 131403519221903)) (node (lf 62128917192783) (lf 1022401787874983958) (lf 62128917192783) (lf 62128917192783)) (node (lf 2056419) (lf 972880883672088598) (lf 2056419) (lf 2056419))) (node (node (lf 10134659219) (lf 963882479503720524) (lf 10134659219) (lf 10134659219)) (node (lf 12819308711) (lf 9298122882434240004148) (lf 12819308711) (lf 12819308711)) (node (lf 14564376776) (lf 103366441852984) (lf 14564376776) (lf 14564376776)) (node (lf 9445881521099734106302) (lf 990899680899006496) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 12550627467) (lf 11677319196) (lf 12550627467) (lf 12550627467)) (node (lf 175926021652528) (lf 126457528238156) (lf 175926021652528) (lf 175926021652528)) (node (lf 108203214782563847118798918) (lf 1153009474932572172) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3162407) (lf 140752253747248) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1597579) (lf 3490145) (lf 1597579) (lf 1597579)) (node (lf 7046832169) (lf 1135009369000722476) (lf 7046832169) (lf 7046832169)) (node (lf 14698504331) (lf 138553901154406) (lf 14698504331) (lf 14698504331)) (node (lf 16175194319) (lf 846766899831537684) (lf 16175194319) (lf 16175194319))) (node (node (lf 42334217805837) (lf 95666437472300) (lf 42334217805837) (lf 42334217805837)) (node (lf 62125695672337) (lf 117659421818926) (lf 62125695672337) (lf 62125695672337)) (node (lf 1080978823360086160) (lf 1022425977399590938) (lf 1080978823360086160) (lf 1080978823360086160)) (node (lf 2023543) (lf 7010555466210603302938) (lf 2023543) (lf 2023543))) (node (node (lf 83418980840614172431630340) (lf 981902372551442439) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 1107989973884518550) (lf 918836584202731578) (lf 1107989973884518550) (lf 1107989973884518550)) (node (lf 14698504347) (lf 124809066807384) (lf 14698504347) (lf 14698504347)) (node (lf 3547567) (lf 7010555471708161441828) (lf 3547567) (lf 3547567))) (node (node (lf 1319063) (lf 112156629106716) (lf 1319063) (lf 1319063)) (node (lf 97926090784102505085681668) (lf 13825212494) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 13282160193960348811304) (lf 120958896668684) (lf 13282160193960348811304) (lf 13282160193960348811304)) (node (lf 3424565) (lf 972881985733853246) (lf 3424565) (lf 3424565)))) (node (node (node (lf 581639) (lf 3375473) (lf 581639) (lf 581639)) (node (lf 11745452195) (lf 1135024762163740716) (lf 11745452195) (lf 11745452195)) (node (lf 130306960662733) (lf 124807187365900) (lf 130306960662733) (lf 130306960662733)) (node (lf 132507191877809) (lf 936852086518841364) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 13892722831) (lf 927837189810274350) (lf 13892722831) (lf 13892722831)) (node (lf 1482931) (lf 139649654702126) (lf 1482931) (lf 1482931)) (node (lf 12544308436063486623764) (lf 1044959918857977888) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 2056379) (lf 990910675612794906) (lf 2056379) (lf 2056379))) (node (node (lf 14429642899) (lf 1089632) (lf 14429642899) (lf 14429642899)) (node (lf 103916399648923) (lf 117660227125306) (lf 103916399648923) (lf 103916399648923)) (node (lf 139652608213198) (lf 1044959922079203408) (lf 139652608213198) (lf 139652608213198)) (node (lf 3260687) (lf 1153018272770555942) (lf 3260687) (lf 3260687))) (node (node (lf 53328528777233) (lf 688156) (lf 53328528777233) (lf 53328528777233)) (node (lf 98531217821732469624815622) (lf 1144034160575987796) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 909387) (lf 846758103335731214) (lf 909387) (lf 909387)) (node (lf 3522881) (lf 1153030369009254462) (lf 3522881) (lf 3522881)))) (node (node (node (lf 1187975) (lf 3441021) (lf 1187975) (lf 1187975)) (node (lf 34637904994343) (lf 17046683692) (lf 34637904994343) (lf 34637904994343)) (node (lf 12322920481182758551566) (lf 1022431474152505358) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 958515) (lf 1153049057888632852) (lf 958515) (lf 958515))) (node (node (lf 5436219409) (lf 98964972765236) (lf 5436219409) (lf 5436219409)) (node (lf 103916265447573) (lf 7896134304032744914996) (lf 103916265447573) (lf 103916265447573)) (node (lf 14430134471) (lf 1022425978204897318) (lf 14430134471) (lf 14430134471)) (node (lf 9445872513900345131196) (lf 7969822190140798730272) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 14563877015) (lf 16912449541) (lf 14563877015) (lf 14563877015)) (node (lf 8523341871) (lf 113263388508236) (lf 8523341871) (lf 8523341871)) (node (lf 1876069) (lf 6051198665889813790732) (lf 1876069) (lf 1876069)) (node (lf 3244315) (lf 936852088397889584) (lf 3244315) (lf 3244315))) (node (node (lf 55528894341157) (lf 15301640220) (lf 55528894341157) (lf 55528894341157)) (node (lf 5973286983) (lf 125358687682646) (lf 5973286983) (lf 5973286983)) (node (lf 2056363) (lf 846773496498749454) (lf 2056363) (lf 2056363)) (node (lf 3457357) (lf 1153040265822011472) (lf 3457357) (lf 3457357))))) (node (node (node (node (lf 548883) (lf 3342681) (lf 548883) (lf 548883)) (node (lf 15503515811) (lf 981883680853491756) (lf 15503515811) (lf 15503515811)) (node (lf 6107537483) (lf 15301640288) (lf 6107537483) (lf 6107537483)) (node (lf 7584211047) (lf 990874391325884436) (lf 7584211047) (lf 7584211047))) (node (node (lf 9597722763) (lf 5637373959) (lf 9597722763) (lf 9597722763)) (node (lf 7010555477762724118670) (lf 927837187193028654) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 101553310987325458780586000) (lf 1022418280549646358) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 1728691) (lf 1153025968278323222) (lf 1728691) (lf 1728691))) (node (node (lf 10403111059) (lf 113258623926350) (lf 10403111059) (lf 10403111059)) (node (lf 16577405095) (lf 9298140896832749518900) (lf 16577405095) (lf 16577405095)) (node (lf 119311374549144) (lf 124809335210040) (lf 119311374549144) (lf 119311374549144)) (node (lf 17249059068) (lf 990900780410650656) (lf 17249059068) (lf 17249059068))) (node (node (lf 18143888236557) (lf 981883680853491740) (lf 18143888236557) (lf 18143888236557)) (node (lf 175925618933792) (lf 139651667968076) (lf 175925618933792) (lf 175925618933792)) (node (lf 135805324288167) (lf 846767998806310924) (lf 135805324288167) (lf 135805324288167)) (node (lf 3309863) (lf 972880885953790008) (lf 3309863) (lf 3309863)))) (node (node (node (lf 7158066364012550996100) (lf 3457381) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 12416524455) (lf 13690830892) (lf 12416524455) (lf 12416524455)) (node (lf 42336231399437) (lf 139654889193596) (lf 42336231399437) (lf 42336231399437)) (node (lf 16040911023) (lf 7010510426915794632724) (lf 16040911023) (lf 16040911023))) (node (node (lf 81000834017453136398098436) (lf 8926167084) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 132503030849681) (lf 119858445107246) (lf 132503030849681) (lf 132503030849681)) (node (lf 6107603027) (lf 1044959918455324698) (lf 6107603027) (lf 6107603027)) (node (lf 17114783975) (lf 990893083426488346) (lf 17114783975) (lf 17114783975))) (node (node (lf 810731505810817156) (lf 14362001413) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 1405154423310975000) (lf 112162668904506) (lf 1405154423310975000) (lf 1405154423310975000)) (node (lf 16913244378) (lf 127558584074344) (lf 16913244378) (lf 16913244378)) (node (lf 3227913) (lf 855787294299766820) (lf 3227913) (lf 3227913))) (node (node (lf 10403111055) (lf 1144026463994478620) (lf 10403111055) (lf 10403111055)) (node (lf 125907840311491) (lf 126457662455886) (lf 125907840311491) (lf 125907840311491)) (node (lf 132506789388489) (lf 990896381021896716) (lf 132506789388489) (lf 132506789388489)) (node (lf 3326265) (lf 936857586761334854) (lf 3326265) (lf 3326265)))) (node (node (node (lf 1630343) (lf 3506545) (lf 1630343) (lf 1630343)) (node (lf 12550758539) (lf 1080983764853276716) (lf 12550758539) (lf 12550758539)) (node (lf 130305886822541) (lf 124809334849548) (lf 130305886822541) (lf 130305886822541)) (node (lf 141303419314353) (lf 140750106034196) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 13892968591) (lf 95666572099630) (lf 13892968591) (lf 13892968591)) (node (lf 1466531) (lf 8855274923874838855732) (lf 1466531) (lf 1466531)) (node (lf 12618104419557713788998) (lf 103365099675684) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 208915598884980) (lf 846766900636844064) (lf 208915598884980) (lf 208915598884980))) (node (node (lf 2214797335) (lf 1080989263820882020) (lf 2214797335) (lf 2214797335)) (node (lf 9224227824150620029082) (lf 9298140900131284402234) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 193520556769312) (lf 140752723837016) (lf 193520556769312) (lf 193520556769312)) (node (lf 3195157) (lf 120958896881702) (lf 3195157) (lf 3195157))) (node (node (lf 10625756950164750401552) (lf 1026938369496236060) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 118211393151171) (lf 15435874388) (lf 118211393151171) (lf 118211393151171)) (node (lf 614443) (lf 7305586271203111387150) (lf 614443) (lf 614443)) (node (lf 3227973) (lf 1153040264614051902) (lf 3227973) (lf 3227973)))) (node (node (node (lf 1187973) (lf 3359103) (lf 1187973) (lf 1187973)) (node (lf 34637770711055) (lf 8855247898978539700270) (lf 34637770711055) (lf 34637770711055)) (node (lf 16040730831) (lf 140752723230734) (lf 16040730831) (lf 16040730831)) (node (lf 811091) (lf 7010483406417541988374) (lf 811091) (lf 811091))) (node (node (lf 14026940559) (lf 1144013270325116980) (lf 14026940559) (lf 14026940559)) (node (lf 134702591025301) (lf 113261777895476) (lf 134702591025301) (lf 134702591025301)) (node (lf 14430036119) (lf 1044959919260631078) (lf 14430036119) (lf 14430036119)) (node (lf 2089087) (lf 882808891795603488) (lf 2089087) (lf 2089087))) (node (node (lf 12416458905) (lf 17046741118) (lf 12416458905) (lf 12416458905)) (node (lf 17114325179) (lf 1144026463994544204) (lf 17114325179) (lf 17114325179)) (node (lf 107598678076771388835266596) (lf 846759202713157644) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3490077) (lf 140750106263600) (lf 3490077) (lf 3490077))) (node (node (lf 88255274414894044227608580) (lf 1144046255204073500) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 7047028805) (lf 9298194958719975735382) (lf 7047028805) (lf 7047028805)) (node (lf 8389533805) (lf 990893082621181966) (lf 8389533805) (lf 8389533805)) (node (lf 3490127) (lf 140753059414120) (lf 3490127) (lf 3490127))))) (node (node (node (node (lf 1204357) (lf 3473755) (lf 1204357) (lf 1204357)) (node (lf 2751782949) (lf 918836583665713196) (lf 2751782949) (lf 2751782949)) (node (lf 13893214411) (lf 16912449632) (lf 13893214411) (lf 13893214411)) (node (lf 8523735143) (lf 990876590349172756) (lf 8523735143) (lf 8523735143))) (node (node (lf 10403045515) (lf 126450682527751) (lf 10403045515) (lf 10403045515)) (node (lf 8781505959233624260750) (lf 981880382318870574) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 132505178595529) (lf 1022435872735952918) (lf 132505178595529) (lf 132505178595529)) (node (lf 8389566549) (lf 140752253534230) (lf 8389566549) (lf 8389566549))) (node (node (lf 14161240211) (lf 13825531982) (lf 14161240211) (lf 14161240211)) (node (lf 12819161239) (lf 125356405981236) (lf 12819161239) (lf 12819161239)) (node (lf 1558312547387064346) (lf 124807321976894) (lf 1558312547387064346) (lf 1558312547387064346)) (node (lf 3162371) (lf 1153035864554209312) (lf 3162371) (lf 3162371))) (node (node (lf 1279039888305635340) (lf 927843783054671900) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 14161584323) (lf 1144027563506171982) (lf 14161584323) (lf 14161584323)) (node (lf 9076870068535266394278) (lf 990888684440387596) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3457325) (lf 1153025970560024632) (lf 3457325) (lf 3457325)))) (node (node (node (lf 565253) (lf 3228009) (lf 565253) (lf 565253)) (node (lf 15637749925) (lf 13825065004) (lf 15637749925) (lf 15637749925)) (node (lf 12249124496039062568972) (lf 1022399588180606988) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 1974385) (lf 7674638249566820237332) (lf 1974385) (lf 1974385))) (node (node (lf 112159850864772) (lf 1089580) (lf 112159850864772) (lf 112159850864772)) (node (lf 131953275027600) (lf 11677728814) (lf 131953275027600) (lf 131953275027600)) (node (lf 14430134419) (lf 1022413883174158368) (lf 14430134419) (lf 14430134419)) (node (lf 2023639) (lf 972880883940524058) (lf 2023639) (lf 2023639))) (node (node (lf 1252013892092182534) (lf 1026940570734198874) (lf 1252013892092182534) (lf 1252013892092182534)) (node (lf 34638576115755) (lf 8855364999165921312826) (lf 34638576115755) (lf 34638576115755)) (node (lf 14698602703) (lf 124809335308356) (lf 14698602703) (lf 14698602703)) (node (lf 3178765) (lf 7674701308757696561188) (lf 3178765) (lf 3178765))) (node (node (lf 1564827) (lf 113256140750876) (lf 1564827) (lf 1564827)) (node (lf 1026930679425286276) (lf 139651802185806) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 8855486620552901755048) (lf 990900779068473356) (lf 8855486620552901755048) (lf 8855486620552901755048)) (node (lf 3473723) (lf 140751448539216) (lf 3473723) (lf 3473723)))) (node (node (node (lf 204805) (lf 3539315) (lf 204805) (lf 204805)) (node (lf 59926403915789) (lf 786476) (lf 59926403915789) (lf 59926403915789)) (node (lf 8707854109071898132620) (lf 1022399588314824718) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 9445818464107210014896) (lf 1153029266679037972) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 2214731791) (lf 11678031918) (lf 2214731791) (lf 2214731791)) (node (lf 1482805) (lf 918833285667848244) (lf 1482805) (lf 1482805)) (node (lf 14564384979) (lf 1022431475628900388) (lf 14564384979) (lf 14564384979)) (node (lf 141304224719037) (lf 846768000148488224) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 3825410069) (lf 1144039658738401380) (lf 3825410069) (lf 3825410069)) (node (lf 139100906021045) (lf 125356808634426) (lf 139100906021045) (lf 139100906021045)) (node (lf 827491) (lf 5903597691702104670220) (lf 827491) (lf 827491)) (node (lf 3162391) (lf 990910676418101286) (lf 3162391) (lf 3162391))) (node (node (lf 11208532131) (lf 1135024762163740700) (lf 11208532131) (lf 11208532131)) (node (lf 7896134315035445444742) (lf 17046683732) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1941707) (lf 6493974567954688507918) (lf 1941707) (lf 1941707)) (node (lf 3162439) (lf 7969930296323065118788) (lf 3162439) (lf 3162439)))) (node (node (node (lf 1253521) (lf 3473791) (lf 1253521) (lf 1253521)) (node (lf 97318524510375) (lf 7896044228741662457902) (lf 97318524510375) (lf 97318524510375)) (node (lf 16040714439) (lf 103364025933844) (lf 16040714439) (lf 16040714439)) (node (lf 2023669) (lf 990882088041611286) (lf 2023669) (lf 2023669))) (node (node (lf 11879587985) (lf 102263507550266) (lf 11879587985) (lf 11879587985)) (node (lf 9002857885867424759972) (lf 1080962874132299828) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1777753) (lf 138001327194160) (lf 1777753) (lf 1777753)) (node (lf 1720444884832075838) (lf 120958896832544) (lf 1720444884832075838) (lf 1720444884832075838))) (node (node (lf 1269787) (lf 5637505052) (lf 1269787) (lf 1269787)) (node (lf 1564847) (lf 117661435084876) (lf 1564847) (lf 1564847)) (node (lf 128108474179749) (lf 846761401736445964) (lf 128108474179749) (lf 128108474179749)) (node (lf 3244321) (lf 990899681972748336) (lf 3244321) (lf 3244321))) (node (node (lf 8412526037914533249156) (lf 810743593928343596) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 13490512069) (lf 139652339056726) (lf 13490512069) (lf 13490512069)) (node (lf 7315693645) (lf 120958896685070) (lf 7315693645) (lf 7315693645)) (lf 3342673))))) (node (node (node (node (node (lf 155653) (lf 3424599) (lf 155653) (lf 155653)) (node (lf 88859811084653856798556166) (lf 95663954444332) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 14564270277) (lf 125358956118106) (lf 14564270277) (lf 14564270277)) (node (lf 16175177957) (lf 1153029266276384782) (lf 16175177957) (lf 16175177957))) (node (node (lf 1646761) (lf 95666571690012) (lf 1646761) (lf 1646761)) (node (lf 131403519221927) (lf 7600977388355065577518) (lf 131403519221927) (lf 131403519221927)) (node (lf 53331750412365) (lf 124809334915092) (lf 53331750412365) (lf 53331750412365)) (node (lf 2023651) (lf 990893083158052886) (lf 2023651) (lf 2023651))) (node (node (lf 1543675923) (lf 12483338298) (lf 1543675923) (lf 1543675923)) (node (lf 12819308723) (lf 8486466143189543338036) (lf 12819308723) (lf 12819308723)) (node (lf 103971162662587912732344344) (lf 1044959919931719728) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 17114783983) (lf 990896382364074016) (lf 17114783983) (lf 17114783983))) (node (node (lf 10404368996933625331722) (lf 138546786959388) (lf 10404368996933625331722) (lf 10404368996933625331722)) (node (lf 4228325409) (lf 13690994764) (lf 4228325409) (lf 4228325409)) (node (lf 9003074083391570215076) (lf 846764700271378444) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3260709) (lf 1153035865627951152) (lf 3260709) (lf 3260709)))) (node (node (node (lf 1335431) (lf 3408225) (lf 1335431) (lf 1335431)) (node (lf 3825541157) (lf 102261024309292) (lf 3825541157) (lf 3825541157)) (node (lf 14698537163) (lf 131956831289446) (lf 14698537163) (lf 14698537163)) (node (lf 7449731119) (lf 7969714097152671875092) (lf 7449731119) (lf 7449731119))) (node (node (lf 7453250302387237781643) (lf 1105948) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 7583703087) (lf 1144009971320127534) (lf 7583703087) (lf 7583703087)) (node (lf 941365585509941392) (lf 1022413882771505178) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 16980549861) (lf 846766900234190874) (lf 16980549861) (lf 16980549861))) (node (node (lf 46732801187861) (lf 139646903238740) (lf 46732801187861) (lf 46732801187861)) (node (lf 1107989974287270038) (lf 139650057355316) (lf 1107989974287270038) (lf 1107989974287270038)) (node (lf 14832853147) (lf 114361826566224) (lf 14832853147) (lf 14832853147)) (node (lf 3416479) (lf 1153049058693939232) (lf 3416479) (lf 3416479))) (node (node (lf 1319067) (lf 927853678659469340) (lf 1319067) (lf 1319067)) (node (lf 1613893) (lf 9298122896727891165262) (lf 1613893) (lf 1613893)) (node (lf 57731273498665) (lf 855787292689154060) (lf 57731273498665) (lf 57731273498665)) (node (lf 3457327) (lf 1153040264211398712) (lf 3457327) (lf 3457327)))) (node (node (node (lf 122887) (lf 3457387) (lf 122887) (lf 122887)) (node (lf 3154485291) (lf 981902372551442476) (lf 3154485291) (lf 3154485291)) (node (lf 121509793849485) (lf 1022413881831981068) (lf 121509793849485) (lf 121509793849485)) (node (lf 141303419363561) (lf 990893083023835156) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 81605370723237347941498886) (lf 918829990421299246) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 3557187619) (lf 131953073193006) (lf 3557187619) (lf 3557187619)) (node (lf 48933972254741) (lf 1022431475360464928) (lf 48933972254741) (lf 48933972254741)) (node (lf 2072827) (lf 990900780007997466) (lf 2072827) (lf 2072827))) (node (node (lf 118207768879251) (lf 1144034161046044762) (lf 118207768879251) (lf 118207768879251)) (node (lf 105016045559979) (lf 8043744288718243676218) (lf 105016045559979) (lf 105016045559979)) (node (lf 1761487) (lf 1044959921408114758) (lf 1761487) (lf 1761487)) (node (lf 3162383) (lf 140752253648932) (lf 3162383) (lf 3162383))) (node (node (lf 855771900466610318) (lf 125351037141020) (lf 855771900466610318) (lf 855771900466610318)) (node (lf 56630687948871) (lf 1080983764853276756) (lf 56630687948871) (lf 56630687948871)) (node (lf 893003) (lf 140752253452300) (lf 893003) (lf 893003)) (node (lf 3408193) (lf 140753059151976) (lf 3408193) (lf 3408193)))) (node (node (node (lf 598041) (lf 3375485) (lf 598041) (lf 598041)) (node (lf 1433647) (lf 16107044908) (lf 1433647) (lf 1433647)) (node (lf 43435743043599) (lf 103363623280654) (lf 43435743043599) (lf 43435743043599)) (node (lf 974965) (lf 990910675210141716) (lf 974965) (lf 974965))) (node (node (lf 5435957261) (lf 98964972666932) (lf 5435957261) (lf 5435957261)) (node (lf 101716973740197) (lf 112162266251316) (lf 101716973740197) (lf 101716973740197)) (node (lf 135804250415303) (lf 140752723410980) (lf 135804250415303) (lf 135804250415303)) (node (lf 139104664395965) (lf 990888685782564896) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 10268893333) (lf 15436128358) (lf 10268893333) (lf 10268893333)) (node (lf 1564735) (lf 138550948364346) (lf 1564735) (lf 1564735)) (node (lf 1892579) (lf 7674485122781442850828) (lf 1892579) (lf 1892579)) (node (lf 3326231) (lf 855787295105073200) (lf 3326231) (lf 3326231))) (node (node (lf 8338730055520019054755) (lf 131948912312348) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1646665) (lf 9298140915524447191126) (lf 1646665) (lf 1646665)) (node (lf 1958059) (lf 7674584203072756809742) (lf 1958059) (lf 1958059)) (node (lf 3342663) (lf 140752253927494) (lf 3342663) (lf 3342663))))) (node (node (node (node (lf 286731) (lf 3227993) (lf 286731) (lf 286731)) (node (lf 11745435815) (lf 1144009971319816236) (lf 11745435815) (lf 11745435815)) (node (lf 15638143177) (lf 9372026973210245202010) (lf 15638143177) (lf 15638143177)) (node (lf 15906676941) (lf 5903633724897170210836) (lf 15906676941) (lf 15906676941))) (node (node (lf 1812045835) (lf 112155286536199) (lf 1812045835) (lf 1812045835)) (node (lf 96218744414351) (lf 8855355985369596788782) (lf 96218744414351) (lf 96218744414351)) (node (lf 62128917192781) (lf 1022405086409916438) (lf 62128917192781) (lf 62128917192781)) (node (lf 2056371) (lf 120958896750614) (lf 2056371) (lf 2056371))) (node (node (lf 10403094675) (lf 1026932871938015239) (lf 10403094675) (lf 10403094675)) (node (lf 12819308695) (lf 9371909858729212428340) (lf 12819308695) (lf 12819308695)) (node (lf 119311374549144) (lf 124807187726392) (lf 119311374549144) (lf 119311374549144)) (node (lf 141304359002353) (lf 1153029267484344352) (lf 141304359002353) (lf 141304359002353))) (node (node (lf 14698373275) (lf 918833285130780700) (lf 14698373275) (lf 14698373275)) (node (lf 175926021652512) (lf 131955086458956) (lf 175926021652512) (lf 175926021652512)) (node (lf 108203214782563297027211302) (lf 846766899294666764) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3211559) (lf 1153049059767681072) (lf 3211559) (lf 3211559)))) (node (node (node (lf 1335443) (lf 3514795) (lf 1335443) (lf 1335443)) (node (lf 7046897705) (lf 1144016568389681196) (lf 7046897705) (lf 7046897705)) (node (lf 8043708269824413548682) (lf 139653412798566) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 16175194287) (lf 990882087907393556) (lf 16175194287) (lf 16175194287))) (node (node (lf 80999653353768227677749252) (lf 95666571690028) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 7583703081) (lf 9298122879135705120814) (lf 7583703081) (lf 7583703081)) (node (lf 1080978823225868432) (lf 1022431474957811738) (lf 1080978823225868432) (lf 1080978823225868432)) (node (lf 8523800679) (lf 990888685379911706) (lf 8523800679) (lf 8523800679))) (node (node (lf 99516071190675) (lf 981902375571374166) (lf 99516071190675) (lf 99516071190675)) (node (lf 1515577) (lf 7896125300132025040954) (lf 1515577) (lf 1515577)) (node (lf 9224362949183415074970) (lf 14765490275) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3383707) (lf 990888686051000356) (lf 3383707) (lf 3383707))) (node (node (lf 12819112079) (lf 1026932871938015260) (lf 12819112079) (lf 12819112079)) (node (lf 97926681079912863791333380) (lf 1144027563506270286) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 13282160193960214593576) (lf 1044938477039058956) (lf 13282160193960214593576) (lf 13282160193960214593576)) (node (lf 3178809) (lf 120959031279678) (lf 3178809) (lf 3178809)))) (node (node (node (lf 1171591) (lf 3408241) (lf 1171591) (lf 1171591)) (node (lf 12550791339) (lf 1144031961552699436) (lf 12550791339) (lf 12550791339)) (node (lf 121510062301325) (lf 1022425976460066828) (lf 121510062301325) (lf 121510062301325)) (node (lf 141303419347153) (lf 972880883537870868) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 11745222795) (lf 95666437783598) (lf 11745222795) (lf 11745222795)) (node (lf 12550840499) (lf 837768492375031860) (lf 12550840499) (lf 12550840499)) (node (lf 12544308434414017740820) (lf 140752723378208) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 2072701) (lf 1153040262198132762) (lf 2072701) (lf 2072701))) (node (node (lf 1761431) (lf 1106016) (lf 1761431) (lf 1761431)) (node (lf 103916399583387) (lf 9298122885732774887482) (lf 103916399583387) (lf 103916399583387)) (node (lf 53332287299617) (lf 140752723771472) (lf 53332287299617) (lf 53332287299617)) (node (lf 3293455) (lf 855787294433984550) (lf 3293455) (lf 3293455))) (node (node (lf 6509830173) (lf 139646433132572) (lf 6509830173) (lf 6509830173)) (node (lf 98531217821735768226848774) (lf 786516) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 909355) (lf 7010429358823966933006) (lf 909355) (lf 909355)) (node (lf 3547567) (lf 990906279982137406) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1253511) (lf 3473789) (lf 1253511) (lf 1253511)) (node (lf 26941189316623) (lf 7600869301964008489006) (lf 26941189316623) (lf 26941189316623)) (node (lf 14027448523) (lf 1022435872199081998) (lf 14027448523) (lf 14027448523)) (node (lf 974947) (lf 7010456384819777716246) (lf 974947) (lf 974947))) (node (node (lf 9731956877) (lf 1080962875541815348) (lf 9731956877) (lf 9731956877)) (node (lf 134702859493557) (lf 8043708256622689763380) (lf 134702859493557) (lf 134702859493557)) (node (lf 14430134423) (lf 1022431475763118118) (lf 14430134423) (lf 14430134423)) (node (lf 9445872513900345000124) (lf 990893083829141536) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 10805780629) (lf 16912523388) (lf 10805780629) (lf 10805780629)) (node (lf 69823216705583) (lf 9371873843126332932172) (lf 69823216705583) (lf 69823216705583)) (node (lf 57731139018789) (lf 846758103201513484) (lf 57731139018789) (lf 57731139018789)) (node (lf 3277083) (lf 972880885416919088) (lf 3277083) (lf 3277083))) (node (node (lf 88253503491431971867082756) (lf 1080990361923141660) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 7047028807) (lf 9371972927815693402198) (lf 7047028807) (lf 7047028807)) (node (lf 1663147) (lf 7674638246268285353998) (lf 1663147) (lf 1663147)) (node (lf 3490125) (lf 140752254009424) (lf 3490125) (lf 3490125))))) (node (node (node (node (lf 548899) (lf 3359067) (lf 548899) (lf 548899)) (node (lf 15503581351) (lf 1080962874132037676) (lf 15503581351) (lf 15503581351)) (node (lf 6107553867) (lf 15435874400) (lf 6107553867) (lf 6107553867)) (node (lf 8523751535) (lf 1153003977911222292) (lf 8523751535) (lf 8523751535))) (node (node (lf 10403029131) (lf 119855693643804) (lf 10403029131) (lf 10403029131)) (node (lf 8781505959783715651750) (lf 8855364992568851546158) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 101553901283135817486237712) (lf 103364160151574) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 9224480056518695862450) (lf 1153029266813255702) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 12013723795) (lf 1026933973664432206) (lf 12013723795) (lf 12013723795)) (node (lf 16577405079) (lf 9371927873127721943092) (lf 16577405079) (lf 16577405079)) (node (lf 14564262040) (lf 1044959920468590648) (lf 14564262040) (lf 14564262040)) (node (lf 141304291885296) (lf 1153030366995988512) (lf 141304291885296) (lf 141304291885296))) (node (node (lf 15944730714125) (lf 12080021532) (lf 15944730714125) (lf 15944730714125)) (node (lf 1597507) (lf 981897974504915022) (lf 1597507) (lf 1597507)) (node (lf 128108608413863) (lf 7010510422517748121612) (lf 128108608413863) (lf 128108608413863)) (node (lf 3326247) (lf 120958897029176) (lf 3326247) (lf 3326247)))) (node (node (node (lf 106501) (lf 3506533) (lf 106501) (lf 106501)) (node (lf 15637749927) (lf 1144026463994478636) (lf 15637749927) (lf 15637749927)) (node (lf 44535388872717) (lf 16845865059) (lf 44535388872717) (lf 44535388872717)) (node (lf 17114718415) (lf 846773496901402644) (lf 17114718415) (lf 17114718415))) (node (node (lf 79174300680324) (lf 117656670355500) (lf 79174300680324) (lf 79174300680324)) (node (lf 97318457376912) (lf 9298140893534214635566) (lf 97318457376912) (lf 97318457376912)) (node (lf 6107619411) (lf 140752723329050) (lf 6107619411) (lf 6107619411)) (node (lf 2089207) (lf 1153022670011826202) (lf 2089207) (lf 2089207))) (node (node (lf 98966046916740) (lf 14362386518) (lf 98966046916740) (lf 98966046916740)) (node (lf 12416622761) (lf 927843783457488954) (lf 12416622761) (lf 12416622761)) (node (lf 138553297944780) (lf 17181409379) (lf 138553297944780) (lf 138553297944780)) (node (lf 3260681) (lf 972880884611612708) (lf 3260681) (lf 3260681))) (node (node (lf 1269911) (lf 113255335444508) (lf 1269911) (lf 1269911)) (node (lf 125907840344261) (lf 131955220676686) (lf 125907840344261) (lf 125907840344261)) (node (lf 132506789388457) (lf 1153025967607234572) (lf 132506789388457) (lf 132506789388457)) (node (lf 3359035) (lf 140750777450566) (lf 3359035) (lf 3359035)))) (node (node (node (lf 139271) (lf 3539313) (lf 139271) (lf 139271)) (node (lf 837765199679471754) (lf 14630469676) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 130306960629901) (lf 1044959917515800588) (lf 130306960629901) (lf 130306960629901)) (node (lf 132506789224625) (lf 7674701299961603538964) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 7600842263877932630150) (lf 1080959577006932014) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 1466515) (lf 9297996781644673400884) (lf 1466515) (lf 1466515)) (node (lf 12618104419557713788950) (lf 124807187562532) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 208915598884972) (lf 7231862355198526914592) (lf 208915598884972) (lf 208915598884972))) (node (node (lf 3825410071) (lf 15301910628) (lf 3825410071) (lf 3825410071)) (node (lf 9224227824150619963546) (lf 1080966172667281466) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 193520556703776) (lf 127558584336488) (lf 193520556703776) (lf 193520556703776)) (node (lf 3227925) (lf 140750106181670) (lf 3227925) (lf 3227925))) (node (node (lf 10805772432) (lf 1035945568885194780) (lf 10805772432) (lf 10805772432)) (node (lf 127007486173379) (lf 16107044948) (lf 127007486173379) (lf 127007486173379)) (node (lf 109412288176133264657432618) (lf 1153003977508569102) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (node (lf 3260741) (lf 140752253861950) (lf 3260741) (lf 3260741)))) (node (node (node (lf 1253509) (lf 3383707) (lf 1253509) (lf 1253509)) (node (lf 91277957943850287122169894) (lf 98967723868206) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 14027448463) (lf 1022401787740766228) (lf 14027448463) (lf 14027448463)) (node (lf 811059) (lf 7969714098252183502870) (lf 811059) (lf 811059))) (node (node (lf 10805715085) (lf 1144013270459334708) (lf 10805715085) (lf 10805715085)) (node (lf 103915996881045) (lf 9371873829932193398836) (lf 103915996881045) (lf 103915996881045)) (node (lf 16577650839) (lf 103365904982064) (lf 16577650839) (lf 16577650839)) (node (lf 1720444884832141422) (lf 891816091050360864) (lf 1720444884832141422) (lf 1720444884832141422))) (node (node (lf 14563942553) (lf 98959536521244) (lf 14563942553) (lf 14563942553)) (node (lf 12819325103) (lf 8043744298613848326220) (lf 12819325103) (lf 12819325103)) (node (lf 130307766132901) (lf 7010438364923710062604) (lf 130307766132901) (lf 130307766132901)) (node (lf 3522845) (lf 7969849220534656024624) (lf 3522845) (lf 3522845))) (node (node (lf 125906229436579) (lf 16912449564) (lf 125906229436579) (lf 125906229436579)) (node (lf 5973352521) (lf 131955757547606) (lf 5973352521) (lf 5973352521)) (node (lf 7584194637) (lf 1153022669206519822) (lf 7584194637) (lf 7584194637)) (lf 3178833)))) (node (node (node (node (lf 1335429) (lf 3490139) (lf 1335429) (lf 1335429)) (node (lf 3288670247) (lf 927843783054671916) (lf 3288670247) (lf 3288670247)) (node (lf 13758980291) (lf 17046683744) (lf 13758980291) (lf 13758980291)) (node (lf 7449927759) (lf 1153006176934510612) (lf 7449927759) (lf 7449927759))) (node (node (lf 11476787339) (lf 131950321729564) (lf 11476787339) (lf 11476787339)) (node (lf 1450033) (lf 1035923578652622894) (lf 1450033) (lf 1450033)) (node (lf 132505178595473) (lf 124809334931478) (lf 132505178595473) (lf 132505178595473)) (node (lf 8389566517) (lf 6493974574551758274586) (lf 8389566517) (lf 8389566517))) (node (node (lf 7748434236364146507923) (lf 1135020364721520718) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 16577454247) (lf 8855473082258443518004) (lf 16577454247) (lf 16577454247)) (node (lf 1558312547386998810) (lf 138001461510206) (lf 1558312547386998810) (lf 1558312547386998810)) (node (lf 3195139) (lf 990910676015448096) (lf 3195139) (lf 3195139))) (node (node (lf 1279039888305586188) (lf 102260219002908) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 13624729795) (lf 8043744299713359953998) (lf 13624729795) (lf 13624729795)) (node (lf 8781695141208057757862) (lf 1153018271025725452) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3506477) (lf 1153030368606601272) (lf 3506477) (lf 3506477)))) (node (node (node (lf 1155205) (lf 3309929) (lf 1155205) (lf 1155205)) (node (lf 12416589993) (lf 119852807913516) (lf 12416589993) (lf 12416589993)) (node (lf 12249124497688531337228) (lf 1022401787203895308) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 62129454063665) (lf 990888684977258516) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 1171471) (lf 139646903238700) (lf 1171471) (lf 1171471)) (node (lf 1080961229026295952) (lf 1144009971320225838) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 14698569923) (lf 1022418281220735008) (lf 14698569923) (lf 14698569923)) (node (lf 1024123) (lf 120958896783386) (lf 1024123) (lf 1024123))) (node (node (lf 10256777027746147745798) (lf 1035947769988956250) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 11585104751532957909034) (lf 113262180548666) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 17114554583) (lf 140752723673156) (lf 17114554583) (lf 17114554583)) (node (lf 3195149) (lf 1153025969217847332) (lf 3195149) (lf 3195149))) (node (node (lf 12819030159) (lf 1080977167783411740) (lf 12819030159) (lf 12819030159)) (node (lf 1026932878448541828) (lf 1035945568885194836) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 1049465172316979368) (lf 990906276626694156) (lf 1049465172316979368) (lf 1049465172316979368)) (node (lf 3506491) (lf 120960776110168) (lf 3506491) (lf 3506491)))) (node (node (node (lf 204817) (lf 3252619) (lf 204817) (lf 204817)) (node (lf 11068532859376786292772) (lf 1080989262411497516) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 8707854107422429315212) (lf 1022405085873045518) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 8892402629997261095088) (lf 990900779605344276) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 3288473615) (lf 11677319175) (lf 3288473615) (lf 3288473615)) (node (lf 29140480991253) (lf 7896125296833490157620) (lf 29140480991253) (lf 29140480991253)) (node (lf 119311441748119) (lf 936838890701586468) (lf 119311441748119) (lf 119311441748119)) (node (lf 141304224653533) (lf 7010510433512864399392) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 5972893717) (lf 1080990361923141637) (lf 5972893717) (lf 5972893717)) (node (lf 12685099188) (lf 8855473085556978401338) (lf 12685099188) (lf 12685099188)) (node (lf 843875) (lf 6124958620587021942796) (lf 843875) (lf 843875)) (node (lf 3211543) (lf 846777896827027504) (lf 3211543) (lf 3211543))) (node (node (lf 11476967587) (lf 1144031961552699420) (lf 11476967587) (lf 11476967587)) (node (lf 8486430125394151096454) (lf 1144052852273938516) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1941675) (lf 846764700405596174) (lf 1941675) (lf 1941675)) (node (lf 3211591) (lf 8560226106682844512324) (lf 3211591) (lf 3211591)))) (node (node (node (lf 1384593) (lf 3506559) (lf 1384593) (lf 1384593)) (node (lf 105015240155307) (lf 837765194645454894) (lf 105015240155307) (lf 105015240155307)) (node (lf 13893165199) (lf 124807187431444) (lf 13893165199) (lf 13893165199)) (node (lf 2056437) (lf 1153011674626949142) (lf 2056437) (lf 2056437))) (node (node (lf 14027071633) (lf 963872583764852794) (lf 14027071633) (lf 14027071633)) (node (lf 9002857885867424759956) (lf 12080283700) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 53332287348821) (lf 855780692867924016) (lf 53332287348821) (lf 53332287348821)) (node (lf 14093884496544902529086) (lf 1044938478381236256) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 50031738724379) (lf 117653515894812) (lf 50031738724379) (lf 50031738724379)) (node (lf 17114325167) (lf 9371909871923351961676) (lf 17114325167) (lf 17114325167)) (node (lf 134705543946405) (lf 7969687071156861091852) (lf 134705543946405) (lf 134705543946405)) (node (lf 3277089) (lf 1153029268558086192) (lf 3277089) (lf 3277089))) (node (node (lf 1026919682161262724) (lf 927837185984806956) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 14027399367) (lf 9372081014206750490710) (lf 14027399367) (lf 14027399367)) (node (lf 7315693613) (lf 140750105985038) (lf 7315693613) (lf 7315693613)) (lf 3424597))))) (node (node (node (node (node (lf 548869) (lf 3490135) (lf 548869) (lf 548869)) (node (lf 10847144904496058220550) (lf 1080959575597105196) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 15638012101) (lf 8855473103149164445786) (lf 15638012101) (lf 15638012101)) (node (lf 16980517101) (lf 990906276760911886) (lf 16980517101) (lf 16980517101))) (node (node (lf 7379454317793767374980) (lf 102258473926661) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 105015240155279) (lf 918829987132964910) (lf 105015240155279) (lf 105015240155279)) (node (lf 62127843434573) (lf 1044959918052671508) (lf 62127843434573) (lf 62127843434573)) (node (lf 2023635) (lf 1153022669743390742) (lf 2023635) (lf 2023635))) (node (node (lf 1812111379) (lf 1135009369000722437) (lf 1812111379) (lf 1812111379)) (node (lf 12416606375) (lf 8855401024664405458996) (lf 12416606375) (lf 12416606375)) (node (lf 12691760790363645214744) (lf 140752723509296) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 17114783935) (lf 8560145022098342395936) (lf 17114783935) (lf 17114783935))) (node (node (lf 10404369013426299748362) (lf 139646432804892) (lf 10404369013426299748362) (lf 10404369013426299748362)) (node (lf 4228259873) (lf 1144026463994642508) (lf 4228259873) (lf 4228259873)) (node (lf 1892455) (lf 7674566187574735667212) (lf 1892455) (lf 1892455)) (node (lf 3309861) (lf 990910677089189936) (lf 3309861) (lf 3309861)))) (node (node (node (lf 1204363) (lf 3440993) (lf 1204363) (lf 1204363)) (node (lf 7046766629) (lf 1080966172666970156) (lf 7046766629) (lf 7046766629)) (node (lf 13893197963) (lf 9298240003512342544486) (lf 13893197963) (lf 13893197963)) (node (lf 16175194343) (lf 990879888884105236) (lf 16175194343) (lf 16175194343))) (node (node (lf 1155085) (lf 138547391594524) (lf 1155085) (lf 1155085)) (node (lf 3288703017) (lf 8043744282121173909550) (lf 3288703017) (lf 3288703017)) (node (lf 8855378520966094717072) (lf 103364428587034) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 16980549813) (lf 990882088310046746) (lf 16980549813) (lf 16980549813))) (node (node (lf 83417800140907063963435012) (lf 139647037456468) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 1107986675349635222) (lf 9372080995515052818484) (lf 1107986675349635222) (lf 1107986675349635222)) (node (lf 14698569931) (lf 124808529936464) (lf 14698569931) (lf 14698569931)) (node (lf 3449251) (lf 8560036937906308562980) (lf 3449251) (lf 3449251))) (node (node (lf 10805764239) (lf 112155823800348) (lf 10805764239) (lf 10805764239)) (node (lf 55530505183301) (lf 9371909873022863589454) (lf 55530505183301) (lf 55530505183301)) (node (lf 108807456308923179341512744) (lf 936852085981970444) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3244337) (lf 140752253812792) (lf 3244337) (lf 3244337)))) (node (node (node (lf 188423) (lf 3506539) (lf 188423) (lf 188423)) (node (lf 3959791659) (lf 1080981565829988396) (lf 3959791659) (lf 3959791659)) (node (lf 121510062301381) (lf 1022418279878557708) (lf 121510062301381) (lf 121510062301381)) (node (lf 141303419363537) (lf 1153022669609173012) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 9961593105863934074886) (lf 918829990555516974) (lf 9961593105863934074886) (lf 9961593105863934074886)) (node (lf 3959840803) (lf 9372026949020989390894) (lf 3959840803) (lf 3959840803)) (node (lf 64327403610133) (lf 1022435873407041568) (lf 64327403610133) (lf 64327403610133)) (node (lf 2089211) (lf 990906277566218266) (lf 2089211) (lf 2089211))) (node (node (lf 1253527) (lf 125353251864672) (lf 1253527) (lf 1253527)) (node (lf 105016045559963) (lf 8412679170193105797178) (lf 105016045559963) (lf 105016045559963)) (node (lf 2089175) (lf 1022435876628267088) (lf 2089175) (lf 2089175)) (node (lf 3211535) (lf 846773498109362214) (lf 3211535) (lf 3211535))) (node (node (lf 1318945) (lf 126450682986524) (lf 1318945) (lf 1318945)) (node (lf 98530627489893313900199942) (lf 14630469716) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 892971) (lf 1153049057351761932) (lf 892971) (lf 892971)) (node (lf 3473729) (lf 1153029269497610302) (lf 3473729) (lf 3473729)))) (node (node (node (lf 598057) (lf 3391869) (lf 598057) (lf 598057)) (node (lf 34637904994347) (lf 1144046255204073516) (lf 34637904994347) (lf 34637904994347)) (node (lf 61028197523471) (lf 1022424877082640398) (lf 61028197523471) (lf 61028197523471)) (node (lf 958563) (lf 1153040261795479572) (lf 958563) (lf 958563))) (node (node (lf 3288604689) (lf 963869285229969460) (lf 3288604689) (lf 3288604689)) (node (lf 103915996995733) (lf 9371864822732938641460) (lf 103915996995733) (lf 103915996995733)) (node (lf 119311441649815) (lf 1022413883576811558) (lf 119311441649815) (lf 119311441649815)) (node (lf 139104127525053) (lf 1153018272367902752) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 10805780631) (lf 1135039056419192944) (lf 10805780631) (lf 10805780631)) (node (lf 4228341807) (lf 139650460008506) (lf 4228341807) (lf 4228341807)) (node (lf 1859779) (lf 990869992742436876) (lf 1859779) (lf 1859779)) (node (lf 3162395) (lf 882808892869345328) (lf 3162395) (lf 3162395))) (node (node (lf 1351717) (lf 786460) (lf 1351717) (lf 1351717)) (node (lf 4899528773) (lf 9371927891819419615318) (lf 4899528773) (lf 4899528773)) (node (lf 1859787) (lf 990883187016384526) (lf 1859787) (lf 1859787)) (node (lf 3375437) (lf 990910679236673616) (lf 3375437) (lf 3375437))))) (node (node (node (node (lf 548875) (lf 3277145) (lf 548875) (lf 548875)) (node (lf 15503532199) (lf 927840484519739436) (lf 15503532199) (lf 15503532199)) (node (lf 1663051) (lf 138553095848026) (lf 1663051) (lf 1663051)) (node (lf 16980484301) (lf 846759203250028564) (lf 16980484301) (lf 16980484301))) (node (node (lf 5033271307) (lf 113258623778844) (lf 5033271307) (lf 5033271307)) (node (lf 105015105872015) (lf 112161863598126) (lf 105015105872015) (lf 105015105872015)) (node (lf 62128917192777) (lf 1022407285433204758) (lf 62128917192777) (lf 62128917192777)) (node (lf 1859795) (lf 140750106050582) (lf 1859795) (lf 1859795))) (node (node (lf 12013707411) (lf 13691297868) (lf 12013707411) (lf 12013707411)) (node (lf 16577454265) (lf 8855419039062914973748) (lf 16577454265) (lf 16577454265)) (node (lf 14564376728) (lf 1022431476971077688) (lf 14564376728) (lf 14564376728)) (node (lf 141304291885296) (lf 7674737335355692335136) (lf 141304291885296) (lf 141304291885296))) (node (node (lf 981886983751221386) (lf 927840484519739420) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 175926021586976) (lf 9372026965513663807564) (lf 175926021586976) (lf 175926021586976)) (node (lf 131407277777063) (lf 7231862344203410636812) (lf 131407277777063) (lf 131407277777063)) (node (lf 3227943) (lf 855787295641944120) (lf 3227943) (lf 3227943)))) (node (node (node (lf 1597587) (lf 3391845) (lf 1597587) (lf 1597587)) (node (lf 11342766245) (lf 112155823800364) (lf 11342766245) (lf 11342766245)) (node (lf 1679437) (lf 138554572243056) (lf 1679437) (lf 1679437)) (node (lf 17114718439) (lf 1153011674492731412) (lf 17114718439) (lf 17114718439))) (node (node (lf 81000833945388945089052676) (lf 98964972404780) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 7583703057) (lf 9371909855430677545006) (lf 7583703057) (lf 7583703057)) (node (lf 1728595) (lf 1022435873004388378) (lf 1728595) (lf 1728595)) (node (lf 8523800663) (lf 1153018271965249562) (lf 8523800663) (lf 8523800663))) (node (node (lf 810731505810817156) (lf 1026938371710943318) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 3825639465) (lf 918836585008037946) (lf 3825639465) (lf 3825639465)) (node (lf 139103053766861) (lf 15235514556) (lf 139103053766861) (lf 139103053766861)) (node (lf 3178761) (lf 1153018272636338212) (lf 3178761) (lf 3178761))) (node (node (lf 1319055) (lf 1080976068271767580) (lf 1319055) (lf 1319055)) (node (lf 97926681115941660810297348) (lf 125358150811726) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 132506789404901) (lf 140750105968652) (lf 132506789404901) (lf 132506789404901)) (node (lf 3277113) (lf 140750240579646) (lf 3277113) (lf 3277113)))) (node (node (node (lf 1237127) (lf 3457393) (lf 1237127) (lf 1237127)) (node (lf 11745452171) (lf 119853210615852) (lf 11745452171) (lf 11745452171)) (node (lf 130306155323533) (lf 1022431474018287628) (lf 130306155323533) (lf 130306155323533)) (node (lf 141303419347121) (lf 120958896734228) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 13892706443) (lf 963865986829303854) (lf 13892706443) (lf 13892706443)) (node (lf 12148170899) (lf 7896044232040197341236) (lf 12148170899) (lf 12148170899)) (node (lf 1761367) (lf 1022408385884373028) (lf 1761367) (lf 1761367)) (node (lf 1711436586065756268) (lf 140752253567002) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 1253401) (lf 139646903238752) (lf 1253401) (lf 1253401)) (node (lf 102816351084699) (lf 8855419042361449857082) (lf 102816351084699) (lf 102816351084699)) (node (lf 193520556769360) (lf 124809335472216) (lf 193520556769360) (lf 193520556769360)) (node (lf 3326223) (lf 936852087726800934) (lf 3326223) (lf 3326223))) (node (node (lf 6509830169) (lf 981902372551442460) (lf 6509830169) (lf 6509830169)) (node (lf 113812943986883) (lf 15301640276) (lf 113812943986883) (lf 113812943986883)) (node (lf 811083) (lf 990873291411587086) (lf 811083) (lf 811083)) (node (lf 3178821) (lf 1153035866567475262) (lf 3178821) (lf 3178821)))) (node (node (node (lf 1384583) (lf 3506557) (lf 1384583) (lf 1384583)) (node (lf 34637904994319) (lf 7896017207143898185774) (lf 34637904994319) (lf 34637904994319)) (node (lf 14027448519) (lf 124809334865934) (lf 14027448519) (lf 14027448519)) (node (lf 974931) (lf 990876590483390486) (lf 974931) (lf 974931))) (node (node (lf 10805715087) (lf 12080685108) (lf 10805715087) (lf 10805715087)) (node (lf 101716973625493) (lf 927840485727911988) (lf 101716973625493) (lf 101716973625493)) (node (lf 118211661586583) (lf 1022435873809694758) (lf 118211661586583) (lf 118211661586583)) (node (lf 9445872513899808129212) (lf 1153022670414479392) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 12416393365) (lf 16912449543) (lf 12416393365) (lf 12416393365)) (node (lf 12819325103) (lf 981896874993287244) (lf 12819325103) (lf 12819325103)) (node (lf 107598678076773038304280644) (lf 990873291277369356) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3375389) (lf 120958896963632) (lf 3375389) (lf 3375389))) (node (node (lf 88255274378863047984037892) (lf 15435874332) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 5436416069) (lf 8855473100950141190230) (lf 5436416069) (lf 5436416069)) (node (lf 9224444023323630321834) (lf 990888684574605326) (lf 9224444023323630321834) (lf 9224444023323630321834)) (node (lf 3408207) (lf 140752254074968) (lf 3408207) (lf 3408207))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3391835) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 8486285992611741450374) (lf 12080021548) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 6107521091) (lf 16107044960) (lf 6107521091) (lf 6107521091)) (node (lf 7584211023) (lf 5903651739295679725588) (lf 7584211023) (lf 7584211023))) (node (node (lf 11476770955) (lf 119852807454727) (lf 11476770955) (lf 11476770955)) (node (lf 8781505959783715651726) (lf 113261375242286) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 101553901350691461164236816) (lf 1022425977131155478) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 2007157) (lf 1153030366324899862) (lf 2007157) (lf 2007157))) (node (node (lf 14161207443) (lf 1080977169192976462) (lf 14161207443) (lf 14161207443)) (node (lf 12819259559) (lf 1080962874132398132) (lf 12819259559) (lf 12819259559)) (node (lf 1794139) (lf 140752723574840) (lf 1794139) (lf 1794139)) (node (lf 17249059056) (lf 7969930276531855818784) (lf 17249059056) (lf 17249059056))) (node (node (lf 18143888187405) (lf 1135006070465789980) (lf 18143888187405) (lf 18143888187405)) (node (lf 4765294659) (lf 1080977167783460942) (lf 4765294659) (lf 4765294659)) (node (lf 135805189808295) (lf 846773496364531724) (lf 135805189808295) (lf 135805189808295)) (node (lf 3375405) (lf 140750106329144) (lf 3375405) (lf 3375405)))) (node (node (node (lf 172037) (lf 3424615) (lf 172037) (lf 172037)) (node (lf 11879653541) (lf 963883575726948396) (lf 11879653541) (lf 11879653541)) (node (lf 12249124497688531386436) (lf 1022395190134030348) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 17114718383) (lf 7010555462912068419604) (lf 17114718383) (lf 17114718383))) (node (node (lf 918813498284261508) (lf 119855693643820) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 131953275027624) (lf 9371927869829187059758) (lf 131953275027624) (lf 131953275027624)) (node (lf 14698602707) (lf 1022407286104293408) (lf 14698602707) (lf 14698602707)) (node (lf 16577781975) (lf 855787293628678170) (lf 16577781975) (lf 16577781975))) (node (node (lf 98966248267908) (lf 1144031962022789206) (lf 98966248267908) (lf 98966248267908)) (node (lf 12416622745) (lf 7896134307331279798330) (lf 12416622745) (lf 12416622745)) (node (lf 138553297944780) (lf 17181728956) (lf 138553297944780) (lf 138553297944780)) (node (lf 3293449) (lf 120958896865316) (lf 3293449) (lf 3293449))) (node (node (lf 12819062927) (lf 963883575726948380) (lf 12819062927) (lf 12819062927)) (node (lf 918844288368394372) (lf 9372026966613175435342) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 1080992019110461640) (lf 990899679556829196) (lf 1080992019110461640) (lf 1080992019110461640)) (node (lf 3391803) (lf 972891881338503248) (lf 3391803) (lf 3391803)))) (node (node (node (lf 204807) (lf 3424627) (lf 204807) (lf 204807)) (node (lf 24741897609229) (lf 1144034160575987756) (lf 24741897609229) (lf 24741897609229)) (node (lf 8707854109071898132676) (lf 140752723214348) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 141303419117745) (lf 990896381558767636) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 1187857) (lf 1080959577141149742) (lf 1187857) (lf 1187857)) (node (lf 12550824099) (lf 9371783757939645825076) (lf 12550824099) (lf 12550824099)) (node (lf 103367511405016791359471638) (lf 1022425978070679588) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 1711436586065756268) (lf 990882088712699936) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 5972893719) (lf 15301927012) (lf 5972893719) (lf 5972893719)) (node (lf 9224218816401005428890) (lf 12483035194) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 1585320401054597152) (lf 17181728988) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3277077) (lf 990896382766727206) (lf 3277077) (lf 3277077))) (node (node (lf 1335331) (lf 1080981565829988380) (lf 1335331) (lf 1335331)) (node (lf 127008023044291) (lf 1144046255204073556) (lf 127008023044291) (lf 127008023044291)) (node (lf 1958125) (lf 990876589946519566) (lf 1958125) (lf 1958125)) (node (lf 3293509) (lf 1153049060707205182) (lf 3293509) (lf 3293509)))) (node (node (node (lf 1384581) (lf 3408255) (lf 1384581) (lf 1384581)) (node (lf 91277957943850287122137102) (lf 9371756733043346669614) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 13893198023) (lf 1022405086275698708) (lf 13893198023) (lf 13893198023)) (node (lf 679987) (lf 990879889018322966) (lf 679987) (lf 679987))) (node (node (lf 11879456909) (lf 918836587491065914) (lf 11879456909) (lf 11879456909)) (node (lf 134702322458773) (lf 963869282075836468) (lf 134702322458773) (lf 134702322458773)) (node (lf 135804116066455) (lf 124807187660848) (lf 135804116066455) (lf 135804116066455)) (node (lf 14093884496544902529086) (lf 936852087324147744) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 14564139161) (lf 102258474057756) (lf 14564139161) (lf 14564139161)) (node (lf 140200551866543) (lf 8486466156383682871372) (lf 140200551866543) (lf 140200551866543)) (node (lf 134705812644037) (lf 990874390789013516) (lf 134705812644037) (lf 134705812644037)) (node (lf 3178785) (lf 990896383437815856) (lf 3178785) (lf 3178785))) (node (node (lf 810740302977712260) (lf 17046683676) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 7047094345) (lf 9372026971011221946454) (lf 7047094345) (lf 7047094345)) (node (lf 7584194605) (lf 936852086116188174) (lf 7584194605) (lf 7584194605)) (lf 3244369)))) (node (node (node (node (lf 1597573) (lf 3539291) (lf 1597573) (lf 1597573)) (node (lf 3825541159) (lf 102260219002924) (lf 3825541159) (lf 3825541159)) (node (lf 14698520779) (lf 126459138850916) (lf 14698520779) (lf 14698520779)) (node (lf 7449927727) (lf 6493974571253223391252) (lf 7449927727) (lf 7449927727))) (node (node (lf 13624270987) (lf 229381) (lf 13624270987) (lf 13624270987)) (node (lf 26941189365801) (lf 1080959575597416494) (lf 26941189365801) (lf 26941189365801)) (node (lf 132505178579145) (lf 1044959918186889238) (lf 132505178579145) (lf 132505178579145)) (node (lf 7852564565) (lf 846764701210902554) (lf 7852564565) (lf 7852564565))) (node (node (lf 1220629) (lf 1144027563976278094) (lf 1220629) (lf 1220629)) (node (lf 16577257623) (lf 126455917625396) (lf 16577257623) (lf 16577257623)) (node (lf 12765696388194831515674) (lf 107764756799556) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 3252619) (lf 1153040262600785952) (lf 3252619) (lf 3252619))) (node (node (lf 10805797015) (lf 981886979388424220) (lf 10805797015) (lf 10805797015)) (node (lf 14161600707) (lf 963883576398102606) (lf 14161600707) (lf 14161600707)) (node (lf 9076870067985174806694) (lf 846777894411108364) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3522861) (lf 990906279579484216) (lf 3522861) (lf 3522861)))) (node (node (node (lf 1220741) (lf 3342697) (lf 1220741) (lf 1220741)) (node (lf 15637815465) (lf 131948912214060) (lf 15637815465) (lf 15637815465)) (node (lf 121510062301387) (lf 1022405085738827788) (lf 121510062301387) (lf 121510062301387)) (node (lf 13577312605488510992464) (lf 1153018271562596372) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 43433863553039) (lf 810743599364210734) (lf 43433863553039) (lf 43433863553039)) (node (lf 131953274978448) (lf 125356003328046) (lf 131953274978448) (lf 131953274978448)) (node (lf 14698569875) (lf 103364831240224) (lf 14698569875) (lf 14698569875)) (node (lf 1040507) (lf 140750106083354) (lf 1040507) (lf 1040507))) (node (node (lf 1252047977019793414) (lf 1080983766396960858) (lf 1252047977019793414) (lf 1252047977019793414)) (node (lf 11585104751532957909018) (lf 1080966172667183162) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 1794263) (lf 1022431477910601798) (lf 1794263) (lf 1794263)) (node (lf 3244301) (lf 7674728330355460833316) (lf 3244301) (lf 3244301))) (node (node (lf 1237135) (lf 13825064988) (lf 1237135) (lf 1237135)) (node (lf 1026932878649892996) (lf 1080981565829988436) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 1080992019110232232) (lf 1153035863212032012) (lf 1080992019110232232) (lf 1080992019110232232)) (node (lf 3522875) (lf 140751985410136) (lf 3522875) (lf 3522875)))) (node (node (node (lf 335889) (lf 3449251) (lf 335889) (lf 335889)) (node (lf 90673421184014633310388236) (lf 15301640236) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 1695823) (lf 1022407284896333838) (lf 1695823) (lf 1695823)) (node (lf 9445818464107209818288) (lf 990906277163565076) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 5435957263) (lf 1135002772535476270) (lf 5435957263) (lf 5435957263)) (node (lf 31339638464533) (lf 8043699249423435006004) (lf 31339638464533) (lf 31339638464533)) (node (lf 14564384967) (lf 1022435873675477028) (lf 14564384967) (lf 14564384967)) (node (lf 141304224653501) (lf 846773497706709024) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 3825475609) (lf 1080990361923141639) (lf 3825475609) (lf 3825475609)) (node (lf 138551150198964) (lf 126456320278586) (lf 138551150198964) (lf 138551150198964)) (node (lf 811075) (lf 6493893502061884063756) (lf 811075) (lf 811075)) (node (lf 3227927) (lf 7674674293757002055728) (lf 3227927) (lf 3227927))) (node (node (lf 12013838499) (lf 14630469660) (lf 12013838499) (lf 12013838499)) (node (lf 8486466154191170060422) (lf 8486484176279750525014) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1958115) (lf 7674566188674247294990) (lf 1958115) (lf 1958115)) (node (lf 3227975) (lf 8560262135479863541828) (lf 3227975) (lf 3227975)))) (node (node (node (lf 1646737) (lf 3539327) (lf 1646737) (lf 1646737)) (node (lf 97318524510351) (lf 8855274920576303972398) (lf 97318524510351) (lf 97318524510351)) (node (lf 16040714383) (lf 1022425976996937748) (lf 16040714383) (lf 16040714383)) (node (lf 2007267) (lf 846773497035620374) (lf 2007267) (lf 2007267))) (node (node (lf 14027202705) (lf 963872583899070522) (lf 14027202705) (lf 14027202705)) (node (lf 9002839869819446395028) (lf 1135006070466052148) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 53332287348809) (lf 936845486160740400) (lf 53332287348809) (lf 53332287348809)) (node (lf 17249067255) (lf 140750106132512) (lf 17249067255) (lf 17249067255))) (node (node (lf 50031738707987) (lf 119852807585820) (lf 50031738707987) (lf 50031738707987)) (node (lf 2089151) (lf 8855419052257054507084) (lf 2089151) (lf 2089151)) (node (lf 9003074085041039229124) (lf 990876589812301836) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3178789) (lf 990900781484392496) (lf 3178789) (lf 3178789))) (node (node (lf 1026919682362613892) (lf 95663149137964) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 14564270279) (lf 1080983764853325914) (lf 14564270279) (lf 14564270279)) (node (lf 8389501005) (lf 7674701296663068655630) (lf 8389501005) (lf 8389501005)) (lf 3490133))))) (node (node (node (node (node (lf 90119) (lf 3178841) (lf 90119) (lf 90119)) (node (lf 10847144907794660253702) (lf 11677319212) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 14564335817) (lf 126458467762266) (lf 14564335817) (lf 14564335817)) (node (lf 16175177933) (lf 990910674807488526) (lf 16175177933) (lf 16175177933))) (node (node (lf 1138699) (lf 102263507337244) (lf 1138699) (lf 1138699)) (node (lf 131404458762415) (lf 7896125293534955274286) (lf 131404458762415) (lf 131404458762415)) (node (lf 53331750412361) (lf 140752723279892) (lf 53331750412361) (lf 53331750412361)) (node (lf 2023603) (lf 936852086653059094) (lf 2023603) (lf 2023603))) (node (node (lf 1812127763) (lf 1135009369000722439) (lf 1812127763) (lf 1812127763)) (node (lf 12416606359) (lf 117659824472116) (lf 12416606359) (lf 12416606359)) (node (lf 12691792317210438467608) (lf 140754334122032) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 17114718399) (lf 1153025968949411872) (lf 17114718399) (lf 17114718399))) (node (node (lf 12550627475) (lf 810743593928343580) (lf 12550627475) (lf 12550627475)) (node (lf 3825606689) (lf 125358016593996) (lf 3825606689) (lf 3825606689)) (node (lf 57731273252903) (lf 990879888347234316) (lf 57731273252903) (lf 57731273252903)) (node (lf 3326245) (lf 1153040263674527792) (lf 3326245) (lf 3326245)))) (node (node (node (lf 1335435) (lf 3473761) (lf 1335435) (lf 1335435)) (node (lf 3825606697) (lf 12482723884) (lf 3825606697) (lf 3825606697)) (node (lf 14698504387) (lf 9372026979807314968678) (lf 14698504387) (lf 14698504387)) (node (lf 17114734831) (lf 1153009475469443092) (lf 17114734831) (lf 17114734831))) (node (node (lf 24740957921293) (lf 139646903238684) (lf 24740957921293) (lf 24740957921293)) (node (lf 7583703085) (lf 8855401021365870575662) (lf 7583703085) (lf 7583703085)) (node (lf 1080978823360118928) (lf 124807187480602) (lf 1080978823360118928) (lf 1080978823360118928)) (node (lf 16443547829) (lf 846773497304055834) (lf 16443547829) (lf 16443547829))) (node (node (lf 83418980732527781374738436) (lf 981902372551442437) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 1107989974287171734) (lf 7600977394952135344186) (lf 1107989974287171734) (lf 1107989974287171734)) (node (lf 14698569883) (lf 118759873077336) (lf 14698569883) (lf 14698569883)) (node (lf 3514795) (lf 846773497975144484) (lf 3514795) (lf 3514795))) (node (node (lf 12819112087) (lf 981896874993221660) (lf 12819112087) (lf 12819112087)) (node (lf 55531042086981) (lf 119860592590926) (lf 55531042086981) (lf 55531042086981)) (node (lf 13282128667113555558440) (lf 972880883000999948) (lf 13282128667113555558440) (lf 13282128667113555558440)) (node (lf 3309873) (lf 936853188714823742) (lf 3309873) (lf 3309873)))) (node (node (node (lf 319495) (lf 3285391) (lf 319495) (lf 319495)) (node (lf 3959808043) (lf 14362001452) (lf 3959808043) (lf 3959808043)) (node (lf 114912724033677) (lf 103363489062924) (lf 114912724033677) (lf 114912724033677)) (node (lf 141303419363505) (lf 855787293226024980) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 9961593105863866925062) (lf 927837189676056622) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 3959840787) (lf 138550143057966) (lf 3959840787) (lf 3959840787)) (node (lf 12544308436063486623812) (lf 124809335013408) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 2056411) (lf 1153035864151556122) (lf 2056411) (lf 2056411))) (node (node (lf 1237139) (lf 131950321729632) (lf 1237139) (lf 1237139)) (node (lf 103916399648939) (lf 8855401027962940342330) (lf 103916399648939) (lf 103916399648939)) (node (lf 2089167) (lf 124809335406672) (lf 2089167) (lf 2089167)) (node (lf 3244303) (lf 990888686185218086) (lf 3244303) (lf 3244303))) (node (node (lf 2214830097) (lf 131948912214044) (lf 2214830097) (lf 2214830097)) (node (lf 98531217785703672605851654) (lf 1135026961187029076) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 909411) (lf 6124985643284297842702) (lf 909411) (lf 909411)) (node (lf 3506497) (lf 990900782423916606) (lf 3506497) (lf 3506497)))) (node (node (node (lf 79791760605869320014184452) (lf 3416479) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 26941189349391) (lf 16912449580) (lf 26941189349391) (lf 26941189349391)) (node (lf 12322920481182758551622) (lf 936826794463068174) (lf 12322920481182758551622) (lf 12322920481182758551622)) (node (lf 958547) (lf 140752253517844) (lf 958547) (lf 958547))) (node (node (lf 5436088337) (lf 981883683739484212) (lf 5436088337) (lf 5436088337)) (node (lf 103916265447589) (lf 927840484922605620) (lf 103916265447589) (lf 103916265447589)) (node (lf 135804250415255) (lf 103365233893414) (lf 135804250415255) (lf 135804250415255)) (node (lf 9445872513900345131228) (lf 846777895753285664) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 12416393367) (lf 1144046255673950320) (lf 12416393367) (lf 12416393367)) (node (lf 8523341883) (lf 7896134317226884448332) (lf 8523341883) (lf 8523341883)) (node (lf 1859747) (lf 1152999579327774732) (lf 1859747) (lf 1859747)) (node (lf 3195163) (lf 891816092124102704) (lf 3195163) (lf 3195163))) (node (node (lf 55528894308389) (lf 1080989262411497500) (lf 55528894308389) (lf 55528894308389)) (node (lf 5436416071) (lf 14362083414) (lf 5436416071) (lf 5436416071)) (node (lf 1859755) (lf 1153012773601722382) (lf 1859755) (lf 1859755)) (node (lf 3440973) (lf 8560262142076933308496) (lf 3440973) (lf 3440973))))) (node (node (node (node (lf 286739) (lf 3293529) (lf 286739) (lf 286739)) (node (lf 11745419427) (lf 963869282075574316) (lf 11745419427) (lf 11745419427)) (node (lf 5302231115) (lf 139652607492186) (lf 5302231115) (lf 5302231115)) (node (lf 1957999) (lf 7969669061156398088212) (lf 1957999) (lf 1957999))) (node (node (lf 1812062219) (lf 113254932381703) (lf 1812062219) (lf 1812062219)) (node (lf 131403384938639) (lf 9371864819434403758126) (lf 131403384938639) (lf 131403384938639)) (node (lf 62128917192721) (lf 1022408384944848918) (lf 62128917192721) (lf 62128917192721)) (node (lf 1859763) (lf 990896381692985366) (lf 1859763) (lf 1859763))) (node (node (lf 14161191059) (lf 1144026464464650316) (lf 14161191059) (lf 14161191059)) (node (lf 12416508055) (lf 119858847760436) (lf 12416508055) (lf 12416508055)) (node (lf 119311374549144) (lf 1022435875017654328) (lf 119311374549144) (lf 119311374549144)) (node (lf 141304291885296) (lf 7969885240535582031904) (lf 141304291885296) (lf 141304291885296))) (node (node (lf 18143888236565) (lf 98961684070428) (lf 18143888236565) (lf 18143888236565)) (node (lf 1441185969377509408) (lf 138552156323916) (lf 1441185969377509408) (lf 1441185969377509408)) (node (lf 135805324288199) (lf 990882087370522636) (lf 135805324288199) (lf 135805324288199)) (node (lf 3260711) (lf 936852088934760504) (lf 3260711) (lf 3260711)))) (node (node (node (lf 1597603) (lf 3424613) (lf 1597603) (lf 1597603)) (node (lf 11879653543) (lf 963882476215304236) (lf 11879653543) (lf 11879653543)) (node (lf 44535388921869) (lf 139654083887216) (lf 44535388921869) (lf 44535388921869)) (node (lf 16040911055) (lf 846767999343181844) (lf 16040911055) (lf 16040911055))) (node (node (lf 81000834017446539126980612) (lf 102263507337260) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 91882494582086001678942224) (lf 8855419035764380090414) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 5839167571) (lf 124809334964250) (lf 5839167571) (lf 5839167571)) (node (lf 7986798679) (lf 846777895350632474) (lf 7986798679) (lf 7986798679))) (node (node (lf 83572884127876) (lf 1035945571099918422) (lf 83572884127876) (lf 83572884127876)) (node (lf 3825639449) (lf 8855355991966666555450) (lf 3825639449) (lf 3825639449)) (node (lf 14832845004) (lf 127555966140515) (lf 14832845004) (lf 14832845004)) (node (lf 3211529) (lf 990893084097576996) (lf 3211529) (lf 3211529))) (node (node (lf 1564833) (lf 13690830876) (lf 1564833) (lf 1564833)) (node (lf 97926681115943860034904068) (lf 8855473096552094679118) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 132506789404841) (lf 7674701295563557027852) (lf 132506789404841) (lf 132506789404841)) (node (lf 3309881) (lf 140750643232836) (lf 3309881) (lf 3309881)))) (node (node (node (lf 1368199) (lf 3482023) (lf 1368199) (lf 1368199)) (node (lf 12550758563) (lf 1035947767908483116) (lf 12550758563) (lf 12550758563)) (node (lf 121509793800333) (lf 1022435872064864268) (lf 121509793800333) (lf 121509793800333)) (node (lf 141303419314385) (lf 1044938477575929876) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 113811198697611) (lf 981880385338818606) (lf 113811198697611) (lf 113811198697611)) (node (lf 1532083) (lf 8043618184630142189620) (lf 1532083) (lf 1532083)) (node (lf 48934106488855) (lf 1022413883442593828) (lf 48934106488855) (lf 48934106488855)) (node (lf 1711436586065756268) (lf 1153049058291286042) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 1677910037) (lf 1035953267547095140) (lf 1677910037) (lf 1677910037)) (node (lf 9224227824150620029098) (lf 119859250413626) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1585320401054597152) (lf 1044959922616074328) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3178773) (lf 972880884745830438) (lf 3178773) (lf 3178773))) (node (node (lf 6509830161) (lf 117654187327516) (lf 6509830161) (lf 6509830161)) (node (lf 127008023060679) (lf 1080990361923141716) (lf 127008023060679) (lf 127008023060679)) (node (lf 811051) (lf 6124994650483552600078) (lf 811051) (lf 811051)) (node (lf 3195205) (lf 990910678028714046) (lf 3195205) (lf 3195205)))) (node (node (node (lf 1646727) (lf 3539325) (lf 1646727) (lf 1646727)) (node (lf 34637770743823) (lf 8043591159733843034158) (lf 34637770743823) (lf 34637770743823)) (node (lf 114912858267791) (lf 1044959917650018318) (lf 114912858267791) (lf 114912858267791)) (node (lf 974899) (lf 846764700942467094) (lf 974899) (lf 974899))) (node (node (lf 11879456911) (lf 1135006071070359604) (lf 11879456911) (lf 11879456911)) (node (lf 134702591025317) (lf 8855364995867386429492) (lf 134702591025317) (lf 134702591025317)) (node (lf 16577650887) (lf 124809335062566) (lf 16577650887) (lf 16577650887)) (node (lf 9335178535360133824700) (lf 855787294031331360) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 14563877013) (lf 16912539772) (lf 14563877013) (lf 14563877013)) (node (lf 1564859) (lf 13690896460) (lf 1564859) (lf 1564859)) (node (lf 107598678076773038304280612) (lf 1153002877862707212) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3391773) (lf 1044938479454978096) (lf 3391773) (lf 3391773))) (node (node (lf 88255274414891845003001860) (lf 16107044892) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 5973286981) (lf 126458199326806) (lf 5973286981) (lf 5973286981)) (node (lf 7584194661) (lf 1153018271159943182) (lf 7584194661) (lf 7584194661)) (node (lf 3457359) (lf 1153049062452035672) (lf 3457359) (lf 3457359))))) (node (node (node (node (lf 1138821) (lf 3440987) (lf 1138821) (lf 1138821)) (node (lf 1384489) (lf 1144013269854748716) (lf 1384489) (lf 1384489)) (node (lf 6107521035) (lf 1144046255204073568) (lf 6107521035) (lf 6107521035)) (node (lf 7584210991) (lf 846761402273316884) (lf 7584210991) (lf 7584210991))) (node (node (lf 13624254603) (lf 126452763508764) (lf 13624254603) (lf 13624254603)) (node (lf 8781505959783715618958) (lf 963865983540953134) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 132505178595533) (lf 1022431474689376278) (lf 132505178595533) (lf 132505178595533)) (node (lf 8389566565) (lf 1153035863883120662) (lf 8389566565) (lf 8389566565))) (node (node (lf 12013756563) (lf 13825515598) (lf 12013756563) (lf 12013756563)) (node (lf 12013854871) (lf 12080382004) (lf 12013854871) (lf 12013854871)) (node (lf 1558312547387064394) (lf 104466221916222) (lf 1558312547387064394) (lf 1558312547387064394)) (node (lf 17249042672) (lf 990906277968871456) (lf 17249042672) (lf 17249042672))) (node (node (lf 1279039888305635348) (lf 918836583665713180) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 13356277955) (lf 13825114190) (lf 13356277955) (lf 13356277955)) (node (lf 9076870068535266394310) (lf 7010555458514021908492) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3440941) (lf 990896383974686776) (lf 3440941) (lf 3440941)))) (node (node (node (lf 303109) (lf 3457383) (lf 303109) (lf 303109)) (node (lf 12416524453) (lf 981897974504865836) (lf 12416524453) (lf 12416524453)) (node (lf 12249124497688531386380) (lf 1022398488668962828) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 16040714415) (lf 7231916391796985692180) (lf 16040714415) (lf 16040714415))) (node (node (lf 112159649513604) (lf 131950455947308) (lf 112159649513604) (lf 112159649513604)) (node (lf 1080961229026295952) (lf 1080959575597514798) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 14430134467) (lf 1022408385615937568) (lf 14430134467) (lf 14430134467)) (node (lf 2023655) (lf 936852086921494554) (lf 2023655) (lf 2023655))) (node (node (lf 1237015) (lf 1144031962157006934) (lf 1237015) (lf 1237015)) (node (lf 101716906541208) (lf 927843784262795322) (lf 101716906541208) (lf 101716906541208)) (node (lf 16913244364) (lf 17181925564) (lf 16913244364) (lf 16913244364)) (node (lf 3326217) (lf 140750106165284) (lf 3326217) (lf 3326217))) (node (node (lf 1269903) (lf 981897974504865820) (lf 1269903) (lf 1269903)) (node (lf 8412634141899923931268) (lf 138552290541646) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1080992019110461608) (lf 1153029266142167052) (lf 1080992019110461608) (lf 1080992019110461608)) (node (lf 3440955) (lf 120960239239248) (lf 3440955) (lf 3440955)))) (node (node (node (lf 139269) (lf 3473779) (lf 139269) (lf 139269)) (node (lf 26941055082509) (lf 131948912312364) (lf 26941055082509) (lf 26941055082509)) (node (lf 8707800064226900869260) (lf 1022398488803180558) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 9445818464107210014928) (lf 1153025968144105492) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 1140973581) (lf 11677319173) (lf 1140973581) (lf 1140973581)) (node (lf 12550824083) (lf 7600977391653600460852) (lf 12550824083) (lf 12550824083)) (node (lf 12618104419007622332438) (lf 936838889090973732) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 141304224719069) (lf 1153011675298037792) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 2214797333) (lf 1144039658604183652) (lf 2214797333) (lf 2214797333)) (node (lf 9224227823600260169882) (lf 1144016568389992506) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1585320401054597152) (lf 140753059471464) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3326229) (lf 1153025969352065062) (lf 3326229) (lf 3326229))) (node (node (lf 2617548835) (lf 14362001436) (lf 2617548835) (lf 2617548835)) (node (lf 127008023109831) (lf 16912449620) (lf 127008023109831) (lf 127008023109831)) (node (lf 1941731) (lf 6125039686479826386958) (lf 1941731) (lf 1941731)) (node (lf 3342661) (lf 1153030369411907652) (lf 3342661) (lf 3342661)))) (node (node (node (lf 1646725) (lf 3441023) (lf 1646725) (lf 1646725)) (node (lf 91277957943849737030778894) (lf 7527109347266800336942) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 13893197967) (lf 1022407285298987028) (lf 13893197967) (lf 13893197967)) (node (lf 111830139851395718072385586) (lf 1153009475603660822) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 14026940557) (lf 927843786745823290) (lf 14026940557) (lf 14026940557)) (node (lf 6936804533563976614036) (lf 981883680853753908) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 9076770979996205891734) (lf 103365905178672) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 1720444884832141374) (lf 972880884343177248) (lf 1720444884832141374) (lf 1720444884832141374))) (node (node (lf 7969822190145161576596) (lf 112155286667292) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 17114325179) (lf 8855401037858544992332) (lf 17114325179) (lf 17114325179)) (node (lf 134705812644005) (lf 1153003977374351372) (lf 134705812644005) (lf 134705812644005)) (node (lf 3211553) (lf 1153025970023153712) (lf 3211553) (lf 3211553))) (node (node (lf 1026913085091496068) (lf 1144052852273938460) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 7047159881) (lf 138552827412566) (lf 7047159881) (lf 7047159881)) (node (lf 8389501029) (lf 972880883135217678) (lf 8389501029) (lf 8389501029)) (lf 3293521)))) (node (node (node (node (lf 1138823) (lf 3318163) (lf 1138823) (lf 1138823)) (node (lf 7046766631) (lf 963872580610506796) (lf 7046766631) (lf 7046766631)) (node (lf 13758980235) (lf 138553766936676) (lf 13758980235) (lf 13758980235)) (node (lf 8523735119) (lf 6789122476433113088020) (lf 8523735119) (lf 8523735119))) (node (node (lf 11476885643) (lf 1089564) (lf 11476885643) (lf 11476885643)) (node (lf 3288719405) (lf 11677630510) (lf 3288719405) (lf 3288719405)) (node (lf 132505178579089) (lf 1022405086678351898) (lf 132505178579089) (lf 132505178579089)) (node (lf 7852564533) (lf 990879889286758426) (lf 7852564533) (lf 7852564533))) (node (node (lf 29139004465171) (lf 125353251864660) (lf 29139004465171) (lf 29139004465171)) (node (lf 855785096216887446) (lf 131953475846196) (lf 855785096216887446) (lf 855785096216887446)) (node (lf 14832853203) (lf 124807724630084) (lf 14832853203) (lf 14832853203)) (node (lf 3260675) (lf 1044956070567280672) (lf 3260675) (lf 3260675))) (node (node (lf 10805797007) (lf 1080966172666970140) (lf 10805797007) (lf 10805797007)) (node (lf 14161633475) (lf 8855401038958056620110) (lf 14161633475) (lf 14161633475)) (node (lf 1908841) (lf 990893082486964236) (lf 1908841) (lf 1908841)) (node (lf 3359023) (lf 1153035866164822072) (lf 3359023) (lf 3359023)))) (node (node (node (lf 1351813) (lf 3359083) (lf 1351813) (lf 1351813)) (node (lf 15637881001) (lf 688172) (lf 15637881001) (lf 15637881001)) (node (lf 114912724082829) (lf 1022407284762116108) (lf 114912724082829) (lf 114912724082829)) (node (lf 13577312605488510992432) (lf 846777894947979284) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 9961448974183116652550) (lf 810743599498428462) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 1466419) (lf 8855473078959908634670) (lf 1466419) (lf 1466419)) (node (lf 981902380672499858) (lf 124807187529760) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 1007707) (lf 990896381961420826) (lf 1007707) (lf 1007707))) (node (node (lf 1252047976952643590) (lf 14630821978) (lf 1252047976952643590) (lf 1252047976952643590)) (node (lf 11585104751532957843482) (lf 12482936890) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 1794255) (lf 1022435875957178438) (lf 1794255) (lf 1794255)) (node (lf 3260685) (lf 7969876235535350530084) (lf 3260685) (lf 3260685))) (node (node (lf 1564823) (lf 1135020364117164060) (lf 1564823) (lf 1564823)) (node (lf 1630279) (lf 14362001492) (lf 1630279) (lf 1630279)) (node (lf 1080992018976014504) (lf 990910674673270796) (lf 1080992018976014504) (lf 1080992018976014504)) (node (lf 3350935) (lf 127558114312296) (lf 3350935) (lf 3350935)))) (node (node (node (lf 598033) (lf 3187075) (lf 598033) (lf 598033)) (node (lf 11068532859376786292748) (lf 1080990361923141676) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 44535523139599) (lf 1022408384407977998) (lf 44535523139599) (lf 44535523139599)) (node (lf 9445818464106941382832) (lf 8560226080294565445652) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 2214731789) (lf 1144009971790233646) (lf 2214731789) (lf 2214731789)) (node (lf 11363446580124630417428) (lf 918833286473154612) (lf 11363446580124630417428) (lf 11363446580124630417428)) (node (lf 16577667287) (lf 124809335046180) (lf 16577667287) (lf 16577667287)) (node (lf 141304224522429) (lf 7010555469509138186272) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 5972959257) (lf 1080990363466727526) (lf 5972959257) (lf 5972959257)) (node (lf 16912982202) (lf 131953878499386) (lf 16912982202) (lf 16912982202)) (node (lf 811043) (lf 846754804666581004) (lf 811043) (lf 811043)) (node (lf 3277079) (lf 990893084902883376) (lf 3277079) (lf 3277079))) (node (node (lf 11476983971) (lf 1135026961187029020) (lf 11476983971) (lf 11476983971)) (node (lf 8486466157489772093574) (lf 8855419057754612645974) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 2056431) (lf 990879888481452046) (lf 2056431) (lf 2056431)) (node (lf 3260743) (lf 140752253911108) (lf 3260743) (lf 3260743)))) (node (node (node (lf 1384601) (lf 2953019397) (lf 1384601) (lf 1384601)) (node (lf 105015240155303) (lf 102266258800686) (lf 105015240155303) (lf 105015240155303)) (node (lf 8781587041621250719886) (lf 1022431474555158548) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 2007251) (lf 990888685111476246) (lf 2007251) (lf 2007251))) (node (node (lf 7674638256168252850316) (lf 102263507648570) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 9002857884217955877012) (lf 1144013269855010868) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 53332287348761) (lf 1022431476434206768) (lf 53332287348761) (lf 53332287348761)) (node (lf 17249067247) (lf 7305766425083811184672) (lf 17249067247) (lf 17249067247))) (node (node (lf 50031738707979) (lf 131948911886364) (lf 50031738707979) (lf 50031738707979)) (node (lf 17114325167) (lf 119860458373196) (lf 17114325167) (lf 17114325167)) (node (lf 9003074085041039229092) (lf 1153006176397639692) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3195173) (lf 1153030368069730352) (lf 3195173) (lf 3195173))) (node (node (lf 1368103) (lf 963865983540641836) (lf 1368103) (lf 1368103)) (node (lf 15638012103) (lf 14630518874) (lf 15638012103) (lf 15638012103)) (node (lf 8389500973) (lf 990896381156114446) (lf 8389500973) (lf 8389500973)) (lf 3359063))))))
set_option maxRecDepth 524288 in
private def p34481 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x43be2f2868d0a5543b61e18588a11720a484550eb8b6e43a611d8336a1cf21cc3e050e5853e0e32871c4050109438630287148ecb217c3b250df8e66019a7fbc6c90bd6093c1288ff68f5f207c3d750dd8966134a86dc5930b751cae3958794a1b3181c32b50d7a0ce1bca86ac19104bd434e343834ea1a3184c37950cf8c561972421c8430ba51c8e3918864a19b121432050cb859e41ba833c6bf10e221d4395872310c6205483385c30da54236125908ca19305e485350c7849617b2862d0930bd9430e4398812a1171afc28d85190b92422a860c6bd0df142fe4118552a17b0f5c7fa50bb8c3e1be285cc6bb0bfe0a7c369838d184f219443387c290531aec43888750e561c8c4318815184d1c9e3938828a0331b2480c50b784a2062485ac36f210d42ce27d84d2a14f1b24167836f06a1404636490108a1b17fc85386f28a131424040850c857308f415942b5857201ec15a50b18d72052c19450af90261cac856c8490c8142ae35c83288843109421080308d9b1af4366906d21531af435586190de9162e2ad858aa14f41b436950a58e161c22851c3750e1142861bd8708a13f08cc116857ea13b158c2b38214907f1cac41f85d290371c9c40d508d859e05e4364908ca1371af484b86cd2133218c395881310e240c284bc4130c3e1af433186670de6129c28b509590ce2052834c6c9059e41a2849c41f083600c2253c4a710294246050839f023200c2847c2a70c7d42361b98356906b20d443b508b8cda1bca844c5650ace00c2843c6c9059e0d5a842c6ad0de51fa642787e8886f17d4242840f015210da841c63f21032194433884aa0ff401c424507d8c2641ee35e86f4a0f30a9c32050778ac21a8c304857ea0eb3c1c72b81951b6541ce068907184960dcc14a506f8d72052c191506da0ba21c237dc6bd0df520d642e8834a0d7090c1508272908321042e9505b8786162a37dc24306d20a7c37d905b04e541a61b7834ea0cf1afc28b86670da1099e2e285d10c82099c2345065895e1342379c6bd0de5418e28b84370fcb204c43987e4a0c305d419b505f9026417643988628f47213c3d1505b8f46213c43c4733908e1cca82cc2d30d2604541915057872e0f6a141c04f0b1a0a0c10a4301807e08b40ec81f885ef0bdc3408300a0ab03e40e950538ea241464308776a09f043c0868692a09b0b2c1a740b38c5602e40598607012e09342f6504b85920c8a096c03d05920b4c0964ff58d6e3fd278ac4d909be1a4a787cf0d1e1e0f9c78a4f0d87d20fcc7865049807a05b4042504783b207dc0fa86a705f541160ec81f688eb11d41cd83d8a087077c1294ff39fe641041ef83dd08da0e5c22a504187f20fec22a4ff388ea3fca81fc62f083217b2813c04f04620212810c10b0259407e29485eca03b042c0b6812ca00b10742f644ef89de13a4349500387f611b4254500180a20ffc0424fff8076042c176812c9ffb00ec059477f90c21dfa003c00d000e000403383c50e5a1f6642f87d8984f146428d86670dab170c36a472583d21c92612c6c30c121a8c3744c05881202123f3c10902651c961d3869d015215642b8882f0e4a1e5c3f3895b17db174421c4bcf80f2142a5d7c7eb0ba61c9c4224b5b895e13ec2684abf90e61eca4f5c8731041129e39188748943128403e84a68e3b309c4f581cb0e3a30145d7853d10e22fb43958821157d2c6e2418552957f154427d8bce92bf0d7c7d6471d93d6309c4af872b0f821c740bc817b16b61b2461282cf06ae092c55f8369163530961b18373157e2c6e52f895d853e400a38ecc2713d6257c39588210f821db458d871d16b5256e300901e8f4b1af41b58ffc8e3b1af44ad895d03960d9c2a98551032e06641c6838b07e6056c071822700ce1cc438e87a50fea30941578ffd8c42091c37c9023067d309607186bd204202a428d841309252c6e61389eb12be1cac4318b1b204e309258dcc2713d6257c395876d03960b3c7fe8359032e407458d4ffd8d7a40047fe88750e462054802495f90e2204c35e895f179e12c428b85190b9205e40bd86f30df22d6c35486ad06c61b241678bed06ae052c194824f04963ffa81ec2cb05fd40ee27d854ca043091440d87270f762054391887506ce40822bec5610af940e63ae885b0e8d40de35c8692a06b0a6c12f50338d8e107429550318d7a187c20986f30cda145a5d7c6bd0a7a14fc5f68baf0d5a40c2810c6bd20420cea818c61f0de540be361860d083a1bbc33f852a8f9321f41c687298e521f22816c2cf0d25405e80388209ffb1af47fe9016a0571b4c2e2833aa0530ec401850278d7a1b4434c8bcea04b1a6c2ff86cea04721d43dac8670f69408633786f6a03f02a4130501d82462f3a80dc2c106754066167824b069d405e1b68abea02b10142de50138d7a204c40a872b0e46218c43a86cd0b821bca800c6c920020d3a808c2cf06a1403e2e988751083219c420500d8d7e12c428b500b853e18841b483890dea40263e0900790e621c2800c6c906a205e435f9001200b14642588bcea003092c55f824f102a1c8c43a8ffd2002309a801c1cb071940064af86b303660ca47ffc323046208527fec62106d21be27fdc0a91b053fe605481989fef14ac25d84bd00613fd62b18631042616727f9c39b07c116de03c807f057916d62da80830b6d) (ReplayFast.packedGroup 6 0x219e35790ec90c31b1486946fb8c421bea42fc0511fe5217621e916a90b71b1485048598d9244c242bc6c12035213e02290508b13156c2c4427f809e09fa426c23b223d211e35e914c908b1afc87c48438d76443241ec61720d520e636290a4905b03d415e433f8d820cfa2b6c5590ad9049601a812483db00dc0f641ef806e07ba0f5c03703d50eae01c83aa875300e41d443ad80720eb2057c033015d02ae01980aa815b00cc056413b808a04ea09fc045027d04f6022813c8273011409c4129806a04a205fc043017d030e02180c28183010c06040c78086031a062c0430189080e0238202840b011c1024201808e0802104c04704110ebe01c83ae83e300dc0f84207808e081a093c035024d0f1e02483c6879301241e443c580920f121e5c04907951bde35e86f68edf219c3b7482b90ce20b23ffc8730ffd1c7e423871e8fa7211c3e9478f908e1e3a3c1c8470f051cfe423873e8e93211c3a447df908e1f7a3eec85b10711f4642d87d08f1b216c3c6475d90b61d723a9c85b0ea51f2e42d87dc8f3b1f2c3ce47738f961dca402c82b10091ff641587fc8fd720ac3f5477190561dc241dc84f10851fee427884c8f5321743d447d790ba1fea3dfc7bf0fad207e3df883c90231efc40847f98f7e1fe23f1c7bf0fc51f3e40f883a8f23207c3c84785903e1e1238dc8610e351e2643087ce8ecf21843b3471990be1c6239bc85f0f1119de42c86768e6b215c33b45d3908a174a033c73700cd1cbe39a80668e5b1cbc03347218e5a019a00ac72100291c7e38f80148e371c6c00a481590ea219c40a851ca1771af485d433b8d820cea19ec6c106790d0636083408da71aec369451b8d7e146a28bc6bf0a2d146635f85188a3b1afc28e456f8ab215ba2b8c5590ae11c963008724a2d301448b4513f8d8a44fa89ec56322794176303905c850708bc141517f81ea3ff284fc561213d415e0289056a0e718dc839517d8c3e4212826c6c9209911d60288474a08b08b4822501d807a4072810c03d20413ffe0b68ffe842b013c10a43dd80a20f721f0c05107c10f6e02883da87b301441ec43df80a20f7a384c6c50e1107de01f81f686af1b241ab452b8d8e14aa817c52d205d1bae36186ea816f00ec05b41e38ace078a1d0c565074104ce01e8132825f00f409740d38096034a2cec5630b391f9e01e87e6816b00ec05a40b9807602e2098c03d026104d601e81348aff15842bf459b8ac6166a2ccc5630b31165e2b1859683eb00fc0fa41fd807e07f20fcc03f03f107ee01f81fa876f01041db43b580820ed21ddc04107750ee602083b8877b01041de434f8d920d3a1a8c6c906a10d4e364835286ab1b241aa50258d7640922c0c5610b01160e2b085828ddf1b0c37746ed8d861bb2374c6c30dd11b9e36186e6a1df1b1c877509d809e427238cc7190029027604e85eca2f72b1c1518c2ca2f30f742b2839d0d2545de349811b22dd45d62f38251049e1a4c8b9c4b7097200c28b8cefd1f72152c7de516f8bce17940519088a24b4494190516d9dfa3e541c38f7088570e7c2158025097d45ae23584a2a2d30e6c1ed516784f609e419051659e4e0e1476851638bf607a412d5161859e0dbc8584bf18d561ab45f84f579c0209ac7ab515f9d5a06446cd515d9e1215ac76a515b9b6239540ca8f02a1e705cc0e94d7d831e06546be505d8c52125c32e482f8c52126c32e47bd8f7a1f2c4174865a1e621923d9c6bb20b91cae39587b2a2b31a5c2fb86cf8d761b3a3ccc84f0f31455e79b8e5105ba3e528aac4132019439e0c98c9e8f3f439c3cf4e9b9d3638740c98d80a2a740241c546d18d761b4280dc247203545467138d8903263a828a7c6250cb145362598518a0bb1b3c438d05d10e11fbe42787eea2970da41b388c09af335e46c181931d3935e60c781951af1452639483888f2f07a43cb482f90fa42a23cbc69f0ab217ec14f82430ade096c417885d0f2d44e614f9138a28f178c32e5145843233c2898c27d050a0d5a058c067226202c28a1c24b06da0a628a0c07100ea0aca89fc6270e1144f63128598a2772afc3e05139848609ca409c81310e620842a65137859e0c82418c84f1061162630c85888e63216c3988066a23344640335135905e2174434513382ce021213fc27f0429201e403875990be1d6288fc171223d44ae0e8912b0eb92026404875190c21d42898d1290e5d1e9e3d3881f0e954146081813a8e77414439d512f809a013c194485590ba215433b512d8eea1d0e42f874290170744405912b90b61de2894c8610e75449e0e0847ea24b06fc192512382960c92890c173223f03e4042511d809a013c192511b81f60212399c0670e66203288cc73110b61fd288bc6c906bd256602582988f03216c3c0495792ae2564042511581e20212889c175010944463158294a21f054c0b084d28dab403434c86d4a21b17fc369510b85ae0b5484950a38d8a18d485151098f7a1f2c40e51078d8a1ac43168708a20b154c4f5c9eb10251be635f86f8a1a7434c384480390ba200a3f8c82b0fe1440e07e8084a2031f2c3de4837909e20da37cc3670df121c643887b30deb1af437a866f067543fe4118550a1fb2afc43150fb8c7e0a6c14950f98966145a87bc0fd095643d604182bca0f317d483c50f390ce208a82dc55b20b543c635586190de5)) (q (ReplayFast.packedGroup 6 0x44f21e8c23b0e02106438886c30bda09ec62f925f07a1317e03e82b287a31064380871107a2499c81543d18832217c22a83d107710f5e20c8607092e18a411f81c108fe0ffc9328497083218a40e0847f0e020f5c1e9858f0b5a14fc62f5261820e04e2770c0db01b23b82893c16d05d20cda676c08f018131ae07380dd1bb1317e20c86290c0e015c38886c30bda125c23f83ff24c20ee422b809506de0c0c1bc8693097e00ac12947f78eba04e21c7c6b70b39015e20c84970c52158c2b08057047e16ec1ff912680af070431c8629092e181c1c7865b061208ec2b0856708ba31ac0fb84970ac606bc216845d0c721fdc02b8c1313da072c66447dd87e6352202bc04707ee087c2d487dd0f9e1fd402b8cc319b231a40af803701b21cba02bc49300b6015c67647f7999a33ac6788c5f044a0fcc06e85a909261f3c3fb4ceda23203740738c5a98d708ec2b08567085a35146768d4f043e0fd463580dd09261fd43c681f719ba49ae0eb8204871f125c20c8629071e449a92dcd3f19da161c6a747f38e5e16ae3e785aa871f49ac3038497083216143f984cd18ca1154314836306561c0438886c30a5a1b7c2f6868f0372496c1aa83ff0cb60de414d926d215221f43948d29071e27945aa8bff157205ec3d2438f89f627240e5838ea4db306c5ec84fb1a5149ae3038497083216143f984cd18ca115c22a85e7012a1c0493387111ffa01f4815526980f601e419b52678dae1c423cfc79f07111fce24b86290c0e1fcc32d858507fe08fc932d25f0b75498e7718f850a963e0292fc56108321c0438886a320571b0c186830309de497a3f9c585092e181c20c87f300fa03d422b83030e0231941cb871124c21b0c93183b88fe70df43f94c6587f240aa3f9c7110d860c2411d865100a2125c303841924ba18a4181830b24ca0cd4352808520821b7c3f985ed04f60aca3f9c1d30c0e125c20c925d00a202141fc83b307c610b431c856703ee0bfc09781010216349422e8c6508f61fca0f5c1d703d5319602d84930fea1d7409f8c9902be322a3f9c7f318b2317c62d8c6518de011409d821f01ce00e48c347f381ba124c3fa87f30eba1d0c09d80c1011e3222932c303061a1c4436185850476125c3038419066e020492f83d124c2496c27752638ac213ba930c6d70d460ee422a525f8d8601448bc902b0dae1152142c28501de0aca92ec0410076115a92dc5650a860f7292ccfd11f460e047c35257a182495680b8552a4a70efc26b52518d920b3c81b524f82de04d2926d06d0da5492e1679226a49341b4368524789f6048c922c4af099142968528294a48703cc05c52418ea21d6a91fc3a1006148f607580b8a477188483d52398d4a0d6416586e90bb60d5291bc483151548d62418b76a4670b3c19147ff89f61ffc8595231844a437a917c6992319482e167837124164832916c2cf06e20d42915c4fb0aa115c62fc8570a45301e415d522786da48961258356a4470e7425f521da1be4872910d0c30ed9487e14f8ee4a43b2034282521b904a154290ccbf3242f13ec5e95215a2ea0d3a909c213065148462fe86d28fff15443ff8820967319b42e48516965f2ce42418b2ea41f18cc906c6b306e21c22905c5e306ad482603c812ea40f18bc35a83d70b2d15be0f4869f0add481631090c0a4071a6436851d98d4a1ba2430d1d910c21ba2900c6b310b718d442d51ff85a208528fec6a70d2547ee25885188ae30e9c2b84aef95c2120c57751f9859645d482651f786921a4a8fac4210bd947ce367906d0ded47c68ba8354a3df1a9c2be51ed812200c28f5c69b0d9d47a61658350a08f188c82351e784a20d4a8f2c69b0da1478e3988746a3c3020c03f8512a3bf07fc2ce50b3895e42ca8eec0f308ad476e2cf857e90c317542ed8860a3b319e434087090bc60d3a8ebc07d076d475603c84aaa3a70b2c17d51d18902154a8e7c69922d6417c80651cd848a0cfa8e5c6370bd9472635684fb0dee405c2a851c785961a4a8e2c69909f61b444328550a233446424951c3903621ec37b51c1812a3ff28dac4b1236946e634c86ad09f646e42a851bf87320ed2809d0130a2e170c2e491bd8d9e41b437951bb8d4221528dac6990daa404c28b8875236946e641188210e46401c36785c10de546de8038517236b172437951b3903614627cdcf9b099e3a128d8d06d0d9d46be0ee81f4a35b0e5c1ec46b18c5a1ac42ce8597046616fa8d5cf191e2611846f051a9903621ec87851a7a12a145a8d2c69922d5468e1d487bf00cd468630486a30dcd467e78e8f13099e39da1d9c60b076615f28c2c609230946761d390d2a33705d42895199847e16f28cbc86d0d9d465610f8730a32705b4098519184960d3a8c7d04f026142862fc90a0a1a7434c806518d8bfe1b3a36ad0950e461b528c5c71b0e89462609d91878eb21c828c2c6a30af9460e30686e693d727ac2a851818a5e1b9a8b5c5fd0d9d4536306852d0dcd44c630686e8a23f12cc886c4110a2d43e611a81fc8b7308f42dc50ed8826145a869c4c70fae205a852c0ed010942861d3856ca0d708d40fa5063847a16f2828c80309a1411e121883aa0570e5c1ee500d88224032058c0330161099e3118266a0371afc831450d8d761432805c6bb20551b5635d86d4816700ec0594ff3807e411a439c6bd2015) (ReplayFast.packedGroup 6 0x45162d08b889633158458c4ccd999a451467053f98ca216d29fbc15f02ae32029fad0df0eaa049a9f9cca7032231229f8cd0b070e33d29f7c16f0a254fb609782faa57b020495e53eb85f60c8c959c16325654fa607c93e782d6074a58fc1ad05312c7658f8b1ca7cb31ec16e8cd2a7c705ac07981d2a7c333d41c28d18a7bf112c05a53dd8ac215949e94ccd844a087c66653db98f6063c65353d982da4a5a9ebc0df01ce31329eac025025d4f4e22783baa7a34dfc69853cf9892065463d53cd85da4ea29e5cd490a96353a9e4c09101a54f1e2a38714a78b34942a58d2899cb3394681821b19e13396114821f19c9220e1fe8882a78732042a58c7ea783437c3bd81d0a77f1d7c09d53bda6fe355a9dcc08127714eee31d8d00a773020c19b53b793922f140bd8b3ea76b05ac09a53b3979a16845e84b1f8b422c7a9d8c0d721bd4ebe08581328e771cec0e853ad88024e529d5c5610ac608fc2dd8081066d4ea62b0856726d94e9e01280b4a74b054409d53a38fa61d7a9d0c049008a3252098c02502614e7e341868d0ac6159427b846d07b54e763808714a737331c9cccd470a9635326a8cd3b098635429cbc4b30a314e562b0856507714e4e3e7872e9107158c2b284dd07b92206440888301094e466a88d4b0a96332a9c7c445271b10041db538b84660c8288ec6830d1e44729b4c03d26d14e260e9807f02ca4e1e341868f0ac6159c191832506f208529c2c6830d1e0df4191538399c2321416e8d12a703072c663537f8ac2158c9bec9e913de16844f6537b82da04d24e1c5610ac6270c4e349c580ce1efc1d749c3938a16844e15379880203dc22384aaa6ef21d43da833ca6eb31440ca8c82a6e715842b2840307714b2607b92c8a6e303dc251536f8e6e1c829b6c23703f134566658d15070e34129b5c37d0e114da6085809321114d9e03d81d2a6cb104c28d53638a822ffa9b0c4090ca603f4254535f8d461bba9aed13b0719436e1ff90da89eb011427a8dd28e671ccc281535b8baa176c14a535987d20e5426183c90a0a1f7c40650db8466436a9abc39707714d560b4935389ca4d461fe850e89eb13d40d48de089eb011c6f38319061e38041c18df289db13b427a8692a69f1ddc3a88124a69b07640fa534b85aa093c1a753498b0608e42be4a83891612245414ea39d46362c0c98e28a3bb03ec8ee534781f243ca9a2c179096614729a1c23f23b305c419b501386b24762330c6ad0966404a32fc6610baa197a433c55b10cd4d06385920ca67f189c90653358d224cd299ec6cf2677417c8764813902643b299cc72308994cde8c69081211d4cd625d84bd03160d5c127825100614cce0498352a66312242098466a07f158c81f532f8a7a14c2816c6c920594cb610a8320a6571c2c37453298d66189c1be8838a64f1684308908ea64b08d4159532385921ae41915321859a413c17f531fa0f6172c19d531d854e096a98dc119097d4c6635a8596a11f17d484753178b5a189432b473590761cd298ac831103107f611c81fca62710141de53118c260d9c933530f86ce0914932530da1da206c43686d2a6171b14359929ea6131fac42853078c2617cc245863ca60b091419d53038d6e1a4a980c2cb207a0be40b6812e905720ac42552ffa00e41ea429c79d10a541fe83f86f2a3f31b248fc52fd8d321b3a97dd04f25cd4be61388200a5ef045408986928e9b1f8c3a652f581ba02b439e87cb08c20f12979c63105254bc69708720a5df130c0818128a5db17542f08456a5d7114c22185eca5d30f941ca812725720ea2973c16b025d4b962c38202a5c7039c3bc81d0a5c31d6409c52df8066038c39044e38b1e138c1ee52dd8bb617ac22c52db82e203b462f52d9820a063c09352d785da04c296ac40b0b764b542c141e783ce0eb296ac5bd0c0616ea969c6a70b054b46032806108c20f1409e92cf8fc61d8a966c4c3254b0e541d4477da54a1df2965c0fd09554b2622584aaa58f03dc25452c5810601fc285522980fe48a2961c139001e0802960c17103a54afe0b992b7257b01f40e952bb947e13ec52352b98f7e1d5a95bc1730a214ad6041807b09514ace084812ea56303e415d807f03a54abe07990f2a10717c484152ad87d61cc2226c5f123d510fe35b863104261662193c43f089a17b218fc3270d0e0c7a955c15b02064aa6267813aa54f137428552a58e6e080a951c1170d254a860818126a53f0b2434941dd83ba07e217ac2390056413c17a929d8aee07e294dc4e30a1d4a66266850aa52f042c097529586260c1c34952938af20ee2948c44507694a3e0828193024d4a361ed85ad09514a2e04980b4a513049c3a792878eb2213a942c1ef2507081439b877ca5031d3c39b8204a4ff1d6409d527d81120304056927ba2521d1293cc125248204ea93bc2d3006149d604480c2a4e71fdc3a35271820e060c09d875d0ed149be2ba83b88deb401c55f86f48f871f0c3e087b5200e1bd2936c68f0d060c92933c6c10cd620ec3dc88790de919ae335867324cb41ec811d0230675497e07b80b4a107420c36750e3846e07da815c15119da041c3a3875d0275317e02090e28023437c033875f0fc604ec00883c48d3f15e41de43d78d3a1a7c57d43d18cde0cea02bc1c1092e18a420c847f092e18a430383d70cb6015c1e8830d0612))) (q (q (ReplayFast.packedGroup 6 0x18402e8217020200ac0168cf519f24d64085810f05ea3a9c33c85912606098c35c85bb07ba15a42bc8f671eca0e5409c875b0ebe1e243a483ab283210b46f4923d1b2a10cc0fa8f69025603c4a34535983ce3d6c1158f6f04463c9c10e8f45042e00ac0168cf519f238cc9498f65296e07e494e856926b2085416994bd29821a4ca61c6b90a11530613181e71eb608747a2948d1cfa018402e810119ea33e4342811920b23a9c1468de9297f49cca0c54bd83ce3d6c169822b1ede523473e8065005a33d467c8f6b27463d9c27794a6a747130c1ca92ab27460eb29acc02d03ce3d6c1118f2704563dbc9498f651c6608747a2948d1cfa01842c285931ece52f47b584cf26b152f601681e71eb6088c793822b1ede4a4c7b2821d1e8a164c7b383950b0a1424a468e7d00ca018408084cd29770f243f18763027552e60b9943ca96f079c7ad82231e4e08747a28217059a3fca981c02b042a0b4c98154b58b1a085431585bc8a0715e42dd42f1872a019403082f125de130c2b487550fa60eb2178c4cf00ca018497784c30e9e1d543ab87d90fa620441788502a82b00947fe534fa69e07428fec54b1ed20fec23683d88af7148c29841e7804a008400c802b005a33d467c857b1e4e08641128f451ede0c440f38593294e45cc86d91fd282a52b60ba946ea82b33e467a857b1e4e08647a2831105a600940158019004200b41128f6f03ce164ca5391730d26436c2ba8f650d4615a4080948d1cfa018426694150275079e7b3857b1e4e08647a28311044a3dbc169948d1cfa01940308217020200940108019005600b467a8cf903ce05d4205949d099a45cc09d86930ebe49bc3ef8f65072a0f242c285bb23fa51ba0f3cf6703ce3daa178c065042e0e541e283c90752161424185bb08123da20f3c101291a39f403084cf02761d6c3c48751225215ec79382191e8a0c441128f6f05a60bc4a5a8f65072a52b4032806125de130c0f354b580ba00b467a8cf9080a0ee41da8575085a413c3498e3302323a9c7b694b3889e3654990c19328f50bc62bd8f2704323d1418882251ede523473e8061005a33d467c82d926421a9c1788e3325de3d94a57c405077115eea468e7d00c20404016857b0d6e0c4435c8f45043e3dbca4e8f6b294e3d9c267813b0eb61d443c494af05b20bb471992ef29634a4c7b254af80ca085c01581f90ad215e47b28395075a130ca56d37b1c65529e1ff83dca82b52b47b5457b99f233d416994a70d26085c171948d1cfa018408090611ed604e4015821703f215ec7b28569282a52b67b6875b0f12523403294171c66046c26183af085a52ae2918534a94f043c25c81191c663a9ca5394a98a123daaa53c061291a39f408081390eb61d4401294a705b24bbc0928f65031e3b74a528f6ca94f085c01581f4a94b064ca508d94a94736547b694a181e6527e22780b4a93b05d4a4dc40b0a1d52669779493a5c21d3aa46c21719ea33e4a468f5b061e0c4c7a2821f04323dbca438f26a91b523467a8cf9043a088c1158f451e4e3dbc18e9492a92f10b407980b4a92b063c76e5493a8664bdaa46c2170212523417b802b02260bec35381f6a91f0e0c76e548da91e3dbca46821719ea33e418786b71e8a521c10c8f26a92303cc7fe548da91a3dbca47c21f04563d141878f5aa91b0b640848e3300ca018410b8101004a33d467c948f25ee1a9ca4685baa91f0424089867906260beaa46c07d07fe102420584051ece3da47b58f65098604a43aa87d3259a522e2168433291302d46ca5487822a00ac97b82e3253952162619483876a3d928fec2c923f952061cb83f9076951fe22384a2a8fb038c21980aca8f7022c056547987ce0f12895c151225604eaa12c23f01094ffe0a7942527fd51de04480d7018151d63018658a8e703640e08de886070c341818692a8e308e4800546f847e0cdaa36c0931ff951ae085942aa55b01249565469803200840425467802e007c04242efa09e04ba171c2ef05c61a4aa32c07900fa144aa31c045029e1c843ac929902755186203846d09ba0f62a2fc44f0769517602483952345516e11f85baa8b318bc2cc52d982ae4b62a2bc2e92039515604a80970bd9514e203945182d2513e270850aa89b15e41db5293880a4a4aa25c271017d4d36116934ca8931184060544780f6020c05a802907694fd601a93f4a88b00d40ad83f327e9510e1ca8587078d51060448433015d50fe0758ffca87b00ec0798084a8770d9442b428986ce091437a427d84fa0a242f6543987c601f43e692cd085a02d2a1bc10505ba0492a1ac257015d50ce2bb8300a8631e44102542f806e055402283f7246150b636f8710a85705bc097542988f60f625e7c07d179d509e10c81d703dd50969208126800b1f7c86f80050789508e25484a32843181c22d541f813609f4069505383a2414c093541d87f211ec8d64c0581fa3012a0dc03907de437a948c4012521506604780bea82f0bc49bd54158d4a1a8c0fc5413899e32723b2c105024a1d3c3b28182a8230264844540f81b240aaa06ccad0a9632aaa05c52f0ddd204e2588812a7cb152c6874d0ba7ca342aa04c0d918d1501e31d8cc29387130c4e15405a566322aa01cc7502b63312a00c14f27ff040c09c53fd8d061a3c194912f22df051c8b753fb8d061a3c0d581a50651) (ReplayFast.packedGroup 6 0x404010801902d2021406a82db27ea0f949aa8f6685b70444753808b0032102c0108169010a018c0ab81591dba3d6ca4c94c701da52747b48de9099a13947b3839525e902c67198cf519f202c40a7815b02b239f47b58f5b289e4bda058cd950162096606f80d71dba09560d68de8816336540468121020238cc2c881e7005a4fd41f180b1085a09541f7948284ab38cc0908d95011a02c421685910202079c9fa83e3024e1d3c3ac802d1ed6520c1f1802d19ea33e41f28f6709c64bdca658e7c838f10b41f18569074a0edc7b240b18b2204040f393f507c6049c3aa873f004200640168cf519f202b404580891d4e37a40888119022e39f434980b11ed6138c7b383e71ed252640788edd010a05d47ad8383036a3d8a058c10103ce4fd41f18127005a5114a5e8f691ece11bc2c783da811b164409081411e4e38cc01a81e7020200840168cf719e633d467c81c71ed6056c26184c509823d947b6840507720ed42ba842d088a3da407183f321be1cb439880b10eaa44a43fa825904aa049405682dd05b6022c044808d1eb63a9c6f48119022e4b6c3498edd0d52152c39a84950c2a12422c8c04520a639f20e3c12102823c9c0e38e3285e34bdc273850e838f102c0e394511cf9071e0a78101038e049416c82dd295a3d6a0e3d28d0e9d04860a08f271c66071c090812325d252c46ca81931d4e3db40888119022e39f417885911ed652de0b985128b230bc4022803503ce00b467a8cf9098652147b2844507723da42b4857501c60fcc34990df0e5a1d7c3bf94271e8a164435c92ab294e3d9aa58c025004203cc05a948d1ed6130c7b29495889e3db2a46c40b29714ba6090803503ce0404012802d1dba063c0ca8ea71b2a3db408891d91cfa011417881eb1ed6517c7b281f11ed20fb486f875f274a497e266850883e303dc7fe41eb898652142278f64838f05047938e33004a071c9748e7d03d63b740c781951d4e36547b681f11ed64764a4683f307de3da47b2844524bd52360a79489808a521e01a81e729994d663af8138a3b30354073928b08963da20f8c14f0202144ca6581750eb63d6c3a882dd025107ae71981c725d239f40a08f2703d651a4a6480fb1ed203540a78045006a079c08083f321be1d5409482d905ba47647ad41eb9c6605040e392e91cfa4d646ca8f6d029e0114793803503ce04040b981711ed63d6c17b82dd02521d543c1948703e207ac2b48f45297a436c7b3548783ce029c05490df28360fcc7b28f69088a2b8a9acc02529214ba601081111d4e063c0c98edd1b2a0594a1e41c780fa0f8c1ff8409081610147b38f691ed63d940ad82f11cfa04440e394951d4d0bc62058f6b02b60ffc7b383e3020252dc17841c7806a079c01281111d4e064c6ca81a5016a37a42169488828338cc01a81e7004a00840e38e7d02223a9ca4681411dba0594a43935925d2064c6ca8f6d287a03cc0d280b5089652941ff8de9085a3da47b28f6729130374a2e535982ca00b49498f6509863dac2058512a5d338cc0e38e7d290e414c0a08edd02ca52340f38101004a008400c935927ea3d9406a8085200210247b38f6925d2038c2169488a90f33d467c815b02b23dac7ad9487289f139ca4e5053805a01240238f671e8a05241ff859307b9050601694b1038e39f4010801929a2414c7b4840902820212829c1c71cfa04447538e3320a63dac0b4840b289d414e073818f02ae040482954d19c66071c73e81111d4e063c0ab948d020201f403c80d529a23da4a278f6b20a7130c2a59052a89f071ca278e7ca9a3035403c807d02223a9c0c7815703ce04040788de900864fd4a67c4c32993144c7b5548d838e39f41f1948d1ece4d647b283ef1ed605a417ac4e50a15071e01682f51ece4d647b281c707de0fb47b594611ed152660b980fb28d1071e17a8f671c66053c022803503ce5264a6481c6a99b1c84946c7592995071e0a78045006a079c0808019005600b480081731dba532c3ad875f0ea2437c94681f905b2071c09254cb820204e2946c1731dba0ffc07380d91ed237a4237928ca93300ac7b5949903e9532608080d525e1531e03c943d01f636542198f68a93352642bb85691c660bd47b393591eca130c0a78045006a079c012801905b20b3497782fb0eaa1f4c86f83af01aa10b480080b502e2365406f8edca9334d647b28e33029e040401581f905b25262a62c0e31ed153060a7810100560e5426194bd25de0b640fc8569075a52dc3e654bd82021d3ca5bc75925510bd617a948d87ca4d647b242f59c66053c01a82f51ed64d647b2948d0a11523e2258f6ca91b0e54205804503ce04040108019099a04eca5d875b0ebe16143c487df21be0f1406a845d010a05cc76e85bb01be039c2b48d951ed20eac2169370a8734b3c1e45359805a4a4a17ac02b005a0bd4a5852d185b204a217ad2ab0eb61d440a793a325de15a416c81f885e3053c02281e7004a10242028f691eca4b7ca1c8d9483cf00ac10b8065291a39f40f38f5b044608ac7938f6f26b20ffc20584051ece3dac7b282f51c660bc416c81f90ad24e8a17ad48d1cfa079c7ad822b1ede4d641ff8f6708163dac26784051eca0e542048f6904463c9c10e8f4519ea33e417a831b1ec64b446f481ad291d4d660f38f5b04563dbc1118f27043a3d14a468e7d00ca)) (q (ReplayFast.packedGroup 6 0x3b74016810d021e138c2ba94951b2916460168013021a043c271880d1dba039c0848e7d02a21642829c3fd01092046047944889c70f8c1fa83e71ede138c7b345758066039c0a8857489c733d467c83ed07e63d942718f6a901b004c087810d004200b467a8cf902d620347b4881128d250f46ca905307ea0fb41f983e71ede3d947b58f6709c749bc2718692a0a7042c75381091cfa03b46f4808b0066035402281e720a63d9ca2487470e6205549f78f6aa0a7042c75381091cfa00cc02281e7020200b49f78f6b02aa1c843a1875919ef33b409d845d099a0f62408c07d27ce004a407c3af1b292036009880982d61f6e07d81d28e7710b4a3d47338e7602b2009c147002509660de8de904ab0364090c1a91db903262618f651eda0fe4a4081eb088a53146ca406387f611bc1ec401380263dbc0648f6b07ee018c71981e7020200b473e8045024209647b284c327ea4a2426684cf1ece05060a083fb04aa3da212cc1211cfa004c7b780c91ed60fdc0318e3302021ccc12c8edd25120fdc4048733008a1f6a404c733008a00d40f3810108023da407391888fb73db41fb803503ce00b4a4281eb088a36547b480df0a961cd686f880d0a0d1cce022803503ce040401684cd099e3d9c1fc83d902821174236873127ea3da43fa84fb290a10b42484259804a0964a5143afa93e3db212cc259024239f40098f6f01923dac0318e331ece0fe41fb81e7020200b42829485075e3da42d5c4451ed90ebe02283ae8a0b049c404850484b3048473e804500263dbc0648f6b07ee018c71981e702020094016825925561d6c3ac8751024e3db4a4f8d9525be3da42008445290915a6291852e84b30fdc01a81e7020200b403e80d501e603b495693f51b2a37a439e9485011210b405641219cfa01140098f6f01923dac1fb80631c6600d40f3810102423d9c26785691eca096406a91888ad303247b580131ede0fdc71994c11e4e15ac9d1425980263dbc0648f6b07ee018c71981e7005a09647b484011eda1114a4284ab076e141431c85690b56203a273c447016909660098f6f01923dac03182591c650ebe93f92de84b301141fb81e7004a3db4a4f8d95250e4b7a090ce7d004a048403e83fb07f23da47b2948b04b2095607382551db909660648f6b1c66130c02280131ede0fdc031803503ce00ac86f872d0eaa1e2497783af05b215a42b581f91e4d095606e8254824339f402280131ede03247b583f700c638cc09084cd09ce096476e44e7806a079c012802d031e06542608ea71b2a3db47b491d903d6152c39942598242133473e80131ede03247b583f700c638cc080802502761d8c408850509863d947b694a504b1048673e8121005a01140098f6f01923dac1fb80631c6600d40f3875f21be05061ec846d28523da406e8de8824339f403194ca8193004c7b784e71ed20fd40908edd01ce05047b383fd00c638cc01a81e7005a13741ec845d0e6a39f408881691d4e51a40648de90086478c676473581ce52222c8c1e7020215d602292f089cf05047b384c5805a51820a0c1411ed21314a298e7c898b009471981211dba05047b484c1080e018c0808021003200ac26280d5010a04e40ba875b1eb61d4409282d905ba07d479344c59c66004c7b783eb0092018ca4344c1832a36547b683a581ee4f7a0a0c1211dba05040b483a51cf9050671980350092004c7b783eb03ce018c0908edd01ce1cb43c490df0eaa0404012802b028251a42018f65072a522c1d585690ad60e947938e7d03f2044416c8ea7031e04921d2c04903ce004c7b783eb00c638cc01a80e72999050603e814085b7063c0e841418282050c73e414180263dbc1f58e3302423b74073803503ce0404a31412180c6004c7b78e33006a079c16d8f69024205047b3425983463a9a0a0c1a3035a3a9c6f480dd011e11849568747018104861fe8173254d02360888ea7006a079c04681a51bd20374956874719d9018e0098f6f1c6600ac0a6806302ae053c0ad81591dba39f47b58f5b0222045475381211b2a064c04582591eca4d4c7b3839502823da416dc4072931096620181438292143a0a0ccf519f210cca3e873d0fa20eac2b4856b1e4e07e417184e70a110486719814f1cfa05647ad815b1ed6055c76e8063029a004c7b78025004200aca1e83fd0806101c7b38f651ed20e54046949702421f6c3c483ab0ad215ac0fb8f268243510c1878f44811b11840de8de8802738cc010808d0026055c0ad8edd291a3daa009c12102823c9c71980131ed6102c289816902ea39f47ad82dd020202c6a498124802702340908e3303ce040401680b1024e1d3c3aa87370fa6050c21694951eca0fbc96683af07523d9c2b4801307fe436c2dd8f450b0a08120a1ce3302421644046802d01624e9c0f3810101aa03dca228f688163130c7b28f6d080a517a046ce33024216446ca808d01620b6c7b5815b074a0404093875503ce00b40a1825927ea5114a0d83e91ed23d947b3857507b216fc24b83b6874b079c08083e3081253149fa4143899a36540468121020238cc05882db1ed6056c093874f0eb20e94a348143027639f21d2c10102b6049c3aa859103ce00b406a944528363da47b285750b7e127c1db42db820200b4205926f1eca0b6c73e814f024e1d3c3ac814f29950b6e205859103ce) (q (ReplayFast.packedGroup 6 0x11cc407c0f109451e0e31484190c0e17b20b2c16522351d0636491c68e7f103c21a45ab854e4634840864089c70a8c31f42f587f60f6a178cced020e49ca14bc7430eb20304004813885230a5c2f1829084b315145ce4255883a183408b867f0ddd07c6304935e83d7413435285db0ddd079e43e90c0828705ac0979297021e14aa0a0c0f328d904863128596822f068c295411383d23c9a064c10327fd02360a792a08027004c041807f011a13348ec808d099a050408b8e7d021238cc01a81111d4e004c04181e7005a044c06485ab290a13ec7b4842d1eda07ac6ca80e326421cf43a087310ff2012424892db1ecd044e1f481131ecd03260a081171cfa042471981e7020203247b38049024209649fa4121822e39f40848e3302223a9c0c781208193023401680c90026020c26683dd041a004c041802d011a13341ee86b719ed032601681171cfa004c041808d099a0f742c28141021238cc0f38101046608e411f8f451e4e3d6c0eb82dd250204a2046c08d1ece044c0a081171cfa0424719803502223a9c009808303ce040401681431ed607c47b2825505e208b47a280470a0a0324a42872d085a3db489494b285e307c47b2825502863dac0468f670226050408b8e7d021238cc01a81111d4e004c04181e7005a3c9c17880c9290a10b47b6844f1b2a4c8439e87530e6250dc0238f5b04623d12178c1f11eca09540a18f6b011a3d9c0898141022e39f40848e330202141212ac1171cfa042471981111d4e004c03d80250326203a0f8c1171cfa05240a18f6b022e39f40848e3309862efa0e3c2dd160d050e04681431ecd044e08b8e7d002601fc04181131ede0fdc17a8f6a822700b408b8e7d022a044c2718f6900be05040848e3302223a9c009807b020200941198239047e3d147938f5b05ba050c7b585ab02521d5439f8783284e071c99083ef1b2a139c7b24143822e4d5473e408d822e39f4009807f010600b467a8cf9011a0fa41f283eb1ed63d947b7926f05e102360a081171cfa042471981111d4e004c01281431e8a08cc7b78255031e064c76e8d9503e202347b44255822e39f40848e33006a079c02481410026050c7a2822d1e4e08c47ad81111d4e50dc3aa825921bd050e0a18de9022e06f473e4143822e39f412a81171cfa0444753808f009205040848e33006a079c3988747289606fc7b14141822e39f40848e33002601fc041815b02863daa08bc01300fe020c08b84cd028205548ec4141822e004c04184cd00fe05048ecc50f1ed51eae19892e10f5540ae169811a99ef0f64a2c83dc901b04649514141822e133402280130106079c080802d099e3d9c1ec814108da3da41f9880d1d4e042c719803525e1131604484c4901b045c2678f67005a004c04184cd07b250a46f4845d028204049398cec822f045c4068edc8b57004c041802d098652142d58f64901b004c2c8c07f26cd131606b80ac8983182c2bf43af872a51e208bc04503ce04040168151075e3a9c08c8117021638cc01a84c11ed2039c271918889830ebc753810b1c660544080802509824e943ad8751024e33dc009807f0106533a1d7c101274a1d843c884c51bd20ebc7b4859108e6203267bd27f1ec92036009807b03ce0094069826328e63d8c1c18f5b046208dc7a28f270e77075c1004591875e3da4022815102024e943af84c51bd2004c04181e7005a49fc7b2803921be0f941f88f671ede11bc1ed85af25690ebe022815102024e943af83af0eb644a4009808303ce00b40738f6d0b223d94a2f8d950e760ed22c8c03907da437a1d7c01300f6079c012802d031e06447198d951eda043408783af016a3d9422580391ed2039c2c844c582024e943af8151008a004c03d81e7004a00b406c84c5031e06447198d951eda043408783af016a3d9422580391ed2164627190de898b0364815845d02024e943af87490eb644a40a88045002601ec04181e7005a44ac2628f6707b213747b5854b28363da47b28f6d088a128a262c08f00f6020c4088f69094610b4056948f1b29004e0f38101005a004c0848e7d008a203476e81510b223da48fe8de901b233dc7b5928d01ee365401984c51ece4a1c9d2875f21be0f948ec8f64a50f13345e744c58b223da467b84c51ed533de944880d1dba47f46f480d90b223da400981091cfa05440858ea7008a079c080802d250e3d9c7b692911eca00e41f7941b0e421d7c3a18cf6a5b711741ec52ab88ba33b2943c80d1dba47f46f480d90026042473e8151008a079c08092a90ebe506c9438f64a513203476e91fd1bd203642c88f690026042473e8151008a079c08083fb080e10047b38f6b1eca4aa4a0d875ea3fb16447b480f123fa3654a47923ca3fb004c2c88f69251a3dac9438f65021239f44068edd02a2042c753804503ce040401680df03224a240e8941b0ebe04ec95484cd23fa3d9a946c021003205bc2038084a5134a1c7b280390026042473e880d1dba054402281e70ef21dec398941b07c63dac0b79468a50f16447b4927f805a47669488f6c8b23203476e8013021239f4087810d03ce0404012802d09c615d46ca859100723d948ec80eb075d4766009880d1dba039c0848e7d02a2042c75381011bd247647b39273102147662c880391eca00b41fc83b50b2200e47b2810103ce004c0848e7d101a) (ReplayFast.packedGroup 6 0xe1471d4a03854e0a8c50155598e02070a4f5c9eb22a902c6081814f016155161ac9544aaaf0be493782fea9c30284a7054cba1d6532c9255555a8ca43caaa9c9eb23f51e763ce881caaa30ddc0f554b1854652c2aa7c37d06413ed67da86df1fc92ebe5d7873eaa9b0a7caa64a938a8e2a4aaa6cf750dbe3d8aaa5c7fb104d551e1519546aa933c5428455478c2e1902a52c041007e160a202d4a5080955161ba944ea33b12c48ce5543a772466a857c2a30c2e42baaa0c06900614d3e0c7934eaa7f107422c4149829212e408d553d8b5a10faa9dc3871d5d54e634182cf06de42d40c4912f030e4222a9bc6b922e954d69b3847eaa67059c874553184860a7ca6c552fa8aa02da519ca33053e2a3aa96c0a91b520d146d8552b84ae3cd2a94c361214d43ee1bc90faaa4f18bc2cb435386ae0d4c1658360aa4b522c7af55238ad60eaaa90c67f0a55547e0c98d86aa3b092ca8dc18b216909d6023804304e95466207883aaa2f188c41d5443848a0a9c8e69443233154562cf843eaa27013c028859c8f1f08043c7875eaa23020c10a550f94a20a7c557548ba9163dd2a86c5f125f9542e0ec8214aa1305e40cc5507a25a0742399c08b01be0644399550587020e1c7815503820a04929a7c10502ae4d3aa80c0350072132aa7fc7f50fa20eaaa7ec60b0b0153ee1cc92928b33166413954df8ab6537aa7cd04f02655136168944ca9ef09341248030a9eb0de490954ef848a53baa79c5c90a3953c62618f1aa9df12c40bd833f23661eea25ac4b50d2553b630d883ea8c700bc1d89462a9d7174419f44238c6e108c2f654e981260632a73c213064153961bc831ea8a310fca288ff490a7214c32054e381ce44aaa70c80d03190c36186926ea9bf1abc42a54dd854e0e322ccc1ff0b3110be2178640880b4b4c2bf84050769536e20c8458a00b181c802513d8d6a44f2a6cc0a90c02097aa6bc36f06a1535603f80790565534e07a80b4a9a339346d481951df1533e6ca8edd032a38caa66c23b0565532e0d98322a19b185486654c986ea092c1a950298d4e40a2a63ce3b1d56064c6cc4451888211442f6522586ea4892a62ceb11dd606446cf54c188221472a5ed455016952d607a80b8a967068c8ad54b18c2e18fa814c60b0afa40a42bf54a583e600c280cc36d20315266a4c8edca9470dcca2754999b2a06447535497881a17b2a41c0670ff21242562cee31c76063c7554a65958a520c53254959c863ac40c98d9ea92701441ea8030a91f0b3c8379161291b08c410a482b81ee51b22b7c5ef0b424c9c415856ea5e7084c979548b87063b8aa44c39f0bd93e167d083811f092b16153829f1589484e35b9212a1eb01f487a534987fe4d22a43c07901a5521607e82bc873f0e7c25f54838546282aa3ec147006151e634883490a554d269a485bd0af951ce8978030a717427c10a51998bea097a80ac57f0b06101480a9199271540a60f99028a8c7160c9a481f4a8c33e1471d84c31ef1517e3568bbea8bb0b2c9138189030e42241b9916120de1ae410782eb22e61d028d3d0850966469c43a53ed812602da871c83f109140f616593ed021640f487182faa7db0b2c98081f700fe08dc9f65451847e0ffc2df544f84964132a26c249041e078aa24c9c916de02a451f54458536197a86ac5fb21a9510e0c8838ca1ab0a7c86a90e489c7185c27154418c0a20e433c86e8a87f0a7c1219162a1f718c421f82130b3e43eaa1bcff5087e50d61ff83d88c3b18742d084e2a667188415187c92181025605b80952665409612182a1204a458c3ce886ea3d747ac87e8856a8530b0498251f18d9247c290ac6c9242900161f480048a0b056c282530387ca51723d5c1530f5545d63649174a2f301448bc501b8822406a840c3f7210116ae2f885aa89c717c4271512b820e44aa96ad09d260515d6083857485b7054416d466b847e4b522e3c5c70cd5434e25890d2a33b1a748ce4ff3845a3fca008c15500210596026816484ab14b412a541f82b250da408c0dd1021505e0709434a7ff0fc4a2153ef846652d2954c15525514f7e06e9440a4fb035c93e52cd87d24b32977c15525dd4b9610f92e4a537102c94d528981ea4a22281c2390a05471e1ff91c683f308e40fc41eb86b207aa94ec23925394f26202944ca5af05b496b48678c36219a98bc603262d49d606b9274a77f08d40fb4ee181ba3b82635c0e918d5213e0a7884e8b131aac2c4427f845e09fa41cc62710714e8e11d882ca6cf0244a1f535f82d64a5a9abc0ef283d13d602184f4a6a70fe49ab534181d64f228d6c3f92359415e1fc9056a08b00fc82252f58c6e034414c52e982f6146a970c62726814b6ea408596a5470d8c950c6b30e114a36253907aa22708ec8895289846a0af2937c16d24dd13061da84c107714a061f980e90e4149fe07b80b8a4e70fec23683de8a071014281526fa82e0bba008c4cf020e04ea002c049099e00440028003277d47be0fa91ef03ed47f610f856b23b3075c0f6409d81de034ca0f809c8187118406e873d0e721f2c3a183c5001a030a8e3c59307b5446e31b847e8d3f101434f41f98af207e2840c22b1edf05843984f6781ea51b27a2c0f708964a2a73ec0fb21e537a6223948099f303c40694c05847a3012050c0a1013e17b2273c0f709cd33de1cb9290973b))))) (q (q (q (ReplayFast.packedGroup 6 0x2ea45acc4b1267918763be85ef0cf2216c35285470c3a2f5c5638bb7091242bc8aa461d8a8e1df42f7867910b6456443588630ff6430c5ac9155152a18745d88c1d86fa441a5acca9f172e1224aa3495592aa2d64601c54118112d669b185f722b221ac3fd85411562551c2a38489174d25562a08c0c8efb307c3538a5d0bfe1df46108bcd12aa300c258930d0a8e2eb24aac6a70efa1504610477d8d4e1df455e8369183e27a452e90b9039630423bec6a70efa2d644a989552ca6590c60e88630c32401ca2e908517d11df63538c1f179a21c43538367183e1a5455e837924921a9c55e82d90cfe19f433d8679183a539c10982eb05c63d2c3be8f30acab18ac802565386da406417594e6aca3115c29b54e78d0219e4a7348718c42091c1b588712405593e02480470b15492692490a8ac9b072c8e2564b8c0e55f2b24c1cb1311591e8369202ac8b13842845643983e590634a86d0a6bb473414f935c983f1a9c3528c1ea727187c379528da51a211a98ac86b0ff6138a2d4d3930b5115c680693150ae158fe1fe83dcac7b03e415e542588125092b1dc61f234d406e30080a9203558e615390ccac6f120c81d563586d24ccab19c1cb0aa158c62988454ac5f009c015818cac5b034423f562b8cb6197c3028710a5871d743c692c2ac53022405f512d8806010402580ef22250b6e06c82db225a5062b13cf871c7a130c7bd56259e163c742618e26ac4705ac8104f99870a3e62b10c419092e1152b0fc0b727da09441aa476b8c8e515238fc71f0ed60602b0ec607244e1a3c885957ca1b3125c31490d8ac37092c8e55619896643b2b0bd3d522fd57b60bd93648efb08643be55c98ac25722a76c6bf29d955f6364957cab331b0cacc552387e2548aa31c60b28c5108e3638422a00b1b1c80240c387ce030aa7bc60329ed1a7635695ec8ae31a742b8458b8d56162aab1c6072ac554e62f39538a1431a7485054418e165102978c04725e158562fc873eac27101c2515611890211628c1c6a52305583e2cf9606ac1b425442244d58092011426a54a58c12529239fc3a70e7d582e2d68580ac1301e42514baf881e2eba39fc4830e7d581e30a84890c7958160479270ac070e8c2cf9184a4f3040c93c5601848e0cea866c5f3219944d689a86ceabff0e5c1db4b1f835e2c7aafec62908fd57ee2448640abf3122c2f98640abef184c31e54f78c4a53da2bec6250b5a15f4222865aa3eb18a48fa55f58fc60f1aa8cc5fd2a3157ce3608621048e20ea375c6a50dd52b5e2458ad6a9e7440443e87bb103612cca79907a8efb075c3be81eeabe329440bd897eabdf12242a655ed8c3e41eaaf5c3bf08cd0ec6305909300620ec422a55e98a5e5542202c6a70809571620c95c484bb090c150825ca63318c498c55e7a29a1074296867f037214aa2cbc6250d6a16b42cb55e5a0da4562adec6252b79578e2f886cea6030b2c17f810b2601578612b8dc2abbf013402581c2abbb19e441c55db8c0a1a8c96d55bd8c0656f2aecc4090945575e12395baa1fb091491790fd067557561ac904d0bb6404a8d4d1a9108d574e31095d1908e129c84255cf8d4a0d648fc55cd8c264212ae5c0a1031957262b185b51aad549e35b9526ab8f45cc27b55c58c52125ca9a935308a9560620e852d0a5551163069580887702a41d385fb10621fa43cc90a1087653642cf84812889570e35c94f8ab83063c732526586d618841239264ab7f17ac14a55bd8b5a1962addc623081e20faa8bc4132a2d56e6359913ea0a3414443b55b78c0615f2adac3b10741162e30c858aab67140c1d055b1a0324d2c10a4aed845e0ada56fcaed15bd49de1689276a6274c4c1de84010cb52c56351857e95db2c542428aecab5f02dc9f680970a5556b615382890f2a5362ad5c2890f2956a66df86df1b81569e302870b0dcd566e3008367048a566a202d4a5080956968038794ab47063c72555a18e9202faacfd2b309ed567601f803d05fd566e30f840f24cd5666352929eab2f094c2f65595aa863e52ac9c5371f8156462a08710ab1f0da491d558d816e4fb412890b4a5b7189496d50e18dd64384377558b8b5a481a96dc5ad25b615f2a05c0d10521460638a86052815295e35291809407280c52b829f156d56263888fc0ab0f03cc960558586fa3eaaac1c18b244d560629686eeaaff18aca1154738c52125c32d45c78d7a171a92ec60d06de0b3c20e951b031614b4128824f0a5614fc34284bb097a4974a39555b831654a28e1d1c3108d508e87794230a5554d624b953529b54c7e11682149c5b0b3c1b6957d225e4222715c37920952d5eaad8e2490ab38b436f8e2a8cef18343528359059e1ae48b0836f20d2429c027934b22ea529481e45cf857e0cea2e3c5c70cee21548808877263d171e2e785c695771b7c74e4a7b95762d5c1b48a7aaafb18ac863557b9f7a3ebc2618e50a8bb5174a5155798112035c05755778806144a55dc36706ca2aeaabac22f056553b62ad841329d955ce3628635218d55c60918fa526f6399aab7cf211cce06546e1556d8d4a4532ab5c49d077155a61be92a0aacf1acc1be913eaacb0d2c2f654f78b5a196aa11c4bb097a53dc2f6525d80ee010401d807128464972a6dc607092e536a12cc54704b1558e24b95618832115aaafc401077955760bd9552aab7) (ReplayFast.packedGroup 6 0x9de35689d684cf41b4860419b84ee29a408e827717b21df42fb92fd04ce09dc21d8b910c0e2f6435288632186131c1d1819b181e45545dc8497083258c20cdc4c710da1dc439388690fae099c13b843b17220bac5ec8695083a27d4264854f23a20e8c5c8860708ae02940cd84c30aa1153e0c7853d17f214e627d9244899309dc29c843b172219fc4fa841d2066131c1d1886d0ee21c9c43487d704ce181c17586950992115c05281cb033113265ec84810896153c29e8bf90a1213ec25784c9032a35ea2a7c1970986153a29cc863218609dc2b68539181d15b60bc91fb17b114e60bc84c70746218c55f826704ee10ec5c8860705d61a9433c841d03162d944fa8245067e0d8c388835f03963bf48ee92c1033a412a263c2770d2a2f64175811d10d21f5c2638bf910d620c43be85f70ada167c43190c308762e4413386a50e2243645dc91550a7a303a21dc27717b21df41d382eb023a17dc34a91cf234a303c43588690fd21f5c39f84c7177214e45fc42eb8efa0474af282eb08762d522b8ca9f2ca62f4221dc5710b3210ec08e85710d0219e41b7912f1796252455c8f4b28ba2f9a21dc43b17fd16661b4920488770bac5aa89e5179604743be915910d61fa42cc82770bee099c3528695074e1c4421d8a588b332e0c08e859910ea1c8cb20459984ce181c33e841d2afa15c455c958f0d5a14f45f3457184ee306a21dc43b01522fb2265c36722b2218c8038abf07a3430437b85cb07a10bae08e82770efa17dc34a8c1b17960d9c52c90fd0cde47ca13bc27726c60bac08e82770a8215144ee964d17c10bae13b8541178909de13b811d0efa17dc34a86cf10c6430cb0c82eb0a8a2efa175c69516b109de2a3811d0efa2e5c5d4915910da1c9c2a289bd174213ecb19411d8d4a04746188bd71832151c2a0854513e630345fb8bb7039613ec4f5411d8d4a15c456383690d4a18745b1877d17ae0bac2b88ac70c4209dc6068599176e099c33e867b09961e0c1278251083212c44b5896f0d2a1a0433f854318322fdc27d86ad20f64a3443b81790fae200c26384c9216613441d1811d026e0efc08d923e8b331af42ac859888c716ec32f42778a7e1a942b88ac70c420bac35e8bd704ce1df42ac8679176e14f460c8bf714ce13ec35684af0d3a17ec43c887710761e8c40184d1077e0f0c2318c2904ee18948ef44c7895e131a265c77d0d4a2e3c2fc8bd7074e0bac4b6896904ce18e42ac86950b52132c606461d8d4a15c45638bd7183227cc0e591c917ee1e940bd853d181915c6352857116c61bc41b3871106f2257a263c4fb098d16a65c786bd183214fc5db861f09062eba2b8c6a505d6099c3be86950d0218742b89583181915c65eb8b8f12da25a431c84cb882212c42fc83a70d7a15642b8900d233a206440b88310fd220ec3eb90a1087210d430c84cb044a0fd4071815b0b51187612582670c560bac35e86a517ae1df42ac867d0cf61e0c8028bb7181a187c2ccc41322aa206453385fb10750bae352824114ce09145b186810cf21874175859906c60d5c0d9904a8b331a945338243158e09145b182410b9617442cc8c0d17ae12c4340836d06ae05e428e881b10f6430230ec6a514ce090c563824520322d8a2ccc2410d4a1664a8d8b628b331a941228a6684cf166430e8bd30c26099c5e286a517ae1df42fb86950a7a517c8de46a786ce2d522ccc6a50daa30642cc86a7176e122448c887b0e4e154c0e589f28d4f1a9436a8c190d4e18742cc853917ee573443d87270a7a14fc5fb8bb709f657ba36ac77d22b218742cc861310c6401c87890c10de61ab436a8bef06d2307c55446d58a7a1a9e30e85990c261df42f782670d4a303497e8863200e4304133861d21e2301c133861d183e0da455845998efa1a9461685f704ce302430e92fd10c6401c2cc8bb322fa14f45f9459984ce14fc60442678c3a1df413385f70b322f4c7a5909b17e6150c5d945998b321874133877d0bee1a543308bbf2136150c5cb45998c3a099c30986d510ea1df42cc86f910791666133861d0c261b5443a90c106c646d43558f4b0df20da43408679225e16645f7896316ba51745604599983e150c55442678c3a1af43be85590d4a2f5c6168c190bde184c2cc8bb7082612248aa91a71032206c5fb87ef0ff620ec43d84672c0e099c87883bf0b3e2b1c98c8c288b3318743528c2d0efa1bc438685150d4e16642da8c290b4214c47f845998c5e18743528c2d0c261df42f78bd709621a0433c859914ce5454847884b1092425414491fb16c605e49134599985a184c563917b06d2430443c88750f461fec84a94b10a2e167c2e885989e971ab48da4f3186d6430248cc61d0d4a42ec87883691852307c563483d8bee426c8ac8bb31232245c59d886b10c6184c3d19007210a2e84a2e9161152a07fc51c8369107930ae30990c09843122497e88652075255689a90a08c3b18744aa8a68983f1a9c60f49558d4a1874618877d185e2554564915910d61fec35393271856307e1bc945129cd255630e8c2f0d4a30c43be85ef17b21c3c34a82630c2e0a8c60d92fd210621ac2cf85a10ff630acaa384891772481c5fc8509056a216e27d8f868c3b1df435286950cf21c5c42d89550a8e18745d98bd3185a12c42fb933c8c3b151c3be86a50d2a17bc30e8bcb1832)) (q (ReplayFast.packedGroup 6 0x19be60d825916aa19bc2e285c106ce1bd443188608cdf306c12c8b5506ce306c35386191826188455c866f182a54f4608869717711a9e60d825916aa2ebc2e9466f983609645aa85f10c26296412283670ba71ecc2e986692045174e83d86630f650ce6883821484830ce43378c1510f621443dd825916aa174c60d861306ce42a419d9601182609042e290fb157119ce5d4917d17cd174e19c87bb04b22d5452c824506821504563433984b22d543cd83390cde2f5c3398c150d821a9c60d85471752150430a85d317fd1a9e3cd82590d4d2f5e60a85f514b12ebe1228a588f3729643378c1504b22d543e3879b0f76510c4f24ac793ca05ec5ff4861a4062f2a337ca5910c229643dd825916aa21ec5638ab906ca5804337958f2ace306a563c7bb04b22d5443d920118360d9c8e693050cde41ec30f8ba913ca05ec29f8bfe90c321ec436886118361c2c60c922f1795174e20985d290c309645aa836713d51e8640d887b103a440421d42d5847207da139c2d5049e0d5a12cc27304b2492a139c36f04e50a4ea2a917e84e7218452c8ab9053e09641498ac718320d644f2827324d242d4a6692c104a23aa476f8ffd0322365a139c861158e30641ac8b1713ca2ae43d08c1b0c42296414f824304b20a4c4a58949059e42d48378251049e2f9c356958f10f21e643d1943f29b209cc6088b8303fe1a8ca31947d063d2b1e55c87a11836296414f82930d961c443be8f770526096476089e506a606441288a95a2fe36ca3d0c86114b215045ff87a106b22b1a3d0c54117fe1afc1bb8ab914b20a7c12182930f420cac9348547299a2ea467d83890f8a545c2ff85f518324b8460a47a18a822ffc1bb8ab914b20a7c1218293059e41bc2a386b317ce2ea4190862303fe09cc3d090952c31218612c90a68efb1884872877d0f82198c97f44cb8822132a12cca95175e306c1bb8baf18361acc52c825918322ebc60d8839182a0a9c4f2829317ae21840f58f751ece16dc81094b290c3096460c860d14b22ebc60d8839182a0a9c14986c91296252460f8861269634647b186d7101a0ad48499572983f2f2c52c825918322ebc60d8839182a0a9c4f2829306b21b7c58b93af2146048c15a8e3497af296412c8c19175e306c41c8c15054e27941498b8327da2f5c0548da31b2e1b7c5f6d0a3056909665d78c1b02f2296442188632186146428d84b3082609625ebc9e5052629645c193ed2a592ee68d889ea975f0a4c4f58875212a05e44b749eba176430437b90f1175218843568c13157242f45f3496da186401c28d85190b9219b483d44cb8a3648847fc429393d62ebc1b084cb15720b3c1498c1b2b062ffc4a49539249605e412583630d9225b45f386ad09662ee440d887b272643c45d48c1304264bd25dcc51d298210342098b83175218348e5496d975e132c55c82cf0526306c925818906c6252c4a4814b0d7245848378543242607fc105820f1752304c19b91730c3e1aac0ba86f309ee21e41df896c975f132c55c82cf0526306cac18bff13d629644a5894928ba0d645f38c190d5a12cc2b6886310850a4e2658ab9059e296414995452b062b1c5ff42938d66132c55c863524020b3c4f5824b06c60d8497086d90dba2ebc19083292a660a4a5d7cc15162e1acc52c934d04264054609856f18212b1e60c854517ce210c43190c32c322b1a30dc61b20b527ae4f584cb86c629641318369053e306c16786b3175e132c1a881a303662794191832924d24074aba946d299d132e5d7836114b22ebc58b83691836151c5d4854117fe0a7c1b192e1182a15145f384cb0db21a8c8838c11182616843cb44cb94b24b8460a85f50826188c35f82432c3220643cc87fb0996545c12d8c110ab607945dc910718252ee636e91db0c7d2ebe52c89492a720da460d811d261612b42a08bff0a8e2ea420986bf04862ee41ac8c190bfe145c40c881b175e545a5dcc9492a720da460d811d261612b41b1894b0a822ffc2a38ba90826188c35982cf04c629649a5834f06a2176c1288179030e06cc81e93010a3a00c4194938b213e20641cc91ef0ff6167c2d6908f18292ebe332919696c71aa435595db18252b1e2a38ba89583024c0184a9583162ffa4f5d019157125be8fd8bca896b1b1c25a41e7a202079a4b6c8370b1525a623d829092bf306c27d8bf89233047401f803d05f920f608e9556880b10a420e84048f4b151c599477da31a309c87244cb8ab2132a39fc6c12bad1b560ed82528d4b17ac22a467b9ef615ac796461da8aa3ff22fcc0ef050255d22d4c18b206515c60c394928adb430c8db44a7a2aa129c9c944cb8bf6411a175c6130c422a720cdc0f50571047608e877d0336132c17544c982f6422a175c571099204740cd877d22b2218c80390f121861a04175856d244e560c0bc91fb180d15b687885991581132608e819b0efa456443190070992166454f44c9823a066c3be915910c6401c87882630ad90baeb29811d05d6066c3be84c922b2218c80390c30b32072c8dc8aa90a8614f454a9155156115c608e82eb03361df4264915910c6430c59f81cb23722d242a18b3b22aa14f45a7456d8ae22cfa2a7c863157e401c21d44c9823a066c3be915910c6401c2fb86950992277429f89bd22fa14f44eb44c9a1361984263c9bd0a86275a21dc36707a1) (q (ReplayFast.packedGroup 6 0x176c2f186588b1718ac8384535880e144a1cdc407222907ae87888350b15030e44b80c306de432c0b68175014e458411886b9059e44bc0a583570a6a0524128882881870dbc865889702ea05c405391610d720b3c897853d029606240c388290a8a0e6c0619173041e07ac38881e50a623f4c79083692c9107ae8b080a703121ae4167836f225e030c8b981d9041e432c118814b112e05d40c388292b620e6c0b88079065607fca66946d03d61e7c4c481e5039615c436f86e19daa3b8c12b8d868ae33b5c6c482571dc9030e35c814b112e02041b790cb02ea4584167912f014e06240c38829046256c40b883352a72494427b854322d20a3ca4783610dc215c4371957d018520a635c82112926571a1cdc36f2196225c19a9161046256c42a2839b0d960d821cdd16106de432c11895b1030e062444b816d02ea05c419a8079014e54e419586b9059e44bc29e814b0d9220a4a3681eb114a083c8b9803124a213dc37085710dc60e6c71680c38b6e030a452d4cd116a24ec7728e3d114a366a49dc29f159122d636f88b5053e262453a8aa322b6048c5ab48b59dc638ec6cc88a5832a27d2414c7111051225e35c836f059e14f48b090cb04620cdc053912f2b9e04748fc9537216a0ba416c814b0a8a068c29887110186399c74c8f67162a02c2428cf211fda152c7f540c381863e22414cbdb164a14c4ab889f68187030c7e94535a44e09cc10a450d86c20d42147c02f04220f6a061c3851e41029e167836f0a7a29842a280a71286052c909893b0d5618645c189410a1a22d2053cb8302960dbc1678a61242615144288179014e225c45288a7105243c2053c14b0a7a00ec5308b8317524584061803d0a620a0413184cd1d32399c6e18e0903d6213c05390392c51030e5d48bb302960dbc1678a612426007403b907307b62e0c13180710076010429e9161099a2ebc1478bb90a6a12947ef8dc31fc63fac7048b6301864f7a5dcc4a925d92ebe5308baf10a12ece53088510c562ebe0db907097532e0c5c5c5450e212c5658a8dc297070dbc530901900e64584865823106b20cda5b1c03b007e3d0caf08f8894c30dbc865832b22c215140ff81eb14c225c25afc1950721298646c879f8c420da414f879f22712146038836f21960b3c0a59227258221424fcc29f054e234a428c071002e150c5af41eb8a8a14f40f58a6914a61ae4167836f225e458445c95392a6e494485a84ad02f2062428c91731036084443d90f114c107ae29e81eb10a229320f5c6b90cfe052c1b790cb22c208c408e833702ea13dc0b893b9059e44bc93490490a7a29a40f5898103963c1c1b48f210a621a8c3719353203258944fe41eb94d21c54388860503d626022b8d16106de432c118814b0d7219fc36c84f7214e4d2cad881890ae107ae0e5916106de432c11886b9059e44bc5b181eb0dbe4854039959d066d07ae8b0836f219608c435c82cf225e331c37781eb1e064944893934d066e0da471280732a6e42d40c49173289a27e409189fc96c71b5c36c8ef896bf034c0e14b559e061b7c7774b17a4ee40da58acf21032a064473392971d992b1e6de8ec703263982561c1cb26652ae601f947094c7462c06049ef870a3eb24f5c05120a51a7607a80fd25b9096634e82590a7a302234ecbd30d3a30b4b2389ee8d3b2f4c5f982591812079434e852d171627bc43d87272c6e27aa34ec1e517e6485c284869d0e2a3fb252cc715229927be34e8c2f17e60964604917d13d714fc5d9469d980609664f7869d185e096443a887d212a1ca44f5817902f62d7c5318ab906d2296255cc1e512ba29669258ac293d747ec5e949e5a4d24b0234ec9ef03ca151434e8bf32186208490b963284b30964878836306ce0da46118b5f15860b3c4add24b049618c4109921303620a624a5c87510a71ed43f5c36728511caea1d872b287d1ee635f930d0ce2545a3cdc4b329bd1a762a2854717e658645d94673abea019a337c6210ba5186e14f8f76867f05e4ae8433d832a368a12cd0c10dee42a485d86210d5a308c5d98ac3217a2fca120c5f30c2e0a8442994d883cb2b1c5e5885117fe2ebc60d825916aa07943348a59260a440429e853f10fa19ca0f2c25916aa2ebc60d885117fe19bc60c81e50482453420e852d0c1a1b1c4a589490e2a2964122853d0a7e2f9c5d486ad12de1a7415f887910ea20dc3da833f02f240cc342833d224a0cac439957f15710cf635681ff0df6186c5dc8ab8848321445ff81e50cde30642968baf183609645aa867f023a40cc58b817905820cf4880887d13d507960f28241162d07964f2825916aa2964122866f1832307c60a860517062ebc60d94290f7244043cc887d12b642a40f281e91826304421cc5ad162909064f28b830cde306460f8c150c0a2f2c52c825916aa09145d78c1b04820e8c1d38c1116c64b4c8c281e50b5a256c60987950c324bfa120c9e5048221445ff8a59015218043f5879b0871307e5d78c1b0c262e0c4f2825916aa296412295ac97af0fec1ee4bb98426304a30dc6af0c3519be3378baf90a24d8a563c85117fe09645aa83670a82306a4b7c4af0d5a171a430c211071d101625d84bd0bb21012428c25916aa27940bd8241103625ba3d9c4b1237514761b386ad096605ec28e94f329d51e6e207853f17511a9e2b185610b75) (ReplayFast.packedGroup 6 0x336604c8d1f0b463aa49e58c152786065406f80330d0644b43ee80410d1a158c2a58d0d045632bc66a8d3d00924ab4396873d0ea2336427d8f6f272a31a40378083112e0a3427b8ceb17dd336604681b3192d33568938d1e995f02640ca8d1f0b463aa406f940d21fa022c01985610aca4ab439e919d0159305604c80df006644b468f85a31d5215842b2939507764d4c040842d252e50340458191015a1cf460a92ad1a7e152c69e4c1594b608ac9f245a39a3e4eb42d14bf3847e317a5d9d3cd199a3354267830f1919229661f93cd1889168e68f85610aca175c2d185e51149296e11582251a1a4f3466c45a38132347c5f985a301ce351a2d1ca5b1aa6432c2b08d1f0d1a2ecc9a9809927ee2fcc52d87dd27321a0c6a68c831a8200d40249081195e044427b8c150b4542062b08d1f17664d4c6a08049190600d46a68bf31a8e432c04c93f7273245a497192ad2102087c688830f19dd168e2b0856313a6168c4e851699936305489550cb9a3e2ecc9ca807d013251b439accaf031e320a2d1c5a30e692ece8b4929722d204d45d982e91a59429602690a49767296c68f8bf30bba175c5d990cb0cb52ece8d88099225a347c5f98a5b0fba32bc6a38d531a2234b45d9822b05e645fc66f8091056a00dc636826300863d0a865d17f004a432a8d8c13522d3445468f516181ca037c6214ce98092011c6745135982a3502896c15f02ba343a880c217213a33327efd507283131d60739408983332c46a48c9d1832538a146c6830d1e158c2b38215051a0c8a60ccd4f2826350a5d9cbb304b12eb632a87169707414c9fd4a5f8dbe1c5a04ccd1f226a026252dcb831a3d02665d68d1f0ac2159462d94af275a44042b28cc30132038c61e856127a6331a4a0c36716b902668b09053013232dc0238cc919860fd465a8225006e25043978791196e3324112856126a638d49354941a6e633140aa94048133332466183f518ea45a461e80e3128202640ac815b197644b46624099a2c232d48298cb7008e33241128037008215842b2872d2252026464f919d264102668298cb70096159c2b28099112e00c4645810125e125068b48cc922c217742b085d70ac6250432d8c1914b63f7c52f519d885a0eea8cbd0530d061a3c194516f836a0ca28b4d23d089e331a8b0d3ad162a44062ee85d71282196c12c5049847e412258ec5670aca012c04880310d1a1a3c0d2819f02352c662b18b1d1631352e2ee85610bae158c2da8c290cb92eb668f8bad2202352a89ad2bd272935ee0a792789a97158c22e9057198211846bd4bad975a347c9d68d1f017617742f291271a95448e32b93bca1fb15849a98d3c9edf15842b283bb1a8e10b422784c518991d2e3c8874a8b7315842b185b89e1b0fa47b74d7ba75a330a2dcc6530b71352e23f89bc982b35342678c9a975b347c87e8c15175a4f746634bad808602ec2ee85e50ac2159461e80331822035c9b98cc7197e331475491271af63c34661847f19820eeca578cbb08c210b466481611759305687e8d1f224630549ca807d27cd2d8e6ab8b631a95305668f80bb0bca179c05180410d061a3434786890cfa44d408d9177182a44e603581d2a26b02ec020804d22dd449e2b09352a247347c07981d3222b02049ca4bf38ac215942008bf2a203158468f8565257a0ee2560c5610aca024c22791d7293d04460268111158143f60d18cbf198e148c87e4bad8ac2158c5d88bad0b42168c88c50fd999643ee36f8530a1cf042c865d395010204ba85cc5651a3e15841dd40aba4f602aa85ac6830d1a013402884f6a13f012c8f64d3b8caa4b2a68fcd3b1a3e427a857c16f1a73101c28841858ece061268fc5411a76347c2988d38a14b0424844509f8e22347e69c86df1a3d426e341868d0a9206f427b508b85b21f9a838c64f0b6941b6225927ea0b74f547fe47a780961e9a5ebc5630aca2f5a560c5670aca00ec5605053845e0a0484e504781160384055503b8182120c0e85015820a405281bc35706b5408e048917ea02b055c0924ff18f9242a27f5c0d901ca31827f1c2330f3d3f7e2d082589c5b012c027829892b338b402785dd0bce0dcc4ac8e2c9e87478ca0c4e2d8d1e38b23d3c03d0ace159404c810b00610abe3d382ae9dbf323c64e8587192933ae6758d3c9c6b38d466047dd8fba0fdc1fa8d448fbb1f746a74ea98ac215949c74ceb9a92161c6754e9982e2415271accb70b0e3322716cd51244d382636f83609b2f08eca424d7b85d24dea671cd571a7615ac6714d51830e0624844435583720d52692d4671ff93416341868f0ac2158c205945b0d4e01fc11991230a2133ee2058c2898233044618c195032231ca617c5dd0bae196432e8d15185b08fc3cf4c29847a1a9a613d2c12711308e6248d1f0866349260fd39103c9306e6a88c86983330f465c8257196930562b3856500e25502609c233042930468738c749813102c3534c0380fa01ec3534bff9a02337c12b8c5097e7111c1db4be78d061a3c2b18567064609fc9364bcba78a32fa5dcc2dd19b92ece9dd8d52975f338c682825718a92ea6119909c970715842b294ae96c718ec6824b57a7e232fa58ac5610ace4efa4a0ccc9280e32e249dc321034e0c9245accdf0ad634e2452c4590775225e0889410905317742f390a521391e7e20486a68dc7)))) (q (q (ReplayFast.packedGroup 6 0x3740748c5b197206d48cb47e19e8a331a3eec091001e00941d28cc68357330c06e936718b505fe01d85670aca427a007c17f001e038406b8c61012206b465c400f97ce05fc06b809101aa003c82992c118b5017e26180c8801f2f9c3ee85b9129e071c5eb817f01ae024402d805f00ba035404c81ab1706331465b8e3519820e5426783c929761f84007943097072e0c9fd8c70970708ec2ee85e70caa2c7c15d41ab82fe035c04886830d1e322c0d58c58838f1a0c34681c709ed06ae0d58328929f05fc4a780e30122330c070934719fd253e06a90f3080e05fc07080d70122035462d8cb908e612a432a8cca8fbb05fc07080d701c602446618c69170633fa0bfc17f1896024461e8883035a30d406e8c4d17ae071e1fd939e82ff024461e817f035a30d20bfc17f1872024461e80d501ba036c6268c430fba074c61b868f0cfa02040b88173273e2c5462282fd038e30fa3eec0db1886024461e84cf268e313a0bfc091187a05ac06a81d28123017c04c80df01b21f7404893d7186a16e48298c53188205fc62583950b0e300461c81b71876041c4a78c1907924b3c9d24c1982fe312c26684cf215e313a4a7c09101be300461c805f27ae036461a87dd20a631042dc8c5302fe312c2c3894f01320e5402580d5186e30542678c4f080e216260ad439109d253e04c85610ac600fc4a7856b187d300604880df01b206f461a40918fba02448118c74977319546cb4bb383ae0174a18409181b2024404c87dd0b7231bc2b38561277e31742b581e5039227a2452c46d177121668898be682ff11bc5dc409181221a0c08887dd0d1e414c8b74091809600ec04890890fba414c2dc85670ac24efc02980d50d1e229423980d304c621645d98bb9028e040404c85e50d1a158c6448c8d191e325476f83a503ae0e549728b5d0a5605fc3c54bb98ac6159417a4bb38fba024406a847301a6098c452804b0076422408090530b72159c2b093bf00b6017464e8cf1196233848528c85031e355c32a8bb3024a1d3c39b873a9767159c2b093bf27464e0a0bfc099007215842b181d70ad61c6c0bf8c008b7310242dc48a58fba0244025803b2112159c2b093bf02020e944524ac1872a0f1252dc05b027122963ee905300b6017406a8cdf19de075c23980d304c61e3e3c781388fbb03940738feb22c233fc04883a51a01168e2b0856320e1125632784a887770f9c86f42db87d6437a04ccd1f26e6347c2b08565295e347c2d185610aca4f4c1dd82db092a0eec04c82251772085c11488a500ba0c3c3ee48a58ac2159c0fb8cce8fbb158c2b3821504c6414c3ee8c77187e323462e9629112f40e4a0047dd8ac2159c0fb42db842e15842b381f71999026624a83bb1772347c2d18ea901324f2c64282db27520b9c69842db80ba026468f8ccd220233841318221061e340c64e9053280231bc3af82db0e9232c4b148ac118a512561dd8bb91a3e168c75480990ac215949e993cd02da4d4c6669297061e12543ee93cb18a6336460c47dda79a3334187805d044a296c61f8bb3191a32842a58191225512566a7822519b90eee5dc8d1f0b463aa43ee80990ac2159424a8d4507764f4c0b68c4f252e32b42ba92b319310eee24a8cd51a7e225c04c8d1f0b463aa46a280e71a9e15842b293f7190200d495687790776113c6558c4e912f347c2b0935317720cac68688a5092a313c04c8d1f0b463aa46a280e70fba33a485c842d272a225c65685752102326439e873125664fda44bcd1f0b463aa43ee84951a1a313c5dc832b114a33a485c842d013207149c88d4501ce020494b93f727861cb40ca91290ea202b4004812505b238249e244959a3e168c75480991ede026424a8bb91a3e168c75487dd19aa33a4687815f0ac2159444b80350e5a44a41dd8d1f0b463aa404c854b02be10b42278c4d032a32bc26281b718d1225e04c84950a962ee468f85a31d521f7466a8ce902be0cac2b0856527864f4c0b683bb182a2294626842d0ff31cb48949080892b347c2b08565233a347c2d18ea901323dbc2d18d1f1d521f745dc8d0f19aa225c674809902be0cac86590e7114a34f4396806722521fe4840849518fa4f6465444959d52315c0b69395182a4a5c03e8083092a18e431d82bd1945315e63f8c7308c206dc62b4d3d99d202640af832b114a019c3fc8d3ca1cf4f7468f50cb8b46347c75487dd1772343c66a889719d202640af85610aca00d403387310ff21de465593d31a7b347c7548c4d1896125423086390c7630d462180ef04760af2655c099032a074244bcce90132057c1958d1f1d5201042b08565272a0eec0378081089e4f5c452872d00ce44a43fc84911a7a31348408c151956065405684c5000e31a42678897192d42060c8947a914b00d401b8033114a30da674cce9061e4e827b7c0d518ea4f5c048949e9a1f347c2b093530132347c2d18ea91a92039c9e5815f0fba350c0248d0d18a600cc66c93c09a1b347c9ee85a29773347c2d18bb901323aa42b085650776113c6278c4d19d7152c0f24cd98132347c0ca8191190a439c6584c1598fe4a5c6554bb983ca02648968d1f0b463aa43ee8561279630549e18cd91a1e2ee49a98d3e977308ac04c819501be00cc68f8049255a1cf4019872d0ea215842b38565272a0eec041842d015a002409281f71771) (ReplayFast.packedGroup 6 0x24cc49f87b707ae1e6a00ec66f15da007403b872b0e161ac43f2854707b11f962a2866e8e57307433746cd80ea01cc19b866f0d9a1b642118019003a01d435982cf06e20c8c190909d205a13ac2a084be8d9b01d403983370cde108c00d86b3241a0b3c1b8862d26591b2e32e885d0bd91af601e803b1d3519be053894d114e072c039807103a619bc21188df1176450414f8edd0dbe3b8a34acee70dbe3baa337c0a71176108c46f807300e200f401d803f22820a7c71e8d9b114e074c0ca85708c7f58543f291548bf70474985436b814e25c21a1c6050c4e1962053c34318d209641b48c2b014e2bb44a98c6910f21e641b58903117250fc4768359129d0dae1a1825918d20a8c0538aed12a6108c0388075057600fc02085ef10f21feca58867b10fa1ca443a87b50f3215641b48247287657cc476894f11721b7412f944306d5174e0c98eac814f029c4b544e385ba3672218c2c124c90dae206803b00821b7c22d8889086225521a1c34318d222e41b48243014e0dacac7887910ea21f43cc87b50e5225ac576895311da253c1ac889f120643548e6436b814e25ac355860515da1b0c1a18c6906d222e412186210846005c00d895312c623b42fd85630c4a253c1ac890304a6525c93343439172108c8a08c69053e0da41218621014e1af401f836b0d5625ac3618aed0c0a254c4b185fb0e5607a42b18625107e240c7938f29081a0d0c2f6436b98d222e4053958f10f21e64a1f8c5d12d5079e1b5862103ce215a150c5ef007a010431f856b1c6d029e63485d3059e20c42718695014e246419595e310de0da41519148814f174c27186951062184c05382a12106167c36590250d9a1c3c33789391e9624b2387c03f008253f2366c0a7106217c430982a109c61a542e995e310d61fec32084810076010436646cb906217c430980a70542138c34a85d32bc621ac3fd8641090200ec02086cb11ce1b3620e84570bb6546a365c8e30ba6108c7a58a6111c9029e41888ad014e4ce443a40a79062029cae688b2814f029c2e9cc610ba6108c45445d3906217c4309842318c22304122914b0ba51a5634a86990d2e2d6448f466f91c6409448f44e38cde0da4490890d09c620c421191a510c6401c83e86ad18d919be4188423118618e436586f100e601c401d807500ee0aec4548881054e02a43878d9a89c731a441885f10cde245c1b4883111f24694431900710d61fec34c85f10d9a41f45ae86ad11f60a8c27190cd0b3e481c47b4c61906217c43378902922f20c42f888f50cdf0dac337483190622482337c2470cdd21c63018c6090630964418842311b221c44814831807601046348369240621ac4318831200e48ec854896318e21ab448b89332ac6481cac5890d0b3e42844a94c71884645f4636ca61126531a621188d898c300fc020960a98af21e43fd95f696b300fc020860b0b0525a6309863e86db092c1b692f292ab01047bc86df1ec91c96309908e8b03180c2c044238e4a248434c8969117246344319007157e108c125843b1205108e62b82590c5625a439289210d3222e48c68863200e430c2ff90f112c6158c5ac890d201a24fc63089170846180c4a9951512a9318630f82892a36240a5acc69900760104ab19005122e2d6449f4c5792d21c9449086991172463443190070c264cdc2cf843f21e2258a392c8b912d61c9462e8c6103d200f401f892118ae227c091885498c325a4490890d11da253c1ac889f12060d9c62d94ef127d316e306803b0082316a62ecaed12a5316e20e852d08b5315e490803d007e315c714472592d61c94490492d814e24b262bc123113d1c9662b8aed18b6254c44f88ed0e4a22e262dc07300ee144c0f28071007a0104164894f12321b7c960962518b3072c44f4c5795da00ec0208953113e0e9c6da80a91171314e20891a6989f01148c44c4d8c06160a625d105223d31060e591052c3130fe259930c984317c46104c35807a010461a4c399c4a547c74f4c359e1253c47124c19a2ba3c7a600c1cb1b1125a64b4897097af35ac71081911c2d2c760ae8e4092d34804490896904b201cc038803d008201d403b8b1d12d62bb42df89530a26252421f89630b42151c254891709123f6c7f384c31cbd2c764b486cb0e2d25a638588b912d625242ff922f0d3221a4401896912c6151c48b8b59127e14ec49986af09f60f0e1e1906492d30dec21f8ff504262c74328896897070d7c4a74b1d803a1514a1b483f8ab220fc3ca9162896b1ae408e82c909692bb635194a4929f0474164959c8f0f013c02686910d0a0ca23c0c04f009617ac2f08298815f038412b91fd0f0e1e043df873d2a4600340574859872a019c3f1929907891f860778aec87f30fe4aff47dd830e0b5c91341ab8066010c9d8413180f601fc0988ffc82ff493c08e82ee802b1b0c364835c801f0054007817f192e03749b38c5882ff024400a8c8b001e05fc225924282ff326c00ac0d5184e005205ecd0101b631b2029c03b163900560078091035602443f08c9f020e1f740488c9f001e00ec06a85610ace05fc62d80db011e32e49df85b9196a014c00a805117ae0fec42c81c680a7159c0bf856304fe070a00ac099012233041ca8cc900a6017401c8cb71c6a075c00a871b0fc61e2c9ff80bd04051f86048800f129e1f84661494f8122)) (q (ReplayFast.packedGroup 6 0x20a2478c01721490e6e00b839a91df005c4ac48ed802e3542475c01713d523a600b8b1691cf005cb0e48e5802e47d21d8c0170761238e00b927691c3005cae748df802e508a46ec0172925236600b902882cb005c0b248d3802e444a465c0171809231e00b93fc9187005c99a48c1802e47c245ec01722e522ee00b91749173005c8bb48b3802e4242426c017109922c600b8ff68843005c21048af802e424a456c01721111b3e00b90268b97005c8004031802e00c2042c0170109099e2e285cb04ce1b3a454c61f0d5a1bcc80b96368c5b18d431682148673480419c48a7802e101c881489f82a604e244dc447288d224e1b48ac29063047441843bb80920eea3d9c6bf0f65160e1108582911b0124786488986ca4d723fcc6290ff1221e4e1809891031b24b0d470f829e1c3a438c3e5158110960c790148077109401d47e185021f8239dc2190e7521be06c941890bb035cb14414985a6052241fc11d23a51d0608e874085f3047417c42ff823a0bfa17dc11d05f520c616493ea9017047481e47f9883254d23f2c6072b8915f6303857c8f73180c96d47b78bea4c723cdd505291500160aa80048f2f1024953473f80724c0a395c017081608f4890470f82060492366c399295d1b2e35e86c18b2645e235ec11d28650eee07383ba8d6310cc0bf46979dfa0e0c7ca467986b24062337c6a1248d11f60548d8488ef11f423b85ec85fb047417e4633831e507a2fbc80b0a0d173e00b9277216116fe00b9059218916be2d7914e8b57005ca12458384ae505c00581ec8aef00cc3fc43c581b23f7a006c7490fbe030400683c4894b13ac349444d844209a439d42e3846e1a4c171929d0aee16fca2d862510c1108e1f6803901ce0574396436b8066035c390434382de55da15dc6b9029613da150c07d00f616f2137c31f23fe0c8a132c017180a194c2db425f81a218dc8a1425b9f8e37fc2308fca848f101c69d417f81be4202089c16f02fd034e136826b1ea9033e6f68de504d237fa053c0170d16442c86340779ca206546d64075805200b40c6407380e63c1c1c08eec80e70e1c7cc407187de0ea2020c15502a63e8201fc037246100f60aa813a8077093406780a2803b122c2428b3680370c8c13f83248033005c0269132802f006c00b80191705006e00e86bb002e0474053842300e601c401d804100ea01dc16589190656450400d88df1176229c2ff829f048600f44a1803f121e2d644ab85590d2e1b3c435886f0f321feca8b872904be096c48e956312ce185c5af82a0807f029c00d88a7003a22ec21188df2a621e644359210807b029c00d88a7003a14f44a689232c9a24d200dc1e500e6005c03b82cb0a82151c00d891906560074211807100ea22e42ff884310d621bc394839103962204449888d04861ee200dc42311720a7c46c4017803225ac00b890d1172108c46c803d0b3e1c3c123801b0c2e1a6c1a185ab204a244c2448944803700f42cf870f084601c403a801b0576091c00c803f12a227e41b08112807b006c12c803d048e00644b59315089900f6211801b0686091c00c88dd11a6231c34d8615266e22a200bc3430846005c463801b122a185c00c891b0bfa091c22682a310d61fec320848b1221005e00b84230036234c30a82470032237434d84850b5622a200bc5830036005c2418946802f006c00c858312ca17f4123869b0d76188c0388077068610b4252836b002e108c0698075007a319c8b5886b10c6546439f82bb120237ac1b882651bf900f62c1801b003225942fe82470d361aec0388077068610b4252803d04da09bc2e795bb10c61b3a2e7c01b084601c403a82bb19f900f600d801912ca17f40388077068610b4252836b048e01cc01e803b23d624041bb889b1b5e394c0ca81d31e01160e038807700360d0c21684a506d6005c21180d3007e12142c18cd719b6378c2e7837d1e71173e2f9826d04de4334add88488b07006c2c1842300e200f403a82bb054638e22c1c2470036108c038807505ba160c15d82a31eb9160e0398075066d16062f584568687151c1b54247814e23c42a3801b11d6108c45e801911de17c447088e90912551c42587232a1a238a00dc8ed06d600fc02082470b0201d40398337003a0d0c00d8423042a23644a985f70b06240c1b291ea8b071acc1b891368687108c46c887112a645644358799287e22e2123c42300ea01cc19b88d90b3e091c4a987971171091e211801b007e010403a860310e2160c10a86790b9d00764b58019848e01d400c894f00e60cdc00e803d007e455a123c019129e23b200ec8b915da19bc3858019129e00fc211807100ea0aec4fc8953022623b200cc07300e201dc0e98019048e1b7c28989490846450401e8c59113e30d446588b106ca0a7c9ae8179158900660398071003a074c211914106b200ec00c8017118223fc457888703960a7c35e8d81031a02a462d88f4848f091c211801b002e00741ac8253228204743378aed0d8601c403a80770d4e16fc30286270d96569a123c66f003a108c8a0834300e2047401d804100ee091c35885d50c661b9c25492ed0a5d1ac6ab4866e8b9f1a04aa743d78d6617549b5401d803a091e2a0866e803b01cc36689030d8219bc00d80750846007410a86b3066e2bb41be8321063e0afc0a58c69048e0d942e7895312c6) (q (ReplayFast.packedGroup 6 0xd7a69dc2711e8d347e16482fa86434d348d7832082371a3c346811a9a1f4f6c65f4d0d8a8214c2681c6390e2d2b7e0228ade99ff0e147cb4c3b9afa38640c88d6c986f17c461f4c319b5606547274c11982230f46188c37031e30ea67ece33070e38fa4f1c23d13c533c66ba81951c2133a61c38d9c81a7034c0674cdd9c92063c75b4cdb8c724df24b1c6c5101a1504ae549598c7225644b18489134533661fe83de99af06546b24c5d98ba1d3a168c2d10b7d281e1538a0699ab108423f4ccf9e4e3d6c16e8e3299870dc491948578546215a656d54b0c8132366568e20860b0c1434985e719852b7e0248c8c95af18e456f848915ad333695a9484998b00d401b80331ad1330e14a909c8d4b176c35248ad8d6609ba08dc11b1159330631d8f1e996f011465b4c6b81ca31aa647cc6b01d2323a4e2c0370ad60fc44e24cb986d61d0c93a4cb7808e010c6e74cb58efe07ba657c04f045e0212656cee705ba3b42655c587079532a60d984f69947176c12491ee963b2c5c58e49e38096278a650cead1b361ac47bd4c9f809e021264ec1070f550bde11a823b05ed325664a8dd901ae360264ccc99193a038c06e8d58993b361406b8ddc9933037c07380d91ac531ae7708c6b1bd5325e11a823b05f931de2008c76992b037c06c8d5c94030a9c1518a0098ef03dc63b4a078546281a4fdc2a7054627ea640c6312a252a267cf83871e312a0e0ab8c8092cb18e454189651511323e06d8ddc991b010c6e8495784ae255a644c0db01c23562055c0ab28ed32060ad814f1ce531fe0a8815f1c1d31f615382a3115531dea3384e698eb159c2eb868f23de0bf216dc04905b531ce134826d1b8d31c63a8842298db181cb104c69909e49040464c6782d21442630c039234531763ac940098b71c043884c59899a1d3261ac5d70bca115a3a6c46110221d344384c1d81c61c8439887430e7a51dc24180ac980b30147af82211e5d301611182271e552f5e08595ca8797133c95492cf07952ec68f380308c131a8c304934923092e0e258883296bf0964245848916d12d6635a84f690d735e45eb400b84d6002a41dc191031e35ba35dc15505e119c66f784611efd199e11182271e59174e2e98d9a8ccb17fc12186bb0826188c332883b103221ac876866723191996338866526790ab620084aa85570ab415549fd854e27f2440c8ef110110d62f987fb0fd210d4b01863c967304742b186b7253d16ae0b880fb0b55029e34780a6966f47ec82f922e965f1b7c750439b80960e6a596c1db03e9141e08383f30a0d2c9e115803502b24ab258bc15b02be058470f4aed88c220443a683c68003011414b80c100021c82561c05107fe4122560c44f25152af607b840128fd1256204849489230fb4a7f8490957703c402581750b552ade2bc90448b8315b443185c095230d9c8e4451d8f42147242bc36510ad134e887838b02a2057c2694a618c6e58b252dc5d70dcd0906121848b048128160e180d10a9127e62a58ec693d7122c80d49e381de02124e1ceed1f46152c7cf49b9809a013c18f49a9904215424b8c04f046602124b7cfaf2abe3ee24b5c6130c4228124b3d1310a5d0cf619e8eee92cb2adc2428a9092c7122c24189ba92b3278c4d484851371255e2b58a5c803b00745978b52803b00745968489164d25567568ec70c763b3a4a9c2571b4d25462ed85d51c59253e01c8037006636324a6c17b2ba12526a33946903191fce2b583f10fe519d63da909502f64ba428c85d10ce9251e16a82f8928b21ec3938b1a9287122c92a493f83964722234c6ad23850cf619e8e4688cf04741ac90e085571fec3f784892c0e0aac234846707d63d0a432c2c106751b4e2a988650da524e62448c40907b20f408e807f046e0bbc17d493585ae061c1a849338fae486a217c613048a0a9c1b38289122e499c424842e925b1a84160896e924702048ea4921847208fc17e491fa00e573248ec5ad2b6d0e3e109838e923711b42a449198d721adc63248078c0a189c3858656876b111c1da4011808a00441f491868a0f0554283880700792456071932091b740243dd48d7820e060a419d1b307a11f1e35586ad1229170636986d10b82198c86b47bb87a21bdc860881b16711e3e804895c8cdb0b2417c400b84364b0c3a380bf0012002c3c7462f81ae541c42e438f8c5e0e3c1e980d106f20a64126824911c600c40a394f487a321ec61583d104b1183e1fd846f101d0f4643d90c10c421bdc35690bb2152246c48e887b0dee19b486085c90a2e430c41087bb07a2188430786ad21761f1c37881cb2c66154c1c5838d02c20fcc24080e90536089ca7b962b0b3e20cc1b68918906721ec6158833153e235c46d8abd2142446248dc91b13d924765d8854317dd246e4de89d7217a262248ccb49217a2cea48bc2450c260a9cad59198922b030c5f7491382f624460e58abb1d3d243e116950a921b1b0c31286050bd9215e1c6913b10ad240e20484aa8743106c1d04901816e02e4012920891ff17c492695cc84bb17d412e48fb8c32421247cc36720f621d43da87230da219a48054867a5660bf241ac867106a45f233ac675068123de0c4803088a312c4a80425d806600dc12e43b7805e076c22883b6889b00dc023936f089923d608387430eb2296ca0c482982aa056c7084017802e) (ReplayFast.packedGroup 6 0x23e630f88f8a0534d040db81ad107510deb1c9309086d409e13988e4a03723bc3ee8373203655f2812c8ef0fba0dccb25934b0f0222ba80dc273084d405e09b9252a02b1c8c421500d91de092cb2a4881a91a0ca2214c4191101109e2148427201916a60c586c90a5a16a40d790ef0d0a53e456247878f0e230a806c7810061402e1df8a60a00b0b24194500184960aca762c8e5041e097a6c0cf171b023b127fbd5630a911cd639a8cc69fd7394477e818f1d793f7e61c86df10d533f667e818f1bb13e9e8af8ee49d6b0d9c9bb90c09d5f563cad295309c8f1a5c7d64dc59b8a3b9267fc41d284131ce639819519fd38fe75a8e470326368a6bed35b219d35e66ce8e3f03263aba31dc63b1eed25566bc89551af93e9606b82f09f4731fc5418e228ce719cc06b8de0986b02641d18c349f430944051452b918614aa7cccf691f4e0e047c74d6b806a00cc6b54f978d1e2c5417f4d8b9eae2de2271cd6b09c6362a57dcafb09f62c1a7bac09907462ec24fcc9f91d4136f66c4854b1b7916ce2d985b10109178620091be8bb317642f0865a883f093420f4f6f892e18a4a3a938c920703f432989029ecb176c2f1865a9ebb534c013906a9eaf13ec5b74f5595fa13ec5844d3d9dde34f47734f338d8e148429f93570bd927be4f78f7099d333a46ca4dd9aa763a9a055c08901551fde03e86a6864f024c6ec429789f6275a001c0fd064d000614b80010e421d1c00187f69da703dc1934e07807200dc76949539e66254c7b54e059c0a381a193d27f23820c9a702ce050a96377a7a5c4cf0019315e1fc94f718c92e3662b8c2a96d72dac5c64f4784260c7a7a1caff09f62c2a79ec11d253d3ce654f84fb15513cbe27f8bf88ed71dac8bf4f29915226f2793c5ed28aa1b5278fcfcf1f96152c7814f119cea3c442678f1a8a7314e48594f0d823a438229cc0b10a713c0630995d092bf257c5e08ee189f62f6260bcb6b182d3b7e7dd8ef90a963eda718c49f093a02126e5c0812c111fce11287f286d71d0c1b54d9381e2584a325c6450c9535862ec85e10cb933c66788e7499af335c6ef4d5b9caa3afc0c98db0976b0da48a9958e971b2e342418bb499ff33fc134826d1ab533fe6c98d6098e731cc718826b1b951e6e3cd8cff1dd53b3e30385eb04a21a9422d849f1ff9352e2ee85d71a96195a766c14b29c92fb638b8bec9d8f05d4874464b8c9617b267fc79b19fe5492761c40b080e196a754c4071739350e04c83f107ca350a105c20b063d38ae35c8e2a800f0f942308006868f084401842d785ae0d1c4724e9b86e60ad2734d43b22124552369c5fd09061b4a733c60728e51b4684b90990da1398680390309cbf120c92b4e5d8ada208272dc67506ce396a53ec36706d229f272dc8750f75325664a8e769ca717e418f4b85a6ce070a5b5ce53170a12245b54dc79b8e3f4a72cc53108b10a1e2308f1084f709ec14385ec99b715842b1863919b65722729c48b1709379e7ab826904da379a727d03910b930561f38c1495db0f9c5764e419cae36cc0c98ec08ba7174c71e4e3b872a0f941e44dc59b8a38f271ccf0b0e9a3c4a70ac84f0276041c70a4e378a7a14ba4aac19312a9380e0db8dee801b213c006875e800f13d439880070e421d1c3ec80c110e2380a6dbcdb7032a396271ac107274938b64718322963b055c58e442f8be610ba1b5c04306d5384610c926a8efb0da43be409b813638426e8c0f31ba1330e3598cc298ff055c63f44398c0a10e21dac401076924362b1890c9c5308648ec441b883656d22dfc9b90b7d2eae06c903a8aef037c2bb4b85975612145c2463b8c763f3270fc1750a69296e33e8a5a9b73396c6dc8ec29c373e041c08f9c9b73064c6dc4e1981f612a26d5c0731b563dda70bc68120dd23b636491f686931b241a488ed0d25235e04788d69b2709ac6c94e138c6e56fc88d48dfab7e237a708c28b208529de1b4836714ed383e7fe807b03ed38260ab81269bff0a8c15389fe9bfb393477c818f1d7537ae06c80df1abd36ee78b8e5d032a36ea6f2d07f0c8137562f785f514b9373609683229acb37346b281931ba9378e0138ffc9b873c846e181911d9937768a28b869bb3042c0c64dd1a74e4b9a6bfcd691dc935de06e80e91bdd038607080e31f0501de03b8efc9077454441d8d7f1c3532566bb81951c2503960728c949b9f2cb42f64dc79f4a0e0c7904d6782ea142a339c0d901be359a246c489091a19ca6e2c1951b3536d678c8dbd032a39826d7c4192235323e6478f8a9b573b941c18f60991319f4347868d117103960728c889b2f064c6d64d8da20e22b26bfc1951afd323e7a485871efd18ee31d8fd498d731ac6474d5781b6355a6c2c039006e3cf26a7cd4f1df136060c88dba9afb366c6e2863b1b7922b690088ac9af335e471e43d787ae1b9a6bcce690c76398261dc67b1f1530e661d8c389adf3b1472e818f1e2d34ee78c8e61031e3b1a069ce671e42063c76640cf81a6033c69d8f749adb0d4c1af4d699c7a063c7564d639cba36ec0c98ec49abb0e1c77c4d598832183422c4d5782a6002a2c0c5db0b01107e20f80a29aa30b2cb0f4d4f9b52064475d4d459a8a3b8a618cc311df5335e66b8dcc9a8b36640ca8e3a9a7f175c2f284549a7b0e0476e4bb18bae179422d4935a69624d45d84345868a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x174a295cee329223562210c2eb0682045c0e584210a5624cc9258179272e430c4108e550aa514ae5c0848b0396154c411876f249641eca84442185d60d0408b842916790bae1a0811703960bac2108b051602184c1608ae90a5658d4536452ba0e60a6c2148adb0be616a2210c34105d61ab42108b0d096615b4410963309f62be2210c34105d6045c21095cd10f61c9c2ab963309f63c040bc81cb2c6a14aa2abc1cb14de0da4568442186820bac2108116885318342144421ab9a21e43fd8613249605e47808a11054e17d4afc864115ba1224306842915d50bae08b82eb08420dbc5228557154e0ad41b4954d0c35155e08b8a4506822f7c0e5924b02f2132c5bb860d08521522210c1170aae061c0bc82eb0682072c449871d08422a9454384cb13fd108630981cb0b8a0b042108a2f146a17cc2459073053632b2210c1cb0582184c15385f5099632b44848b670902097c1c781ff041e2dd40f58421201517165b985c514851c7644981cb0aae0bac38e907d056a2a5c9d781230346387238ec1170c1a10a41a085488c030a9c2fa8cac8b8b180415385a9891632b22abc2eb022e224c9258aa885d70d0408b81cb0d5a24cc2ab82eb0b5205e42e2871d2ba2574c54584cb12d51c765578b7d1d5e29422e2c1790d5a0dcc2e284b32ba2211c30c8817202e1c722e2c179039624f45be8a511ff21db42a49007071e43c438e45a9839624cc35685a916d90bae1a081170c1a17140bc8bc32ba2187c175842917291abe1b49071201248ea2e2c6ad0682045c0e58bc30b5312cc2b687c124962a748388a3c8aaf072c49983411126155c2d481791e022db22d4c1170396250c9258a848aaf573443d87271126072c4998341022e18342ab81791e02154c2448a9908522e4a2abc893039624cc08b852ba4962a7a1a0c1170682155c5fa852b16f614fc5258437174914ae49b8b0b0316072c296841d178214ac1b185c48aaf0d0408b818b0aae0dbc9258715154e291415a861a8aaf0d0408b925d0c26062c0e586af0aae492c6ff45578aa6209c3fd95f9195a17d45174341822e0d042ab8b210adf072c5e44557822e155c2b783410a7e2b84579456f822e0d042ab88f30316072c296841d205e247c29586d9142e3a6c15385a88aaf045c1a081cb0aae24cc5b8853f173210dc5204557822e0d040c581cb0a5a1074817891f28f21b64ac18933056a299449285a90a550d0612c95cd10f61c9c0e588930aa614fc92e951d12c9045e1a0811717f10aae33a8489217d045e08b834105562d1c72d8bde8557045c1a0861305562b34580867510ea1be2155c1170682072c15588fd168658d453c82c1166a0e3c5ae835b143e15bc5a284858e2a3092160c4890aa6208c41090951cc10aae30981170682072c160836710ae0aac242892b154a290c1c782a71fe22f72242c17b1d690aae0e5885706ce0b043098eb5218205ec43c887510fa24a44938b9b0f6a1ca4432838b05560e3208bc341022e248c29f8bf5174a072c5bd848b17821214413895f0aad121630a840f0fd21214b0a8bea9247045c1a08923168e2cac29f8b35086e287a491c1170682096430981cb06ce1abc92b485392461f6a357c53f2131045e38a841d0a5a072c8a6867f022e3c822e2c52d0246424c59442ab8b8a174419782aa8683214c35781cb06822b5457f8f432aba2c4a1a0c1cb068228ea429c6af03962b3c4998853167d1abe38a86af1dc214241ad8fbc923f14b48a6841d0cfe3b8428481171e391abe38a81cb0d5e247c0e587150d5e2b640e587150d5e0d9c35686f710ea1ed43f5892d039628b44a18a3c8d5f14b48a6841d2bce19fc28481171e3a3f4c27d8367167d0f0e35783c29cab122c5b84b6d9786250c5b64cad995a154a5e4c93317a92a8e4998aa2967b072c4998bc917aa24e45cc4b299c4a06bc72a4ad992662ca44a18b3c959f072c3568ad9159e2b2c25984fb135315b44d44ad9839614741b38ad1a3922bda48fcad909f647242a883671042247c5684ad995f2250c56c4a3b92662d021a0c1cb058224cc5e48341148124ce33784fb1265214e28e8367213a30ac496887510a628ea84ec6ad0a3a0d9c528894b92961bda4a1c9432b992b860e58ae11642285c21b8ae495c345f443d87270aa62c6c56b8ae09fd33fa469d9243158d3fa60d193ed1b693ed67da8fe8a13342645b3848b173d426624492349fdb3fb47328dc10a46064c76550979cc63c6c0ca8dbea1274ebc09984bd2065424627d8b9688632d3c2188ab0929b1ab46298431129a2ac2629cb4f18a62cc2844c2b522f63dc2559cab308622d421a0c24502f60d048849396a0f741ec52a424194aa302c1208b80a10701d44dc818d028e38b280bc803202d082eb1e90eb04153bae50382589b333b8c75581911b3133065628cc11add390e7218eeb032a367a840c32906464ee4367507f853e291215cc2b90cad41f66ff8aa68c370da430d507b81522e021a3c6b72a4e51641e98346a02f0b3c80b479d8f3a4432838c36921c9210e4219211146141ae01294868f3b1e74a98506580ea4c6a82fc42f1469410e9888641014a1034b084ba78a3a2e9a242c485086940f677e8dad03223af281dd2b310d540e691488caa0631ab45a44c818d6e32022e0c6ad09661702640cc81071d405e7fa90172425) (ReplayFast.packedGroup 6 0x3e7c5d0825916f20df430a85f308763f32133c267022f082c06381cb022e02cc38584a121320e3c4f281a90aa6208c84a8ba117c257b46618b4888770e04656438f9e2e1b7c77a420b818e072c059820b071e128421d89e5035e2d7c7cf8fcd070248049588f82887712845af8f18871f082c133d5670165082e063811701661c2c250870104ce06a495f89e504162d7c36f8fb51f323a1c26792b1257a3ec47a383de841727942508b5f1f3a3f2c1c08f8104164ac2133c70b0942072c13386df16be3bd2133c4a116be3c5a0ccc4a121323c620c2d2371525045e0598541022d047e6e587da822f045c06381e5181a2e3c5db848318822fda08bc0b30a8207948f2886d0e4e218c86181cb022e0d7408f85331df206b40d481a30aa2154c6fc8e8b1d76055406e82f10da6117c5b992e91655047e0f291e510da1c9c43190c3039614cc77c81ad0352068c2a885531bf23a2c75d84ff01ba0bc4369961916fd045e0f28533039654a40d183611df1031e2a380b3822e07940e580b3018e2c2c59291c515fd031e08b81e50166031c5fd91e510da1c9c0e5895f0aa1031e0f280c723ca21a43eb866f01662f62063c0b3022e07940e5893317b502ce08f80b3022e07940638b091602419c36890f10f762ba45818369190229b208fc1e50166031c0e5811f0b82471457b411f8d5a045c0f280b3018e2c44259856d10423d54b1940c7822e556c0598117018e2c245668af50a9e480a063c11703ca02cc29f86ad0396031c8e28acb11f22b9a063cad315222bf2059c11706c202cc08f832e8167045c1b081e50396047c05980c723ca21b439387710aa61204853906902f2176c2f58199014a3962063c11703ca0d8408f80b30396031c5f18a49214e40640bc8aab06d241c44b687c0818f045c0f281cb12660d8408f80b3214e40640bc8bc72ba62a82059c1cb0166479434d8863200e2afc878843b16ba031c5a188fd143e1b443be8185071e29e2063c69b0cc22d3a059c0b31696396c5f140b38396031c31c842d0d5a152422e8419092e099c530837919020efc6329563014a02cc1b38b5114522d74259861903d615b48d381ff0f2a1744a0585c3206902ce3038d1b1dde34648ee80b2818f072c3898efd0a9242240d781ad0352068c22e826319023eb46fd8e8d1d7a2fc41b3808f020e2d445148b4b16c2031c25982a70e8e15b43ae87c1113e0e4208fc1170e22045c1b081e503963bf40d190a7023d0cbe299958884cf1ab40e58ab30a3a12cc4838a81120a15b43108369176a1f044109257071a0cbc196963301d213f488c418597462cd48f2836710c6099c55f8864823f045c1ae81e503963bf428a93b51ca2047c7e08efd0af606a40d781ad1d7a3a347d68dfb28020d9c04781850eb5045e08b81e4886306446744117822e2c8c08b8bf9022e072c4998bd8868301a489c42eb8326398a12acb6506ca2b220cbc5091ded045e0cb8341022e095456d8a6d0c420da486088790f3254c45074255822e065c0e58a7306d21ab437b887d0e520e34539829f1429045e0cb8341022e0954218860503961b0c47787dd06e6092cabe878105d62c0456d85a9141d0bae12a81170c0a0d040cb81cb0d86155c1754341832e0d0458381cb0d5a2bec2a88821200e563c539434184aa065c08b88ef2c964034214840d160e2c3cb1d8af084ab065c12a8acf0681095612a819708632c1c0e5853f05d72b8c23e8af084ab065c12a82eb06832b3472d8b0085d7065c5678255839614b41ad825515f6142478d4197822e065c175843103960d042b7852a8b53132c0bc90270a910d0608b819705d610c41a08117032e0bac218856f8c0a1b0c2a4855786e623bcabe878104961f7476244318c0a14fc21081cb08622e8430f8b7909062aa41b492568863072c499853f172e11f45b744218316406a175c19705d6155c21086ad129a10c4310851d14fd155e17581970842072c2ab847d0ade0de4120838f0b52314c30c8b5c8b531ab428e83671296294a2b7cba71675155e5bf851d16610bae0cb82ea88fb25148be42eb88fa14fc17540a99b1602a495d42eb83962de45a482eb174111f629f81cb1266072c5b78b3f172e0bae1b3861f1cbd065e17581cb032e497423e852b97c22aa4523836911b641c223ec2eb032e49741a0c1cb12662f1435681cb096615b43e08a9f20e228fa0cbc2eb022e23bcb25900d06e610343c088e702f20d040e58be10a3620743b9819702462efa1a0c8ef2c961034214900d039624cc5e291a70c3e2e5a175c34106b6072c175842197c2396c5a44341839624cc1ad82eb178a147459f42eb8a5a095477c424180da01ac19b89b8822f072c175824116420d0458981171616186c572893915e610a453a86170546285c2fa8cad09020ad485b852b15fe3d0c2ab95530dbe4322120c2eb048215bc5fa424185d609040e581170682108455682a3216e0ad438a855688431084839825f085208bc5bd8a4b2b1a43dcb1e848b08f910865f28ba50912154c4119095211a4d92120c2eb0682072c21085a9048224cc2e2461b8916312a2e2c4b30b8a2dc43ce8a408b8b2a3c4f58a0a8483090455a45a988420bac1a0811703962cf4499836f216e0b3c53282b51546290430b85f5195a120429585570dbe0d440d18edc8aaf3b940d193b52922)) (q (ReplayFast.packedGroup 6 0x784315865b088a112c21686df1fbe04cc09a937b005601fca4c81f5086202ba0f0c1e10b8a127c1b592c1093b06bc18f436b83c2112c24e81b701ca06e41b5449d8b8a078424e844b016644f473380c70e223f7c099924f005a12e447941e183c206bc4f2831e8c37031c38841e18c3606dc0dc8c6b03c20dae2bd93af0dbe30c419e94cf196e02cc2668d6b063e550c1b541e18c3606e4059853d0b8a181c32d8f650a621b7c36b81e10186024c059853d0bba177ca748075004223a230dc0b30a7a1714733861b03864d04483813320d604d230dc0b30a7a1714303865b0bba177c30d8905120f3f7c29849058a621b5cae1461b81661714303865b0a7a113c29886df0bbe177436b95c30b5202cc0e085c50c0e196c2ee85df0c3633f4aa18ceb0ed923f6312950a91f34d9c14840af9de202bc77d48f387b60aea477cd911c5e065476c48ed8d925592473c6b901865382057ced91da202bc6c148db8c0e176422b477d98fe1df2457cddb1cde3b7476c8d571dcd22b6a4a8d5b0702531a449c107189d048e6d481231d75078634884b903c1153e00e83670a9d21b6a6893af1a9d21a675f8f03032236c2432cec91b7e064478d485783721e6a411c823008a39d2423c397238d208e7128f1b1cea00d494087591c2920762a58e63031e3b223f4c60d27d91f6e1f983e71fc11df65418fa302aa382a3b9c77d0ee63f9c1f88fd88b1b1634150477d87e61df23cacb1d162e1e523b6c76d1ded1a6e77b869b1d711e7635c94e08f2b3ba40ac815d1c451df61f683f51fb91dce1f783f71fb51b463688f6a8ee353849e78cbe83273ae46d381931c951dbe66e8ef48edb568c75c471d81e2400a2b6d3f3197d154e7c78e871ed2154c6fa436b86d608a463f856d07ee437c3af813d1c1a06546b845f38a9617ca368cf911d1237dc6ab8f4e8d3706446d3466f84b2122459d466182f657c42448a368c5b052c0e144e39c92138c1c7461b98d613347108e6f1dea17cc0a784ef062a002a305cda51d6e06441c745f39d3a376c778874d1de51716063871486d708a47108ddb1b063bdc541826d10ba0fdc1b545a999ba0e3a2b7c54b0a0d15b672581951b4d107e107841f1179154e6ab8f4c886310c46ec400b9bb639bc76c800b1db9153e5b58c1689c706546d2447d9ea23eac1388df888b3376c77782711db10786049834f0319065e9a5962e825b0fec25440c78a8a02ce059854103ca04b405995670166151c0e581e1025a031c9008459032e0ad490f445994e229b4537893914d5078605989e50b2204b40d481af1b19065e5098a0f141a24e4508412d83c2031c0f280b30a8e1c2c09684a1032e072c1c792bf15f63ed20cbcad715dd04b605981e10e1607940e580c7025a068c0cb84590ac6158458c85b5199111660f086d90c1a02cc37f86fd0a821b14a70880d06965224476419795f6065a096c0b30e021bfc0f280c70d8a1164096868f0bce40da096c1e101661b1406381e50dfe1c0422c86df0c1a11f4096879b05263f7c3f3854e825b02cc38081e10dbe183437f86fd0d8a49a4096861d187111f605986c5018e079437f870108b227940d4854e88b3072c57d85091a523ae477b8fbb13ca4ed423e8e4b1ed6064c2298da683c30d840f280b30a82072c0f080b303ca150406392bf15f614c47dd445381ea114a133cd7904ce0e0471f41e18a623be2091c1931c99031e05981e50396078409181b90366116406384e30a9f330c1ad40c788b2048c9d781b3037202cc0f081e50a82031c37e86ff0ada153c30686d90d8a4e142a9456d839634f464682350641116609181b3036e06e4059850903c207940e5854724d24ee422c91072ace0f7c254919f23562e8222cd269024651b422c45579e36377c28ec26d1e71116605986c5018e15040f281e1024606dc0d993af24d21acc37f851d2772151c1b0860d0e161b7c36c84a91eea2034a70902d073e116228ec1cb085a38847378ddb28021d6c3af91290e9251b428e412381660df4091445f80fe22b2091c1e50396078422f812309c602cc905835a88bf048c0f080b303ca031c36286fd0dfe1c04aef845f0fce04cc01680251c59117e0e5845f06c218347ef86df198e0a4c3cd4123816607840f281cb0a8e49a49dc937b06fa155c883956724020f7c2548e27205246ac0918b968aaf02cc9bd93b924d207840f281cb0a8e031c37f855706c21c2c7ef86df09524e8c2b6814528de330412c456d9fbe4d9caac45578d8a32fc4358dfd08a7114c30e4553998653822a7ccc306b914766c1957910ba098c14f94cd299d138e34b8eee88bf32fc69e8c8d10d637f411a8b2d25d504b693487e702da04b484041e1816607942a080c7034606a40d781e08877445469f419983323af20f0c5910682279436286b308760c7c1918cc303c21a0416983390c5a22bc226845f0c1a1c2c1ad843b0bda16444f292bf0a3a093413c832129223a8c66784e304ae4aec23e451da57e4ac428e82670a575154a48451d88fa48641518f3888fb3e441c08fa888bf0d742988ebb1c9a048c9db444d82d6463a21dc5d70bca026461383a323b9099e7198d9503263a9a105c1fd0472182c6e741999b2e39420c2c21b0899031e06381e4822f00741b28184818f02cc2a081cb0166031c105811704ce128484c819913ca) (q (ReplayFast.packedGroup 6 0x163e7b2858f2bf9173e35c83248a5714bc37643dba0820f6a218c8f7126909a61368269086102cead4852b1e39005605980c3002911367878e271bc239dc8d5800d1e2500562e781a3089a407400a926906b651b403b462d843e0b6a2e7c0b30186173c00a862d06b606622e7c44d2b0e02cc06180150b9d1a0606b87f28ce72034a74462da6f6113230dc0810b75177e6db8f0a889b02cc00a835d0bbe16440d781a903461b0c35c80c320de4e1c340844d06b6066489892428bbf005405980c30c3606e42ef461b8166030c00a835b0b9e40f22f9c7c92175177e1ad8e468b9f0d6c24e8fea86ab3bb41aa8eb28b8b04f473b4355832236821a7c355069d0a3e14781f086bb02cc29e853101661514061835d2b1116a67a280768b0319cc6c4452b832a399225ccdbd032227e224fc153189d0c9e1938f828877152cae08eca869b3a8471c8de0800f3a547498dd3000e3a5a193cf7f1bde3dec3a68eac85a34704225890d1826197a120cde70ba507d62ed9146818f0fa41f78fd6815f3b2c0c88dc0802b02cc19381f5002a068c05794d101860d6a057d3af002b02cc061835b03ea0c9c00a80af016630e474c849e802b07d419382410166150c05780c70fce4fa46a781c30e224d5c00a86d906b60d5c343868f29f107d605985430a7a1714057864d0c8e0b4411d834d03ea1b0c36b93b920c21ae4061814911ce01d41ed868d19510d3605782d11d320c9c9bd886b1fbe0d82168c0b30a7a1714057864d0c8e14c436186d705a206cc5f388e685a302cc2e280af0a7a14c436b86c3064e090432686550c8e0d347ef80f9035216441a082b30a5e30d435c906f063e09e4168434d815e4fa43f380af0482394c0e14327815e03d42e2864d0caa191c193834d03a6186c36194b508760a4a24fc61b0482031c70b90e0869b02bc7b380b326ce090431643278166150c2e280af0c8e0c9c95e934703524cbc36194b508a615942b1868d0d06127a193c0b30a7a171405786470a621b0c36f94b508a612747b38d0e848302bc05981af0372030c1208327069a0d740fa8d4e869b3f7c0b690e8864f02bc120837901ea5332120c0b30d7206fc0dc80af035e2f9c120834d1a9e30e419380150db253e21a6c0af035e09040df8be701661ae40dc932f0d861b5ca7c8fde848302bc0df8be701661714326864704820c9c3618292864f02cc06181bf037202bc0d785c50caa13341ae8dfd249e3b7c75d8e8b1f6e141c7dd424181ea4cbc3618453297902be059853d015d025e0138097121a08520f8c593182502be05980c306b607c40d789e5015e1714059906f0d02186c30286ee83e302cc06180af0c3616040db81b903e20d6c43641f18b8a090405980c32c5e01d435c814b015e031c26694e9064e024c08084b921060d6c2e79269277208c419b906103e24a2c1a6814d19524db41dc90db085a3efc7d58a7b0b5208a40e5852a8b5337b47bc94611e563b8c02180d9044a27122c0c0b301860d6c2c0459d80d622f22c0c0af1bfa4dec0998f931aba004a295cddf1cea3c2478d8e0701b60fbc627449f87b613da24ec135026601e4a0a443198e6375a1d0c6e1183229721b5c6451da50d368e0911084cf39d46ba81911cd905262b1862511cd02be059853d0a5e1714057864f04ce30d40a486430c0e031c05987110d8614f436b88e684cf05242e280af018e02cc32187110d8614f436b946d089e181c03e807b00d21a9c975836b0d6a0d34a7041498166052c0a492bd0b8a02cc0578267265e52dc36b86c326860d0432786430c0e0e8435c8c350a8606bc191869105a213dc423858087434d0c24e4267815e052495e8591016617143218607265e1b0c353852a82931714057864f029230d4059932f0d861b5cae18fde8293171405780b304ce052c22784430c86181c99786c30dae052418ac3791709052635c804f175217b4a2a94f903be052460988bd0062164c1d042678166052c133837911f1099e2e28607015e190c0fa86c301661b5c13394550d72150c9a083152a2616741ea88e309dd0c5605985c50c0e02bc32181f5062a193c63586df0dae1ae4361826729f216a422185ed089e0dac11f91e10f2a1db4675800a86d72cb462685ba862b1ae476193b907fe449434884f684cf4eac93641f5a65e02ca057c1f5034607d495e8591015e1714059831506d6127c40492c101664cbc36f81af04cd0dae303865b11b618ac3128215005e0764997907707710c562c8860701e6112c32d862b0c4a378c10a41f58166031c2e280af03ea0c5430387110d8614f436f86d7275e0dac32286b901861dc21a6c34d11750dae29e86070bb23d9432d88db121a18ac9a69077018601d4b17951107710c56303844b0cb618ac312853d28da01ec10a80c32c5d07d60fa80b3062a1f9c7ef932e862b07d405785c501664cbc02786070d861b5c7ef924f026604d40168025097201fc96a862b0cb6071c47441f58166052c22580b3089e14f42e286070cb614c436f85df0bba18ac73393410dae570c3b780af099a070c18a8f1509de07863b685f303c902be059814b0b8a181c05981e10c56196c24f80af25823b32057c1e103ea1714303862b0cb61114225842d018e02cc38886c30a7a1b7c36b9185204a4ebcb1794cf03f602bc9e7879c83eb02cc99785c50c0e) (ReplayFast.packedGroup 6 0x3f947a08f590fb60612137d3ed088206e4a3681b300f63d9c1689111121a0c7ca85826f0d0e0bf2168d46d00fa20ac7b380930bc63d94acc868705fa15e41db8e0e839331b422a85290a9104de2848015023a001c05783590dba211c36f8cd7037206cc0f2915b0efa04dc6dd909712be152c67883691c4a361c0818e4f027104de00380af0dbe00541ac86dd0372079408e88470e2a02cc32a81371c860b84349915b19ae1c5432a8d4504da14240e483110521072679c9096826f35141c0915a823357f42c794a71ec9031e4a295ca816f29dc51940b38232149c50895ca815f001c00a811d06be0d1438b87110696189c37e8741101a149c0f2857b0a120e7c32585ed1e3e19342c592630396155a003c00726ce06f4059801505b2079441d82e905e60d540e58ea11cee3b5c08382230f550296359904a800f001c0a58007037e04dc059801503ca591495980d310761e748368d3b08763c740138359014a257c2a3893d1416122490c40a586ce40c459f87ff1691009e1af85310596489c2a08f3906d2257a003c0b3002a047405b80a5015e1c0c8c180c705d20b94179954909de110c227906d0c1a13340e186b906f2173c177808100f20534a6a8ffd0c3a31ac193802705a24fbc501877311e6284c4e186671126001a063c0b7002a1c0c8c180a50166005408e82c9069a0792057c0a5016e02cc00a811d10760ba417282f32a920d5427781e5039224cc0578dc31076133427a81c30d720de417794d50cce031c22288f3097236f473b8de123563e92063c94f018e1c843ac81cb0b89029605981c306fa119405281e5016e02cc0e180150e060d64af391830a9241b4227845d126e1674174850903ca270c49988f303860de415a8c6b039637841788e768b3b142469d843b1e3a58944af92bb2432245c59f4465816e02cc0e18015023a20ec172859d0a820ddc1bf87050e0e0d7c349904f0c1a11922cec015023a02cc41d82e52a920ba41aa8933015e0bcc0f281c903860d8c4af92bb039615c47508e771bc20a6c2f982f088f313dc2ce82ee88cb12fc1cf8029005e565a05bc0b3016e14f423240b78e0602dc48080150e0602dc17281e501660474aa480af0152300205bc1e50166034c41d86e5016e52d405c927f2a5e00a4635807d179e3fa421d844d08f20f62381c0b303860dbc1af45dfa5de4ae4966446588ca240429780d288cb14bc6e1445f8592047417e832503b24114116891d04290d3627784cd10764d9c836844f1a7622f4073834c87c313cc27587408167005405982e905ca0f840dc906e800f39ec111800687c302cc00a82e9252e4acc0dc83e1220e117a1f0c0b3252e01e4a36807f0102042c00a82f305d204741f083591296148c37285e90a5e152403a95cb207e1e0c23885bd098255821f0c1b9002a0ba42bd8dc6816700543f4852310aa151405980930af60d64b1787032402094a059c8550fd2148c00a857b0a5e14241ac8075037206dc0d9854703ca441c1f085df039602cc6f08f1304b24aec505846108ca18022efc35900ea441c1f0877d085a1b9431395cb020232540598a0b0396467c8d58f13027611141f4875b0bbe58943c492a490ab1fa42918015023a06dc0d989e506b201d442a946d105619cc35c946501aa01f40f286b707ba25aa42ac7e913ca1b9400a81b3036e06e429188e7142e295c0f28543099a325408e82d9059241bc2778f1505ce1df4059813d0eb61d7c3a88855193236d42a5844c90ab13d4666844501ca37142ef941b25de088442a4a17837241d400a89e506b2079428480b312be0d9c59f84fb1691239e3f48523002a27941ac962f0dca06cc0dc8a170293047416488e702921ae43158880942f1fa4291801513ca0d6403a81b70a9218a450b95630832125c86c94af08fe16b46324a178ad21fa24f2c57b0fd3005408e87e906be55bca36882b018627923f4c6e70fd255ba50ac1c326ce21a2509c039006e3614703854b1e7d21a66cc94c5070221a2381c5450a821b1400a811d27da51b441586730dfa1c0c97589e4942318a42a449e593ca079245ecd3b09de3c5445e45818d6e542c17e41c983921602507c22b043a088c79245e98bc617a42ed852317ad02be0578f1c83bf17a4117827903be2ce410a493382ba24ca494c4e112512836ac3904a941742445d049f98a6214766b28d5b298e1474175cdbf05d63b224f5c0150a3e17ea4f2cbcf10a127162fd896d8a3e14c24b5c1cb0899258e2a78f9f07023e0a4a6cfd11f9a3f2474884cf213119be0d78e41257a14f429f92bf03ca38647f68ac712be0d9c337494b8372371a4a2c6c7203d250e95981c2900f02641d193ed105634fa0cdc8070336197249ec6050c4e54bc31386071da60a4c32e49378c0e18a4149905c88c7468423149358cba181c9f6493382a60584739492b9ce235cc0c88e6a92533b0c63349278dca0d82235c6290bda11ac32e49258e2a248e665891f83960792440c88106452426aee95a6920f4dd4663490581f6400a47bc46b0c9523ce4fc8eca91d30fec3b648db8e223faa45ec43b089b467c226486d839634f2423c6fd0dfe258a3e4d5210dcd1e767838e57031e3b023cac40109451dc6612890d28b51db622593708e9b255412c46ed88e2386236cc6072a7d1b5eab58cfe8d233b74719818f1d4d)))) (q (q (ReplayFast.packedGroup 6 0x1adc0ff80d50b7a025c925835f008215241ef956d12c62532020c26303ca1c5492c845d1c260efc632894f0ee6010405b81eb128102de27a8f2f016e199c1c087211bde3a0447a8eac816f37cc75982f11d09025e0008591002a04740664041929e18ec04b8db2804f000400287150b2258f40d781ad0352068c00a811d004e492c9ad835f0dce01042a4866f2ada490a020d2bd0b220b2490985bd2c7a1c5431b8295049a52443a6859101f6214c22292c119460bf2013c001000a1c540d781a90b22068c00a80412b0e4b0472080fb158e02dc2a4802706b255b42a74027800a02dc2a48001034606bc38a81e5002a16440d480412b0e390495f834106be35b445880271fd902de00081a30e2a00542c881a9035e0104ac3963d0ba6299472092bf035a14fc05b8359140e29f205bc9f903c90106164904b0b020c7a008ca0b0906362a002c00103ca4afc0d781ad03460054164800505d2561c74c80110a82559c385835f244a27e2008c001000a4b0407d80d51d32561c00a82e905ce079495f81af035a06a495e834103460044a1687110dba010405b85490a3a18ac46f40b7802a047422e862929b658aca2d8c4d18ae02ce56f8cc5298e35941758d5b1b72358c13680c510520f9c3a387310442363c73c8fa51d49010600a82c903ca4afc0d781ad0352068c909851c8023000400292c101f63a64ac3801505d2079495f81af035a164495e81a31afa07d46b08d6d0c0a2434231846b0a92147cacc83111fda090479c400580024afc0d781ad0352164495e83410346005408e80a520960c7c34286b701660bcc404816b20aa074ca1e80d501ca50b438883590dba0014315911111be58ac2f585490b7629846328c4c800b079410a802f07ba01042a486d9180a0484002825b1c36004424180b71ebd010622e8005980a048400280111b3e37c47588e8300823e92008c16107023aac7958e7f1efa00dc00840059f8e001474741219f0a3f3a072c00102d6415440481af035a164400a811d1afa033696a92e6816700040d781a9002a412c35b8685063e029416485910682068c81582fd2a1641140f9862b0c0602cc0ef85ed11ca109c2a440b38c0600540f98001035e06b41a081a322220934a488031016650b445640b3a22217ac3158d7d0cb249ccad940af8d723cf4275904a813b299c51c86d31461025e27a8e911faa380479d8fc502aa1a02000c001000f1b0c88b4001802a001c057800100964d9c04e80b30dfa1c0404b811d06be35b416588ba816702740009367015e001c00a87111fbe0ba400a93670e223f7c0e092b326450276000804b000e005404e86fd0e0202cc36f835f0e82230c29840b3800e027438086fd00024d9c057801518720ba40de8547012e35b49ab8a14812f1c2c04b409d80024d9c0578007002a0b6438887150dbe0d6436e8fdf05d20b9417994c5038206f443486510c8e17e4507809d0a92281423b80cd04a65354015812e813b07040de853f013a4d5c13e81e3084e04043d58266800302bc0038015023a02cc00082cb06b20f8478a84ef18b61c4413983530dfa14ec12888bb0a6211e4037806d00d201ac6928c38800300042a280b2812f1b7c08e8fdf05d20bbc2db8868800300541648015016602bc08e8001038613cc25240018166005408e84ef1e2a001c1af86df0dba1c54000836b015e1dac0df811d0d720de479e84b701ca0ba4177832500fe01e47fe91c1012d03966b78ac501ca0b9c0c240e585fa0c9422f9293045a031e090950a8003001c1af86dd0dbe02cc0578015023a3f7c17482e505e64acc78a84ef0386000435c837929aa0bba000d2b3018e53146cc822701ca24cc0f28adf04ce360443287db1c0a00042a58286818f1c5408e864f0afe047435c8f3d05de12dc04083b9018e0792059c0af000e005409b835918b61c4437e874112da14243a0835906a609442ed82cb0e22489413987170c4e0474059836b0ed654bc8e0865b1d9e01f403480790d9a0bbc1d894f70af235bc562811522f206160c281e48167047461c82e901660bba09bc0af000e0d7c36f86dd03ca142406781370dfe55647698293256631ac0e49262826f001c05780cf0a1207941af86dd0dbe005408e871506d61dac635926303920bcc48081370a921fe43f2843910bd04de480836b026e1a1425d852505de020403c84550982190c30e41c99ade20747028e9f1e36389404792bb006a0a7c15280bf0e86010c0ad9280830b20740c282211da906163be881d1e22208a09bd0332b5d033e28481e506be1b7436f8015023a3f7c17992b3038655649ce80cf0a92536c09b86551b0221942a580a91b0d04dea6d81370c9e12642bf83bd018d033e0e1939d06c6556428481e5002a047429f80cf053619542848d8110ca257c2a585f31415033e06781379b02219495d854b0dc1033e322864f0afe033c36b8cff073240ca067d313018f072c1d040b3a9aa21a2057c0af000e005408e80b306b21b744238715037206cc29e962f029102ce0578b8b000d02be0db8007002a047405786df06b21b7442387150166033c174810b25664a5c42b864729aa031c0ef94e4819f142400a80af06b2001c36e811d108e1c5405986df026e3d9c9f6882b18d606cc3be81b903ca3c7c93181c904de0b9c17086930622246447c80cf1e72) (ReplayFast.packedGroup 6 0x400380770002001c435903d0e221b0c1868015023a001c000903d0e221b0c00882c90cda0de404d86b90b9e13bc41e81d9042a165c0fb409b800e000400a8d4f207a1c44361866d0a9214bcab18e6729f62ce428140118022000400389eb1a9d01de380903c802300040038d4f0a4221ac00a903d0e221814008809b025e05b4363866d063e070c0ec8076813700040038015023a353c36382cd2a921a6c81e87110a5a12d40f280a90396360a03bc077063e18ac04d40118002001c4358015207a1c44008812f02da353ca15869b0a5a12d408581e4802300040038d4f002a047428f86c706060042085c0a919d2360a008c015059a000417c8007023a353c36395490d36009481e87110c0a14b429084b5021617b432586290c1600440f2410b86f21b52003c001037204dc00394410af5001e00081b9026e005400381110216513ca6a92968217042c00081850c0e042c29192970af65354361862b2b950616a5586050a4652ac29586c30c8e572a088c015000206e409b8523000e06dc0cb81850b1604420cdd62b01fe172cafe41858a4606dc0cb85e9222204469ec8077a09619b418f86b7263d001e09b85230372000400a81b7000e01dc388865509c6194461883f50d86181432380a105ee065c164814905fe15240f28111209a061c80091ef0bd601a4afe834718c9044622e8d1f18620474a708311196e06140e58e211cde053c088418591de0cf422c82711b9206546af400783ca0004a678015023a01dc38886050d8606e409b81b7067a148c0cb81790592347c0a482ff06660cd42a481f70c52001c826858b0bd606141888269033658ac07f8ab92bf9066e24b849b0932021445588cf118a072c2654185910215f43dc40078c520284a70831105221b542f688f70bb203fc0034137802a0474000812129a206e49ec80a482434384ac4411191de376c6c1821f197103362c3892e8137026c2f64007ac5e25242d881f68003001c0d48007035e00043418015141a000400a80070346033434181af05d2412a066c6830d1a1a3c344811d01470d040d688b8800f000400a8007019a006c05181110dbe41b4959868f0242325c41641218ac2158c2da811796c60962088d38103c9028e00080a3000d033600380010bba179c3478015019a2c54051936701ea4acc64b82fd05660c2c1878298814717942f381b31822028c47840cd822e000400385dd0bae033408886df20da1972088c099074617742f2868f0bae005408e8a5b2b4e4acc088865b08aa24843fb80b88223044487785a324fe399c0a58548819b00040038015022e177434785610bae159c06686df000a196416a8866822f001c00085e70d1e00540908b15022e3d9c6b6830b10cd045e0008121162a001c2f285e7002a045c47881b3014706f40514117819a01343478c11022e325c17e94ab02ce38c2090c007000217742f385d701ca04840888d6d20da316c32e4121800e00042f2812118220d7c47881bd1f41048600080070af60396066811125661cd2067c5dd0bae24a2066d2b3120d001e0008007003624942ee80cd0dbe55a2066c015019a0ba400080070036296c483939d26ce201c0e140cd80022f9c00080070036033436f8d14819b0054000800700361a0c52d939d2095006e38b8922800f000434185dd0bae005408e800700360ba4066870b2b4e20e40dc8c1120da0dec0cd40cd802a006c17480070002179c066823b019e039408b8f6701ea0d7c15983751ad9045e04c83a30bca175c22b94ab1821039600080cf0d062eb489f81b920da3042067c9071ece1cd2066c0010036001462d86830bba179c34785630ace0d7c1ab81b7052a2202002c5dd0bae001432c401b800e0004341801500361c2c62d904a818b01bc03686a680370004341868f0ac6159c00d80010bba175c32c865d01673f8c9364007800202641d185e50bae005400380b305d202dc38886550dbe1154a5a8906816f332c643818f032a32cc7b38c54816700045f38007800202641d185dd0bca15842eb8563002a001c38886df01660ba448380b72c561154a2d807d017102de40390ef0d06179434685d70ac6159493f849707b6152470f84f6816700042ee80b32c561a0c347938704660c92059c01500021a0c8258001002a001c388835903720704000809907461a0c00a938706f201ec03f845f23c2071c82d80ce812f025c65d81531915025e0a8815d1921001e2ee85d70cb219747f18c2d24d90016616865c8003001c00080050a864af404b8e190a8a1c540d781ad03520d040d18015023a030c16486b921624c8c78a84ef09ee4becac38ac71c82153c20f8040812f00040028545035e06b40d481a3002a047406182c90d724c8c1af8f1509de4bec173958725823a6406a80fb012e35f4720804184aa009e1b4836714fd00160008591000a58f495f81af035a06a495e81a3002a0b240138547014a386417382e92b0e4b0406a80412496484c900835f07be025e36f80968083029496082c90d660ca4ac382e905ce4af470c85912c7a079495f80410e2e1b7c28e40979ac602cc6b284611b7101060f2920b2ad20ce41af858d005e41dc4aa83b925da390408b8ac6804f00042c880052c7a079495f81af035a06a495e83410346005438a802705d20bcc404816b20960c7c0e9943d0d0a)) (q (ReplayFast.packedGroup 6 0x46a085c117021617742eb865b0e2d045e007801b1012042c2eb85dd0cb2045a08dc1af1b99042e146801a819f164495e85ba81274da461a94aa8037006c0498c5b01674f8465f401b8bba175c0f4801a8127024c2f38c5b0af635b204bcc5b1ad9024e61780010ac2158c2da87170599003e085800f255e024a007c00f0bae177405982870cb6025c14940b38ac2158c2da80970235003e00786df021617742eb81371d86033c32c8d4b000a02ca09bc6df00020952007c1370216003c2ee85d7032e3b0c95b81fb0cb6150c0d1876d03e507ee2ee85e70d1e15842b186a728b6248411c82331a160d7458f853d0a8626544b98987131a19944c84197826e14c42a0870d1a6904de007810b0bba175c00081371d8652da09bc5610ac616d417040978d1e15842b3826703f5003e09b800f0d1e15842b38097032e0bec38b81fb0529065e00781370482065c14ac5d70bba0a52120c717012d046e34782ff002a4f4204bc5dd0bae006e32c801b0599003e08581370d061a3c168800f036606e4191400f821604dc16888831a86000404c80390d061774346868f0d12175c33e82e10cb6033c836800f012e4e8408d88b9010e3aa4120842d0e5a44a40568c3d18860e1c62242e194be0b32168c001059a17742eb81750e2e3b0c28942cd8bba175c152c659277904de085840b0d4e08cc2b185610b6a033ca2d926c8127068c049410b82161a3c2b08567026e0bec00a81fb0517342c4c9413782161a3c145819705fe00542ee85d7026e0a5632d8293a0da076e0ed8cf485170a2c146d2bd0b221a9a145c10b050f0a1c5ab41eb81161d92085c10b21f61b7cac8410b8bba175c08586590515042e00085dd0ac2175c2b185b50cba41b42ee85d70ac615842da865d0f3e08e408541e98ac6158461785b4816f02dc9de4149997e02641d18561184605240f5890b03d10a2e04c83a3183609a4ae442878d1e15842b382d505fe4eaa137c23b0d061a3434786890cfa0c2c14288b884d315842b193b317a5099e0cb82fa84b70d9c4d042558ac2158c2da93bc8483085c1468ce483e71a0c34481f2844315845ff8a5c83e706b40d48c8883d70264669856b1a6107a604c8d311892329c1f8857683c702641d1856119c6279a04dc68f00fe026a0f0c099074617942eb965083bf0be43f38be683b702642b08c4919a6255c69841c9857615220cbc0990746175c2b3823723dd061604c83a30bca175c22b85611846334c4d5898b03d225da0a4ccbf02be34a209bcd291a62221c63d412186120c1208cc6830d12013c829830f191104469fb9402821702641d18c1b175e25e2051c68f0ac2159c36f8946813708e417c902081271a0c346868f0d1219f40d480a280af130c094400b80de01a42554007802a0474000800b00ee001c0d98541256614c46fe400b8002015c00392b30016001c0d980011bfa024c225844311b614b40a581bd0002005408e85492bfa347c94a81472445024e00080070366005408e8dfd1a3e4a54008c51f0a5d002e00381b3000240ea003c0070016005408e800100ee00442a0853126ce55647e04011802a047400080770d8a024c008882b267e1bf4380880d0e8241349a580950a8251b42ed85eb00d200c41cc96308023189c362811d0a8219cc37e8f67105624d2005c0010016429c000801100af1b0c3888d368023001c0008015023a026c02b80110baa191c374932f0002002c02b80070136004431493670386005431585490a3e03d408e82c906064c9417c4057802a026c0058057000204742a184cd0222001c085844b089e0b2435c8f1509de49bc18a876f2682078202bc5090222026c003810b0016000400a811d170a0c0c186851f1fd6015c2a441118136001c085844300020054088860705921ae471585cf0cda20f447e8f268223042c04d800b000e046431583790222539208cc001002a19b4003809b02160794284844b0886181c79386290a9214b4000871122e1042e04d800b000e000400a811d247a14bc0e1851f0a7a14240f2906d0606070c79e831b021504460e1828b25d5042e36885530a9622ba04dc00726ce0054000800b023a042c30386ef0136070a085c001001637f44808006818f0084035812e8137316c7e0401181ea114c05c400b800e000400a8011059606dc0dc834f29464d2c8e0882b1ece01e406a92971016519441f877d29ee52340f281cb001500460038015023a06e40db80111e8a148cb1780751ece15ec29786c30c0a110c33981490a9204643c140118002005408e8120800f00040038d4f002a04740088d0d00ef181499540118002001c8538010808307944af92bb1e721e3c37b40118002001c00a811d207a1c446a780110caa182c361864d0ca2191c43582c92a921a6c1f98077018e026c0b6926f062204bc35c81010a92070c50281e508ba11ec020854b1dfe24ac7828cab1db5031e79981c280ef0b2408e830d05f208d403b85210a5e10641bc85490d72173c27780c680ef17b413d81db04a653549ea40118022001c000801500570b2ca6b40118002001c6a7801500ee0044a2089c480230004003886b002201dc085816d207a1c443618d4f0a5e49bc09786b9062200ac01285492816094c3c1410b802a000481e87110d86026e8258685264619b418f8b3903b208b4502821480ef) (q (ReplayFast.packedGroup 6 0x12cc828428d84ee27d2145ca012a1d0a1e15189fc850b16a47f5427f84420052057c0c31331001600280ae800f0014003420b800a082a13ec00511d909ee002845280070014001426f800a3b4a134c0051e79099e00282d684ab001413d4241800a54ba118c0050b7d089600282e28443001425a4113800a044a0fdc00511c907ce002957c8143001405041eb800a55ca0f4c00524dd078e002878283c300143a041df800a51520edc00504f90726002880c838f0014177419b800a13b20cbc00525ed061600292fa829b00142fd4149800a4baa09bc00520b1048600285ec8237001434941198de643c435689d2822f0d9c4ce41118bfe17f44bb410b93da20d44de40ffa69610c2072d0a31311033e480903c819b1a644e440c59ede197a05ec653207102ce0c8927c8157035c05540a3829638aa04cc03910b1025e0218c1c8127123c246409184620482029c15f0bed006e1ff86ca802f0fa41e54005802e001400d8d5301224d1c04885610ace164495781f7012d006e6828017800a024404c83a3012634fc0518809000a354c04c83a3176234fc2168d4d012217942eb85630aca320c00d84c302b631b41ed8d41002e195406280530179028e04c83a3000a02ca049c005012202640518d53019a37446288093086620246a340cd800a02646a68c8309860334a248c50814700140488c0301464f9c64140a3800a03346288099019e10cc0518d46819f00146a680990986033c4d240cda4860242049c00501224ed404c83a30ac234b417988b5170d0246048806b00de144c0494097800a02641d188b5044102460028cc70122025c04c83a30a1251948f084cd01fe039404284071a7e0332072c099000a30246a983f1007205340b7817502d2320c6888c9b020608ac62740cd81ca02642b080cd135d03fe0f28005198e02de0e589c8812f026400280b7085a025c0f2939b1aaa331c6a6809102be22946a080c509f6130c64180e52566071c4eb40e5800a033e0008d2c818b001404c82690e7e19541148d00816f025c06280b6819b0e9c4f440c5800a15840f2939b1a9a229404c86830d1a031427d84c3074e320cacf8be8818b0264002809703ca4e6c6638d4d114a3504024815f012235541f8803904d219546808229018a133490e40c5800a07949cd88a5177e44d407289c8816f00142b1856103ca4e6c6638d4d114a3504024815f0122026401c86830d1a2dbc6ee8d8b098613dc64187f30fce337c1798d2c812f025c0028d52816734fc051c5a31aa9025e04b85a3002d025e002939b03c9024e85a80c500a2013c02680050ac6354c6778d41226a033200dc5630ac216d400280991a9a354c64184c304d1005e6aa8005802e001403492c12239005e0028069003e3ff4451800500d601a4036806f0bce1a3c000856d069e003e2918948800b001400d8017001e00142eb867d0126028c05b80968147001400b868f002a028c58a82f88147024c00b80050bae19f404b8bb90dd1025e05180938126005c002868f162a077c00b8005162a024c007816d2c2e025ca35811a812f30d404b8e370a11025e61a8cd31a6208940a44093802e003c00285d70cfa024c04b80b3016f1ba432a93d08167025c051c005175a005c69a409b81fa033a04bc005002e3e5c58a809303ca0a2c7638bca81271a3c2b08567002a4efc17f4017800a005c00dc0f9184d005e0028b150002003c04c83a30ac2005c04986df0035024e58a8bad01320e8c2b0801b99c627a200bc001001e17742eb801b000a005c58a8001001e179c04980970bba175c32b8cdb03c5005e002800f002e41b404d86df014606e40db80b70d0617743848523162a1a34347867d01660bf41a4835a8167001407e85dd0bce533414c830f0166033e20388d2816702641d181c71fee14ba051c09b0dbe001400b906d114a2c54000800f0bce1a3c2b1856701460bf41ad835704fe02cc34186892c8a47841428c88816702642b189ed1392321c261925a81470014007801720da026c36f80b701fa229400086830bba179c347823b04de0464a66883906ae0a641ad847305b2028c0ba839a8147044484d8515190e32cc0f58c548137001400b906d001e15ec04c83a30bce1a3c1b08d6d192e09bc63a40178002003c2ee85d7002e006e36f9122802f003c00281e1000217742f385d71ece005c04b8656802f02648118f67162a4dfc9d18c85199235246588ce118de344c3198043044631c2007c005185202042dc85630ac24fe467d9055183d00160078683014605ac08b85d70bba001432d800f014605ac00d867d01361ba49ce859103a64af49f181a301da005c46340a38036003c002809b014641b45ab93cd03b5028e00d80050136175c33e86e90bae177432d939d0165026e2ee85d700021b7c15240058ac2158c067800f0036001408585d70cfa1ba42d185630ac216d403b813728d6148c3d380ff0146026c30d902081ff03fc2b185610b6a17742f2868d02da08fc561819b039104de007801b000a042c2eb867d0dd2168c2b185610ace0b5404c83a30ada0614051866b003600142eb867d0dd2168c08dcbcb03c9042e2eb867d0dd215842b1849d014605b4a2d807d20b500162b085630b6a1a0c2ee868f0bae1b7c32e80051fc624ec0f4401b801e1a0c00d816b0216045e07d81a92582) (ReplayFast.packedGroup 6 0x589c16c8f2d088a0ab434f8dcb0c52249c32c404380f601fc0e981bb008606e4756404381c202cc021809908963e2204cc09903ca3e0c2a58f8709ba4b12059c0c5065602cc2c881c11b5502ce0708def09ea366c021842d0132031410b807f00f6057405987330aee11742438f83025a181c2d790571ef60fc41f78f8b0f2e3e1a021c099018a01ec04181351bde1644021846d0945010e772815d02f2085c03d8f8303ae02e47728d9b1f4e010a0ebc3ed05c504d603f807b026a074c77241358132183c7c1923d1b36085c0de8e8105aa15d204cc09901c31644772409983ae3ab404c8f7f018a0cac10b807f00f6020c0e280e11b36457c1168def05a23e0c1f38575026a3a02168c08300f601fc10b80c51efe02640eb8ead01c2366c8af822d173a37ba116c0df00660574168822d1f050b461f38042845b0124251845d19da1d1c398888d045903867c482d120da14f47c181e50a960382168c0990a5d075e0eb81a31dc908b61f28f872aee3dea0ebc1b9038a06ee062832b1b5504d60dd8daa813302647c440e1a58a3e1a04ccf7f0092031410b80991b3600cc0eb8ee503523a040a981351f0603841f390df03461d7c7568107113d04d606281d71dca06a4740842d1efe085c03f84451ef60f941ca81a31d5a041c44f875b0f120ea48f09627026a0b6464e41d78132366c2168f7f0092031410b807f0106057406f81d71f0611147bd83e50e7e15dc75692970a26589a0ebcf7f00920f9c2bb92df1d5a1d0c0eb94771c05075e0db8670813310b47bf8049018a085c225844f1f063dec1f6803905a23b940ae80e703ae02643908f2d08ba19c439b8239045a4d047a48c8f04c6081a168cf7f018a06a47408153040202640d68d76840306b433841d79efe0e5401c83ed0092031410b807f00f6020c0ae80e708461c843c487372a463e2c4b88f4903ae026422e86712682098c100409980920fb401c82170e421f6439f807f01060ebca41809910b5080610b8200818b01fc03d80831ec21b3c11b823f1e923cb47c581d70b223b9418180c505a23e0c1758f7f05c210b47c4844f1ef630ec1ca83ab0faa1f343c887d925ca4ffc131845d268219c2170cf83047e031411b8f2d00f6020c03f86cf1e92085c03d928b1d5a0b840a8815705f23a02170c0e7006e011c390874310220b82175c30300f602e47b08237047e0c0c7c48f8b05d6113c33d42eb9ec208fc18180c5046e3cb401b807b010601fc3678f49008e164477282d11f06039c10b82eb0e5a1dfca1382d9002a4f042a58f8709ba359a175c15102be0c22168c30301060b443b68f8885a33d8418182d10106164477282eb25923e22175c45d046e08fc7bd80c51e5a00dc03d808300fe1b3c7a480471f16085c82e928b05d648f47568def19da1d1c3e5873127fe05440af8f7f06133a049aa8f86818b3e2c1fa83f107d63e0c7bd8f7f157a4de41cb80c486073d842c88ee5046e3cb401b807b010601fc3678f49008e08fc7c58d9b06060c240df81b903823a047568def061a0fd41fb83f107d63e0c7c38f7b1efe137416b430d81be085c03d80830e4215d42bb87431f0610b4a3b845d09450c26772815106163a02181c5911dca366c11b8f2d00f6020c03f86cf1e92075c10b8f77060637bc18481bd1d010c2610b807b010601fc367823f046e3cb47a481d70b223b946cd8f77060637bc06f8f8b02a247847c3942f0ebe4984182c1b71d590c0e06f8f490112512c3a3878d25f10b3616685d285fb0c4c08942f9a56638f217ac40912e10bbe11582da85d7037c06c82e11b350b9e041821707b20e4c63042e5a83a46b46f78d7725550b8ea408f7a85c348f46f742d788da46b20fcd293005e07e216ac3f307ce0fb47c38f7f1ef611ec26e91ac85a303dc22380b8859b41b47c442af935e0b345bc82af04fe21d433a8b7e859b0a945b742af86ce430485490bb0c422e245b490bd15190a961b3893e8153047447088c106c602a204bc0f52649010e044804301be00cc04b93c08333066481e427b88da0bd20ccc27b2969050e76e80070569047e21786130bea091448b82a7239a1edc1c48641071a088c1fa815d0aed02a60bc8b82814b0b6400a409d96aa3c1a048c4b1135101060008010803b490c00e8011002a06bc0d191e910a606a40d687151f72010422e8543257e3af47468dfb1b5a3ef40aa8fa48083153c7d6401d802200540d781a3035215042a381e50a5e490c052801d05da048a00ec5912c7a490c42991e91f6e3aec7b68da91e6a007412b866080270d0400340118022001c0098e99248606bc0e28015257a4b0407d8041012251042a38533015207946d48f6d05da54ac04e4091823a46043884041aace35840fa865f0ee20cba008c00700263a6492180110a6e14fc00380a9023e56446b08142802314f40f285410d8e001c0098e99055e490c0d681a3035e18e400a811d21c24b0428f80d504d2004435483110122257c79c8369008102460c98da71ed637dc7a782ed0436254c15240118c560a441888011012102a600381a3024614ccac881988027001c15781af002a0b340f29243002636740548f9080270b4482a92431a3e04bc00983811b4602a47d442d182d6347a166c015000e06bc0d49322855f555400342a584d60abc42e42958e962172149c6ad210a))))) (q (q (q (ReplayFast.packedGroup 6 0x1bc0e1853f1291034e451800b01a6004c00a82530e2a5752129c01300d201bc2a384a881a7004c034806f0952151c03480130016013c025806d0e260af4148800d1bce31f446a4023850a3f02005c1b90682007c45180d3074a002c1b7802306be40f2069c00b1146031c069802380261c04389400b86de004c034801f004601bc36184a900161064238860d04a60482009c01311450ab65978e9c84a70de4129428f8c263792116ce5d0a99085663e88b7053e2352108c04f009a1acc1be900483d70dd40f542078d660dc410341eb8f0225440f54207859e44ba100c28910921c920ebc6152bf5075615a8a65001906ee14f897e833741fc55341838546262209fc6bd023504d624486150c0104ce308848929da42b208fc0151325031630985f5054e091414489171092410a060c44f1ba100ee0ef803a81770ad400640b38c260d9c08f908e8133066c855405f85b20cda021c047232900fe096873c801b02646f78305013237bc0998f8301e2003477280bb1b36037c01980c12252010c7c380b31d0205440228107032205fc216860f1efe0fa4954875f21be07042398b9d13de57642008f8b1ef6017c01f821f1c7a3cb40628f48826702ec060912900863e1c0598e81013237bc0068ee502663ab4650856f099a133ca0e8f7e8267026470140c18eb6003477280b31d0202646f7807f0609010e0068ee501663a040a880991bde06dc756810700861d6c09c40439a0e010ca61811280871d9c3a8912901663a0404c8def001a3b940218f83036e3ab408384f91c7a35fc96c84250d4202ec6cd808b122a1ac48698182817702649b38dee8087003404c8def00860e6c0ba8dab013207046f740b3813206f46f7409981323ab405d800d28d638f405980c1099a06cc0dc8e811af60b64aa18daa8183142405dc0991d5a06e40068ee513de0264756800d1f1202ec7c181b903663a0429180b31b56515c71e80c92c4e111429740bb801a3b946758f86816700047b84099813203040598f6105d23dc2059c09905b204d47408107001a0304195916d05e6199c3d54099801a3b9409f81351d02005404c815101b20df403f82f10eb611743b385490a2a235a04cc01502f202ec00681351d02041c7728151027e0d8c06080b3011e036426685451c6a44aca0796050eb61d9c0c08133021e104c31184cd001a3b940ea81bb02de026428941d58fda1fc484a87b507a24554a1d8afe826704cc06041bb9f0e0aec2a595ea827f03040bc80bb001a250a060c0c11d0204d605981bf001a3ddc6d58271061e3d22060ce3d020a0034772815702f235fc059808f01b204d43a38769018206040c1813f0eb61d4496c8e692a0504fe006807f1dc904d60068ee5025b1d7403f40b3801a3b9443787470eba02cc03f8e80818b0bcc9a640b381660034062830f1b55031618c80b3817602cc1bc829081673d240068ee510de1d1c3c6873b1e5a26240bc800d1dca00546b482f31ee101fe0a89260801b06a474081a3035a06bc7568def1eee041c03f8f49052209c400687470eba1e3444f94010e763d8471e8f2d05da023600a8988801b06a474081ad03463ab40d78f77001a01fc7a4808d1f0e05cc6f78271099a50646bb8d391f0502366f78271099a055426792611efe1d843af87910e92506402e8d77040e3e0c2c2927280ff02cc03f812d1f0d01fe059807f001a13340d48e8103463ab408381ad02aa133c7bf821302720f7c3af8749011902ce03f8263001a06a474081a31d5a041c0d68def01663e1c0aa84cf1efe0fec7c18d77297d02ce03e90f280ff06b46f781a31d5a010c03f8f87018a08542c2812d080e100c1fe80b2825b0034070c4cd256d031603f8f87001a13340d48e8103463ab408381ad1bde011401781d503b23cb401b82112c7e3dfc95b808f080e100c7c18f7b10220e548c540b39efe3e0c7bd839515d901fe0d18ead03523a04083815526b2003426681a91d02133c7bf815503463ab40d68def0086341c3a4808d257a041c0d7807f042a0ce409c875b0ece0f642a4839d0a2a2ce400a88d6811b37bc22e846d19da35dc7c1407f805e08441ee400d83463ab40d68def011e06a47408107035e3ddc0068f87007a1d7c3a4807f1f0635dc408944b283203047bf8f4904c6117404680b3051e068c75681a91d02041c0068f87007a1d7c3a481ad1bde01fc7c188111efe35dc0d78f77011e512c7a4941904c6023427485450a0e03042448d071f16197ca178f2d121e030c59c8a7d002a27c2059c3ff079e3e2c487942f1e5902360d18ead03523a04083800d1f0e00f43ad807f1f06141c0d68def0ebe1d240478d770182120c22e81af1eee512c7a488111efe1e2417292bd1ef63e1c68383d907be0e4c1ce859500e209a49da962680ff068c756800d00fe3e1a006c1a91d02068c7568107035e3ddc0d68def038a010c68384f902e60264006848101f6021464f8f49052209c446888cd11ea04fc2aa853d09be150c26c874f137242c41348761104a233c464832b057e005445f87910f52204c046873b05bd00360b98043001a23ac26e8bce801b06b47c18d7703523a040d18def1efe0c9c10083e7001a0d0c71e4099880e100c1fe832680ff06a47408107007a1d6c3a880fb02f213e40e992c110123d841668e3d011a35eca0f8f891ee2) (ReplayFast.packedGroup 6 0x1bcc4c4836312b61f1a057c613015e0d9c86040af812625d2037c63104263fd4132829907aa032c0374093812621d430982008127405405789d70486078c04981e50d5a573443c87990ff621d43da887710061f5c30980b3050a0d9c12794290a7102ce44281e50bea0a9c356828f0916573443c87990ff621d43da80b309120ae420c84b310f61c9c84a88771006123c08c83f509020a145ad90b3108a146400783bf020e105c530818113121da402186fa8167265c44580b28127078c0f295cd10f61c9c43a909510ee200c43c87a30f3217d415386ad051e046430986390de20b544c482df06d21bec12e82750e26087c28a80b716b621140078587082a024a16ac1e303ca17d415386ad051e122c309837304960b54170833f06a50b8621489ae85ab078c28a80af0de215220f1c1e52b9a21d43da88790ff61e642fa82a70d5a0a3c24584890486078c4c482d506e60b8429f818b0f0e2564ac089be85c3277c4d38429136d0b5615c853f133a225405942b9911e02cc4cc41e38c721bc413181e28487184c3e090070403421405789d680170b2c00540af840204642cf82b910f221d443e87990ff61ed43948243240e223c05980ae84870b5415c887d0e5221d43da88790ff61e6444c80b304850b5615c88790ff621f439488750f6a20dc3cc964f01660b8a15cc20105720d9c17042b9840204642cf89bd240e0b52100c5f5018614f44d089dd048a104c98841198bea0a9c4b48849200e046415c820105c7030c4d042b9a2fa03fa08cc2b90bea0a9c4b48849200e080417081192b9a26d208cc61319020462170c543015d0ae62fa82a712d2212480385991311090e0618b5c82872ce421f8ff504ca32041ce943481ff273c04cc14310ea1c8c43c8243131203fc4ec85f10131090e378863904c625ec0f1c71505bd050e13b90d081ff050c4e987fb0c260ae42cf85a113a2461463280ff16f225ec0f1824320f10ae63fd88370c264c1c2c48b79077e25ec2fa81e30c7a090e4da8481083229820f1c613091241e20a1c7fb12f617d40a1853f136a583c21f41438fde184c4e68c811fea26d41df933081ff1fec309848b20f225ea04cd2fd138101de24b86290c0e0ae482e406d853e2612015cbc5028609f41ac94a300ee00ac54e8369147a07943dd887d0e5225744e3402b80ee09f41ac94a3023a2f1430286ef005605e40c3852f01320d8c9a580c3101601b42d68369152e46a454d409984fa04741ac86050dde00ac2978077178a0dbc0f2811d06b21eec43c883702f220cc2568469030e528c16586c3269603fc405806d0836167c2d683bf03e2162404c8bba805700ac13e407784fa04741ac824300ee07940f190c31042272cb1980c312bd090e0f190c31042050c5ea81e5138e151490c963283c72f140a1827d06b2047406190a702f24e5c5e08077177906260f1852e828702dc13e8143085a57a205bc27d016e0622015c3590055062631c8bcd06b2121205bc1e5016e2f645e28a3f0312050c12180011391090e20882a70bde53240bc851b10321fec0eb8547172d06261538a9f0c2e090c0a185ef0ab21afc20890e32bf102de5e28a3f016e09f41ac84110c2617bc2ac86bf20322a7c121900f0b3101b60c4806d10150b7e31c82a701750a5e0f2829713910b5685489ec85a31ae41344143828609f215dc5451381050e05b8b6f02862722155c6b30e29050e15d863905560b2c1ac87152a8a0a1c0f281cb02860ddc0d1835085570aac5a08a1d0bea0a9c0f282d10f8a1fec0eb87a485a307940e58a1d054e53741c8836306561acc000883085570aec08e81e503960aac5e282cd80025112155c6390e2a0aac2a385450cea282c87f42bb823a1834144c0010dd102de05b8b6e850b25e444880b3133502de31c86f10e2a079451f8613050a2cfc1b382890f8202dca6e42858c1a404c13ec0151391099e1ac80108403184c1004265829653d212fc1f5042a1b8a129c28b0175093e3348663261d02a63108f308017002c05440ff801603fa04dc00b0135085600585aa8423002c66a42078016107a05ec00b017907ee00585b283d7002c13341d380162fca053c00b014d073600588a6832f002ca5c418d80161caa09bc00b04c9034e0059048818f002c2024085801607ea037c00b11c501b600588d880d7002ca1e40698016232a028c00b18bd013e00588b2809b002c426404b801622c2018c00b006100860058084803f002c99f86c50e021bf40f0860711861514385811d0c4e007c826804b06a5007e00581e105960474127824b004214c41cc84bf026e065c19a8333110238c400f807d0d3a53dc1dc404b84fa07241cf40218a623b3a00fd1c125b9004e1c1919e801f13fc0e6855080170d0400781b901a6228c01081e5001601ac028801f0096013403780c70a1620ec69d843b22fe35dc226400f8026034c01081e5001601ac034806d00de577c007851110a1004e036801300d2013c15b80d3031a0032027c8a3002a0b2c010804f03d6097cac1854881a7074c06988a2831b004c10a40d384220052010c3410042007c025804d01a6094c29d8207031a5562103c20704a7034c0e9c0130e29034e45180010682030c451806b00d201b403780c71fd614f44a4400b8016004c035806900de12a406981d300d601a4025804d00da)) (q (ReplayFast.packedGroup 6 0x348c6978d2100a233cc02c8c7900ae03c407b8c63188e2174a3b826304d6117467391c7005e07c202bc55f0ab605bc4b8811880a300241f28d2107e234bc1f68d2307c61f343a186531a564d84964871d08ba311ca3b8c628013014465e87cd0eb2006c649800901aa042405f400980ba31e401c87bf0012349c00d8c93008a0154619806700ae33cc113821b00b6342202bc01b1926011402a87bf0072019c10b80091a4e017463c816f00a232f43e68759039a348c02b8c63036e02fe03f8ca480af0024693805d18f205bc0288cbd0fa21cf43e687d90072015c69080e901ea311c358946b1949015e2ae855b00ad01763e680598eb2006ca008c9280af11841e3400980a232f43df87570036324c02a800918f2040c02b84c3014a3822004c55b0036324c3e687d9022a348401c87bf00a232f402c8ca50eb21d0c3ea87cf008a015402e807902da34240638d2f0212019c111821d044e33446738cf303b207c4131828118c6227c00480be822b133c71d410981be51b4623405da52e017465240518f9a00e402840e98f7e1f5400d8c93008a01542ad83fd11d6085c03380e919e632bc11a8ce717663342030c55b07de0fb41f883e51a4e348c6978d2102e603ec17a8ab919ce3844668405d8f9a01663ac801b1926015493040518036324c022855f0aba068c0d68ca518c6041c0478718808f08ec0a9401b80aa0184693801b19ce04540b3830b1a2e016468e810918f2011c10b821f043634bc679805100d203e407780f51a4632f46318c470a960654138862e808f042463c803500b2347408a801b19ce011c0308d2700aa157c2ad82050f2204fc11b814b19e6054c69183f300ba1cba0a9c40101fa00620a5c115027e08dc2af855b0036339c1028737021231e401a80591a3a0c2c68b804700c2349c02a92811a4610040b28385197904fe2af855b0036339c102878b0efe016468e811502ce0184693855919a238a409f83f307ee348c6978069047e33cc63b8257188d04fe2af855b0036339c102878b0efe15646688e29022a0c1c08482ff0f26207c3c88c79006a016468e8167008e015439780d503a634bc2d282a92a6633ca084c1150036339c2af855b0ab204243f392d705b2334410c928480b301649598c7880b3018469383ef022a0c2c68b81670036339c02a855f0aba156c26180590faa1f343df87910fb21d5c1028209043e086c13182711a5e33cc63189e307fe06c46908ca5078e4a3c22e9341188d045600d8ce700c2349c2af855b1a120874102878b0f124acc63c81151a3a046e1f78058822b342400d8ce7043a157c2ad82050f1601846938793103e031c69792b318f2347c3bf811503f2334208ac55f0ab20b740f740c78ab6156411583f70b4d006e1878d09062e018469380550ab6156400d8d2f04560fdc2d3881f0f620cc416c87e718f20b747f98cd080b315742ac84c30759006e0a5830f1a120c7418b80611a4e30cc00d811b04d21af43f38cd118f20b7457d81e480370c7418b8c330cfe016400d8d2107fe1b0202cc0591a46017607380dd02a632f202cc0d5028a0bd200dc0611a4e0fa4024801b061e342402a855f0ab2016468e8ab70cda33443f3803718f21cb416e8cb480b3018469383e9009201542ae85590072506c03387ad0f7e0eb42618331211631e200dc233061e342418e8319062e01846938c3300ba016411182270cfe04546688cf303b22adc1418d1d0296006c6908ff3064207dc0b1857300d204fc03e85b1056e1f848b3821104620484063842a827f15742ac806913c600846918c6301f203d42308cbd188e152c219849080c305a4030813f19ce0c3c68480590456136ca4d8d2e827f0184619821d0432087c09f8d0919a234bc35c84db09ca0c1c2058224827f087410f8d09293a34ba030d2b318f200d40b480550abe156c0308ce7008e081439b813f197a052c0de8c6301b21c841f1850e827f157c2ad806119ce08143c58047256631e401a855d033a329408281590e35018618783191a12345c0308cbd033a32940b4855d0ab60e0467980f9045e23ac0e681a51a42348c5768c6280c30c6468b830f0706342202ccc33043a08ac1118ce71a5e334418b831d027d01562af855b00c2015465e815702ba054463c8d0919260c3c3f38ce7250601620acc08f02a7069463140598abe156402c405580c2157c2ad855900aa349c0ad815502c231e46498d09061e339c102878b0efe1f9c02cc2d905da016202ac1591926054c684814f18f230cc02a805b99ce0c44089405580c2157c2ad82050f161e343a38055035a318a02ac77f02a634240a78c7900c2157c2ac8055011e02246528c472c463ffc16c805983de334202ac05b00b201542af855d28961c6c68b8107034232920acc05b00c2157c2ad819d034e06946528d1718c6023c0ac8ce7040a1d2ca25415998660c3c18e8d0902b2044c63c4119840a339a059c1cb06ce495a057c0b313e6046405789c8823304644fa40af815e469208cc0b313e626f408c8541178a30dc15d4119a34a218c861915503c502ce06589bd081e185405981e5040227a421a8827139258dc08c420183ca272431f81e38a8227720c0c09312f1032e06589f4823315144eb40cb8126260205bc97d01262782059c42d12b102be4319007015e0b3c30985991856) (q (ReplayFast.packedGroup 6 0x3ee42058239102200841c38dfb01de3dc203dc05d00ce394477e8157006a014c030805903a21deca4e8fc30c5a006a033cd37037e3eb417e869680bb3bf402c8fbd02be06fc0d981bd1f5a3af46fd83c504e23d4c1878696805b3e54111802d1e6d014e02d805d1ca213847de84f11f660fa477e84cd00c201640d981bf1d7a3eb40298105070a45c47b880472af61412030c0d9037a37ea02ec4eb1a6e0b443f3405b837e391a02cd2b303663faa02bcc250a6d01561f783f707d2005c7d78fc31f6611141fc846d04f6240cade84a080a303649b38dfa805f08d47ae9289165a18ac0a4402d9f2a08741158f53156e3f0a014c1ad1bf50096a3b8dfa80370c3c7a9401787d20fbc7d983971f5d002600d8c93004a31e408180291a4e015401e875b00123474017855b00a2117400b8d21005a37a462340518aba157c00d8c93004a31e40818051008a1c6c0048d1d005e100455e8c47011234ac6318445101d00a601780570052318c0048d1d1b2611146954057805e00a42398c62805315742af801b1926009463c810300a201140148c4701121c6c3ad9400805b006c649802518f2040c028802f008a11742378c6301ae022402d40298012347401783b5005200bc00484e71a390096012816f0a6a00ba012c02f0012347400d8c931a4e0154695844519ee4a44690802d07d2009497387e3197a1d8c71a856919490156266802f0012347400d8c93099e0b5c690405180123474017803518f200cc62380511a4e111c2ad89610036324c6f485e11a422d64267893080a303dc200816f11360082017c0091a3a30cc2ad802f1a4e100c028803512c231e40b781130d6a143a028c055036e014202ac0511a46006c6498c6300aa31e4081805d0112311c695802f1a4e348c0048d1d0036324c2278ac129023484943806080ab00bca358d2680a3348c00d8c93194a041c0288c63011e0172028cca500a2021c0458c4701d6002402a8d1c80a3014465e801b1926041c022855f0aba1c6c3ad807e80ab527c6954051801234740178d270806348c00d8c93008a01542af855d02e60164652810700ce311c01980e301161c6c38c873900f6318c0768021042e015c3968c7907ce0144990407b8036324c083805c80af15742af801b19260164652810700ce311c019804501161c6c3c58d2301c6002468e802f1a4e100c02a807b042e1cb402b83f51a5d019e01792af1a4d01660048d1d005e349c20180e10036324c9af8c79020600d4022855f0aba213c3ad875f0e36019c05a8c470112016205ac0091a3a00bc693935f18f200d42018d230036324c0228055032e067c10b8c6301ba437a033c0091a3a006c6498d23005e349c9af8c7900c23484a40842d072e213c3ad91290ec21e142ac83f51a5e06349498cf319a2160c0a08c4680c315742ad8c1480b3067c6314051885a5204690402f805e32f469180091a3a006c649804500aa157c2ae805918f234ac9af80c125ce329462381010066022c38d805d0eb6318c028813a80bb03740048d1d0036324c02280550abe157438d805b0eb61174230813b1a4213348d640598012347400d8c93008a00d40818059099a133c0288d2118c646b406e845d00b6023c0d18ca480b7157c2ae8a6280b3006c6498103006a002468e80450abe1574427875b0e36021c69594a1188e02240458c63036e3292028c0091a3a006c64984cd099e5074690402f99d6348a012c55d0ab6133c1e440098aba156400480251a4e0fbc08d83ab18f210b40178d230866311c6e88ceb197900be0128d270036324c2ad8059194a041c01780511a41016600480251a4e15642ae83ef1a560eac2168568805f00240128d27005e15742ac83ef075610b42368dca805f00946938009023631e400d8c930ab64a5c652810700a200bc6904051a5524b3c08a402f805e00240128d27023631e42ae855907de0eac2168d2b101232f400d8c93252e32940838039008a01542af860f07f623a463184a3188e37ac04780fd03221c6c38c8cf30e8a1cb439c9047053a2172017c009004a349c08d8c790036324c94b8ca5020e156c22e801708da3482012c0251a46101c01794b7197900be0128d23080e00bc8cd8d08805f34ac0128d23001230cc2ae8559005e10b4224843d07560fc46978387070633cc68b8255017900be0128d23070e014467940258aba156400483ed075610cc6238025255e32f2012c55d0ab200241f683ab0866311c0128c79007210b400d8c930206011402a855f0aba48f46319465016a4a2c0438ca50e36063c3bb8745175500960048c330aba15640b7802f1a5e0fc41d5842d0a6a348c2198c47025e044c01280b50d722f3a028c2471a6500be0b7802f0a6a348a017c0511a4215642ae8009005e0eac216816f0866311c94b8ca5247a318c62c949a80a305bc619929b022500be205816f0abe156403283ed07ca348c690806919e600bc65e806101f61e2c0108ab90efe33440f781ed05b2095c0988c46805f05bc0348cf3005e318c55d83871a1100be0b7806919e6102c00d8c93005e034c4b88d091aae339a017c55f0ab603dc623802f19ce09ac14a8202805f03dc623801b192601542c9802f09360a82017c593238e336401784cd03e2098c727813c80131f543e687910e8600241f1806507de0fb41f883e51a4e) (ReplayFast.packedGroup 6 0x21ec393801503ca072c58d822116f23d5c2a840678d8602b400a90f10b32019a05ec221166902d61338014815b02b40f240af8e2a00ea056c0ad0a8227d2056c541002a08840e58015023a14244af8001288a007477b40a58b422e32050c2af1721026e0038715019d025e07f89da811f1c54006405f84e6017c1ab408b8d2a3bb2044c9c7015e2dba041c35b000502060c089c680ff26c4049897680f70d9c3de87ea80f30054aa88466806b00d400640718c2a41e2037cd3d1f1a0e147ad4069953a0a7c51e406794fe00a45ae4065819626ea031c1fd21f21962030c50912be3ae202fc251006100861998335004101761b3897480b70d7c001402d805a09947fa8249049a0b4c46e4059a03a464c086835080af09bc22d40558e22000a029c4fb0d5a2d6c14988010b925832023c6b301c900fe900803c807700ec08e86e70c0a1bac0008379007b0ad401f800c807700ec01e86eb06b23f4c021c25b13e900fe4c48183037500f600086ea807704741eb40359bfe066a017c68b03d500b61bc806e80530b240a14025aa8a0052011c0a10075006e03c81c6802f259c2984003802e000c0238efc8007005c69b81ad1bf6037406b80db1f7236b47b8800304de4af437640038c92000a00bc0291f2a07940128fbd004613ec00b917100aa37ec00d8e8d00a639440818e99001a068c0d7803d1d7a3eb43af808f04da5682014c053004a008cabd81e51f7a13ec00b8fb907e6006c7468e51020600d4195802d093d008e00d8e8d00a63944081814f007e00ba00bc01b1d1a014c7288057002e008c064401783ca005c02b80291f660fec0128fbd00363a340298e510206053c0228d3701f62414251842d0086133427e91ad07b249cc23a8faf072618941738c61075200843df81710eae3e54094822b05b2455c1058fc28087015c00d8e8d00a6394463481a3008500a600b80251f7a006c74680531ca2040c0a7804507d2133c02b802900b603ec02c8faf00ba017c21680a50bbd017e00884a080bb00947de801b1d1a133c1f480531ca2040c282405b80a6394400d8e8d004631a202bc481004a3ef40298e512af6130c7e0844500ae25ba00bc0551bf600947de801b1d1a014c728845d002e11b47a58fb2802f07940128fbd00a6394400d80171d190166200805c802f13f4280801718d101560f2802500aa3ecc02d805880bb085c01681710041016e0128fbd00363a3426780f108e606b401280531ca2006c74680231f8231a4abd84450f2901560f2802500a6394400d8e8d08f6015402d81ad22e203c41fd84a31f821114abd8c6880b7015423d80251f7a006c74680531ca2040c0a784cd09f650747d781270eaa1f4c02c80f107f6018c2518393085a01c202ac02500aa01660d6917080ab06dc0214017804a3ef400d8e8d00a63944081814f00ca0fcc1f783f7002e3ee47d78fc3004608547ca813b0ec21ebc02a9157066101569e484451f8100fe00d8e8d00a63174728402f824e02940944029806a4fd486f80150eaa4b42012c05900363a340298e51004a020404183fd08163ecc7e094011f863ee400d8e8d00a639440a780350eb61d7c3a8802905b60bbc1148f951ee23a6401f802f1fd500fe02f870e8053039c06e80291df90096a5b8024805f015408e8014804b009475e81b91f5a144c0ba8696804b3f0477e80531ca2063c02c8fb900363a340178dad03ca01742668d671f2a0e0c01f88971f5a24540e08483004900be77e80531ca2063c02c8fb900363a34081814f006a00bc266813b1af61d7c16c84dd1f660eec1969594805f3bf40298e51031e006c7468d371ace02c48b682d922ae00bc04b405980b239f477e405980b2010c75e801b1d1a3f048368dad24be0172021cebd00a639440218fc080b3014c02c8e7d0045016673e8509099a3bf402c806100b636b2030c42d00363a340298e510206053c09d875f0fbe1d6c8948d3701be13140568dfb010e3f04222843d08923ebc0308cf9036a076c4f7406188ba11bc4388fb280b30164ac9405b9e8a3f0202cc509099a309420380531ca2006c746851323c205d46bd915705b20c040ee85ce80a7014c028c05110123ee2028c05b00a6006c74680591d7a018406a80f901da03cc0068dfb1b5a01447de815507e6019c22e84611f6646b47d780690eb61d7c894874903564f7c14e941880d3016475e80511f7a006c746815524c1019e00d86bb1d1901869f3805280b7014c69b92e7021e0b449da405380b63af402980511f7a3bf400d8e8d1f8207948b8906d1b5a0174266829680bb38d43ad912902a2022c0bf9271085a1454297405ba7b206e4723405380a601669d7811d1f8201562bd852312cd014e028903d1f8241b48b881e480a3142469b84df0225011e06f80511b59010e8368d968073045c4f0401b83523bf4030805d00a63ef48b88fc100aa016c0d9830b1d7a3eb40de816702be37ec1c28f71008e01a47d78fc3007201fca0c87470086006a029c1bd03663af477e806100b237ec0298fb300ce394401a8157020a016c1858fad070a3dc404d8fb907ce20443a38753024a0b64a56830f1f86010c7a9405382d2014c9a8405d80f63ecc9aa805c80ff09c400d407b80f63e5402e81b31d7a019c7288efd02ae05a40308059269e07448ab87750ef21d0c59394531f86)))) (q (q (ReplayFast.packedGroup 6 0x2401086050ca2008e4fa802304b50086004871500250026009800f06c61c2c15a86b30012551416794ca8013004c38582b50536079402586c30a8e09644ee8981134226f42fa86bf048a104c30a848900e204cc42589ed108200a41ad80088027003c1b18021005e4a84010802f099a004ca42813701fa400c117823520ee166c962937d052e3fba009c021056a1334019800f21ea00bc2db905503ca00dc1b180d108fe17ac97a84cd00961b0c1078211028e1f745028083009e09a428883110026270a01bc03306c6010c1e980370071010e87a82b519020f7201ccc650b6e41540f283cd20c61444304937d13860e0c7914037809616dc82a82b504760af403e83dd073a00dc50280752baa43aa01bc6c303660c1c189922704d2020a019c04b0a9100be15a84cd009618d431b85488043133402580210c52189c2a44021801e0d8c9508021001e010c0258605001e008e4ee89f509660da44c4843f03e6492c4f6840d02f220548784021801e0d8c010898906d200ba010c137047a003c1b184cd0046020c01092a10076012c36180290b760ffc2a480d11b5e14ba010c6c3026e008c041800f05920b64158860506c60794266804b03f616c4019828d0042051418f832304f2083c3428121081a1524042812b2056068c0bb84f90072211440b90c31006208486e855101620e0c7224033a546003a011c605001e0d8c266804b03e610344ee84b300464c5c4f68517103621ec47d802fa54227d2011d5d50496181402586c300c64a84925944d0a92061c042400f8132008c019802f099a003c12c8509052e07944c082a71ee616dc82a8547199a019c36f8fa88067008c0178714804700bc0f28033004613ec04089ca8047003c0178033007a133402581e50a9203447008045006e2614153800d004601fc87b848b1f99008e31b845d0d8610b4306927d00462a5201bc045001e00bc019803d099a012c0f2854901a2380431b845d0d860f44309809310360a4c055911f077e36cc01b807e808b003c0178033007a133402581e50a920344700863708ba12cc36189f10d5a0f4440d8805223e134493e89ad077e36cc01bc26f1b5d00ce01f802f805e079400784cd13020914019828d13ea0f4437b87fd100a21d43da833b0fd619a429c89c8805f268430281e5001e133401b802f12120a344fa83d10dee206c43c911f0f3226bc02289890c5607cc12580a7081a4d141ab4045823e260448489f5051a50fc37d887313d207fc19586a328c60b3c18f81470366017a017c045005e0d2c26692e100961b0c0c48548805f011400784cd04e600bc1ab824b25c21b7c00781e5099a012c2a4802b0a5e13ec03b8bcf1fa100be302804b0d0e00bc41c8548808b047c00784cd0096510414689f508d21bdc0bc887700120d4415f87b3005500de00782c92baa0d648c883510e1626240bc95d313e900ce38595b8801f022435681e50dee21e43cc809909660f4440280371036145c2e885c30066003a01bc049008a135a019c0370066098443f400f83ca022404d809908d205f41e8881b0966145c20b84150ba21c9c00786ad0dee21d43da8805099a0cec162871b0eb604e414b90dc8137026c04c81e501120f4440d84b30a2e105c20a85cd08d21ab437b8877100a1ff44d081790966079402592390056047c27d90b30d421ecc26a810708a20b0c38f409b8132079404483d1103612ccb0c84690d5a447c402809b1352437411684d107ce07940e786f10e2a18e4249812d0fe9026e0f2804b09f600ac9db409980962772044c37d13e901be69e806f07060e1c7b14087a0ca0532033d39d1e3d01968aa89c88097022400a82210112005408e80650096079429f806703160d641659239288a587c00e84a12132182a033c08900ce01940f280ad0a7e021c306852d0396026459a8135143d026630980c5146a12240594087811202b4033861303ca0194025853f16f2426404384370166287a044c06700ca0794056853d0131021e82f8b3480cf019c00a8221015a021c1b38067002a04740f281cb00ca012c378853f173e42ec43d8727163629645bc408780ce005408e81e5039601940258087168e0d64a228d51003a29147fd8b78810f09fc033c065009614f44ea4065810e019c02580ad0de21c5403280150076000400e852301363faa032c04b015a1bc429f8064810f02b402581e522fa21ec39380871152019c29f8b1b03960222043c06703ca13344d78d8b2c65019e02580ad0de21c54306852d083a55b43e4818b0105012e05a80ad0de214f4025836703ca14fc033852d0142021c0e591c91742566c52340879e52275a033c0b5015a1bc4033853d00960d9c0f2853f0d8602f44eb828d052e26f444e88a1130212bc30f90bb048a093c2e388770f860b1c162880309a642cc5ad83c302720efc1e089ed0eb6189459c88610e3612f425d8087006102f605686f100ce000478640b5815a019c08e804b06ce079405a90bb10f61c9c4e481cb16360b345b740b58a7e2e5a033c0150a7a012c056827d06ce047c49689d68097019c05a860508422624056859910ee200c06189c90a7e26f4056818b03ca0a5c4eb88a9078626bc4f6852d083a012c48640b59342019e00a811d059a07940e580150a7e02d4033887b0e4e02fc05e855109f62cca05fc0b500ce) (ReplayFast.packedGroup 6 0x2aa4363802880870054012804910ea1c8c02140498d922fe48788bef0b3200a45544045804a010e9018bbe807f0a1c0344019805e006201dc00b000500d601a80ba800b001402a4039800a2fb201bc0050a1900d6002917a80670014388402f800a1c5a016c0050e2500ae002835e804f00144f94025800a2fda011c005130500760028530803700144fb4017800a2822009c0050a6d0046002857a801f0014681400b800a0d82004c05b000b00140058009009614bc03c40058012004c00881e5001e151c00281cb00350016002800b00460d640048011004a0ad400794a88027002c0088009004a00147754011800a002c0118359023a1c54898400f804619dc005c00f0016151400280128017002400781e5257a0714011811d00961b0c95b8017034600042a480110dfa1bfc0c2800b0326006e0029219257604d4505400b81e6002a00bc00f000a151c009c71500230024011811d000244c400e400f8012000400885450022003c011804b010d00460258023023a001438a801721c1003e007802b0036004c00880050b6e008c08e86c30dfa071a00dc0090026001415a863500461b0c0cc803a8027008c08e800500121c5489894b5207900460118005001221ac17b882c801f0014007808f001e0034004802b29321a44011811d0d861bf437f801b0015003e004891f0012003c0008002801f004c0078009005a001401382ad02f60044025828b0dbe00cc6058367005d00ce004936706fe5564148830f10d900b60078005144a0a7c53f800916a6072c016802f86f20272016c013001e0014512829f14fe00245a981cb26ce0d8c1c0829103860c3c0454027800a003c0099367005a289414f802714fd00b6011803b000a004c9b3804b03ca00b41458027804600ec08e8005001200dc38a400f804e00240f281cb001e3a82013c2a3054e004c00486c303ca072c017826f0066009c53f86370c6a286c1608a2a8067008c004906d007603dc93f86c304de1204153811d000a012c0bd828b0c6e18d431892c7092a295452783b306ce37540528a5c805f002402581e500264d9c011811d000a00bc019817b051600d401bc37f26b600043774035800a02bc0114033804600ec00481cb054e001478b8489278e286a017c009054e07940e582a326ce00cc36d802f004e29fc01a8a2b0a8e151450d8939143d00d69b386c30582286c31b8241006a36ba017c00903960a9c025817b005e0e3a019c023001200cc69d8a8905d2000a019c2a7054600cc0138a7f144612242458a1b1432151c6d78a2b006b150c1df8a1d00a6287a019c2a70012012c0bd8011005f122451b854714aa150c5e282a51485004e01780090046004c002804b107640f41748dab06aa0e1c750817b06f2094a017c013000a002401782a716a6072c81e8023001220ec1798570805f008c0028009144a0a8c53f883b207a0ba41bc8072802700247ef8013000a1b0c15581e88027004c0178005144a0a8c0198a7f06f201ba019ca7f00123f7c01186df05d20de43cd402f800a004c1538b53053e29fc38a800903963f7c011837f005621b404e8d8305da095c8b24027800a012c51082a71699004e0048fdf00460014025802703ca072c016828b0a8a0dfc015886d1b063bbc176850922ca004c12b92ba805b244c004402b80020022013c0050e290046002804b149a0a9c5fe400f92220022005c6c301723ff430681de800b002402586c30016008c00781e5004e1c2c60781cb0002001c00881a9034606bc0d692bd0b2247a45b2817b11120184564800505a21ae41648329066a01ac10340278012008c302811d0511003e004800b03ca072c011804b001e009c5a7867915621abc35680c317c1009e00781e50012072c005802300961b0c0138ab1005618640148c068057003c025800b03ca00240e5802715620d9c12280230dea1f0c410838b0656028c5f0922b1789009e1b382450c421f0c838400f83ca00240118e5b0002001c00881a3035e06b48f48b3f004e2cec20c84970a8657f45a49031077e003c5ad40278012079472d86c3094e4554355881b16ba0f44014802680470054004400b8012005401193290012012c00584cd005a00ac53481e525761ab40e58090805b008c994802c8017008c9948a4714d2079451f802d0d72002a016c00914d2079472d8a268047012c529400980122602005c35900150026011802d1396002415d402d8046002402586c313822f14015899b0f4200b416884ad21da150c4d9402d8046012c015899b001227044c7807b03ce2f440168a9e8047026400489d7004615148aa881b10f600244eb89f50c3e1be417140238012131a010c71503a9006615a8034801f2004401909510ee21142e490848013003c266804b001200840198019007a003401190730a91008e01182a7005d00663028033004200240078363099a012c0068385006e2624315865d0cb200e42048dab293a08fc2a4882f08da006201cc00d07020d8c266804b257a16440b28e7d042a496448d8f9a806f0da403640338042559c01f40198032467a017c9f106ce267a011c05d130900860108009001e012c4fa871506d20d9c30289891342008c1b690730b3e042a010c1e500961c2c12c89dd130217d41538547137a075c425909500c9004e7b583851ded0026007804b0026)) (q (ReplayFast.packedGroup 4 0x160058004801b00a41b7801b00520034010824b210e05e40c580b70046261459b89ca8043003c0104023806200a400680970d5a024c8da8978803700a40068023003500c60618028805f15040194011a0320042011c093004500b635980328027004c12c400d8c720032015c25f04b1008631c803c803f007c12c4007800e096200bc1f504b1004e00b80148023023400889890026005e00f8040802700ac4c440118186003400980110041004e00b8259005e0b7a008c00d04b223fc01682df13fd00361bb8011001a00bc00080468023004c0089019001a0232008d34b0d661b2408e81e1209a47a40e4804f0bb6178c04f80310732004402b86a4802700d4a278013001a09642a384a112ca3eda01ad22d006a003480c89890026068c04a805929a100d600690192022330c4c48013034602543f394d080330dc41678036801b00bc2a28263241e096400c8039006a003450189fb184200fa01cc6b3007100ae0008004805300ac0028009005e00a4004802b03ca0dec2a0801d1f5615140218ef9070a3db432a85091dbd010e00e92bf052e3eea014c02b000a26244d0836500520074ac240298a820012012c9d7004a151c5d08015029a15042568be126760112012c02517f200540218b49008a218c8619007099243c40548be117de) (q (ReplayFast.packedGroup 3 0x4001800700060054164800b05f64af4026800920d2004c019802a80130054164800b05f60cd417f8237257a01ac004802f03460074091400b8016000e00780028017001c0b590551012002c006801720d20022006c01502d6047401680330d8a071a005c00f00a1001601389810bfe0334002803100521bc4019803b059609dc0059583131218848de400b93ba00c401285c1000b0014014800d018627d42a0801f0a8e05340888843095a218c861800b16f2269c61f89a2801744344ee40058052002c00285410d660ddc00e934b1f56006416780112032068c0db81b31df211f41918881070a083493482b31ed9) (ReplayFast.packedGroup 0 0xa)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34481 : (runProg 6 (evenMask 217) (s34481,get4 s34481 0) p34481).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1.H1 := by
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
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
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
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
  have Z148 := (m.upC 3 0 [1, 7] (by decide))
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
  have Z242 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z291 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z307 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z322 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z323 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z327 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z330 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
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
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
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
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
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
  have Z744 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z750 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z752 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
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
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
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
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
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
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1776 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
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
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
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
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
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
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2442 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2445 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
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
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2600 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2606 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2609 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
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
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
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
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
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
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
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
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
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
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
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
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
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
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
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
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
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
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3977 := (m.poolC true [13, 21] [1] 0 0 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z3993 := (m.poolC true [13, 28] [1] 0 0 (by decide))
  have Z3994 := (m.poolC true [13, 28] [1] 1 0 (by decide))
  have Z4002 := (m.poolC true [13, 37] [1] 1 0 (by decide))
  have Z4003 := (m.poolC true [13, 37] [2] 0 0 (by decide))
  have Z4006 := (m.poolC true [13, 38] [1] 1 0 (by decide))
  have Z4007 := (m.poolC true [13, 38] [2] 0 0 (by decide))
  have Z4011 := (m.poolC true [13, 41] [2] 0 0 (by decide))
  have Z4018 := (m.poolC true [13, 44] [1] 1 0 (by decide))
  have Z4019 := (m.poolC true [13, 44] [2] 0 0 (by decide))
  have Z4030 := (m.poolC true [13, 50] [1] 1 0 (by decide))
  have Z4031 := (m.poolC true [13, 50] [2] 0 0 (by decide))
  have Z4034 := (m.poolC true [13, 55] [1] 1 0 (by decide))
  have Z4037 := (m.poolC true [13, 59] [1] 0 0 (by decide))
  have Z4038 := (m.poolC true [13, 59] [1] 1 0 (by decide))
  have Z4039 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4040 := (m.poolC true [13, 59] [2] 0 1 (by decide))
  have Z4042 := (m.poolC true [13, 61] [1] 1 0 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4124 := (m.poolC true [21, 22] [2] 0 1 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4176 := (m.poolC true [21, 55] [2] 0 1 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4192 := (m.poolC true [22, 25] [2] 0 1 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4208 := (m.poolC true [22, 37] [2] 0 1 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4212 := (m.poolC true [22, 38] [2] 0 1 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4224 := (m.poolC true [22, 44] [2] 0 1 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4240 := (m.poolC true [22, 55] [2] 0 1 (by decide))
  have Z4241 := (m.poolC true [22, 59] [1] 0 0 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4243 := (m.poolC true [22, 59] [2] 0 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4378 := (m.poolC true [28, 38] [1] 1 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4394 := (m.poolC true [28, 47] [1] 1 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4413 := (m.poolC true [28, 61] [1] 0 0 (by decide))
  have Z4415 := (m.poolC true [28, 61] [2] 0 0 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4491 := (m.poolC true [37, 49] [2] 0 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4526 := (m.poolC true [38, 47] [1] 1 0 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4544 := (m.poolC true [38, 59] [2] 0 1 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4589 := (m.poolC true [42, 44] [1] 0 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [2] 0 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4609 := (m.poolC true [42, 59] [1] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [1] 1 0 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4662 := (m.poolC true [47, 59] [1] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [2] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4684 := (m.poolC true [49, 59] [2] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4693 := (m.poolC true [50, 55] [1] 0 0 (by decide))
  have Z4695 := (m.poolC true [50, 55] [2] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4697 := (m.poolC true [50, 59] [1] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4721 := (m.poolC true [59, 61] [1] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [2] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4752 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [22, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [38, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [38, 50, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [38, 50, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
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
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6077 := (m.poolC false [6, 39] [48] 0 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6309 := (m.poolC false [15, 29] [48] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6361 := (m.poolC false [17, 29] [48] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6377 := (m.poolC false [17, 39] [48] 0 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6379 := (m.poolC false [17, 39] [60] 0 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6455 := (m.poolC false [23, 29] [60] 0 0 (by decide))
  have Z6456 := (m.poolC false [23, 29] [60] 0 1 (by decide))
  have Z6457 := (m.poolC false [23, 30] [48] 0 0 (by decide))
  have Z6469 := (m.poolC false [23, 39] [48] 0 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6536 := (m.poolC false [29, 30] [60] 0 1 (by decide))
  have Z6537 := (m.poolC false [29, 33] [48] 0 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6541 := (m.poolC false [29, 34] [48] 0 0 (by decide))
  have Z6545 := (m.poolC false [29, 39] [48] 0 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6561 := (m.poolC false [29, 51] [48] 0 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6565 := (m.poolC false [29, 63] [48] 0 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [5, 10, 29] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [6, 27, 45] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [6, 29, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 45] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 45] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  intro h30 h32 h46 h60 h64 h78 h79 h86 h91 h96 h106 h111 h112 h124
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u15 := (R u79 Z705 79)
  have u27 := (R u91 Z1341 91)
  have u47 := (R u111 Z2401 111)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s34481 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3718,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z938 u27 27),(R Z5065 u86 86),(R Z938 u27 27),(R Z938 u27 27)⟩,⟨(R u68 Z1857 68),Z5823,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u53 Z2763 53),(R Z7008 u64 64),(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R u68 Z172 68),(R Z3982 u78 78),(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1161,Z5233,Z1161,Z1161⟩,⟨Z2030,Z6150,Z2030,Z2030⟩,⟨(R u121 Z2934 121),(R Z7237 u64 64),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z387,Z4406,Z387,Z387⟩,⟨Z1340,Z5382,Z1340,Z1340⟩,⟨Z2253,(R Z6478 u46 46),Z2253,Z2253⟩,⟨(R u111 Z3247 111),Z7455,(R u111 Z3247 111),(R u111 Z3247 111)⟩⟩,⟨⟨(R Z620 u15 15),(R (R (R (R Z4765 u60 60) u78 78) u86 86) u124 124),(R Z620 u15 15),(R Z620 u15 15)⟩,⟨(R u32 Z1611 32),Z5686,(R u32 Z1611 32),(R u32 Z1611 32)⟩,⟨Z2609,Z6781,Z2609,Z2609⟩,⟨Z3491,(R Z7674 u46 46),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3758,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u4 Z982 4),(R Z5107 u86 86),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u117 Z1909 117),(R (R Z5861 u60 60) u124 124),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u53 Z2821 53),(R Z7072 u30 30),(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u65 Z219 65),(R (R (R Z4039 u60 60) u78 78) u124 124),(R u65 Z219 65),(R u65 Z219 65)⟩,⟨Z1186,(R Z5275 u106 106),Z1186,Z1186⟩,⟨(R Z2077 u112 112),Z6238,(R Z2077 u112 112),(R Z2077 u112 112)⟩,⟨(R u57 Z2956 57),(R Z7306 u64 64),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨Z453,(R (R (R Z4578 u60 60) u106 106) u124 124),Z453,Z453⟩,⟨(R u91 Z1389 91),Z5414,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R u111 Z2323 111),(R Z6541 u30 30),(R u111 Z2323 111),(R u111 Z2323 111)⟩,⟨Z3327,(R (R Z7485 u46 46) u64 64),Z3327,Z3327⟩⟩,⟨⟨(R u79 Z734 79),(R (R (R Z4823 u60 60) u78 78) u124 124),(R u79 Z734 79),(R u79 Z734 79)⟩,⟨Z1706,(R (R Z5722 u60 60) u124 124),Z1706,Z1706⟩,⟨Z2667,(R Z6838 u64 64),Z2667,Z2667⟩,⟨Z3538,(R Z7723 u46 46),Z3538,Z3538⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3803,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1023,(R (R Z5156 u86 86) u106 106),Z1023,Z1023⟩,⟨Z1957,Z5978,Z1957,Z1957⟩,⟨(R Z2883 u64 64),Z7123,(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R Z303 u15 15),Z4198,(R Z303 u15 15),(R Z303 u15 15)⟩,⟨(R u57 Z1242 57),(R (R Z5304 u60 60) u124 124),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2140,Z6322,Z2140,Z2140⟩,⟨(R u57 (R u53 Z3123 53) 57),(R Z7369 u64 64),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R u91 Z522 91),Z4642,(R u91 Z522 91),(R u91 Z522 91)⟩,⟨(R Z1472 u30 30),(R Z5550 u106 106),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨(R u111 (R u79 Z2443 79) 111),(R Z6638 u46 46),(R u111 (R u79 Z2443 79) 111),(R u111 (R u79 Z2443 79) 111)⟩,⟨Z3380,(R Z7557 u46 46),Z3380,Z3380⟩⟩,⟨⟨(R u111 (R u79 Z751 79) 111),(R (R Z4859 u78 78) u106 106),(R u111 (R u79 Z751 79) 111),(R u111 (R u79 Z751 79) 111)⟩,⟨Z1776,(R Z5760 u106 106),Z1776,Z1776⟩,⟨(R u53 Z2721 53),(R Z6877 u64 64),(R u53 Z2721 53),(R u53 Z2721 53)⟩,⟨Z3614,(R (R (R Z7765 u30 30) u46 46) u64 64),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3868,(R u4 Z155 4),(R u4 Z155 4)⟩,⟨(R Z1101 u30 30),(R (R (R Z5184 u60 60) u86 86) u124 124),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨Z1984,Z6054,Z1984,Z1984⟩,⟨Z2911,(R Z7162 u64 64),Z2911,Z2911⟩⟩,⟨⟨(R u4 Z346 4),Z4270,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1315,Z5359,Z1315,Z1315⟩,⟨(R u111 Z2222 111),Z6394,(R u111 Z2222 111),(R u111 Z2222 111)⟩,⟨Z3202,Z7428,Z3202,Z3202⟩⟩,⟨⟨(R u4 Z566 4),(R (R Z4697 u60 60) u124 124),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R (R (R Z1552 u78 78) u86 86) u96 96),Z5582,(R (R (R Z1552 u78 78) u86 86) u96 96),(R (R (R Z1552 u78 78) u86 86) u96 96)⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6722,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3428,(R Z7642 u64 64),Z3428,Z3428⟩⟩,⟨⟨(R u65 Z851 65),(R Z4882 u78 78),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1817,(R (R Z5793 u60 60) u124 124),Z1817,Z1817⟩,⟨(R u117 Z2744 117),(R Z6945 u64 64),(R u117 Z2744 117),(R u117 Z2744 117)⟩,⟨Z3649,(R Z7823 u46 46),Z3649,Z3649⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3726,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R Z943 u27 27),(R Z5071 u86 86),(R Z943 u27 27),(R Z943 u27 27)⟩,⟨(R u68 Z1863 68),(R (R Z5832 u60 60) u124 124),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u117 Z2784 117),(R (R Z7033 u46 46) u64 64),(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨(R u1 Z176 1),(R Z4002 u78 78),(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1165,(R Z5251 u112 112),Z1165,Z1165⟩,⟨Z2038,Z6170,Z2038,Z2038⟩,⟨(R u121 Z2939 121),(R Z7252 u30 30),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u65 Z415 65),Z4480,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u91 Z1372 91),Z5388,(R u91 Z1372 91),(R u91 Z1372 91)⟩,⟨(R (R (R Z2289 u106 106) u112 112) u124 124),(R Z6493 u30 30),(R (R (R Z2289 u106 106) u112 112) u124 124),(R (R (R Z2289 u106 106) u112 112) u124 124)⟩,⟨Z3259,(R Z7464 u46 46),Z3259,Z3259⟩⟩,⟨⟨(R u79 Z639 79),(R (R (R Z4781 u60 60) u78 78) u124 124),(R u79 Z639 79),(R u79 Z639 79)⟩,⟨(R (R u32 (R Z1628 u30 30) 32) u64 64),(R (R Z5699 u60 60) u124 124),(R (R u32 (R Z1628 u30 30) 32) u64 64),(R (R u32 (R Z1628 u30 30) 32) u64 64)⟩,⟨Z2634,(R Z6792 u64 64),Z2634,Z2634⟩,⟨Z3498,(R (R Z7684 u46 46) u64 64),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3762,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u4 Z989 4),(R Z5113 u86 86),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u117 Z1917 117),(R (R Z5866 u60 60) u124 124),(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u117 Z2835 117),(R Z7085 u30 30),(R u117 Z2835 117),(R u117 Z2835 117)⟩⟩,⟨⟨Z248,(R Z4122 u86 86),Z248,Z248⟩,⟨Z1198,(R (R Z5282 u60 60) u124 124),Z1198,Z1198⟩,⟨(R Z2081 u112 112),Z6266,(R Z2081 u112 112),(R Z2081 u112 112)⟩,⟨Z2999,Z7334,Z2999,Z2999⟩⟩,⟨⟨Z464,Z4591,Z464,Z464⟩,⟨(R u91 Z1393 91),(R Z5522 u106 106),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R u111 Z2336 111),(R Z6550 u30 30),(R u111 Z2336 111),(R u111 Z2336 111)⟩,⟨Z3339,Z7503,Z3339,Z3339⟩⟩,⟨⟨(R u111 (R u79 Z738 79) 111),(R (R Z4842 u78 78) u112 112),(R u111 (R u79 Z738 79) 111),(R u111 (R u79 Z738 79) 111)⟩,⟨Z1734,(R (R (R Z5735 u60 60) u112 112) u124 124),Z1734,Z1734⟩,⟨(R Z2691 u60 60),(R (R Z6844 u30 30) u46 46),(R Z2691 u60 60),(R Z2691 u60 60)⟩,⟨Z3566,(R Z7736 u30 30),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3826,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u117 Z1062 117),(R Z5163 u86 86),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z1964,(R Z5990 u30 30),Z1964,Z1964⟩,⟨Z2895,(R Z7131 u30 30),Z2895,Z2895⟩⟩,⟨⟨(R u79 Z316 79),Z4212,(R u79 Z316 79),(R u79 Z316 79)⟩,⟨(R u121 (R u91 Z1265 91) 121),(R (R Z5311 u60 60) u124 124),(R u121 (R u91 Z1265 91) 121),(R u121 (R u91 Z1265 91) 121)⟩,⟨(R Z2159 u46 46),Z6342,(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨(R u121 (R u117 Z3149 117) 121),(R Z7388 u46 46),(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨(R u91 Z535 91),(R (R (R Z4662 u60 60) u112 112) u124 124),(R u91 Z535 91),(R u91 Z535 91)⟩,⟨Z1479,(R (R Z5556 u60 60) u124 124),Z1479,Z1479⟩,⟨(R (R u111 Z2448 111) u112 112),Z6666,(R (R u111 Z2448 111) u112 112),(R (R u111 Z2448 111) u112 112)⟩,⟨Z3386,(R Z7577 u64 64),Z3386,Z3386⟩⟩,⟨⟨Z773,(R (R (R (R Z4865 u60 60) u78 78) u106 106) u124 124),Z773,Z773⟩,⟨Z1789,(R Z5767 u106 106),Z1789,Z1789⟩,⟨(R u53 Z2728 53),(R Z6891 u30 30),(R u53 Z2728 53),(R u53 Z2728 53)⟩,⟨Z3619,(R Z7781 u64 64),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3876,(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z1134,(R (R (R Z5191 u60 60) u86 86) u124 124),Z1134,Z1134⟩,⟨(R Z2001 u47 47),Z6078,(R Z2001 u47 47),(R Z2001 u47 47)⟩,⟨(R u57 Z2918 57),(R Z7172 u64 64),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u4 Z353 4),(R Z4286 u112 112),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1326,Z5364,Z1326,Z1326⟩,⟨(R u111 Z2226 111),Z6422,(R u111 Z2226 111),(R u111 Z2226 111)⟩,⟨Z3206,Z7439,Z3206,Z3206⟩⟩,⟨⟨(R u68 Z581 68),(R (R Z4721 u60 60) u124 124),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R u32 Z1562 32),(R (R Z5660 u60 60) u124 124),(R u32 Z1562 32),(R u32 Z1562 32)⟩,⟨Z2560,Z6734,Z2560,Z2560⟩,⟨Z3445,(R Z7646 u30 30),Z3445,Z3445⟩⟩,⟨⟨Z882,(R (R (R Z4891 u60 60) u78 78) u124 124),Z882,Z882⟩,⟨(R u4 Z1827 4),(R (R Z5804 u60 60) u124 124),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u117 Z2750 117),(R Z6972 u30 30),(R u117 Z2750 117),(R u117 Z2750 117)⟩,⟨Z3675,(R Z7836 u64 64),Z3675,Z3675⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3732,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u91 Z958 91),(R Z5080 u86 86),(R u91 Z958 91),(R u91 Z958 91)⟩,⟨(R u53 Z1879 53),(R (R (R Z5840 u60 60) u112 112) u124 124),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u53 Z2807 53),(R Z7049 u46 46),(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u65 Z202 65),(R (R Z4011 u78 78) u106 106),(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1176,(R Z5261 u112 112),Z1176,Z1176⟩,⟨Z2052,Z6190,Z2052,Z2052⟩,⟨(R u121 Z2944 121),(R Z7264 u64 64),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4526 u112 112),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u91 Z1376 91),Z5395,(R u91 Z1376 91),(R u91 Z1376 91)⟩,⟨(R (R Z2293 u112 112) u124 124),(R Z6518 u46 46),(R (R Z2293 u112 112) u124 124),(R (R Z2293 u112 112) u124 124)⟩,⟨(R (R (R Z3313 u96 96) u112 112) u124 124),(R Z7470 u46 46),(R (R (R Z3313 u96 96) u112 112) u124 124),(R (R (R Z3313 u96 96) u112 112) u124 124)⟩⟩,⟨⟨Z654,(R Z4791 u78 78),Z654,Z654⟩,⟨(R (R u32 (R Z1632 u30 30) 32) u64 64),(R (R Z5706 u60 60) u124 124),(R (R u32 (R Z1632 u30 30) 32) u64 64),(R (R u32 (R Z1632 u30 30) 32) u64 64)⟩,⟨Z2648,(R Z6808 u30 30),Z2648,Z2648⟩,⟨Z3505,(R Z7692 u30 30),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3780,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u68 Z1004 68),(R (R (R Z5135 u60 60) u86 86) u124 124),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z1931,(R (R Z5872 u60 60) u124 124),Z1931,Z1931⟩,⟨(R u117 Z2845 117),Z7098,(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨Z254,(R (R Z4150 u86 86) u106 106),Z254,Z254⟩,⟨Z1218,(R (R Z5289 u60 60) u124 124),Z1218,Z1218⟩,⟨(R u57 Z2089 57),Z6286,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u121 Z3036 121),(R Z7349 u46 46),(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R Z490 u106 106),(R (R Z4609 u60 60) u124 124),(R Z490 u106 106),(R Z490 u106 106)⟩,⟨(R (R Z1418 u27 27) u60 60),(R (R Z5529 u60 60) u124 124),(R (R Z1418 u27 27) u60 60),(R (R Z1418 u27 27) u60 60)⟩,⟨(R (R (R Z2397 u78 78) u106 106) u112 112),(R Z6562 u30 30),(R (R (R Z2397 u78 78) u106 106) u112 112),(R (R (R Z2397 u78 78) u106 106) u112 112)⟩,⟨Z3353,(R Z7522 u30 30),Z3353,Z3353⟩⟩,⟨⟨(R u79 Z742 79),(R Z4848 u78 78),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1744,(R (R Z5744 u60 60) u124 124),Z1744,Z1744⟩,⟨Z2704,(R Z6852 u46 46),Z2704,Z2704⟩,⟨Z3587,(R Z7748 u30 30),Z3587,Z3587⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3831,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u117 Z1069 117),(R Z5168 u86 86),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z1969,(R Z6014 u46 46),Z1969,Z1969⟩,⟨Z2903,(R (R Z7136 u30 30) u64 64),Z2903,Z2903⟩⟩,⟨⟨(R u79 Z327 79),(R Z4228 u112 112),(R u79 Z327 79),(R u79 Z327 79)⟩,⟨(R u121 (R u91 Z1276 91) 121),Z5336,(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨(R Z2210 u47 47),(R Z6361 u30 30),(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨(R (R (R Z3181 u30 30) u46 46) u64 64),(R Z7401 u30 30),(R (R (R Z3181 u30 30) u46 46) u64 64),(R (R (R Z3181 u30 30) u46 46) u64 64)⟩⟩,⟨⟨(R u4 Z551 4),Z4678,(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1496,Z5564,Z1496,Z1496⟩,⟨(R (R (R Z2477 u46 46) u47 47) u64 64),(R Z6686 u64 64),(R (R (R Z2477 u46 46) u47 47) u64 64),(R (R (R Z2477 u46 46) u47 47) u64 64)⟩,⟨Z3413,(R (R Z7593 u30 30) u46 46),Z3413,Z3413⟩⟩,⟨⟨(R Z780 u15 15),(R Z4870 u78 78),(R Z780 u15 15),(R Z780 u15 15)⟩,⟨Z1802,(R (R (R Z5780 u60 60) u106 106) u124 124),Z1802,Z1802⟩,⟨(R u53 Z2735 53),Z6910,(R u53 Z2735 53),(R u53 Z2735 53)⟩,⟨Z3635,(R Z7790 u64 64),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3880,(R u68 Z164 68),(R u68 Z164 68)⟩,⟨Z1146,Z5204,Z1146,Z1146⟩,⟨(R u111 Z2011 111),(R Z6098 u64 64),(R u111 Z2011 111),(R u111 Z2011 111)⟩,⟨(R u57 Z2926 57),Z7193,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u68 Z367 68),Z4310,(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1330,(R (R Z5370 u60 60) u124 124),Z1330,Z1330⟩,⟨(R u111 Z2233 111),Z6442,(R u111 Z2233 111),(R u111 Z2233 111)⟩,⟨Z3211,(R Z7445 u30 30),Z3211,Z3211⟩⟩,⟨⟨(R u68 Z589 68),(R (R Z4726 u60 60) u124 124),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R u91 Z1592 91),(R Z5671 u106 106),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2585,(R Z6754 u30 30),Z2585,Z2585⟩,⟨Z3456,(R (R Z7651 u30 30) u64 64),Z3456,Z3456⟩⟩,⟨⟨Z890,(R Z4900 u78 78),Z890,Z890⟩,⟨(R u4 Z1834 4),Z5809,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u53 Z2755 53),(R Z6988 u46 46),(R u53 Z2755 53),(R u53 Z2755 53)⟩,⟨Z3686,(R (R Z7851 u46 46) u64 64),Z3686,Z3686⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3738,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u4 Z973 4),(R Z5103 u86 86),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u117 Z1900 117),(R (R (R Z5850 u60 60) u112 112) u124 124),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u53 Z2817 53),(R Z7064 u46 46),(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u65 Z212 65),(R Z4031 u78 78),(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1181,(R Z5269 u106 106),Z1181,Z1181⟩,⟨Z2062,Z6214,Z2062,Z2062⟩,⟨(R u57 Z2952 57),(R (R Z7289 u46 46) u64 64),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4544 u60 60) u124 124),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u91 Z1384 91),(R (R Z5405 u60 60) u124 124),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R (R Z2318 u46 46) u47 47),(R Z6534 u30 30),(R (R Z2318 u46 46) u47 47),(R (R Z2318 u46 46) u47 47)⟩,⟨Z3317,(R Z7478 u64 64),Z3317,Z3317⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R Z4815 u78 78),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨(R u65 Z1694 65),(R Z5716 u106 106),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2661,(R Z6825 u46 46),Z2661,Z2661⟩,⟨Z3531,(R Z7704 u64 64),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3795,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u68 Z1012 68),(R (R (R Z5145 u60 60) u86 86) u124 124),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R Z1949 u46 46),Z5962,(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨Z2859,Z7112,Z2859,Z2859⟩⟩,⟨⟨(R (R Z280 u78 78) u86 86),(R (R (R Z4178 u60 60) u86 86) u124 124),(R (R Z280 u78 78) u86 86),(R (R Z280 u78 78) u86 86)⟩,⟨(R (R Z1232 u86 86) u96 96),(R (R (R Z5295 u60 60) u112 112) u124 124),(R (R Z1232 u86 86) u96 96),(R (R Z1232 u86 86) u96 96)⟩,⟨(R u121 Z2125 121),Z6302,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u121 (R u91 Z3041 91) 121),(R Z7357 u30 30),(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨(R (R Z514 u15 15) u27 27),Z4626,(R (R Z514 u15 15) u27 27),(R (R Z514 u15 15) u27 27)⟩,⟨Z1458,Z5538,Z1458,Z1458⟩,⟨(R u111 Z2438 111),(R Z6614 u46 46),(R u111 Z2438 111),(R u111 Z2438 111)⟩,⟨Z3372,Z7533,Z3372,Z3372⟩⟩,⟨⟨(R u111 (R u79 Z747 79) 111),(R (R Z4852 u78 78) u112 112),(R u111 (R u79 Z747 79) 111),(R u111 (R u79 Z747 79) 111)⟩,⟨(R Z1762 u106 106),(R (R Z5751 u60 60) u124 124),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2715,(R Z6865 u46 46),Z2715,Z2715⟩,⟨Z3594,(R (R Z7758 u30 30) u64 64),Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u4 Z149 4),Z3841,(R u4 Z149 4),(R u4 Z149 4)⟩,⟨Z1095,(R (R (R (R Z5175 u60 60) u86 86) u112 112) u124 124),Z1095,Z1095⟩,⟨Z1974,Z6034,Z1974,Z1974⟩,⟨Z2907,(R Z7151 u64 64),Z2907,Z2907⟩⟩,⟨⟨(R u4 Z339 4),(R (R Z4242 u60 60) u124 124),(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1288,(R Z5353 u106 106),Z1288,Z1288⟩,⟨(R u111 Z2216 111),Z6378,(R u111 Z2216 111),(R u111 Z2216 111)⟩,⟨Z3197,(R Z7413 u30 30),Z3197,Z3197⟩⟩,⟨⟨(R u4 Z560 4),Z4692,(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1533,(R (R Z5574 u60 60) u124 124),Z1533,Z1533⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6716,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3422,(R Z7623 u46 46),Z3422,Z3422⟩⟩,⟨⟨(R u65 Z840 65),(R Z4874 u78 78),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1813,(R (R (R Z5787 u60 60) u106 106) u124 124),Z1813,Z1813⟩,⟨(R u117 Z2740 117),Z6934,(R u117 Z2740 117),(R u117 Z2740 117)⟩,⟨Z3642,Z7803,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3884,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1156,Z5226,Z1156,Z1156⟩,⟨(R u111 Z2020 111),(R Z6129 u30 30),(R u111 Z2020 111),(R u111 Z2020 111)⟩,⟨(R u121 Z2930 121),(R Z7211 u46 46),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u68 Z377 68),(R Z4382 u106 106),(R u68 Z377 68),(R u68 Z377 68)⟩,⟨Z1336,(R Z5378 u106 106),Z1336,Z1336⟩,⟨Z2242,(R Z6456 u30 30),Z2242,Z2242⟩,⟨(R (R Z3235 u47 47) u64 64),(R (R Z7449 u30 30) u46 46),(R (R Z3235 u47 47) u64 64),(R (R Z3235 u47 47) u64 64)⟩⟩,⟨⟨Z599,(R (R (R Z4758 u78 78) u86 86) u106 106),Z599,Z599⟩,⟨(R u91 (R u79 Z1596 79) 91),(R (R Z5677 u60 60) u124 124),(R u91 (R u79 Z1596 79) 91),(R u91 (R u79 Z1596 79) 91)⟩,⟨Z2602,(R Z6769 u30 30),Z2602,Z2602⟩,⟨Z3471,(R Z7663 u46 46),Z3471,Z3471⟩⟩,⟨⟨Z914,(R Z5057 u86 86),Z914,Z914⟩,⟨(R u68 Z1848 68),(R (R Z5815 u60 60) u124 124),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u53 Z2759 53),(R (R Z6997 u30 30) u46 46),(R u53 Z2759 53),(R u53 Z2759 53)⟩,Z3696⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3719,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z940,(R (R Z5066 u86 86) u112 112),Z940,Z940⟩,⟨(R u68 Z1859 68),(R (R Z5825 u60 60) u124 124),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u117 Z2780 117),(R Z7015 u64 64),(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩,⟨⟨(R u68 Z173 68),(R Z3984 u78 78),(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1162,Z5247,Z1162,Z1162⟩,⟨Z2032,(R Z6154 u46 46),Z2032,Z2032⟩,⟨(R u121 Z2936 121),(R Z7244 u46 46),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4410 u60 60) u124 124),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u91 Z1368 91),Z5385,(R u91 Z1368 91),(R u91 Z1368 91)⟩,⟨Z2264,Z6486,Z2264,Z2264⟩,⟨(R u111 Z3254 111),(R Z7457 u46 46),(R u111 Z3254 111),(R u111 Z3254 111)⟩⟩,⟨⟨(R Z621 u15 15),(R (R Z4766 u78 78) u86 86),(R Z621 u15 15),(R Z621 u15 15)⟩,⟨(R u32 Z1612 32),(R (R (R Z5690 u60 60) u112 112) u124 124),(R u32 Z1612 32),(R u32 Z1612 32)⟩,⟨Z2611,(R Z6783 u30 30),Z2611,Z2611⟩,⟨Z3493,(R Z7677 u64 64),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3759,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u4 Z984 4),(R (R Z5108 u86 86) u112 112),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u117 Z1911 117),(R (R Z5863 u60 60) u124 124),(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u53 Z2822 53),Z7077,(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨Z225,(R (R (R Z4040 u60 60) u78 78) u124 124),Z225,Z225⟩,⟨(R u32 Z1191 32),(R Z5276 u106 106),(R u32 Z1191 32),(R u32 Z1191 32)⟩,⟨(R Z2078 u112 112),Z6246,(R Z2078 u112 112),(R Z2078 u112 112)⟩,⟨(R u121 Z2977 121),(R Z7310 u30 30),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z459,(R Z4586 u106 106),Z459,Z459⟩,⟨(R u91 Z1390 91),(R (R Z5416 u60 60) u124 124),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u111 Z2325 111),(R Z6545 u30 30),(R u111 Z2325 111),(R u111 Z2325 111)⟩,⟨Z3331,(R Z7488 u64 64),Z3331,Z3331⟩⟩,⟨⟨(R u111 (R u79 Z735 79) 111),(R Z4838 u78 78),(R u111 (R u79 Z735 79) 111),(R u111 (R u79 Z735 79) 111)⟩,⟨Z1712,Z5723,Z1712,Z1712⟩,⟨Z2670,(R Z6839 u30 30),Z2670,Z2670⟩,⟨Z3540,(R Z7726 u64 64),Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3806,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u53 Z1027 53),(R Z5157 u86 86),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z1959,Z5982,Z1959,Z1959⟩,⟨Z2890,(R Z7124 u46 46),Z2890,Z2890⟩⟩,⟨⟨Z304,Z4206,Z304,Z304⟩,⟨(R u57 Z1244 57),(R (R Z5307 u60 60) u124 124),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2151,Z6326,Z2151,Z2151⟩,⟨(R u121 (R u117 Z3136 117) 121),(R Z7379 u46 46),(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨Z523,Z4646,Z523,Z523⟩,⟨Z1475,Z5551,Z1475,Z1475⟩,⟨(R u111 (R u79 Z2445 79) 111),Z6646,(R u111 (R u79 Z2445 79) 111),(R u111 (R u79 Z2445 79) 111)⟩,⟨Z3382,(R (R Z7563 u46 46) u64 64),Z3382,Z3382⟩⟩,⟨⟨(R u79 Z752 79),(R (R Z4862 u78 78) u106 106),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1782,(R Z5764 u106 106),Z1782,Z1782⟩,⟨(R u53 Z2724 53),(R (R Z6880 u46 46) u64 64),(R u53 Z2724 53),(R u53 Z2724 53)⟩,⟨Z3615,(R (R Z7768 u30 30) u64 64),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3873,(R u4 Z156 4),(R u4 Z156 4)⟩,⟨Z1129,(R (R (R Z5187 u60 60) u86 86) u124 124),Z1129,Z1129⟩,⟨Z1990,(R Z6061 u30 30),Z1990,Z1990⟩,⟨(R u57 Z2914 57),(R Z7163 u46 46),(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u4 Z347 4),(R Z4274 u106 106),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1316,(R (R Z5360 u60 60) u124 124),Z1316,Z1316⟩,⟨Z2223,(R Z6398 u64 64),Z2223,Z2223⟩,⟨Z3203,(R Z7430 u46 46),Z3203,Z3203⟩⟩,⟨⟨(R u68 Z574 68),(R (R Z4698 u60 60) u124 124),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1553,(R (R Z5584 u60 60) u124 124),Z1553,Z1553⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6725,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3430,(R Z7643 u30 30),Z3430,Z3430⟩⟩,⟨⟨Z859,(R (R Z4885 u78 78) u112 112),Z859,Z859⟩,⟨Z1818,Z5794,Z1818,Z1818⟩,⟨(R u117 Z2745 117),Z6953,(R u117 Z2745 117),(R u117 Z2745 117)⟩,⟨Z3651,(R (R Z7829 u46 46) u64 64),Z3651,Z3651⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3727,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u91 Z948 91),(R Z5072 u86 86),(R u91 Z948 91),(R u91 Z948 91)⟩,⟨(R u68 Z1864 68),Z5834,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u117 Z2785 117),Z7038,(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨(R u1 Z180 1),(R Z4003 u78 78),(R u1 Z180 1),(R u1 Z180 1)⟩,⟨Z1167,Z5254,Z1167,Z1167⟩,⟨Z2044,Z6174,Z2044,Z2044⟩,⟨(R u121 Z2941 121),(R (R Z7253 u30 30) u46 46),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u65 Z418 65),Z4491,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u91 Z1373 91),Z5389,(R u91 Z1373 91),(R u91 Z1373 91)⟩,⟨(R (R Z2290 u106 106) u112 112),(R Z6494 u30 30),(R (R Z2290 u106 106) u112 112),(R (R Z2290 u106 106) u112 112)⟩,⟨Z3292,(R Z7467 u64 64),Z3292,Z3292⟩⟩,⟨⟨(R u79 Z641 79),(R Z4787 u78 78),(R u79 Z641 79),(R u79 Z641 79)⟩,⟨(R (R u32 (R Z1629 u30 30) 32) u64 64),(R (R Z5702 u60 60) u124 124),(R (R u32 (R Z1629 u30 30) 32) u64 64),(R (R u32 (R Z1629 u30 30) 32) u64 64)⟩,⟨Z2639,(R Z6796 u30 30),Z2639,Z2639⟩,⟨Z3500,(R Z7687 u64 64),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3763,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u4 Z990 4),(R Z5114 u86 86),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z1919,(R (R Z5867 u60 60) u124 124),Z1919,Z1919⟩,⟨(R u117 Z2836 117),(R Z7091 u46 46),(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩,⟨⟨Z249,(R Z4124 u86 86),Z249,Z249⟩,⟨(R u32 Z1200 32),Z5283,(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨(R Z2082 u112 112),Z6270,(R Z2082 u112 112),(R Z2082 u112 112)⟩,⟨(R u57 Z3010 57),(R Z7339 u46 46),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨Z469,Z4592,Z469,Z469⟩,⟨Z1394,Z5523,Z1394,Z1394⟩,⟨Z2346,(R (R Z6553 u30 30) u46 46),Z2346,Z2346⟩,⟨Z3341,(R Z7508 u46 46),Z3341,Z3341⟩⟩,⟨⟨(R u79 Z739 79),(R Z4843 u78 78),(R u79 Z739 79),(R u79 Z739 79)⟩,⟨Z1735,(R Z5737 u112 112),Z1735,Z1735⟩,⟨(R Z2692 u60 60),(R Z6846 u30 30),(R Z2692 u60 60),(R Z2692 u60 60)⟩,⟨Z3581,(R (R Z7737 u30 30) u46 46),Z3581,Z3581⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3827,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u117 Z1064 117),(R Z5164 u86 86),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1965,Z6002,Z1965,Z1965⟩,⟨Z2899,(R Z7132 u30 30),Z2899,Z2899⟩⟩,⟨⟨(R u79 Z321 79),(R Z4214 u106 106),(R u79 Z321 79),(R u79 Z321 79)⟩,⟨(R u121 Z1268 121),(R Z5330 u106 106),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R Z2161 u46 46),(R Z6346 u64 64),(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨Z3158,(R Z7391 u64 64),Z3158,Z3158⟩⟩,⟨⟨(R u91 (R u79 Z538 79) 91),(R (R (R Z4664 u60 60) u112 112) u124 124),(R u91 (R u79 Z538 79) 91),(R u91 (R u79 Z538 79) 91)⟩,⟨Z1481,Z5557,Z1481,Z1481⟩,⟨Z2472,(R Z6670 u64 64),Z2472,Z2472⟩,⟨Z3388,(R Z7588 u30 30),Z3388,Z3388⟩⟩,⟨⟨(R u32 Z774 32),(R (R Z4867 u78 78) u106 106),(R u32 Z774 32),(R u32 Z774 32)⟩,⟨Z1790,(R (R (R (R Z5771 u60 60) u106 106) u112 112) u124 124),Z1790,Z1790⟩,⟨(R u53 Z2729 53),Z6892,(R u53 Z2729 53),(R u53 Z2729 53)⟩,⟨Z3620,(R Z7783 u46 46),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3877,(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z1135,Z5197,Z1135,Z1135⟩,⟨(R u111 Z2005 111),Z6082,(R u111 Z2005 111),(R u111 Z2005 111)⟩,⟨(R u57 Z2920 57),Z7179,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u68 Z361 68),Z4298,(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1327,Z5365,Z1327,Z1327⟩,⟨(R u111 Z2228 111),Z6426,(R u111 Z2228 111),(R u111 Z2228 111)⟩,⟨Z3207,(R Z7440 u46 46),Z3207,Z3207⟩⟩,⟨⟨(R u68 Z583 68),(R (R Z4722 u60 60) u124 124),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨Z1568,Z5662,Z1568,Z1568⟩,⟨Z2576,(R Z6738 u30 30),Z2576,Z2576⟩,⟨Z3446,(R Z7647 u30 30),Z3446,Z3446⟩⟩,⟨⟨Z885,(R Z4894 u78 78),Z885,Z885⟩,⟨(R u4 Z1828 4),Z5806,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u117 Z2751 117),Z6976,(R u117 Z2751 117),(R u117 Z2751 117)⟩,⟨Z3677,(R (R Z7839 u46 46) u64 64),Z3677,Z3677⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3733,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u91 Z961 91),(R Z5084 u86 86),(R u91 Z961 91),(R u91 Z961 91)⟩,⟨(R u53 Z1885 53),(R (R (R Z5844 u60 60) u112 112) u124 124),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u53 Z2808 53),(R Z7052 u64 64),(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R u65 Z206 65),(R Z4018 u78 78),(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1177,Z5264,Z1177,Z1177⟩,⟨Z2053,(R Z6193 u30 30),Z2053,Z2053⟩,⟨(R u121 Z2945 121),(R Z7271 u64 64),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u65 Z427 65),Z4530,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u91 Z1377 91),Z5396,(R u91 Z1377 91),(R u91 Z1377 91)⟩,⟨(R (R (R Z2294 u106 106) u112 112) u124 124),Z6526,(R (R (R Z2294 u106 106) u112 112) u124 124),(R (R (R Z2294 u106 106) u112 112) u124 124)⟩,⟨(R (R Z3314 u96 96) u112 112),(R Z7473 u64 64),(R (R Z3314 u96 96) u112 112),(R (R Z3314 u96 96) u112 112)⟩⟩,⟨⟨Z657,(R (R (R Z4796 u60 60) u78 78) u124 124),Z657,Z657⟩,⟨Z1659,(R Z5709 u106 106),Z1659,Z1659⟩,⟨Z2649,Z6809,Z2649,Z2649⟩,⟨Z3506,(R (R Z7693 u30 30) u46 46),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3782,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u68 Z1006 68),(R Z5137 u86 86),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z1937,(R Z5914 u30 30),Z1937,Z1937⟩,⟨(R u117 Z2846 117),(R Z7108 u30 30),(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨(R (R Z275 u78 78) u86 86),(R Z4154 u86 86),(R (R Z275 u78 78) u86 86),(R (R Z275 u78 78) u86 86)⟩,⟨(R (R Z1229 u86 86) u96 96),Z5290,(R (R Z1229 u86 86) u96 96),(R (R Z1229 u86 86) u96 96)⟩,⟨(R u57 Z2095 57),(R Z6290 u64 64),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 (R u91 Z3038 91) 121),(R Z7352 u64 64),(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨(R (R Z491 u78 78) u106 106),(R (R Z4610 u60 60) u124 124),(R (R Z491 u78 78) u106 106),(R (R Z491 u78 78) u106 106)⟩,⟨(R u91 Z1422 91),(R Z5532 u106 106),(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R (R Z2398 u78 78) u112 112),(R (R Z6565 u30 30) u64 64),(R (R Z2398 u78 78) u112 112),(R (R Z2398 u78 78) u112 112)⟩,⟨Z3355,(R Z7526 u30 30),Z3355,Z3355⟩⟩,⟨⟨(R u111 (R u79 Z744 79) 111),(R (R Z4849 u78 78) u106 106),(R u111 (R u79 Z744 79) 111),(R u111 (R u79 Z744 79) 111)⟩,⟨Z1750,(R (R Z5747 u60 60) u124 124),Z1750,Z1750⟩,⟨Z2705,(R Z6855 u64 64),Z2705,Z2705⟩,⟨Z3589,(R (R Z7753 u30 30) u64 64),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3832,(R u4 Z144 4),(R u4 Z144 4)⟩,⟨(R Z1070 u86 86),(R (R (R Z5169 u60 60) u86 86) u124 124),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z1970,Z6022,Z1970,Z1970⟩,⟨Z2904,Z7139,Z2904,Z2904⟩⟩,⟨⟨Z330,Z4238,Z330,Z330⟩,⟨(R u121 (R u91 Z1277 91) 121),Z5338,(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨(R Z2212 u47 47),(R Z6362 u30 30),(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨(R (R (R Z3182 u30 30) u46 46) u64 64),Z7403,(R (R (R Z3182 u30 30) u46 46) u64 64),(R (R (R Z3182 u30 30) u46 46) u64 64)⟩⟩,⟨⟨(R u4 Z554 4),(R (R Z4682 u60 60) u124 124),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1497,(R Z5568 u112 112),Z1497,Z1497⟩,⟨(R (R (R Z2478 u46 46) u47 47) u64 64),(R Z6694 u46 46),(R (R (R Z2478 u46 46) u47 47) u64 64),(R (R (R Z2478 u46 46) u47 47) u64 64)⟩,⟨Z3415,(R (R Z7596 u30 30) u64 64),Z3415,Z3415⟩⟩,⟨⟨(R (R (R Z810 u78 78) u96 96) u112 112),(R Z4871 u78 78),(R (R (R Z810 u78 78) u96 96) u112 112),(R (R (R Z810 u78 78) u96 96) u112 112)⟩,⟨Z1803,(R (R (R Z5783 u60 60) u106 106) u124 124),Z1803,Z1803⟩,⟨(R u53 Z2736 53),(R Z6916 u64 64),(R u53 Z2736 53),(R u53 Z2736 53)⟩,⟨Z3637,(R (R Z7793 u46 46) u64 64),Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3881,(R u68 Z165 68),(R u68 Z165 68)⟩,⟨Z1151,(R (R Z5205 u60 60) u124 124),Z1151,Z1151⟩,⟨(R u111 Z2012 111),Z6106,(R u111 Z2012 111),(R u111 Z2012 111)⟩,⟨(R u57 Z2927 57),Z7197,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u68 Z371 68),Z4312,(R u68 Z371 68),(R u68 Z371 68)⟩,⟨Z1331,Z5372,Z1331,Z1331⟩,⟨(R u111 Z2234 111),(R Z6453 u30 30),(R u111 Z2234 111),(R u111 Z2234 111)⟩,⟨(R (R Z3232 u47 47) u64 64),(R Z7446 u30 30),(R (R Z3232 u47 47) u64 64),(R (R Z3232 u47 47) u64 64)⟩⟩,⟨⟨(R u68 Z590 68),(R (R Z4752 u78 78) u86 86),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R u79 Z1593 79),Z5672,(R u79 Z1593 79),(R u79 Z1593 79)⟩,⟨Z2599,Z6755,Z2599,Z2599⟩,⟨Z3458,Z7655,Z3458,Z3458⟩⟩,⟨⟨Z899,(R (R (R Z4901 u60 60) u78 78) u124 124),Z899,Z899⟩,⟨(R u4 Z1836 4),(R (R Z5811 u60 60) u124 124),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u53 Z2756 53),(R Z6991 u64 64),(R u53 Z2756 53),(R u53 Z2756 53)⟩,Z3689⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3739,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u4 Z976 4),(R Z5104 u86 86),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u117 Z1903 117),(R (R (R Z5851 u60 60) u112 112) u124 124),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u53 Z2818 53),(R Z7067 u64 64),(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u65 Z213 65),(R Z4034 u78 78),(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1182,(R Z5272 u106 106),Z1182,Z1182⟩,⟨Z2066,(R Z6218 u46 46),Z2066,Z2066⟩,⟨(R u57 Z2953 57),Z7295,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z436,Z4546,Z436,Z436⟩,⟨(R u91 Z1385 91),Z5408,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R (R Z2319 u46 46) u47 47),(R Z6536 u30 30),(R (R Z2319 u46 46) u47 47),(R (R Z2319 u46 46) u47 47)⟩,⟨Z3319,(R Z7479 u46 46),Z3319,Z3319⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R (R Z4816 u78 78) u106 106),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨(R u65 Z1698 65),Z5717,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2662,(R Z6828 u64 64),Z2662,Z2662⟩,⟨Z3533,(R Z7717 u64 64),Z3533,Z3533⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3799,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u68 Z1013 68),(R (R Z5149 u86 86) u106 106),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R Z1950 u46 46),Z5966,(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨Z2878,(R Z7114 u46 46),Z2878,Z2878⟩⟩,⟨⟨Z281,(R Z4186 u86 86),Z281,Z281⟩,⟨(R Z1233 u96 96),(R Z5297 u112 112),(R Z1233 u96 96),(R Z1233 u96 96)⟩,⟨(R u121 Z2126 121),Z6306,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u57 (R u53 Z3110 53) 57),(R (R Z7358 u30 30) u46 46),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R Z515 u15 15),Z4630,(R Z515 u15 15),(R Z515 u15 15)⟩,⟨(R Z1469 u30 30),(R (R Z5539 u60 60) u124 124),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R u111 Z2439 111),(R Z6626 u64 64),(R u111 Z2439 111),(R u111 Z2439 111)⟩,⟨Z3373,(R Z7538 u64 64),Z3373,Z3373⟩⟩,⟨⟨(R u79 Z748 79),(R Z4855 u78 78),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R Z1763 u106 106),(R Z5756 u106 106),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R Z2716 u124 124),(R Z6870 u46 46),(R Z2716 u124 124),(R Z2716 u124 124)⟩,⟨Z3595,(R (R Z7759 u30 30) u46 46),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3854,(R u4 Z152 4),(R u4 Z152 4)⟩,⟨(R Z1098 u30 30),(R Z5179 u86 86),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨Z1975,Z6042,Z1975,Z1975⟩,⟨Z2908,(R Z7154 u46 46),Z2908,Z2908⟩⟩,⟨⟨(R u4 Z340 4),(R (R Z4243 u60 60) u124 124),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1296,Z5354,Z1296,Z1296⟩,⟨Z2219,Z6379,Z2219,Z2219⟩,⟨Z3198,Z7414,Z3198,Z3198⟩⟩,⟨⟨(R u4 Z561 4),Z4693,(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R (R (R Z1547 u78 78) u86 86) u96 96),Z5577,(R (R (R Z1547 u78 78) u86 86) u96 96),(R (R (R Z1547 u78 78) u86 86) u96 96)⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6718,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3424,(R Z7633 u30 30),Z3424,Z3424⟩⟩,⟨⟨(R u65 Z843 65),(R Z4875 u78 78),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1814,(R Z5788 u106 106),Z1814,Z1814⟩,⟨(R u117 Z2741 117),(R Z6936 u30 30),(R u117 Z2741 117),(R u117 Z2741 117)⟩,⟨Z3644,Z7806,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3885,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1157,(R Z5228 u112 112),Z1157,Z1157⟩,⟨(R u111 Z2021 111),(R Z6130 u30 30),(R u111 Z2021 111),(R u111 Z2021 111)⟩,⟨(R u121 Z2931 121),(R Z7214 u64 64),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u68 Z378 68),Z4386,(R u68 Z378 68),(R u68 Z378 68)⟩,⟨Z1337,(R (R (R Z5379 u60 60) u106 106) u124 124),Z1337,Z1337⟩,⟨Z2243,Z6457,Z2243,Z2243⟩,⟨(R Z3237 u47 47),(R Z7451 u30 30),(R Z3237 u47 47),(R Z3237 u47 47)⟩⟩,⟨⟨Z609,(R (R Z4759 u78 78) u86 86),Z609,Z609⟩,⟨(R u91 Z1597 91),Z5679,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2606,Z6774,Z2606,Z2606⟩,⟨Z3472,(R Z7666 u64 64),Z3472,Z3472⟩⟩,⟨⟨(R Z915 u86 86),(R Z5062 u86 86),(R Z915 u86 86),(R Z915 u86 86)⟩,⟨(R u68 Z1851 68),Z5816,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u53 Z2760 53),(R (R Z7000 u30 30) u64 64),(R u53 Z2760 53),(R u53 Z2760 53)⟩,Z3710⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3722,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R Z941 u27 27),(R Z5069 u86 86),(R Z941 u27 27),(R Z941 u27 27)⟩,⟨(R u68 Z1860 68),Z5828,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u117 Z2781 117),(R Z7023 u46 46),(R u117 Z2781 117),(R u117 Z2781 117)⟩⟩,⟨⟨(R u68 Z174 68),(R Z3993 u78 78),(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1163,(R Z5248 u106 106),Z1163,Z1163⟩,⟨Z2033,Z6162,Z2033,Z2033⟩,⟨(R u121 Z2937 121),(R Z7247 u64 64),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u1 Z392 1),Z4413,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u91 Z1369 91),Z5386,(R u91 Z1369 91),(R u91 Z1369 91)⟩,⟨(R Z2266 u60 60),(R Z6490 u64 64),(R Z2266 u60 60),(R Z2266 u60 60)⟩,⟨(R u111 Z3256 111),Z7459,(R u111 Z3256 111),(R u111 Z3256 111)⟩⟩,⟨⟨(R Z625 u15 15),(R (R Z4767 u78 78) u86 86),(R Z625 u15 15),(R Z625 u15 15)⟩,⟨(R u32 Z1614 32),(R Z5692 u112 112),(R u32 Z1614 32),(R u32 Z1614 32)⟩,⟨Z2613,Z6787,Z2613,Z2613⟩,⟨Z3495,(R Z7678 u46 46),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3760,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u4 Z986 4),(R Z5111 u86 86),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u117 Z1913 117),Z5864,(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u117 Z2833 117),(R Z7078 u46 46),(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨Z228,(R Z4042 u78 78),Z228,Z228⟩,⟨(R u32 Z1193 32),Z5277,(R u32 Z1193 32),(R u32 Z1193 32)⟩,⟨Z2079,(R Z6253 u30 30),Z2079,Z2079⟩,⟨(R u121 Z2979 121),(R Z7316 u46 46),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z461,(R Z4588 u106 106),Z461,Z461⟩,⟨(R u91 Z1391 91),Z5417,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R u111 Z2332 111),(R Z6546 u30 30),(R u111 Z2332 111),(R u111 Z2332 111)⟩,⟨Z3333,Z7499,Z3333,Z3333⟩⟩,⟨⟨(R u79 Z736 79),(R (R Z4839 u78 78) u106 106),(R u79 Z736 79),(R u79 Z736 79)⟩,⟨Z1724,Z5724,Z1724,Z1724⟩,⟨Z2689,(R Z6842 u30 30),Z2689,Z2689⟩,⟨Z3547,(R (R Z7729 u46 46) u64 64),Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3808,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u53 Z1032 53),(R Z5161 u86 86),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z1961,Z5986,Z1961,Z1961⟩,⟨Z2893,(R Z7127 u64 64),Z2893,Z2893⟩⟩,⟨⟨(R Z306 u15 15),Z4208,(R Z306 u15 15),(R Z306 u15 15)⟩,⟨(R u57 Z1253 57),Z5309,(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2152,Z6330,Z2152,Z2152⟩,⟨(R u121 (R u117 Z3142 117) 121),(R Z7384 u46 46),(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨(R u91 (R u79 Z525 79) 91),(R Z4650 u112 112),(R u91 (R u79 Z525 79) 91),(R u91 (R u79 Z525 79) 91)⟩,⟨Z1476,Z5553,Z1476,Z1476⟩,⟨(R u111 (R u79 Z2446 79) 111),Z6654,(R u111 (R u79 Z2446 79) 111),(R u111 (R u79 Z2446 79) 111)⟩,⟨Z3384,(R Z7568 u30 30),Z3384,Z3384⟩⟩,⟨⟨Z758,(R (R Z4863 u78 78) u106 106),Z758,Z758⟩,⟨Z1787,(R (R (R Z5765 u60 60) u106 106) u124 124),Z1787,Z1787⟩,⟨(R u53 Z2725 53),(R Z6883 u64 64),(R u53 Z2725 53),(R u53 Z2725 53)⟩,⟨Z3617,(R Z7775 u64 64),Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3874,(R u4 Z157 4),(R u4 Z157 4)⟩,⟨Z1131,(R Z5189 u86 86),Z1131,Z1131⟩,⟨Z1996,Z6070,Z1996,Z1996⟩,⟨(R u57 Z2916 57),(R Z7166 u64 64),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u4 Z351 4),Z4278,(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1320,Z5362,Z1320,Z1320⟩,⟨Z2224,Z6402,Z2224,Z2224⟩,⟨Z3204,(R Z7433 u64 64),Z3204,Z3204⟩⟩,⟨⟨(R u68 Z577 68),Z4714,(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R u32 Z1555 32),(R (R Z5585 u60 60) u124 124),(R u32 Z1555 32),(R u32 Z1555 32)⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z6727 u46 46),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3441,(R Z7644 u30 30),Z3441,Z3441⟩⟩,⟨⟨Z864,(R (R (R (R Z4886 u60 60) u78 78) u112 112) u124 124),Z864,Z864⟩,⟨(R u4 Z1822 4),Z5795,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u117 Z2747 117),(R Z6967 u46 46),(R u117 Z2747 117),(R u117 Z2747 117)⟩,⟨Z3671,(R Z7833 u46 46),Z3671,Z3671⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3729,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u91 Z952 91),(R Z5077 u86 86),(R u91 Z952 91),(R u91 Z952 91)⟩,⟨Z1871,(R (R Z5835 u60 60) u124 124),Z1871,Z1871⟩,⟨(R u117 Z2787 117),(R Z7043 u30 30),(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R u1 Z182 1),(R Z4006 u78 78),(R u1 Z182 1),(R u1 Z182 1)⟩,⟨Z1172,(R (R Z5255 u60 60) u124 124),Z1172,Z1172⟩,⟨Z2047,Z6178,Z2047,Z2047⟩,⟨(R u121 Z2942 121),(R (R Z7256 u30 30) u64 64),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4502 u60 60) u124 124),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u91 Z1374 91),Z5393,(R u91 Z1374 91),(R u91 Z1374 91)⟩,⟨(R (R (R Z2291 u106 106) u112 112) u124 124),Z6510,(R (R (R Z2291 u106 106) u112 112) u124 124),(R (R (R Z2291 u106 106) u112 112) u124 124)⟩,⟨(R (R Z3311 u112 112) u124 124),Z7468,(R (R Z3311 u112 112) u124 124),(R (R Z3311 u112 112) u124 124)⟩⟩,⟨⟨(R Z650 u78 78),(R Z4788 u78 78),(R Z650 u78 78),(R Z650 u78 78)⟩,⟨(R (R u32 (R Z1630 u30 30) 32) u64 64),Z5704,(R (R u32 (R Z1630 u30 30) 32) u64 64),(R (R u32 (R Z1630 u30 30) 32) u64 64)⟩,⟨Z2646,Z6798,Z2646,Z2646⟩,⟨Z3501,(R Z7688 u30 30),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3776,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u68 Z999 68),(R (R Z5128 u86 86) u106 106),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1924,(R (R Z5869 u60 60) u124 124),Z1924,Z1924⟩,⟨(R u117 Z2843 117),(R Z7094 u64 64),(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨Z250,(R Z4126 u86 86),Z250,Z250⟩,⟨(R u32 Z1202 32),Z5284,(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨Z2083,Z6274,Z2083,Z2083⟩,⟨(R u57 Z3011 57),(R Z7342 u64 64),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R Z487 u78 78),Z4598,(R Z487 u78 78),(R Z487 u78 78)⟩,⟨(R u32 Z1405 32),(R Z5525 u112 112),(R u32 Z1405 32),(R u32 Z1405 32)⟩,⟨Z2382,(R (R Z6554 u30 30) u46 46),Z2382,Z2382⟩,⟨Z3351,(R Z7511 u64 64),Z3351,Z3351⟩⟩,⟨⟨(R u111 (R u79 Z740 79) 111),(R Z4845 u78 78),(R u111 (R u79 Z740 79) 111),(R u111 (R u79 Z740 79) 111)⟩,⟨Z1736,(R (R Z5740 u60 60) u124 124),Z1736,Z1736⟩,⟨Z2693,(R (R Z6847 u30 30) u64 64),Z2693,Z2693⟩,⟨Z3585,(R (R Z7740 u30 30) u64 64),Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3829,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u117 Z1065 117),(R (R Z5165 u86 86) u112 112),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z1966,Z6006,Z1966,Z1966⟩,⟨Z2900,(R (R Z7133 u30 30) u46 46),Z2900,Z2900⟩⟩,⟨⟨(R u79 Z322 79),Z4220,(R u79 Z322 79),(R u79 Z322 79)⟩,⟨(R u121 Z1271 121),Z5331,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2189,Z6350,Z2189,Z2189⟩,⟨(R (R Z3179 u46 46) u64 64),(R (R Z7394 u46 46) u64 64),(R (R Z3179 u46 46) u64 64),(R (R Z3179 u46 46) u64 64)⟩⟩,⟨⟨Z546,(R Z4670 u112 112),Z546,Z546⟩,⟨Z1490,Z5562,Z1490,Z1490⟩,⟨(R (R (R Z2475 u46 46) u47 47) u64 64),(R Z6674 u46 46),(R (R (R Z2475 u46 46) u47 47) u64 64),(R (R (R Z2475 u46 46) u47 47) u64 64)⟩,⟨Z3390,(R Z7591 u30 30),Z3390,Z3390⟩⟩,⟨⟨(R u32 Z777 32),(R Z4868 u78 78),(R u32 Z777 32),(R u32 Z777 32)⟩,⟨Z1792,(R (R (R Z5776 u60 60) u106 106) u124 124),Z1792,Z1792⟩,⟨(R u53 Z2731 53),(R Z6897 u46 46),(R u53 Z2731 53),(R u53 Z2731 53)⟩,⟨Z3632,(R Z7786 u64 64),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3878,(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z1137,Z5199,Z1137,Z1137⟩,⟨(R u111 Z2008 111),(R Z6086 u46 46),(R u111 Z2008 111),(R u111 Z2008 111)⟩,⟨(R u57 Z2921 57),(R Z7184 u46 46),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u68 Z365 68),(R (R Z4302 u60 60) u124 124),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1328,(R Z5366 u112 112),Z1328,Z1328⟩,⟨Z2230,Z6430,Z2230,Z2230⟩,⟨Z3208,(R Z7443 u64 64),Z3208,Z3208⟩⟩,⟨⟨(R u68 Z586 68),(R (R Z4723 u60 60) u124 124),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R u91 Z1590 91),(R Z5664 u106 106),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2581,(R Z6744 u46 46),Z2581,Z2581⟩,⟨Z3451,(R (R Z7648 u30 30) u46 46),Z3451,Z3451⟩⟩,⟨⟨Z887,(R (R (R Z4895 u60 60) u78 78) u124 124),Z887,Z887⟩,⟨(R u4 Z1831 4),Z5807,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u117 Z2752 117),(R Z6978 u46 46),(R u117 Z2752 117),(R u117 Z2752 117)⟩,⟨Z3682,(R (R Z7845 u46 46) u64 64),Z3682,Z3682⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3735,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z966,(R (R (R Z5085 u60 60) u86 86) u124 124),Z966,Z966⟩,⟨(R u53 Z1888 53),(R (R (R Z5847 u60 60) u112 112) u124 124),(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨(R u53 Z2809 53),Z7053,(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R u65 Z207 65),(R Z4019 u78 78),(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1179,(R (R Z5265 u60 60) u124 124),Z1179,Z1179⟩,⟨Z2056,Z6206,Z2056,Z2056⟩,⟨Z2946,(R Z7277 u64 64),Z2946,Z2946⟩⟩,⟨⟨(R u65 Z428 65),Z4538,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u91 Z1378 91),(R Z5399 u112 112),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2295,(R Z6530 u64 64),Z2295,Z2295⟩,⟨(R (R (R Z3315 u96 96) u112 112) u124 124),Z7474,(R (R (R Z3315 u96 96) u112 112) u124 124),(R (R (R Z3315 u96 96) u112 112) u124 124)⟩⟩,⟨⟨Z663,(R Z4797 u78 78),Z663,Z663⟩,⟨(R u1 Z1663 1),(R Z5713 u106 106),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2659,(R Z6819 u30 30),Z2659,Z2659⟩,⟨Z3527,(R (R Z7696 u30 30) u64 64),Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3787,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u68 Z1008 68),(R Z5139 u86 86),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R Z1945 u46 46),Z5954,(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u117 Z2847 117),Z7109,(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R Z277 u86 86),(R Z4158 u86 86),(R Z277 u86 86),(R Z277 u86 86)⟩,⟨(R (R Z1230 u86 86) u96 96),Z5291,(R (R Z1230 u86 86) u96 96),(R (R Z1230 u86 86) u96 96)⟩,⟨(R u121 Z2121 121),Z6294,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u121 Z3039 121),(R Z7353 u30 30),(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R (R Z492 u78 78) u106 106),Z4618,(R (R Z492 u78 78) u106 106),(R (R Z492 u78 78) u106 106)⟩,⟨(R u91 Z1423 91),Z5533,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R (R Z2399 u78 78) u106 106),(R (R Z6566 u30 30) u64 64),(R (R Z2399 u78 78) u106 106),(R (R Z2399 u78 78) u106 106)⟩,⟨Z3357,(R (R Z7527 u30 30) u46 46),Z3357,Z3357⟩⟩,⟨⟨(R u79 Z745 79),(R Z4850 u78 78),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R Z1760 u106 106),Z5749,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R Z2713 u124 124),(R Z6859 u46 46),(R Z2713 u124 124),(R Z2713 u124 124)⟩,⟨Z3591,(R Z7754 u30 30),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3837,(R u4 Z145 4),(R u4 Z145 4)⟩,⟨Z1082,(R Z5171 u86 86),Z1082,Z1082⟩,⟨Z1971,(R Z6026 u64 64),Z1971,Z1971⟩,⟨Z2905,(R Z7141 u46 46),Z2905,Z2905⟩⟩,⟨⟨Z334,Z4240,Z334,Z334⟩,⟨(R u121 Z1279 121),Z5339,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2213,Z6374,Z2213,Z2213⟩,⟨(R (R Z3183 u30 30) u46 46),(R Z7407 u46 46),(R (R Z3183 u30 30) u46 46),(R (R Z3183 u30 30) u46 46)⟩⟩,⟨⟨(R u4 Z555 4),(R (R Z4684 u60 60) u124 124),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1498,(R (R (R Z5569 u60 60) u112 112) u124 124),Z1498,Z1498⟩,⟨(R (R Z2479 u47 47) u64 64),(R (R Z6698 u46 46) u64 64),(R (R Z2479 u47 47) u64 64),(R (R Z2479 u47 47) u64 64)⟩,⟨Z3417,(R Z7601 u46 46),Z3417,Z3417⟩⟩,⟨⟨Z811,(R Z4872 u78 78),Z811,Z811⟩,⟨Z1805,(R Z5785 u106 106),Z1805,Z1805⟩,⟨(R u117 Z2737 117),(R Z6928 u46 46),(R u117 Z2737 117),(R u117 Z2737 117)⟩,⟨Z3639,(R Z7796 u64 64),Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3882,(R u68 Z166 68),(R u68 Z166 68)⟩,⟨Z1154,Z5207,Z1154,Z1154⟩,⟨(R u111 Z2014 111),Z6110,(R u111 Z2014 111),(R u111 Z2014 111)⟩,⟨(R u57 Z2928 57),(R Z7198 u46 46),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u68 Z372 68),Z4374,(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1334,(R Z5373 u106 106),Z1334,Z1334⟩,⟨Z2235,(R Z6454 u30 30),Z2235,Z2235⟩,⟨(R Z3233 u64 64),(R Z7447 u30 30),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u68 Z592 68),(R (R Z4754 u78 78) u86 86),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1594,Z5675,Z1594,Z1594⟩,⟨Z2600,(R Z6760 u46 46),Z2600,Z2600⟩,⟨Z3469,(R Z7656 u46 46),Z3469,Z3469⟩⟩,⟨⟨(R Z911 u86 86),(R (R (R Z4902 u60 60) u78 78) u124 124),(R Z911 u86 86),(R Z911 u86 86)⟩,⟨(R u4 Z1837 4),Z5813,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u53 Z2757 53),(R Z6995 u30 30),(R u53 Z2757 53),(R u53 Z2757 53)⟩,Z3691⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3741,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u4 Z978 4),(R (R Z5105 u86 86) u106 106),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u117 Z1905 117),(R (R Z5854 u60 60) u124 124),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u53 Z2819 53),Z7070,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u65 Z214 65),(R (R (R Z4037 u60 60) u78 78) u124 124),(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1183,(R Z5273 u106 106),Z1183,Z1183⟩,⟨Z2068,Z6226,Z2068,Z2068⟩,⟨(R u57 Z2954 57),(R Z7297 u30 30),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨Z440,Z4550,Z440,Z440⟩,⟨(R u91 Z1387 91),(R (R Z5409 u60 60) u124 124),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R Z2320 u46 46),(R Z6537 u30 30),(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨Z3322,(R Z7482 u64 64),Z3322,Z3322⟩⟩,⟨⟨(R u79 Z732 79),(R Z4818 u78 78),(R u79 Z732 79),(R u79 Z732 79)⟩,⟨(R u65 Z1700 65),(R Z5718 u112 112),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2665,(R Z6829 u30 30),Z2665,Z2665⟩,⟨Z3534,(R Z7719 u46 46),Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3800,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u68 Z1015 68),(R (R Z5153 u86 86) u106 106),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z1952,Z5970,Z1952,Z1952⟩,⟨(R Z2880 u64 64),(R Z7117 u64 64),(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨Z291,Z4190,Z291,Z291⟩,⟨(R (R Z1234 u86 86) u96 96),(R (R Z5300 u60 60) u124 124),(R (R Z1234 u86 86) u96 96),(R (R Z1234 u86 86) u96 96)⟩,⟨(R u121 Z2128 121),(R Z6309 u30 30),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u57 (R u53 Z3116 53) 57),(R (R Z7361 u30 30) u64 64),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R (R Z518 u15 15) u27 27),Z4636,(R (R Z518 u15 15) u27 27),(R (R Z518 u15 15) u27 27)⟩,⟨(R Z1470 u30 30),(R Z5547 u106 106),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u111 (R u79 Z2440 79) 111),Z6630,(R u111 (R u79 Z2440 79) 111),(R u111 (R u79 Z2440 79) 111)⟩,⟨Z3375,Z7540,Z3375,Z3375⟩⟩,⟨⟨(R u111 (R u79 Z749 79) 111),(R (R (R Z4856 u60 60) u78 78) u124 124),(R u111 (R u79 Z749 79) 111),(R u111 (R u79 Z749 79) 111)⟩,⟨(R Z1764 u106 106),(R Z5757 u106 106),(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨(R Z2717 u124 124),(R Z6873 u64 64),(R Z2717 u124 124),(R Z2717 u124 124)⟩,⟨Z3596,(R (R Z7762 u30 30) u64 64),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3861,(R u4 Z153 4),(R u4 Z153 4)⟩,⟨Z1099,(R (R (R Z5180 u60 60) u86 86) u124 124),Z1099,Z1099⟩,⟨Z1977,Z6046,Z1977,Z1977⟩,⟨Z2909,(R Z7159 u46 46),Z2909,Z2909⟩⟩,⟨⟨(R u4 Z341 4),Z4246,(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1302,Z5355,Z1302,Z1302⟩,⟨(R u111 Z2220 111),Z6382,(R u111 Z2220 111),(R u111 Z2220 111)⟩,⟨Z3199,(R Z7424 u30 30),Z3199,Z3199⟩⟩,⟨⟨(R u4 Z563 4),Z4695,(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R (R Z1549 u78 78) u96 96),(R (R Z5578 u60 60) u124 124),(R (R Z1549 u78 78) u96 96),(R (R Z1549 u78 78) u96 96)⟩,⟨(R u57 (R u53 Z2524 53) 57),Z6719,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,⟨Z3425,Z7637,Z3425,Z3425⟩⟩,⟨⟨(R u65 Z845 65),(R (R (R Z4880 u60 60) u78 78) u124 124),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1815,Z5791,Z1815,Z1815⟩,⟨(R u117 Z2742 117),Z6940,(R u117 Z2742 117),(R u117 Z2742 117)⟩,⟨Z3645,Z7810,Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3886,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1158,Z5231,Z1158,Z1158⟩,⟨(R u111 Z2023 111),Z6142,(R u111 Z2023 111),(R u111 Z2023 111)⟩,⟨(R u121 Z2932 121),(R Z7228 u30 30),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u68 Z379 68),Z4388,(R u68 Z379 68),(R u68 Z379 68)⟩,⟨Z1338,(R Z5380 u106 106),Z1338,Z1338⟩,⟨Z2247,Z6469,Z2247,Z2247⟩,⟨(R u111 Z3243 111),(R (R Z7452 u30 30) u64 64),(R u111 Z3243 111),(R u111 Z3243 111)⟩⟩,⟨⟨Z618,(R (R Z4760 u78 78) u86 86),Z618,Z618⟩,⟨(R u91 (R u79 Z1598 79) 91),Z5683,(R u91 (R u79 Z1598 79) 91),(R u91 (R u79 Z1598 79) 91)⟩,⟨Z2607,(R Z6775 u46 46),Z2607,Z2607⟩,⟨Z3488,(R Z7669 u46 46),Z3488,Z3488⟩⟩,⟨⟨(R Z916 u86 86),(R (R Z5063 u86 86) u106 106),(R Z916 u86 86),(R Z916 u86 86)⟩,⟨(R u68 Z1853 68),(R Z5819 u112 112),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u53 Z2761 53),Z7003,(R u53 Z2761 53),(R u53 Z2761 53)⟩,Z3713⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3725,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R Z942 u27 27),(R (R (R Z5070 u60 60) u86 86) u124 124),(R Z942 u27 27),(R Z942 u27 27)⟩,⟨(R u68 Z1862 68),(R (R Z5829 u60 60) u124 124),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u117 Z2782 117),(R Z7027 u46 46),(R u117 Z2782 117),(R u117 Z2782 117)⟩⟩,⟨⟨Z175,(R Z3994 u78 78),Z175,Z175⟩,⟨Z1164,Z5249,Z1164,Z1164⟩,⟨Z2035,(R Z6166 u64 64),Z2035,Z2035⟩,⟨(R u121 Z2938 121),(R Z7251 u30 30),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u1 Z398 1),Z4415,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u91 Z1370 91),(R (R Z5387 u60 60) u124 124),(R u91 Z1370 91),(R u91 Z1370 91)⟩,⟨(R Z2267 u60 60),(R Z6492 u64 64),(R Z2267 u60 60),(R Z2267 u60 60)⟩,⟨(R u111 Z3257 111),(R Z7460 u64 64),(R u111 Z3257 111),(R u111 Z3257 111)⟩⟩,⟨⟨(R u79 Z637 79),(R Z4768 u78 78),(R u79 Z637 79),(R u79 Z637 79)⟩,⟨(R u32 Z1623 32),(R (R Z5695 u60 60) u124 124),(R u32 Z1623 32),(R u32 Z1623 32)⟩,⟨Z2623,(R Z6789 u46 46),Z2623,Z2623⟩,⟨Z3496,(R Z7681 u64 64),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3761,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u4 Z987 4),(R (R (R Z5112 u60 60) u86 86) u124 124),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u117 Z1914 117),Z5865,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u117 Z2834 117),(R Z7081 u64 64),(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨Z242,(R Z4046 u78 78),Z242,Z242⟩,⟨(R u32 Z1197 32),Z5281,(R u32 Z1197 32),(R u32 Z1197 32)⟩,⟨(R Z2080 u112 112),(R Z6254 u30 30),(R Z2080 u112 112),(R Z2080 u112 112)⟩,⟨(R u121 Z2981 121),(R Z7333 u30 30),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z462,Z4589,Z462,Z462⟩,⟨(R u91 Z1392 91),Z5521,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R u111 Z2334 111),(R Z6549 u30 30),(R u111 Z2334 111),(R u111 Z2334 111)⟩,⟨Z3337,(R Z7502 u30 30),Z3337,Z3337⟩⟩,⟨⟨(R u79 Z737 79),(R Z4841 u78 78),(R u79 Z737 79),(R u79 Z737 79)⟩,⟨Z1729,(R (R Z5729 u60 60) u124 124),Z1729,Z1729⟩,⟨(R Z2690 u60 60),(R Z6843 u30 30),(R Z2690 u60 60),(R Z2690 u60 60)⟩,⟨Z3550,(R Z7735 u30 30),Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3823,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u53 Z1038 53),(R (R (R Z5162 u60 60) u86 86) u124 124),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z1963,(R Z5989 u30 30),Z1963,Z1963⟩,⟨Z2894,(R Z7128 u30 30),Z2894,Z2894⟩⟩,⟨⟨(R Z307 u15 15),Z4210,(R Z307 u15 15),(R Z307 u15 15)⟩,⟨(R u57 Z1254 57),(R (R Z5310 u60 60) u124 124),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R Z2157 u46 46),(R Z6334 u46 46),(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨(R u121 (R u117 Z3148 117) 121),(R Z7387 u64 64),(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨(R u91 (R u79 Z531 79) 91),(R Z4658 u112 112),(R u91 (R u79 Z531 79) 91),(R u91 (R u79 Z531 79) 91)⟩,⟨Z1478,Z5555,Z1478,Z1478⟩,⟨(R u111 (R u79 Z2447 79) 111),(R Z6658 u46 46),(R u111 (R u79 Z2447 79) 111),(R u111 (R u79 Z2447 79) 111)⟩,⟨Z3385,(R Z7574 u46 46),Z3385,Z3385⟩⟩,⟨⟨(R u32 Z772 32),(R (R Z4864 u78 78) u106 106),(R u32 Z772 32),(R u32 Z772 32)⟩,⟨Z1788,(R Z5766 u106 106),Z1788,Z1788⟩,⟨(R u53 Z2726 53),Z6888,(R u53 Z2726 53),(R u53 Z2726 53)⟩,⟨Z3618,(R Z7778 u46 46),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3875,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z1132,(R (R (R Z5190 u60 60) u86 86) u124 124),Z1132,Z1132⟩,⟨(R Z1998 u47 47),Z6077,(R Z1998 u47 47),(R Z1998 u47 47)⟩,⟨(R u57 Z2917 57),(R (R Z7169 u46 46) u64 64),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u4 Z352 4),Z4282,(R u4 Z352 4),(R u4 Z352 4)⟩,⟨Z1325,(R Z5363 u106 106),Z1325,Z1325⟩,⟨Z2225,(R Z6409 u30 30),Z2225,Z2225⟩,⟨Z3205,(R Z7434 u30 30),Z3205,Z3205⟩⟩,⟨⟨(R u68 Z580 68),Z4718,(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R u32 Z1557 32),Z5654,(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z6730 u64 64),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3443,(R Z7645 u30 30),Z3443,Z3443⟩⟩,⟨⟨Z879,(R Z4890 u78 78),Z879,Z879⟩,⟨(R u4 Z1825 4),(R (R (R Z5799 u60 60) u112 112) u124 124),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u117 Z2748 117),(R Z6970 u64 64),(R u117 Z2748 117),(R u117 Z2748 117)⟩,⟨Z3674,Z7835,Z3674,Z3674⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3730,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u91 Z954 91),(R Z5079 u86 86),(R u91 Z954 91),(R u91 Z954 91)⟩,⟨(R u53 Z1874 53),(R (R Z5836 u60 60) u124 124),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨Z2806,Z7048,Z2806,Z2806⟩⟩,⟨⟨(R u1 Z186 1),(R Z4007 u78 78),(R u1 Z186 1),(R u1 Z186 1)⟩,⟨Z1174,Z5257,Z1174,Z1174⟩,⟨Z2050,Z6182,Z2050,Z2050⟩,⟨(R u121 Z2943 121),(R Z7261 u46 46),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u65 Z422 65),Z4510,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u91 Z1375 91),(R (R Z5394 u60 60) u124 124),(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨(R (R Z2292 u106 106) u124 124),Z6514,(R (R Z2292 u106 106) u124 124),(R (R Z2292 u106 106) u124 124)⟩,⟨(R (R Z3312 u96 96) u124 124),Z7469,(R (R Z3312 u96 96) u124 124),(R (R Z3312 u96 96) u124 124)⟩⟩,⟨⟨Z653,(R (R Z4789 u78 78) u106 106),Z653,Z653⟩,⟨(R (R u32 Z1631 32) u64 64),(R (R Z5705 u60 60) u124 124),(R (R u32 Z1631 32) u64 64),(R (R u32 Z1631 32) u64 64)⟩,⟨Z2647,(R Z6802 u46 46),Z2647,Z2647⟩,⟨Z3503,(R Z7691 u30 30),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3778,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u68 Z1002 68),(R Z5129 u86 86),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z1928,(R (R Z5870 u60 60) u124 124),Z1928,Z1928⟩,⟨(R u117 Z2844 117),(R Z7097 u30 30),(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨Z251,(R Z4134 u86 86),Z251,Z251⟩,⟨Z1205,Z5288,Z1205,Z1205⟩,⟨(R u57 Z2086 57),(R Z6278 u46 46),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u57 Z3013 57),(R Z7343 u30 30),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R (R Z488 u78 78) u106 106),Z4604,(R (R Z488 u78 78) u106 106),(R (R Z488 u78 78) u106 106)⟩,⟨(R u32 Z1406 32),Z5528,(R u32 Z1406 32),(R u32 Z1406 32)⟩,⟨(R (R (R Z2396 u78 78) u106 106) u112 112),(R Z6561 u30 30),(R (R (R Z2396 u78 78) u106 106) u112 112),(R (R (R Z2396 u78 78) u106 106) u112 112)⟩,⟨Z3352,(R Z7518 u46 46),Z3352,Z3352⟩⟩,⟨⟨(R u111 (R u79 Z741 79) 111),(R (R (R Z4846 u60 60) u78 78) u124 124),(R u111 (R u79 Z741 79) 111),(R u111 (R u79 Z741 79) 111)⟩,⟨Z1738,Z5743,Z1738,Z1738⟩,⟨Z2699,Z6850,Z2699,Z2699⟩,⟨Z3586,(R (R Z7747 u30 30) u64 64),Z3586,Z3586⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3830,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u117 Z1067 117),(R Z5167 u86 86),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1968,Z6010,Z1968,Z1968⟩,⟨Z2902,(R Z7135 u30 30),Z2902,Z2902⟩⟩,⟨⟨Z323,Z4224,Z323,Z323⟩,⟨(R u121 (R u91 Z1274 91) 121),Z5332,(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨Z2198,Z6354,Z2198,Z2198⟩,⟨(R (R Z3180 u30 30) u64 64),(R Z7397 u64 64),(R (R Z3180 u30 30) u64 64),(R (R Z3180 u30 30) u64 64)⟩⟩,⟨⟨(R u4 Z548 4),Z4674,(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1495,(R (R Z5563 u60 60) u124 124),Z1495,Z1495⟩,⟨(R (R Z2476 u46 46) u47 47),Z6682,(R (R Z2476 u46 46) u47 47),(R (R Z2476 u46 46) u47 47)⟩,⟨Z3412,(R Z7592 u30 30),Z3412,Z3412⟩⟩,⟨⟨(R u32 Z778 32),(R (R Z4869 u78 78) u112 112),(R u32 Z778 32),(R u32 Z778 32)⟩,⟨Z1799,(R Z5779 u106 106),Z1799,Z1799⟩,⟨(R u53 Z2732 53),Z6904,(R u53 Z2732 53),(R u53 Z2732 53)⟩,⟨Z3633,(R Z7787 u46 46),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3879,(R u68 Z163 68),(R u68 Z163 68)⟩,⟨Z1143,Z5200,Z1143,Z1143⟩,⟨Z2010,Z6094,Z2010,Z2010⟩,⟨(R u57 Z2922 57),(R Z7192 u30 30),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u68 Z366 68),Z4306,(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1329,Z5369,Z1329,Z1329⟩,⟨(R u111 Z2232 111),(R Z6434 u46 46),(R u111 Z2232 111),(R u111 Z2232 111)⟩,⟨Z3209,(R Z7444 u30 30),Z3209,Z3209⟩⟩,⟨⟨(R u68 Z587 68),(R (R Z4724 u60 60) u124 124),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R u91 (R u79 Z1591 79) 91),(R (R (R Z5669 u60 60) u106 106) u124 124),(R u91 (R u79 Z1591 79) 91),(R u91 (R u79 Z1591 79) 91)⟩,⟨Z2582,(R Z6747 u64 64),Z2582,Z2582⟩,⟨Z3452,(R Z7650 u30 30),Z3452,Z3452⟩⟩,⟨⟨Z888,(R (R (R Z4898 u60 60) u78 78) u124 124),Z888,Z888⟩,⟨(R u4 Z1833 4),(R (R Z5808 u60 60) u124 124),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u53 Z2754 53),(R Z6981 u64 64),(R u53 Z2754 53),(R u53 Z2754 53)⟩,⟨Z3684,(R Z7848 u64 64),Z3684,Z3684⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3737,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z970,(R Z5087 u86 86),Z970,Z970⟩,⟨(R u53 Z1891 53),(R Z5849 u112 112),(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨(R u53 Z2810 53),(R Z7058 u30 30),(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R u65 Z208 65),(R Z4030 u78 78),(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1180,(R Z5268 u106 106),Z1180,Z1180⟩,⟨Z2059,Z6210,Z2059,Z2059⟩,⟨(R u57 Z2951 57),(R Z7282 u64 64),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4542 u60 60) u124 124),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u91 Z1381 91),(R (R (R Z5400 u60 60) u112 112) u124 124),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R (R Z2316 u46 46) u47 47),(R Z6533 u30 30),(R (R Z2316 u46 46) u47 47),(R (R Z2316 u46 46) u47 47)⟩,⟨(R (R (R Z3316 u96 96) u112 112) u124 124),(R Z7475 u46 46),(R (R (R Z3316 u96 96) u112 112) u124 124),(R (R (R Z3316 u96 96) u112 112) u124 124)⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R Z4814 u78 78),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨(R u65 Z1689 65),(R (R (R Z5714 u60 60) u106 106) u124 124),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2660,Z6820,Z2660,Z2660⟩,⟨Z3530,(R Z7701 u46 46),Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3789,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u68 Z1010 68),(R Z5140 u86 86),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R Z1948 u46 46),Z5958,(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R u117 Z2848 117),Z7110,(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨(R (R Z279 u78 78) u86 86),(R Z4176 u86 86),(R (R Z279 u78 78) u86 86),(R (R Z279 u78 78) u86 86)⟩,⟨(R Z1231 u86 86),(R Z5294 u112 112),(R Z1231 u86 86),(R Z1231 u86 86)⟩,⟨(R u121 Z2123 121),Z6298,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u121 (R u91 Z3040 91) 121),(R Z7356 u30 30),(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨Z493,Z4620,Z493,Z493⟩,⟨(R (R Z1446 u96 96) u124 124),(R Z5535 u112 112),(R (R Z1446 u96 96) u124 124),(R (R Z1446 u96 96) u124 124)⟩,⟨(R (R (R Z2400 u78 78) u106 106) u112 112),(R (R Z6568 u30 30) u64 64),(R (R (R Z2400 u78 78) u106 106) u112 112),(R (R (R Z2400 u78 78) u106 106) u112 112)⟩,⟨Z3359,(R (R Z7530 u30 30) u64 64),Z3359,Z3359⟩⟩,⟨⟨(R u111 (R u79 Z746 79) 111),(R Z4851 u78 78),(R u111 (R u79 Z746 79) 111),(R u111 (R u79 Z746 79) 111)⟩,⟨Z1761,(R (R Z5750 u60 60) u124 124),Z1761,Z1761⟩,⟨(R Z2714 u124 124),(R Z6862 u64 64),(R Z2714 u124 124),(R Z2714 u124 124)⟩,⟨Z3593,(R (R Z7755 u30 30) u46 46),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u4 Z148 4),Z3839,(R u4 Z148 4),(R u4 Z148 4)⟩,⟨Z1088,(R (R Z5174 u86 86) u112 112),Z1088,Z1088⟩,⟨Z1973,Z6030,Z1973,Z1973⟩,⟨Z2906,(R Z7144 u64 64),Z2906,Z2906⟩⟩,⟨⟨(R u4 Z335 4),(R (R Z4241 u60 60) u124 124),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R u121 Z1280 121),Z5352,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R Z2215 u47 47),Z6377,(R Z2215 u47 47),(R Z2215 u47 47)⟩,⟨Z3196,(R Z7410 u64 64),Z3196,Z3196⟩⟩,⟨⟨(R u4 Z557 4),Z4690,(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1499,(R Z5571 u112 112),Z1499,Z1499⟩,⟨(R (R Z2480 u46 46) u64 64),(R Z6710 u64 64),(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,⟨Z3420,(R Z7604 u64 64),Z3420,Z3420⟩⟩,⟨⟨(R u1 Z814 1),(R (R (R Z4873 u60 60) u78 78) u124 124),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1808,(R (R (R Z5786 u60 60) u106 106) u124 124),Z1808,Z1808⟩,⟨(R u117 Z2738 117),Z6933,(R u117 Z2738 117),(R u117 Z2738 117)⟩,⟨Z3641,(R Z7802 u64 64),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3883,(R u68 Z167 68),(R u68 Z167 68)⟩,⟨Z1155,Z5223,Z1155,Z1155⟩,⟨(R u111 Z2018 111),Z6114,(R u111 Z2018 111),(R u111 Z2018 111)⟩,⟨(R u57 Z2929 57),(R Z7201 u64 64),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u68 Z373 68),Z4378,(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1335,(R Z5374 u106 106),Z1335,Z1335⟩,⟨Z2239,(R Z6455 u30 30),Z2239,Z2239⟩,⟨(R (R Z3234 u47 47) u64 64),(R Z7448 u30 30),(R (R Z3234 u47 47) u64 64),(R (R Z3234 u47 47) u64 64)⟩⟩,⟨⟨Z595,(R (R Z4756 u78 78) u86 86),Z595,Z595⟩,⟨(R u79 Z1595 79),Z5676,(R u79 Z1595 79),(R u79 Z1595 79)⟩,⟨Z2601,(R Z6763 u64 64),Z2601,Z2601⟩,⟨Z3470,(R Z7659 u64 64),Z3470,Z3470⟩⟩,⟨⟨(R Z913 u86 86),(R Z4903 u78 78),(R Z913 u86 86),(R Z913 u86 86)⟩,⟨(R u4 Z1838 4),(R (R Z5814 u60 60) u124 124),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u53 Z2758 53),(R Z6996 u30 30),(R u53 Z2758 53),(R u53 Z2758 53)⟩,Z3694⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3756,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u4 Z980 4),(R Z5106 u86 86),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u117 Z1907 117),(R (R Z5860 u60 60) u124 124),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u53 Z2820 53),Z7071,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R u65 Z218 65),(R (R (R Z4038 u60 60) u78 78) u124 124),(R u65 Z218 65),(R u65 Z218 65)⟩,⟨(R u32 Z1184 32),(R (R (R Z5274 u60 60) u106 106) u124 124),(R u32 Z1184 32),(R u32 Z1184 32)⟩,⟨Z2072,Z6234,Z2072,Z2072⟩,⟨(R u57 Z2955 57),(R Z7303 u46 46),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z446,(R Z4566 u106 106),Z446,Z446⟩,⟨(R u91 Z1388 91),(R (R Z5412 u60 60) u124 124),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u111 Z2322 111),(R Z6538 u30 30),(R u111 Z2322 111),(R u111 Z2322 111)⟩,⟨Z3323,(R Z7484 u46 46),Z3323,Z3323⟩⟩,⟨⟨(R u79 Z733 79),(R Z4822 u78 78),(R u79 Z733 79),(R u79 Z733 79)⟩,⟨(R u65 Z1703 65),Z5721,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2666,(R Z6835 u46 46),Z2666,Z2666⟩,⟨Z3536,(R Z7722 u64 64),Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3801,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u68 Z1016 68),(R (R (R (R Z5154 u60 60) u86 86) u106 106) u124 124),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z1954,Z5974,Z1954,Z1954⟩,⟨(R Z2881 u64 64),(R Z7118 u30 30),(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R Z302 u15 15),Z4192,(R Z302 u15 15),(R Z302 u15 15)⟩,⟨Z1235,Z5303,Z1235,Z1235⟩,⟨(R Z2131 u106 106),(R Z6310 u30 30),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u57 (R u53 Z3122 53) 57),(R Z7366 u46 46),(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨(R (R Z519 u15 15) u27 27),(R (R Z4638 u60 60) u124 124),(R (R Z519 u15 15) u27 27),(R (R Z519 u15 15) u27 27)⟩,⟨(R Z1471 u30 30),(R (R (R Z5548 u60 60) u106 106) u124 124),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R u111 (R u79 Z2442 79) 111),Z6634,(R u111 (R u79 Z2442 79) 111),(R u111 (R u79 Z2442 79) 111)⟩,⟨Z3376,Z7541,Z3376,Z3376⟩⟩,⟨⟨(R u111 (R u79 Z750 79) 111),(R Z4857 u78 78),(R u111 (R u79 Z750 79) 111),(R u111 (R u79 Z750 79) 111)⟩,⟨Z1765,(R (R (R Z5758 u60 60) u106 106) u124 124),Z1765,Z1765⟩,⟨(R Z2718 u124 124),(R Z6874 u46 46),(R Z2718 u124 124),(R Z2718 u124 124)⟩,⟨Z3613,(R (R Z7764 u30 30) u46 46),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3866,(R u4 Z154 4),(R u4 Z154 4)⟩,⟨(R Z1100 u30 30),(R Z5183 u86 86),(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨Z1981,Z6050,Z1981,Z1981⟩,⟨Z2910,Z7161,Z2910,Z2910⟩⟩,⟨⟨(R u4 Z345 4),Z4250,(R u4 Z345 4),(R u4 Z345 4)⟩,⟨(R Z1309 u30 30),(R Z5356 u112 112),(R Z1309 u30 30),(R Z1309 u30 30)⟩,⟨(R u111 Z2221 111),(R Z6386 u46 46),(R u111 Z2221 111),(R u111 Z2221 111)⟩,⟨Z3200,Z7425,Z3200,Z3200⟩⟩,⟨⟨(R u4 Z564 4),Z4696,(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R (R (R Z1550 u78 78) u86 86) u96 96),(R (R Z5581 u60 60) u124 124),(R (R (R Z1550 u78 78) u86 86) u96 96),(R (R (R Z1550 u78 78) u86 86) u96 96)⟩,⟨(R u57 (R u53 Z2525 53) 57),(R Z6721 u30 30),(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,⟨Z3427,(R Z7639 u46 46),Z3427,Z3427⟩⟩,⟨⟨(R u65 Z849 65),(R Z4881 u78 78),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1816,Z5792,Z1816,Z1816⟩,⟨(R u117 Z2743 117),(R Z6942 u46 46),(R u117 Z2743 117),(R u117 Z2743 117)⟩,⟨Z3647,(R (R Z7814 u46 46) u64 64),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),(R (R Z3977 u78 78) u86 86),(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1160,(R (R Z5232 u60 60) u124 124),Z1160,Z1160⟩,⟨Z2026,Z6146,Z2026,Z2026⟩,⟨(R u121 Z2933 121),(R Z7234 u46 46),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z384,(R Z4394 u112 112),Z384,Z384⟩,⟨Z1339,(R Z5381 u106 106),Z1339,Z1339⟩,⟨Z2249,Z6470,Z2249,Z2249⟩,⟨(R u111 Z3245 111),Z7454,(R u111 Z3245 111),(R u111 Z3245 111)⟩⟩,⟨⟨Z619,(R (R Z4764 u78 78) u86 86),Z619,Z619⟩,⟨(R u79 Z1599 79),(R (R Z5684 u60 60) u124 124),(R u79 Z1599 79),(R u79 Z1599 79)⟩,⟨Z2608,(R Z6778 u64 64),Z2608,Z2608⟩,⟨Z3489,(R Z7672 u64 64),Z3489,Z3489⟩⟩,⟨⟨Z917,(R Z5064 u86 86),Z917,Z917⟩,⟨(R u68 Z1854 68),(R (R (R Z5820 u60 60) u112 112) u124 124),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u53 Z2762 53),(R Z7005 u46 46),(R u53 Z2762 53),(R u53 Z2762 53)⟩,Z3716⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34481 ok34481)
