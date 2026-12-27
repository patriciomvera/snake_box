import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1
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
private def s34898 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 69826975227967) (lf 114361557975096) (lf 90117)) (node (lf 8412526040113757855876) (lf 981879285692973100) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 14161633475) (lf 8855464071760653877294) (lf 14161633475) (lf 14161633475)) (node (lf 53332690018385) (lf 1130525564609478712) (lf 53332690018385) (lf 53332690018385))) (node (node (lf 1253521) (lf 3260709) (lf 1253521) (lf 1253521)) (node (lf 90673421238059478307651620) (lf 123154228576334) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 13758980235) (lf 9150593979034708475980) (lf 13758980235) (lf 13758980235)) (node (lf 9076843046387410583718) (lf 792710504258076684) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 14027202705) (lf 3211609) (lf 14027202705) (lf 14027202705)) (node (lf 1466419) (lf 123156845821996) (lf 1466419) (lf 1466419)) (node (lf 132506252353737) (lf 1022398488668962828) (lf 132506252353737) (lf 132506252353737)) (node (lf 1663147) (lf 9932603412) (lf 1663147) (lf 1663147))) (node (node (lf 14698373275) (lf 3539327) (lf 14698373275) (lf 14698373275)) (node (lf 12416622745) (lf 125358956118106) (lf 12416622745) (lf 12416622745)) (node (lf 8120967257) (lf 124804905009178) (lf 8120967257) (lf 8120967257)) (node (lf 2056437) (lf 118757993938976) (lf 2056437) (lf 2056437)))) (node (node (node (lf 1204359) (lf 3227907) (lf 122060555403324) (lf 1204359)) (node (lf 3288670247) (lf 981880385204600878) (lf 3288670247) (lf 3288670247)) (node (lf 1026932878649892996) (lf 8265123228703135580212) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 123709890961569) (lf 1022431477776384068) (lf 123709890961569) (lf 123709890961569))) (node (node (lf 9597722763) (lf 3424565) (lf 9597722763) (lf 9597722763)) (node (lf 34637904994343) (lf 1035945571099918422) (lf 34637904994343) (lf 34637904994343)) (node (lf 112713566560397) (lf 1008926169741606990) (lf 112713566560397) (lf 112713566560397)) (node (lf 66528037642281) (lf 81373390077966) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 12013756563) (lf 3490145) (lf 12013756563) (lf 12013756563)) (node (lf 33538930286629) (lf 136351119769646) (lf 33538930286629) (lf 33538930286629)) (node (lf 14430134419) (lf 1044959917515800588) (lf 14430134419) (lf 14430134419)) (node (lf 15906676941) (lf 828744798835245078) (lf 15906676941) (lf 15906676941))) (node (node (lf 120957017735308) (lf 12080701492) (lf 120957017735308) (lf 120957017735308)) (node (lf 34638576115755) (lf 139653412798566) (lf 34638576115755) (lf 34638576115755)) (node (lf 9150593986187843141784) (lf 1022431475360464928) (lf 9150593986187843141784) (lf 9150593986187843141784)) (node (lf 16712114357) (lf 999889283538452516) (lf 16712114357) (lf 16712114357)))) (node (node (node (lf 1220741) (lf 3293453) (lf 8560226107782356140102) (lf 1220741)) (node (lf 12416589993) (lf 1026919680013271092) (lf 12416589993) (lf 12416589993)) (node (lf 1035945575395639430) (lf 1026922976333381690) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1876069) (lf 16846028880) (lf 1876069) (lf 1876069))) (node (node (lf 13758472331) (lf 3547567) (lf 13758472331) (lf 13758472331)) (node (lf 105015105872015) (lf 1144037459580928096) (lf 105015105872015) (lf 105015105872015)) (node (lf 44535523106831) (lf 9371927891819419615318) (lf 44535523106831) (lf 44535523106831)) (node (lf 136905372803273) (lf 936826793187835918) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 963853893275631750) (lf 3391851) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 1098979476296319124) (lf 119859250413626) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 48934106488855) (lf 1022405086275698708) (lf 48934106488855) (lf 48934106488855)) (node (lf 17114734831) (lf 91269800181786) (lf 17114734831) (lf 17114734831))) (node (node (lf 15100813457) (lf 14630469639) (lf 15100813457) (lf 15100813457)) (node (lf 4094124077) (lf 8412634126500250615852) (lf 4094124077) (lf 4094124077)) (node (lf 9224362949183415074970) (lf 1022431475628900388) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 2089207) (lf 11140562982) (lf 2089207) (lf 2089207)))) (node (node (node (lf 204817) (lf 3277079) (lf 14899970142) (lf 204817)) (node (lf 12550791339) (lf 112159246368844) (lf 12550791339) (lf 12550791339)) (node (lf 14027399365) (lf 981896874993238092) (lf 14027399365) (lf 14027399365)) (node (lf 9003056068993060733092) (lf 5903597691702104670220) (lf 9003056068993060733092) (lf 9003056068993060733092))) (node (node (lf 5435957263) (lf 3440975) (lf 5435957263) (lf 5435957263)) (node (lf 11216124826914795094032) (lf 1117019160485757030) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 62127843434569) (lf 9150621008329054142554) (lf 62127843434569) (lf 62127843434569)) (node (lf 811051) (lf 675621311992741908) (lf 811051) (lf 811051))) (node (node (lf 10805780629) (lf 3473785) (lf 10805780629) (lf 10805780629)) (node (lf 855785096216887446) (lf 14362001486) (lf 855785096216887446) (lf 855785096216887446)) (node (lf 122609976533143) (lf 16845537300) (lf 122609976533143) (lf 122609976533143)) (node (lf 132507057856689) (lf 96767761055776) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 88253503491431971867082756) (lf 16107233392) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 12819243169) (lf 9371954890327439704108) (lf 12819243169) (lf 12819243169)) (node (lf 69825364451407) (lf 16845684774) (lf 69825364451407) (lf 69825364451407)) (node (lf 1121531563521933528) (lf 108863462883376) (lf 1121531563521933528) (lf 1121531563521933528))))) (node (node (node (node (lf 155655) (lf 1720444884563509310) (lf 14765457464) (lf 155655)) (node (lf 10847144904496058220550) (lf 1035922481221517356) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 6778560579) (lf 8264979113515059462196) (lf 6778560579) (lf 6778560579)) (node (lf 1585320401457315920) (lf 124807723647036) (lf 1585320401457315920) (lf 1585320401457315920))) (node (node (lf 1646745) (lf 3227943) (lf 1646745) (lf 1646745)) (node (lf 97318390292621) (lf 126452763508814) (lf 97318390292621) (lf 97318390292621)) (node (lf 1679437) (lf 9371972922318135263308) (lf 1679437) (lf 1679437)) (node (lf 66527500755045) (lf 120955674787852) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 3422724115) (lf 3359067) (lf 3422724115) (lf 3422724115)) (node (lf 1482931) (lf 136350985551916) (lf 1482931) (lf 1482931)) (node (lf 1080978823225868432) (lf 1022407284762116108) (lf 1080978823225868432) (lf 1080978823225868432)) (node (lf 925805) (lf 108861583835156) (lf 925805) (lf 925805))) (node (node (lf 10805797005) (lf 117656804573189) (lf 10805797005) (lf 10805797005)) (node (lf 2039993) (lf 139652607492186) (lf 2039993) (lf 2039993)) (node (lf 103972048137830297584074776) (lf 124809334964250) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 2056439) (lf 127554087092256) (lf 2056439) (lf 2056439)))) (node (node (node (lf 1335435) (lf 3514795) (lf 15570108476) (lf 1335435)) (node (lf 3825541157) (lf 1080959577141149742) (lf 3825541157) (lf 3825541157)) (node (lf 56630687899719) (lf 8486529193584326639668) (lf 56630687899719) (lf 56630687899719)) (node (lf 8302034753247350751392) (lf 1022435875957178438) (lf 8302034753247350751392) (lf 8302034753247350751392))) (node (node (lf 10403045515) (lf 3277113) (lf 10403045515) (lf 10403045515)) (node (lf 34637770743823) (lf 1008926172224684122) (lf 34637770743823) (lf 34637770743823)) (node (lf 121510062301325) (lf 1117015860944044110) (lf 121510062301325) (lf 121510062301325)) (node (lf 108807751488355205353373736) (lf 6493974567954688507918) (lf 108807751488355205353373736) (lf 108807751488355205353373736))) (node (node (lf 3556941843) (lf 3424613) (lf 3556941843) (lf 3556941843)) (node (lf 11363464596172608782372) (lf 12080234548) (lf 11363464596172608782372) (lf 11363464596172608782372)) (node (lf 5973368901) (lf 1022405085873045518) (lf 5973368901) (lf 5973368901)) (node (lf 1957999) (lf 101165136543766) (lf 1957999) (lf 1957999))) (node (node (lf 158331889188880) (lf 12483354682) (lf 158331889188880) (lf 158331889188880)) (node (lf 11584834534455803985946) (lf 9150368781461153497132) (lf 11584834534455803985946) (lf 11584834534455803985946)) (node (lf 52232909840411) (lf 1022439171941974048) (lf 52232909840411) (lf 52232909840411)) (node (lf 8523817079) (lf 108862657576996) (lf 8523817079) (lf 8523817079)))) (node (node (node (lf 122887) (lf 3244303) (lf 14765572166) (lf 122887)) (node (lf 1400875) (lf 1035926879402246196) (lf 1400875) (lf 1400875)) (node (lf 5973286983) (lf 8265123232001670463546) (lf 5973286983) (lf 5973286983)) (node (lf 13134568226422340206628) (lf 14496325720) (lf 13134568226422340206628) (lf 13134568226422340206628))) (node (node (lf 7527046280383705464964) (lf 3162439) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 8781442908838841073806) (lf 1035953267681312868) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 43435743043599) (lf 9371954913417183887446) (lf 43435743043599) (lf 43435743043599)) (node (lf 8855486620552901755048) (lf 104463134605326) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 3825410071) (lf 3408241) (lf 3825410071) (lf 3825410071)) (node (lf 12416606359) (lf 131953878499386) (lf 12416606359) (lf 12416606359)) (node (lf 103367511432038939215151126) (lf 1022418280415428628) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 17114718383) (lf 120956614311962) (lf 17114718383) (lf 17114718383))) (node (node (lf 3422855203) (lf 15033171975) (lf 3422855203) (lf 3422855203)) (node (lf 69823216705583) (lf 1026915279751987244) (lf 69823216705583) (lf 69823216705583)) (node (lf 14832853197) (lf 1044959919126413348) (lf 14832853197) (lf 14832853197)) (node (lf 2039929) (lf 114360350015526) (lf 2039929) (lf 2039929)))) (node (node (node (lf 598041) (lf 3195163) (lf 598041) (lf 598041)) (node (lf 6862972516324592599178) (lf 1008918475643289676) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 15638077641) (lf 1080976068271784012) (lf 15638077641) (lf 15638077641)) (node (lf 57731273252903) (lf 666609714691473420) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 3288604689) (lf 3244369) (lf 3288604689) (lf 3288604689)) (node (lf 11879702697) (lf 1144046255673950320) (lf 11879702697) (lf 11879702697)) (node (lf 62127843418129) (lf 9372063002007264231514) (lf 62127843418129) (lf 62127843418129)) (node (lf 1941731) (lf 6789122476433113088020) (lf 1941731) (lf 1941731))) (node (node (lf 14563942553) (lf 3391869) (lf 14563942553) (lf 14563942553)) (node (lf 1107989974287171734) (lf 15435874382) (lf 1107989974287171734) (lf 1107989974287171734)) (node (lf 8191327264458147414166) (lf 1022425977131155478) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 1085498367919587504) (lf 936836688792485920) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 88255274414894044227608580) (lf 17046683653) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 12752191648) (lf 9372026947921477763116) (lf 12752191648) (lf 12752191648)) (node (lf 12913288357932668993614) (lf 1022435874480783408) (lf 12913288357932668993614) (lf 12913288357932668993614)) (node (lf 1121531562716496056) (lf 14765391920) (lf 1121531562716496056) (lf 1121531562716496056))))) (node (node (node (node (lf 286739) (lf 140203773386943) (lf 999906875724562492) (lf 286739)) (node (lf 15503532199) (lf 1144008872278605868) (lf 15503532199) (lf 15503532199)) (node (lf 112713432342723) (lf 918833285265195060) (lf 112713432342723) (lf 112713432342723)) (node (lf 1585320401054597152) (lf 124809065988156) (lf 1585320401054597152) (lf 1585320401054597152))) (node (node (lf 1006739467) (lf 3457325) (lf 1006739467) (lf 1006739467)) (node (lf 1062946280693907620) (lf 136348502523982) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 59928820162573) (lf 9150666036628746534988) (lf 59928820162573) (lf 59928820162573)) (node (lf 66527500755017) (lf 8560181039900245147660) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 3422773267) (lf 3490139) (lf 3422773267) (lf 3422773267)) (node (lf 1532083) (lf 112161863598126) (lf 1532083) (lf 1532083)) (node (lf 1728595) (lf 124803965485068) (lf 1728595) (lf 1728595)) (node (lf 7315693645) (lf 122055723565076) (lf 7315693645) (lf 7315693645))) (node (node (lf 14832328845) (lf 11543830572) (lf 14832328845) (lf 14832328845)) (node (lf 16711622837) (lf 136354475212896) (lf 16711622837) (lf 16711622837)) (node (lf 136903762043081) (lf 16845586458) (lf 136903762043081) (lf 136903762043081)) (node (lf 2056419) (lf 8560081973902582349860) (lf 2056419) (lf 2056419)))) (node (node (node (lf 1597603) (lf 3227913) (lf 14765506622) (lf 1597603)) (node (lf 7046897705) (lf 918833288956182580) (lf 7046897705) (lf 7046897705)) (node (lf 98531217821732469624815622) (lf 9150620987438333214772) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1013430876934635680) (lf 15235334214) (lf 1013430876934635680) (lf 1013430876934635680))) (node (node (lf 13624369291) (lf 3391803) (lf 13624369291) (lf 13624369291)) (node (lf 91277957943849737030778894) (lf 1035947769988956250) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 8707854109071898132676) (lf 1144039658134208590) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 136905372803303) (lf 8560027918612425900046) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 12147957909) (lf 3408231) (lf 12147957909) (lf 12147957909)) (node (lf 101716973740181) (lf 125356405981236) (lf 101716973740181) (lf 101716973740181)) (node (lf 186922882973716) (lf 1022425976594284558) (lf 186922882973716) (lf 186922882973716)) (node (lf 7584210991) (lf 108861718052886) (lf 7584210991) (lf 7584210991))) (node (node (lf 1297089471455625232) (lf 638981) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 105015911211163) (lf 8264952087519248678956) (lf 105015911211163) (lf 105015911211163)) (node (lf 1558295504352788506) (lf 1022408385884373028) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 8523800663) (lf 122056797306916) (lf 8523800663) (lf 8523800663)))) (node (node (node (lf 1171591) (lf 3195157) (lf 118761215164496) (lf 1171591)) (node (lf 3959808043) (lf 918836587491065914) (lf 3959808043) (lf 3959808043)) (node (lf 7047028805) (lf 8855446063959214129210) (lf 7047028805) (lf 7047028805)) (node (lf 134705812644037) (lf 1802339) (lf 134705812644037) (lf 134705812644037))) (node (node (lf 783705509597364358) (lf 3293511) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 1450033) (lf 1080989263955099748) (lf 1450033) (lf 1450033)) (node (lf 100949364644900102929465358) (lf 8486511200076538052698) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 909421) (lf 114358739402766) (lf 909421) (lf 909421))) (node (node (lf 5972893717) (lf 3391859) (lf 5972893717) (lf 5972893717)) (node (lf 16577405079) (lf 117661435084876) (lf 16577405079) (lf 16577405079)) (node (lf 119311441748119) (lf 936830092997951508) (lf 119311441748119) (lf 119311441748119)) (node (lf 62129454063665) (lf 118757591285786) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 12013838499) (lf 15301927012) (lf 12013838499) (lf 12013838499)) (node (lf 17114325179) (lf 9150548925446248644652) (lf 17114325179) (lf 17114325179)) (node (lf 53332690034775) (lf 1022418281623388198) (lf 53332690034775) (lf 53332690034775)) (node (lf 1693419988264484920) (lf 127554489745446) (lf 1693419988264484920) (lf 1693419988264484920)))) (node (node (node (lf 1187975) (lf 3211553) (lf 1187975) (lf 1187975)) (node (lf 33538124898341) (lf 1035940073407561804) (lf 33538124898341) (lf 33538124898341)) (node (lf 5302231115) (lf 8412679180088710447180) (lf 5302231115) (lf 5302231115)) (node (lf 108203214782563297027211302) (lf 84671790792716) (lf 108203214782563297027211302) (lf 108203214782563297027211302))) (node (node (lf 10805715087) (lf 3424597) (lf 10805715087) (lf 10805715087)) (node (lf 132503030849681) (lf 1144050653250650119) (lf 132503030849681) (lf 132503030849681)) (node (lf 101553901283135817486237712) (lf 9150621011627589025888) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 1958115) (lf 990882087907393556) (lf 1958115) (lf 1958115))) (node (node (lf 50031738707987) (lf 3506557) (lf 50031738707987) (lf 50031738707987)) (node (lf 66524279119897) (lf 119861129461846) (lf 66524279119897) (lf 66524279119897)) (node (lf 9076798001593970114710) (lf 1022439171270885398) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1085497268139327664) (lf 8560172043696106668064) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 99517413531813) (lf 783720902088310828) (lf 99517413531813) (lf 99517413531813)) (node (lf 1597507) (lf 963865983540903982) (lf 1597507) (lf 1597507)) (node (lf 140202699612375) (lf 15235153968) (lf 140202699612375) (lf 140202699612375)) (node (lf 2056379) (lf 120958627577912) (lf 2056379) (lf 2056379))))) (node (node (node (node (lf 1204357) (lf 1148555359906676926) (lf 120960238354492) (lf 1204357)) (node (lf 15503581351) (lf 918829990555516974) (lf 15503581351) (lf 15503581351)) (node (lf 918844288368394372) (lf 9150503893848021368884) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 123710025179345) (lf 811068) (lf 123710025179345) (lf 123710025179345))) (node (node (lf 1812062219) (lf 3178801) (lf 1812062219) (lf 1812062219)) (node (lf 1062946280693858444) (lf 981902375437156438) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 12249124496039062568972) (lf 1026938369496236110) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 62129454227497) (lf 999920072951316492) (lf 62129454227497) (lf 62129454227497))) (node (node (lf 14161191059) (lf 3318163) (lf 14161191059) (lf 14161191059)) (node (lf 12550824083) (lf 123156980039726) (lf 12550824083) (lf 12550824083)) (node (lf 679955) (lf 1022431474018287628) (lf 679955) (lf 679955)) (node (lf 7315497005) (lf 87970996813846) (lf 7315497005) (lf 7315497005))) (node (node (lf 14832279693) (lf 11678048302) (lf 14832279693) (lf 14832279693)) (node (lf 1531963) (lf 136354743648356) (lf 1531963) (lf 1531963)) (node (lf 1117015867454570696) (lf 1022418281220735008) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 1859763) (lf 8560118002699601379364) (lf 1859763) (lf 1859763)))) (node (node (node (lf 172037) (lf 3178765) (lf 114362363281476) (lf 172037)) (node (lf 15637749927) (lf 963869285364187188) (lf 15637749927) (lf 15637749927)) (node (lf 963880284776317062) (lf 8412634134196832010298) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 1876195) (lf 1022439175163199568) (lf 1876195) (lf 1876195))) (node (node (lf 9887797105876965343236) (lf 3309885) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 131403519221927) (lf 1144034161046044762) (lf 131403519221927) (lf 131403519221927)) (node (lf 8707854107422429315212) (lf 1117024657037197390) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 132506789388489) (lf 792711603769704462) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 10256777027746147745798) (lf 3211625) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 134702591025301) (lf 139650057355316) (lf 134702591025301) (lf 134702591025301)) (node (lf 1761367) (lf 124809334865934) (lf 1761367) (lf 1761367)) (node (lf 8523735119) (lf 122055857782806) (lf 8523735119) (lf 8523735119))) (node (node (lf 1319057) (lf 14362386518) (lf 1319057) (lf 1319057)) (node (lf 1126002723126591642) (lf 8412553061706957799468) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 122610245001371) (lf 1022424878559035428) (lf 122610245001371) (lf 122610245001371)) (node (lf 16712130775) (lf 96768163708966) (lf 16712130775) (lf 16712130775)))) (node (node (node (lf 139271) (lf 3326229) (lf 127557308317776) (lf 139271)) (node (lf 11611234467) (lf 1080966174076698682) (lf 11611234467) (lf 11611234467)) (node (lf 13490512069) (lf 8855464078357723643962) (lf 13490512069) (lf 13490512069)) (node (lf 134705543946405) (lf 14898978910) (lf 134705543946405) (lf 134705543946405))) (node (node (lf 1187857) (lf 3457357) (lf 1187857) (lf 1187857)) (node (lf 62125695672337) (lf 1144039658604183652) (lf 62125695672337) (lf 62125695672337)) (node (lf 44535523156041) (lf 8486529214475047567450) (lf 44535523156041) (lf 44535523156041)) (node (lf 909411) (lf 122055320911886) (lf 909411) (lf 909411))) (node (node (lf 10268893333) (lf 3375481) (lf 10268893333) (lf 10268893333)) (node (lf 12819161239) (lf 126457528238156) (lf 12819161239) (lf 12819161239)) (node (lf 119311441649815) (lf 1022439171136667668) (lf 119311441649815) (lf 119311441649815)) (node (lf 13577312605488242360368) (lf 738678303845810208) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 29140078370853) (lf 15436144742) (lf 29140078370853) (lf 29140078370853)) (node (lf 12819325103) (lf 9150566939844758159404) (lf 12819325103) (lf 12819325103)) (node (lf 69825498701911) (lf 1022435873809694758) (lf 69825498701911) (lf 69825498701911)) (node (lf 136905775325369) (lf 999895880608219184) (lf 136905775325369) (lf 136905775325369)))) (node (node (node (lf 1187973) (lf 3326241) (lf 1187973) (lf 1187973)) (node (lf 26941055082509) (lf 117656670355534) (lf 26941055082509) (lf 26941055082509)) (node (lf 5302214667) (lf 9371927886321861476428) (lf 5302214667) (lf 5302214667)) (node (lf 135805189808295) (lf 7674584201973245181964) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 11879456909) (lf 3408215) (lf 11879456909) (lf 11879456909)) (node (lf 132503030833297) (lf 112161729380396) (lf 132503030833297) (lf 132503030833297)) (node (lf 132505178579145) (lf 9371981942711529554020) (lf 132505178579145) (lf 132505178579145)) (node (lf 1859787) (lf 828743699323617300) (lf 1859787) (lf 1859787))) (node (node (lf 12550627475) (lf 3408255) (lf 12550627475) (lf 12550627475)) (node (lf 1405189058262794264) (lf 131955757547606) (lf 1405189058262794264) (lf 1405189058262794264)) (node (lf 66526963769431) (lf 16845553686) (lf 66526963769431) (lf 66526963769431)) (node (lf 811091) (lf 990906277968871456) (lf 811091) (lf 811091))) (node (node (lf 6641602578041397330052) (lf 837764092583575559) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 13624713411) (lf 9371909855430677545006) (lf 13624713411) (lf 13624713411)) (node (lf 139653010940122) (lf 1022425979412856888) (lf 139653010940122) (lf 139653010940122)) (node (lf 25502253116) (lf 107764488110136) (lf 25502253116) (lf 25502253116)))))) (node (node (node (node (node (lf 155653) (lf 69826438225983) (lf 8191327247407931654200) (lf 155653)) (node (lf 1368103) (lf 981879285827190828) (lf 1368103) (lf 1368103)) (node (lf 8338874188302428700867) (lf 9371972905825460846638) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 53332690018337) (lf 1044959920468590648) (lf 53332690018337) (lf 53332690018337))) (node (node (lf 1384593) (lf 3309861) (lf 1384593) (lf 1384593)) (node (lf 90673421238059478307651596) (lf 123154362794062) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 14698504387) (lf 8486529206778466173004) (lf 14698504387) (lf 14698504387)) (node (lf 9076870067985174806694) (lf 8191147079233580695564) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 1204243) (lf 3227993) (lf 1204243) (lf 1204243)) (node (lf 3959857203) (lf 125355869110316) (lf 3959857203) (lf 3959857203)) (node (lf 132506252353681) (lf 1022399588180606988) (lf 132506252353681) (lf 132506252353681)) (node (lf 9224444023323630321834) (lf 104463537258516) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 120409073868939) (lf 1105925) (lf 120409073868939) (lf 120409073868939)) (node (lf 16711622837) (lf 126458467762266) (lf 16711622837) (lf 16711622837)) (node (lf 6510288921) (lf 1022425977399590938) (lf 6510288921) (lf 6510288921)) (node (lf 2007267) (lf 999920074293493792) (lf 2007267) (lf 2007267)))) (node (node (node (lf 1335431) (lf 3260675) (lf 1802300) (lf 1335431)) (node (lf 3825541159) (lf 1026916381478387758) (lf 3825541159) (lf 3825541159)) (node (lf 1630279) (lf 9150566944242804670516) (lf 1630279) (lf 1630279)) (node (lf 123709890896033) (lf 1044959921273897028) (lf 123709890896033) (lf 123709890896033))) (node (node (lf 10403029131) (lf 3178809) (lf 10403029131) (lf 10403029131)) (node (lf 26941189316623) (lf 1080981567373705302) (lf 26941189316623) (lf 26941189316623)) (node (lf 121510062301381) (lf 1035947767908483150) (lf 121510062301381) (lf 121510062301381)) (node (lf 108807456308923179341512744) (lf 7305586271203111387150) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 14161240211) (lf 3514795) (lf 14161240211) (lf 14161240211)) (node (lf 33538930286613) (lf 139649654702126) (lf 33538930286613) (lf 33538930286613)) (node (lf 14698569923) (lf 15234859020) (lf 14698569923) (lf 14698569923)) (node (lf 15906676909) (lf 7305739397988488773654) (lf 15906676909) (lf 15906676909))) (node (node (lf 120956615032972) (lf 12482723845) (lf 120956615032972) (lf 120956615032972)) (node (lf 34638576050203) (lf 136355548954736) (lf 34638576050203) (lf 34638576050203)) (node (lf 1117015867454455960) (lf 1022435873407041568) (lf 1117015867454455960) (lf 1117015867454455960)) (node (lf 16443547829) (lf 11006345252) (lf 16443547829) (lf 16443547829)))) (node (node (node (lf 1351813) (lf 3326221) (lf 114362497499206) (lf 1351813)) (node (lf 15637815465) (lf 1026919677798285319) (lf 15637815465) (lf 15637815465)) (node (lf 1646665) (lf 1144016568389845050) (lf 1646665) (lf 1646665)) (node (lf 59930430971941) (lf 124809335472216) (lf 59930430971941) (lf 59930430971941))) (node (node (lf 11611021453) (lf 3195205) (lf 11611021453) (lf 11611021453)) (node (lf 131404458745999) (lf 1144037459110920199) (lf 131404458745999) (lf 131404458745999)) (node (lf 61029271347279) (lf 8412724221582542372950) (lf 61029271347279) (lf 61029271347279)) (node (lf 136905372803241) (lf 999877188910546958) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 1253401) (lf 3457387) (lf 1253401) (lf 1253401)) (node (lf 9002839869819446395028) (lf 123157785346106) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 47834326425623) (lf 1022407285298987028) (lf 47834326425623) (lf 47834326425623)) (node (lf 16175194287) (lf 792718200839471130) (lf 16175194287) (lf 16175194287))) (node (node (lf 1335331) (lf 14630838362) (lf 1335331) (lf 1335331)) (node (lf 4094074925) (lf 8855355984270085161004) (lf 4094074925) (lf 4094074925)) (node (lf 9224371956382669815962) (lf 1022435873675477028) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 16577781975) (lf 104464745218086) (lf 16577781975) (lf 16577781975)))) (node (node (node (lf 335889) (lf 3293463) (lf 15571058792) (lf 335889)) (node (lf 11745452171) (lf 963882479369502796) (lf 11745452171) (lf 11745452171)) (node (lf 14564270277) (lf 1008918473160114252) (lf 14564270277) (lf 14564270277)) (node (lf 9003074083391570215076) (lf 639588116927201292) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 2214731789) (lf 3457359) (lf 2214731789) (lf 2214731789)) (node (lf 11216124826914660876304) (lf 1144040757645852677) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 62128917192783) (lf 9371981937213971415130) (lf 62128917192783) (lf 62128917192783)) (node (lf 614443) (lf 82473304375316) (lf 614443) (lf 614443))) (node (node (lf 12416393365) (lf 3187075) (lf 12416393365) (lf 12416393365)) (node (lf 1107989974287270054) (lf 14630469710) (lf 1107989974287270054) (lf 1107989974287270054)) (node (lf 135804653068439) (lf 1022405086409916438) (lf 135804653068439) (lf 135804653068439)) (node (lf 132507057660081) (lf 828750296393383968) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 88255274378863047984037892) (lf 16643981317) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 12416589985) (lf 8855464070661142249516) (lf 12416589985) (lf 12416589985)) (node (lf 69825364418639) (lf 1022418282294476848) (lf 69825364418639) (lf 69825364418639)) (node (lf 1121531563521933496) (lf 990906279042613296) (lf 1121531563521933496) (lf 1121531563521933496))))) (node (node (node (node (lf 155659) (lf 1720444884026638398) (lf 122058139484216) (lf 155659)) (node (lf 10847144907794660253702) (lf 1035922481355735084) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 6778593349) (lf 8412553066105004310580) (lf 6778593349) (lf 6778593349)) (node (lf 1585320401457315872) (lf 124807857881148) (lf 1585320401457315872) (lf 1585320401457315872))) (node (node (lf 1646761) (lf 3260711) (lf 1646761) (lf 1646761)) (node (lf 97318390243469) (lf 126452897726542) (lf 97318390243469) (lf 97318390243469)) (node (lf 44535388921869) (lf 8855473095452583051340) (lf 44535388921869) (lf 44535388921869)) (node (lf 66528037642343) (lf 999876089398919180) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 5570207763) (lf 3391835) (lf 5570207763) (lf 5570207763)) (node (lf 12550840499) (lf 139649520484396) (lf 12550840499) (lf 12550840499)) (node (lf 1080987069898653840) (lf 1022408384273760268) (lf 1080987069898653840) (lf 1080987069898653840)) (node (lf 7584194637) (lf 990906277163565076) (lf 7584194637) (lf 7584194637))) (node (node (lf 14832378011) (lf 125353386082309) (lf 14832378011) (lf 14832378011)) (node (lf 16711622825) (lf 125359358771296) (lf 16711622825) (lf 16711622825)) (node (lf 123709622509769) (lf 1130525562596212762) (lf 123709622509769) (lf 123709622509769)) (node (lf 2023651) (lf 91270471270436) (lf 2023651) (lf 2023651)))) (node (node (node (lf 1597579) (lf 3383707) (lf 108864402407486) (lf 1597579)) (node (lf 7046766629) (lf 1116988374025961518) (lf 7046766629) (lf 7046766629)) (node (lf 56630687948871) (lf 8855464075059188760628) (lf 56630687948871) (lf 56630687948871)) (node (lf 1013431976714764448) (lf 124809335324742) (lf 1013431976714764448) (lf 1013431976714764448))) (node (node (lf 11476787339) (lf 3309881) (lf 11476787339) (lf 11476787339)) (node (lf 34637770711055) (lf 1008926172358901850) (lf 34637770711055) (lf 34637770711055)) (node (lf 130306155323533) (lf 1144037459110920270) (lf 130306155323533) (lf 130306155323533)) (node (lf 132506789404901) (lf 720654009731645454) (lf 132506789404901) (lf 132506789404901))) (node (node (lf 3556974613) (lf 3457381) (lf 3556974613) (lf 3556974613)) (node (lf 11363464596172608782356) (lf 117659824472116) (lf 11363464596172608782356) (lf 11363464596172608782356)) (node (lf 5973368853) (lf 1022407284896333838) (lf 5973368853) (lf 5973368853)) (node (lf 7584211047) (lf 120956345876502) (lf 7584211047) (lf 7584211047))) (node (node (lf 1297089471455625232) (lf 13690830853) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 11584825526706189451290) (lf 7527082324569524437036) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 1558297154224275530) (lf 1044959918857977888) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 8121147495) (lf 990910676283883556) (lf 8121147495) (lf 8121147495)))) (node (node (node (lf 188423) (lf 3260687) (lf 122059079008326) (lf 188423)) (node (lf 3154485291) (lf 1116991672560844852) (lf 3154485291) (lf 3154485291)) (node (lf 7047028807) (lf 8412697184591615311930) (lf 7047028807) (lf 7047028807)) (node (lf 13134568224772871192612) (lf 15235481688) (lf 13134568224772871192612) (lf 13134568224772871192612))) (node (node (lf 43433863553039) (lf 3211591) (lf 43433863553039) (lf 43433863553039)) (node (lf 8781505959783715651726) (lf 1080989262411497477) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 52232104501263) (lf 8486529212276024311894) (lf 52232104501263) (lf 52232104501263)) (node (lf 9150634525732254580904) (lf 107761669537806) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 5972893719) (lf 3457393) (lf 5972893719) (lf 5972893719)) (node (lf 12819308711) (lf 136351925076026) (lf 12819308711) (lf 12819308711)) (node (lf 103367511405016791359471638) (lf 124804502355988) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 1144046262788341934) (lf 10335256602) (lf 1144046262788341934) (lf 1144046262788341934))) (node (node (lf 87650737709102135901454371) (lf 15033491552) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 174830805049390) (lf 1035922479140945964) (lf 174830805049390) (lf 174830805049390)) (node (lf 15101305037) (lf 15235055652) (lf 15101305037) (lf 15101305037)) (node (lf 66528440295513) (lf 118758396592166) (lf 66528440295513) (lf 66528440295513)))) (node (node (node (lf 598057) (lf 3244315) (lf 598057) (lf 598057)) (node (lf 1417261) (lf 1026932874152804428) (lf 1417261) (lf 1417261)) (node (lf 15638143177) (lf 1117004865827618892) (lf 15638143177) (lf 15638143177)) (node (lf 61029808136231) (lf 990873291277369356) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 5436088337) (lf 3260753) (lf 5436088337) (lf 5436088337)) (node (lf 132503030849705) (lf 1144046255204073479) (lf 132503030849705) (lf 132503030849705)) (node (lf 62128917192777) (lf 8486529217773582450784) (lf 62128917192777) (lf 62128917192777)) (node (lf 2056429) (lf 720657308266528788) (lf 2056429) (lf 2056429))) (node (node (lf 14564139161) (lf 3416479) (lf 14564139161) (lf 14564139161)) (node (lf 1107989973884518550) (lf 16107044942) (lf 1107989973884518550) (lf 1107989973884518550)) (node (lf 9076798002144061571222) (lf 1022431474689376278) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 8892402629997261095088) (lf 10737909792) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 99517413499043) (lf 17046741118) (lf 99517413499043) (lf 99517413499043)) (node (lf 12752126112) (lf 9150395804158429397038) (lf 12752126112) (lf 12752126112)) (node (lf 123710025195735) (lf 124809335144496) (lf 123710025195735) (lf 123710025195735)) (node (lf 1121530463204868280) (lf 122057602613296) (lf 1121530463204868280) (lf 1121530463204868280))))) (node (node (node (node (lf 548899) (lf 1148555360443678942) (lf 13153894460) (lf 548899)) (node (lf 11745419427) (lf 810743599364210734) (lf 11745419427) (lf 11745419427)) (node (lf 125907571876035) (lf 8265060178308352278580) (lf 125907571876035) (lf 125907571876035)) (node (lf 123710025212121) (lf 15235514428) (lf 123710025212121) (lf 123710025212121))) (node (node (lf 1812045835) (lf 3522861) (lf 1812045835) (lf 1812045835)) (node (lf 8707655931444491223180) (lf 139646903238734) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 12249124497688531386436) (lf 9372026965513663807564) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 66527500754985) (lf 108861046964236) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 10134659219) (lf 3162463) (lf 10134659219) (lf 10134659219)) (node (lf 1466531) (lf 11677581358) (lf 1466531) (lf 1466531)) (node (lf 712787) (lf 1022421578413490188) (lf 712787) (lf 712787)) (node (lf 7315693613) (lf 127553281785876) (lf 7315693613) (lf 7315693613))) (node (node (lf 10805747853) (lf 11677319173) (lf 10805747853) (lf 10805747853)) (node (lf 136901614280873) (lf 139653010145376) (lf 136901614280873) (lf 136901614280873)) (node (lf 136903762043033) (lf 1022407286104293408) (lf 136903762043033) (lf 136903762043033)) (node (lf 2056403) (lf 96768029491236) (lf 2056403) (lf 2056403)))) (node (node (node (lf 7158066364012550996100) (lf 3260681) (lf 127556100358206) (lf 7158066364012550996100)) (node (lf 11342766245) (lf 918833289090400308) (lf 11342766245) (lf 11342766245)) (node (lf 98531217821735768226848774) (lf 9150666023434607001652) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 827491) (lf 16845946950) (lf 827491) (lf 827491))) (node (node (lf 7453250302387237781643) (lf 3440955) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 97318524510351) (lf 1035947770123173978) (lf 97318524510351) (lf 97318524510351)) (node (lf 8117504253868195217548) (lf 1080990361923141710) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 132506789404873) (lf 90169483231246) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 810731505810817156) (lf 3424615) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 99517816152213) (lf 126455917625396) (lf 99517816152213) (lf 99517816152213)) (node (lf 1531272257321074708) (lf 936826794463068174) (lf 1531272257321074708) (lf 1531272257321074708)) (node (lf 8523735143) (lf 114359276273686) (lf 8523735143) (lf 8523735143))) (node (node (lf 1297089471455625232) (lf 1089614) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 1126004372998078634) (lf 8412526040109193527340) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 122610379350227) (lf 1022413883442593828) (lf 122610379350227) (lf 122610379350227)) (node (lf 7986798679) (lf 127554355527716) (lf 7986798679) (lf 7986798679)))) (node (node (node (lf 1237127) (lf 3227925) (lf 999920077514719312) (lf 1237127)) (node (lf 3959775267) (lf 102263641718842) (lf 3959775267) (lf 3959775267)) (node (lf 5973352521) (lf 9150593969139103825978) (lf 5973352521) (lf 5973352521)) (node (lf 134705812644005) (lf 1859804) (lf 134705812644005) (lf 134705812644005))) (node (node (lf 79174434898054) (lf 3342663) (lf 79174434898054) (lf 79174434898054)) (node (lf 62125695688749) (lf 1117018060839911524) (lf 62125695688749) (lf 62125695688749)) (node (lf 100949364644900102929432590) (lf 8855446081551400173658) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 893027) (lf 118756785979406) (lf 893027) (lf 893027))) (node (node (lf 3825475609) (lf 3424627) (lf 3825475609) (lf 3825475609)) (node (lf 12819259559) (lf 119860458373196) (lf 12819259559) (lf 12819259559)) (node (lf 122610110881991) (lf 1022431474555158548) (lf 122610110881991) (lf 122610110881991)) (node (lf 13577312605488510992464) (lf 14765211674) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 8338730055520019054755) (lf 15435874309) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1564847) (lf 9371909854331165917228) (lf 1564847) (lf 1564847)) (node (lf 53332690034767) (lf 1022425978204897318) (lf 53332690034767) (lf 53332690034767)) (node (lf 1693419988264353848) (lf 8560118009296671146032) (lf 1693419988264353848) (lf 1693419988264353848)))) (node (node (node (lf 1253511) (lf 3244321) (lf 1253511) (lf 1253511)) (node (lf 24741897609229) (lf 1080976069681348684) (lf 24741897609229) (lf 24741897609229)) (node (lf 6107537483) (lf 8486466156383682871372) (lf 6107537483) (lf 6107537483)) (node (lf 131407277777095) (lf 7674566187574735667212) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 11879456911) (lf 3473749) (lf 11879456911) (lf 11879456911)) (node (lf 11879686313) (lf 95669054717996) (lf 11879686313) (lf 11879686313)) (node (lf 101553901350691461298454544) (lf 9371981940512506298464) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 2056431) (lf 90169885884436) (lf 2056431) (lf 2056431))) (node (node (lf 50031738707979) (lf 3539325) (lf 50031738707979) (lf 50031738707979)) (node (lf 1405154423310975000) (lf 123159664394326) (lf 1405154423310975000) (lf 1405154423310975000)) (node (lf 1777753) (lf 1044959918186889238) (lf 1777753) (lf 1777753)) (node (lf 974947) (lf 107762877497376) (lf 974947) (lf 974947))) (node (node (lf 125905692598437) (lf 810742499852582956) (lf 125905692598437) (lf 125905692598437)) (node (lf 4765294659) (lf 1080959575597367342) (lf 4765294659) (lf 4765294659)) (node (lf 1144037465621479638) (lf 16845766704) (lf 1144037465621479638) (lf 1144037465621479638)) (node (lf 3113068) (lf 1044936275599523896) (lf 3113068) (lf 3113068))))) (node (node (node (node (lf 1335429) (lf 9408965512754617893054) (lf 999913472794427452) (lf 1335429)) (node (lf 8486285992611741450374) (lf 95666437734446) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 8412634141899923931268) (lf 1008905279020580916) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 123710025179297) (lf 1859644) (lf 123710025179297) (lf 123710025179297))) (node (node (lf 2885804043) (lf 3211569) (lf 2885804043) (lf 2885804043)) (node (lf 1433647) (lf 981902375571374166) (lf 1433647) (lf 1433647)) (node (lf 12249124497688531337228) (lf 1035945568885194830) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 66527500738633) (lf 14765096972) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 10403111059) (lf 3375457) (lf 10403111059) (lf 10403111059)) (node (lf 1482805) (lf 125356003328046) (lf 1482805) (lf 1482805)) (node (lf 6107619411) (lf 1022435872064864268) (lf 6107619411) (lf 6107619411)) (node (lf 16175177957) (lf 90170020102166) (lf 16175177957) (lf 16175177957))) (node (node (lf 87971266199692) (lf 12080021509) (lf 87971266199692) (lf 87971266199692)) (node (lf 34638710399027) (lf 139653278580836) (lf 34638710399027) (lf 34638710399027)) (node (lf 1008925627905540248) (lf 124805307662368) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 1728691) (lf 101166076067876) (lf 1728691) (lf 1728691)))) (node (node (node (lf 303109) (lf 3195149) (lf 999920076709412932) (lf 303109)) (node (lf 11879653541) (lf 981883683739484212) (lf 11879653541) (lf 11879653541)) (node (lf 1035937878814244998) (lf 9150503897146556252218) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 1892579) (lf 1044959922079203408) (lf 1892579) (lf 1892579))) (node (node (lf 81000834017446539126980612) (lf 3244351) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 105015240155279) (lf 1144034161180262490) (lf 105015240155279) (lf 105015240155279)) (node (lf 8707854109071898083468) (lf 1144046255204073550) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 132506789388457) (lf 7674638246268285353998) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 1252047977019793414) (lf 3309929) (lf 1252047977019793414) (lf 1252047977019793414)) (node (lf 134702322458773) (lf 112162668904506) (lf 134702322458773) (lf 134702322458773)) (node (lf 52232775721031) (lf 15234875406) (lf 52232775721031) (lf 52232775721031)) (node (lf 8523735087) (lf 127553416003606) (lf 8523735087) (lf 8523735087))) (node (node (lf 15100813457) (lf 14362001415) (lf 15100813457) (lf 15100813457)) (node (lf 9224227823600260169882) (lf 9150422824656682041388) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 9224371956933029675210) (lf 1130511269615927332) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 2040055) (lf 8560118003799113007142) (lf 2040055) (lf 2040055)))) (node (node (node (lf 204807) (lf 3162391) (lf 999920078051590232) (lf 204807)) (node (lf 12550774955) (lf 1116994971095728186) (lf 12550774955) (lf 12550774955)) (node (lf 14027399367) (lf 9371972912422530613306) (lf 14027399367) (lf 14027399367)) (node (lf 9003074085041039229124) (lf 15235530846) (lf 9003074085041039229124) (lf 9003074085041039229124))) (node (node (lf 1140973581) (lf 3490125) (lf 1140973581) (lf 1140973581)) (node (lf 11215841098488869093392) (lf 1080990363332509798) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 53331750412365) (lf 8855464095949909688410) (lf 53331750412365) (lf 53331750412365)) (node (lf 909387) (lf 127552879132686) (lf 909387) (lf 909387))) (node (node (lf 10805780631) (lf 3408249) (lf 10805780631) (lf 10805780631)) (node (lf 16577454247) (lf 131955086458956) (lf 16577454247) (lf 16577454247)) (node (lf 135804250415255) (lf 1130525562193559572) (lf 135804250415255) (lf 135804250415255)) (node (lf 13577312604388730732592) (lf 90170691190816) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 55528357437477) (lf 16107044869) (lf 55528357437477) (lf 55528357437477)) (node (lf 17114325179) (lf 9371927868729675431980) (lf 17114325179) (lf 17114325179)) (node (lf 69825498701903) (lf 1130525563401519142) (lf 69825498701903) (lf 69825498701903)) (node (lf 136905641238745) (lf 11811651632) (lf 136905641238745) (lf 136905641238745)))) (node (node (node (lf 1253509) (lf 3522851) (lf 1253509) (lf 1253509)) (node (lf 33538393350157) (lf 117656804573262) (lf 33538393350157) (lf 33538393350157)) (node (lf 6107521091) (lf 8412724216084984234060) (lf 6107521091) (lf 6107521091)) (node (lf 9076870068535266394310) (lf 8191093036038052151308) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 14026940557) (lf 3424599) (lf 14026940557) (lf 14026940557)) (node (lf 16174686377) (lf 11543363628) (lf 16174686377) (lf 16174686377)) (node (lf 132506252353741) (lf 9372026978707803340900) (lf 132506252353741) (lf 132506252353741)) (node (lf 1859755) (lf 990893083023835156) (lf 1859755) (lf 1859755))) (node (node (lf 14698111123) (lf 3441023) (lf 14698111123) (lf 14698111123)) (node (lf 11511308765289616048152) (lf 136353804124246) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 53332287348761) (lf 1022405086678351898) (lf 53332287348761) (lf 53332287348761)) (node (lf 679987) (lf 8560226086891635212320) (lf 679987) (lf 679987))) (node (node (lf 8412490009117514285188) (lf 918828890909671468) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 14161584323) (lf 9150566940944269787182) (lf 14161584323) (lf 14161584323)) (node (lf 139653010940118) (lf 936849884207251512) (lf 139653010940118) (lf 139653010940118)) (node (lf 25502253116) (lf 7969885253729721565240) (lf 25502253116) (lf 25502253116)))))) (node (node (node (node (node (lf 548869) (lf 1720444884563640414) (lf 118759604551736) (lf 548869)) (node (lf 56628003282983) (lf 1026915281966759980) (lf 56628003282983) (lf 56628003282983)) (node (lf 1613893) (lf 9372026949020989390894) (lf 1613893) (lf 1613893)) (node (lf 53332689952801) (lf 15235219512) (lf 53332689952801) (lf 53332689952801))) (node (node (lf 1646737) (lf 3162407) (lf 1646737) (lf 1646737)) (node (lf 90673421238057828838834188) (lf 125353251864654) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 14698504331) (lf 8855464088253328293964) (lf 14698504331) (lf 14698504331)) (node (lf 1908841) (lf 96766418878476) (lf 1908841) (lf 1908841))) (node (node (lf 1543675923) (lf 3277145) (lf 1543675923) (lf 1543675923)) (node (lf 3959840803) (lf 126455380754476) (lf 3959840803) (lf 3959840803)) (node (lf 1080987069898653896) (lf 1022401787203895308) (lf 1080987069898653896) (lf 1080987069898653896)) (node (lf 1941613) (lf 990899680093700116) (lf 1941613) (lf 1941613))) (node (node (lf 981886983751221386) (lf 95666571689989) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 1515689) (lf 131956025983066) (lf 1515689) (lf 1515689)) (node (lf 8120901657) (lf 1022431474957811738) (lf 8120901657) (lf 8120901657)) (node (lf 2007251) (lf 14765260832) (lf 2007251) (lf 2007251)))) (node (node (node (lf 1597575) (lf 3293443) (lf 1044957166320730172) (lf 1597575)) (node (lf 7046766631) (lf 1035923580733145134) (lf 7046766631) (lf 7046766631)) (node (lf 47834058006599) (lf 8486511179185817124916) (lf 47834058006599) (lf 47834058006599)) (node (lf 123709622460577) (lf 15235317828) (lf 123709622460577) (lf 123709622460577))) (node (node (lf 11476770955) (lf 3211577) (lf 11476770955) (lf 11476770955)) (node (lf 34637904994319) (lf 1117010364392734806) (lf 34637904994319) (lf 34637904994319)) (node (lf 114912724033677) (lf 1117012562409111630) (lf 114912724033677) (lf 114912724033677)) (node (lf 108807751456828358694338600) (lf 82472901722126) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 7748434236364146507923) (lf 3375461) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 31339638464533) (lf 102266661453876) (lf 31339638464533) (lf 31339638464533)) (node (lf 14698569875) (lf 16845471756) (lf 14698569875) (lf 14698569875)) (node (lf 15906480301) (lf 7969822184643240591382) (lf 15906480301) (lf 15906480301))) (node (node (lf 120957017686156) (lf 12483338298) (lf 120957017686156) (lf 120957017686156)) (node (lf 11584834534455804051498) (lf 139654083887216) (lf 11584834534455804051498) (lf 11584834534455804051498)) (node (lf 1794139) (lf 120957017284640) (lf 1794139) (lf 1794139)) (node (lf 136355885383860) (lf 104464611000356) (lf 136355885383860) (lf 136355885383860)))) (node (node (node (lf 1613957) (lf 3162383) (lf 118760544075846) (lf 1613957)) (node (lf 15637881001) (lf 1026919680147488820) (lf 15637881001) (lf 15637881001)) (node (lf 4899528773) (lf 8265105217603160948794) (lf 4899528773) (lf 4899528773)) (node (lf 57731139018789) (lf 1022439175700070488) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 13758505101) (lf 3227973) (lf 13758505101) (lf 13758505101)) (node (lf 7010555477762724118670) (lf 1144037459715145824) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 52232238784527) (lf 8486511197877514797142) (lf 52232238784527) (lf 52232238784527)) (node (lf 9150666052579048063176) (lf 1044913185855340558) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 1677910037) (lf 3285391) (lf 1677910037) (lf 1677910037)) (node (lf 1098977826827436180) (lf 125356808634426) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 52232641372183) (lf 1022408384810631188) (lf 52232641372183) (lf 52232641372183)) (node (lf 17114718439) (lf 96767358402586) (lf 17114718439) (lf 17114718439))) (node (node (lf 2617548835) (lf 15033171973) (lf 2617548835) (lf 2617548835)) (node (lf 1423171021246464044) (lf 9371864818334892130348) (lf 1423171021246464044) (lf 1423171021246464044)) (node (lf 123709890977997) (lf 124809335046180) (lf 123709890977997) (lf 123709890977997)) (node (lf 2023655) (lf 107763280150566) (lf 2023655) (lf 2023655)))) (node (node (node (lf 598033) (lf 3326231) (lf 127558247841886) (lf 598033)) (node (lf 12550758563) (lf 963882479503720524) (lf 12550758563) (lf 12550758563)) (node (lf 15638012101) (lf 1026932871938031692) (lf 15638012101) (lf 15638012101)) (node (lf 1892455) (lf 7674485122781442850828) (lf 1892455) (lf 1892455))) (node (node (lf 3288473613) (lf 3178833) (lf 3288473613) (lf 3288473613)) (node (lf 11879702701) (lf 1144040758115811430) (lf 11879702701) (lf 11879702701)) (node (lf 62127843434513) (lf 9150666044325327929434) (lf 62127843434513) (lf 62127843434513)) (node (lf 13355938164704931299370) (lf 84672327663636) (lf 13355938164704931299370) (lf 13355938164704931299370))) (node (node (lf 14563877013) (lf 3219847) (lf 14563877013) (lf 14563877013)) (node (lf 1107989974287270038) (lf 15033172046) (lf 1107989974287270038) (lf 1107989974287270038)) (node (lf 135804116066455) (lf 1022407285433204758) (lf 135804116066455) (lf 135804116066455)) (node (lf 132506789224625) (lf 101165807632416) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 88255274414891845003001860) (lf 16643981319) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 104465954111648) (lf 9371972904725949218860) (lf 104465954111648) (lf 104465954111648)) (node (lf 12913153249393756520526) (lf 124806381404208) (lf 12913153249393756520526) (lf 12913153249393756520526)) (node (lf 1121531563521802424) (lf 114361021104176) (lf 1121531563521802424) (lf 1121531563521802424))))) (node (node (node (node (lf 286731) (lf 14093884494345342271550) (lf 127555697705016) (lf 286731)) (node (lf 11745435815) (lf 1116987274514333740) (lf 11745435815) (lf 11745435815)) (node (lf 6778626117) (lf 9150422829054728552500) (lf 6778626117) (lf 6778626117)) (node (lf 1585320401457250336) (lf 124808529051708) (lf 1585320401457250336) (lf 1585320401457250336))) (node (node (lf 7379454317793767374980) (lf 3309863) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 130304007577765) (lf 131950321729614) (lf 130304007577765) (lf 130304007577765)) (node (lf 42336231399437) (lf 9150621000632472748108) (lf 42336231399437) (lf 42336231399437)) (node (lf 62129454243913) (lf 9395732492) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 1812127763) (lf 3440987) (lf 1812127763) (lf 1812127763)) (node (lf 12148170915) (lf 98967723868206) (lf 12148170915) (lf 12148170915)) (node (lf 1080987069898621072) (lf 1022413881831981068) (lf 1080987069898621072) (lf 1080987069898621072)) (node (lf 7584194605) (lf 114359142055956) (lf 7584194605) (lf 7584194605))) (node (node (lf 10403094669) (lf 126452763508743) (lf 10403094669) (lf 10403094669)) (node (lf 12416622761) (lf 126458870415456) (lf 12416622761) (lf 12416622761)) (node (lf 136904298930391) (lf 1044959918455324698) (lf 136904298930391) (lf 136904298930391)) (node (lf 2023635) (lf 6789194542823244169252) (lf 2023635) (lf 2023635)))) (node (node (node (lf 1335443) (lf 3178761) (lf 114361960628286) (lf 1335443)) (node (lf 3825606697) (lf 1144009971319816199) (lf 3825606697) (lf 3825606697)) (node (lf 98530627489893313900199942) (lf 9150611980239078457396) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1013431976714698912) (lf 1022439174492110918) (lf 1013431976714698912) (lf 1013431976714698912))) (node (node (lf 13624270987) (lf 3326265) (lf 13624270987) (lf 13624270987)) (node (lf 91277957943850287122169894) (lf 1026940570734198874) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 130306960629957) (lf 1035953265466703950) (lf 130306960629957) (lf 130306960629957)) (node (lf 136904835916005) (lf 7674566188674247294990) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 10182836929063844724740) (lf 3506533) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 11363464594523139899412) (lf 119858847760436) (lf 11363464594523139899412) (lf 11363464594523139899412)) (node (lf 5973254165) (lf 1022408384407977998) (lf 5973254165) (lf 5973254165)) (node (lf 8523751535) (lf 10066821142) (lf 8523751535) (lf 8523751535))) (node (node (lf 158336117121048) (lf 13691297868) (lf 158336117121048) (lf 158336117121048)) (node (lf 11584834533905444192282) (lf 810742496161595436) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 1558297154224275482) (lf 15235022880) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 8121147479) (lf 118758262374436) (lf 8121147479) (lf 8121147479)))) (node (node (node (lf 319495) (lf 3326223) (lf 127556637229126) (lf 319495)) (node (lf 3959791659) (lf 1116991671687872519) (lf 3959791659) (lf 3959791659)) (node (lf 5436416069) (lf 9150566947541339553850) (lf 5436416069) (lf 5436416069)) (node (lf 130307766132933) (lf 16846094424) (lf 130307766132933) (lf 130307766132933))) (node (node (lf 9961448974183116652550) (lf 3227975) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 8781505959783715618958) (lf 1080989263820882020) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 100949364644900102929465414) (lf 9150621006130030886998) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 9150666052579047833768) (lf 8560181040999756775438) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 2214797333) (lf 3482023) (lf 2214797333) (lf 2214797333)) (node (lf 12819308695) (lf 139650460008506) (lf 12819308695) (lf 12819308695)) (node (lf 103367511432038389123694614) (lf 1130511268542185492) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 1974385) (lf 104463939911706) (lf 1974385) (lf 1974385))) (node (node (lf 11208532131) (lf 15301640197) (lf 11208532131) (lf 11208532131)) (node (lf 1564859) (lf 1144008871808450604) (lf 1564859) (lf 1564859)) (node (lf 123160135155916) (lf 16845668388) (lf 123160135155916) (lf 123160135155916)) (node (lf 66527500640313) (lf 14765309990) (lf 66527500640313) (lf 66527500640313)))) (node (node (node (lf 79791760605869320014184452) (lf 3277083) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 26941055131685) (lf 1026932871938015239) (lf 26941055131685) (lf 26941055131685)) (node (lf 8560262142083443769540) (lf 1144026463994495052) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 108203214782563847118798918) (lf 81373255860236) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 5436219409) (lf 3342673) (lf 5436219409) (lf 5436219409)) (node (lf 11879702673) (lf 1144046255808168048) (lf 11879702673) (lf 11879702673)) (node (lf 62128917192721) (lf 8855464099248444571744) (lf 62128917192721) (lf 62128917192721)) (node (lf 1941707) (lf 87970862596116) (lf 1941707) (lf 1941707))) (node (node (lf 7969822190145161576596) (lf 3441021) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 1515577) (lf 16643981390) (lf 1515577) (lf 1515577)) (node (lf 9076770979996205891734) (lf 1022435872735952918) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 1085498367919390896) (lf 7674728328156437577760) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 125905692565667) (lf 17046683655) (lf 125905692565667) (lf 125905692565667)) (node (lf 104465954111648) (lf 9371783754641110941742) (lf 104465954111648) (lf 104465954111648)) (node (lf 140202833862875) (lf 1044959919931719728) (lf 140202833862875) (lf 140202833862875)) (node (lf 2089211) (lf 127555160834096) (lf 2089211) (lf 2089211))))) (node (node (node (node (lf 77978150488493595035746308) (lf 1148555360443678910) (lf 13288128572) (lf 77978150488493595035746308)) (node (lf 127005338427555) (lf 837765197128482862) (lf 127005338427555) (lf 127005338427555)) (node (lf 125907840311491) (lf 8412634130898297126964) (lf 125907840311491) (lf 125907840311491)) (node (lf 123710025212113) (lf 124809468690492) (lf 123710025212113) (lf 123710025212113))) (node (node (lf 2885787659) (lf 3359023) (lf 2885787659) (lf 2885787659)) (node (lf 1062946280693907596) (lf 139646433083399) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 100344827885064449117683724) (lf 981902372551442510) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 66528037642341) (lf 114358605185036) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 10403094675) (lf 3244383) (lf 10403094675) (lf 10403094675)) (node (lf 1466515) (lf 117659421818926) (lf 1466515) (lf 1466515)) (node (lf 745555) (lf 1130511268005314572) (lf 745555) (lf 745555)) (node (lf 893005) (lf 84672461881366) (lf 893005) (lf 893005))) (node (node (lf 14832378005) (lf 11678031918) (lf 14832378005) (lf 14832378005)) (node (lf 16711622825) (lf 126459138850916) (lf 16711622825) (lf 16711622825)) (node (lf 136904298930377) (lf 1022408385615937568) (lf 136904298930377) (lf 136904298930377)) (node (lf 2056371) (lf 828752495416639524) (lf 2056371) (lf 2056371)))) (node (node (node (lf 1089541) (lf 3293449) (lf 8560181070686570725444) (lf 1089541)) (node (lf 11879653543) (lf 98964972617780) (lf 11879653543) (lf 11879653543)) (node (lf 127008023060679) (lf 9372026952319524274228) (lf 127008023060679) (lf 127008023060679)) (node (lf 843875) (lf 1022435876628267088) (lf 843875) (lf 843875))) (node (node (lf 1155085) (lf 3506491) (lf 1155085) (lf 1155085)) (node (lf 105015240155303) (lf 1080983766262743130) (lf 105015240155303) (lf 105015240155303)) (node (lf 8707800064226900869260) (lf 1117019159478976590) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 132506789404841) (lf 7674593210272011567118) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 1237015) (lf 3457383) (lf 1237015) (lf 1237015)) (node (lf 101716973625493) (lf 131953475846196) (lf 101716973625493) (lf 101716973625493)) (node (lf 186922480205844) (lf 1022431474152505358) (lf 186922480205844) (lf 186922480205844)) (node (lf 7449927759) (lf 118757322850326) (lf 7449927759) (lf 7449927759))) (node (node (lf 1319065) (lf 638983) (lf 1319065) (lf 1319065)) (node (lf 1126004372998078618) (lf 9371756731943835041836) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 122610379350171) (lf 1022418281489170468) (lf 122610379350171) (lf 122610379350171)) (node (lf 17114800375) (lf 6789194543922755797030) (lf 17114800375) (lf 17114800375)))) (node (node (node (lf 1368199) (lf 3277077) (lf 14765654096) (lf 1368199)) (node (lf 3959775243) (lf 1026922978548154426) (lf 3959775243) (lf 3959775243)) (node (lf 7047094345) (lf 9371954898024021098554) (lf 7047094345) (lf 7047094345)) (node (lf 128108474179749) (lf 2056412) (lf 128108474179749) (lf 128108474179749))) (node (node (lf 95667176464518) (lf 3375437) (lf 95667176464518) (lf 95667176464518)) (node (lf 62125695688745) (lf 1117018059967332359) (lf 62125695688745) (lf 62125695688745)) (node (lf 100949364644899552838074382) (lf 9150593986731289870426) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 893003) (lf 999920073085534222) (lf 893003) (lf 893003))) (node (node (lf 5972959257) (lf 3473779) (lf 5972959257) (lf 5972959257)) (node (lf 12819259543) (lf 123158993305676) (lf 12819259543) (lf 12819259543)) (node (lf 135804653084887) (lf 1022435872601735188) (lf 135804653084887) (lf 135804653084887)) (node (lf 13577312605488510992432) (lf 127553684439066) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 1351717) (lf 15436128358) (lf 1351717) (lf 1351717)) (node (lf 2089151) (lf 8265123224305089069100) (lf 2089151) (lf 2089151)) (node (lf 69825498701915) (lf 936839988602601510) (lf 69825498701915) (lf 69825498701915)) (node (lf 1693419987324829752) (lf 101166881374256) (lf 1693419987324829752) (lf 1693419987324829752)))) (node (node (node (lf 1384583) (lf 3277089) (lf 1384583) (lf 1384583)) (node (lf 33538124898317) (lf 1117004866700378188) (lf 33538124898317) (lf 33538124898317)) (node (lf 5302214723) (lf 8412697194487219961932) (lf 5302214723) (lf 5302214723)) (node (lf 131407277777063) (lf 87970325725196) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 14026940559) (lf 3490133) (lf 14026940559) (lf 14026940559)) (node (lf 11879686289) (lf 98967589650476) (lf 11879686289) (lf 11879686289)) (node (lf 101553901350691461164236816) (lf 9150666047623862812768) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 1958091) (lf 91269397528596) (lf 1958091) (lf 1958091))) (node (node (lf 1270046982567772170) (lf 3359103) (lf 1270046982567772170) (lf 1270046982567772170)) (node (lf 1405189058262892568) (lf 125358687682646) (lf 1405189058262892568) (lf 1405189058262892568)) (node (lf 6510288983) (lf 10067140630) (lf 6510288983) (lf 6510288983)) (node (lf 974931) (lf 108862389141536) (lf 974931) (lf 974931))) (node (node (lf 125906229469349) (lf 810742499986800684) (lf 125906229469349) (lf 125906229469349)) (node (lf 5033746499) (lf 1116988373153202222) (lf 5033746499) (lf 5033746499)) (node (lf 123160269373654) (lf 124806918275128) (lf 123160269373654) (lf 123160269373654)) (node (lf 25502253116) (lf 12348522552) (lf 25502253116) (lf 25502253116))))) (node (node (node (node (lf 1597573) (lf 3162371) (lf 13959299132) (lf 1597573)) (node (lf 1384489) (lf 95666571952174) (lf 1384489) (lf 1384489)) (node (lf 1026930679425286276) (lf 1080962874132250676) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 123710025113761) (lf 2056252) (lf 123710025113761) (lf 123710025113761))) (node (node (lf 2885902347) (lf 3260721) (lf 2885902347) (lf 2885902347)) (node (lf 26941189349415) (lf 1026938371710943318) (lf 26941189349415) (lf 26941189349415)) (node (lf 114912724082829) (lf 1080981565829988430) (lf 114912724082829) (lf 114912724082829)) (node (lf 66527500738601) (lf 127552744914956) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 12013723795) (lf 3408225) (lf 12013723795) (lf 12013723795)) (node (lf 31339638579221) (lf 126455514972206) (lf 31339638579221) (lf 31339638579221)) (node (lf 14698602707) (lf 1022439170599796748) (lf 14698602707) (lf 14698602707)) (node (lf 16175177933) (lf 91269531746326) (lf 16175177933) (lf 16175177933))) (node (node (lf 990879889287708812) (lf 12080685108) (lf 990879889287708812) (lf 990879889287708812)) (node (lf 34638710399003) (lf 131956831289446) (lf 34638710399003) (lf 34638710399003)) (node (lf 1117015867454570648) (lf 1022424878290599968) (lf 1117015867454570648) (lf 1117015867454570648)) (node (lf 9224480056518695862450) (lf 855774093315112996) (lf 9224480056518695862450) (lf 9224480056518695862450)))) (node (node (node (lf 565253) (lf 3244301) (lf 14765555780) (lf 565253)) (node (lf 12416524453) (lf 1008905281503756340) (lf 12416524453) (lf 12416524453)) (node (lf 8486466154191170060422) (lf 981886979388588090) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1859779) (lf 13959454800) (lf 1859779) (lf 1859779))) (node (node (lf 9887797121270329483268) (lf 3277119) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 131403519221903) (lf 1026943869403299936) (lf 131403519221903) (lf 131403519221903)) (node (lf 44535523139599) (lf 8265123247394833252438) (lf 44535523139599) (lf 44535523139599)) (node (lf 136904835899593) (lf 96766553096206) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 14429659287) (lf 3342697) (lf 14429659287) (lf 14429659287)) (node (lf 828761849185206420) (lf 12482887738) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 65427317923927) (lf 16845488142) (lf 65427317923927) (lf 65427317923927)) (node (lf 7449731119) (lf 87971265249306) (lf 7449731119) (lf 7449731119))) (node (node (lf 1843361) (lf 14362402902) (lf 1843361) (lf 1843361)) (node (lf 33539064504365) (lf 9371783753541599313964) (lf 33539064504365) (lf 33539064504365)) (node (lf 9224371956933029675162) (lf 1022425978070679588) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 17114783975) (lf 101166210285606) (lf 17114783975) (lf 17114783975)))) (node (node (node (lf 335879) (lf 3211543) (lf 14765719640) (lf 335879)) (node (lf 11611234443) (lf 1144016568860000314) (lf 11611234443) (lf 11611234443)) (node (lf 14564270279) (lf 9372026955618059157562) (lf 14564270279) (lf 14564270279)) (node (lf 9003074085041039229092) (lf 16846143582) (lf 9003074085041039229092) (lf 9003074085041039229092))) (node (node (lf 2214731791) (lf 3359055) (lf 2214731791) (lf 2214731791)) (node (lf 11216124826914795126824) (lf 1080990363466727526) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 62127843434573) (lf 9150612001129799385178) (lf 62127843434573) (lf 62127843434573)) (node (lf 909355) (lf 5903633724897170210836) (lf 909355) (lf 909355))) (node (node (lf 12416393367) (lf 3424633) (lf 12416393367) (lf 12416393367)) (node (lf 16577454231) (lf 136353133035596) (lf 16577454231) (lf 16577454231)) (node (lf 122609976631447) (lf 1044959918052671508) (lf 122609976631447) (lf 122609976631447)) (node (lf 132507192074417) (lf 91270202834976) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 55528894308389) (lf 16107217008) (lf 55528894308389) (lf 55528894308389)) (node (lf 12819308721) (lf 8486511174787770613804) (lf 12819308721) (lf 12819308721)) (node (lf 52232909938767) (lf 1044959919260631078) (lf 52232909938767) (lf 52232909938767)) (node (lf 136905641107641) (lf 104465416306736) (lf 136905641107641) (lf 136905641107641)))) (node (node (node (lf 1384581) (lf 3195173) (lf 1384581) (lf 1384581)) (node (lf 33538124849165) (lf 119855693643854) (lf 33538124849165) (lf 33538124849165)) (node (lf 13758980291) (lf 8486511192379956658252) (lf 13758980291) (lf 13758980291)) (node (lf 9076870068535266394278) (lf 90169349013516) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 11879587985) (lf 3473751) (lf 11879587985) (lf 11879587985)) (node (lf 16174686353) (lf 117659287601196) (lf 16174686353) (lf 16174686353)) (node (lf 123709085556881) (lf 9372026979807314968678) (lf 123709085556881) (lf 123709085556881)) (node (lf 2056395) (lf 101165002326036) (lf 2056395) (lf 2056395))) (node (node (lf 12550627467) (lf 3473791) (lf 12550627467) (lf 12550627467)) (node (lf 1515701) (lf 139652339056726) (lf 1515701) (lf 1515701)) (node (lf 66526426882121) (lf 1022407285701640218) (lf 66526426882121) (lf 66526426882121)) (node (lf 1666396739890462770) (lf 114359947362336) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 8412526037914533249156) (lf 94566926106668) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 13624729795) (lf 9150593962542034059310) (lf 13624729795) (lf 13624729795)) (node (lf 139652943790294) (lf 1022431476971077688) (lf 139652943790294) (lf 139652943790294)) (node (lf 25502253116) (lf 8191246182614638837816) (lf 25502253116) (lf 25502253116)))))) (node (node (node (node (node (lf 90119) (lf 1720444884563640382) (lf 999920075904106552) (lf 90119)) (node (lf 10846892702916925472774) (lf 1026915282100977708) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 5167947843) (lf 837768491972378676) (lf 5167947843) (lf 5167947843)) (node (lf 53332287299617) (lf 16845832248) (lf 53332287299617) (lf 53332287299617))) (node (node (lf 1384601) (lf 3211559) (lf 1384601) (lf 1384601)) (node (lf 97318390292645) (lf 125353386082382) (lf 97318390292645) (lf 97318390292645)) (node (lf 981896882577490058) (lf 9150611993433217990732) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 62129454243941) (lf 101164465455116) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 1812111379) (lf 3342681) (lf 1812111379) (lf 1812111379)) (node (lf 3959840787) (lf 131952938975276) (lf 3959840787) (lf 3959840787)) (node (lf 1008921229187940496) (lf 1022405085738827788) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 7584194661) (lf 107762072190996) (lf 7584194661) (lf 7584194661))) (node (node (lf 10805797013) (lf 98965106622469) (lf 10805797013) (lf 10805797013)) (node (lf 1515673) (lf 136354072559706) (lf 1515673) (lf 1515673)) (node (lf 66526963769369) (lf 1022435873004388378) (lf 66526963769369) (lf 66526963769369)) (node (lf 2007219) (lf 122056528871456) (lf 2007219) (lf 2007219)))) (node (node (node (lf 1204363) (lf 3416479) (lf 14898937916) (lf 1204363)) (node (lf 3288670245) (lf 1035923580867362862) (lf 3288670245) (lf 3288670245)) (node (lf 56630151028807) (lf 8855446060660679245876) (lf 56630151028807) (lf 56630151028807)) (node (lf 1013431976714764496) (lf 1022431477910601798) (lf 1013431976714764496) (lf 1013431976714764496))) (node (node (lf 13624254603) (lf 3227961) (lf 13624254603) (lf 13624254603)) (node (lf 25841409253391) (lf 1144031961552699399) (lf 25841409253391) (lf 25841409253391)) (node (lf 130306960662733) (lf 1144034160575987790) (lf 130306960662733) (lf 130306960662733)) (node (lf 108807751488355205487591464) (lf 84671925010446) (lf 108807751488355205487591464) (lf 108807751488355205487591464))) (node (node (lf 1220629) (lf 3391845) (lf 1220629) (lf 1220629)) (node (lf 33538661720085) (lf 112162266251316) (lf 33538661720085) (lf 33538661720085)) (node (lf 981902380672499858) (lf 1022398488803180558) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 1080994217999302828) (lf 8191183113528157863958) (lf 1080994217999302828) (lf 1080994217999302828))) (node (node (lf 1318945) (lf 12482723847) (lf 1318945) (lf 1318945)) (node (lf 11584834534455804051482) (lf 139654620758136) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 52232909905947) (lf 124809335013408) (lf 52232909905947) (lf 52232909905947)) (node (lf 2023543) (lf 7674728330355460833316) (lf 2023543) (lf 2023543)))) (node (node (node (lf 1105927) (lf 3211535) (lf 999920076843630662) (lf 1105927)) (node (lf 8560118009301034123428) (lf 1035926879268028468) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 5436416071) (lf 8412679170193105797178) (lf 5436416071) (lf 5436416071)) (node (lf 13134568226422340206660) (lf 1044959922616074328) (lf 13134568226422340206660) (lf 13134568226422340206660))) (node (node (lf 13758734477) (lf 3342661) (lf 13758734477) (lf 13758734477)) (node (lf 8781505959783715651750) (lf 1035953267547095140) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 52232104534087) (lf 8855446079352376918102) (lf 52232104534087) (lf 52232104534087)) (node (lf 9150666052579048063144) (lf 9529950222) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 2214797335) (lf 3375473) (lf 2214797335) (lf 2214797335)) (node (lf 1098979476296204436) (lf 126456320278586) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 103367511432038939215151174) (lf 1022413882368851988) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 16040911023) (lf 101165404979226) (lf 16040911023) (lf 16040911023))) (node (node (lf 2885984291) (lf 15033475168) (lf 2885984291) (lf 2885984291)) (node (lf 1564735) (lf 981879282807193644) (lf 1564735) (lf 1564735)) (node (lf 15101305051) (lf 1022439172210409508) (lf 15101305051) (lf 15101305051)) (node (lf 2023639) (lf 108862791794726) (lf 2023639) (lf 2023639)))) (node (node (node (lf 335897) (lf 3162395) (lf 335897) (lf 335897)) (node (lf 12550758539) (lf 981896877879017548) (lf 12550758539) (lf 12550758539)) (node (lf 14564335817) (lf 1035940071326990412) (lf 14564335817) (lf 14564335817)) (node (lf 65427989127239) (lf 78074720927756) (lf 65427989127239) (lf 65427989127239))) (node (node (lf 5435957261) (lf 3211601) (lf 5435957261) (lf 5435957261)) (node (lf 132503030849709) (lf 1144040757645852679) (lf 132503030849709) (lf 132503030849709)) (node (lf 62128917192781) (lf 9372026973210245202010) (lf 62128917192781) (lf 62128917192781)) (node (lf 1958125) (lf 6051252713483388846100) (lf 1958125) (lf 1958125))) (node (node (lf 12416458905) (lf 3375485) (lf 12416458905) (lf 12416458905)) (node (lf 1107986675349635222) (lf 15301640270) (lf 1107986675349635222) (lf 1107986675349635222)) (node (lf 9076798002144061571270) (lf 1022418280549646358) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 1085498367919587536) (lf 891800691847692320) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 88255274414894044026257412) (lf 16644104312) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 12752191664) (lf 9371981911925203976236) (lf 12752191664) (lf 12752191664)) (node (lf 12913288357932669026390) (lf 1022424879364341808) (lf 12913288357932669026390) (lf 12913288357932669026390)) (node (lf 9187586568371679461560) (lf 118759067680816) (lf 9187586568371679461560) (lf 9187586568371679461560))))) (node (node (node (node (lf 548875) (lf 140204310257855) (lf 12751192124) (lf 548875)) (node (lf 127005338443943) (lf 1116987274648551468) (lf 127005338443943) (lf 127005338443943)) (node (lf 97926681079912863791333380) (lf 9371783757939645825076) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 12986944728738332016672) (lf 118753900298300) (lf 12986944728738332016672) (lf 12986944728738332016672))) (node (node (lf 1138699) (lf 3375405) (lf 1138699) (lf 1138699)) (node (lf 792728653582860428) (lf 136348368306254) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 44535388872717) (lf 9371981929517390020684) (lf 44535388872717) (lf 44535388872717)) (node (lf 62129454243881) (lf 104463000387596) (lf 62129454243881) (lf 62129454243881))) (node (node (lf 3422740499) (lf 3473755) (lf 3422740499) (lf 3422740499)) (node (lf 12148170899) (lf 102266258800686) (lf 12148170899) (lf 12148170899)) (node (lf 8855446076609772716176) (lf 1022418279878557708) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 893029) (lf 14765162516) (lf 893029) (lf 893029))) (node (node (lf 14832328853) (lf 11543814188) (lf 14832328853) (lf 14832328853)) (node (lf 12416622745) (lf 131956428636256) (lf 12416622745) (lf 12416622745)) (node (lf 123709622509721) (lf 15234973722) (lf 123709622509721) (lf 123709622509721)) (node (lf 2023603) (lf 8191147092427720228900) (lf 2023603) (lf 2023603)))) (node (node (node (lf 1597587) (lf 3211529) (lf 118760007204926) (lf 1597587)) (node (lf 7046832169) (lf 837768495663366196) (lf 7046832169) (lf 7046832169)) (node (lf 98531217785703672605851654) (lf 8855473082258443518004) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1013431976446263456) (lf 1044959921408114758) (lf 1013431976446263456) (lf 1013431976446263456))) (node (node (lf 11476885643) (lf 3359035) (lf 11476885643) (lf 11476885643)) (node (lf 91277957880799342247591950) (lf 1026940570868416602) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 121509793800333) (lf 1080989262411497550) (lf 121509793800333) (lf 121509793800333)) (node (lf 128108608659657) (lf 87970459942926) (lf 128108608659657) (lf 128108608659657))) (node (node (lf 12147925139) (lf 3359079) (lf 12147925139) (lf 12147925139)) (node (lf 101716973740197) (lf 123157382692916) (lf 101716973740197) (lf 101716973740197)) (node (lf 186922882973764) (lf 1022413881966198798) (lf 186922882973764) (lf 186922882973764)) (node (lf 7584211023) (lf 107762206408726) (lf 7584211023) (lf 7584211023))) (node (node (lf 158336117121040) (lf 13691314252) (lf 158336117121040) (lf 158336117121040)) (node (lf 105015911276699) (lf 8043591158634331406380) (lf 105015911276699) (lf 105015911276699)) (node (lf 1558297154224209946) (lf 16845635616) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 8523800679) (lf 14765293604) (lf 8523800679) (lf 8523800679)))) (node (node (node (lf 581639) (lf 3178773) (lf 990910679236673616) (lf 581639)) (node (lf 3154468899) (lf 1144013270325116980) (lf 3154468899) (lf 3154468899)) (node (lf 5973286981) (lf 8486511182484352008250) (lf 5973286981) (lf 5973286981)) (node (lf 130307766132901) (lf 124809469722718) (lf 130307766132901) (lf 130307766132901))) (node (node (lf 9961593089371192508422) (lf 3260743) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 8781505959233624260750) (lf 1080989262411497479) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 100949364581849158054887438) (lf 9371981935014948159574) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 9150666052578913616040) (lf 108861181181966) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 3825410069) (lf 3359091) (lf 3825410069) (lf 3825410069)) (node (lf 12416508055) (lf 13690847308) (lf 12416508055) (lf 12416508055)) (node (lf 122610110882003) (lf 1022425976996937748) (lf 122610110882003) (lf 122610110882003)) (node (lf 62129856913489) (lf 114359544709146) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 11476967587) (lf 15301910628) (lf 11476967587) (lf 11476967587)) (node (lf 12819325103) (lf 8412679162496524402732) (lf 12819325103) (lf 12819325103)) (node (lf 1826911) (lf 1022413883576811558) (lf 1826911) (lf 1826911)) (node (lf 1693419988264484952) (lf 122056931524646) (lf 1693419988264484952) (lf 1693419988264484952)))) (node (node (node (lf 1106053) (lf 3178785) (lf 1106053) (lf 1106053)) (node (lf 26941055131661) (lf 1026932874287022156) (lf 26941055131661) (lf 26941055131661)) (node (lf 1663051) (lf 8265105227498765598796) (lf 1663051) (lf 1663051)) (node (lf 108203214782563847118798886) (lf 82472767504396) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 9731956877) (lf 3375445) (lf 9731956877) (lf 9731956877)) (node (lf 16174686383) (lf 1144050653720461432) (lf 16174686383) (lf 16174686383)) (node (lf 101553310987325458780586000) (lf 8855473106447699329120) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 1941675) (lf 7231862348601457147924) (lf 1941675) (lf 1941675))) (node (node (lf 1269787) (lf 3473789) (lf 1269787) (lf 1269787)) (node (lf 66524279119913) (lf 17046683726) (lf 66524279119913) (lf 66524279119913)) (node (lf 9076798002144061472918) (lf 124809334931478) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 1085498367650955440) (lf 7969876233336327274528) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 125906229436579) (lf 17046757502) (lf 125906229436579) (lf 125906229436579)) (node (lf 12349472928) (lf 9150503890549486485550) (lf 12349472928) (lf 12349472928)) (node (lf 140202833862871) (lf 11811971120) (lf 140202833862871) (lf 140202833862871)) (node (lf 2056411) (lf 891813885987225656) (lf 2056411) (lf 2056411))))) (node (node (node (node (lf 1138821) (lf 1148555360443547838) (lf 972891874627551292) (lf 1138821)) (node (lf 15503515811) (lf 918829990421299246) (lf 15503515811) (lf 15503515811)) (node (lf 125907840344261) (lf 8855355988668131672116) (lf 125907840344261) (lf 125907840344261)) (node (lf 123710025212065) (lf 127558583386172) (lf 123710025212065) (lf 123710025212065))) (node (node (lf 5033271307) (lf 3457327) (lf 5033271307) (lf 5033271307)) (node (lf 1062944631225090188) (lf 139647037456462) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 12249124497688531386380) (lf 1008923970718318670) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 62129454227529) (lf 118756651761676) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 12013707411) (lf 3277151) (lf 12013707411) (lf 12013707411)) (node (lf 12550824099) (lf 119858445107246) (lf 12550824099) (lf 12550824099)) (node (lf 680003) (lf 1022425976460066828) (lf 680003) (lf 680003)) (node (lf 892973) (lf 6789122477532624715798) (lf 892973) (lf 892973))) (node (node (lf 14832377997) (lf 11677319175) (lf 14832377997) (lf 14832377997)) (node (lf 16711622809) (lf 131956697071716) (lf 16711622809) (lf 16711622809)) (node (lf 136904298930329) (lf 1022413883174158368) (lf 136904298930329) (lf 136904298930329)) (node (lf 1859795) (lf 990893084097576996) (lf 1859795) (lf 1859795)))) (node (node (node (lf 106501) (lf 3326217) (lf 990906280384790596) (lf 106501)) (node (lf 12416524455) (lf 98965106835508) (lf 12416524455) (lf 12416524455)) (node (lf 127008023044291) (lf 918836583800078394) (lf 127008023044291) (lf 127008023044291)) (node (lf 811043) (lf 124809335406672) (lf 811043) (lf 811043))) (node (node (lf 9887652990688889487364) (lf 3522875) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 97318524477583) (lf 1117012563281772634) (lf 97318524477583) (lf 97318524477583)) (node (lf 8707854109071898132620) (lf 1144040757645852750) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 136905372803301) (lf 91268994875406) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 1252013892092182534) (lf 3178857) (lf 1252013892092182534) (lf 1252013892092182534)) (node (lf 134702591025317) (lf 136351522422836) (lf 134702591025317) (lf 134702591025317)) (node (lf 186922882859028) (lf 1022435872199081998) (lf 186922882859028) (lf 186922882859028)) (node (lf 7449927727) (lf 14765178902) (lf 7449927727) (lf 7449927727))) (node (node (lf 15100813465) (lf 1105998) (lf 15100813465) (lf 15100813465)) (node (lf 1126004372998013082) (lf 8264979109117012951084) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 122610245066907) (lf 124805576097828) (lf 122610245066907) (lf 122610245066907)) (node (lf 16712130791) (lf 8560081975002093977638) (lf 16712130791) (lf 16712130791)))) (node (node (node (lf 1630343) (lf 3293461) (lf 122059750096976) (lf 1630343)) (node (lf 11745468587) (lf 1026922978682372154) (lf 11745468587) (lf 11745468587)) (node (lf 7047159881) (lf 8486529196882861523002) (lf 7047159881) (lf 7047159881)) (node (lf 130307497435301) (lf 1044959923018727518) (lf 130307497435301) (lf 130307497435301))) (node (node (lf 95667109314694) (lf 3440973) (lf 95667109314694) (lf 95667109314694)) (node (lf 62125695688721) (lf 1117018060974129252) (lf 62125695688721) (lf 62125695688721)) (node (lf 1712209) (lf 9371954915616207143002) (lf 1712209) (lf 1712209)) (node (lf 892971) (lf 14765113358) (lf 892971) (lf 892971))) (node (node (lf 5973155865) (lf 3252619) (lf 5973155865) (lf 5973155865)) (node (lf 12013854871) (lf 125358016593996) (lf 12013854871) (lf 12013854871)) (node (lf 122610110881943) (lf 124809334915092) (lf 122610110881943) (lf 122610110881943)) (node (lf 13577312605488510795824) (lf 6789140497428692369440) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 29140078338083) (lf 15435874311) (lf 29140078338083) (lf 29140078338083)) (node (lf 17114325167) (lf 8412697176895033917484) (lf 17114325167) (lf 17114325167)) (node (lf 53332690001999) (lf 1022431475763118118) (lf 53332690001999) (lf 53332690001999)) (node (lf 136905775456473) (lf 120958090706992) (lf 136905775456473) (lf 136905775456473)))) (node (node (node (lf 1646727) (lf 3293473) (lf 1646727) (lf 1646727)) (node (lf 33538393350181) (lf 1144026464464650316) (lf 33538393350181) (lf 33538393350181)) (node (lf 6107553867) (lf 9150566957436944203852) (lf 6107553867) (lf 6107553867)) (node (lf 128108608413863) (lf 7231862344203410636812) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 10805715085) (lf 3359063) (lf 10805715085) (lf 10805715085)) (node (lf 16174686381) (lf 102266124582956) (lf 16174686381) (lf 16174686381)) (node (lf 123709085556937) (lf 8855473108646722584676) (lf 123709085556937) (lf 123709085556937)) (node (lf 1958059) (lf 96766955749396) (lf 1958059) (lf 1958059))) (node (node (lf 1270064574753816586) (lf 3383707) (lf 1270064574753816586) (lf 1270064574753816586)) (node (lf 11511308765289616048152) (lf 126458199326806) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 8120901719) (lf 15234940950) (lf 8120901719) (lf 8120901719)) (node (lf 974899) (lf 7969930276531855818784) (lf 974899) (lf 974899))) (node (node (lf 125906229502117) (lf 837764097616855084) (lf 125906229502117) (lf 125906229502117)) (node (lf 13356277955) (lf 1144009971320078382) (lf 13356277955) (lf 13356277955)) (node (lf 1144037465621479638) (lf 1022424879901212728) (lf 1144037465621479638) (lf 1144037465621479638)) (node (lf 3113020) (lf 104465953177656) (lf 3113020) (lf 3113020))))) (node (node (node (node (lf 1138823) (lf 3195139) (lf 14496235580) (lf 1138823)) (node (lf 2751782949) (lf 963865986829303854) (lf 2751782949) (lf 2751782949)) (node (lf 1026932878448541828) (lf 1144013269854961716) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 123709890961617) (lf 936853182742134846) (lf 123709890961617) (lf 123709890961617))) (node (node (lf 5033385995) (lf 3309873) (lf 5033385995) (lf 5033385995)) (node (lf 26941189349391) (lf 1026938371845161046) (lf 26941189349391) (lf 26941189349391)) (node (lf 121509793849541) (lf 1144031961552699470) (lf 121509793849541) (lf 121509793849541)) (node (lf 66528037642313) (lf 8559955861018387841038) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 14161207443) (lf 3440993) (lf 14161207443) (lf 14161207443)) (node (lf 33538661834773) (lf 131953073193006) (lf 33538661834773) (lf 33538661834773)) (node (lf 14430134467) (lf 1130525561656688652) (lf 14430134467) (lf 14430134467)) (node (lf 16175177901) (lf 96767089967126) (lf 16175177901) (lf 16175177901))) (node (node (lf 120957017735316) (lf 12080021511) (lf 120957017735316) (lf 120957017735316)) (node (lf 33539064487963) (lf 136354877866086) (lf 33539064487963) (lf 33539064487963)) (node (lf 1117012018962432152) (lf 1022425977802244128) (lf 1117012018962432152) (lf 1117012018962432152)) (node (lf 16712114405) (lf 120957285400612) (lf 16712114405) (lf 16712114405)))) (node (node (node (lf 1155205) (lf 3260685) (lf 122058944790596) (lf 1155205)) (node (lf 15637749925) (lf 1008905281637974068) (lf 15637749925) (lf 15637749925)) (node (lf 1035945575462789254) (lf 1008908577555464250) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 1859747) (lf 15235416144) (lf 1859747) (lf 1859747))) (node (node (lf 11610988683) (lf 3350935) (lf 11610988683) (lf 11610988683)) (node (lf 105015105904783) (lf 1035951068658057312) (lf 105015105904783) (lf 105015105904783)) (node (lf 52232238784583) (lf 8412697199984778100822) (lf 52232238784583) (lf 52232238784583)) (node (lf 136904835899561) (lf 101164599672846) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 14429642899) (lf 3359083) (lf 14429642899) (lf 14429642899)) (node (lf 1098979476296319140) (lf 117660227125306) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 52232775720983) (lf 1022401787740766228) (lf 52232775720983) (lf 52232775720983)) (node (lf 16175194343) (lf 90170288537626) (lf 16175194343) (lf 16175194343))) (node (node (lf 15100813465) (lf 14630821978) (lf 15100813465) (lf 15100813465)) (node (lf 4094124085) (lf 8043699245025388494892) (lf 4094124085) (lf 4094124085)) (node (lf 9224371956933029609626) (lf 936838889090973732) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 17114783959) (lf 999890383050080294) (lf 17114783959) (lf 17114783959)))) (node (node (node (lf 335877) (lf 3227927) (lf 122060286967896) (lf 335877)) (node (lf 11745452195) (lf 112159112151116) (lf 11745452195) (lf 11745452195)) (node (lf 15638012103) (lf 9372062984415078187066) (lf 15638012103) (lf 15638012103)) (node (lf 8707908163813707907236) (lf 15571116136) (lf 8707908163813707907236) (lf 8707908163813707907236))) (node (node (lf 3288473615) (lf 3408207) (lf 3288473615) (lf 3288473615)) (node (lf 91882494582086001678942224) (lf 1117019160351539302) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 44535523155985) (lf 9371972930014716657754) (lf 44535523155985) (lf 44535523155985)) (node (lf 811083) (lf 6789077440436839301140) (lf 811083) (lf 811083))) (node (node (lf 14563877015) (lf 3449251) (lf 14563877015) (lf 14563877015)) (node (lf 16577257623) (lf 139651667968076) (lf 16577257623) (lf 16577257623)) (node (lf 118211661586583) (lf 15234924564) (lf 118211661586583) (lf 118211661586583)) (node (lf 132507191877809) (lf 7674638256163890004000) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 55528894341157) (lf 16107044871) (lf 55528894341157) (lf 55528894341157)) (node (lf 12819308705) (lf 8855446056262632734764) (lf 12819308705) (lf 12819308705)) (node (lf 69825364451415) (lf 15235072038) (lf 69825364451415) (lf 69825364451415)) (node (lf 136904835801273) (lf 107763951239216) (lf 136904835801273) (lf 136904835801273)))) (node (node (node (lf 1646725) (lf 3227941) (lf 1646725) (lf 1646725)) (node (lf 59927477723149) (lf 119855827861582) (lf 59927477723149) (lf 59927477723149)) (node (lf 14698520779) (lf 8855446073854818779212) (lf 14698520779) (lf 14698520779)) (node (lf 8781695141208057757862) (lf 91268860657676) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 14027071633) (lf 3178841) (lf 14027071633) (lf 14027071633)) (node (lf 8855234388183685070992) (lf 119858310889516) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 132505178579089) (lf 1022395190134030348) (lf 132505178579089) (lf 132505178579089)) (node (lf 2056363) (lf 120956211658772) (lf 2056363) (lf 2056363))) (node (node (lf 14698111115) (lf 3506559) (lf 14698111115) (lf 14698111115)) (node (lf 12416622761) (lf 123159932829786) (lf 12416622761) (lf 12416622761)) (node (lf 6510288969) (lf 1022408385213284378) (lf 6510288969) (lf 6510288969)) (node (lf 2023669) (lf 990910676015448096) (lf 2023669) (lf 2023669))) (node (node (lf 8412526040113556504708) (lf 94567060324396) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 14161600707) (lf 8486529190285791756334) (lf 14161600707) (lf 14161600707)) (node (lf 1843297) (lf 1022435875017654328) (lf 1843297) (lf 1843297)) (node (lf 2089087) (lf 108863999754296) (lf 2089087) (lf 2089087)))))))
set_option maxRecDepth 524288 in
private def p34898 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x255c48151a190de467e4b18844a33b06ac481919b92ae21ca87dc7b30a8e43ec33648e791ce302e4b2883a977305a4522c0fd0119281e1e083bf13e51e463c0878907121f8a1cbcbb30f221e243798781072e281c35b87690ece196c3f1865d04820404022808d004609041c882f703f1281e5d986f3140e291412086c30ed12ece3c486f30f021b043b38a5788ce1f82522ca0714ae1fc470e82fd1489295e50383970dfe1bcc3f8876d1c3a291407d82950722295c5dc8c0a94af0efc5d94a45872229141ca8a55077e2902522ca57077e29128c8c0ff0119281e1cb87890f021f8c36186c1140d35860d383ee940f38746b083bf140d358637987f114ae29548c88d610119281e3ca86ff0f022ecc50383409ac31db407f83ee940f0f040208d61140e02348c281b907dd358637f82f707de064c14a4bb3948a29041e0808d230a2ecc0618294872f1e543c487f10f02466c35b8e1d072e1f94703816902ca0d046b0832318160fbc1e082f71765466e3c487810fc205ac3f14bb987862ee28ccc42b150d465e41d896510b94656202852ea3272abc556808ca323295c52a9184a31b4634418518f920646364ab88e885f30be4046487f9092255c43f518b81ea02328c4c16b0119461e17783eca30b0bf417d808c875309341e083a8a3070b9c8c0c743059545fe89b9074a2fb0dac1b1811b02ba05028bdd15f0b821c0c292852304ba45e612c803286330c6418b9118a2ef1fb43de8745102923ee4af88faa2eb040404648b7918222da49ac94d126925d64ba88af22e7201c8b8c777074945be48e860aa2db42944b3516b8eaa0b441635169885638c28b3c96b123945960c09142a2c7259c46ec97711b943f631a90fca2c31ebc3998804a2bf1be43cb85c0a2bb10ac3365115905644528adc0f301a545663f88311079a0eea88ec465011941be3f8906d077241bc18b83192239455e437886792c6219a8aac875106720cc036506d8fe21c04132826720d9454e43988a792ae229a455c9191155454628d8548a29f19dc365514d8e5a20124a1c7430ed91b964a186e4a2971d0440951498f7e204a88dc7f10f360c5c18c911b0b85451e3f885c7030216fc2de87010f360eea413c82712d1451626e8756a2871fc413083cf076d45061308702a27f20ac8849114a2771c9489d513d84b644ee0638294a2134424484513992ee242288ac5af0b5a1b6c88a4921923a1832485c739101520663a08818905725d44bc882b104e259c4859138905320a449051398b5e44de36a87f2a26b15d42a4513386da44c616883e4912b1c5c2cec7f9100916662cc80890b3915be87788948ad315bc3c68568a25f1fcc881912d8f5e1ccc40346718c6a19c2895c7150ff91fe688187f8a25308e4119865ca24f18ec31f821aa24b06fc1c383e8927f20ac49f86e4922320a448851238e2a44862f087f312ce20ac48489752129447e4b5890aa23b121488dc48300654466240847d0065142e285890aa22f1a1c3375101a20225ea88ac7751009444e31e863f006544463d885e31009443e4b788d9929a2362886c755221725a44b58948928f41c44a351099056259c3f951078e5a201a882c2d30ead440e8778974a1f30c4487c510192be24ca87fc6f70de60eca4a0c9410dc943f62158670a1f724d44a688fca1f31bdc37983cd076543de0638296a1eb1b5c3718757053e1342879c5130a8d43c648490ef92ee259a44bc94d112d43b60898132a1d70de403688a91067251441950e9862a1e7408f83648ceb0fdc21d42b980aa19d415c821a868f010c11981cd03f90cf619e8787068d439e4b28870a1cb14742de50e381c606a208bc119022e1e7202fc06300be024c05b50e186160eca86fc7c7028143761848364a0d31f1483450db88b6142286cc1230b6e149a86bc04102c6023286ac1cd03f607e4869c7a3068143460e681faa19f0f0445850cd80aa095c12c821a9ef708d411982909ee343347b8844d1ef5433622a84511ed9419e833843f08b2116c25850cb8fe2096c38150c9845a0dca863c18d1dd5431612b8725218711fc38150c192ca226a85fc45b0a1942f602b845f011942ee1ee8f60a1730f7c1f18fdc90fb259443e4001801e001c000806d085a20b4464c963119142de3f687b5215d42d627b808ca16720ac858c9670ff542be3a483d710290e561ca8397011942b6234808ca1571ec428986e1a1521fec4b3882b115e253c1d286e10ef942a636986d70efa0e944a9895f1165429e040859aa14b25dc457450b904e25e2282c505010a142a851c4db08e2125a835d06b0b8542863f8825b076d420e31987132105427e2ba8608a13b18e432d509b90be255c42450998f8e1e7284bc7ef08fe170284ac73908ee20143ba85aaa1270e441a0509188c61f82847d0711235421e0da81f1011941fe38b83c30fe922c6843882b12ce41fc458882712f2423640586d10fe9422e4bc908992d622c2843c8af12ea0e9c3bb8808a10b0c0c1d2508383be192a840c4db0c1141fe1d486d70fe941f63f883b2a0f72424485882b104e259c4bc90798fe61b4440250778dca25e44a0c96b128141d628a85aaa0e70fdc22c879f083941c64bb8974a0df17043cd83b8a0db1704835c5230a4a00ca834c63b0e8e0864341506787fa1102363c7c110351b16362808b0d8d) (ReplayFast.packedGroup 6 0x1cac31a91168c9318cc324464b8c66192a8f1c05723c5477e02891dea2cf18f48b351cd8fda47326a6c7ed1a99456e028915a9a2b18ec68a513d8e4a44f28e3c71d238d460e12b918290331fb440c514b8fda452a8a4c7ed2291437e02990de857308d415c51298c7244a2876c04121d919d602b8674a2231ce488850e58fde4392870c7f121c1434611990d0a15f1fb4857421b80aa086a21ec0570879110602b84408877015c21d443980ae10e221fc057087d205e3f68816902b1fb440a48138fda204a40dc7ed10351b1e3f686c683f7010c0fd45bf8fde16fa2dec7ef0b790eee3f883ba8b871fbc2e145bb8fde16ea2e0c7ef0b81074e31f81d2880718f420140d780a2035a341c63b0d050506029814081ab014406a40d180a20342069c05101a5032601f80c882670104099465d8c721972330c6390cc11a0631d86808cff18ec33f467d8c7619f233dc63b0cf507e602181f88403010c10041fd808607f20ffc04303fd106e022841a8833011420c441f808a107a20ec045083910860228420876b1fc41da43b78fe20eda1dcc7f10771197e31c865e8cc718e433151e580a24792520c04314811b8638d86e0a36f1c7c8db515f8fde457a893c055224d41ce0229072a3ef09ec13b8e7c903b207400a51f5888e466a056c0d1015602b438151f380da04b4428882ea3e310f431e83ff0f3947be37d826704ca1e7428fc51f0a4200ca8f6cf6b203a181c80f51eb8df61be40599112a3d306940cf80a30191479e399866ea3cb03d48ef51e387fa10ea8f0c7830f161f828efc0ad01a5470631d8219238147763cf86b70fc10ec61d88702a3971c4c0ef8280a123015c2b447eb88e2136c268465b8f3e424432d47e98fd21dfc3f551b5999218c28b3c45d08c6100a664c595199139360af815d0fc90e2e3dd86c307161f8a520c075004607f21d9c05300aa0daa037c2c90086010403783b3148246d48eb4a418082010c8da8a4100de24cc34280450dc2273c38b8633133a077c7264a4180de46dc4c743b384c20f3c18883b280df010402191b5059201bc02286e123ae472c8e69167142629045178a4f0e1e475612891daa2cf0b248e591cd00de475c02286e122ce1c5c8ea8a2314aa2b6412591db8792476a8eac2c900de475c8e59167132a0b248e691d523c226928eac04303be3e928b3c03f008647548ef4969a2ce25a28ead1cd00de47548ee91e1879227aa8e5c06f23ae472a8efd1bb13e1477601f8043237627da8ebc03f008646ec5038a2f078627da8e5c3c700de475c38b91cb142628bc12583d5149e476e39d8974a3b3053c87551cb8712472a8ebc03f0086475c8dd89f2a3af0f1c8eac06f007e010c8dd80450dc227c44fb8a05210a1c3c45751cf8f0a15443f2406f80de01f400d807f003a473a858c70f2161474e38787f4a3a318ec8e051cf8f760e2418883cd1b760d94893821b0d621cfc3f4867b0ab210e28e6c7b51a9922464a68890a397010402191c99f463c041928ff4a38f00fc02284fb0975471623b9074a387219c0ba508584a242128e0c6b10f6e34528dfc1df1f4546f635890ef8e7e1da24bac7f521de25d2471c94d11c542ce2ef8804915f42cc45751bb85ee0a628dcc041008646d28dbc03f00860b9c12b8292a36b0e4419e51b38dee1db28d8c21f1bb946b68d6806c9b9b01b48d680bc9b770e241e683629a9b1d0440a4d158e7e19f2484c90912ee246c30449338e860bbc3b448e187121eec3f146e18c721b823c8c93312be2382370c79f0d6e196a1cbd12113f90b26164803f00861e441cb87ed0dfe1b843b282931a9a34545084d4d8e1e1fbc68a89fd2242280268ac03f00863452495c94d125534566f98dcd04f23492370c2c9007e01143c886b10d0a0e5c37e86f30eda12d417b82ef0082010c3f787ed0f2a1fc43c08d1514ee29c452889fb14ce285c3d783c10a2a0f24370830314620e241a14d158e1e010401f8043008a18cc3ca8781081a191c68a8d4d1b7624a44af896d0ff609f4193834513e521160248963108a033a8d4c7330cd920c64ab883100d921e647681ab117e21e28cdc4f3231b46340364e4d8c922ece3fa883b9252257c4b645f382ba0232164c791059220ec379876d17661fbc3f687890f020bf48c283950fca164c2cb85f2856b0ad410d4e3391fe216e4b1885a9993165c0464a4582ce291241dc05100ae33243ef883b1c6639324a8c96b12a21df2719ce411c66130469e4e4d8f26014c02b87890ada29ec72685411c6520ee0298d7885931e445d9883b059132ae1df83c113e90b263c4878119561f943b282c9072943060d58a1fa336217a164ce4d1be61e4c3c486ff0de6014c028805500ae35e469e8de1059238cc2b682a30a82287a428c96510a120ee28184ff23510b8e41d90c105c52ede1df8bb6a35f2ed41df8bbca35b302c41751ab90e606ca8d4c7ef235132ae3f78cab0a0613fc8d4c5cd1ca932ae3ef86c3195633248d24cab9956332602a80530f121e541b34cc1820a04e2655c7ef0fda02342c985f38be639743f68cc10ba332ac2e885d30baa327a655d1a91956177466451a98bbe178464b4cc18fde1fb46608cd7234f32842f18cbc99831fbc3f68c95194f33042eb8ca6992b17642ed8c94a1cf439c41d51a58b2e468e281808c92a7257c4a9877c9207)) (q (ReplayFast.packedGroup 6 0x4ca6414860aa64f08ac419532586220f341da532386220f6c1da53218e224b9298fc47309314c763d48808a63747bc83e53198f764b1298bc311245d4c5610c836aa627046c0a053118f524b7a987c311079a41f2986c46b0d9d4c2e0ef8648a6130f3497f53078a2a4a2a869c37d0612434a982c3bf21094c0e1e6930186fa0fa297fc38907d14bf63e090aea5f71eac4a952f98626086a97bc30907060cfa97ac25705294bce12b82caa5e31e8c3ce52ef84ae1c0a976c0e301794bae0e6893ca5d307ac10d52e783be0ca2956c3db06221f049564bc38e2a2f0a5f1c70f0e2e2f8a2d6c5150b594b96206864a983b07dc1a24c17982e136c60e52e3861647bc87052e188ee1cf426a52298f4648a296fc7f322062022966c58d259943fe40b86c70f1e43fa96ec72125b71e8c84e52d98dbe16aa96bc7b5102d4b560508032a5531d2495452d38e2e1fca968c7b70d054ae61e792b8a59f0b941f552cd8f724b12965c7b525894b262bb8548a58f1c5491352c58f420e443f2507ba0f64452961c1f70cb92f0e38b8bc2a5831f0c33e52bf86160ed287bc73d21ed4af613383b6a5771a1433e52b984c2438295bc0c70e4a095c1728294a56b20d44b35155a2aa06a2959c3bf166944d62899134a1271e8484952b18e020a52957c77f0f0e4ab687f8814a557020428752a987ae206a953c85110594a960fb92a38e46198a950c72108394a7e90790f121754a7623f9278a537060494a52998a2614ba94bc25b20f94a5623f85c90b814a4e185879ca52315d43fb928f92d2182a18ec8f11232254c298831d0fa54a3622a8231231a13c2945c7a924dd4a2641387f2a50f1c3c3f9528584b64382941c1eb05214a0628a926ea40711fc901527fa4e6182a93ec3fb083149ee3de8745102548be1e7922ea4f31c9406384b6a4df487483d85ab12f249ba93bc7050fe549d61c887e2918323044745273923a246c413907120f149c683885ab24df1b6c402526d881a1c44289852f11e623bc49588eb0c8e151c935c685084619ea934c5730f9d46fe1e191bea4cf07440fc5265830241ba931c8f512e149861fb8438a40f483c26d920712e10e9e3fa916d074d48d63d692350aee41d4211890d248e19ea92fc7450f7a117492ec46b0cf5496e3a287bd0d0619ec11c86cea4b31c3c89052579efa3dd42608eaea4ab25c43f952538236437a788c52d1e21494688f85aaa49f06f4317524d92ca492e3e7924991ee2562923c9190d0a1f3a922cf811eea150478c465b8d7a196a921c1bd0c6149063908417213948fe1b6833ea3cf10348f3523d8152034291dc82712b548e634487d0a46f096c1dc516fa43a45ba91ac51b0aee41d42a388fb121948ce44f882ea4630894418522f84c241f2916cf891f021f347b242e1905e227c170522b8d1245f6388917ca3cf479c85d522983ee0cfa87ac979223e42ea832d0f520c9489e87887faa44b1c5c3fd52238b9618c2910c2310446257290fc5c90961487688f882722fd486e09c885b10454866054915aa42f02a406942ed8f6a204a174c2ed05d2023290ac3d70e921b1a909c52f242323d4496520f8e2a1fca906c7bf215d442638a91092409482e07a80d4a4131604304520790521822902c51b08e616aa901c5c50b75480611690eaa3ff08ec10051fd84861b228fdc4770b5547d617a82f30119479e29791cf91e224328ddc91120e946a62c087cea34b17ac28e85baa2fb1034323517b8af21f3a8aec2430d9943ee07980d4a1ef092c37250f5a0161f3482f50d987ee10f286ac81d1045431e2bb87cea17711cc83a5095809e47d26e6c0371b9941ae3f7917aa0cf1cf487a40ad80a202b26ddc63521f5330628091a4948b0ecc8be49778fde41aa4b5c04321a9196e31c865a92cb1ecc8ae496380ae419a4afc5e12129257631a91e692af1e348e74955809633024a7c6352351253638f91ba856b015415a494b848229124a2c3111b7524f639290f692770624863492f8a9e4362493c3df2175191e3198646825b00e4096466d8c6a19b20f3c03b03cd078e01d81e283cb00ec0f241e180760782207c03d081d02ee01b80ba816f00dc05b40b9806e02e205ec037017904e602581388277012c09d4137809604da066c0490199033e02480ce841301341044207809a081a0f4c03b03d1082e026820a885f013c2174431809e10c2216c04f085910ce02784328cdf18d4337492392d6249a41ac977106923de4bb892e91d725dc47b4015928a0052445c945111522064a28880907f251441f489d928a2272425c9451095233e4a288ea919b2514467482192ae2082462c957118922264ab888890bf255c42f485392ae214a460c9571199072e46081ca9127230444948f5924623d246dc92311b51b964a686e4925325344a5491992be2572450c95f114123c64af88f0918f257c49448bf917e231a489c8bf1279241e45f890691db22fc47648d3917e234a461c919127522e648c88b8913f246444f488d92322232441c9191105207e4b2881e910b2594461486992ca21a240ec963103921ee4b18912906f258c442477d92aa1df241ac94f0ef9072e43d81ca80db20dc036482f906a01b2416c82f00d9208e416806c802b208c00a4825904a0052410c8210029207e40f8014a3f310343888499016a0a5c0ea864aa22f) (q (ReplayFast.packedGroup 6 0x3b3c1af8ecb14863b6c33cc6791d6614b419d8ea08ca3057c2ac835788ba167a02ec04d1d6e0d3c75f8059009e3b3ca2a8ea106ae3b4c0af855908ba167c839879f0fb63b2c1a3805d1db50d5ea2a8ea1009e3b3c2968ecb08b251547508059009e3b3c83983f706be19441ab8eda95ab14b47694a4d81fe141a521c239229d19e63e6864515a90d7e1fb841c86af01640268eb7069e3afc3e68a4d0a5a0c947658eb30363196420e405d9d660c943228a4280b3013475b804f1d9e34f402c815f0ab211742cf805306be0d5c1a787e30cee47c202cc04d1d6e0d6402c834f1d7d01661b680591d5e056c0268eb7009e3b3c69e8d3b06be0d5c87481410abe15943ce4059809a3adc0278ecf1a7a34ec02c855f0aca4df202dc1b110e2214409640599da619e40268eb7009e3b3c02c805b00ba516433b8edb069e3afc3e68379114e46aaa2cc04d1d6e013c7678d3d1a760d7c1ab879d26f70ffc2204679809a3adc0278ecf1a7a34ec30386031da23b6422d937b0ac210fc1ff867926f9515e86f937ca8ab05648765453839a07e2a28c23504861a02a27c3110f8a0d9218bc31704ca41f2a26c663047e4272a25c721082a198aa24c725052d060e0c192bca83b1ed4a0e544781fe04041f554459d163e8413c8fd8a88703e408084b4a0df06042e4906ea11f16043d4908f0c155106078923ca87f1d8c3af8702a87b2c4c2ed8b18a2371e6c88d543b8e020994133897690330f4440c54398c5e06fc0e094350d8250de3b783e30fd150d61ca808d0d861fa2a19c40d27ed49be28a85e124dd50c617b8768a7a74f4c4ac542f88fe16eaa16c23d040150ae3878689247d45be2c0916ea85325643e954278f760d92963c7b10a3649ba902d2c724095096a1287e90b2a165c3b8d1850edf1dc4373876ea84b140c30c8501072a1fa2a11c71d09f61d9a4b2c63512c941b60ad81408b671e6c2d985b720da0eeaa10d0f10b61507e3f990f123f550761e88814921324248fd541b8fe6506691d87cea82f24443849254a82b17c440d524d8e5e18d4345924c91ef23dc4b3541392de24a43a9511b8b86121488d54118a3a159a859c7b12165503e41891aaa81b1a543e7503f86421922788d03f1e22417aa05c97b12321f3aa04c5eb21c94f7e9ef8648a80f17ac901540586121f1c1b2489b81ca0b6c05b8c0b1135500e9ef87cea4931f3c924866c8a57201c36e83a48657228448c8953065614ac3e95401862241f29ffc6ab0e7e1d9a9fec74122911df6372877ca7f716343f2527da4fa10641fb8566a7f324ac48753f78c8e124c9fac8db12594fce2f68812a7e308fc10053ef88ca10829f6c97d11c613329f5d22723f536ee2158dbaa7d30c243ce53e7849a0e929f2c68505a21d529f1c7c50f3948fe4be897b1256246432487d103aa48fa9ecd3d912f925262f585669247248c4a45353a6a625ea9f0c6950c8d4f7e491895aa7bb41c440353db861e04bc1a053d992521d529ebc13521b94f563dd838321b94f4e8388804a7a30efc3fa508fa11e20129e7c94710094f363349062a797147494a52c38e464b0a971c7f125c54f26361806f01191f5e3ed87d70f394f1e1558206a78b0c940f053c3823e04743ce484d91a621329c0c747058d4b460af93808d9f1b9c37a84b489771b2496886ce896712ec37684b290f303ac43c84eea7830c5c13283b8a77f04b41b988ab10ad4ef642d8136a77700dc0738822a773059c078911ca76f0cd4099539d8fbe4e749dac71b0d954ece30f876ca763234c432489f8e8a206a16fc82f113e0b7a9d7c60720bd4eb645f8842a757040428753a98952143a9d3c1370022081a94ec5c925394e9637386f5096d2f462c0857517a14bbe39292eea74705a42d053a18116020c286539f8c0640129cec7df0d99211604c8844a21b1c24886539b9fd618147f25399889620c29cbc30926bd4e563e28747043219f2255c6ed0e020a421b4c49d09561c0a1b0c3690f1e0d829c9c151020a4e462a08138a71f128c283538d884210642cd859f004a1afc664535981de4d629c5c65508394e26090879c83a307440fe53878c3e166a9c2c23f005a045c19d88418ca607f2034c06900ca01ac0f0888310ae21049c1c12d001602da9c0c55902814dfe1a883490f394df61ab879ca6f7158421c5379801602e29bbc88310ad4dd60e28208a6e70fdc86c86ad08394dae048936aa6e3302c423532d825a4cb409c536f8f7e20529b5c0cf26d6211a9b6cb191626176c591486b821a05dc09c885f10d54dae60580b8a6d3219c41c5367814203bc0695173a0e242948b953658f321e2c1b3508b900e422c1d25363847607f2886d10d0fe54d861a08345047a07ea9afc7bb06c54d760a3934b021a212442f8138a23b011488e519b88a6181c075919aa6b719542105359814203229abc5cb24f14d5628e856aa6a724643e853518bbe4a2a9a7c6d1100d4d3608681369ebf037c06e8f5ea69702640674ea981d603847544eef807200f401d8eeea6930884105534788a638ea9a2c82f11861aa29a1c51f0ad54d063d7912d2202253a99fc5cb0961436622c90d8a67b24644bd533b838a078299cc28b03f54cde20e84b0979f1c3c38b8bcea1331fc41889098a66b108c26953338a2614c2998c0f101a94cbe096932d90a22172995c8a10655) (ReplayFast.packedGroup 6 0x1bdc148489d913a21d2aacc7b90ae142b607d95588163090c85640af816202bc38155a18202090c3b282feab3f0c34019559d82020bfaacdc5530be9566601881faab2f1c7438155958e2a11cc249519182b64642ac9c7bf1a994a4e3f89292a19748dc865959182fa05e4889558f856602b607980acab1b11c4249558b8b021f4c3ba852eab13442c3ab558786120cfa4abc5690f72255c2b355858c7a18ec3cb878b0ace560e22d843aab032df45b785dd171154ce9a5810d2a650b368cf885b019e002c09b42c5859a1bdc162557f8c6a1cac49f557d8d5a4e52abdcb650bde2d8233cc25705ca19e414a49819302202aabcc5bf0b8214742fd557786220f3494b557583da074aab9d2a1096d559e18883cd2acd55c60789216aadf14742f885baaadb0bbc8c0556b86fa4372ab4c78706c949363d985772499559e1c48364aacb1c249e8556384ba02caab0d0df29a21e72aafc5610281557641989050b11556e605951caab31294064538982464e22aabc0912aad3a0606d8e80aaaf036c05c555587e6546aaa9c1c5040d554601e844d10654d7604c80dd028e4d7443585d32a314ef69de80b8aa9f117404654eb813253aaa7dc03701d6051ca7d554d8fb21f7408b554b809e503aaa4c8d300d9551e24480b8aa8b1d3428255438126547aaa0c45d02d2154c30d859aaa7f20f405c8489083154f6310953b82d2168a14cc46b2a610a3e14786ef053154e609c9537a76210c2a9ac7c50d9554ce84d8136aa6305a407b53e3805a086c18a93e2aa5f119420e552d82d61f7ca95c46b0b3d54a622f843899df33bc0d4550daa1a04b2a93c0f101a54bc618492f0aa4b0fdc22c8418aa471294283552188c6166aa8fc0e7091e02e2a8ec0930171546e223842caa33051c8608138aa2f09140465515826e0de44558862aa27024406d80ceaa231adc38d8768a7874f0c0a0550f8352454c1bc550d90a221c40d4550b86aa0d743ce550988ba10e2a83c871036554160898140aa0708fc85e5501a1364d2aa7fc7c1102d53f64f789eb01194e66027939880330064010808c866f005c00f808c865f0cdc197879ca707302c9c154fb80964552a7cd3c329c129362338a4ca9ef0fe420d509592a224c43384339895e1062198c13306620ce43ce40a7845200ec0a980eb2129029605280a70e0553d62ab94e6a9e7119c0af85570b3553c632a841aa71711949c554ef85560332a29c23328a553b643981a8a9d7130406754e98106022c064802b083102ee048848f0175539e0af931281ef00fc07b808c910b221446542b385660af4381449d81f6127405380c8a9cb041c192812ca9c7194c1a354e182be155c0a054df809a537641794db91560dcaa6cc88d0411535e043808b083a00bc09954d5806207f2a69c147021a430409b54d18aba047c0a050a7810a429aa67c21f038a0792a66c245047a1972002c8cd1066001421654cb81d2503aa64c50d0a0e531e38e84b8a4c3116493050ad820242b2a62c02901a1530e01e844f1065530623084a3083152fe04c80cca97b15046b954bb9ef60ad41b254b99a32181c68d437582a60dd2a5bce470c06395aa5ac0a9222552ce06e935ca963361c3038d84a9531beca5454af870633b2a56c05300aa4d92484c515121152ae3038dfea91f523c6da8df5064e3522a54c29726c60a52a53c7511b4152966a081511b45528e24780e701795286191814f025946c60a28105026d322e31d8c8b081a3244646c6871919322e34a8689081a322a711c6390c7630a66148c2d0d1630aa710ce211c46113471d4db19b6246c46e4549f864e4ceaa4ec155029a3552a4dc6fb29321e5c3cc86390f0601541a3911306820d3c092548381de520aa4cc043007e0a5aa4bc8330f9a22a41bd549581c6524e04980b6a6c718e431f9362a92305942d14c33986630c2a47d48f1a960c846a1548f86460c946db4db1845608946d84e2188aa1144710548d82a246b2a45c0e301d63462a44c831105a20f49c1c85127053566257841e996732cc6ac5487866a33b2a42ce3b0c0e391a696c04d009234b2a41c0a101a151a6a348ded04423772a34c22f044a373a722c45d28d136a67228da31b5218046d04e459c8a38d43018e389c8b181c3028e44a90335543038d52a8ff05ac22e85a2996718ec6ae8d531a8e35143a88d4f097e19a46595467a8ce21c2619c687186551f60718093016e4ef687381aa99df4ef44374ced8c7218fc8d34ceb99da33ac34a8cee99db1a243458cec9bef37f46fb848f1a1d36763228d9ca8f7051c09c5479809e012c6b454778f161e5c31d863d087615b2a3ace5f1c961f3470254739c6e181c72154718dc616c2a37ce250a5a392aa36c6390c7a1072a35c8c3105d51a631d863d0aa610f2a33cc0b016d51967258e3f0c0e36b2a31c4a308c2106aa30c46108394ea607d93a8a8bf0554919d23305b551761a382c6a8b703ec2834a578f161e0c2348a56a8b320dc411537d8bc62d928d3c23d03f938b63ff85d1234d35c67168e450a8235c2961c4690eca47c6080850ca35705fc0bd8032a29f1cb43d4880694871e8c96140598096016475246798dce1bbc165405d868e514c391909c80b3013475b804f1d9e01641a78ebf00ba1e843d186511da6290c22f84591db619e47654a438f461e840268eb7009e)))) (q (q (ReplayFast.packedGroup 6 0x1b92b4fc73d0dc955fe89c87092c8611dc1d1957ead3b12fc33653e18f9e14a49f0569b8d0a4e52b4cc05500ae1a0a445c20711162182b14c72b2c51590e28a9642ad2f11cc24b569591ce13bab49c1cd06cd5a460e6821aad1f1cac34587ab0cdd5a3610b95f2ad171c8c32f568986220f6c94b56878b8e0604a045685819e5a0e8d081aaa77b024c07193bca65f4cbc09b5681820e04b202dc107029a016ab3fc039007a14d2462c8e9118a103ab3ec68b0f561f42b3dc7210cbd59e62f4887b11c94aee31a92baacef0c4c0e9567589ba5632908d2110c9559ce29a931f024e59c605a819aacdf103431984730e1624ac46c86e522fa1d3c249566d890a120c187803303d60cfa97bc7a125ed59ae0938530acd31c4c32353f5a7ea4c7a0b6c381026204f40b656678bd657c2b32c6350e6a1b924b5c96b0679598e28e879ca99b1cd449f4c1d8f464a9452181f7183a48a4a668465051e030c86b5661862a00cab2fc7c50d0159463979650acbb10349f0565b883a12cab2cc21906c53c2e2478f0aa18f1eb4863565781d65462b2ac8910505594e38386950ea5594626e87529247248c3a9564f8846133a95dc7b312a5457644b8929055a1d5410192ba87f34a94521915d07f15936101836d06c558ee2e580c72c8a58eab02c6350f565812b25c5770a61592608a8132ac8f118c20c5645836e04c4b15564388ee16c2b1dc7250dee4e94a24949903e242d2250c6ed0e020a5a1fcc25707f21c9412b8639254a07dc25043f98c721c8c95283f92c75581eb038184ac83010c01f828eac7f061408a81a4a5931eb4964563d89ee1072b1dd2a5148658e62328418ac6f00bc0c25635a712061260ec7a31839430e38e90c2ac671f0c68a563188e21262b17c0f901911c6638c86e4ac5b07ac14b562b8b96031c0d251458e5e4512b14c68b0ea9446ea1d911b0771589620696252c4f145423985b0ac4b4fe432543f987f21c0ab11c6e72c431bd4258561f88c61072b0ec7310ea947a60d280f923d1586e1fc8418ac33171ca0456178cba198422c83f70e421062b0ac7ad0aee1f4ab09c1650265584602b843700654e0611b821aa4bb167c1ab925ca62b057c0a0500384324e027fdc7c526293c968018f250a8a3feab07c5150b6110062008526ac1b0b1c8ad82cea25344a410d560b8e1a0a0ab04c4b3096e011488c56078056149ab02c51512a14576232915c877750ec88d83baa89b198ca2681f8ac0724d43385251a166146c2ef925112f1580617b95ff8e3e1db2941c259250557f610c95e106d60d8c017815d028157ee10c87c5272a0d8c342836d0fa14f963a382c727ca19f2afcc6850ea957de3a182e70e3e1da4148868503aa57d20e9c25f0426074aafac70f0c9157ce2e395f1abd646ac2de85bf0a4a57be2428032abdb085c0e955eb8a46120c2dd54c388fe031c39284b8a1930c2c91b50b589fa42d2255d4c30f3616ea16ac33d09560a3c0c685c085634f648a782d505ae25f48648897009a012415854c38b7e16ec3c28523067e07ac8d550c9a29e25f449593e112f624649ec86950f5257ac3e78157298622a486455eb8d2a57a69a9914ea7b31cb4383914f0d2a4f62af3c24b239557963da8814a2d71d1c9ca82190d0a45aaa00c25b2801578e12b871f0e05578683495292729577e2e39264a80f1474a0355dd8dce1dfc40a55db8786092c169907f2396224e4498972abb31fe440351a38a02468aaebd3d122da4c129f3c303077a4f9a84ac63521294f2636093c8a71b118c9c6531b8fe24c6a198c163066100160278004a9371ba4a4d53eb8ba64faa9dfc14f277d466e0aa919aa3df1fc48f755b982ae56e29aec10d26b954660869518a7c7449c9f155d58f521672ac3c147035525ae119896a8ec3090c3b0519180a64642a75c37d2b0d53960a794e4a93f0384a7552f18c724bc29c8c14b272102ee07080baa78b087ca4f536b81b64daa9dcc24527714e7611493c4a6e711ac9ce523988ca4dca31bc7ab2471072e31b81caaba7118c2cf55ad847e56b2420c23f1081567e0ac9504a9e71864a7954f188ca53c219cc463067129363128a4ca677087c99d53e18e0e4f82a54c6e929514ede0b193b6a72f0e0c9cb49658e6a25929ffc71b27fd4ce611d93389ebf03847af4ea981da3aa2910c7af24412f0e3848bc297c71c245f1495d8f5e25724aac14512a9253e3d7894e856b08d415a49458f762512497c3fb125d0166024805886bf11641af52ef88c651b244fc7bd113d4a963d192a4a2f3116c8f142c98dd60b2233ac4590ce9434602190d0861f0c3cacf4319a2320c640bc83b889434bbc2508292a0d7031c31c847f20d612e4381817b02fe10548bc55d185ce4bd2ae7c8b712e61fdaa25c7a303ee24f4a25825d04b200cc187812f06895736a92867aab971b4436b908aab930c241be9228ab8f1adc3cf88e0ab8b1f1434155c388d6168a8c4c2412311570611d81f8ab7f114c0768822ab7b119c2cf55bb88b610faadcc7cd06f156de3e18680ab6b012c0a58830a5b707e496d81fa83c707140f153ad8f3e19723b0c761051a0bfa035c06b00c602f49d6840eab67015410b8032ab6303d490b55af8b1a15a29adc46526b556b632a81fcab57055c41855a98e3e1daaad3c0f32479439e87390e2ab4b009420e55a38dce) (ReplayFast.packedGroup 6 0x57ec1b18b8d04065a3c6508e0f171e09241268b8b0e862c043918cbca10b147487285bb2be205fc0e94f7b8426583261fc7a906120df497883631716080c943896f12da259c49a891920e2383c5c695fb187d383e344895c998f1c7c14a4cbd85ca0a549b392f2994318d4a664c7b8dee44ea628c7330ce131261e0824d0e2e476a622c1eb172523ae0f596f711d530fe58c8bdd87925c12475d30703d707ac52288ea97ab4c5c18b821a948b060499248eb83d60f6c3e08d4d11d60c4498b9323062e43fc87c816f02f229142e78bd504362f7438487f312da259c39491390b5a32f25eeccd3198e16b4394890c97ab021c1c296b291d707ac1ed831107321f043e492972e2243e49879325245e0c5c87f86ef0df6099c0b781790b9e23ac5c787090fe625bc4b38929227216b458c8bd515523284624873d05a65844afc867a97ab5c941b6836304062f52475c7c106fa55ac1b1813d0ac225acb8d818707ca08d410d82ff010a496a2a4c56b28fe15c21fcc30304a20eaa0f5c3d517ba07ac1fc87c11a9a15243a2889f0b9e23ac6288c450e1230963948c1b92da1fca475cb8f0e122dcc394896d27a22cba394c7ad0aee144c47d89190a8e49ac86345498f82353461f87c11a9a2e3c3848b730a9225b49e88c25183515263e48599165e0efc1818548841b095c3a482e505960b1c9b3820d04260a54147872303f9152628985770f5a383c4a943f98f8217c4a0a889f1a9a1bd4394956f2e32062c5c787090fe62e3c384896f12da24a448c8b8d0d1659f4899875483d72f743e083091ef60df4ab58d4d06c604d4a8290d312d60cf40f881eb07f2227c2e787c116e6144c3d692c90a9223ac4b68959241e431c34296e124c231ec63fc5c9298531ee63d869518fd0fe67bd83f90435400e1e092249ef70c243e085f12df6505444f837d0dce1bdc37a83632ade5c640c7896b067a3dec9744bdd87aa2f7263ec3bf21092f7663e8bdd0bea227a64bc303256a4f4263ed71117ba31f444f4c6384ae0b948014bddae222f745bf8c63171e1c243f9896716322d0c1288b652de22e3263ec5cf0a722dfc5c787090fe6259c89c93d698c7095c3a482e518fa4bcc488936712e249dc14a43f986121f043f687c90e9248541fc85cf192e4adc6314cd1820e4efa5eec3d517b9313e23b9234984f4bec4b64bdda5fa3344b8887c1184e2e3c3848b7f0a2a1fccb92896d12ce0db41b18b1906024bec5ee8c4f078255fab92c7090fe625b448c967d17195c760cf81a501460612abfd0a504a20e945bf8b652afe2e32668c2032e223344613c89f171e1c243f989672272309a668cb8f0e121fcc4b789352e3930869b3819a97ab2f546688c2111ee41fab91c0fd046a0bfab90cbe30fe55c7e3c1863921a20cfab8ecb8f2d1e2e32613c5cf184e2dfab8dc7ed0f460cfcab081ef113e44a2668ccd32d1e3342b88c7c12e1f0f546a64c7da42a173c613d1c516c9304e6138c1298df060491b4c6398de31fc631924d18f95bee2f89214acc30c4cb3055f784ae57da8a4d56f0dea4522a4cd01f20521f347fa4cc58e225c42661c70109061214a4c8032984f309c26e8c1a875345b41d44c3f987e314264bd20f12de25b449a88fb1232325c1b696152e1e331264bc36506c604d410196d9192e3314b7d8cc2ae3314742f885c2ae2f1c042e05715808601041a257138e9250563df9414ae230db420688c711e24b948be81d50f9a0cf40938536ae1f18dc661570da1ea2022ae6c73f2b995c2e0b79626ab9b1aacae6909cae1317848e252d992a6447c96c57078bbe4a02b82c73b100d5c0e3e28d14ae0308cc10d537da6fa2dcaaecc72d0e1257629eed3dd12cd5bee3d587352df55bfe2318566adfb142c8fd5605a25a58144bc56fb8d1219bab7cd5fb17194216ae79084a60f2e4c9838b7eadef2e4c5bf85e116c945063a19140adeb407c809852d1e01578e3a195e2ade7118c2d156f18c6a11dca6656ef8f5249bab76c0af03094afe0c092be987f311461f924d189d5bae3df85f1102d43163f6874921895ba62e7927aa29317c48a456898f822052abdc6ab0ed531265ea968918914f5e8e2957a8a93246447d85772c2a0db49eb8548adcf05bc2d650cb85ce095c89d43198616096c865893d03d60c62b72c46108415b8e38a8c7aa26f145488f8827226e16c2612d24d18494cbe0828145265d0e06184813107020d02b70c7450cf55b7e2e991c4a32b23c448c87d50fa61a143ba919521395b7614781990679479e28a91e6adb713ec9ab564b8a26592ab6cc51325915b5e12b92f32c1a4d9c0e68292adab1714b69c47f096d5b460b18132acab59544b756cf830206829abc47f26ad5b3631a873508ee1b92290c13f0a420492b65c6ab27294bee31a92faad9315dc86396c7ad5614bab62c8f10c6645f420689530f9614bab61c28b067947be3e391eead8315cc297563d896e58f425c56bf8df21e72a82c1312a094aee28992baad7b1a14b5d41d38626074c10981cf0dea58329f2c5dd2389085610a93e4ad771eec3d083830fcd5ae639084b4ad6f1914207419d807e01040ce56b588aa503ab59c14106c95ac63cf944cad5f115441856ad881a5632b55c685080a4272b54c16f2c855a9e3db867aad4b053c2985673881a59cab51c629033e15ccb3556a188e2)) (q (ReplayFast.packedGroup 6 0x14b47ef577fa2fa10349fa4bd397a6501c5ed486d8ae614b4bbf4015802a21b40ba4329a0fe0f0c0ef832912d95ea6afa883b250d5e6e38e979aaf4f11cc37254cd8c725332b8fc7992e3d45063f89140ad6f1144b5b50c38fde430aadcc2312b714b1e2ea92c6aaf71c6cabd57538f625d4a631c3d318c531463d78c50abdb0c4caf6530b8e264c2a9dcc0512771537e01d94deaf4b4fcc3c685baaf47171cbd0c6f50b755e7e2338506addb06f42e580c70e4a58ac0d081152dd95b863de96e0af3b13ec25b84b3274a11f4a979422af3713ec3b657998bda131abcbc23b07dd30ae345868918555e562b9858103d6490e27d85cb2485152e027804b0a955e06bc09286af271a54bc35791881a5e2a63dd6410fde172463d578f8d56197abc6c0810a0d5e063449780af17136cac6578992525e1e39784e30ea55e163958752af0702644355781a47646a2601cc8917ca4adc601577f89265df626b862e90b322fc42c812caef742941d556c7ad8e46a2bbcc5ef27f94cb6082932caeef09441d251458e164512b29c72f09c6594abbac3f7083544162719104aee7138c3ab57718e5a1d4abb7c0e322a95db639c8718aaf71cfcabd4ca1a4e618224acc95b12b2209c8388ca0aed70efc593576989ae182244ec89d03515d9e38792deaecb176c5b356a18e2a5a82bb1c73b04a21b92459c32911655d86126870d0dc95d7e2ed86089823139c608575d8bb6242abadc0e922a9423e39c85db211d588638e84fb08d6118cb109422a1eb43d440656fdaeaa1784b7e5373848a4dcabacc2570e860b9c163574d89f65d32840c5db21015d5e2ed84e30c115d5639c85e110195d4e39c85e310195d26ba5816b0c555d1e2f585c72e925d1aba8c6ed0dea1da2ba7c1bd07d15d3638e8942ae9718acade862c850f0a1c1468702ae9304043165747a80e17ac2e381bd0c5618b42c58508ab7f1d543a995bf0f9d5d160de83eeae8713ec3b7467f8e7e19faba0c6b30f861cfcb9fc4350cf55cf62e5973b89f618b2b9cc72d0e722daab9bc42309995cd65a0926f1679209628f9119104a00cab99c0c1090212dab98c721223200cc20a84b0ae5f209c89b839f0fed4f8648c863327c11b4e28a86d2ae4f049c19e53e1a7c2254ab7cc73f0f861aac33d56dda2064a1aae5c47f0b9255e29eec0212e4d421e17b913b0dee421a8edc73f23b5421e38f82f70ed2580423480c709fe5be44a6908707dd1b4eae586d30db24f743f942d5adba0b52b2ed20f1076597263dcc7b20d55cb612c95ac86532284194572bac221a0ab94c6e7274a12e4230850cae4f01cc0995725830217d2b8dc24121ad5c5e17b913cadf30e3c1c69185011a13fc3b652b58c664ad494356f1a41e43c4b1356c984f23a6a995d32b12d90ede0c09717076d4bce23792f2a5930bdc96441af9192546a0d6c1ad00c206bab01c7090fe523f6b0188fc84bf483c8819110842b097c10a56b38be2227ab55d28912b55a7e9b395b1096d476e38d91daacfb1c24897547184a244ca1d6d47107594f8634a93e0abdf093438cc4710e31572e4a8895312f225b4650557f8d1619b2ab7c739100954163d4914ca1671cb485952d9900a25ec96c8978a99b18ec3628e5ea98743441b3547f8a265b229ebc30306594d3e48c88f10a6e5aac3e752f382de170a4a1c2ef128514ce2bb851311e224649798532a60f0c0c3d4908b87921cec128908aa5e75aac86352f192a624342d551cf8a62473c2d552e98d2a18cc3d4897d12f624ac48c93e112a54b2638892e522fa075434295a30ed14a5e8688360a4ef0c241be8362a4d7505437a956ea4b75934b3e51db8d561da2899c73d08e224fa1d4c3c10752489287fc387036a0fb2842c4772d3d32f63e08c458bea205a61fc2f707d5271617782c485bb287c09d42b1846245520f5c2dd079a0b740f582b1078e2e4c3d483d3138923ae37b829485630c6c16e83c711d607ac5c987a907a62c645a1873b04a2201c4be89791256209c907900316aa2c042e495c9018e530c5c584050e1e0ac43258b8f03aa2532263c5c9285d0b764758a4505b911d639d95d487431c6c84e43078e3e0a4a182c7330c6a0f2449a83a1060e0c14372847908ea131c40f8c51129e221c11282069133084c1b142dd988a1ea43e482dd0b32226465e8b730a2615dc84284891c9230fa869c79b2cc2120c2e150858a262d0c5978b5507920c0c58c92b71602400c4b6891925f6431cb4d8b8ca05f1c5caea4f4392da23c42984cbd91d61f2416e859916e6144c2bb905d0b922d54907896d11e24a64298840d024e434c5c54ca1a69e1fca61fcb55165e483c18e896c938b2d0c58c8b2f2bae0efc18195ca91330b743e4859916e615dc8174825ac221054201452b8b0a0dc43e9432babd657bc2dd42dd91d6291447587c70a3a31143f78b43187e2cbc1df87f712de25b44b389350f921ea41df830320e2429429583c9163224644e589c70f8e14745b28739100a173c84285c916aa1c5423883a305ba0db42a4832b069218d4b7c42dd96ca1ea41819071214a14ac1e48b191232271c3e38cbd05ba0c4c18a8b8d2c2241a21d1c17f090a170a16ecb19060627244e2863525f6328419585170a32094c12a824d07460dbc40e88251602226444682e5040e0f94b47818b05ba3d0a65ecb650f52) (q (ReplayFast.packedGroup 6 0x1dfc23d8b67189e2dd223dc3990f061e043bf8cbf0e5225b490792d318ea5bb45eb433b88f60cec04f8be30f462e042e785810e8a1dfc2f88b7516ce1ca4903891f12da2d5c30492d309ae4a74581447b97c649ec04f433b97c6027c93d85810636173c8b7847b12ce44e419d447b8f462f8c3f987092e222e5a19dc515243a45fc2d690bb0b5624744b6847b0c1223c42978531089a041c0a68859081d0b560de87850f061e04b1d96452c565bb419d935705aa0bcc85a4bc18f0e1dfcb2c4acba4de2d9a43fd63b063119c63c387850ce121de2e784c6835f1cdc3d586350a2a1c2434588f719b61fcc88696ab009a08142c2896f12da0a7449a8929210a1b9447889190cda1d4c23d967f035e56fa369c7870efe0df41e6932524ee2f54bf28235030e0f920f2c039007a14da04fc1e5079a027a338cc6f25362f020f2c09f0efe49dc1be8bd5046a0f9a04fc09f17fe1e8c3bf86d303ca33e462b87a90e760f24128880712fa49dc1be889704060ab416883e683cb07943d18b4483cb1e8c43b809f0da60c6c5ff877f24ee0df4601820304a21cdc3d586350536160447b8cfb07ce0b4411a82f704362f940e1871725a60f044b7896d1122225c49a86e512320a0c14082af0ce21f4c048822903ca132406d887f019d21de5ff87ab0da61e8c18d83c9225a25ec4bc8919104e483c80197e103d616048d48cdb0fa608c41b6887707ce2b2c64282f71781316e3d497b48da7027c3698be38f462e6a369c6d303d616041e38bff0f460c6c3d4873b100e25644bc91a90fa6209c118920f0fe64b4c384887718ca2b2e5e48a85150e421c65748778e761ea4403897f105216042ed908f0c12054c075881986e6229ca7646d3878e027c3d187850da6206462d8b470f5244b44bd897911f6209c90797f11871206636983c7013e2ffc3d1825110ee33e43d4873b1032201a43bc09f0f462e6c5ff873704a21b4c1e3912d103325f44bc8897104e400c1e387a316060df43c3877f037a171c1f782d105ee5d1c156820306ce567cb6181a48da70f1c04f87a30f061e0440c86d319be3364557912d12f2209c907900318ea2f5c40dd63b2dd91b4e1e38b9517361eac369912d2e5e25e240ccc5b18961ea4bf7409f8efe027c349c3d51029027e3498811013e300a349c77f07aa205a308c60b0c12054c07594dc813f20642c08bff05361e8c3bf881b0f561cdc04f83d524ee5c44101869312de25c449a88290ce2184430584bf195d1a4e90787f32e42321438280c710ee4a0c14781f10435027e0d38bff0f46027c40c881b0e6e1eac128858105360c6c3bf83d524ee0df4b888203159e2b2c5f187f312de25b444b8935123219c433787d308961a4c0a98373115220cc06e80e9055d2f8e38a8be3190a0f9443bc2f304364334975481bae2233da40ccbff0b021e8c384873119b61fcc4b7897107aa0df449488291032069c89897e90ead2066bf48610813f027c2c087a3168a1e8c3bf83d121c2353494286f72e42206c4b885cf2651027e2c085ff0f461e843c2809f1032173c9578c4b0be231042cc905d240e16d494a8c3890331dfc40c8cdb10ee2d1a40cc7a30efe206443bc3d121c21bdc40d4819a296316204fc5810f46027c2e785d3195a336c5a28819172d027e2c0831b243a247490480eb0a2a21dc4b688f10a62053404f48778a2a1fdc969917f121a23c4298814d03520f1445c8876a3871e1c3c2818107721c042e1409f8a2a25b44b388f1227214c42d69075020e04b404f91c3109d5fce3a093f2af471e143bf85ed2f464fca5ffcc0107a62ffabf8d4072406311c2e785130aee151c2158c40afdf4a042f08c40afdb171484b4cb18e2e2c0a5ffcbff18075f840f54bff97fe30063d18b1a97ff2ffc2c087a318021eac66d97ed19f60f4c1be82ef180625b44b88919105246a434297e31961300e90792d3180532c63a1861109ae1dac38e8c8909b632c2bf6c58119b61e8c5cb83d306fa1e8cbf6908f16cd5fb617797e2a4971eac925895cafd71d0c177876a98031e8c5ca4bff8b021e8c6008bff242a173cb888cf70e121fcc4b888290c125fa62718cacafcf155c2cc4cdb8f561c24345941a98031e8c3c3877f06fa0f54b888363040623dc60087a32e221e1c1ea877f06fa0d8c10188f715962b3c3d5858106364aa42e78cdb123a256c305860923521f4c0a980eb0d221a4ca6e4cdb8f06209c90e920f2e42336c8628c8491ef1c24b4788f70fe55f96abb896aafc7069c1f252af87a24ababf0c1bd26015f7e0de87870efe49dc1be956b2fb6567c0d2833d051625aabeed20316b14d4e3d493532a092fde397873117ed595680183c12ca95f6e0de83e4afb341c4ba957d785ee1adc3b7546b84e61262353d46b0d4d5f5685d93f9264149fe2c087a924fd5f4e22e843cac6b1ee43f3525585ee331a057c0af2c6920ae4159115101624443689254afa3009c0a057cf82365f360548184af97130479957c98b4a14e42fe57c7a6ce3b1abe2c3d529fd545e2349516af87429cbcf57c18bb25efe3d8914caf7b138c384860912d21fcabddc3890f761f92bdcc7a910095ede342930aaf6b175494057b38baa202c90e8978ad571c24b5590c6a74f217c44493a6af63024406657af8356561e50f91b0a3430374ac391a1297d5eb67f397ab9dee) (ReplayFast.packedGroup 6 0xf1c1e4839b0426247c16a8c4f17090b560de832f06fa171c04f82d52fb60b9458f8b1111ba2c4a109c77f1322263c57f8af324ee171c10996672fbd264e27487a92ece027a16ac7a30e4a031c63f847f2c7a011401282d489fb06f43d187870f0a1dfc38e97ed280e5e74640818d09f9247e974950490ff0f4c1f347a186fa5d12105d45904150c6660184e90f520c62382cb1325722cf218cc8050da21fcc27487a9100a1cec18d896d12e2246441487050676264c4cb83188e0b25c4414896d123245843d489d313ae0c662c091a906321f4a274c4e917ea0a6c5f244e98e0a247c3d08c53013e247c27491d312ce4294838916110fe1b72274c4e917eb1c1404f870f123e1fcc4b3907118361e846238c5322c221fc405890b0e762fd2629c5db16d913a660d8c4707821e8458484e9013e1c3c3f9896f11b224ac3d087830f021c7c86595e304ae11bc8fc8b5c9837027c38787f312ce44e43d08c1b123e1c143d085cf0baa470c5c34c1b948a4c94b738b8689370bdcad4894d09ae02d424d4bfd8aea4cca48fccaf123d2f563c292948e0b1e843828caf174d1c1638287a118062f5465487a118061c145ea8c1b18a62ff419d916119e1314e3d08c030e0a2f5460d873919aa314c66cc3c9101533563d0809f0e1e4ae452283cd21c22ff466a824910b1306e3d08c030e0a2f543c285cf0bc2131c66a4bd597aa32fcba984890f42306c2748caf037a172c640973d238e58842fe85570b1e1e1c3bf837d06ce5d1402a9184997f0f1cbf04c4f837a0cba382c09f189e1c12197c7a30f421e143c187810efe1c7c17b964107de0cbc1c6838f18de568c8d185010ed25a643654c4f989e32fc04f870f081a24ac990863319722f5265fc09f09d224ac65a87a1161132e646c847128d65db265ac71f25911b7640588090dba45c2657d71109d132b61289084994b4a1c4b688f112de236428a840d253e5654300852e9933489c8e24c9187a23532640c4fb2445315e2898c5698e31454206853498df1c7cad1876c98af15d42974c4b881a4fd499048fd910222a22a6c8fd0a992f8e2e381bd0c5913a62748be297ff1a1c5cf44e997aa13a45ff85db0b9e1e843c28c4b0b76315c2e38cf498af1e1404f88dd098e313e3d08b5c98971e8423f8b5d013e1e8446e8ba297ff027c94384e917fe1cb44b3907110162f8c8b0887f148a311e3d08b4a90ff1e841e48b9f06762c8240dc7830f0221fc40d4be397c61e845c34c1b96f6501c5ae48dd8e0e103446e920e980725e4413896a98030f045844bff8f422e8a5f2c7a116964c5c5904aad8f0e1dfc981837d079a4c940c38aac8b531ec4b8343ad87925d8c403880b0eee16a41d64be389d2027c387912117a92f5e396880a89d313a45eac7a116d913a6274891f0f422e8c5ea8b870f461e843c297991722027c387928712de24a4bc386850d0e2e7cb70835f0e8a138c39787570efe2f5c59082d318fe2c225ebc3d7255250542e7896916f52f563d0891f0efe2f548578b2097ab1e8404f870f10b24a1c125825112ce2c245a591392d5243225e7c515283d2ece28d941e95970df41ea974e955f17242fa496989c61fcc4b4909e955b5f9493b4a9d8202142246ed10f2ce913a654e891f013e1e8c3d084e9250e25bc46c892b0bfe1c3c2828b5d081a139c8be979120721a14343835f2dc232d2274ca9d013e1c3c48f87a109d232042068ca92cea1cbc26e847111ae235446388dd22fa1a143438aaf19e113a648f8a9d09d2027c38787a1155a329463b872f09ba11c4206958d11ae235446388dd22fa1a143438ce1155f49ecb7085cf2e6d2ab6bd1891e953b13a404f870f123e1e846488ce512d625bc46c8cb92f225e8c67a496ba50e027a274c7a11746145404f870f0f4227944f18b5d081a5bc4943896f12da24ac46c966f11e24c848be9595263e027429a852f0d321a5c2748273291a02da48fc7a1174d244e5d9917c915b1a1cbc248598c664214382c96f250d1a8eb4e87528d07041c0a6950c8ce31454b3944fd86fa539c4b58366813f027c3d187a1173113de4b6891912de24d43d587870efe19bcb2687d0813f027c27e43198462160430484550c21027e18c873b09ee07ac2c087a9013e199418d867124fe2014939897b12f2182448c882723521f4c3f9823108aa054c38486a306e6244c4564671863213dc0f587a32ec913de18c87a90f4613dc4b3907109fa1cec40383c90ce22e045228b448ce31ea456544fd8e0a300227bd20f013e1e8c3bf885909ee19c43d18b450f46400c58144f796ae4d5c63f964509ee13f4022835f083a0094b1d808d0d0608e433d48598ce20c643d487a3123e2164625900317ad247e3388319241e1ea43d18acb0f462abc63a963b0f061e04b7646718632483c3d487a30f0e19c46378acb155a2abc63a887f8e4a21fa338c7a30632483c3d4885925a619c45eb4859a4de4b4c5e447058676027a23dc16f2de10cee1be83d317810c6604f8be324f611ec5f1833b03d617b42f785cf0efe027c3a296990f46216465f8c4b155a1ca44b6920f25a61fcc63a8bd70e0a0c6242cc47b067607ac5f185ef0b9e1dfc04f87452d321e8c28a8859188e2a7464c941f0e0a1c545e7831918e121663bf92350e521b5460d447b867607ac5f185ed0bde173c04f87450f46))))) (q (q (q (ReplayFast.packedGroup 6 0x24ac4c9864690ef084c5b7809f0e1e13a4109811112c22f5427d871d0c661e1c5c489ef13d614549438477179e25bc4b689670b9e560449588f1227257d4323960f03aa10140b783b9169a32b459185cb2d4659dc25884b3032621da4b0c783022213a404f90c30e7e25845eac91f03d61c3c3f9896f12da24ac47889192bea46a43ea81d50eea0db4b93853092c3044410984e9013e501c57184050e1e191c4958961218e333c3d597950f9d2b8e38e84fb0f4521de29091188f4711fc2e284b08e3333848be44fd92da483a088c4e9013e1a541098719063613f4649811119ce1c3c907896f11b232ecbc88caf03d51c66109831b013e13a43d184fd15c613dc088c70f0d3a1a6c3198515081a483cb78896f12da259c49588d911e244e499096c52b2a4c7c638852f2cfe42ec08880e70126054443b812d10aa20fc54a80b7098609cc38c4ae38d3a1a2434d831b191e2b9c5718877881a1454387920f2de225bc4b6892b11b223c4b629595263e31c4297811101ce05448f947a389fa027c38784e90d12084c3d18c8f10ee33cc3f9896f11b25e4465b4877813e13a434482130f4632dc04f84e90d12084c27e87a3191e32bc67147a38f4621dc4b1c213171121de39f88770efe1cfc34296991a2a13f427b8213195e2a4cb46487789fa13dc04f877f042613a42e785eb196a32bc64f48598e3e50c23d1c4fd09ee13a404f870f03d61fcc4b68919081a23c4662958a8a6f084c5d244fd8a6e13f41098b89013e1c3c10984e903d61fcc4b391392dbe2dba29bc6850a6e0e6c29b84e9013e1a54109885917d213a4109809f0d2a1a149ca8c052aee317412887a290b3084c274809f0d2a1a1429b9395180a092c3d1c21309d2027c34a8685272a301427e8ce70e1e216465d4537813e13a43448213174113f6274809f0d121a5410987a319fa14dc27d85c526ae13f229bc785098e027c38784e90d12084c3d18cf30fe625c4414896d123223c448f88770d2a33f438e8ae315ce11fc34e869b0636173c30484d701d62f542da84b1080a562c297853702a614648f94877813e13a434482130f4611fc387878510ee170cbf685cf19ee33ca43bc4e9013e084c34487a30e1e1e144b18cf3123e1fcc4b8882910ee182a4b1c4e9013e1a5410986890f4633f438e847f0f0a501c27d85c52d3e258c25b8cb725364d5c0c48b4717ce0f047558f6909823d9a3d1c21309d2027c34a877f0d0a1e8c33d873f17491e8e274809f0d2a084c3d18ba499ef247c94787f28f471e8c1af847f0e3a487c26b84fb013e1c3c274878503d6247c3f98971105221dc3044cd589ae482265cc5c7234932d62bb87ad24d932be04f870f250e25bc46c96ad013e103424487a30b8e40f41af841f0842412401580850982034c76b4959a4761fd227bc80309ed253e2c0928712da23c40f28971105224644b7892b0e1e46a432395f50faa1dd420582290a62184400493be90070f548bb46d38d2a1cc4169910c89ef084c5af449b842e58ca197c689129d084e04f870f0da613dc19784e90c66291419d88030792084c59d840d241e59744b78b491256236439f932122fa0754342849b15ee32e459e4213865e084c2e784e90f0a480c0f589178bb62cf2401c21309ee0cbc2e784e9013e1e144018b11240650f2401c70f0c661034907965d12de2c7c49588d90e7e4c848be81d50d0a126c5798cb916251b4e369832f042613a43d4809f10061c3c6578917123e1fcc4ac896d0fa633145a749178e1e14e42d287a90bfe17945a78917081a483cb2e88cf12de259c49588d920e245f4403869b0db6126424980e709e532be04f84e90f521ce466a48038426173c3c284c7065d1b4e19782130b9e1e143698803098e2d42401c4f709d21ea4907896720e2201c39c873b06762c4a369c32f0426173c274809f0f0a17642f181eb24060eb45a744f7865e084c274809f0f0a1b4c27b85cf0f5232bc344912d12fa25ec49589192456431c8d4880316a132be2e78b770aee176467a97dd03d5200e90181ea8da70cbc10985cf09d21ea43c284f70da62da439c85db100e07ac4bc9203104e483c5ac46d38426173c2748caf013d13de1098803078e13a404f86d30d1213da369c21310060cbc2e784e9013e18cc3c28b690da6176c5a381eb24062d64907965d12de2e7449595ef196a2c12657c6890f521e143bf8cae875b15dc67a432f865e33dc04f851504261784943896720e225bc85291390e1e18cc589873b075a2ab459e432f842633dc2f0833b16d21dfc1e992770406027c2748e0f065e24c267bc4e9013e33dc58b83d306762e0c344873309ef13dc9434cf799ee2ab45a04cf7813e1cec27487a90792335267ac40d241e498c94c4cf18d124922672cc4f06e5338641d920e99ab5b744034cafa68244b4211897b0ace24649344ca9850a03941404c4f8d3a311e11495f49837306c30680e901c60a0a60dc0ed01ce0a0a601c13717eb536c4314be5a0ae18947c34993880a4cfa4a4d13924e1247e2c081ea91bb0f743b74705adba45821cdc73f2845084e04f96dd04250cbe4139286842713a43d48213100a1ce439d870486331e143bf894884270df4274831903d61ea404f821323a6259c8388809078e5d3a16ac1530366454c1b9421389d20e6418c81eb0f52027c94083c11326) (ReplayFast.packedGroup 6 0x470e19293bea3771e643c18340a31b00ec114940ea2f718fc31e917aa3170c946e14de79a8e14b46f34df19b9637c413c8d22a2ff08e4893517ba356457a8b8c7511be1454e3c5879905760adc1b15151822647aa8a3c23b03f544c66d594a71b2d446e37c86390dd218f42309117896e107a87ec7e508d647f2870c11b2969432e23586c8910b0c8c1928f9e881f221420750c987a60fb2847c4670a19421e234881aa08f1bbc37b8768a073027cb8a92e29ed317bc40b4f678d162e8276ac0e31c1f05340d44d1588ce462a67ec709224133ee0f58b9099f33e1482a860520c133de7c2905d0c0e415210bc031042e10ea67ac03f00863ebcb648fe899e71c8c35693ac99e31ea42ea891f129250a2673c91f0fa533963da93f299c7146c9a84ce18e2a1a2ca09920e999f1b04361808c998b414c76a84c1208d32d676884cb208532be82b904b09823b62653c51d285d328e03980770b35327e3df851d191d327639c97b899371c3c8b086872f1225f2649c07300ee167a3dec7450f7a5a62633c6b12d4d3016021950295db2d246338c052d0e2bb2647c05300ae15c2576caed171e176c5b54c0598ce2d245768b790bc62daa576c5cf15da2ba46024bf3ae0a2fca633cb4907a22d24633818117f1319e5b58c670b9e451c5c74c678bae2de2630c27f016d313e29d85411e7130f60489684983b015caa74c058302446a5fcd7190dea50525f8c15d26252f9e9f58bd38ef2421245ac717227d1b5645a86d523752f1e12082fe955b57b4329867c910b22142184a9581a248f495e4993a25a44044ae496b88b610f229bc7b30a6d258e3f796bf0b85253e3d7880c9167457c3f785bd0b82120c24285fb2cc21f043ce48af8a2a254a43bc2d32289207645783aa903718ec31c86ca8e531c54b4b46d3a41e20ec990469da2ee086a34dc7090fe919be38495d68c6f0c0c98283bf1165184611f81fa8a8f0c4404f837d067d14de39a90fc84db09b437244f784720d82274c7ef2cc510261e982c705d204f41c3836083cb027c0218041068506be2e88ca6822345b41d541098e46307204fc77f013e044427481af0f5a144c2bb81e50e1e4a1c95a896f12da259c49588f111f6246489c869b0a5e14c43e987cf281a4f942048109029e1a2427b85cf22962daa27bc54722a210bc9d8813683cb13dc27481af0222027c3c2831b0a6e1844bcc81eb0c6e5ba40f2463782221e14308979909d207ac337809e8c2313a40d785770222027c3088cf518ce2f54bd181ea8a6f14dc308c4e9035e04443a2877f12d625b439485cf102514de5c1853709d207ac5ea809e8a970f54ab5453789ee328c27481af0f5a15dc04f86890f9e256c41384f7013e13a40d7857719ea318453f8a7d155a206c61e9003178d13de04f84e9035e15dc18d853703d633d419d81110f0a13dcbcc8803170514de2eb81e58a261eb42bb870f250e25bc4b68971125623c447d891910521a6c0f2854b218e585434e8610835f04441ea877f022213a429b81eb102e17bc2f68b71013e0444274853703d61dfc40b85ef0b9e45dc97e8d4d12c22fc464e81af193514de04f84e9022214dc31b86d30e1e4a1c5ea896f12522074b88979316f25acc5ce481d813e13a4943897110522f5408885370c6e1b4c2c08b83113e173c30484e32e222e12369cb630cde5acc5b0469b88161a6c3234537822213a404f85370b9e174c31b889f0cdf2f545b4463787aa044227bc4f716b114de29b8961013d14de29b84e9013e0c6c2c0851511e214bc205853123ce4a1c8b7921d12ce053448e9139241216b40758107025a215446784f10d2a253a29bc993013d11e626b84a109690cee3d6842b0e6a33c2109c3c72ad507263d6917a838f1c7cae84111813e4a1c43b8213174a19bc274896f1252044404f870f08f25e1c0f587550ea603b449595f5044e07243ba863717ce191c2058405007625b448c90c712ce23c41098633063614dc4f6882f1106071c49f847712c6027c38781110ea6135c10994070f46333c19d872517a50cee10984e9013e1b4c19d41c7844e09b40e381e088f313a40e48775022225b448c88f112de24a44958213013e0c6c29b8a950e1e1d543a980ed2bea089c323840b00761c6441888e909de160423c87d48a6f1614b5287d488f31c3c3aa875301da57d4113881d0c8d072604f870f022225bc49586470812102cafa803b09d225b448c892912ce1c64109863306361f3c3e891a90b0a14a462792b5039214dc5fc910d0ea603b464784791809323e3878753189e002440ed5511152339223cc7cf0b0a27b43a980ed007656fc417881d110611e40f0826d127d30162778a95231914de43b853697f321dc337853686770cec5fc466f8e5e084c5b7463790ee084c31b872b0e6a32ea31bc09f09d225b448c811112de24ac38787ab0c8e1f3c2c2840b125221dc10986370ea62e9231bc4e90f5604444b789350cde25b448c809f125618dc62795f504260c6ca6f80ed221a2e925f3c09f0e1e04444b7892b0c8e102cafa896d123224a449a871910ee084c274831b192613dc64787ab0e56445c31b87cf0eaa1d4c10f858501da537a5eac7ab2f0121de43b81110426027c943896f125645f45af499392da4a1a4b0c70f179d21de43b87010e3a0444274809f0e1e2f5494384fb12de)) (q (ReplayFast.packedGroup 6 0x8bc118822b044a378c6da8dd103fa07ec9f58055291a301ca5d4ccd843a18e431f8e03045a088c1148ded1bba372402a948d03fa4fac8e28c07831e4542160c2c109e242bc7128ceb25d24bac60384f101c600dc712863906be552c7174c079c4a33ac9748c07058213c40718037215e4bac8b8954b1bf1301e16084f101c600dc3c587830fce42bc7128ceb0c7218f46038ccd1aaa107c1af84891c524e6441e8d36999b1f345c88e250c7218f42e5841e980f0b0427880b50f161e0c3f390af1c4a33ac97492eb22e2301c3e6911b1721301e6038e28858313c48578e2519d64ba49758639290a4cfca4082c11bfe301c1af8e28980f08c427880e3006e38940279399107a00dc41688510c7218fc31e946d083e022c24480b91b9a002c135812d03f6462a160c4f11c4a33ac974948501c600dc3c587830fce42bc02287970c76181c6fe87cd0462301c9b08e27273220f42ba95ab28da34d403b808b21c20b042b692c919994d868b88e24980f13c47128ceb25d2038c31d94b12b7e024c01b86390c7a4e6441e8c06a67f13c40718037215e389467592e90c7218f420f835f0912063ca588093017220f499f93991c52181c713533fa3c208c4a554d87845e089c1168dc9290e380a69bc0b92aae024c69b933f1b0d36f6a438db11b7a15041a78d64a57b3424a438d0ea3c308c41158dfd290e37028afc6390c761a543458ac8a24f014ca6f4ceb9c4a18e431e952f1c4a4d84675511781d2038c6864d6d82aa051c6b64ceb89e2069c31884f128e61bc43748cea9ba7013c0268dd299d747845c8876719d6397a857c1551c9f054c6ff4e23843a449c6d84e0bad0652fa6b8cd8d1c7635cc619965685831e2c3cc863b0c7e086c16083649867391ca5e8e2e985f18ec7118c3327ca1a546174c07aa8e107a278c4f11b5a38949778e25235a38947058d3b1ae206f46034c338c7630cc7114c0781e2035490b878b180e42bc2fc4d71837a1ba4378876723c2397c6b8954e9c174d847124c418de218e4374863b0d8a4a0c3b64c07a57a457a278c4f11c4a51b4230863b0cea38c42608e3e979705149964bc98bb65bda278ce250c76301c27886751b3d13c671286390c7a13c42308e4f083612248b8936b1a2d13c671291ad2ba21bec3cc86390c7645c471791172b5212240c480c71b06382c1dc884509e22d1c1e08bca908b2f241e08c4089e311540708687108a13c288bd1711c5e445cad455ed907e02da88bd5d108aa038488b55d18c7656fe33a8e26980f389460393611c7d56ae31c863d083e38dc24484af2aae34629b0c46128d947f631c863b23f949e622495aaa3fb1d948fe4c07980e36b28d6c6390c7a54ba603ce2509ae111c07086390c7a301c20f9117a22e062c0ca92ef0c7218f4244946d2a5e022c93c91ad26d6340293cc6fb0f321e0ca54913b07c60d028d6c039009218e431f81fb24f236046888e111c2e36dc04c80b902a208ac8d652798f061e641a286fb07722eb4193936b1a11301e37c86fb0f3218e431f87830312065c0c983b91c26355cad4927926c218e431f81ff1b8a0c9c5d6cc0707822eb288bc6f90c721ba431e9116ab5318e431e841ea407467ca4f51718c7619d2472ce5f22e238fa422c84511c9393e31c863d08c2480a716ce4f1c5615146b74c95992a38b26b8ce3f1cb618047254d699ae256a429d853f1ad156a671485451ad9568e0ad9312a6e34dc405b443d88ba10f2ac8c0e32a31562e3c5879700a6015c2b6554f99d62e4296ac05125a933be0a3810d19dd4c0e42d9302aa1b119ca48550388ce1682a76cb9f16f610ac5b64ceb8c7218ec67554df8226444aa6dc11329c14cfe028933e92d718ec31e896aa96b302ca4954a7923e1622a46c235056e449aa37c09301ca02daa35c873114e518e0a78229064a0dca9fbc71127ed516604880b6a87b0aec91e489d820e2272a18c6190b3550be12287df210d50a606d97b0a82b0134112882ca7eb003405b53eb8f321e0c1a09362a447110c9418e20913b053409642db81d2227416d517f81ba03a469742398de21ba4911823922fe1da211cc87f0dd224cc4a18239210d21fe177838910fd4f9634486871745326e2ed8c9aa6af1d54885869aa6a31e2c3c187e30fca059466753478de21ba43b680ff279143f63c586390c761e0c87e87e2a67f010431f863d01520454019533381ba4ca406651518f3218e431f878303ca0cfc1a0933922a14ca68cf930390de06a2964d2c91c4d4ad695a8d9ea5d74bac22b84551c694bae9a38e46a5d318e431e9462a59338ec3348dd6a57b18e431e85c9083d4ad66ca86691b554abe72f8ddf0cd238c294dc6451b854a6672f8e250c8a372a6cecd9d1b55379e6f38de8a3cf1bec3cc91e6a52b114c27a528f88d64a0a942c245210d4a0e121881aa4e318e431f91469b733704684848f1b7146be6cb82771b35303e8d783c30782303a704cd111c12123c706511b8c7218f4a36841f0b96446a489c70f122549b6a378d5ea4930a540fd495992b21f4291dc239043548d611a9126a45708a41168db2a44718ec31f82fb05de086a8c3c3d3230d487e3c587830fc9480e252841a85f318e431f804304760be40fd443d8c7618f42ac843ca3f316d42fc51e7ab220ee28e2c78b0f3218ec31f8365056a4d926cecd9d1b25) (q (ReplayFast.packedGroup 6 0x3516560891f0c15350e6938d2b149e0ef45084d41885641124b4c5d712d134fe28684b29a771c3c38b8a049a53024406d93712f61223e319893f111e472a689cd131552176c53e4d138baa17845404cdb95d21a1c57242cb9a2602342e79215066e34a416594fc9373247c66d42cb81a626cc2ed89c70bc626e4b4385db138e178c4dc9407135a1c544d2961902de32e438086f50df234d44ce83bf074e1fec1e3896f059624a416882ef228a27721d3c3030e2a0e9a69ac7c7013e0c242744d2f881a420a1d3c3bf074d34ae17296409a53173c90a8d13011a26fca7e85e11365349e04f83092e29344e2e792151a2653f268dc05500a21c0437a82ce9a27344c68bc9bd0bc626da689c05700a6173c3e385710a3a34164db85e11385340eaab84c12d29340622c977499ff4e749bb94e485c31d4422a82e099db0384aa84ccb846a0f841b04c738d2a1cb438787a9229a25f4aea9353125640fa4b5c3d51ed12346388943280c319e446880611ac6065c6b7406191a2018433c81931b590186468867900c206240c88da680c325ac468803f0cf2018406c8001080a1e5c3cc86390c7e04946398ccb1a8234a408280e101be36846cb8467267233ac69a8d931b3a36546cd8327025a4ddca674ccb8f2e1e64092896b11a2018431c863f02d2065c66580e101be38dc31284670b3614e46f593391aae384c6938dc49997065c6398d3892d7234466581971c8625ac6ab4ccb8cf2368c4b58d4098e700fc31f863d25a925ae296800091a319e400084051a46039463988d11b2e37ac0ca8de691a3471469180db0cf22344a4683e31a5123468e28ccb19d631cc676896b0cf201840328063000233fc1f18da31b2a4ad46cf83f30a8210c4a9c88d10022536267fd1c50cf20f8c6b14ced8f161e5c67f856c9997332c6914c739a46039c71f8c731a46039406d80d908ce33b40b48d011a5e0144286953b1a06005c0694d038de21ba466787689a0333b41f191c499db19e46d64c739a4619e46398ccb0c4a187c6d34ccb81ce38fa639cd2301ce1e2c3cb8c730ada346471f4c739a4619e46768d011996340c6398d630c4635ba681cda30c46390a665c001080a1be437484b90c4636b2639c0e501b619e400086390c76340c6948d971b3e33aca468541256a31cc2068cca9a07188c7294d019a46039c33c8001080a1be437484b51b4235ac71a8e370c2e38e429f80010c722dd42068b5099ff116ca3b4ced8c7618f4220467980ca000407180dd0cf233b4a458cff19d652346908d0b1a32345c1f986691a26340cad88d05021a340468d8431276251ea68dcd191a2e14e42a285411a3a346c30c846702ca166a680cced01c6344c68180652916037467f8679291a342c6758d211a32345c3348d3b00020fcc02880d91a0234fc2a08d1b08ce34aa69fd53712a9344e0718ced0cf2522c6758d2101ba33fca468d0b1a32345c3348d3b00a243846894d3b800218e431d80431a762b1a689cced01c619e406e8cff291a342ca458ceb1a42346468b86690df61e6431d8d051a220ee45a3839d1a260aec9054d3b8c8a3422676c0dd19da34ea69ac0551a5746248e24d27864e4cb268cc63b0c7a560a676c0a122b619e2675c46923f933361f9842c9117222c09b4679a22e4d9c8bf44f1888e20ca160c44b1065019e15d9482800338949778e25235a18e431d863f0582000410e80671c8e3464117822503f637a46ec9339291a0d2c33c821a80cf389467586390c7a356403341c78c7218fca3493391b61019e0008ccd044a349c1608e2519d64ba427881c71bae181c03341c789e2349c0008ccd04560b0410e822f19da018c7128ceb25d2069c1a79465038d33b637d86390dd218fc9248db2838f18ec31f821b05363894a4681c71a8634246b28d2b2f62426c8d841c78c7218fc0fd94af038e446caa7406780ce018c10e86390c7e35146858db119da07ec18d826b1a7d3336693800100ce018c10e82c11c4a33ac97484f10c7218fca428d5d1a6a33b40fd831b04d633346908d3fa706541a69bc0f3287934d6033806309e236c41a797af1ae5349e00082c11c4a33ac97484f10c72521c1af8db1031e0d3c68c8d27290a35c2693d4871b620d3c031822b23c236f46b28d7d0c0e546268cce470456370a000c0011c95343e1be94548003389467592e909e2069ca328000980f556c41640019c4a000424495a88003389467592e909e218e431e8d3719d6389497492eb0582343c9b080011aaa13c40aa836d1a32301c6fc8d23105a01b460588ed2a3a349c6a7818f1b05349e9748d27031e363a693cd531a7e13d426087511a4e48646a34c07980e389268ccceb1c4a4ba497582c126c235542788155007220c443981b309e100066aa84f102aa0db471292e9008a18e431e946d083e01dc257948b1bf220b40368c0b11da13bc7138d192a3a361405c9557000234d42a090e11ad537e601c803b006e4af46804d559ba60d3ca3c4d379ab2522a687ce250c7619d42788e2519d64ba471d80eb290a05549758e2f009e33346908037281d33367128ceb180f18e431e8d588583389467586390c7a301c1608ccd1ab23482666ce2519d6301c160878b0f061f9c27892e90c7218f420f84af1a36346468787cd0c0e172c5c84c078f161bec3cc86390dd218ec31f821d199a) (ReplayFast.packedGroup 6 0x1cfc633407b878225d2037c5d9100900d6021804513ba01ec370806f0e3a46e40ed8a6b006a46fc51841db80f646e4037871f008a1b84020838903b627cc50286d3081a3c1c1928ff883b701ec02286e100de0e24377801d03b6288c624930f14a9076e907896d11e2010402286d3081a1c6453981db1e0e3fe434293bf0fd2042cb6042858bc2326203dcd27003a0e5c14287a90f5e28ac5258adf0a5229d49078967214a079452d9577141a29cc569871b00f514a638e807b151e2b4c92c8d59156d0e5e4bc9089104e483c1cb8d27003a285c51881e520fe2944abb89fa872f25fc4148979104e349c01f8043008a1c743fb91d7261e253438084b509ae13ec9698cfb141a1604baf89fc850b01141cb85290e7620144d689b324de176c14289be8a5300740228a2b142e286c9378ac7050a28821cbc01d072e5c14403873914350e5e00e8995241e259c89c83c9134a0b2e52293252e1626fa142cae319f507961e4930480f7010c022978e806b1c7438f89fa803b07948dc8285003a00d4695807b140249bc4fe407b9a5600d400e87af141201ec00e81e52afa318c69d839680f700743d782851562318c5004035806a0a140f2801d0e2e182403d87a70f621ebc1658aa91532297c55842cb803a1ebc3d887a720fe259c89c801d2e1200d454081e507120f4c53c8d43151101ee38b86090a5216ac244828500f601e403e807f0b3a2ad4331851520fe25b44b38a7722720c0c52c82cb2dce450a2cec7170c12007403e807b00f201fc396871707860b2c2ce4609850a007451d9121146914a62948609006a079400e92810b521e9c3d7929f14d2298c5388a5f87a60e246a149d58e2a489c85d45298c120a1453382850a5207941c483d30f7600d4554801d241e259c8389161100a2ac43d88bc127f62a624e3d14d131b440cb01460980fa01ec03c807f059500d6142801d0bfe00d430485d5156a26342d585cc931b00d41428ab5236e0bbc67a8a008c1317fc142807900fe18242e689c70a0e263482a49c78c120a1453e929f14bd263601a828509b6299c4b086628c1300d414284890cc61c3c2d58ab5179e2a322d5ca8503c900d600e85ff050a01e401f804500fe1d3439687092c0625bc4b38929227241c4689850d229a45844058775078e182401a84e314fa2a242d5916b08de1bbc25a4035803a17fc1428d130069182603c807f0e9a17fc2868285003a344cb01897110521c2402285cd131a336c27390370a5a18224c6c28514ce2f3c52f4035803a1c24b01896f12525dc4342872d0eae08bc4b8882912ce41c401a91610c12183422b858301d245549ca898c850b01e401f804500fe2b343a68d45050a172469f448d8d0a5dc2142cd2b131e00740f291b922ca2b34b018d45138e01e403f874d0a1e25bc44887090e5a010c02289d5133a26b44d283bd09ce09341428fa71b7e12343724d45808200fc0de85c70349350e2c68bc10fc92b36695916513ba0bbc4c7803f0086275473e8f9304f63e8a539c40d1011198e0f28d43159a29cc3cf86629a87079402286e100de1c7453549d583ca46e438b8aef12ce41c400e81e5237201ec03c807d00fe267416581df22c2273cabe89d4950b1c740374663808601143908662948f1cb43aa483b808601146a24809a0fe20ec841452983ca00743968733156a470455841e5950a00746a1807b00f201f403f82cb1aca1c144b39071193a079434293951511079600e8d4300fa01ec03c807f05961ea46b2896720e220241e3896d123225bc4958a850e0a18cc6a7826b2cd21f443e7836d0a52254c18095fb03ca291a6acc03f008a11fc2e494c6950b007403d807900fa01fc1658d6512ce41c48b0807d00f601e403f82cb1a8600746b2896720e232746ac8a852d962a22542cd43003a01f403d807900fe0b2c6b2896720e232745424d659a9e1c5c98b8d2715dd356603e807b00f201fc165801d1a86541464e8a8c9aa71c6c32f4d4f9a56263a6a3c72d0e1216726a1cd431a5628326a1c07b00f201f403f82cb0e2e007401f804507a6350c3fa896f12ce24ac494907122c22b7c9ca82190f8a1a1493b8a4b26162b4cb658ba30e5a45348b587530ee60924377870109ae24fc25a8a8f08e229d26a1c3c31a4e292a66dc041007e01147358f0b1e092bbe83f87f5078228ba574c47324a12b96025921a948f28245238ad983be5ea2563c5db19392b062ed87390b392ae63458ac692b30c9c192895895271c6c3314a778c66254a52ec27b1f1d293e7ab83271ec5007657790b7003928463848bce833b1c244b4401d9a86293c5778a1115ca2b6400e8ab914ee171c52e81bd033929761e1816f03022974181824d2ef642c253bc1df0e2e0f0c03c803f008a01fc3fd896f12564b9453b85c908fe5324259401d9422077c38b83c30ff625bc4b3892b2272420c98592e514ee007456096df152500763428041003a010c03f85cb238e3bc466d852d0e8e1edc33d8fab0b1a10e2572ca4f14221c5c1e1826b0036010c02286e10f3e5ac43308ae90e421a143568a7715ca1cac3fd896f12521c5c3a984dd152535163cf92a2942334ac5084d43a3722bbe03e807b00f201fc98b92fd059629746938d431a5628441268a4f06062bbc83f896712e2429441483ab02de351c0d381bd1a89351e020803f0335)))) (q (q (ReplayFast.packedGroup 6 0x5c8c44cdb802e41aa666c01724c9332600b906e998b005ca1d4cc3802e46aa660c017287102c600b80b0997b005ca1a4cab802e509264fc0172719322e00b934298f7005c98d451f802e147a174c01705d1319e00b91ea9897005c8fa4c07802e46d25fbc01719912ee600b8bb89297005c4a54bc9802e33025e0c01723092bbe00b911895c7005c8894977802e25da56fc017217900ce00b8032811b005c0464adb84f609dc73c4ad39d1a09e47d14acd8e921d1410d469da5fa1a7255dc01708ce45d255cc149026d2ade04584a529d207cc2104ab58bfe33c2278c04f09e12ac6027927895530c2c81c4a998e225ab20d7c5ff035d263e027898e867f137419f4a97809233b24b5c7bf12d52a3e3ff8bc8951b1c44bbf4a898e22312a542c7112c49286e0a28a1a9503041ca504a7d888a333253cc21f2aa529de3df8f688a971f042a54a758e5a2fda290c3150a410e0604f838094e3027c9494a6b813e53aa534c09f29ad299e04f93da868b027c1a247a5813e1e92531c5f1193d210604f884094bf1e043c187850efe0cc252dc09f2855296604f923e841b0f5c1064a5580525b5a528c72118f5292e38e979c947b1bd4b944a3b8f8a57f21a0c09f068128d63768cc294631c6cae64a2f8f5257a2515cc8b0001289638596749447005c23582431771288611694ca943704140964a17a9a2515a50ac09f29c513c607584f0940f123c1a543a5904e422418193d10dae0e922d9c017030216cc1dd4a01802e1eec04f838307024f6c9ea92e3028127be3e1969892d327bc50089cb004a01dc4db89d112d226bc20d84db081a40da4b4ca0113a226dc4e58a070e1e28544f08c9b13b2285c4b489bc942f11fc02b8055004a01d403b95b709761b9c99b4a159402281c23f802500ee1c7499b4a01936e285c4e585db142a281c02b89af08fe55e450085fb1436138c4f096f913b245844bc882725a64a744c84a1b83024a744d48cab2031285e4e585db140e28042fd9207241e15cc4b38a1320e22b1c4f34a15936e18e44e58a070bb6280469a85fa9427015c029851d0f7215b2506c15502a61f4a504c05700a61474aac4a078bf2281c5628abb152e174c5004a078bf2281668290609403015c0288cc493fb2c1457d842b15f927ee85d93f922f927deb0191032f8127ce1aa879c838b071467f4343813e0d0a4f8d19d294d27ae48f8b910aea2dea4eec09f28a9273e0ae94d126fd26fe35a90ee936709eca374395802e0e524d6d1e501aa034c286850701561d0cacb49a597925bdc2e98b88933b005ca8b49958a8a54624c7c44b053925d601b8c0692b3037470548cd9d0e3a743e68e969077212c46680cf001e10b23c8c44d007a03ac0a9882c8d9300dc06d88228d67038c0758e948cdb32f42fb46098f5a1cbc215868b0cda1e4426645f386c24be41b2447b8bc62dc21a5c0e32a390cfe238872f09990a06386824b05a60a0214fc09f067d0a7601d932683fb052c09c407f851e0a540e781fc80fb005c046918904861f8a03cc017020202c48c487e2808b1c6c35b93ac8087005c02985f28083489cb07403f80561204b999461097100d63598766802f349c00b401d8dce1bdc14b401b88f63b6a00bc29d006a267400e804100860a7c41d917700fe006c03c8017142e2894384803f14561eac78989591f65006e02180450cc2577432f401780fe006c03e801d006a20ec8bb821b08f6005a03fc035107645dc304801b008a01f403f86c90d9a0d2caf286e72d6111ee81982ab1fa101e601a883b22ee0a7c14e860908f601e401f8adf0d0e2b4a01fc83b006a182401f407994e21a1c5354017803a005c03c80d1133a01040218eb11d3e0c9c762483b87aa00d201fc079007e011403f92d72bca1b9c37a86cf09721854286429d853a26ca1a5c043008a01f403f883b0e461b3432f429d803a265414e829f8c12277214ec70b0fe61374385873d08e201e403f86090912142401a8017003a03444ce801b00fa25bc4b388e312521d5c3a98685053e133c699842322665b8414e821b1d690a7e26e870b0082010c152829f054644cc6ea8e1f1aa236fc1a583251bf5223e16995e68d270f1caf24663a3a21ac43dd91cd06961f8a304d711006b00d44f545ab8f821a4a2cec5530b3511ee55c86950d122b6a23cc713111d0e5e7c98e8504fa3f6a165c32106463bca12dc303211500d600e89951a4e0b2c01a872d04b60b4c8868685133a576c4e78043008a59ea12dc2cb072e096c4c74397806a1c2423d84791a4e16741cb89f68b3b00d4165872d0e4a1c2401f8043008a0a3c25082d1096a135cac496028a530efc8ea4479803a11e46938a1288f3007401a8a152aca25bc49482cb08f627c439287090e5a00fc02180452c820b4423c875688f700744ca82cb006a1c243968043008a31241698d27145e2bbcaed896f14aa24a439095f90cbd096e01f804304b65122165c9ad059600744ca8529006a1c24020803f0b3a349c4d283c92bae28f40de8d45033611ec51d459d806a1c242d54529806a1c2400e85290b3a285c2d5ca510792575c6938a308b3b00744ca8d27006a1c2439684e70a52483c4b789290eae0b4c168803f0086167414789f68b3b00d4384803f00860a3c1cb4529935a0b2e907896722720b2a037c7b100dd0e5e50391d483b7) (ReplayFast.packedGroup 6 0x118439341b7836e06ec04647598eb61b443ac4d8b8e124d5a393c0fb1b151bf61f781690df919363268726a3a3037c75651c38e4e029222cc05708b20232751c0491d453ec613c90e09c8309eca2c4e0188ae41126edd329019d362e19b90ac8583013c1604d5b88ae525a3c8c8510f21347e391879f21392a3e42d859b0a7225520e2c1c51c811bfe2a08aa0838b07143f787ed0bfe174472e41c59c3a07140c58e548dfb06e404641c59caa06542ff8e550dfa470c3c98789191e474472a81970bfe1bf48e187930f12323c3f787ed0f2a1fc41a086ff01fa312c0468c0f047608d45478fb11a3e38046c58d5b1bb609f40e251d18372471e1c2808c8dfb1e4c3c481970dfa1164b7f46fd8fde1bf437584b50b991bfe37f86eb052a1fbc3f687950fe20d046078a8f1cb9470e3c9878902b605a42b549a58bfe2a3c4d28b6e9c8339046d786051cb9470637486f9096946fe260949f109a29f24f9d455013e27ca7ddc09f06661e727dbc28b2c5d3ed67db8fb5045e08847dd4fb59f6e3ed41128fd29f6f088c118822d1f6d46e67de82211fa946360a9918ca36f057c60e51b584625aba45cc54127224ec421943c5ad020e7442b88b9078946b60a28bf52361353e1888d4e956b145455a40cd854603324f9c55113e53a6e82a8e9b091e40f28d5c403061d3c2665784c5097e3b3a569cea109823c221cbc39723ee2b4a8d1c6852dc140ce12890328db71b6c96c519d8e2e092c23b873d233a1b944b792d2a33b1de4a0f516389c61cbc23b84cd22c6580a8c8c78f0f0e49d26ddc7351b75462e230850ea0d70e441f44bc781f22f1a5e4d06b0a02140c5e4839505f60fb28c4c09f0c761f149f4518584ae45fe31c87230e0543c62d690f1244901ee126807a9a2b1c0437b85ed2f4904269528a4324520424232838f189522060288d1483cf286c42a883f110207a40f3806327e945ee08684531403247c5005175846200e40a79398a2e3009c068515b807252228a8c6552b3253c2893c0fb08c2548a462c44d118a13ba05dc44507e6130405d842f1087234c421511b82021d942348508a233073415c805508ca1954868828715de53da88bc10528f543ce0b4859a91f310ac4a888f921e5444e3038f4ea21f03cc0464e838caa4fc273dc05300aa0d82510c15314412a3e2ff8a8e94bb511452e827704fa3a0a52eca5d1cf544069d79056a1df09f4870c6451605434e042808b05fd42f629f8a00835f06bc2ec85d516e14146302860320a139de01e803b006e39da85ad0af16de2e4c2eb8b7ca15f4df42ed85d916c1325630f979e8ba3174464a4a8f951e17545b14cd78116021c2cd4c95992a06bc66b509b8c8a11449a242bf857e4794381508b878e0faa844c611053d41be1e48c7c861b0c340fd4cbd838206fc65e8ccf0b2a18943b84cbd838206fc65e8ccf0a0250da835c5030a020e543f4876507d940fe04f9274a0731a1c985503783f60e34bcb50338e6224fa80cc51508e6103499097d51f5624b430088db09253eae206921326410b3e3a3826107b208648a1960d01520b3a009c01304113ea604492aa9f4f05548aa4f9d8d560e827c7c14703513da612c957487f711941fd841c9ec7038c6774e33820e470a63dc10529412aa601b80e5106528360a584490a82529a500c14b0b1238cc0fe493781ce54721d2c3bf0749200607587d30f9e283494646db8db61b649784755821a05da1ddc1810775151e31c879f0f3907663d7854703b21ea45cf87a72aee2c144a283cd13b20c445008c7b1666514c3cf83c31f3a077c5ca45478f621ebc5bb41d990020f1c3d487b10f5e2e7c3d38773128a55dc58281d9173a571c5ca90d10a8e46fc59941d986220ecc5bb81d915522cca0ecd577160a2e7c4a28203062207649178b1c83b341fc4b78929112e22441e187090496576c16982810dca1d54b058757055e076404b84550d4a039c25e80cf233e24da623c231188d3d5e39193ac91170c2414f42e1845e0b82066c221274e2124066800b001a222a785c1652a413c1606d968328513b163db86ad0f3e1f8a4a7c733129d3ad675885e117413ac671396e9171a2da42ee896b16ed3a7e0ab94dc9cf311cca10920e9c4f173c713927b0ba62da2735c5812d8d391e1199690814b02940644e4384221ad4b814e3988d2143a713c5d30baa2dba712c2d32c39387e0dc81b5199d1fe638487f92f81382e3dc858d23b9192e01d803d0e1e192a6ffcfb31f5219a47c54dfd8f6a1f926fdc6b7148537e688787fa892b00dc01e84710e16137424a496592ca44048884deb81f20bfa6f4c1172c25379e2e5862c89fb23c427e4dd98fbe0fba6eac3912e8936fe01d8039077e4f5a6dec037007a58c2479c5152cfe23cc46c8037007a1c5498f4da7821a05d26cfd3c5064e220442a8a1a9b0b0c8c9df4017802e4d426c1c017224d345600b8d149afb005c8f34d71802e45ea667c017199d307600b8c1c8777005c1dd48b3802e22ca204c01708111dc600b8770904b005c4124d6b802e5caa6b2c0172e61356600b96608657005c1954d51802e434a6a7c01723dd351600b95f29a87005cb364d3f802e584269dc01723d134ae00b90b49a4f005caf84d13802e577a682c017234512ae00b84aa99ff005c8c84cf5802e512a678c0172b650c3e00b830e99db)) (q (ReplayFast.packedGroup 6 0x1d34081812308d63ea414c8087010254b47c891770fae1d3409181031f221d148bb8087261a16642f6808102ee0a6405187ed25262f1c144917f07b6121a5e3c1232a5a040c2358fa907dd048e0bb829903220f540918619020645dc9248bad9dae418c82a9049098253b43458b688faf031c96483ee8cbf118c25944e5a5fa086a14ccbc702471664081c17729ea1fb43da82990bfe17b430d86190c2616542cb8fb301464d9c9568db3030a542401681030246048475185472c3e197c7548a67212e3e64062962b0fae00640ff821d1dde139449dce65211d13967778ea91d463dc4776893b1ef204b442a883309ca03845d68eaaa12f1fb43da85950b2e028c0c2865f00420fbc6258d3a8cbf00843ef87dd0cbd3ece14c8bc78c36184c0d24aaf81ba038c733480f8b6a17d23a4c5b72c0d13de8bb84f713550a661ea82988cbf4e2403e88e48a4f0f7c3f1429982ee45dca7a8cd725c505de0bb82990bda186c30c8613155e05943a4880f1022149ca9581650fda1d34043808106ae49742cf8f9908c612cc06392c90cbe1e945ff8de924f22f1a32fc7210cbe4b740fc802d2c252f1e7f690291f664b5482645278e9a2f1c2938243034203e406392c88a4f567c3f68f990b2a05940d080f91eb2149c3f1878706cd423e3ad940e978f1fb47cc81a1018a0fbc293c7dd2a9a0cc46f48527072600945fb474985322abc0b286130c32186c0bb8749178e4d9cae984b2978f1d348bb8f912b3e05942ff83eb010e02042cf84630966588c40a877f24822ffc06382ff05363b6c7aa8f8923423cea3a4c6130c32186c3a695e50e924e9406383eb178e0fa2557c2990c26186c0cf42998e9a429c84785990f6a429c66b8ca302ee1fb43a690b72386031c17f90cb05321f741c883951bd2118c84b8aaf033d425e1ef81972c46205214cc74d0b3242dc8538cd7238605dc06382ff0f6a0fbc66b8ca30b320a640cb87e30f0a425c2fa51c382ee17d42e491c2a3a316640b296130b36027c23587e2a387425c25996d30a46118c9505191832e588a756c7250529327e0a381531e511c9e39391d0988b3f947e490011e663b44066c0df019905de3a681770b42166404380810c36184c0cf81a102ca167c92f846b08c64a8c95e84bb25fa0bfa25dc28b2d1505de3f6874d0f6a05dc30d86190c2616542cb819f034212ec9518c4501f201d412082f325b201f487e88110f3e470a25dc7b50fbe1f6c1f783e900fa03e4408801f193e12ea622d0b70e9a4a8c07c82ff17ee0a2c9ee919107220a7a0bbd0a725ca42dc9748cd72436311406a85a50e9a455c7568f7d1e9e3ccc768875b028e043404c8177035131163a690b7214e455c99187b5188a17341ee819f02ca166c23587e3013e47f2974d2e507aa0faa972ccd721e6497c90d92e387120f544d552b187822d1a90dc7b529c200b408e838907aa4ac225dc0f907ba3d6403e921b0fc601d402b84baa5b30fac1f480f919d94b5613b89fca5930f5c17f42bb857643ea03ec0f900f94af65ff906293574bf44d552b18d3a0d8a7d4c61b2745168623386191f5216828fed1fd20a94aae1169154a54741547f4875120c5455e233850e82ef455c0bb50cb8e9a18ec31c90cb11c947f61e391fc819b05240665293814603227ccd2ef23551206259802b090255ca6b8cd710b723e62946c5b50b9949e608b833303f61e740188526a4eb46ac0cc91c0a44f477c2e151ab8dd21be4258430d86820c3419e41258f321e5c0924fd3861e0d02756cead244e13745b24f9982fe16dc8d5879c9d47012c75140878116021a040c0850102167a7c8c46b0d9a021e043859e959b07345664f8d9f223e647c6822b1fa53b7e1218edea4cb1ba437d8296a4b31ba437d8294a4a31bb495848eb8dce23aa76ec6950d16320a754cea91db9492622e843e866f1c1c9ef940c8033006419b81849dd70efc57b4ee9966e2d2c1de8b089dcf00e40a69154949f293c7738ee906423baa91fcc4b07c948be38494130d35484e0a9950e9e2f00a49094ea3809e3a8a76ecf171dba052477452279d5a2d52608c74d1826138c60851318be206127c8cf991f2137b63a6863b0d8a44c2243c4871b6700acb1b4d0d80020a3c6868de51bda43bc6d94bff97fe2e643458b9497ff1a545ff521bac5e3edc9515213805a06128fed1fd16aa2cbc5a18b190e16575a8fec4e716222cec63e8b2693571f042f94495935612544d851f78132376a092c12515c524ee0c6893aa3eb03acb5a472781d21c9a8f7c0751ab147468e887269277293c49d51eba60651ea754c14d1d510b760a382dd0351474607691d09f3308bc113822d00ba3e627c8cf9100bb087402e8fb49f2308a41188f90a3d300f48aa4f5980aa08d40464a4f949e0c8c1928f58927724ec77483211dcd440629c9260a127424c3c792c4a0a3414488051e7829e054480251e181ce036c7684d5b8462356a8ebc0e701d639d23adc0eb0eb53c5e0a7814d028a3c5a887ce9528b23b4281fc39d1fb93d7ea5180b701223b2a76fc051221d39ce19b80c89ccb399482c844b2085399622a8447209939867328e611ce53ab627384e3169d398607380e11cc139ce73980db1d59399607180eb01ba399275dc7bb207d3aa60a981471dbd03be02880ef01191d6e06e8ed08e4f3d7c7548eba8377) (q (ReplayFast.packedGroup 6 0xf9c1b182350d394a9e01c92a71501499e111822d1f71485e55780db1d5d47f65a083bf1659470600084052381461601c80371cd1444e1fb94f0a0a708f40fc5007a00e414a844d1131e793a5673a86071d2941468c2825728b9401e8289006a0a741447c042e381ca08b417146b98d761ae40464c2d812602647334c19985a308c4fd8c18a04347943b1875f2b1d0b8e13d82e313653f663dd8dda9f7f0c241a043699fb23b0c1518fbe85430a84110923284d3007c01180c704d20da271cc2ef2b4d1d9608087651c71401e7c386011ef93e0e7db828b00525702775c75f2111291e1e18eea895712ac6669053257912ae82992670bf6408425585fb20a62edc18d8cfb0f920e447c19007035a21cc45383748957414c2fd84ab257a16fc2de852523fa485c5235295919e4a52255d05309564af65c98b730b522dfa951c1310d822f02950c53b08921622255d2a120a612ac2fd8cfb072233ecaf5817f1a4e0c3c7e9829f2b3e07bc7bf52a1a0a612ac2fd92a0895717ec8298cfb25460e440bd8a4709554a8e829926720a617ec8fed1fd20414a865db926720414a5e17b927987120fba933d0af1725497e3f487e50f3e4fba92ec70f2dc549261be92971115486e3dd956698132d0c5c98b0118922c625dbcc0907862eda604cc0907822ec290bc39119f51086210841f011653528fecb43077e2cba8fbc303103947be1458200878b09f41e2468386461a0a3c4c7890f2a0d92844c76305ee42228e8c10d2721473ea3381a8a1cf439c97651c788fe14128e1c3130f76151a8d0c3c11699025e7b88ba4812b025c04a86e49bb7027c9f44d5b81ba376a1e7c1571ab5098613083cf2ad932863d4858119413bee38b8efaa2ff1d941f7515d870e471a829c5fb2195413e61c8b2507862bda61cc3bf07822bd23e8c7a927a61f4260acc15077e30e27bfc30907064bdc3dd94c29ef33de482986030c0a413a7bccf7f1f0618047bc44ff89fe13e4046515181125e3284dc1cf04764b6a82dc22b2135414e829860720b5432e7c2905d0c06418284bc22f10651b268cf86c8a11f03748fb508981f602926b9c6c11ae5310ea0f8c42a0c71bb437a876ca077553ca664fe387aa45dc4d58361046a0fb25d5c32504f22eaa620c6f10dd231043b346db8baa145436d49ad81ea26b27d9cf311e7619a478e4fa98e2e3ea27d7c46b08ce1daa7d4c24d10393e6675282a31e393e4623584670edd38be0008451088a38ba4c0c16f21e122de45b89809f1b14548e74f8b97022cb45398afe85e341249e68fcc85d70bac178808c9ee32d241e48b1e9eaf2e142e98b6a9ea71fdc4b3913920e2257a7a1c10508962b92784c9d5169e2d5c3878c989df71c3c5814e3b8baa2e126b9c6b72b4a333a690c001080a38846d58e3b1a4253ec6b94ef1a3be0aca23ec47d096d0af615e90fa88fb11f4b2d4eef81ba33ba76ec709227d3aae38495890d353aa610883609d470fcc2228430943f287c88b4e998c0a06aa722c8c9086124262e989089c4b12bca924d71835235ae437887110b6302c9bc81389aa3051c08691ea9a870434a3d4d0387463542672c2d3177933866ac8364807f030401f4bc7888e2f1a5d6c14d17591936184864c99b71c347124ccb8e125e1a364c0490d9111ee2f0847a996b0e146654caf843e4dd235fc23f22a1078e10f81e283e71afc0f94acd84662b32338c7110ce10c163bb8304991b1cc48ae407988ce01e2641c8c727c130f63918cda94b71eac52d497581c625d25e3c0e71a050b8607682e0975b038c61e4a718e563382523c09f1a8526963e18d6a928f40247878f531c663eba497c9a52ded248e07480eb1fc51ff67a187fc8faf131482a405d80ba3e323aac0990ea91d2611692128c93248c324465fa0a63a64247903a8c9b47bc93343b19dba0ec22d0d107128e291a163c6e70dde0b1a100c23b0401139677f8efb06423bc20f9c1f31ead12ce01c91d8890f4f3c3ab430d96722bd45928c491619080618682008763323464343af87220fba1c9c1071e290cce7848cb5195d0c2e07080ed1d790a6607180b8815f02bcbe242898452088c7c541d185ea0bcc00c417788e60102081c14d02a63bf2057c1770206063405781770206063c0b281d10b3e56f432f41d1815e05dc081818f022a059409981d11e16166c23384b283a31ed42f686190b2a12cc2408f99125e29c40c240af820605dc0b280af0b3e11ac92f818f0102485c1ab874d0b422eb2091c2ff07d502be0bb8103031a040c0bb811502ca04cc04f87b5031e1fb414c881102464bbc72280af19ca328c6b840af824618fc31d810302ee04540b281330f6a02bc31c879903a20e4c27293b70fbe3914977818f0bea186414441d1813e42243f1412382ee040c08a816502660e4408181770fda1ed414c83af0c3217b40578811022a0594099809f031e1d343f18123053e1e6c18581d10c9a05bc1e38e9b15f20ea459d4123813e0454199823f0f3a49e420087490c9e0ec2057c1030e9a02bc9329259290e43f2057c1770532040c08a816502660e443f687b5075e17b4408811502ca04cc04f87e307b602bc3a487230f3a048c44543af822a4744b92874906610a660818177022a0594099818720d50a2674d9299255e320a0e8c79d075e02ba091c333047e0742081c29926ce) (ReplayFast.packedGroup 6 0x8431283b914ae014c03b8639032643cc29c8e131ade355c5e5831b064e29046e24021802e27d451f8021030e0ee48d78a5700ae014403b801714660002010c3b9235e295c010801f00ee005c3c586f10f2e068c8798c8f12d250748984a3f877200048d78a5700ae014403b8017031228ce8798d891c5634e471b8539237d27d61dc8001080a46ac52b91af00ae014c00b858d0c3638b453243b994ae52b400b8197077246bca1783e30dd2295c03a86fb0c7218fc14a81fb27390ee68d786fb0f32005c0c583b9147e295c4d4819723820654000840514920d049f594a9291e28cc4fa83c11c112eae6b48a6494af295c00b8d1102d22eac07f84670c4a1e2c3c180790fc64d1c2864d11a43e295e00b8bab01fe295a51cca391c292eae7298d7d002e46bc3c58783147e288c3f18a4987c6005a51fc017032e065437d87990c721ba431f829514920d040ff904f147d292637d86e9052a1f7c6f1939c947f1e641a094a9238200042028de51a9636dc6888e09175637d251cc0010c72395c68e90ef1b8d223671787511ace22346c94a37800236dc3228e168ea31d4411882251ba11d4670182231bb912d60008e171a223604228897485f300047068d11140e360200bd2790c7218fc1c48799002e0a7c99c86fb21fa49549384017802e46bc010961324f24d8c3c5878307121f8c675801700021014a478a3705f228fc51c8a332356000420286f90dd212d40238750947349e43c5878307121f8c67584db1c7d0be600b91af146e18ec52480570b1a45a451c4017a4f21e2c3c183890fc646bc23590fd05f2005c72942f98f320d0414f816505f1005e93c878b0f060e243f18ceb21fa1ba48d78001080a1be46c79443096a005c9e4815f018206440924d8fa4f24d8c9d3878b0f060e243f18ceb235e18ec31f863d275e164c0b285cd2fa6330c6c753afa4f21e2c3c183890fc646bc2358bc121f94e9e93c878b0f060e243f191af08d643f42cb8bc0a74b521c0cc93a3a4ca4e7600086391c36397c69190ef1b952b6e233861f27551e4670d8d5f064e372a3a8c1910f21089e3cc8639053e089c68694551f622b6c3a88d209c0b000401e8e049a1309dc13d8d08a733378c8e75389a90e473a9b8c001007a19e48f4c14d281d38168aa8d49829a054c6a44d8f80921e460008dad1c7e372c6af8d8f1c0a08a43c894e4a39f1bec37482930002101431c9370a35f0e2490f4dd3a3d200026e0c6791b810126024948d1ba53706a588dc1012609f48e74d9d9b2636748d78b029b8749940008639271137066e186071b813ec600086391a2236dc7d88e16a72301dc0388506a45719e46cb80e51a0d393e33c91549c5356142e84a5794ae0e52708d4b91a0d378e00084050dd218fc11e92da9b6b19e46d080ed1b2d2996000863914ca103454f4da39c5200026cac001007a20b4a078c0b1b4235ecaa18d069adb364c10f8d949ac7366c0aa8e10844f358c91582271b69052e6b6814a9a63378c7278da28093013c0248d309c6b0004226844f1c694e36a4e94a4a4db0004202926ca713364c6cd8d0721de36aa6f1c15702aa36626b1d22b1bc5052e6d1814b1ac54e066eb821f1b814df62cc84aaa6ef437444583610f8a5c029bac4572b694dc694c8df1160532be37886e926e21da240dc07700ea206a446cd9500c2000401e9479105e223495a8cae9acf359c6cc81491ac5359e0a381531acd4dc6942876ca6df1f1c6ed855d21b94d8617d84fea4cf05240a98f18a373499c8dc535781fa0bfa1b5c36b06c923061b0944f043510be223842f118213ca844d0891ea14d46254945aa68b1dbc9da876c9c5311142278e28a68700c420c533f8ede1cfc365523ba6de17d290bc28f2e5a0a528d9c22505810bae3a182eb27652b7e4ab8adf0fd14386a66948f185d409655792171ce933968128fe497db33945f64e959d2a3a5a812cfe11d7a3f7c8df8f449f431bbc8d94f9589964d2a7bbc23104563e5233bc67724753dbe42f81fc94bb40947d0901114ba43822f9c7c70be53b860a781491dc1322e2b4805719153db67b78f77089e3db27b7c453089a3dba8c7c4672a7931a66348c6527b231aa8b1c45309de463c6094bb18b2616440464baf976a2ec42ea8bae8a3f096428f46738ce61d2a60bc5d322c5304e22985889823304c2ff8c11182d01fe392807ea66f05ac2cd532d8d16580c8858cca916f0f2445b97769d570b4c75551058e5e4412994c7a9138d41de5e083e68fcf1e7c35e8d1f08c61f9a324c7070c911a8e397868b0d451de6125847726521dd43bc90772ea94ca623b91fb2dfa243c3b990f6a64f1c5c87b4537885614da25bc4fb0e3a12da991c7432f3543d639d90f4986f11dc2398c3685071c34169824b05050cde34a8336a1eb1ec42ef90f4a63f312c1d7531b8442081a986c203272d14de29b92e185564b82982d7d912cd4be664e92f1a2061fda977c7a92e0926fe0468bc1137d33ce0fb8cf2a4c7498cb254343959a0d0a1b5d38106d54bb634a930a9a3712142418d1b00654bae80f8f2d0a7e409a974c74305de5442658d1d319621fd2923d24712f54b96a0c87f6a5bb4b2425852d9872a0fba173c74305ce57fa96ac4c1014d4b2637686f50ecd4af63c787e28f0b1e143c687e2a35b08c48d64ce19cf6338234ec7c107aa)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1e0c657818b12c60182113c197009308e402e8021009218fc31e819b1986089c15a86f10f16204c1138001007a396c6d68d5f1cbe348c2e88679029a114429c93a326c649c418d826b27062174a0a91171bbe0d3c6bb42b5a7d64e8a149ce5b1b5a180c7254239804201743c587970f321e0c0c88963047212a42e6423980ba0084024822704721bc437487668473089c31c863f26721be2113c017251e33ac6d48cfa8297258c2e640498042017437886e90092052c3b486f9024a496407d84a922ae49b20a5c0170c7218ec17c86c480c31bec37482930de21e2c4098e5b291e37c45d740498de21ba43b680172076396c71f86051b5900860108227009206540cb83e327d64994675939c809300841138239009206640c78ceb27464d8c9388a6705ca482c6334049847200849f591bb044e33ac0a58ceb0c7e18ec1f482b50ea24faca4791bb1a3238bc02480170de20644254806111ca30bc42c962f004e5384a3a8c31087a4ad211cc021044e33ac9d2878b00421bc41ee8815044e02fc6758d191c5e012402e823923f2066a11ccceb0c7218fc99c86f9047236c41dc8dac844f008400b86f10f321ba4113819507c64fac1a0948f07c212d43b38c2f1cbd12d63cc80170f1618e431d86c504720d8a113c02100ba1e4425a8199031e089c9b1927114ce0bd417280d518cd089e000840500ba00846be8791096a49d40c781990972005c11385990aae4712113d2651b861e6414f888d1c2e3ddc113488d9a622edc6e08e10896b12e49f591bb096901860308e051119239670b8dab1c0637246ae8d8d0cf2352411492a68f23008402e84b9274a1bc437487670df20df49b146f99cbe005c00084050f3218e431d9299068a1e4461444b9802e4a3ca328cfa896b005c37886e914ad052ea54939c817f04042338cec804302fc0ca80bf00ba005c00084050df61ba431f8199052a0084a48808b08d64b6c8e7402187de017405f8199038e00849158639290e0a446868d871a3235546d18dd31a1e052a010c0210dd21bc43b586fb052a18e4a438d0d11da342437486f10ed651944728bde85f34a148bf42918df61ba41488001080a18e46ce40bfa4da005c37886e9017e0be47d7953c85f31bec3748197052a005c31c863b0d8a473c092c7990c7218fc52481fe817f0fbc17c926d00ba005c25a8de324b202fc0c897e7024912d637486fb05224e7437486f10ed212d44728467275112d600b8ba30f320d1431c863b173a1e446158e5e887b19e470243b9a71a000401e8e4e85f31ba402e80170de218e431d86c50eda421c23480830a0e1724171d7110bf1071e00b863b0c721b1465786f10dd245fc3b6405d80ba071c1718ceb0c3e188c2ff863b0c7e066417c8d3107d20ad43a88dad1a32368c0248a3e85f333ac1dc42e380ba188c00b81c705c6188c00b86390c761b140cc938907dd071e0e3805c85c732bc1f741c78c3e49b202ec1c723821bc402e8017000218e4374863b05c64a3c3b38e5f1c7e348c515848f0df10b8e0e386f100ba188400b86fb0c721ba431d93b30d8a0a549cc83ee838f066402e86e90de2005c3cc86390c7e071c99c928f068a1d9c870805d038e18e431f93390f320d1400b928f1c3603e40008405244618842ff86fb04820f740b58c1d20fa012417192cf209d0b8e6e586f10dd21d9c00b8e231abe0c9c9b88c2f1b55071e02e86e90de2184c31085ff002e1e6431c863b27661b1447283ef032235f40e38de3068a005c31d86390d8a378c51941c787de005c31d86390d8a00042028e210dd21bec05f8291024a526c21e81c71aaa32cc9b88dac80bb06f44fa926d031e017417c82e30773521c9d142f99c6a17fc00b86f10c7218ec36292830e9a580411c845f24e2012417c8d3107722b8c0308d6d1b290be600b928308be012431d86390de21b14b00927104721d3471a85ff1a1e01840a58d951ada19e400084051b2a12e40d98db910e2087c6058d0b1afe281c6eb42e387724712113cdc30002101431c8e091ac628dc53684b480bb49b46be818f13ea172c2ff80170c723214688805d1a0e366c6bd8ded1b2e0b8c6cc405d9a621bec37482951b6a38d40d9887118160be402e971f1f6a36540268d0b1b9e26cc6bf405d9a621ba4378876b0df60a546da8e35002e000420286390c7e1e0ca2a81ff00ba34845678d95185e089c1df89f89a23321431c94871a1a361c37486f10ed636d42ff83eb11ca0d34567ce35002e18e40a58d211b2a28ac5674c85802e1bc431c86e90c761db43624ae38002101433c84b91b7246346fb4a578ece43824fac199032227d2524cde3068127d66be85ff13ea292431c863f26721e641a2904f1c35292631c863f267203e471a80170de218ec05f960105ca2b8c3628e23246a4e348b88d2d1b5a28fe000803d0cf2503a4facd7d00420fac4fa8799002e18ec31c86f10dd21db436280211bc60d144728a33802e18ec31c86c5209e28dc5cb49f5817e0d3409248eda382005c00084050c7218ec7048a371c2e1be61d88c84897312e46b681b310ea233c27a93808973000401e806d281e23b427a8da087731be437d8d83016603cc8a980d48043005c37886390dd218ec3b686c511ca51d45d140178df2295c000840500421ba41dc8071235e005c31289f509725e7a4fad1af002e) (ReplayFast.packedGroup 6 0x575a40dc6150b9e171c2e5881b05ee580417388eb0ede0fbc4ea80c3070e1c5438786b918e9206e378881b13a9226e98783cd0dee353c7d091250f4a0bf44b9481b94e2250a374c5cf0dd2206c984929711e6226a285cb47186e253c28590748dff2d2c60086fe9777303461d8c31177505ce4bb8c0f02e52ea65f78beb18622ea2538c71b113527564ea8b41171229c458b49d593aa3132538c3c9262127566748c230a522fea4b9c71b0d721d9a479d04f1e11226e7c58b528dd331043748cc09037382c2fe4759949247948c146f18e2e1c545df46e98722424c1d792a319550be617c85030a02206c96c41cb87925d8c3b9910682e7275464c8c6c8213072c08485c7170a171c2e58b5316c61374401817317bd16162ee8bce839704242e581cb2f8a173c94f8b5a839704242e5870912d65f142e7929f0dd105ce1ea92fe821304242e38b8502e61c2439681090b8e172c0e585852c0625bc4b3892920e21bc45c38b410b9e453c31783c909ae2c5c5ef969b0ea516165a993190f760e240b891fd0fca1a14489879f1701072e0b987090212171c98496030de22e1c2e787a90c5e135c61e41738212171c5c441098b962f0c084817316b633f45a74173a53e173c2f0924f09ae2dac38a84730e5a5bc4907896f12da236449488a10e521d4c3ab809305a208bc59e87a1165214a418183bf11365d8413c8e4910da0cb20b8c3890fd104265e185cb16be17fc4798b4d174a32145d3920f253e5bc4615896f12ce25cc2e7817102e62e6c46c8929214a493c26b87292b2a29c45eb840702122ce41df81cb203e3dac2c2947c83970efc18189ed049a4f9c6458b2307964e5445d8685111220843ac934903ae072a645c7311d550426bf0830906fa29acba2810907a607d4ace4c858f764c641c48b390fd21f941df86850f3e10f2633c4d7249d31061c89093075e1fa409880b09787172c98b9577079a4c941f583e902de090417f8101249e173c2d6891112e22f0c3f94c3d8e5a25bc4b3892920e21d5c88382d1211530ce2e385fc98630f0c4ea4c2fab223a12615c473081a1a544fd93f70b9e5df240dd11b103526ae17b83ee8877147428087c7282215ac21d813d135530a66629158858711ec5b142bfa4160b0c15f4bdf970e2d4c5388b8297af2d7c5d38a7117412f265b18b8508f61bc2000c00126dd09a60008268978b0004a854bb3800240825d7c0011f752eae0008fd895d300047754ae38002376a56ec001278527ce00089f2857f000415f4ad180024462052c00101492b3e0008de8942f000450b49cf8002273a143c001050d26b600089ac954700049bf4a93800234d2274c00109d129b6000914094cb00048624a578002430a524c0012bc502b600080ac856700041594a3f800253e2198c001066128e6000954c946f0004ab04a33800250fa515c001270927e60009098822f000408b49f5800243a2381c0010e051e76000879c9357390c68249778e2e1c545e249638e121cb48908b4f15d22d8249dc311079a45743e383ed06c60d9409e8f588d471eac35148fd827e322a47bc09f03de2a4a157c4c5106e082415748ed92ce41c44b789352d7a44b44ae83c72619239e8818bd691cb1cb46c548b987e610c245bd25b11ed22365d18ce316f1206e1ee87e8902b59e427948138dde1bdc3b3460988ee18223ccc4b917491e5e0158031090625da3c8cd0312c51e2e000925327851e0e47e94628dff1bfc5c34769877e244a3a8cba70aee2df23a4cba7166e2c245bd8b6d260a41fa37fcb5d240a2dea37dcb83059e2c5a33cc7ab0cf11be658e83c9168d1bc65c3932917111ba65a88bb3169d1b1687d867d800203cc77846798e5655fa31fcb5f174e2df4931920e8c7b3d9c5d3463b8d2a5ea231cc6f5090a33c433e454da216594227ac7a90f622dea25ccb5f09ba2dba25ac37d1f7d10f65af891317350086226802087730efc8fb43778e7622da1a2c79b1a050be665e8bc8838f1fbc0e3405d8292017215ac05912750a4e0aa89f0852300ec82d4239a06e07fa113c7b30a99071e2e48c3c829703a43a44125a2ee26aa03dc4491171018638b807a80bb088c1bb4049845238ca010c48f01ce547c47384f4802f391441140019ca60004010801700e601dc2d180012b16005c40d805700aa014c31d8e4b1aee4abc37f8e308043000402b8053002e1e2c3cb85cb0042323c6498baa8043172c00b80011036015c02980770c72184c30a8c412b1600845328c3322be28ac56b4021ab16005c40d805700a618e431d8aa315a22b749f28c3280031e643c1879700421e2c024818f12c606540cc800100ba005c092950d19d6005c3c586f110260184675948724ca38a451c4125809206640924061a8ea0a4c5c840018092065403080490042017400b878b0f2e1bec31c86e9052a0494a8681c70002521c8688d190ace567c9b240018df61ba414a80170c720a446868a391f623424581800119f504963cc87830f2e00843c58049031e258c02e91c10b99000600094b70c064a6a030c199009301840248227024a0f8c15a4125844e0184024802100ba1e2c3cb87990f0633ac8e0818b0295018637d87990c721ba4113829500c2049468683451f6235f482740618f321bec3748227052a18fc31c8611068a005c31d86c50092008402e878b0f2e)) (q (ReplayFast.packedGroup 6 0x26544a749639fd2063c3098f4523a23f9a4a8cfe90126253e0c78f44892306f47b080eb028e17fcbd78ef68917555ca1495130122122c24890f7016d24ee0c88f4491c315cc07595190a72150447097ac922706b450f8ef6920706f47b048f382aa3a1407181ab10e6240c5068fe12202055474280e3035621cc4818a0d1fc221c4605886f10b60a4c6b581fd08ae12240058fed22260e5c05b48e1a4c23f8244dca8f10dd224e0b586130fbe570a379c489091e4d6c7ef43cf9dee00e47f380e3036621c4a3597ad181621447c994a10012002c1e780b91fda12249ad46c381c6037474286c1a6ce3af2358c61508c226b2285c3231fb50d266f9815502a6051c0a68fe71faa3c7c77b81132b3e0d441a48a5f0aa21e7225bc1911fd112c68f0910f23c23d7a091c1231e490be612582d3191903162c681710d82031436181b7018a1ac42c682f90a1618c217cc0c50b1a011417c40c58d0a382c2c680450de6284c2e789af138627ec4e84045a48612c402284fb0e3a165c25b87a3018a35ca25bc4b1008a1b0c25b80c517ed12de25b84b1008a1b0c360859701de163427d85fd136e015c19944b78f6a5c3a258c0450d6e172c5254045808a5d0c1f083e32e9d011627d85cb0c62224c38e9743259212dc03a84b1004a587c022828b00463aec0fc4893ae8613ec2e586310b2e16545e0406580ca06aa446c39d1b4d206e04c81748f2b0a94999477d8e8e19d23bcc3c113f91db680e90270c0a3daa3a4d0d315391cc68038cfa8a4f387c29346919c9a2b72213c4270d224d0237fc09f1a9e4c3a379c05321211bc623b8f8c89ef1e3c3ca878707aa0e2447084f7147e37f21c5c391013e238498c838b07021b045e086fc8a371ecc28d46e98f7213a22a5c0dd01d613421a1c54b0f820f542d5927706120df4acf83428dab1ea4aec426184c2250c8f28a6c8c7f34145e0876c8a3710ac31a851b08ee254484a877d11be4b8485445df8b22164c83b443d8d1648ba1b2c37d26ed0b1e42594be857741fc1e1932a83971cbc49f416d813e1ee41c892c50fc6164c66741238a8214fc7fe40c381021f1c0e5812301860bec17b82fd02e6172c2e3816d0c2a140488d8d050de6457449d813d0ad61e6c1b283c7209e177ca4c82ba82db020406181730b8e172c17b8123039618bc44d85cf02da4ffcba08efb0de623cc4ea41738b16163c5e040c38186140c280915d07dd030e06187a10b8e172c0918081039618bc44d85cf02da1cfcb0088f30de1030e0918081039615cc30f858b0ede3e8434285cb0b8e1bcc98780c3209e0b1c5d38b4d17122dbc21e8b0b167205cc80183030a2a4ffc6138eb4858f413c16382ba8bbf2d344bb894e8187580447583ef01864572163c7a925c90aee5c38b6d16422d2c2f086d48247461c1778385070e34144a182c70ede4dcc0b6862e810f542480a408181025c44be28613021102060e586e90212020404382bb079a55dc98b81228577072c37481090576187c30985c70b960b0c82b90270f3247f44b185de86af567c0cd42bb810e020430f86130b8e172c98087a1070212d41e383d305a20bfc1ab95d3024e4a9416182bb0c7e0ccc27a8bc92e1a31a2374c5c703961ba437f86150a061404161915d0de60fa48bf83ef078e419417b87488de31bc44ea46ff8dd2171c2fe862e8de71e841c08bc0858f0bbc4a183d304320b1a374c5c70b96072c2ff86130c3e0204379818f03221cc423c84b505ee1de43a68db3209e591c16186e88de7187c37980810c261d342e385cb0bfe4c9440d812702ca066423c95d30b3e0bdc23582c301aa1ba4827809f26020e841e38efb0dfe4c4431f481ba64a11e425a82f7209e0b0c8134779879a4c3c87c83e90dde54b43b346f3a30e0bbc3794731a47a38e48c386f3aa5a1dba2efc88d170911e63b7952d07dd072e2ef81090c2616342ca85972f8a0e2440d85cb0b8e4c240e58b4d0bbe04242ca85970c265f141c4881b0b96171c984858d03962e943848b2317122d7c5be873104a211cc379894f16720f1c1df830307da48fc89582d1161625b423c92bb0ef22e6a379c38910362c8c98f92f7161607541e086f32005072e489960312ce41c44498b3f2c06259c838889312de1c245b88b51162a11cc0e54913812e2e145bc8b1f21ea2d6a449c5a90f622c5c88383c91681206e17490c88ef33b145d046f391260a02374cec31d16406c8088021812200822efc50b0d62177c0b84637a72e391c97b447b8f0e0d8a161d58108f60b0a285c50b0bbf165c2ca861f178237643b8447bab0211ec2ef8b608a175c440b6838902e245fc927416d8c2a173c08485c70b9630cc3e386e91136142c04f830906fa4c043d0816d1356461c1e382fd1116299c7238367146e1bac379876712e61a1477d86370a2a1de4945929f16bd1de65d38b6d16422c2439c87788c6f3bec40d8b41262231e45ed863719bd206e63b8c4d17b2337431bc3c11225142e08486151866172c2e386e91136173c40d88f305ee30fcb0082e718de23ac3b783c707de0754061868506da0e1c35c850b0e2a1c3c60a8c8718ca4be4644450b8a2a142c9458637129f2c8caeb8b388c6f14549458c428a17306431b850b18bd18de31b8b2091e714540b9928b17761b545d489430e3623ca36ac51525160f2459b81e50daa) (q (ReplayFast.packedGroup 6 0x3a1404983892de6168c7ef84671fca42e4a8f9369111901966b082931fca08f474280e3026e3d141a480a91fd2063c77b85211e3e01942da8feb0c0a06ac48981810b9221c41e38b4316aa21441d38a1a80cb35847f485211e3e01947f381371e8a063c77b816b05263f9411e8e8501c60d24054831f0c0a06ac67d889b1f2216445c780af0ba10c7e6b08fe90a423c7c0328fe7026e3d140c78ef702d608f474280e3069202a47f5846d063e0f3c05781ab19f6164444d446d9ac2148478f81371e8a063c77b823d1d0a038c1a480a90bee14e447543cf9ac2148478f80651fce0a4c7f2823d1d0a038c1a4831f09ce02bc29c8d70863f0a4c6b08fe900ca3f9c7f588930ede3fb42908f1f026e3d140c78ef71fb637bc5c285150b5a24341e785390aa62f2c7f096e1063e2e743338952879f02a42fa4293826e3d140328fe7079e3c7c0af82931fd2063c77b823d1d0a038c1a48e0f10e221cc60588a72aae3af4379852111021f247ea821d06f10f3e09b8f451fd2063c77b823d1d0a038c14ed5871c1d0a4e09b8f45052656c475e4293847a3a1409b8f4500ca3f9c1a4809105263c7ca7a811b25a23fac7f084cb1ab50a4e11e8e85091201947f381371e8a3fa40c78ef701c60d2405481052f8614e48f5423d9fd224ec09bc16f00ca3f9c0548137079e05ac11e85990b4614e49b3881a847b0f3c2908f1f021a012c0328fe702d604dc361834901521f7c7f6846d0d064cdc29c951902722184425829d1f2608f40778ebd2f0652cc9ae85a512120a4c7f54683826e0f3c36080651fce11747f084671fca148478f86c306921304a99452180ca3f9c6f985210de50f3e09b8fe903323bdc7ea86c30d063f6a09bcdf300ca3f9c3ec84b71e3e04347428349079e04da3ecc16f034e066a379c0651fce057c0548cfb0b465f9c233939a8a431f643ee86910aa22a8a25bc1652b3e044ca2a90df0aa22b8a1e7c85b079d0ebe23389ac852701947f380a9293e566c7f040659fd20ebc77b84b71e8a358414980650d863f6c0d380a91be61bcc5c8805b0a5a066c18d83271fbe3e4c29084af08423f943cf88e1139e3c7a379c4b7075e069c3038fe50de614840cd46f3875e5eaa25bc4b71ac20ebc0d381a510ca1bcc7f24865875e3bdc05486070a5a244c7ef834d11e63c7a379c0650b6a0ebc2b980a92f5a128c2e643af875e1bcc7a243af9fd20a4c3618fdb0692069c054886d1722066474283af10c921b60d3819910da0fbc7428913069a0cd478f8397021a525441e85751edd21b60cc8e850d863f6c1a4886582de069c0d4887118165254135839707de414c9e0904e8de7063c7f443cf90de438a149c0a9123d019603285391fd614fc78f959f0a763f843018573034e0a4c74289031e8a2fc41f742939fd6019429c853b1fc214fc78f959f0ae65eb47128fe880cb3fac30180a900ca3f8422486c3052501962b98feb0c0602a45b98fe9069201944328f1f0abe21b477b86f31e8a06447428fdb12260d347ea8323079d1bce2b980a916e60d2403288651e3e157c43689031d0a5eb4379952492070d249de84892a4a5eb2436c0a91be6063c4ee89f9178a3f6c7a2903f168521964a7886c80cb219442d890710de0194a5348eba6062552436c9551ded215e0a3934c9037119c231845d19c91bce25781992f591966027803d088a503a290c0a9224d11b67f680a908aa11447f291271fbd0dee40d846d1fca0ef477b837b02a2053c7f38fd508ce19621bdc3bd08da3f941bd8fd50a4219662368fe501fe014c8ae437b877a11b47f2837b0a43119c23097ac86f7056c029846d1fca03fc0468f450a42215c45583bd1dee0dec7f380492b723e4c11f8fec8a171ee43f2907312ad0dee0ad805308da3f9407f808d043a3d14290885711560ef477b80a90b461f24285837a8a430ef477b8a811fb511b623683bd1dee069c4938fd51fb6206c7a28a8110ae22ac379446d90363d147ed8fdd073a0f9c1de8ef709ae056c0298df3096a4c941a78389037245744368521164a0c9c7c9865911d611b44e748eb81522d0c7f594ff122e2d32236d4e12abe11b232ccfb91fba3af416282ab161d11b6236802901a511b642091a70cb211b2436cf451fba0e740548b4316962cfc2bc85991fcd206e0c58fe88de7053c1b6832307ce0dcc1ac91b889230a3c475925120a10ef60ca8fe881533fa4054890284eb08c416040a989223c7c02985ff1bde069c1a483bd1e8a046c0c8818f1d0a3bdc7ed80e3035621c460580a91d7a2eb478280912aae02dc6308471072e09d489988d510363f9c08486f30c2a21b2379cfe50de61dba40dc6130c3e4b4419940a9877a3d142e384911e3e02a4be7931701ad0ef61a485ff077a51f474286c1069217fc1de947d1d0a066477b81071fb6124478f80dd0132016c0d5832310de3f544338175073a0d347ee43bd89223c7c1de8ef70f4251521dec5cb04d6206c1a485ff077a016a40dc0e301ba3a149ac8ebc877b041c13581ab10de219c4a88e8526b23f6c75e83bd10352546093816f034e59c2489c1a707d512460de8fe909223f9430f8fe70c2a3fac29f8f610bfe244c4a7c18f033230bc7a2449189223fa40cc8e85092206f47b080eb028e3fa42ff81ab10de21c442d8c0b12a2547c05c8fdf091254947f089631fd6) (ReplayFast.packedGroup 6 0xf04912896720e225b438b824d19f61eec0fc83d3216e2e4c40e81e7165e49dcab584b50432567c5c68a930c6a1ebc8b08b7f0b4e254a0f3c177168609341e08717103a05bc912896d114225bc448892b03d627240f38b8b03be4b9c985908319520cb4118840b0965079e4b3907112da33ec0fc90b71726272c3cf957d2b8e2e345c791612576079c2e78b73068a1ba20fcc1f907aa07e467d821f0f6a2c640bb8b43139647345c787092bae2cbc04f92cb07221f8c8358a2307cd087e58c821f171a1cdc67d81f90f6a05dc5a183c7239a2e3c1c492d70e12173c27b8b65284e0d8c09a82030c6e2cbc1df8c9916fe17c45b985130856089a10fc1f919f61d1434981f9163233ec0bb8b43043e2d5438a95d7165e027c907896f12ce0a445808cf3171618cca388b64843f2c640bb8b431396087c597827b12de400c5808cf5250e2e2a13dcb1903f2087c597809f19f605dc5a189cb12560a445808cf504f62e2c5bf86330e1e32b45b242918e8a1ed438b82f90cc62e3a13dc9cb19ea31fc5c5840506be1c3c8d18646843f05dc63e8b4283f305dc5a18b1917260f240fc8c7d165d07e65c98b1902ee30240bb8b43079207e45c58cfb0722027c39d928712da259c4789071096a4bdc403812703aa1dd43d897a90a622dcc10ac6850ae658d20fcccfb19e637ec5c6967d171d079e5bf817716861c244e58b930e5a4f44294896f12ce2c64494907107a642cc5b981bb171a5bdc8b041bb8f8e45ac10c90690e8e08541318437134a356409f8ffa82ef079c5c9817703762e3a0bbd32503022dfc0b781f902ee2d54b8b8b012dee43c20bbc71502ed07e60fc8b2f078655dc58041f999f6272c1c541e799f60f4487c95e483771ffc9928a4502de2dfcb7b8edc817b1174309859c80d70c9c44e405d8caa0fec5d7401f9d8e0174757801f032e3b5a00fc05d1d5e007c0ca8ed6803f399c02e8eaf003e3afc02a8eb700a63a9401180751d4205140dd8eb300d602f40fc8a4104d609ec10f40bd80a63a9402a8eb71d4206ec759805d1d5e007c75f8023004a01d403b831b1436215441f81e703f6106c1358489017a09ee072829083cf3a840298ea50636286c42a80551d6e06ec759801f1d7e051402e8eaf00ae3b3c02c86551db608942258aa9052101ae733805d1d5e007c75f806b0636079c13d829187c60192035c0531d4a015475b81bb1d6601ac52041e79d96014c7528e671436213c42a88c9107e12c456a862500ae3b3c222801f1d7e015475b829119463b6c29c8669117106ee13e8d9e80d73b2c0298ea500ba3abc00f8ebf004601d403b864103ce3acc0fc852d1dae3b4ca9e87df1a3d017602b8ecf00aa3adc0298ea5004601d40d3814700ba06ec75981f9148209ac320830b1cce2abc9ee8ea1034a087c76583f3063e0894110806b1db60194244848f1da20a4c3b2861f1da50c7e02b8ecf1d96111413580531d4a051c00f8ebf00e601dc02c8dcd091e14b47688ed30522187c68f85a2843f015c76780551d6e016432a8edb044a112c6e68489043d0c2e02e81bb1d6601d401181f900aa3adc063828b00ca0884074834900a63a940a380571d9e016401c821f1d9611148aa421f804a01dc20c41bb80ba014c752814700ae3b3c02a8eb700e601d401d821f06163b2c18f93dd1d42367c11e826b10aa06ec2788ed0863f015475b805d00a63a94733827d1b3e0d22185c0551d6e087c01d80531d4a051c02b8ecf00b211141858e67155e09f44168d9f18163a8476b9495031e3a9a185c30b1d4201749ee430b80aa3adc10f803b00a63a940a380571d9e01cc038807500ee367c11e826b10aa39cc2788ed109523b5a02ec01f06fa3afa00fc0531d4a007c02e830b17963a82185c05d003e01540298eb704463a940a4830b032606347578ea717ea350a02ec36d004601d418d805d1d6607e418f828b1d8e0c8c750819307dd0c7e1858ea106463b1a185ce67003e014c752814906163abc0c38ec71d4e30b4086813910ba302c43489b3111a01941f08ec88617007c0298ea5155e0b7202ec3211d8d007e0298ea500ae3b3c2a08ed30a72324c18f805d0636014c1b68055004a1f243dd836727ba1e1c75087e3064a007c759938b1d95017618f80531d4a015c76785411da614e47688c9300ae3b3c223805300aa0db41b08ea51d6e088c0a480590f921eec02e836711520c244c3830b1065007e768805300aa0db41b08ea500ae3b3c75b82230292016401e801f00ba22a4aa8830b89e20c2c1f08eae803f00f402b8ecf1da2111c0298ea506da01541b38eb70446052400f802500b23b1c1908eb321d619348f0830b0516399a1a4d3dd1d410c7e02b8ecf00a63a942a08ed300ee01cc29c854528623b62149c21f1d6614b47658ed709464d6a148c52d1da63b5c0b587df0c3e570a11ec3271435079e13e832703cd08ae2ff83f3007a013c115806d11a622fcb5b84e709b60a44a8d87c90a72166209bc04d246102a64ee819a80cb01947b0837b1e3e02a47f3823d0a823f8429c813724c25eb211ec1371dee01947b0837b1e3e255442e8fe910a221a40c581971e8a3f6c74280931502223485c8fd4826f01941de8f6081533fa40328f61032a3bdc7ed80a91faa0dec78f8323265d02a67f480651ec205a41bd8f1f0152062c0cb8f451fb6)))) (q (q (ReplayFast.packedGroup 6 0x6600c80530f7a01d49714019ae221ef400d84d700e201d403b850900320f5453b80cd05fe48542e785ed136e27644e189e713c218244de40cd8b9606f406381a100e601dc10597c50bda074200cd7c500ee006c03885090b9606f42f687ed003601cc038807500ee0fac40883d107ae006413481a08047006c038807707f6008c28385c9094603344e1807100ee1434370874105da173c0fd89b700e201dc28686e12dbe24444b8928713a107ee5418aab12c22af2066c071003601dc283850d004617249a887bd09ae01cc67d85a3019a07ec038801b00ee141c2448051003e135c1e7890926d63a5a0fdc05715662a6c53f85751a81033603980770b46015c02987bf27fa15b42e78511138603342908a91123a4822066d1fb2272246c90489e681970f54ac9402382ee1ef400d80230196328c82e8583079e1ed402b904920ba112402a8fcd154219a433582f10c6a2624028801f00e2011c03b850d14f64b0c3a691dd0992019454f851f01be0a8c11082df0e1e5ea4136896e81971ef426b807100ee298c3df850d2296173c4e1805700aa487448e89b713b248244b082f113ce1adc4e84061a722006a011c5390aea328c82e401b804627844db801b04e2173c028801f00e601c402b807500ee0184a7e80cb01c20aac4cc84f11cf641a44f3836d13b21a2c9a940cb80e601d40388077003653f40fd806104e2173c028801f0046015c1e3890b12fa24a413b82e702920334032914507a60f341f082ff135e266492b826b253a031c0658cef21ce0064738427780e601d40388077003653f413885cf078e242c4be8929130607ec0308051003e015c02383df07ba495c0328727028e088415182db22aa1c34270848d1cc9006e4db80230036015c028801f07aa0382138c9b700ae0144199420b8f820f6c1d9401b8f7a015c028807500ee4bf410587c90d9a006c5148a270d16007c82690590982287200dc0750f7a01dc10587c90d9a01444f0801b003e0aac030420b878e13c44f3401b8f7a006c3458a8a80370f1c02a80510035008e01189b683f7014400f805700a6082a011c02303f5082ebe58f3083f70184028801f00ae038415581e388da2662070d02d098240aa011c02300ae01442e784f680c3014400f805700aa3f1c2608fc88047008c039807100ea01dc1ea94fc8047106c1e38061121625f44bc84ff04ee14b4413892b078e01d403b802301c20ef436540e1904e1ce4028801f00ae0154732867f13a62b2431991d30e1e311c07090431f9213244a082a7144e57dc1ec84b081c3014400f805700aa011c02980e1098212f47988fc712820524153820a804724d4028801f00ae0154023805300ea01dc332842724421b2c7d98149065e262c28d85452086038425e91b5105e20f44248883004607ec658402380a2007c02b904301c201547e3876f0c6a008c13581e31bfe4ce42458e9283f7015c02a802300ea3bec0fd8b032cca09c46ff4545898219a47e4451b8a364d02197c689065e146e260905884ef0f1c4858979104e25f4495873900a2007c02b805505ce146c56b91d30a8a2b8433f873f0d0a58041ee95f5141e09dc032454580ea01dc33286cb11b9146e28d87d089ff4ffc4ec841b09fe279a296c41b13cd13fe1e3890b12fa24d4213852d09fe014400f80cb24420db41e3805700aa014c2a2868512ca4d042608f33188a0b741f092568a8b014400f80cb00ae015402380530ede3ecc1f0814924ae260c8aa452d8e72014400f80570fa20b9c28dc68511b913fe38d894313310b9e80084c11ffd0186028801f078e2a4498e8979104e4a1c54393ff151613fc4c9806113fe0b9c50e82a305ee0192030c733078e01841e68a5289ff4ffc5458979104e015c02a8685241e0bc453085c90a41106e02b8051083613de19989b68837015c0ed87ff078e13dc022851b12f2106c29087ff008a106c02b81db078e146c4bc8827223e01cc038807500ee4a1cb8491932fae13fa290d21d14fd13de02b81db078e146c4bf882912f2209c3ff84f7018a14842fe451f80ae147a290c0c500ae076c1e3851b12f2209c01280770b8e1064370851fa50e412454f9199159113de3ff85f9078e4a1c2fd805703b61ffc0128077142610642b986e109ee29bc8408a868a3745844858a8a89ff209c90e92d3140513de5628abf24ba44ba1d9c311076513c61c48e7a89634ac4505446d80aa01444e244319412168a20dc5c912d10fee039807100ea01dca7e43cf923e15d455243bd80ae015439f95c4874f1cbcbb943918f52502c8a7437b813e0c3c3ce425d8e4a1c0c12e851e869317b42df85bd0dea1e349f9431f8e82295a185c72f08e2137426842a98e2a1ce42ed920f12de259c46c88e320e2428c3f5890b100a34a4154877322650be6128851a80ff4a7463f8461018e4e848f88a5100fd0a4e1288be6852304243144013889619a4009843084f70d744f9959e844f15cc28e85eb280e0a4411386850f522a4c13d42918f8e323a13dd41b25ca1c54bb5422782e6163c2c587712ea2187c8d2421f8be202ba0fcc6911efd079e3dc81f32fae47742c984fe82ef33ec1c481f907a605dc58082e507cd05de67d838903f20f4c85b8b9302ee2d0c1e08717244a079c3bd830106064d7c5978219096a2e3409388ed0ae61ff20f3c1771686) (ReplayFast.packedGroup 6 0x44aa2c9c3bf2161130e5af81750c6611cc388893f081a40649908a892faa3eac49684570a7a236c24980e70e9e130c40a459196722d7c2c88a73194a2f822c8cb0b16be06f459c81df1a5e2a14496816f11b623d4338417596be2ce48be88c712da41fc8be892d11ea31c40948a8d124a44e4b13809308e6234407394931072219c3b481748aa714542068c7102a214ba2a2c52d1701150e2968e3b19a514b62ea81768a4342dc29045278d121a2c62c452196962cf42a1852d0a42149c67d45438a862d02290c5790a41150e29691090bba2cf2296d20d167d149e2f692148a43175c903451f8bb2309228dc3030aee144c31a87b311f114363bf95688a1317442cc89eb20bd096612c962c89ff48442974487ac7e068223ed4b5120101fe3a6807e88134334723829687230c2404f959f15ba0d441a0437f86fe07c4445409d8f8e2b8a00ac09d04a2093c00a408b81164e8423e4365810218c2102c37d24ee0d843e3959e81ef1ebc1e4970512fa24a449a87090a521a2c33c968f2c520e44517820505ae112474f4083836a03da01ac0350e7e10240418486806b1cfc2808034866f1c1c34a872d0f520c245358a5903aa541419b86010c91099604f87f1261e4c941e6848d070209943c58364839317640e4933d22c113de3e09276841f1cfc35a820f258113c60fb934489c3051c860813a8917122c90d930902b625141c483cd2aee06e498b83e721a63d62245d30924360e241e68311076a568c24583950fd113260af832a897b1cec66c44b1a99647d43ab437b84a20ee208bc1172da1006600c837a84bb006412e407f803201fa148c019052106ee00c81ba83cf00640f344ab8032149a246c0190dfd0e2e00c838a81870064061448b8032177a0b6c01902d90bae00c82ea82e700640b9443b803210ea084c0190211121e00c863e88db0064614408180320202218c0190f21109e00c8796817f006405f442580324d8220ec01926f9106e00c8bb0881300644df43fb80321ae21edc0192e350f6600c84aa87af00648ae434580320d121e7c0192c110ef600c8fd280fb006403e41b7803206da1ddc0190df90ece00c8cbc872b006470f434980320eea197c0190b650cae00c8aba861f0064a9842f18032288a03cc01900f10bb600c899c85d3006445942e78032102216fc01914a10b6e00c8824858b00646b2427780323562138c019146909b600c832a84d300646a7422780323512110c0191a55082e00c8d2683f7006468941f7803234120f1c01919e9076e00c830e83a3006467641c78032071a07bc01901ed043e00c8ccc819b006466440b1803202c2046c019223901ce00c82e880e3006462540618032301a02bc01917ed015600c8bb880a700644a5405180322f02023c01915dd00ce00c90d6804b006401940238032023200fc0190729006e79a8f190c0e3cca00cc01f0032006c23640198032278200dc3d3003d006600f801900e61ec4030801b09ae0154028870900460b441e982c480471cb4243401f936e008c00d804709f626bc38a8053003e018400c931113cd007e00f8047004a00643ff85fd03c629144d44053808e0064039805703b6014cba983c709e1014e23880190e7201cc030801b09ae25f44718052803f008c00d804709f601cc030801909ae015c00f81db09e20f1c0388a1d1432289c39c975308e210ac9f6407180ae076c011801b09f6006403987b100c21cec406897d11c626dc4d7807300c2006c26b847100a7133421589d8803f018402a805100a6007c7e782ab1331014e4f3801900e61ec40308023037a015c0288053263a007c0fd8f871e72412c72c897b01ba3e3c2b98543123221bc3e9895310b6043c55c404793c2006403987b100c2008c00d84d700ae0144029872d0e1245344be89290eae1d4c117801f01be01c450e8985008e18645f28f3920963e3c0a382c110e9011e0398023037a17fc02b804700a64914066940f084a3802066c14702aa3cd2038c051003e01cc03080230036015c02a80531f320a8c7e78fc70c3215047e54061804a0742011c025003201c40bb80cd00e607dc00c817700e2018400d802309ae2acc8b0897f1052427a0fbc07300321ec4bda817680e301c40bb40778e0e22b2038c02500321ffc65180710bb217ec0fd407180c2006c01180250032135c038805100a601dc55087af0a0e29ec2e485db003e49cc3068f3701ba0b72030c06100321ffc01285fa80c333ec00c80730bb20182039c025137901860128cfb079e01cc00d950320bd00960fb801b00c2014c01280570ad2187c502801883ef018402980250036015c2b495af003201c403b9687280e26a44f382270a11018602b8053004a15a40398077086205dc00d807100ee143400c806103ee247448d911f20e24584105873f13dd082e559895f151507de00d801900c2015c02980250ad215ccbb440618baa270a012c01b00e201dc105850d0416018411080190ffe17e40b785cf0032009403b81811352078c86788b113220efc17b80c718fe0a3c4d081f70839078e00c83c70792078a030c20b00c1088610580190ffe01849e585f8841717ac4db89c30032006c89189af09f633f44f041fb80ae014c82f8c4f2095074668b8018819b17642ea8a9a804701c402b807703b6143200cc02300320fea03ac5c70691)) (q (ReplayFast.packedGroup 6 0x4d9c1ab405b80b6405401d82a305674984acf96f48547016c80a80a78076057ca84802f0281016e1518ff5014e53d47a594db1e023dac0a6803902be013c2cb805b035647244378873233e45d4a799029203a11ac11f8447293e008c9558ec701e63f6a151c0a729b63c047b5814d007200ec2cb81ab10ea54b481491b3048b0d3c7e0415d81323dac7fa8153211e4ccc3ca84c105563f6c80e82451f81029e01d959f203e11247b5804f0b2e029c1a69023007605dc1a881090b8e35342fe40a79e0200e47b5901f02aa5bd4a0780439fea08a4200403b9ed6165c2ab85610ac6407c80a804f089200ec780803900863fd40ae8e8d054628847ed902305663fd47808039009e407c7b596f524be33ec08486150e9a066c80e92191d8e13048cd80a7080310047d142b39c3a1224b7a84a3095a127c80e8bc71d8e0acc87d42a3a03e11240278f6b02aa17fc8f69023054616442cec4a32de90a8e81191ed1c3a0a8c35896f48b233fd478080390eca04048149499046220bc46196f52dca462c320874d0d510576021803b0aae158480a856302ba17fc8f691272de905767fa8f010072407c224804f1ed628847ed90232dea12bc92f8ff51ed633ec08486150e9a40747df93671f063b1c96a8fa2808705740218f4b065b06448114043808605742ab901f1ed605541a6834f26ce403c7e08ec705562562021c15d0076155c80f8f6b02aa47b49b390231d8e06447a58099008601943ca834d201d010e02196f482bb3a342ab8e1d139e0cb48f680a902ba00ec78080390aae407c2b0901508923dac0aa8597069a56c4807834f1d8e3f0404894ef0f2a21247ed8137016240a2196cf6b0aae407c01d81a51d1a05540cd834d02361644807834f1d8e0cb47e045918b6a5f3498b90fb07d500ee2b1855d1ed6165c70e811300760cc42c8403b9c3a00ec7d18baf28a9165e07180dd2f8e3a322c8cff50aae407c2b090150892013c2c48fa71ed516260ac81131c3a088c11882291f8240a47d18a15142d0a8e7638f6b1fea024405a8065045a054c07481a9266621c443982a31816229c7e080b704d60e5ca29831b06e513f62278457089213f48099029202a128c68095830eca476c2824553821218aa023c0472d7110067fa8e1d044608b41188fc11fb61004814454d832a408a29ec18b1e9514d6ab88ec689ff0a34327861089fb1124227901507ee404a15bc4fd05e2407c07e8a15047638740b08113022a046460280b11e5a3d2c9f19015203a0adc2a091bf1d8d13f617884052de90a8602683e307be01941cb82a1201d130e1c69797053d12ce24486be894f302c49c447d9d76515202ac23b00a911ce233862521e510069c5802f15a1090606e8f9480870904021432d85563c12021c4610202010a046c24301190176232888b00ba08fc32a87bb2a690ca63a68108864b0a1c1388400861f03ac74c426588ce4e1a122c2350655073e23182f12b5a3a0c11f8031039e0c3c75694f083bf2ecc282920b094e19f20dbd2b904c901a6385854d241d001607584bf0009018608690bc801b012c114832522b6286c0348855001a57b202bc057021201820bac7e30fca08fc2cb81b700e20fba022c1010c6101060ba81df0b96010427d86410b4a06f4318962106525d0c022824507dd0ca62e584fb037a18c4b9d81730bf904ae09585830a61077e5b785a5125e2582022c4fb008a4cfcbcd404188e62c2c59c83c306520cb402084fd08fa077c2618f9f0966062c99244c38786190426144fd97da3172261c5a503fe4f04497898089670f0c16881df0c820fbca168fa288fb01041688b391616077c0ba86410b9606f41f7942d1f3d010659c8b0b0e260cb419483c320fe25bc44891cb04921b8c1258041161e05bc8ac4473865255dc5a6432d96720ca40ba832d18ba4adc5de8ad90d0a1a1c9ca8b46865b55dc59c914302de11cc5f4832d179911ce0b7870f078641fc56c804112de1a1423b892b197640e49ca8cb6865b505cb214025827e0092194c329065a30d45da824d0e0e0e643198c0f0ff6259c60f81cb88ee072a196cba506520e646078b0b0e0e1fec56c81dd12de1a143438ae711224e544478a2c865305d43198b39174a1c1c1df87fb256e25bc5918cad16dd077638387fb12da22844b7889112560c0c0ef824d15b20ca49768ca9065a1a5c34c84b282eb164459c851516be05d423e962702de0c4491b417596be13f45af8b390a2a05d423e962702de42ec20685350a5e11cc46b88d9118e25bc0ee932088e710343888473092619c430081bd18a911f6206890f121a244449588f112e24c8429a81dd864e44aa0bac175167211f432181dd12ce4f420eecb3902ea11f45af91390c8a0c0c3198515217620d40ee853d0985077659c817508fa2d7c28a864503ba130e27f852e83bb2ce40ba830308fa190c3228b5f227242ec3198515106a11cc3e581dd092623644b7859c83bb05d422b8b3908fa077401d84c30aa613fe478896d0b39130e300858911fe21ec2f484df09ba55745758ac3154e0314578447d96be169c26186e30dae2ce4181859104d611f40ba410b8216041c2d8447d8c6614542069019150a4c8454497d5106a13fc496853d0f96236c47a84930aa6039c23e8c128987145459c83030c66169c26188348b4f164c59c459d877e) (q (ReplayFast.packedGroup 6 0x23244678433085a0fc4a608005203901e698c9454801f016c7b5803b204e38740438079203e180c00790150aca157c06781eb2dea51545c88113013e0cc43f240fb823e544c76340cf801e40542af85650076409c02d8f6b00f2407c30180870a72047c70e80cf091203ec80e84a5094606840d2811b19f60cc428540fb82aa03ac0f59162819f003ca929014801f016c7b58079203e055401d90270c06021c29c811f0892529c47f89011192302c53e842d20260fc400780cf203a118420c8f6b0912129414c8e8c819f14e408f8079203e112402d8f6b02aa021c01d90270c06529c47f88c9086610b41f88a7d20262414467800581d6001427984ef0d1e1224b1c902880f338742a8808702be016c7b5803b204e033c302901d08ce168c08e8ff5096e1f242ad8559202a027403c87db2052052c7ed84c902023d64a28823b1f8247243348b3280f31f240af805b1ed601e4069c14b00c9033e0bb808780b63dac0438f01029a00ec067862f0ab2405480e85ff0a72111c08f805b1ed600ec813830f10f221bc24488c92aaa546c80983f12c8d021e067803b00b6021c31740cf8bfe016c7b5803b0b2e033c80f862b021205543e3813d190214040fb927d043a404c01e844f2dea034c02c940e819f14e470e85590b16187c80a84b702ba016c7b58e1d096e3c040a6815f0c3e165c2ff811f035656c40d2886f10e221d476380fb1192467c428883b019e008c53e844b0016404c814812d156e0bb48e4411f856e016c159811f041e054401d862b02121f1c640850124fa5bd215bc11f0566083c0a8803b204e156430f901509963b1c9b395b103450ace107815100b600ec813901d0c5e12fc2ac9014841f054402d803b204e0a8c98a820f005e4074a8484bf20290a8e31581090b8e0b0c11fc7c12295083e08f805b02a2539c30f819e82bb016c0cf415182a2047c02d8f6b0076409c0bb86050c064074811901f08ce4d44a73819a82a3016c7b5803b204e054480f860302ed054601d90271c3a156480a84bf099640741d78ec6814f03ac053411f80b63dac01d90271c3a047c30184b7203d047e70e959f0076409c08f901d01a63b1c26590150abe0aaa069d59f02b2016c7b580f526ce56c490580d31d1a068401580e3298205dc809861f0212407c0fb820f02aa0874ac186592029047eacf853900b63dac01d902709ae03ac25f90150ab2407c31780a782aa114c4f8405b8a9a06f402d815d0076047c0a880a71e95054680f8f0102a214e480e8453204e1804a53890110a2302cb4090230636065cb7a8cfb1d1a142c3dc80e7126e0f8ca498489072e49f421086570cb50576811819500b603fc0ae81df07ad057602d901f204606547808151032e461474680a71e963fd40248fa302ba33fc0efc4612de905767fa901f046608ec11f8fc100ca40a4a4c804d01ca115c900411f837a016c80f803b204e047c80e860102ed047e836811f2b3e568c02d803b204e03fcbe285d10b7a055eb7a814188c24e3a02dc1bd00b5036e0cb8e8c80b7016c01d902701b60624be2819721ca24ba06dc0871e02016c2ac9015009e3a3401b9023014e3d2c06d901d08ce33fc1c2821d1fea053c0248fa3047608fc032902901ca112c87587c9231d036e0538f4b1d1a024c02d8559202a14e401d9027097e036c8098a7d1086547a06dc15b00b615442ac90151d1a021c7808447009e3874b7987c901b604763ee8aa281b7039c01b8ff500864762043ce1d096d016e0ad81412b463d2c0ad803b204e387401381131e02016c1c895271d1a00bc76380db2a26132c04340db9d1a3b1c06d8059005a2124423811d18163fd4a4983e304d6414c1cb405b823e00ec02d9026823b00e41b6814f02ba20c4221859a80b7568cbe281970b7a174201dc03b00b6055c30d855729c200b408e869d0bf505767fa8223045a08c411480431f823f6c8148fa3056e404a0abc15d0076056ca688e1d02ae0a8c74680db01ce0394763901d1fb6479415e861d03be0f842e0923b0bf1055e0ab8e8d05470a8c01d415782ae40542b082b285434984b7a415782ba3d2c049803700b63fd480f81570076056ca688e1d009e11241508ab1106620bc41e88551186524c05c826b09120aac78096f529ca5a048118fa30636185c9ad842128a6247c81486411f8219a435242abab3e0274a2a42a180b63fd42c480432de9016e01d834f1f820f7c807805b1d8e00ec70e89cf05423a34151c19720450a86155809f1a5250a41358849111229e47d1942d20a6194c0e19029044a4f1a0aec03b014f062c811405b8076016c83680272a4d016e01d85570ac2407c80a83e307be11248118195032e3c048c2815100ca3a34072803b01e238744e7809f01aa549c248802920a60d3c1508fc080773dac01d80a7203e016c5f8834d1e96403c15181551d8e026499982ab0489016e0ae8ff51ed6016c2ff80a723da407c81184fd02aa00ec2cb959f1e02066c01c93670952016495585911fb5057602d90230bfe00ec40740a7a9ea029ca6d8c20814f53d47a58f6b1d8e0264053901529b63c040a6815d069a403c3ca8fdb017e4074260908e82bb3dac053901529b63c040a6803929ea3d2c763805902be00ec2cb8ff502ba403c0a0802f06b2067c0cd8fc10672088c80994f3088a407490188228547) (ReplayFast.packedGroup 6 0x12021c7a907924bc4b82401f82ca574a003c0a10901001600280070013001406c801f0012408cb7a81971d1a039c80e86230281001600f901f000a3cb40048f01020a003c0218ec700a640748f690230aea062c0cb8f4b1d1a07f442e88611816212c49b84db2a25014e00785ff003e407c0048053001e17fc00f80092dea118489390230946141c07f928d0335014e81386031ed6408c07f81568087003c00f901f0afe003c00f8053202a015480e91ed01e2007c80f80051e5a15040048f012a4e4cc49b3802b011e3a34b7a805b00c2087402181670045018601c95b52a7d016e14d80051e5a00247808105028a00e4025846520520b847ed83e300862b9202ac01f0bfe002470e81df1359014e00785ff003e002402991ed01ea116c283859d2045014e078952723be4cc40558e1d2046014c3be8703095a5492029c01f00125bd2007c01f203e001479680091e02015480a800f10be4e4a007c0091e020014796814510e623a400781ab1ed5003e00f901f00aa405422480091e02014c81180051e5a0414007901d0c462802007d0230a7a007c80f805320460014796800f0c2e45ea007c01f203e015480a84490012014cb7a80051e5a3c0408281450072012c813800f097e018476384f303fa01ec430868b106640a49dc804280ab007c80f80091e02014c81196f5000a3cb4a928489095e3a3402a805b1e9601e441e95570a6901e60028f2d00123c0442f895480b70414a8e919703f90156004801f2dea407c8119525094640747b585cb014d014e00f901f000a3cb42a090150a720024150401f803e014c7b585970bfe001479680091e020514bd74053837a007a01dd4830335007e00f80051e5a0024780803b08ba11ac80a9023236240a480e80051e5a002478081450072218442d886f00a60b0413a822f1fea3f6c1f18e0f1ed5014e07580e701b63daa01dc01f203a001479680091e0204140a2803b02d243cc2d185390272218402980551795014e0028f2d00123c040a280390096014c3ef8065205203b422a909680ab0c6c0028f2d00123c040a2803900963fd48e4805500ca03b411688332aa2115480981cf205100ee00f901d1ed603ac02d401f8012119c01d9023003e069c9a8819a803f0014796846700123c047b584730a7204140a2813910c622ac0b485a30f9203fc011821d003e0de47fa403b8076062474680790a72001479680091e0204140a28a4d091204e442e8c0b2aae56c4763403b80f214e47b5803b065a3a3203cc4731ed6165c02dc0051e5a002414e8f008077001479680091e020414a3d885b10de3b52007d01f000a3cb4086902725d61314a8081fc801315340028f2d1ed600247a5800f0bfe165ca69400f9ed600247a59023000a3cb40cc8e8d01c6354402d8f6b001e00247a5902303323a3401d901f23da13f40028f2d028e012c29c8541202a116c21c802f00f204041ed92c30a0e3fd48148489046225d203cce8d01c600dc0028f2d028e012c03292ab1fea4edc1cb828f17a1016e7b5800f00123d2c81181991d1a00ec80f91ed09fa038c01b80051e5a051c0258e1d00b614e42a090152b76116c3db8439005e0ffc1988ff50fd24aac9618fda80b7038c0028d511e5900ee071800529a63cb2007c00f0076184c811403b82ca00147968f6b028e00ec811818f03323d2c74680e32b2206ac29c88711e1609946059013140e407201dd0231ed6165c0b2800f000a3cb40a3804b1c3a02f480a805b0b363c2c2cc8265088611ac809901d205200f41158fa300760ac47fa405b9ed60014796818f1e96051c29c8d4310ba06646058e8d01260d2c43584890b4a1732007cf6b000a3cb4813800f0bfe1814301901d2046407c233818f02ca166c7a5853926ba350c0cc8ec710ba3a3407a8c0b0696122464a400f9ed6165c0028f2d29a6003a01dca39276d003e7a58009831e408a003c5971ed50016007805b1ed600ec81380050c0a180c80e9023203e057c1324005801e016c7b58005203e057c0038cfb214e335c2cd91b70886119c2359015203a03ac0434007800a407c0af800f023e016c7b580d308ba19443e487bb000e54b491c87db019e3fd4809901d02a6052c22688791fb6123c03e8e8c800f001480f805b1ed6165c069865108ba057c8148ebb00f251547808039029a06ac43888731816214407d83f720261144811940f026e187c003800900b23f0480e951f025a0d3c74691c9046603ba07dc00f2a11034e02d8005203e00ec80a80d3203a18b480a8447009e016c7b5859702be003c08f80fb0b3e574c2359013205200f41f98079281e054c0a68ff51e020d3c08989dd1f82597c2e58199276e19a47468661085e123c1d840798462089403c40fb80b63dac2cb815f001e1f242ca87bb010e54b43ed8ff502a6052c0d58fdb10de3b7c03e919f01f63a32043c05b1ed63aeca2a8f01029a06ac043887281a7016c7b58597000a407c0af800f2b7a033c814844b01a6053423e8f00819f057c00795bd0f92016c0678f6a81a7001480f805b1ed606ac439815f001e56f43e4805b1ed6021c067d52d0162034c7fa4087a0523aeca2a8f01007245d409b8079848a3fd2002c00f00b600ec81385730546016c7b581550ae6003c08f803b204e07ac67d80792dea408c9309015089214ec95088ff120a))))) (q (q (q (ReplayFast.packedGroup 6 0x7ae3e384e883bf0c0c4a941db8a422c3a0e7c37f2c8a1c94063822104b20f3a076c0ed1e4a3c9c29d8f22838311ac2348290836b567c25a41a382ca01c20cbc28b047612746f58ae914661d8c252909a832b154404e418b8f52175436d8515156a0c044a4836d068223bcb35418787a6017a0bfc70d164244145b6416d8bb22dea0b3c64b1399037e06f8e4082bb0e3c1c6802282b7130c0fb4157846e08cc14f415199f218b40bb414b92da25ec83c414791de23c4838896d20f103f606f822d01f90516189889881fb0a9491940cb9626178458b40c984ae0a543758490816722147cb83271fe100b60c783d8804306042e640198e3a118c23592dc801f059417d832b0042003c030859900a211ac00492c90196166467d8cf902ca15542a785f922ce1fbcabc817f00325922010c02102ca0664028846b08c60bec195871d0d9e1d9a010c16500a20184007859908d6118c17d832b05fa307417b81990b9a14743f7818f02ca204c96480b301fa170c2aa801902662b3c01687a52b82354a007c00902e602040b9959f05f6059419582fd183a014423584630ae60bdcb1080c92c92027c1d09249013e0e8400482f705fa4a4c730816f0c5a173c96485ff00c21d341e383d50bfa1fbcb6785b701fa05fc0ed9189028a052c0a38021001d051e1d48b048043051c34487790041051e0a3884482970ea458440219d223b3482080212069051e74d8b5116ae0cec5ae414596962cf45a38b4d168a296c64e40c982ca0144b1082fd08d6118c17b8145019200a40138133013e0e848a38a6a828b00240d0414180c20fb209cc1090c6104dead381a0826b009c01687c711f904b6040862c813302640aa9332824b25ec4bc8919104e483c40041238b8a345208fd59f2626066a08dd6dd170104660df81c100120fec3b7410799ee18c40bb400d90fe00342458b0f07162c3407ac3bf0009035631983030a2620d42c940938712017a006c48b0712571c3dd838b00c25c443e483ef00be0ecc1ca84ab0ede411c0b880f50f0a3e440068093209e44eca2d4093a4aa413a006c3ef0ede06e414d800d032e062c64a84a32b964cc42fc892f01260d1c1b4400d9f220eec10e83ef21e65d443b781b90536046406a8f9107760fbcba890470ede017c00681890326041c1a3836729e624bc1b4400d8372495408d800d14d25322006c1a31e2e07fc12383591fae3bfc7f88e891e563e7c0a782790019046629c85c10b76061ca20818929e6550452684890232046e08d80df1d01046e75c80e51cc504668c281191df23c847f98fef028a3d0a08ccee106f2228c4528f2d10b6302c4aa813926f239a2083cf9f1dfe3fc40248f4881fb148c20140fb820a361207ac7872579017602e8fbe8027089400940ed826a048a073c79304b9036e0de906a817b0cbc1db40a787aa13da050c315005a046c1b5405f80be0f9a049c28f14b9023620d8ade8117177429b408788a204da03dc19b251a0692030c2f709160bf403082f700a50186ae387bb0592027c0b681f880bf00241f4404180822e6a004c05f0fda06d43e097c500c2028456e94d1013a0284a2a80fd036a017c2d586f52f8a0284a6883e30fda0f843e0806113ea557c51b86f70116062c15e8197016609dc201808d15ba5bac51f8a1700f65c449569177001206f42e68411082a01c48ff80a7010e3ba2045c05f07c64bf4b8885ab001206f407e8093011628f4063935681170f8c0de800900be5c442d586e700c2024c10e823b048619740458189128d028602f83e307c232d4092406187c20f8c02f92fd2e2216ac37386f722ee00240de809f00c208d47239723081224f40c981970127141406d8c1120a9017e07a805f196a0f841f180a1001202f407681bd02ee03ec07a805f196a03f40da802307c20f8c050800905a2413c17b8107012604640cb80e68233028404b904f003a0474067872d077e27dc8868b3f0d0a1f1cb9f85f2820f008c1b0850d068e0a2c723828d0d5e42740d187c52482116420985cd0cf6338424282bd2ac503b607d80f500be32d41f083e3014200240c580ed209d03ee07a81b507c20f8c02f8cb501420d843c4850d001204cc08c80bd27c503d61f0805f07c614340de84b521ba50149ea8195030e1e34174866d0a1102f6172904e81430c5c98b88c080bf017c1f18fbf037a299c8368a93032a17e4050405f80be02f2053d4551e9a3fdc7818093020e0c8c9df945304463f0a02fc1bd07c60f8402f8a671f7e41b40ca8a931caa0004050c92f20c1017e17b82e501ea029c00480a107c60f84168826b00be025c07d811d96720efc5a640fb80be033c1df96030e1225bc49483a7167903d60de817680bf3fdc8188f4d032a065c7818e8f15020c8c6688855107e017a077c41b2f75029e00480a107c60f840c3818b096a029c076c2e501cf40c406980db9e1e0c8c80440d39672033e59283c9161902f600480a1209d029e00480a1030e12d482740a182b603f41f183e1062e4c9498b94010622568c9298363046a3d64b9197410435024e7818ff71f4a01247a64087919a021c77e8f9b1e8e479c19383c4810f021c7aa87cd1ea1021e1ce8b470a4e37fc0248f1280fb02c419587e880f71ed46fe82f10fc501e617880b10c4d01863bf847a80b70f54363405596760aa459e4053a09e) (ReplayFast.packedGroup 6 0x162c2b985392bb21c2434d95d5078e033c4b7896d11b2238c49489190f9e1f4c342869f0d421a2c1b683710df200bc108802301b2032ca03849504720f244d38b3d167601b423884dd092621dc8a288d301fa3a8c2674239892a265c5898b1100da208c2388a2509ba234c8cf84971d4650a426740cbae6a0f240654237963e2d249838b34844b22dc5b541e391ce580a01fc1e30e4a031c01f84868443088c16a42058e1e1fcc4b39071036e1ffc5d187a917aa2b1c5ce821b012e2fca0e7c5ff02eb1c3c3ff8a6b03aa12d409387bb001a1fccbd4896d12ce1a1447890712d7615cc29885110eea145457187ef170a24bc8a6409b837a29ac25a837d259a1eec0ba82392b3e0972022ca6b06fa299c2e581cf0136434425a83090fde2a4c0da820506ce1e3402241758f760e2404f8a6b263216540ba40ff81fe29aa107c1470a6107d62c681bd0bde154a0f7d757042a5e1a0f5c3a512f20efc36e916d211904dea41813680b707ac02d41c383aa29aa0c2c21b272a5edc59b414d8f82324209fc25107921cec8b940e187aa022a050c177123e08945b6408ba5fa022c3a09688811702840458b850b8e04fa057c6210101022e95680a122ee29dc3f68b1f173a2dac5bc8b490e7a11dc2ee80af08562cd40a688df12621354266808b09ae03849bd87c115c505362ee921c815f0efc18182f8814306f453b80af0aa617b408491770f824ab41a1814d1fc60e1c0e180a1030a028cb2481a4838729dc05781090c6205347f18385070e08841c4823722ee083c3a48a9d2236068423084bb17fe3b6c79d8f551dde3e220a6ca77015e154c95687c10bda04248bb959f033e567c050971c827f17b440b86c70f1a5e82097c26704d20b6c3d2412980ea2e8a085c57916a103ae1e981d281371c8425a838114d604bc0f781f504425ccc1624015837a030a003c0071712171c0038b89280e2d7c2f5851d16de026c2c59409234a586c31680f10312096432f4007800e18845b784770a2a026c2ff85730b962d7c38a8e79241e25bc4b6896711b224a447891390a6214bc0858407081a2e6c00a8ba50f321cbc8a28e3d1efa1ca4bd3814d04de51f200ac5cb16be483c4b78715013627a44f6858f0b161c6c9ff82eb17422c8c00a9664800f026c29c85ff000e186c2ab8f851e6e415407584e0800f2dbc04d858b025218b482a9061098a3b5c003952682532dbc28a857316be4a7c907896d11e214bc20290551d3613149b38ed68137186404d813f16dd026e30c861f13d227b42c7858b0a7217fc5c490e5194e4694549816f2b622d7cb0d964916721c540c0822720c23b5c81e8f0f169a070c2f3840702520ee448a809b104104fe312861f09ae16345d389e913da17fc2b9813f174a5cec5af82758c4a187c26b920f2de225bc0b781a111b202d4394413f8a2a1c24b01872f1f0a25bc4b6892911e21d5c3a9853101d21a8434f91e8805f00bc013813f19c10846754821125a256da136c311076909960b2832a83e32c5459189f7163d064e11786a682c343b40cd40ff896a03fc37b83351356064c0048cc681ff07c425a826502c2580407f885884cb0bdc1be83ee84bb0c4cb4942598fae3b5a059c2f70f41027605984e4810b18ac195862c808b02745d5825d23120f4c1be888b070212d40de8acb0612099426187a12e9602142fe81a1008a16e412c408584ba0f4c1be888b070212d40de8acb0612130c3d0974b051637ac02885fd010a0962132c1bd010109761e990fb0f41021623f86f50dda171c3f78085014a06842dc974a84b309640ad800f0c6109663a5828721a501161c080230b3e01143d042478f825fca091c123063d09165a4896b10065f141a18b6b16f22e742e7851b1669090e8d295eb01be01e4ba887a50876140c2c783fa846f482c99886308467580c4b7892911c61c242e984e3283e419c5e9422d8e021bd424284831ef609dc68d85250f39087638a95d683d72b34535417fa8064c2a0b4cf291eca534c7a340798c5a189c83192c902d201e206fd4090bd604840f5407582fe2d2c03a8a45170d01d60bf8b4b0e121fcc4b3913901be2e9c03a8b910baa44540b7932482ff1c2406f8ba7043a037c5d387090fe6259c838896f125201d45c889f716f61cb45498b370a522c841e981bb173e314c8b040df82fe2d2c3a6870900ea2e443f9896f12ce23644949139045a1efc5b684e3074e5e1cb6f822f170e17c428e92a90746131c59080d716ba1414a38978b214634cc31986351c32114406f84a70d4908b603a8b9113c627945bd8b6d04571c243f98971105225bc49484e30bae0e9cbc397bd0c1a08bc22b857b2eb505fe38487f307a201d45c8896f12ce24a489c8b6d02fe0604112d6df170d05fe03a8b912142450c0bf8b0883a717ac28e8cb9044e0e8c0e9417b96ba448c5b6407580ea2e9c384817b043b2e1c8908b6c82f705ec59b81bd0bfe171c7c281ad10e6229c1ba837d201105ee0bd80f5169505ee00283c32aee2c2203ad7c516da173c03a8a11170d01d63a685ed24f62e7c2e38075229257ac0bd80af16f62db4220855308564114825906d0a7e3cc20c3c37d030d086e1be83090f8a0f4cb2c420f837a0faa0ffc28b1bd507f60de8de682431e6c189812104d907e622283f3081d03c60789571244d03fe23480ff0045)) (q (ReplayFast.packedGroup 6 0x3c408c840511ee089a08cc5cf2b1a135c26293ff066619d476540cd813e1fbc5188b770c6a03344a9851115c503361e385cf13760c141a48b3e81671e9c3d497f316f902be595809f0e3646544dd8dbd123223c43e7934f0d0a08c40a783a1080a14bcac6851909be13648f94079a41e25b448c88f10e361eb42bb851304be51fc3bf809f00f20c7459697f3167101e672880af1c9101960328001006a007c5ba825f01c22e6a032c01f000211c401a8715024a18cc90783ad0e321b4c206896f0d0a1a2446c8b771532126439f84d70ece1c7c57e8273264e5db458a92fd16f900d600f812500ca01e401a4065a41e259c838896f11b2000423897790e2a2e243d48739193a201c2e783c7002a06f4728862d0c5630fcb5084d702e62bfc24b826f00c901e62f585c7041632e406f8079048601cc8bc8173063100d63d285c701bd007e092801f16a6038401a812517121ea427d8001037a030cb9d86310b9e15cc0b99743248e327201ac4fb0e3a049401a8001058617f49308e5d025a0ccc3629323266100d65b88b8909f600042fe9111025a25ec48c90c70d0a508c8c886ce803f007c01a871d09f65b549b38001280e1e8c93083330b9e02d40918b7d2e9a2c8c3a8851301665e6cba1873f0d0a36ec5d040b385a20bdc585871704960334b2a8b4c806b007c1238b5e803f007c002803515f207ec059976b167500d61e081fb1675007e00084fb0e3a5b549b394070f4649842e2801f0e721ea427d83330b9e20144be892b02ce25ec48c88fb0bfe00d408c90c72db25854342814904621dbc15a800924ad04665bb870516e900d627d871d006a0e6c0df868524d2041a00fc0050e3a13ec3d18415082e501c2e2811906ca167c00f847902d60bdc0fd9733077a413a092cb87000a04940fd8b4a824b0efc1e08b3701662c2207ad1db0d7613c2053c4e300010286b6f800080b71c246fc8a24807f1374238896f12ce2364471892920e2563424b830b067e45144859161054a50a44268ea28003016c000803f02ee02845b789f7032a2d82050d2ad0001016e02d800d16d5016e01f80a116d6016c4978a45000102865b68b6b000202840a68b6e814300fc48f8177000226d44d887a9250249fc6508b63024a201439d91651625016e0a68001807e000404d9711216e2dac5b689b901422da43bb87ad04362d8459496fb00b5026e1e9829b007e05dc59e89b513622dbc0538b6d001a026c1c487bb16d65ce459481450e1227dcb018303077e2d844b7896702f200bc49a8929214a173c4978d1b037614742e18b6902de18d43d783ab192e095412985170a32207c465888701ea257498d88e481eb1a34347842d040e3142053c3d3007e05dc59e891f0f525ed45b187ef01422dac0538b690c6a1ccc5ea8b670e3603d434297eb09ae1d646508afb0b9e42bc38b824d20062a4c28e896f16521b9497983b881eb1ea40508b6b007e05dcbda8b63123e072492592e516c2080c54997591871029e10d8c63272a5b2c5948afb0d0a05fc5b340a1807e247c38489b902a2506a000c03f02ee2cf4589800116de0f246248c7d15f62ca4ae48a6b01362d9c0ea8b6d01fe18ec102400180022d8401f81772e222dacb01896d11e22ff40938b3d096a0282000cb3d0002028607a8b2880b700fc0bb971116d6580c4b688f116c6145409589711052259c89c8919136a26c45b680a125f63ac4904916f09d613b48aa836f0d421f52000c3d50fda0df4053800100b50546342939516d100fe0a88b6b0e1200fc4b58b6f2e7205f459481ad167a4f44294830312de25b4589892901d60f4c0dd8b6316d218d43d788ae835b00fc4b58b6f032b29140978b62807f06f4040815116d606540c38381036e0c24565803f0f4229d459e84c316de05e42e78084832b2ca40ca80f516790656abb800507862bea0bed2cd019505460ca8b4f02fa2d84b8885ff037a00547c281ad10de21ec0a88b630bca17ac8304151a53e173c0a882750c5506560be8b61001a2db4b888b6f0f52501c5b192810b9e06520bec1b9169e5d34589971116de00345b68ce316c61714b6d810f02f906e60068b6d0aee144cb888b6f0f52483c1d6896d16ce23c448c871b28fe027c594831d002a39420becb3d18922bea04dc09b16260f4c9ea8175804606d204dc1b7167a312457d95c9013605d45b341798e1225bc4b3892920e2458440597bf097a2da41e3817916c100fe0de8b3d241e55948018b4f16522bec022803e82f306ec589412f8f8e0f341889325261e0c5c0b781792de244dc4ad817d12ce44e4b8485ad0b9e14b42458b4f025e2db40ca822516d106560de973c82fb4c940be83cd062e05e40b796f12aee4a1c9698af916060b6c0ec926f15f5055e37a87010f8e15c42b5858b23c6085c55640738d56126a011ca93259a1234006817700462d245c285432f6a48743d78979173a12f410d8b1e80474b340bb83091526027c38481e327aa4e5c09e8a6b039e055c03996bb004615145c08bcf16cd01ce9cb830902ae1f1c1c1802f27aa0654a70841b288e0712011c1cd0d5a1af43279129004601cc0dc83ea83c74b3454983c701fb1ffc49781e281972a4c3ff81290f52032c07e892f138d03f639687a92c06259c8388cbf100d032e09487a915262e149378b6a80db1cb43e387a90b1e) (q (ReplayFast.packedGroup 6 0x4c00280351d4a35e406e805927fe391c78e822300360b5418d83231f063b8c0078c8119f5006e004801b001e3cdc771819106460e4c9df4035804e031401d8013005200d4051818d007a568402c90ad0f020e8201ec00924ce4ffc723875b00960a747c782dd1d423bd4786886f10ea14e41119551059a3c1c86c8ad2806b031402480590eb633bc01a829d001e3b9201ac75b19de3d3c062874d001200f418d8f5121123e0c244803480b356840cb40499a7a3bbc6c8403d8eb64ffc6778e471e824224110402980c20f7400491ff0402451c00780291f6e32040cc813119f6109467b403b8012004c93380271e320f4c062948300923abc01e818d1e7a043455c8863115600ec8ff90d106363d7411183728077004c55c8861004e0f74004803b2a2a48b432a95a11ee62a5c7be403d804e0314009800507ba002401e40498012009c009800507ba0314a41800f007b3bb48f781051b0a00ee11882231f123d743558e46807317e43984027804e00141e68a6b209d009e1e6826b002600140048039004e3c647ad8149064208a41b988a3114a216c43e81e100222ae2013c039004e34dc17b82f504d6004c00283d50012054c01d811514d60634099961309420074557818f011200f40d9887110e6302c4538049064208a41b940499d66516473e403d8bfe33dc1ec93ab217e1f1c073856c807700e40138d3704d6004c002815300760c8411483731146229442d887d03c200449df8ab91dc500ee78d8eb31de6037414e4039804e34dc02c826b002600141ee800914d60d64a2a82890076054c01e8eb31de6037401c832329ba0b54221857f00e2057c7d6403d86420dcc452885110fa019a01dcf5b1eba3bb452787832675009e53582f705ea0b941358013000a0f541e3800905a2012401e948301a200ac01380ab28920a5c391841f1cee00ec0999613034202240a18109275601ac78c8f5b1f023df47b6804b0452247c8eb90ea80d71acc035832104520dcc16a88a51d2a52d4844406b9e3633bc79f4049a8aa0d64024815305960a241b988a510a221f40338ef315023cfa033c1e126760044a508ef480933bb479e80491eb500f608e803d064208a459a8b0d164a1cb412880671e323cf40a4810d1805019e114815306e6229443e81e926764a1c2b782ac807b3d6c78d8eb31dde3cfa009c3dd01663a1c07c80091eca00141ea810300ce3afc06e81a910de21c442d886710a2004c794808505ee0a2c063803d1f3608f477e818d03323d1c0838d4300d6436c076408587ba004c79480091eca040c0598e8700ce3afc06e81a910de219c42d919f010a402c05a8f471a864d2c2ee8754810b0f740098f2900123d9408180b31d0e019c75f80dd035221c4428886f10ce216c00283d500d63d1c0c68efd11d6286c29c8a47030217f2035cd432f921d5201ec3dd00263ca40048f65020602cc74380671d7e03740d4887110a221bc8cf80f9000a0bcc1458f9b047a3bf4132818d02ca40047a38c1d293e3ffa009c3dd00123d9408180b31d0e019c75f80dd035221c44288e07000a004c01e94e129ea0f3413d8a671e8e01ac77e403d80260f740048f65020602cc74380671d7e03740d4886f233e21d4439803d02ee03c48009009099212a417d8ada807b0f74805815f00123d940338ebf01ba040c07a81190226172c06081fd010a42b405882351ff240347de803d010d04660af80f907ba0024179828b00e246dc7cd81c11ffe263c806411381f258bc94980271e8e4b441208ffe81eb057c00482f702e65cf4be8962e80270f740598e871c0e00247b290050026402c30181770aa618bc6408ae880270f740048f65020602cc74380671d7e03740d4887110a221bc41b88c901ea0f347a38f65000a0d647de801303323bf47df806b80d6413c1458f9a8027067c08381590226567c058955f0a7240340098ffe81eb0f740598e87016b064480440b3816a0f740048f650206038c703800521c621c460580f504d6046479483cd06ba413c57184b50702534425b80b282330f740048f6501c60a747b18efd024a3d1a05ac3dd00123d9408180e3016a00140d98871181603d4135827d1f36048c1e68169023204960c7900882470f7400280091eca038c08181b310e2302c07a827d1f3609ac05a8e07079a0d740918119024a2edc9628cfa824b0f74703811302b20d5400280091eca038c07a827d1f3608ec05a812503420584054810902b628dc9274125ab3e381c0ac818f010a157415541199f7e2edcae081190335048e0af827b1f7e2edcae08161023306942e38f168207381c0aa8103193e09ec80240f5a92602dc7a380911a6e3afa062c23b03fd025e5878b4d15ee1cec16980c5012e0e240a040f1a01618147b240cd969a019458540c595ee40bc5a540b3a73e402a03cc32b183a43ec03c40af8a862e9203cc333000100d60aa81ab252a21d200acba7002a2dec2d4801e802b03145d3803500f200540de862d020e173c2b9855702e600043788f851e6e248c14e407989f605ea032c3c11f51007e032871b000200d400f8715024a483c4b7896d12ce41c403c8b710166091c5be8739193a02bc40385cf078e0d2459f83bf027e2c543a1894305de24cc28090ff01e902be00088d9016602bc2b98b2b1b7a122439c8c9d100e173c15180cd0f1a) (ReplayFast.packedGroup 6 0x6467b400f800600a40088061004e33ec00d87ff05ee0bbc17e8009152a008469d80bd001e17e47bc40218052000c3f8802705ee00242e68021257e060c1da962f0f0e1e3c0cd811700bd00b6289820e80530bdc001800900590046013801b0ffe0bdc17e80090ec61d7c008802900a2116c01985fb05c614743f780a5009201ea019c01100c2009c67d82f70006002486585cd069200b6980805280534544013c01b05f6000c89281f70ffe00240618036803700b42e7801b00060d240198061005233ec17b8009047e2a4c607802700221db201dc00300bd00d63e385490be615c421b8ce0806700cc2e7823f216900ce2e7800300122f8c02f80bf0545006e01685cf047e01840018009003600cc01a805e8067173420e401b803600a617d800902e618bc01481f6805b00b401e806119f6000cac9800116be2e9c48f9206804f009c0308cfb0036011c001805f2b260bdc004900723da16d4136803a804f006c28e87ef0006017c17e800915d200cc03d83d708b6009a019c2fb05fa00cc22d851d0fde012615587c70ad9011e001959305ee02f400980048037000c02f959300c233ec00485cd003602fc2fc90ca8037002417b8d3b19ee003c9ac801a807b000c016959305f600240b9802903ee030c318403785ee0bbc0048d3b0c6204dc007402dae2200b40028061001210742e682f7000617ec1a48012805b001403080030012022c02f802d006d00ee1be8c0e806f17f401ac0812e9100b6001808b05ee171c05e97e1181d00a60019124804f15a41a88566803738e40d040118006002405f83e880174acc5a4400387aa0f1c0048005004e000c1e6800b036a567c827811d05ea0bdc145811f03360694044815f02de04240bb801123fa06bc4154011821216d42e4850f200d002e1e683d30006009c00283d5078e04f4005828b018a413c00980610035002e001813d06ba0d541e683d3004e0d6411d800507aa0f741e3800905a20044827811d05ea0bdc038802d005204a4077807d011a106c02b94550f0202a403d8171253a002a016c99f077e269a014c7a900522cd44cd8b25161a1c2407b85a116661a1421a868080530efc5a4967d27b22d1c5a284350d5e1a02008c3cd000a0f54008801300460f5400283cd0022004c001813d07a60f1c00dca9301960144ba0801b15ee2bcc57f8b09160a4bbcb028979073e44da00dc3c10e2e44bc5a34013a3422c2a008c09f004e08ec0ea83d505ea0bdcae480ef0252032c5d2863b1735002e78b85f7108215743ce40038052009c00d828b05ee0b9413580090026499c11d800507aa00b481280031b5e39d47578037012202dc41e885310be31ec09d8eed0a72002c7c48011248a19cca9483fd050d004623581a28017012c11891b526ea3df41328f808007012c145826b000a3e3c437887110e6216c41b8c0b10a2229c63d8cef006a002c6928e6d022a0b7455c85390006004401d8e7f039a0d4c1ad803d04623a7442082b9064a1e7201ed15524260dcc2be831b2c263a5a01dc539044608248aa86650852110c21f8e92801721c4605886f10b602dc0058ab8806b39c4a2c8ea6805b009c00d828d051600b401a80e30d66349415f4035804e006c1458009005a475c1468daf057e3df2016cd370052009c00d828b05ea0b941358013001200b473a8f3d021a524c8cb8ab8805b00b46778e70805b3e3c4388c0b016e023c0684029804e006c145826b0012004c9338f191cde038c0d48871181602dca4a80911e2a34dc752401b80520f4c00d90fb1d49006e00480291e32006c73780e30026499c0d48871181600b478e8223009a00dcbb784431aea0f4c00280912666356caab8c61054e44cc24484d911aa3ccc08095a10e92141c79d8061003e1144aca402d801200a478c801b1cde038c6bc83d30026499c01383dd039a514c18d81a910e221cc60588a706e608c479d95a100ba13fc15c8f331e5e02b424795571d4900a61e98027005200d4031803b28a6391c868835b096a33bc1ee8ec5013e009c11d83d500120b7429c8381005a040417f8425146100b69ff90d30b3e04e40bb802d211100ee0098035044608c4031802907a6006c0138fd11cfe56847e4803b1d6e3e3c04888711816547c05c84b31f8900ee009803504460f4c1188fd11bc2009c11d80f305fe1d843ae80ac806b00a41e980090026499c013823b000a00d417f80d91f1e21cc453803b06e500d601483d3003600240099267006a409440c800500770f34523403585fa009c0098d37006a0dcc18d94c52b8100d645188a710b621cc42b90e31ce100a61e9801b0012004c93390fb001239d401b8daf004e004c00283d507ba409475780291efa00d411882231f123d740e694531c8e43441ad8677057201747df86651d8a19045158f7524ae3dcc02383f3091e02ec0fc88c518da31ac13f851e806b002473a8037204a00a47be8eaf0122012c0138013000a03ec77680351f1200ec223844d1eea3dcc1fb938a807700dc41694dd18160c6ca8f8e831ee500d60048f7d1cea3abc0489025006e009c00983dd0d0a11548da90eb29ba20f4916831b2aae547c00795c109123dcc86993428053012c013823b002600141ee80090202568417f8f89046203ec776800f1f0248b422b90ea80370f4c01380c5290600a4030803b0012)))) (q (q (ReplayFast.packedGroup 6 0xbe021817700421fdc005804720de00bc3fc803f00fe00f201fcc63162900f6396870912ce41c44b789290002176cbae803f078e06ec588402f82ee010c023906f0042002c01e802f0002176c97c8c631641011e1358177010e01540438177004200042ed92f9169601fc00640218016021c0218177148e0f0c1df8067167601fc063872518fe002402382df242e0d1c1af80568017021c040904f001605dc3fb896720e200848b0408d967e096c58a4081801601ac04387ff010247f43fb896720e224bc8b0408180161ebc0438043010245844e389790012209c90787f7250e0efc5a282df167502060108176801705dc0108087008605dc5a381eb0df20f1c1df830306ee274c4eb806b17061fdc4b7896712e224a4838882900162c1417280810f4e00e438480012eae332c27183a708ae183411780e928bd020604088048017010c0438b47077e05dc046800b0001023638b83bf0fee25c4414896f1252275c3d487b1173e2ddc006838903ba00045ca879f03dd01ae043804302ee01ac0004089a65201d2035d2c71ea644848918cfd148e0efc3878b3b167e2d1403596ef1695021e02181770ffe2914abb8001125e021c39c8aff0e2e0f0c56095d50f5e2e1c37d800d09c6322a043d32502de41ec76e913f0f52003438b8b0881071ffc000936d2add010e0218083148a2cb2041c0430a5a55dc9928af502de22d2021c083161a1cec02181770ffe034c04397b323f9021e04187ff01a605dc1868b0d010e00340048b3725de25e44139287241e2cc416f8b26810f580c4b390712eba0002041c04302ee4c5c592904f07824adc593806785520002021c17700862cdc043806716621c3c8e9896f12ce24a483883d3001a1cb4be08b2b03762ccc64d800080cf010c59b8177010e55f459987af00ce1cb40418af500422252041c389010e0f4c3dd81f30e461f9c17283e501064bd2043cb0d001a1c248ea8b2501122cc40438b2709ce022e645957715e9022638491d5164a474c4b789292aee2bd416983a71651021e586800d0e12475459287212aee251457a945305a64eb434288e480870224004808b161a021c38a8717164e2bd489e80431649022e04387150e2e2c9c95b8af4810f1ea4043817681131ea40bb8709010f2b04000408583b62c3c5328b3a80f32e84031d2bb16f9017e5af821d1645012658b804b1701011656380008073095c3f78049008a017c01e806300724d9c52a822d108201e2040c739000101cebc38000800701cc00140098012000a00fc01f000501f607f8002805f00bc001407b8e9a07c2006c00d000501e6183800280e30984001406b83ce000a033d2e90005018e3ac800280c31d348e3405fa302000a02ece43000501667ce800280af19fc0014053aaf6000a028d711000501368ed800280975b2c00140499492000a023c94d000501163a18002807b1c7c001403b8e36000a01cc76b000500de58b9407162100ce2e99289124100c62c0818a802b0054094402f801246f2015c1210689006e86f8638803306f41be801880171ce444a40038036000c3fb9003250e0efc5838b972b922cd2001c00b174a006c4b390a500061e9c3d887af0f522de45ce8ba30712008c59a81e5163e0f4c834939504321d1c0a2802f08be34fc13182e68007259c838800b174a000cb9c88048007002c5d280030043176c000401b9692002c5d289db13be000c2ff80212aee06dc5838b350e2e41fc1e1896f12da259c4b8892b112223c4838882922c22e741678b1f0e76092c23a880518362e8c3ba89450256514c00d8b971012102c98581932395008657680ae8017002c010834316690086001800b16f200845d1800100520efc9568b4880531eb42eb85750a261fdc948896f12da238c47888fb063a14c489a86df0db2152c14e400b87aa002c5c28001000617fc049971317f249ac5498ba3163e05bc59a891f00522bb41df95cf07f100a600192070b922d6a005c3d5000617fc2d280011eae5b7c488897101262e8c48f87f725a61bc45838127096a55dc005402787120062007cc632bc241a410c8a3b0e8e003a00cc03b07dd000e0bb8003255a2e940fd8b8500322e8c671812f16f1006624580039692009c0018b3506060efc0de802916f200845d290ab078e3dc49678019160d00a62c681f50aa65eec5d280010bd61e7c5c28b970e1e0a12013cb49174609145d28027166a0efc18187f7046e25b40148b7901d62e14b77809a8053246495d90c72d362e72013cba3019612d45bc812719c6592c5c288f1008a25b49078b5a80430f54049401b8f3e1ab49d696170dce5a9a00cc7b101aa0c0c5cb801912da259c48c92bb214a2e740f28b1f272a55f434290c7174500661df922480230f4c17280c903120faa007d261005600c43c3944d0dde5832001cdd50006036a004c00f05ee018417e80030012006c67d805f0042006400890cb02ba0b8c08780528033008400180090036017c0309711001e1724013842509460b8c4978018804f172401c40218006002400d805f00c233ec00782ef05f60bf40e8816b0022172417180788037006c007800909f6172c0b986308037003c17e80030012017c00d84fb0b9618c4b1081d08037000c02f9711001e01840048cfb0b3210742e485f70ba2401c21284a30033058c788401189f2) (ReplayFast.packedGroup 6 0x1c5c0058b890fde2a4c3ce8b7d0fee14442ba896f12da1ff444888f1024e315c19e840503aa0a0402c400b8006008c00295c91616086c591866502ee389c8ce8000800700140118003171224bc28a800b0e12507c000400b804600140058ba1000624bc5c481770082487448e8009001a014c66a8ba68007008c0028b39000605bc5228b4d023a0c0c00887f70dae0442001c0050046002c5d0801700ba0034014851d0f8a2ce40178431084e11b49e583a30f4a2d3401e804b0006009401a402f8046001400b800d174e247c014800102ee173c90393cb16bd005e002802300162e8401480010a722ce44f489ed02ee1c24b0184e30e5e25bc471892919960e9c342822f272a2c8c16982d7161655dc5a6811d002231f40b782a5005e173cbde84d309a215fc2c183f5002d00be28e85c30746018406b8ec08053008c0028a45023a00045be8b3902ee00a40ce800d174d00865228b4c8023008c0028b3906060e640058ba1019a0dec6318b228017008c0028b390cca00cc5a6811d06061fdc4b680790022002401787c70046002c0028b39006604743fb8967174e2d3431a800100421a245cd803f05be2d7c01e871528e200e4591403f80021cd40118005167200cc08e87f712de2d34181802f0c6a2c2c06695ef02de572c5af40218046002c0028033023a2e9c3d581770b024b92008c0050046002c5d38033023a05dc395868b014e48ba005c023000a00cc08e8b4d005e2ce4006869b12de259c49490a5007e0084005816f07f20044591400b8a3a05dc00683890f761fbc01180050002138c03b8b9b0f3e151c8e1800b062a09c2010c023000a2ce40178033023a00fc0bb800d0d3625bc495872b07122d3418186351616033481c976102de2e6c2378020807f003434d896d004600145a6830300c500ce522802f8c6a008c0028b89005e00345d387ab006500f60118005078e0f4c02f40338046001459c891f0a2a0c744b68031a0fe1fdc5859577023900be011800502ee2e24b01896722720282011c051007e008c1ea802f006200cc549834280672cccb598b2a80630004028819d02ed00be000805107aa024c03a960312ce44e44b7892911c6008c0bb870909c61cbcb2983a719961a14017803108ee174c26885af2f7a02640194031965a2e0c10d8b16805f0b4c1198b2d15fe290c5c0402380a20f54049807502ee1c249568001004600c4017960312de24a4665868b168e2e0c58e83bf052500be018802300a20004397817709c600bc1ea809300ea1c24956803d00862d1c1bd816f17f206745bb404380a200fe000817707aa024c9968074807b4ab40428b1d077e10f2018c02f06360832011c17700a20004271802f06360f54049807518c6227c01885f100fe087caa28023077e00f480b85791629008e1ea889f006217c4000805102ee4ab44d38022807b138c38483bf2aca386480b896728e2042a018c3d5113e173c0178c6300a20004397817709c61c24956960312de238c49483a719961a14b708423182e134c58b8b41054a19ba017c00102ee01441ea809300ea1c24956831b209e1fd44b8882912ce42944b78929000a138c1d38ccb0d0a1a8434f868b005e0a6c90a93950b9e2d1c4e989d7160a0c0c9f382d9079622ec41883710b0e0aec773860e805f01441ea809300ea05dc38492ad0636413c3fa896f1252332c3458685074e1cbc27188e3005e2bcc57b8b050cde227cb7082a50b9e4cd2017c05107aa024c03a817712de24a4665868b0d0a1c241d3872f09c6259c85288e3255a001416982d9161e2c74181806527ce227cb7083cb0b9e108c45e82c709a500b659f83bf1655008e4d1822b167d00863cf800bac0625bc494851d0b86173c00097bd042a332a002c02100162a4c0bb802d13ee008c0178b752b922bf41e08004805f073c19b8074805b05dc005802100462a4c017800d13d613d401883c1096a2bf409385d9005900c601781770016008454987f712ce41c401886d10e2e01bc57e403182ee008c3fb8967027e25b448c88f100160084549831b001a27ac27a809f006217640b68b1519ce46a410d823116ee2f545ba803b1cd64d3c28c93be806305dc3fb89711052002c0108a93001a27ac27a837d00124b7c30583c72fc500be03e800a80470084005831b02ee008c5498b3f0f6227dc2ec85750a2600340a581470a622d2c47d8919226a339c8d691a8804706dc0054021801605dc0db80211682008c0188b4a8047003467e8000804300bc010800b02ee008c3fb8967027e2c5c62d8b2080471ffc00680230e12475403d402f801600bc00687bb02ea084c07e402f80160f04010837d061200bc5c38aff162e1ea4914811b17b900be005817700622c8439d83c92f6500860c3800b8ffe010c043806b001600848fe8b410fee41bc497896f162e24ac631939515fe1a149858b8100921ab404440218016021c021817700421fdc4b39071005e00f401f800d008a41bc59087a9010501160228b4a807f05dc021808700160084017803d0fee25bc49580010bb64be4006804b161206145cc403d8fee25bc49487090ff200f459f906f162a4e543428072807b1c243fb89711052259c838896f12521f0c00085db2eba5d5c66584e3074e02242b986850c1a1f840d3879f272a0f1c3ff809720de2bcc4cb81dd1635)) (q (ReplayFast.packedGroup 5 0x11c44b7896d0d0a1a8434f86e511b224a448c9395092e45142958b2301ca025412790d48027000c0028015001e002c59c8011000e1c2464b8020800f000c3d387ad0f562df45d085eb000e501c9aa813528222d7c09e843700d21a1400d8cb88023003c3848003000a00545c4960312de259c49a8929227200043978477179e590c351816f174200443b981cb049245645a690332ec22c8c6318b0a8023003c0018b890e1200042c28b7d000e001400a960312ce44e4b21816f0a2a002c59c89e913da00440e58c97049245645a64011ac0625b448c852b0e122f3c2e7872f12de24a4001801118ce1d4a008d60312de24a438480030bfe1a8434f81bd09620ca46d2400f800a00443968003002a1ea4384800b0002003c59680130d361b546a3896f078e178c49a892916561a8ca038b33164e06ec26e80cf01162c32009c00b0022003c5968003000a005400087a9148a26348839111078e034c0e9802c801f000c0028015001600443968709001e31cca8295d512f625e41df83c3104e004c9078a45037a2cec8278b45280e1c8463f80c7038e4a74b158b3f08c2105400e8127036214ca007c003000a002c00880010b9e178c00783bf0786004c52285c7044e413c01680df0056469428e87a502ae3da40f69455069e0272009cb412aee2bfa007c0010bc6000c00280150016004439687a90e121a6c36a896f12da0f1c49a892911422464351852b00260e6429483031b7e320c0078017006e00640dd8b82802f1a6c4b7892911c6236426e914508e21c2491786a10d3e005c24b86c92851003e5bb8b75001e023200cc7090006501c58881bb16b1005e384847100b6125c26780e5009e552475140138006001400a87a90016004434d896d123214ac4b789350e12000449486a311c61b541e385e30b9e1cb40098b41167e2d1c28e94070f8e06ec59d8b0f00da13748a284710ace0a94b2740138d3625bc49a8709000224a43518897112255dc52289c115fe1bec66d82d30502092c14186a10d3e1d5c0eb82af277500460018005002a0036b778000801700640014005800606f401340038046001400181b7169a00345cd95c91616093438b800b17421fcc4b7801117125b34000401182ee00140118003001a2e6cae48b0b0e2e1fcc4b688f115262df45fe8127096900360bb80050046002c5d0800317aa2e9c006868703865ea2005c023000a000c0db8b4d04362c8c128800b173618cc387801117124a1c4b7908500010046002802300162e6c387800306fa05dc5498b7d0fe625b44788bfd024e3efa005c023000a000c10d8b230f8a0df40db8309013e05dcae48b0b0026) (q (ReplayFast.packedGroup 2 0x431a87ab08ee003c4b7896d03be2d34abb807116164c9c591400f801600c459c4007801e001c008800b148a047470c4007800200440078003000a00540038ba10c7a49340348b7d280e2d7a003c003000a0054007800b16720044003872f13d227b438480130a26146428b8b7d280e2d7c25c920f00d2) (ReplayFast.packedGroup 1 0x80e1000500060018005002a001c00f800d00060014003801f0012002c00a8b390082145401d804d1742)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34898 : (runProg 6 (evenMask 217) (s34898,get4 s34898 0) p34898).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1.H3 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z144 := (m.upC 3 0 [2, 7] (by decide))
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
  have Z146 := (m.upC 3 0 [2, 19] (by decide))
  have Z150 := (m.upC 3 0 [1, 19] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z155 := (m.upC 3 0 [11, 19] (by decide))
  have Z156 := (m.upC 3 0 [11, 35] (by decide))
  have Z157 := (m.upC 3 0 [19, 35] (by decide))
  have Z158 := (m.lowC 3 0 [2, 1, 7, 11, 19, 35] (by decide))
  have Z159 := (m.upC 3 1 [2, 1] (by decide))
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
  have Z187 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z192 := (m.upC 4 0 [0, 12, 20] (by decide))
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
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z262 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z268 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z269 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z274 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z291 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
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
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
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
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z633 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z634 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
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
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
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
  have Z1036 := (m.upC 20 0 [22, 16, 52] (by decide))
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
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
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
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1152 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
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
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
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
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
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
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1417 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1448 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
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
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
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
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1985 := (m.upC 38 0 [39, 46, 54] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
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
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2195 := (m.upC 42 0 [43, 46, 58] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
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
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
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
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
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
  have Z2424 := (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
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
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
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
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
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
  have Z2621 := (m.upC 50 0 [51, 58, 34] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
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
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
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
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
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
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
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
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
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
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3418 := (m.bitC 9 4 (by decide))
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
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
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
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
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
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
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
  have Z3898 := (m.poolC true [14] [1, 2] 0 1 (by decide))
  have Z3906 := (m.poolC true [22] [1, 2] 0 1 (by decide))
  have Z3910 := (m.poolC true [25] [1, 2] 0 1 (by decide))
  have Z3938 := (m.poolC true [42] [1, 2] 0 1 (by decide))
  have Z3950 := (m.poolC true [49] [1, 2] 0 1 (by decide))
  have Z3955 := (m.poolC true [50] [1, 2] 1 0 (by decide))
  have Z4050 := (m.poolC true [14, 21] [1] 1 0 (by decide))
  have Z4052 := (m.poolC true [14, 21] [2] 0 1 (by decide))
  have Z4053 := (m.poolC true [14, 22] [1] 0 0 (by decide))
  have Z4054 := (m.poolC true [14, 22] [1] 1 0 (by decide))
  have Z4055 := (m.poolC true [14, 22] [2] 0 0 (by decide))
  have Z4056 := (m.poolC true [14, 22] [2] 0 1 (by decide))
  have Z4057 := (m.poolC true [14, 25] [1] 0 0 (by decide))
  have Z4058 := (m.poolC true [14, 25] [1] 1 0 (by decide))
  have Z4059 := (m.poolC true [14, 25] [2] 0 0 (by decide))
  have Z4060 := (m.poolC true [14, 25] [2] 0 1 (by decide))
  have Z4065 := (m.poolC true [14, 28] [1] 0 0 (by decide))
  have Z4066 := (m.poolC true [14, 28] [1] 1 0 (by decide))
  have Z4067 := (m.poolC true [14, 28] [2] 0 0 (by decide))
  have Z4068 := (m.poolC true [14, 28] [2] 0 1 (by decide))
  have Z4073 := (m.poolC true [14, 37] [1] 0 0 (by decide))
  have Z4074 := (m.poolC true [14, 37] [1] 1 0 (by decide))
  have Z4076 := (m.poolC true [14, 37] [2] 0 1 (by decide))
  have Z4077 := (m.poolC true [14, 38] [1] 0 0 (by decide))
  have Z4078 := (m.poolC true [14, 38] [1] 1 0 (by decide))
  have Z4079 := (m.poolC true [14, 38] [2] 0 0 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4086 := (m.poolC true [14, 42] [1] 1 0 (by decide))
  have Z4087 := (m.poolC true [14, 42] [2] 0 0 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4090 := (m.poolC true [14, 44] [1] 1 0 (by decide))
  have Z4091 := (m.poolC true [14, 44] [2] 0 0 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4093 := (m.poolC true [14, 47] [1] 0 0 (by decide))
  have Z4094 := (m.poolC true [14, 47] [1] 1 0 (by decide))
  have Z4095 := (m.poolC true [14, 47] [2] 0 0 (by decide))
  have Z4096 := (m.poolC true [14, 47] [2] 0 1 (by decide))
  have Z4097 := (m.poolC true [14, 49] [1] 0 0 (by decide))
  have Z4098 := (m.poolC true [14, 49] [1] 1 0 (by decide))
  have Z4100 := (m.poolC true [14, 49] [2] 0 1 (by decide))
  have Z4101 := (m.poolC true [14, 50] [1] 0 0 (by decide))
  have Z4102 := (m.poolC true [14, 50] [1] 1 0 (by decide))
  have Z4103 := (m.poolC true [14, 50] [2] 0 0 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4105 := (m.poolC true [14, 55] [1] 0 0 (by decide))
  have Z4106 := (m.poolC true [14, 55] [1] 1 0 (by decide))
  have Z4107 := (m.poolC true [14, 55] [2] 0 0 (by decide))
  have Z4108 := (m.poolC true [14, 55] [2] 0 1 (by decide))
  have Z4109 := (m.poolC true [14, 59] [1] 0 0 (by decide))
  have Z4111 := (m.poolC true [14, 59] [2] 0 0 (by decide))
  have Z4112 := (m.poolC true [14, 59] [2] 0 1 (by decide))
  have Z4117 := (m.poolC true [14, 62] [1] 0 0 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4119 := (m.poolC true [14, 62] [2] 0 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4128 := (m.poolC true [21, 25] [2] 0 1 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4135 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4146 := (m.poolC true [21, 38] [1] 1 0 (by decide))
  have Z4148 := (m.poolC true [21, 38] [2] 0 1 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4160 := (m.poolC true [21, 44] [2] 0 1 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4168 := (m.poolC true [21, 49] [2] 0 1 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4172 := (m.poolC true [21, 50] [2] 0 1 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4180 := (m.poolC true [21, 59] [2] 0 1 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4208 := (m.poolC true [22, 37] [2] 0 1 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4212 := (m.poolC true [22, 38] [2] 0 1 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4236 := (m.poolC true [22, 50] [2] 0 1 (by decide))
  have Z4240 := (m.poolC true [22, 55] [2] 0 1 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4251 := (m.poolC true [22, 62] [2] 0 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4268 := (m.poolC true [25, 37] [2] 0 1 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4272 := (m.poolC true [25, 38] [2] 0 1 (by decide))
  have Z4280 := (m.poolC true [25, 42] [2] 0 1 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [2] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [2] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [2] 0 1 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [2] 0 1 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4491 := (m.poolC true [37, 49] [2] 0 0 (by decide))
  have Z4492 := (m.poolC true [37, 49] [2] 0 1 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4518 := (m.poolC true [38, 42] [1] 1 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4522 := (m.poolC true [38, 44] [1] 1 0 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4526 := (m.poolC true [38, 47] [1] 1 0 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4532 := (m.poolC true [38, 49] [2] 0 1 (by decide))
  have Z4534 := (m.poolC true [38, 50] [1] 1 0 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4544 := (m.poolC true [38, 59] [2] 0 1 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4551 := (m.poolC true [38, 62] [2] 0 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4619 := (m.poolC true [42, 62] [2] 0 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [1] 1 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [2] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4677 := (m.poolC true [49, 55] [1] 0 0 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 59] [2] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4700 := (m.poolC true [50, 59] [2] 0 1 (by decide))
  have Z4705 := (m.poolC true [50, 62] [1] 0 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [2] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4904 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [14, 21, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [14, 22, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [14, 22, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [14, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [14, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [14, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [14, 37, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [14, 37, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [14, 38, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [14, 38, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [14, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [14, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [14, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [14, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [14, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [14, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [14, 49, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [14, 50, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [14, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [21, 38, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [21, 38, 50] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [22, 49, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [37, 38, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [37, 38, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [38, 44, 50] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [38, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [38, 49, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [38, 50, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [38, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z6000 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6020 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6028 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6077 := (m.poolC false [6, 39] [48] 0 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6140 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6145 := (m.poolC false [9, 39] [48] 0 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6229 := (m.poolC false [10, 63] [48] 0 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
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
  have Z6333 := (m.poolC false [15, 45] [48] 0 0 (by decide))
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
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6377 := (m.poolC false [17, 39] [48] 0 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6425 := (m.poolC false [18, 39] [48] 0 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6509 := (m.poolC false [27, 39] [48] 0 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6524 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6565 := (m.poolC false [29, 63] [48] 0 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6577 := (m.poolC false [30, 39] [48] 0 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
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
  have Z6669 := (m.poolC false [39, 63] [48] 0 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6685 := (m.poolC false [43, 63] [48] 0 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6697 := (m.poolC false [45, 63] [48] 0 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6705 := (m.poolC false [46, 63] [48] 0 0 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 63] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 29, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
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
  intro h15 h42 h46 h62 h64 h78 h79 h91 h94 h96 h103 h106 h128
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u27 := (R u91 Z1341 91)
  have u32 := (R u96 Z1606 96)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u58 := (R u62 (R u57 (R u42 Z2952 42) 57) 62)
  have u61 := (R u62 (R u57 (R u53 Z3110 53) 57) 62)
  have u126 := (R u62 Z3158 62)
  have good : Claims4 f s34898 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3229,(R (R Z7722 u64 64) u128 128),(R u1 Z4 1)⟩,⟨Z916,Z4158,Z916,Z916⟩,⟨(R u65 Z1703 65),Z5299,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2459,Z6524,Z2459,Z2459⟩⟩,⟨⟨(R u68 Z168 68),Z3493,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1098,(R Z4526 u103 103),Z1098,Z1098⟩,⟨(R u117 Z1907 117),Z5690,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨Z2663,(R Z6819 u94 94),Z2663,Z2663⟩⟩,⟨⟨(R u68 Z379 68),Z3726,(R u68 Z379 68),(R u68 Z379 68)⟩,⟨Z1235,(R (R Z4914 u15 15) u79 79),Z1235,Z1235⟩,⟨Z2073,Z5958,Z2073,Z2073⟩,⟨(R u117 Z2751 117),(R (R (R Z7136 u64 64) u94 94) u128 128),(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u78 Z635 78),Z3886,(R u78 Z635 78),(R u78 Z635 78)⟩,⟨(R u91 Z1423 91),(R (R Z5030 u15 15) u79 79),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R u42 Z2254 42),(R Z6254 u94 94),(R u42 Z2254 42),(R u42 Z2254 42)⟩,⟨(R u121 Z2931 121),(R (R Z7482 u64 64) u128 128),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3321,(R (R Z7763 u46 46) u94 94),(R u65 Z25 65)⟩,⟨(R u4 Z976 4),Z4222,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R Z1764 u106 106),Z5390,(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨Z2493,Z6606,Z2493,Z2493⟩⟩,⟨⟨(R u65 Z202 65),Z3566,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1134,Z4604,Z1134,Z1134⟩,⟨Z1957,(R Z5725 u103 103),Z1957,Z1957⟩,⟨Z2684,(R (R Z6900 u64 64) u128 128),Z2684,Z2684⟩⟩,⟨⟨(R u65 Z430 65),Z3762,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1299,(R (R Z4934 u15 15) u79 79),Z1299,Z1299⟩,⟨(R u121 Z2125 121),Z6022,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u117 Z2785 117),(R Z7238 u94 94),(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨(R (R u78 Z702 78) u94 94),(R (R Z4060 u15 15) u79 79),(R (R u78 Z702 78) u94 94),(R (R u78 Z702 78) u94 94)⟩,⟨Z1458,(R (R Z5050 u15 15) u79 79),Z1458,Z1458⟩,⟨Z2293,Z6326,Z2293,Z2293⟩,⟨(R u121 Z2976 121),(R Z7528 u94 94),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3378,Z7821,(R u68 (R u65 Z63 65) 68)⟩,⟨(R u68 Z1013 68),Z4290,(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R Z1817 u103 103),(R Z5536 u103 103),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨Z2560,(R (R Z6672 u64 64) u128 128),Z2560,Z2560⟩⟩,⟨⟨(R u78 Z263 78),Z3620,(R u78 Z263 78),(R u78 Z263 78)⟩,⟨Z1172,Z4670,Z1172,Z1172⟩,⟨Z1984,Z5795,Z1984,Z1984⟩,⟨Z2709,(R Z6995 u94 94),Z2709,Z2709⟩⟩,⟨⟨(R Z541 u79 79),Z3803,(R Z541 u79 79),(R Z541 u79 79)⟩,⟨(R Z1337 u94 94),(R (R Z4971 u15 15) u79 79),(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨Z2198,Z6110,Z2198,Z2198⟩,⟨(R u117 Z2834 117),(R (R Z7331 u64 64) u128 128),(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨(R u96 Z804 96),(R (R Z4091 u15 15) u79 79),(R u96 Z804 96),(R u96 Z804 96)⟩,⟨(R u62 Z1509 62),Z5132,(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨Z2346,Z6378,Z2346,Z2346⟩,⟨(R u121 (R u91 Z3038 91) 121),(R (R (R Z7596 u64 64) u94 94) u128 128),(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3427,(R (R (R Z7850 u46 46) u64 64) u128 128),(R u4 Z152 4)⟩,⟨(R u117 Z1064 117),(R Z4472 u103 103),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u68 Z1857 68),(R Z5655 u103 103),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨Z2610,Z6716,Z2610,Z2610⟩⟩,⟨⟨(R u4 Z341 4),Z3683,(R u4 Z341 4),(R u4 Z341 4)⟩,⟨(R Z1207 u32 32),Z4700,(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨Z2036,Z5829,Z2036,Z2036⟩,⟨(R u53 Z2732 53),(R Z7043 u94 94),(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R u68 Z583 68),Z3862,(R u68 Z583 68),(R u68 Z583 68)⟩,⟨(R u91 Z1388 91),(R (R (R Z5003 u15 15) u79 79) u103 103),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2233,(R (R Z6168 u64 64) u128 128),Z2233,Z2233⟩,⟨Z2898,(R (R Z7433 u64 64) u128 128),Z2898,Z2898⟩⟩,⟨⟨Z885,(R (R Z4108 u15 15) u79 79),Z885,Z885⟩,⟨(R u96 Z1640 96),Z5177,(R u96 Z1640 96),(R u96 Z1640 96)⟩,⟨Z2415,(R (R Z6448 u64 64) u128 128),Z2415,Z2415⟩,⟨(R Z3099 u128 128),(R (R Z7672 u64 64) u128 128),(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R (R Z3234 u61 61) u64 64),(R (R (R Z7729 u46 46) u64 64) u128 128),(R u1 Z9 1)⟩,⟨(R Z941 u27 27),Z4170,(R Z941 u27 27),(R Z941 u27 27)⟩,⟨(R u42 Z1720 42),Z5333,(R u42 Z1720 42),(R u42 Z1720 42)⟩,⟨(R (R Z2475 u46 46) u64 64),(R Z6538 u94 94),(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩⟩,⟨⟨(R u68 Z172 68),Z3501,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1105,(R Z4534 u103 103),Z1105,Z1105⟩,⟨Z1924,Z5697,Z1924,Z1924⟩,⟨Z2668,(R (R Z6844 u46 46) u94 94),Z2668,Z2668⟩⟩,⟨⟨(R u1 Z395 1),Z3733,(R u1 Z395 1),(R u1 Z395 1)⟩,⟨(R u121 (R u91 Z1265 91) 121),(R (R Z4918 u15 15) u79 79),(R u121 (R u91 Z1265 91) 121),(R u121 (R u91 Z1265 91) 121)⟩,⟨(R Z2079 u103 103),Z5974,(R Z2079 u103 103),(R Z2079 u103 103)⟩,⟨(R u62 (R u53 Z2755 53) 62),(R (R Z7157 u64 64) u128 128),(R u62 (R u53 Z2755 53) 62),(R u62 (R u53 Z2755 53) 62)⟩⟩,⟨⟨(R u78 Z680 78),Z3938,(R u78 Z680 78),(R u78 Z680 78)⟩,⟨(R u96 (R u91 Z1427 91) 96),(R (R Z5035 u15 15) u79 79),(R u96 (R u91 Z1427 91) 96),(R u96 (R u91 Z1427 91) 96)⟩,⟨Z2267,(R Z6278 u46 46),Z2267,Z2267⟩,⟨(R u121 Z2935 121),(R (R Z7488 u64 64) u128 128),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3337,(R (R (R Z7768 u64 64) u94 94) u128 128),(R u65 Z29 65)⟩,⟨(R u4 Z984 4),Z4240,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1773,Z5403,Z1773,Z1773⟩,⟨Z2502,Z6634,Z2502,Z2502⟩⟩,⟨⟨(R u65 Z212 65),Z3585,(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1143,Z4622,Z1143,Z1143⟩,⟨Z1965,(R Z5735 u103 103),Z1965,Z1965⟩,⟨Z2692,Z6934,Z2692,Z2692⟩⟩,⟨⟨(R u42 Z450 42),Z3778,(R u42 Z450 42),(R u42 Z450 42)⟩,⟨(R Z1310 u58 58),(R (R (R Z4941 u15 15) u79 79) u103 103),(R Z1310 u58 58),(R Z1310 u58 58)⟩,⟨(R u42 Z2138 42),Z6042,(R u42 Z2138 42),(R u42 Z2138 42)⟩,⟨Z2806,(R (R Z7247 u64 64) u128 128),Z2806,Z2806⟩⟩,⟨⟨(R (R (R Z779 u14 14) u15 15) u32 32),(R (R Z4068 u15 15) u79 79),(R (R (R Z779 u14 14) u15 15) u32 32),(R (R (R Z779 u14 14) u15 15) u32 32)⟩,⟨(R Z1471 u61 61),Z5070,(R Z1471 u61 61),(R Z1471 u61 61)⟩,⟨Z2310,Z6338,Z2310,Z2310⟩,⟨(R u57 Z3000 57),(R (R Z7551 u64 64) u128 128),(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3385,(R (R (R Z7829 u46 46) u64 64) u128 128),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1023,Z4296,Z1023,Z1023⟩,⟨(R u4 Z1827 4),Z5559,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R Z2582 u58 58),(R (R Z6685 u64 64) u128 128),(R Z2582 u58 58),(R Z2582 u58 58)⟩⟩,⟨⟨Z277,Z3642,Z277,Z277⟩,⟨Z1178,Z4676,Z1178,Z1178⟩,⟨Z1990,Z5801,Z1990,Z1990⟩,⟨Z2715,(R (R Z7008 u64 64) u128 128),Z2715,Z2715⟩⟩,⟨⟨(R u4 Z554 4),Z3827,(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R u91 Z1370 91),(R (R Z4975 u15 15) u79 79),(R u91 Z1370 91),(R u91 Z1370 91)⟩,⟨Z2212,Z6126,Z2212,Z2212⟩,⟨(R u117 Z2847 117),(R (R Z7358 u46 46) u94 94),(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R u1 Z819 1),(R (R Z4095 u15 15) u79 79),(R u1 Z819 1),(R u1 Z819 1)⟩,⟨Z1568,(R Z5142 u103 103),Z1568,Z1568⟩,⟨(R u78 Z2383 78),Z6394,(R u78 Z2383 78),(R u78 Z2383 78)⟩,⟨Z3052,(R (R Z7622 u64 64) u128 128),Z3052,Z3052⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3443,(R u4 Z156 4),(R u4 Z156 4)⟩,⟨Z1070,Z4486,Z1070,Z1070⟩,⟨(R u68 Z1863 68),(R Z5659 u103 103),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨Z2623,(R Z6738 u94 94),Z2623,Z2623⟩⟩,⟨⟨(R u4 Z351 4),Z3691,(R u4 Z351 4),(R u4 Z351 4)⟩,⟨(R u96 Z1213 96),Z4718,(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨Z2046,Z5836,Z2046,Z2046⟩,⟨(R u117 Z2738 117),Z7071,(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R u68 Z590 68),Z3874,(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R u91 Z1392 91),(R (R (R Z5007 u15 15) u79 79) u103 103),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2237,Z6206,Z2237,Z2237⟩,⟨(R Z2907 u128 128),(R Z7447 u94 94),(R Z2907 u128 128),(R Z2907 u128 128)⟩⟩,⟨⟨Z890,(R (R Z4117 u15 15) u79 79),Z890,Z890⟩,⟨(R (R u96 (R Z1655 u94 94) 96) u128 128),Z5189,(R (R u96 (R Z1655 u94 94) 96) u128 128),(R (R u96 (R Z1655 u94 94) 96) u128 128)⟩,⟨(R Z2426 u15 15),Z6474,(R Z2426 u15 15),(R Z2426 u15 15)⟩,⟨(R Z3103 u128 128),(R (R (R Z7684 u46 46) u64 64) u128 128),(R Z3103 u128 128),(R Z3103 u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3257,(R Z7745 u94 94),(R u1 Z15 1)⟩,⟨(R u91 Z952 91),Z4186,(R u91 Z952 91),(R u91 Z952 91)⟩,⟨Z1739,(R Z5352 u103 103),Z1739,Z1739⟩,⟨(R (R Z2480 u46 46) u64 64),(R Z6550 u94 94),(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩⟩,⟨⟨(R u1 Z176 1),Z3531,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨(R Z1124 u94 94),(R Z4544 u103 103),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z1940,Z5702,Z1940,Z1940⟩,⟨Z2674,Z6867,Z2674,Z2674⟩⟩,⟨⟨(R u1 Z404 1),Z3739,(R u1 Z404 1),(R u1 Z404 1)⟩,⟨(R u121 (R u91 Z1274 91) 121),(R (R Z4925 u15 15) u79 79),(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨Z2083,(R Z5990 u94 94),Z2083,Z2083⟩,⟨(R u53 Z2759 53),(R (R Z7171 u64 64) u128 128),(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R u78 Z687 78),(R (R Z4052 u15 15) u79 79),(R u78 Z687 78),(R u78 Z687 78)⟩,⟨(R u96 Z1433 96),(R (R Z5039 u15 15) u79 79),(R u96 Z1433 96),(R u96 Z1433 96)⟩,⟨Z2276,(R (R Z6292 u64 64) u128 128),Z2276,Z2276⟩,⟨(R u121 Z2939 121),Z7510,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3353,(R (R (R Z7793 u46 46) u64 64) u128 128),(R u65 Z33 65)⟩,⟨(R u4 Z990 4),Z4266,(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z1789,Z5409,Z1789,Z1789⟩,⟨(R Z2506 u128 128),(R (R Z6650 u64 64) u128 128),(R Z2506 u128 128),(R Z2506 u128 128)⟩⟩,⟨⟨(R u65 Z219 65),Z3591,(R u65 Z219 65),(R u65 Z219 65)⟩,⟨Z1155,Z4630,Z1155,Z1155⟩,⟨Z1971,(R Z5742 u103 103),Z1971,Z1971⟩,⟨Z2697,Z6957,Z2697,Z2697⟩⟩,⟨⟨(R u78 Z478 78),Z3786,(R u78 Z478 78),(R u78 Z478 78)⟩,⟨Z1317,(R (R Z4946 u15 15) u79 79),Z1317,Z1317⟩,⟨(R (R (R u42 Z2159 42) u46 46) u58 58),Z6074,(R (R (R u42 Z2159 42) u46 46) u58 58),(R (R (R u42 Z2159 42) u46 46) u58 58)⟩,⟨(R u53 Z2810 53),(R (R Z7277 u64 64) u128 128),(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R (R Z783 u15 15) u32 32),(R (R (R Z4077 u15 15) u79 79) u103 103),(R (R Z783 u15 15) u32 32),(R (R Z783 u15 15) u32 32)⟩,⟨Z1487,Z5081,Z1487,Z1487⟩,⟨(R (R Z2320 u46 46) u61 61),Z6350,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨(R u57 Z3011 57),(R (R Z7565 u64 64) u128 128),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3413,(R (R Z7836 u64 64) u128 128),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u53 Z1038 53),Z4374,(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u4 Z1834 4),Z5568,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2600,(R (R (R Z6697 u46 46) u64 64) u128 128),Z2600,Z2600⟩⟩,⟨⟨(R Z328 u79 79),Z3649,(R Z328 u79 79),(R Z328 u79 79)⟩,⟨Z1182,Z4680,Z1182,Z1182⟩,⟨Z2001,Z5818,Z2001,Z2001⟩,⟨(R u53 Z2721 53),(R (R Z7026 u64 64) u128 128),(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨(R u4 Z561 4),Z3835,(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R u91 Z1377 91),(R (R Z4993 u15 15) u79 79),(R u91 Z1377 91),(R u91 Z1377 91)⟩,⟨Z2219,Z6145,Z2219,Z2219⟩,⟨Z2878,(R (R Z7391 u64 64) u128 128),Z2878,Z2878⟩⟩,⟨⟨(R u65 Z845 65),(R (R Z4100 u15 15) u79 79),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u96 Z1583 96),Z5162,(R u96 Z1583 96),(R u96 Z1583 96)⟩,⟨Z2402,Z6406,Z2402,Z2402⟩,⟨(R (R Z3074 u58 58) u64 64),(R (R Z7632 u64 64) u128 128),(R (R Z3074 u58 58) u64 64),(R (R Z3074 u58 58) u64 64)⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3470,(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z1081,Z4494,Z1081,Z1081⟩,⟨(R u53 Z1874 53),Z5674,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨Z2639,(R (R Z6778 u64 64) u128 128),Z2639,Z2639⟩⟩,⟨⟨(R u68 Z365 68),Z3710,(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1218,Z4727,Z1218,Z1218⟩,⟨Z2053,Z5844,Z2053,Z2053⟩,⟨(R u117 Z2742 117),(R Z7091 u46 46),(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨Z618,Z3878,Z618,Z618⟩,⟨Z1410,(R (R Z5021 u15 15) u79 79),Z1410,Z1410⟩,⟨Z2241,Z6222,Z2241,Z2241⟩,⟨(R Z2911 u128 128),Z7466,(R Z2911 u128 128),(R Z2911 u128 128)⟩⟩,⟨⟨Z901,Z4122,Z901,Z901⟩,⟨Z1659,(R Z5259 u103 103),Z1659,Z1659⟩,⟨Z2439,(R (R Z6490 u64 64) u128 128),Z2439,Z2439⟩,⟨(R u121 (R u117 Z3149 117) 121),(R (R Z7693 u46 46) u94 94),(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z3261 u128 128),(R (R Z7755 u46 46) u94 94),(R u65 Z21 65)⟩,⟨(R u91 Z961 91),Z4208,(R u91 Z961 91),(R u91 Z961 91)⟩,⟨(R Z1760 u106 106),Z5360,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨Z2485,(R (R (R Z6565 u64 64) u94 94) u128 128),Z2485,Z2485⟩⟩,⟨⟨(R u1 Z186 1),Z3545,(R u1 Z186 1),(R u1 Z186 1)⟩,⟨(R Z1128 u94 94),Z4590,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R Z1949 u46 46),(R Z5719 u103 103),(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨Z2679,(R Z6878 u46 46),Z2679,Z2679⟩⟩,⟨⟨(R u65 Z422 65),Z3756,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u121 Z1280 121),(R (R Z4930 u15 15) u79 79),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u57 (R u42 Z2093 42) 57),Z6006,(R u57 (R u42 Z2093 42) 57),(R u57 (R u42 Z2093 42) 57)⟩,⟨(R u53 Z2763 53),(R (R Z7201 u64 64) u128 128),(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R u78 Z696 78),(R (R Z4056 u15 15) u79 79),(R u78 Z696 78),(R u78 Z696 78)⟩,⟨Z1447,(R (R Z5044 u15 15) u79 79),Z1447,Z1447⟩,⟨(R Z2289 u106 106),Z6306,(R Z2289 u106 106),(R Z2289 u106 106)⟩,⟨(R u121 Z2943 121),Z7520,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3372,(R (R Z7807 u64 64) u128 128),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u68 Z1006 68),Z4280,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R Z1813 u103 103),Z5526,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6662,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩⟩,⟨⟨(R Z250 u14 14),Z3603,(R Z250 u14 14),(R Z250 u14 14)⟩,⟨Z1162,Z4646,Z1162,Z1162⟩,⟨Z1975,(R Z5747 u103 103),Z1975,Z1975⟩,⟨Z2704,(R Z6972 u94 94),Z2704,Z2704⟩⟩,⟨⟨(R Z515 u15 15),Z3794,(R Z515 u15 15),(R Z515 u15 15)⟩,⟨Z1330,(R (R Z4951 u15 15) u79 79),Z1330,Z1330⟩,⟨Z2189,(R Z6086 u46 46),Z2189,Z2189⟩,⟨(R u53 Z2820 53),(R (R Z7291 u64 64) u128 128),(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R u96 (R u78 Z798 78) 96),(R (R Z4086 u15 15) u79 79),(R u96 (R u78 Z798 78) 96),(R u96 (R u78 Z798 78) 96)⟩,⟨(R Z1498 u94 94),Z5109,(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨Z2336,Z6370,Z2336,Z2336⟩,⟨(R u121 Z3028 121),(R (R Z7577 u64 64) u128 128),(R u121 Z3028 121),(R u121 Z3028 121)⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3420,(R (R Z7842 u64 64) u128 128),(R u4 Z144 4)⟩,⟨(R u117 Z1056 117),Z4406,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u68 Z1848 68),Z5573,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2606,(R (R Z6705 u64 64) u128 128),Z2606,Z2606⟩⟩,⟨⟨Z334,Z3675,Z334,Z334⟩,⟨Z1198,Z4690,Z1198,Z1198⟩,⟨Z2031,Z5823,Z2031,Z2031⟩,⟨(R u53 Z2726 53),(R (R Z7035 u64 64) u128 128),(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨(R u68 Z574 68),Z3858,(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R u91 Z1384 91),(R (R Z4997 u15 15) u79 79),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2224,Z6158,Z2224,Z2224⟩,⟨(R Z2884 u64 64),(R Z7401 u94 94),(R Z2884 u64 64),(R Z2884 u64 64)⟩⟩,⟨⟨Z875,(R (R Z4104 u15 15) u79 79),Z875,Z875⟩,⟨(R u91 Z1590 91),Z5169,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2407,Z6430,Z2407,Z2407⟩,⟨Z3088,(R Z7649 u94 94),Z3088,Z3088⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3475,(R u68 Z164 68),(R u68 Z164 68)⟩,⟨Z1088,(R Z4518 u103 103),Z1088,Z1088⟩,⟨(R u53 Z1887 53),Z5686,(R u53 Z1887 53),(R u53 Z1887 53)⟩,⟨Z2659,Z6800,Z2659,Z2659⟩⟩,⟨⟨(R u68 Z372 68),Z3718,(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1224,(R (R Z4909 u15 15) u79 79),Z1224,Z1224⟩,⟨Z2068,Z5856,Z2068,Z2068⟩,⟨(R u117 Z2747 117),(R Z7118 u94 94),(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R u78 Z631 78),Z3882,(R u78 Z631 78),(R u78 Z631 78)⟩,⟨(R (R Z1419 u27 27) u32 32),(R (R Z5025 u15 15) u79 79),(R (R Z1419 u27 27) u32 32),(R (R Z1419 u27 27) u32 32)⟩,⟨Z2248,(R (R Z6232 u64 64) u128 128),Z2248,Z2248⟩,⟨(R u57 Z2926 57),(R Z7475 u46 46),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨Z911,Z4135,Z911,Z911⟩,⟨(R u65 Z1692 65),Z5284,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R (R Z2451 u79 79) u103 103),Z6506,(R (R Z2451 u79 79) u103 103),(R (R Z2451 u79 79) u103 103)⟩,⟨(R (R u62 (R (R Z3182 u46 46) u61 61) 62) u64 64),(R (R Z7711 u64 64) u128 128),(R (R u62 (R (R Z3182 u46 46) u61 61) 62) u64 64),(R (R u62 (R (R Z3182 u46 46) u61 61) 62) u64 64)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3231,Z7724,(R u1 Z5 1)⟩,⟨Z917,Z4160,Z917,Z917⟩,⟨Z1706,Z5302,Z1706,Z1706⟩,⟨Z2461,Z6526,Z2461,Z2461⟩⟩,⟨⟨(R u68 Z169 68),Z3495,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1100,(R Z4528 u103 103),Z1100,Z1100⟩,⟨(R u117 Z1914 117),Z5693,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨Z2665,Z6826,Z2665,Z2665⟩⟩,⟨⟨Z387,Z3727,Z387,Z387⟩,⟨(R u57 Z1242 57),(R (R Z4915 u15 15) u79 79),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2076,Z5962,Z2076,Z2076⟩,⟨(R u117 Z2752 117),(R (R Z7144 u64 64) u128 128),(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨Z645,(R (R Z3898 u15 15) u79 79),Z645,Z645⟩,⟨(R u91 Z1424 91),(R (R Z5031 u15 15) u79 79),(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R u42 Z2255 42),Z6266,(R u42 Z2255 42),(R u42 Z2255 42)⟩,⟨(R u121 Z2932 121),(R Z7483 u46 46),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3323,(R (R (R (R Z7765 u46 46) u64 64) u94 94) u128 128),(R u65 Z26 65)⟩,⟨(R u4 Z978 4),Z4230,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1765,Z5394,Z1765,Z1765⟩,⟨Z2495,Z6622,Z2495,Z2495⟩⟩,⟨⟨(R u65 Z206 65),Z3581,(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1135,Z4608,Z1135,Z1135⟩,⟨Z1961,(R Z5727 u103 103),Z1961,Z1961⟩,⟨Z2689,Z6910,Z2689,Z2689⟩⟩,⟨⟨(R u65 Z431 65),Z3763,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1300,(R (R Z4936 u15 15) u79 79),Z1300,Z1300⟩,⟨(R u121 Z2126 121),(R (R Z6026 u64 64) u128 128),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u117 Z2786 117),Z7241,(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨(R (R u78 Z703 78) u94 94),(R (R Z4065 u15 15) u79 79),(R (R u78 Z703 78) u94 94),(R (R u78 Z703 78) u94 94)⟩,⟨Z1461,(R (R Z5051 u15 15) u79 79),Z1461,Z1461⟩,⟨(R Z2294 u106 106),Z6330,(R Z2294 u106 106),(R Z2294 u106 106)⟩,⟨(R u121 Z2981 121),(R (R (R Z7530 u64 64) u94 94) u128 128),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3380,(R (R Z7822 u64 64) u128 128),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u68 Z1015 68),Z4291,(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z1818,(R Z5541 u103 103),Z1818,Z1818⟩,⟨Z2573,(R Z6674 u46 46),Z2573,Z2573⟩⟩,⟨⟨(R u78 Z268 78),Z3633,(R u78 Z268 78),(R u78 Z268 78)⟩,⟨Z1175,Z4671,Z1175,Z1175⟩,⟨Z1985,Z5796,Z1985,Z1985⟩,⟨Z2710,(R Z6998 u94 94),Z2710,Z2710⟩⟩,⟨⟨Z546,Z3806,Z546,Z546⟩,⟨Z1338,(R (R Z4972 u15 15) u79 79),Z1338,Z1338⟩,⟨Z2204,Z6114,Z2204,Z2204⟩,⟨(R u117 Z2836 117),(R Z7333 u94 94),(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩,⟨⟨Z811,(R (R Z4092 u15 15) u79 79),Z811,Z811⟩,⟨(R u62 Z1518 62),Z5134,(R u62 Z1518 62),(R u62 Z1518 62)⟩,⟨Z2347,Z6382,Z2347,Z2347⟩,⟨(R u121 Z3039 121),(R (R Z7604 u64 64) u128 128),(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3428,(R (R (R Z7851 u46 46) u64 64) u128 128),(R u4 Z153 4)⟩,⟨(R u117 Z1065 117),Z4478,(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R u68 Z1859 68),(R Z5656 u103 103),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨Z2611,(R Z6721 u94 94),Z2611,Z2611⟩⟩,⟨⟨(R u4 Z345 4),Z3684,(R u4 Z345 4),(R u4 Z345 4)⟩,⟨(R Z1208 u32 32),Z4705,(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨Z2038,Z5831,Z2038,Z2038⟩,⟨(R u53 Z2735 53),(R (R Z7052 u64 64) u128 128),(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R u68 Z586 68),Z3866,(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R u91 Z1389 91),(R (R (R Z5004 u15 15) u79 79) u103 103),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2234,Z6174,Z2234,Z2234⟩,⟨Z2901,(R Z7434 u94 94),Z2901,Z2901⟩⟩,⟨⟨Z887,(R (R Z4109 u15 15) u79 79),Z887,Z887⟩,⟨(R u96 Z1649 96),Z5179,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨Z2418,Z6450,Z2418,Z2418⟩,⟨(R Z3100 u128 128),(R Z7674 u46 46),(R Z3100 u128 128),(R Z3100 u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z3235 u61 61) u64 64),(R (R Z7731 u64 64) u128 128),(R u1 Z12 1)⟩,⟨(R Z942 u27 27),Z4172,(R Z942 u27 27),(R Z942 u27 27)⟩,⟨(R u42 Z1726 42),Z5334,(R u42 Z1726 42),(R u42 Z1726 42)⟩,⟨(R (R Z2477 u46 46) u64 64),(R Z6542 u94 94),(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩⟩,⟨⟨(R u68 Z173 68),Z3503,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1114,(R Z4536 u103 103),Z1114,Z1114⟩,⟨Z1928,Z5698,Z1928,Z1928⟩,⟨Z2671,(R Z6845 u94 94),Z2671,Z2671⟩⟩,⟨⟨(R u1 Z396 1),Z3735,(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R u121 Z1268 121),(R (R Z4920 u15 15) u79 79),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R Z2080 u103 103),Z5978,(R Z2080 u103 103),(R Z2080 u103 103)⟩,⟨(R u53 Z2756 53),(R Z7159 u46 46),(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R u78 Z682 78),Z3950,(R u78 Z682 78),(R u78 Z682 78)⟩,⟨(R u91 Z1429 91),(R (R Z5036 u15 15) u79 79),(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2273,Z6284,Z2273,Z2273⟩,⟨(R u121 Z2936 121),(R (R Z7500 u64 64) u128 128),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3341,(R (R Z7781 u64 64) u128 128),(R u65 Z30 65)⟩,⟨(R u4 Z986 4),Z4242,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z1782,Z5404,Z1782,Z1782⟩,⟨(R Z2503 u128 128),(R Z6638 u46 46),(R Z2503 u128 128),(R Z2503 u128 128)⟩⟩,⟨⟨(R u65 Z213 65),Z3586,(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1146,Z4624,Z1146,Z1146⟩,⟨Z1966,(R Z5737 u103 103),Z1966,Z1966⟩,⟨Z2693,(R Z6936 u94 94),Z2693,Z2693⟩⟩,⟨⟨(R u42 Z456 42),Z3780,(R u42 Z456 42),(R u42 Z456 42)⟩,⟨(R Z1311 u58 58),(R (R Z4943 u15 15) u79 79),(R Z1311 u58 58),(R Z1311 u58 58)⟩,⟨(R u42 Z2140 42),Z6046,(R u42 Z2140 42),(R u42 Z2140 42)⟩,⟨(R u53 Z2807 53),(R (R Z7253 u46 46) u94 94),(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R (R Z780 u14 14) u15 15),(R (R Z4073 u15 15) u79 79),(R (R Z780 u14 14) u15 15),(R (R Z780 u14 14) u15 15)⟩,⟨(R Z1472 u61 61),Z5076,(R Z1472 u61 61),(R Z1472 u61 61)⟩,⟨(R (R Z2316 u46 46) u61 61),Z6342,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨(R u57 Z3001 57),(R Z7557 u46 46),(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3386,(R (R Z7831 u64 64) u128 128),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u53 Z1027 53),Z4302,(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R u4 Z1828 4),Z5560,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R Z2585 u58 58),(R (R Z6686 u64 64) u128 128),(R Z2585 u58 58),(R Z2585 u58 58)⟩⟩,⟨⟨Z291,Z3644,Z291,Z291⟩,⟨Z1179,Z4677,Z1179,Z1179⟩,⟨Z1995,Z5802,Z1995,Z1995⟩,⟨Z2716,(R (R Z7015 u64 64) u128 128),Z2716,Z2716⟩⟩,⟨⟨(R u4 Z555 4),Z3829,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R u91 Z1372 91),(R (R Z4976 u15 15) u79 79),(R u91 Z1372 91),(R u91 Z1372 91)⟩,⟨Z2213,(R Z6130 u94 94),Z2213,Z2213⟩,⟨(R Z2857 u103 103),(R (R (R Z7361 u64 64) u94 94) u128 128),(R Z2857 u103 103),(R Z2857 u103 103)⟩⟩,⟨⟨Z833,(R (R Z4096 u15 15) u79 79),Z833,Z833⟩,⟨(R (R (R Z1578 u15 15) u27 27) u32 32),(R Z5143 u103 103),(R (R (R Z1578 u15 15) u27 27) u32 32),(R (R (R Z1578 u15 15) u27 27) u32 32)⟩,⟨(R u78 Z2389 78),(R (R Z6398 u64 64) u128 128),(R u78 Z2389 78),(R u78 Z2389 78)⟩,⟨Z3060,(R (R Z7626 u64 64) u128 128),Z3060,Z3060⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3445,(R u4 Z157 4),(R u4 Z157 4)⟩,⟨Z1076,Z4490,Z1076,Z1076⟩,⟨(R u68 Z1864 68),(R Z5660 u103 103),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨Z2632,(R Z6744 u46 46),Z2632,Z2632⟩⟩,⟨⟨(R u4 Z352 4),Z3692,(R u4 Z352 4),(R u4 Z352 4)⟩,⟨Z1215,Z4719,Z1215,Z1215⟩,⟨Z2047,Z5838,Z2047,Z2047⟩,⟨(R u117 Z2739 117),(R Z7072 u94 94),(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨(R u68 Z592 68),Z3875,(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R u91 Z1393 91),(R (R (R Z5008 u15 15) u79 79) u103 103),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2238,Z6210,Z2238,Z2238⟩,⟨Z2908,(R (R (R Z7452 u64 64) u94 94) u128 128),Z2908,Z2908⟩⟩,⟨⟨Z895,(R (R Z4118 u15 15) u79 79),Z895,Z895⟩,⟨(R (R u96 (R Z1656 u94 94) 96) u128 128),Z5205,(R (R u96 (R Z1656 u94 94) 96) u128 128),(R (R u96 (R Z1656 u94 94) 96) u128 128)⟩,⟨Z2428,(R Z6478 u46 46),Z2428,Z2428⟩,⟨(R Z3104 u128 128),(R (R Z7686 u64 64) u128 128),(R Z3104 u128 128),(R Z3104 u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z3258 u128 128),(R (R (R Z7747 u64 64) u94 94) u128 128),(R u1 Z17 1)⟩,⟨(R u91 Z954 91),Z4190,(R u91 Z954 91),(R u91 Z954 91)⟩,⟨Z1741,Z5356,Z1741,Z1741⟩,⟨Z2481,(R (R Z6554 u46 46) u94 94),Z2481,Z2481⟩⟩,⟨⟨(R u1 Z180 1),Z3534,(R u1 Z180 1),(R u1 Z180 1)⟩,⟨Z1125,(R Z4550 u103 103),Z1125,Z1125⟩,⟨(R Z1945 u46 46),Z5704,(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨Z2675,(R (R Z6868 u64 64) u128 128),Z2675,Z2675⟩⟩,⟨⟨(R u65 Z415 65),Z3750,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u121 (R u91 Z1276 91) 121),(R (R (R Z4926 u15 15) u79 79) u103 103),(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨(R u57 (R u42 Z2086 42) 57),Z5994,(R u57 (R u42 Z2086 42) 57),(R u57 (R u42 Z2086 42) 57)⟩,⟨(R u53 Z2760 53),(R (R Z7172 u64 64) u128 128),(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R u78 Z689 78),(R (R Z4053 u15 15) u79 79),(R u78 Z689 78),(R u78 Z689 78)⟩,⟨Z1435,(R (R Z5041 u15 15) u79 79),Z1435,Z1435⟩,⟨Z2278,Z6294,Z2278,Z2278⟩,⟨(R u121 Z2940 121),(R (R Z7511 u64 64) u128 128),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3355,(R (R Z7796 u64 64) u128 128),(R u65 Z34 65)⟩,⟨(R u68 Z999 68),Z4268,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1790,Z5412,Z1790,Z1790⟩,⟨(R u57 (R u53 Z2512 53) 57),(R (R Z6652 u64 64) u128 128),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩⟩,⟨⟨Z225,Z3593,Z225,Z225⟩,⟨Z1158,Z4632,Z1158,Z1158⟩,⟨Z1972,(R Z5743 u103 103),Z1972,Z1972⟩,⟨Z2698,(R (R Z6958 u64 64) u128 128),Z2698,Z2698⟩⟩,⟨⟨(R Z490 u106 106),Z3787,(R Z490 u106 106),(R Z490 u106 106)⟩,⟨Z1322,(R (R Z4947 u15 15) u79 79),Z1322,Z1322⟩,⟨(R (R u42 Z2160 42) u58 58),Z6077,(R (R u42 Z2160 42) u58 58),(R (R u42 Z2160 42) u58 58)⟩,⟨(R u53 Z2817 53),(R (R Z7282 u64 64) u128 128),(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R (R Z784 u14 14) u32 32),(R (R (R Z4078 u15 15) u79 79) u103 103),(R (R Z784 u14 14) u32 32),(R (R Z784 u14 14) u32 32)⟩,⟨(R Z1495 u94 94),Z5082,(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨Z2322,Z6354,Z2322,Z2322⟩,⟨(R u57 Z3013 57),(R (R Z7566 u64 64) u128 128),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3415,(R Z7837 u46 46),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u53 Z1041 53),(R Z4380 u103 103),(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨(R u4 Z1836 4),Z5569,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2601,(R (R (R Z6698 u46 46) u64 64) u128 128),Z2601,Z2601⟩⟩,⟨⟨(R (R Z329 u79 79) u103 103),Z3651,(R (R Z329 u79 79) u103 103),(R (R Z329 u79 79) u103 103)⟩,⟨Z1186,Z4682,Z1186,Z1186⟩,⟨Z2002,Z5819,Z2002,Z2002⟩,⟨(R u53 Z2722 53),(R (R Z7030 u64 64) u128 128),(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨(R u4 Z563 4),Z3837,(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R u91 Z1378 91),(R (R Z4994 u15 15) u79 79),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2220,Z6146,Z2220,Z2220⟩,⟨(R Z2880 u64 64),(R (R (R Z7394 u46 46) u64 64) u128 128),(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨Z859,(R (R Z4101 u15 15) u79 79),Z859,Z859⟩,⟨(R u96 (R u91 Z1584 91) 96),Z5164,(R u96 (R u91 Z1584 91) 96),(R u96 (R u91 Z1584 91) 96)⟩,⟨Z2403,Z6422,Z2403,Z2403⟩,⟨(R (R Z3075 u58 58) u64 64),Z7641,(R (R Z3075 u58 58) u64 64),(R (R Z3075 u58 58) u64 64)⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3471,(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z1082,Z4498,Z1082,Z1082⟩,⟨(R u53 Z1879 53),Z5675,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨Z2645,Z6787,Z2645,Z2645⟩⟩,⟨⟨(R u68 Z366 68),Z3712,(R u68 Z366 68),(R u68 Z366 68)⟩,⟨(R u96 Z1219 96),(R (R Z4904 u15 15) u79 79),(R u96 Z1219 96),(R u96 Z1219 96)⟩,⟨Z2055,Z5846,Z2055,Z2055⟩,⟨(R u117 Z2743 117),(R (R Z7094 u64 64) u128 128),(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨Z619,Z3879,Z619,Z619⟩,⟨(R (R Z1415 u27 27) u32 32),(R (R Z5022 u15 15) u79 79),(R (R Z1415 u27 27) u32 32),(R (R Z1415 u27 27) u32 32)⟩,⟨Z2242,Z6226,Z2242,Z2242⟩,⟨(R u57 Z2920 57),(R (R Z7467 u64 64) u128 128),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨Z903,Z4126,Z903,Z903⟩,⟨(R u1 Z1663 1),(R Z5264 u103 103),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R Z2448 u103 103),(R (R Z6492 u64 64) u128 128),(R Z2448 u103 103),(R Z2448 u103 103)⟩,⟨(R (R u62 (R (R (R Z3179 u46 46) u58 58) u61 61) 62) u64 64),(R Z7695 u94 94),(R (R u62 (R (R (R Z3179 u46 46) u58 58) u61 61) 62) u64 64),(R (R u62 (R (R (R Z3179 u46 46) u58 58) u61 61) 62) u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3263,(R Z7756 u94 94),(R u65 Z22 65)⟩,⟨Z966,(R Z4210 u103 103),Z966,Z966⟩,⟨Z1761,(R Z5366 u103 103),Z1761,Z1761⟩,⟨Z2487,(R (R (R Z6566 u64 64) u94 94) u128 128),Z2487,Z2487⟩⟩,⟨⟨(R u1 Z187 1),Z3546,(R u1 Z187 1),(R u1 Z187 1)⟩,⟨Z1129,Z4592,Z1129,Z1129⟩,⟨(R Z1950 u46 46),(R Z5720 u103 103),(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨Z2680,(R (R (R Z6880 u46 46) u64 64) u128 128),Z2680,Z2680⟩⟩,⟨⟨(R u65 Z424 65),Z3758,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1288,(R (R Z4931 u15 15) u79 79),Z1288,Z1288⟩,⟨(R u57 Z2095 57),Z6010,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u117 Z2780 117),(R (R Z7214 u64 64) u128 128),(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩,⟨⟨(R (R u78 Z699 78) u94 94),(R (R Z4057 u15 15) u79 79),(R (R u78 Z699 78) u94 94),(R (R u78 Z699 78) u94 94)⟩,⟨Z1448,(R (R Z5046 u15 15) u79 79),Z1448,Z1448⟩,⟨(R Z2290 u106 106),(R Z6310 u94 94),(R Z2290 u106 106),(R Z2290 u106 106)⟩,⟨(R u121 Z2944 121),(R (R Z7521 u64 64) u128 128),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3373,(R Z7812 u46 46),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u68 Z1008 68),Z4282,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R Z1814 u103 103),Z5529,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6666,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩⟩,⟨⟨Z251,Z3609,Z251,Z251⟩,⟨Z1163,Z4648,Z1163,Z1163⟩,⟨Z1976,(R Z5749 u103 103),Z1976,Z1976⟩,⟨Z2705,Z6976,Z2705,Z2705⟩⟩,⟨⟨(R (R Z518 u15 15) u27 27),Z3799,(R (R Z518 u15 15) u27 27),(R (R Z518 u15 15) u27 27)⟩,⟨Z1334,(R (R Z4967 u15 15) u79 79),Z1334,Z1334⟩,⟨Z2194,(R (R Z6098 u64 64) u128 128),Z2194,Z2194⟩,⟨(R u53 Z2821 53),(R (R Z7292 u64 64) u128 128),(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u78 Z799 78),(R (R Z4087 u15 15) u79 79),(R u78 Z799 78),(R u78 Z799 78)⟩,⟨Z1499,Z5112,Z1499,Z1499⟩,⟨Z2342,Z6372,Z2342,Z2342⟩,⟨(R u121 (R u91 Z3029 91) 121),Z7586,(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3422,(R Z7843 u46 46),(R u4 Z145 4)⟩,⟨(R u117 Z1058 117),Z4410,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u68 Z1851 68),Z5576,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨Z2607,(R (R Z6706 u64 64) u128 128),Z2607,Z2607⟩⟩,⟨⟨(R u4 Z335 4),Z3677,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R Z1203 u32 32),Z4694,(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨Z2032,Z5824,Z2032,Z2032⟩,⟨(R u53 Z2728 53),(R (R Z7036 u64 64) u128 128),(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R u68 Z577 68),Z3859,(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R u91 Z1385 91),(R (R Z4998 u15 15) u79 79),(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2225,Z6160,Z2225,Z2225⟩,⟨(R Z2885 u64 64),(R (R Z7410 u64 64) u128 128),(R Z2885 u64 64),(R Z2885 u64 64)⟩⟩,⟨⟨Z877,(R (R Z4105 u15 15) u79 79),Z877,Z877⟩,⟨(R u91 Z1592 91),Z5171,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2409,Z6440,Z2409,Z2409⟩,⟨Z3092,(R (R (R Z7651 u64 64) u94 94) u128 128),Z3092,Z3092⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3486,(R u68 Z165 68),(R u68 Z165 68)⟩,⟨Z1090,(R Z4520 u103 103),Z1090,Z1090⟩,⟨(R u53 Z1888 53),Z5687,(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨Z2660,Z6803,Z2660,Z2660⟩⟩,⟨⟨(R u68 Z373 68),Z3719,(R u68 Z373 68),(R u68 Z373 68)⟩,⟨(R u96 Z1226 96),(R (R (R Z4910 u15 15) u79 79) u103 103),(R u96 Z1226 96),(R u96 Z1226 96)⟩,⟨Z2070,Z5859,Z2070,Z2070⟩,⟨(R u117 Z2748 117),(R Z7124 u46 46),(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u78 Z632 78),Z3883,(R u78 Z632 78),(R u78 Z632 78)⟩,⟨(R Z1420 u32 32),(R (R Z5026 u15 15) u79 79),(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨Z2249,Z6234,Z2249,Z2249⟩,⟨(R u57 Z2928 57),Z7477,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨Z913,Z4142,Z913,Z913⟩,⟨(R u65 Z1694 65),Z5289,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R (R Z2452 u79 79) u103 103),Z6509,(R (R Z2452 u79 79) u103 103),(R (R Z2452 u79 79) u103 103)⟩,⟨(R u62 (R (R (R Z3183 u46 46) u58 58) u61 61) 62),Z7713,(R u62 (R (R (R Z3183 u46 46) u58 58) u61 61) 62),(R u62 (R (R (R Z3183 u46 46) u58 58) u61 61) 62)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z3232 u61 61) u64 64),(R (R Z7726 u64 64) u128 128),(R u1 Z7 1)⟩,⟨Z924,Z4166,Z924,Z924⟩,⟨Z1712,Z5309,Z1712,Z1712⟩,⟨Z2463,(R (R Z6530 u64 64) u128 128),Z2463,Z2463⟩⟩,⟨⟨(R u68 Z170 68),Z3498,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1101,(R Z4530 u103 103),Z1101,Z1101⟩,⟨(R u117 Z1917 117),Z5694,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨Z2666,(R (R Z6828 u64 64) u128 128),Z2666,Z2666⟩⟩,⟨⟨(R u1 Z389 1),Z3729,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u57 Z1253 57),(R (R Z4916 u15 15) u79 79),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R Z2077 u103 103),Z5966,(R Z2077 u103 103),(R Z2077 u103 103)⟩,⟨Z2753,(R Z7148 u46 46),Z2753,Z2753⟩⟩,⟨⟨(R Z651 u79 79),Z3906,(R Z651 u79 79),(R Z651 u79 79)⟩,⟨(R u96 (R u91 Z1425 91) 96),(R (R Z5032 u15 15) u79 79),(R u96 (R u91 Z1425 91) 96),(R u96 (R u91 Z1425 91) 96)⟩,⟨(R u42 Z2258 42),Z6270,(R u42 Z2258 42),(R u42 Z2258 42)⟩,⟨(R u121 Z2933 121),(R (R (R Z7485 u46 46) u64 64) u128 128),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3325,(R Z7766 u94 94),(R u65 Z27 65)⟩,⟨(R u4 Z980 4),Z4234,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1770,Z5398,Z1770,Z1770⟩,⟨Z2498,(R (R Z6626 u64 64) u128 128),Z2498,Z2498⟩⟩,⟨⟨(R u65 Z207 65),Z3582,(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1137,Z4612,Z1137,Z1137⟩,⟨Z1963,(R Z5729 u103 103),Z1963,Z1963⟩,⟨Z2690,(R (R Z6916 u64 64) u128 128),Z2690,Z2690⟩⟩,⟨⟨Z436,Z3775,Z436,Z436⟩,⟨Z1302,(R (R Z4938 u15 15) u79 79),Z1302,Z1302⟩,⟨(R u121 Z2128 121),(R (R Z6028 u64 64) u128 128),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u117 Z2789 117),Z7243,(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨(R (R u78 Z704 78) u94 94),(R (R Z4066 u15 15) u79 79),(R (R u78 Z704 78) u94 94),(R (R u78 Z704 78) u94 94)⟩,⟨(R Z1469 u61 61),(R (R Z5053 u15 15) u79 79),(R Z1469 u61 61),(R Z1469 u61 61)⟩,⟨Z2295,(R Z6333 u46 46),Z2295,Z2295⟩,⟨(R (R Z2998 u106 106) u126 126),(R (R Z7538 u64 64) u128 128),(R (R Z2998 u106 106) u126 126),(R (R Z2998 u106 106) u126 126)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3382,(R (R Z7826 u64 64) u128 128),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u68 Z1016 68),Z4292,(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u4 Z1822 4),Z5552,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2576,Z6678,Z2576,Z2576⟩⟩,⟨⟨(R u78 Z269 78),Z3635,(R u78 Z269 78),(R u78 Z269 78)⟩,⟨Z1176,Z4672,Z1176,Z1176⟩,⟨Z1986,Z5797,Z1986,Z1986⟩,⟨Z2713,(R Z6999 u94 94),Z2713,Z2713⟩⟩,⟨⟨(R u4 Z548 4),Z3823,(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R Z1339 u94 94),(R (R Z4973 u15 15) u79 79),(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨Z2207,Z6118,Z2207,Z2207⟩,⟨(R u117 Z2843 117),(R (R Z7342 u64 64) u128 128),(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u1 Z814 1),(R (R Z4093 u15 15) u79 79),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R (R Z1521 u14 14) u32 32),Z5137,(R (R Z1521 u14 14) u32 32),(R (R Z1521 u14 14) u32 32)⟩,⟨Z2376,(R Z6386 u46 46),Z2376,Z2376⟩,⟨(R u121 (R u91 Z3040 91) 121),(R (R Z7611 u64 64) u128 128),(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3430,(R (R Z7852 u64 64) u128 128),(R u4 Z154 4)⟩,⟨(R u117 Z1067 117),Z4480,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u68 Z1860 68),(R Z5657 u103 103),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨Z2613,Z6725,Z2613,Z2613⟩⟩,⟨⟨(R u4 Z346 4),Z3689,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R u96 Z1210 96),Z4706,(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨Z2040,Z5832,Z2040,Z2040⟩,⟨(R (R u53 Z2736 53) u61 61),(R (R Z7067 u64 64) u128 128),(R (R u53 Z2736 53) u61 61),(R (R u53 Z2736 53) u61 61)⟩⟩,⟨⟨(R u68 Z587 68),Z3868,(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R u91 Z1390 91),(R (R (R Z5005 u15 15) u79 79) u103 103),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2235,Z6178,Z2235,Z2235⟩,⟨Z2904,(R (R Z7443 u64 64) u128 128),Z2904,Z2904⟩⟩,⟨⟨Z888,(R (R Z4111 u15 15) u79 79),Z888,Z888⟩,⟨(R u96 (R Z1653 u94 94) 96),Z5182,(R u96 (R Z1653 u94 94) 96),(R u96 (R Z1653 u94 94) 96)⟩,⟨(R Z2423 u15 15),(R Z6454 u94 94),(R Z2423 u15 15),(R Z2423 u15 15)⟩,⟨(R Z3101 u128 128),(R (R Z7677 u64 64) u128 128),(R Z3101 u128 128),(R Z3101 u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z3237 u61 61),(R (R Z7732 u64 64) u128 128),(R u1 Z13 1)⟩,⟨(R u91 Z948 91),Z4178,(R u91 Z948 91),(R u91 Z948 91)⟩,⟨(R u42 Z1729 42),Z5337,(R u42 Z1729 42),(R u42 Z1729 42)⟩,⟨(R (R Z2478 u46 46) u64 64),(R Z6546 u94 94),(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩⟩,⟨⟨(R u68 Z174 68),Z3505,(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1115,(R Z4538 u103 103),Z1115,Z1115⟩,⟨Z1931,Z5699,Z1931,Z1931⟩,⟨Z2672,(R (R (R Z6847 u64 64) u94 94) u128 128),Z2672,Z2672⟩⟩,⟨⟨(R u1 Z398 1),Z3737,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u121 Z1270 121),(R (R Z4921 u15 15) u79 79),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R Z2081 u103 103),Z5982,(R Z2081 u103 103),(R Z2081 u103 103)⟩,⟨(R u53 Z2757 53),(R (R Z7162 u64 64) u128 128),(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨(R u78 Z683 78),Z3955,(R u78 Z683 78),(R u78 Z683 78)⟩,⟨(R u96 Z1431 96),(R (R Z5037 u15 15) u79 79),(R u96 Z1431 96),(R u96 Z1431 96)⟩,⟨Z2274,Z6286,Z2274,Z2274⟩,⟨(R u121 Z2937 121),Z7501,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3351,(R (R Z7786 u64 64) u128 128),(R u65 Z31 65)⟩,⟨(R u4 Z987 4),Z4251,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1787,Z5405,Z1787,Z1787⟩,⟨(R Z2504 u128 128),Z6642,(R Z2504 u128 128),(R Z2504 u128 128)⟩⟩,⟨⟨(R u65 Z214 65),Z3587,(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1151,Z4626,Z1151,Z1151⟩,⟨Z1967,(R Z5738 u103 103),Z1967,Z1967⟩,⟨Z2694,Z6940,Z2694,Z2694⟩⟩,⟨⟨(R Z461 u14 14),Z3782,(R Z461 u14 14),(R Z461 u14 14)⟩,⟨(R Z1313 u58 58),(R (R Z4944 u15 15) u79 79),(R Z1313 u58 58),(R Z1313 u58 58)⟩,⟨(R u42 Z2151 42),Z6050,(R u42 Z2151 42),(R u42 Z2151 42)⟩,⟨(R u53 Z2808 53),(R (R (R Z7256 u64 64) u94 94) u128 128),(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R (R (R Z781 u14 14) u15 15) u32 32),(R (R Z4074 u15 15) u79 79),(R (R (R Z781 u14 14) u15 15) u32 32),(R (R (R Z781 u14 14) u15 15) u32 32)⟩,⟨(R Z1473 u61 61),(R Z5077 u103 103),(R Z1473 u61 61),(R Z1473 u61 61)⟩,⟨(R (R Z2318 u46 46) u61 61),(R (R Z6346 u64 64) u128 128),(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨(R u57 Z3002 57),(R (R Z7560 u64 64) u128 128),(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3390,(R (R Z7832 u64 64) u128 128),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u53 Z1032 53),Z4303,(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u4 Z1831 4),Z5563,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2598,(R (R Z6688 u64 64) u128 128),Z2598,Z2598⟩⟩,⟨⟨(R Z302 u15 15),Z3645,(R Z302 u15 15),(R Z302 u15 15)⟩,⟨Z1180,Z4678,Z1180,Z1180⟩,⟨Z1998,Z5808,Z1998,Z1998⟩,⟨Z2717,Z7020,Z2717,Z2717⟩⟩,⟨⟨(R u4 Z557 4),Z3830,(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R u91 Z1373 91),(R (R Z4978 u15 15) u79 79),(R u91 Z1373 91),(R u91 Z1373 91)⟩,⟨Z2215,Z6140,Z2215,Z2215⟩,⟨Z2859,(R (R Z7369 u64 64) u128 128),Z2859,Z2859⟩⟩,⟨⟨(R u65 Z840 65),(R (R Z4097 u15 15) u79 79),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u96 (R u91 Z1580 91) 96),(R Z5147 u103 103),(R u96 (R u91 Z1580 91) 96),(R u96 (R u91 Z1580 91) 96)⟩,⟨(R (R Z2395 u106 106) u126 126),(R (R Z6400 u64 64) u128 128),(R (R Z2395 u106 106) u126 126),(R (R Z2395 u106 106) u126 126)⟩,⟨Z3072,(R (R (R Z7629 u46 46) u64 64) u128 128),Z3072,Z3072⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3446,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z1077,Z4491,Z1077,Z1077⟩,⟨Z1865,(R Z5662 u103 103),Z1865,Z1865⟩,⟨Z2634,(R (R Z6747 u64 64) u128 128),Z2634,Z2634⟩⟩,⟨⟨(R u4 Z353 4),Z3696,(R u4 Z353 4),(R u4 Z353 4)⟩,⟨(R u96 Z1216 96),Z4720,(R u96 Z1216 96),(R u96 Z1216 96)⟩,⟨Z2050,Z5839,Z2050,Z2050⟩,⟨(R u117 Z2740 117),(R (R Z7081 u64 64) u128 128),(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨Z595,Z3876,Z595,Z595⟩,⟨Z1394,(R (R (R Z5009 u15 15) u79 79) u103 103),Z1394,Z1394⟩,⟨Z2239,Z6214,Z2239,Z2239⟩,⟨(R Z2909 u128 128),Z7462,(R Z2909 u128 128),(R Z2909 u128 128)⟩⟩,⟨⟨Z897,(R (R Z4119 u15 15) u79 79),Z897,Z897⟩,⟨(R (R u96 Z1657 96) u128 128),Z5234,(R (R u96 Z1657 96) u128 128),(R (R u96 Z1657 96) u128 128)⟩,⟨Z2430,Z6486,Z2430,Z2430⟩,⟨(R u121 (R u117 Z3142 117) 121),(R (R Z7687 u64 64) u128 128),(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z3259 u128 128),(R (R (R Z7753 u64 64) u94 94) u128 128),(R u1 Z18 1)⟩,⟨Z956,Z4198,Z956,Z956⟩,⟨Z1744,Z5357,Z1744,Z1744⟩,⟨Z2482,(R Z6558 u94 94),Z2482,Z2482⟩⟩,⟨⟨(R u1 Z181 1),Z3536,(R u1 Z181 1),(R u1 Z181 1)⟩,⟨(R Z1126 u94 94),(R Z4551 u103 103),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z1947,(R Z5717 u103 103),Z1947,Z1947⟩,⟨Z2677,(R (R Z6873 u64 64) u128 128),Z2677,Z2677⟩⟩,⟨⟨(R u65 Z418 65),Z3753,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u121 (R u91 Z1277 91) 121),(R (R Z4928 u15 15) u79 79),(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨(R u57 (R u42 Z2089 42) 57),Z6000,(R u57 (R u42 Z2089 42) 57),(R u57 (R u42 Z2089 42) 57)⟩,⟨(R u62 (R u53 Z2761 53) 62),(R (R Z7187 u64 64) u128 128),(R u62 (R u53 Z2761 53) 62),(R u62 (R u53 Z2761 53) 62)⟩⟩,⟨⟨(R u78 Z691 78),(R (R Z4054 u15 15) u79 79),(R u78 Z691 78),(R u78 Z691 78)⟩,⟨(R u96 Z1438 96),(R (R Z5042 u15 15) u79 79),(R u96 Z1438 96),(R u96 Z1438 96)⟩,⟨Z2285,Z6298,Z2285,Z2285⟩,⟨(R u121 Z2941 121),(R Z7512 u94 94),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩⟩,⟨⟨⟨Z35,Z3357,Z7801,Z35⟩,⟨(R u68 Z1002 68),(R Z4270 u103 103),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z1799,Z5414,Z1799,Z1799⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6654,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩⟩,⟨⟨Z228,Z3595,Z228,Z228⟩,⟨Z1160,Z4634,Z1160,Z1160⟩,⟨Z1973,(R Z5744 u103 103),Z1973,Z1973⟩,⟨Z2699,Z6965,Z2699,Z2699⟩⟩,⟨⟨Z493,Z3789,Z493,Z493⟩,⟨Z1328,(R (R Z4948 u15 15) u79 79),Z1328,Z1328⟩,⟨(R (R (R u42 Z2161 42) u46 46) u58 58),Z6078,(R (R (R u42 Z2161 42) u46 46) u58 58),(R (R (R u42 Z2161 42) u46 46) u58 58)⟩,⟨(R u53 Z2818 53),(R (R Z7286 u64 64) u128 128),(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u96 (R u78 Z796 78) 96),(R (R (R Z4079 u15 15) u79 79) u103 103),(R u96 (R u78 Z796 78) 96),(R u96 (R u78 Z796 78) 96)⟩,⟨(R Z1496 u94 94),Z5087,(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨Z2325,Z6358,Z2325,Z2325⟩,⟨(R u121 Z3026 121),Z7567,(R u121 Z3026 121),(R u121 Z3026 121)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3417,(R (R (R Z7839 u46 46) u64 64) u128 128),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u53 Z1043 53),Z4398,(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨(R u4 Z1837 4),Z5571,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2602,(R (R (R Z6700 u46 46) u64 64) u128 128),Z2602,Z2602⟩⟩,⟨⟨(R (R Z332 u79 79) u103 103),Z3671,(R (R Z332 u79 79) u103 103),(R (R Z332 u79 79) u103 103)⟩,⟨Z1189,Z4683,Z1189,Z1189⟩,⟨Z2003,Z5820,Z2003,Z2003⟩,⟨(R u53 Z2724 53),(R Z7031 u46 46),(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨(R u4 Z564 4),Z3839,(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R u91 Z1379 91),(R (R Z4995 u15 15) u79 79),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2221,Z6150,Z2221,Z2221⟩,⟨(R Z2881 u64 64),(R (R Z7397 u64 64) u128 128),(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨Z864,(R (R Z4102 u15 15) u79 79),Z864,Z864⟩,⟨(R u96 (R u91 Z1586 91) 96),Z5165,(R u96 (R u91 Z1586 91) 96),(R u96 (R u91 Z1586 91) 96)⟩,⟨Z2404,Z6425,Z2404,Z2404⟩,⟨(R (R Z3078 u58 58) u64 64),(R (R Z7642 u64 64) u128 128),(R (R Z3078 u58 58) u64 64),(R (R Z3078 u58 58) u64 64)⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3472,(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z1084,Z4502,Z1084,Z1084⟩,⟨(R u53 Z1883 53),Z5681,(R u53 Z1883 53),(R u53 Z1883 53)⟩,⟨Z2646,(R (R Z6792 u64 64) u128 128),Z2646,Z2646⟩⟩,⟨⟨(R u68 Z367 68),Z3713,(R u68 Z367 68),(R u68 Z367 68)⟩,⟨(R u96 Z1222 96),(R (R Z4905 u15 15) u79 79),(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨Z2056,Z5847,Z2056,Z2056⟩,⟨(R u117 Z2744 117),(R (R Z7106 u64 64) u128 128),(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R (R Z620 u14 14) u15 15),Z3880,(R (R Z620 u14 14) u15 15),(R (R Z620 u14 14) u15 15)⟩,⟨(R (R Z1417 u27 27) u32 32),(R (R Z5023 u15 15) u79 79),(R (R Z1417 u27 27) u32 32),(R (R Z1417 u27 27) u32 32)⟩,⟨(R u42 Z2243 42),(R (R Z6229 u64 64) u128 128),(R u42 Z2243 42),(R u42 Z2243 42)⟩,⟨(R u57 Z2921 57),(R (R Z7473 u64 64) u128 128),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨Z905,Z4128,Z905,Z905⟩,⟨(R u1 Z1672 1),(R Z5265 u103 103),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R (R Z2449 u79 79) u103 103),(R Z6494 u94 94),(R (R Z2449 u79 79) u103 103),(R (R Z2449 u79 79) u103 103)⟩,⟨(R (R u62 (R (R Z3180 u58 58) u61 61) 62) u64 64),(R (R (R Z7696 u64 64) u94 94) u128 128),(R (R u62 (R (R Z3180 u58 58) u61 61) 62) u64 64),(R (R u62 (R (R Z3180 u58 58) u61 61) 62) u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3317,(R (R (R Z7758 u64 64) u94 94) u128 128),(R u65 Z23 65)⟩,⟨Z970,(R Z4212 u103 103),Z970,Z970⟩,⟨(R Z1762 u106 106),(R Z5369 u103 103),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2489,(R (R (R Z6568 u64 64) u94 94) u128 128),Z2489,Z2489⟩⟩,⟨⟨(R u1 Z192 1),Z3548,(R u1 Z192 1),(R u1 Z192 1)⟩,⟨Z1130,Z4598,Z1130,Z1130⟩,⟨Z1954,(R Z5721 u103 103),Z1954,Z1954⟩,⟨Z2681,(R (R Z6883 u64 64) u128 128),Z2681,Z2681⟩⟩,⟨⟨(R u65 Z427 65),Z3759,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1291,(R (R Z4932 u15 15) u79 79),Z1291,Z1291⟩,⟨(R u121 Z2121 121),Z6018,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u117 Z2782 117),(R (R Z7226 u64 64) u128 128),(R u117 Z2782 117),(R u117 Z2782 117)⟩⟩,⟨⟨(R u78 Z700 78),(R (R Z4058 u15 15) u79 79),(R u78 Z700 78),(R u78 Z700 78)⟩,⟨Z1450,(R (R Z5047 u15 15) u79 79),Z1450,Z1450⟩,⟨(R Z2291 u106 106),Z6318,(R Z2291 u106 106),(R Z2291 u106 106)⟩,⟨(R u121 Z2945 121),(R Z7522 u94 94),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3375,(R (R (R Z7814 u46 46) u64 64) u128 128),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u68 Z1010 68),Z4286,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z1815,(R Z5534 u103 103),Z1815,Z1815⟩,⟨(R u121 (R u117 Z2550 117) 121),(R (R Z6669 u64 64) u128 128),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩⟩,⟨⟨(R Z254 u14 14),Z3610,(R Z254 u14 14),(R Z254 u14 14)⟩,⟨Z1165,Z4652,Z1165,Z1165⟩,⟨Z1981,Z5789,Z1981,Z1981⟩,⟨Z2706,(R (R Z6981 u64 64) u128 128),Z2706,Z2706⟩⟩,⟨⟨(R u91 Z529 91),Z3800,(R u91 Z529 91),(R u91 Z529 91)⟩,⟨(R Z1335 u94 94),(R (R (R Z4968 u15 15) u79 79) u103 103),(R Z1335 u94 94),(R Z1335 u94 94)⟩,⟨Z2195,(R (R Z6100 u64 64) u128 128),Z2195,Z2195⟩,⟨(R u53 Z2822 53),(R (R Z7306 u64 64) u128 128),(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R u96 (R u78 Z800 78) 96),(R (R Z4088 u15 15) u79 79),(R u96 (R u78 Z800 78) 96),(R u96 (R u78 Z800 78) 96)⟩,⟨Z1505,Z5114,Z1505,Z1505⟩,⟨Z2344,Z6374,Z2344,Z2344⟩,⟨(R u121 Z3036 121),(R (R Z7587 u64 64) u128 128),(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩⟩,⟨⟨⟨(R u4 Z146 4),Z3424,(R (R (R Z7845 u46 46) u64 64) u128 128),(R u4 Z146 4)⟩,⟨(R u117 Z1059 117),Z4418,(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R u68 Z1853 68),Z5583,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨Z2608,(R (R Z6708 u64 64) u128 128),Z2608,Z2608⟩⟩,⟨⟨(R u4 Z339 4),Z3680,(R u4 Z339 4),(R u4 Z339 4)⟩,⟨(R Z1204 u32 32),Z4696,(R Z1204 u32 32),(R Z1204 u32 32)⟩,⟨Z2033,Z5825,Z2033,Z2033⟩,⟨(R u53 Z2729 53),Z7038,(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R u68 Z580 68),Z3860,(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R u91 Z1386 91),(R (R Z4999 u15 15) u79 79),(R u91 Z1386 91),(R u91 Z1386 91)⟩,⟨Z2228,Z6162,Z2228,Z2228⟩,⟨Z2892,(R (R Z7422 u64 64) u128 128),Z2892,Z2892⟩⟩,⟨⟨Z879,(R (R Z4106 u15 15) u79 79),Z879,Z879⟩,⟨(R u96 Z1637 96),Z5173,(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨Z2412,Z6442,Z2412,Z2412⟩,⟨Z3094,(R (R Z7659 u64 64) u128 128),Z3094,Z3094⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3489,(R u68 Z166 68),(R u68 Z166 68)⟩,⟨Z1093,(R Z4522 u103 103),Z1093,Z1093⟩,⟨(R u117 Z1903 117),Z5688,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨Z2661,(R (R Z6805 u64 64) u128 128),Z2661,Z2661⟩⟩,⟨⟨(R u68 Z377 68),Z3721,(R u68 Z377 68),(R u68 Z377 68)⟩,⟨(R u96 Z1228 96),(R (R Z4912 u15 15) u79 79),(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨Z2071,Z5865,Z2071,Z2071⟩,⟨(R u117 Z2749 117),(R (R Z7127 u64 64) u128 128),(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R u78 Z633 78),Z3884,(R u78 Z633 78),(R u78 Z633 78)⟩,⟨(R u96 (R u91 Z1421 91) 96),(R (R Z5028 u15 15) u79 79),(R u96 (R u91 Z1421 91) 96),(R u96 (R u91 Z1421 91) 96)⟩,⟨Z2250,Z6238,Z2250,Z2250⟩,⟨(R (R (R u57 Z2929 57) u58 58) u61 61),(R (R Z7478 u64 64) u128 128),(R (R (R u57 Z2929 57) u58 58) u61 61),(R (R (R u57 Z2929 57) u58 58) u61 61)⟩⟩,⟨⟨Z914,(R Z4146 u103 103),Z914,Z914⟩,⟨(R u65 Z1698 65),Z5295,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R (R Z2453 u79 79) u103 103),Z6510,(R (R Z2453 u79 79) u103 103),(R (R Z2453 u79 79) u103 103)⟩,⟨(R (R u62 (R (R Z3184 u46 46) u58 58) 62) u64 64),Z7715,(R (R u62 (R (R Z3184 u46 46) u58 58) 62) u64 64),(R (R u62 (R (R Z3184 u46 46) u58 58) 62) u64 64)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R (R Z3233 u61 61) u64 64),(R Z7727 u46 46),(R u1 Z8 1)⟩,⟨(R Z938 u27 27),Z4168,(R Z938 u27 27),(R Z938 u27 27)⟩,⟨(R u42 Z1717 42),(R Z5329 u103 103),(R u42 Z1717 42),(R u42 Z1717 42)⟩,⟨Z2472,(R (R Z6532 u64 64) u128 128),Z2472,Z2472⟩⟩,⟨⟨(R u68 Z171 68),Z3500,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1103,(R Z4532 u103 103),Z1103,Z1103⟩,⟨(R Z1919 u103 103),Z5695,(R Z1919 u103 103),(R Z1919 u103 103)⟩,⟨Z2667,(R (R Z6838 u64 64) u128 128),Z2667,Z2667⟩⟩,⟨⟨(R u1 Z392 1),Z3732,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u57 Z1254 57),(R (R Z4917 u15 15) u79 79),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R Z2078 u103 103),Z5970,(R Z2078 u103 103),(R Z2078 u103 103)⟩,⟨(R u53 Z2754 53),(R (R Z7151 u64 64) u128 128),(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R u78 Z679 78),Z3910,(R u78 Z679 78),(R u78 Z679 78)⟩,⟨(R u96 (R u91 Z1426 91) 96),(R (R Z5033 u15 15) u79 79),(R u96 (R u91 Z1426 91) 96),(R u96 (R u91 Z1426 91) 96)⟩,⟨Z2261,Z6274,Z2261,Z2261⟩,⟨(R u121 Z2934 121),(R (R Z7487 u64 64) u128 128),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3331,(R (R (R Z7767 u64 64) u94 94) u128 128),(R u65 Z28 65)⟩,⟨(R u4 Z982 4),Z4236,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1771,Z5399,Z1771,Z1771⟩,⟨(R Z2501 u128 128),Z6630,(R Z2501 u128 128),(R Z2501 u128 128)⟩⟩,⟨⟨(R u65 Z208 65),Z3583,(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1141,Z4619,Z1141,Z1141⟩,⟨Z1964,(R Z5731 u103 103),Z1964,Z1964⟩,⟨Z2691,(R (R Z6931 u64 64) u128 128),Z2691,Z2691⟩⟩,⟨⟨Z440,Z3776,Z440,Z440⟩,⟨Z1305,(R (R Z4940 u15 15) u79 79),Z1305,Z1305⟩,⟨(R Z2131 u106 106),Z6030,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R Z2805 u126 126),Z7245,(R Z2805 u126 126),(R Z2805 u126 126)⟩⟩,⟨⟨Z758,(R (R Z4067 u15 15) u79 79),Z758,Z758⟩,⟨(R Z1470 u61 61),(R (R Z5055 u15 15) u79 79),(R Z1470 u61 61),(R Z1470 u61 61)⟩,⟨Z2308,(R Z6334 u46 46),Z2308,Z2308⟩,⟨Z2999,Z7540,Z2999,Z2999⟩⟩⟩,⟨⟨⟨Z88,Z3384,(R Z7827 u46 46),Z88⟩,⟨Z1018,Z4294,Z1018,Z1018⟩,⟨(R u4 Z1825 4),Z5553,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R Z2581 u58 58),Z6682,(R Z2581 u58 58),(R Z2581 u58 58)⟩⟩,⟨⟨(R u78 Z274 78),Z3641,(R u78 Z274 78),(R u78 Z274 78)⟩,⟨Z1177,Z4674,Z1177,Z1177⟩,⟨Z1988,Z5798,Z1988,Z1988⟩,⟨Z2714,(R (R (R Z7000 u64 64) u94 94) u128 128),Z2714,Z2714⟩⟩,⟨⟨(R u4 Z551 4),Z3826,(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R Z1340 u94 94),(R (R Z4974 u15 15) u79 79),(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨Z2210,Z6122,Z2210,Z2210⟩,⟨(R u117 Z2845 117),(R (R Z7352 u64 64) u128 128),(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R u1 Z817 1),(R (R Z4094 u15 15) u79 79),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1553,(R Z5140 u103 103),Z1553,Z1553⟩,⟨(R u78 Z2378 78),Z6390,(R u78 Z2378 78),(R u78 Z2378 78)⟩,⟨(R u121 (R u91 Z3041 91) 121),(R (R Z7617 u64 64) u128 128),(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3441,(R u4 Z155 4),(R u4 Z155 4)⟩,⟨(R u117 Z1069 117),Z4482,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u68 Z1862 68),(R Z5658 u103 103),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨Z2621,(R (R Z6730 u64 64) u128 128),Z2621,Z2621⟩⟩,⟨⟨(R u4 Z347 4),Z3690,(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1212,Z4707,Z1212,Z1212⟩,⟨Z2044,Z5834,Z2044,Z2044⟩,⟨(R u117 Z2737 117),Z7068,(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R u68 Z589 68),Z3873,(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R u91 Z1391 91),(R (R (R Z5006 u15 15) u79 79) u103 103),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2236,Z6190,Z2236,Z2236⟩,⟨(R Z2906 u128 128),(R Z7446 u94 94),(R Z2906 u128 128),(R Z2906 u128 128)⟩⟩,⟨⟨Z889,(R (R Z4112 u15 15) u79 79),Z889,Z889⟩,⟨(R (R u96 (R Z1654 u94 94) 96) u128 128),Z5186,(R (R u96 (R Z1654 u94 94) 96) u128 128),(R (R u96 (R Z1654 u94 94) 96) u128 128)⟩,⟨(R Z2424 u15 15),Z6462,(R Z2424 u15 15),(R Z2424 u15 15)⟩,⟨Z3102,(R (R Z7681 u64 64) u128 128),Z3102,Z3102⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3256,(R (R (R Z7740 u64 64) u94 94) u128 128),(R u1 Z14 1)⟩,⟨Z950,Z4180,Z950,Z950⟩,⟨Z1735,Z5339,Z1735,Z1735⟩,⟨(R Z2479 u64 64),(R Z6549 u94 94),(R Z2479 u64 64),(R Z2479 u64 64)⟩⟩,⟨⟨Z175,Z3527,Z175,Z175⟩,⟨(R Z1123 u94 94),(R Z4542 u103 103),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z1937,Z5701,Z1937,Z1937⟩,⟨Z2673,(R (R Z6855 u64 64) u128 128),Z2673,Z2673⟩⟩,⟨⟨(R u1 Z401 1),Z3738,(R u1 Z401 1),(R u1 Z401 1)⟩,⟨(R u121 Z1271 121),(R (R Z4923 u15 15) u79 79),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2082,Z5986,Z2082,Z2082⟩,⟨(R u62 (R u53 Z2758 53) 62),(R (R (R Z7169 u46 46) u64 64) u128 128),(R u62 (R u53 Z2758 53) 62),(R u62 (R u53 Z2758 53) 62)⟩⟩,⟨⟨(R u78 Z685 78),(R (R Z4050 u15 15) u79 79),(R u78 Z685 78),(R u78 Z685 78)⟩,⟨(R u96 Z1432 96),(R (R Z5038 u15 15) u79 79),(R u96 Z1432 96),(R u96 Z1432 96)⟩,⟨Z2275,(R (R Z6290 u64 64) u128 128),Z2275,Z2275⟩,⟨(R u121 Z2938 121),Z7509,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3352,(R (R Z7790 u64 64) u128 128),(R u65 Z32 65)⟩,⟨(R u4 Z989 4),Z4258,(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z1788,Z5408,Z1788,Z1788⟩,⟨(R Z2505 u128 128),Z6646,(R Z2505 u128 128),(R Z2505 u128 128)⟩⟩,⟨⟨(R u65 Z218 65),Z3589,(R u65 Z218 65),(R u65 Z218 65)⟩,⟨Z1152,Z4628,Z1152,Z1152⟩,⟨Z1968,(R Z5739 u103 103),Z1968,Z1968⟩,⟨Z2695,(R (R Z6945 u64 64) u128 128),Z2695,Z2695⟩⟩,⟨⟨(R u78 Z472 78),Z3784,(R u78 Z472 78),(R u78 Z472 78)⟩,⟨Z1316,(R (R Z4945 u15 15) u79 79),Z1316,Z1316⟩,⟨(R (R (R u42 Z2157 42) u46 46) u58 58),Z6054,(R (R (R u42 Z2157 42) u46 46) u58 58),(R (R (R u42 Z2157 42) u46 46) u58 58)⟩,⟨(R u53 Z2809 53),(R (R Z7271 u64 64) u128 128),(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R (R (R Z782 u14 14) u15 15) u32 32),(R (R Z4076 u15 15) u79 79),(R (R (R Z782 u14 14) u15 15) u32 32),(R (R (R Z782 u14 14) u15 15) u32 32)⟩,⟨Z1485,Z5080,Z1485,Z1485⟩,⟨(R (R Z2319 u46 46) u61 61),(R (R Z6348 u64 64) u128 128),(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨(R u57 Z3010 57),(R (R (R Z7563 u46 46) u64 64) u128 128),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3412,(R Z7833 u46 46),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u53 Z1036 53),Z4310,(R u53 Z1036 53),(R u53 Z1036 53)⟩,⟨(R u4 Z1833 4),Z5567,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2599,(R Z6690 u46 46),Z2599,Z2599⟩⟩,⟨⟨(R Z303 u15 15),Z3647,(R Z303 u15 15),(R Z303 u15 15)⟩,⟨Z1181,Z4679,Z1181,Z1181⟩,⟨Z2000,Z5810,Z2000,Z2000⟩,⟨Z2718,(R (R Z7021 u64 64) u128 128),Z2718,Z2718⟩⟩,⟨⟨(R u4 Z560 4),Z3833,(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R u91 Z1375 91),(R (R (R Z4991 u15 15) u79 79) u103 103),(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨Z2216,Z6142,Z2216,Z2216⟩,⟨Z2865,(R (R Z7387 u64 64) u128 128),Z2865,Z2865⟩⟩,⟨⟨(R u65 Z843 65),(R (R Z4098 u15 15) u79 79),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u96 Z1581 96),Z5159,(R u96 Z1581 96),(R u96 Z1581 96)⟩,⟨Z2401,Z6402,Z2401,Z2401⟩,⟨(R (R Z3073 u58 58) u64 64),(R (R Z7631 u64 64) u128 128),(R (R Z3073 u58 58) u64 64),(R (R Z3073 u58 58) u64 64)⟩⟩⟩,⟨⟨⟨(R u68 Z159 68),Z3469,(R u68 Z159 68),(R u68 Z159 68)⟩,⟨Z1079,Z4492,Z1079,Z1079⟩,⟨Z1871,Z5673,Z1871,Z1871⟩,⟨Z2635,(R (R Z6763 u64 64) u128 128),Z2635,Z2635⟩⟩,⟨⟨(R u68 Z361 68),Z3707,(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R u96 Z1217 96),Z4726,(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨Z2052,Z5843,Z2052,Z2052⟩,⟨(R u117 Z2741 117),Z7087,(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨Z599,Z3877,Z599,Z599⟩,⟨Z1409,(R (R (R Z5011 u15 15) u79 79) u103 103),Z1409,Z1409⟩,⟨Z2240,(R Z6218 u46 46),Z2240,Z2240⟩,⟨(R Z2910 u128 128),Z7463,(R Z2910 u128 128),(R Z2910 u128 128)⟩⟩,⟨⟨Z899,(R (R Z4120 u15 15) u79 79),Z899,Z899⟩,⟨(R (R u96 (R Z1658 u94 94) 96) u128 128),Z5255,(R (R u96 (R Z1658 u94 94) 96) u128 128),(R (R u96 (R Z1658 u94 94) 96) u128 128)⟩,⟨Z2433,(R (R Z6489 u64 64) u128 128),Z2433,Z2433⟩,⟨(R u121 (R u117 Z3148 117) 121),(R Z7690 u94 94),(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z3260 u128 128),(R Z7754 u94 94),(R u65 Z20 65)⟩,⟨(R u91 Z958 91),Z4206,(R u91 Z958 91),(R u91 Z958 91)⟩,⟨Z1750,Z5359,Z1750,Z1750⟩,⟨Z2484,(R Z6562 u94 94),Z2484,Z2484⟩⟩,⟨⟨(R u1 Z182 1),Z3540,(R u1 Z182 1),(R u1 Z182 1)⟩,⟨(R Z1127 u94 94),(R Z4552 u103 103),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R Z1948 u46 46),(R Z5718 u103 103),(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨Z2678,(R (R Z6877 u64 64) u128 128),Z2678,Z2678⟩⟩,⟨⟨(R u65 Z421 65),Z3754,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u121 Z1279 121),(R (R Z4929 u15 15) u79 79),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u57 (R u42 Z2091 42) 57),Z6002,(R u57 (R u42 Z2091 42) 57),(R u57 (R u42 Z2091 42) 57)⟩,⟨(R u62 (R u53 Z2762 53) 62),Z7191,(R u62 (R u53 Z2762 53) 62),(R u62 (R u53 Z2762 53) 62)⟩⟩,⟨⟨(R u78 Z693 78),(R (R Z4055 u15 15) u79 79),(R u78 Z693 78),(R u78 Z693 78)⟩,⟨(R u96 Z1439 96),(R (R Z5043 u15 15) u79 79),(R u96 Z1439 96),(R u96 Z1439 96)⟩,⟨Z2287,Z6302,Z2287,Z2287⟩,⟨(R u121 Z2942 121),(R Z7518 u46 46),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3359,(R Z7804 u46 46),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u68 Z1004 68),(R Z4272 u103 103),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z1805,(R Z5521 u103 103),Z1805,Z1805⟩,⟨(R u57 (R u53 Z2525 53) 57),(R Z6658 u46 46),(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩⟩,⟨⟨(R Z249 u14 14),Z3596,(R Z249 u14 14),(R Z249 u14 14)⟩,⟨Z1161,Z4638,Z1161,Z1161⟩,⟨Z1974,(R Z5746 u103 103),Z1974,Z1974⟩,⟨Z2703,(R (R Z6970 u64 64) u128 128),Z2703,Z2703⟩⟩,⟨⟨(R (R Z514 u15 15) u27 27),Z3793,(R (R Z514 u15 15) u27 27),(R (R Z514 u15 15) u27 27)⟩,⟨Z1329,(R (R Z4949 u15 15) u79 79),Z1329,Z1329⟩,⟨(R (R (R u42 Z2162 42) u46 46) u58 58),Z6082,(R (R (R u42 Z2162 42) u46 46) u58 58),(R (R (R u42 Z2162 42) u46 46) u58 58)⟩,⟨(R u53 Z2819 53),(R (R (R Z7289 u46 46) u64 64) u128 128),(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u78 Z797 78),(R (R (R Z4080 u15 15) u79 79) u103 103),(R u78 Z797 78),(R u78 Z797 78)⟩,⟨(R Z1497 u94 94),Z5108,(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨Z2334,(R Z6362 u94 94),Z2334,Z2334⟩,⟨(R u121 Z3027 121),Z7576,(R u121 Z3027 121),(R u121 Z3027 121)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3418,(R (R Z7841 u64 64) u128 128),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u117 Z1053 117),Z4400,(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u4 Z1838 4),Z5572,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨Z2605,Z6702,Z2605,Z2605⟩⟩,⟨⟨(R (R Z333 u79 79) u103 103),Z3674,(R (R Z333 u79 79) u103 103),(R (R Z333 u79 79) u103 103)⟩,⟨Z1192,Z4684,Z1192,Z1192⟩,⟨Z2030,Z5822,Z2030,Z2030⟩,⟨(R u53 Z2725 53),(R (R (R Z7033 u46 46) u64 64) u128 128),(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R u4 Z566 4),Z3854,(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R u91 Z1381 91),(R (R Z4996 u15 15) u79 79),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2222,(R Z6154 u46 46),Z2222,Z2222⟩,⟨(R Z2883 u64 64),Z7400,(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨Z869,(R (R Z4103 u15 15) u79 79),Z869,Z869⟩,⟨(R u96 Z1588 96),Z5166,(R u96 Z1588 96),(R u96 Z1588 96)⟩,⟨Z2406,Z6426,Z2406,Z2406⟩,⟨Z3086,(R (R Z7648 u46 46) u94 94),Z3086,Z3086⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3473,(R u68 Z163 68),(R u68 Z163 68)⟩,⟨Z1087,Z4510,Z1087,Z1087⟩,⟨(R u53 Z1885 53),Z5684,(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨Z2649,Z6798,Z2649,Z2649⟩⟩,⟨⟨(R u68 Z371 68),Z3716,(R u68 Z371 68),(R u68 Z371 68)⟩,⟨(R u96 Z1223 96),(R (R Z4907 u15 15) u79 79),(R u96 Z1223 96),(R u96 Z1223 96)⟩,⟨Z2067,Z5853,Z2067,Z2067⟩,⟨(R u117 Z2745 117),(R (R Z7117 u64 64) u128 128),(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R (R Z621 u14 14) u15 15),Z3881,(R (R Z621 u14 14) u15 15),(R (R Z621 u14 14) u15 15)⟩,⟨(R Z1418 u27 27),(R (R Z5024 u15 15) u79 79),(R Z1418 u27 27),(R Z1418 u27 27)⟩,⟨(R u42 Z2245 42),(R (R Z6230 u64 64) u128 128),(R u42 Z2245 42),(R u42 Z2245 42)⟩,⟨(R u57 Z2922 57),Z7474,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨Z908,Z4134,Z908,Z908⟩,⟨(R u65 Z1689 65),(R Z5267 u103 103),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R Z2450 u79 79),Z6502,(R Z2450 u79 79),(R Z2450 u79 79)⟩,⟨(R (R u62 (R (R (R Z3181 u46 46) u58 58) u61 61) 62) u64 64),(R (R Z7704 u64 64) u128 128),(R (R u62 (R (R (R Z3181 u46 46) u58 58) u61 61) 62) u64 64),(R (R u62 (R (R (R Z3181 u46 46) u58 58) u61 61) 62) u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3319,(R (R (R Z7762 u64 64) u94 94) u128 128),(R u65 Z24 65)⟩,⟨(R u4 Z973 4),Z4220,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R Z1763 u106 106),(R Z5372 u103 103),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨Z2491,Z6577,Z2491,Z2491⟩⟩,⟨⟨(R u1 Z193 1),Z3550,(R u1 Z193 1),(R u1 Z193 1)⟩,⟨Z1132,Z4600,Z1132,Z1132⟩,⟨Z1955,(R Z5724 u103 103),Z1955,Z1955⟩,⟨Z2683,Z6899,Z2683,Z2683⟩⟩,⟨⟨(R u65 Z428 65),Z3760,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1294,(R (R Z4933 u15 15) u79 79),Z1294,Z1294⟩,⟨(R u121 Z2123 121),Z6020,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u117 Z2783 117),(R (R Z7237 u64 64) u128 128),(R u117 Z2783 117),(R u117 Z2783 117)⟩⟩,⟨⟨(R (R u78 Z701 78) u94 94),(R (R Z4059 u15 15) u79 79),(R (R u78 Z701 78) u94 94),(R (R u78 Z701 78) u94 94)⟩,⟨Z1453,(R (R Z5048 u15 15) u79 79),Z1453,Z1453⟩,⟨(R Z2292 u106 106),Z6322,(R Z2292 u106 106),(R Z2292 u106 106)⟩,⟨(R u121 Z2974 121),(R (R Z7527 u46 46) u94 94),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3376,(R (R Z7816 u64 64) u128 128),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u68 Z1012 68),Z4288,(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R Z1816 u103 103),(R Z5535 u103 103),(R Z1816 u103 103),(R Z1816 u103 103)⟩,⟨(R u121 (R u117 Z2551 117) 121),(R (R Z6670 u64 64) u128 128),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩⟩,⟨⟨(R u78 Z262 78),Z3613,(R u78 Z262 78),(R u78 Z262 78)⟩,⟨Z1169,Z4656,Z1169,Z1169⟩,⟨Z1982,Z5790,Z1982,Z1982⟩,⟨Z2707,(R (R Z6991 u64 64) u128 128),Z2707,Z2707⟩⟩,⟨⟨(R u91 Z535 91),Z3801,(R u91 Z535 91),(R u91 Z535 91)⟩,⟨(R Z1336 u94 94),(R (R Z4970 u15 15) u79 79),(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨Z2196,Z6106,Z2196,Z2196⟩,⟨(R u117 Z2833 117),(R (R Z7319 u64 64) u128 128),(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨(R u96 Z803 96),(R (R Z4090 u15 15) u79 79),(R u96 Z803 96),(R u96 Z803 96)⟩,⟨(R u62 Z1507 62),Z5130,(R u62 Z1507 62),(R u62 Z1507 62)⟩,⟨Z2345,Z6377,Z2345,Z2345⟩,⟨(R u121 Z3037 121),(R Z7594 u94 94),(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩⟩,⟨⟨⟨(R u4 Z150 4),Z3425,(R (R Z7847 u64 64) u128 128),(R u4 Z150 4)⟩,⟨(R u117 Z1062 117),(R Z4470 u103 103),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u68 Z1854 68),Z5585,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2609,(R (R Z6710 u64 64) u128 128),Z2609,Z2609⟩⟩,⟨⟨(R u4 Z340 4),Z3682,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1205,Z4698,Z1205,Z1205⟩,⟨Z2034,Z5827,Z2034,Z2034⟩,⟨(R u53 Z2731 53),Z7042,(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨(R u68 Z581 68),Z3861,(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R u91 Z1387 91),(R (R Z5001 u15 15) u79 79),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2230,(R (R Z6166 u64 64) u128 128),Z2230,Z2230⟩,⟨Z2895,Z7428,Z2895,Z2895⟩⟩,⟨⟨Z882,(R (R Z4107 u15 15) u79 79),Z882,Z882⟩,⟨(R u96 Z1638 96),Z5174,(R u96 Z1638 96),(R u96 Z1638 96)⟩,⟨Z2413,(R (R Z6446 u64 64) u128 128),Z2413,Z2413⟩,⟨Z3098,(R (R Z7666 u64 64) u128 128),Z3098,Z3098⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3491,(R u68 Z167 68),(R u68 Z167 68)⟩,⟨Z1096,(R Z4524 u103 103),Z1096,Z1096⟩,⟨(R u117 Z1905 117),Z5689,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨Z2662,(R (R Z6817 u64 64) u128 128),Z2662,Z2662⟩⟩,⟨⟨(R u68 Z378 68),Z3725,(R u68 Z378 68),(R u68 Z378 68)⟩,⟨Z1231,(R (R Z4913 u15 15) u79 79),Z1231,Z1231⟩,⟨Z2072,Z5954,Z2072,Z2072⟩,⟨(R u117 Z2750 117),(R (R Z7133 u46 46) u94 94),(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R u78 Z634 78),Z3885,(R u78 Z634 78),(R u78 Z634 78)⟩,⟨(R u91 Z1422 91),(R (R Z5029 u15 15) u79 79),(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R u42 Z2253 42),Z6242,(R u42 Z2253 42),(R u42 Z2253 42)⟩,⟨(R u121 Z2930 121),(R Z7479 u46 46),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z915,(R Z4148 u103 103),Z915,Z915⟩,⟨(R u65 Z1700 65),Z5298,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2454,Z6514,Z2454,Z2454⟩,⟨Z3211,(R (R Z7717 u64 64) u128 128),Z3211,Z3211⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34898 ok34898)
