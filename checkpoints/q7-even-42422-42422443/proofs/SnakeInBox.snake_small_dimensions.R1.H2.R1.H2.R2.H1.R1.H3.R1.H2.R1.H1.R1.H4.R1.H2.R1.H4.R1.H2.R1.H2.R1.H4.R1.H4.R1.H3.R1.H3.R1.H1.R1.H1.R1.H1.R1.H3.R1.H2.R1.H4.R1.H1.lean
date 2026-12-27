import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H4_R1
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
private def s21851 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 927828392173748254) (lf 155653) (lf 155653)) (node (lf 2751782949) (lf 1022405086409916438) (lf 2751782949) (lf 2751782949)) (node (lf 131405666967695) (lf 8117306070738196004896) (lf 131405666967695) (lf 131405666967695)) (lf 8389599349)) (node (node (lf 112711552868493) (lf 119853210615860) (lf 112711552868493) (lf 112711552868493)) (node (lf 97318524477583) (lf 1022438072832983078) (lf 97318524477583) (lf 97318524477583)) (node (lf 12691900407449987498056) (lf 1153030368875036732) (lf 12691900407449987498056) (lf 12691900407449987498056)) (lf 140754603163886)) (node (node (lf 711652314142883974) (lf 14630518874) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 9224227824150620029098) (lf 6493947545257412608012) (lf 9224227824150620029098) (lf 9224227824150620029098)) (lf 6510288929) (lf 3440955)) (node (node (lf 2080595983) (lf 117655261151318) (lf 2080595983) (lf 2080595983)) (node (lf 8486430125394151096454) (lf 1153024868229808142) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 1958115) (lf 3408255))) (node (node (node (lf 106501) (lf 9150620975343705309214) (lf 106501) (lf 106501)) (node (lf 15637749925) (lf 1022413882771505178) (lf 15637749925) (lf 15637749925)) (node (lf 114912858316945) (lf 7969840204539308245024) (lf 114912858316945) (lf 114912858316945)) (lf 8523800679)) (node (node (lf 113811198828687) (lf 17046683702) (lf 113811198828687) (lf 113811198828687)) (node (lf 11216124826914660876304) (lf 1022431476971077688) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 104576584816600607743361050) (lf 1153042465382170712) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (lf 3514795)) (node (node (lf 1515673) (lf 139653278580836) (lf 1515673) (lf 1515673)) (node (lf 12685099180) (lf 7010510422517748121612) (lf 12685099180) (lf 12685099180)) (lf 107598678076773038304280644) (lf 3178833)) (node (node (lf 720663361889681550) (lf 125351842578528) (lf 720663361889681550) (lf 720663361889681550)) (node (lf 14027399367) (lf 1153006177068728342) (lf 14027399367) (lf 14027399367)) (lf 8389500973) (lf 15436144742))) (node (node (node (lf 335897) (lf 963864884700430380) (lf 335897) (lf 335897)) (node (lf 12550758563) (lf 1022420480244023328) (lf 12550758563) (lf 12550758563)) (node (lf 14698569923) (lf 1153049058693939232) (lf 14698569923) (lf 14698569923)) (lf 141303956185273)) (node (node (lf 5436219409) (lf 7600977394952135344186) (lf 5436219409) (lf 5436219409)) (node (lf 33538930286629) (lf 1022431477373730878) (lf 33538930286629) (lf 33538930286629)) (lf 8389402717) (lf 3227927)) (node (node (lf 120409073901723) (lf 8412697194487219961932) (lf 120409073901723) (lf 120409073901723)) (node (lf 140200551768223) (lf 8117540246923703418892) (lf 140200551768223) (lf 140200551768223)) (lf 1908841) (lf 3359079)) (node (node (lf 2617548835) (lf 1022401787203895308) (lf 2617548835) (lf 2617548835)) (node (lf 14698537163) (lf 1153025968278323222) (lf 14698537163) (lf 14698537163)) (lf 8523735119) (lf 1117010364392734806))) (node (node (node (lf 1812045835) (lf 981880382721572910) (lf 1812045835) (lf 1812045835)) (node (lf 103915460010125) (lf 1022421580024102948) (lf 103915460010125) (lf 103915460010125)) (node (lf 5973401623) (lf 1153030368069730352) (lf 5973401623) (lf 5973401623)) (lf 2072701)) (node (node (lf 1728659) (lf 138552156323916) (lf 1728659) (lf 1728659)) (node (lf 12416516248) (lf 1022435876628267088) (lf 12416516248) (lf 12416516248)) (lf 8523620383) (lf 3457325)) (node (node (lf 6241624077) (lf 981897974907617358) (lf 6241624077) (lf 6241624077)) (node (lf 97926681079912863791333380) (lf 8117261024846317568014) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 9150634525732254580904) (lf 3252619)) (node (node (lf 125355601207458) (lf 1044959917515800588) (lf 125355601207458) (lf 125355601207458)) (node (lf 121510062301325) (lf 8117360110635189665818) (lf 121510062301325) (lf 121510062301325)) (lf 958515) (lf 117658348077086)))) (node (node (node (node (lf 286739) (lf 9371909846634584522782) (lf 286739) (lf 286739)) (node (lf 3288670245) (lf 1022418280549646358) (lf 3288670245) (lf 3288670245)) (node (lf 936862535504150670) (lf 6789194540624220913696) (lf 936862535504150670) (lf 936862535504150670)) (lf 8389566517)) (node (node (lf 112161729937549) (lf 139646433230900) (lf 112161729937549) (lf 112161729937549)) (node (lf 105015105904783) (lf 1022420481317765168) (lf 105015105904783) (lf 105015105904783)) (node (lf 103972048137830297584074776) (lf 8117540273311982485564) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (lf 140204511707326)) (node (node (lf 963857191810515078) (lf 136354072559706) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 1548349) (lf 8117261023746805940236) (lf 1548349) (lf 1548349)) (lf 53332555735073) (lf 3350935)) (node (node (lf 4228112407) (lf 9150611998930776129622) (lf 4228112407) (lf 4228112407)) (node (lf 1646665) (lf 1153035863346249742) (lf 1646665) (lf 1646665)) (lf 1859787) (lf 113258757996549))) (node (node (node (lf 122887) (lf 102266124582956) (lf 122887) (lf 122887)) (node (lf 8560118009301034123428) (lf 1022421579353014298) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 114912791199888) (lf 8117423164328507850784) (lf 114912791199888) (lf 114912791199888)) (lf 7986798647)) (node (node (lf 7600842271574581174406) (lf 125351037239350) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 97318457409704) (lf 1022438074040942648) (lf 97318457409704) (lf 97318457409704)) (lf 1126020867820241050) (lf 3227913)) (node (node (lf 14564139161) (lf 16643981424) (lf 14564139161) (lf 14564139161)) (node (lf 16912982188) (lf 1153018271025725452) (lf 16912982188) (lf 16912982188)) (lf 9003074085041039229092) (lf 3227993)) (node (node (lf 855771350710796430) (lf 9150621013826612281444) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 14564270277) (lf 6936696430122569564182) (lf 14564270277) (lf 14564270277)) (lf 15906676909) (lf 17046683653))) (node (node (node (lf 1253511) (lf 112161863598126) (lf 1253511) (lf 1253511)) (node (lf 33538393350181) (lf 1022425977802244128) (lf 33538393350181) (lf 33538393350181)) (node (lf 14832836805) (lf 1153035864956862502) (lf 14832836805) (lf 14832836805)) (lf 1153058410180968632)) (node (node (lf 14026940559) (lf 927843785336537146) (lf 14026940559) (lf 14026940559)) (node (lf 34638441930791) (lf 1044959920871243838) (lf 34638441930791) (lf 34638441930791)) (lf 139103053766861) (lf 3490077)) (node (node (lf 981886983952621714) (lf 1026932871938179148) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 1144019321196232862) (lf 5682272792713718054926) (lf 1144019321196232862) (lf 1144019321196232862)) (lf 57731273498665) (lf 3309929)) (node (node (lf 12013838499) (lf 1022413881831981068) (lf 12013838499) (lf 12013838499)) (node (lf 1679437) (lf 6493974574551758274586) (lf 1679437) (lf 1679437)) (lf 17114718415) (lf 1035953267681312868))) (node (node (node (lf 11476770955) (lf 12482723892) (lf 11476770955) (lf 11476770955)) (node (lf 8707655931444491223180) (lf 1022435873675477028) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 5839052823) (lf 1153040263674527792) (lf 5839052823) (lf 5839052823)) (lf 14020088513050138345532)) (node (node (lf 12013756563) (lf 13825212494) (lf 12013756563) (lf 12013756563)) (node (lf 136351858360472) (lf 1022438076188426328) (lf 136351858360472) (lf 136351858360472)) (lf 8523571279) (lf 3260721)) (node (node (lf 18144022454287) (lf 1026933971449806926) (lf 18144022454287) (lf 18144022454287)) (node (lf 15369609413) (lf 6493974567954688507918) (lf 15369609413) (lf 15369609413)) (lf 893027) (lf 3449251)) (node (node (lf 56628003266595) (lf 1022407284896333838) (lf 56628003266595) (lf 56628003266595)) (node (lf 8707800064226900869260) (lf 8117396139432208695322) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 2056437) (lf 126454441230366)))) (node (node (node (node (lf 1204359) (lf 1026907583170740254) (lf 1204359) (lf 1204359)) (node (lf 7046832169) (lf 1022431474689376278) (lf 7046832169) (lf 7046832169)) (node (lf 1071970524325265550) (lf 8117360113933724549152) (lf 1071970524325265550) (lf 1071970524325265550)) (lf 2040053)) (node (node (lf 81604190059559036492267526) (lf 1135009369000722486) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 8781442908838841073806) (lf 1022435874480783408) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 14564384921) (lf 1153049061109858372) (lf 14564384921) (lf 14564384921)) (lf 141304291885304)) (node (node (lf 3825475609) (lf 15435874400) (lf 3825475609) (lf 3825475609)) (node (lf 4094124077) (lf 6789122472035066576908) (lf 4094124077) (lf 4094124077)) (lf 827491) (lf 3293509)) (node (node (lf 105014166282395) (lf 1135026961187078234) (lf 105014166282395) (lf 105014166282395)) (node (lf 7047028807) (lf 6125012669280108625942) (lf 7047028807) (lf 7047028807)) (lf 9224444023323630321834) (lf 14630469637))) (node (node (node (lf 1171591) (lf 119858310889516) (lf 1171591) (lf 1171591)) (node (lf 3959808043) (lf 1022435873004388378) (lf 3959808043) (lf 3959808043)) (node (lf 6107619411) (lf 8117459193125526880288) (lf 6107619411) (lf 6107619411)) (lf 13872496543863466164312)) (node (node (lf 2214731791) (lf 117660227125306) (lf 2214731791) (lf 2214731791)) (node (lf 1466419) (lf 1022425979681292348) (lf 1466419) (lf 1466419)) (lf 1810525) (lf 3195149)) (node (node (lf 3959644179) (lf 139654620758136) (lf 3959644179) (lf 3959644179)) (node (lf 69823216705591) (lf 1153022669072302092) (lf 69823216705591) (lf 69823216705591)) (lf 108203214782563847118798918) (lf 3277151)) (node (node (lf 6509830161) (lf 9298276031209849946212) (lf 6509830161) (lf 6509830161)) (node (lf 15638143177) (lf 7010510428015306260502) (lf 15638143177) (lf 15638143177)) (lf 1135037413527748780) (lf 981896878013235276))) (node (node (node (lf 1384593) (lf 11677728814) (lf 1384593) (lf 1384593)) (node (lf 90673421238057828838834188) (lf 1130524463487221792) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 1777861) (lf 8117396151526836600880) (lf 1777861) (lf 1777861)) (lf 1024123)) (node (node (lf 11879587985) (lf 1135009369001033786) (lf 11879587985) (lf 11879587985)) (node (lf 93696104730989123407855654) (lf 1022438074846249028) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (lf 6510305359) (lf 3522851)) (node (node (lf 4093911067) (lf 8486529206778466173004) (lf 4093911067) (lf 4093911067)) (node (lf 5570617411) (lf 6789077437138304417806) (lf 5570617411) (lf 5570617411)) (lf 66527500754985) (lf 3408241)) (node (node (lf 8338730055520019054755) (lf 1130506869958737932) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 51132458639373) (lf 7969714100451206758426) (lf 51132458639373) (lf 51132458639373)) (lf 62129454063665) (lf 10603626526))) (node (node (node (lf 13624270987) (lf 14630469684) (lf 13624270987) (lf 13624270987)) (node (lf 1433647) (lf 1022413883576811558) (lf 1433647) (lf 1433647)) (node (lf 118211661586583) (lf 1153024871048380472) (lf 118211661586583) (lf 118211661586583)) (lf 9445872513900345131228)) (node (node (lf 1237015) (lf 139651802185806) (lf 1237015) (lf 1237015)) (node (lf 94905178124558541550665754) (lf 140752723869788) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 5839118367) (lf 3424565)) (node (node (lf 34636831121431) (lf 1026933972255146062) (lf 34636831121431) (lf 34636831121431)) (node (lf 56630687948871) (lf 8117288046444081840142) (lf 56630687948871) (lf 56630687948871)) (lf 909355) (lf 3375485)) (node (node (lf 88859811120682653817520134) (lf 1022420479036063758) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1695823) (lf 8117423161029972967450) (lf 1695823) (lf 1695823)) (lf 2056419) (lf 139648580960286)))) (node (node (node (node (lf 1335443) (lf 1144001175227203614) (lf 1335443) (lf 1335443)) (node (lf 12416524455) (lf 140752723296278) (lf 12416524455) (lf 12416524455)) (node (lf 62128917192783) (lf 7969822190140798730272) (lf 62128917192783) (lf 62128917192783)) (lf 8523817079)) (node (node (lf 113810124972175) (lf 786486) (lf 113810124972175) (lf 113810124972175)) (node (lf 1450033) (lf 1022420481854636088) (lf 1450033) (lf 1450033)) (node (lf 16711884953) (lf 1153040265822011472) (lf 16711884953) (lf 16711884953)) (lf 3195139)) (node (node (lf 10805780631) (lf 17046683744) (lf 10805780631) (lf 10805780631)) (node (lf 68723570810925) (lf 8117288045344570212364) (lf 68723570810925) (lf 68723570810925)) (lf 1859779) (lf 3293511)) (node (node (lf 87421577519247) (lf 9150612001129799385178) (lf 87421577519247) (lf 87421577519247)) (node (lf 5973352521) (lf 7010456384819777716246) (lf 5973352521) (lf 5973352521)) (lf 7584194605) (lf 1106016))) (node (node (node (lf 139271) (lf 136350985551916) (lf 139271) (lf 139271)) (node (lf 11611234443) (lf 1022407286104293408) (lf 11611234443) (lf 11611234443)) (node (lf 1728659) (lf 8117540257918819696672) (lf 1728659) (lf 1728659)) (lf 141303956283609)) (node (node (lf 3288473613) (lf 126456320278586) (lf 3288473613) (lf 3288473613)) (node (lf 3959873587) (lf 1022438074309378108) (lf 3959873587) (lf 3959873587)) (lf 68725718605901) (lf 3293455)) (node (node (lf 102815008776339) (lf 8412643151291691417676) (lf 102815008776339) (lf 102815008776339)) (node (lf 69823216672799) (lf 8117423153333391573004) (lf 69823216672799) (lf 69823216672799)) (lf 1071984270166999238) (lf 3514795)) (node (node (lf 10805821592) (lf 9372063008604333998182) (lf 10805821592) (lf 10805821592)) (node (lf 13758980291) (lf 7674674279463350894614) (lf 13758980291) (lf 13758980291)) (lf 7584210991) (lf 981902375571374166))) (node (node (node (lf 1646761) (lf 7600977388355065577518) (lf 1646761) (lf 1646761)) (node (lf 103915728511141) (lf 1022413883442593828) (lf 103915728511141) (lf 103915728511141)) (node (lf 1761367) (lf 1153024870511509552) (lf 1761367) (lf 1761367)) (lf 2072827)) (node (node (lf 1812127763) (lf 119860458373196) (lf 1812127763) (lf 1812127763)) (node (lf 31339772813353) (lf 1022435875957178438) (lf 31339772813353) (lf 31339772813353)) (lf 8523620439) (lf 3211559)) (node (node (lf 6241624091) (lf 963883576398102606) (lf 6241624091) (lf 6241624091)) (node (lf 14161633475) (lf 1153003977508569102) (lf 14161633475) (lf 14161633475)) (lf 136904835916005) (lf 3506545)) (node (node (lf 88255274378863047984037892) (lf 1022431474018287628) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 114912724082829) (lf 8117306067439661121562) (lf 114912724082829) (lf 114912724082829)) (lf 13577312605488242360368) (lf 102265185058846))) (node (node (node (lf 1155085) (lf 16643981364) (lf 1155085) (lf 1155085)) (node (lf 34637770711055) (lf 1022424878693253158) (lf 34637770711055) (lf 34637770711055)) (node (lf 118761685827734) (lf 1153042463234687032) (lf 118761685827734) (lf 118761685827734)) (lf 9335178535360133824700)) (node (node (lf 84023517546404981246148614) (lf 14362214486) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 105016045559987) (lf 6124994649384040972300) (lf 105016045559987) (lf 105016045559987)) (lf 6510321753) (lf 3473719)) (node (node (lf 4228128799) (lf 9298140915524447191126) (lf 4228128799) (lf 4228128799)) (node (lf 118211393167559) (lf 8117360104038119899150) (lf 118211393167559) (lf 118211393167559)) (lf 1941731) (lf 3473789)) (node (node (lf 1035920284480454790) (lf 1022435872199081998) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 5302181903) (lf 8117540254620284813338) (lf 5302181903) (lf 5302181903)) (lf 1859763) (lf 9298077834343338311710))))) (node (node (node (node (node (lf 548869) (lf 9371873817837565493278) (lf 548869) (lf 548869)) (node (lf 3288670247) (lf 1022407285433204758) (lf 3288670247) (lf 3288670247)) (node (lf 113813078204559) (lf 6494001599448057430048) (lf 113813078204559) (lf 113813078204559)) (lf 8121131109)) (node (node (lf 94567664820362) (lf 119854284357684) (lf 94567664820362) (lf 94567664820362)) (node (lf 105015240155279) (lf 1044959919260631078) (lf 105015240155279) (lf 105015240155279)) (node (lf 12691792317210438467608) (lf 7969930291925018607676) (lf 12691792317210438467608) (lf 12691792317210438467608)) (lf 1153061709118554302)) (node (node (lf 7895918115861830975622) (lf 125358956118106) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 9224227824150619963546) (lf 6789095450437302304780) (lf 9224227824150619963546) (lf 9224227824150619963546)) (lf 6510223393) (lf 3473723)) (node (node (lf 4228112411) (lf 1135024762163822678) (lf 4228112411) (lf 4228112411)) (node (lf 8486466154191170060422) (lf 8117423154432903200782) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 2056431) (lf 3441023))) (node (node (node (lf 303109) (lf 1134993975838375966) (lf 303109) (lf 303109)) (node (lf 12416589993) (lf 1022418280818081818) (lf 12416589993) (lf 12416589993)) (node (lf 114912791199944) (lf 8117414157129253093408) (lf 114912791199944) (lf 114912791199944)) (lf 8523800663)) (node (node (lf 6420178585566483398790) (lf 113256140750902) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 97318524526761) (lf 972878681226281016) (lf 97318524526761) (lf 97318524526761)) (node (lf 121510733439131) (lf 1153049062720471132) (lf 121510733439131) (lf 121510733439131)) (lf 3383707)) (node (node (lf 1777817) (lf 15435956326) (lf 1777817) (lf 1777817)) (node (lf 16912982202) (lf 6789194529629104635916) (lf 16912982202) (lf 16912982202)) (lf 107598678076773038304280612) (lf 3244369)) (node (node (lf 855771900802187414) (lf 126451354222688) (lf 855771900802187414) (lf 855771900802187414)) (node (lf 14564270279) (lf 6125039690877872898070) (lf 14564270279) (lf 14564270279)) (lf 7315497005) (lf 917509))) (node (node (node (lf 598041) (lf 11677368366) (lf 598041) (lf 598041)) (node (lf 12550758539) (lf 1130506871300915232) (lf 12550758539) (lf 12550758539)) (node (lf 14698569875) (lf 8117360117232259432486) (lf 14698569875) (lf 14698569875)) (lf 141303956054201)) (node (node (lf 9731956877) (lf 918836585008037946) (lf 9731956877) (lf 9731956877)) (node (lf 93091568025198314593337380) (lf 1022435875420307518) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (lf 8389369933) (lf 3277079)) (node (node (lf 120409073868947) (lf 8486484170782192386124) (lf 120409073868947) (lf 120409073868947)) (node (lf 105015844126878) (lf 8560280119092047478796) (lf 105015844126878) (lf 105015844126878)) (lf 62129454243941) (lf 3424615)) (node (node (lf 87650737709102135901454371) (lf 1022405085738827788) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 13893197963) (lf 1153035863883120662) (lf 13893197963) (lf 13893197963)) (lf 8523735087) (lf 1035947770123173978))) (node (node (node (lf 1812062219) (lf 95665028595758) (lf 1812062219) (lf 1812062219)) (node (lf 130304812884133) (lf 1022424878559035428) (lf 130304812884133) (lf 130304812884133)) (node (lf 48934106488855) (lf 7969930285327948841008) (lf 48934106488855) (lf 48934106488855)) (lf 14020088513050675347548)) (node (node (lf 10403111059) (lf 139651667968076) (lf 10403111059) (lf 10403111059)) (node (lf 16644513960) (lf 1022438075651555408) (lf 16644513960) (lf 16644513960)) (lf 6107619407) (lf 3178801)) (node (node (lf 10478164998020239933452) (lf 981897975981359182) (lf 10478164998020239933452) (lf 10478164998020239933452)) (node (lf 11953940561512800755716) (lf 8559982882616152113166) (lf 11953940561512800755716) (lf 11953940561512800755716)) (lf 1117020816129196200) (lf 3375481)) (node (node (lf 125355869642914) (lf 1022399588314824718) (lf 125355869642914) (lf 125355869642914)) (node (lf 130306155323533) (lf 1153018271965249562) (lf 130306155323533) (lf 130306155323533)) (lf 974899) (lf 119857371365406)))) (node (node (node (node (lf 548883) (lf 981871586628550686) (lf 548883) (lf 548883)) (node (lf 3825541157) (lf 1022420479572934678) (lf 3825541157) (lf 3825541157)) (node (lf 8781587041621250719886) (lf 6936768493214165762080) (lf 8781587041621250719886) (lf 8781587041621250719886)) (lf 7852564533)) (node (node (lf 1171471) (lf 1117018059967332404) (lf 1171471) (lf 1171471)) (node (lf 105015105872015) (lf 1022424879364341808) (lf 105015105872015) (lf 105015105872015)) (node (lf 12691900407449987383320) (lf 1153040264479834172) (lf 12691900407449987383320) (lf 12691900407449987383320)) (lf 141304359002361)) (node (node (lf 2214797335) (lf 138553095848026) (lf 2214797335) (lf 2214797335)) (node (lf 33539064504365) (lf 8559982881516640485388) (lf 33539064504365) (lf 33539064504365)) (lf 53332287299617) (lf 3547567)) (node (node (lf 4228112399) (lf 1035945569556414550) (lf 4228112399) (lf 4228112399)) (node (lf 4899528773) (lf 1153042460416114702) (lf 4899528773) (lf 4899528773)) (lf 1859755) (lf 125353386082309))) (node (node (node (lf 188423) (lf 112161729380396) (lf 188423) (lf 188423)) (node (lf 3154485291) (lf 1022424877887946778) (lf 3154485291) (lf 3154485291)) (node (lf 114912791167120) (lf 1153025968949411872) (lf 114912791167120) (lf 114912791167120)) (lf 7986667575)) (node (node (lf 7600842271574514024582) (lf 1035953265466703926) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 97318457409680) (lf 140752723574840) (lf 97318457409680) (lf 97318457409680)) (lf 1126020867820175514) (lf 3260681)) (node (node (lf 1269787) (lf 16912449648) (lf 1269787) (lf 1269787)) (node (lf 1564735) (lf 6936804511016068513804) (lf 1564735) (lf 1564735)) (lf 9003056068993060733092) (lf 3277145)) (node (node (lf 1318945) (lf 9298194966416557129828) (lf 1318945) (lf 1318945)) (node (lf 15638012101) (lf 7010483406417541988374) (lf 15638012101) (lf 15638012101)) (lf 16980484301) (lf 17046683655))) (node (node (node (lf 1384583) (lf 113261375242286) (lf 1384583) (lf 1384583)) (node (lf 26941055082509) (lf 1022431475360464928) (lf 26941055082509) (lf 26941055082509)) (node (lf 16443482329) (lf 1153042462026727462) (lf 16443482329) (lf 16443482329)) (lf 1153058410180837560)) (node (node (lf 10805715085) (lf 963872581281824826) (lf 10805715085) (lf 10805715085)) (node (lf 34638441930775) (lf 1022425980218163268) (lf 34638441930775) (lf 34638441930775)) (lf 16980353229) (lf 3178785)) (node (node (lf 981886983952621706) (lf 1035940071327137868) (lf 981886983952621706) (lf 981886983952621706)) (node (lf 139650795946142) (lf 5903633721598635327502) (lf 139650795946142) (lf 139650795946142)) (lf 66528037642343) (lf 3391851)) (node (node (lf 11476983971) (lf 828739303894351884) (lf 11476983971) (lf 11476983971)) (node (lf 51132727140421) (lf 6789122479731647971354) (lf 51132727140421) (lf 51132727140421)) (lf 17114718383) (lf 1135033558995271782))) (node (node (node (lf 13624254603) (lf 102261024309300) (lf 13624254603) (lf 13624254603)) (node (lf 8707709976289488486540) (lf 1022438072698765348) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 119311441748167) (lf 1153042462697816112) (lf 119311441748167) (lf 119311441748167)) (lf 114852565098911132447113276)) (node (node (lf 14161240211) (lf 13825343566) (lf 14161240211) (lf 14161240211)) (node (lf 1531963) (lf 1044959922616074328) (lf 1531963) (lf 1531963)) (lf 6107553823) (lf 3309873)) (node (node (lf 34636831121435) (lf 1035941170838765646) (lf 34636831121435) (lf 34636831121435)) (node (lf 1026932878649893058) (lf 6789122473134578204686) (lf 1026932878649893058) (lf 1026932878649893058)) (lf 892971) (lf 3473785)) (node (node (lf 56628540203047) (lf 1022408384407977998) (lf 56628540203047) (lf 56628540203047)) (node (lf 8707854109071898132620) (lf 1153022670011826202) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 2007267) (lf 10604118046)))) (node (node (node (node (lf 1204363) (lf 1035914782559698974) (lf 1204363) (lf 1204363)) (node (lf 7046897705) (lf 1022435872735952918) (lf 7046897705) (lf 7046897705)) (node (lf 1712209) (lf 1153018272367902752) (lf 1712209) (lf 1712209)) (lf 16980549861)) (node (node (lf 81605370651179753903570950) (lf 13825065014) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 8781505959783715651726) (lf 1022438073504071728) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 136903762043081) (lf 1153035867104346182) (lf 136903762043081) (lf 136903762043081)) (lf 17249059068)) (node (node (lf 5972959257) (lf 917600) (lf 5972959257) (lf 5972959257)) (node (lf 68723570860077) (lf 6936696424625011425292) (lf 68723570860077) (lf 68723570860077)) (lf 843875) (lf 3342661)) (node (node (lf 88521357582479) (lf 1144034160576036954) (lf 88521357582479) (lf 88521357582479)) (node (lf 5436416069) (lf 6493947550754970746902) (lf 5436416069) (lf 5436416069)) (lf 7584194661) (lf 14630469639))) (node (node (node (lf 1237127) (lf 11543511084) (lf 1237127) (lf 1237127)) (node (lf 11745468587) (lf 1022438072027676698) (lf 11745468587) (lf 11745468587)) (node (lf 1761491) (lf 7969930276531855818784) (lf 1761491) (lf 1761491)) (lf 13872496543863466164280)) (node (node (lf 3288473615) (lf 119859250413626) (lf 3288473615) (lf 3288473615)) (node (lf 3691421747) (lf 936852083230507068) (lf 3691421747) (lf 3691421747)) (lf 53332555817037) (lf 3162383)) (node (node (lf 3959644171) (lf 139654889193596) (lf 3959644171) (lf 3959644171)) (node (lf 69823216705583) (lf 8117414146134136815628) (lf 69823216705583) (lf 69823216705583)) (lf 108203214782563847118798886) (lf 3318163)) (node (node (lf 10625756950164884619280) (lf 9372063007504822370404) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 5302231115) (lf 6936768487716607623190) (lf 5302231115) (lf 5302231115)) (lf 7584211047) (lf 963883579015348302))) (node (node (node (lf 1646737) (lf 11677859886) (lf 1646737) (lf 1646737)) (node (lf 103915728511147) (lf 1044959918857977888) (lf 103915728511147) (lf 103915728511147)) (node (lf 2007257) (lf 8560118009296671146032) (lf 2007257) (lf 2007257)) (lf 1040507)) (node (node (lf 14027071633) (lf 9150611983537613340730) (lf 14027071633) (lf 14027071633)) (node (lf 93696104730989123407855638) (lf 1044959921273897028) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (lf 8523620443) (lf 3195173)) (node (node (lf 6241394715) (lf 9150611993433217990732) (lf 6241394715) (lf 6241394715)) (node (lf 13356277955) (lf 6936651389728249266190) (lf 13356277955) (lf 13356277955)) (lf 66528037642341) (lf 3441009)) (node (node (lf 1351717) (lf 1022421578413490188) (lf 1351717) (lf 1351717)) (node (lf 100344827939109294114947084) (lf 8117288053041151606810) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 13577312605488510992464) (lf 1144001175226843166))) (node (node (node (lf 11476885643) (lf 786484) (lf 11476885643) (lf 11476885643)) (node (lf 34637904994343) (lf 1022418281623388198) (lf 34637904994343) (lf 34637904994343)) (node (lf 118761685926086) (lf 1153025970560024632) (lf 118761685926086) (lf 118761685926086)) (lf 9445872513900345131196)) (node (node (lf 47832447049751) (lf 119861129461846) (lf 47832447049751) (lf 47832447049751)) (node (lf 94905178124558541550600218) (lf 140754334482524) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (lf 8523538463) (lf 3473717)) (node (node (lf 2214846487) (lf 1135020364117442638) (lf 2214846487) (lf 2214846487)) (node (lf 98530627489893313900199942) (lf 1153009475066789902) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 614443) (lf 3391869)) (node (node (lf 88859811120685952419553286) (lf 1022424877082640398) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 5436465223) (lf 8117459189826991996954) (lf 5436465223) (lf 5436465223)) (lf 2056403) (lf 7600977379558972555294)))) (node (node (node (node (lf 1597587) (lf 8486529181489698734110) (lf 1597587) (lf 1597587)) (node (lf 15637749927) (lf 1022405086678351898) (lf 15637749927) (lf 15637749927)) (node (lf 62128917192781) (lf 8117396142730743578656) (lf 62128917192781) (lf 62128917192781)) (lf 8121147495)) (node (node (lf 113811198713999) (lf 15301640246) (lf 113811198713999) (lf 113811198713999)) (node (lf 62125695688749) (lf 1022421581366280248) (lf 62125695688749) (lf 62125695688749)) (node (lf 1117012018962432152) (lf 8560280156475442823248) (lf 1117012018962432152) (lf 1117012018962432152)) (lf 3260675)) (node (node (lf 12416393367) (lf 126459138850916) (lf 12416393367) (lf 12416393367)) (node (lf 8389107765) (lf 8560009903114404757516) (lf 8389107765) (lf 8389107765)) (lf 1859747) (lf 3342663)) (node (node (lf 105014032031895) (lf 9298185953719744233562) (lf 105014032031895) (lf 105014032031895)) (node (lf 7047094345) (lf 7674539171474529533974) (lf 7047094345) (lf 7047094345)) (lf 8389501029) (lf 15301640197))) (node (node (node (lf 204817) (lf 138550008840236) (lf 204817) (lf 204817)) (node (lf 11745452195) (lf 1022408385615937568) (lf 11745452195) (lf 11745452195)) (node (lf 14698602707) (lf 1153040262600785952) (lf 14698602707) (lf 14698602707)) (lf 141303956283577)) (node (node (lf 5435957261) (lf 12483166266) (lf 5435957261) (lf 5435957261)) (node (lf 12550824099) (lf 1044959920737026108) (lf 12550824099) (lf 12550824099)) (lf 6241869901) (lf 3326223)) (node (node (lf 120407194820755) (lf 9150512914241415659596) (lf 120407194820755) (lf 120407194820755)) (node (lf 105015911243935) (lf 8117459182130410602508) (lf 105015911243935) (lf 105015911243935)) (lf 1071984270166999206) (lf 3391845)) (node (node (lf 10805821584) (lf 124805710831654) (lf 10805821584) (lf 10805821584)) (node (lf 14698520779) (lf 1153022669743390742) (lf 14698520779) (lf 14698520779)) (lf 8523735143) (lf 117656804655190))) (node (node (node (lf 900812294652559494) (lf 918829987938271278) (lf 900812294652559494) (lf 900812294652559494)) (node (lf 97318390243469) (lf 828752498033885220) (lf 97318390243469) (lf 97318390243469)) (node (lf 5973401683) (lf 8117423173124600873008) (lf 5973401683) (lf 5973401683)) (lf 2089211)) (node (node (lf 1237139) (lf 13690994764) (lf 1237139) (lf 1237139)) (node (lf 31339772813337) (lf 1022438074980466758) (lf 31339772813337) (lf 31339772813337)) (lf 6510272543) (lf 3227943)) (node (node (lf 4093911053) (lf 8412679181188222074958) (lf 4093911053) (lf 4093911053)) (node (lf 8338874188302428700867) (lf 5903651735997144842254) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 1117020816129425608) (lf 3359091)) (node (node (lf 88255274414891845003001860) (lf 1022435872064864268) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 121510062301381) (lf 7010510430214329516058) (lf 121510062301381) (lf 121510062301381)) (lf 13577312604388730732592) (lf 837756398552432670))) (node (node (node (lf 5167751181) (lf 16912449588) (lf 5167751181) (lf 5167751181)) (node (lf 105015240155307) (lf 1022425978204897318) (lf 105015240155307) (lf 105015240155307)) (node (lf 118211594469526) (lf 1153049060304551992) (lf 118211594469526) (lf 118211594469526)) (lf 2089087)) (node (node (lf 84023517546408279848181766) (lf 136353804124246) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 105016045559963) (lf 7010438364923710062604) (lf 105016045559963) (lf 105016045559963)) (lf 6510321745) (lf 3309881)) (node (node (lf 17044242358287) (lf 9371927891819419615318) (lf 17044242358287) (lf 17044242358287)) (node (lf 127007486173379) (lf 1153018271159943182) (lf 127007486173379) (lf 127007486173379)) (lf 2056429) (lf 3539325)) (node (node (lf 1035923583082487942) (lf 1022438071222370318) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 114912858300559) (lf 8560280126788628873242) (lf 114912858300559) (lf 114912858300559)) (lf 1728691) (lf 7896134291938117009438))))) (node (node (node (node (node (lf 155659) (lf 8043744273325080887326) (lf 155659) (lf 155659)) (node (lf 3825541159) (lf 1022408384944848918) (lf 3825541159) (lf 3825541159)) (node (lf 131405532684431) (lf 7010510433512864399392) (lf 131405532684431) (lf 131405532684431)) (lf 8121131061)) (node (node (lf 112159850864778) (lf 1135026961187029044) (lf 112159850864778) (lf 112159850864778)) (node (lf 131404458762415) (lf 140752723427366) (lf 131404458762415) (lf 131404458762415)) (node (lf 12691900407449987498008) (lf 8117504244514963456060) (lf 12691900407449987498008) (lf 12691900407449987498008)) (lf 140754603163838)) (node (node (lf 963853893275631750) (lf 126458467762266) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 9224218816401005428890) (lf 6936669403027247153164) (lf 9224218816401005428890) (lf 9224218816401005428890)) (lf 53332555800657) (lf 3506491)) (node (node (lf 34636696838159) (lf 1144031961552781398) (lf 34636696838159) (lf 34636696838159)) (node (lf 8486466157489772093574) (lf 1153025967741452302) (lf 8486466157489772093574) (lf 8486466157489772093574)) (lf 1958091) (lf 3473791))) (node (node (node (lf 565253) (lf 9372062969021915398174) (lf 565253) (lf 565253)) (node (lf 15637815465) (lf 1022420479841370138) (lf 15637815465) (lf 15637815465)) (node (lf 941365585509941392) (lf 8560136014899087638560) (lf 941365585509941392) (lf 941365585509941392)) (lf 8523800631)) (node (node (lf 7600770206283894702214) (lf 117654187327542) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 97318524526737) (lf 1022435875017654328) (lf 97318524526737) (lf 97318524526737)) (lf 121510733373595) (lf 3178761)) (node (node (lf 12416458905) (lf 136354877866086) (lf 12416458905) (lf 12416458905)) (node (lf 138551150198956) (lf 6936768482219049484300) (lf 138551150198956) (lf 138551150198956)) (lf 107598678076771388835266596) (lf 3342673)) (node (node (lf 855771900802187406) (lf 1144040757645852768) (lf 855771900802187406) (lf 855771900802187406)) (node (lf 15638012103) (lf 6493974572352735019030) (lf 15638012103) (lf 15638012103)) (lf 16980484325) (lf 917511))) (node (node (node (lf 79791760605869320014184452) (lf 981880382318624814) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 6862972516324592599178) (lf 1022421579755667488) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 14564352197) (lf 1153024869840420902) (lf 14564352197) (lf 14564352197)) (lf 136904835801273)) (node (node (lf 10805715087) (lf 918836586081779770) (lf 10805715087) (lf 10805715087)) (node (lf 11363716799950966136882) (lf 1022438074443595838) (lf 11363716799950966136882) (lf 11363716799950966136882)) (lf 14832853197) (lf 3293463)) (node (node (lf 837756402512576650) (lf 981896876469731404) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 139650796044462) (lf 1153042460281896972) (lf 139650796044462) (lf 139650796044462)) (lf 66527500755045) (lf 3457383)) (node (node (lf 11208532131) (lf 1022407284762116108) (lf 11208532131) (lf 11208532131)) (node (lf 14698504387) (lf 1153042460952985622) (lf 14698504387) (lf 14698504387)) (lf 17114718439) (lf 125351037239303))) (node (node (node (lf 9597722763) (lf 102258474139700) (lf 9597722763) (lf 9597722763)) (node (lf 6936768500368374268044) (lf 1022425978070679588) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 5839151127) (lf 1153035865627951152) (lf 5839151127) (lf 5839151127)) (lf 14020088513050675347516)) (node (node (lf 12013723795) (lf 117661569302606) (lf 12013723795) (lf 12013723795)) (node (lf 16644513944) (lf 1044959922079203408) (lf 16644513944) (lf 16644513944)) (lf 8523571287) (lf 3211569)) (node (node (lf 1302559) (lf 9298140911126400680014) (lf 1302559) (lf 1302559)) (node (lf 13758931139) (lf 1153006176531857422) (lf 13758931139) (lf 13758931139)) (lf 1117020815994978472) (lf 3408249)) (node (node (lf 125355869667493) (lf 1022401787338113038) (lf 125355869667493) (lf 125355869667493)) (node (lf 8707854109071898132676) (lf 6936804518712649908250) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 811091) (lf 10603986974)))) (node (node (node (node (lf 77978150488493595035746308) (lf 8412697169198452523038) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 7046766629) (lf 1022424877619511318) (lf 7046766629) (lf 7046766629)) (node (lf 1071971074416656526) (lf 7674638256163890004000) (lf 1071971074416656526) (lf 1071971074416656526)) (lf 16980582645)) (node (node (lf 43433863553039) (lf 963872580610506806) (lf 43433863553039) (lf 43433863553039)) (node (lf 131403384938639) (lf 1022425978875985968) (lf 131403384938639) (lf 131403384938639)) (node (lf 14564384969) (lf 8560280145480326545468) (lf 14564384969) (lf 14564384969)) (lf 141304291885304)) (node (node (lf 3825410071) (lf 139652607492186) (lf 3825410071) (lf 3825410071)) (node (lf 4094124085) (lf 1153006176397639692) (lf 4094124085) (lf 4094124085)) (lf 12986944727638820388896) (lf 3178821)) (node (node (lf 88521357615255) (lf 1026940568519573594) (lf 88521357615255) (lf 88521357615255)) (node (lf 5436416071) (lf 1153049057485979662) (lf 5436416071) (lf 5436416071)) (lf 2056395) (lf 126452897726469))) (node (node (node (lf 319495) (lf 113261241024556) (lf 319495) (lf 319495)) (node (lf 3959791659) (lf 1022425977399590938) (lf 3959791659) (lf 3959791659)) (node (lf 114912656949392) (lf 7674728328156437577760) (lf 114912656949392) (lf 114912656949392)) (lf 2039929)) (node (node (lf 1187857) (lf 1117019159478976566) (lf 1187857) (lf 1187857)) (node (lf 97318457376912) (lf 1022421581634715708) (lf 97318457376912) (lf 97318457376912)) (lf 9224362949183415074970) (lf 3293449)) (node (node (lf 3959676955) (lf 17046683760) (lf 3959676955) (lf 3959676955)) (node (lf 34638576148527) (lf 7969822179145682452492) (lf 34638576148527) (lf 34638576148527)) (lf 9003074083391570215076) (lf 3342681)) (node (node (lf 6509830175) (lf 9371981942711529554020) (lf 6509830175) (lf 6509830175)) (node (lf 14564335817) (lf 8117288050842128351254) (lf 14564335817) (lf 14564335817)) (lf 16980484269) (lf 17046757502))) (node (node (node (lf 1646727) (lf 117659421818926) (lf 1646727) (lf 1646727)) (node (lf 33538393350157) (lf 1022435873407041568) (lf 33538393350157) (lf 33538393350157)) (node (lf 1810649) (lf 1153049059096592422) (lf 1810649) (lf 1810649)) (lf 1121530463204868280)) (node (node (lf 11879456909) (lf 981886979791339578) (lf 11879456909) (lf 11879456909)) (node (lf 31339772698647) (lf 1022431477776384068) (lf 31339772698647) (lf 31339772698647)) (lf 138553297944780) (lf 3244321)) (node (node (lf 981886983751221386) (lf 112157703012428) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 4765294659) (lf 6124994650483552600078) (lf 4765294659) (lf 4765294659)) (lf 62129454243913) (lf 3285391)) (node (node (lf 12013854883) (lf 1022418279878557708) (lf 12013854883) (lf 12013854883)) (node (lf 44535388872717) (lf 6936696432321592819738) (lf 44535388872717) (lf 44535388872717)) (lf 16040714415) (lf 94568603549726))) (node (node (node (lf 10403045515) (lf 13825065012) (lf 10403045515) (lf 10403045515)) (node (lf 8707709974640019669132) (lf 1044959919126413348) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 119311441748119) (lf 7969840217733447778360) (lf 119311441748119) (lf 119311441748119)) (lf 141304224719037)) (node (node (lf 1253523) (lf 136353267253326) (lf 1253523) (lf 1253523)) (node (lf 34638710399003) (lf 140752723837016) (lf 34638710399003) (lf 34638710399003)) (lf 8523571231) (lf 3375413)) (node (node (lf 2214846491) (lf 113257214640206) (lf 2214846491) (lf 2214846491)) (node (lf 1630279) (lf 6936696425724523053070) (lf 1630279) (lf 1630279)) (lf 909411) (lf 3187075)) (node (node (lf 88858040197222780681601030) (lf 1022413881966198798) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 8707854107422429315212) (lf 8117414153830718210074) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 2007251) (lf 136350046027806)))) (node (node (node (node (lf 1335435) (lf 86868935573534) (lf 1335435) (lf 1335435)) (node (lf 11342766245) (lf 1022438071759241238) (lf 11342766245) (lf 11342766245)) (node (lf 53331750412365) (lf 6936804522011184791584) (lf 53331750412365) (lf 53331750412365)) (lf 2072821)) (node (node (lf 81605370723245044590043142) (lf 14362001462) (lf 81605370723245044590043142) (lf 81605370723245044590043142)) (node (lf 8781505959783715618958) (lf 1044959919931719728) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 136903762043033) (lf 1153049061244076102) (lf 136903762043033) (lf 136903762043033)) (lf 17249059064)) (node (node (lf 5973155865) (lf 16643981408) (lf 5973155865) (lf 5973155865)) (node (lf 8389107771) (lf 7231844329804901122060) (lf 8389107771) (lf 8389107771)) (lf 1876195) (lf 3211591)) (node (node (lf 105014166282391) (lf 8486529214475047567450) (lf 105014166282391) (lf 105014166282391)) (node (lf 5973286981) (lf 6789095455934860443670) (lf 5973286981) (lf 5973286981)) (lf 8389533805) (lf 786437))) (node (node (node (lf 1368199) (lf 125355869110316) (lf 1368199) (lf 1368199)) (node (lf 11611234467) (lf 1130524463084568602) (lf 11611234467) (lf 11611234467)) (node (lf 1794259) (lf 8117504229121800667168) (lf 1794259) (lf 1794259)) (lf 13872496543863466033208)) (node (node (lf 5435957263) (lf 12483035194) (lf 5435957263) (lf 5435957263)) (node (lf 3959857203) (lf 1022431477239513148) (lf 3959857203) (lf 3959857203)) (lf 68725987057755) (lf 3244303)) (node (node (lf 6107389979) (lf 8043708269816829296716) (lf 6107389979) (lf 6107389979)) (node (lf 34638307647519) (lf 8560136003903971360780) (lf 34638307647519) (lf 34638307647519)) (lf 108203214782563297027211302) (lf 3342687)) (node (node (lf 88521290481808) (lf 1144040757645934694) (lf 88521290481808) (lf 88521290481808)) (node (lf 6107537483) (lf 1153018271696814102) (lf 6107537483) (lf 6107537483)) (lf 8523751535) (lf 981897977524863054))) (node (node (node (lf 1384601) (lf 136351119769646) (lf 1384601) (lf 1384601)) (node (lf 103915460059301) (lf 140752723378208) (lf 103915460059301) (lf 103915460059301)) (node (lf 1810629) (lf 1153022671488221232) (lf 1810629) (lf 1810629)) (lf 1007707)) (node (node (lf 14027202705) (lf 113263388508236) (lf 14027202705) (lf 14027202705)) (node (lf 93696104730988573316399126) (lf 140752723673156) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (lf 6510305311) (lf 3309861)) (node (node (lf 4093861901) (lf 9150621000632472748108) (lf 4093861901) (lf 4093861901)) (node (lf 13624729795) (lf 7010438366023221690382) (lf 13624729795) (lf 13624729795)) (lf 66527500738601) (lf 3457393)) (node (node (lf 55528894275619) (lf 1022424876948422668) (lf 55528894275619) (lf 55528894275619)) (node (lf 100344827939109294114897932) (lf 8560009910810986151962) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (lf 13577312605488510992432) (lf 10603642910))) (node (node (node (lf 13624369291) (lf 15301640244) (lf 13624369291) (lf 13624369291)) (node (lf 26941189316623) (lf 1022420480646676518) (lf 26941189316623) (lf 26941189316623)) (node (lf 118761685926038) (lf 1153035866164822072) (lf 118761685926038) (lf 118761685926038)) (lf 9445872513900345000124)) (node (node (lf 84022336846697872777953286) (lf 14362083414) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 94905178115550791936065562) (lf 140753059471464) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (lf 8523472927) (lf 3359031)) (node (node (lf 34636831121423) (lf 981902372954128470) (lf 34636831121423) (lf 34636831121423)) (node (lf 98531217785703672605851654) (lf 7969741115451901263886) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 109412288176133264657432618) (lf 3416479)) (node (node (lf 783718705347707014) (lf 1022425976594284558) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 44535523106831) (lf 8117504225823265783834) (lf 44535523106831) (lf 44535523106831)) (lf 2056371) (lf 918821191845249054)))) (node (node (node (node (lf 1597603) (lf 9150611968144450551838) (lf 1597603) (lf 1597603)) (node (lf 11879653541) (lf 1022407285701640218) (lf 11879653541) (lf 11879653541)) (node (lf 101553310987325458780586000) (lf 1153022670414479392) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (lf 8121147479)) (node (node (lf 113810124955787) (lf 917558) (lf 113810124955787) (lf 113810124955787)) (node (lf 11215841098488869093392) (lf 1022424879901212728) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 1794139) (lf 1153042464845299792) (lf 1794139) (lf 1794139)) (lf 3326211)) (node (node (lf 14563877015) (lf 15301738596) (lf 14563877015) (lf 14563877015)) (node (lf 8389107757) (lf 1153009474932572172) (lf 8389107757) (lf 8389107757)) (lf 1876069) (lf 3391821)) (node (node (lf 105014032031887) (lf 1135026961187209306) (lf 105014032031887) (lf 105014032031887)) (node (lf 7047159881) (lf 8117261029244364079126) (lf 7047159881) (lf 7047159881)) (lf 7315693613) (lf 15301640199))) (node (node (node (lf 335889) (lf 139649520484396) (lf 335889) (lf 335889)) (node (lf 12550791339) (lf 1022413883174158368) (lf 12550791339) (lf 12550791339)) (node (lf 14430134467) (lf 8560280130087163756576) (lf 14430134467) (lf 14430134467)) (lf 136905641107641)) (node (node (lf 3288604689) (lf 138550948364346) (lf 3288604689) (lf 3288604689)) (node (lf 12550824083) (lf 1022424880303865918) (lf 12550824083) (lf 12550824083)) (lf 8389369947) (lf 3162391)) (node (node (lf 102815008776331) (lf 9298086866831360507980) (lf 102815008776331) (lf 102815008776331)) (node (lf 140200551866543) (lf 8117504218126684389388) (lf 140200551866543) (lf 140200551866543)) (lf 1044962122311188646) (lf 3424613)) (node (node (lf 88521290481808) (lf 1022395190134030348) (lf 88521290481808) (lf 88521290481808)) (node (lf 13758980235) (lf 1153024868766679062) (lf 13758980235) (lf 13758980235)) (lf 7449927759) (lf 1026938371845161046))) (node (node (node (lf 1138699) (lf 927837187193028654) (lf 1138699) (lf 1138699)) (node (lf 103915728511117) (lf 1022418281489170468) (lf 103915728511117) (lf 103915728511117)) (node (lf 5973401671) (lf 1153025970023153712) (lf 5973401671) (lf 5973401671)) (lf 2056411)) (node (node (lf 1269907) (lf 125358016593996) (lf 1269907) (lf 1269907)) (node (lf 66524279136309) (lf 1044959921408114758) (lf 66524279136309) (lf 66524279136309)) (lf 8523620431) (lf 3260711)) (node (node (lf 6241394701) (lf 8486466157483194499150) (lf 6241394701) (lf 6241394701)) (node (lf 1613893) (lf 6493947546356924235790) (lf 1613893) (lf 1613893)) (lf 1117020816129425576) (lf 3391859)) (node (node (lf 94569275629730) (lf 1022438071088152588) (lf 94569275629730) (lf 94569275629730)) (node (lf 130306155323589) (lf 8117315074638915878938) (lf 130306155323589) (lf 130306155323589)) (lf 974965) (lf 112160789856286))) (node (node (node (lf 81000834017446539126980612) (lf 17046683700) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 97318524510351) (lf 1022431475763118118) (lf 97318524510351) (lf 97318524510351)) (node (lf 1777753) (lf 1153025970828460092) (lf 1777753) (lf 1777753)) (lf 14093884496544902529086)) (node (node (lf 118208171548823) (lf 138552827412566) (lf 118208171548823) (lf 118208171548823)) (node (lf 103916399648923) (lf 8117243009348296425484) (lf 103916399648923) (lf 103916399648923)) (lf 6510321697) (lf 3359035)) (node (node (lf 34636696870935) (lf 1026938369496318038) (lf 34636696870935) (lf 34636696870935)) (node (lf 127008023109831) (lf 7010591488410552565774) (lf 127008023109831) (lf 127008023109831)) (lf 1941707) (lf 3359103)) (node (node (lf 1035923583015338118) (lf 1044959917650018318) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 131405666967751) (lf 1153042461221421082) (lf 131405666967751) (lf 131405666967751)) (lf 1126034062429536434) (lf 8043708244528061857822))))) (node (node (node (node (node (lf 286731) (lf 963857188119035934) (lf 286731) (lf 286731)) (node (lf 7046766631) (lf 1022413882503069718) (lf 7046766631) (lf 7046766631)) (node (lf 1071971074416656582) (lf 1153012774809681952) (lf 1071971074416656582) (lf 1071971074416656582)) (lf 8389566565)) (node (node (lf 112161729912970) (lf 7516979252) (lf 112161729912970) (lf 112161729912970)) (node (lf 96218744414351) (lf 828759095103651888) (lf 96218744414351) (lf 96218744414351)) (node (lf 12691900403601495359512) (lf 1153035866433257532) (lf 12691900403601495359512) (lf 12691900403601495359512)) (lf 1153061709118554302)) (node (node (lf 963857191877664902) (lf 14630649946) (lf 963857191877664902) (lf 963857191877664902)) (node (lf 9224227823600260169882) (lf 7674539165976971395084) (lf 9224227823600260169882) (lf 9224227823600260169882)) (lf 53332555800609) (lf 3522875)) (node (node (lf 2080563215) (lf 8486529212276024311894) (lf 2080563215) (lf 2080563215)) (node (lf 8486466157489704943750) (lf 1153030365788028942) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 1958059) (lf 3539327))) (node (node (node (lf 1105927) (lf 11543150636) (lf 1105927) (lf 1105927)) (node (lf 15637881001) (lf 1130506870898262042) (lf 15637881001) (lf 15637881001)) (node (lf 941365585509941392) (lf 1153024869437767712) (lf 941365585509941392) (lf 941365585509941392)) (lf 7986798679)) (node (node (lf 7600842263877932630150) (lf 119853210615862) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 797232803100295312) (lf 972878682836893752) (lf 797232803100295312) (lf 797232803100295312)) (lf 1126020867820241098) (lf 3211529)) (node (node (lf 14563942553) (lf 139653412798566) (lf 14563942553) (lf 14563942553)) (node (lf 138551150198956) (lf 8117360102938608271372) (lf 138551150198956) (lf 138551150198956)) (lf 9003074085041039229124) (lf 3178841)) (node (node (lf 855771900802154638) (lf 138546787516512) (lf 855771900802154638) (lf 855771900802154638)) (node (lf 14027399365) (lf 6789122477532624715798) (lf 14027399365) (lf 14027399365)) (lf 15906676941) (lf 1106032))) (node (node (node (lf 1187975) (lf 102266258800686) (lf 1187975) (lf 1187975)) (node (lf 1417261) (lf 1022424878290599968) (lf 1417261) (lf 1417261)) (node (lf 1777875) (lf 8117423167627042734118) (lf 1777875) (lf 1777875)) (lf 1153058410180968664)) (node (node (lf 11879456911) (lf 927843784262795322) (lf 11879456911) (lf 11879456911)) (node (lf 11363716799950764785700) (lf 1130524465500487742) (lf 11363716799950764785700) (lf 11363716799950764785700)) (lf 16980353243) (lf 3326231)) (node (node (lf 981871590588432522) (lf 9298140910026889052236) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 139650796044446) (lf 1153049057351761932) (lf 139650796044446) (lf 139650796044446)) (lf 57731273498697) (lf 3211625)) (node (node (lf 11476967587) (lf 1022408384273760268) (lf 11476967587) (lf 11476967587)) (node (lf 14698504331) (lf 1153049058022850582) (lf 14698504331) (lf 14698504331)) (lf 16040911055) (lf 126452897726560))) (node (node (node (lf 10403029131) (lf 442420) (lf 10403029131) (lf 10403029131)) (node (lf 8707709976289488486564) (lf 1022431475628900388) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 47834326425623) (lf 8117540266714912718896) (lf 47834326425623) (lf 47834326425623)) (lf 14020088513050675216444)) (node (node (lf 14161207443) (lf 119860592590926) (lf 14161207443) (lf 14161207443)) (node (lf 136351858360472) (lf 140752723771472) (lf 136351858360472) (lf 136351858360472)) (lf 6107619359) (lf 3244337)) (node (node (lf 18144022454295) (lf 9371927887421373104206) (lf 18144022454295) (lf 18144022454295)) (node (lf 13758963909) (lf 6125039686479826386958) (lf 13758963909) (lf 13758963909)) (lf 909421) (lf 3424633)) (node (node (lf 1368103) (lf 1022405085873045518) (lf 1368103) (lf 1368103)) (node (lf 8117504253868195217548) (lf 7969822186842263846938) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 111830139851395718072385586) (lf 125354929586206)))) (node (node (node (node (lf 1138823) (lf 9371927861033094037534) (lf 1138823) (lf 1138823)) (node (lf 3825606697) (lf 1022425977131155478) (lf 3825606697) (lf 3825606697)) (node (lf 1071971074416623758) (lf 7969786161343779700768) (lf 1071971074416623758) (lf 1071971074416623758)) (lf 16712114405)) (node (node (lf 43433863667727) (lf 102261024309302) (lf 43433863667727) (lf 43433863667727)) (node (lf 8781505959783715651750) (lf 1022431476434206768) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 16711885015) (lf 1153042463503122492) (lf 16711885015) (lf 16711885015)) (lf 141304291885304)) (node (node (lf 5972893719) (lf 15301640288) (lf 5972893719) (lf 5972893719)) (node (lf 68723570860085) (lf 6493974566855176880140) (lf 68723570860085) (lf 68723570860085)) (lf 1859683) (lf 3195205)) (node (node (lf 88521357615247) (lf 119854284406874) (lf 88521357615247) (lf 88521357615247)) (node (lf 5973286983) (lf 5903651740395191353366) (lf 5973286983) (lf 5973286983)) (lf 1663147) (lf 9060614149))) (node (node (node (lf 581639) (lf 117659287601196) (lf 581639) (lf 581639)) (node (lf 3154468899) (lf 1022431474957811738) (lf 3154468899) (lf 3154468899)) (node (lf 1728595) (lf 8117450185926272122912) (lf 1728595) (lf 1728595)) (lf 66527500640313)) (node (node (lf 1140973581) (lf 113262180548666) (lf 1140973581) (lf 1140973581)) (node (lf 97318323159184) (lf 1022424880169648188) (lf 97318323159184) (lf 97318323159184)) (lf 1126020317460381850) (lf 3326217)) (node (node (lf 6107160603) (lf 138555109113976) (lf 6107160603) (lf 6107160603)) (node (lf 34638576148511) (lf 8117396131735627300876) (lf 34638576148511) (lf 34638576148511)) (lf 57731273252903) (lf 3391835)) (node (node (lf 6509830169) (lf 1144039658134306916) (lf 6509830169) (lf 6509830169)) (node (lf 15638077641) (lf 1153009475603660822) (lf 15638077641) (lf 15638077641)) (lf 15906480301) (lf 927853682484691020))) (node (node (node (lf 1253521) (lf 119858445107246) (lf 1253521) (lf 1253521)) (node (lf 33538124849165) (lf 1022438072430329888) (lf 33538124849165) (lf 33538124849165)) (node (lf 16443449541) (lf 6936804530807277813808) (lf 16443449541) (lf 16443449541)) (lf 1153058409375531192)) (node (node (lf 14026940557) (lf 102262098362426) (lf 14026940557) (lf 14026940557)) (node (lf 34638307581975) (lf 1022435875822960708) (lf 34638307581975) (lf 34638307581975)) (lf 6510305367) (lf 3277089)) (node (node (lf 2214813709) (lf 1135019264605683788) (lf 2214813709) (lf 2214813709)) (node (lf 5570601027) (lf 6493929531958414721038) (lf 5570601027) (lf 5570601027)) (lf 62129454243881) (lf 3375473)) (node (node (lf 12013887651) (lf 1022420478901846028) (lf 12013887651) (lf 12013887651)) (node (lf 51132727140365) (lf 7010483408616565243930) (lf 51132727140365) (lf 51132727140365)) (lf 1144045712428351662) (lf 95668115193886))) (node (node (node (lf 11476787339) (lf 14362001460) (lf 11476787339) (lf 11476787339)) (node (lf 8707709976289488437388) (lf 140752723410980) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 119311441649815) (lf 8117414170323392626744) (lf 119311441649815) (lf 119311441649815)) (lf 141304224522429)) (node (node (lf 1245330) (lf 138552290541646) (lf 1245330) (lf 1245330)) (node (lf 94905178124558541550665770) (lf 1044959922884509788) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (lf 8523538511) (lf 3391797)) (node (node (lf 18144022421519) (lf 1144027563506270286) (lf 18144022421519) (lf 18144022421519)) (node (lf 56630687899719) (lf 7010483402019495477262) (lf 56630687899719) (lf 56630687899719)) (lf 909387) (lf 3219847)) (node (node (lf 88859811084653856798556166) (lf 1022418280012775438) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 8707854109071898083468) (lf 1153024869035114522) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 2007219) (lf 138549069316126)))) (node (node (node (node (lf 1597579) (lf 1134993975838244894) (lf 1597579) (lf 1597579)) (node (lf 11879653543) (lf 1044959918186889238) (lf 11879653543) (lf 11879653543)) (node (lf 62127843434573) (lf 7010591498306157215776) (lf 62127843434573) (lf 62127843434573)) (lf 2007269)) (node (node (lf 96217938927759) (lf 14630469686) (lf 96217938927759) (lf 96217938927759)) (node (lf 8781505959233624260750) (lf 140752723509296) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 16711885001) (lf 8117540284307098763344) (lf 16711885001) (lf 16711885001)) (lf 17249042680)) (node (node (lf 1253527) (lf 16912449632) (lf 1253527) (lf 1253527)) (node (lf 4094074925) (lf 7674566187574735667212) (lf 4094074925) (lf 4094074925)) (lf 1892579) (lf 3260743)) (node (node (lf 105014166282383) (lf 1026940569324912730) (lf 105014166282383) (lf 105014166282383)) (node (lf 7047028805) (lf 6936669408524805292054) (lf 7047028805) (lf 7047028805)) (lf 7584194637) (lf 786439))) (node (node (node (lf 1630343) (lf 11543642156) (lf 1630343) (lf 1630343)) (node (lf 12550774955) (lf 1044959918455324698) (lf 12550774955) (lf 12550774955)) (node (lf 1728707) (lf 1153035864554209312) (lf 1728707) (lf 1728707)) (lf 141303956283625)) (node (node (lf 2214731789) (lf 125356808634426) (lf 2214731789) (lf 2214731789)) (node (lf 3557187619) (lf 1022435875286089788) (lf 3557187619) (lf 3557187619)) (lf 6510321755) (lf 3260687)) (node (node (lf 50031738707979) (lf 927853679867445324) (lf 50031738707979) (lf 50031738707979)) (node (lf 69823216672815) (lf 1153024868095590412) (lf 69823216672815) (lf 69823216672815)) (lf 131407143297191) (lf 3490145)) (node (node (lf 88521290481808) (lf 9298276032309361573990) (lf 88521290481808) (lf 88521290481808)) (node (lf 13893214411) (lf 7010591492808599076886) (lf 13893214411) (lf 13893214411)) (lf 7584211023) (lf 113258758144078))) (node (node (node (lf 1646745) (lf 139649654702126) (lf 1646745) (lf 1646745)) (node (lf 103915460059277) (lf 1022408385884373028) (lf 103915460059277) (lf 103915460059277)) (node (lf 1098999269854691524) (lf 8117414165925346115632) (lf 1098999269854691524) (lf 1098999269854691524)) (lf 1007675)) (node (node (lf 1204243) (lf 117661435084876) (lf 1204243) (lf 1204243)) (node (lf 1515577) (lf 1022431477910601798) (lf 1515577) (lf 1515577)) (lf 6510272591) (lf 3162407)) (node (node (lf 6241345549) (lf 8043744299713359953998) (lf 6241345549) (lf 6241345549)) (node (lf 14161600707) (lf 8117243010447808053262) (lf 14161600707) (lf 14161600707)) (lf 108807751456828358694338600) (lf 3482023)) (node (node (lf 55528894341157) (lf 1022425976460066828) (lf 55528894341157) (lf 55528894341157)) (node (lf 114912724082885) (lf 1153009475872096282) (lf 114912724082885) (lf 114912724082885)) (lf 13577312605488510795824) (lf 1026907583170396190))) (node (node (node (lf 7453250302387237781643) (lf 917556) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 34637904994319) (lf 1022421580158320678) (lf 34637904994319) (lf 34637904994319)) (node (lf 972895731106496662) (lf 1153040264211398712) (lf 972895731106496662) (lf 972895731106496662)) (lf 9445872513899808129212)) (node (node (lf 84023517438318590189256710) (lf 126458199326806) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 94905178124557991190806554) (lf 140754334580840) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (lf 12913153246644708950046) (lf 3424567)) (node (node (lf 2214846479) (lf 981902374027870294) (lf 2214846479) (lf 2214846479)) (node (lf 98531217821732469624815622) (lf 8117315068041846112270) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 1958125) (lf 3441021)) (node (node (lf 8486285992611741450374) (lf 1022431474152505358) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 5436465167) (lf 1153035864151556122) (lf 5436465167) (lf 5436465167)) (lf 1859795) (lf 918821192918990878)))) (node (node (node (node (lf 873787397950750854) (lf 9298185920734395400222) (lf 873787397950750854) (lf 873787397950750854)) (node (lf 12416524453) (lf 1022408385213284378) (lf 12416524453) (lf 12416524453)) (node (lf 101553901350691461164236816) (lf 7674692299359418548256) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (lf 8121147447)) (node (node (lf 113811198697611) (lf 16912449590) (lf 113811198697611) (lf 113811198697611)) (node (lf 11216124826914795094032) (lf 1022425979412856888) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 6241869851) (lf 1153049061915164752) (lf 6241869851) (lf 6241869851)) (lf 3416479)) (node (node (lf 1319065) (lf 136354743648356) (lf 1319065) (lf 1319065)) (node (lf 139100906021037) (lf 8117306059743079727116) (lf 139100906021037) (lf 139100906021037)) (lf 57731139018789) (lf 3457357)) (node (node (lf 105014031999119) (lf 1035953265466703968) (lf 105014031999119) (lf 105014031999119)) (node (lf 13490512069) (lf 8559982887014198624278) (lf 13490512069) (lf 13490512069)) (lf 8389501005) (lf 15301927012))) (node (node (node (lf 598033) (lf 927836087681400876) (lf 598033) (lf 598033)) (node (lf 11745452171) (lf 1022418281220735008) (lf 11745452171) (lf 11745452171)) (node (lf 14430134419) (lf 1153042461624074272) (lf 14430134419) (lf 14430134419)) (lf 141303956185305)) (node (node (lf 5436088337) (lf 139650460008506) (lf 5436088337) (lf 5436088337)) (node (lf 102266595197074) (lf 1022425979815510078) (lf 102266595197074) (lf 102266595197074)) (lf 6510321741) (lf 3211543)) (node (node (lf 120407194820747) (lf 963882476886474828) (lf 120407194820747) (lf 120407194820747)) (node (lf 140200551866527) (lf 1153035863212032012) (lf 140200551866527) (lf 140200551866527)) (lf 1071983720075411622) (lf 3457381)) (node (node (lf 10805772432) (lf 1022399588180606988) (lf 10805772432) (lf 10805772432)) (node (lf 13893198019) (lf 8117423158830949711894) (lf 13893198019) (lf 13893198019)) (lf 7449927727) (lf 1035945571099918422))) (node (node (node (lf 1006739467) (lf 963865985285799982) (lf 1006739467) (lf 1006739467)) (node (lf 130304812916909) (lf 1022420480512458788) (lf 130304812916909) (lf 130304812916909)) (node (lf 7986683991) (lf 1153029268558086192) (lf 7986683991) (lf 7986683991)) (lf 2056379)) (node (node (lf 1466515) (lf 13691125836) (lf 1466515) (lf 1466515)) (node (lf 11511308765289750265880) (lf 140752723689542) (lf 11511308765289750265880) (lf 11511308765289750265880)) (lf 6510207007) (lf 3309863)) (node (node (lf 6241624097) (lf 9371909873022863589454) (lf 6241624097) (lf 6241624097)) (node (lf 11953832472922519257092) (lf 7010456380421731205134) (lf 11953832472922519257092) (lf 11953832472922519257092)) (lf 1049465172316979368) (lf 3424627)) (node (node (lf 1026915284316102818) (lf 1130524462145044492) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 114912724033677) (lf 6789194537325686030362) (lf 114912724033677) (lf 114912724033677)) (lf 958547) (lf 113260301500446))) (node (node (node (lf 112711552835723) (lf 117654187327540) (lf 112711552835723) (lf 112711552835723)) (node (lf 105015240155303) (lf 1022435873809694758) (lf 105015240155303) (lf 105015240155303)) (node (lf 66526963769431) (lf 1153029269363392572) (lf 66526963769431) (lf 66526963769431)) (lf 141304358887615)) (node (node (lf 118208171532435) (lf 139652339056726) (lf 118208171532435) (lf 118208171532435)) (node (lf 105015911276699) (lf 5903651734897633214476) (lf 105015911276699) (lf 105015911276699)) (lf 6510288977) (lf 3391803)) (node (node (lf 2080595991) (lf 1035945568885276758) (lf 2080595991) (lf 2080595991)) (node (lf 7896134315035445444742) (lf 1153022669206519822) (lf 7896134315035445444742) (lf 7896134315035445444742)) (lf 1941675) (lf 3383707)) (node (node (lf 1384489) (lf 1022401787874983958) (lf 1384489) (lf 1384489)) (node (lf 114912858267791) (lf 1153049058291286042) (lf 114912858267791) (lf 114912858267791)) (lf 2007157) (lf 927828391100006430))))))
set_option maxRecDepth 524288 in
private def p21851 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1db436b45e78eb6179a0e1c6d10385011635780448d4b1ab4022469d8d4a0112006c69d00191a6e34d800c8d331a6400642ef8cae0bba17bc65705ed0bc632b82f085eb195c17a46638ca2198a335c6510cd519a632886688943195425045238a22148a292c5110a4936460188d909abb00cc6ae4d39806234e267cc0cd19f132ae32c8caa9a4314546904cff806e33fa686c5cd1a1910e601984388e9719743a54cf78cba33da0fac03503e907e601a81f883fb00d40fe4383806e0e0a1c3c037070d0e0601b838086ff00dc1bf4385806e0e12342c65b0d091a1e32d86868d03196c34046898cb61a220fdc03503f512ae32e84aa8953197425443078cbe0c1a257c65d095d129e32e84a6895b19742564ca58cba329233ac6590ce9074628d81d086b714641ad40a78062029a055c031015514fe28b853e820700cc081410580660412084c0330211041e0198106815300c405440a38062028a052c0310149040601981008a531454294452b8a2a14aa29ec5170a7914ee28b853a8a73145c29c43018cbe0c02181c65f06050c1632f83048a5b145429646798cb219e233bc6590ced19ce32c86728ce319643384ca98cba32a269bc65d1a6d07de01a81f69b33028c0378d9780e21642626cc4d0ba231221abc3830a320d5c2fe4d958b16162403b8d189b2717ac3234d9180e202926c7c031006a0a426c6c51b0b1607841344d538c22354a6c5c611091e192a6c4c3c3013a01da6c3c127037d361608e811b0c95360e323864902520b826c0c3b7081935fe30884350bf935f60078011028d35d63f781ad122d1c1e383870b1ae91a8e32886a29af7144c2df862903d614ca33ec6510cf9340e303859b0ccb194433246e18eae1b82333c6510ccd32d61188cb48dfb094c2c8467d8cca340c33e46a38d461bf2235c46b0bf935e615f85fc9aef195c118832d05dd35d63c38d268e7f0b0c379c73f0eae1bca6b9c201150535c613e8283060d35be24784729adb1d5c39f43498cb6197c14183488d531d8435480448e7b1cf43b487769ad711bc0d3475d8e4e1af63b686bc86331dd43ae85e686270c4c414830f104d0c4e189831910d1356e6ad86c09ad31bac39986b892bf35a426784d109a6257a6b4cd6912de138c4c24d6989ca13a44ac4d6792c213bc4ba4d6592f6135c4b34d6389b213744ab4d619232357e48084e511e9336632d8cd89abb047408046f78ed21bda3afc7690ebe179a377c2c30eea1bba394c7610e511ace3b686b29ab71d843664d598e8a1c0a358c76f0d61355e1d686469aab034c02d4d538932192a353c04503b21b4c3534d5181a606fa6a7c48b0d570114355872a9a9b1ca43b087229a9700c414b4d498192016a6a3c12900b5052e24784748293052c00981489a8b19742e486888d07196c2e586829a0b19742638d049a8703440de4ca5886a32926a0c0d500b5342638587068df31be43a2c7570e891df632b83311a1119f63be86fd0ca619f42f182ee9a7f10a43b84d3d81aa10b469dc059055d34e606380a49a6f16242fb84ac86e30dc4298436586ca007a1d9c4bf0b4601ec1d94d358aba34ce11182e89a630edc1f24d1f8756016a654c3bb086a13142564ca78cbe329c1828ca905760af468f4d1d8d560112653c65f0b1e09041218ca68df71ccc37d47738cbe17ec15d82bd1a3a12ba34fc69f0ee51a8e35187710cc934be11e85909a5b02842064d2b8cbe0cf42e586888e6f014c02b81b68d431a8439b443981c6042221bc4370872007a155c65f067e1a22154c2ab00a20aa2694c65f02821d2a693c6530c4216ec33e45358a2614d2692c5170b8e0df429f4d23876e344a341c33d0d05348610d82150a5107de28b851b03ed1cbe3ba872e9a3f0f1c68ec3c5003d0ee61de83b9003d346e00d814686b317f403a835901d6007a13fc27f0559346628c851b003d1c7e3ab871e9a2f1dcc3ba87509a2b32b43a74d138b5e33aa688c5b51a1f194c33e4d0d814208f419d82929a1714542d48cea8e87340c3be45758ed21d0a172c2e50ae9342615c82ee9a0f08c415c82f69a0b18543384d038efe1dc2680ccf501dd1aae3a686aa99ff0d4c1c04cfd842a07140f04cfb81a206fa67cc25d010533de21d84a899eb038406f85fc99e717ec2394cf18242016a29bc5170a6e1642677c5150a320daa676c217042a099a675c65f046e1642674c5c7076e1642673c0350432016a672c3430b960d1a671c0dd19c304840774cdf806e0e9402d4cdd9882174461b4cdb84ba0aba66cc65f068d335e28b8cd58cb617f2669c2610105334606e80ee999f020c04285af04cd333617d81448da71dbc3694cc9842a3322665c1250379332601a81c503f1331e13f8035042e07ea662c6590b4a184c3394cc3875e016a660c5cd082132fe09d813f003d10a63bf86fc8847108c0298428876710541d983d2837706ec25742518b460942293c5150a4d32f636087610d6932ee32e843b0782129a658c65d196132e628a83690a5932de3c086ff8eea1bfa128c07b04a132d615a82ee99670b8c60e47218d661db43904cb187821d2e21d84ae85cb1dd43a542e385ca01541714caf85720bd2656c77f0ef932ae30a8678995312b42fd8304994f12b40ddc4410886007a0dcc1b9009e06ea652c4c7094d15760278055055d156e2ad80590ab9) (ReplayFast.packedGroup 6 0x89c1704ecd946e2bbc0ae8ecb93c23b2606e8ec780ce3462762c5150a2e3b0e02b80550abd3b0608f81be9d7f014406880cb0eb53af602881be9d77246448a85810d161a0275cc0d50855184e30986788c3316d430c8d0e8d571aac2414eb7839a0afa75ac5a90a4d3ace06d80ee9d630f04206447188e217f2757c6cd03653ab610c81f89d57036c08b81049d5307140ee4d718c2a35c2753c0cd01053a9610b82250a793a8e15d824106013a8608f80ee9b8f14fc6e385389d3f14b411085269a530404694810490b3106c20c88589d3b048c668463b8c7617f274dc0cb07d53a66019803103513a560a087731d293a5e74983049d2b050474983068ee717ec3b94e938b1e090412181ba9d2303446c34e8f8c4a343a289c60d11910dc628983709b6b046408146318b920aaa315c6631b6a18c22f3c2b30c56179a746c5310c620db423e84729d170df46ff8e8508f614fc6ae821b003207d2744c7790e5a174a743c04f02011dce25783c70ee53a161be84729d0716a41354e81899632aa73fc4c7195533a628b8ce88f0f34243c38d0e9cfb0eec3a54cb98c2e32e273dc1411c4539e635886e49cef343c2b882ee9ceb18cc392875283cb08840f24e738b2e174a68ac5b50c32154c68a8d0e8e67154c29186330e661d92683c1271a0d39c66568d0e9cdf130418a86689cdb182418786649cd70f046ce4d159a2a174a734c423085a032420840e781ce03942fe4e6780ca030c04180851c52028c721c3b70b9a390a34ec6ad0d390fbe2bb858507d10f9e1f7857d07cd399615d82410609398e36887109cc314bc0f746ad8d7a1ab407a81ed02ca09c40514e5f804202ec34e46c7875e10b2207c6eb0d8d1026204840e9cbb17143444e5b8ac6015424d4e5981aa10b272bc04f093539561f0842c9ca7033c2154e0380aa380a728c0f5001207b2727c125037d393611182ac9b3f0eec6cf4d818b923602725c1271c82392602981be9c8f172c1a086869c8b15dc2c283ea9c8716bc6fa4e41824e126a353c0230a9a150c3534e3f80b201442154e3d81c6357271dc0d1055a01540df4e398196361a227c05905590f661ec83e30b211116222844f0bf938de1ff80a69c6b03a42fe4e3387fe10aa718c1c903c138be10a81f49c5b01442af47318192109a35bc6b70e6138ae03380849c53019406180a49c4f343c712ccb705dd388e1e084ae9c4308740f04e1f82de042c70b80d90d6a1b0407b400b9a3a011436186eb01f2002c1b94e1d90f620ec18588bc9c37159c6874e1982420ba270bc063012538561cc8ae49c270a0c1a542e780ae0b9a1a9c39f06a5384612d81de90530c3418b88289c1f237c20a88ea9c1b032c0444e0b818a02a2704c067028d381e1068d1c9c0b18043334e03809e0ab2700cd1d0e56121a464c5ad063e19ca462c8c9082a23126ffc5c706fa14e26fec3b10ac937ee0eb860b0a4537e6187874c9bef18343254df5846616426f9c2fd0bf937562e38dd49be3019400f45a18b42198a6e1c6091b8537be08b81008df318a40f58d7b0df20b426f6c5130c521d7a6f5c31b0c12199a6f4c5e70ee1379e2c7826a99d7014402a81b686b319fc1ac8cea9bcb014c0de4de3824a0b9a6f0c04f0859377e17d81489bbb04640804ddb846e0c026ecc59b0c0e198a6ebc06f015537561be84069ba732942be8d049ba317143404dcf802a0afa3a1c7430cc937360e481dc9b97199469f82f09b9317141d183b10a71371e10d81f49b8b04841704dc3863619aa6e0c35f0e2601126dfc5a50c2619c26dec3a3074a191a6ddc7170ec536e611e82969b4b16946d24db780da028a666c60d199a0ec43254db58d3e1d926d9cdad0c8d36c608d81009b5f006c1c04dad844e157a14ac22305c108ee1498295047607e26d5c06d015536a635e869c9b4f185c2934da58c26149a3b7c055092a193c3b7864a9a7301b469c4da380da02926d0c57d0ce1367e2628d9d886a129a6cdc5cb0d0136662e586869b1b167c3314d7f8b4e185c1b485269ae316ac26586709a0f034c0db4cdb96e605c45ac4ccd8c1a192265ac2250abd1a96071810085431a9436b82a0995f031402d477f88f211cc21f81008eeb10ec253476f8c1e157a3b6c2250ac51da62e486808ecf031c05444098b0a10221a9c35307051d860188d988eb714546c64627823e34020ddc65d03750dc631383708eaf19746bf47558cbe35c23a6c65719691d2608d82e08e830cb4683473b80ce333239cc0cd19b50bce32b82f28a43144429045318a2614c20ecc02303b1076e01181da86c300941b0435f804a0d7a03ec02100f903e601580f881ef00ac07b40fb805603ea07ac02b01e902460148090812700a40494095805202520f7c02d03dd07c601681f083db00b40f64363804a0d8a0f9c02d03e51cd632b8cae86eb00bc1ba4377805e0dda1b9c02f06e514ce28985328e3b1dd438e47338eea1cea2f3c77f0bcd1c5e3bf87408deb1dfc37a469b8e9a1a6a36ec74d0db91ba63a686e88d6f1d3435b470b8e9a1c5a36dc7610db51b063b086c083871c2c0e146c98e721b22396c7570ea91c963b487668de31da437847098e121cd2389c7090e251c6e384872c8e1f1c2439246eb8e121c6a36fc7330e911b5e39986ea8dab1ccc36f46d18e661b5234cc76f0d311abe3b7870e8d5b)) (q (ReplayFast.packedGroup 6 0x17dc2538a0f07e611744ab89ff114f127c50a475d81ee1d74241488f9252247c3ccc54312491526395848a8a8f045c75941e98d660242094c5f70a2a145c2f585ad025218b43cc88b70a8e294c0f4856107620eac52a866f08ad07a63cc88b70b5a15240f4854714a628fc18f804b00a2015410d822514763b7c76480ef1436004c06d8085140232a416688a7026a223a45bc54902521e9628a8517116d07a62a4851712221e642d681e9025218b41738a530a9214543d242e78a2a145c11382e70ac1268628a851b1da52376554862f15d122de3d2899f0aa6268a3d2c5450a9626823ccc7a50a9204a428a85170f32243c48885450f3a3b323d2c1290c5a1e8a3cac5f70bd6115a373c2dd11311b9600980848a9304a431685150a2e156c37287950a921b9c3d28a528f4f0ffc1c047a5949e16242fb851502463b541308a39096e11446688a47095a147c481479b8a3e291a373c5490dce04a23c8c10b01ed1b9e3c884fd15dd15262a486e5075a16b437387968e9300bc0158a0e8dcb1524094874900b20ebc1d386e48e931e542d685490dce04a431685f70bd61e8c3d2879b0c5e1e9c3a484570f2f132c21647498b1616b467784cb07be1d243cb47a78f3618bc31686e519de132c70c87968dcb18b42fb85eb08ae19bc70c86e48f4b04a431687a30f222baa3d1c5150a2e156a3d0c0850f3f004c077479b8f361e763378af48f372bbc2838a528f2f28fc2838aa88f2b16b42a486e71d811e4e2fb84748a9316b42a385488dcb2bd4576862f1555152609485490c5a145c28a855b0f222bd22a4c66f0dca15223c8c7910a2a145c491854512391e4628a85170a96154c48d475b81321032383c1ad0fd51b9628184fd15c51526527813389f6292a098c1310a161424574413195c6141c57041298b5a04cc098866f0a921c1c6de81290dca04c42f5866f0a921c1c094875b089a192a3c2c5150a3608840f0475b8d4e1c4e008804901dd1a9e1138cf0825316b42a481310cde1c1c6de81330b16145428b85eb048e1924323875b00b2012c0ff82190446087c38981291caa29545378ad515ea147c3ce891d123606bc0d886a703823134538475b8a9204c433785eb1b051c1e098866f0b5a3afc3838a548e2735c46774707826604c433785ad0dce140c57346e780a2033c06a875a8dcb355c1d8854f95da2b9c2858a5487b70f6c1d3836a8a9304c433785150a2e156c492891f1252150c57a434f859a2802098c5ad02620d3c2a3cebf1d81143e1d68e5708550d3e28b85150ab6249448f89290a8608ba098c5eb0b5a19c43458133063e04c2150c0450e260d8a098ced90a2a145c09887ad1242249c4968543045e3b8431f8ec5054212dc287890c854317dc2f58a4f15d2142c57183af019e10b41ef845682633b642c485f70a2a145c09889230f4a1e8c48e834f045e151c2a482a1096e129c483454d8f021bfc17842a1848e293c0d781b105422a4c12e854f1dc90d3e3d187a50f4e3b6412385410c7e3b14770826104ba0d3c5278ae914d62a4c0d781b10a1608241508ae307120e54067842d07be2b421a7c4b70a1e241a098ced90a2a145c09888b71172150c117863f1d8a0d3c25b88b30a1f334469b41319db20c24123854d0c7e04c41a7ca4f0a022ba2098cec50b1217dc28785150a2e12dc372855f03fe3344256834f10e21e4c4818791112e0cc409846e58bee17ac77146538a2a145c026804b0abd15362f5822f0a9a3b54326854f096e194c2a18ce3069d194e28a890319c634da2a7ca4f13ba053c6718a328a9b0c2428a8517048e0974372879b0f3a21d448d854d0a9e194c5278a93035e06c435486e7053a0ccc383874c8ca714543cf84bf096e2374481807f0ca634da372c5170a861e84764834e8ca7037468c434f8b1217dc28b84ad120a04d425b8a32845f2bbc52981531d9a28dc0248cd082670c7c18485150a2e16b412389151d7608bc3378799121e244445a89130a863b64770825d026607567668a528267244c43985f70a2a145c2f5863f02663b8c2af41338a2e244428a890f0f2e1e542c0858b0a1e07fc10d813106560ccc14788508263150c2c985bb0c42182c15a86531a4e1e143c187811ada1cb43af86ff0a42148c2e985d5069e1d3417881d501820a7409981310d321b92770c58b1dc23b343208ee504d208843ad4ed983d23b62772c5f70a2a145c2f58ed50c9a32d4771c3ab08ad3b662f58ebf1db13b865278a5313863b140ab8cd114353b7e2c582690eb6014402a8221037e294a76cced9037e3b143264a5d94ba147c54e4ed99d7e361a76aced5149e27740a78e9d14653b5676a89c302a63a744e04ed582ba055c74e8a1a9d9b2bbc0a98ecc9d5f1aa475741298252016c3a4c2230e9136f62f581e91b0e192a666ccfd051d1d2610f82688927033c212422f8b0216241178059199a1d242498dbd1aae101c76a4d578bd60ebc6ab4dbd8bd636f2249c5f7092611d276aced50b1217dc15b84af1db23b6c4038edd89de1ffa76dc13f0276346276cc4f31daf13d44ac4ed58b0216242fb8033006200dc23d84110f7613bc3db4ed3843e0782117c22f0bd616b433885150a2e36b422686469da30f846b3c0cf08590ade33d895f1acd08be2f5864b0b5a113433841e99d7e393a0e1c22f03d2075415b81c29d9f) (q (ReplayFast.packedGroup 6 0x3c3c7324f23874a0dfa787c0150032051a73ace750ba91d0e3a18d0e9bf339b469f8df89e1b0b7430f863280030e3c0004dc1871637021abc03706ad1e1e31287869e070e647b44ef7873a3d9a75fc5791ded37be06d8dee9cb70ec472d4e8f874e10923b7c0570edd199e15c86669b8f17146e34e618b6a3a3a005c10f001535560198d549c8302d47864e078172381a708c0b51e1d0dd61cb8374924b043c7204511822624920e1c5110385081e1038e609ae7049c78d4741822e3c8a39cc5791d7d16f62bc8d7286e316f41b846e3843a384232bc6570e810a7e111873883d302cc14f81e90dc53a060328f0280df031c0374d1581863452713c5ab1d0133fe1cf8cfe9a8f173405082968f0f0cc43c3877c8ccf08b419882ee8ad734243bd8666890b159c2b58e268903088c6a340438902010c2424e63819e02221b1c6170a5503e61cb851f010a020c1e4824706c6398c0ec400b88c6036407c40038332368a000c02f08c6002c00180010d8603e27b6c02b021e1aa20ecc2070a3e07040ec4d97818e029c0378d969ed715f42064f6989fe0fdc20e4f67842604543544f65819a3d1a7b1c0c71b6d3d862c3858f08213d7e06783e11c551ba637486ce9ebb034c6c34cc3844a330a039c07500e616427adc0d308593d6606986c69e77033c79d4f57891e156a717c0d5084907160e28e2e9aab04646aa4f55818e1d827a9c5190a2e17dc2398f5187420e027a7c11f0369395e0298e568c2716943094f459e8a0f927a6c7791ada14927a5c30d05e13d260658f4780ce020a7a2c5af01060f9a244cd1d0e56122271ac37f1e220e0a075c0eb1c693d0e2ad8cb98b4e32e275ec0551d793d0627d849f09ed3cfe0e081ec9e7b004409183ad00b53c360318f0c8c7b18f467a4f3b87be0212770c0cf1dc13ce61fb809284df18b4171426584ca15fc1374d5b9ab606ca79bc3a507053cd61d8849a9e67077475a81e09e63089c02d4f2f824e1bee06281bc85bf043410980f505be1bec3624f2d80be3cae05780928207039c0814f2981c60412793c06501860212792c34d08d20dca791c0db033e040a790c0db020932f665e8f0a9e3f10d42544f1d8b921a1a78dc3ad09353c66008805a9e2f072415f4f15801e016a1c6c38d07e61072789c0ef0c2233d26e0c02f069a3702788c5c70a7501a6034806b0b213c3e1fb817701253aa613c8090842b08547544f0d87ea024a785c17b1c2d0dd61a6852f06e93c260ce8db69e0f097c1544f058c2a19d2781c0c301053c06219847a9ddb0fec20085908e2b0eb421646af87160d341b9835f0d5e1c52722c5c90d11223e20483b7080e39142e6888e9c83118c07b4e07849601f26f2c023021e00ac1ce8e068403049c6f28e4083b708040e081da80071c2c68e800306e53abe05e8eae80df01bc13e80a699870354661425b804a0e5468e41298b5a04a412d80131dda3bda77ccef902b605444e04eff84ce09b406680849def162c28a851b1ae6021402880cd1ded3bf62318a169df7243c2a189109dc73bec0a88ee29de314045754ed980da346212dc5ad0bd604a4339825b0cf23bc46708ed89c3f02c470f4efb9462142c5174ef59576054451b4ed98bd63b62779cd831d8d35ce2c58d729de3190431f85eb0c9a3b140774ee9916a0cc444c4edf816227da6b9cd7304d93b66226864c9d7717445254d739c4209aa6abc5150a2e247c48e8aaf8a96246a4aac54312a9266676c8ad307262b92445cedf1ae629b212dcefb04b6222a469c0c3111f0194051488b8b5a162c09482670252145428d85ad03c2014402a8ef284b73bec2fc858b02523aec18285190a2a16b42f586791dea3ba43d1888f1aae096c778888b089a2aec5128a5f155e2adc28f862f11a604d426389989df73aec3d1888f1aae16b42f581290cf2162c135888b1df328940a789ce9d7704a42c585ad1df23aec136821d04d53aee2d681291df201442f58ebb0cf13be62d685eb025219e477c80471d76011c008800f0b5a17ac09486790b1617e413584c71afa0534180833b05593be628a85ad0252162c28d8ef91dfa033477d4efd8b5a04a42f586791d7616b40948efe9deb16b4094804d00b23bf477a4eff8b16145428d8efa9dfb162c28a851b1d923bee0f0826c9df3162c764826a9deb01642d681290b16145428d8ef51def07841334ef58252223c02b80530f46355c2d685eb0cf2222c512814f139e3bce07780131d020212445cef10a2a056c0a889c1146e096c22a8a1d14561134160851f146218bc4454ef1953205445114ab1956205445164e218a2a146c710488f8b5a17ac0948679089a223a777c0571c913bb62d685eb0252132c33c4ee989960daa447cd570b5a17ac09486730b16223c7748ee504d5223e28b85150ab628fc5268a530c5e223a775c0d11d813ba62c08e3b03721a54773c3410d113b9608f80cb037d3b8e55a850b156d3b861f080849dbf08341038a569db30e6c1cb8acc9d77132c7154e55816e02fc4ec4dbd818e0a0c1564d83801e011c0424d578b5a04a42c58d571342099a6abc1211a65349e016802913d5345603280a699db33b40fc421184222a541018a82842308441038a7099df33bc52684ff149533be281850115c132a657185d1152531362c98d14924b042c2a38a12916f16042c48413080e) (ReplayFast.packedGroup 6 0x1cd438187050e3e1b240b143b385ee3a0c41e831112323e0438187050e3e1b247c688e30b4601ec1d988f102c639ac4864163897e04d46fd850302c53e3631686951ae13e0617b8e83107a08b41888735025604d45f2890c9d073e0438086f11d060bdc15c8e7710fa18141624f819d060bdc30a82eb0c5a186442b8f81098e132c486813505c639dc471812912321964316892d0d2a106c5f58c7508461e1c1e18f9c9f0316b430a862d0d2a19c2741c2f71d053c0e1718fc48de714543794361872e0d82120c2411f013b4e05a8f02839307247694f4b99be016c01884088d3b00b434e43598cbe0d626fdc3b509660f4a39fc59d1bf6075c39f4f0d8b5a32aa377c6ef0ec926be2a289ae9d6b1d3406381a684770ae411d86189d070c3443e4e798aee1a0273bc2dd10f936860508cc09aef34fc30c4d058b6e10642e94cad8b66174a3c1c0e70201199e43b88430536209a30cc2b91aed17fe490855312590bde17b83310bfe18642f2c91309a6241a2e0c8e709a623a22a6cca50afa32aa17bc2f70a9a19ec3168615098e3f2a17bc66709620cc42ff86190f06187c6878567057232b42e084d31a0a0f0417b892a8b830cc430f85ff1a1e17042f288ee9a0b179448546678bfe32b426983310c32199c7358906995b179448b47838c0224aa333c3310c3e17fc68785c10c3223aa2ffc54d195a1e0437f8d050f0617fc33d862d1f96131c333883109a620ca3c1cd050f021bfc333882705720b743c14d058a9a32b42d6862d0cf6185434a8672995b179415c887b05ba18143c14c4d8c2e3ad22b4c4351c4510be73c829c85ef15a421786630ee212bc65684291a1e04ac17b475d821e1d723c1c7830de20c341624971826a3d2a2f2c3150bc924e62c283ec9107181478648138832106c49c47878cb2204a2a6c54d05d60c8a2f2c61f0c0212122a6c62d0cf61a543c385e50c0a0cc415c854d104e16b468243718a960dc23c3c5e50c0a180c184867b0c5a08b43c385b50b823134269869512e220dc441497192e2258c2638dbe989b0c2411687870b6a244a5f2c4c71e3d20de2638e6a8bcb0c2419882b90c3e39dc37885e505ba0b122f2c331057217942a6c30910ee153443845e5898e2f94198867b0c5a21cc34a8d711a0a36fc2d68835106e17944154be5848e0bac190454d826a153430c45e588363132250c5e509411df625d8f8c8ae30df423d44ab895212ac2f68da0890b0ae419884850cca15c43be4b2b965630540a78be49ce308dc7414df59fa21a023bec4850e8515c63b8857108521df2177c23105dd204e2e68df48ebf04d4405456d8a96204a177c2ef1a7e19aa2b4c75f0ad215b473886629dbb17147cc44c98776132476e85ed094d199e1888666847707ac38086f705a1025e028809704753f8621d8e3d19613f7e07381089ab3152c32b8d591af53f761dd84c90ee938f61be8e851c7a11ea17bc57105ed386e0f585328ebf194418c875f0f021ddc70d4cb7996e1862379c5170ab62bd2163c1d71bf61bcc1634edd8b563b72696cd2d0b1e0a4a7edc6890b0a1dd27ecc58704d5386e70d866288830f1422084a69faf13944034e6d84620bd24cfc553133d15ae187856a9bd30ad46f48e6c9fab07242fe4fd38eea16143404fd18b0a1d2a7e7c14119ed3e8e3428ce50d010f1e32e877519ee16241e38fa28587074c1614fcd8d2e1a127e5c6950ce93f2627989749dbb132433c4ed79dae13cc76e4ed79dae201a738ce710ee139de38087831ced25be7e4896f09ea13b44b0496f932613ac4b7474d834e068c03680a68ad715ac3a64fc99032202c27487fe887b11d423c843d07013f1e68a81a09a5f196c2e58d2e9f8b0c8c638444f80a6113a7e1cb81030e2ef2597c33f02822cba7e0c3b707d13efe1a08e449f7b01cc7ce4fbb824e06f229cc5c50a7137d62d681291be91a6e34d80f68a5b16942964ee78b963b9a7dcc5890bf912261ce848886070ca418143618a3e0d827dbc60f1ef53ed611e833b06053ece31485309f6317bc3264faf8b961a227d6c035006e14fa7d5c58f04d13ea60f686dd8dba1b0a299c5b30a96186c299456f8ade0f4a7d3c54b0c3618ca372c04f0dc93e961e084aa9af3006c00e8d789f4703ac0a24fa1878234b234dc69b0d853e7e21d85fc9f3b03ac0a645e380ae01542b245238b32075c2a985930a46178c39f4f9b8b8a14ea7ccc1e70a753e5e0bb8c16854f015402782a69f2b2f240bf8ba496db2db40c38ba89f272dc40c38bac96a705cc0bb8b529f233e445d3818716d53e460b9817716a13e3e5e5817f174d36ee0f58dba97bf2f7c6044e939d261dcc1824bdf82da2f7a4dbc553136d2cbe18385870d111cce5f48c1b029e2cba2c9c5930e653e361da84a09dff3bfc033826c9f17033404445598ab214ea68dc0171a353e262c284ae8e9f1c5c3a74f679ece129a4d6c54b13593e1e03a806707d53e160198031034d3e0e06a82ae99e733cc6aecd5d08f53e0615d8f0f060d3dfe74f85630a4d36ee30d85b30a9614cc6dd86329efb3a4c3b983069ef714b474f81dc9a5b17346964f79847a0cec1834f7780ce021a7bac09908113a5e0a08e969ee7045c0834f718b36181c2914443895212ac2218441878e007a1e2c441078a129a7b7c5af07d93da600f80371b8d3d9e2fb85909ccb)))) (q (q (ReplayFast.packedGroup 6 0x150447f848f0c9926d628b82710a3607f44d28a70935f145449085890bee04a4499887d0b36370c25884bd095a243209ec58b0bf2146c28c8305027a04e43d6801e935b26b457a49a5937224b2121c24302523dc21d4cfe915ad0b9e7a68a48848724cc12189af075211247f282e70bf217c428b85eb0d262bd457889ad091e0d5c56f84c1134926be173869315ea364c4d6c9ad0a2a145c49489af1369385670a839d07362b8270ace1515d50f6e28a851907b53fa6572852f14f93d3651d852f14a52b7e56f8af49bb3166c3038f4d1bb13f9e1cb839d159d3f9628b851b1d592996565851f14c92b7e542852f15bd3f867e88f78848726841214a6d84463e0a121c92d1eca0b9c5368fe10bf23f9455d8fe70252389c7f48311049e22fc12189e09fd304a441e4fe78d263f827f2cfe50cde1a4a7f2c5f70bd6115c32182e294d3147c5344a6f95ea2b5428f8a6e9fc71e6c5294fe185ce145457a8ad514de147c4904f719ee224b27e8c139027a34627e5c16312613f161b188569c9f22fc18a893286c70d8c4504dad8a2a145c6d6454f832e332a173c9191c9e0b9c32286410a2a145c2a78dad875e36b2727c5150a2e36b40298e4e9e47145428d8f229f7327541e78acc9f3f28f41248a4093cb27fc4f2816f14350b0651c8a3f058229027ceca9314d6092c4ee4f998416083c52c43df87be0daa7c6c5170a3211bc1c14a5794ae147c53c479b8f3628e27c4c09d08193e064df8a11079a28327b8c87d13423d9428a89210a2e20f40eb8a6d0ab619045374f6b83ae20f2716c0531c59345e28b85191a2d26b628b89ac9ecb145428b89210a86249a4dcc857053620f24d9c4cf121926b64d685530a8626e24d6c5150a2e26b44d94a978ba22a5a798c5150a360964791c21d03bd32a66548aee9d77294c75d8a3c9e0729ac28f8ad09db3038c76c4e8b8a2a145c7164e89875a10aa71ec3af0ac136365868bd702ae2c72586c15302ba2c326a4c3ad1a9134b6427829b1061324e61f85031939268e61f8ca10a1632724c5c5771ed525ce2848507193125b62478646910f167c300854b1d123632220c149028a10d400a844090bf2e241fc8c928c571804315482387823a2a383c5c9076e1042332c5c51f5918861d183ad080d110e1e28cbf088516c618d866486731c1c45d83390c42208c49645598ab216c2411c8f909b2244a310c92d087618840a08e2317ca269c26e89728c4318841e08ca5104613844d346218c42205426e88008c43138427a896c86731c1c42f8339131516ee019803708f50ce63f5892d09c213d44b68d9f1962221c18d843b129a167c19c8e3d13450ce64438609113a16ec31083389317217c383892d11f213cc3f5485f8e0e24b445d81411226136426e88f9196223aa383cd2d0e0e0cfc45d4707917634b478187eb0782227419e891309b6329421a84af05fe06e438387690d2e3c8c28d851703fa28ec42f848f1bde11d242fc85f03d6262a791c7570d2d34b66968e451e07244c3f584df11d534b645d8b2f82822cbc2fd8d2c99d316b433c497188760f046748fe08bbb0ad44b845c38b86177275bc2e318e53a3626081ad18453a2e2e484109d070e841c14e778cba3ee4257423b8c5208ea712c51706fa171c2b885fd0a7e039c75b46a38c2a19c217ac6a305e919f606786c68ac3145c28a85608bbb19f42ee85e11c49177668785dd0cf919962ca86649ca314fc29d83551e45390e78781e286730ce43a14dfb8cba3e7a3adc4210eb535964af8d648acb14fc2b2853a9abb154c2a289229a5b3e243444d17874a0e0230dc61b1d19058e0b188a092cf137c4b34ce98b8e0df42b88199082126c60a48e2b046e09aa471c5ed1aba11ca410c5431041121631284848acb0e9411085648e7f171c745462b8c3616542a5862a8e7b345c68147358a96150c4d8471f8b92101a382c4070e070e8c1c146f181a20aba377c3af1e611b861e08da08d931a2c3b44097812e10b2330c0a10b9a034c0688d2c829710cc0a54633802a00640a645ff8d821b6c72845a380be02422b9c25d1ec915be12c82148a3b183433843d5863e3c32161c11f19a1094615e830682c7058c43e4243810e3ddc121830482c70b0c49082511266187c15982dd0c0a058c7138d7f19720c242a081d30dde18ca0b1c16312310ece009804f01dd058e31682e305ba0944499861502c622fc471862d125a1a5420d88c918ea20f4731807b16610d8e0f58926858709444998163117e39dc43e82b30c06147430a862d0bfe0b0c41e869511910b0e18b873e84a318043308163117e197c316892d0d1e16541288363107a08dc2d783b30cc60b0c3bc88f10e8a33a4493854b1c361bcc72188568767130448c42c3925a165430086630eee1bc43bc872d125a0d8c41e85950586341448c4363863a24b42ca86010cca1ddc3928251076615046bf85fe84a324b42ca860111c6130c6c687790e3e1b8439689190836168c41e831d00f60f4c1ea856f0ae60d742a085ff04a2074c1b145a38b46238a2b7c56f0ba5168e30084c31b1a1ddc39286f105860ece441887c858718042a085ff0b52185c73b887d0a520acc18d82c285ef3dc439e8dd882c718b40b1869105ee24cc18a82eb1cee3c0a0b1c2f712323a0c41e8311045a0ecc26384cb121a238c09a85a300f6) (q (ReplayFast.packedGroup 6 0x291c2628177084a0a5c1f88208866b00c42ce430b88b211741978aca8487145c28c82431ea625641c383f91595090e04585810b120fc420883a1065e1e4c6aa8a4702ee0a5c104c6b709ed024e2268acf001217dc28a851b0616116423a85bb1ea611cc08b80db07fe0de468c89f30052024c09484cb1cc6275401080af066a35540ef8f15148e298c06a8e8b02262a2c569820904861aaa19ac1291cc62754057811700a206fc523811302ee0a5c35986cb0365024e22685f700120c2c2398f5307fe27cc2dd847501b6346402e837907e2045c22c8acf099a0f8421089d500b602bc19a86b5012605940bb8ceb148d0cd639480430c5a1a5c56a430b959e12c428a832f159611744be830b130613341f0833510820d3c0e98dd8869f14544be859b0c0e145c4bf858b0af209b4184866b0ef235b4290854313010cd628a897d0b36181c2d087791ada14940eb887e861704a42658e6306162752197c5170a323a0a185c84100f624fa004c009159a13fc1a740098b0216242fb85170a320c2c523811f0012059439b81b7018a27cc2068181030e0e045158a0d01ba11342398db480130c2c5238acd0bee0cd451580dd089a2b3c1cc832f06c6283423a875d0f76201c763859d001227521b1cacd0b0216240198ed9031a27cc20683f70ffd0cd6566812b089a2b3c1b183350e4e1acc35e8467141a00cc06d836f1a32019402e89f3016a3ce2233c0d9052603da1b7c11f0066036c6ca81930df50d8e087854714190c2e1858113069d0c2e566830b145605b405f81b30d9a1ca419a834f889a2b3a19acacd0732120c149832f01b62832197c5810b12145c28c8459052611745068acb00663dcc1c38f891a310c2e05f844d159e044c1cc830b03661b343948547141a0a4c241430b82e605dc50689f300663b62180c191037107de10b828103ed0b661418f0885ab089c3228e3c837b06f4523429388b2145c28c846108d22b3c3818aca84870e247f383911f1a2b2a07dc1971a8501060328cf8801327cc05780790052059428b851b00120104149819b03222834523810b052e1ad436d80fb14f207f41388242852f017c28b85191c223cac56683f107f23d4456540fb80420b6436085f90be2145c2f58205059a07c435480fb071211641b7835715950a4e06b8a2b01b228340198d94848705944f980af0b461ae436b85170a3607e466485bf03fe298c545824b053901062c0858b008207b614b85bf052501064f98abd0486017c057816505aa1ad436d80090a2e146c0fe8a790082283406c82cf145607b410282d999c62a72020c9f3157a090c02f80af02ca0b5435986cb0d6a1b6c06b8079006636540198abd0b0206343448a4701a2145c28d81fd14f200240b28edb1fa201041988846808307b4422804109a606ca121c5170a3609c413c824285ab145c28d80911d5209c4121c1fd14f107a605880bd13d9070e305816702d2278a068c0d103d2119a068c0d106560c2c0e1885703d222842c0858b0bf20a3c3f8832f117e0b5418041c3861603441958857038616042c585171992388414741c383d20d3c45080d10b1614542bc85170a36090c16481c314be29d467682d88387070c0f48322848707a41a781c304860c8c54c41c38616070c42b430b91420344195858b0bf20cb419a87f1117e1eb47e88306858f0b3c50441e990fa07a41858309058e2282185c0d10656162c2fc8301117d07a64508129107a21f418582c681a3034445041b5832e06d2068c0d106c607a416ac515124224cc2cd82990612340c3bc872d125a145c4938f6505a916fe28b851b042e07e20e1c777006a070a09ec13d147d070e2c0858b0676352c3bb40d181a20d8c2c0858b03860a44233c3510ba9070e06885bf0bf2090c45f869b08ce0d1c2c585811b1e17dc2f5819d033e070c73b8135121916fe0f480d10b1616046c787770fe21a6c23382fb123206e40d685bf14351dde2fc8fe08d370d8c2a085d58d261752314c0c51e9d182e500817b13cd175612185eb0c9226b22dfc12b0bee17e42f587f1025e39dc48641c38b3a28a414581c28b3b146c28c806d01ba007a29ac2fb0645119e2c0858b051e0d4456440d181a2215a1b1c1e9061221f4163c1290a2a0acc490883d0c1616744968f65058d0d4628b851b043607e20f4c0d106a207a455642d990fa3dac49041e990fa090c54c85170a360b641b18a7503f207f41458cc700aa086c4f88a8915763acc50581e919a228920f4c06302f63d940f4436384862a64166854714150d461a7812910fa0c5c41e434f90fa0c6c49942d58b661752153ca05142e14bc50741c3943e27fc1668a22827b0d3c51d40d18a2e146c13881fd01a20d147e28a7681a309c42c585f905aa0c1c1a5813d060a145c28d81fd06c6287c1a88a3b01a2065c4f5806303860a9c0df4351829e271c16dc25d05510b5628b851b04e207f43d683631fa20d2c53b413d84e2145c7e2813c8387145c49386290b7e1ea43d585151242146c13881fd143e29dc1a581651376090c5398129135e24cc43e87790eee1dec30382b303860b6c3a286f705aa37b429a80d908ce0d4434d413d8a2e249c31485bf1f961454490851b04e207f453b834b027a0bec4dd82430bd626d409489af126621f43bc87770c0e0acc3a286f705aa37b46bd853508ce) (ReplayFast.packedGroup 6 0x28b21c6c65300120eac02183df02620e342d1838f005e044c02581ff044208947648a21143a008c75786ab02ca11642318f7313fd0e36329838f005e010c089800907560f7c09881530f0a29ac01185a303fe347435586cf08b20e340d981651ee5194e3298ec91462010c0a98ae88dd31ba414e4727817a02dc4e4450793b6141c4ee47238226042c50946fb88c61aaa36dc5d113da0fd454646d7871a2b6a35cc11302222a9234ec0bf1dbd0f6e2c08589080e34521cdcaeb1dfa2b72163ca73058e2a6a069ca3101a628da1b3c0c5037d034e3178a228087002402184551d82145428c805301a5089e06c875c81db3b140df4043808600244f385150a320d9c1d5836b006216242bc851b08a2115452683db14960fac1cc80c300ca007c06b80db01da280468f8785021e07fc113821b044a28e451f8a3b147a008c16681c101821a721b3c3db14a61ae451c820d0046292c1cd8451149a0d9c51e8ebb01821b5c7b6854714011b5e060872308aa293c2288a4d0a0a107c1e483cf1e4e270a1b3c451149a292c52985eb08aa293c2828367147e1b36326862f12290d9e01885190a36292c1b380bb1386019400f80db1402114452681f7018e17dc28b822319e20e7c52482e708ee118c47b43678d7228e40fb8a3b0382031c2288a4d066a294c525839b041a008c018851b0a320d9c4e18065003e035c06d8a01021e1a7416782cd148a28fc1418e4c86cf0d9c50d46b988aa293c4d08a3f14a60f6c28a851b0bd61144526864d0c5e1ae43718f311386058452046b99d7624a21edc3df13860f6c52783350d6f055c50d40d386d616242bc80d31d351ace3d289148d37034c215436f8a2e00c401a89f513fa27ec4f5852f06dd19ae57283f515b919161f884dd12dd0ade1f884dd056d181e2c085890819168e28a85170abd0e36574846314290aae0658f4e8117032c7dd4043801216242fb82ab0086286c32283df1496115452784ad08a2181c1e4808b071a2922045c08b0b45181e1ef8a4b011616042c485150a320dac029839f0112102c52481290c0d191650d89c306cf055c22a8a4e80870024021845506cd182e57a8a9715cd175602481be8b4716042c485170b450d9e1b38e490ba9181e1fa849c8bab15e42c485150a320dac10483ea86cf145428c805700aa013c1b3836a8087022c00485810b12145c1ef80430b47103467f40438556010a1b3c367023e168678c80ee893b127449e84bd1269127625d84c312c9010e2c4800907be1604045840b0b4217dc2fc85eb1cee114422a84730baa168c1e4849d0c0e002428a851906d60eac0c08e410d6a1aec394870900862ba424f84fb12c1010e28a851708ba13fc7a0895b12ba010c2a28aee893b2b5c56c8adb09fe12722d1c5f708e617e42f58e770b121604045840b0c162b5c56c85a30e423b4a305c38d0c0f2b84571845d093e255a1c6c181016a390435d870f1da60e3427d8ae88bab17dc23985890b02022c2058a31145a28bc519845d09f625622d1c0b51c2e3c2c0b28f73116d16861ef851707e233fc23343df8a2a14641d383de8b3b2b6c2348a148b37358c15b45498a9211742308a0e8a932b642348a128a4b00cc0718ec68a43145428b8cb489ef18fc2ad42ab801211541558a4f0412162422a808b0b02145c2068cff08ce11442fb851719fe11cc06e85150af2146c28c8ae915b611744ae87b31a323e1c1b5805907562bbc29781f915010aae06e80090b0216242fb84b1094e13dc7648067006e35f42dd8f3b029a101c23382ab0f661ed427280d089ef002427b84510a2e149467f852107f20824524452588a2022c2c085890bee145c20883530a8e11d2290c5890bee12c42538f530a42160428b851b12b20adc4b5896109ce03443ff86891dce064442e81fd114607ac51d452189f2082452644f78b1217dc25884a70012114404585810af2145c20683eb19fe119c24e84f909f62b8224ec93709762582233c3f707f22b5a212c3a31f190e1e2fb8033006e11da1b7c7c30f8e12d43e54363806237c21a7cde50a910a5e0918f1a8527036c68c4243897a12dc25d894e837b0f847314079897e13044a3400980122b4403c8a2b037a055c4ea41bd80122b4403c8a2b093e16242fb84a70af2145c28d8519037a00c40328e811e4e007c09483e501b62834149824308f60e843d3424392ea13044bc41bd80f228ac00485810b1217dc4f9829707e2103420880cf07420cbc22c834f141a090c23a8e1f024606f21a7c5f70bd60c2e7c68456852f27cc00485f70bd60a5c22b830b07ee0fe45668acb075a3e32185c00915a201e4515849f0b1217dc253896109fa13ec5238f5d15990a5e03c8a2b13e606040048ad1093e16242fb84a70a2e146450682930486202c40284fb08ea11ec56683ad0701090e03c8ee5034101e62c485f70012129c2c080dd066a01e44ea8ec900ce00cc01b8d7d0b760534506841105560a4c4af87b880f30cd403c82430b1215e400483ed13e62b442c08acd081a3ee427d83f7126d090e0048ad10486034c0ae8a468487090c091800915a205740df8a46848700243ca4093819e0f84044812909990026226809300122b3c2808a470413047c6a8409380121134567830b0bee17e42f58093093a39dc7af89d5066a27cc12180590096014402a8edb036e))) (q (ReplayFast.packedGroup 6 0x76611285f70a2e146414183db1e6e337c091847481e3034c2df80b101e2076c0f989f50012034c0d889fd0a36145437189e90a3e00fc01e89eb0a5e081c10885570e8e1b4c536824703b10846111862d1c31081e4fc89fd0a2a145c2f5864d13de07c631789a883b702c407881f313ea002406981b113fa146c28a86e313d2147c0568517075a076c4f185bf13d614bc3e4848113de0b3445541db875a081c00480b101e207cc4fa834d01a606c44fe851b0a2a1b8c4f4851f015a00cc08e848100b627bc10b89eb0a5e076c38883610792124a0edc1c1007e00f436a86d10dbe07c40ed82dd0aad081e07881f30b0216242084131807600fc09841f38012034c0d880b101e227f428d85150dc627a428f80ad065e0e84768803700120d742fb85eb13f613f418585f70a2a278c23a848113de16fc4f582cd115104de1ff836a81e303c40188ec881e300c40328d1901a607dc0d8851b0a2a1b8c01c80ad0bf203c40f980a704e21d54108836b0662035c00485890bee145c4ff8a03140a283c1538ee103820d3410388b9095a04dc36c436b8a2e14647a8433180ca0a4a108c0d300ca03c40d8821083e703c403280d3036207cc108c293142d07ce28d80d30a2a1b8c03280f107e20ffc056821102da07ca108c1f7001216042c585f90a2e287c50e89ff145a0dd40e083730a5e1c643448307145222e436a80d10666081a0f9c51b01a6145437181b100ca03c41f883ff0bf217ac2fb8e7703ee00f4056800906ba16042c5851706d60dcc3448307042203440518271070e295c28f8a6506ea2984297871911721b5419881f2870f145440684d310210dce0cf828301450dae00485150a2e280c1538ee10a3e229c4ca421180ca06ac14981a2826f002401285150a2e070428f8699026e26520d8c3af0a4103c60b980d300ca00c468c851b0a2a1b8c06b8ee1036207dc01d803f015a002410880a707e20ffc0788a7b069a11a4098c13101ed03c607880d701a600ec056836b0f2203d42a482cd1e7a088c2348a9e86d700fc361870b02a600247928a2c85b30d341b942118a36034c28a86e300ca00c468c80d71dc206c40fb803d04e20a0c16c86c502a61b5450f8a1d04223cfa16cc0d701a607dc018803b015a1e4407a8459065e0b6416782cd157e2a6c49282230242352456142d981ae29dc53d82cb124a29cc53f82231e79084628d85150dc600f405682cf059a298454d81c1044636b409081ef00b62b241d0852f157d06c606981f7007600f40568a6b150228cc0e081670362029c1388283158a0b3c0f4cfa901e906c6078803b007e00241f883ff0b3a2b6c07b834d02631b0c385837281a702f405f81e90e4e2a3c03280d31dc22a4a069c0bd0e4e07a401881531d922882013c5150a2e13da004c00908a2009a02fc3911a39011628a851b04221b8c4454043818e0b62013c00908aa010c01381310a0e05740a78a3319c6034c0218131035e06c40d680090a2e00840ae814f15d22bbc5548a33073a18bc109833513f600a402f8ef7008a1ad438d8f2b090e0fc467f85470dad04c60218131004202dc0ae814f15d228cc089833519c627ec554802901a62bbc1ce862f0426353a069c04302ba002406983a7029e28cc19a89fb00be338c55480b70a2a14641b583c90a420d443c28a9315023e645358275049610bc70341318012034c1d38027008627740a989c119c604c42d1826f80aa3342098c9cd13b617ac36689e081a7009c02180d315d205744ed40d38086034c05f80090a2a14642bc80270b120fac1b5839f0712015c098811304de120c3958387071a05740a98cd113810e364ee8adb0042053c0178a331a3a338c1098aa8870f010c00485150a3215e42c483eb06d60eac0268ecc84df010c00485150a3215e4013858907d60dac1cf845d15b605744eb40d38012145428c8579004e16241f5836b073e0eac1c4804302622b844ec8ae515ae044c01080b7005e034c22e86aa81a7084c1068aa11342299a013c04300120f7c01380bf017a1a745718a8f00ca33e40af8ab4804f0e3400483df008616042c480d3066a14947648037070e360c20583c9004e27f41cd866b0f65009e01b85250e463854098826f0752009c387871b083e2b8456b8a1108c6120a013c0270a2a0fd42a285510f1601121fac0270a2a145c3e4878d0aaa01121d4c5150a2e154c2a587c884df00dc29287231c2a04c4137870f0e36122c57089f915b20fd420e426f8b12160401b840b006a009c29287231c2a04c428b826f042201143c4878f0f1a1b6c1d4426f8a4a1c8c28a851b0dc615cc4458653008a057c0118a5e81a700241ef838d01a626842a380430a22385409881ab001208bc35c815304de194a35cc517146228744ff8023041a00ac355845908c60d4c516434f8e6e054c0a88ab8852700cc14940d380861ae41c6800907be385409885150a36151c069834f03c6098439bca3302be28921a7c0430d7200241ef838d1c2a04c428a851b01a6054c0a881e304c22ae2069c043035608bc069865302a628c450e834f13fd194e5748a6b069e2852069c0d302a623721c6c5150a3200241d5836b0792010c1ef81310a2e194c089838d006e33fc1a98ec907e211643678ae302a628ba367c399083a3534241438d808600241d5838d15b6168c0258ec902a6) (q (ReplayFast.packedGroup 6 0xeae1d785a280f312dc03c43a98cf619121d3c5851ca10e7e30485b087170edc3ad423b865a08ea052c0c901490b661c582d8813f0f0c04f439d867e2cba1cdc6050a450e46304856a871b180c2c943898cba3d9a000c10f00010e1e0128dc086ef06346f7437586ea30ac0c58b7286eb05e40bb8b8486e70dcc3f884df11e10dce27084dd0fbd0dae18e831b104d0d8e306867886c32f140bd8b8a86bf2c6461a83cd185d0d460718e871b6d0d36064842a86630fc4322896f09a2203a185c16701ed02961ff80a485df10cc6b742ed80a601442b142d58142173419d8db8859f03fc23d42c789de13d440242c1875a396215bc7e109ae1f92157c7250dee187c16e888305a2150476e42a784ee09d4623429f96f22ddc1398b82847f18444b64211819238da103cd9f029907de08780f6813f08fc04f807683e7106c20b88c683e3016c24082250c9107be06a8cc3090219220eccb6904f2300a0e0c609061e0bba09ec6051b7504e633885ad064104c63378c1a824b0ccc11885c2822f10d473d40fb92e232c2069c0d307d903e62ca866881e305fc5a540ed8d16366a069c3b7085502360508f611a8d00f6064803c80c71ba40d9403f819200fa020c139057a3de201fc3a11c6500f61d083ff084d00ee32c865f064500e622384530bf9003601c80b1001a280405680ec8073003406980ad0012145428d8a170072284405a80c113c6281c03281f70dc6281407c8a02807302c4006820914010046004835d0f29003607880d3016202b4004835d0b1217dc2c585f90a2a15e428d81170262286c0068a4b016a03044f38a3d006201940fb8f270dc6010451d83e514722904182844d149a00441118cf101f2294c0ec83a5148a292423b82ed059e118c446401194820b0409e831510c9003605881311436036408b80d3015a003400880130106023403183af0d4e02c406981170262286c06c800d015a004c0418039147a02cc4f3808d1472018c1a88a3b0382002409b8a49069a02141e4803b007e00f409e86ad0e1a0d7a031c0b100120d747f18062811b004c77081f3149d018e05880d30bee16240098ee1095a293c28a84c1097a263201cc0131dc2293c50d8cf9024900360588a1b01a602b4004835d0a2a146c07d89e7038602cc0318a3d0dc606c451c8fe30b7e003401b832f07421e4c0d08481027a1f5a006c009016229241a68a53007200f40128a3b05ce070400686990dd61b641ba808d03dd04c606980b100120d7428a85170a3604c452580dd1d8e03ec01a803713ce02cc51e86e303623f8c17387c8826302c405a833513cd045e06980ad022e3d1c09480dd0162145c76380fb009a00d401b87cb13ce0b9c05985211479045e06980b1007600f4056800906ba14542bc851b0bd6286c06c8117026203ec4f381c3016628f437181b114723f8c0f881291cc60f8433c829f05520abc1388217147604f407a86dd1e7d07c650d81c30a2a068440f41318bee1624069811700263b8425680b1149e02b40418129143600241ae85eb08ae3cf40f8813103e709840924131815a034c04283c901060364058803b007e00f4004835d147204c412e8a3d0166279c09b8a49069a0d7c3868fe305aa086c09e8a3b03821ab20f8c515093e266a098c0b1024b056452041178162286c06980ad0012162c2fc85150a36292c05a80c113ce28f403281f71d021b8c0208a3b025228e4520830501f2294c0ec8a45059e0bb444840fb8a3614641b140d3822e02e40f982110f260cbc07d8a8d140e02e4548846300120d3405789ed016228f405685810bee17e42f58335023e28840db80d902ca065c069813081f708440f98793065e02c4056800906ba145428b81b101f616fc0928a01149a294c1738a4908c6261c4d0879a824b06c409281f11b2634ca0f8cccb044629b415681291dce1a4a07dc211036207cc3c9832f022e02bc05885bf01f608242f5864d147e145c5268a5305ce18bc45640fb8b7e06c42f5864d0f260cbc09e811f01f607c479181290d2e28641668a8483e317ac32685150a2e0adc5098a17054e081c0f842b78bd6193418582b681f716fc4f780fb058d0c2e004835d0a2a0b3453d8a8314ae118c3178988856f2a941668a7e842307cc08b80b9015e02ec05880ad149628444fb8a8f03ee29f415b8aa1059a2b8450885f704210ade0fb8a7d15c228442fb854f15820b3c108c47508c222520f9c11703e602ec0588a4b01723a4454741f3815a361c0f9420780120d7428f8a5714ba0b3450141f3822e02e405780b113ce28f409b80b1036207dc1738a53149200c4500800906ba17dc28a851708f611a44c3879b043a048c6a441db88c203640bf875c822f02c44e180f1823e02b40df40d38d1239dc15b80d0816300fc00480b70162034c0788e55137a06c40fb89e1138e04dc4eb834d0a5e045c4df8335138203640b381db06ee103c3c841db826e11a44eb4117816e03c405889bd00623b6407880b701a602c44de81f7138e39540d889e1026e275c2978031001217dc2c585f90a2a145c4e0811703b6273c18288b905da274c0cf874108e635240b6821d1036147c4e241db81e202dc06980b1137a07dc4e38e550362278409b89d70a5e002428a85171e62271428f891a81e303c434e80311d9202fc07880d30d3a010455a8151145d) (ReplayFast.packedGroup 6 0x34ac0fe46e98046172409186e9093618842c484530f11148e37d85228dd3008c22883550db3114c24b84178cb61e141c1c5190a2e16241c184168da712e429b81510a73056c58445379666053c5f644b98f522c640aa8bd2882f1724734871e82fb2eb4614817d17a50e2677c836f949e29040ac8a1a854f0a9c14f4355876e3dba13bc27304ee2d9a15bce4b0372049c3aa8e910b92125c3448d871eba3efc0cb80cb0dd2103478881c50eb50a86186831b1179008e3c5863f0046114431a407f80fe02047a240238f16126424b865b08a20a840118d870e723c4a150c4231ca616bc1f685891e2509b624c8f1284b3068415b40238f1612647908451004618fc32d8f130af2162475d83e51daa030c6c18ec90a7101e603c84c10971008e3c58499092e18fc308802308a2096422384510cb61b6212cceb904da033412c85890f3e1e62136c2590af2162c13642598cb63c4a011ce910f161a2c24c86430c7e196c12c825f04a609741aa838508a23c8478985890b021d241c483ed0d12331c211888b0a6e0a84011836f0da6119c3db42a185422b92011c423001a3b34150841714ba3c0c0888022854300344ec8a670e1a0a823d6c6170a2a1e123d5c1ad18691c9e07785470026029c0d04417902625a4409841712910ade15b87268f532c4c5e681571845003e00781448f4f1e9c3d48b3502be2d0a3d4c15b02ba32323d3cb1b184a058461e47a58c2a1a5a3cccf4501091e562be8de68f2715dc7ec4791867e069a2a9c5530a9625421aacdc906a90e161d183848f1f06b42ed478d81e21c3c291478b8d2e04a430a87898cb61e160918d008e431c843f247779c06113c24d453983420ada29bc2e71fc6293c4d584bd1329148e58d8c3d02ae2f52011c00902ba0f2c01143558cb63e6c29c83550a6d0fae2d783ea856f148c15b475f8ba22c2a3aecf29034d1a7634e88388eb715f47d542438486007a3aac63f1e691cd639a89b713551d1e470841b122d1d0612c82a88df71bec557891e8e6f38fc7c147238aba1c8a011c02313891cae28b855b1d751c9e07882b68e47395c69d849a8e43140c27e8c9a8e370bfc2fe46e38f9e0a6c3e6465382da05cc5cf45238b7e148c32986d58ba21b8a127c00904ca27245448a95049e29622ecc6d50bb11c6620c841b11a91c3e387881d0a96206a388c811103e2074406881b096a18aa387c55310411c36085811117711c2e28c8d788df7154c3cc465382ee2d8a061c0c300ca194c71446e382da1b8a37bc177169114b62b1855b044214b2375c6c50fc91ba62e4840d08120efc1c146e382e62e6a36fc16d17251b760b68b948dab05dc36a46db85f217f21aac35506fd0a860048ae307a2008e011851f072e0a8236cce21043a3f5479946d7806a085c02d46d582e62d3a369c41b08321eba0c2c185170a30ac0b78bc08da30dec6e345c38b86176e2ed89148a0f00c428346cd9c8a1a4a362c41b08321fca35ccbd716e605ec5d746ad971205bc5e146a78062030c02d45238b7e148a2edc54b133d170e2e18553102517665b4818717490ade15b87de8acf176c2b385d88973236c25c890081a7034c2164007800e20aa34ec29b10a91a665fb8c3702ce2f0a33dc65b0b8a01cc7b4466b882e23a2242c859090a216a240c66b090220aa335c29b000e105c4254477849611da329cee7014d107e015841e80bf2f1c0b78b8c805f00bc02f465190660a6c4284645823a041231ac5a90c1e149a30dc4d512cd180e26884dd121917fe2bc858907d111c60cf8dee881711c420545d78502085c0fa45c39252106c20c893a800b09d400245bf82da03c62df818101e116fe5ad8187171d16c63e881ad10e50fce1fb83f3170d168e73c8670868709c41a1459b987e058458e45938a96186a2b5c3b91a25155e11985150b5216422aac0dd1c1115460188d48838f071c0ee42278732089a2a7c4330bf914be3288de88a472d745e4816f17250916122859086af30b41e88b1680370d5c00d83828a432fdc2818bd68a2315e433844ab898e12aa240c41b0901141e063805a891703ac24544f789ee1d7c3ed44f7825a04bc466448788ba121c40c898509ce264a27ace99035232bc0d14245839e091400982be895b00d410d805a8237046c3c144a181d617f4245cdcf02990de61be83791b65121e2438fc91015121e2768fd6890b218c20b885c8903105c41f424f849e11de28f883483e707cc46288ce83e707cc4618419118111a65f18bf70ba22ffa22ec45d09c2136c26a897a88bb117440784cf1011117626c84d3100910de281850119310bce76b84e109ba13643fd401d92be0bca00dc01b003a0afa1d4c3a909a613843fe42f38b3635944c942e58c120c3c242423184620ccc17942e18bfa115c1ae80088457013c170422385ba187c31a421f8b32195411585b90536175c3a8872f09420b92101c0571bc107a62cb841b1959070619681c08123088c10f8264801700ac005838f1b51001e46f829b1091001610185ff0d6a0244002800703d10d6e077801903b9090e21b835a83f707ec0fe8059003a0e0203cc24300f22642217c65f0cba052220fc10f0df5107626182f6881717dc2f985ed1fbd0fd61d68d40830b336c0c28175175d03d608680f487bf0fdc27d8187083a1c8479641c1856a07021edc5fb19e5))))) (q (q (q (ReplayFast.packedGroup 6 0x14c0668207031e017c6cf85551ba20a9c3aa8d7f1c5211341b0405f8452008c7558053019a081c0c78e2908a2374415387550e6a017a0c7c66b0402063a114c1231e42081c22684510046374415380530eaa0a5c25c82290e41017e02f87228453391c3bb42079d22014a0c7ce471f8d014e10380530452367c2aa822900a60a9c0118dd10c4211340c782071c523dcc11743618c6a05a4387422f82d21912114c2a700a6395c09187a0840f014c15380231c8e3454755818f1cae06843c8820180ce03741038e2a831f38e4029400f801e1102029c44d054e12e40c7844d08a60a9c0118dd10402396c0298dbf1e0a19c46e985770d0e377c37d863480a7008c0298577089a15f46ce86870402063c7b9845308a20a9c0918dd107f60eb43988229045e377c37e422987f6109c0288dd104520d6c29540538402063c7b9844d08a611441538123004637443b68da700a61cc4668822f8f1a2c341b04201831e0a9c100418f804639e422684510046374415384530eda369c117818f067e064424b86fc831f008c1538eab1c8e1c34117844d0f1616146ce84510ada008c6e882a708a61db433883851ae6063c1c183f3093908be117844d08a2008c6e882a708a61db47558e4703521d6c234478b80461a1c19f849708a2374415384530eda369c226822f03221bf2117c44d067e125c011822f00463744153845108a61db42268d7308d11db61d88f7f0ab5125e01184968eb7032439880a7077a0fb2398c3ad0e61125e22684530ce20c8a234c383092e055c234405380a6125c0ae8382854f008c153475587621db23a6c435095d1d260bb817316b11d1e306867287e70fcc42f466b9c8e0cfc3a38790818302d40608b7a800b19ac00247479e3a3452222c581088a112c2b64739975e061c5b94735875a38ba393c3750e1d1c863bb87231b320a0c02fcc4d00bd1c7e09c861506451c3672b874c827304e419146df833a36aa36cc1271a851b4e0b98ba0882f105c7ca46b9879e0f2c58a466b978631241668c748b87071c2c8405f8d72017c38785c30cd5017e02f86eb193d1ae662085c3186d1ab615d801e8cd71ab461b4653983a2ebc1668c068c6b18d465146459afe0d84387863597fe054c62046218762158c1108f428397072c0fa45af8b5e095c2c845d188a20f9a0e1c1c313c90fae2d783eb08920fa22cdc5af04d515b62bb893883e7012c0f9400598ca312463a8bc3171202cc08680048a7319ac46d449b8ada24521b0c361093514de306867486c30d845fe452385061d9a117c22f0b36309a287cc3f191e05445fe44b389662c2c0ae8bfa8967053c0a98b4289371c3c651449988a61e1224bcb29168e174459f4049809a012424d43fb80f20e0e64e830398d6174465142a78246196c329868082df09747c541698d7205a45b2816f17410a7e1108dcc82d305a40b38b58800f194469684b3000d09e6153829f04f2316a082c3030649014e66e8c128047196c029829702460eb4082844d08a2008c1c1842101de3c4c009808304850e0e32d838280a73a740918755089a11440298f730046125c34b8723093636946e483fb0df616a439043fb820a048c24b849b089a1a5c02987551b9211446d2802307f606e4291449788a21134011810507f60f9c36c44818df63b320b0c49702c2057c2404161961e0584608449798ae302c0ae8b24881b0bc469f8e6e80a73a74029810500463a041fd8f5d019e143a1fdce810b9210346c083c3010d014e08285c90cb6014c34b86150246126c31085890f09014e22685370932125c02981050b92196c2288f2103420ffc1fd8e6904863c4a29bc44d020a126424b865b08a20f9c1c14053820a049c2e4865b037e392c029838b07070e0c789450f9e8e020c009853685db043431a4259877a01da082c0230da63a040918f21020a3ddc7a4806701ba367c0a3879102990416226845108a60414287865b0dbe114c0d781231e42008c3698e81020a143c0448e0d1f160bb412c45378c8a068225cc4510e1905660ac822f8a7208bc29b41598f5212e40ac816115fd14e60a8815f0a711c3614b83e68bb7176c26087348dfb1bec3d346d388a6113436981b90cb63b543c246d38a8e048c66881051cae1b4c0d183410e4d1ba6605817317651b4e72581058cb6184424b810508a211343698e530dbf1e1436ac5790b120f92369c44d08a20414308865b0773090c3c2436582e62e5a121c5790b120fb20f9c3b906ca090a082c63f004607cc04380131f1638347408f7708461264082825883e7126466881f28903056c59341f38932111c22684230d1612a436a86df090201e4369802303723a441a0833f03e51b7e011868b06511b5632d86890ca71604789448180f22fd46428155167907b62c581ec84f309e462141f389021d1c0f9831518ad190e32d80eb1f7a0cfc0a34635859a00122d4c6530daa105e0b986de870f097c37e42b78fb20c543f74023889a008a136c78f0e1d08be0ae8153160908a62d48f7e835f196c28b878480ff0894283402380461724374807f02460a5c24d83a30c4210241db8f2680ff1ba401182b70cb6184431f84970c86126434584511e4218d420b83b700fe09b428d8517001a0cbc38386a7066a07fc11483c90012145c1178efb06de2ac40d783868453097413083230452) (ReplayFast.packedGroup 6 0x1244246803b0a0e087401880c70dae01fc0378e91091e1a5c219814d050a05bc053868503460414237825f054614f40f885cf1b2d029e0638283014e01c42578299899a014a142c06f018e00c4142810504ba0fac15183bd014d0a16063828305520b6c14280a6807711ac01d4285877a0faa01dc0071d22069424786970866053401d844b030a0a1201dc03b0db60c8a142c1a108de0fcc474427b8ece094e1518104834f0dd43758c37167e11340ae8c9c830b324c27d84fd186d053600383ad1d7239641db814d0b560614722819f888235c20c2c659068a09ec1428590829b069c00383ad1d7205340cf83090706341c1d68eb91c8a1a4c72c83b708260a6423e818504a6123c6cf87551afe1c9c3888c410ace1cf46ba41ef892a07ba13fc2810559094e1be85c70821069e00383ad1d7205340cf83831eba069a0a6c007075a396475c83b7029a1a4c24e82a91a560c920a6cf5d000e0eb475c80d504fe34940cf83f11cb211640a68253091e1d541d4cd7f07c6367c3878ddf178e31041f28bfe829b3d7400383ad1d72067c72c814d07070ffc780414d800e06842b982fb089a05321a4c3831f25094e141834908023c1c7aa419f800e0eb472c8eb908da11bc0cf86590c2a17f407383db08da19642fe83b708de0ea42d58fdd1b420aa4129831f1dda3d7424581a4875312041a2c2a9063e12741a2419f800e0eb475c819f1c8a1a4c08e803307ea11bc7528cc31cb211341d441f18bd22bdc0f885290df5067e2378007075a396475c83b709020aa424e834b000e0eb475c8e59076e11bc24082a9093a0b6c236819f08220ee41a282f9088a17f224ec65b0ed219fc1c34481850633021d4c4530f0a123c6bf83a888f706045b744278bd63f9432443fb81921c52078c49d01e205cc37b430b876e3642003c44d000d09163a584cc8423036418541699ad61022045c5f50489001e10881690a2e14540038f570c15001e0b4800906ba084400383ad091e0fec04582431eb50fee5788a550de613f435943e38e921ce21d4caf30bb62bda0b4c0071bde05a2153c0e31c1109b61f883c908b235fc6ff86fb07f505a6003845302d210bc3c24169800e08440dc826d054e0964229845900a63c9c0b480790cba1e120b4c169187e2f1464e8bfd17161bac1f88e1e854f09b42288453054d09b6108825904da108c65d807915e61262136ce9d091e0eb4091845308a2001c108825903720ea4210805307c6109c2938dff0c6a09b42ed8c3e884f1db42568d2487cb387c5c643a9875a001c10881b91ca6014a12cc659093108461d485890eea0ea42c0848f0d2a1a241d4848d091e1a5c0948695000e06e428b85150ab616042c485f71bbe16ec1f2825903861cac203846f0b51070e24883210a8e03bc19e8f010386004c10842598bee16ec28b85150ab6162c28c838108f60a4c12c84810e5509662138e5304b2108a1f2c5170a2a156c38781d48753123c34a83e50f110cc6198896f0752200a25ccb5316d909fe10b827e893b04ac2df430b82160c2a1a8c5951a090b1e27482c683db16040f6419983320d421acc2ff06b107be1d681ee892f16cc443438382e605dc5ab435f82a6053c4ee42a582da095e0bb8b6083e70e140a441d192de0ea430d40db80d20d7a003c2a51c720a94003846b01b6114c228800708d633dc153849d092d036e2298451091e12342488433019e359c72983e30af6019435383ff1d02334c74f825703e611ec06d829303a20e0c6ff86fb15ed0fee64a86af19210e0e74082571dd90b3e48c88e909d22402003c007035f123c34b4007854a38e42358cf70cb219b4167848d091e1a5477384510f0a06bc3d682a702521cac2968ca909fa001c3598a94859f0a9471c846b075a394c6b3848f0a710a962358cf70706160c22982a5092e11ac1c184b9054b123c34b848f08a612342198659054a361c34a8047018a06bc0f9878507f614646ca8381059d0a9632c848f08a2114c24687ad0f0a145c395852d054a32a22c6c15d13c114462f585108b0717441c1c46b075a0e0c7ad87150846011c06481a101b611bc6ca84530f0a0ee62c1858d08210e0e228856d08d60ee424786970d020f2467b84590b5e109c1ff83f101420d541c18c5f0d5e31822d7c46b1eba15ee2a381a08773196422984510771154e204846f034114e629c83ff0d2a39140cf8f008a73068423787070d2914ae3ba85890cba126225cc615093b19c42bc86590f09125e03c8af315e21e120a6c453029911ae2488cd0853b01e45784095816602546b4829c88d331745da82cb18a911062478694884f032474443fb8812181c23543e58cda18e434b43858cbe37ca1b0c60306c10e0e32889a509a634b21b0c5c111e10d7e2d7808283e717d42fc878483a332e42568dfd03a207ca0a6c0dd08a2367c121814d0f0a01d42bd83ec819b154c06643579c52234c7938e81076e1e1a189c5190a2e16242c08704857f0d7c35c8356854b054c0ae82bf160d0a8e15282a300b50afe3af8b00854f1b543c2857b0b1a0f920e7cf17057e073c133422f8e3214e2114c22902da05cc5ce422997a605fc5d6420184022f5c0bf8bae840f03246db420182da1b4a029cd8d187e2d140a78bfc8047014c0118768831f0c4c70e40cd92aa254a02fc0dd0299014e11480231d56)) (q (ReplayFast.packedGroup 6 0x1a2c3068ee70c8e192c2a088b50d160b5c342832b1132214448882b90df10cce018806f073e0e9c3648e5d1f7e245419588b51202226442881350cae0ccc38043a7806201bc1fa839f906e199430a8435098e329466b8443039a0e9a199c89910e60abe15982ae839f1a5c78e41678b4e0cca037c06f00620586318839d07e904fe3a785d280df00c4037813f1f7e0fd209fc3f51c8a0cac4898873122e16541cf8771085222d46fc85dd10c101be018813f122a059c34b8e471ba201ba09fc40f06463b9c2588f1f1b3a101409d813f0afa163c668804f023e380c78b8ccf02c2073c227440f90e63b9c45a891710a211ac1c8433386d2185c7bd42f182823a6474a41c3991611845de40319ac200c40a08444806324646af8031106e1102018c91900620cac0e188cf119623442da86231a1e1e0434f839f10d5070e48b8913062a00c419585b50b2a070c20787430f02178430486ff0d3e0bc407c812b026a12c41998fa511010cce19583150b2a103c3c086ff0b6a070c3a185e105e21a7c07c812b09623c7c00e4231866632dc118446d9b3e15a47d0820319a1116e22d86090a5d00c63498167064600c463e406f916a21cc44c891100de2142235c851065a2262020c04101dd118e61a8bf5029e2cf222ec65f0f09113e328891288930c7c67444279a121dec07c43eb87d6109a222c5690881100e2fb8402888323d448c84ef11d1109e6b08e9d050510562268c8e881f34447308623114910166ce85890ead06963ae81a4810b367c715808500d61d32201c5f91db639da176c0b305d90fd647a88e909c624021f9c4c70a990fae011891287cb185433943db931e12ec4a64337866e22620bfcbcd02fe2ea21e8c2f5179e06245c7434789f20d1a1e5c22f1c1d0eee004835d0bfd0ea637d891d1aba24a2170c5eb0bf217dc170436b80b201541b5438780ae013c21540078d8a001a174c09105d10d8e1b183868467155c1198ccc86c710dc1b14387886e30ea1c1c5eb0c990dae6738e3486c713fc61b42f582fe060c5d5425384a623fc26b88f081eb0b2c07a405f80ce017a16cc609056a0bd20becbd318722eb40be8c31185e036416c840f03ed0d1e633850118210d165a0850116310c961dd83c108450c7631b85fc861f033c71542db9d7e019c2de41c38c461894452416982d2070c6b0425983de09620b4c16905b60c3c13684d90623134c479430f8282329a16dc1c308b90afe25f84b711b1070e2a681c282fb2eb46188463187105a60e1817d02d222cc45884e5117d05a60b4826d936623fa0b4cf0d02d209b418884e510610ab64148311104d09b6188882e82fb09b42be8ca482d305f40b442a3899e21c213ece2d0d8d09b633b83630d29070e0e1827d04da329c0a0829991ea246427987e484db09f40e18693116a245c18a826d191d0a163048dca84fb1a4c0b741f183e2268a0b7c16f036109ee48b831b10e509b62618d9f11b5097e1b5883b062e21ea12cc2590a02140c64b4259987213fc61a425389ba1364472400f81ba003a112c4c1097e23820f8c9731876141461b41ef89f213f427d8c328387067c3498d61036330fc2808ca0835f1a4464741a7922e0c74419419f81aa05ae260816a82fb13e427e8c2082df13e427e8c3a82d712dc4854169991214046114167922e22d41878872829b1acc379410594a2053c4ef40d5920212f448b40d3898212dc4ce40cd896e12fc4a240c780120f441e589d8817305f405c817102ce2fc205ccb9d02d62efa053c0a7182202e458c40a7817a02dc593407f91260b74436406f85ba08ea01dc33f0d09001e3fb84151001000e00380030a2e14540048f3106ba00ec748848f0eaa01bc03f80a70cde1b540b780c714a60afc06640c78a2a145c37d858d15dd029e226851080ff160434b868080df00241ae86950de629bc6ab403b800600241ae85150af2145c00383ad01aa06c472c8eb91eba00ec3b48e4500de04a43648fdd0cde0aa40698d2b1dce15cc0e1870f14a62bbc51b84fd09ed01be00383ad1d7200ec0d787688077001c1d68e5900063cc40cf81b100120d743498af514de355c0d885150a2e17ac21381ef006e2b7c3e4400384b2000a018cee91231000e0038491091a05a4018803b000604147b140038006001c248848d02d201fc6ff80c70062029c2478697007605340d38403080a01bc13e8252834f32c42478697000e1b640d3888f02de014a0d3c48f0d2e112413684cc82d3029c001848f0d2e001c01d86d9029a10241be875502d22bdc24c4169891e10241be8375093611340c240a78006123c34b8769000e00ec7098003091e1a5c003803b0db20fc40a68459050a1024658846f06fa1d541d4816f053101be06380311c061d0422782a900fe097c0f883868077053400180071d2200ec0b480a10552380c2278f850d9a031c1568225042e349412f874103e2126201dc0071d2201bc0538043091e1a5c01d40a7800e3a44001814d0a6a154a037c25d05b60cec1924003892212340038003014e00c4291806f1a7209ea053c003000e3a442478697029a029c2b982850d0a0dd41988d9f034d0a1617d8ce50d020d1a141c44d1e3d029e0038e91091e1a5c01d825d065100ee22680528007001c7488491091a00ec01880c7014e010c0018eb5020b0a8c19440a7800e) (q (ReplayFast.packedGroup 6 0x79603f84e91f95073e27f8c0e80531ca43548483005a00a45ba41cd86c20b3a0e0c873061a22d20c8cef91481063609481908187006c219865b0a8e068423a80c308a60e243c240ff831a006c07f865b086618540dd854708ea3a743c281a102523a0476a41bb803606a62198547034b113423a411987321aaa03fc07f11d903fe00d80ff1c8a06540cb81190cb610cc30a84751eba181c313418d8036151c08b40ff81fe0cfc0ca81191dde006c32d84330c2a3c043858381024f145c31340cd819a0f6a08cc01b022f052c34b40ff81fe045c2a3801b1cba3bbc3448581087a185422e40ff80361a242c085850b0e15dc773865b022e38ec75e81a50cde19b41908775024e063407f811904d23c5c2a741a580363af42a386890aee185473f81278d12160432d84331e0211d42508127074613d208bcfcd0d12160432d8116832308dc2d687930f2a164208cc0cb018606fc08c81a88143028427c8c18827b151c08f8367035104ee028822a8263079411085a70b85045e08f8f1281b7045c0f780da822f104c12c866f09fe308206dcc350cde307a050c1311829011e02385d4812f080c6a8406f8e3e3c1200dc0310142006c03788f309a22392037c031022e028404b88fb07e6036c345806e822f18b405088f9012e006c26383f301b61a546cf802317ca108c161825881b7131c30a84ab028204e2050c03109ae00c400d80a10062006c06d88ed08fe01bc04b84c71b3e329446a832511d60f2c25f8023192d036e037801b0062025c050868b1ba5025e04b80db10dd022e396808a81b700c426b801b10da025e04b801b0062239406d84d111e5036e04b88fd00621304037839d1dce22c442688f90b2a070444a40978062135c00d88ef0636006c018806f012e367c050c4cf11cd025e46a859f099e239c1ce8323115e23ac011822f0846320c559845f08b5022e2a0835080df006c1298030803700c4045801b10de20dc151401b822e022c00d80310b92196c0378097096204ec1a080a103da39746a282bf076e16ac1c587071c4e036c1a983ec8277045c018801b011601bc04b813b0c620c8441b8e27057d04ee08b801b011600c40378097096e04ec0c88e5d03d504ee41b890880df225447d861f05ba181409d884d0682397447b88f900de3e9a09dc605112a0b7409d88b1067e397447b8dbb11f104ee16e830d0c320cb411d8701055e23da04bc1170036022c17180310b9204ec23f82230376397409e81a5064220a404b81cf05ba08d463640978dc23e8426483a11a7a025a09ec11703763974018801b027a20dc04541bb8446045c00d808b027600c4195833f064220a441b81cf039a11340dd4223822e006c045813b032239120f5c837027b133c09e884e8323045c0458605006211fc30e801b06560d040c88837039e0acc16e822303761d8c01186f505a2248c0f588528323045c1a0832b011604a42d6801b006206440e781bb046b008c15a41cf899e225a0ddc60508fe187417182b305ba088c5538aa30eca1d8c26783190dea119416941918cca172432d83c10b2208e411a81bb0da232fa09dc031106e133c484408b8062022c09d84b11cd60ab209dc1170036022c43c887b10ce18c47df886910860c5430c8d3f1c0901be037876a8117006c171808b06460a8409d88fb112a0b7434b8c708277022c15083230036045c018813b0d2e0b8c0c88c70839b0b8c6378191899e0b5a09dc2a1064607342b486971e3a323c0c883f48117045c00d833f039d006e08b86c9006218c47df801b10f621a443b88671086130418a84270c31006e08b85c90d120cac31886c91f7e00c4188813b05b618447df86310b921a24364865b1b3e15a40ce88231d620cbc1d0808b00350c4647e88b1109a13041c8413b822e18c436485c90d120cac7df803102760b6e0b584cf1166242c1c8884e8277367c31886c906461724344856902760b6c0ce88231d620e841878e5904ca3c5c3ab42ad898212dc442426d90520ab443441259a5a241a08bc26d024a045c188803086ab0da465c826106a904966cf8124812b09d404a437b854221a418a887a856b133c4834125824a00c408b831104db00c426c8116824b20dc08b8569028204920e6c4b11cd504960188693024a13644374125864604ac15084d9116223f446b88f9056a1304304859f0836323c0928dcb190e0fd4426832b040619840df408b8b8e3eb42b483c1033a10441bd8cbf0eae022c0e68558822f23fc01889b3106e045c13643f5984e14041f5c44d191509b601888ff136622fc43e82b5006224cc2608e4f1bd61dc42148569025639b42368856822f00c408b826c810f021c1d98088874f2c8c604815d18a10e7e00a816680830aa42ae804086e30dc41cf815d02a62c021cfcbe1029e2c9a1b8cbc91822055c58743338e660ccc0ae815316050cce5e5815716210b4e16b82d3112d04f616b8871120e225c484813d12090b566dd8904834b0cec0508d0d05aa157410b86f103490b5e43881e7912e0b74484416182821dcc74b408d9c06330a037c7450b66152c299853103ce0db404640318062058445a82d7066600c403788370d92245448089131132244409a8d591f7e214216bc8f507ea0ccc16b8915122623a448885b706e2152c6cf8575045e236c3a98e7285af00c4199806f07d6) (ReplayFast.packedGroup 6 0x16242bc863f089a367428e86d50539010618982f2800f04440038ae2805b113476a400d801a004600d81b8801b00440068335005a0e0c020826f07550106004835d0b1217dc2bc8cef07d2181c68b847300623dcc2a4880712b224fc2338f8102e6279a016cce3001b004431685890bee162c2fc85eb1cee018c0cb8155008219bc26683bb008a0e0c1d581ff1c7e086c006829300ee04dc6c484731ee5003600483950bee145c28c8475001a00b479b8549022501162c58579024226840ce40418b021a04014c01b03d6121a008c5810b1217dc2f88011066a3b24292804d006e16ec2a4841105c21eec0618cee802317c400883830052068c17040298bee33bc014803108e611d468b8293013a181a014c5f700520a4c7b9806508e6181c68b402999de16042c485f70a2e146423a8f37080e152471480f1100d00462fc85eb0bee39dc0088093010201044d0862d00120d742fb85150a2e146c67781510062116423a8ead0526011402e80650c0e00a405a8a4b1fc6279c1fb896882a3162c2fc83050bd617dc73b8009004a145427b8a1b1462287451b80b1016a083428f88110f8a263427384888103004409085f90bd617dc73b85150a2e1464320815119de02040188473074a0de41c040819bde0642020c0110bf217ac2fb8e770a32151c23a804100363b8467781911b2619bc3498323099a0ca469580811b8a234c1b580f10a92201a0c8c5f708ea16042c485170a32190479b8681080e152406882c712b1044e00480251c02044c0c841a387c219f20cec329052a09a20a8c3e1019e360c37740b5822628c40a88ab68053349c004835d133200940148a4d14a6292c4f380b5091100a66938009004a02c401486ab0d6a2b8470889f88323043c500402d805a00ac50241559df206444e181551435065e0cb89c30d6e293a025c04d009615820cbc35f146605744e04195825e04b445940c181821fb209ac1350fa903063f2847f0fc1001e00380c082d71b8c3f54135826a0b2c1648af91722053c5d14135826a0b345908c05029e2f6a0b0c79304ca1e5468581e080df01bc5f3414184562caa09ec7d10fda0b743ea413597562bec0a78b98824f3b541704111822212fc26087f882231fd4261881681ff04d43f140ab81560ecc05440fd85a230e2061c3e1092503063758814817b014402a87a08167000c011406f9832053c5964063949a28c40a789da80bf08cc10a40418026338200dc01b01fe0014020814b047e03f4767404185c6001607f801b1b16017c161801b00c632c402f8ebd01fe1da4020865908b2059430a8547023e0824037812701de33ec0df8197003202b40fc8005047602ca031c0ff0036362c02f80ff0082006c7778ebd0cb211640b285470586047c104806f0c2a374c0778cfb032e018c09380190b4607e405e405f8036017c15a85470345017e02f819b055e006a02fc0ff0036017c02082cf0352014a037c2c30279018e093823480bf01042d680ff00be0c7c1f2405f803603fc02081a900dd01062a380631dd6006c0318041065209740d480ff00360ad40294041803607ac03180ff01861da40dd8cbb00be030402082a104723a740d840c3803607ac07f81bb0186017c0608fcf03c9030e00d843308ea3a740614041808208dc7da83051c060af4077405f803603fc1bd805f0a56309c1698c7081833074638815f18f1017e191837b035e309c0ae8153166e017c5f740bd800a03040f280b397d62eec0b08b7e812f24bc43d82dd113d018e00d806301fe362a031c0ff02ca018c04b8ee71ba21da4342803b032a065c19180bc812f018c161814106520c8c03180ff003604445f58c55027a2aac777845902ca06540cb8bbb16fe02cc0b08c75012e3d7434d81ef1a45058606c83f71c2e1ad435d86c10e1207dc7a08c77089a31e20a0c063058605041bd825f046e197c03183050bde17e4313414180c603fc63882c30223006c035c2391f96134c26e82d7196201fa031c0ff02ca01ac0318ee71ba21da4342803b0336067429a80bd86f62ef45c08c7118b20bb403f8c4507f207ec640406380d603fc00d8063064614d40a08fcb039a343411d8c1d18e617940018c770a020a8a031c0ff00c631c40b0823880c701ac031814101fe09ec0b580bd183a31e40ad850316623d7c63a40bd84f60b6c7e5406381fe01ac095816506f631c462c8c27041e044405e81611226246445a8917122a21cc118859505b208b40314161984e13f428083eb035d01ae07f801b00d61da401d83230352030a035c161064601ac7e5823905060b6e26982d68507006c11c80ff087639f473d842305060d8a035c0ff003611640b28c1d17d6053c0a98b3118f201ac2a3844d18ea2eec1b1822718ed058607f801b05b60dec12f827b046e0c142fd85bb02c205ac0d4850e85b703fc6388c2717de054c0d7844d05a7322c280823881a7034c4d384bd131d0b460a78b40859f35c404342b58a8e0abe74e82ad886611d2151c33710a10a8616b84b70471094e05e8062848b0b2c31782de84770b5c7e584d3047324543738872845f0f34367422b845e08ac58842358a8e11347508daf08f108be0a8815b160508ae0aa8bca80d73b841f0806b0489088e34e892883cb079416b41ef87fa11e20f6cc29029e2ce207fc0ff00361a540f5c5470295)))) (q (q (ReplayFast.packedGroup 6 0x70418f866f0372017411c82e31a561f94154844f074e15545ef406f838218546b888c90d0608e417181ef0d0a06e43f282fb05f206c401383331bde11347c7806f0dba118447a41ef9ba23314154844f0ab60ea462941c180ba05243f281b9038207bc6f780470cde08020f7c05d02921f940dc86150cb237bc0498ce101e20d5c11c833283cb37bc006405d9ba61a543f281b9098e36741e084351e3e1854007805d04720b8c7ed843919a23e440278da283c7123c011400f898e003c5f241df8aee1d1a0eac065090d05761cc8e5e82a7054c0088c1282a7054c0ae81d50036076628087e482bf118427f822682bb1134634402f842600ba0a9cc6b03aa057c0a9815d18b22f8c5948ce301ba006c6f7873b08d21f520eac1d502e62ed20eac1651bdd07460e88330827f16e42a5813f1c35072e2e38d25010234840e541bf870e041a081cd85020506ee6d88fb0836310cc30a8112835f1a2c28941a38c2210cc03b41a18d161a120cec27703b1065e1ee83d70101065660e817317750106615817317810036020800c83270df46ea877f081215f402780b480a3014410e89b0832310cc239413181c61a946d8876e800b0014098417f800a0c720bbc0050c750556002849882a300140f9414d800a0e12081c005020504de0028642826700143c24129800a19ea093c0050815046e002856a8227001466a4039800a00e2084c0051bf503fe002878281d700146914073800a01ca073c0051a5d01a6002806881ab001477640d3800a3c4a068c00501d50336002863c818f001407340c3800a399a05ec00507b102ee0028358816b00143b040b1800a1d5a049c00519e90206002859080ef00142fe4065800a197c3088d8b0236052a031c189174d0176002865b0e3501360ca804b81fe1f62024c0050cbe3402023c17f02da0d92006c00d07a205cc5cc404182f20f4201bc037030605e40c58b5a806f00dc23d8bce806f05b40bb8b5e806b1dcc19140338bde192a016c7ef06361f42013cf2701e2041c3728108804b11f41a34009879e0022006c16d05e9002e087800a801302ec1ef4007871e107a002c035004a0034002800700120d742c485f70af217ac01386791c72392c1f684a700b9009e00680351eba0014012800906ba16242fb86d500ed009601a800502262bbc019800d1d2202d400685150a3604a475e8e3903be0122006c02d000a00241ae803704863b24006800906ba01040138a53000a00dc12180630f36001c01a86d5052e000c7648d37008e009428a84b7132d011e0208027008e294a013c041006a009c52a40418082009427e80468083009427e804d000a00241ae803704863b2469b8035004a009c28880d4806f009401b804b000a17c409340378082009401a8065018e00dc099850902ba2762032c005000e15e42f58ec91a6e01e409486790112395c02ec003019901360028ecc809700147648e631a6e04a403c40418082044c5294041800a044c7664025806a00140038009004a0d7452780b10246044c577839700820f2436a8243075a0a5c0678ec908b2016c51981ff00962854015810b1b520842025c459000a0024212829315b6019435783f913f5010601a812300820eb4160804b000a010401a811315de012402680510e29013628a851b03c1012e06780bd00b50126002800906ba3c0c0494041800a044c020800515de011e00386b2806f001c48a85150a2e25242a2894a806b17c400282e080672bc4002c033008e0012019c005005b001c0258037006a00cc2fb85150a2e16ec02485490f821eec3de87bf0a8a3bc41734005800a3bac00280070b0216240408137025201740d4832f05521a5439b84810d11001601680071d7a06e46f18004805b00b4040866f025201740de844d0226146c02681dd00b201443cb40818226034a02ec44d0226001c67786b314a6017455d80c302b63b2a02ec0070226113467786b30f3a00b609b8209026e03442f583bb005901362c5857904d6145402e824f009a020441a883300123bc42808a68826f044c05a80d3800e29542268af515da140435940d19dca034c003869701a1034e06780d28227001c3d140d387c2021426640d1800e0534573850314a901762c5857904ce00241ae851500b9030e0038ef51dc61aca05ac0070d2d02760c98dee805b00b40dc40938b1614542bc82691f3a20d2040c249049a271203bc4a700f1018e28a851b04c2078a02eca391fc63e7c41a404d801214544e78a5f08ee2aea022c2f70fcd001e0088006805b100c266400d869e0dba003c00d005a003474e800d0246001c1d6848f089a145c28c8703001216042c48d37003a1a040118f210d16394c73480d307e20f2456d859d0d5d007600d8486800f0034247800d00120d742c48579000e0fa400e844d1b3a32ac03c8ab9149e056c4ee401d801a001c004835d0b1215e41f480450bee145428b844d094e00740188041018e12dc4a1894512821ec42a181d480832b8c2818a4e803b00340038589089a065c2fb84a70b02377c344804101a1001e006804d024600241ae844d0daa001c7938f210341001e006804d0bf217ac2fb8e77003a1134004835d0daa0c4c7b98e2901e2001c3458330803b17e42f585f71cee003418985810d020072026c00906ba037422686d51de50116006800906ba) (q (ReplayFast.packedGroup 6 0xb3c58e403f807e12fc419403f802230fa01ec01b004d00be03981ee805b006c016402b8cbe063200ac5f30029008606d8362802f048417440158bda049a005cd8b1d55001e0808107087e039408940018002006c0618007158e28d40c1865d0cbe012a003c001003633640614001803618a40058b0917a602dc0ac8def173a00840178017002633840778be900ae048c5fc803f002a2f7416680011bde2e74085802b069a2fd42858119000e11641bf8bf2802b002c0ac802f002633845f4803f01de048c5fc805500ae01c400a8b0917a628d46f78b9d0216175c1b8803d015609c4145828d0172017c5ec824b04a6142c1a68bf4807b005404f81f480030fc401e800117ea0ffc5f9403f840a082c1078bdd17b215bc5f0402f80162c245e980b71bde2e74010802f19c203bc5f4804f0246028c5fc803f040a083c5ee828117c100fe01e8bf5014a2fcc2808006807b042c01583990a161184355402f81ae002c5848bd3016e37bc017800b146a0552017c229173a2f4c0858bf90a0211846ad81f68017002c03e810508e200bc00d8ce101c2037c17180cd02ee05bc11487e4805f01f4199803d01fa0454005810508e2021406c8229015a118407b84630d86029c08e83450a02008401f808d013601641d78dbd005d026e0648471045210b421583f1080205f40cb82890036026a053c471007e11e2017cc3d014e00ba056c0850452057a01ec07d00790236618814f167501f600580c5023e06d2030c3b104423d2a005c547019602bc05c808501b207b403080fd021e01f4199800b01ea2c6435e86cb048a12cc1a281b3014e02fc140808d08c501f610c8dc480c302bc01ec10502a9002e0658157015e0ccc0b3808501b202e40f680f50d7a0434015815d08c60324005821704fd002e0658157015e0414042802b0666043406c80b903da03d436186bf0d62059c030814f0d7a0574231807d015a00841658371014e381c00583c9007a30c203ec0c90ade0854053824704aa098c12d807d01aa30bc1e48e8e82cf082c10780ad0ade0dc20abc0af02b104d67e686908197151c05780cb024204d2065c0ef01be038405781050a8e032c09a817705c504d605c801b026a0cca065c053015f047c1b340ad9802053c58f408595fa053c5d6400982ce08240b3808500122fbc05680c5170202bc6458547177a05ec06c81c307ee32f40fb40af82ce02140658b3700122fbc0ab8414810b3b040b34009815e323c0b3818f023e151c27d81db0012070c40381b7018a3f0a004c16703b6021459b80af191e151c5de845118fe0e4c0048f2f1701021606580850aa9076e0578c8f09f6063c01840af831e113464580af09fe00c2057c44d0a8e070c0b3811f036e03145c0845518fe0aac59b8547177a1134645810f015d063e0b382c3031d02be05784ff07ee08ba0c7c18f18fe08cc64583950a8e2ef45f781db0466322c0b384ff041108ce1198bef0586059a119c44d0256323c2298675031e059c11982098412321a119c433089a12a403c84131c720f9a0c7c4510a8e0ab20b3cc2702ce151c5de8c2702e6006c3f2416789fa14041f58c8e819f033c26584c50b4e185c1b48e9f1afe08cc1d7842107c2158c2d0811f02ce08d432f83270c66063c5218a27029e274211accb91afe08d414f84c50346007211ac3b70cb6172400242338b4e185c1b48e9f19723f041ad804f073e020a067c5a70c2e0da474f8d7f076e0fb469880cf01060ebc00a8fb70ac508c63f287e3096a1fba116c18716f904b600d81eb004e3f3400d81eb08661f9432d812d03720b8c11c822b05fe37bc01c8474825b006c096422b9bde016a096c3430259023e04788e8825b244c09688511a5622d2096c22b0b2a21447d7832b062a006c3f2812d113221cc15c82848457214400d89170446366a0e3c0b100f100666bf822109960da42d281dd042a071c1908015003203bc027855d010615b41f6828f05220cec18541e18b9203aa043c2e3027a021c19940c783c6031a028c2371dfe399402881e0844f134c27687e4832718540c942238d16009a0c9c4c700e902062e2865b06fa007c39f877f0102064a012c0b30cde0092050cc150166028210ec68b0a6d02d63458152803f0df400f409b8b0e15fc06480b480eb19741e28f1f1b3a10d403b80750e26026a01ac71300690236389808c82d31c4c0b4411b8e26046a10dc7131ef9084e3898e928423140c631420d816213320e7c1cf1819072e0b98b6e823b00c43f240e99bde0802063c68b1bed026e07486ad0289016e7c781730db9007e6ff83b11a4a086c2e38fad086615c408e805b003e10247ba809b0e7d007e2198571023a37fc24785c71f5a0ec4692821b00b610842a88dfd1cd20ee430b83bf078601dc063801f05763892040c5f30bda37fc69285c70bc6080c1db85a70822020414381ca804b009463384fd181d073e28181ce83ff0c546bb8e6e834b088c0d241fb9bde052a0b6cc1d02da2faa099cdef026611d20fcc2d7196507ce48f887505ba226a0f7c069013d070603684b8834b0aa40a940bb9bde03c2037c4331bde0692013c05d0fca18540e081b900de07bc6958e2704720b8c0f98f0d017605040d48026817716b47328d2b1afa02ec7228dab0a8e3e420f9c2a9089e2f7c6048c4f1eee056c59141ef80de) (ReplayFast.packedGroup 6 0x20cc22782a911320c5c0798bb31bbe2e4a00fc01b0006000400f84d511ce1b24484401f8036137c0014001803618b4000805d003e18b434a8001004206e4316803303f1008600f82271231007e316803d0003000c00082eb09b6137c26a801f035a06e431680570c0a0b8c0108c1b098e23cc47388971a56020402c82d5109d008616b883700fd000626d84df09aa015c01084c7000100860008615106e0f1c472401f897e12dc25881ad0372015c26f84db003e0084000c0011165008630a8d9f078e235a00fc4f9097e12dc258862d07aa007c1f9861300a5007e31682e305d60c24010801f1839008618482eb0c5a0164059802103ce0c9465240598672241a00fcc1901420ce44b18053128a25dc00f80ce80af058c02ac4e10005014e02989011166015441885ad063e006c00887e300ae243417182d70456137c02881e111cd015e00d87e309c2240202ac90303ae242416b88970c3e0e34483400185d62404483801b061a00cc0dc8149009a1f8c5eb8bcd0cde02cc00084f917a1014e17582e305ae006c01981b9029201345e54045864209b4004403f8036000a019c003035a2402017c18902f22eba016cbb702e6305a015c0bd061d0006000825717a500662e6802e800b1354001c7eb000a00b43f280190fbe11f401987e30056123c2198003003e1fb471387e90fba152c2d982bf0b2e0ed420d81e90ea61d443ac85750e4a1cbc38e86a10b260f4c28685df029e1df2016c0190fbe001423e80330fde00ac247801f0fda08c431587e88057008c243401980661f8c26887e4800b001401987e30fca00ac3b884d10fbe0064022402b806608c43f78595005a19a200cc0330fca1f8c38b802b00321fb42e486810cb6001421981a3022e064474280e50faa06ec1b687e90a8216cc7d940198372001431686970fca00fc00c87790e5a1fbc2ca83631ba2104c3f4854b195900fe3f786010b2a00cc3f184bd0cc500663f88033044e1f8a002c019000900ae26787e0800b001401987e300561f746b8868b0fe207ac27287e0805700cc3f180050fca00fc34584d30fe100160158033000a013402987dd099600cc3f187e5037212dc5e981d917f1014e0198005009a00ac3f184bb00322fe40dc81d917a5006601980530fc5001601580330fc6001400c80538fca133c03787e08033185422481b9010d00163f686150cb2132c713844906121f343e887d5027a1664302861f07361f9c0028cb91afe1f7c00c85410b6e1b8c73a402b80661f8c06e80530056011401987e31c4e1f7425d83b50b2e1fb478781491a3604ac69587cf0faa1f9420d821f027e1f343f485ad025100ae02987ed0066155478781490fc6195418482fd19c60c7c3e88cd10f9a181402a855d03ba00ac3f881b10fc21f5409e843105660b1437685e714b62a1c12589ca805700cc30a802b0fc210cc0a8405380661f8c67180c7008b089c3f84033808a00cc02980570c2202c402c868b043a0bf409c4059808a015c3f581e30fca00cc30880531cd61f7c3f7802d19c6130407c864d01161de202bc0450066015c7e987a500e9015e02287eb004600cc73587df0fca030420c8d9f0fba108c25f8c9680a73c7c019c7eb098a1f743f284c70962011402987df09ae00cc0fd87e080a7131c3f784c50fba167c3f284b1008a17242b4812b00661a24058832b05fe0ac43ec82b7081900ce3f2841b0fde1fb434b84970065011602283730fc901161e08d9d008a1f943f884c70d26014c26c87e080a710d424780fb196204c423a40458fd61f943f887ed106e1fbc73584b1098a00ac3ee87e10836125c07d87e8806737443f4402b89b21f9200bc033089a1e546ce8033024600cc00b8015046e00ac029859b04ca091c022869302a6059403c8c79041e07341f88d0d038a312c04a8b8b07f6026464e8d8700c20c0c0c2891280a708dc2cd802b0999005e0158015002e1a4c0ea4033846e39c413280330392338c1824033802e00540158057046e014c00b80590066005413281d30b3600ac73885410d260d8c48b890f083a236a02cc2651d46376c0b082211f6100ce00b8015046e00ac349803306020c1202bc6930c9d014e00b8053008a193c00a802b0d25014e00b8015046e166c01587950f2639c41328221075e157c7ac8693084639a41be816900a6072410640538066083200bc017002a09940e9802b0f2639c40298cfd0aca156c347800918f62d1c02b821317fe025c0f982d7093e0bda02bc2c302b63102029c7931ce209940298cfd0ac9014e73883a8802b1e4c340802b0d2e0054022c0911b8900563c98689067e06e47388793005608dc2cd826503a634ac0e28689067e1a04029830500ae14ec32f817f0a7e0054106863701a21504022843500f2051c0368348808b044402287ee80af1e4c344833f03721e4c340823704ca39c4015859b0d12014c182833f1a56015c31f827d1d8638b43528db7041a09643f281c70691015e32f861100ee111c3264053857a38c402a80ee809708b45db4005876e35fc65c8355000a171c067403f807e16b4351403f859e00fc0d58053079200fc0d58f050096006c6688e9d00ae013c3f2842d03e1012e1678321007e06b400d8dbf106621cc487807b03ae012c48084bb025e2c7c7218b08809718542558435029900fe01f807b0022))) (q (ReplayFast.packedGroup 6 0x1214211833f03720bfc32f80030052015c251802500ee30dc02a844b086d00a602a80530f55008e000833d05fe0cfc3b480250162005600a8002801f34ac007401590a2135442740079a56367c0008007002a213a003c007001d005626a800110a1003e00088510002213c00084d1109500366958001007e1a2442885c909be212a003c6310005000600082711c06008c01280058cbe034a000c011003e00a414d802304e2000419f802500060014003844f09aa02c44184007800a001c000833f0006008c012867f01d6003417d80571f4a00cc6f78228801b001c01180010cfe08dc002833f004a09c400a830511a6019c0758237067e197c015898b1d6204dc3078050800b001c0148001067e000c011867f04e217ec15d82ff05f20af4711800d002a046c4698033000a01a2006c2ff0bf6388c00f833f00060a6c138844f09aa20c2003c01f0052000419f8003053609c400382ff05f2084c006800f0006005446980ba801b0cfc00188e909d62402003c0010cbe008c012833f0346000c00384db09be2392003c03100050006006800705e20004001400f89be20b2003c01b001a011400182411cba09c400381fd006e010413c4001801e000421c400d807e09c400680391cba07f201cc023004a059415d80b1048100360068029007201740214039833a05c40ba8273169900361388165001a39146d54029807e05940dc8547007e0594138865f082e17644698dab040e391417d82ff0dd2005401e803900c1001e7228059015217bc027800680471a1419f8769000600a4011803191d213c447a402384e21a14014833f00061da4011402980521a1419f8064805300a40188769007609c40018023803e008c3428049037208040df8362809310e436f804880631da401d80310fca0b8c11c806b032a10e40b6403b80761da4138805f1bea3f4c342814305fe1b7c25281b9025a042400188e307c611bc694838706c501ae3f282711c16023c5bf405f807606e40968003035a13540fc405d8312017200fc03f003e1354489401f80be241c44e806d00de007c012801b1f45007e03788bb003e052c0358070803f007c0378d9f11be167c4898ee703fe214a038c6851f46066c6fa406f803e24b403688bb05ca21da036c2eb067101ae0fd8024809306e41f140019cba3914342800108660bbc247861119fe06a422b4043976209d45aa40178086005a014c33f005101060b28149000a10bc0208e4500521a2430880d1028e019c22a83ef070e0122020c16500d600841ba806d028e038c017c02f008101ae009816503aa0522034c2a517a606045b8405980b236ac183405f922623e426d803e80bb061c0e54059847a375a000c0010269015e000820c80ab000413d40538002089201ac00100690136000837a808b00040cf403d8002069a019c00100f100a60008fcc804f00046ba402580021a5a010c0010d19007e000892a803b0004191401983820512009c0010d25003e0b281e4800b1334000c0570042006c00f81b9003a00041368321006500062a380130002007400d81b900ae003c34a8d2b05c601340028416801f004c00e801b0372007c010800f01d2014c11381f8801f003c009c60d0cb2024c009868b0cb2034c6708d528003000402b82a901da004c000c057055234d400c801d0002006c0dc80571a5609b419081410a8e011c09e401d80ae00742ae8cd0803b007400d8021029234ac02b80050052007400d8027007a06e4022802500b1011600e801b004e00f40dc8e9d19a2389c10180608053007400d802700420524007c0570d06003c0d2402780421a2c0d086811bbe077a00ec01300331a5400d81b9003e00840fc82271f95004e01080288003006c01085550002015c740801b037204ec04180131b620112000c00100321a54306801b0cb20074013804f01fe015c74081b9008b03c4001402780ae196404480830b5601a200cc019008a000402b868b1a5601340028026809b006c0dc801f00ae013200ec0190002015c740801b0372007c00e868b0b9619fc01b804d827a05ac604401d8036008400e804d0b9a0742026c01b069500160028666803b000434a860d0b0e011400d8021060e17ec02e801c8033011402b801b004219641548f8b1d4e16ac1de801901ce0742022c01b0372007c02b802104da0c840a48033809a2f32000c00100a9009e02b8e81003606e400f802116d217640c082a717910006000860d003606e402b8021006606846cd8681055215dc339851d06420bec0de80b50a420494097816a8003017c00d80210002011401387e5110213b4444404580ae00cc00780448067006c019400f8002015c341800e80670084019800280c3073c280821080af015c010800510e20154267886e80bf001443c40578036015c2f785fb00bb196409940578362015a02cc00510ed015e00d86590346007c0dc82e30c2a008434a88c9183a05240354055800a21ca029c7d30002209200fc0050b61003e154866702a50016000801f000a24540078930803f001400d8003003e0084019c4d509c22432010c01b0325007e002801b03d60a62007c01b00a90016002801f00361a2c7d14005801e000448a890900360012007c01f0036003a00fc01b0326006c00180010cb2007c48a812d11ea2404111860d035e1a0c09781030342) (q (ReplayFast.packedGroup 4 0x1400680010d2a37bc017400b803600140068001000613847e5400580360054002800d05f6000467180130016006c1618016800b003c00681210009003e00d80190026002c0078011000600745d78c1d00aa007c32982cb18560d2c14583e2803f000c27088a0803b000c0d68054803300040064017805e000a00acdef001a000c0dc800100260802003c01b002e0b8c0038003002a06e400c4015846e001c1718017003a000c04e8015030605e45e581991a56008460e4015802e005200ec003003a007c0118f9716f9008e0c5817916d5007e1bb82511bb90076025818b03122d4200cc02d02f2018a00bc2e3000e151c00d8003003218a400b805a8033006c001854705c6001c0dc8f90802f0bec32f80c3002d005601280071d6d003600d81b90019003e0098008801b013400e801b001a000c2a380dd0031003600e80110036000c0268547008d001e0038239004a003426f876900fd00367e5801b027a138411c4007803604f2000c01b001a0004003800f067a0052007ce45001a003c003c5690436000419e8007003e108c2428023004a084c01a80b0804706e46f7869900050036006802305fe0bec19e833f000e000400f8423090a009c0148014804f06e40048c1f004a009c02b80031d1a2142014c00d00460cf40038001003e) (ReplayFast.packedGroup 1 0x3606e4002800d000e000434a800b0036005400182fb007a0022001c01b0006))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok21851 : (runProg 6 (evenMask 217) (s21851,get4 s21851 0) p21851).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H4_R1.H1 := by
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
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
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
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z155 := (m.upC 3 0 [11, 19] (by decide))
  have Z156 := (m.upC 3 0 [11, 35] (by decide))
  have Z158 := (m.lowC 3 0 [2, 1, 7, 11, 19, 35] (by decide))
  have Z160 := (m.upC 3 1 [2, 7] (by decide))
  have Z161 := (m.upC 3 1 [2, 11] (by decide))
  have Z162 := (m.upC 3 1 [2, 19] (by decide))
  have Z163 := (m.upC 3 1 [2, 35] (by decide))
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
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z291 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z322 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z323 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z327 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z329 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z330 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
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
  have Z440 := (m.sepC 9 (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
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
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z607 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z640 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z648 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z662 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z668 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z672 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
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
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z721 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z724 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z732 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z734 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z737 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z743 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z753 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z755 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z757 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z930 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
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
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1036 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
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
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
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
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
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
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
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
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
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
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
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
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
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
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2190 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2195 := (m.upC 42 0 [43, 46, 58] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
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
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2410 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2414 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2416 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2419 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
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
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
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
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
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
  have Z2751 := (m.upC 52 1 [36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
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
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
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
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3930 := (m.poolC true [38] [1, 2] 0 1 (by decide))
  have Z3950 := (m.poolC true [49] [1, 2] 0 1 (by decide))
  have Z3954 := (m.poolC true [50] [1, 2] 0 1 (by decide))
  have Z3958 := (m.poolC true [55] [1, 2] 0 1 (by decide))
  have Z4437 := (m.poolC true [31, 44] [1] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [2] 0 0 (by decide))
  have Z4441 := (m.poolC true [31, 47] [1] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [2] 0 1 (by decide))
  have Z4445 := (m.poolC true [31, 49] [1] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [2] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [2] 0 1 (by decide))
  have Z4452 := (m.poolC true [31, 50] [2] 0 1 (by decide))
  have Z4453 := (m.poolC true [31, 55] [1] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 55] [2] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 55] [2] 0 1 (by decide))
  have Z4465 := (m.poolC true [31, 62] [1] 0 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [2] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [2] 0 1 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4484 := (m.poolC true [37, 44] [2] 0 1 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4651 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4908 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [14, 26, 49] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [14, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [14, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [14, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [14, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [14, 44, 49] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [14, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [37, 38, 49] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [38, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [38, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [38, 49, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5903 := (m.poolC false [18] [48, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5985 := (m.poolC false [5, 27] [48] 0 0 (by decide))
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
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 29] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6280 := (m.poolC false [12, 45] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 29] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 45] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6357 := (m.poolC false [17, 27] [48] 0 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6449 := (m.poolC false [23, 27] [48] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6513 := (m.poolC false [27, 43] [48] 0 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6515 := (m.poolC false [27, 43] [60] 0 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6545 := (m.poolC false [29, 39] [48] 0 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 45] [48] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 45] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6751 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 45] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  intro h14 h32 h47 h64 h74 h78 h90 h91 h96 h106 h111 h112 h120 h123
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := posOk (f:=f) (i:=47) ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mpr h47)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u10 := (R u74 Z440 74)
  have u42 := (R u106 Z2136 106)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u66 := (R u74 (R u68 (R u65 Z63 65) 68) 74)
  have good : Claims4 f s21851 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z5008 u120 120),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u4 Z973 4),Z6174,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z2013,Z7407,Z2013,Z2013⟩,(R u57 Z2947 57)⟩,⟨⟨Z270,(R (R Z5390 u90 90) u112 112),Z270,Z270⟩,⟨Z1161,Z6434,Z1161,Z1161⟩,⟨(R Z2263 u42 42),(R Z7753 u64 64),(R Z2263 u42 42),(R Z2263 u42 42)⟩,(R (R Z3258 u111 111) u123 123)⟩,⟨⟨(R Z540 u91 91),(R (R (R Z5625 u32 32) u96 96) u112 112),(R Z540 u91 91),(R Z540 u91 91)⟩,⟨Z1495,Z6767,Z1495,Z1495⟩,(R u47 Z2461 47),Z3593⟩,⟨⟨(R u47 Z720 47),(R (R Z5798 u112 112) u120 120),(R u47 Z720 47),(R u47 Z720 47)⟩,⟨Z1814,(R Z7000 u64 64),Z1814,Z1814⟩,(R u117 Z2742 117),Z3882⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z5048,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u68 Z1012 68),Z6246,(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z2060,Z7448,Z2060,Z2060⟩,(R u57 Z3010 57)⟩,⟨⟨Z327,(R (R (R Z5442 u32 32) u91 91) u96 96),Z327,Z327⟩,⟨(R Z1208 u32 32),Z6510,(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨Z2320,(R Z7845 u64 64),Z2320,Z2320⟩,Z3337⟩,⟨⟨(R u74 (R u68 Z586 68) 74),(R (R Z5642 u32 32) u96 96),(R u74 (R u68 Z586 68) 74),(R u74 (R u68 Z586 68) 74)⟩,⟨(R (R (R Z1547 u78 78) u90 90) u96 96),Z6809,(R (R (R Z1547 u78 78) u90 90) u96 96),(R (R (R Z1547 u78 78) u90 90) u96 96)⟩,Z2581,Z3689⟩,⟨⟨(R Z753 u111 111),(R (R Z5839 u112 112) u120 120),(R Z753 u111 111),(R Z753 u111 111)⟩,⟨(R u68 Z1851 68),(R Z7187 u64 64),(R u68 Z1851 68),(R u68 Z1851 68)⟩,(R u53 Z2762 53),(R (R Z4452 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u4 Z155 4),(R Z5158 u112 112),(R u4 Z155 4),(R u4 Z155 4)⟩,⟨(R u117 Z1067 117),Z6310,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u121 Z2126 121),(R Z7488 u64 64),(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3096⟩,⟨⟨(R u4 Z353 4),Z5521,(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1299,Z6578,Z1299,Z1299⟩,(R u14 Z2364 14),Z3425⟩,⟨⟨Z641,Z5681,Z641,Z641⟩,⟨Z1599,Z6874,Z1599,Z1599⟩,Z2666,Z3784⟩,⟨⟨(R u1 Z814 1),Z5966,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u117 Z1911 117),(R Z7264 u64 64),(R u117 Z1911 117),(R u117 Z1911 117)⟩,(R u53 Z2820 53),Z4612⟩⟩,⟨⟨⟨(R u1 Z180 1),(R Z5285 u112 112),(R u1 Z180 1),(R u1 Z180 1)⟩,⟨Z1119,Z6366,Z1119,Z1119⟩,⟨(R u47 Z2196 47),(R Z7672 u64 64),(R u47 Z2196 47),(R u47 Z2196 47)⟩,Z3158⟩,⟨⟨(R u74 (R u65 Z422 65) 74),(R (R Z5596 u32 32) u96 96),(R u74 (R u65 Z422 65) 74),(R u74 (R u65 Z422 65) 74)⟩,⟨(R (R (R Z1441 u90 90) u91 91) u96 96),Z6654,(R (R (R Z1441 u90 90) u91 91) u96 96),(R (R (R Z1441 u90 90) u91 91) u96 96)⟩,(R u47 Z2411 47),Z3531⟩,⟨⟨(R u14 Z672 14),(R Z5725 u112 112),(R u14 Z672 14),(R u14 Z672 14)⟩,⟨Z1735,Z6928,Z1735,Z1735⟩,Z2716,Z3854⟩,⟨⟨(R (R Z914 u66 66) u90 90),Z6022,(R (R Z914 u66 66) u90 90),(R (R Z914 u66 66) u90 90)⟩,⟨Z1965,Z7339,Z1965,Z1965⟩,(R u57 Z2918 57),(R (R Z4982 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z5028,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u4 Z982 4),Z6190,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R Z2025 u111 111),Z7423,(R Z2025 u111 111),(R Z2025 u111 111)⟩,(R u57 Z2953 57)⟩,⟨⟨(R (R Z280 u66 66) u78 78),(R (R Z5402 u90 90) u112 112),(R (R Z280 u66 66) u78 78),(R (R Z280 u66 66) u78 78)⟩,⟨Z1169,Z6454,Z1169,Z1169⟩,⟨Z2267,Z7759,Z2267,Z2267⟩,(R (R Z3263 u111 111) u123 123)⟩,⟨⟨(R Z545 u91 91),(R (R Z5629 u32 32) u96 96),(R Z545 u91 91),(R Z545 u91 91)⟩,⟨Z1500,Z6775,Z1500,Z1500⟩,Z2469,Z3613⟩,⟨⟨(R u47 Z724 47),Z5804,(R u47 Z724 47),(R u47 Z724 47)⟩,⟨Z1818,(R Z7026 u64 64),Z1818,Z1818⟩,(R u117 Z2747 117),Z3930⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R (R Z5102 u32 32) u96 96),(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1018,Z6258,Z1018,Z1018⟩,⟨(R (R Z2080 u112 112) u120 120),Z7457,(R (R Z2080 u112 112) u120 120),(R (R Z2080 u112 112) u120 120)⟩,(R u57 Z3014 57)⟩,⟨⟨Z332,(R (R Z5488 u91 91) u112 112),Z332,Z332⟩,⟨(R (R Z1230 u96 96) u120 120),Z6518,(R (R Z1230 u96 96) u120 120),(R (R Z1230 u96 96) u120 120)⟩,(R Z2344 u111 111),Z3353⟩,⟨⟨(R u68 Z592 68),(R (R (R Z5647 u32 32) u96 96) u120 120),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R (R (R Z1552 u78 78) u90 90) u96 96),(R Z6828 u64 64),(R (R (R Z1552 u78 78) u90 90) u96 96),(R (R (R Z1552 u78 78) u90 90) u96 96)⟩,Z2608,Z3727⟩,⟨⟨(R Z757 u111 111),Z5854,(R Z757 u111 111),(R Z757 u111 111)⟩,⟨(R u68 Z1859 68),Z7192,(R u68 Z1859 68),(R u68 Z1859 68)⟩,(R u117 Z2786 117),(R (R Z4465 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u68 Z161 68),(R (R Z5235 u32 32) u96 96),(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z1087,Z6322,Z1087,Z1087⟩,⟨(R u106 Z2173 106),(R Z7622 u64 64),(R u106 Z2173 106),(R u106 Z2173 106)⟩,(R Z3100 u123 123)⟩,⟨⟨(R u68 Z367 68),(R Z5538 u120 120),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1346,Z6594,Z1346,Z1346⟩,Z2382,Z3456⟩,⟨⟨(R Z648 u78 78),(R Z5687 u112 112),(R Z648 u78 78),(R Z648 u78 78)⟩,⟨(R Z1603 u96 96),Z6901,(R Z1603 u96 96),(R Z1603 u96 96)⟩,Z2670,Z3799⟩,⟨⟨(R u65 Z845 65),Z5982,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1924,Z7295,Z1924,Z1924⟩,(R u117 Z2846 117),Z4676⟩⟩,⟨⟨⟨(R u65 Z207 65),(R (R (R Z5327 u32 32) u90 90) u96 96),(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1125,Z6382,Z1125,Z1125⟩,⟨(R u47 Z2207 47),(R Z7681 u64 64),(R u47 Z2207 47),(R u47 Z2207 47)⟩,(R Z3182 u64 64)⟩,⟨⟨(R u65 Z430 65),(R (R (R Z5601 u32 32) u96 96) u112 112),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R (R Z1446 u90 90) u96 96),Z6674,(R (R Z1446 u90 90) u96 96),(R (R Z1446 u90 90) u96 96)⟩,(R u47 Z2415 47),Z3548⟩,⟨⟨Z707,(R Z5732 u112 112),Z707,Z707⟩,⟨(R u106 Z1755 106),Z6934,(R u106 Z1755 106),(R u106 Z1755 106)⟩,(R u53 Z2722 53),Z3861⟩,⟨⟨Z930,Z6046,Z930,Z930⟩,⟨Z1973,Z7349,Z1973,Z1973⟩,(R u121 Z2931 121),(R (R Z4986 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z5036 u112 112),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u4 Z989 4),Z6210,(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R Z2029 u111 111),Z7430,(R Z2029 u111 111),(R Z2029 u111 111)⟩,(R u121 (R u106 Z2975 106) 121)⟩,⟨⟨Z302,(R Z5429 u91 91),Z302,Z302⟩,⟨Z1178,Z6474,Z1178,Z1178⟩,⟨(R u106 Z2272 106),(R Z7817 u64 64),(R u106 Z2272 106),(R u106 Z2272 106)⟩,(R (R Z3313 u96 96) u112 112)⟩,⟨⟨(R u4 Z563 4),(R (R (R Z5633 u32 32) u96 96) u112 112),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R u14 Z1508 14),Z6782,(R u14 Z1508 14),(R u14 Z1508 14)⟩,(R u57 (R u53 Z2512 53) 57),Z3639⟩,⟨⟨Z734,(R Z5821 u112 112),Z734,Z734⟩,⟨(R u4 Z1828 4),Z7175,(R u4 Z1828 4),(R u4 Z1828 4)⟩,(R u117 Z2752 117),(R (R Z4437 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R (R Z5119 u32 32) u96 96),(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u53 Z1038 53),Z6274,(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u57 Z2095 57),Z7470,(R u57 Z2095 57),(R u57 Z2095 57)⟩,(R Z3073 u64 64)⟩,⟨⟨(R u4 Z339 4),(R (R Z5512 u32 32) u96 96),(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1235,Z6542,Z1235,Z1235⟩,Z2348,Z3373⟩,⟨⟨(R u14 Z605 14),(R (R Z5651 u32 32) u96 96),(R u14 Z605 14),(R u14 Z605 14)⟩,⟨Z1566,(R Z6838 u64 64),Z1566,Z1566⟩,Z2634,Z3754⟩,⟨⟨(R u14 Z773 14),Z5860,(R u14 Z773 14),(R u14 Z773 14)⟩,⟨(R u68 Z1864 68),Z7218,(R u68 Z1864 68),(R u68 Z1864 68)⟩,(R Z2805 u120 120),Z4484⟩⟩,⟨⟨⟨(R u68 Z169 68),(R (R (R Z5240 u32 32) u96 96) u112 112),(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1101,Z6336,Z1101,Z1101⟩,⟨(R u106 (R u74 Z2177 74) 106),Z7639,(R u106 (R u74 Z2177 74) 106),(R u106 (R u74 Z2177 74) 106)⟩,(R u57 (R u53 Z3110 53) 57)⟩,⟨⟨(R u68 Z377 68),(R Z5570 u112 112),(R u68 Z377 68),(R u68 Z377 68)⟩,⟨Z1363,Z6614,Z1363,Z1363⟩,(R u47 Z2403 47),Z3486⟩,⟨⟨(R u14 Z655 14),Z5693,(R u14 Z655 14),(R u14 Z655 14)⟩,⟨(R u1 Z1674 1),Z6906,(R u1 Z1674 1),(R u1 Z1674 1)⟩,Z2675,Z3827⟩,⟨⟨Z859,Z5992,Z859,Z859⟩,⟨Z1942,Z7302,Z1942,Z1942⟩,Z2878,(R (R (R Z4939 u32 32) u90 90) u96 96)⟩⟩,⟨⟨⟨(R u65 Z214 65),(R (R (R Z5344 u32 32) u90 90) u96 96),(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1129,Z6402,Z1129,Z1129⟩,⟨Z2230,(R Z7696 u64 64),Z2230,Z2230⟩,Z3205⟩,⟨⟨Z493,(R (R Z5607 u32 32) u96 96),Z493,Z493⟩,⟨Z1470,(R Z6698 u64 64),Z1470,Z1470⟩,(R u47 Z2419 47),Z3566⟩,⟨⟨Z711,(R Z5739 u120 120),Z711,Z711⟩,⟨Z1782,Z6942,Z1782,Z1782⟩,(R u53 Z2729 53),Z3873⟩,⟨⟨Z941,Z6062,Z941,Z941⟩,⟨Z1977,Z7366,Z1977,Z1977⟩,(R u121 Z2939 121),(R (R Z4990 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z5041 u112 112),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u68 Z1004 68),(R Z6230 u64 64),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z2038,Z7439,Z2038,Z2038⟩,(R u57 Z3000 57)⟩,⟨⟨Z316,(R (R (R (R Z5436 u32 32) u91 91) u96 96) u112 112),Z316,Z316⟩,⟨Z1182,Z6494,Z1182,Z1182⟩,⟨(R u106 Z2284 106),(R Z7836 u64 64),(R u106 Z2284 106),(R u106 Z2284 106)⟩,Z3319⟩,⟨⟨(R u68 Z577 68),(R (R (R Z5637 u32 32) u96 96) u112 112),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1518,Z6789,Z1518,Z1518⟩,(R u121 (R u117 Z2550 117) 121),Z3649⟩,⟨⟨Z742,Z5825,Z742,Z742⟩,⟨(R u4 Z1836 4),Z7179,(R u4 Z1836 4),(R u4 Z1836 4)⟩,(R u53 Z2757 53),(R (R (R Z4444 u32 32) u96 96) u112 112)⟩⟩,⟨⟨⟨(R u4 Z144 4),(R (R Z5124 u32 32) u96 96),(R u4 Z144 4),(R u4 Z144 4)⟩,⟨(R u117 Z1059 117),Z6294,(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R u121 (R u106 Z2119 106) 121),Z7479,(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,Z3090⟩,⟨⟨(R u4 Z346 4),(R (R Z5516 u32 32) u96 96),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R u57 Z1248 57),Z6554,(R u57 Z1248 57),(R u57 Z1248 57)⟩,Z2356,Z3388⟩,⟨⟨Z637,Z5657,Z637,Z637⟩,⟨Z1572,Z6852,Z1572,Z1572⟩,(R Z2660 u123 123),Z3763⟩,⟨⟨(R (R (R Z807 u78 78) u96 96) u112 112),Z5867,(R (R (R Z807 u78 78) u96 96) u112 112),(R (R (R Z807 u78 78) u96 96) u112 112)⟩,⟨(R u117 Z1903 117),Z7242,(R u117 Z1903 117),(R u117 Z1903 117)⟩,(R u53 Z2810 53),Z4592⟩⟩,⟨⟨⟨(R u68 Z173 68),Z5247,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1113,Z6354,Z1113,Z1113⟩,⟨Z2189,(R Z7651 u64 64),Z2189,Z2189⟩,(R u121 (R u117 Z3136 117) 121)⟩,⟨⟨(R u1 Z398 1),(R (R Z5590 u32 32) u96 96),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1396,Z6634,Z1396,Z1396⟩,(R u47 Z2407 47),Z3500⟩,⟨⟨(R u14 Z662 14),(R Z5718 u112 112),(R u14 Z662 14),(R u14 Z662 14)⟩,⟨(R u65 Z1703 65),(R Z6916 u64 64),(R u65 Z1703 65),(R u65 Z1703 65)⟩,Z2694,Z3831⟩,⟨⟨Z887,Z6006,Z887,Z887⟩,⟨Z1954,Z7316,Z1954,Z1954⟩,(R Z2884 u64 64),(R (R Z4966 u32 32) u96 96)⟩⟩,⟨⟨⟨Z228,(R (R (R Z5349 u32 32) u90 90) u96 96),Z228,Z228⟩,⟨Z1146,Z6418,Z1146,Z1146⟩,⟨(R (R Z2240 u111 111) u123 123),(R Z7729 u64 64),(R (R Z2240 u111 111) u123 123),(R (R Z2240 u111 111) u123 123)⟩,Z3209⟩,⟨⟨Z517,(R (R (R Z5621 u32 32) u96 96) u120 120),Z517,Z517⟩,⟨Z1474,Z6751,Z1474,Z1474⟩,(R u47 Z2455 47),Z3577⟩,⟨⟨(R u47 Z715 47),Z5794,(R u47 Z715 47),(R u47 Z715 47)⟩,⟨Z1796,Z6978,Z1796,Z1796⟩,(R u117 Z2738 117),Z3877⟩,⟨⟨(R Z967 u91 91),Z6082,(R Z967 u91 91),(R Z967 u91 91)⟩,⟨(R u47 Z1995 47),Z7388,(R u47 Z1995 47),(R u47 Z1995 47)⟩,(R u121 Z2943 121),Z5000⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z5011,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u4 Z976 4),Z6178,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z2016,Z7411,Z2016,Z2016⟩,(R u57 Z2948 57)⟩,⟨⟨(R (R Z275 u66 66) u78 78),(R (R Z5393 u90 90) u120 120),(R (R Z275 u66 66) u78 78),(R (R Z275 u66 66) u78 78)⟩,⟨Z1163,Z6442,Z1163,Z1163⟩,⟨(R Z2264 u42 42),Z7754,(R Z2264 u42 42),(R Z2264 u42 42)⟩,(R Z3259 u123 123)⟩,⟨⟨Z541,(R (R Z5626 u32 32) u96 96),Z541,Z541⟩,⟨Z1497,Z6768,Z1497,Z1497⟩,(R u47 Z2463 47),Z3594⟩,⟨⟨(R u47 Z721 47),(R Z5800 u112 112),(R u47 Z721 47),(R u47 Z721 47)⟩,⟨Z1815,Z7005,Z1815,Z1815⟩,(R u117 Z2743 117),Z3883⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R Z5052 u120 120),(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u68 Z1013 68),Z6250,(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R (R Z2077 u112 112) u120 120),Z7449,(R (R Z2077 u112 112) u120 120),(R (R Z2077 u112 112) u120 120)⟩,(R u57 Z3011 57)⟩,⟨⟨Z328,(R (R Z5457 u91 91) u112 112),Z328,Z328⟩,⟨Z1209,Z6513,Z1209,Z1209⟩,⟨Z2328,(R Z7851 u64 64),Z2328,Z2328⟩,Z3341⟩,⟨⟨(R u74 (R u68 Z587 68) 74),(R (R (R Z5643 u32 32) u96 96) u120 120),(R u74 (R u68 Z587 68) 74),(R u74 (R u68 Z587 68) 74)⟩,⟨(R (R (R Z1549 u78 78) u90 90) u96 96),Z6818,(R (R (R Z1549 u78 78) u90 90) u96 96),(R (R (R Z1549 u78 78) u90 90) u96 96)⟩,Z2582,Z3691⟩,⟨⟨(R Z754 u111 111),(R (R Z5843 u112 112) u120 120),(R Z754 u111 111),(R Z754 u111 111)⟩,⟨(R u68 Z1853 68),Z7189,(R u68 Z1853 68),(R u68 Z1853 68)⟩,(R u53 Z2763 53),(R (R (R Z4453 u32 32) u96 96) u120 120)⟩⟩,⟨⟨⟨(R u4 Z156 4),(R (R (R Z5195 u32 32) u90 90) u96 96),(R u4 Z156 4),(R u4 Z156 4)⟩,⟨(R u117 Z1069 117),Z6312,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u121 Z2128 121),Z7574,(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3097⟩,⟨⟨(R u68 Z361 68),(R Z5525 u112 112),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1310,Z6582,Z1310,Z1310⟩,(R u14 Z2368 14),Z3427⟩,⟨⟨Z644,Z5682,Z644,Z644⟩,⟨(R (R Z1600 u91 91) u96 96),Z6879,(R (R Z1600 u91 91) u96 96),(R (R Z1600 u91 91) u96 96)⟩,Z2667,Z3787⟩,⟨⟨Z833,Z5970,Z833,Z833⟩,⟨(R u117 Z1913 117),(R Z7282 u64 64),(R u117 Z1913 117),(R u117 Z1913 117)⟩,(R u53 Z2821 53),Z4632⟩⟩,⟨⟨⟨(R u1 Z186 1),(R (R Z5294 u112 112) u120 120),(R u1 Z186 1),(R u1 Z186 1)⟩,⟨Z1120,Z6370,Z1120,Z1120⟩,⟨Z2198,Z7673,Z2198,Z2198⟩,(R Z3179 u64 64)⟩,⟨⟨(R u65 Z424 65),(R (R Z5597 u32 32) u96 96),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R (R (R Z1442 u90 90) u91 91) u96 96),Z6658,(R (R (R Z1442 u90 90) u91 91) u96 96),(R (R (R Z1442 u90 90) u91 91) u96 96)⟩,(R u47 Z2412 47),Z3545⟩,⟨⟨(R u14 Z676 14),(R Z5728 u120 120),(R u14 Z676 14),(R u14 Z676 14)⟩,⟨(R Z1738 u42 42),Z6930,(R Z1738 u42 42),(R Z1738 u42 42)⟩,(R Z2717 u120 120),Z3858⟩,⟨⟨(R (R Z915 u66 66) u90 90),Z6034,(R (R Z915 u66 66) u90 90),(R (R Z915 u66 66) u90 90)⟩,⟨Z1966,(R Z7342 u64 64),Z1966,Z1966⟩,(R u57 Z2922 57),(R (R Z4983 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z5029 u112 112),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u4 Z984 4),Z6194,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z2026,Z7424,Z2026,Z2026⟩,(R u57 Z2955 57)⟩,⟨⟨Z281,(R Z5405 u90 90),Z281,Z281⟩,⟨Z1172,Z6462,Z1172,Z1172⟩,⟨(R Z2268 u42 42),(R Z7762 u64 64),(R Z2268 u42 42),(R Z2268 u42 42)⟩,Z3291⟩,⟨⟨(R u4 Z551 4),(R (R Z5630 u32 32) u96 96),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1505,Z6777,Z1505,Z1505⟩,Z2472,Z3620⟩,⟨⟨(R u47 Z725 47),(R Z5807 u120 120),(R u47 Z725 47),(R u47 Z725 47)⟩,⟨(R u4 Z1822 4),(R Z7033 u64 64),(R u4 Z1822 4),(R u4 Z1822 4)⟩,(R u117 Z2748 117),Z3950⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R (R Z5115 u32 32) u96 96),(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u53 Z1027 53),Z6262,(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R (R Z2081 u112 112) u120 120),(R Z7460 u64 64),(R (R Z2081 u112 112) u120 120),(R (R Z2081 u112 112) u120 120)⟩,(R u57 Z3015 57)⟩,⟨⟨Z333,(R Z5494 u91 91),Z333,Z333⟩,⟨(R (R Z1232 u96 96) u120 120),(R Z6530 u64 64),(R (R Z1232 u96 96) u120 120),(R (R Z1232 u96 96) u120 120)⟩,(R Z2345 u111 111),Z3355⟩,⟨⟨Z599,(R (R (R Z5648 u32 32) u96 96) u120 120),Z599,Z599⟩,⟨Z1553,Z6829,Z1553,Z1553⟩,Z2610,Z3729⟩,⟨⟨Z758,Z5855,Z758,Z758⟩,⟨(R u68 Z1860 68),Z7193,(R u68 Z1860 68),(R u68 Z1860 68)⟩,(R u117 Z2787 117),(R (R Z4467 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u68 Z162 68),(R (R Z5236 u32 32) u96 96),(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z1088,Z6326,Z1088,Z1088⟩,⟨(R u106 Z2174 106),(R Z7629 u64 64),(R u106 Z2174 106),(R u106 Z2174 106)⟩,(R Z3101 u123 123)⟩,⟨⟨(R u68 Z371 68),(R Z5552 u112 112),(R u68 Z371 68),(R u68 Z371 68)⟩,⟨Z1347,Z6602,Z1347,Z1347⟩,(R u106 Z2391 106),Z3469⟩,⟨⟨(R Z649 u78 78),(R Z5688 u112 112),(R Z649 u78 78),(R Z649 u78 78)⟩,⟨(R (R Z1604 u91 91) u96 96),Z6902,(R (R Z1604 u91 91) u96 96),(R (R Z1604 u91 91) u96 96)⟩,Z2671,Z3803⟩,⟨⟨(R u65 Z849 65),Z5985,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1935,Z7296,Z1935,Z1935⟩,(R u117 Z2847 117),Z4704⟩⟩,⟨⟨⟨(R u65 Z208 65),(R (R Z5333 u90 90) u112 112),(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1126,Z6386,Z1126,Z1126⟩,⟨Z2217,(R Z7684 u64 64),Z2217,Z2217⟩,Z3183⟩,⟨⟨(R u65 Z431 65),(R (R (R Z5604 u32 32) u96 96) u120 120),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1447,Z6682,Z1447,Z1447⟩,(R u47 Z2416 47),Z3550⟩,⟨⟨Z708,(R Z5733 u112 112),Z708,Z708⟩,⟨(R Z1761 u66 66),Z6935,(R Z1761 u66 66),(R Z1761 u66 66)⟩,(R u53 Z2725 53),Z3862⟩,⟨⟨Z935,Z6050,Z935,Z935⟩,⟨Z1974,(R Z7352 u64 64),Z1974,Z1974⟩,(R u121 Z2932 121),(R (R (R Z4987 u32 32) u96 96) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z5037 u112 112),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u4 Z990 4),Z6214,(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z2030,(R Z7433 u64 64),Z2030,Z2030⟩,(R u121 Z2977 121)⟩,⟨⟨Z303,(R (R (R Z5432 u32 32) u91 91) u96 96),Z303,Z303⟩,⟨Z1179,Z6478,Z1179,Z1179⟩,⟨Z2276,(R Z7822 u64 64),Z2276,Z2276⟩,(R (R (R Z3314 u96 96) u112 112) u120 120)⟩,⟨⟨(R u4 Z564 4),(R (R (R (R Z5634 u32 32) u96 96) u112 112) u120 120),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1509,Z6783,Z1509,Z1509⟩,(R u57 (R u53 Z2518 53) 57),Z3641⟩,⟨⟨Z736,(R Z5822 u112 112),Z736,Z736⟩,⟨(R u4 Z1831 4),Z7176,(R u4 Z1831 4),(R u4 Z1831 4)⟩,(R u53 Z2754 53),(R (R Z4439 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R (R (R Z5120 u32 32) u96 96) u112 112),(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u117 Z1053 117),Z6278,(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u121 (R u106 Z2112 106) 121),Z7474,(R u121 (R u106 Z2112 106) 121),(R u121 (R u106 Z2112 106) 121)⟩,(R Z3074 u64 64)⟩,⟨⟨(R u4 Z340 4),(R (R Z5513 u32 32) u96 96),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R u57 Z1239 57),Z6545,(R u57 Z1239 57),(R u57 Z1239 57)⟩,Z2350,Z3382⟩,⟨⟨(R u14 Z607 14),(R (R Z5652 u32 32) u96 96),(R u14 Z607 14),(R u14 Z607 14)⟩,⟨Z1568,Z6844,Z1568,Z1568⟩,Z2635,Z3756⟩,⟨⟨(R Z783 u32 32),Z5861,(R Z783 u32 32),(R Z783 u32 32)⟩,⟨(R u53 Z1874 53),Z7228,(R u53 Z1874 53),(R u53 Z1874 53)⟩,(R u53 Z2807 53),Z4520⟩⟩,⟨⟨⟨(R u68 Z170 68),(R (R (R Z5243 u32 32) u96 96) u120 120),(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1104,Z6342,Z1104,Z1104⟩,⟨(R u106 (R u74 Z2178 74) 106),Z7641,(R u106 (R u74 Z2178 74) 106),(R u106 (R u74 Z2178 74) 106)⟩,(R u57 (R u53 Z3116 53) 57)⟩,⟨⟨(R u68 Z378 68),Z5574,(R u68 Z378 68),(R u68 Z378 68)⟩,⟨Z1364,Z6622,Z1364,Z1364⟩,(R u47 Z2404 47),Z3489⟩,⟨⟨(R u14 Z656 14),Z5695,(R u14 Z656 14),(R u14 Z656 14)⟩,⟨(R u65 Z1689 65),Z6907,(R u65 Z1689 65),(R u65 Z1689 65)⟩,Z2677,Z3828⟩,⟨⟨Z864,Z5994,Z864,Z864⟩,⟨Z1948,Z7303,Z1948,Z1948⟩,(R Z2880 u64 64),(R Z4951 u90 90)⟩⟩,⟨⟨⟨(R u65 Z218 65),(R (R (R (R Z5345 u32 32) u90 90) u96 96) u112 112),(R u65 Z218 65),(R u65 Z218 65)⟩,⟨Z1134,Z6406,Z1134,Z1134⟩,⟨(R (R Z2236 u111 111) u123 123),(R Z7704 u64 64),(R (R Z2236 u111 111) u123 123),(R (R Z2236 u111 111) u123 123)⟩,Z3206⟩,⟨⟨Z512,(R (R Z5617 u32 32) u96 96),Z512,Z512⟩,⟨Z1471,(R Z6700 u64 64),Z1471,Z1471⟩,(R u47 Z2420 47),Z3568⟩,⟨⟨(R u47 Z712 47),(R Z5748 u120 120),(R u47 Z712 47),(R u47 Z712 47)⟩,⟨Z1787,(R Z6945 u64 64),Z1787,Z1787⟩,(R u53 Z2735 53),Z3874⟩,⟨⟨Z942,Z6070,Z942,Z942⟩,⟨(R u47 Z1982 47),Z7379,(R u47 Z1982 47),(R u47 Z1982 47)⟩,(R u121 Z2940 121),Z4991⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z5042,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u68 Z1006 68),Z6234,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z2044,Z7440,Z2044,Z2044⟩,(R u57 Z3001 57)⟩,⟨⟨Z317,(R (R (R Z5437 u32 32) u91 91) u96 96),Z317,Z317⟩,⟨Z1186,Z6498,Z1186,Z1186⟩,⟨(R Z2293 u112 112),Z7838,(R Z2293 u112 112),(R Z2293 u112 112)⟩,Z3323⟩,⟨⟨(R u68 Z580 68),(R (R Z5638 u32 32) u96 96),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R u14 Z1519 14),Z6791,(R u14 Z1519 14),(R u14 Z1519 14)⟩,(R u121 (R u117 Z2551 117) 121),Z3651⟩,⟨⟨Z743,Z5826,Z743,Z743⟩,⟨(R u4 Z1837 4),Z7182,(R u4 Z1837 4),(R u4 Z1837 4)⟩,(R u53 Z2758 53),(R (R Z4445 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u4 Z152 4),(R (R Z5125 u32 32) u96 96),(R u4 Z152 4),(R u4 Z152 4)⟩,⟨(R u117 Z1062 117),Z6298,(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u121 Z2121 121),(R Z7482 u64 64),(R u121 Z2121 121),(R u121 Z2121 121)⟩,Z3091⟩,⟨⟨(R u4 Z347 4),(R (R (R Z5517 u32 32) u96 96) u120 120),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨(R u121 Z1279 121),Z6562,(R u121 Z1279 121),(R u121 Z1279 121)⟩,(R u14 Z2357 14),Z3390⟩,⟨⟨Z638,Z5660,Z638,Z638⟩,⟨Z1593,Z6865,Z1593,Z1593⟩,(R Z2661 u123 123),Z3776⟩,⟨⟨(R (R (R Z808 u78 78) u96 96) u112 112),Z5903,(R (R (R Z808 u78 78) u96 96) u112 112),(R (R (R Z808 u78 78) u96 96) u112 112)⟩,⟨(R u117 Z1905 117),(R Z7247 u64 64),(R u117 Z1905 117),(R u117 Z1905 117)⟩,(R u53 Z2817 53),(R Z4596 u112 112)⟩⟩,⟨⟨⟨(R u68 (R Z174 u66 66) 68),(R Z5251 u112 112),(R u68 (R Z174 u66 66) 68),(R u68 (R Z174 u66 66) 68)⟩,⟨Z1114,Z6357,Z1114,Z1114⟩,⟨(R u47 Z2190 47),Z7656,(R u47 Z2190 47),(R u47 Z2190 47)⟩,(R u121 (R u117 Z3142 117) 121)⟩,⟨⟨(R u74 (R u65 Z415 65) 74),(R (R (R Z5591 u32 32) u96 96) u112 112),(R u74 (R u65 Z415 65) 74),(R u74 (R u65 Z415 65) 74)⟩,⟨Z1397,Z6638,Z1397,Z1397⟩,(R u47 Z2408 47),Z3501⟩,⟨⟨(R u14 Z666 14),Z5719,(R u14 Z666 14),(R u14 Z666 14)⟩,⟨Z1706,Z6917,Z1706,Z1706⟩,(R Z2713 u120 120),Z3833⟩,⟨⟨Z888,Z6010,Z888,Z888⟩,⟨Z1961,Z7323,Z1961,Z1961⟩,(R Z2885 u64 64),(R Z4972 u112 112)⟩⟩,⟨⟨⟨(R u14 Z248 14),(R (R (R Z5350 u32 32) u90 90) u96 96),(R u14 Z248 14),(R u14 Z248 14)⟩,⟨Z1157,Z6422,Z1157,Z1157⟩,⟨(R (R Z2241 u111 111) u123 123),(R Z7732 u64 64),(R (R Z2241 u111 111) u123 123),(R (R Z2241 u111 111) u123 123)⟩,Z3211⟩,⟨⟨Z518,(R (R Z5622 u32 32) u96 96),Z518,Z518⟩,⟨Z1476,Z6755,Z1476,Z1476⟩,(R u47 Z2456 47),Z3586⟩,⟨⟨Z716,Z5795,Z716,Z716⟩,⟨Z1803,(R Z6981 u64 64),Z1803,Z1803⟩,(R u117 Z2739 117),Z3879⟩,⟨⟨(R Z968 u91 91),Z6086,(R Z968 u91 91),(R Z968 u91 91)⟩,⟨Z2007,Z7393,Z2007,Z2007⟩,(R u121 Z2944 121),Z5003⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z5021,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u4 Z978 4),Z6182,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z2022,Z7414,Z2022,Z2022⟩,(R u57 Z2950 57)⟩,⟨⟨(R (R Z276 u66 66) u78 78),(R Z5395 u90 90),(R (R Z276 u66 66) u78 78),(R (R Z276 u66 66) u78 78)⟩,⟨Z1164,(R Z6446 u64 64),Z1164,Z1164⟩,⟨(R Z2265 u42 42),Z7755,(R Z2265 u42 42),(R Z2265 u42 42)⟩,(R (R Z3260 u111 111) u123 123)⟩,⟨⟨(R Z543 u91 91),(R (R Z5627 u32 32) u96 96),(R Z543 u91 91),(R Z543 u91 91)⟩,⟨Z1498,Z6769,Z1498,Z1498⟩,Z2465,Z3595⟩,⟨⟨Z722,(R Z5801 u112 112),Z722,Z722⟩,⟨Z1816,(R Z7008 u64 64),Z1816,Z1816⟩,(R u117 Z2744 117),Z3884⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z5055,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u68 Z1015 68),Z6254,(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R Z2078 u112 112),Z7451,(R Z2078 u112 112),(R Z2078 u112 112)⟩,(R u57 Z3012 57)⟩,⟨⟨Z329,(R (R Z5474 u91 91) u112 112),Z329,Z329⟩,⟨Z1211,Z6514,Z1211,Z1211⟩,Z2330,Z3351⟩,⟨⟨(R u68 Z589 68),(R (R Z5644 u32 32) u96 96),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R (R Z1550 u78 78) u96 96),Z6819,(R (R Z1550 u78 78) u96 96),(R (R Z1550 u78 78) u96 96)⟩,Z2585,Z3696⟩,⟨⟨(R Z755 u111 111),(R Z5846 u112 112),(R Z755 u111 111),(R Z755 u111 111)⟩,⟨(R u68 Z1854 68),Z7190,(R u68 Z1854 68),(R u68 Z1854 68)⟩,(R u117 Z2784 117),(R (R (R Z4455 u32 32) u96 96) u120 120)⟩⟩,⟨⟨⟨(R u4 Z158 4),(R Z5214 u91 91),(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z1070,Z6314,Z1070,Z1070⟩,⟨(R u106 Z2164 106),(R Z7596 u64 64),(R u106 Z2164 106),(R u106 Z2164 106)⟩,Z3098⟩,⟨⟨(R u68 Z365 68),(R Z5528 u120 120),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨(R Z1311 u10 10),Z6586,(R Z1311 u10 10),(R Z1311 u10 10)⟩,(R u106 Z2379 106),Z3428⟩,⟨⟨(R Z646 u78 78),(R Z5683 u120 120),(R Z646 u78 78),(R Z646 u78 78)⟩,⟨(R (R Z1601 u91 91) u96 96),(R Z6880 u64 64),(R (R Z1601 u91 91) u96 96),(R (R Z1601 u91 91) u96 96)⟩,Z2668,Z3789⟩,⟨⟨(R u65 Z840 65),Z5974,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u117 Z1914 117),(R Z7289 u64 64),(R u117 Z1914 117),(R u117 Z1914 117)⟩,(R u117 Z2843 117),(R Z4651 u112 112)⟩⟩,⟨⟨⟨(R u65 Z202 65),(R (R Z5313 u90 90) u91 91),(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1123,Z6374,Z1123,Z1123⟩,⟨(R u47 Z2202 47),(R Z7677 u64 64),(R u47 Z2202 47),(R u47 Z2202 47)⟩,(R Z3180 u64 64)⟩,⟨⟨(R u65 Z427 65),(R (R Z5599 u32 32) u96 96),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R (R (R Z1443 u90 90) u91 91) u96 96),Z6666,(R (R (R Z1443 u90 90) u91 91) u96 96),(R (R (R Z1443 u90 90) u91 91) u96 96)⟩,(R u47 Z2413 47),Z3546⟩,⟨⟨Z705,Z5730,Z705,Z705⟩,⟨(R u106 Z1743 106),(R Z6931 u64 64),(R u106 Z1743 106),(R u106 Z1743 106)⟩,(R Z2718 u120 120),Z3859⟩,⟨⟨(R (R Z916 u66 66) u90 90),Z6038,(R (R Z916 u66 66) u90 90),(R (R Z916 u66 66) u90 90)⟩,⟨Z1971,Z7343,Z1971,Z1971⟩,(R u57 Z2926 57),(R (R (R Z4984 u32 32) u96 96) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z5030,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u4 Z986 4),Z6202,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R Z2027 u111 111),Z7428,(R Z2027 u111 111),(R Z2027 u111 111)⟩,(R u121 Z2973 121)⟩,⟨⟨Z291,(R Z5422 u91 91),Z291,Z291⟩,⟨Z1174,Z6466,Z1174,Z1174⟩,⟨(R u106 Z2270 106),Z7764,(R u106 Z2270 106),(R u106 Z2270 106)⟩,(R (R Z3311 u112 112) u120 120)⟩,⟨⟨(R u4 Z554 4),(R (R Z5631 u32 32) u96 96),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R u14 Z1506 14),(R Z6778 u64 64),(R u14 Z1506 14),(R u14 Z1506 14)⟩,(R Z2480 u64 64),Z3632⟩,⟨⟨Z732,(R Z5817 u112 112),Z732,Z732⟩,⟨(R u4 Z1825 4),(R Z7036 u64 64),(R u4 Z1825 4),(R u4 Z1825 4)⟩,(R u117 Z2749 117),Z3954⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R (R Z5116 u32 32) u96 96),(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u53 Z1032 53),Z6266,(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R (R Z2082 u112 112) u120 120),Z7462,(R (R Z2082 u112 112) u120 120),(R (R Z2082 u112 112) u120 120)⟩,Z3052⟩,⟨⟨Z334,(R Z5500 u91 91),Z334,Z334⟩,⟨(R (R Z1233 u96 96) u120 120),Z6534,(R (R Z1233 u96 96) u120 120),(R (R Z1233 u96 96) u120 120)⟩,Z2346,Z3357⟩,⟨⟨(R u14 Z602 14),(R (R (R Z5649 u32 32) u96 96) u120 120),(R u14 Z602 14),(R u14 Z602 14)⟩,⟨Z1564,Z6834,Z1564,Z1564⟩,Z2611,Z3732⟩,⟨⟨(R u14 Z762 14),Z5856,(R u14 Z762 14),(R u14 Z762 14)⟩,⟨(R u68 Z1862 68),Z7198,(R u68 Z1862 68),(R u68 Z1862 68)⟩,(R u117 Z2788 117),(R (R Z4468 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u68 Z163 68),(R (R Z5238 u32 32) u96 96),(R u68 Z163 68),(R u68 Z163 68)⟩,⟨Z1090,Z6330,Z1090,Z1090⟩,⟨(R u106 (R u74 Z2175 74) 106),(R Z7632 u64 64),(R u106 (R u74 Z2175 74) 106),(R u106 (R u74 Z2175 74) 106)⟩,(R Z3102 u123 123)⟩,⟨⟨(R u68 Z372 68),(R Z5559 u112 112),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1349,Z6606,Z1349,Z1349⟩,(R (R Z2398 u78 78) u112 112),Z3471⟩,⟨⟨(R Z650 u78 78),(R (R Z5689 u112 112) u120 120),(R Z650 u78 78),(R Z650 u78 78)⟩,⟨(R u1 Z1663 1),Z6904,(R u1 Z1663 1),(R u1 Z1663 1)⟩,Z2672,Z3823⟩,⟨⟨(R u65 Z851 65),Z5986,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1937,Z7297,Z1937,Z1937⟩,(R u117 Z2848 117),(R (R Z4908 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u65 Z212 65),(R (R (R Z5341 u32 32) u90 90) u96 96),(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1127,Z6394,Z1127,Z1127⟩,⟨Z2219,Z7692,Z2219,Z2219⟩,Z3197⟩,⟨⟨(R u106 (R u74 Z470 74) 106),(R (R Z5605 u32 32) u96 96),(R u106 (R u74 Z470 74) 106),(R u106 (R u74 Z470 74) 106)⟩,⟨Z1450,(R Z6686 u64 64),Z1450,Z1450⟩,(R u47 Z2417 47),Z3563⟩,⟨⟨(R u47 Z709 47),(R (R Z5734 u112 112) u120 120),(R u47 Z709 47),(R u47 Z709 47)⟩,⟨Z1765,Z6936,Z1765,Z1765⟩,(R u53 Z2726 53),Z3866⟩,⟨⟨Z938,Z6054,Z938,Z938⟩,⟨Z1975,Z7358,Z1975,Z1975⟩,(R u121 Z2933 121),(R (R Z4988 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R Z5038 u112 112) u120 120),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u68 Z999 68),Z6218,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z2032,Z7434,Z2032,Z2032⟩,(R u121 (R u106 Z2978 106) 121)⟩,⟨⟨Z306,(R (R (R Z5434 u32 32) u91 91) u96 96),Z306,Z306⟩,⟨Z1180,Z6486,Z1180,Z1180⟩,⟨Z2278,(R Z7832 u64 64),Z2278,Z2278⟩,(R (R (R Z3315 u96 96) u112 112) u120 120)⟩,⟨⟨(R u4 Z566 4),(R (R (R Z5635 u32 32) u96 96) u112 112),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R u14 Z1510 14),Z6785,(R u14 Z1510 14),(R u14 Z1510 14)⟩,(R u121 (R u117 Z2538 117) 121),Z3644⟩,⟨⟨Z737,Z5823,Z737,Z737⟩,⟨(R u4 Z1833 4),Z7177,(R u4 Z1833 4),(R u4 Z1833 4)⟩,(R u53 Z2755 53),(R (R (R Z4441 u32 32) u96 96) u112 112)⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R (R Z5121 u32 32) u96 96),(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u117 Z1056 117),Z6280,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u121 (R u106 Z2115 106) 121),Z7475,(R u121 (R u106 Z2115 106) 121),(R u121 (R u106 Z2115 106) 121)⟩,(R Z3075 u64 64)⟩,⟨⟨(R u4 Z341 4),(R (R (R Z5514 u32 32) u96 96) u112 112),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨(R u57 Z1242 57),Z6546,(R u57 Z1242 57),(R u57 Z1242 57)⟩,Z2351,Z3385⟩,⟨⟨(R u14 Z609 14),Z5655,(R u14 Z609 14),(R u14 Z609 14)⟩,⟨Z1570,Z6846,Z1570,Z1570⟩,Z2639,Z3757⟩,⟨⟨(R (R Z805 u78 78) u96 96),(R Z5865 u120 120),(R (R Z805 u78 78) u96 96),(R (R Z805 u78 78) u96 96)⟩,⟨(R u53 Z1879 53),(R Z7237 u64 64),(R u53 Z1879 53),(R u53 Z1879 53)⟩,(R u53 Z2808 53),Z4524⟩⟩,⟨⟨⟨(R u68 Z171 68),(R (R Z5244 u32 32) u96 96),(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1107,(R Z6346 u64 64),Z1107,Z1107⟩,⟨(R u106 (R u74 Z2180 74) 106),(R Z7642 u64 64),(R u106 (R u74 Z2180 74) 106),(R u106 (R u74 Z2180 74) 106)⟩,(R u57 (R u53 Z3122 53) 57)⟩,⟨⟨(R u68 Z379 68),(R (R Z5587 u32 32) u96 96),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨Z1367,(R Z6626 u64 64),Z1367,Z1367⟩,(R u47 Z2405 47),Z3495⟩,⟨⟨(R u14 Z660 14),Z5699,(R u14 Z660 14),(R u14 Z660 14)⟩,⟨(R u65 Z1698 65),Z6908,(R u65 Z1698 65),(R u65 Z1698 65)⟩,Z2681,Z3829⟩,⟨⟨Z873,Z5998,Z873,Z873⟩,⟨Z1950,Z7305,Z1950,Z1950⟩,(R Z2881 u64 64),(R (R (R Z4953 u32 32) u91 91) u96 96)⟩⟩,⟨⟨⟨(R u65 Z219 65),(R (R (R Z5346 u32 32) u90 90) u96 96),(R u65 Z219 65),(R u65 Z219 65)⟩,⟨Z1135,Z6410,Z1135,Z1135⟩,⟨(R (R Z2238 u111 111) u123 123),(R Z7722 u64 64),(R (R Z2238 u111 111) u123 123),(R (R Z2238 u111 111) u123 123)⟩,Z3207⟩,⟨⟨Z514,(R (R (R Z5618 u32 32) u96 96) u112 112),Z514,Z514⟩,⟨Z1472,(R Z6710 u64 64),Z1472,Z1472⟩,(R u47 Z2421 47),Z3572⟩,⟨⟨Z713,(R Z5789 u112 112),Z713,Z713⟩,⟨Z1788,Z6966,Z1788,Z1788⟩,(R u53 Z2736 53),Z3875⟩,⟨⟨(R Z964 u91 91),Z6074,(R Z964 u91 91),(R Z964 u91 91)⟩,⟨Z1984,Z7384,Z1984,Z1984⟩,(R u121 Z2941 121),(R Z4995 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z5044,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u68 Z1008 68),Z6238,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z2052,(R Z7443 u64 64),Z2052,Z2052⟩,(R u57 Z3002 57)⟩,⟨⟨Z322,(R (R (R (R Z5439 u32 32) u91 91) u96 96) u120 120),Z322,Z322⟩,⟨(R Z1203 u32 32),Z6502,(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨Z2295,(R Z7839 u64 64),Z2295,Z2295⟩,Z3327⟩,⟨⟨(R u68 Z581 68),(R (R (R Z5639 u32 32) u96 96) u120 120),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R u14 Z1520 14),(R Z6792 u64 64),(R u14 Z1520 14),(R u14 Z1520 14)⟩,Z2560,Z3672⟩,⟨⟨Z745,(R Z5833 u120 120),Z745,Z745⟩,⟨(R u4 Z1838 4),Z7184,(R u4 Z1838 4),(R u4 Z1838 4)⟩,(R u53 Z2760 53),(R (R Z4447 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u4 Z153 4),(R (R Z5126 u32 32) u96 96),(R u4 Z153 4),(R u4 Z153 4)⟩,⟨(R u117 Z1064 117),Z6302,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u121 Z2123 121),Z7484,(R u121 Z2123 121),(R u121 Z2123 121)⟩,Z3094⟩,⟨⟨(R u4 Z351 4),(R (R Z5519 u32 32) u96 96),(R u4 Z351 4),(R u4 Z351 4)⟩,⟨(R u121 Z1280 121),Z6570,(R u121 Z1280 121),(R u121 Z1280 121)⟩,(R u14 Z2358 14),Z3422⟩,⟨⟨Z639,Z5661,Z639,Z639⟩,⟨Z1594,Z6870,Z1594,Z1594⟩,(R Z2663 u123 123),Z3778⟩,⟨⟨(R (R Z809 u96 96) u112 112),Z5954,(R (R Z809 u96 96) u112 112),(R (R Z809 u96 96) u112 112)⟩,⟨(R u117 Z1907 117),(R Z7256 u64 64),(R u117 Z1907 117),(R u117 Z1907 117)⟩,(R u53 Z2818 53),Z4600⟩⟩,⟨⟨⟨Z175,(R Z5261 u112 112),Z175,Z175⟩,⟨Z1116,Z6358,Z1116,Z1116⟩,⟨(R u47 Z2194 47),(R Z7659 u64 64),(R u47 Z2194 47),(R u47 Z2194 47)⟩,(R u121 (R u117 Z3148 117) 121)⟩,⟨⟨(R u74 (R u65 Z418 65) 74),(R (R Z5592 u32 32) u96 96),(R u74 (R u65 Z418 65) 74),(R u74 (R u65 Z418 65) 74)⟩,⟨Z1398,Z6646,Z1398,Z1398⟩,(R u47 Z2409 47),Z3503⟩,⟨⟨(R u14 Z667 14),Z5720,(R u14 Z667 14),(R u14 Z667 14)⟩,⟨Z1712,Z6920,Z1712,Z1712⟩,(R Z2714 u120 120),Z3835⟩,⟨⟨(R (R Z911 u66 66) u90 90),Z6014,(R (R Z911 u66 66) u90 90),(R (R Z911 u66 66) u90 90)⟩,⟨Z1962,Z7328,Z1962,Z1962⟩,(R u57 Z2914 57),(R (R Z4979 u32 32) u96 96)⟩⟩,⟨⟨⟨Z251,(R (R (R Z5351 u32 32) u90 90) u96 96),Z251,Z251⟩,⟨Z1158,Z6426,Z1158,Z1158⟩,⟨Z2242,(R Z7740 u64 64),Z2242,Z2242⟩,(R Z3233 u64 64)⟩,⟨⟨Z526,(R (R Z5623 u32 32) u96 96),Z526,Z526⟩,⟨Z1479,Z6760,Z1479,Z1479⟩,(R u47 Z2458 47),Z3589⟩,⟨⟨Z717,(R Z5796 u112 112),Z717,Z717⟩,⟨Z1808,Z6983,Z1808,Z1808⟩,(R u117 Z2740 117),Z3880⟩,⟨⟨(R Z969 u91 91),Z6094,(R Z969 u91 91),(R Z969 u91 91)⟩,⟨Z2009,(R Z7394 u64 64),Z2009,Z2009⟩,(R (R u121 Z2945 121) u123 123),Z5004⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),(R Z5022 u112 112),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u4 Z980 4),Z6186,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R Z2024 u111 111),(R Z7422 u64 64),(R Z2024 u111 111),(R Z2024 u111 111)⟩,(R u57 Z2951 57)⟩,⟨⟨(R (R Z279 u66 66) u78 78),(R (R (R Z5399 u90 90) u112 112) u120 120),(R (R Z279 u66 66) u78 78),(R (R Z279 u66 66) u78 78)⟩,⟨Z1167,Z6449,Z1167,Z1167⟩,⟨(R Z2266 u42 42),(R Z7758 u64 64),(R Z2266 u42 42),(R Z2266 u42 42)⟩,(R Z3261 u111 111)⟩,⟨⟨(R Z544 u91 91),(R (R (R Z5628 u32 32) u96 96) u120 120),(R Z544 u91 91),(R Z544 u91 91)⟩,⟨Z1499,Z6773,Z1499,Z1499⟩,Z2467,Z3596⟩,⟨⟨(R u47 Z723 47),Z5802,(R u47 Z723 47),(R u47 Z723 47)⟩,⟨Z1817,(R Z7021 u64 64),Z1817,Z1817⟩,(R u117 Z2745 117),Z3886⟩⟩,⟨⟨⟨Z88,(R (R (R Z5075 u32 32) u90 90) u96 96),Z88,Z88⟩,⟨(R u68 Z1016 68),Z6256,(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R Z2079 u120 120),(R Z7452 u64 64),(R Z2079 u120 120),(R Z2079 u120 120)⟩,(R u57 Z3013 57)⟩,⟨⟨Z330,(R (R Z5481 u91 91) u112 112),Z330,Z330⟩,⟨(R Z1229 u96 96),Z6515,(R Z1229 u96 96),(R Z1229 u96 96)⟩,(R Z2342 u111 111),Z3352⟩,⟨⟨(R u68 Z590 68),(R (R Z5646 u32 32) u96 96),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R (R Z1551 u78 78) u90 90),Z6825,(R (R Z1551 u78 78) u90 90),(R (R Z1551 u78 78) u90 90)⟩,Z2607,Z3725⟩,⟨⟨(R Z756 u111 111),(R (R Z5848 u112 112) u120 120),(R Z756 u111 111),(R Z756 u111 111)⟩,⟨(R u68 Z1857 68),Z7191,(R u68 Z1857 68),(R u68 Z1857 68)⟩,(R u117 Z2785 117),(R (R (R Z4456 u32 32) u96 96) u120 120)⟩⟩,⟨⟨⟨(R u68 Z160 68),(R (R Z5222 u32 32) u96 96),(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z1076,Z6318,Z1076,Z1076⟩,⟨(R u106 (R u74 Z2166 74) 106),Z7601,(R u106 (R u74 Z2166 74) 106),(R u106 (R u74 Z2166 74) 106)⟩,(R Z3099 u123 123)⟩,⟨⟨(R u68 Z366 68),(R Z5535 u112 112),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨(R Z1313 u10 10),Z6588,(R Z1313 u10 10),(R Z1313 u10 10)⟩,(R u106 Z2380 106),Z3430⟩,⟨⟨(R Z647 u78 78),Z5685,(R Z647 u78 78),(R Z647 u78 78)⟩,⟨(R (R Z1602 u91 91) u96 96),(R Z6883 u64 64),(R (R Z1602 u91 91) u96 96),(R (R Z1602 u91 91) u96 96)⟩,Z2669,Z3794⟩,⟨⟨(R u65 Z843 65),Z5978,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u117 Z1917 117),(R Z7292 u64 64),(R u117 Z1917 117),(R u117 Z1917 117)⟩,(R u117 Z2844 117),(R Z4656 u112 112)⟩⟩,⟨⟨⟨(R u65 Z206 65),(R (R (R (R Z5314 u32 32) u90 90) u91 91) u96 96),(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1124,Z6378,Z1124,Z1124⟩,⟨Z2204,Z7678,Z2204,Z2204⟩,(R Z3181 u64 64)⟩,⟨⟨(R u65 Z428 65),(R (R Z5600 u32 32) u96 96),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R (R Z1445 u91 91) u96 96),(R Z6670 u64 64),(R (R Z1445 u91 91) u96 96),(R (R Z1445 u91 91) u96 96)⟩,(R u47 Z2414 47),Z3547⟩,⟨⟨Z706,Z5731,Z706,Z706⟩,⟨(R u106 Z1749 106),Z6933,(R u106 Z1749 106),(R u106 Z1749 106)⟩,(R u53 Z2721 53),Z3860⟩,⟨⟨Z917,Z6042,Z917,Z917⟩,⟨Z1972,Z7348,Z1972,Z1972⟩,(R u57 Z2929 57),(R (R Z4985 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z5035,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u4 Z987 4),Z6206,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R Z2028 u111 111),Z7429,(R Z2028 u111 111),(R Z2028 u111 111)⟩,(R u121 Z2974 121)⟩,⟨⟨Z301,(R (R Z5424 u91 91) u112 112),Z301,Z301⟩,⟨Z1177,Z6470,Z1177,Z1177⟩,⟨(R u106 Z2271 106),(R Z7765 u64 64),(R u106 Z2271 106),(R u106 Z2271 106)⟩,(R (R Z3312 u96 96) u120 120)⟩,⟨⟨(R u4 Z555 4),(R (R (R Z5632 u32 32) u96 96) u112 112),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1507,Z6781,Z1507,Z1507⟩,Z2507,Z3633⟩,⟨⟨Z733,(R (R Z5819 u112 112) u120 120),Z733,Z733⟩,⟨(R u4 Z1827 4),Z7173,(R u4 Z1827 4),(R u4 Z1827 4)⟩,(R u117 Z2751 117),(R Z3958 u120 120)⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R (R Z5118 u32 32) u96 96),(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u53 Z1036 53),Z6270,(R u53 Z1036 53),(R u53 Z1036 53)⟩,⟨Z2083,Z7464,Z2083,Z2083⟩,Z3072⟩,⟨⟨(R u4 Z335 4),(R (R Z5510 u32 32) u96 96),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R (R Z1234 u96 96) u120 120),Z6538,(R (R Z1234 u96 96) u120 120),(R (R Z1234 u96 96) u120 120)⟩,(R Z2347 u111 111),Z3359⟩,⟨⟨(R u14 Z603 14),(R (R Z5650 u32 32) u96 96),(R u14 Z603 14),(R u14 Z603 14)⟩,⟨Z1565,Z6835,Z1565,Z1565⟩,Z2623,Z3735⟩,⟨⟨(R u14 Z771 14),(R Z5859 u120 120),(R u14 Z771 14),(R u14 Z771 14)⟩,⟨(R u68 Z1863 68),(R Z7201 u64 64),(R u68 Z1863 68),(R u68 Z1863 68)⟩,(R u117 Z2789 117),Z4472⟩⟩,⟨⟨⟨(R u68 Z168 68),(R (R Z5239 u32 32) u96 96),(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1093,Z6334,Z1093,Z1093⟩,⟨(R u106 Z2176 106),Z7633,(R u106 Z2176 106),(R u106 Z2176 106)⟩,(R Z3103 u123 123)⟩,⟨⟨(R u68 Z373 68),(R (R Z5568 u112 112) u120 120),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1358,Z6610,Z1358,Z1358⟩,(R u47 Z2402 47),Z3472⟩,⟨⟨(R u14 Z654 14),(R Z5691 u112 112),(R u14 Z654 14),(R u14 Z654 14)⟩,⟨(R u1 Z1668 1),Z6905,(R u1 Z1668 1),(R u1 Z1668 1)⟩,Z2673,Z3826⟩,⟨⟨(R u65 Z854 65),Z5990,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1939,Z7298,Z1939,Z1939⟩,(R Z2857 u120 120),(R (R Z4924 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u65 Z213 65),(R (R (R Z5343 u32 32) u90 90) u96 96),(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1128,(R Z6398 u64 64),Z1128,Z1128⟩,⟨Z2224,Z7693,Z2224,Z2224⟩,Z3200⟩,⟨⟨(R (R (R u74 (R Z487 u66 66) 74) u78 78) u90 90),(R (R Z5606 u32 32) u96 96),(R (R (R u74 (R Z487 u66 66) 74) u78 78) u90 90),(R (R (R u74 (R Z487 u66 66) 74) u78 78) u90 90)⟩,⟨Z1469,Z6694,Z1469,Z1469⟩,(R u47 Z2418 47),Z3564⟩,⟨⟨Z710,(R Z5737 u112 112),Z710,Z710⟩,⟨Z1773,Z6937,Z1773,Z1773⟩,(R u53 Z2728 53),Z3868⟩,⟨⟨Z940,Z6058,Z940,Z940⟩,⟨Z1976,(R Z7361 u64 64),Z1976,Z1976⟩,(R u121 Z2934 121),(R (R Z4989 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z5040 u112 112),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u68 Z1002 68),Z6226,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z2033,Z7435,Z2033,Z2033⟩,(R u121 (R u106 Z2980 106) 121)⟩,⟨⟨Z315,(R (R (R Z5435 u32 32) u91 91) u96 96),Z315,Z315⟩,⟨Z1181,(R Z6490 u64 64),Z1181,Z1181⟩,⟨(R u106 Z2282 106),Z7833,(R u106 Z2282 106),(R u106 Z2282 106)⟩,(R (R (R Z3316 u96 96) u112 112) u120 120)⟩,⟨⟨(R u74 (R u68 Z574 68) 74),(R (R (R Z5636 u32 32) u96 96) u112 112),(R u74 (R u68 Z574 68) 74),(R u74 (R u68 Z574 68) 74)⟩,⟨(R u14 Z1517 14),Z6787,(R u14 Z1517 14),(R u14 Z1517 14)⟩,(R u121 (R u117 Z2544 117) 121),Z3647⟩,⟨⟨Z739,(R Z5824 u120 120),Z739,Z739⟩,⟨(R u4 Z1834 4),Z7178,(R u4 Z1834 4),(R u4 Z1834 4)⟩,(R u53 Z2756 53),(R (R (R Z4443 u32 32) u96 96) u112 112)⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R (R (R Z5123 u32 32) u96 96) u120 120),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u117 Z1058 117),Z6286,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u121 (R u106 Z2117 106) 121),(R Z7478 u64 64),(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,Z3089⟩,⟨⟨(R u4 Z345 4),(R (R Z5515 u32 32) u96 96),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨(R u57 Z1244 57),Z6550,(R u57 Z1244 57),(R u57 Z1244 57)⟩,(R u14 Z2352 14),Z3386⟩,⟨⟨Z619,(R Z5656 u112 112),Z619,Z619⟩,⟨Z1571,(R Z6847 u64 64),Z1571,Z1571⟩,Z2658,Z3762⟩,⟨⟨(R (R Z806 u78 78) u112 112),Z5866,(R (R Z806 u78 78) u112 112),(R (R Z806 u78 78) u112 112)⟩,⟨(R u117 Z1900 117),Z7239,(R u117 Z1900 117),(R u117 Z1900 117)⟩,(R u53 Z2809 53),(R Z4528 u112 112)⟩⟩,⟨⟨⟨(R u68 Z172 68),(R (R Z5246 u32 32) u96 96),(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1110,Z6350,Z1110,Z1110⟩,⟨(R u106 Z2183 106),Z7648,(R u106 Z2183 106),(R u106 Z2183 106)⟩,(R u57 (R u53 Z3123 53) 57)⟩,⟨⟨Z387,(R (R Z5589 u32 32) u96 96),Z387,Z387⟩,⟨Z1394,Z6630,Z1394,Z1394⟩,(R u47 Z2406 47),Z3498⟩,⟨⟨(R u14 Z661 14),Z5717,(R u14 Z661 14),(R u14 Z661 14)⟩,⟨(R u65 Z1700 65),Z6913,(R u65 Z1700 65),(R u65 Z1700 65)⟩,Z2690,Z3830⟩,⟨⟨Z882,Z6002,Z882,Z882⟩,⟨Z1951,(R Z7306 u64 64),Z1951,Z1951⟩,(R Z2883 u64 64),(R Z4960 u91 91)⟩⟩,⟨⟨⟨Z225,(R (R (R (R Z5348 u32 32) u90 90) u96 96) u120 120),Z225,Z225⟩,⟨Z1137,Z6414,Z1137,Z1137⟩,⟨(R Z2239 u123 123),(R Z7726 u64 64),(R Z2239 u123 123),(R Z2239 u123 123)⟩,Z3208⟩,⟨⟨Z515,(R (R Z5620 u32 32) u96 96),Z515,Z515⟩,⟨Z1473,(R Z6712 u64 64),Z1473,Z1473⟩,(R u47 Z2423 47),Z3575⟩,⟨⟨(R u47 Z714 47),(R Z5792 u120 120),(R u47 Z714 47),(R u47 Z714 47)⟩,⟨Z1789,Z6967,Z1789,Z1789⟩,(R u117 Z2737 117),Z3876⟩,⟨⟨Z966,Z6078,Z966,Z966⟩,⟨(R u47 Z1986 47),(R Z7387 u64 64),(R u47 Z1986 47),(R u47 Z1986 47)⟩,(R u121 Z2942 121),(R Z4998 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u66 66),Z5045,(R (R u65 Z34 65) u66 66),(R (R u65 Z34 65) u66 66)⟩,⟨(R u68 Z1010 68),Z6242,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z2056,Z7447,Z2056,Z2056⟩,(R u57 Z3003 57)⟩,⟨⟨Z323,(R (R (R Z5441 u32 32) u91 91) u96 96),Z323,Z323⟩,⟨(R Z1207 u32 32),Z6506,(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨(R u47 Z2299 47),(R Z7842 u64 64),(R u47 Z2299 47),(R u47 Z2299 47)⟩,Z3331⟩,⟨⟨(R u74 (R u68 Z583 68) 74),(R (R Z5640 u32 32) u96 96),(R u74 (R u68 Z583 68) 74),(R u74 (R u68 Z583 68) 74)⟩,⟨Z1535,Z6802,Z1535,Z1535⟩,Z2576,Z3675⟩,⟨⟨Z748,(R Z5838 u112 112),Z748,Z748⟩,⟨(R u68 Z1848 68),Z7186,(R u68 Z1848 68),(R u68 Z1848 68)⟩,(R u53 Z2761 53),(R (R Z4448 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u4 Z154 4),(R Z5141 u112 112),(R u4 Z154 4),(R u4 Z154 4)⟩,⟨(R u117 Z1065 117),Z6306,(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R u121 Z2125 121),(R Z7485 u64 64),(R u121 Z2125 121),(R u121 Z2125 121)⟩,Z3095⟩,⟨⟨(R u4 Z352 4),(R (R Z5520 u32 32) u96 96),(R u4 Z352 4),(R u4 Z352 4)⟩,⟨(R (R Z1282 u90 90) u91 91),Z6574,(R (R Z1282 u90 90) u91 91),(R (R Z1282 u90 90) u91 91)⟩,(R u14 Z2363 14),Z3424⟩,⟨⟨Z640,(R Z5673 u112 112),Z640,Z640⟩,⟨Z1595,(R Z6873 u64 64),Z1595,Z1595⟩,(R Z2665 u123 123),Z3780⟩,⟨⟨(R (R (R Z810 u78 78) u96 96) u112 112),Z5962,(R (R (R Z810 u78 78) u96 96) u112 112),(R (R (R Z810 u78 78) u96 96) u112 112)⟩,⟨(R u117 Z1909 117),Z7261,(R u117 Z1909 117),(R u117 Z1909 117)⟩,(R u53 Z2819 53),Z4604⟩⟩,⟨⟨⟨(R u1 Z176 1),(R Z5281 u120 120),(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1117,Z6362,Z1117,Z1117⟩,⟨(R u47 Z2195 47),(R Z7666 u64 64),(R u47 Z2195 47),(R u47 Z2195 47)⟩,(R u121 (R u117 Z3149 117) 121)⟩,⟨⟨(R u74 (R u65 Z421 65) 74),(R (R (R Z5594 u32 32) u96 96) u120 120),(R u74 (R u65 Z421 65) 74),(R u74 (R u65 Z421 65) 74)⟩,⟨(R Z1419 u32 32),(R Z6650 u64 64),(R Z1419 u32 32),(R Z1419 u32 32)⟩,(R u47 Z2410 47),Z3505⟩,⟨⟨(R u14 Z668 14),Z5724,(R u14 Z668 14),(R u14 Z668 14)⟩,⟨(R Z1734 u42 42),Z6923,(R Z1734 u42 42),(R Z1734 u42 42)⟩,(R Z2715 u120 120),Z3837⟩,⟨⟨(R Z913 u66 66),Z6016,(R Z913 u66 66),(R Z913 u66 66)⟩,⟨Z1963,Z7332,Z1963,Z1963⟩,(R u57 Z2917 57),(R (R Z4980 u32 32) u96 96)⟩⟩,⟨⟨⟨Z264,(R (R Z5383 u90 90) u112 112),Z264,Z264⟩,⟨Z1160,Z6430,Z1160,Z1160⟩,⟨Z2248,(R Z7747 u64 64),Z2248,Z2248⟩,Z3246⟩,⟨⟨Z532,(R (R Z5624 u32 32) u96 96),Z532,Z532⟩,⟨Z1485,Z6764,Z1485,Z1485⟩,(R u47 Z2459 47),Z3591⟩,⟨⟨(R u47 Z718 47),(R Z5797 u112 112),(R u47 Z718 47),(R u47 Z718 47)⟩,⟨Z1813,(R Z6991 u64 64),Z1813,Z1813⟩,(R u117 Z2741 117),Z3881⟩,⟨⟨Z970,Z6170,Z970,Z970⟩,⟨Z2010,(R Z7397 u64 64),Z2010,Z2010⟩,Z2946,(R Z5005 u112 112)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p21851 ok21851)
