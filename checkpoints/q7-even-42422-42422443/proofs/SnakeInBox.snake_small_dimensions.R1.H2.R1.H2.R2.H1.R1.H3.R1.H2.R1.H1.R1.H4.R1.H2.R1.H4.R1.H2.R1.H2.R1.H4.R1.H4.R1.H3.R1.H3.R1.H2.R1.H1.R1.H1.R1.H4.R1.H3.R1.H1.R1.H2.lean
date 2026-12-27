import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H3_R1_H1_R1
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
private def s40292 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 17249067261) (lf 7305757412386998288406) (lf 90119)) (node (lf 125906229436579) (lf 1089614) (lf 8560289163674697580624) (lf 125906229436579)) (node (lf 139100906021037) (lf 117660227125306) (lf 139100906021037) (lf 139100906021037)) (node (lf 1153045214564843680) (lf 1022439172344627238) (lf 1153045214564843680) (lf 1153045214564843680))) (node (node (lf 10403029131) (lf 3309861) (lf 8560081971703559094304) (lf 10403029131)) (node (lf 11745452195) (lf 126458065379430) (lf 11745452195) (lf 11745452195)) (node (lf 7047028805) (lf 131956428636256) (lf 7047028805) (lf 7047028805)) (node (lf 892971) (lf 1044959922079203408) (lf 892971) (lf 892971))) (node (node (lf 18522472466) (lf 3391835) (lf 1153049058962374692) (lf 18522472466)) (node (lf 8781505959783715651726) (lf 125355869110316) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 14295916691) (lf 1135030265627770976) (lf 14295916691) (lf 14295916691)) (node (lf 141303419347121) (lf 7674692288364302270476) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 12819112091) (lf 981879285692973100) (lf 8560136028093227171896) (lf 12819112091)) (node (lf 93696104730989123407855654) (lf 819754093462863924) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 104576584825607806998102042) (lf 1022405086409916438) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 17114783927) (lf 7674692289463813898254) (lf 17114783927) (lf 17114783927)))) (node (node (node (lf 1335431) (lf 3482023) (lf 8191291199919214952470) (lf 1335431)) (node (lf 88859811084653856798556166) (lf 15436128358) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 140200551866543) (lf 9298140900131284402234) (lf 140200551866543) (lf 140200551866543)) (node (lf 107598678076771388835266596) (lf 1022439173015715888) (lf 107598678076771388835266596) (lf 107598678076771388835266596))) (node (node (lf 774698310208405636) (lf 3375413) (lf 8560172043696106668064) (lf 774698310208405636)) (node (lf 103915728511147) (lf 1144031962022789206) (lf 103915728511147) (lf 103915728511147)) (node (lf 44535388921869) (lf 131948912164940) (lf 44535388921869) (lf 44535388921869)) (node (lf 2056363) (lf 6124958620587021942796) (lf 2056363) (lf 2056363))) (node (node (lf 1253401) (lf 3424615) (lf 1153025969352065062) (lf 1253401)) (node (lf 132503030833321) (lf 9298122878036193493036) (lf 132503030833321) (lf 132503030833321)) (node (lf 52232775720983) (lf 9298239996915272777818) (lf 52232775720983) (lf 52232775720983)) (node (lf 974931) (lf 1153049057351761932) (lf 974931) (lf 974931))) (node (node (lf 14966841495) (lf 98964972601396) (lf 7969849227131725791292) (lf 14966841495)) (node (lf 9076653869361651925158) (lf 981883680853688372) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 53332690034767) (lf 140754333909014) (lf 53332690034767) (lf 53332690034767)) (node (lf 17248887001) (lf 8191327224318187470862) (lf 17248887001) (lf 17248887001)))) (node (node (node (lf 581639) (lf 3211535) (lf 1153018271965249562) (lf 581639)) (node (lf 1384489) (lf 123154228576332) (lf 1384489) (lf 1384489)) (node (lf 14161633475) (lf 1736782) (lf 14161633475) (lf 14161633475)) (node (lf 135805324288199) (lf 1044959920468590648) (lf 135805324288199) (lf 135805324288199))) (node (node (lf 3288473613) (lf 3350935) (lf 1153049058693939232) (lf 3288473613)) (node (lf 8707655931444491223180) (lf 1035951068658057312) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 100949364644900102929465414) (lf 1135032458745249868) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 16175177901) (lf 6493947545257412608012) (lf 16175177901) (lf 16175177901))) (node (node (lf 972878685320454294) (lf 3441009) (lf 8191183127821809025072) (lf 972878685320454294)) (node (lf 12148170899) (lf 14228504622) (lf 12148170899) (lf 12148170899)) (node (lf 135804250415255) (lf 1022420478901846028) (lf 135804250415255) (lf 135804250415255)) (node (lf 2056403) (lf 7674539167076483022862) (lf 2056403) (lf 2056403))) (node (node (lf 1319057) (lf 1080962875541815348) (lf 1153049060572987452) (lf 1319057)) (node (lf 12416622761) (lf 9298194940028278063156) (lf 12416622761) (lf 12416622761)) (node (lf 15101321431) (lf 1022435873407041568) (lf 15101321431) (lf 15101321431)) (node (lf 2089211) (lf 6789122477532624715798) (lf 2089211) (lf 2089211)))) (node (node (node (lf 1187975) (lf 3326231) (lf 7674584212968361459744) (lf 1187975)) (node (lf 12416524453) (lf 125353386082382) (lf 12416524453) (lf 12416524453)) (node (lf 98530627489893313900199942) (lf 17047388286) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 13282160193960349040680) (lf 140754334236734) (lf 13282160193960349040680) (lf 13282160193960349040680))) (node (node (lf 1204243) (lf 3359055) (lf 7674692301558441803812) (lf 1204243)) (node (lf 91277957943849737030778894) (lf 95669054717996) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 101553310987325458780586000) (lf 1080990361923141710) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 16175194343) (lf 6494001588452941152268) (lf 16175194343) (lf 16175194343))) (node (node (lf 14698111123) (lf 3473789) (lf 7674737344151785357360) (lf 14698111123)) (node (lf 103916265447603) (lf 1026937274950778926) (lf 103916265447603) (lf 103916265447603)) (node (lf 1549291054346862616) (lf 1022413881966198798) (lf 1549291054346862616) (lf 1549291054346862616)) (node (lf 16443547861) (lf 8191102044336818536462) (lf 16443547861) (lf 16443547861))) (node (node (lf 8338730055520019054755) (lf 1035927978913873974) (lf 1153035866970128452) (lf 8338730055520019054755)) (node (lf 103916399648923) (lf 1008906378532192310) (lf 103916399648923) (lf 103916399648923)) (node (lf 6510223393) (lf 1022439172210409508) (lf 6510223393) (lf 6510223393)) (node (lf 14093884496544902529086) (lf 7674593214670058078230) (lf 14093884496544902529086) (lf 14093884496544902529086))))) (node (node (node (node (lf 155659) (lf 17249067233) (lf 8560136009401529499670) (lf 155659)) (node (lf 125906229502117) (lf 1736839) (lf 1153049062452035672) (lf 125906229502117)) (node (lf 16980091061) (lf 126456320278586) (lf 16980091061) (lf 16980091061)) (node (lf 827491) (lf 140754334040102) (lf 827491) (lf 827491))) (node (node (lf 13624270987) (lf 3260711) (lf 7674674284960909033504) (lf 13624270987)) (node (lf 12550758539) (lf 138552693194759) (lf 12550758539) (lf 12550758539)) (node (lf 99135754527527676485877828) (lf 131956697071716) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 109412288176133264657432618) (lf 140754334384208) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 10256777027746147745798) (lf 3440993) (lf 8560081975002093977638) (lf 10256777027746147745798)) (node (lf 62125695688749) (lf 139649520484396) (lf 62125695688749) (lf 62125695688749)) (node (lf 14698569923) (lf 9298140915524447191126) (lf 14698569923) (lf 14698569923)) (node (lf 141303419117745) (lf 1153025967607234572) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 14966595735) (lf 1135001673023848492) (lf 7674728341350577111096) (lf 14966595735)) (node (lf 101717107957911) (lf 102266661453876) (lf 101717107957911) (lf 101717107957911)) (node (lf 120410684874907) (lf 1022413882503069718) (lf 120410684874907) (lf 120410684874907)) (node (lf 17249001705) (lf 1153025967741452302) (lf 17249001705) (lf 17249001705)))) (node (node (node (lf 1597579) (lf 3211529) (lf 1153040261929697302) (lf 1597579)) (node (lf 100616656707747) (lf 16912523388) (lf 100616656707747) (lf 100616656707747)) (node (lf 17114325175) (lf 9298185936127558189114) (lf 17114325175) (lf 17114325175)) (node (lf 134705812644005) (lf 140752723509296) (lf 134705812644005) (lf 134705812644005))) (node (node (lf 81605370723237347941498886) (lf 3424567) (lf 8191246169420499304480) (lf 81605370723237347941498886)) (node (lf 103915460059277) (lf 1026940570868416602) (lf 103915460059277) (lf 103915460059277)) (node (lf 5436448837) (lf 123159530176588) (lf 5436448837) (lf 5436448837)) (node (lf 7584194661) (lf 7674485122781442850828) (lf 7584194661) (lf 7584194661))) (node (node (lf 5972893719) (lf 3260777) (lf 1153030367398641702) (lf 5972893719)) (node (lf 8855234388183685070992) (lf 9298194935630231552044) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 65426780905495) (lf 9372026976508780085344) (lf 65426780905495) (lf 65426780905495)) (node (lf 679987) (lf 6493929531958414721038) (lf 679987) (lf 679987))) (node (node (lf 999903581619568790) (lf 116560312565767) (lf 7674737350748855124028) (lf 999903581619568790)) (node (lf 9076653868811560468630) (lf 8043744285419708792884) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 69825498701903) (lf 1022424877887946778) (lf 69825498701903) (lf 69825498701903)) (node (lf 1153056760913527000) (lf 1153049057485979662) (lf 1153056760913527000) (lf 1153056760913527000)))) (node (node (node (lf 1630343) (lf 3326223) (lf 1153024869035114522) (lf 1630343)) (node (lf 7046766631) (lf 126452897726540) (lf 7046766631) (lf 7046766631)) (node (lf 1459208065542299714) (lf 15301640270) (lf 1459208065542299714) (lf 1459208065542299714)) (node (lf 135805189808295) (lf 1022424880169648188) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 5436219409) (lf 3227973) (lf 6789194542823244169252) (lf 5436219409)) (node (lf 1433647) (lf 1144037459580928096) (lf 1433647) (lf 1433647)) (node (lf 44535523156041) (lf 981902372551442510) (lf 44535523156041) (lf 44535523156041)) (node (lf 1135039063399366828) (lf 6125039685380314759180) (lf 1135039063399366828) (lf 1135039063399366828))) (node (node (lf 1270064574753816586) (lf 3359091) (lf 7231970450385677025328) (lf 1270064574753816586)) (node (lf 12550824099) (lf 125356003328046) (lf 12550824099) (lf 12550824099)) (node (lf 122609976533143) (lf 1022431474018287628) (lf 122609976533143) (lf 122609976533143)) (node (lf 1728691) (lf 6936696425724523053070) (lf 1728691) (lf 1728691))) (node (node (lf 15100813465) (lf 12214902838) (lf 7969930293024530235454) (lf 15100813465)) (node (lf 34638710399019) (lf 12214452278) (lf 34638710399019) (lf 34638710399019)) (node (lf 17114587355) (lf 140754333990944) (lf 17114587355) (lf 17114587355)) (node (lf 8389566525) (lf 7674566193072293806102) (lf 8389566525) (lf 8389566525)))) (node (node (node (lf 1253509) (lf 3277083) (lf 7231871362397781671968) (lf 1253509)) (node (lf 15637881001) (lf 138547525812302) (lf 15637881001) (lf 15637881001)) (node (lf 127008023044291) (lf 126458199326806) (lf 127008023044291) (lf 127008023044291)) (node (lf 13282160193960214593576) (lf 1022439174357893188) (lf 13282160193960214593576) (lf 13282160193960214593576))) (node (node (lf 679955) (lf 3490127) (lf 1153025969217847332) (lf 679955)) (node (lf 105015240155303) (lf 954862088592195628) (lf 105015240155303) (lf 105015240155303)) (node (lf 16107962577) (lf 1144052852273938510) (lf 16107962577) (lf 16107962577)) (node (lf 16040911023) (lf 7010555458514021908492) (lf 16040911023) (lf 16040911023))) (node (node (lf 10805797005) (lf 3383707) (lf 1153030368069730352) (lf 10805797005)) (node (lf 134702591025317) (lf 8043744282121173909550) (lf 134702591025317) (lf 134702591025317)) (node (lf 123709622509721) (lf 1022425976594284558) (lf 123709622509721) (lf 123709622509721)) (node (lf 8523800679) (lf 6936768483318561112078) (lf 8523800679) (lf 8523800679))) (node (node (lf 55528894308389) (lf 12483338298) (lf 8191291226307494019142) (lf 55528894308389)) (node (lf 9224218816401005428890) (lf 1080980471016194102) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 141302345490649) (lf 1022413883576811558) (lf 141302345490649) (lf 141302345490649)) (node (lf 141304358953199) (lf 6936768487716607623190) (lf 141304358953199) (lf 141304358953199))))) (node (node (node (node (lf 548899) (lf 141304224686305) (lf 1153025968278323222) (lf 548899)) (node (lf 8412526040113556504708) (lf 14630821978) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 34638576148527) (lf 102259816497210) (lf 34638576148527) (lf 34638576148527)) (node (lf 1892579) (lf 1022421580829409328) (lf 1892579) (lf 1892579))) (node (node (lf 1155085) (lf 3457325) (lf 7010609512704666730528) (lf 1155085)) (node (lf 33538393350181) (lf 981902375571374166) (lf 33538393350181) (lf 33538393350181)) (node (lf 6107537483) (lf 138553901154406) (lf 6107537483) (lf 6107537483)) (node (lf 1941707) (lf 140754334449752) (lf 1941707) (lf 1941707))) (node (node (lf 118207768879251) (lf 3375461) (lf 7674674288259443916838) (lf 118207768879251)) (node (lf 11215841098488869093392) (lf 1035922479140929580) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 1098997070630109380) (lf 9371954913417183887446) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 9445818464107209818288) (lf 1153030365653811212) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 10403111055) (lf 95666571952174) (lf 8191291218610912624696) (lf 10403111055)) (node (lf 101717107859607) (lf 117659824472116) (lf 101717107859607) (lf 101717107859607)) (node (lf 1126020317460381850) (lf 1022424877619511318) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 16577798329) (lf 1153029266276384782) (lf 16577798329) (lf 16577798329)))) (node (node (node (lf 7158066364012550996100) (lf 3326217) (lf 7674566195271317061658) (lf 7158066364012550996100)) (node (lf 100617059360931) (lf 17046683655) (lf 100617059360931) (lf 100617059360931)) (node (lf 4765294659) (lf 14362001484) (lf 4765294659) (lf 4765294659)) (node (lf 9003074085041039229092) (lf 1022424879901212728) (lf 9003074085041039229092) (lf 9003074085041039229092))) (node (node (lf 11745222795) (lf 3277113) (lf 8191291205416773091360) (lf 11745222795)) (node (lf 130304812916909) (lf 1080983766396960858) (lf 130304812916909) (lf 130304812916909)) (node (lf 7315496973) (lf 139652204838988) (lf 7315496973) (lf 7315496973)) (node (lf 8389501029) (lf 5903633720499123699724) (lf 8389501029) (lf 8389501029))) (node (node (lf 3825475609) (lf 3391851) (lf 1153035864956862502) (lf 3825475609)) (node (lf 1466419) (lf 954862088726413358) (lf 1466419) (lf 1466419)) (node (lf 122610110882003) (lf 124807724097604) (lf 122610110882003) (lf 122610110882003)) (node (lf 2007267) (lf 7674521152677973508110) (lf 2007267) (lf 2007267))) (node (node (lf 1318945) (lf 981883683739484212) (lf 7969930291925018607676) (lf 1318945)) (node (lf 11511025036863824265240) (lf 8265123228703135580212) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 69825364418639) (lf 1022408385615937568) (lf 69825364418639) (lf 69825364418639)) (node (lf 1153056760108089528) (lf 7010456384819777716246) (lf 1153056760108089528) (lf 1153056760108089528)))) (node (node (node (lf 204817) (lf 3277077) (lf 8560226083593100328986) (lf 204817)) (node (lf 3825606697) (lf 14228168782) (lf 3825606697) (lf 3825606697)) (node (lf 125908377182403) (lf 17046683726) (lf 125908377182403) (lf 125908377182403)) (node (lf 9076843046387410583718) (lf 1022439173821022268) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 14026940559) (lf 3162439) (lf 7969786163542802956324) (lf 14026940559)) (node (lf 26941189316623) (lf 1080989263820882020) (lf 26941189316623) (lf 26941189316623)) (node (lf 62128917192783) (lf 1008926169741606990) (lf 62128917192783) (lf 62128917192783)) (node (lf 7584211023) (lf 7305631306099873546252) (lf 7584211023) (lf 7584211023))) (node (node (lf 1269907) (lf 3252619) (lf 8191201142220318539824) (lf 1269907)) (node (lf 3825639475) (lf 139649654702126) (lf 3825639475) (lf 3825639475)) (node (lf 9076798002144061571222) (lf 140752723214348) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 7852564533) (lf 1153009475066789902) (lf 7852564533) (lf 7852564533))) (node (node (lf 2885984291) (lf 100064618463286) (lf 1153049060707205182) (lf 2885984291)) (node (lf 94905178124558541550665770) (lf 123157516910646) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 6510338137) (lf 1022420480512458788) (lf 6510338137) (lf 6510338137)) (node (lf 1153060609606975724) (lf 1153009475603660822) (lf 1153060609606975724) (lf 1153060609606975724)))) (node (node (node (lf 1384601) (lf 3244321) (lf 8560036935707285307424) (lf 1384601)) (node (lf 3154468899) (lf 117661972357206) (lf 3154468899) (lf 3154468899)) (node (lf 126458200121478) (lf 123159932829786) (lf 126458200121478) (lf 126458200121478)) (node (lf 15638257833) (lf 1022431477910601798) (lf 15638257833) (lf 15638257833))) (node (node (lf 12013723795) (lf 3424599) (lf 8560181053094384680996) (lf 12013723795)) (node (lf 131403519221903) (lf 8264961094718503436332) (lf 131403519221903) (lf 131403519221903)) (node (lf 131956429430928) (lf 1135024768069632086) (lf 131956429430928) (lf 131956429430928)) (node (lf 62129856913457) (lf 7969786150348663422988) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 103364831690892) (lf 3506559) (lf 1153035865627951152) (lf 103364831690892)) (node (lf 1098979476296319140) (lf 9298140893534214635566) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 14564368537) (lf 1022435872199081998) (lf 14564368537) (lf 14564368537)) (node (lf 7986798647) (lf 7969786151448175050766) (lf 7986798647) (lf 7986798647))) (node (node (lf 10773348927599102173218) (lf 116560715882554) (lf 8560262136579375169606) (lf 10773348927599102173218)) (node (lf 68723570860085) (lf 9298167919530025418806) (lf 68723570860085) (lf 68723570860085)) (node (lf 141302345490593) (lf 1022421580158320678) (lf 141302345490593) (lf 141302345490593)) (node (lf 141304358887615) (lf 7674638250666331865110) (lf 141304358887615) (lf 141304358887615))))) (node (node (node (node (lf 1335429) (lf 3195139) (lf 7969885235038023893014) (lf 1335429)) (node (lf 30239724199971) (lf 15033171975) (lf 30239724199971) (lf 30239724199971)) (node (lf 105015911309487) (lf 1080966172667134010) (lf 105015911309487) (lf 105015911309487)) (node (lf 64328477483045) (lf 936845486160740400) (lf 64328477483045) (lf 64328477483045))) (node (node (lf 1207006484530069517) (lf 3244337) (lf 7674701306558673305632) (lf 1207006484530069517)) (node (lf 90673421238059478307651620) (lf 1026938371845161046) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 6107521035) (lf 139654889193596) (lf 6107521035) (lf 6107521035)) (node (lf 1958091) (lf 140753059471464) (lf 1958091) (lf 1958091))) (node (node (lf 14429642899) (lf 3506533) (lf 1153024869840420902) (lf 14429642899)) (node (lf 97318524526737) (lf 1008900880974069804) (lf 97318524526737) (lf 97318524526737)) (node (lf 134154714497220) (lf 8855446081551400173658) (lf 134154714497220) (lf 134154714497220)) (node (lf 958547) (lf 1153035863212032012) (lf 958547) (lf 958547))) (node (node (lf 14966546575) (lf 819754097288069172) (lf 1153049060304551992) (lf 14966546575)) (node (lf 100617327796375) (lf 126455917625396) (lf 100617327796375) (lf 100617327796375)) (node (lf 8389353549) (lf 1022435872735952918) (lf 8389353549) (lf 8389353549)) (node (lf 17248985273) (lf 7969930266636251168782) (lf 17248985273) (lf 17248985273)))) (node (node (node (lf 1105927) (lf 3260685) (lf 6789194537325686030362) (lf 1105927)) (node (lf 8486285992611741450374) (lf 14228185164) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 13624713411) (lf 15435874380) (lf 13624713411) (lf 13624713411)) (node (lf 57731273252903) (lf 1022431476971077688) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 2214731791) (lf 3440955) (lf 8560262115688654241824) (lf 2214731791)) (node (lf 130303739076749) (lf 1144034161180262490) (lf 130303739076749) (lf 130303739076749)) (node (lf 52232238784527) (lf 1144034160575987788) (lf 52232238784527) (lf 52232238784527)) (node (lf 8389500973) (lf 7674521151578461880332) (lf 8389500973) (lf 8389500973))) (node (node (lf 14563877015) (lf 3539307) (lf 1153049059096592422) (lf 14563877015)) (node (lf 3959873587) (lf 102266258800686) (lf 3959873587) (lf 3959873587)) (node (lf 135804653084887) (lf 1022405085738827788) (lf 135804653084887) (lf 135804653084887)) (node (lf 2023651) (lf 1153003977508569102) (lf 2023651) (lf 2023651))) (node (node (lf 158336117121040) (lf 1008905281637974068) (lf 8191327249606954909756) (lf 158336117121040)) (node (lf 101717107974313) (lf 8486511179185817124916) (lf 101717107974313) (lf 101717107974313)) (node (lf 123710025195735) (lf 1022421579755667488) (lf 123710025195735) (lf 123710025195735)) (node (lf 1040507) (lf 8559982887014198624278) (lf 1040507) (lf 1040507)))) (node (node (node (lf 598041) (lf 3211543) (lf 6493992592248802672672) (lf 598041)) (node (lf 11879653543) (lf 119855693643854) (lf 11879653543) (lf 11879653543)) (node (lf 125358554259588) (lf 15302557796) (lf 125358554259588) (lf 125358554259588)) (node (lf 57731273498697) (lf 1022424880303865918) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 11879587985) (lf 3342663) (lf 7674674287159932289060) (lf 11879587985)) (node (lf 34637770711055) (lf 1144040758250029158) (lf 34637770711055) (lf 34637770711055)) (node (lf 62128917192781) (lf 1080987063388209230) (lf 62128917192781) (lf 62128917192781)) (node (lf 7449927727) (lf 1153009474932572172) (lf 7449927727) (lf 7449927727))) (node (node (lf 12550627475) (lf 3375485) (lf 1153025970023153712) (lf 12550627475)) (node (lf 7852204085) (lf 981880382318821422) (lf 7852204085) (lf 7852204085)) (node (lf 1777753) (lf 1022405085873045518) (lf 1777753) (lf 1777753)) (node (lf 2007221) (lf 6494001589552452780046) (lf 2007221) (lf 2007221))) (node (node (lf 12013838499) (lf 981884783385329718) (lf 1153030369411907652) (lf 12013838499)) (node (lf 94905178124557991190806554) (lf 138550679928886) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 53332690018337) (lf 1022425978070679588) (lf 53332690018337) (lf 53332690018337)) (node (lf 1139548161054703804) (lf 7674584207470803320854) (lf 1139548161054703804) (lf 1139548161054703804)))) (node (node (node (lf 1812045835) (lf 3178789) (lf 7305703374689027883040) (lf 1812045835)) (node (lf 11745468587) (lf 125358553735268) (lf 11745468587) (lf 11745468587)) (node (lf 5973286983) (lf 138553095848026) (lf 5973286983) (lf 5973286983)) (node (lf 1080992019110461608) (lf 140752723689542) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 945853788618670227) (lf 3211609) (lf 8560226089090658467876) (lf 945853788618670227)) (node (lf 131403384938639) (lf 14228488236) (lf 131403384938639) (lf 131403384938639)) (node (lf 6107586579) (lf 1135026967092887642) (lf 6107586579) (lf 6107586579)) (node (lf 13577312605488510795824) (lf 7674674273965792755724) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 12617728140) (lf 11543830572) (lf 1153043562209460272) (lf 12617728140)) (node (lf 34638441930791) (lf 9371954891426951331886) (lf 34638441930791) (lf 34638441930791)) (node (lf 6376087579) (lf 140752723230734) (lf 6376087579) (lf 6376087579)) (node (lf 2023639) (lf 7674674275065304383502) (lf 2023639) (lf 2023639))) (node (node (lf 99517145063587) (lf 1135009369739460666) (lf 1153049061244076102) (lf 99517145063587)) (node (lf 103916399665325) (lf 9298239977124063477814) (lf 103916399665325) (lf 103916399665325)) (node (lf 141302345375905) (lf 1130512369261789222) (lf 141302345375905) (lf 141302345375905)) (node (lf 9445881521099734106302) (lf 7674674279463350894614) (lf 9445881521099734106302) (lf 9445881521099734106302)))))) (node (node (node (node (node (lf 155655) (lf 141304359002353) (lf 7674692293861860409366) (lf 155655)) (node (lf 99517413531813) (lf 1105998) (lf 1153043564356943952) (lf 99517413531813)) (node (lf 16980091067) (lf 119859250413626) (lf 16980091067) (lf 16980091067)) (node (lf 9445746397715736690848) (lf 1130525563401519142) (lf 9445746397715736690848) (lf 9445746397715736690848))) (node (node (lf 11476770955) (lf 3162407) (lf 1153018272367902752) (lf 11476770955)) (node (lf 12550791339) (lf 131955623501936) (lf 12550791339) (lf 12550791339)) (node (lf 5973352521) (lf 138553498501216) (lf 5973352521) (lf 5973352521)) (node (lf 909411) (lf 140751447810128) (lf 909411) (lf 909411))) (node (node (lf 18522472472) (lf 3162463) (lf 6789194543922755797030) (lf 18522472472)) (node (lf 8781505959783715618958) (lf 126455380754476) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 14698602707) (lf 1135039061720793200) (lf 14698602707) (lf 14698602707)) (node (lf 141303419314385) (lf 1153024868095590412) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 14966595739) (lf 1026915281966759980) (lf 1153024871048380472) (lf 14966595739)) (node (lf 93696104730988573316399126) (lf 7896026217641687826484) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 122610245066955) (lf 1022407285433204758) (lf 122610245066955) (lf 122610245066955)) (node (lf 16577781975) (lf 1153024868229808142) (lf 16577781975) (lf 16577781975)))) (node (node (node (lf 1597575) (lf 3514795) (lf 8560226081394077073430) (lf 1597575)) (node (lf 88859811120682653817520134) (lf 15436144742) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 17114325179) (lf 8412724206189379584058) (lf 17114325179) (lf 17114325179)) (node (lf 130307766132933) (lf 1130525564072607792) (lf 130307766132933) (lf 130307766132933))) (node (node (lf 43433863553039) (lf 3424565) (lf 1153029267484344352) (lf 43433863553039)) (node (lf 97318390292621) (lf 1144031962157006934) (lf 97318390292621) (lf 97318390292621)) (node (lf 5167996997) (lf 139646433083468) (lf 5167996997) (lf 5167996997)) (node (lf 1663147) (lf 6493893502061884063756) (lf 1663147) (lf 1663147))) (node (node (lf 204823) (lf 3457383) (lf 7674728331454972461094) (lf 204823)) (node (lf 132503030833297) (lf 8486511174787770613804) (lf 132503030833297) (lf 132503030833297)) (node (lf 48934106488855) (lf 9372081016405773746266) (lf 48934106488855) (lf 48934106488855)) (node (lf 974899) (lf 5682272792713718054926) (lf 974899) (lf 974899))) (node (node (lf 14966841487) (lf 98965106819124) (lf 8560145037491505184828) (lf 14966841487)) (node (lf 9076653869361651925142) (lf 1026919677798481972) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 69825498701915) (lf 1022408385213284378) (lf 69825498701915) (lf 69825498701915)) (node (lf 17248886969) (lf 1153040261392826382) (lf 17248886969) (lf 17248886969)))) (node (node (node (lf 1171591) (lf 3244303) (lf 7674674281662374150170) (lf 1171591)) (node (lf 2751782949) (lf 123154362794060) (lf 2751782949) (lf 2751782949)) (node (lf 8338874188302428700867) (lf 14362001486) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 135805324288167) (lf 140752723574840) (lf 135805324288167) (lf 135805324288167))) (node (node (lf 5435957261) (lf 3547567) (lf 6936723459416915230756) (lf 5435957261)) (node (lf 8707709976289488486540) (lf 1080987064797626464) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 100949364581849158054887438) (lf 1135039055815114828) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 16980484325) (lf 6789095450437302304780) (lf 16980484325) (lf 16980484325))) (node (node (lf 1269787) (lf 3457393) (lf 8560118009296671146032) (lf 1269787)) (node (lf 12550856883) (lf 117659421818926) (lf 12550856883) (lf 12550856883)) (node (lf 122609976631495) (lf 1022421578413490188) (lf 122609976631495) (lf 122609976631495)) (node (lf 2056371) (lf 1153006176531857422) (lf 2056371) (lf 2056371))) (node (node (lf 1843361) (lf 1135006071204577332) (lf 7674728344649111994430) (lf 1843361)) (node (lf 12416622745) (lf 102266795671606) (lf 12416622745) (lf 12416622745)) (node (lf 17114603743) (lf 1022439171941974048) (lf 17114603743) (lf 17114603743)) (node (lf 2056411) (lf 6936696430122569564182) (lf 2056411) (lf 2056411)))) (node (node (node (lf 1253511) (lf 3162395) (lf 8560027928508030550048) (lf 1253511)) (node (lf 15637749925) (lf 126452763508814) (lf 15637749925) (lf 15637749925)) (node (lf 98531217785703672605851654) (lf 119861129461846) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 108807456308923179341512744) (lf 1022425980218163268) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 188435) (lf 3408207) (lf 8560136017098110894116) (lf 188435)) (node (lf 97318524510375) (lf 783720898263105580) (lf 97318524510375) (lf 97318524510375)) (node (lf 101553901350691461298454544) (lf 1135033558256894030) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 17114734831) (lf 7674593209172499939340) (lf 17114734831) (lf 17114734831))) (node (node (lf 12550627467) (lf 3506557) (lf 7969885249331675054128) (lf 12550627467)) (node (lf 101716973740197) (lf 1035944474205536302) (lf 101716973740197) (lf 101716973740197)) (node (lf 123709622509781) (lf 1022418280012775438) (lf 123709622509781) (lf 123709622509781)) (node (lf 16443547829) (lf 8560036925811680657422) (lf 16443547829) (lf 16443547829))) (node (node (lf 1351717) (lf 1135007170581987382) (lf 8560262135479863541828) (lf 1351717)) (node (lf 9224227824150620029098) (lf 981884780365332534) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 53332287299617) (lf 1044959919126413348) (lf 53332287299617) (lf 53332287299617)) (node (lf 14093884496544902398014) (lf 8560036930209727168534) (lf 14093884496544902398014) (lf 14093884496544902398014))))) (node (node (node (node (lf 286731) (lf 141304358904033) (lf 1153024868766679062) (lf 286731)) (node (lf 6641602578041397330052) (lf 14362386518) (lf 1153049062854688862) (lf 6641602578041397330052)) (node (lf 16980091053) (lf 131953878499386) (lf 16980091053) (lf 16980091053)) (node (lf 843875) (lf 1022418282294476848) (lf 843875) (lf 843875))) (node (node (lf 11476885643) (lf 3309863) (lf 7969822190140798730272) (lf 11476885643)) (node (lf 6862972516324592599178) (lf 138552693284988) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 1663051) (lf 138553766936676) (lf 1663051) (lf 1663051)) (node (lf 1958125) (lf 1022439175700070488) (lf 1958125) (lf 1958125))) (node (node (lf 84023517546404981246148614) (lf 3473761) (lf 1153018272770555942) (lf 84023517546404981246148614)) (node (lf 62125695688721) (lf 94563235102764) (lf 62125695688721) (lf 62125695688721)) (node (lf 14698569875) (lf 9371927891819419615318) (lf 14698569875) (lf 14698569875)) (node (lf 9445818464107210014928) (lf 7674728317161321299980) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 12819112079) (lf 819750798753185838) (lf 8560172056890246201400) (lf 12819112079)) (node (lf 105015777091751) (lf 12080218164) (lf 105015777091751) (lf 105015777091751)) (node (lf 1126021967331868874) (lf 1130500273559961622) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 17249001689) (lf 7305793436785970806798) (lf 17249001689) (lf 17249001689)))) (node (node (node (lf 1335443) (lf 3227913) (lf 1153043560464629782) (lf 1335443)) (node (lf 100617059377319) (lf 16912449543) (lf 100617059377319) (lf 100617059377319)) (node (lf 17114325167) (lf 9372080998813587701818) (lf 17114325167) (lf 17114325167)) (node (lf 128108474179749) (lf 140754334122032) (lf 128108474179749) (lf 128108474179749))) (node (node (lf 9961593105863934074886) (lf 3473719) (lf 8560181050895361425440) (lf 9961593105863934074886)) (node (lf 103915728511141) (lf 1035947769988956250) (lf 103915728511141) (lf 103915728511141)) (node (lf 44535388872717) (lf 125358553464908) (lf 44535388872717) (lf 44535388872717)) (node (lf 8389533805) (lf 8190993956846249820172) (lf 8389533805) (lf 8389533805))) (node (node (lf 270361) (lf 3309929) (lf 7969930279830390702118) (lf 270361)) (node (lf 1080961229026328720) (lf 9371981911925203976236) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 103367511432038939215151174) (lf 9372081019704308629600) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 111830139851395718072385586) (lf 6789077437138304417806) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 999903581619568782) (lf 116560313245748) (lf 7969885255928744820796) (lf 999903581619568782)) (node (lf 1515577) (lf 8265105214304626065460) (lf 1515577) (lf 1515577)) (node (lf 52232909938767) (lf 1022435873004388378) (lf 52232909938767) (lf 52232909938767)) (node (lf 1153056760913526968) (lf 6051225692985136201750) (lf 1153056760913526968) (lf 1153056760913526968)))) (node (node (node (lf 139271) (lf 3178773) (lf 8560145018799807512602) (lf 139271)) (node (lf 3288670245) (lf 131950321729612) (lf 3288670245) (lf 3288670245)) (node (lf 11953940561512800755778) (lf 15435874382) (lf 11953940561512800755778) (lf 11953940561512800755778)) (node (lf 9076870068535266394310) (lf 1022425979681292348) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 9731956877) (lf 3260741) (lf 6936768495413189017636) (lf 9731956877)) (node (lf 26941189349415) (lf 1144037459715145824) (lf 26941189349415) (lf 26941189349415)) (node (lf 53331750412365) (lf 1026938369496236110) (lf 53331750412365) (lf 53331750412365)) (node (lf 1957999) (lf 6493974566855176880140) (lf 1957999) (lf 1957999))) (node (node (lf 1270064576834265106) (lf 3391859) (lf 7305757426680649449520) (lf 1270064576834265106)) (node (lf 12550824083) (lf 126455514972206) (lf 12550824083) (lf 12550824083)) (node (lf 135804116066455) (lf 1022435872064864268) (lf 135804116066455) (lf 135804116066455)) (node (lf 9224480056518695862450) (lf 7674566188674247294990) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 15100813457) (lf 12214919222) (lf 8560226103384309628990) (lf 15100813457)) (node (lf 34638710399003) (lf 14228570166) (lf 34638710399003) (lf 34638710399003)) (node (lf 17114587351) (lf 1022408385884373028) (lf 17114587351) (lf 17114587351)) (node (lf 14020088513050675347516) (lf 7969714098252183502870) (lf 14020088513050675347516) (lf 14020088513050675347516)))) (node (node (node (lf 1384581) (lf 3293467) (lf 7305658338692754096160) (lf 1384581)) (node (lf 8560118009301034123428) (lf 139646903238734) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 117661100425350) (lf 131955757547606) (lf 117661100425350) (lf 117661100425350)) (node (lf 132506789404901) (lf 1044959921273897028) (lf 132506789404901) (lf 132506789404901))) (node (node (lf 1812127763) (lf 3211601) (lf 7674728330355460833316) (lf 1812127763)) (node (lf 97318524477583) (lf 8264952087519248678956) (lf 97318524477583) (lf 97318524477583)) (node (lf 15034097808) (lf 981902380738756694) (lf 15034097808) (lf 15034097808)) (node (lf 17114718383) (lf 7231916387398939181068) (lf 17114718383) (lf 17114718383))) (node (node (lf 12684894363) (lf 3408255) (lf 7969930285327948841008) (lf 12684894363)) (node (lf 846777897163571364) (lf 9298122879135705120814) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 14564384921) (lf 1130512367651176462) (lf 14564384921) (lf 14564384921)) (node (lf 8523800663) (lf 7010555459613533536270) (lf 8523800663) (lf 8523800663))) (node (node (lf 55528894341157) (lf 12483354682) (lf 8560226107782356140102) (lf 55528894341157)) (node (lf 9224227823600260169882) (lf 1144030865799495734) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 123710025179297) (lf 1022418281623388198) (lf 123710025179297) (lf 123710025179297)) (node (lf 141304358953183) (lf 7010555464011580047382) (lf 141304358953183) (lf 141304358953183))))) (node (node (node (node (lf 9518817198302440800262) (lf 17248952545) (lf 7674728322658879438870) (lf 9518817198302440800262)) (node (lf 8412526040113757855876) (lf 14630469639) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 69823216705591) (lf 1008908577555447866) (lf 69823216705591) (lf 69823216705591)) (node (lf 1859779) (lf 1022424879364341808) (lf 1859779) (lf 1859779))) (node (node (lf 1206988890464952330) (lf 3522861) (lf 7674692299359418548256) (lf 1206988890464952330)) (node (lf 26941055082509) (lf 1008923973201428566) (lf 26941055082509) (lf 26941055082509)) (node (lf 5167996939) (lf 139653412798566) (lf 5167996939) (lf 5167996939)) (node (lf 1941675) (lf 1044959923018727518) (lf 1941675) (lf 1941675))) (node (node (lf 12282175639) (lf 3391845) (lf 8560118003799113007142) (lf 12282175639)) (node (lf 91882494582086001678942224) (lf 1080958476085723180) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 118761551708356) (lf 8486529212276024311894) (lf 118761551708356) (lf 118761551708356)) (node (lf 9445818464106941382832) (lf 7969930265536739541004) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 12819062935) (lf 963865986829303854) (lf 8560226100085774745656) (lf 12819062935)) (node (lf 135802102669463) (lf 119858847760436) (lf 135802102669463) (lf 135802102669463)) (node (lf 9224371956382669815962) (lf 1022425977131155478) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 16577667257) (lf 7674737325460087685134) (lf 16577667257) (lf 16577667257)))) (node (node (node (lf 1155205) (lf 3178765) (lf 8560009910810986151962) (lf 1155205)) (node (lf 127005338427555) (lf 17046757502) (lf 127005338427555) (lf 127005338427555)) (node (lf 5570601027) (lf 14630469708) (lf 5570601027) (lf 5570601027)) (node (lf 9003056068993060733092) (lf 1022425979412856888) (lf 9003056068993060733092) (lf 9003056068993060733092))) (node (node (lf 783705509597364358) (lf 3309881) (lf 8560226086891635212320) (lf 783705509597364358)) (node (lf 130304007577741) (lf 1135026961791287386) (lf 130304007577741) (lf 130304007577741)) (node (lf 100344827885064449117683724) (lf 1035945568885194828) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 7315693645) (lf 6051207673089068548108) (lf 7315693645) (lf 7315693645))) (node (node (lf 5972959257) (lf 3441003) (lf 8560262118987189125158) (lf 5972959257)) (node (lf 3691421747) (lf 8486313017503677579310) (lf 3691421747) (lf 3691421747)) (node (lf 119311441748167) (lf 1022395190134030348) (lf 119311441748167) (lf 119311441748167)) (node (lf 2007251) (lf 7969669057857863204878) (lf 2007251) (lf 2007251))) (node (node (lf 158331889188880) (lf 981883683873701940) (lf 8191291220809935880252) (lf 158331889188880)) (node (lf 11511025036863824265240) (lf 9298140896832749518900) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 12913153249393756520526) (lf 1022413883174158368) (lf 12913153249393756520526) (lf 12913153249393756520526)) (node (lf 1153055660596461752) (lf 7231817313704694988822) (lf 1153055660596461752) (lf 1153055660596461752)))) (node (node (node (lf 335889) (lf 3293461) (lf 1153035864151556122) (lf 335889)) (node (lf 7046832169) (lf 14228185166) (lf 7046832169) (lf 7046832169)) (node (lf 116561454579844) (lf 14363033686) (lf 116561454579844) (lf 116561454579844)) (node (lf 9076870067985174806694) (lf 1044959920737026108) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 10805715085) (lf 3211591) (lf 8560081973902582349860) (lf 10805715085)) (node (lf 61026184060967) (lf 1135032459349426276) (lf 61026184060967) (lf 61026184060967)) (node (lf 53331750412305) (lf 1135026961187029070) (lf 53331750412305) (lf 53331750412305)) (node (lf 7584210991) (lf 7674566187574735667212) (lf 7584210991) (lf 7584210991))) (node (node (lf 1269899) (lf 3449251) (lf 8560136023695180660784) (lf 1269899)) (node (lf 33538930286629) (lf 95662746730542) (lf 33538930286629) (lf 33538930286629)) (node (lf 9076770979996205891734) (lf 140754333827084) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 2072821) (lf 7674584203072756809742) (lf 2072821) (lf 2072821))) (node (node (lf 87650737709102135901454371) (lf 963870384741597238) (lf 7674737355146901635140) (lf 87650737709102135901454371)) (node (lf 94905178124558541550665754) (lf 125356540198966) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 6510338129) (lf 1130506871569350692) (lf 6510338129) (lf 6510338129)) (node (lf 9445872513900345131196) (lf 6493992586751244533782) (lf 9445872513900345131196) (lf 9445872513900345131196)))) (node (node (node (lf 756688309946728580) (lf 3277089) (lf 6789194540624220913696) (lf 756688309946728580)) (node (lf 3959808043) (lf 119860995596378) (lf 3959808043) (lf 3959808043)) (node (lf 1035945575395639430) (lf 125358956118106) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16175145189) (lf 1022435875957178438) (lf 16175145189) (lf 16175145189))) (node (node (lf 14161207443) (lf 3473751) (lf 1153030367264423972) (lf 14161207443)) (node (lf 105015105904807) (lf 102266124582956) (lf 105015105904807) (lf 105015105904807)) (node (lf 1728595) (lf 1144031967324389462) (lf 1728595) (lf 1728595)) (node (lf 62129454063665) (lf 8191147079233580695564) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 10738679948) (lf 3539327) (lf 8191327243009885143088) (lf 10738679948)) (node (lf 1098981675319574692) (lf 8412724199592309817390) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 15101272217) (lf 1130525561790906382) (lf 15101272217) (lf 15101272217)) (node (lf 7986667575) (lf 8191147080333092323342) (lf 7986667575) (lf 7986667575))) (node (node (lf 10773348927599370608674) (lf 1008908580038639674) (lf 1153040265150922822) (lf 10773348927599370608674)) (node (lf 68723570860077) (lf 9371954895824997842998) (lf 68723570860077) (lf 68723570860077)) (node (lf 141302345441489) (lf 1130507971215212582) (lf 141302345441489) (lf 141302345441489)) (node (lf 141304358756543) (lf 7969786155846221561878) (lf 141304358756543) (lf 141304358756543))))) (node (node (node (node (lf 1597573) (lf 3227907) (lf 8191246163922941165590) (lf 1597573)) (node (lf 56628003266595) (lf 15033491552) (lf 56628003266595) (lf 56628003266595)) (node (lf 12819325111) (lf 1135009369000886330) (lf 12819325111) (lf 12819325111)) (node (lf 57731139018789) (lf 1022431476434206768) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 9731940491) (lf 3260721) (lf 1153025968949411872) (lf 9731940491)) (node (lf 90673421238059478307651596) (lf 1035945570965700694) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 14698504387) (lf 119852807864396) (lf 14698504387) (lf 14698504387)) (node (lf 1958059) (lf 140754334580840) (lf 1958059) (lf 1958059))) (node (node (lf 118209782145171) (lf 3539301) (lf 7231979452087373643814) (lf 118209782145171)) (node (lf 132503030849709) (lf 1080958476085739564) (lf 132503030849709) (lf 132503030849709)) (node (lf 134154915848388) (lf 9298167939321234718810) (lf 134154915848388) (lf 134154915848388)) (node (lf 958515) (lf 8560262104693537964044) (lf 958515) (lf 958515))) (node (node (lf 14966841499) (lf 12080685108) (lf 7231979464182001549372) (lf 14966841499)) (node (lf 105015642742935) (lf 131953475846196) (lf 105015642742935) (lf 105015642742935)) (node (lf 8389402701) (lf 1022439171270885398) (lf 8389402701) (lf 8389402701)) (node (lf 16443580633) (lf 8191291195521168441358) (lf 16443580633) (lf 16443580633)))) (node (node (node (lf 122887) (lf 3293453) (lf 6936768489915630878746) (lf 122887)) (node (lf 8486322021408760414342) (lf 117656670355532) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 14161584323) (lf 16107044940) (lf 14161584323) (lf 14161584323)) (node (lf 108203214782563847118798918) (lf 1130517868027969592) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 3288473615) (lf 3473723) (lf 1153040262600785952) (lf 3288473615)) (node (lf 130304812884109) (lf 1026943869269082208) (lf 130304812884109) (lf 130304812884109)) (node (lf 43435743043599) (lf 1026943867054456908) (lf 43435743043599) (lf 43435743043599)) (node (lf 7315497005) (lf 8559964867118130970636) (lf 7315497005) (lf 7315497005))) (node (node (lf 12416458905) (lf 3285391) (lf 6936804530807277813808) (lf 12416458905)) (node (lf 12282405043) (lf 8264979110216524578862) (lf 12282405043) (lf 12282405043)) (node (lf 122610110881943) (lf 1022407284762116108) (lf 122610110881943) (lf 122610110881943)) (node (lf 2023635) (lf 6125012664882062114830) (lf 2023635) (lf 2023635))) (node (node (lf 1297089471455625232) (lf 1026919680013271092) (lf 8560262131081817030716) (lf 1297089471455625232)) (node (lf 12416639157) (lf 9298167918430513791028) (lf 12416639157) (lf 12416639157)) (node (lf 140202833862875) (lf 1022424878290599968) (lf 140202833862875) (lf 140202833862875)) (node (lf 1007707) (lf 6051252714582900473878) (lf 1007707) (lf 1007707)))) (node (node (node (lf 598057) (lf 3227927) (lf 6789140497428692369440) (lf 598057)) (node (lf 12416524455) (lf 119855827861582) (lf 12416524455) (lf 12416524455)) (node (lf 1630279) (lf 15436775526) (lf 1630279) (lf 1630279)) (node (lf 57731273498665) (lf 936853182742134846) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 14027071633) (lf 3490121) (lf 8560118002699601379364) (lf 14027071633)) (node (lf 91277957943850287122169894) (lf 1135039056419192944) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 62127843418129) (lf 1135030259721961550) (lf 62127843418129) (lf 62127843418129)) (node (lf 8523735119) (lf 7674584201973245181964) (lf 8523735119) (lf 8523735119))) (node (node (lf 12550627467) (lf 3391869) (lf 7674728336952530599984) (lf 12550627467)) (node (lf 4094074917) (lf 1008901980485697582) (lf 4094074917) (lf 4094074917)) (node (lf 12691792317210438467608) (lf 1022407284896333838) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 16980549861) (lf 6936723447322287325198) (lf 16980549861) (lf 16980549861))) (node (node (lf 11476983971) (lf 1008906381015384118) (lf 7969930296323065118788) (lf 11476983971)) (node (lf 105016045559987) (lf 139650191573046) (lf 105016045559987) (lf 105016045559987)) (node (lf 53332689952801) (lf 936838889090973732) (lf 53332689952801) (lf 53332689952801)) (node (lf 2089087) (lf 8560027923010472411158) (lf 2089087) (lf 2089087)))) (node (node (node (lf 1812062219) (lf 3195173) (lf 7674638256163890004000) (lf 1812062219)) (node (lf 11611234467) (lf 125358553464839) (lf 11611234467) (lf 11611234467)) (node (lf 7047028807) (lf 139652607492186) (lf 7047028807) (lf 7047028807)) (node (lf 909421) (lf 140754334302278) (lf 909421) (lf 909421))) (node (node (lf 151736094490642) (lf 3227993) (lf 1153035864822644772) (lf 151736094490642)) (node (lf 7010555477762724118670) (lf 117659287601196) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 14430150867) (lf 1144034166347645018) (lf 14430150867) (lf 14430150867)) (node (lf 141303419363537) (lf 7969822179145682452492) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 12617777292) (lf 94566926090284) (lf 1153049059767681072) (lf 12617777292)) (node (lf 34638441930775) (lf 9298194936729743179822) (lf 34638441930775) (lf 34638441930775)) (node (lf 6107521051) (lf 140747018821646) (lf 6107521051) (lf 6107521051)) (node (lf 2023607) (lf 8560117990604973473806) (lf 2023607) (lf 2023607))) (node (node (lf 125905424130211) (lf 1089612) (lf 8191327260602071187536) (lf 125905424130211)) (node (lf 12685107381) (lf 12482871354) (lf 12685107381) (lf 12685107381)) (node (lf 1153045214564909264) (lf 936839988602601510) (lf 1153045214564909264) (lf 1153045214564909264)) (node (lf 9445881521099733975230) (lf 8560117995003019984918) (lf 9445881521099733975230) (lf 9445881521099733975230)))))) (node (node (node (node (node (lf 286727) (lf 141304359002337) (lf 7969840199041750106134) (lf 286727)) (node (lf 125905692598437) (lf 1736837) (lf 1153049061915164752) (lf 125905692598437)) (node (lf 12685058221) (lf 123157785346106) (lf 12685058221) (lf 12685058221)) (node (lf 1153045214162190496) (lf 1044959919260631078) (lf 1153045214162190496) (lf 1153045214162190496))) (node (node (lf 13624254603) (lf 3211559) (lf 6936804522011184791584) (lf 13624254603)) (node (lf 11745452171) (lf 131955623518320) (lf 11745452171) (lf 11745452171)) (node (lf 7047094345) (lf 139653010145376) (lf 7047094345) (lf 7047094345)) (node (lf 909355) (lf 140752723771472) (lf 909355) (lf 909355))) (node (node (lf 1237015) (lf 3277151) (lf 6936768496512700645414) (lf 1237015)) (node (lf 8781505959233624260750) (lf 131952938975276) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 14430134467) (lf 8265123247394833252438) (lf 14430134467) (lf 14430134467)) (node (lf 141303419314353) (lf 7231979437793722482700) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 10805764239) (lf 1035922481221517356) (lf 7674701319752812838968) (lf 10805764239)) (node (lf 105015777091763) (lf 8043600170231632674868) (lf 105015777091763) (lf 105015777091763)) (node (lf 122610245066907) (lf 1022408384944848918) (lf 122610245066907) (lf 122610245066907)) (node (lf 16577781943) (lf 7674701296663068655630) (lf 16577781943) (lf 16577781943)))) (node (node (node (lf 1204363) (lf 3383707) (lf 1153035863883120662) (lf 1204363)) (node (lf 88859811120685952419553286) (lf 16107217008) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 12819292335) (lf 8855446063959214129210) (lf 12819292335) (lf 12819292335)) (node (lf 130307766132901) (lf 1044959919931719728) (lf 130307766132901) (lf 130307766132901))) (node (node (lf 9961448974183116652550) (lf 3473717) (lf 7674737335355692335136) (lf 9961448974183116652550)) (node (lf 103915460059301) (lf 1008926172224684122) (lf 103915460059301) (lf 103915460059301)) (node (lf 42336231399437) (lf 117661971955788) (lf 42336231399437) (lf 42336231399437)) (node (lf 9224444023323630321834) (lf 6789041407241773760524) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 2214797335) (lf 3506535) (lf 8191246172719034187814) (lf 2214797335)) (node (lf 797232803100295312) (lf 8855446056262632734764) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 47834326425623) (lf 8855464099248444571744) (lf 47834326425623) (lf 47834326425623)) (node (lf 811091) (lf 5903633721598635327502) (lf 811091) (lf 811091))) (node (node (lf 855771900466610318) (lf 98965106835508) (lf 1153025970828460092) (lf 855771900466610318)) (node (lf 9076626847213796245654) (lf 1135006070466002996) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 53332690001999) (lf 1022413882771505178) (lf 53332690001999) (lf 53332690001999)) (node (lf 17248755897) (lf 8560289127390813863950) (lf 17248755897) (lf 17248755897)))) (node (node (node (lf 1237127) (lf 3260687) (lf 8560117997202043240474) (lf 1237127)) (node (lf 3288670247) (lf 125353251864652) (lf 3288670247) (lf 3288670247)) (node (lf 1613893) (lf 14630469710) (lf 1613893) (lf 1613893)) (node (lf 128108608413863) (lf 140754334187576) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 3288604689) (lf 3178821) (lf 7010510435711887654948) (lf 3288604689)) (node (lf 8707709974640019669132) (lf 1080987064931844192) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 100949364644900102929465358) (lf 1144046255204073548) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 15906676909) (lf 7674539165976971395084) (lf 15906676909) (lf 15906676909))) (node (node (lf 50031738707979) (lf 3482023) (lf 1153022671488221232) (lf 50031738707979)) (node (lf 12282388643) (lf 119858445107246) (lf 12282388643) (lf 12282388643)) (node (lf 118211661586583) (lf 1022424876948422668) (lf 118211661586583) (lf 118211661586583)) (node (lf 1859795) (lf 6493974567954688507918) (lf 1859795) (lf 1859795))) (node (node (lf 15100813465) (lf 1144013270325116980) (lf 7674737351848366751806) (lf 15100813465)) (node (lf 833265998702641304) (lf 8264979114614571089974) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 140202699612375) (lf 1044959918857977888) (lf 140202699612375) (lf 140202699612375)) (node (lf 2056379) (lf 7231844335302459260950) (lf 2056379) (lf 2056379)))) (node (node (node (lf 1384583) (lf 3195163) (lf 6494001599448057430048) (lf 1384583)) (node (lf 12416589993) (lf 126452897726542) (lf 12416589993) (lf 12416589993)) (node (lf 98531217821732469624815622) (lf 123159664394326) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 13282128667113555558440) (lf 1022431477776384068) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 221203) (lf 3440975) (lf 1153024869706203172) (lf 221203)) (node (lf 105015240155307) (lf 954858790057263148) (lf 105015240155307) (lf 105015240155307)) (node (lf 101553901350691461164236816) (lf 1144040757645852750) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 16175194287) (lf 6789194529629104635916) (lf 16175194287) (lf 16175194287))) (node (node (lf 14698111115) (lf 3539325) (lf 8191246178216592326704) (lf 14698111115)) (node (lf 103915996995749) (lf 1135023666007867438) (lf 103915996995749) (lf 103915996995749)) (node (lf 14564384981) (lf 1022420479036063758) (lf 14564384981) (lf 14564384981)) (node (lf 16443416757) (lf 1153012773601722382) (lf 16443416757) (lf 16443416757))) (node (node (lf 55528894275619) (lf 1135007170716205110) (lf 1153043563551637572) (lf 55528894275619)) (node (lf 9224227824150620029082) (lf 1080963973643878454) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 12986944728738332016672) (lf 140752723410980) (lf 12986944728738332016672) (lf 12986944728738332016672)) (node (lf 14093884496544365527102) (lf 1153012774138593302) (lf 14093884496544365527102) (lf 14093884496544365527102))))) (node (node (node (node (lf 548875) (lf 17249050865) (lf 7674701301061115166742) (lf 548875)) (node (lf 8412490009117514285188) (lf 14362001415) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1135011022429913260) (lf 138550948364346) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 811043) (lf 1022420481317765168) (lf 811043) (lf 811043))) (node (node (lf 13624369291) (lf 3375405) (lf 8560118000500578123808) (lf 13624369291)) (node (lf 1417261) (lf 139652204896382) (lf 1417261) (lf 1417261)) (node (lf 5302231115) (lf 139653278580836) (lf 5302231115) (lf 5302231115)) (node (lf 1941731) (lf 1044959922616074328) (lf 1941731) (lf 1941731))) (node (node (lf 10256777044238889312262) (lf 3490145) (lf 6936804525309719674918) (lf 10256777044238889312262)) (node (lf 62125695672361) (lf 981879282807177260) (lf 62125695672361) (lf 62125695672361)) (node (lf 119311307530437) (lf 8412724221582542372950) (lf 119311307530437) (lf 119311307530437)) (node (lf 9445818464107210014896) (lf 8191237151226128269324) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 14966595727) (lf 11678031918) (lf 7674737348549831868472) (lf 14966595727)) (node (lf 105015777091735) (lf 12080234548) (lf 105015777091735) (lf 105015777091735)) (node (lf 1126021967331868826) (lf 1022418280549646358) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 17249001657) (lf 7674728318260832927758) (lf 17249001657) (lf 17249001657)))) (node (node (node (lf 1597587) (lf 3260681) (lf 1153049058022850582) (lf 1597587)) (node (lf 127005338443943) (lf 16912539772) (lf 127005338443943) (lf 127005338443943)) (node (lf 1144019321196298414) (lf 639052) (lf 1144019321196298414) (lf 1144019321196298414)) (node (lf 130307497435301) (lf 1022420481854636088) (lf 130307497435301) (lf 130307497435301))) (node (node (lf 9961593105863866925062) (lf 3178809) (lf 1153030366995988512) (lf 9961593105863866925062)) (node (lf 97318390243469) (lf 1035947770123173978) (lf 97318390243469) (lf 97318390243469)) (node (lf 5436448781) (lf 131955623329868) (lf 5436448781) (lf 5436448781)) (node (lf 7584194637) (lf 1152999579327774732) (lf 7584194637) (lf 7584194637))) (node (node (lf 466969) (lf 3342697) (lf 8191291208715307974694) (lf 466969)) (node (lf 1080961229026295952) (lf 9372080991117006307372) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 103367511432038939215151126) (lf 9298194966416557129828) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 2023669) (lf 6936651389728249266190) (lf 2023669) (lf 2023669))) (node (node (lf 999903581619536014) (lf 963869285229969460) (lf 8191246184813662093372) (lf 999903581619536014)) (node (lf 31339772813353) (lf 9298122882434240004148) (lf 31339772813353) (lf 31339772813353)) (node (lf 69825364451415) (lf 140754333941786) (lf 69825364451415) (lf 69825364451415)) (node (lf 1153056760913395896) (lf 6493947550754970746902) (lf 1153056760913395896) (lf 1153056760913395896)))) (node (node (node (lf 204807) (lf 3195157) (lf 7969930273233320935450) (lf 204807)) (node (lf 3825541157) (lf 138547391594572) (lf 3825541157) (lf 3825541157)) (node (lf 1459221259681833026) (lf 16107044942) (lf 1459221259681833026) (lf 1459221259681833026)) (node (lf 9076870068535266394278) (lf 1130512370738184252) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 10805715087) (lf 3293509) (lf 7010555471708161441828) (lf 10805715087)) (node (lf 26941189349391) (lf 1035953267547095140) (lf 26941189349391) (lf 26941189349391)) (node (lf 62127843434573) (lf 1135024762163740750) (lf 62127843434573) (lf 62127843434573)) (node (lf 7584211047) (lf 6789122472035066576908) (lf 7584211047) (lf 7584211047))) (node (node (lf 1270064576834265098) (lf 3424627) (lf 7674692308155511570480) (lf 1270064576834265098)) (node (lf 6863008549520194945170) (lf 131953073193006) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 9076798002144061571270) (lf 1022439170599796748) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 8389566565) (lf 7969714093854136991758) (lf 8389566565) (lf 8389566565))) (node (node (lf 1335331) (lf 100064484229174) (lf 1153035866567475262) (lf 1335331)) (node (lf 33539064422427) (lf 117659958689846) (lf 33539064422427) (lf 33539064422427)) (node (lf 1144037465621479638) (lf 1022413883442593828) (lf 1144037465621479638) (lf 1144037465621479638)) (node (lf 141304224719037) (lf 8191075027137100775446) (lf 141304224719037) (lf 141304224719037)))) (node (node (node (lf 1253521) (lf 3178785) (lf 7674593220167616217120) (lf 1253521)) (node (lf 3154485291) (lf 139647037456462) (lf 3154485291) (lf 3154485291)) (node (lf 126457193447558) (lf 138552827412566) (lf 126457193447558) (lf 126457193447558)) (node (lf 15638257893) (lf 140752723673156) (lf 15638257893) (lf 15638257893))) (node (node (lf 5570256915) (lf 3244369) (lf 8560172045895129923620) (lf 5570256915)) (node (lf 105015240155279) (lf 100067101294636) (lf 105015240155279) (lf 105015240155279)) (node (lf 16107839632) (lf 1026938377012543574) (lf 16107839632) (lf 16107839632)) (node (lf 1144046262788341934) (lf 7305703363693911605260) (lf 1144046262788341934) (lf 1144046262788341934))) (node (node (lf 12684845197) (lf 3441023) (lf 8191291214212866113584) (lf 12684845197)) (node (lf 9002857885867424759972) (lf 8265123225404600696878) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 15101272277) (lf 936826794463068174) (lf 15101272277) (lf 15101272277)) (node (lf 8523800631) (lf 7305703364793423233038) (lf 8523800631) (lf 8523800631))) (node (node (lf 10773132750418941878306) (lf 102263507484730) (lf 1153035867104346182) (lf 10773132750418941878306)) (node (lf 1548349) (lf 8486466144289054965814) (lf 1548349) (lf 1548349)) (node (lf 141302345490641) (lf 1022420480646676518) (lf 141302345490641) (lf 141302345490641)) (node (lf 141304358953151) (lf 7231916392896497319958) (lf 141304358953151) (lf 141304358953151))))) (node (node (node (node (lf 1138821) (lf 1157564759124345056) (lf 8560172038198548529174) (lf 1138821)) (node (lf 1368103) (lf 14630838362) (lf 1368103) (lf 1368103)) (node (lf 69823216705583) (lf 1080966172667117626) (lf 69823216705583) (lf 69823216705583)) (node (lf 1859747) (lf 1022425978875985968) (lf 1859747) (lf 1859747))) (node (node (lf 1207006482650996746) (lf 3408175) (lf 7969840204539308245024) (lf 1207006482650996746)) (node (lf 33538393350157) (lf 1008923973335646294) (lf 33538393350157) (lf 33538393350157)) (node (lf 6107553867) (lf 138554572243056) (lf 6107553867) (lf 6107553867)) (node (lf 1958115) (lf 140752723886174) (lf 1958115) (lf 1958115))) (node (node (lf 14429659287) (lf 3424613) (lf 1153022670817132582) (lf 14429659287)) (node (lf 11216124826914795094032) (lf 1135001672419475500) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 134154915848402) (lf 9372081014206750490710) (lf 134154915848402) (lf 134154915848402)) (node (lf 9445818463007429755056) (lf 8191291194421656813580) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 14966546583) (lf 1035923580867362862) (lf 1153035866164822072) (lf 14966546583)) (node (lf 105015642841255) (lf 123157382692916) (lf 105015642841255) (lf 105015642841255)) (node (lf 6510305357) (lf 1130512368188047382) (lf 6510305357) (lf 6510305357)) (node (lf 17248985321) (lf 8560181040999756775438) (lf 17248985321) (lf 17248985321)))) (node (node (node (lf 1351813) (lf 3195149) (lf 8560027925209495666714) (lf 1351813)) (node (lf 127005875364007) (lf 9060335692) (lf 127005875364007) (lf 127005875364007)) (node (lf 5570650179) (lf 15033172044) (lf 5570650179) (lf 5570650179)) (node (lf 9003074083391570215076) (lf 1130512370469748792) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 1187857) (lf 3359035) (lf 1153035864554209312) (lf 1187857)) (node (lf 103915460010125) (lf 1135026961925505114) (lf 103915460010125) (lf 103915460010125)) (node (lf 52232238784583) (lf 1008926169741606988) (lf 52232238784583) (lf 52232238784583)) (node (lf 7315693613) (lf 6493929530858903093260) (lf 7315693613) (lf 7315693613))) (node (node (lf 10805780631) (lf 3457387) (lf 1153040263003439142) (lf 10805780631)) (node (lf 3959857203) (lf 100067235512366) (lf 3959857203) (lf 3959857203)) (node (lf 119311441748119) (lf 1022399588180606988) (lf 119311441748119) (lf 119311441748119)) (node (lf 2007219) (lf 8191029986742780477454) (lf 2007219) (lf 2007219))) (node (node (lf 1297089471455625232) (lf 1008905281503756340) (lf 8560226102284798001212) (lf 1297089471455625232)) (node (lf 1405154423445192728) (lf 9371927873127721943092) (lf 1405154423445192728) (lf 1405154423445192728)) (node (lf 12913288357932669026382) (lf 1022418281220735008) (lf 12913288357932669026382) (lf 12913288357932669026382)) (node (lf 2056315) (lf 7305604289999667413014) (lf 2056315) (lf 2056315)))) (node (node (node (lf 598033) (lf 3326229) (lf 8560262112390119358490) (lf 598033)) (node (lf 7046897705) (lf 117656670355534) (lf 7046897705) (lf 7046897705)) (node (lf 125357547602052) (lf 14631469146) (lf 125357547602052) (lf 125357547602052)) (node (lf 1908841) (lf 1130531062436134972) (lf 1908841) (lf 1908841))) (node (node (lf 11879456909) (lf 3260743) (lf 1153018272636338212) (lf 11879456909)) (node (lf 34637904994319) (lf 1080990363332509798) (lf 34637904994319) (lf 34637904994319)) (node (lf 62127843434513) (lf 1144034160575987790) (lf 62127843434513) (lf 62127843434513)) (node (lf 8523735143) (lf 7969714092754625363980) (lf 8523735143) (lf 8523735143))) (node (node (lf 1532059) (lf 3187075) (lf 1153024870511509552) (lf 1532059)) (node (lf 4094107701) (lf 1008901980485681198) (lf 4094107701) (lf 4094107701)) (node (lf 9076798002144061472918) (lf 1022399588314824718) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 2007269) (lf 8560027918612425900046) (lf 2007269) (lf 2007269))) (node (node (lf 11208532131) (lf 963870384875814966) (lf 8191246189211708604484) (lf 11208532131)) (node (lf 94905178124558541550600218) (lf 126456051843126) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 6510338081) (lf 1022421580024102948) (lf 6510338081) (lf 6510338081)) (node (lf 1153060609606975676) (lf 6789140491931134230550) (lf 1153060609606975676) (lf 1153060609606975676)))) (node (node (node (lf 1138699) (lf 3359011) (lf 6936768493214165762080) (lf 1138699)) (node (lf 3959775267) (lf 119860995612762) (lf 3959775267) (lf 3959775267)) (node (lf 4899528773) (lf 126458467762266) (lf 4899528773) (lf 4899528773)) (node (lf 15638241449) (lf 1022439174492110918) (lf 15638241449) (lf 15638241449))) (node (node (lf 12013756563) (lf 3490135) (lf 7969930278730879074340) (lf 12013756563)) (node (lf 96218744414351) (lf 11543347244) (lf 96218744414351) (lf 96218744414351)) (node (lf 6107619411) (lf 1008926177526284378) (lf 6107619411) (lf 6107619411)) (node (lf 13577312605488510992464) (lf 8560081960708442816524) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 12617777306) (lf 14228168711) (lf 8560262124484747264048) (lf 12617777306)) (node (lf 1098981675520925860) (lf 8486511175887282241582) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 1008925627905638552) (lf 1044959917650018318) (lf 1008925627905638552) (lf 1008925627905638552)) (node (lf 2089207) (lf 8560081961807954444302) (lf 2089207) (lf 2089207))) (node (node (lf 10773348927599370633253) (lf 1008908580172857402) (lf 8560289158177139441734) (lf 10773348927599370633253)) (node (lf 68723570810925) (lf 8486529194683838267446) (lf 68723570810925) (lf 68723570810925)) (node (lf 123709622460577) (lf 1022424878693253158) (lf 123709622460577) (lf 123709622460577)) (node (lf 140203773386943) (lf 1153018271696814102) (lf 140203773386943) (lf 140203773386943))))) (node (node (node (node (lf 1138823) (lf 3260675) (lf 8560181045397803286550) (lf 1138823)) (node (lf 56628540203047) (lf 15301910628) (lf 56628540203047) (lf 56628540203047)) (node (lf 140200551866551) (lf 1135023666813173818) (lf 140200551866551) (lf 140200551866551)) (node (lf 107598678076773038304280644) (lf 936845487771353136) (lf 107598678076773038304280644) (lf 107598678076773038304280644))) (node (node (lf 11610988683) (lf 3309873) (lf 7305793446681575456800) (lf 11610988683)) (node (lf 90673421238057828838834188) (lf 1080981567373705302) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 14698504331) (lf 123151745400908) (lf 14698504331) (lf 14698504331)) (node (lf 1859787) (lf 5534662810227242549260) (lf 1859787) (lf 1859787))) (node (node (lf 14429905047) (lf 3359079) (lf 7674701309857208188966) (lf 14429905047)) (node (lf 132503030849705) (lf 1135001672419491884) (lf 132503030849705) (lf 132503030849705)) (node (lf 1761367) (lf 9371954915616207143002) (lf 1761367) (lf 1761367)) (node (lf 1007735) (lf 1153040261258608652) (lf 1007735) (lf 1007735))) (node (node (lf 12819030159) (lf 12080021511) (lf 7305766440476973973564) (lf 12819030159)) (node (lf 135801968320663) (lf 138550545711156) (lf 135801968320663) (lf 135801968320663)) (node (lf 1826911) (lf 1130525562327777302) (lf 1826911) (lf 1826911)) (node (lf 16443580601) (lf 8560226076996030562318) (lf 16443580601) (lf 16443580601)))) (node (node (node (lf 188423) (lf 3326221) (lf 7674638252865355120666) (lf 188423)) (node (lf 8486322024707362447494) (lf 119855693643852) (lf 8486322024707362447494) (lf 8486322024707362447494)) (node (lf 13624729795) (lf 16912449612) (lf 13624729795) (lf 13624729795)) (node (lf 108203214782563847118798886) (lf 1022439173552586808) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 5435957263) (lf 3522875) (lf 8560289137286418513952) (lf 5435957263)) (node (lf 6936768500368374268044) (lf 1026943869403299936) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 52232104501263) (lf 1135030259721961548) (lf 52232104501263) (lf 52232104501263)) (node (lf 16175177957) (lf 1153003977374351372) (lf 16175177957) (lf 16175177957))) (node (node (lf 14563942553) (lf 3375473) (lf 7231952435987167510576) (lf 14563942553)) (node (lf 12550840499) (lf 11677564974) (lf 12550840499) (lf 12550840499)) (node (lf 135804250415303) (lf 1022408384273760268) (lf 135804250415303) (lf 135804250415303)) (node (lf 2023603) (lf 6493947546356924235790) (lf 2023603) (lf 2023603))) (node (node (lf 1297089471455625232) (lf 1026919677798285319) (lf 1153040264479834172) (lf 1297089471455625232)) (node (lf 12416639145) (lf 9371954894725486215220) (lf 12416639145) (lf 12416639145)) (node (lf 15101321435) (lf 1022425977802244128) (lf 15101321435) (lf 15101321435)) (node (lf 1007675) (lf 6125039690877872898070) (lf 1007675) (lf 1007675)))) (node (node (node (lf 9740205152083657228294) (lf 3277079) (lf 6936714450018637217824) (lf 9740205152083657228294)) (node (lf 15637749927) (lf 123154228576334) (lf 15637749927) (lf 15637749927)) (node (lf 56630687899719) (lf 16107864176) (lf 56630687899719) (lf 56630687899719)) (node (lf 62129454227529) (lf 1022431477373730878) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 14027202705) (lf 3391821) (lf 1153022670682914852) (lf 14027202705)) (node (lf 91277957880799342247591950) (lf 1135039056553410672) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 62128917192777) (lf 1144037459110920270) (lf 62128917192777) (lf 62128917192777)) (node (lf 8523735087) (lf 8560027917512914272268) (lf 8523735087) (lf 8523735087))) (node (node (lf 14698373275) (lf 3416479) (lf 8560172052492199690288) (lf 14698373275)) (node (lf 7852171301) (lf 1035923578652573742) (lf 7852171301) (lf 7852171301)) (node (lf 1549287205854838808) (lf 1022408384407977998) (lf 1549287205854838808) (lf 1549287205854838808)) (node (lf 16980549845) (lf 7305658328797149446158) (lf 16980549845) (lf 16980549845))) (node (node (lf 12013854883) (lf 1008906381149601846) (lf 8191291225207982391364) (lf 12013854883)) (node (lf 105016045559979) (lf 100060793241654) (lf 105016045559979) (lf 105016045559979)) (node (lf 6510288977) (lf 1022431475628900388) (lf 6510288977) (lf 6510288977)) (node (lf 69826975227967) (lf 6494001593950499291158) (lf 69826975227967) (lf 69826975227967)))) (node (node (node (lf 5033385995) (lf 3227941) (lf 7969786161343779700768) (lf 5033385995)) (node (lf 12550774955) (lf 125358553751652) (lf 12550774955) (lf 12550774955)) (node (lf 5436416069) (lf 125359358771296) (lf 5436416069) (lf 5436416069)) (node (lf 893027) (lf 1022435876628267088) (lf 893027) (lf 893027))) (node (node (lf 18522243090) (lf 3277145) (lf 1153040262869221412) (lf 18522243090)) (node (lf 8781505959783715651750) (lf 119858310889516) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 14698586323) (lf 1026943874570682464) (lf 14698586323) (lf 14698586323)) (node (lf 141303419363505) (lf 8560117989505461846028) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 10805797015) (lf 116559776358444) (lf 7010609525898806263864) (lf 10805797015)) (node (lf 31339772698647) (lf 100067638165556) (lf 31339772698647) (lf 31339772698647)) (node (lf 52232909905995) (lf 140754333843470) (lf 52232909905995) (lf 52232909905995)) (node (lf 17114783975) (lf 1153022669206519822) (lf 17114783975) (lf 17114783975))) (node (node (lf 99517413499043) (lf 622599) (lf 8560262142076933308496) (lf 99517413499043)) (node (lf 139100906021045) (lf 12482887738) (lf 139100906021045) (lf 139100906021045)) (node (lf 1013431976446263456) (lf 1022431475763118118) (lf 1013431976446263456) (lf 1013431976446263456)) (node (lf 9445881521099197104318) (lf 1153022669743390742) (lf 9445881521099197104318) (lf 9445881521099197104318)))))) (node (node (node (node (node (lf 548871) (lf 17249067249) (lf 8191201127926667378710) (lf 548871)) (node (lf 125906229469349) (lf 1736711) (lf 1153043564893814872) (lf 125906229469349)) (node (lf 139100905971885) (lf 125356808634426) (lf 139100905971885) (lf 139100905971885)) (node (lf 1859683) (lf 140752723427366) (lf 1859683) (lf 1859683))) (node (node (lf 10403045515) (lf 3227943) (lf 7231952427191074488352) (lf 10403045515)) (node (lf 12550758563) (lf 138552693268604) (lf 12550758563) (lf 12550758563)) (node (lf 7047159881) (lf 126459138850916) (lf 7047159881) (lf 7047159881)) (node (lf 811051) (lf 140751448006736) (lf 811051) (lf 811051))) (node (node (lf 10256632912558071889926) (lf 3318163) (lf 7674638259462424887334) (lf 10256632912558071889926)) (node (lf 1450033) (lf 138550008840236) (lf 1450033) (lf 1450033)) (node (lf 14430134419) (lf 8412697199984778100822) (lf 14430134419) (lf 14430134419)) (node (lf 132506789224625) (lf 7674701295563557027852) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 12819112087) (lf 1080958477495304236) (lf 8560145035292481929272) (lf 12819112087)) (node (lf 101717107957927) (lf 8486322028001467220020) (lf 101717107957927) (lf 101717107957927)) (node (lf 122610245001371) (lf 1130494776001740822) (lf 122610245001371) (lf 122610245001371)) (node (lf 16577650871) (lf 8560145012202737745934) (lf 16577650871) (lf 16577650871)))) (node (node (node (lf 1335435) (lf 3178761) (lf 8560262110191096102934) (lf 1335435)) (node (lf 96218610196643) (lf 16107233392) (lf 96218610196643) (lf 96218610196643)) (node (lf 140200551833775) (lf 9371954898024021098554) (lf 140200551833775) (lf 140200551833775)) (node (lf 134705812644037) (lf 140749300326448) (lf 134705812644037) (lf 134705812644037))) (node (node (lf 9961593089371192508422) (lf 3408183) (lf 7969885240535582031904) (lf 9961593089371192508422)) (node (lf 95119232770189) (lf 1008926172358901850) (lf 95119232770189) (lf 95119232770189)) (node (lf 5167996941) (lf 119860995244108) (lf 5167996941) (lf 5167996941)) (node (lf 1941613) (lf 7305550241306580729868) (lf 1941613) (lf 1941613))) (node (node (lf 3825410071) (lf 3211625) (lf 8560181054193896308774) (lf 3825410071)) (node (lf 1080961229026328744) (lf 8855464070661142249516) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 52232641372183) (lf 9298240000213807661152) (lf 52232641372183) (lf 52232641372183)) (node (lf 811059) (lf 6051207674188580175886) (lf 811059) (lf 811059))) (node (node (lf 999887088542466190) (lf 116560313229364) (lf 1153029269363392572) (lf 999887088542466190)) (node (lf 9076653869361651826838) (lf 1026937275353432116) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 69825498701911) (lf 1022420479841370138) (lf 69825498701911) (lf 69825498701911)) (node (lf 15638143161) (lf 1153043559927758862) (lf 15638143161) (lf 15638143161)))) (node (node (node (lf 1368199) (lf 3293455) (lf 7010609509406131847194) (lf 1368199)) (node (lf 3825541159) (lf 126452763508812) (lf 3825541159) (lf 3825541159)) (node (lf 55530505183301) (lf 15033172046) (lf 55530505183301) (lf 55530505183301)) (node (lf 131407143297191) (lf 1022421581634715708) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 5436088337) (lf 3195205) (lf 1153012775078117412) (lf 5436088337)) (node (lf 8707709976289488437388) (lf 1135030260460388448) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1712209) (lf 139652204838990) (lf 1712209) (lf 1712209)) (node (lf 16980484269) (lf 6051252709085342334988) (lf 16980484269) (lf 16980484269))) (node (node (lf 1270046982567772170) (lf 3506545) (lf 7010609521500759752752) (lf 1270046982567772170)) (node (lf 12282388627) (lf 123156980039726) (lf 12282388627) (lf 12282388627)) (node (lf 135804653068487) (lf 1022425976460066828) (lf 135804653068487) (lf 135804653068487)) (node (lf 1859763) (lf 6789122473134578204686) (lf 1859763) (lf 1859763))) (node (node (lf 15100813457) (lf 1144013270459334708) (lf 1153030369009254462) (lf 15100813457)) (node (lf 1531963) (lf 12214435894) (lf 1531963) (lf 1531963)) (node (lf 14967070935) (lf 140752723378208) (lf 14967070935) (lf 14967070935)) (node (lf 2072701) (lf 7305631311597431685142) (lf 2072701) (lf 2072701)))) (node (node (node (lf 1187973) (lf 3244315) (lf 6789149504627947126816) (lf 1187973)) (node (lf 15637815465) (lf 131950455947342) (lf 15637815465) (lf 15637815465)) (node (lf 98531217821735768226848774) (lf 125358687682646) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 13282160193960348811304) (lf 1022435875822960708) (lf 13282160193960348811304) (lf 13282160193960348811304))) (node (node (lf 417811) (lf 3457359) (lf 7674701308757696561188) (lf 417811)) (node (lf 97318524510351) (lf 98967589650476) (lf 97318524510351) (lf 97318524510351)) (node (lf 132506252353681) (lf 1144046255204073550) (lf 132506252353681) (lf 132506252353681)) (node (lf 17114718439) (lf 6936768482219049484300) (lf 17114718439) (lf 17114718439))) (node (node (lf 14698373275) (lf 3359103) (lf 8560181059691454447664) (lf 14698373275)) (node (lf 103916265447589) (lf 1144030865262624814) (lf 103916265447589) (lf 103916265447589)) (node (lf 15101272279) (lf 1022424877082640398) (lf 15101272279) (lf 15101272279)) (node (lf 2023543) (lf 6789194530728616263694) (lf 2023543) (lf 2023543))) (node (node (lf 29140078370853) (lf 1144014369970962486) (lf 7969930297422576746566) (lf 29140078370853)) (node (lf 9224227824150619963546) (lf 1135007169977630774) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 123710025179345) (lf 140754334023716) (lf 123710025179345) (lf 123710025179345)) (node (lf 115457101795695841518534718) (lf 6789194535126662774806) (lf 115457101795695841518534718) (lf 115457101795695841518534718))))) (node (node (node (node (lf 286739) (lf 17249050849) (lf 8560145016600784257046) (lf 286739)) (node (lf 8412526037914533249156) (lf 14362402902) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1564735) (lf 139650460008506) (lf 1564735) (lf 1564735)) (node (lf 1876195) (lf 1130506872374657072) (lf 1876195) (lf 1876195))) (node (node (lf 7453250302387237781643) (lf 3440941) (lf 1153022670414479392) (lf 7453250302387237781643)) (node (lf 26941055131685) (lf 981902375437156438) (lf 26941055131685) (lf 26941055131685)) (node (lf 5167996995) (lf 131956831289446) (lf 5167996995) (lf 5167996995)) (node (lf 2056429) (lf 140752723837016) (lf 2056429) (lf 2056429))) (node (node (lf 10256777044238822162438) (lf 3514795) (lf 7010591501604692099110) (lf 10256777044238822162438)) (node (lf 62125695672337) (lf 1008900880974053420) (lf 62125695672337) (lf 62125695672337)) (node (lf 134704738771141) (lf 9298167937122211463254) (lf 134704738771141) (lf 134704738771141)) (node (lf 8892402629997261095088) (lf 1153029266142167052) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 14966841505) (lf 11678048302) (lf 8191246182614638837816) (lf 14966841505)) (node (lf 135802505339063) (lf 14228553780) (lf 135802505339063) (lf 135802505339063)) (node (lf 1126021967331803290) (lf 1022420479572934678) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 16577798361) (lf 8191237152325639897102) (lf 16577798361) (lf 16577798361)))) (node (node (node (lf 1597603) (lf 3293449) (lf 6493974574551758274586) (lf 1597603)) (node (lf 127005875314855) (lf 17046741118) (lf 127005875314855) (lf 127005875314855)) (node (lf 1597507) (lf 1736780) (lf 1597507) (lf 1597507)) (node (lf 9003074085041039229124) (lf 1022421581366280248) (lf 9003074085041039229124) (lf 9003074085041039229124))) (node (node (lf 11745239183) (lf 3227961) (lf 7969930276531855818784) (lf 11745239183)) (node (lf 103915728511117) (lf 1080983766262743130) (lf 103915728511117) (lf 103915728511117)) (node (lf 5167947789) (lf 138552693194828) (lf 5167947789) (lf 5167947789)) (node (lf 7584194605) (lf 5682272791614206427148) (lf 7584194605) (lf 7584194605))) (node (node (lf 729113) (lf 3359083) (lf 8560226090190170095654) (lf 729113)) (node (lf 1080961228892078224) (lf 98967723868206) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 103367511432038389123694614) (lf 124805710831654) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 2056437) (lf 7305586271203111387150) (lf 2056437) (lf 2056437))) (node (node (lf 999903581216882830) (lf 963869285364187188) (lf 1153030368875036732) (lf 999903581216882830)) (node (lf 31339772813337) (lf 9371909858729212428340) (lf 31339772813337) (lf 31339772813337)) (node (lf 69825364451407) (lf 1022407286104293408) (lf 69825364451407) (lf 69825364451407)) (node (lf 1108019664322756792) (lf 6789095455934860443670) (lf 1108019664322756792) (lf 1108019664322756792)))) (node (node (node (lf 598023) (lf 3227925) (lf 8191291202118238208026) (lf 598023)) (node (lf 7046766629) (lf 138547525812300) (lf 7046766629) (lf 7046766629)) (node (lf 1459221259950293061) (lf 16912449614) (lf 1459221259950293061) (lf 1459221259950293061)) (node (lf 8781695141208057757862) (lf 1022431477239513148) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 11879456911) (lf 3342661) (lf 7674638258362913259556) (lf 11879456911)) (node (lf 34637904994343) (lf 1035953267681312868) (lf 34637904994343) (lf 34637904994343)) (node (lf 62127843434569) (lf 1144031961552699470) (lf 62127843434569) (lf 62127843434569)) (node (lf 8523751535) (lf 7231844329804901122060) (lf 8523751535) (lf 8523751535))) (node (node (lf 10404369013426299748362) (lf 3473779) (lf 7969840213335401267248) (lf 10404369013426299748362)) (node (lf 1482805) (lf 138550143057966) (lf 1482805) (lf 1482805)) (node (lf 8191327264458147414166) (lf 1044959917515800588) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 8389566517) (lf 8560009904213916385294) (lf 8389566517) (lf 8389566517))) (node (node (lf 2617548835) (lf 100064484245558) (lf 1153040264614051902) (lf 2617548835)) (node (lf 34638576050203) (lf 119858981978166) (lf 34638576050203) (lf 34638576050203)) (node (lf 1843297) (lf 1022418281489170468) (lf 1843297) (lf 1843297)) (node (lf 141304224653501) (lf 8560009908611962896406) (lf 141304224653501) (lf 141304224653501)))) (node (node (node (lf 1384593) (lf 3211553) (lf 7969741125347505913888) (lf 1384593)) (node (lf 3959791659) (lf 117661972340822) (lf 3959791659) (lf 3959791659)) (node (lf 1035945575395639430) (lf 139652339056726) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16175145191) (lf 140754334285892) (lf 16175145191) (lf 16175145191))) (node (node (lf 10403111059) (lf 3260753) (lf 7674737337554715590692) (lf 10403111059)) (node (lf 131404458762415) (lf 819749695282135084) (lf 131404458762415) (lf 131404458762415)) (node (lf 131956429430928) (lf 1035945576267300950) (lf 131956429430928) (lf 131956429430928)) (node (lf 1974385) (lf 7674638245168773726220) (lf 1974385) (lf 1974385))) (node (node (lf 12684894349) (lf 3473791) (lf 8560226095687728234544) (lf 12684894349)) (node (lf 1098981675520925874) (lf 8486484154289517969454) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 123709622493337) (lf 1022431474152505358) (lf 123709622493337) (lf 123709622493337)) (node (lf 7986798679) (lf 7674638246268285353998) (lf 7986798679) (lf 7986798679))) (node (node (lf 10773348923201055662114) (lf 102263641718842) (lf 8191327255104513048646) (lf 10773348923201055662114)) (node (lf 33539064504365) (lf 8412724203990356328502) (lf 33539064504365) (lf 33539064504365)) (node (lf 123710025113761) (lf 1130506871703568422) (lf 123710025113761) (lf 123710025113761)) (node (lf 141304358887647) (lf 7305703369191469744150) (lf 141304358887647) (lf 141304358887647))))) (node (node (node (node (lf 1204357) (lf 3162371) (lf 7674737329858134196246) (lf 1204357)) (node (lf 56628540153895) (lf 15033475168) (lf 56628540153895) (lf 56628540153895)) (node (lf 69823216672815) (lf 1008908577555464250) (lf 69823216672815) (lf 69823216672815)) (node (lf 1876069) (lf 1130512369932877872) (lf 1876069) (lf 1876069))) (node (node (lf 9887797121270329483274) (lf 3457327) (lf 1153024869437767712) (lf 9887797121270329483274)) (node (lf 33538124849165) (lf 1026938371710943318) (lf 33538124849165) (lf 33538124849165)) (node (lf 6107521091) (lf 139654083887216) (lf 6107521091) (lf 6107521091)) (node (lf 2056431) (lf 140754334498910) (lf 2056431) (lf 2056431))) (node (node (lf 12282159251) (lf 3457381) (lf 7010609516003201613862) (lf 12282159251)) (node (lf 97318524526761) (lf 1144008871808434220) (lf 97318524526761) (lf 97318524526761)) (node (lf 1098997070630109380) (lf 8412724223781565628506) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 974965) (lf 8560226075896518934540) (lf 974965) (lf 974965))) (node (node (lf 12819062927) (lf 1135002772669693998) (lf 8560289150480558047288) (lf 12819062927)) (node (lf 105015642841239) (lf 125356405981236) (lf 105015642841239) (lf 105015642841239)) (node (lf 8389402715) (lf 1022431474689376278) (lf 8389402715) (lf 8389402715)) (node (lf 17248985305) (lf 1153030365788028942) (lf 17248985305) (lf 17248985305)))) (node (node (node (lf 1613957) (lf 3244301) (lf 8560036932408750424090) (lf 1613957)) (node (lf 6715398561535624495238) (lf 14228168780) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 13356277955) (lf 15301640268) (lf 13356277955) (lf 13356277955)) (node (lf 1892455) (lf 936849884207251512) (lf 1892455) (lf 1892455))) (node (node (lf 1140973581) (lf 3391803) (lf 8191327234213792120864) (lf 1140973581)) (node (lf 130304812884133) (lf 1144034161046044762) (lf 130304812884133) (lf 130304812884133)) (node (lf 44535523106831) (lf 1026940568519524428) (lf 44535523106831) (lf 44535523106831)) (node (lf 8389501005) (lf 6789077436038792790028) (lf 8389501005) (lf 8389501005))) (node (node (lf 12416393367) (lf 3506539) (lf 1153043561538371622) (lf 12416393367)) (node (lf 3557187619) (lf 8264961095818015064110) (lf 3557187619) (lf 3557187619)) (node (lf 122610110881991) (lf 1022401787203895308) (lf 122610110881991) (lf 122610110881991)) (node (lf 2056439) (lf 8559964868217642598414) (lf 2056439) (lf 2056439))) (node (node (lf 158336117121048) (lf 1008905279020367879) (lf 1153035866433257532) (lf 158336117121048)) (node (lf 1405154423310975000) (lf 8412724202890844700724) (lf 1405154423310975000) (lf 1405154423310975000)) (node (lf 12913288357932668993614) (lf 1022420480244023328) (lf 12913288357932668993614) (lf 12913288357932668993614)) (node (lf 1024123) (lf 7674539171474529533974) (lf 1024123) (lf 1024123)))) (node (node (node (lf 335897) (lf 3162391) (lf 1153049058291286042) (lf 335897)) (node (lf 11342766245) (lf 117656804573262) (lf 11342766245) (lf 11342766245)) (node (lf 1026937276495052932) (lf 15034122336) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 62129454243941) (lf 140754334220348) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 14026940557) (lf 3293511) (lf 6936804524210208047140) (lf 14026940557)) (node (lf 34637770743823) (lf 1135033558995271782) (lf 34637770743823) (lf 34637770743823)) (node (lf 62127843418185) (lf 1026943867054456910) (lf 62127843418185) (lf 62127843418185)) (node (lf 7449927759) (lf 8560009903114404757516) (lf 7449927759) (lf 7449927759))) (node (node (lf 1794203) (lf 3219847) (lf 7674701315354766327856) (lf 1794203)) (node (lf 3825639461) (lf 963865983540903982) (lf 3825639461) (lf 3825639461)) (node (lf 9076798001593970114710) (lf 1130485979371716622) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2007253) (lf 1153011674090078222) (lf 2007253) (lf 2007253))) (node (node (lf 11476967587) (lf 981884783251111990) (lf 8560181070686570725444) (lf 11476967587)) (node (lf 94905178115550791936065562) (lf 131953610063926) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 53332690018385) (lf 1022424878559035428) (lf 53332690018385) (lf 53332690018385)) (node (lf 1153060609606910140) (lf 6936714444521079078934) (lf 1153060609606910140) (lf 1153060609606910140)))) (node (node (node (lf 1006739467) (lf 3522851) (lf 7231916398394055458848) (lf 1006739467)) (node (lf 3959775243) (lf 123159530496096) (lf 3959775243) (lf 3959775243)) (node (lf 5436416071) (lf 131956025983066) (lf 5436416071) (lf 5436416071)) (node (lf 16175145129) (lf 1044959921408114758) (lf 16175145129) (lf 16175145129))) (node (node (lf 14161240211) (lf 3178841) (lf 8191291207615796346916) (lf 14161240211)) (node (lf 105015105872015) (lf 11543363628) (lf 105015105872015) (lf 105015105872015)) (node (lf 5839151123) (lf 1026940576035799130) (lf 5839151123) (lf 5839151123)) (node (lf 13577312605488510992432) (lf 1153018271025725452) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 103364831690892) (lf 11543814188) (lf 1153040263674527792) (lf 103364831690892)) (node (lf 1499191) (lf 8855446057362144362542) (lf 1499191) (lf 1499191)) (node (lf 1794139) (lf 140747018625038) (lf 1794139) (lf 1794139)) (node (lf 2023655) (lf 1153018271159943182) (lf 2023655) (lf 2023655))) (node (node (lf 95119098552483) (lf 1080966174076698682) (lf 1153043563685855302) (lf 95119098552483)) (node (lf 1423171021246464044) (lf 8855464076158700388406) (lf 1423171021246464044) (lf 1423171021246464044)) (node (lf 141302345441441) (lf 1022425978204897318) (lf 141302345441441) (lf 141302345441441)) (node (lf 9445881521099734106334) (lf 6936804516513626652694) (lf 9445881521099734106334) (lf 9445881521099734106334))))) (node (node (node (node (lf 1204359) (lf 3416479) (lf 7969930271034297679894) (lf 1204359)) (node (lf 88858040197222780681601030) (lf 15301927012) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 12819325103) (lf 9298122885732774887482) (lf 12819325103) (lf 12819325103)) (node (lf 107598678076773038304280612) (lf 1022435874480783408) (lf 107598678076773038304280612) (lf 107598678076773038304280612))) (node (node (lf 11611021453) (lf 3326257) (lf 7674728328156437577760) (lf 11611021453)) (node (lf 97318390292645) (lf 1135024762902249558) (lf 97318390292645) (lf 97318390292645)) (node (lf 119860392116362) (lf 125351037091916) (lf 119860392116362) (lf 119860392116362)) (node (lf 1859755) (lf 5903597691702104670220) (lf 1859755) (lf 1859755))) (node (node (lf 7896026202252887867526) (lf 3408231) (lf 8560145025396877279270) (lf 7896026202252887867526)) (node (lf 132503030849681) (lf 8265105209906579554348) (lf 132503030849681) (lf 132503030849681)) (node (lf 52232775721031) (lf 8486529214475047567450) (lf 52232775721031) (lf 52232775721031)) (node (lf 974947) (lf 1153043559793541132) (lf 974947) (lf 974947))) (node (node (lf 14966513807) (lf 12080701492) (lf 7674701321951836094524) (lf 14966513807)) (node (lf 7010591510958326464662) (lf 139650057355316) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 53332690034775) (lf 1044959918186889238) (lf 53332690034775) (lf 53332690034775)) (node (lf 16443449529) (lf 1153035863346249742) (lf 16443449529) (lf 16443449529)))) (node (node (node (lf 319495) (lf 3162383) (lf 8560081968405024210970) (lf 319495)) (node (lf 8486322024707295297670) (lf 119855827861580) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 14161600707) (lf 17046683724) (lf 14161600707) (lf 14161600707)) (node (lf 108203214782563297027211302) (lf 1130525564609478712) (lf 108203214782563297027211302) (lf 108203214782563297027211302))) (node (node (lf 2214731789) (lf 3309885) (lf 1153043561135718432) (lf 2214731789)) (node (lf 8707709976289488486564) (lf 1035951068523839584) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 61029271330831) (lf 1144037459110920268) (lf 61029271330831) (lf 61029271330831)) (node (lf 16980517101) (lf 6125012663782550487052) (lf 16980517101) (lf 16980517101))) (node (node (lf 14564139161) (lf 3408241) (lf 7674674293757002055728) (lf 14564139161)) (node (lf 12148170915) (lf 11677581358) (lf 12148170915) (lf 12148170915)) (node (lf 119311441649815) (lf 1022413881831981068) (lf 119311441649815) (lf 119311441649815)) (node (lf 2056419) (lf 6789095451536813932558) (lf 2056419) (lf 2056419))) (node (node (lf 1319065) (lf 1035926879402246196) (lf 1153043563014766652) (lf 1319065)) (node (lf 12416639129) (lf 8486529193584326639668) (lf 12416639129) (lf 12416639129)) (node (lf 140202833862871) (lf 1022431475360464928) (lf 140202833862871) (lf 140202833862871)) (node (lf 2072827) (lf 6493974572352735019030) (lf 2072827) (lf 2072827)))) (node (node (node (lf 1106053) (lf 3293463) (lf 7231862355198526914592) (lf 1106053)) (node (lf 11879653541) (lf 123154362794062) (lf 11879653541) (lf 11879653541)) (node (lf 56630687948871) (lf 16913170556) (lf 56630687948871) (lf 56630687948871)) (node (lf 62129454227497) (lf 1044959920871243838) (lf 62129454227497) (lf 62129454227497))) (node (node (lf 7674638256168252850316) (lf 3457357) (lf 7010609514903689986084) (lf 7674638256168252850316)) (node (lf 91277957943850287122169870) (lf 1144052852877934716) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 62128917192721) (lf 1135032458745249870) (lf 62128917192721) (lf 62128917192721)) (node (lf 7449731119) (lf 1153011673955860492) (lf 7449731119) (lf 7449731119))) (node (node (lf 12550627475) (lf 3441021) (lf 1153029268558086192) (lf 12550627475)) (node (lf 93091568025198314593337380) (lf 1135002771931119662) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 12691792317210438467608) (lf 1130494775464869902) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 16980549813) (lf 7674593210272011567118) (lf 16980549813) (lf 16980549813))) (node (node (lf 12013887651) (lf 1026920779524898870) (lf 8560226106682844512324) (lf 12013887651)) (node (lf 105016045559963) (lf 981884780365316150) (lf 105016045559963) (lf 105016045559963)) (node (lf 6510288929) (lf 1022435873675477028) (lf 6510288929) (lf 6510288929)) (node (lf 14093884496544902529118) (lf 7305658333195195957270) (lf 14093884496544902529118) (lf 14093884496544902529118)))) (node (node (node (lf 9597722763) (lf 3260709) (lf 8191147090228696973344) (lf 9597722763)) (node (lf 11611234443) (lf 126458065363046) (lf 11611234443) (lf 11611234443)) (node (lf 5973286981) (lf 126458870415456) (lf 5973286981) (lf 5973286981)) (node (lf 893003) (lf 1022439175163199568) (lf 893003) (lf 893003))) (node (node (lf 151736094490642) (lf 3342681) (lf 1153043561404153892) (lf 151736094490642)) (node (lf 8781442908838841073806) (lf 123156845821996) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 14295916739) (lf 1080987070099226720) (lf 14295916739) (lf 14295916739)) (node (lf 141303419347153) (lf 7010609501709550452748) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 10805797007) (lf 963864887183458348) (lf 7674692312553558081592) (lf 10805797007)) (node (lf 34638307581975) (lf 819754093328646196) (lf 34638307581975) (lf 34638307581975)) (node (lf 50033349713947) (lf 1022401787874983958) (lf 50033349713947) (lf 50033349713947)) (node (lf 17114783959) (lf 7010609502809062080526) (lf 17114783959) (lf 17114783959))) (node (node (lf 125905692565667) (lf 1105996) (lf 1153040265822011472) (lf 125905692565667)) (node (lf 12685107373) (lf 14228602938) (lf 12685107373) (lf 12685107373)) (node (lf 1153045214564909216) (lf 1022435873809694758) (lf 1153045214564909216) (lf 1153045214564909216)) (node (lf 9408965512754617893054) (lf 7010609507207108591638) (lf 9408965512754617893054) (lf 9408965512754617893054)))))))
set_option maxRecDepth 524288 in
private def p40292 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4d629add25910514d6611e8df2914f48c445353578f86139c65d85991a2d21ee43d87a7268a322c3e187410e5e145467b482d905a03f449d8850a54711e42b0805d254623f267bccf70b3232aa9a9d35310554d5647d935392a223b2554c32300e529167448037006639bc6a984ab148921ee9a28c8b0e6e1a5c39786ef0e1a1c2c3d4826501ba04fc74d8aa9051a0aac6f3824f26a619a4493895710f607bc0e78e09143a49a29a9c47b090239ec737804926a300dc0394aa984ca1f142068325069e0d9c6f3824f155228749a7c6a10d2e49a4039934d80860c12554c2c90f860bb41748d7d1c12073c9a681f11aa621ec019816f12ae01cc6e4886f1552165c05c812b03694d3601d8077016e02940f8884310fb254443e53458e7e1a5c3e2872f0ce64d143868631055610329a5c0d100e54d264b7932726294d1e09f8072999b16bc66653458e7e1cdc3ac86730f560d9c318521f8f7e487a9a1c503087e11aa28dc24b03d9144e28987330a354c7e3e1858f0b1a1a6498f5341a62e1644352850b0a1209fc13d8030a67f10fc21b8510a67b0554915c3ff24554bae3e086eb25d54cee3e0877d0dce1fe299cc7bd08262432957c7c3255d09d6137827503d94cde3df92ae91e3254c47853358da2133434488e309814cce48788e8a1ff479430d90fea6631b3c2d6876b25c54cbe09f8265265b0374039532b918622f2994c8ab264f2514491532582ae06a2959c7bd08264aca4b3c967116a1f863dc87e10e460f42991d24712b14c8637b830705f94c7e39d87fea63b1a3c345842924214c6e22f8e7891c325a447052b78c164ada774c2971dd14c663b486d50fbd4c5e34e87450b214c5622f863aa6271f1490c83e924360d241a592dc90c72554431531190e64c3e951805ca4331f14351828705124862498c871115f254445748e39262257447148b3920e22ca296c4f50a59044e0898072a61b1b3c3ef530b926a1a22984c6e30fed4c1e3bf87f6a5b71f143a4834906964b6c2c9495b8f8a256c2c653058f8a05742c7858d0d46256e3a483ea903f207c4ad5303899a1be2980c3432579209641289590f954bfe0aa92f88fcb1ee43f252fd8eba1f5297dc6db0fc948ee3e2923a8ffb1b8c3fe490d8eda1f8a411c82312194be63e2834308360f9297bc4ff0a0200c2195c7c508461ffa193c32b00de0c9a97ac7c502ce4b4a979c787023a0ea22aac2270609153e2aa873b0a9d4bc636e87b90eda105c3f052ef912a4bb63dc87690daa1f8231fc60b0c7d4bae21087f8a5d3109c3fc52e784ba095c31852e58c22185411c52e3a44e1f7a497c825125e1a22970c68912b225a449752df8ade01ca965c7c5259524064ae8900a5bb127496dc49b0061100620086c7057d4b6632b863ca5af4aec4b652d58c26185401852d38a06171c2c952d18ed616c43ef48df928a237a967c95b12ba24fa966d22112794b2e20187d8a5931b3c963c7b90fc14b16307875b0d8618c2961c7c525594b060ee8343047d4af63c3811d0745225695589669043182c45b88bb103e208444a891f126a0b8495e863ea57f1d242ab52bd89761a2295dc95312414ae61ff83e2a44b489434452b788be18fa479c923128a23ca95ac0d506594ace19c83d0a563140c3c385c7023a155a3efc7b90fbd4abe3ae87d0a55b05541f552ab92d2256244bc945112d4aa611b86e904754a9e02382370dd24952952c3b500ba22c4951c93b10594a861a3874b01e60e8a94fc43708d94a7601a825703aa083a1bac38d07890dae1b5873506e94a6e426929992ae21ba0a6c5030b19052e0a6800902954a5e05f81b2a52b0cf41f1529386760e8a90ac78524294a4639e87490a994a3e29885390e954a36946907304aa4202946c25104a64232945d28b21721214857528b890e120c85952898c8a151a943c76306dd4a160ea820ca5071d641b7462786de1d943138456a4f3012493c52818bce13aa93fc60f0c26115293ec25904ae0afa93ad275214211f4859527ba4f611dc23a909ea4f7429423e909ca4f310f4235527783b60a2a93ac4850902427a939c7c504fa1a92938c13f24d149be122825320e149b601982b90141151e0238546a4d7094c1279058a4d3011c12d8072a4cf09441d84547847600bc23745438a8e150c3a55265809201ca931c66d041d430686086f321694986157832ea4bf0f1492ec75906e5496e0b78372a4b3255c43d524d808e493292ac25724a9495e1e18673172d495602381d50475494e85987a32169494612b825d21b5493e023825b249b08ec00c8072a4970034000805d08c2209c468c95511a149260e185c30bfd0596036857482c305840b28030a48f25a445a52458f720ce43b683d924661f82921c11d035d485e90b859287ab1ee420a86dd04e61f9491983d4a45b18243a886b52459490608e8550a47f0cf41b9523d8c1e18ba91dc3e507ce1cd434987d8a473216c4a88842a46f1e1c3a552358e9e1ae41fa87caa46725ac918c95d116d48be19a83d0a45b07ac310522b84fa0f9a914c7b90dba09b43f092278d1225ac912c95d1261488e21b87550eae115a910c96912cd487e3ae87d8a43b208c4b8521b8b221d241f452198b22485e284850b0061485630886e9046a194a909c43d08e548463c087fea41f1694246845f098148360368071065d) (ReplayFast.packedGroup 6 0x16bc5484cd5808e010c0228d5f1b0e37e47018527097a295a666cccd0d2e010c350804705fe011439b8743074a39147158da11afa3824668c37d05a2262a667c0e3021133363e187c100e615ac664c5cd1d2e1f046648997932e167c2d085a3199d265e4cb8cdd0b563442664c7c30f82332468e8cd10b623412664c7c30f82291454ccd0b0b4a3352522c5a70b5233224fccc71132f16b463246038afa19bc33b865510f61f0c3e087b50e861cdc35086970e5e180c3888a450f5a27e44cb8ccb15321cdc39787ad0f861f049ae87c3195f33e46808595195d2a6639b872f0f5a332c6f787c10f8a333403980d11a562a642164ccd8ad6343a54cc59d0e861d0439b8ccd023a155c1d28a9908d934ae2ce87370e5e1eb46f787410d421a5c17f8425047600bc666846d0aae064c2b287c31b5a15e467c4d0f827a343a68dc315076a22bc44c4d0f9a1e17546e44d0f8f861f046958d1b0b5a343a41ad2991069332e2b989e589ce01ca4cbc609008a010c0238ab515be2b5c17f83a519961b543b4899713ca2b1c10e85a31ba618f26f7c7370e5e1eb473089f98f821d0c39b87c5081e27e46f7807302720e8c6834def881e1a8434b9256948b1a5c30187110afa19dc3508a45081e27e46f783bf00e6495e06883010f821f146068e4d993210545a74def8f821f14683cd17193127e620787c10e861cdc3e28045008e2b7c4fc83a908262792454c953115129162be87a70c0619dc9a28def024204ec09b83bf24ae29146838e611d2e066c72653458d2e180c38887c309ce31e464185951879495e3a087370b3a15446664e9b8ea239564a9894d929a1caa726c2c91cc20bdc6e48e2b1d2235f46d680c5007601ec2ef81b5014a37ce4368d2392aa20fa68ac1b511f634364a888709a0f1d0439b86a10d2e0bfc17e81a30aa23a5c666c7c30f8233346918ce90b563452522c7c10f8a37ca301c57d0cde195443d87370e5e1c1c52287ad1a1a341c09d8137077e180a6f9c42d1cc1180e3e28d170c06324268bcc0d08262f62301c6090f6a1d0439b8d170c0631b268bc7690daa154c68b85509ba74b5c3f34d178b3a116c3f392d70c75180e3b486d50c061f9c4b7894512464c5462746038b3a169c2d8860319b5341e33b866f0e6e1cbc3d68d0d0caa18243e187b50e82341c18f934f00e64994207804515ae154c36a8769199a345c54f4d078cee19bc39b872f0f5a34343e28dd3077630345168d0719222f6420a93589ba7374c6f7ca2d00e5374e30b87c50646084c60687c5081a2c1c5ce83ef03d6374a479c76f0a5623cc31d4a45948a34363e08c98953300bc11c4a458afa1e9c383866f0cee195443d86170c121f0c3778a450b9e15cc2b3856d199a31b4686876b0f6a1f1402389f915ae2a6436a8d178fce4d245344d0d80e602d406a80cf08b23a246a98d7d1cde12b403b847d09ca0254475c8eb19fb255c41a4ccd99fa16b46664cfd9a1216c46694a458f86291468d8ab519f92916641857d0cde1f1439b87430f6a21ec30486550f4e291467e4d0780e60c7c5a74cfd8afa1c1c33b8cf71d1217846e44cf7827a2aee06c807295331d0c39b840f08260e845ec4a458b46011402389f915ae0e9436a876913ca29a420987e712de25144919315153e1594545457d90f61cfc39b86970e5e1c3438587ab1532099406e857d157601cc93480490c9a291456b4ccb8ada2a2a2bec57d157700d401b8e9b1bce186c737457d8e9a1ac406e872f0e6e1eac54c86090af9291674d8e090c7239ea2bec6970e7e1cdc934864d04ca01cc02487c30f821ed43e28a3313d6285451186d50ed2291418d934f12f2103c13783f3199610341dd89cb067215f49594a458f8228cc3b486d50f8628543e289eb0f6a263c20a8273148a0eec4cf83f1066a0f442bec8bb117222f44a28953118624d44a689730d121cac2be87e6948b1f0451987c513d6263c20a842d139608746f9487b8e7e1cdc34b87c50e5e21ec5228abb0ce61c34385862f0f5618c413280dd006e01cc93480490c9a28b44f58a2319960fcc1f889790412267a665ce551bde18e47264abb8d2e2aec66582650cee1c32665ca4510f633f464587c51cae332c1918cf699fb291443d86a10d2e1f143888c8b1cae332c06b82c319ef301c1f98b009997287450f80729957036c0394abb90f6395c6558abb07e2322a655c7c5180d2aee3a1872f06de2e5a522c87b0e861f143978a990ce6395c5228e4506de0d545cb4a458ce6322c3398a4495331cdc39787a9027e1eaa522d25707e2301a43dc7370e5e21ec3d68a99148a04f46e44a4595321cbc39b887b0f5619dc3d693451916372455d86970e223a2452280d900e649940218e7b1afa12dc5304a998e5e1cdc43d87ab0cde19dc3d6934519161a5c9af8d0719ee1c44744935719962a642b38cfc95332914655807324ca2b3c54c8e7b08be2982655c0d51aa63a242568caa99971cdc39787ad0f861f042b685651a2e34342d68ccaa6af17847444cf78cee2aee3e18cf70ada4d842cb935715754d8668b859b196d341e9af872f0e6e21ec3d5866f0f5a4d1403185730ad604e46d087c30f8217342388e971cf62af42938d0699fb178467e535fa68a1f04646535d8aca332e2e68e96957b16b42d78cca95772aec55e8072a6b308743e087c5085a)) (q (ReplayFast.packedGroup 6 0x36865178775261224d62e185c9142e165c5084821806a266c3ac8da08d4300dc317805f003201ac49a82371c46208435087db00d20d3c03583c500be006411b8035085a26344f489c91442105410e8dee8d431a8450e4defa21e0d5c86246a193922634510821d00be01ac00c8237006a1a844bb81eb218d20862be8821145e1dd4984818f11d9208602f806b003224d411b8e23145200dc317857d1bde28bc3db877511da103c50e898d13d227245108a010d620fc41398e350db21dc410e88209c6b09cc9174def8afa28bc3ba88ed006637bc1ef81729c4719bc3bb887a9c2f0a843524935806e18bc49a8a1c9bcf380c10a830705b524d63bd8a29069e019c035857d126a0c947018de7081a00d44bb83f503d643926f3c06700d60c9435886090e9e0d0c6f38a2f12ee0fd40f5898d14421b7413687691c2e103c956869b0e1a195430f8911122a25a44a9891d111e18f416782989c2f00d420d90e89c0719bc370870c9bcf1074476493594521ac4304877b0f6e00cc01b857d1bce23b4517898d0dba380c4f483f104e60cd420a83d11176251449a868913f6129c2518f0492cf1f2c95589669c1338248d148e7928a239a704c61b2335380e1a1827d257137e62d687de9bdf00cc0bd4de79452103c358874f0f6e263435089e907e209cc19a88b587a2209641288b49ba71edc97787ca9b930d343a54abb8eb22aea6d6c7bd04e610441e846a1806600d43504da1867a0fec1b94d9d86be245e48b89451149365620690e49ad700cc01a831b04f20b026a9c2991a2324544a9888e99a3225c45d494d92a613cc4a64abb806a0cec1dd8370956707ac6e84a37848638124ecccd100b9248617382ed07d523ee02e8cd101311a8613e86a091db1b8c3fc487b8dc21932423cab30f6b13f428c462f8c1e18ba397c92112a62392317c7550ce618ba350c3ff058915f62be86a1006e1d0439787b5108e1cdc543484780ce13aa41fc5650a991ed601b87c30e821cbc28c87b49057251448b46a18d4215f23daca370b3229ca350c033006e1a844fd47378ada145a350ce891cde12ac6a9460392a220ac02e44e389c64d4c02e457d93b21cbc39b857d0cee1a5c350871110f6180c4238d110cde195430b87b50e861bbc7448dc911da1e9c41f80730ad604e42b88d6b1cf611dc6c58da1007a39140988e89018e1a5c3888abb051a0c6c47d802f039a115c6ca8de7049a0d5c02e935b03d936567378da11c8a3a243a18737253a0ab41d28e091aa60df42558bc69b171d34358860906e20dbc0f183ed0c3e1f2c6b9c91512a6257a55dc7c5157535ae06387430f8a1cbc237802f086e39bc23e88fb063608341b88abb881a343c72b48fb9b4200f47228131047238241be8247254920fe72281311d12031c06a80cf1aa635f403b803b014e20fc4aa886d252d23b6744872f0e6e34446e480c71d22120c09985e309c623b44a888fb0ac1276639787370afa19dc34b86a10e2221ec30188471a2219bc3778e891b92031c6b587ad1d22120c09985e31ae611c44ec8e7b019e01040398137157636826b9ce891d22120c3a087370a3a157c47d895111da13946b989d90aa6033c6c3c13700e535ce94f84a91cdd35ae7448d6b0ad601cc0678d7d13b212e429b8e969ad73a243e187c108e2276473d80cf096a01cc74b85730b99357e17482389aaf14dc29f81ac9a2333dc4c887ac9577038c291855f0212279e47b885792aa215a4eac57300e5264609d8aba908f19bc32a86090086012442387a7132227644ea494b92ba252c39549d99d1239ec25b8d7c93ab1d0402280490e6e154c52b8e910a4639ea4c8c0451b41211e02380450f861f043a187370e5e1eb41d288471b4226441be8e449323011c70448478ab2279c4ec89e113a21b542d788470ace275427a845f11e5211e2cb89dc8d4321ec2be884713221a8439787410a29343e6878af307e22b9a687c3f307ea2e22350c7370e5e211c3d687070cde19dc30b8e2b1d22343c0398121078604ec09b83bf1b92368407180c5007a3444350823b253a00bc6f38457049639bc23f882d905a0172350c03d1c560314350869705fe0bf40d18e970a4217646678d2b836a3436686885a9a231f043e2823d085a3824730837f059e2cd2687ce911c561d0439b86a10d2e01140218047009236846be8e0905fe39ec2a982d10a46264a685ccc91a0b03f447cc8f9109b255c426499190f615f4423866f00c202d406b80db09ce264266ac599197d332623f85609323185c7488dc91aa633244c84cd199fa20a2664ce9102661d0439785df0a224a7c73d84791a2a1582654c8710379264622c8e6f095e177c65448478e0e19bc33b86170dde1e9c4c88061016a035c06d84e701a233242b28459108e3a5c6e485d518ad211e42385371cf5211e0208e451c5639bc6e48d531afa094423a813100ee211c95282c905a20ddc11e8e08999b165c62b4cc98f861f046644847862a029444e8907108d26463d387070cee1a8434b8ccd0ae6179c2b38ccb24ca0114021804705fe33546688d8b1b3a355c6ca82d1097a2642668c04319a235ac6828d7299a3335402287370e86011c1d286970d42010c17f8d0b1a0a38fc6688e229a0b149c6824d0b808a1cdc3a18047074a1a5c350804305fe385c6688e349a0b1f0c3e08a571546) (q (ReplayFast.packedGroup 6 0x138a4c8c7b71b1525a63e1934092bb1ee49984957891a4cd2313c0370c4d2556130926291e7182c47949538f86485a4a8c76f2629253e3e2921a9293104c92249458dae483a4a1c787224124ee3e190c492731f0497449218f8a248249bc7bd1c6924ce01e8cce925b011c6af492984ca26421bac13706e915561408554921b1ee4486491d81aa498230ec6090c3918ee305863a821700f40854109807a0422087c03d021d043601e810c820f00f408340a580760292054c03b0151029e01d80a6815b00ec05640ab807602aa110c03f0441088e01f8222843f00fc10f4225807e0892231c04108c51196020846488c3010423044678082119a3f1c7b90fc518f6305863c91bb257446e491392ba244a43bc96910ed20be4b4882e921f25a448e40139276004a465c93b1195222649d888890ff24ec43f4839927620e2477c93b1251226e49d889a908b24ec42248d5927623ba464c93b11a9206e4a8881a91872544464488792a2221a42dc95110b5213e4a8884e83a7230c0e948939186224a244c90f091123d648788f4925725149854915928a250a451c9531145233e4a98914918323044674907918224b247fc8c111fd236646088d89207241c49548bf920e22fa44ec9071139222e483888a9103241c440481992ae2062463c957118d21964ab8864902f255440b48db92aa240a441c95511051cae4a7872a90ef2524395468992721a2243ac9370d1120c649986888913236c24441d390ee074a417c87503a50176418805c905320bc02e48279052017240ec82700b9004e40e80129037206c00948199032004a45ec8bd118625cc3f352d98d9a182c96c52fb8f724bea1e8c7bd07a10f663de83d887a71ef41e943d78f7a0f5a3f3c7b90fcd16063dd85808c3f182430f46218c12188221ec049087936563e08d9491db1f04476487b8c2221ea9a1c049268548ae3e2922aa67b1f1499e47fd8f821ff2984c7c126114c1e3e09306a583011c96052a784ae4a9a954c04725514bf63df92fca5cf183c973529f80924a7a200c27d08014b4636d92d0a5a71f0c969414d8f86053294ac7c525294a1612b9284a5130974944526d81ae49b2928c25b24a108de02382368473011c11c423b808e08ea11fc047047d11ce024847288db0124236446b809211aa238c04908e1484e02492128ff71f043fd47f98f821fe23fbc7c10fed1ffe3e087fea4231f04908423d808e08f2106c0350419163e3e1858e8b1b1f0c2c643eb8f8a0faa2c9c7c30b25162e3e1858a8b231f0c2c847d58f7e1f520f0c61503c1110e30984428167010c05946538c22194a08fc045023d028601980a08c63183c31846338c1e18ca328c6110ca1193e308864e8c9b1844326464b8c22192a105c0350415084e01a8212841f00d41074211806a084222ac03708a9114e01b845288af00dc22b4459806e11621f1c7c507c50f963e283e487cf1f141f343e98f8a0fa291ac7b7246918d630786348fb31efc3ec47d78f7e1f5a3e9c7bf0fa51f463df87d0a55b1edc9564e97806a3a5a317c6bd0c5d35ae3608d6aa62f1f0c98b52e5808e4b9293fc03724fd488e01b922291c7238c3444edf852a0a4476f4817902e004a271c0c909c54d7606280c92111138e23b84e2a6b7017407d884d105144e689c86f322614d6664a8b4f06122c1a237c46f0c2610fc3a553578e9603e49a453538d3e0a24143874b269f14142838030a6931a7c9a44d0b825e342a9a4c69d011e4b529a2c3a103420e92977d10522760df47f4521d82f605d404080a091d34874474443d887a11b2975c7310e721ea295cc043008e0bfa711c611046a388a956c7bb0f7a3082955c7550c1e18c43d5826121ad4a663aa86730f51495e35a81eb053149061a1841b25e51ece3d9923f8092153a696c6090c1634b2917c48d09961312890c5c12481446e7c482d12241430e1df90c2a21f1de43ab85650f591ece3bc854f0aa210fc23647378eae1cda3d8c7b10e5a1eca874c9d50c09437609c81370f59435e3d487ab218f04fc1e250c58eae13f43a550c3877a01ca7ebcc9108be31b2782c77b0cee0ef43d54e9780ca00841074e91808a011c1d448258f6e209273dd221122139be30586d90ee2087431e49678f6e259a730c12d25491a8601b86a0916f182448888a10c3e0d7c32a83ab0f5522d63a686b10f971edc3e5457d8c22388a02fca290f6e00dc317857d00be35ac45b8a1d133625dc358874d1576272471f89e904de0fcc45a8d95145e20949594d958eea23b245ac3391ad625dc1f9826f006e18bc50e874d0d621edc20788b4916f017c6b58a29006e18bc01a834f143a25dc1fa81eb116e36526d0c77525d522de02f82830afa368445b873d255922de6d08069069e01ac2be8a2900be00dc3178a1d1ad625dc0f588b7078a27241418067006a43a486e8379218e4ab492687350cde1eaa6d0c41f00bd248e86b8fd706fa430a45bc283068610641f5815d142216644fd48ab914a22464a28890904343941ab91828d4315b4289405f80be1d1439880370a32281202fca29006e18bc02f8019006a01ac2be86a11b421f6c4108a1d131a27a44cd86090dba09cc20a8abb046e27242168e230eda0ce4510821d2236431430d863d123e248c4ae8945116e22ac959838107da0eac1b54e3f87f637be01a8759247d) (ReplayFast.packedGroup 6 0x107490855098eda4b1aa83c261042554160cd83e8aa071b84337870aa7c318443c184fb27c11c569be87de8e271c54345871292a3182c4a845858e92161490c83eaaa0317143ff54ff92c253f648a86f4a5b7164c24e92daa9f7140c2a64df98ed637e2a7cc603195153de3bd93e2a9eb123426052f5a5ea059c35183eaa7c71f149f154f3a4424c62a1ac27b04fe50d2a78d32b12e64b1aa77c7830c9553b62dd87f6a9d713fc22a54e988be4b442d8896f11ce1302479c45f11e5539e3e0878129cb0cec3a554e38d9e1ab426c86f4a9c309bc1e854df8caa0c1c37b54dd83aa08da9c6c74929724e341f454db89361152a6cc62b0a2d535e16382c303fa09fc01854d589fa4e92949c77b07764a4aa69c74f07e21f2aa68d2cd0fbd4ca63629328a99f10a408f54cd81e203cca04c79b0f1e1d2a088c02b004a0444a0454cb85b2087aa64c35703d9531e09b87a70f3e1e4c3268391298b047ca61c0f301e21d2a424c46111b22122a60c281046652fe37482fca97b038c07f53b7a76e19e2a5dc33f068a0f12a5cc349050e0fa2a5bc0fb296b0ec4a59c8b310a552c623a843101fa2da422454af8c720882a56c6c50c6152ae06584eaa9530dfc31c8222a94f215c08354a581862072a51c62308a95286320853d08e5527e05f803d293b038c41641e983d21132a4dc7630c69218646c8860a8e71b9c3ff4313905222741894879a8e621e2a4cc449118220f2a4bc0d709dd5256083800f043d524e196826504ce1ec2a48c4fd291f055c2c6548d8e5a1cec28a4b69918221525abcb570b3e16945ac4b5796d216845ab548b8de6482aa44c06f09dd521e23d8602a90b037427754838676507a95fc787023a4afc97954818f0a1ba411a864c874f1d7c3ec439f874e1cf41cf547f825e038c291810aa8fb0144029947b91660ecaa3cc5750eae1ddc3a554778a1a143c3a54a7394a216bc5395475808a010c0d6547391060882a0cc0cb283151c64278842a8df18ac22b546d81ea1d2aa35c02d08d551a607180fca8cf214c45983b6a8cb076410754638c52083a440c63708e120ee02c805500b607b444088531076518607d80090125515602c80550016003ca2a545fa87e07b2a2ec7550c61516e29f937287130e4c1c4874aa8b30e643a55457906e024aa2ac09328a74fc407e545181ca03f2482c8451209513e236866b09dd513642c944b909a03f2a24c5792861511e236866b09d95116071944381fa212c42b8932a883088c4418878a87f2204429543d86fa073c111542f80ee50baa1dccfd108150e66428c3f0b3632629fdc0fb27f60422a1bc43708a550d61a08030a86701dc054542f814e50bc420543181d60524084885b10cd50be67e8094a85b1d1c39c83a48fc31ef4a15892b117625bc3f0542b8e3e1c9ca14d2c7284f48cc1e8542584be083aa11c76506de0dcca10c2610419507e3bd83a0a83b343c5ce941b960e0fbc606541980fe0282a0bc5030aa135ce6b9861c8e471c8c1e8541581d6041aa09c2450486433aa08c0bb017241eaa07c07b014d503606380bd1e89502e12282249bff39cc6ff86391d1919a641489030cd150269a78550a80f1d242a8540581f200c2a01c1cf03d95006156820ca7ff1f141a19236a7df0d0c9f753fd81f64fee4268858a7f31b743f353f786ae3b329fac24f261d4f9e1a1841d27ca4f9a9f9c3e507ce1cf434d87f8a7e320e442853ef88324fb614183eaa7d74d4c1f153d38ef64f4a9f4c235075130661dd93d6982b30642658c14a7cf1e0420e87f8a7cb1a6c1f553e386861d2a9e9c75927a54f863b2874aa7bf07ac3a8861ea7bb1c8c3f353db87e224da9ecc6dd0fc94f5e19d928292731e043758938a7ab0d1411c53d387761eb29e8c59918754f3e19d83bb06d94f3613c82c2a79709e418053c9817e02629e3c1eb06bd2c9e35886b9164d4f163ba93c38ada1ea29e0c20906e54ece1fd93b2a77f1d8c91e53bd8eaa4dd29ddc7750ff54ee603f8030a76f1ddc32953b584120daa994c2090c610e069948380a7670cf41f253b18eca145a9d7c28907cd4eb632a864ca75721dc4ac5311a62206ca9d4c60310854e9e12d823ca74b1d9428a53a38a2a144c3b08454a74313ec28a539f8eca0dba9cec06d09e14d861ff9360a16f17e42f990b6a7372134413539984124e5e3628634a72b057498953938d8e4e4620587d8a477100c91d529584fa4a529c7c287271b0a2497b538b827601ca9bac77726e94e2606884f0a70f10ec22953858efa1b9c3fb538385ea1a929c0c6550f514dfe32a845b0c954dd633692e78c96194434586e925ce4dd411b537d912a1f2a9bdc6e90c954de60ec820aa6ef0344180537583aa18c29b9c43708d50f4e3e5932307a54dc627d8510a6df1154288536da16a42b425b8f50a6d7231c225536984ba08da9b3c449118201729b2c6c30eb61f42931c6c324c54d8e1348678a6c309f41f4535f84ca0f129a0c30106060a0411d53358492180a998c28307c5473e414889d062940468088523239d4c56085930b90ae2072974c7612479498e3ad923ca4c31a443e852458dd6486e3ba87f6928b132c4a252178d864cda907c251254944863a987aaa18b099c33c43d984e60f62472c8e51c6b23c42954d8b886e11ca6afc1312549333e40b881c916f1d4445b44e38082)))) (q (q (ReplayFast.packedGroup 6 0x4ac8aa87a5227605d40ca8fe901c603f442588572ae20dec0cd91469b2b201c6ca55f181c656521c7c4a908910e161c783850e9557be20f9550abd757ac8a455ed84c64992af5c86f109a33f44368d2310e203f4ae080030012038c81d95d51fd23b9c0228193006601cc0c8914704823da4adb8603220a120412e9152abd34dcc8a555e788d6452aaf1c1b510de33f4af18094abcb06d44368d23014e578e0049594abc31e043fd55df89fa1632aeec5272b2d521e0209486abb7005c00f8072abb307641a655d7802a0074039436986d20d8c3a5546199fa5182933c12d06aa499ca598102abab12bc04a55d380da01bc1c283610789574601e9310ab9f036c27555cd8bde531aae5c43908a9572629b846aab8f1de43bb847290fb016c149945503de21f443f883710a2024c00480fcab8b0d8c10755c3808211d4a7c55c182565142042c083010a1a92adfc1bd10de21c44268603000603f2adec62b08a956ee25c80a6ab73031c05e8f46ab6f0b64052551b84ae546aadac4b7014d56ce03780a10052114aad8c12f090620b204bc0770956025a67ac4fb0aad333601980d300e532be2f984f0887710ec22b4ca7999a32bc67a859b194d33366668cae85e30b9c17886a4ab5f0394a5855ad8a460422ad5c0d7010a0282ad4c0e52b4f0d5c07d555b848e556aad2c6292539568e4458222ab4304a401e848727e9567e07e88f90ab50ec6126837b0761567612181cf03e1566e13482610c61566627d85650eae145aacbc123288956560da929b01f9564e1758239004e02caac8c47f261d563e03d80a4ab1b244c48f558b98fa195c63f5589810e4b52abec69f2af9561e1dd8e8aab0b0114023942cab07010c0308305065956062098bd0aabb01140778e3382a64b52705d55d1b9e0d6c71644e39c4a06c47058e411c7238cc71e86f30bb6138aabfc0b91add55f61629425058555ee3798dbeaaf304bc6e0527da4fa08ea9c8c6c70e624e42abbc4ab01860262abac355025a03eaab9c1232ae3038c083556f8e721d1c0c581850751556e1bc83b0aab35564735847d1d0128deaad8a371bc555b61ad9402aad70e4411d5569806a00cc1625567817e559603c8092a84b183c30a9424aac7032405d8d6eaac30634182555f86b62e9aaaec35506ae3742aadc24f0492372aaacc48509023992aa9d553104d555e05f80c71a9155563018827106e51864269460aaa72134081555180fe02caa99c6f32a653896aa88e25048a3812aa8c253049237a2670c85d0211138e25a861119c236c46f4812b09c5338625a863919c1553e3839362aa9b0394685554b925622ec1eb5549816e4c3aaa3c0bf00f2024c41ac83503695516a53886c9d17183c30a8e8aaa87186c6dd5541824a0422a9fc8cb10b954f6020803d1b2554ee39c87452a731844309846d0aa554b6a9c952d1b8154e62f085df1cf954de307861504c6083aa9ac903105154ce1688312aa633a3c74285e31b8d54be1be8d80aa5b17746df552b9bc60d5c720552980ba230422755278c1e18440328678aa4b373c30d8e30aa2f04fc039826504c20b02a63c0d709d53a2e130820e9ceb1d4430d835e9b3739d474585231b350cde0cf830484e30c6c386421b84e2086c0f2833703a551663078611265301c433c522388be39da6bcc707290926a620586478eb61f622a3c7632651013e01e8f391afa35e4020803f1f2e3d9402786450c8e19244d487a90f5614fca63404f809e00fc7b280450a8e0e741cc8391221e1d5c0208f971afa11ba4ded29d2a361526362923c8a8f00fc7b280411f2e35f46bc8549047600ac0ee89a92a3a151c08f49a98eae013a4bac1390a7e047a2a4c0411f2e01c42a48fa30a7e11cc016811e8a9300fc7b2825b04ba15643d8404fa8b21d6401f8f65009e0e447be9459007e3d944d483571eae1d5494e404fa8b201047cb804f24463e42027c0411f2e26f429f8fa30a923e9c28e9459007e3d944ba804f13525494a8b8617253a3d5c30d83571f521e747be5525808a17642eb8f511f3e04d406d807324d2095c7be8a8986ae3d5a027c51d000e000c026804f069e1d7c07f8a8910a2215446588ff0892166c2ad5517800e0134027855b089a232c47e49bd937a01047cb803f1eca4a247d495172a4a047aa8bd45900823e5c016802b08e601047cb803f1eca191c396875924461d54a8b8f911eae186c53d49bd80823e5c01f8f6525123ea4a2c875924461e7c3aa8f911efa4a747ab83570c3626f2a2cc03f1eca01047cb8d7d1af2516409c853f2a4e047c01694c30c9211caa93c045073a0e641c887ab0c8a11baa91c25d0f61548621f846aaa3b15142a5874aa8b300fc7b280411f2e35f46bc94590a8a152c3a5839903ba547411d825d0f5154760208f97007e54747b241bb837621bc42680faa8b300fc7b280411f2e5474a2c4ca9915e32a2a2cc03f1eca0104a908f968a8f01c42398547087e0e74a2c5521aa464a24a909525826e1ec2a91c39d07221eb2a90c11f251200ac3d8951f84b608eaa8ec6450c921ea2a8dc1d50415546616c9104aa2f083c94e82630c994da632993690c95545631a826324792d4e26c84d116a5544e3c687990e9554460228043035d4b6e96d950caa1f199c4818852aa1b059ca8683eaa5b71d2496d550d8d460a1c1448952aa17) (q (ReplayFast.packedGroup 6 0xac05a8073027e04f489d92ef20ea0dec11b80b92bf1518e1bb8105005619b411d87a725dd190e23c8475229e190c8a44393824600f40f48393229e190c8a4843128fe149c8a894d900ba2304a3186170899518e0159463041d536600f8017016a01cc09e9075017e031c773914d0bce531aa3fc03d03d2038400f80170216217498780b500e604f483a80c7229a13b43819154a8c70d041c9914f25431e9c941524f8216255643084648c87009400f8017005600b47068e0f28de18ac97b820f068250221c9c12301c200aca3f8859109a0e4c8a4862b0a8755141074393a8fe2164426812326ea52f430b834f041d07a60f4913b04aa454c12690cb048e4414120802b005a3834707864328de45244aa820f28c6185c927823b04720d1c2a1940905920ddc0f4913b048e44141c98fe900ae014c0708e0d1c1e1cec07b92a120760bdc7b4958f27c348e40834543848207a489d8247220a00ac11d834706ee0e4c7f4805b004a007c00b802d1c1a383c8a79375229611cc9a787870a8615429bac43128fe54fc226524f83d244ec12690cb04aa454c015824112aa19b41074d05827a33324aac1e90c930d04941464383d2190c1a0939e8c87007c00b802b004a4bdc0f4913b04aa454c12690cb0482083ca3183698c5614620f4c24103d2190cab583c5027641d4b08914e83d30904321802b12aa454c12491050476093c865801f002e00940f492f700ae03847068e0f069e0d041b493e10c9203fc8a5884b1a0a493c8a74d0590ae0e4c7f4805701c256b24aac01f002e00ac01281e925ee190c1208e0d1c1e25548a59623220a090c8658d050f220da2682c7a7041e518ca6c495587263fa43d3914f0a461e9c8a7805b00ae1e7607082179a0a15720f4c3931fd225548a581e9069e085c3ce87a7229d1e76291805b00ae52f442a88ff0ab9085e015864312aa587c0f4834107261cec0a880f883d32554321824100561e740f49153049e09248659105041e4dd411d41e98f3a25548a5864307263fa402d8241005600b43d3914f0a4607a430b961b0476441412190cb28de4524218844d118a234442b8465042e51fab0dc64326e907a61c98fe9048200ac016820f2196090c882823b0c6e586c218805b0a461194469884d118e07a23cec9550c8600ac396879d2c3f09048a98249220a08ec954864a92ab0904015895522a6093c865961f0eaa1d64107561f848200ac4aa9153049e432cb1082410c8600ac4aa91530492441411d8777049e432c7068e0f06d2141ca3549558c860e4c7f4805b00ae090400b802b0f4e588c8a791050486432cb138955069e52f442a88ff2c3e1572b13c02d08d958963d19154ac47191411d5621a86e584ab0fc02d2c3b147423541e980b6015c0f494bcac37115c8a4464386ee190ab0bd56b229d584e1058549041d55ae3d29154aa8b0d3c07d464387263fa4070944c873b55140d94393848238347078643073a44ec1c88393220a092412191532c26432a1cec6432c2e38347078247049a095488290cb22a60e74b0d46438482190c89d81372ad60f12ad2c01f002e32aa321c24d219609548a98e0d1c1e09040158247220a08ec32194c30eb25692b0dd5a5298558663cf94c2ac2f55ac0789282ac2b57ac07d556bac2e454cab582411c1a383cb0a83910f0a4414b09824321955856ab580f31c1a383cb0c9105048658548655619826e585c8a9956b01e209047068e0f0c86584c92f55f9abf23da2b0bd56b01e63834707824f04aa432c89d96158eee0da2ab5c241005658548a9824904aa4414ab5913aac2b383470796150eb2530ab0ac0f10e5a1e441b7561381e600aca61836928c5584609780e101fa213443780530bbe06f2482c90503123fa2482c13d120a583e9278574920b038c091851d288516d605e84b90ba615e405389050b69583606184ab0129582e2568094ac1301e404a55f1825657c2b03c47708c134ae0928d2b021158161348072ac0713f42c855e9824e09540839571876a49c6459885ea49f580c7f495e9207649c40e0960522a206340c78f6900f655c48a3837b22760dfc882825b06ee03ac09e8757249e051c3d387930f4a219c86b884f069e0402ab8d5e92076580c7f480eb289b048ca269570a49f451c1bb837b06fe104c89d91050f4a49a4927933b145d581693881c12bd240ecb018fe901d604f42bc96050066048c07e884b10ae218cab8814900f63da40c5914706f60dfc89d926922095816af48178ac0757a481d9271027a03940c48185030e45447b491470af201ec0a4886710d2213c422810101fa0d3c028812d2b6e44ec8829601872257fe12d83c4abfb02dc25584b9285d57a693881691dce57a40be8fe8abd3048c07187572bd2452428c84af09fe52c4af355e98246038c07e884b10ae24ccaf4818322a157ee03b80b7014d57a629395e8abf30bdc8a355f78ce61af438655f5836624c649883b4abe703f4af5c84d10de06ca938d5f5228e41d4af991510baa04ac7068e0f02f605d40199271036a5654af8886d01c200247f48d230272047c0c88f692b6e56ec882914d073a0e6406b94772bd549c605a80b91ed206447f480e301fa212c42b810706f60dfc89d9271220957d683a95f501723da40cb8174abeb41d4af991510baa04ac83a81752be2064c7f455f3a0ea) (ReplayFast.packedGroup 6 0x11b48a5410f81c2043a944d14d02464a22a27c2a70d49511e2189606a51334ac83a801f00de07a4070802d288e030c05e8ee71ed255440bf818d03160b24084903b22a2451c42f885910ba222c42688c9251244141bf8225043e18dc008846d229612d4b035447807a24cc42c885d109a07a4987801f01c212148a9826304d2432cad3913aa513007c12d8257227656a48654d2b81c2550442b886d1a5645340929289036d4a860e7821ea513173c00f806f09d534ae07080c70bc234aa4d4c47d261d20d641a80948ecb01ecada4111818e03d609295d0803f1d949448135135204448a980f5229e121c0a081e901c2007c00b882d00763da40668072a5131d94943c0ef02e926a64d4914b016a1d94088915301ea453c243814101c2007c00b8073026a41d405c82171ed2147c0cf9150a497067c7b480b9031241d24d4c765023251aa3b2cfe901ea453c330c14101c2510c016851d0a46579a313d14706f644ea29ec2f30d4903d608891530a7a453424280f520ea189c8a5814103d200b423580c70a7e14dc7f491510bb600f4a7c453d8c4e452c07a8111004a007c00b802d2b921984068807308d611b405981390a7a1ba432682f702a206a2330c0f520ea189c8a5802d028204448a9801f002e3da433080730ad611aa330c0b901c219842e795948cc30e4c7f480d71dce01dc05c803b005a07a4070846b08da147431b954110be216442e890319fa4c3c04a86250cc2190e37784e8872700b41c94627828204448a981e901c2010423d86271fd204e44d44627804a03d483a8765229a0504088915303d2038400f80170c4e02d405f947f017201cc77381071ed204fc42f88592276222c42680fb06ae432c93695510592492c17c8642a49713b427585f30e191d9607a9075018e189a321d1050c720892320d1550c531e5c3c594c28c4f01040f4811122a611ec0a080f5262241d2227c5e1036903d60a0811122a607a4227914d01ea452c31391510306063481d8f69017a01ec25b94871086029a313c0f52296189c7f4811122a6113c8a68485027a050425a8527007a07a400f8017199a01cc77380b5019a52949258f691a4656d207ac6271fd200f40889153089e4534242813d028207a400f8017005a38347078ccd00e63b9c05a80cd294a4c3c7b48d2310a201dca28903b01ee03d431495bb22a118a609e85370bd651e42394627827a007c00b802d1c1a383c07980f10c4e452c29f807308e6072ca3c46278222454c227914d090a04f40a081e901c2007c00b80410ec915a603c80c313b258321d8c4a92b5d0506091812f025a3fa48a7913b1c1a383c3c996188223007c0888141025604bc83a8d05229d05060a0962501c203f442988b3219607a489d82c786ae0eda088c1110f2a4552088ce0d1c1e0444091812f0c523fa2088cee701c2007c00b802d01fa0b1c05a80bf018602dc83a914d1ed2113c039914f026a0ec48a5856902210ec6a318fe88223007c00b802d08d6063408842c781c20b1c0f48025003e005c015802d105a0ec42ac847f2292114c97b8514876305048658ee70762453c256914d089e05ea312c617088e11548a443b1858e03840f4882d01fa214c45988511072007c00b802d1c1a383c04a807900ee40ec7b480ef01ee03d47f4874b0c4a453ca50914b08ee45340688073027e44ec1ab83b1032e451a312c0e101fa00b4a31914b0ad3190423642c7807a18947f442bd857a1a4c163414182823fa432186250c4e41d409a856903d203844d4c01f002e1d9641680b500e5190e7068e0f025e18a6a66914e8c4b00ac0168041007e18948a5910502361914239462782823fa407781b102e91896020803f2296588c882456982823fa40168e0d1c1e190c8a58627229211fc2a1d14f072714fc23541419c1a383c1c9914b0c4e45240a0847f229e0384016847d229a57248a8844f20ea150c00b9265005a11ac2b484ea8a8711f48a680550246034406b8f691dce01dca25886f108221640da80a70b4a5502227c13d2b4905067078e0d0726452c3139149024600f40f4801f00560504227806d016a20743018857106e1e9c3129075199a036c0668ee7229a3da404b828d041608341a09286889f048c01e81e901c2005c015802d24ca18a442c885d109a4c3c22785428c5304f483a813f0c4b03840829541020e14741bb928925dd113e09e9075018e45342358569289d05067078e0d0726452c3139149024600f408281e901c2009400b802b0eca185c312862904164a84a2392650282072407e882d10a253644658169089e144c4d48ca70952142c8a695cd0b19536677382c3016e09e40598f68a88f048c01e81e901c202d441652a1824600f40f480e1105a005c01680b524ca04ec83a80c7288e4532314c7650c520e4c8a58123007a07a40128017069e0d0410494bd06de214498780b524ca028409d8ee7017e41d23b2c3932296048c01e81e90056083c1a78341297a21449879283002e02d4932802b0786083a313c025003e005c015802d28de18ac97b820f06821d9431387910e950e4e012801f002e00ac01686430726453c950914928de18ac97b93a5041d4a8609180e1005610c4a3194bd069e083c30b844d25422312a31c0e110964a8642b95ac8727190c1c9802b28c6083c1a092a0a8ff0ddc082801f002e))) (q (ReplayFast.packedGroup 6 0x58de133832ea7d31e149f4563581ba0cbab19c1670b7a256e4ad86a30b1d58c60aa83e6ac5f033c19752db82ce16f496d55158c6a5454105562d82aa4fbab15c34308360faab14c283083e0faab13c92f127958963608710ac4720ac48a861f05221bdaa6fc6e905fa537c3265621850208c40f0561fa42a4d0c93c8590a5bb1d241a092dd0b2558762de961bac3205842c6858f0a16127401856198a12126c2c5561783fa0782b08c33d26c1583e3a4858aaa971ef4aa553218dd2520411a86552641379e6f3857cabf309e436086a4abdf11ac90a55e787ea09b4184923524ae57364498964a6fb4df496343818ee208741c095ccaba3534c99193daab9b195c73754e1866a0fbca7055c9802621a40a455bf825656faa3cc61128f14fae3e293eaa44f1ee4913553f8d5654fa10bc12f042d560e0329582ab2b04acaca54b7825a52da9a9c7c526a511be024846e92af1ab44ab54f18eda53c22dac07b0b694dd623c9374ab8b1754af854e9824a06d2a4fc125293d50ae36d94e88d071a0ca15556b867255aa976c6e725d954263679508a8d704e4a35545f8252517aa21c12d288532ae0228caaab5304b4ad44765817a1d92adac0bd2b6956ee05e95baab5b04a4ad64097817a025aab6c2432ad9086e304821aab27033cac954c9825603f2a17c0b7285d52be12494aea78b0934a6450b78bda42da417c80927891836306882e83a718340e954a181aa5282a36c13928d9083e131820e874f10241d355c3819657baad3c2612b89569612e9622ab3f17d4ae754038486500aabec68d2af9520e1dd948292a31b5c4a85433816e50caa00c25f2801504605e9410a81b0324a064b278d562c9a499c123126524b612c892c923b099448e481190223b9aa6ec25729b9013e01d804eaaa3032caa854738efa51ca9ccc76327314a9e0ea92a6a50b00d494254f1882653c4959556b84de104c1e852ed8efa4da2913c60b244e4bb28f7c34123dd54fe9be9508aa1b04bcacf53cd86364f32a6cc40b0fad45263ba9148a99b07040df8072a9570d041b954a98cf61a04a1454a78f0a194a9a3c265268d529622a80290141528612f82ad065d51fe12f820aa8db150408f546b872214d408f54638ec218caa2fc52301d6042a9dfc20b277e08320f7c2490c36073c0f754558eee192a054c00d015151362b3854e841f18ac107544b81ca04bc07e54498d821c3a461c8c30c06001c224483ba8aa20eaa21c35702054f86168958ea6631bbc27652ef8046114a43ec68b0d360afa02cc05900aa21f2944c03701ae01cc01184549137226c43952878ef2155a939c0d10165492e06b80a0811b099c996408b811a022c35251fb81b613c28f7c33f0061453e017820ca29703442754cab826a32aa453c3390706229c1e85149900e4c22882c6eb08561fe2865d36124e6056e0ad815982b24b527d0c7330e761eb2773c6bf266d0c0ea0780eb27c10bee181869b05f51c7638f871d0d11383e20d93b29c1b19b4a4046478d86191a469c6930fb122b64b987e490930d0c998479d8c26183c22b46618e921614a8646418d56534a312cfa123f612dc8f745438dc2192a233c5910306162a0f4c5c90ff505060a488631095043e071944c81e3048ca34401fa61e23f42af40119c1a383c0878fe9002219048a74011802211e400f914a802300440a0810f1fd207a407080f12296010428f9151249620b2078c02d2c3a0046078914f0022452c00f81410f3903fe35e863081e300448a5810f07263fa200fc10f1fd200b400f9153090e150a00fc02d021e3fa402a814101de40ec00f806f03d20384012825d04c609a488290cb22760d5c07f8851107221fca01959d051a1894b0480a11dcd00460878fe901e203cc7068e0f002211e423d914f2812454a008c10f1fd2007c233910504b644ec12b90cb06ae01040a080ef207607a4ad4884b10a22344987884922a2234c2308011115a1982469c4bd0cc121260878fe903d201040a0801f08ce441412b90cb04b644ec077903b2b522144925930e88cf119c330cf69021e3fa40c2810f250e3fa2233c10f1fd203bc81d807b0cc202e483a8189030e45448a384bd05b2119c0568011109119860878fe901de40ec03d8041028207a43018843281e56dc25e914703424542233c0410282043c7f480ef2076007c0f4866108ce18e48a9826304d2432c89d8357115a4c3c42895a8915b050400f806f03d2038401280b71dce028407d828d28bd19860a080e12896234a087c1230cc2453c087878b22a9043e944913b003e04140f480e1021e097413192ef21960d5c1d994a71159043e016810f0a3a11ac944810f0a3a007c0388661229e452c29391512886043c29391510a3a007c0388661229e07a401687570eaa15d422b85cf0bd6179c8a49075229a031cae154438f5617a4b0752898cc2585a07bc0f728d934ae256890580ee51aa087c10f229e04a40709442821f043c89d81271a5641d494485f5020a054481d9463120a06348a8947f1dce01e4a24547fa9564a22482c5f5120a06baa35c0b70129518e0c5818f1ed2454403d9448821f34ac83a80e1021e451c0c0818b031e3da4a3181230211518e81d807b22a2038442c886528a315e40a4410f803e096c88282612196073c134915303d200b41bf810f10be222c11194a90c6e) (q (ReplayFast.packedGroup 6 0x24aabc0c4090d7e487abbfd2c52a361932bbecb0903d62e7abbdc4090c8d5c5e1f88b9e90f3090c43c56c18ed65c5aa0bc77f2d8116e62dc941682b31a7c0ac4cc18d5633029efc6b527bd51ae079946a905f1d5c41755a783b2569abb0c40302ba0fa439a9761129d5de636284052732082416293c108a202748f74d9d8d6a4f7c0f58d9caeef102cbbac6c7243d5dce095882caee3170c922526182ae16f493054d98d8e5362b5cc77d2d715dbe131836a8cfb19f4a69576d8d22055c2c7576b8d7e0e9abb4c2e92d895d9e26e9310aecb10243af56b78d865adabb1c06d09d55d8634887d8aebf01b4276575d8da2134437a575b8d9a1bd2471c48d11c55d6603d9430aeaf13446225755967a0c2457a4dad867236b2ba9c157034d4fee07193faaea309cc1e853038d5a4c0aba7c691243d5d3618d9448ae97055c2c85749886e1152ba3c7610a9155860c7956084e31b043728270ae8b134437c574389b21ab437c57418d5a2c52b9fc6db2ca153d626594f4ae7b165c2cd8b0c9137226c0d94383807e00f41c152df8ec24b7c28a56958d6e5a52b9dc4550a311d7e3af87d4ae731ef413786af1255327e26884d9193d5cde0a181a6ae6b111428c572fae5e2e72b99c4870c055cc627d856327495cbe2028b06ae5b13ec2b1854f0aa21cb43c1929f0a2d21e60e7887903e15cae36d86cf18995ca662385a318895c9e9b287d10d7e3222b92c5b118c55c8e1379722ae3b1b6c2d787e6a4c316342c7873324c15c5e36d85b10fcd5c5636e971ca9530ce420994a90f965c54b8b57238d9e53c2b90c6910d321c32b8fc7830dd21932b8ec6db16bd193e9b9864eae37054c05881aaae3309f41925717a9524df2b8ac9590d0a491c95954ef8dd253bab89c48b10615c4643681b6ae1f5c044b756f38dc25bcaa9fc6cf2a7d5c36b1f8652ae171b3c36d8cd8ae13011402181a4a6ff09bca7841b9891a1bd49bf84c0836f06dc02881b884670a041195707826e047ab79c6bd2de55c1613996f0ae070a0c2019630ae031ef41379651891a5942b7fc5b1188d5bf62e38c70adf71b3c6fc56f98d520c249ef8d119a22495aa14c4150dba09cca1456f7a48e2442b7ac75f08121f4ab79c66b0e195bc636f848d125d5a4e24a96929a1b34340864e359c6a25b2b77c6bd24795bb636082c0add71b0416156e9866a5b3613983d68ec71d8cb668370a7570cd49d594d2adcf1aa4495559384b2564ab72c7870a0604742e38550a7c302ec9f056df83b21d2ab36c3452cd95406b6f9500adc7055cb6c56df82ae5b7ab70c6a309361274ab48030adbf1a64b6956dd82ce5b62b6dc77f0e955b662e3814cadaf0d943a54727a4621c9c91256d5887a155ab69c5030b8a164ab68c03506e55b3e36d848d0fc154063bf9500a44f1b5491356cd840e080411c5243884a490a97fc40325fd5b2e36e92c68d0f1b3c355937c8d071a1c34156c9835a06a404380b29c1f055470755f98dca57e2b63c5510a9e141423656c584b20c92b61c5c924215b062e587fa91db1e0421488ecac97172421181672c9548462149210ad7f17848b556bd834a1fcc0d3568181c6048cb4056bb88062122b5cc6e70c955ac63bf86eb0b965ac2b5bc037006a18d2b5ac4232d554cf6211933cad671bacb58c42b0ffd5abe04f817aad4b0184018567b8b7a163439d874903865a9421295112cf60e82b4bc15d2d2d5ab630586d7092a24aa283c11b0a0e03e20acc7390686106cb1581631d2205629a9c78726a55aae0aa93b2accf4b74b10c69d0e954b6e20d92daa9bf109499052dd867e4b7296cc76f25b151d60ab85bd0b1a1d240e196a528ea06acb33961d02e605d4aa882b52c42537ab54d1ef0e951c9e343872707a1505e2b38779282d537e2de961d02ae070c01581ab035202bcb5184ed0bf908ce11994dead4f1dec3ac83bb0f5d240e4818664ad4b00cc0b956a38ae6159c08f56a18eaa5452b4fc4850c055a760b3962aad370a0cb4cc41f07cd5a5e19e9628ad2b123449556938dbe24aab48c0470092194ab47c21f2d1b222442e561182ba5842475c8eb09c15a2e1ff9394ad13075411c568787f64e52b42c0a72d0737cc0da483580f202fc41a5681a7fa041ab3fc0e501f506ee072812b0375542e94d81b4a7cb0d0c20e93e52a15243e48786f6acc3182cb304dc9805a00bc6e4567d893a126c8f7803103fa0db29e7c759279d59ee118961cacf310949f45677815e037a089c1ab035202bc089567590fa1c3ab39c1570b7a1632b38c60b0dae24aab37c5030e9559b61a38030acd71e1432856698da2133437a5667838616f40ab96658356598ea0c8172acc31dbc72a53ad9176225c48a82db0dee08549d65617867e585ab2fc6e70efa1932b2ec09d02ed585e13d9616acb70a0411981e0acb300d401982bc884f1bac2139210acaf128437c4cc18d5a1aa466053c18ec64f02b2ac78310f5594e06a80a0aca31aec495564f84ca0c9294ac439093d0fe61fc9294a6071b44981564d88420a0c1f3564b87d61a6c35187ff0e76164a9f6c42127d959263bc855090ef21dc48848d391a60fa2b23c6d30ded591633687770c99590e0bd80d52439212620c8848ac831d5433693bd286e18cab1fc04908d200c2b1ec6990b2558ee94282fd060a097cb17490f921e24f2b1cc235297d) (ReplayFast.packedGroup 6 0x609634a868d0e160374861492d8e721d1c3088615074624b4a165543aa8636ba66ac357296d32e665c859719a932e668e859b1971058630a861302c1339636686d119c9608e34687310fa11e7664b98250f3a1d14c1187a30f4a250c67d8611305639dc6c5980ab05731bc3088c9308be3142c14c33507e20d7ac12c79d192e183cc11881527220eecac387a3191a33ec5849825173d609e346873102de1f62c12c1eb1bc5608e3ce8c9719f62c9c74c580583d62c22593c60f0c224d8a3cec7390e8e1e74593980507420e94c0f8187304632126a8cde51c520a4c6a858238d1a1cc43e88c991b8e17542cb8e9518f6065498b58219bca0d5c721581f8e725eec630581d84ba4b92c0dc60f0c2260660378678964f1e743078b270c22203c32a8c97191a324c64286a90d9a606446789410dea136461f5819a7222c243078c8d0d1a1cc43ec93df2f9710245cf4b278c1e1e743d086550e8e185439897cb2fa232645938c8d16121d34c0584450c3a233c4af9235116a2e7c1f6836cb0171d143989818af97326464b879d3016183c3d087450e621aac64697cb3033144463057cb8e9a195434f860f0d1a1844222861d0cf2233c131895f2f960afac0bc6110c2611b2c05c6110c1e43143ce416182c24c5a67dc60f0c2233ec6464e9396a20c24584479d8e8e1cc4c098e933016378c3ce8b0903d660561b88b9eb027183c6464e93992e184467dc6571925331e3798e288f3b602c39c869d0e8a183c39893910f561ebcc0a88150bd215b42c5879d198e3a4c6f08e6919e7186c6464cc799e6331c2d58cfab0171ce43a3860f30164a741d281170c2a183cc058211006a561496a809d006a5614307980b0e721d1c94e83a50742604c0ce9348b02b1ce439887ab0f5e159c40a58138e8e1ce4b69580b8e8e1cc4c05836eb0231ce4398856d0f5d602e39c873130161eaac07c60f0c2a0aacc06c25f0419602e204980aaaf73714abd8db2b0171ce439887af102a15b463058098d2a1a743a3868d219522ae19a875104de07ac92b88ab06bd5e266dd8d451b5202fc0959788b00f0024a64558981de5622c02c60f0c22097433c56f984da5be2c01c6930d361c32c00c0bf2ff704ac0d953538512058cb1553018922125461652f581b2593a920cb4506122bf2283d2f508364c0408e83432482096c3c38e9102aa0a1c1f597fb26a60a24399879f0aa6141cb1f57ff816a0252bfed17121f60a4c78c57fbac520a1c11c53ff89f64ffa97ac15525e947fe2f085df23fd4bd601b841b06864bd408e962907ca5fec2019599194d5fee03380150b8202cc0d757f98aca1ea291bd66d246d5fde4a2872f12a15fd633b8072afe73e7c25e91ecafe3480c8fb84b71f4d5fbe3bf85032c955fb6246942a8efb1b9c3be9690afd719bca2a55ed806a57b21c9c39312e93c1e7718f071df20e2c12d8236ac9701140248556a7ff1d5c9ff563d82ce592c39e87492c795fa63bd893aafcf28145048072ad0b01dcb4257e5895a12e4a1757e38d8e1f6268dc2511a3502a64b5923112da228c4b7889110561ad4137833507de1d440f593df25660a641af97c90c4212041298e6080bb017430188d9108602a423142db8db20b6abf0c3f304de1054befc6dd0e355c0e20f9702ada70e840c983a4a56f1dbc95b56a98eb21f0c34e849d2d5158863e196210b25599e3ac87c30a0617143bf96672da55f764b792d0afb71da43f3571da9c25b9e91996c0a84f1824b7352e18c121ac497088b4904b20941eb49678e3a5c7238dc9672fb61c6ca1357dba58e1c5c4b357d987e655aaa84c4132a115f5e204836cafab1aac3e552798e360f5a43ac6090d66123443a4cd1a4f2194a16dc4111b5a087466882daafa71aacae857d184c60832143c349050e0faab82c4510a314ade36b92b6acdf1da438a48bd8ed61c52394c25d073d1c6604080308d0b1f0cb3743d98e521c8420a88bd07b119ee39487190d0a19ec41283d095331d6401a83709037265c54c404d909e206c02680fa99a7167c2d28cd2a883073ca209402ac7b58f43ff5323a64622d2471c6090d66238c91753cd8d824f32147c7bd2e090746125828f03a207b2be7c70b0e1a037427556c5819e0bacb6257cd882a105c5e157cb87da22d2be4c29d01820a6244ac8950fc95f1e20a87e48e471f943f186850e455f162e496b2901709ccb4946e390161b8a984c80b0b864c22704ce0921bd4ff6071812327f95f0e2d792faa7bb1ee436d848d125622ec4b793dd07a15f0636787e4aeb7195c4a856158cae5d6aa76c12b2c2952a63b694a88dc71b8ca7657bf8db616bc3ef57bd8846170c3fd57bb8ada5ee63ab87aca65f1d543718775265d54d6a9a8666abef2034773532f8d7a19ccafb92990e164cbc3d557b781b20cbabdad3f101e15ece2e49148af631afc4069798af5f059427557ad8b4e5eae3b5930caf5310a4af057a789fa59cabd2c65527bd5e8e3b08630af43158c27d8942af3f13ec2b2855083b709640ed82e3046d5e763ba87fea92b216c4439494af3701dc05257998ea61f42bcbc79f0a6a1d2abcac3ff2d315e4e2228512af230354197578f843a324ab4cc28302aa5a62bc6c15502e95e2e0aa9360af132764ab35787922a22eabc2d29b02055de620492fca86b10149cc977927821144a1a57838922))))) (q (q (q (ReplayFast.packedGroup 6 0x1cc41d783708867040c1e9c04108f64e6a1d7c69f0d2a4ae43a287470c221854309925505fe0bf4058819d032e5012076ce6f01da1a7c34a92b90e8e28bcaa68c0e84ef604463040ed9c8e32c407681e58caa106439c873119f61eac4098c9681db0f1c1a78e47122610343de83331cde0fb4303860f0c22432c4098e2f075a0ebc64c8c93191a28c464b874f0ee21ac445a86cd07a625844af895910564c9c48a8e55248e187c30e863b0dea1bdc07683d103ca10cc23a80c904ee333a717c69f0d2a4ae420c807d0d1a38bc72095371a5e0b0417f8033033a604a865c419303d39be1708b509c8f244c2048dce9be3067407c4de9b03658da6e7c68d0e621f4430a93910c1e08443a28da7101a325c67d8de30f4214546304d2f8c22185412e823a92270b844898d2f1c8d369e5cf9805191934be20c87470e620dbc5cf841900fa18446978ded24aa382a697c4191c5a0ebc1be8d8f0326061c0ce8da71b6e359405c958f138f348c43681b29227106430789131a5e3a5c70589c69a5f244c48f9391145e2e7c58483ef17d6303a48fd0cb1931244e20c96608f671b3437b463f9b0a367c31c8d92897754bc6d842e180fa184430a82c9047e0b842168dcf1be10b8603e82c90d3e1d1c25d82e107d2603c3088615047e183c64687b31b960fec9b0977c897728cc517815a85c30b2403e86111b9e553c1f6874712265e2c3088c930ee21b6403e860f191a0b2430a823f1bd234bc5848e9304da203464c88b525c2258444b932705c218fc25d8c5092271844649860f191a185420c87390e8e1cc43d586551cde247c48996f516125f449ef9814adeb1d1cbc5554f8d3e1d1c30a861307d2058c0af8a33145e00c2749ce93192d5416a828e7099e733cc6de55059d0218e46fe4cf39b6218e46e24419a4fe106467983671d153c1624084871ccd39e630886152a3d381e2368e6295b34c5c6534419b01604fc7829505083201f434a868d0c22185430987310f4a1c2c38687d304ca037411d95db2bae017c018926515b2381c31c8e789e0b10647828e98aa9b056cb1455318e721cc486b55058c2a183c6798261041a4e44745834f083254147358e99102a1e942e78e8d08fe04bc08188f991f21582a82ccfb192d33ce6798f059e0a318286ec2652c693c163a287310f4a14426f2ce991cda186c6f24e95aa863712679c4190c1e3a647368cf31bc9373e3d98b509b9b55346d24beb8d3e1d1cc154b278d3e1d1ca82842c8f675e3c5ed441988321d14307861308aa1cdc6304419883232122bfc60f0c22553a20cc4190f461e9c308807d0c2a09a411d857f0d2a1a7c18282fd0e721d143a38731302e35e4a98956102fe58842a68bea8aff10643d187a70c2201f430a826904761ce434a87450d3e1d1c3988b270afe1c1c17f81a3033a065c3d98dcc8aff1e8c3d387390e8a1d1c3989531031e06042bf8dcdac422fae40d8e9496cf303c2088bda883310643d3879d8e8a1cc428a457f8e721d140c781870aa110663d1861100fa1854134823b1c0e15fc20c8b668aff01f45f544198c225e3a10dc893053901f603e879d0e721a54346880d146628bc10d870d304a448210dc07d27222c245178a330c1e18543ce8731101a3c1410686950d1a086c38884192186035c6a844198d2a1a343ce807d101a086c388927f27222c245188a2f1466183c64686150e623c1410683770e721eb420c857f027232ac5cf97f503d602d46eb8dcf1b5e30fc2238dcd1abd10663ce868d00fa1cc440687390caa4e44584860f191a1f4c3a383a3285a103cc0e8419181e5f2c6a9d3df2dee538210dc79d0caa183c646807d27222c2435a8a2f14661cc4406868d0fa60fb439c821b173e354cbfa90c321b9561630786153019488e6a284ad1cc915fe03e821b8d1a5bd203ec57f07da32643078c8d0d6228bc51992232b0a01f43ce86950d1a0eec1df97f50f462e7c10d8d53860e0c8c18f8b0916a207ac9ef826d1aa515fe5178c991466183c64692232b0a1e74ac383bb077e5fd45cf9833064615fac19d58524461e8c5178a330f3a0efcbfa8c990d2a1a3410dc71109ce086a911c07d06ee488c0878d9ea4471844649807d0c260474637847324463142b8bcc992e2e303a9f7c0d5055e05b420693ef2c9d60c66a08e490956393ac17c68d00be6092b52cd391b660a4c6d74e3d8c2a184c03396a49bc338f41ab8de0b05b097411c58138e8a1a7c3a3868d0c2a184c160809d02da5012ac2cc99145e561461f81610b3231eac04d3df119e257c91a50cb973e28bc34a869d0e8e1a34b8b83f5181e432c5844dcd849a09446e650dda1ba24b2381c7390e621ebc38187acacc31d1c398836eab9314642ba52f3845609aa2bfc57f161101f639c865500fa1cc43ce87ab102632c66428c990e621d1493f851919612aa63078615006a097c554820c99731844309853f08e532c62cd8cb09567056c1f5457f87ea2aca03ec6550d1a1e7434a807d0e1a1e9493f980a8437058465c407d946628bc3078c8d04ca1e7464c83bb30260c6c97286b107762e7c5a89809181e5c5ca6986111926259410d8959248e257c4b086d914621d3435887b70e8e181c19a8273126e0f5c495840f00fa03949798c6f2cc210d42bf95c8b0270c1c1d59813173e2c241fa88ab02b2303ac15c15b07d1) (q (ReplayFast.packedGroup 6 0x210401f82e10c1e1854a0080d51bae090c65882af02da0c946d482c900f605bc6dd812b0c06210c0524cb18c2a183ca008dd70e0a099410f8df50376496442686950d3e1d1c3988e4906e60d6cab6828d2ca602046d480e501f604ac0918dbb1b224bd41ba83048e0b06ec92c821f1bea210442680431962375c3828dbb0256333c019807f25aa038467d8e491c5f0d6c07d4cfb855e5062667c21f1bea06ec92c88411962375c12182e1007e1c146dd812b0c0621c494b8d449963010c13281bb19fa183c30a80351d160834a00834f051a3514a309565024636a4ac48d908e0b06ec92c821f1bea375c3828d4517b72f6c72482972ad92f6e6a281bb24b2087c6fa884119fa05ac6d492232c111c160b794190e0a3922420ce650c1e185406480bd0186031c7098d671a8a36ec0b79401283239246eb8705851a55b210fc2e11cca096c972821f019202f470982eb1acd087e10f8e79072236440918da706ee4c3c42e9572843f096c97282c9043e217442287051c260bac6b380ab096e605c73147059cf2092c967441986ee55ca0ddc8590376087e7178e78837737d401f821f037636440918e6f07f2209c20c8e65018635143a3860f0c2a03240638e131b760994a00816f0276497a20cc1bb1b22216407187390e8e1cfc30887310832399ca9d846f2b5a398a20cc1bb1b2221643a28731027e24cc28e8e471cd2179cae443f98c22184c19b87a71cd611ec70343378e721d1c39f86110e62399c23c953b08310b8619b8e64837721041708e5903760fe43828e12956702dcbcd47058e0a099409b804500e6061c0ce80331b76359c6a28bdb2f351c163088613019e037406a8d671cca3514a1984b71c0d0fe61708e5907f2031465843f99bea0b8472c8cfb1cd62a646e7812b196106ee1708e591bea06ec70982d115650cde24195590f4e399a0ddc2c905c2396410f884104ca0dd41a781bb066e1fcc736433784ca37d439c86950fee45243d187050f4a0cb47358e67016a04bc6e741bb80fa333c0ce81a1032636ec6b38e691b522f6ca0785a903750b8609b821f1bea103c19b82c905c20b3c6b38e13019e4b0c03e82650592103cb2783c507f25f32961c2651b2a0cb2865c6f30f4639aa19bce6d1bea0cdc7098245007e1e8c7358a992196209c06280bb24fb36ec0c28d66a19704bc716c7a51ccd0cde2078df5007e1ce434a869f04ca38b403e87f90ffe1e8c3828e6b0f4a09244038e67025e209c05a8337065938b67368265081e04dc10f8df5007e221430887a30e0a39ac1e287a50492399c09788271c5a399438490dd302e0fe47318639044a104c6044e2d8e8e183c30a8731018e030c6dd8d452802496a10fcdf5110a1ce434a83771c5a0e3486587ff00fa33ec735824924fa18e473192c3043e073c967d5871bad4b0e72c87390d2a1ffc03e81370d3e1d1c16c82cf082a359c7098265019e4b0c0c883eaa58727a4932527d9cb218441128223059e10540e78e131812375ca1283f92b09432e737838d1cb20ddc44295871bae073ca65819f1acd39be1248cfb1cd538b61bb88591c59391e28e86110c26149c2398e629c5f0e441bb8e2daae636426e7c03f0492209a6d3c03f007a37d41c88d9099f71e8c7364ccf830e061472c82e11acd32e600580929963061c6dd4bdb81722ace0ce8d668e0b183c3088a990e0a39aa54ccf0508f6247e65c8e6292271d1c398980f06de509244dc0e326b51ece73385f71cd91dc60b78e488e0b099c38286788c0f56141468092883311bc73143e3852e500a18cc24706fa087a188c3050c3e0c02170c6110c2a0b2416c823f1be909de09880c511360c420f2c0b9018a3582076ca1d27be25da03ec31904ee03b4207807d0d2a1a7c5a882e103ca0ebe021804706090b8634a869f0c224954a1282fc83cb0ebc13b891f05c203b403e869f0c1e1a3430886150ee20de40f28dd11bda49f46d341e584ee2e7c1f18c0f063203b42078b51075e106403e86950d3e103430382fd1a5e54ac0f294388c0f0ebc64c860f191a1ac413b8607173d1dc61d78c990c1e32343588277123e2e7c03e83e3181e0c64076840f16a21064716840d0ee2181e183831b192e190496786068ee31a5434f860f0c260bf46978e4108aa54921f1c0ed081e1a7c3a392c286330b84076840f0d3e1d1c2088c0f146628bc559427785c203b420784190d3e1d1c54c82770822303c5198ab284ef2d441d780ed081e01f434a869f0c220f8c92a82fd060a561418d83170632010c65882770f4251649a8980a87c710643a3873106e10ebe20c87390e8e183c30a873127220ebc6e787ab2fa20dc21d7c3af07c6100c60743e381da103c34f874707c6303a33dce4106f238121d7cdcf01da0b842089391081e106434a869f0e8e183c3988b51101a58ecbeb42e180fa2f6a076c07d17b60b845a880ed145e0eba303c611192633ec3d940ed8c22324c3b8860f191a391c64c874d0d621edc076830712260fb43038c0f067222d44b0895f12b2245472a92470cf60f441378b090636325c67d86f6996310644e2c7390c1e184439890c50f55187e308861504b208ea1d7c3af008e187a25dc4bb1b69187e34a869f083e4d341d74277902a106413b43af8e8e5532076c747083203b430f8e6f075e2e7a30fca9913890ebe20c807d0e8e) (ReplayFast.packedGroup 6 0xcdc73281bb1c6204b4022836f0afe21443b881ed1ace00ec4138cfd0f66375c1ab95a901f636a4070891f0e33185430980330e311ece19b8e650ee20dbc0dd8e31025a07b46b3803b104e33f42bf8851008a185430980350f660d3c07d80e101ca00c46d48081123f351491189048f6706ec4898e13007638c4096860f0c2a4a74a9b82111bea39ac146953283db0cdc73287710afe21441b78045037638c4096860f0c2a1ecc70981ed1bae00d4ac48da901ca03ec1a78355253a54dc1088e491bea39ac14682b51b9e351467e870483db15fc42887b31c260cdc732877106de01140dd8e31025a0d5cad480fb1b52000c0079589104e00cc92c8d45052607b23d9c1bb1c62244c6eb95a9032236a23b8c0bd018e49f22bfc3371cca21fc2bf80c9017a21047098d671bea0bae12c82eb25c915fe19b8e6506de06ec718812d261e00fc6fa8003037638c4307857f253a375c1ab899c8aff1d1c3088731069e0dc4a5b837724a90dbe2418477123e399a19bc1bb1c6204b43a386110e621ecc1b78da901ca0cdc1a7837101f6244c4258e131a4615fc6b394b706ee49549f08df48aff0dbc6d480e5037638c40968337069e03ec42988b30e8e1cc41b887b30c2252dc1bb92551bea556c1be8e59033a364219bc36f1b5203940dd8e31025a15fc07d885311661ecc0dd83371c611c1603c80c1012515fe1b78da9037638c43d9812d0c1e184430a861306ae0d546eb8e49122654dc10882b51c2639ac1468d45018255943b8883686df06ec71887051b760dbc1aa816b1c910dbe0dd87450e8e1cc454c8d4506de375c1b8857f1c9255f414b851915d10dbe3828dbb153206ec34f860f0d1a1854489836f042205ac161436f83761d1c398836f0aff1c142bf4a998e0a05a46dd4705837638c40968705018a02fc05c8e131a8a359c489803302da010c0cc95891c1639a46c88e4727f51c160dd8e31025a1c140d947b38c1e1844120825504a239ac70987070cf11c160dd8e3110e20b1c6eb87b3069e1c123d9c1bb1c62244c7098251025a184430995371cd61dc6a438e068e0b06ec71882c71bae244c709825110e222bc19bc12d076d0b1e43888af025a0934163421f8bce162a0ddce6d066e384c10f8dbb018a04ac3b887a31cd6094c0dd8d9115324c3c47e87a51cce177c2b041bb8376181e42680f087f301dc04942e18582103210fc3371c260b8410f81bb19fa1a743a2868d0e6205ac0b48e491a8a14643ec82950182024c03b8d670332162c65385f91cd90cde17081bb109a183c30a83371a8a00cc040940102da375c724835b02d236ec09580fb01c2038c96a80451b210cde10f81bb19fa181c1fc8d6700ee0cdc04943f987f20b840dd884d02fe36ec09580fb01c606446c8460785c202fc05b8dbb02fe359a1fcc2e1069e3a2c6eb835b1c920fe405f857f82d636ea1fcc1bb19fa0fe404980090afe1e94736457f869e3a2c6eb821f0afe39ac12787711cce3c14097882c87f3087c19bc28d07f10b8610f81bb19fa36a41708d450e0a384c303857f066e39aa303c6071b7606ec6d480e5043e21343d980fa866f06ec67e8da905c235143828e130c0e36ec10f83370f6704bcacf8e668e0b03043829564866f181c6dd834f1d16375c32a8337043e036c09d8da905c235143b881bb19fa09941e287b3016e359c0218cab272232c419682eb2add32c6384982e99575b14ab747b3849e559414681eb21ba1bbc3344337843e181c6dd80db1b520b846a281bb19fa0154ab2828d0e0a384c13283368c0f36a41708d45043e06ec67e9567051a1c1470983f984ca037419bc32f0e1239b2170cda901ca1dc410f81bb109a181c6dd812b01f60d3c7458dd7066e0b84125824f1c2615fc7354337843e0cdc3d38e6b15320fe219bc0d70066399c782833708f239ac09b8e6304d249923b8c03f1b4e39e46fa46078c0e384c3d9877101ca06ec42680fb069e0d6c7458dd68f6704ec10f80d7006606ec92c81231b2249a46558df504c2375c0b78e49052255b2303c21f006603940dd884d04ca181c07d812319563642303c6150c1e50046eb835b0ee10b8610f8da901ca06ec4268dbb025603ec1a78e8b1bae0d6c72482e11c2609942bf891d0e1254c4c1193ee85c336ec0958da9018a180c42182e11ace563c16882d51bea39641c58e7885c336ec09580c50c0621c401987450e8e1854309804300fe00c407c819f1cd206d42ec8e2d1cd9087e0dd92590e8a1d1c30a86131cca0b8410f8df5007e21043038e13048a1ecc6dd812b199e396465882d11ace010c73790cb006601fc6f88030a19739bc3d9821f1bea181c7098245007e0b846a287052f1139be3038e13043e37d401f81bb24b2210412287b31b7604ac73282e1199e396465882d1032e359a658ce6519620b848e74ccf848a00fc16791cf1963432c7364bdb895a02623d9c6071c2606ec92c821f1bea21044268cfd0e8a1cc45ed8d4502d236a4c138519262e512c3d98ca697b70244382922301311c163078615051a0a4ca108dd68c0f06ec92c821f1bea210467e87051ace32c46a280770c0e36ec049828d2b0a2f6c6eb46078e0a359c6588d4500ee06ec92c821f1bea210401f82e11cca33f409586071bae2414121860310e2210c05384cb036932c63828d6704ca06ec92c821f1bea))) (q (ReplayFast.packedGroup 6 0x39c46cb87390d2a1d1434f87470e62005405995612d6605fc73f855700fa5884293886193f2295240cc55b016a13aa2adc1e5018202dc0618145021618442ad8861103217d40dd85e71b0235646d98dbd1b861c1c1758527095e33cc65948198186051440c486190321ce43a285e7302e155a40ccdbf0bee3a122adc7390e8a54e40f280c1016e051408584450e8a1cc40dd88611182156c40c8d809183042c3088dc11ae2387c2f7870705d622246ff84af1965156e2e780c1016e05140288055021623046ac8db31b7a1c1c17584310a4633cc23288d111ee156a460c10b088a1d1439888198bde222440c4861837607940618d971ce239f4291810b088a1d1439888198a220fa62578ca483df54ec0dd41e583ca605c6a341e59a6a57740a28d391a9a07940c68d3283cb353408584311a6a051469c8055088a1d1439880bd0176352469f85ef0e0e353c28c81e50c3634ecac2980f2722329c0ab817883cb042c22688c110aa03c20a2c055016a042c05f80b903ca0514aab8d330e0e0bac6a78d3d302e351c218863903de34d41f48d3701d6206423288612a812066c0b8d470a4e148c6a692811a950fa608598171a8e10c40cc8d4d0a4e255449941ef817e05140f295570e0e353c05c8d3305d634f4c0b8d470c720fa4021958903dd0fa6085860f0c2200d440c8acc83df051405f81e5017234cc1758d3d2aae1c1c6a798171a8e18e434f87470c2234dc0f78d4107d230241e5819d1a85206630d8d3a83df051405f81e5017234cc1758d3d2aae1c1c6a798171a8e18e4085860f0c22603c69d861b190d05160f280c7016a05146b38cfb00fe0bac7278dfd03de185430794011bba55b414680a083df031c0a2861503ca183ca008ddd1ace010c019807f25aa038467d805110fe21447178e4e828b18540f2860f280202e408587390e621c1c0a28d751ab6186cc0b881903de187c1bb88cd15d21eba466cd711ad2042c9ba8d5483df02e40a28819302e35a408581e50e0e35d430a860f2802356c30d805500a61ce43988d5d0c72333c33287a9124e1c2492c90dd051a07ba40cc0b9028a605c6b4810b03ca1c1c6ba86150c1e50046ad861b006602d430888191aaa19ec6ae8639159e4d1c4968d6306fa2fd240cc10b01720514c0b8d69086207943838d750c2a183ca008d5b0c3600cc02a80b5008a04e403982591aba18e440c88cd0899206602a8053120519ee023861f268e24b20a2c145008600cc03f815125a90516021803300fe4b540f282eb0e0e18543079401009602d439c87470c22369c05982c905da248433d9817028a067c08b88192d66372c6ec8dd500fa18e4604841317a90516070810b0d3a1d143088d7f1b0636146c9863f039e10c4a578c090b22051444248198cf601fc0f2804300664b540cf8119037601fc39c80b501665acc03e87470e621d14b10810b0c36010c01992d501c20bac307861110320d6c6d18e511bda392c55e86391a3d368e03f80b5055e028240cc05100a6183c07d884b10a2218c43f959d03e2368c700800b157a052233dc1e500fe02d405982ed0592010c01992d501c20bac38386150c1e500402880531c0a378c72f8e990e12206407d884b10a2220c43f92a1280619ec14690dc9033185430794011bc60d6ca95891d1ca50516085860f0c22073c30d8819028a347a710c43108c1369e03f804300664b543a28747020a03e26d2d68f020d07960628da703ca36940828043006601fc96a80e10e8a1d1c7318e21033203e2731c5d5036e21b442b95410a3a149c0dd8e149b4b362438c8da51cc6399671695c09cc736240cf85d51c410dbe1a7860f0c2a0d541ab8e4f06de377272cccfd109a601c04a4e49818a06f2723c0e52b2938ce23b930e9c6311ec9874e2d909a21bc0db4e13aa16040a703c60f0c2a3894a008a369bef48e4ab94df59d1a093c6ef4d919b222ba4a9e4df181ca20b26e9c60f0c22374a6ebc26926a1374e38186789b771a5434f86110c2a096c11c823b24d20e2c06e93769b53148c2ad44e1890613849aa855a9b4f031405f8d3e9b3704cc0928d989b23010401f8df69acf031cabf4d458cae3242698c07f010e05e2667c7390e621eba663c12327f527e62d489f8996305447194cab9072024a5fcc12329392fde2bc852728611c1e30786110e0e4312574c3911cf1042e93f810a95331ac43a68dd2948b3a646638e84933b48e4499491f948a27e2444cd9b1112147c2908d92911339cc2938d988e3301140778718908350ec04947b390ae5c423b8c7390e8a011402485528aff010c9dc439d824a03ac1ce44a18c72302219bc70929090c6616a8b3885a7049c1be8319076a222445841bb8c22184c239410b8376042a0f6c0bb05aa563a0ddc1bb1c6209441268e131226375a085c3371cca06ec718812d03da364407182d31a8a128407d8851021621fc06488411c2637d4496861e894306ec718860f0c2a0d3c1ab83551bae39241b7c2b504210b4e0f68d9101c600f419b8e65037638c40968d310d2a183c34686150186042c07d834f06ae0d546eb8913253a54dc1088e131bea50b473595590e1e0a349c8837d0de623ec5fb831317f2128416982cb25c1042e071803d1cca06ec718812d0c22184c425885110ae4c3caac84771cc611cc28e810b06ee0df46978df483db) (q (ReplayFast.packedGroup 6 0x13d4528876b157626843dc896d1caa0cd4b5d89ec919b1a8453e80372b3223345498595151d23363508a7d0c122aec52888cd136a2a943a8897b0d9e1b545618e23157d25ee27a8abb136a29443b5806b00d2019c21387b90fbe25b472a83352d7627ca466ca510ed61acc53e806b00d2019c2138595119a1f7c4b789152bee2abc26c86f50caa195ca408aaa919b294436786d5155e388c5554847908e210446688eb12f523363ab88cd139a166455b497b9082211c3ab8035006e26044bd8ad3272e26224bdc97b1439260652880372b3228a45058a5112d648c440f97d9246a266c71f89e892f71d5c01b80350c6a1b144bd859914d626024c1c035006e260c31786350d8a261a4e7c03d17f1211e034806700d6211c430c6a12fcd211e430803710821d5c42389db0a3213f44eb85951399211e50b8a510eda1d5c3dc89cf12d6274c4238a7d142216544fd48478eae00dc42385951499274e30480370e9a22d42cb83ed0a3213cc3a484fd12965b4419989b0939f294401b959914aa29443b687df0db62802430c8410d4229444e7876d0eae00dcacc89592442274c55e8a250d9e1f7c3da886093a7294452a8a510eda1f7c98c86db14c521864e98860957b1b9401b9599003611acbf549d38b4e16b455249cf806e56644ac922114a2274c96889ce956f29ac4eb4a6fa46a266a4c1ca6f13052a8e2079320941728049688a0a954343fc9054a8d9cea48b253ec4fd006e1d7428c4a738c123a6a528c84114a228ba537cd6b15a129463ba8a51220a5acc2e188011422285c2cb8a2894d700dc3da4a5da0b60d6c8424a598e921462396c72d0e761462528c0370eae1ed24f1c24f13bf1204a4f49558eea5f12490c3fd1bdd23ae3ad8a1c919b277c3ad89e2908301a403580672fcd19ee03b80b710825e6a2a8c609125e223492b44278cf601cc2ce8a59084e04742a889212e5a29ca2a8c59d0cf601cc00d8425084e04742a892b112aa11b2213ca590cf601cc2ce8427119a29444754a5594d629542d38a5c94d716a42d88a9294a31674535949114a129ae2ce85b1292229ba52cc67b00e616742138a8d14d629644668aa1156e169427e96731591296633d80730b3a109c5358a8d2f422b242d096e3156d24864908aa50b5229624fcc46d0aad2556a4082350f4e0e7a490c5a30b5e29722a8c787023a1544b6387492cf1240e9ef83ef1a2123ae54785b114b1233647585ad119923ae55085af14a9235e0ab8172919b16ac535475b8eb65ada33dc59d084e19ec53680490b3a109c33d80470086011421281ad257e2a8c2d281c31595230602380450e921cec1d44819808e010c3518699060919ee02180450b3a19ec21281ad2a22206452b85ad02ae296a40cc5a90b62070c54a467b8092011c022859d0f0e155c3a48425075118fe48284b711d5187e06884ec8aff057c1a596288ab700ecaa44517a78a50fcad444bb82e605d415d80a087d302f44d441ef83de477425b91d483df12f425c91d283cb051408584450e8a1d1c30786150e6207940f78d8102d205bc28c80f91b1e11946aa80bb07d236246cf94011b06496c30d955e87d307bc05e80bb1b2e1c1c6c4437386fa57a2175d5631ac202f470d41ef83ca00cc0a2810b088a1d1439881ef02d205b428c82eb1b6602ec6ac804319610bae0a28db703ca042c22287470c1e1854398940105d636bc1b983e91ab107be0f781e5028a042c22287450e8e183c30a80f908ca145c6ac80bd017636fc6d994010e0e3a5405a81e5006619ec0a2810b088a1d1430787310a3229f408793470975145e3a281e50216111439898270a32187a0f7c1e503de0bac2ad857f0e8a1cc4c13810b088a145c30fc7450d3a16440e18ca68aff05140288dc101c603f4425953b0376215cad68dbc8ab7185430794010e8a042c22287310a2e05143a3816902da36bc6ac8db706e60fa61ad80bd174e36fc3838e9485d7079401987450e8e010c2328cb101f107be0a281ef1b82038cc0b8dbd0a460fa20f7c1e50d3a1d143a38169304e164407c846505d6156c6b8852303dd156e28e80bb1c3e06ec2918e1485d701542ad81ef017654ec17541ef83de35a22adc74500aa1ce422d855305d602ec07183e91ae1119601986150c2615fa1f4c055042d0bae3a2810b088a1cc428b8e1f01c65434678859719d5079608584450e8a1cc40f280c1103254ec0dd82eb1c2a362470f85230a220fa408542eb91822064a9d81bb0ab6079405b8145016a042c222860f0c221c1c46682eb06ee187c4818d811ab237046e28db119e636f41bf85231b72344caa18197301e05c2175c1e5016e1194175810f1aa9119646688c10e0e2064a9d81bb0ab60514028805500a602d4085863f120637046d88cf31b7a10c42918465249e235c00795a292071c1c97582650e721a5434f870921ba0cb49c895612d66205231fc8c10e0e2064a9d81bb03ca02dc0a287390e8e18446c08d550c7e062c1d4818d11122fb2466c8c10e0e206466748c19032079406080b7018605146df8d6f1c360bac6fe8e7d1b2e1ce43a28747031639741d4818d06fe39fc2a885211799206640c81e50186030470d80b71ade05146df855b016a0bac6fe8043027a365c085860f0c22184c23688c1268e01cc71c892d04be099c1be8ddd1d02541430d8bf49183) (ReplayFast.packedGroup 6 0x1ac55d823700be019c517898d13920ce4208803507560e04510965f0f46006a01ac05f084e263400a8abb139203b401b803506d60fb49918dac80cf03b42008a2f144a24d48a4405f80be27a201bc05f13d2005401b806727322872033c015006a00dc033949b1439019e4bb80ed07e6005455d805f0eb200d401b8a1d0c661af433689211449006e213801900364bb44c1938480bf38fc00a403390125ef200ac9fb1402211c00a82ca802f12f48b0401580be00542668a24802b019c02f842700d607bc19484ed002a02cc4cd8033002e26d414982cd1d51005e35d826d00ce017c213806b03de0ca436f848d09da266c00b80351c3a433c70c835d06b64894b28893f12c21be43e58ada859707bc02f8017130e0b2c4c442cd884e00cc00c80351db63bbc1ab82d505a23c1a0f7c55100be005c4d88adb059a132c56182d7081e26ec0f785bb0b322aba0f7c06700be13b42a88015084e02cc019801b006e51cc23681ef09563aac25a8ea69377103c2a884270032006c03584b9096e0b642e19473047211b489242d7936226ea166c05f00ce13b400a842701660b344d8805f002e2b6c35b899b0f6e019c27689bb081e0b5416b89c12de225642cd94d30b322b0c4fb9633155d270602f842700ce01ac1968e189377017c00b8adb0d6e15444cd95d1267a27da4dac05f00ce13b40198035006e43ac2578eda93630b2c07644c38d5a0b5416b93032de224f2165c4cd0d5a019c02f84ed133600d401b87b70e9e0b2c3e584c3095e0d6c87544c3806600d41ad8eda859b00cc01b8f8d095e3aa2165c4cd0d5a1b7c246806700be13b42a88015084e02cc4cd801900d625844ac88e7122a1be437a8655059a130c6b6845b2de25ae416582391ebd0b3626686ad084e006401a806b05aa0b3416896f11bf6396c6ed823707160d5c71b48938d561b6620895d080bf017c4cd40ed802e28a202fc017145228144fd8757080226c44238a2f00d6109c00c82370afa1edc01b862f002e201c3ba805f21ae1b0432a8a1d144225dc076860903d61b641368892916f53840f59247116d26c62a889a7900e23b200bc9a7002e109c033806b0ea6246c3e986c7065226344bb8a250612269c00b8033006a26b68aa8ef7052e43524d3c8010aa1005e20480169243109c4c68977061224824d0c78108525b0c2e483a10d32583a4c1c5cb08d52486213898d144227a44e482db84e60b6a00bc4030aa21dd44008753002e10a43ad48618da64eb23adc7f90d161f42034c751278d005e2a888010eea1d4c0358069078a1eb486b8019002e0d343ad88612f6219e2430c5510eea20043a987bf084e006400d86110dce4e149b4928f08d51a261ab835b230115462008a2e83df07bc7c68f8f096a3e2a203c6b50aa110062138067006a01ac423868913060cb45128861080e105c20a89c913d22aec200897706122682203c8470d12260c4308a25084e019c035832d0dba1f6c0198035080e25dc18489a112422aec4f489c9085a4dfc77490cc9343285c3ad8a1d144a109c033806b065a00d44cd81eb13f613c426c90ce880f211c344898310c2285c512842700ce01ac1968035080e5964200899b07da27a449b932b12e65f042d48a0090c3019c035806910c126063a9880f0fa925f6256915a8d131a24514897d07da246a4bec80d1302211c36e89a1133625f41fe89e926fe2aec4e449a18eb628744c0803503d643944d0840313d1268635f8847130209b436e841529c2268445d8769112e379c51049a1866a50a24c2c403123526064c086891452246e35f87531235260634489811451260e3448a289303102c4bb497d8d7e1d6448dc80d0fa5101e213806700d6101c196965891d70fc435046898d122812350c41512f91a2634480370d421d5c28c84fd0b32166c55246898d4200dc52087570a3213f42cb8a3c89471dac475421b894612bc10d868891270fd435b8911123624bc44984a7053925fe37097ea92fb09ccbef497b87e61c6a475c5a70fbd233620a93da908f109c4c64841866629ca3dac0a92631109e4238841119a28a43ab8037084e1ed401b959911d61d5c4c186ab12f62aec4be83ed1092343c13c95690d8a28724bec6a10f961d3c4da85971361109e4758757006e566455d806b00d2019c21386b112f622d435083ed0a261464424874909fa25f430b8a510fb600d401b806b1a1e35ac33c88150b9a2a824bed481046a1e9c212941e92f701ac0348067084e29444b08959122a488498c897b12fa1b3cbd597c112fe103c13c932092fb388c512497b94a2261454d8d6b2f562b52475c0372b3201ac0348067084e2944475897b26322a6c9688a6292f72aec4b5881f14dd23ae35c8abb00d601a4033842714a2388c70694810caa23ac4b7896b103e48d44e089bb0d9e1d34b1188b491d723acc0489c12f5626b2475cad12f562a5a466c841108e2aec035806900ce109c52889a7150e23344be923512c225644159221263229fc70694812f4a29e2466c84710822a1c4668abb134e1d3c035806900ce109c52882791ad62a0c36786ab0f961c544b089590ed224549108a7f15461f92466cabb134e0fb41f8884913e1210642388eb1082182455d806b00d2019c2138a51006e566453e86a1119a290451d89a1147a1d444bd93192f5a291c7118a4a92f7)))) (q (q (ReplayFast.packedGroup 6 0x247e07280e31f6119a64cb8668805b00b4017834c903701c42ba4669923e206c68e43fd8c36120433442d3839e0b4a19ec759067a0ff44694e5f8e9e0fc4a544e5d8eb24e7c1b5873d067e5f443d54e5ba9064a147114e59893612740184e518b8217fa71fc5c9292138de3488e3382ae580a6a1c49b1a8538be3a5927f0a2101b603683c49c470cec1dd83709c43195c9ef4e1b8696057c1f24e15a3660d6c87b4e03846e096c12e87aa9c03098c13483709423106c5084dff8cd65bba6fdcd3f2d5e01ca66acc550b3230ba026c3670415001e05f839c800b039466a4003800e00140018001009a515a6f8c0c1261d37be01e945f08f24c2a6f6c6ad122a595c4954de7818658224abc60b08be255a340c3f10d01378e2668b3e9bb75f3459a841316713766b0684ab2931375607581489b8b30ec1848b3c9b87203c9b24dbb8c1e1d543a54db78d8a51726d3c33b06d93696122949510860294004800b1b492f9e1bd810c939b10549fc497192e223d4999845f139925c62d1897117ce1f92650c7770cda1d543d54be78b4625c4be0859717ce1b6c2ca8ca097cf369cbd889710b462f9a6d3d7b10b4625c46d38c9097cf4bec3f2890d17cd36b63a9866f1c06540cb4891210f5204fc1654be7ae2a388c5f34da78daa5f6a6cfcd9f0b5e324a6cfc59d2f52367c6d3880918fd369e2ce8dac9b3f16746cf8da71b5b1b9c9084da78b42312a6d1c2572d11367e2d085a318a1367608692392bf5365e04280a09b270c24b234d898f765e0a6c3c5df0bba42926c1c809249135fe33985469aeb035c2764d719d7a3c742918f109adf09841e246e38eea1b8a0e3c48d0d5a133425941c5838a071c039490792a24b5c968489f920e227a549c417152535b601784549ad7002405e93a9014d35a65fd83f11715359e07581469ac70df4b404d61aada0d6c43f885114d53576122837d06aa52da6adc23f005e11b26aac0eb1a46215cac78051020d23963b7845f0dae16ac24a84f511ca130200ac0151b7532c600a8cb09a9f00549a54d4d802a56220adc01502b52fae00a8bea82c300540b04d4b802a5fd26a3c0152ccd350e00a96a89a7f0054a664d3d802a48da69dc015265d34de00a94349a6b005496f4d33802a5c3268fc0152cd9345600a968a9a270054b434d11802a4b6a0acc01502b133de00a967c99d70054b1f4ce1802a590a089c0150225334600a961a9997005496e4cb3802a58724f2c01513c9329600a91ee982f00549a34bf9802a4e52046c01501192fd600a955c97db0054a8b4585802a16125d3c01529ad2b6e00a938e95ab00549c64ad3802a4faa568c015269d2b3e00a921c959b00549ab4acb802a4d22564c01521d12b0e00a90c293ab00544ea4abf802a33da494c01512512af600a8cca9577005490c4969802a25a255bc01526252abe00a92f692a700544a94aab802a49a2552c01524c900c600a803080e70054039497d954a12bc4be4aa59dde12a47754a93843a2a4a551c24504a24442550cf030526439254dc7452e6a042a54bc7c12db52a4e95b92d72d812a3e11e93a72a45252e30487510666252a44ac8952fa908e637586e704712a1e00a932c9507049c0834a7f8ef25e5a50ec041143901ae241806a93af1ae44eb4a7d817e3962169c24705a529e63db92e09037173c40d480b8f76202a4ddc041137516ee26685ba87d300ec1f4490384de240a455c3ef115529ce34c8cd087b31b741ec4a6f8486510221dd4eb087529ae09194bc94c70394aba4a5588ea3882019c7750065294605c958e949b108cb1e4a4b8eb2539a1b6c75906d927c627d89f08b8b1714bf749918eb22642523c7b72d2929063dc973e947b1d446ce4a3b8d225b82517c7bb2d2528a60ab967a944b011cac14a21802a099c67b48c3ab76176cb41401b8956230c41b80950002003400d4a1d818e38ca50bc12301c6149c4648ce080d7175c0354681903e48c419a94d30d020f42508c0150eae05649a9815529ee0a1c97b4661802a1982505c753259528163a987d89403100c32349fb94ea165c54549f789f6159449a49f380c2007420580a093e3012402285650ef2154a4f6d3650f42498a4f4c5230c49279e02480450a064a1a4edd01b096e40824ebc26f07e649e43e54517839e145a1b8c75906e1274e68a855e939b1b6c2d484f5092a14ac2ee84c093930a5438249c1802a58124ddc47b27e926d605c8e469193211446480a7001a11824d8c0e32b59266e12582cf254111362188475089926362fa948893130ef4a0f483f89f61de441f49878f0e04742a9472f8c761cbc2604983802a1cec3d48fa104d24e2a4bbc39f27aa0e8a49ac7570a29248605f9608908f11f424291d68dbf38349de41b98da2245447384cd037116ee24686d1098115461da92710219109e3bc87572ff11006357826d06120a621c0c3ef04de0cd40f587510d6a25844af8959105622444519247245a0a64be4982907ae1204128812d1be10d763ac94aa865304a408442d789b2133460b42cd802a01cc9a382670f550b2e00a80dd011a4d1c3d541ef8dd23834b22951b2c8103b635e867328b901ae09785210abe279c4994067802a01146c3405f817a12dc05540378a7e25d40168472806b0decab9401b895611f49b340198d161a6c1624015806e005420084270032) (q (ReplayFast.packedGroup 6 0x1bcc8bf8253211e460477c829502f21d649cf833b0e7a19248228ff9219a01dc0bf8f78a3031d649cf87490a320cec39e8649069e05a482180e513ee41140808ff910a2048c71893732319423e0f686f324ca3bec1a7908926ba447a718c0411c613bee77d80db1956465a843caff06122d1a77dd2651df60d3c8c0908e9df71bbc6558fe3080a102493281ed24e2525c0b9908b0dde27dc2b88253069e3bec88f908706760d9492f905b1f820a4c4e7865d03e5421e3ac8a9b102a1f043ba80f728ee396c84392691f81392609581032536392277dd11f1d9932ae65581c303da1bcc93285cf069e42249ae8e129957070c2e79265069e1bbc6ba908b1956423c709c12b1c2532ae93286ef03da35d4845925b0812173c1a785f329aa3bea000c12f090e040caaa8851000232aa845c0c501823b3277dc2531df64a1c095812f21154a1e0818851109a20e443781bd2116121c98780011456284c2cc80949df73b3477d84872b7d496e92d817aa4fb1bcc1838f19236e272461352798a1a3ec2938c759291a1eba934c481139d49961a781ed04a63e1a92fc0ef023d496e3ac939f06d605d43a48081274a1464925856f0406151c94452518dde47ea8ccc73b0f55465e37784ee9cb727dc3ac88150eea1ebc2b88195208a533cb5996d328e61d8c72d4fe3a92e05ea0f6c1ed1fc642340629112a30f05b477e95c5219a465c03b81991ef5444e095834f22253e1e0968f86a303031488fc12b222757ac081504b818a0e72822c7af0ae2159408f43b7809205ec0ba87490eb2020428c8437194907b61a786ef03da011c7f183b702de05ac77e904501820394080885110725594b048293095a49448c980db00e6072427843b7808e4e7c1b591810e92095c1db900f1ff63bf414a80c1219a01dc03c8f7b02fe411281bcebb0e0a3ee2807cd0527493f8e128812d069e3e1ea338102876f04d4023836b04ae070403941ed83da0edc88980f11096348c1a78f87230e06040c5904527c23dea1dbc1ed01e2214c4598127060e440c1a783b69f0f0dfcb4041ed869e07b47fd911324b60b3c0c28f7b017605f482280e52b1e3d8ea3881009e6f376c5a841eda3320d3c09681031096348c0f68f631fc6403c0c0818b1f724f8479b4f63830e447c0c2817d1f0e4f8482541ed86f23f8c0c2817d1ec607b481b5199860e440c1a79199249e496e8c381871ff546661839103069e103c9278ffb22260b3c8cc925b0f020cec1d0525b966a061417d5259906e213c08051998dde04d42079199081219244fb9483023d46660e188152331493e09694b5020548f64e78fcea4731d5491e4bafa3ae20da5d4cba9175d48de2e786688d1f1f0434b868f0f7e20543d0870ea44701ec0a4521d8b4216a463d456988fa15a2884c2ad2ca5440e884910304a609148895103a212440c1249142a213091c12a82512211445688a82452289419e124825520cd48668388247211947be1c697069bb311f403b8dd896d32da422651e182722a928ebc2552d3d3d4e1a783571ea60ab4a3f51d5acfe0f2c42988bf07ed473e70d8183275e00c28e1d14123221bcc8cb514f88a200c2892d2152bde4dcc01795149b4b0b446d24a17897a285a87fc2d506fe3692874c477096a285a873c4d915e94336bda8092a1873be47bc9191231a430c8c450cb825a20b2862d0171ff2404c75c8fb7025a12bcad750c388ea3c7625e8f1c9e1f430c25684a91e1d430e8f084af1e31428e7bb84b722d14216bf884b9096a3e5a76fc8010ea61dd476f875a9a3b45c478c8f9f1a3a473276fc8010ea61dd43e8868b031e1fda550c24d04a243524d6c9ad1dbe2a8282bc9412eb923ce36b88f28c671144319501b8e7a1cd43d5867500e534ee4038d3a9b5b1ddc6d649c18276036c4e0497b84de25ea1c0d23514322584415838127bd3ec63ac96d69f1f1ae4bf04f8b84de0fcca7847e38ed6169c3f14f5f8086353a78ec0b7142d32e612f82ab065d07ce5358851107221fc0fa81f300a632e2788c7350e9214421c7c431071d236612a812d290d08ee09c825b07222a9411d92a928da192a41ec62b229e56f2231c1232961025e23a8431096e025c23188d910793c1e07195409dd7148c07182169dd304f42ba4ebd8f6e4eaa4c1c757130624d2755d42b0de6241a517ca2f1175399e0138e669d4f077411d4e9ba13e12bc7694e999e9641b4168907a9cff132c58d4e7da396439c30d91c29cf34abc3489602922f136448b4e7589061582738c0cf00e539be06080c501763b4c0c68ea89cdb0114023839e9cd754440d781a91cd30334039428b83be0a2c733c0250699398e023825d00e532a696692c8984b076410848b7866a0fbc45b4bbd8da61b443668b5c976b5664ba4883e97532ed42d185a717512ed65d885ad17552ebe5de8bb50b3e2eba45cc3ef11712dde5bb84cd16b5305612a813119520eda48bc4cd1631243e0348917245918ee487863a98271de4bcf4c1185ae305461242d785ae304c2688c10984f410482986f320ad2fce05497ac96f3428c76c95fd1ea12cee7cf8ab31e310b4e896919121ee0b4c81043af8d261a2c1d74b37966e309c5f9841116f12cde59b8b3b082e2f1259bc41508262cda68ec2d50cf52a363bb866d2efd22e619a8d5329c2195445d88b90f6220ac45183ab1519) (ReplayFast.packedGroup 6 0x8ec89c4059869e3bec0008099060e309c072810110aa23fc0e680d302de07b409d93a50e9249741308aa500b2481490491f9205a177409784831b5101660f681cd02de4e943a4925d04c2034c0334001842e0c340e681ed01323bec1a78179081210141b3902709fa10cc3d281790de2094c379800103a2121c32e8f1300b243d20e8c0f110a221fc091803d07da273c6f8830f1d8a3b6cb978afd03ea07442bd8a788003094c75c8fd901820a4c000421783da1e940e681ed0a36034c0b7830d04a61bcc04c813b1df60d3c9d2874924ba09845528705024603c44288217236241348f38e3101760c3c8ea8f990316472210bc0e304a6121c4e780bb1dd6085c7c98521031a47a278dd7770c8e0284013820c8e0b07b40e6813b01a605bc9d2874924ba098455282530de6026477d834f1f6e400c80f9017025e121ca258041109a209c05d830f23aa3cc40c5900c8c971d649d8927f0e950c363259051039a07b404c834f02f20d9c81384330f4a03249658851107240dc78d89cf04960c3481a87051db93c6e24184d71e36379c82a5037a06e3aec1498fdaa04f1e949d24433827610ca325c1ed0f4a07b40e690510a36034c0b780c902760d3c9d2948d25961d24425925d10ae0984552902721ce09143258aab2265192eab989b106ee449c953864b24a9439e071803d139e56c423b91f0a04f4b2c42a88ff204e429e09785dd1ce9414604c8efb03da0d3c82880e50202214441c90a71e2e03044e49565236a0a4c1b390f8a14f0d3c77d809920a207340f6816f236a146c8118123214e02ec18791d51f3a062c8e550a79df607b40e6851b2046034c09d87a5274a144c8fe84fb214e273c1228aab225d429e23c937323d5146e3d2813b274a10ce28084fb214d02660f681cd02763bec0b581690a36026437982531e3246dc060829502fa40944e790cd08f6197403b91ed00b23e7c024843321f502661a78f21018248148e084ad052a026441b884f14d605f4816451b83da1e9428d86f3039a05f40b4816b1df64e9428984fb21ce02ec060817f1d51439e129834f21ce00044e7848708f64dcc8f34001a03e000475c50e784a6439c4e7848723620a5478950e79d720a54801451b83da1e9428d4e4981922f6c4e7830d1b0f439c57f4bdb89ae137461a451b83da3bec0e6851b02fa05a40b5834f2596214442a883911fe361c01e80e31c922f6c78d85dd23012f6e0648bdaa303048c73a8f1a9c93032418695b11e360a548dd4d878192402475d82952301146e0b4816b02760d3c78b91b502fa030414a902301e24334428800b00ee21fc28d8f9d21f2010c219c0cd04c201ca0e6cefb1b0e43040e68759069e392496b86f3086617548f692030a6e4b0a96bc5e12409392672490c0a5ab1f04a6787ed29854b3e6558f16a4cb037c039518197b63aea6c3c1cd0f4a07b241dc26124b907366c381ed039a05ec1b393a509f6144c77d834f26e64604945883b0de642947e48eeb215d20ee932883aa303031497086f3025610cc0818851202e479cad090ee9b0f07349d284fb02e64b740f641cda59e1bcc8c08efb03da4e9428984ff0a0213ec1dd83c3023e07347e4928b215e3bac96d41cd8de605d41b383c30782094c1a7812b0866040c42888ef10fe4b5c6c380491b1601cc31b809b2e9200c430b81cd0cca07c424390f4a59f3bec0f6834f274a140427d96a70786047c965885511fe4b84859928b21723f2c2ee8560a30305b404093a509fe140493791810de64e9427d948d0a264dcc3288efb03da0d3c96e92cf1b0e10cc7e4906d25aa42ba219c253018a04ac2194d879b0e479a8c0cefb24ca4e9427d851326e607b41a792dd23024b8672492df8bc2177c8fe52dd826e0eec92f52dba6e6429296bc34f1c914b3e72492cea5ab148c31c8c68a59f3f24852928b215e038c291950ca4df011c9375265818a03248594efb8dde3bec06d92651df6036c37784ef1df652343ac85f90f5140a60818a6b025e40a2965c10314d604bc8135287878201ca797c03b1e5d3bee3778efb09d1429e1dd811e9df715b477d483ba0c63f3c76b824b052620ec4e74efba5965cc42e781ed1df60d9c1a786ef274a144c27f937309da115405a80d70c2e39247e5810310a2429c8318fcf1dae0a4c0f950a79f96094c71890a7250e3f1a965d73103da3bec1b083670dde15b409b80450eb24e9428984ff0a0213b422a811f01ae18c41c881730d26054c0f08aaea59311ec4e752c3a6e611ac958c43f0a314abeb5980b2a5432c041848b48a50f121c4e7527980ee4332937cca50062075492e4fcb825e048c7e549c7938e029a8c0d26f217242ac23c923c9df71bbc77d91fb0dde3bec8c087590bea52343d4525b81b604ec92d92658bea13c292dd3a50a261d2427f925d08aa09842a39197abae492a8c0c0db211f17e42774efb8dde3bec7f15043804201ca77dc56d1c7705ec0ba8081274a144c3a484ff24964f0422a4d318f82292c314811e999b0a4c5804cab82565e14c0041eda4ca07b43798759069e1bbc54d8cab1df6465471d9271211e3334204816f02d6205477c90430eea030407280790202214441c80932baa0a4c8c4927921b133360f686f324ca3bec938908f027a0dac8c080b5017603047bc8ef9008634c466682030141460677d926503da))) (q (ReplayFast.packedGroup 6 0x2c863ac836b273e1d2419f85190c565f42042c77d0dce02140184b1da10610ec4c1c5e122e110ee7bb90830172384a0ebd1691fea57748bc4059a10645c42f080588133173c02ccf77210626d48204001800202643d3805903a310140e5d3a50a261d2427f95bd24b901660e8809900021e9ca6a80592ef21bbc0eb935916a6260c0e590870b2e49020ebc099077600043d393a50a020f0c4fb811f03a2144ca6a879100b210ec33681c3220a075a4ebc7631323166c2cb8c328ec730d431ec59918e1075e3778d8b038213c438b41d193221d2404c80010f4e144c31e809900021e9c0e894d500b25de4377876326b249240eb4763813200040e8879100b244120e8c9910e92026400087a70a26074431ec405278210ea0e8c0592ef2026431e80010f4e5354377830d00b2026431e80010f4e264428983bb0a020f0c27d811f0e925354382836703a2362c321871683a313fca5181d08e2f173433487628e0b49743158d6d284518f600080990f4e0f0c1dd826900b20d3c37786051c7610141fd8cab0e0a000404c826907861e9c4c880590bfe181471d83fb0a261014655817303320d9c1f684ff2946131c27d83bb2ef219540e881430b3a0c1c0cd934105f61b2c10a863d0e2e2cb45908b29120e2c7238bcb77193118f635586f5128224fc49e92bb2462207c91087cb0e2e4c3431e8c0913ae2caa655c0d7232d264604c80010f4e4e923b1d1f72056481c901836988ee3baa1aec09b19550c369ac81d7a10e166c72441d18e92596c186409980b25de4000835d03a21d2427e8e010ada026432e8d3e81330d742b681d10e924e7c202800100b25de432a834f03ae026433687631321075e0e8874906e20d7427e80592ef2000418386ef06d205cc6b980610136032c0eb4d738ada15c470080730cbb286c516853d8b2e28521b4c05906ba15b40e88749273e1cec2b88405000238041b884fb060e0d3c377816d02a60da403080af03af2abc0eb820103aa0bfc374981886d319543778073008a010c2fd84ef0a790c363a2873b0e821ba42fd8aaf010b0214045817283a30d7402c97790dde0da4202856d03a24d64722908683a30d74000878f00b2443c2b6875906d2074428c816b027a101437781c1220a0c341a0833b067e0d9408f91fb0cb91a5e45a874d1ae5197673182c9221e1a5c0c795df0cb91a5e164830705f61974021818d19a10c3673183711c020c3431595ed0d2e4eda0e8c369080a0d7402c80010eb20d3c37781d10ada15c4887878f1b520c3419d833f1c062642724cdc52e7939162cd8de39b8a2bd2655c15302e514f618380df086601cc120853d1f0e39247fe453d9f0e4652186c78f1c0251e46dd867883a332ac1648369080a00041ae80590eb20d3c3778a9b0a3207440b9815702a605442b8910f0f1e44146d494091f620cec08f830d08aa008c29e806f04ba13c432ec5cd0cd21974169453d860e1bbc03980af09d2037a186d10f0caa19b42288433194907463ac8519153632ac1b4840500020d7402c9779069e1bbc0b68571221e1e3c8828da903a20d0419d811f162a0c34a0c81a71c8a365c6f1806f086e114421c853d276d391634c96030b99378e6cb80851bb301846524da98c963912655c56d06b92dde5ec937f18192c56a0c81a486d300041b58263162a0da49da8d3f13931d644e44b53931e0c244bc4b1582f600041ae836b04c60da49da85710eb2027c551c0731393008cb9d4369800201641b5875906d239724c8c6ef09d207b48ca8aa31f0d1c16749842d1bb6426c6558f088de33be47bc92791ff11976724902a8c9709447c34623a3ca47dc7d392031e3e10c46ec45fb8dd25a422bdc91716290d7602c87591f42145202cc0010f4600043d08058861b188c364405980b2101420480010caa15ec1b2830d013218ac289430d80b215ec1b2835d0f8200043c4864b080a1bac27d82630dde144c3159285061915ee1b8851b8e924e92250c12b1f9510ce5118a1b13fe283cbfb8a0286bb016420284090002195437788152e624e94289874906e2380431592850cf20264374830da6e64eda04cc6ef01310a4626c84cd188d08ee3778b5316ee2d5210bc0bb1e9507b60f68af5099a2bda0f6c6ef0612378c6e241d19c02073641e837081334d644c892a080b300049cf87490f424e92000c307069e07b477d80990002309c02c81cd0de63c6407280c10202214441c927d2aca0d9cbfe41cd869e3c8406080e50202214441c956513920a4c88083672381016677d8099060e000461381ed039a04ec1a7816f01a601643798253236e0394080885110fe07448128123042e098455291ed1c6202ec18791d51f3e062c8e64217a36e08ec87d41d1869e016437980011df602641838c2701ca0404428887f039a05bc8db80d303da011410b81d104c2061c8f0900f276647348f6873b28d60f2c89c8651094107468db925d06ba074487d4217827653549d2850109f6062408f85fb2f5219a49014059839a034c0b78efb01320c1c0008c2703da04ec1a780e50202214443f8059240a0324816829104c22a948fc8477139e091410b4291a382440411dc2912ada085e555913880b301641a78efb000202641838c2701ca0404428887f039a034c0b781ed008a085c1308d04842f470492e835d2202074619f82912ada) (q (ReplayFast.packedGroup 6 0x39d61a7812b0206212c6918e130bc22cea722c195210645e42ea8704937726ec329817b081205cc0e681cb0eb22a6c00086ef0f4a20544fb85710f161f0407b8da91bae39142b880df00e6011c881882f069e397688f8e5ba0f642047df8e49890a273a722cdd70dde072c329817302f610244dd81cd0f4a27dc2b88759153620543e0878b01ee36a4193832f016a0b243ac89f7069e444c02fc05f16592ebe01d8eb11f9e3f04695812d175d017e5288e4514d6212c6918ab300be4b0c7684e4580763ac47e78fc1156604b471dd1d7108537667bc8f31006a3e126ebc6ef137613a26d4d25f0676396a6b9c851025645c48bd8ef71fea121401e949f27ea095486a836722892cb67a38f4b1e4a3d3c096803d14d60954242939a94a33b4c7e48ab328e229aa382c7052105194e32986ef000207344dd8a512f222cb4442813922e2420c7fa8b77818e2d762f095f0965b032c27746538dde00040e581cd13762944bc8834f0ca604fc596816d06ce016406b8aa5210645ec7bb90d522d204ac05c8716965b0734377800113762944bc8834f1fc62c72329c6ef000207344dd8a512f22194c0b6805916431bbca4b4a518eb22a6c528840902da20544fb8571110a2c84b5e4b2b8bc217548b64b218f8215c43ac80450c524b546988073023e13fc04d94831c4607540184a518f4a194a4e4c63916b926ee2b681cc8ca705d40408652936302e47cf482fa82250347b746538eb20dac9cf8749067e146410684511bb22b3a0e6c1cb00021d6437793a5291a1d2428084fb0f5e1ea4b5383c10786047c0e6840906ce194c40a882f02e626c4021808703322abc0cb96b32f3a51cc11e869b03c126c6377834f0002072c9d28501291a1d643d787a92d4e0f041e184fb023e07341b38653081220544178513136226ec4e487410e0927264dd834f0e0a13bc05a812b0bbe45d4868871726e6458a4ddd07d1e8a3b2c7df908124d6121c05b89ce93631bbc1a7800103964e94280948d0eb21ebc3d496a707820f0c27d811f039a0d9c3298409102a20bc1939635065e0b2405a89b113923f2c0818851107226ec2ee92531f92568483049c98256040c4258d230bbe17847cc8ab31e2526c69d284fb0a0252343ac87af07865a9c08f89c8905f05b444296bc8e83177cb5f4653a91a1d643d783c1078607341b383fb274a13ec28096a7023e1ea41a7882f1642194c0b987410b9e047c5288705136249ac8404a518b9e047c2f6870520fa3efc83f8521198d194e2898cab02da194c442c043019601ca329c5cf034a0bcc9b9842d06ba0b24075810110962134691885710de194ca748a5111092c86b1a832f019e247405a8b2096533a74b058f309643173c4e4c34f1c264a2c7e5810310a2215441c88ff0ac226ee7a68ed51a5642ba4dacd7321a926c6382928b1e8a3efca0889ce910b031c7b7483b84be09941b841d190764e7a0e6d3a50e92144c0bd817524ba074404081cc8f2302fc7094741808606646a785fc8e0b04ac081929b0e091c5e08189bb10a11c160da80bf01723a8a329d07d1f7e26c483c435d9f7e26d479442f3a05e40f47d6940d2be108068408f75136a40fa0e8c061159d073627f8aaf040211520e5c001039a0a3420281cb02f605e40be81d10f4e1e842b893b506d64e7c13187491392288403980b5019a08de7fa8ef7219a01dc7bb41cb880a1d6404f81cb0f4e15c49da836b273e098c3a48aa2839b000437781cd0f4609a41dd83c30f4e08dcbdb89f7274a140408f8513069e45dc7fa902901c6212c42b95ad05c74dcc8b4423793ee07341dd83c30f4e4e94280811f0a261e8c000834f0dde0b8c19381cd069e00043d183c30f4e144c4fb83bb274a140408f82e30f22441411b42e3a2ee420c09985df205210ec42a804311fe375c73a80d122e108de37781cd0f4e4e943a487410a261d64382891d02e609a419780612c6a0d3c00087a30786535428089f70776047c11b83670f22054c557965b08de1c5a11bc5cf0bfe181486e8cab165210ea0e6c9f700020d3c5908b2b0f4215c40e6823706820cec1b2811f05c609741338b7685c71bbcbdb914515423e1a11bcb21039a05ac0b78b2b0f1e15c43d08759153600041a786ef1c025edc71591451dee4104a3b812d00f2457c08184af2b5e21448b488392ffe2a920e6cb2b0ae21e844fb8001069e0734120825d1c02099c1a0833b228a420c885811f0262040c7fa885306fa51ea0e6cb2d16561e840008759069e1bbc0e685190e920dc49428237064e451488582471f0d08de5958b2d0eb2073428c874906e24a1437786790f1e27dc37492c30ca507365958b2d0dde19e431b85710f422c844fb8001069e07341a0833b067e0d9408f82e3046e0c9c8859145210643547fa8247287a04c4081884d11090b8e4fb86ef00021d6454d8b2b0ae207341a0833b023e2c8419f8743165a1e84204834f0cf21ba41ae843708721b249db86a505c60bcc8a28ff522b20decb404d73ab3a442a596c675165615c43d0875900020d3c59685190e9213fc280837104021bbc1aecd7300620d740394d73808a011c030832f16ef45148858d631fe92cb659585710ada1e8400084510c560dc433a834f0dde2cb40218061065e13c458e4b2d994a0d7480d4b2ba74a1d241b8851309fe56f2594c19902e5) (ReplayFast.packedGroup 6 0x17c103805702f205f400086ef00be0cfcbdb81cb040e015c0bc81bf027a0d3c0e08181154a146c3d28438907702dc0618f6e8a371d0c28d884b1e523d9c7b588570069146e3a186530a3645bc12a913e887310e441b884f01e23fd23c8c48506d309544e741bf9dea3bdc0be85f304aa1e94772405780be05ac377833f2f6e081c0e58001069e1e449d2850109f606fc0e08aa51076015cb53811e80af072c000834f24e20d9c02b8f711ede3ca41b48f6c80af02dc01d89bb0a362144329805700b645bc9fa90ce937703c4081812f1fe51e460b581cb00020d3c09e81c1154a20ec4dd8791008a01ca4ddc16b00020d3c61380e51ec610ea3c8caa5039600041a787a500e6011c881879090773b047518eef1dda039403d8f632b690cfe02f81c30dde5224103805f03961d64000833f02f207443a4817d107614624dac25f04ca0daa41dc179048201941a78153194a10dc1e0836b04be095c2f987918e86146c7ac8f291ac63d9a28dc851016e194c28d474381e2040c0968fe68ca7212c4288d23107257ec2668904867f0cfc0e583c124e10cfe02f81c3067d146e7f881231bad10e67bb8d2b22e10cfe02f816b040e072c000834f067e10e461391711eee3bdc07292591a5510e6038806f00ca1d64528433f80be05ac20482070396000437788150f4a27dc3c584391a621f04120875915360d3c28d80e50202212c4288d23107217cc329897d0a1a51dc5258fb1067e09ac3a184ad1edd1d0e05b958f059208fc96196b88ca724146f38f6e8be73a8c77a8eef1d6a02f4724451b9e7a40fc7d6903d1d8202dc724443980be0904032820703961d641a786ef064e097c12c883b05925acc375842b031255849618285194a10bc28d843901ca040442588511a46215c41c958f1bb217ccb04807909ae273c59445f39d423a946b18e9c887310e42f98fb91f5e3eac7da812d0e2d17ce535884b1a462acc79d8d631e7d146e028804b0206212c42b851b01ca13546ec807b016e205c76d81cf1dc5135626f84db09aa327228dc51b087310e4757451b816e030c7a044399d7e358c761420780be05bc0e586ef040e496c8fd939f0bea146a103c05f01a605bc04c82071e36028492e801d0e92403a103c09900be034c10381c90399081e377805f01325edc069816902de072c000834f040e309c07281011096348c21d93a50e924e7c09d8438887704f421ccaa522e23ddc3b29168840f034c3ac88150eea081c3d7813b0399081e069813d039b575c050409980be034c0b4816f039600043ac834f03a21d2428c94a50c2e081c1b5825b04ca409c61380e50202214443f89b480bf072c0008759069e1bbc0e68653013205ec0b9840900be021c0c887050872066421d85cf2e6217cc3a192c30256040c42588570f223ad47798eed0a4e3c1a3a1c001210510e637781cb0ca602640bd840900be05cc04387050482000421c86c90b9e05cc0c8834f1da91b2636480bf018e3bba364cecb018641ea21cc6ef0396194c04c817b0812017c0b980870e0a07340c880011ae607e6204870500ca1d6454d88150f4a1a3c0fc874906760cfc1b28ca50a3209ac3198439086e1b24b5c823f0dd64e0a382c0650eb22a6c193825f10761d0c3a48ca50a3218cc21c86c905e1017e04c81730ca60734000834f0dde017c4dd8d4f1b52173c2f987049b531bbc329809902e605ec02f89bb1a9e03bc2048071039a072c000834f1c8a1e944fb8da89a9f03bc038883b06765224b98811e937702640e6805f0ca626ec2b6817b02e600041a786ef1a6239124ddc09902e6017c07786530396099441d873d0676353a21dc6ef2911017e329805f00de4cc202fc653039a000402f8e2286830d044dd843a9c4701c403780650eb20d3c58e8a5190761cf4166405f8ca609040e58001069e017c4178e5c80bf1bbc0e689f70f4a0c9c164809903961d641a7805f0682447a02fc05f137629447a549bb818602f474f443b9da602dc7a54341817e031c05c8ea88133506404c41f9907601943ac87a50d1e1e2c1b8874b03f22aba04cc653137605b40e680010dde0d0421d8e231db202640e68653137605b41a0843b1642388e00086ef00b215b4698c40900e21d6454d88150d1e27dc3148d31023e4b543a48e2304ae262221dc34100020d3c7688eeb0b9e10ea775c00106823b44590834f16393b662f994969da307342b68ed09dab384c72d4ed18ca626ec0b684090dde5af440a4ec5821e39d689f837b22ad0d0632981cd00e21d64037806510761cf4166865304b201bc41d80a101061bbc19381cb04be1d643a48519294a18c43458305137610241a0842b10290d060e586531376099441d873d06820cec6a7816d039a17a40d34d4f8eb241124ddc06f159d194e0e681cb00021bbc329817b02e626ec73a8d4f032258bc6b9c34f22e2420c7fa80c71ae629aa6a7c0430dde353cb1a81990272420c77b8ff522f202fcae24e75808605cc0e580010f4a15c40c88f5f00e602d40678e7520f642047df928d1c9139d61a78571008601cc05a911e9baf45bc71891609377194c000834f1376375c7628b1d069e1bbc193832f016a3b441648e749da342d476c8fd11ea229ac9f88d2a9d8b375c4dd865302e600041a786ef1c8a0c9c19780b5059205cc0ca8e75216a42fc76c97e51ea1)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x13fc1db804704b2137c54380b508df49d44e78fc8876f597c1d2846b144909d60a183ed0aca15b43e086ef28ee0cc41f0840d051a521485990611da64dcc7e496b903e70d5c07881f310a21aa430c865710fe2f04604827510490cde2b887a10f820354a5084df2cbe15c406a84df0f421e941db878b0aca15b43ab89df0a32518c3a483a508de289419b9088944b28947e78fbb1f8a3ef47e3861b06ae18e45df4a25944a28fc19b9060947f049c1ab80f110a2214c46588b3012a41c4835861b08992896850905f20d242741ab837d0c722e1a4efd373292e42947e4908921664184836847b01e2273c1ab837d28fa214a4dac041007e3f7a227c0c7089d1b36126825520c518eea12825f2dbe584a26fc04704b201ca02bc8010ae21e942b2856d0f42015c0fe825904be090400083f909be031c31d86cd09ba11f42428477136a43b49b990f0936b0d5caf88ffa8d9b031c4da463b818e033c081863b10a1137e3c884df0d9a277c06189cf1f820d5c7dd49dfa7ee3b1a366c3f90206214c42688b313be030c36649df9d623b3404a8ec889bf0fe467d870509bd1e462639275090a11dc9b990aa8e0b29741aa835720b9137e081884d09be1b364e7923d1b9e3ef226fc001099f137c5ca43ad8c0621c42274057898e20042b887a50f42000437783f900ae1b340bd817306821c144dd83ad09ba1214267879106ae3bf4b428f7a8f233b74b428f54875b1e441d689d91ff6093c7ea49d981e22134437844e875b093412a83ad021e3f6a3c8c9cf0f220d5c7958eb71a5600ec4ec49bb84be0aac1058327081a546c14086eb07be0c123c8c9cf1d663c9c256803b14fa209a382c4c706821c140788851107226ec3c88ecd1a563d1a4ddcf4f1a563b5a382c4c706822ebc79246cd90020354a5084210d9a1c144db8241136a121434490db06aa438a4dbc0d52f224ad403982a30dd610ac51249b58bc256fa382c3b70e0a273c242868920c51c167dd8fc106a63f0a366c0bd2b72031c1aa8f4880af1e9426388010ae215942b687a10d9a0d0402b84d78bc2384a02bc4c706820fe4081885110722cb426b8705136a13644828056936b00045ca44d789ae12144828ed68d9b0fe40818851000203544da89bb0c77178418389b9136e2eec5d580730d56090412c930f143a597c2428bb90d9a1dbc31d49bb87f200041db870509ba2e521dbc241025e0eda4dac0531f0e56e2210c2af064e5e4420686eb04b20a0c21083049363559404980771e79265e029883b0be523e60ca90408e8713642688a348e2f176c2f191728e0b273caa9803b1e49194e06180b71f3d188e83290810492396a2a3c26300e5130e88f90b488770b6433d4439818e26c21fcc12d0256048c7e043b7a0ce48621d9ce2b1c521d2a02fd16f22b644fc02f8ff086d73c641fc8f9e853f55dc04980771f21081e098810310a220e4103809300ee3e747c68f3104aa277a103cf171e16017c75c41fd808639c20e5c0b50682010c03941bf890a273c6e78fdc825f011c0394075a2de12048ad405f84aa49a202bced704aa3b32000c075037e015c00093a50a26072c2a394ea800301d40e1800100be04bc0fe8ef700ae10140bc807502fe05f421c41fd8002072c02f812f03fa01d409e8057080a0d3c0b480d3184e03940808dfb1096010c691843a825f07f402f8075027a072c02b8547080a1d6437780d9065a2a94097817902fe060c0ab92451bf6008c22a85191e1e188c27d8997147d04be20282ad025d07f602b840504060f041b5405f80ea04f40e580570a8e1014bbb80010eb20d3c37788150f4a017c3c58c19273e0dac0bc817d0e92080c28c81fd2e921154b5c80231d4e01cc88180cd040e17ca0fec0d9065a2afc14f86eb008e5584b5940758396015c2a384050dde05ec04f81f909da01d20fcd3a503a353ac289407580ea010c02b840502f6027404f81cb0a8e00043ac834f00be074409781fd055a2abc28c9749110a048409f810303f22144029908322e228748b441d180ae10140e58001069e080c0e889b5076e420c8b890d522d245ec09580c70e2d01d602b840502f6027c0e5854700020d3c02f8075025e0ab458e41f9839600041a7908322e245ec8a285e1182904be3ac925d06d61d2409f8aa280eb0d3c4da8b1c80bf027c20287590f4a15c49cf836b0e92080c551405780be070c377805f00ae03342778074813345e42908ff480eb01d402f8057019a010c0e5927102764a1a03ac05f00ae0334021813d00e6017c0e18074812b0df41d940758132090402f84c300ae072c00086ef02fe06340c5818502f201d477b917122f63fd40618e4880eb10243ac8a9b069e07e434787a5102a009c03a80b10f164a4ca39823f04d604bc1b2947712fa1d0c4288839012a030c28dd13f1fe2358c88344c380be015c06681cb0dde0c9c19789b5081202c4382433f867e481423d91ec867f121423b91f8840f20ec3a188511072081cba48d2b227e04b46eb42079ede3dd47248f2880af017c02b81bf83864942097cef71d6a3b843d28d631dc9015e377805f067e5edc10381cb00020d3c02b8179037e05f4097800102fa0d3c4dd884b10a22154691883911fe146c48281810ca657ec5598e1d1c32130c8ab451b9ee2429c7b7412f9dea3bbc77889bb090a177409788f8837f) (q (ReplayFast.packedGroup 6 0x51dc1f080f7081a0a3404581f32116188c4de89df08a236dc36281ff010a362c1e949dfae920f4e2748ff92326463409280f104a60f4a4dececd21123f0486684f100ee03447a3462384021bcc8c38ffa83e72004000817b02e60f8420687570dde09440f986232bb20ddc27489bd13be3f2485989cf08f64b0c85249df816a276606084f11da5188e0b9817b07c22004000840d03e609443778db708aa00b41bb84e90c4626f606289b7826257d20f9c251088a042c3e0800101921bcc4db84511b6e1b140ff95d9010a0ddc6c581f2936f1bcc064825108aa5d24016837703e707cc5ed8d5f008200f480e41f3a47a11dc855408b8dde00042b687a50006015c0b9878b0f821114085947702f60f84400840d051a022c15b81f31dca3f9c89f90cd09e201dc0688f6683e7022c37787570f4215b43c5800300ae05cc3e08445021651dc0bd83e110020004206833101ee0fb40f995d906ee13a41aec10f1fe107ce1468143100200043778db72e925ae427481bf22de3fc477781f3219d0ade05a84f10d91022e37787a10ada1e943c5800300ae05cc3e08445021651dc0bd83e11002000420689b706ba031c400878b0f821114085947707c210343ab80f70f4a15b43d0813117b626f40ec95d9056e0ddc2278871115e0ed4120910328ca08e40238451011600c24dec1bf1b6e1154ba4802d06ee4a94020803d1fdd26de1468ecb251a3efc4db907b09de02d406890cd00ee3d124dbc4c70186396a47dc03f2621136e6128211099f18543a543b1972a13645c542f3848226f4881427588fa12148ae41bf849a09548694057800620042b887a50ada1e843ab8057037e09d437782f30762031459091891ff2464c2408253139d0ec6a4b913e85e71bbc17986ef0a32525c27e8749066e031412880010dde133c0b683b1056a10349f6830c87633f6487c926921d50bcea4b8ff100be20bc19b8885219e043c12b837d220d09d60df87a50ada1bbc13a9497211109d60df8057000620043d2856d0f421d5c3778275251a1bbc179949708dd0bce28c8749251a000437780b506160c3c7c3835505e60ec4a4b9092876305b415a8ae127da1032179c6ef09e2188a13ad49720f506fe02b800310021e942b2856d0f421d5c00081bf0402031c1fc835d0de63fec8c5803d01c611f441682410496440c4de90da837f136c09880010dde1464179874909fe13f40b68275056a546c206910308d64fb418681bf207e459c1d8915c837f031c24281bf139e2134ae08fac89b7146427f84c724ea4a341fc846b09ae032426d8fbf20ee41e407194b089af131c91e86f31cb5015e00188010f161e942b2856d0f421f043778445292e042ca3b805709ae44fc8448ff926ba22ce092862dabd603c226bc201018e0fe41ae86f313b23fea1aec0c716ba3f9a100d0730de6423202bc6ef292e000447d805704020d74267c13108c609440628f8706aa400c07895c510a646cc45987f3076a0dec8cf4463a2de453412a846286bb05b415a840d07b62c52100d28d1f9203c442588570402118c8494201856a103401a83db2131015e377949700ae0804179c131018e0bcc1ae835509ad0d7606389d920110bce06386f3090a09544e784631fd108060ec844502161f04000816d056a546c108840d0416440c31683db00de506417d8d970fde07b41798b2b04010bce06386f3090a2cac4e7835d05e5015e000928d00ae0ad426780c90de62f6c91e44cfa0ea396c1aa84ce80af546c3c8941900ad23ee377949704ea188c19b90cf1fb243e412880c5139e11ec9b990ee8c474a34512906088c70d547c3427584ea031c19b846316ba3f6a231c6f3090a09544e78fd2866f09345124275a51a289482c86f320c5015ea0686230de648f2001c8010ae20004377805704ea07f400183370f4215c440081fd0f4a15b423194851ff2464c8c490d913c63be2231c57103fa15942b69373290a46347fc919321b23be423d824f293d0cde3d08571100207f43d285650ada035426f8463066e186606a84df0eae14640ba8749010226dc032861888c7597ca4b9373066e45fc8c9918d222243641ad8639173107f6a50825f03fa05ec4dd8172876f2e2c103cb9d0b362e520fac3531a1e2e720e5c61b090254a2001c2750262015c40085710aca15b43d087570dde0edc4ef851909fe52140018fd91db643ac87c803d01c602fc24082551059000e1268131147e0a340e5901320463ae424084af06ae02fc00188fa839707d412c81fd03960d5c10341f588d607d478b91df23d6038c257846283eb09341ab944310a221fc0fa94030c36448a51fc17302f600040aa840c944b0d5c7c349df8f161d5c54d87c1076e05cc0bd88010f4a1e84000947707c210346db82a105621b363e095cb08aa1b34352802f04b208e2366c7c12b961154352802d0fe20e7a1dbc8010ae21d5c00086ef01aa137c19b8175010226dc03283b70a321d2430ccaaf03c209ec1408326876f1e8406a86ef00021d5c4008337076e15c44db8a9b0f825294ae582a305660c5c35287f10fde5b22210c3571ac50ede6db8ace866f33ec21042758dde000402b8337100215c40bd817304ea097c0fe89ba84eb1bbc2b683b70f421b3413a43b78f4a521484442758eae2a6c40085710f161e942b2856d0f4209d428c94630e92) (ReplayFast.packedGroup 6 0x143c286856d0f821bbc1bb8781023a0e8426d937328ca0a34274824104be080402e83e1014a26dc2ea91c2814b04acaca81b5001221b443888731a46375c0528f9d1ef223647c940a5814a0b4416a911c80bb30648598e99211242947a58c29001a41b4096847b0c720172100cc19281a08040959767025650346b581b510e221cc3018a1d090a3e526b5c12b2b2a06d40048871118622bc1da91c29a9f0ad4a0c4791827201143e0925f02a61e0468f94768403503460c910304021e4409690cb104e554c301800919fa0d5442180931a9e3a7c0b68f489a9f0024ada8d6b097242a21ccc39903ba08fa696d7fb2536570260fcc1f1a9e0d5c8704d0d82e60abc0ba4c9f823a2762614d0b11e9612f48524c1f86aa353a5e0c68921c52ece89f8357219d2eb635586af2e8107d635594ff1a61020e00187a10f1620040418d0d03e929be37b86f9127e24f440f8b6b1a6234b43828c1b04e629bc4974b6b959e22d45cb46f799820ec411d82d704e615ec6988961122a1bdc4b28a7994f2195c9808c7492cb327c63e457b987a136464141f5af3a04e42b287570f821a54a61811f008a15ec50883770aca51ccbce86eb0d2a1b2c34d868b28c615b42ac81f512c92b3e5d28bc1176623945d6496599820004512817b02e624ec1d083ed081a050c10a82c1060e1be44a0893f257648c440f86191a621c14b748c09183e4b64614470596be2dac5bd88e516e118665ce8b8b07a716645c941f58dde13a4bce86eb000226d40d5816d0c3221f456780b503ea4a341e9457b8aca011409c87570f825e7434a94c3023e28442b6979d0dd60b5c00083b1066a1a54a399463144a24ec2bd817b02e60fb40a189648af75e7437580010762518c66084c728e61bbc4da81ab028605b4382861910fa07b42bd8b2b2b15343604185650eae000c09c92d50e8a14624d0c8930475020e400878b0aca15b43d08757000604e43e08001088a1434085874b29864b54b598331023e51ccbce8bbd073253dc4d0931d0d365174041817b02e60fb4206814305820c1c66089650df224fc918881f076e343469896cd181934c63a797d49a1b2cf4610cb4f0b322d1260dcc09183e306c4728c2092cb33045de83b104760b5c13983d7265625943208d2d2a9629be9808c7881070d141bb9473253e5acc00086ef292e26d40d5816d1832020c43e9103294a02d468683d303eb07d488f90870baa38521e9c705249e4222041d473253e30640b686ef292e000404192b5051a09046988a6f07a60edc4db8d4fa1b20d6c8bf43d387a602e454d8b9494df1c1483690b320c2429431c8a6e9a631bbc95a824109aa34361d8870517b633ee09593109833010401f803b1eb93056a12825f05564de43a54a4b8baa3c52267d61328ca133a1c3c3870e961a7c5254b1d84b60e1c75346c98d922c725d5d1eb08ea477a2bdc3b105ae2eac1f783f10af52efe844824d20c12ee60cc8340975f01047974b21964244fa5d5c3b105ae08ec19a86d304e61bdcbc383d696bb010401e9016965b4b3c594d19306ae43e2366c241047a440a02bc44502161f04ae586cd00ae1a920fad14d219e07d489f408b856e022a590c0f128863f62364c0c50d912c7636480c901823b4a54dc5d51f352a1e2f085d5240129f62ca8de294bb07741ca834c94b33a54b528b0094a32cf461e8bc717f61b645c5489394a213345e48c4f171a224c5fe4a51967a30f45e38bfb11262e2a525c30125c9211e23b8846947f1cc454d437986f24614806837d22390de651f8ff906f23f8251fc37b06fe44421cec37b0739289639a8a5893c7043c7db49df821e40324bbc78112ed271e03d89c693b3184c6e4470582da1c124ded7fb10de213407895c11f710c3e187830b15c126d6065807f255d145ea8d97472539135e83690892062145c830446fa4ea4a3426b846e81075e44193965304b21bac0418304905f031c0da887110e6180c50e88468fd300f44da46239d8a3fc21f0c0c5105d0f4e06380b91ea63de213ac0651a3d0036006882e842f343c9ac41f3824a34340d94085888a042c15a82bb055218c4ae586a480af1fa4a3b401b8496094482d400d8192085a001c0010eae1e843d28003010a006c15b86ef0ada015c0f9800d04e90ade129824b04a20bcc86d400d90021e942b687a10dde003415b847d090213a478b856d095e30f461a85970baa30cc2e49200856f1bbc45982b681eb213443797fa801b1bbc1e980f509d20f840068ffb0de63fe2006c00d095e27f2006c13100190f8675c86f31d750f4e37780f5056f405437984e9202509d6377856d010a1e8413a84e924e909d63d0856d0f4a015c042801b0dde07cc0018275056e0f4c7e786f309d23f221e9d28d0dde0f4c093820109d242221e9c03d001b180c41b84af2baa00349b342b78dde3b5c37984e91da509d637790a10de613a484f41f3816a031406489d880eb1d8c641405f84ea01d200dc08500ae000c3d2856d0f421d5c00086ef056e006c89e8fe722860fe40788481007a21444e793f505e6432200dc6ef0ada000c02b82b7010a1e943d087570002022c0f98131003613a402f401b84ea273c00d8eb483e741dc7df92692101022e17981be8037273c00d8fec810b015c00188010f161e942b2856d0f421d5c3e080010dde1114085817b02e6))) (q (ReplayFast.packedGroup 6 0x2ef437789970be626c441b884f1642304411d82730af6259453c8004810b5ddc09e855900020c1c26f82ab05420c146db8bbd01090806687857a80af1aac69895d112c630146008c031046167c2f240198f1615943d087570f82000400c86e72d724844195846b087e276200cc6ef000617dc0e084ef00321e2cb598edf0aca1e840fe87db000211c402b82a7058605a44da95df035e108c100830d207a3dbc03d83d284031bbc18682010802343c1aa8ba509a22eea200d151207616d47b443d3a07a45847f8913f22da04b45fb42c3858606040bc42c38ffe1a6cb1884710dde070427796b30ab200040bc86ef028605fc0ab82c307a6343c9ac8acf06aa44fa161cbad0dde0ec4608823b066a09cc2bd8d0f0e9e2092153c057000617dc00c878b0f4207f416187f1054d0f4e8d491b5200646cc7c08f0108f63c72153c2c3030210a4aef8179147e02743ab87c107a60ae415386a5252a127c27f851887a74cf437781c109de5acc76f85650ab200046db8cc11342307c56783d314a10b0e3ff868b0d36145c16140578dde000c2fb81c109de00643c596b31dbe1e840fe813d00020fb40b595df00ae103421193e5050e39ac11f826b05d7078c18682a506f20d72152c3b1047615ec3a797d512c222442008d8680af000c51f816b2bbe05bc2b284710bee070400c8edf0f161e843ab81fd027a1f04000933d00ae1fc421482eb0a9236dc362947708a20a943528e67093d0bae000813d038211c40b7816b2bbe4cf402b84290316103c1f696b30dde13bc3e0862903c64a7488184712bbe2ef42ac850d1982268486290c3042229440878f8706fa0bac2578ee28c53577c2ac8cc11342084452886211652195c6488c092ba22d2a310c3d31739081e594850f0cae4a9464886d91811015e37784ef2d661ffc73581af0d161a6c05982c10052095c102845509c60de408790c480331e2cb5980031dbe15943d081c103fa17dc09e85590dde0c1c26f8327065a597c12f8db700ae4cf4b5980010032103c21481812bbe26845de8cc10df224f4470893f042229443048629040e1a043108b4e8c5330246028c01128a2ff2310d5d1051e313a286c50d13b2115200cc7ff0032145e0b489b5035d015e3c596b30dde000c19387a103820cb412f8db7027a137cb2f8edf0aca015c001816b2bbe5acc1f683070ab22ef41088cc10df224fc40f88b508c7313c6368c9111ca31e202bc0030dde07043c596b3064e4cf409e84df1dbe07f42fb800100ae289411d83a51125015e3c596b30f42000c0e086ef064e4cf415082b1065a097c6db81fd0002015a1dbcc090cae301a1d0d0d322a60d4c8a142dd8d12273c7ed4005a1a640fc0029142842b1a2486d926721a5004600886f3178107f63d081fc8403450481c85b51ecd07f60018189030e51cc0c2817d008a17dc3e087db0eae15943c58edf2f3a34fcb5986950c52411450884710dde263436586990d361a2c0d885590b1e07f4100837708e2090400086ef042a0b740f182570742289422283b70886081418644439982084422186210e9a1d44567444399822464467882312821bd4ac586570bca31d46cf8c4a876f118c89f42dd857e307c5678d0f249e45fa10ac2410dde13541d88c11047609cc19a857b17b61aac3a783f10c8220944b0895f112e228c10a81e304ae0d7c60c8e60842b09ac15f821503da0b742da915084031a642c786cb0d361a2c00083ed02de103404782c103c608140fb8cc100ba11141008211076e0bae3a88621119e25044af86f51a623512108cc8718ce31244728c72840333042bd89650d2e1bcc37b41fd80020c1c12f8631198202140ce8c1f0df22b3c49f881f16d60f4c6b4408599824ab41f68a6e8107078402e40038f4a000a02ec031155e110a001c0010006017429d85e905d61d5c09c87a1032a1fac3f780850fe6145c041961304821bbc40081fd2cbe1f040cf85c905f611c4a448c190422183c2a492e90c521a4c08f962b06ee1e043b183e1061a08023c0c40d108e50342bd81ed1a1e44ec6af90748ec741b48598e99214a18e45a544e38af61d8c2cb975684230004108922b0eae0114271450f890211ec8e942eb8f420004001805d032a1fac3f7808510021d5c29d813905d6047c280851885d71d5c0228a11032a04e4022800105d6143c039863b82e605d404f840c8a1f0114000826b0452138e28c817302ea2abc04e840c85d7065409c804505d601cc06a817285d709645129344833b1bbc60883b1177a1bdc1f8857a810b01143e084450a1e042c0b9817529861e8440090451422021420640838056076408f8781074101763d085650006017409c94cf000603bc28080e10056000404186ef00ba1e4428b965f0fda1f040ce8429084600dc60c88d90eae18a4b09863b1c4a01bc27795592af60bac86584e291b320140b98175056a10323c8c139088a143c085856525a901763d0805c8403017c89f91610082357a052cfd7189d0176041800302721f04000805d0a2e15943c5979d0d2a18a408f8a2507410176041800300ba1144052817302ea353c0d540a5888a042c287850d008a03bc0a987910062076454b405d8106000402e817302ea0ad46b6821080bb1114085850f0a1a020c0018139000203bc0aa805d24be576454b405d800606440418001253a) (q (ReplayFast.packedGroup 6 0x3b7c65341fd8dde07f2067c0cf0599084606a8d96811f40948668f1880b315b43ba83d3220a1724108808f031e068c02c42379766146a02cc6ef064e13a402c81fda10e29f4920408f87a61dd4882808f031a1142047c56d07a608443ba87f90d164cdc34a80010ae21d5c3e0808f034a0aa4a62408f8eea1fe434593370d321a6c99d86ef09d21724882875707da05bc0c4808f081a4f9c14383eb0696380c1988a25088a0d7411d83b1046e195421981fd12ca5be46c342378f564aac1d5823686bb1bbc193830d06ba3fc48ab837f220d08de377832709aa0ec44b281ed121e08da228d55102e50aa69f3840c842300042e487750eae1f0499e85550422063c21487f502e6027415d82a9147e1a9424f84ff13b108463ba83d3220a15c43ab87f90d161a6c10880432aa21142108c3d3267611c43ba87f90d2a1a6c345840b051a00042b686ef09d244142b887570f8215642cf9709034a01cc16694c30482047c1de87ab0caa398c13186751832262466087490a32111427184d7042218641f08cfb0ea2187448c848913ae02922cfc28d0ae21d5c2b6816f08a21bbc2748065065a081c68e455588164cf400081c10c7515261488c2d09a230d228bc67100e5114603982cd17da0b0413187aa80bb0f141d483472b4e52ec68f845100b91436860908289bb0d949bc446381c63572221c081014110fe006846e880320046534017802e3dba188c69f06210f96974945d26f251da1e9c003101220041d1cc2f18ae166c62f43a180c615d21c0c2e906590cde0bd818302f10cae0b08ca6861f00f45d742eb905e143ca7c42b78272497a11cc1d504710ac61588e168117022c15b90c9049e450a042c41101090b763e0842908461432161c05f057345b47b78eef22c23c747f842b38d1a1a7c16242a78e862b02152c25f28ca4a74a0f42a385460acc35241fd955e07f204bc10b19e635646df8dbd012e34e2150c26f2a9508561cf951b042908fe3678ce480071e9400142159cda4bcc03941fd8ec25c14018405780ae5ae20f1c761295906761fa8af48203165463c4085978e13645e840578a6e51ca00cc019171a2e645c888e51725006600c805708c500663828d3112c6208c00c8b6d0b322d5200ccb570bc9000e00c85cb0f42000cb5c80118eae4b0a002ce751fe1000e001813d0bee00642e587a10b921fbc3f587f3031a060c0e081fd0f821bbc00287571dbe13bc042819d03c6004410a8379249a04041f296992581040692a80470ab2000411f83010aaa0a1455789d90062038460f8101159e212c6878857200645fc01a919e847f49542ac823f0c2a0774a3b9463054108562e58edf0b92060c2ac8001054a593410a42a58306000415383e5050e0f9c9608693054a4de461280652d4211448e742a580020a92153c55900020852144c4db2bb236ea10ac9e313be085468783cb1835085608790028023000c2fb81fd0032060c0c687f30fde17242e587a1000a3b7c042819d03c60004008951b05f626841f282871c360f9c9bc8c250d260a24032914f25d1004600185f703fa00640c1818d0fe61fac3f785c90b9604f43d080050eae3b7c042819d03c607043e08001042a011c9268241054e59341808555050a2abc4ec80310762080400842a7847e18540ee828728ee518c16183b1054e0e8415c86271fd1078e37781c109de15640008377073e39b497c951b1a7e090497981e3183e043c5678d0f2005078e00083b1054e08040f142c387620a9c1d081e30573562c68784d119be195c67142a7a10e0c3c37984dd05b9078e0878fe8833b000c2fb81fd00321fcc3f785c90b9604f43d080051dbe021437781c109de06340c185590002137c193832f060a0e7cb26825f0d2651740ce8379183e2e1c5c08b8511ca2e0a0cec39f0bee00040ce83b103c6343ca0d41e392460cdc7fb917d06fe44320cec3b1033a13445e4419d97de2f14578838117e102160c68183038204f400083ed081a0a1c0ce81e30506021418041e38dde07042778001064e08fc0f1837905d60a96377832704d634fc5a98bb31331078e00082a703c60a92153c6ef064e08561358d3f040f280c2688a1a833b39b45084005800604f42fb80190b961e842e487ef0fd61fcc0c181c103fa1f042ac80010dde5ddc99e875709de081c0028179013a28fc0ce82150656143428c89a109fe127c15082b9289d0a8660f821116fa2cbc5c484111cf908561bb8977073e0e8c7368d1f0482095c5128633088a0a9c10a8c1f249e043c7fc42158de60ec410a82a0854f0d741d883a112ca15ec32b8c750b3230e20cec6ef09de0c1c26f94a1073e36dc0ce8c1f06f22df2002c16f0009081e0c693cb04f2021626f9560800b172c23886ef038213bc3ab85c9267a0a340c68183027a06c43e0855900020fb451f808527960014161832b054e2d7473786f104a2081c8e591c5123e11ec865420784a21564103925506d30de45ea8bcf179a23945e442078ab20844bbb8cc108e22d74000850d14a24314310812706f6081c59a432b8eae15246db81ff040a51dcaed834c8587265c161916122de3fc489f847b06d10b0e9e582a7aeee00044d04005977a4cf4bbb828d0b961724000837712ee0e7c1d1824104ae28946db8445000a0a8473786f1066e110a150ccc10de615ec34b8964800b) (ReplayFast.packedGroup 6 0x1b9a37bc6ef07da1a2437884250deb085c63085a92e511bc637790871d26168c92043d58dde0fb434483d50baa421a373d72918a115ee03d8dd487cb0f947a2907320f641e401d812d096e15ea1eac6ef1d262ffc1ea8b40866f420c4c183368db309444db41bfa206546c0df4689a7262052338c7570f551996a6c8ca68be7102440a457b801a3d1483d90811c76503a26bd203291645e2042c08509ad15c67d3942f1e3d15568e1812d0a9213b22a3d36508b113b6261904f23ba56bc8f444e3ab8e10dc396424d890a199200dc01b20b2093483942f585ea49da13ac27526f110868c8912d21ee108481044c389863c342548f14898712b425791dc89131a2c34982fc88c742f483f86f3216108ee11d8e9a87cb40bc81986f320610e5e0d581a7072e10b21d8c3b100ee2acca1d95d51a5647721e9c5790ba631c21d8c0bd016e3c521b4d5d9069a077c15f405f9d2628c402f931086bb2bd457f859515f90d0672c9602867f0cfcac5859518e6195c63a433f986e195c61c4319a7c62b6cb1542dd96ba4c4428789bc840b08146db42a99b6e081415a9264842f321457f8c052e462f42100d4d10df1023e35486af160101661cf95d9069a09ac8214019803204e404783d300b21f0437787752776486ca6781930d161a6434a97990b1e530c3ab8ca71aea4eec0c3860083af4214bf997f0810702f40648f768103080418c401987a60164922808f2aa20f4c02c808f0032020c04081a70886055ca6c805907a61bbc19f8ca6810302040b2408380b20f4c00c93bb2436060434c82a88103035c30040198eae01641e9921b0d2a1dd43e0808f136a00640d380f701021bbc2b89245277617cc2b694970d321a6c345938508e2108cbd487d102da000404187a7001a2684261919506aa46da041c7570eea4aac3d590d705ba4e9c1308065144a020a00cc6ef07a61dd42b88059248a023c3ab93bb0be64e14238856d292e108c20797a90ab206c476f80d3030205bc00095df042e1e9c73180191342075c812913108c6465210bc05907a6486c9c293bb0846103c2b687570eea5ea492285590f56435c130887d042d0cfe2768600866f57c47fa42b9a2de0ae423d916085af030441d42a98b1e0aa2148d0b516f242fa047c05907a6486c34597990522023c0ab851a8553070c154429182e6023c11ec1c31dd1023e000823d02ae01641e9921b0d164cdc2b686ef09d24eec0c081970682064c9c2924508e215640bd8423081a0a341f697a90dde13a420793850032023c14890850bc2327210bc6ef09d2268400c821722e108f6000805907a64eec90d868b2f32577c2b6840f248a4e142ac97a9084605cc0bc81b107da00664d08018847712b42548ece84034094898837d232907b649c935e80b3170c02c41e3867e10e4a7c405d817202fc75640598c86078c02e877500b20f4c0cd85c90ff207b4345879b02da1f4c65341ed80b2065402e87a703c6066c2e4877507a6441499d82010dde15c43cd85f304761fe40b6868b0fa602042ac80a102aa000403781ed047a0da211dc5710eea0f4c02c819b0ff21a2c99d805d0f4e065410091050b92078c3cd85590dde17ccbcc816d10fa098c11c84e306d104060808c3c84034cec394855483db021410081ed228d058e0b183490061078e3ba83d300b2066c3fc868b0b925e64653877507a601640cd87f90d165e6402e869b030606641a087a7032a4cec88286ef0ae205540f18267064e25dc14680011342023a042c2d7010a08ea0f1c3410b3a037c0008337081a0a34160854713d6023c3de81e2854f01bc1e241e384761d0c15382731486297c4ab8a9480bb01640f1877507a6066c3fc868b267611c42e4835d0eea066c3fc868b2f32020434c869b220a17240ca87c10dde1d5c2b887ab0be600040b684e30762122404f82bf1556098474b805c8763000434597990eae1eac1f292ab013e197456141e38eea0f4c02c819b0ff21a2c2e4835d07a61dd43ab87ab00b2066c3fc869b0d16066488285c90ce25e640aa800102f60fb41a083d300b206540a186ef081a0a3434489bb03c63304047823b05ae25941d882730ea20cd4412857a811f3e7c78c8077011d1a2606f865d17d919c60c1805887cb1d5c34a868b2b360f92175c82f29f20bac5d5463b825653e2319cc5f0c53165c62a43e187c245ea186c6ef0619135626a910a8c4f1cc43a3874515990f86885863922d100361f0800c863345c48989195204a3e7c05d81271b49016618c805907a617242e185b5194d188652785951569186652e834d03be0bfa18cc0590632063c0ba45f381aa4ad4166c06505990c663ba83d300b24fcc88285c902ea15c43ab856d25fa1bbc0e0818d06320b34032832c86331bbc27484e31f3e414c8db91cd22e20f2c18c45b58ea61f522cfc0d5059915a677b8f210de63c622aac93912ed146e66a8c5e89af08ec1d8896505ae0a4430488b704e624dc5868a2f161512260fe917088671d4c06a89f305990cc616b83b112ca07b44558d8680b30cc402c85c307a617243ba9105086610a424444d5807e3bdc8af91452082091c2b4448982ca0f4c377817309121e6c2ba8ca727264d9405093290052009c23592ec8913206c3ba83d3194e10243a990d688670f4c3ba87f90d160d76bcc8ca6866301642e185c90553)))) (q (q (ReplayFast.packedGroup 6 0x1fc06586650141017e286812b2dc6010c28e86c902e605540cc81970322135ca0b85d5036a21b442b893301be0f04204840500e659dc02f40df994e0eac9b2979929b21a2c34980df15562b0c17e8b3703fa3faa06fd6770662022e0fe8ff0810b00b4377938880b31e94002402d8aca0014016816f027e1e943d3925102d65b8c0e08c271556329c00287a50f4e15a403c80e52dc60b5c1d5851d26ca151cbcc840929b2100c345869305fe07f44be9609106e20cc42d8863126605242bc84d70a760cc47f8402d805a190c00287a50f4e29140b696e3194e02043cf87a50f7e5e6420484030d16021402c81a7023a04640d78a7e80b314c494783852ba6399c25d402d82e6190c06f800d000a04fc3d287a715561434095815702aa00b46ab82fb194e30643d387a507564d942a3840929b20cc4a8381fd220e456c867897d22de504c0e5402d82aa055c0cd8193194e001409f8aab0f3e1e9c3d283ab26ca151c3e8840929b21a2c349808505fe10b41988ac300920162002c5650009006e6428c470b5e31c2002c1dd01160014042868b2f310016002816f01165e64345800503f61de401680810036069c08e85350232076420481ae803700b404586ef000a525c0fd8081001a1de4bcc82bb0d164d9422c875330461efcb6c851d0a6214dc29d928f07b6102426d81f3061e0fe400684250c32038410a927b0036207442b81091fa108560068549232a43ec16397fa811715940ee8565100200140fd808a837f2764229408b837e00140b7802d0f421de404587cd0f9e1efcb6c8081034e047429a853f023210242058403085a276414494ef08a618d41f6821508c61bdc1f24215842e0cfc543408b800a022c0fdc40b2831022e0df800502de1e843e687cf081200b42b585390a6200140fd808b042907ee3df927f08b21d2c31881fb2b664de210ac53b07f214dc187800d087e0bac2f082dc837f1bbca4b8004835f0f6c30c8396810b172c98340058aca07740d7800526ca06fc01696d907da15ac3bc97990ea6448435386c702e6062c76f818d030a03347358e6304c610242018489073e021411b86f1084106fe0df81dd805a5b6465341bf805a5b6400281af02e61de4bcc91210d8e1a4c345813d0a8e070473182ff03fa45c48a2812d09a906be01686ef23f605ca002c02d2db210041138005019a06140c5818d0dde47ec347813d0f421e5c01683ed102a17cc34487cf14161e2c11489ed0a92188c11496d903fa085411686f50aa9001611386ef23f61a3c3d08797005a5b640028045023a150429a811915961d2c20088150be61f3c50595d9069a34fc0ee826a800b089c0e0822b0dde47ec09e87a10f2e06c401696d907da06bc2e588150be61a243e78a0b0a6e14e42ce85590a3a152418782a922de3dbc7778ff1000a44fc8b081bf016e038c096847b26290aa60fe82fb042a4dec10b951b047e1794318890b011e0cfca7e422b805a5b641158ca6852327ec53b422b844e3b7c3e7802d044e04f43d086ef23f6063c0c3868f0f2e5b643c58a0b0be61a240e0822913da08ac0248533154a189c3a584db04d60e54116842c84571e843cb8549045508b62998aa513b2136c236822d04d508ae86282b92186049c37b84ec84534e1ca1b8556844f00b40b941fba4c64bbc1544081834a14ec0d5402d82da055c2b2802c80bf10341a7830d00bd00b6040817f005a065c0c886ef2712329ca6c856b0ef25e64890868b0d2607ecb3b8e6305f907ee36481f383fa0cda040c56502ae00b43218081032a05f429f816d194e151c1488f0f03ae15c40efc5d5188d02060b5816d0c86037c3bc856b005a329c8908e630a9202020ecc7bf22425e643469408810f45647fa837b2289017e6638ff4805b1594016819700be5404200405f8dde00b40c8817f010e065c0cc8043028605440b6815702aa32c49c486ef0f2e1a242f988150f9e1efc3c5856b0f42010c1f6805f0e9214142998ad1257a076437a846283b31b241fc81d92cee0a040398241044e07843f481fb08ae0bac5438b2b0de6143c98841d98dde1a241f6821707aa2caa02fc6ef0aae1d2c02f8ceb069a5b541cf82f50d4a0be4376405f8d920fe4017834503be07740ec846d08a652fc23791030dde152410b805f08424874b94402d82d600b202cc1fd058500b60ab85650ef21e5c01640579da63d2c614942e805b05b432187a101be15ac02b868f03260fe41ef819b001a1bbc0a9802d0e9214cc9c3843f00b20e94023807304522b4202cc4010dde10b42f982c900b2022e179808a80b30c3c1758a8716561bcc54d8a4b0dee0ec2016c19307be066cb25855700b232c4039874b0e5211a40168429072a0cec40a868904d6498c612402d805a17cc7d8842b1ab609aa02cd64b0aae01cc21b872880af015c29c85410359015e3cb856b0f42190c0a8816d02aa037c02c8045032a14d4658807304561f04b598057152e07cc1cc836504d508ae37785f303e61efc65341f382aa327c39440598ad61e846ab800d0dde14741fc81ad061e172c2f986890d1e205402c928f257a184434a927f2ab255ec18886cd2621016606f805903ba011ca8d834d00e64b141bb822b048211640fe800d03e611ba394c06502a2054c65880310e9607740ec826a8e0b186421641f383e626dc7f346e7a43a) (q (ReplayFast.packedGroup 6 0x130c83d44d59d321d042ef912b05a23e62261c5dd20f912ee3ca87890e950c7e27e893480bf017c18f449f8eee29ca231c235073d110e3ac94e488174b7c85985dd21710e5e06b8442866f3a3c2ef8dc683f30cdc62b8397066e118c2058647243e5dd435386bf18ca31c46428c7d15fe30d4640876b0f7613d430484910d9e25746fc826d12d62d1c42481f917a2252c5ca440b8c8e102c502891b0d4e31946388c05190a31f457f8c3519021244304826f12b9118e19b839708c6315a244c3bb279e4a149a2446f8c121ef419a88772459118e3ae833f89fa145219bd78d072e0cfc19b8c0308b316545fd4337866e10fe617843b8b2a315219bc33718f610862ca8c3e866f487c35f97750c8e07e419b83b798c616546184337876e0d74137842108762e4c19b8b9a8877165463b8a1317e510862ca8c72876f27f461b8af517162fcc61d433789220cda19fc3b7181e0cfca6a8c60867f102c5848b9f07de318490f86bf067d0ede2058421076e535462943b78ebe20343ac87d90d4e1a2c32385a708762fec60597ad12de2454a7183b70eee06e45fe443b8ebe203432394d515f230bc62e8c5918821b3cbd686092e1d10862108a050d22055c219d60317fd1086205891b140a0cfc71b8b8f07de2be219fc4e9067d102e3a997e28803017c69443fd95f20fcc5ff41ff83fe03b21fcc3c3250d0fd6399873b0f510e0637d8380867f0cfc2ef85e123610f9601d83d5849e0ff21e9c5a90b4e310a1d8c27b00610e66129930e872f01d41cac15702e90d968ff90bb0bba42d2080c10106c90e1605c89c687031bfc06b8d9682ef05540bb436f97260fd457e4365a17e177c903433fa12a177484943378c121aa44ae41018ba2175485d4075820201d2198cc83180a0fc45ca430d8df60c32191c6910d321c42190cd030b3632b218fccc50996339a18ec10b095e12a46a4431192de20ac187d73524590c3637f86a485e747dc9058639226d04064c8810085e3042c24084751ced0b760678f5f0e210b3699588ac858f20046d0423f883e0c9a11dc31d063e01ca10bc321064601ca10ac41317ad07ce0ab81f2835b06b41ef81a681130224bd8830e8423047494941ed990206fe2cd8c3a811315940028c5c810348cc4e640578d6a22da002c057000a1bbc187840901024e44193920d100207b44e2408180ae0b1c3d280050dde0c3c9c88327059237a490682f30216603c308861308da020406a84df0a923a046fe8e391bba54141b7861b10f1020602b830f058e1e942b280050dde4e44193840307da156404080890a760664496819b0429022639c87452c9632c2040c6ef064e37a490687390d2a1d1434f860f0c264c5c0b980d909be558416e8185037d015e2b2830f000a015c16386ef08160c9c40096c505da1e9420182f307da020429d839f0112085c2688c6117962ff4b918af681130e7c1bc8bca81030c3c0028057058e1f3c3df86ef08160c9c17896e30f425b14b8f843d01120bb43bc87530812100c95f849f0a0a276202bc6ef000a0c3c20582c710021e9490687a1064e100c18383ed0ab2015c0d880d902d632e426f96e3258a5c7c0df853b031e0e7c04041bf8dde0c9cb8f81b1060e490c040c549047e023c37c89471046085c37a85e480af1bbc002830f08160b1c3d287a10f9e1efc3bc8753064e102417996e300ae14c429d8537182a53bc9628459010205b45dc8549037e3f2493d8bbf139d06fe19f8b2c810308440404057800a0c3c377840b058e1e843a98779064e102420187bf00ae14fc2998d5705d20bbc21289d905b9015e002830f08161bbc3df8779058e1f3c16681532dc60c9c02b81ad0aae0b94282849e80af1bbc002830f08160b1c400832705e6100c20487bf0ef21f3c166816d0ea60b2429a811d037e15241f68057098608ec2ea821680af015c10b8a4b15362414a1d8ab2859b1bbc19387bf035608460b982ef04210b1e3778005061e102c3bc8753241a0b1c067c043019d0b1e3778005061e102c3bc920d08660c9c16482f30a3a0b3429d82c6859b1bbc002830f08161de43a982cd241a10cc19382c905e614740b9830d058f152416342cda41a036416697b6861f1594187430d82d614fc18642dd8c9a27e202fc2dd00be1344651430fadc6329a186c2f903ae311a17cc2f9216a175490142f98ba6178485f42f58efe1fea179c6ef290a0012172c2e505de1a9216ec4d900bd0b5e88d82cf05aa3d92163cb3b133a4092161cddb16ce3cda15dc5db03690ae613182b509b90aa649988c910b90a2605c81b484eb031c461426b8d9e2252061c4770185033609580cc82c70cec13a415f82be058a12bc259070108e63dd96ac846f1ac434b422d8d7e36b2115c12517cd08a63578d92844f1aacbae421b848650f210ac69506210436091810c840b098c41e404d84c201320f9c5c51a8d077633a820483b3095c11c41cb808635320d7c5c91499046635d821a8227109408940df8dae1cba061c0c30c7d033605f968481171d6467b40858f0634ca02fccdd099a32fa02cc377136d00b621d9158800b159402c8005005a03340bf96d9031a06140c5816f027e1bbc28e87a50f4e2aac9c48c270ad2135c07280790af20524433885b1266329cbcc94d907a6122404540598aca01640168005027e1e9cb71808500be) (ReplayFast.packedGroup 6 0x2220fdc6950c1e1a34308891304c61c4433c41cb8e8e0dc45c7875f1bc1056e39c87450e8e1cc41d98e433042192a026c69f0d1a0b0408584450c1e20a200fc01f009a333c423815a828b301457f83f31905013600f815b009a0514bd884f1196106ee08584450e721d1439f860f0e6209841b384ce828b1e740a28531065505163ce8a77065501360ba81bb066e1e8c3ce810b088a183c30a81fb272201340a28e9518b105163ce810b088a183c0a285df1bea36ac7468ddf01ca3c1430d81ca83f706ec98b879d0c65072e53d97728377056c00f817502e6072c3469823101a1cc49c983a70e72151c0dd86a70e721a543a2869f0e7e1cc415381fb077a0e1c17f41cba62e1e7465341bb9146042a0add52d003e1e7462b40f9828a36fc0648db2803f007c667887d1ba6098c03287070e621ce43d6880f01f21a7c3a3868d1c02056c0dd871905c205ea0ddc01f199e21f46e9825d0482173c0f2953b107606ec41788b6803f03e443e86950d3e092c409801f01ba0994196824f03262ba40e58304849f092c43e80f90e8a042c22287370bda54ec0dd888914e232c200fc24b0f46203c424810b088a03e42e7860f0c22185400f817b072e093c1dd840506ce547c52c8a3717ea0794a9d81bb1b220bc4a7c424f8d3e1a3474582e0803f092c3d1887d0bda203c42480f90b9e042c22287390e8a1cfc30786110c2a1cc438c81e52a7606ec6c882f11112093c13084cf2b0e0d3ca8f8e07104e007c4268a6b1b31093e07c87192a7606ec178816d049e0554460424b8d3e21f439c87310f521c1c346838b02f6224c16082690c1e18449b184e700ce0794c0b882f1b2217fcc11884901f2173c34a8397081a0f0c1dd83f91cc64ae42e1819b112a01f41258ddb1c210e5e1ef8876871721f439c87310f5209a4307861126c6139c03381e50e0e1a3407c85ff0b9e1a5434f839702da0afca9b9587069e0fe495c85c30e8e01f4593978b1bb6384c6dc40f990fa1cc439c80f90f5a1d1434e85ed0b26203c08584450e6e146a07cc17301f20f041e1887d02ea101465540f982e621f407c88131ae903e643e80d71d161d142e787390e8e1cc43d4870704d2019c07c981708ca364441781a5107a22b41c58d2e905f20bc08540c382161114c188e4f1a8235940618e4a907b079441e8894849f07947298dd11b1e093c4e748c18e8e497434f868d057e507245bc849112922b6085824b1147373470f438787160e1a41ecd9b1079225608594f9261e370447e8cc89127183c30a9537080a5f4243ec10b088a1d1439b8605101e17f443cc5bd0a3521de1fd815b00ca018c1e243df8e721d1c0ad83df1d2121260959578908f1c0ca448dd2907b37040948d80907700fc01e8d848497092c1228dca89e3018427848299bca3544580421b9b6236040f2953d1052222c679821a906f20dc6da81271b0120de09281311b191f1614083248be717cc88a42838f8a0a0c38086a485631bf41584833a37a17748db482f88ea11fc73947cd8eba4d949b74005800a00623cbc7cd0f2d209630d8d2490470924718481d817643fa0d6c0b303590b7e36e82de8aa7154c3ffd7490a211fee94f89868feb1914c16451989f614623f7c4fb0aa51f3616787cc85a3445c8a382d11efd057e0af8ad28aa3049c2a847e98972503a2a8c37b0aa1151e157891d0a8e5e422ebc5d720f91f563f487d523fa12048ed47e989061fa23e7c7870f9d1fb625c84b51ed91fa623e848523c51f5623f848723bd1b9e336923880371b9c00d47d1807a00ec79647cf823a501c95e47cd85aa3d6a200c25b2551017e02f84008ba317442a48c808f7f566494f883e8f3746e429190068f2f54647b4406d80de01b214ec1eb0d6a0a72344c5cd0d1119fe95d867f20ad08b640686e104591e560b384d68f231d5c9c042cd882a0b34ba8478995765a723c1d24118ed1e0628f852720091d0e3a18b3c8ec70c245a0475f8ebe16bc2d68c428ebf5c946224743987e105c5e347418ee62102397c75727851cb635b8af48e531ba4a2a429b8d5e0c24136829a8dff104c5e446fb826e531237bc9d50f511bd62098bce88c70eac23146f38eaa1ea2378d1ad23561484800428f851e24f22c2c74f0d561b3c2d8871486871cf43d64159868605642c2877b1d211bb62ce840f26091b5e8de900b0a4246fa366c6e903731ab40dc40df88be037a2b4c7390ad11b263a78ebc846f111411b431982b20c62141c2832e311b1e372831b2c491a9e8438c808103105404089368d2f1d3ca9f468f83560dd40d346898cd246fa33ac6a303c115c63a485708ccb30146428415168d18fe34886990e1518c639e87aa8c4f1ccc8cc45398a72451a311cb37234918662398d8b25610c0e05b83028be7091c128910a8ba7017405b8f508ba3152462684cb187516163ab94f7068615c656d83ea8ad716142c845698e621d1c3a28e2e854f4e7415384f08aaf09841054555ac6a43742a3c2670f5d15066368c0107e22e421fec3fd18bd14e670490df199a3bfa29ac8c1158514ce34886990e1d14c62878a8a88871dec221450f8b3628e2286c6930d361c3a0a0c0e5028259fa1e9c3d318de1694628450586f62a0a276cdf3281d137658789171649136e12a948689ab130c26a85e10bba3d34168906e89af5d3cb0144c38e82))) (q (ReplayFast.packedGroup 6 0x4cac38e460f997a349c2fcc6ad2cd117de2e085cb190903fe335887b2a3603fa221c5670386110a2e9c5031a864b4a1d9cc3107662f1cbd88c3b0d9e30bcbbb8af50ba630dc500864717f60fb49bf45d3af6230ec0008b8b2eee2bd44fe876b0f72174c61a85a7261a25b4054874117f613d42f4c56b1865174ebd88c3b00022e2cbbb8af51302203c2b6840317f6104c45c43b398624bfc1d997b118750ece5fd877b0ea630bcbbb800115ea2e2c1f783350ba630d4407856d1b865eec3d48c3707560eca2e9c00117160cd4bbb8af507de09bc36789fd0ed6169c986808112de25ac0548b3d246230dc1eb8e0d028630e430597390916580c9808c328ad75d843498a0a8ad320242e193ba8a8f1de43ab84fb0565144617d82c289e31ae43e544cf8ed637e42d684f51c690ec6368892e84ff09fc1d844bb82525112239c1a7035210ac059446f8d721cb2233c6f5180511963c286cc888717044a187490f0e0474212971b15a208c41d443df978e54245fd43d58d5a1aec58243b38caa28f2158c6f10f021e6a06fc76f01bd005600a82b08507005414143a1802a1bea1cbc01508850e2e00a84ba85470054151430d802a0c321c4c0152a250e0600a838085cb00541724387802a53121b8c01507110db600a97e88687005469e4337802a4ffa196c0150d090cae00a95f881ef005407b4321802a547218ec01529850c0600a93e285e30054a7b42eb802a5022170c01528ed0b7600a893a859b005435242b3802a1d2a153c6930d361c2a13bcb45082e2f3a127c029005e126c4a9424b92a22dba11ec6bd0e1d086e3a7874d174507ee6478b4d1c1a32220f2d26f2c2d078e1ea90de83971cd41a141bb8602109438241658dba0b320b0c56b12b5056e3a8846e821702442e9407d824e01f207cc13313a503860948dee8187094413b4097818a1b6204ac6b912f501f61238094809b1dbc4b8401f81ba305a00ac69d0e8a1a3400a804d003e025c2fb807d140a119c32e409780fa1a34bcc80970186007c02680150e721d1451f81791dd2060cb2540c3802a05a451f8ad880fb01f400fc01f0e8a1cc408584450a22030c070804d00c213bc406815a803f1d14398810b088a1444061804d0d1a056c00f87d88187038402687710092011400a873f0be215a406140e1809a042c22287450d1a1cc4288979902b600543a2873102161114288804d0ee2012402280e10bde030a070c10b088a01343a287310a2228e42548e8481872224538404d812e0584026868d140a01d204bc1c300290136026807d8112005451f823c809b005408584450e8a1cc400f804d25d617e4288816109d22034653404d802a007c06d87390e6227043d68703211d007e39f8569049605bc00ac01f00fa030c0708061002a1c24657401580fa00543a3804d02ca0db4ac2828d0c1e1854a00801f01861e84070804701f201241788039008a079441b88270c0621c467e8043012e06ec18e93c9148617846a441bb8b9e06f20b2c07d002a007c06187a101c2011c07c8049008a20dca12816505e203e441b8db5043636ba0b2c04905e200e402281e5262103e607c8255049237aa07cce41048e3812070c04d01c1030e00a804d0e8e4a0c03e9425002a030c0268e0b134a03e44dc89a300fa1ce439880150f561c1c2658e8481f3030c00f89a50c2226fc0248567263626ba061c04d01861a3439887d3147e0caa061c07d0e721cc400a87ab04ce1c1c00f89c5009a1a343e986950e8e184430985cf0ace15cc23982dd1552085c2cf836d01862faca0e4015809a01f43a3860f0c2a005492e809ba80205ea00ac07d009a338451f807d284a01343468731003e1e943e982650f4e04fc39c82b301aa2a946c882f1013600541658067146e371c07c815b8a6229da07cc5cf0375026e03e804d284a0acc00f87a50d1a01f406a8a3f009a1cc43e983a3003e1e9c3d2807d04ca04fc5528d91284a1cc439c85cf019e137c51b8dc70256078a03eca3f003e01f404d804d0d1a28141d1409b8d3a1d142b6809a80fb03e434686950e1a01f40268d7502f503e6026801f0e8e1e9c941953702b501f6026807d0d2a1a343888a45147e2a14070ccb102e901f600f87a703f6056a026ca3f003e0224026807d02ca206c1d0832b27225ec4197407d809a038400f87a5147e0224c07869d0e8a20242f4858b039601f2070ca3f003e022407080f88377079431d40e1803e01340708173147e282465840e18ae61ce439882af0b3e0074b29404d8376007c0268089147e0e84070880d0655038600f8089009a038451f8165195e06ee00f8089009a28fc07cc3a10d1a5e6419540e1809a007c07080f9147e06ec125c31d185d06ee0448a3f10361e9408584450d1a18540b69317194e4e4440093bf00fa17340e540f98d1a1a54070870f009a5e645228a3f064233fa070c04d003e022434a868d0f421c44a2c8a3f0ae9013600f856d0d3a1d14026809b901e17a404d404d803e013434697990ada179c34e87450137162c28d404d84961ce439887ab0376026c0b6804c8137371c085801f049611143088613011211cc39c87310f56364407c85cf0136090409582ea813705cc00f80f9049615b434a868d0e22291454285cf1592026c71e80e12b29092e34a868d0e225e6400f856d2a4e058428d40898ace) (q (ReplayFast.packedGroup 6 0xb40b98037005a420c77b80bf032622cc7fa4037805a420c77b80bf04c2435403780711556442c0e7803f04d245ec1209159006e3ddc1108ff5033e45e41c6917708fa04ac1f0447d890211ec8af844ba8b645a21f0c0bf11f6442a1c6c133090e1764a7c4221805a420c0928ef7017e18b201bc0bf221600fc8bd807705b256dc4218887299608841bb837f0c6e0f847fa803722ee04ccb99402d80de01c4555910b04c20e340bf8169030205ac7bb8ef7135a00b21c6c3e700a23fd403780711556442c820844b02de3bdc091807908fa45e41c685791eee05240c5886722b2216c308447d80a23fd40c6818f1eee456405b860e889741040288ff504c2435403780711556442c8aa835b2d0229ac1bf884b22b2218c0c7818b22f23ddc2bc857a87d32fdc8bc43e780a2038c7fa414786aa4552053d04128a245e2028c187001e06147bb8135008a4564053817d031241048bc80e500f607041c691550796051c4338869109e2114531914500a212e48b889c109de2aac3fe980305f60f9c161405180f6503c056805105b259fc885834f2bfd0e3600781c102de3bdc0ded7e501a313ac8b840a7801e062408e91792bc20f4c63296ff1909003e00781c30256420a007c1bd1fea173c25391770272070c841800f208206548bc81911eee02e4144886d10de348c426819302ae4564068925f2f52029c111c75f18f616ac63740a7815657ec05382d91dee0024885816d07224554aba914481a306f47fa800f2082064c8ac81c3210605542539177032a45e42e781911eee0a2443688db1a4602e428e8d57023a45a425e80ab2f9a16da007c5cf0386420c2539177001e088c0688f76844702e42768288801f129c8bb800f01a3159c0de8ff5094e45dc1f485e722f215e409c804501a2047c015802519a249ccbb8822281a306f47fa84a722ee0fa409c8f5f0482034402283771586070c84185cf228a24c40db42238ebe31ea007c4a722ee0fa42f391790af2050c0e19083037a3fd42e78f77035601ec14484bd10da45a443188830a7e11c41c981490c6e0ddc1cd838d001e442c2f9822287d3070c84184a722ee06f47fa85cf22e21804063844f0a7621b443788731a46231c46a84af0342067c8ac8f772146563c235937305920b64017842f22be442c25483e908fa112c3fa84e50cbe45ea257c1c3210645c4227886d1a46031c30081bd1fea503c36644a78ab206f47fa85cf094e420c2ff86d92b2a039447c44a7895e45e40de8ff502fa4104a2580e50af2212c4318185094d12be0de81891fe9129e9118f76837b070c0de42e3818e5652150d4531a5506f684185cf024a38b4a344103837a45ea073c84d289502668bb85df0266039c7bb80b92be2565404c8ff5001245c40ca827522f1039e0cc819122f23fd429084ba813345dc0aa809902da45540a985df036257c47098ff5069e0d6c0ca90d50bfe49b43eb8330813345dc2ef813303623bdc05f81b510da21bc6918cfd0132039c8bc85ff22963ddc03b95fb2baa12f48af84e922d25d24b79929e81cf3bdc8bb81330bbe02fc0da886f19fa21b442b81950332066c7fa8f7722b2039c03b91452baa08ac8af851d0a460b8a073cef701ce02668bb81330bbe02fc0da886f19fa45c42418d2b01f23ddc0cc81910131039e1d591770266177c77b80bf036a21bc4268cfd02aa050c0d88e2702f60fb4a6481032bc657c400480e70962129c2578ff50126243c0ca819122f217fc7bb80cd18ae12fca4684e905424a6461146078c0e21ba375c0c7017245c47af8f768a6f120c23b847d22ee45a48af853726e51b6605c86cd833e3dda353c5d522f10e3e04187e884bb175414441bd84ce09a48a2813104c6435412e910b039e1a9ca2193c5109a0a3443794191dee02fc2569171071e06f2353c26704d2451413190d510fe2144a21438f8b9e452a1b5cf911f3e11f41c7429f8ca60dac329829e8d4b276c79a469586aa5a02346c3ff0d1915562aa8b8e86bf0d7c6c1468d82aa52e22aad7a7172615545ce8599171515564078b8f0ada1a545cf87b910222e6cbbb8ae70d5e1d743e381c325fa4cdc9b285ff0c0a0fb43468693172e2e2c2ce85c1171218245c88b8d04de255c9ee8b99081e10542098777165e2df42aa96388d3f203c930469daa3659aa34ac80524911a3620183fb17391a162b388130d03070c72846798eea4c2232ec15d0681192e37587f88c6712b441a461ba686163230ac3cb1acd1846075837f020d183e1bf8df72b6d17de03982692edd16fe7b2837d1e71118e2df85fe86bf159c00c42998d7213c4ae68298846f011491f416782ce1e22108c5c10bee5c2c2e385cb0b3a0f1c307861b188e320463e8211102a320c62b85650eae000421393710662195411b42118c12125430a8aff2e720d7c4b78b9504224bea1afc751066a1aa43048a1904de02a41f7937f2e7207ac30892fb26322f44452835f081e31fc08e84628c371704b7e460f98e2184c3074211881e0844ac046139902000462b460f9902184c5ca860f0c2b5ddc62b460fae160f1c19888150c1e56043328c831c1a1d3c355966f18fd183ebe0896f12d624543408cdb1a02109c32a860e8c272e54b858c4715fe125413783ef0d5e184462b856509f61d549b894f117a238343fd4611878e2d1c3328081126e) (ReplayFast.packedGroup 6 0xdc8418983014e00dc84180711fea01047bb802d1ebe04fc8a280ad22b200d442b886d30020262056c0411eee00dc84181a30d4d029e0208f77001e021c8a5917081330e3477b408780e23fd4071803705c6420a03cc51f01f101c60208f77033e45e401b908300e201e404391770bb206da043c037210600b409c86ea80f301c401b97fb210501c643780411eee0644820803721062134ae0406b869e215c20c83c4808300dc8418071208201040c98ff5033645e405c95c4808300dc84180712082010403c8ff5032a45e4035886f19fa021c8aa884d10da348c095813922b20554007817b0baa026400480fb069e16d41984099806e420c05c802d2b7656dc8b8910b01ae04ba043c0b902da3bdc2ea80772baa03348af84bd089501e601b9083024a02e40d9886d10ae0414020802d01c653b4ab9834f06ee431c043404180e2410401b804080df038ca64405186ee10a4037805080e300dc84180b901ea00dcae0908280d700dc84180b92ff5016609b960080a30494a0a403780a23fd402c9179031e4564035910b06fe37dc0288ff500b245e40c681832082063c8ac803700d6442c0389177027a3ddc16c82fb00f600b4007958f156602b405a80831dee2a948b8916909de117c682857d132901c61bf8f7705b2147409485230c2245a442f885d11162114ac7805311020892035c04700d501be42c88650b9a15dc2bd406b805a34fa01bc05922f201447fa8183208203ac01b806b22ed00de0288ff500b245e40c19041031e45640c68f77005a04f401b80db025e442c16c837f1aaa212c0784037805a01c402c9179031a45c404180511fea3ddc8b4803708ee0aa202cc02d00b245dc09e806f1eee010c734406f80a23fd4016806f0a4e45a4038c0491a7d01be0168d3f00de01447fa9041009245a425e807110ba24ca038c8452bf61d941d68ef680df05fc7bb806f22e212e4041818122b201648bb813d00a23fd4016812301c643a48b48049154a341477b95fb1086213c42d8505020e45141bb954500d901be0c0915902fe3ddc02c9177027a16740288ff5005a036c552812f00e645a488582fb0a4e0b641bf8993257e262a02cc0511fea148402c904101d601ae19480e710b101660288ff50ab216740bf81811eee0164029805b00d604ec8a285f3142e0954550916922f60754ad286450f9e11c202cc0511fea148402c9145027601ae0c0915902fe3ddc0288ff50a4215642ce802d00d645c406d8073025e08dc88582fb05b2264a02cc18122b201442a88ff4805b00b40288070805b01e4820802d00830264841402d80f24104020802d0756003c0ab815100b23bdc0b6915506aa01bc7fa8193032a14fc4ba93bb22f24f5c5d440719fea01e4820802d075606040b580870d2a455202cc09100b201c47fa405980f241040a88041005a0904028819112ea420c02e805880e301e4820802d04820414038818107ce029a038d083017e22ca037c3ab00e201bc032800f016e206c28e8089028e331a05bc7570aca138c30c85170ce1029e7fa81270756097203cc02d00de003c0539083026202dc77b810322f201e48a591710bb618ca03cd08300f2003c7bb827501a1040e08180a721060904007914b033e45c47fa85370221040e0539083016e3bdc05f802d0262090402793111eee420c037800f252e0e144378cfd09d6050449040b7805a029c841813100820eac120800f298e45c4063844f10e602dc02789a922be50dc8879372816f5064aa886c70ba1029e016805107ce3fd405b8f77031a062c8ac850510b2213443280a71dee05bc5319154814f0f9c0a180a6816f00b40288ff5024e0f9c1d5824100de003c03d80b71dee040c8bc818f22b2021c282830310b2217467e855b09d624140a0c4c922e1040e037800f037902de0288ff5024e0eac0b7915506aa5a040a080870af2040a020c02d22d2077c8208041210601447fa80eb0456216443280b71dee052c0c6818f1eee456403d816f0c2a45520a5d16903be41040209083005a01447fa80eb045602dc77b885910ca45e42bc8221031645640b7814b0796455205bc02d22d2010484181df208201447fa8127016e45e4070c07917ed02de01691690082420c0ef904100a23fd4075822b10ba21141d58241031a063c7bb8087016e1d9407091712b3e45da115c0511fea049c282810922b2149c081c18f22f101060ef802d026241048b4806f001e01047bb826901a101061158ef7017e077c8208079005a04c48b480411fea2fdc1ce917903464562020c22b1dee02fc0ef802d026241048b480410482067c8bc85d5262220d423d8102875b0e348b84269889e37cc3b2422b805a04c48b480410482003ca639171130611dc06394f883bf00b41d5916903be3fd4093822b1fea05a40bf818103063bdc7bb808722f212f42938d9c83bf06548bc916903223ddc25e80512106003c0ef425da2b2021cab885048457420c7fa802d0756090411591790332066c7bb8087017226da115d083005a049c2ea852704ba3ddc0cb91590f6608aa12ec60704b908867bb807b005a3fd409383e8814f410403c80a6806f45a485184b5031a45e2016d145005a420c1f09171018e09a401b822100de01c4555910b007e090409583ac87c300dc1c6c00f298d08868bd800f090a531c8b84037a28a))))) (q (q (q (ReplayFast.packedGroup 6 0x24e0aa923a810f1d6465282b281070c9c007407d80022ffa028c07d0b9e021c2748051010638fc62f4087810e020c2e78c5f07da50740ab96030d46024cb75809f09d5024e041941d145a5d8c10b4087af6601460419717010e173c2bb8c4f0b5202640ab8093102a414c90183cb0b8e47340d081a3031e40947cf90b500a215ec21c842d10d20b24422958e81275074041808701360fb43e180a7014a393404940a58d321a8c36086c706360afc38782630ce651941c540938106024cb719717189e16a436d85412d8225bc47394f508b625fc05240a7ae96026e27e85cf074502662658093810630f2043c08318190216368848d099a1312041cd690b3601f619883ed00e3070c1ca406b973a15542cb833080bb22ec4b78722809f191c22a40418eba100c91d88d30e7a068427d855280171e1c9908235242a1ba4119828508d2021468f811b27d1001e0058f8300fa3df40228f3900c601940208ead000e05ac7a8810b0246038c94b94ed00d621b2003c0451e723d0c0208ead00923e5c0238f65000e048c0708fa7031e3e241bf810e800f3d0c0208ead00fa3df40228f3900c601947a8810b024a001c0d9837710de0f14426834f14d501060058f8300fa3df40228f3900c60184032816d02de3d0c7a881cd080a0abc1e2800f06ee412a005c0491f2e011c7b280451e72018c030802300ca01047a8800b069e29ac42888cb00e2013c1f98d611eae25e4104845500ba5f9a027c04f008a3ce4005834f14d6214c45f806300c2019404383f680e3002cbb28a2c80bb0dacacf85128017011c7b280451e72008403280711ac23d5c10594d9145a27fc0208f51009e05a40238f65008a3ce40388d611eae3a5c03280210416536404983f1055a003c12286170246038c7a180491f2e166407e805d109621447c88863110623bc1078083029e3ea402a800b0c7252bc18586628127270c4d1859b0b3226ac4dc89b30ec2577c2f5833e80e301f47be8021051a155c7ab835b133d013e756807d1efa01247cb80471eca011479c8063004201c47ab8093009e083c7d486391ade59ac511404f804611540228f39069e29ac42888ef008e3d940388f5700fa3df41b1812300823d441f680491f2e01940278617278218ac7d482490c7211ec6f88663001e1bbcbdb4093808a3ce40238f651d5a01c47ab80411ea20184010806501260d3c04c828d052a0834007862f065d024e0228f39008e3d940388f5701263a5a04cc0491f2e3e4423a80451e72048c7568a6b10a2215441c88ff053e567c7d185230ab9024e7c880451e72048c07180491f2e185c02ecb6901f901061f681b102f601740208f571d2e0194010820b008e3d94156800f048a03140228f3900923e5c0418f9108ea273a041c0491f2e011479c862b25923ea2020c0451e7204940248f97008e3d9403180650486020c6b08041051a21446558a1d1f3d020e0238f65008a3ce47568071852e358202ec0471eca011479c806300c20194038805d018a003c0418f571ac2021e14681cc810700748844071869e011479c8a6b10a2232c41c884d024a06c41f6807d1efa01247cb80471eca008402788231f52020c7ab83630132209c122800f01363e4403880471eca0914007807d1efa01247cb802100ca0834a00828d1d5a0a7c0438092813718ac04d409980923e5c0118d7d08ea11e47c88fa328de1e3c1704083869e011479c8a6b10a221fc09280491f2e011c7b2806300ca013c12181cf07c607c450e930f1d5a185c7cf847525123e4203ec047008a3ce42df807d01320084032834f06ae3d5c1058083056a0d547c1408380ca0d3c01083571eae082c03e8047008a16fc7b282471e72049c0248f97009e3ab4086835510ba3e0c155800f018237c471884751f52083c7c8407d814e011479c80491f2e148c7d185271f4e179c02385bf00fa27742638083069e14942948127075600840328d771af6013c1ab835506b20d447ab8f831caa3a5c105890919420aac15a85e513c2003c02e845d241d029e03e80451e72011c2df8f65048e049c05688b1076901f605b80a70106011479c80491f2e148c7d183ab008e008c3bd856d074a1cd43d5835700fa3d5ca378f90816f029c041834f008a3ce40248f970a463e8c28e83ab00c600842ba877b0ce201f47c8820f151102b60248f971f3e11dc02380450b7e3ce42938fa70a463e8c7b28247024e013c50e930f1ea217ac4ee84d313a1020e02380451e72358c7b2407d9f3e011402383ab073e3ce40248f970a4e3e9c7b28247024e020c03e88b1143a063c7a8408380923e5c7cf8477008a3ce41d58047074a0cec2df8f65048e049c00e8023009e02b41a98f57254a058c3298083055a3ab2056c0491f2e10c423b87490e6a011c7b28247008a3ce409380651afa013c7c183571eae519460a82b90c2e020c756882709564daa053c0451e7201247cb85231f46149c7d38061250102669fe810c81271e9c7d14087848211e404382451efa003c06e80671e72148c06e80671e72038ca8685cf1af1021e23c8247009e042c7a8812b104e231c67e930f10a2510c41695531eae00241a7826301260a3410282131f2201c630b844c80830d6c5354037807e4cd2016d33b08e1003e0169177006e420c00791710bc6021a007c0411eee003c8a5402d814e) (q (ReplayFast.packedGroup 6 0x42e0018112820f000c66841058006332a081c003196503ee00189e481eb000c33040f180062fe2046c0030119039e0018ba681c3000c56a40dd80062b0a068c00313a903360018abe816f000c49440ad80062af204cc003157501ce001896880cb000c55b406380062aba018c003006101860018072809b177c2ee8f4a80931c5c8b540478e2e45b2022cfd10bc64092021d07f013241ea01cc627043d008e367820080433f9489485232269007635496148007000c5044007a49605ca001c003000e27fc51685992f4e2852003c0030ada203c024804700460194bcc8ee7242e1f3434593b707e9000e0268a2d00060184bd884ee8007000c00e8007145a27fc02480430b32285450185bd03ad001e021800700925d94a6c9365133e3a5c4bc8a1f03d643cc87d84b7140500760018039144e007402693651459007650d801d008a28b200eca1f00c20074010806529b20cbc4bc820d00c6267c20480a11359018e4bc81eb040e43ea027c403130100e650180ad0072000c02783af2f3228b2027c049000600e4021800700c6013c16c898e815b00e400180b71b2a013c02180070092018c16c81d7019a070cb848155131e1b941d7870b0caa27ac5198413141e272c48380ad144503362e6898f02ae2064b0180d0816f010c02481d70b82010c02481d70b8e14f450d4063a39a12dc8e340398006012402180390b3a075c8a48a6d00c6297c2d185a70199018e2ce914914da1a1452b85ad01ea296a01cc04912fe000c01c88ed0856280c0278a23139608744c74039807228ca027c043000e01240239129096e44c201cc40f00060124023804312fe00e40eb91f7226e480c0278a650c7225bc179882b0ce629840318a690e9a1ac430e84a91469018e7738a52807301244bf840f009e25bc473806300725ec452780b7151500e603197b114d21a14031804912fe5ec454f8a4f15ae103c027896f264e5fb44a892b7099209242e780030092010c0e1936d08722a2c2b6803880c7000c02685bd03861a14024897f0c0a15642b680dd00c603c452d406380c629c206ecaad0b322922031c6db08be133c53a404fa6324bec532404d943601162cd89fe8007013c001804d008a01243e3881512fe167450d8a2314664c644b788e700c6171c5018a0f128a27fa068c50f1435018e2e689f11411011600185c9100e000c3f9804d009e018c03280dd008a0ddc1e280d1158a165c55840d18f8e000414840458006013c02687f3100e172c06e87990fd61df4030804501a2299c4e88a5b14ca295c35592930a6a0c04305876f09ea269436489ee81a3000c027804d0fe6201c2e580dd0f321fac3be8049008a03845568a9101a2117c087901681c31df4070859715810386507860b00c201143b784f50b2e2b144ee86ab252614d418089b90d9227d206ece6d1396011c0228379140603ec068caa709a22ac2026c04d01a2289c0278a1b10020374501806100ca1b4451980e701d60cbc4ff86ad091a25e413780e116a6263cba18e19051d0386023804301c20bec511840f244d03ae3a9939281cf27fc4f5856b0b2a285206ec04f040d0346026804f00062b1c06885c90c4103460278814816f27c454f8ac7008e165455a815714d2580c4a2849f15ad013602780030b3a01244068ac7100e25fc56f8ad7263225bc4738a8b13e22a7c527894514d100e601c94f9024a04cc026404f8006203c516804f0b7a2852027c59913fd01360248043008a407c79984b72031000e0268809140601340278049008a000c05b80d10b4a03742a78a911c7e14c206ec0b70b4a452408180dc81a3013400180b701a2039c26880eb020700642e28a1481d701248f480431f360114352854f0c4a04a42918a912eb2055c82740e7956238fc54240d1900e013205bcaa71c7e315a001c0030b42286a001c04d0efa013c0248043143602dc06886250206134400191e90f422a0407580e6820745240248045153a1dfc67a8a8481a3013c02680b7009201142ac854f141d02de50d804300920114352851d016e134400c89e923d102de50d859722922b72026c04f01a2013405b80fb8b2e286a05bc049008a02dca268a0e816f03445018a330b561254021804501f501365458a0315be02dc02689f1153d01365638adf0b5e125402492d109ea25ac4808581028654442078815009a25fc56b40b78b5e12540218045016e2a7c07dd2d109ea25ac48081c32e6e1602068c04f01a22ad4a4880f50a622b1a068c0d113e2279c53a40d181a2040c07d9491154d040e62b80f514e9034628785cf1406010c024804529222ae43348a910d4a4b443b5896f12da4c9c47880d10086012402286a51522011c312878b0f421e9432880e7155a03ac95b852b231e13dc1b940fb942a03d6021804503865d4a078c5991469033652b89e714b5013e02780cc81d7011c02186391ec212dc89640e78092010c8fa8fa5096e4802070c7770bf5037654e85c5156103364008a32809f203c50497771406013c50d85a9101a25e450d802100ca082c0318061008e010c022832f144e03342688b5306120bec16984250789013ebbb802100461024bbd804f144a508a068c5230bba47a2066c049008602960529164816f158c11b40ad8092011c37094a6814f1b44ba240a59ee612dc8b6409b90063b9a04cc5db0bad) (ReplayFast.packedGroup 6 0x1e48de8133018a46fc2ec80d722963e0c055886d051102ae06280d7237e032c84b8079237a176408e8f83017202348d7854b0a3a002469188db281e02ac2db904905921f6c0c9815f0c45023628e800900f246f423c80cb212e04cc06291bf0bb2157c47b88d108c210bc52a91a708b64a4472b854708a501e62b280cb212e03148df808d0baa032c84b80ef236e01bc0778079236d03be28e853f235e00240659097018a46fc0df886d11a2511cb0391a7085e114a06bc0d7018a032c30040d7819603142ff80cb212e01bc2e78079827214fc8d7851d00f20236065812b212d01e600480cb212e03148df81b510da21cc69188db0b6615e48248193032246947c188c9015611ec16a91c1011a4552004c0c5237e002403c853f235e12f47c180bf832202fa03cc0cb00f203142ff400980f2173c0659097025603148df80bf032606448d28f83017212e425e91b7235e11c4144886d1a4617fc15b9595001205ecadb80d7223208bc8f040bf819605d203cc0cb02ea01e406291bf032603bc0c881571f061a2425c97a90ffa46dc9ce811e80f3032c84b80c5237e175462b80c501a601e49c287be80f3047408a851d0196425c05f91bd00f209648db40798196425c06291bf00de01e407c9595235e121c14b80e508da47048248645011a064c0c881550a22469205fc11d0196425c06291bf0a7e03cc8d78f83096a06448db90491c8e01be05f80b91e0601bc7c140d38196425c06285d5237d032e0e1817d019603140c382f5029a006c8df40cb826a03140be80cb023e06147c1904901ca05e4bd490490d12080423591af01a601ec8df945109d621a48db88450ec903ce06291bf097a0e4c8d740cb81e605f482480c5237e061c08b8e1b234a16342bc8467277631ea062c189032a05d2061c793074254841b8406f80fe032c03780b280f3176423c807880df01bca0c86c10c3d01bea0c827905920ab415f806f04e2187a037c2ad001e506414680cb04c613ac0a788850b9e425c09080c5018606d48c1886f026e2134037900a855b5064aa8831b0c3d029e0539550855706347c142a9831605fc8d2904906fe1844b46899a852f11e423f91af086e469a14accfd124d033612f80cc852317d477442598906031c07c41bf818e0aea0b5c2590199029e18d84e901d60a540df8815014e30ec075831b0b363252053c0eb060e05ac1488961122a30f435580a718590a460b5979501d62fec61e8641185e066e0008b8a83330004617416b82d65e54075859b181905ae0758297127e207c14f893d244213647418e870d5a0b24146819b239a0aa4246922507920f3c8db9053055e05ac148819905f10aa662886ff2f5a313c6218641023a4a4c5c6429f8d9e1b446284297860e0a5a0cdc4d91d1203ac164828d060e0bb41778291055e0a8c8db848b033624fc14bd3032e861b3c628419b89b23a0c35687bd0b360a5c91283cd20a605a40cd82f8852f1b3c3688ce8837f0a54075831b051a0c1cb588955037e30f462782c9060e325435680a7127e24f446e88e10b2a1b4400c86ad091a132c6848cd3245e33e433d9793096506fe4aa81bf0b365e5461686ab014e24fc617881f000235a42cb8d3117410a5618d8c81186a0c6cbca8297052a311c18b8307260624fc2cc881f18ae34c40008bb102ae053c686429781d6320a14ac0eb0c260cc2148cf190cf63e7a147d371253e1fba13fc5c729f508d64008edf043e00141b241fd8dd208d490a8221060a11a4058812683834b1c37687de824b53e409981250a5903862b385fc81271eec24a83b0811f125c24c881680bf100c020404d809a3e642f08f4c8083010435f921f04890106122804108065a6c075809308463a4c5008327009e05d40c781c1176a13ac02f866922d90106201969b25f201040478b4d17ae30ec63b8a0101d61db424883d519120a3c5824041ad36091402092fd168a2cf44078595168d0106020808f881e024a020d2f92d36091419e8041101e4bf2020c75d11a61cf40758a0101c207f404783b30aca01043ff854c811f09fc638849117a2023c367876d25e225bc41589150df212a41488c7d245a2bfa148caeb176e0a3e304922884ff1b3cba18595127a4884be092f10b522f8a134c4d9004509763778327001e093e3b18af8848f1aa430487bb0922589cba14245887e013c62b423d8ce608f2073c2451002039a122cc0d048a166c60242459012039a0e8c1d10a29090e2ca8c5681cf5dc492285c9180a1654601402997c216a45ee40258052009404e80e684770ecc65f4171816e05c211bc5a30b5e3272119c3b90406369a115c3b3187d08962e4931e84430474b3c421f900216d210bcca92e85084e36e97c6841f0fbc040408786720f42001c003010d002e001800a841b000c2fb420b8006110a104c0030cb9059e0018166840f000c2e94205800609fa100c003049d007e001801e83e3000c4e0415f8006057a0efc0030ded075e001857082c3000c0b041cf80060fe20e6c003047507160018216837b000c1a041b78006167a0d9c003063106c600181c482df000c510416d80060b2a0b1c0031a9505460018d42829f000c69f414b80060d0a0a3c0031a7505060018d36825f000c69a41278006347a08dc0031475044e0018d148223000c689410d80063442045c0030115))) (q (ReplayFast.packedGroup 6 0x18243a9814b18a20a7c0af416b84de1ef435a86090ea6055c27e829f2c06052cb894169951a324a0b1c4132ad648cc486415f892a20c20a9c75d0a3208aa0a5c8cf061d04f6304896d129a0c42091c3091671013e407804f0eea5e6434585c30fed030636d8122809f370c3a9804f0ada0742027c13d009e15dc6e1880f18c209145c78a0718b22ffc07597b115f2317405495092df609745e5820b18a5013e407926118f6013c40797650aaa1a7c6018c450d3e03ac6e1880f18e62bf450980c101524b44631413d901e5d9209ac3270f06003a011c76b0b62008a099c05b224904c66438465189104be22881aa82575db41d340a5adc6300200bc0a50fda005a091c26f092a1ee4a708727265625ac4b34117aeb65634710411580c604ba084c779040d03e60a9965c81e731dc0008b9281df1e5c16840d78d360764ac982c081ab4e9c0f040d3849e3172068c7770ca103363ac83610565011e023907e819708e44b79318818f48b4252829c818b136473f40c3893a00c2060c5670d0102fe5a880bf166a1db496386db167d02fe05f80c10b522cfa060cb47017e03045a185b1167d030605f811d167e16bc2dc8b44817f4bec59f40418f2a010205ec0c1062902e65e88c85168e31fc6238a9318c902d601e889a80b7016c110921505020a141a38cea815b15ac638405f82aa017a055c7770e5d007e12b82e92ed2076ca6e801e80df04ec6b7401f8d820b12008c0110ada1d5c409801f03a100e609992a2803f523494c4011802230bc00f859918aa25fc342846b016a5862008c011003f5ec462f40118d0a30bc2cc8c550dc6007c00884c718c231046298c5b091a16c406f4011985e166462a881300de004400f8c2f0b32315437188130c7e1c4c05586270f6216442b9815d039a00e2055c81301561c4a01cc42d05864742008cc2f0b32315440980ad017218fc3898011007102e60568c2f0b323154409806e815b30bc2cc8c551026139c06e80b90cee02b47d096728173139c06e8813007101be33b81b10b7a1802008c3bf02ae204c2c883f5002202e200fc6551026007c389806f0157099431f8c2f0b32315405585910e661cec28481df08a6035478740ab8b32055c62a406f8caa204c617859918aa00e63139672803f1954617859918aa204c27380bd0ae6179c0688107003e189c03780390b16137c12f8674803f139c06885e7003e02aa05ecc2f0b32315432a881307ea59ca01cc8130e265c8401c4011902617ac2fa80cd02de05ac05b8011020e0a9c0f040b98b221ccc39d81b702e502d6bd88878815715cc0b1881330065c842c587490c4e098455581e1020d029e3ba86f2812f1034a0e8002811b1b6c22f84ce80ff1774a15407b9816085464b40798e020b92037c7350c6101861e38d0680b710940fe4025880a009202ac099129d014e15e8538807f1dec244403584e610549ee401183961cd439e816f0f550026377861e8007002401f8011000601fc36b82ab002246f4001900b00fe148c8d786d70a3a002402a8053024602f405d91b722aa17bc8fd84711af21bbc31b94692a1e4702004c011001220cc001900b01c6048c01a95f3212d00d600485cf2b9d002603f8011237a000c80580e3024600f428e8523235e03f442880352b22002201ac0032016038c09180fd10aa23fc00891bd00b61582008c011006a425c03c85cf000657c4805403583860046001900b00c246fc03d9049002246dc071812300de425c07e810f109621446918857006a460c282837d234a44640c5816b071e3e0a03dc003201600448db8061237e01bc84b8181234a038c09180fd021e21441bd8035230501be07180c70bb65652030c011236e000c80580e3024601bc030817f02d23e0c1508f0280df00448db904900de425c0638d2c80df00448db90490006402c071812301fa043c4258d2310c606340c78f83234a01ec03784111acd01be05e958e80c300448db800320162ddc84b40358006402c091803d016e1e9c00791c1019212141cc401180de05d403790490006402c0918035234a062c0c78f83237e01ec2bc8bf72eb246bc28e8010806b036c09e80610006402c0918035003e037455581cf1ade003c88c90e5103a0aa47c140358482000c8058123230600d41bd957080df567c037851d0006402c07181230212215c4369097298e6004781406f80de060c84b8079000622cc805406fa37e000c805806f235e149c03f406f80de0046008829080df000c80590970baa01bcaf8407f8006565c8054009a6e6469a001c07f0196425c00191bd0266034c00480bf2bca3e0a03fc0cb007f01e484b400381a6000c0659097007e0adc732904880ef1d7c628403f81a6000c06590971cae01dc1c887a701ba1e7c88c91c1016a030c01f8249235e11ec31d40778ef60ddc06980cb212e460c098809722aa01dc3ac875500f2384caca882101ca0a940c9904880ef04e40659097018a46fc0b680cf036e46dc7c18f0300ee09d203cc0c700de46da001c0c5237e032c84b8079237a176406b8c570a2602348d784370a8a152c065909700f246f409980c5237e176406b851d0012395cba484530ec20c8418e80b9236e031c24184e10abe23dc05580ef00fe5064001814b00621b141a480a706d103be2568f02817302348d7843708a65d243b080cb212e) (q (ReplayFast.packedGroup 6 0x3194025937f17a100de02780eb15fe5ec464086af04de16b40658c46806b013c0758aff2f62320450c834f006a31943b585ad041e2d1c3748a8d006e31f201ac04f01d62bfcbd88c810d5e0fbc02595810182311a009c0eb02f205bc2d1801b2f62007400583ef006a004c647805b2f6231ac626849500fe0232009c035003a0fbc0b785a300365ec400580eb069e18dc02f8c6b0ed613d40408b4d0dd22a34644801302b611140a9405faf62016e025816317ad00d600e83ef04de006c0b787bd00161d4c35786cf2e46016c27d804b006a2f243048495029620c202dc595045501062ca83b2806b012c0208bd2803703ac57c804f0aee006cbd8816f003a0cd4075834f07de00d41378c5918ba310435780cb02d900d6617804f18ae00d462040418c8e1d4c04493a0803b0074607840302aa0104630401d809e007402d8c7d1402301202dc01d00b62804005845900be01a460181572bbe2ffa034c0eb0ad6100c97f81552d36261463b8bcf04ee1e0c61986cf0eda085a00ec0eb003a017c034807b0ad64bfc57e808f179d01ee02f80eb15e6300c0478093178501a600e805f0b4e01a40528c0280d3013c2b5801a80bf013c0568c04803b013c00e816b1809007600e845880970474609401d8aee017a005c0eb001600740b58af2803b057c03d800b00d24bfc00e97b1181500760af807b001601a497f804f02d2167402d809318061b3c0258c09003a2ce41368309048e2fea049d2ff0d6a5b8c0ab97b118022ff4605811709a23024011961f024501a62ce805b02d201a40478bc30ad62f3a047c08f0bd22fea047c76d06661ad43a887b90ea6023c60196e32f62300460597ad027a2ffa047c0eb0ad6100c0aa969b130a31dc3c1826880d3167402d8169011e01a42ca8bfb2e062cf2047c57700be2f0a034c6dd04da07ac35a86090f720ccc3b684170fce25bc4b689731056362449588a910824f7c9168435070613e42408449118a023c10c81d280b705ac603403781525bea00ec05b0b99002e0af807b02d21674075800b16022bd400e97b116090076359860901d6136401b8b0326324b3400e40378d9e1ee40758777006e25bc034827315c21ba40dc8af680d303ac495848d15ed00debd6933904262bec576805b15c1002e19a815f00f6167413783ef001630dcbd88c890d9e5c8c0b28bd3169200dc643805b189204c4bee8c66806f1ee4305931912de5944624400b87de09bc19a815f0b3a1ad40f5800b0ed2083c02594f31222223445093df053a495cbe480690cb2196c05e812d113203943018037082600f4453404b8ed2388473d930c80171ad430483ef04de0f1c0af807b02d21ee4009822b187227f4b71822d015230cc6168c3b2602030404986db080e103c49e83df00163712009c7510c120fbc13783350f72004c36786dd018e104c3ee804b114a1cac03480e9025a039444788cf27be095407e94b3076903960f586b524ae5f2468d404b83d61ad4415889100964f7a063c1eb0d6a0fbc1378d5329c222ec4158891009748b492b97c9088e094c18a889f0ccd004e35a860907de09bc3dc801329c222ec4158891018e24aa009c6b50c120fbc13783350f72104c20a8119248e24bc1eb84930922123c072814910ce22bc0098903147a09440254013866a0fbc137924707ae03940a48867115e07ac00988ab04aa012e09683b4802703940a48867110e21a4129940b02fa1834025801282fb4884072814910ce21ac4348887113a502c18a860d2f5a004c50696e3142504660f586090f72244408c922c806b1ad430483ef04de0cd43dc86db10ea238c2659701091a00d499988a5080e552c49784c100d202ecac78911025a210c26d93de82d31674075804f14322bfc63e816b180a02a40b48c7f045a084464097ab18c905a602780eb15fe28643da407b82fa5b8c03d8a01180605a45fd417d80f61b0c0af80eb009e17342b581572f6230146058af318022ff435797ad09a225bc011891506125d7459c865524724dcc36f8c091d56122c2194169809e28042ca8c0480f7013c03d85770b9a01ec0b4804f01d62bfc0bcc59515e905a603d833502be03ac1a783ef02d227dc2ce816d82ca316c0f78b4082d30fbc3bc859d0ea618dc30586d502d21594147811d02c64c645e4970f178d05a613786c30b3a5e644068c5d18821abc065407b80f605a4b718c3282d308ac03dc33502be1674075834f009e5ec403d8aff15fa2c1426c96e30c8e2bec57b83ed2fda05945818ae10dd22a3203dc34f02be0cd41f78169078e185c2ce804f18ee5b8c6358c4d0ba25c74bf6816503f601ea0b4c6bb04de1b0c2ce875301d6013c09981692dc61524620816d009e05e463297ed18fd05e624687b902f225bcb388c5a82f35eb498c8c6882d3013c21d8c70826709bc361875301d6058c0b28169179e2d140998c750c164c644b78a41188905a6075804f2dc6055c2a496030d32127424d8a8d02d22f245e697ed17a905a6093836c82bf1674075834f1612057c6308a012f62303c64b87bd04de05bc63d96e302ae31bc6289603187e255c34c816882df013c2108c8482db1ddc33686e726e64b1434e92e682bf31840af816b8ad6017a0afc04f2f62325c0758b09191a303c0b5815f09f617320afc0eb16125ec464b8c0f02d631ec13787bd0d6a) (ReplayFast.packedGroup 6 0x69a00fc005003e01c440a4053838605d2017c157003e00bc2e48005102a17c40ba402f8f1a1e8c0a6858d0b1e577c02e86910d3207543269213005e014c9c3923880a7001400f881504c203c402887a528ea00142078375056231bc6788ced153233ba017c58f093a4c7c1308375085201b40378472803f007c01783bd029d00be00f87a52dca201c40981f8803f01a440988070f4a1e8c00f802f02ba14cc02a403d9e463eac1f28fb2805f01b49af86fd04ca0a0c05b813700ce019200fc0690f861e343cc87a3003e03dc01780b702e900be28585330b21007e03680690f4600bc372803d004e007cba680a0803f007c01e802f0dca01fc40988070f861e94029935f0e0202dc0b88137059a019e2c385892c9207e2029d3cd0dca01a411e94c105fa541c12d8ea700a5007e01e8027005e01b440988070f861e343d280670e0202dc172831b2ca6007c2be843d04fe07e2033c807007a01fc01786e500d21e8c2999449047a541c02987490376065c0d1859280a7204c403878d0f321e9419681e12bfe04ec0fc403d80fe00bc37287c3069a0e24284805d00620b3438080b126860bfc4bf951e805f001403f805100d2201c37787c30f1a1e643d287a3085a0b0c8cf91a32342120c04091470192094c017834d07120cb428483a11ffe00f40948053289208f422a855703c6466a029c6ef08024d0c88b919d0c7254d2017d1a3233e01b4017802700ce014c37080b3274e11b47bf911701de467425b89c880a708f405084552a0e014a033c0272346451c129919f01924684241806d0dde0a343609449057e07dc37080b300de495403387d1094203bc1894081800a201c21680510f4a0b0c8d08069233e01fc03687c326be1bf438080b72c9e04dc16690911ffe046c07185e303fe536c685919a80ff01b403487a30a1a0994040807f04f61f12040c00500d21e8c286935f026e048405b86a30d36014440387c30f1a1e643d280f70a160e24040842d05860a2c8cf91a1208e424414682a30bc6551c77f40818d461a4c17282e7034901fe132806d0f860d341c48509040a00c4142832480d3204c034806d09d501ee00280f100a101a63d296e501ba036c40988070f4a07e202fc3bb080a4f5a02ec4410a16030a02dc0051905015e0028c78809f0cd43db896d12d6395440f867c809300141fe4047800a025a020c00518d900de00283a2802730c45858ae316222bbc5498b16800b00dc009800500822e3cbb58c5c80835ec44fb8c6a802700dc009804f00820004021cc55048630ba020c005172227dc5c7403f8086011c2ec8048806f004c027803718e201fc61a8409123632040008242806f001401b8b8f006e14740099765100210ec1154037800a004c01b80f32f022e4a01bc037007e017c02b403f80025de4bc08801192d00de28e804080275b8c002803700262e440008c52806f004cbd896e318d5004e034851d076601a401f85a70ed601ec986896f122a239c02e84d10026055c07585bb2606538cbf6845b0caa0204000801b09ae0fb402d8163006d0206127872918b501ee01f805d0a3a01a41d984cb0db6055c2d397b125a25fb44b78c8f11ce53d422d8c5d09fa39e4b018699093651543d093a280275ec42bb801300d2017436d81570ad603ac3b5803f0b4e1474986896f11ce24541d994f5128a4c0ca71845b181219543bb81b90e521a64b01824e80bb01a40ab856b01d65ec401f8c410036135cb0183ed09162ff42d3805d1636058c5f2405d8b4e1bfc02e86830d9e5ce457b405b800a03ac573403fadc603ac03487db009e5ec4b85807b00fe04ac1d3803f0476167434586912b025d2c3f2873b12de02045928b1f1632016cbf681b91645020603f812b0b3a013cb7197b100f601a43ed803f2b025c2c3f2896f04765dec3dc826f188e320463e848d284d01fe0278005172901ee027856b180900fe075840902565dec19d803e80d301a402b840902ae135c63040699c7e00142e4812b171d017e4008005009e5ec4bb284e9046a2e6a02dc4dd018a2c2c2688b1280af00145cf4037800a2df201ac73d0f264a0a00ec139070d006e1b68347068a06f2005c26d112237b414d40058016001400e800b0eea20043a9801b0eb6103c97e8403000a026c075804f09d208d458280571815006e0058005003a006c3a988010eea03ac02797b10eb613a4207823500ae2c1200ec7531002013cbd880372e4d006e00d800b000a016c400801d006a003a02dc04f0ad65ec4605803789d208d201ac0eb18060b1c4c28782803b03ac00e8c03058e2614193401d81d615acbd88bfb01ce0c9a00dc577048a2ffa002c04f01d62bfc00588010eea1d4cbd8821f26ca1d6c6408403000a31f420788b91809004e63b856b1815002e0058013003631ec0ab95df18c1006e009800b01d6006c57e81572bbe2be200dc00b006a5244005801d0026006c1f78035006e5ec419a834f1426318c91b8c772f5a02a46398133076500debd896e3009631dcb918bce806b004c01a96e318a900d6629876b003a002c009801b0b4e083c1a797b1006e5cac01a403781d6182c3048b4118b207bc62d4035af62002c00e8013003608ac620970118ba25bcbd6401b809e31c40ab95df18ad004e00e800b01d6013c0b7801b2f62004c57f8c8107de1b3c01a8c7f006e)))) (q (q (ReplayFast.packedGroup 6 0x117c894821d17d1005602280330142505c6ca8569005a005402a80e323e500562bb85970029015601994171b2a038ca0b802d008a4f4c8e380a1008a025ca0b87750ff2192c6ca933b0ad200b404f800f00aa521485685e323d9027e3ba82cf019e44a402380d3026a4b0416e40458eea07a4a0b80191b2a15a404f4033a6763654a0b80330032323a019c0a10eea192c6ca856901ce1d5c3d4803301d2003a019c0ad01ce00849e987750eae1ea4bdc80a1012e192c3fc93bb2676035c05882cf05aa011401940d78722067c16b404581ae148c79c8fe5031a60b4022802724e5035e3458fa3226a55440ec80d71ae243f41498b0280671dd432587f92676033c019804680431dd4bdc87570142025ca0b864b1b2a4cec2b487c1151e0e8405880eb001e0b3c01040eb8eae1ea4074cd7900aa0d92073d33b18b502862b4933b014231fa067c68b059e0b548948f972aa2035a056d41700590286a0b933b08e215a46238775015a4cec9dd859d0142033c3b780970c96117c4a8892511ea24d4279852f021e0ddc10e8a8f2251033e2b48c56815b0284a0b93bb0b3a36542b485590032336447984f50b923462050c097282e1dd43fc8d95267615a432a80a108be11c48e380ad019e19c462b40cf80321f043ba84710d161e7c09f8c57019e44a458e81d905c218d4879882523b1033e16782d9001e033c7cb40ad8caa1dd43d4875718ad028632a8cd90032195c0538cd6812f505c07380190eea15a404b864b26762dd45ad80a112a24eec2ce845f124a4ccc2dd8b548143195432b80a716e5025ea0b80e700321dd43fc86cb27761674325933b01422ce404b80e9015a037c32a8657014e1ea43ab8b60815b13440568b3307e22d8c3c881f481d3025c3ba864b282e039c00c93bb0b3a4cec3ac87a90caa2d2c06fc4d101be19fc4a840978eea192c04b93ba816340448e34097812e165c2e48b588143039c3ba864b00a202842688b590b2e025a050c051282e039c00c877527761674325933b014202c42cb8b58816302c432a87a90eae18a2058c22712824aec2cb824a814302b404b80b1092a02843c880de81cf1dd43258d9516990396008807502aa107c02e40e398d6117c626409f990231dc2ca8c3a813b027c04e811481b31dcc395408984de0222066c6ef018a480a05ac1c302aa0fec0ba40a58002011a031c1c90ade05ec9d2809d00c5009636081410eb207140128063014a027c551820d040659d2052c1c302f5018e27f850103ca018a035c06b1725022620996e7256501e6404856700f1021e392872125c5002e3dc826d0da60c2435792350e9e579c4b0937d0532224444b89150e3e1da40f3829b05be08a437c800b120a0a5412640838822218404340658cd60192019c155083a00cc0ac805d008501e60e18462803f055ca6a95df2c061e2c00f407182ae006a036c97f0eae159496140658dc21af43b096ef2f465374b2a864e80ab0364a49404d8f5e00343d4403d9ad202f201dc0c9010500c63d681f10f51005605280890b2a01c2006c015001a00c4202817b013e073a006c0150f4a535401887a300aa00340ab8107004e163c0b995ab2ca614ca006c01502221e943c680150062019402a88070dde0eec1a787c30f4601b40d081a3085a171c0ab88d7059207e41c080cd06ce14242c180ed00f2115c62b87d5001a1284261840b009a094c01d86031086563c05a803c80db1e643c6801500620eec3e185c702ae235c1d08b1480ab019400a80c50f321e3401883c107860eec3e185c9020e52ec19683a102ae015446b406580621e942de81030bfa009c032924b11ad019600a8031077616f43cc878d0f86040cb7183a110125844b0b9325085a0bdcba9401f8b06054200ac01f002a038c3a480f507ba106c036813b031e0194083406d803e005407180f5083601b40ab87492c520ffcb2785030a1647bc3e184fd0f4a0f7420781af02e64d0c07295c30b1e16f4062897f061a4e9c07380a101d2256491080be81d32cc491a8ae481cf135405c40e5893a160c0d640e3802a1f0c00f838907b601460ab805c800b0014028406b800a01aa06ec00502890186002806080eb001403a40db800a308206ac0050a35032e0029714819300149ac40c7800a345a062c0051029030e0028c8a8183001458340bd800a30f205bc005145502ce0028bd8816300145b840ad800a2dea054c005169d02960028d26814300145b2409b800a324204cc005189d025e0028b5e81270014615408f800a3262046c005192902260028d2081030014206407f800a2e72038c005198501be0028c5e80cf001460e4015800a007c0ab87c30f46103400a83892ce6019c2c8849b093a049c03684eb0a6602dc6864067800a59cc0ab88150b92163200ac005002a142400f840d0a1608143a48157020e00c40b982b503c2096c02c868f03520bdcaa840318f4a1e6419f81c3006d00560028509003e103428582050e921e343e181570f4617242de8583102a0c34195801528921b84018817300ce06240c7806f1b460ea2018c205056a027c04e803103c203749d34069868a041a033c0152dd901966b795ff03c1017604c828702c20fac24d849d005f0d2c018401f8f4600bc00f805d12aa055c083858d0c36163c98f87492d721a8c21480d480bb172400f4055936a) (q (ReplayFast.packedGroup 6 0xdc00992351715004e00587db160201940094029804a0444001402580ea00860058010802f000c007841b081e002c0198051004a4bc40158c31021e00a2007c00302aa002c01987db002e003c3a1859d0a0e256c03e40178042005c001800b00665b2c028401780061db43b58017178d008605e800302aa4ecc4b5881f009e000c91593b300410096001800b00664f640284021817a00842788af4801f02f4001815524564ecc010800b0066014436e87db0e862e2c23785070e9e22f4618400b8006002c00e87db018a003a005c00302aa02f4034806b0016018c0e18025081e09ac1f68174804b000c031800b02aa02f4034806b0d561b3c3ed922b2766008401287150ed630c428385c100ee1d0a005c06d000616740e1807700160ffcbc580f918661cd401785ad185e30c42b6933f107d002e00181550fb600fc005841b2cc9002e0018051017a01a403587db00425f544ac922125e21d0c5bf800b15d901de0e181552c5a107c2bf81ab035202bcb51807680d7066410d4069985e01a4207800302aa0a1c3b081d705e201ac040857f041201d2040c00300d2103c0aa81d70ada24d2035c0690fb61d0a034c003185e1d8403181c300d20ffc0ee868d013a05da034c001003a30cc0018155017a0084034826b0d0e54fc2d7876703662f72034c0bd0e9e1552031c0030fb6031403a800f82aa0174089841f01de5d54007404f8e9e2e2a012c0bd004209aa00bc5071861000e0348003002e30c4bd08c2e802f30bc034801d002e1dac027800317f602f46198b3d0b5a27344b59231119a15547c78af5080a018c11980d90049005e0278bfb017a1aac617800100d6005a03ecc310b5a30ca027c04f00d20074619404f985a000c0348bfb017a082c618876b09ea4b446178011009e066a036c237196a16a464d4069806e000c0388074806b1d5c3bb80bf00da0132001cbc717f602f40018e5f1715000e5e380350022000a01ac0030002007406a400397f601f401b80bd000601a47c5400380020ce43b680bd0f7227dc6188003186a1f2403a8af50b4e1f0c18f84fd01da4ce401a8c3712da054430480db2c06395459e814307b1000e00080bd000652a43a6801f06ba03b465d8597196d01f62028af517f62f1c20980bd07da1ae4137871b00d31b6c616402b8b4e16b45f0801d17bd00962028024804f0d7c07e40219716067405e401d8b7a001e0e196e3003a001c0ab8451034d00760838281000e055cb3981a9034e1d2417b81e102ae05cc0ba82b52cc5001e3e180070206055cb3987330e921cec010802b0bfa009c00e402b820600ac013811f01f602c2013c00d145100862ff801d084a042c1188988800f055c003812e802f1a8459e4007ace61cec3e180070bfa1ccc00e810d0206055c2c786a30e9218041cd81e1004205d40408017016100860ba82b502e5001e0818007004e00ac09c9273023e01a40ab80210b1e0e6c351807c800f040c2ff802724e600840c9858f0d4616343a481031012009c003839b00fb07840b98175056a492a003c42d020e009c089815d000d01de99885fc80d70fc403540678082026c04c89450179014e111807680930314023403b8132133405e40198b82038200bc017003200ec03e803f816a0314000825c8077006420f807c80330f1c00b803b018a0064052806e8077006400b803b04de00fc0648425011e02cc367937f12920fb40a18052807f006400b808f007609bc35780190f7a103c367803f00ae026424a85af2f861f84043896b07da24040e18581028605d201fc6af2dc602f40208099099a008a01dc0c10033005c00c800118c1006620780010d9e025457c4017885610a400b803b0fe2000400a87750182019c0648049015202cc13786af05b6020c04d4017802e00041af862918ad005e00085c90eea10ac04f875906be055c0f98105003258849a1824f1882190c00b818b007e315a072cc7b1806397c5e7407b87da01ea019c0e50065045e4d3803280cb0194019406d80da00ca012c025006500ee377803a822b5ecc0194011802200ca07fc0ff0065043e342803281fb19e401940fb8dde5d7a07bc543006503d631f803281e70c8c01940ef8dde08fa076cd7f006503ae6ff803281d303b401940e7af9e00ca071c2710065037e0a3803281b70cac01940d981f600ca064c6ef0191035e6ca803281a715f401940cf8cd600ca065c6730065031637780c4817f19bc01940b1902600ca056c6e10065029e360803281431af4019409f8dde0c9a04bc0191b0501460288097015101460288011168d025e2cd8b3c80a3025cb558097013e01445a2409f802a2d4401980a9165e055404b922b15c248d44ac92212df62d0c2838b350eda5efc59f4097802a00cc20780a9017e25ac40f8097165e34c41f680f101b62cf204bc001168100be1a4802e802b06bc00a880900e9023602d80570b2a02f200ac4230029013e3a7804e8043070c010406b800a01aa031c40500c5015619c80d8806700cc9e8808c808b1594a6a403398ee317404697a703d900862de8020805b032c3f3402182ae06aa00ac015282e4eec2b48c650b920eda00ac775277616740508033008a005401080df0caa195c3d480a70eae3162010c0a10132166c6164015808a1dd4325933b002a2a3c0198097282e36540168021189a) (ReplayFast.packedGroup 5 0x2d1c136800b02ae321436e87b7003a25844ac892b2442122c0e092d30ed6319200ec05b001648d40888b9480331ddc069801901d2383ca6e40198eaa03fa00bc0010ec2033c075937301ed004e06e8bd118ca301457f8c4701123212008c00101fa004a007c0bf01cd002e001863d00b500260008010800f1cf43a481510b210006005807506be002c06a80070032002c00180010b322bf2000c001000e005c0058003001200742aa923512b248842cc800e803b002c03a40098002007400c8009066e5e8402440098002005c0058003000e01d42cc85550b822f3c0048696803b00640058003000e16641b74019802e006400580070d5600740118c551726300c07288eb168a09e400386ab29a625649108961122a23ac5a286cf29be31d498c859d0096014a011c0070b32000a00ec00b0002035200cc017000e000c2cc815526c20ffcb4c805104fa58ac005800318aa2f3c978807512de15b40e188df1e2205dc2228091038e311200bc00b000631ec2cc8006801f318c02997aa8013103c63d846702aa070c0d580090031002e00e8037003a5b8c00180070016166c632400b8016000c003859b1c7e3212005c00100f61dac00380030b362e542c28c46800f002c04780210082001c02d85a72f5a25bc48a800300de003ca714007802e002c047802100821b3c6fc896f122a15dc00380990006035400785f8804327dc03740078b3a16b40038056802f007402b400f801e026400b856d0042016c04d84d12fda000a00bc7570132195400b804d0eee026c001803b2fd9005e3ed851d0046173400b402380ae00940e1803b000602642e786ad0eae1dac3688655000202dc3ef97ed004625bc04d825311ce1ddc05585bb010a1ebc22d85230176034401c80591f9a17b47e440258b9e000c356803b0ed602643688655016e239404d80ab0fbe008c267896f12da094c22d847b11ce23c439480850152028c09281c3216e42ba010c777013215b402d97ad12de01d427e800303721a64ba540178c86152406640158b36000a007c08f0017002c02b8003001e165402d400f812e01e403a800b9c7e01ba001c0bd001e000c005895500e9002e00180170d56003c61a800b002a00f45c5874f0f9625649238bfb066a2cf4be985972d9a103c61981430449005e00780030027045403a400b8006002c61881f3001e01d2005c0030332004c3a6800a8027000c0cc8115186613d4b5a8bfb0f6e037c06b8117186e10ac5e386090d622cf4616880b00a9000e0018c3e801f000c0138c3e8017037c61b40038006002c01980bd001e106c00b896b103e0084012802901e25b741f683ff116a))) (q (ReplayFast.packedGroup 4 0x1c03f87c30016001402284fd00820e5c088800d013200d403388e92d81001e003828d069e011c00781670165003e000815d001e030c05080cb00de580c34c80e6801f004c48888e100de05744fb96030d22003a009c00100161db40ae8007000a4f7c32a806f084e1d5c27e801906220174019840f0059001e000800b000a030405380070132171c36d8041094625bc473800f8002001403380ad001d00460098006801b031c006801100c1006600883d2802700442e6400d8022024a005c011011d001e003949100e9001e0218001000a055cb71948f0b1e1ccc39d800705f203cc07a8267029d001e00297af00620402002c0750022001c5ca8c8500b600040028033180a002c72f8bd0801701c462b4007800e01c401b40078022055c0008109000a5a5c3e18c5709fa007ca6a800700260bac071400580165b8c008800d000a02e2006c00d02ce002a006c01100b632145a38c05003a00445a38c0504e632140028c7f0c161b7402d8c47001a2e5446688bb148e000a006c011001600140ab805f021202e2002c0110002002c0ab8b47190a016c05680190cca30141398023014e003c0018c47001a1adcb6783ed000a192404580728047004400c8c05168e321402d801d9f1e2bfa00cc0010016044c57f801918fa1824008805b0d72) (q (ReplayFast.packedGroup 2 0x19a009c0010016001401980510dba128c4b788e70226030403f806f0eae13f4188806701861ddc00b4011803601ba007c7e30009002e00180050b36002a003c007001e00da003c007000a18a44fb8010800f001c0108010801f000427e87571c661a4434c849b001e032cb9d400f8002039a003c06f0002) (ReplayFast.packedGroup 1 0x480752dc6000c000808c800700540024001800600142cd80410002001c00f806e8003055c008801300160014006800f12de239c000806f006a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok40292 : (runProg 6 (evenMask 217) (s40292,get4 s40292 0) p40292).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H3_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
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
  have Z144 := (m.upC 3 0 [2, 7] (by decide))
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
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
  have Z164 := (m.upC 3 1 [1, 7] (by decide))
  have Z165 := (m.upC 3 1 [1, 11] (by decide))
  have Z166 := (m.upC 3 1 [1, 19] (by decide))
  have Z168 := (m.upC 3 1 [7, 11] (by decide))
  have Z169 := (m.upC 3 1 [7, 19] (by decide))
  have Z171 := (m.upC 3 1 [11, 19] (by decide))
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
  have Z214 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z218 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z219 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z256 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z262 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z268 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z291 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z307 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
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
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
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
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z622 := (m.lowC 12 0 [13, 14, 8, 28, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z624 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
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
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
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
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z755 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z757 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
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
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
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
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z930 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1152 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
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
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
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
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1881 := (m.upC 36 0 [37, 52, 4] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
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
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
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
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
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
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2575 := (m.upC 49 0 [51, 57, 17] (by decide))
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
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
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
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2688 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
  have Z2722 := (m.upC 52 0 [53, 48] (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2726 := (m.upC 52 0 [54, 48] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
  have Z2732 := (m.upC 52 0 [48, 20] (by decide))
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
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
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
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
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
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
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
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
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
  have Z3177 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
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
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3388 := (m.bitC 6 4 (by decide))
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
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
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
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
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
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3935 := (m.poolC true [41] [1, 2] 1 0 (by decide))
  have Z4138 := (m.poolC true [21, 31] [1] 1 0 (by decide))
  have Z4140 := (m.poolC true [21, 31] [2] 0 1 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4202 := (m.poolC true [22, 31] [1] 1 0 (by decide))
  have Z4204 := (m.poolC true [22, 31] [2] 0 1 (by decide))
  have Z4212 := (m.poolC true [22, 38] [2] 0 1 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4236 := (m.poolC true [22, 50] [2] 0 1 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4256 := (m.poolC true [25, 26] [2] 0 1 (by decide))
  have Z4262 := (m.poolC true [25, 31] [1] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [2] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [2] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4268 := (m.poolC true [25, 37] [2] 0 1 (by decide))
  have Z4272 := (m.poolC true [25, 38] [2] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [2] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [2] 0 1 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [2] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [2] 0 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [2] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [2] 0 1 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [1] 1 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [2] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4326 := (m.poolC true [26, 38] [1] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [2] 0 1 (by decide))
  have Z4338 := (m.poolC true [26, 44] [1] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [2] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [1] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [2] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4370 := (m.poolC true [28, 31] [1] 1 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [2] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [1] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 37] [1] 1 0 (by decide))
  have Z4423 := (m.poolC true [31, 37] [2] 0 0 (by decide))
  have Z4424 := (m.poolC true [31, 37] [2] 0 1 (by decide))
  have Z4426 := (m.poolC true [31, 38] [1] 1 0 (by decide))
  have Z4428 := (m.poolC true [31, 38] [2] 0 1 (by decide))
  have Z4430 := (m.poolC true [31, 41] [1] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [2] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [2] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [1] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [2] 0 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [2] 0 1 (by decide))
  have Z4438 := (m.poolC true [31, 44] [1] 1 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [2] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [2] 0 1 (by decide))
  have Z4442 := (m.poolC true [31, 47] [1] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [2] 0 1 (by decide))
  have Z4446 := (m.poolC true [31, 49] [1] 1 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [2] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [1] 1 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [2] 0 1 (by decide))
  have Z4454 := (m.poolC true [31, 55] [1] 1 0 (by decide))
  have Z4456 := (m.poolC true [31, 55] [2] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 61] [1] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 61] [2] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 61] [2] 0 1 (by decide))
  have Z4466 := (m.poolC true [31, 62] [1] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [2] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [2] 0 1 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4476 := (m.poolC true [37, 41] [2] 0 1 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4484 := (m.poolC true [37, 44] [2] 0 1 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4514 := (m.poolC true [38, 41] [1] 1 0 (by decide))
  have Z4516 := (m.poolC true [38, 41] [2] 0 1 (by decide))
  have Z4518 := (m.poolC true [38, 42] [1] 1 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4522 := (m.poolC true [38, 44] [1] 1 0 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4526 := (m.poolC true [38, 47] [1] 1 0 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4532 := (m.poolC true [38, 49] [2] 0 1 (by decide))
  have Z4534 := (m.poolC true [38, 50] [1] 1 0 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [1] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4558 := (m.poolC true [41, 44] [1] 1 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [2] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [2] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [2] 0 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [2] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [1] 1 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [2] 0 1 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4576 := (m.poolC true [41, 55] [2] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 61] [2] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 61] [2] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [1] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [1] 1 0 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [1] 1 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [1] 1 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [2] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z5060 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [22, 25, 50] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [22, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [22, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [22, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [22, 41, 50] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [22, 44, 50] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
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
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 38, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 38, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [37, 38, 49] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [38, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [38, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5903 := (m.poolC false [18] [48, 60] 1 0 (by decide))
  have Z5923 := (m.poolC false [33] [48, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6028 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6036 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6052 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6076 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6077 := (m.poolC false [6, 39] [48] 0 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6092 := (m.poolC false [6, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6097 := (m.poolC false [6, 63] [48] 0 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6099 := (m.poolC false [6, 63] [60] 0 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6188 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6292 := (m.poolC false [12, 63] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 29] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6377 := (m.poolC false [17, 39] [48] 0 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 29] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6425 := (m.poolC false [18, 39] [48] 0 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [48] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 29] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6469 := (m.poolC false [23, 39] [48] 0 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6471 := (m.poolC false [23, 39] [60] 0 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6508 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6509 := (m.poolC false [27, 39] [48] 0 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [27, 46] [48] 1 0 (by decide))
  have Z6524 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6544 := (m.poolC false [29, 34] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6564 := (m.poolC false [29, 51] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6577 := (m.poolC false [30, 39] [48] 0 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6669 := (m.poolC false [39, 63] [48] 0 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6671 := (m.poolC false [39, 63] [60] 0 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6714 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [6, 12, 27] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [6, 18, 46] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [6, 30, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 29] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 29, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 29, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [29, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h10 h32 h42 h46 h64 h74 h78 h79 h96 h100 h102 h103 h110 h124
  have u10 := posOk (f:=f) (i:=10) ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mpr h10)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u15 := (R u79 Z705 79)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R u124 Z3052 124)
  have u2 := (R u10 (R u4 (R u1 Z37 1) 4) 10)
  have good : Claims4 f s40292 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),(R u124 Z3291 124),Z7250,(R u1 Z8 1)⟩,⟨Z899,(R (R (R Z4426 u32 32) u96 96) u103 103),Z7840,Z899⟩,⟨Z1535,(R (R Z5512 u32 32) u96 96),Z1535,Z1535⟩,⟨(R Z2504 u110 110),Z6438,(R Z2504 u110 110),(R Z2504 u110 110)⟩⟩,⟨⟨(R u65 Z206 65),Z3495,Z7432,(R u65 Z206 65)⟩,⟨(R u117 Z1062 117),(R Z4572 u42 42),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u4 Z1834 4),(R (R Z5634 u32 32) u96 96),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u53 Z2725 53),Z6666,(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R (R (R u10 (R Z465 u2 2) 10) u14 14) u42 42),Z3735,(R Z7566 u64 64),(R (R (R u10 (R Z465 u2 2) 10) u14 14) u42 42)⟩,⟨Z1179,(R (R Z5121 u32 32) u96 96),Z1179,Z1179⟩,⟨(R u121 Z2119 121),(R Z5772 u42 42),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z2900,Z6842,Z2900,Z2900⟩⟩,⟨⟨(R u79 Z734 79),Z4158,Z7695,(R u79 Z734 79)⟩,⟨Z1363,(R Z5316 u103 103),Z1363,Z1363⟩,⟨Z2321,Z6174,Z2321,Z2321⟩,⟨(R u121 Z3038 121),Z6995,(R u121 Z3038 121),(R u121 Z3038 121)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3335,Z7280,(R u65 Z26 65)⟩,⟨Z940,(R (R Z4450 u32 32) u96 96),Z940,Z940⟩,⟨Z1594,Z5564,Z1594,Z1594⟩,⟨Z2585,Z6482,Z2585,Z2585⟩⟩,⟨⟨(R Z277 u102 102),Z3563,Z7466,(R Z277 u102 102)⟩,⟨Z1104,Z4618,Z1104,Z1104⟩,⟨Z1928,(R (R Z5659 u102 102) u103 103),Z1928,Z1928⟩,⟨(R u117 Z2750 117),Z6718,(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨Z546,Z3787,(R Z7604 u64 64),Z546⟩,⟨Z1221,Z5163,Z1221,Z1221⟩,⟨Z2196,Z5833,Z2196,Z2196⟩,⟨(R u57 Z2921 57),(R Z6883 u64 64),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u79 Z750 79),(R Z4266 u102 102),Z7736,(R u79 Z750 79)⟩,⟨Z1389,(R Z5355 u102 102),Z1389,Z1389⟩,⟨Z2403,(R Z6232 u64 64),Z2403,Z2403⟩,⟨(R u124 Z3095 124),Z7028,(R u124 Z3095 124),(R u124 Z3095 124)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3384,(R Z7342 u64 64),(R u4 (R u1 Z92 1) 4)⟩,⟨Z970,(R Z4486 u102 102),Z970,Z970⟩,⟨(R u65 Z1703 65),(R (R (R (R Z5598 u32 32) u42 42) u96 96) u103 103),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2647,Z6526,Z2647,Z2647⟩⟩,⟨⟨(R u4 Z346 4),Z3613,(R Z7488 u64 64),(R u4 Z346 4)⟩,⟨Z1125,Z4656,Z1125,Z1125⟩,⟨Z1998,(R Z5696 u102 102),Z1998,Z1998⟩,⟨(R u117 Z2783 117),Z6767,(R u117 Z2783 117),(R u117 Z2783 117)⟩⟩,⟨⟨(R Z595 u74 74),Z3828,Z7640,(R Z595 u74 74)⟩,⟨(R u121 Z1271 121),(R (R (R Z5237 u32 32) u42 42) u96 96),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2225,Z5990,Z2225,Z2225⟩,⟨(R u121 Z2940 121),Z6926,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u79 (R u78 Z786 78) 79),Z4298,(R Z7768 u64 64),(R u79 (R u78 Z786 78) 79)⟩,⟨(R u124 Z1435 124),Z5410,(R u124 Z1435 124),(R u124 Z1435 124)⟩,⟨(R u79 Z2434 79),Z6330,(R u79 Z2434 79),(R u79 Z2434 79)⟩,⟨(R u121 (R u117 Z3142 117) 121),Z7191,(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3430,Z7405,(R u68 Z160 68)⟩,⟨(R u68 Z1010 68),(R Z4532 u103 103),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z1787,(R (R (R Z5616 u32 32) u42 42) u96 96),Z1787,Z1787⟩,⟨(R Z2688 u60 60),(R Z6600 u64 64),(R Z2688 u60 60),(R Z2688 u60 60)⟩⟩,⟨⟨Z387,Z3680,Z7525,Z387⟩,⟨Z1155,(R (R Z5060 u32 32) u96 96),Z1155,Z1155⟩,⟨Z2052,(R Z5743 u103 103),Z2052,Z2052⟩,⟨(R u117 Z2833 117),Z6806,(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨(R u79 Z638 79),Z3877,Z7667,(R u79 Z638 79)⟩,⟨Z1315,(R Z5271 u42 42),Z1315,Z1315⟩,⟨(R (R Z2268 u42 42) u60 60),Z6054,(R (R Z2268 u42 42) u60 60),(R (R Z2268 u42 42) u60 60)⟩,⟨(R u121 Z2980 121),Z6968,(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨Z859,Z4352,(R Z7807 u64 64),Z859⟩,⟨Z1479,(R Z5447 u102 102),Z1479,Z1479⟩,⟨(R u46 Z2469 46),Z6390,(R u46 Z2469 46),(R u46 Z2469 46)⟩,⟨(R Z3233 u64 64),Z7221,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R u124 Z3296 124),Z7255,(R u1 Z12 1)⟩,⟨Z908,(R (R (R Z4432 u32 32) u42 42) u96 96),(R Z7848 u64 64),Z908⟩,⟨(R u78 Z1545 78),(R (R Z5516 u32 32) u96 96),(R u78 Z1545 78),(R u78 Z1545 78)⟩,⟨(R u57 (R u53 Z2512 53) 57),(R Z6448 u64 64),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩⟩,⟨⟨(R u65 Z214 65),Z3503,Z7438,(R u65 Z214 65)⟩,⟨(R u117 Z1069 117),(R Z4583 u42 42),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z1839,(R (R Z5639 u32 32) u96 96),Z1839,Z1839⟩,⟨(R u53 Z2736 53),(R Z6672 u64 64),(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R Z515 u15 15),Z3760,Z7576,(R Z515 u15 15)⟩,⟨Z1186,(R (R Z5126 u32 32) u96 96),Z1186,Z1186⟩,⟨(R u121 Z2126 121),Z5794,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z2905,(R Z6855 u64 64),Z2905,Z2905⟩⟩,⟨⟨(R u79 Z738 79),Z4182,Z7706,(R u79 Z738 79)⟩,⟨Z1370,(R (R Z5327 u32 32) u96 96),Z1370,Z1370⟩,⟨Z2339,Z6186,Z2339,Z2339⟩,⟨(R u124 Z3083 124),(R Z7008 u64 64),(R u124 Z3083 124),(R u124 Z3083 124)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3352,(R Z7286 u64 64),(R u65 Z30 65)⟩,⟨Z945,(R (R Z4462 u32 32) u96 96),Z945,Z945⟩,⟨(R u79 Z1598 79),Z5575,(R u79 Z1598 79),(R u79 Z1598 79)⟩,⟨Z2601,(R Z6490 u64 64),Z2601,Z2601⟩⟩,⟨⟨Z304,Z3575,Z7471,Z304⟩,⟨Z1110,Z4628,Z1110,Z1110⟩,⟨(R u46 Z1935 46),(R (R Z5665 u42 42) u102 102),(R u46 Z1935 46),(R u46 Z1935 46)⟩,⟨(R u53 Z2754 53),Z6725,(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R u4 Z555 4),Z3797,(R Z7617 u64 64),(R u4 Z555 4)⟩,⟨Z1231,Z5185,Z1231,Z1231⟩,⟨Z2209,Z5849,Z2209,Z2209⟩,⟨(R u57 Z2928 57),Z6905,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u79 Z754 79),(R Z4275 u42 42),Z7748,(R u79 Z754 79)⟩,⟨Z1393,Z5382,Z1393,Z1393⟩,⟨Z2409,Z6262,Z2409,Z2409⟩,⟨(R u124 Z3099 124),(R Z7036 u64 64),(R u124 Z3099 124),(R u124 Z3099 124)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3390,(R Z7361 u64 64),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u4 Z980 4),(R Z4496 u102 102),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R (R Z1734 u2 2) u42 42),(R (R (R Z5602 u32 32) u96 96) u103 103),(R (R Z1734 u2 2) u42 42),(R (R Z1734 u2 2) u42 42)⟩,⟨Z2659,Z6538,Z2659,Z2659⟩⟩,⟨⟨(R u4 Z353 4),Z3635,Z7501,(R u4 Z353 4)⟩,⟨Z1129,Z4670,Z1129,Z1129⟩,⟨Z2031,(R Z5717 u103 103),Z2031,Z2031⟩,⟨(R Z2805 u102 102),Z6780,(R Z2805 u102 102),(R Z2805 u102 102)⟩⟩,⟨⟨(R (R Z621 u14 14) u15 15),Z3833,Z7644,(R (R Z621 u14 14) u15 15)⟩,⟨(R u121 Z1279 121),(R (R Z5241 u32 32) u96 96),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2233,Z6006,Z2233,Z2233⟩,⟨(R u121 Z2944 121),Z6936,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u78 Z797 78),(R (R Z4318 u32 32) u96 96),Z7782,(R u78 Z797 78)⟩,⟨Z1449,(R (R (R Z5432 u32 32) u96 96) u103 103),Z1449,Z1449⟩,⟨(R u79 Z2443 79),(R Z6348 u64 64),(R u79 Z2443 79),(R u79 Z2443 79)⟩,⟨(R u46 Z3177 46),Z7196,(R u46 Z3177 46),(R u46 Z3177 46)⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3446,Z7415,(R u68 Z165 68)⟩,⟨(R u68 Z1016 68),(R Z4548 u103 103),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z1805,(R (R Z5620 u32 32) u96 96),Z1805,Z1805⟩,⟨(R Z2692 u60 60),Z6618,(R Z2692 u60 60),(R Z2692 u60 60)⟩⟩,⟨⟨(R u10 (R u1 Z396 1) 10),Z3686,(R Z7538 u64 64),(R u10 (R u1 Z396 1) 10)⟩,⟨Z1160,(R Z5078 u42 42),Z1160,Z1160⟩,⟨(R (R (R Z2077 u100 100) u102 102) u103 103),(R Z5752 u103 103),(R (R (R Z2077 u100 100) u102 102) u103 103),(R (R (R Z2077 u100 100) u102 102) u103 103)⟩,⟨(R u117 Z2845 117),Z6820,(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R u78 Z680 78),Z3881,(R Z7672 u64 64),(R u78 Z680 78)⟩,⟨Z1329,Z5277,Z1329,Z1329⟩,⟨Z2275,Z6074,Z2275,Z2275⟩,⟨(R u57 Z3010 57),Z6972,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨Z879,(R (R Z4370 u32 32) u96 96),Z7820,Z879⟩,⟨Z1498,(R Z5469 u42 42),Z1498,Z1498⟩,⟨Z2486,Z6402,Z2486,Z2486⟩,⟨Z3242,Z7228,Z3242,Z3242⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3304,(R Z7264 u64 64),(R u1 Z17 1)⟩,⟨Z915,(R (R Z4438 u32 32) u96 96),Z915,Z915⟩,⟨Z1564,(R (R Z5521 u102 102) u103 103),Z1564,Z1564⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6458,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩⟩,⟨⟨Z228,Z3531,Z7444,Z228⟩,⟨Z1087,Z4592,Z1087,Z1087⟩,⟨(R u53 Z1879 53),(R (R Z5645 u32 32) u96 96),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u117 Z2740 117),(R Z6688 u64 64),(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨Z523,Z3775,Z7582,Z523⟩,⟨(R Z1203 u32 32),(R Z5133 u102 102),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨(R Z2183 u110 110),Z5801,(R Z2183 u110 110),(R Z2183 u110 110)⟩,⟨Z2909,(R Z6868 u64 64),Z2909,Z2909⟩⟩,⟨⟨(R u79 Z742 79),(R Z4212 u103 103),Z7720,(R u79 Z742 79)⟩,⟨Z1375,(R (R Z5343 u32 32) u96 96),Z1375,Z1375⟩,⟨(R Z2346 u110 110),Z6202,(R Z2346 u110 110),(R Z2346 u110 110)⟩,⟨(R u124 Z3087 124),(R Z7015 u64 64),(R u124 Z3087 124),(R u124 Z3087 124)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3359,Z7301,(R u65 Z34 65)⟩,⟨Z954,(R (R Z4467 u32 32) u96 96),Z954,Z954⟩,⟨(R u1 Z1663 1),(R (R (R Z5589 u32 32) u96 96) u102 102),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2608,Z6502,Z2608,Z2608⟩⟩,⟨⟨(R u79 Z321 79),Z3585,Z7476,(R u79 Z321 79)⟩,⟨Z1117,Z4636,Z1117,Z1117⟩,⟨(R u46 Z1944 46),(R (R Z5671 u42 42) u102 102),(R u46 Z1944 46),(R u46 Z1944 46)⟩,⟨(R u53 Z2758 53),Z6749,(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R u4 Z563 4),Z3803,(R Z7622 u64 64),(R u4 Z563 4)⟩,⟨Z1235,(R Z5198 u42 42),Z1235,Z1235⟩,⟨Z2216,Z5923,Z2216,Z2216⟩,⟨(R u121 Z2932 121),Z6911,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z758,Z4282,Z7754,Z758⟩,⟨(R Z1415 u32 32),Z5390,(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨Z2418,Z6298,Z2418,Z2418⟩,⟨(R u124 Z3103 124),Z7179,(R u124 Z3103 124),(R u124 Z3103 124)⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3417,Z7386,(R u4 Z152 4)⟩,⟨(R u4 Z987 4),(R (R Z4514 u42 42) u103 103),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1746,(R (R (R Z5607 u32 32) u96 96) u103 103),Z1746,Z1746⟩,⟨Z2663,Z6558,Z2663,Z2663⟩⟩,⟨⟨(R u68 Z367 68),Z3642,Z7507,(R u68 Z367 68)⟩,⟨Z1135,Z4678,Z1135,Z1135⟩,⟨Z2038,(R Z5725 u103 103),Z2038,Z2038⟩,⟨(R u53 Z2809 53),Z6786,(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R u79 (R u78 Z626 78) 79),Z3854,Z7649,(R u79 (R u78 Z626 78) 79)⟩,⟨(R u10 Z1291 10),(R (R Z5246 u32 32) u96 96),(R u10 Z1291 10),(R u10 Z1291 10)⟩,⟨Z2238,(R Z6026 u64 64),Z2238,Z2238⟩,⟨(R u57 Z2955 57),(R Z6945 u64 64),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u1 Z817 1),(R Z4328 u103 103),(R Z7796 u64 64),(R u1 Z817 1)⟩,⟨Z1469,(R (R Z5436 u32 32) u96 96),Z1469,Z1469⟩,⟨(R u46 Z2455 46),Z6362,(R u46 Z2455 46),(R u46 Z2455 46)⟩,⟨(R Z3205 u110 110),(R Z7201 u64 64),(R Z3205 u110 110),(R Z3205 u110 110)⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3471,Z7421,(R u68 Z171 68)⟩,⟨(R u53 Z1036 53),(R Z4556 u42 42),(R u53 Z1036 53),(R u53 Z1036 53)⟩,⟨(R (R Z1816 u100 100) u103 103),(R (R Z5625 u32 32) u96 96),(R (R Z1816 u100 100) u103 103),(R (R Z1816 u100 100) u103 103)⟩,⟨(R u124 Z2701 124),Z6630,(R u124 Z2701 124),(R u124 Z2701 124)⟩⟩,⟨⟨(R u65 Z427 65),Z3719,Z7550,(R u65 Z427 65)⟩,⟨Z1165,Z5095,Z1165,Z1165⟩,⟨(R (R Z2082 u100 100) u102 102),(R Z5759 u42 42),(R (R Z2082 u100 100) u102 102),(R (R Z2082 u100 100) u102 102)⟩,⟨Z2866,Z6824,Z2866,Z2866⟩⟩,⟨⟨(R u78 (R Z699 u74 74) 78),Z3885,(R Z7677 u64 64),(R u78 (R Z699 u74 74) 78)⟩,⟨(R Z1338 u74 74),Z5290,(R Z1338 u74 74),(R Z1338 u74 74)⟩,⟨(R u124 Z2284 124),Z6082,(R u124 Z2284 124),(R u124 Z2284 124)⟩,⟨(R u57 Z3014 57),Z6977,(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R Z888 u2 2),(R Z4382 u42 42),Z7825,(R Z888 u2 2)⟩,⟨Z1507,Z5492,Z1507,Z1507⟩,⟨Z2490,Z6414,Z2490,Z2490⟩,⟨Z3246,Z7232,Z3246,Z3246⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3319,Z7273,(R u65 Z22 65)⟩,⟨Z928,(R (R Z4443 u32 32) u96 96),Z928,Z928⟩,⟨Z1590,(R Z5538 u103 103),Z1590,Z1590⟩,⟨Z2575,Z6469,Z2575,Z2575⟩⟩,⟨⟨(R (R Z254 u2 2) u14 14),Z3547,Z7455,(R (R Z254 u2 2) u14 14)⟩,⟨Z1098,Z4600,Z1098,Z1098⟩,⟨(R u53 Z1891 53),(R (R Z5652 u32 32) u96 96),(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨(R u117 Z2744 117),(R Z6710 u64 64),(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u79 Z532 79),Z3782,(R Z7596 u64 64),(R u79 Z532 79)⟩,⟨Z1211,(R Z5141 u103 103),Z1211,Z1211⟩,⟨(R (R Z2187 u74 74) u110 110),Z5819,(R (R Z2187 u74 74) u110 110),(R (R Z2187 u74 74) u110 110)⟩,⟨(R u57 Z2917 57),(R Z6873 u64 64),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u79 Z746 79),Z4256,(R Z7732 u64 64),(R u79 Z746 79)⟩,⟨Z1381,(R (R Z5347 u32 32) u96 96),Z1381,Z1381⟩,⟨(R u46 Z2356 46),Z6214,(R u46 Z2356 46),(R u46 Z2356 46)⟩,⟨(R u124 Z3091 124),Z7022,(R u124 Z3091 124),(R u124 Z3091 124)⟩⟩⟩,⟨⟨⟨Z88,Z3376,Z7332,Z88⟩,⟨Z966,(R (R Z4476 u42 42) u102 102),Z966,Z966⟩,⟨(R u65 Z1692 65),(R (R (R Z5593 u32 32) u96 96) u102 102),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2623,Z6510,Z2623,Z2623⟩⟩,⟨⟨(R u4 Z339 4),Z3593,Z7481,(R u4 Z339 4)⟩,⟨Z1121,Z4648,Z1121,Z1121⟩,⟨Z1986,(R Z5686 u102 102),Z1986,Z1986⟩,⟨(R u53 Z2762 53),Z6758,(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R u68 Z581 68),Z3809,(R Z7632 u64 64),(R u68 Z581 68)⟩,⟨(R u57 Z1248 57),(R (R Z5222 u32 32) u96 96),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2221,Z5970,Z2221,Z2221⟩,⟨(R u121 Z2936 121),(R Z6916 u64 64),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R (R (R Z782 u14 14) u15 15) u32 32),Z4288,Z7760,(R (R (R Z782 u14 14) u15 15) u32 32)⟩,⟨Z1422,Z5398,Z1422,Z1422⟩,⟨Z2428,Z6314,Z2428,Z2428⟩,⟨(R u57 (R u53 Z3116 53) 57),Z7186,(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3424,Z7399,(R u4 Z156 4)⟩,⟨(R u68 Z1002 68),(R Z4522 u103 103),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R (R Z1764 u100 100) u102 102),(R (R (R Z5611 u32 32) u42 42) u96 96),(R (R Z1764 u100 100) u102 102),(R (R Z1764 u100 100) u102 102)⟩,⟨Z2669,Z6570,Z2669,Z2669⟩⟩,⟨⟨(R u68 Z377 68),Z3651,Z7516,(R u68 Z377 68)⟩,⟨Z1146,Z4708,Z1146,Z1146⟩,⟨Z2044,(R Z5734 u103 103),Z2044,Z2044⟩,⟨(R u53 Z2819 53),(R Z6792 u64 64),(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u78 Z631 78),Z3873,(R Z7659 u64 64),(R u78 Z631 78)⟩,⟨(R u10 Z1304 10),(R Z5260 u103 103),(R u10 Z1304 10),(R u10 Z1304 10)⟩,⟨Z2242,Z6042,Z2242,Z2242⟩,⟨(R u124 (R u121 Z2976 121) 124),Z6959,(R u124 (R u121 Z2976 121) 124),(R u124 (R u121 Z2976 121) 124)⟩⟩,⟨⟨(R u65 Z845 65),Z4340,(R Z7802 u64 64),(R u65 Z845 65)⟩,⟨Z1473,(R (R Z5441 u32 32) u96 96),Z1473,Z1473⟩,⟨Z2461,Z6374,Z2461,Z2461⟩,⟨(R Z3209 u110 110),Z7209,(R Z3209 u110 110),(R Z3209 u110 110)⟩⟩⟩,⟨⟨⟨(R u1 Z180 1),Z3488,Z7427,(R u1 Z180 1)⟩,⟨(R u117 Z1053 117),(R Z4566 u42 42),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u4 Z1827 4),(R (R Z5630 u32 32) u96 96),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R Z2715 u100 100),(R Z6650 u64 64),(R Z2715 u100 100),(R Z2715 u100 100)⟩⟩,⟨⟨(R Z436 u74 74),Z3726,Z7555,(R Z436 u74 74)⟩,⟨Z1174,(R (R (R Z5117 u32 32) u42 42) u96 96),Z1174,Z1174⟩,⟨(R u57 Z2102 57),(R Z5766 u42 42),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R Z2883 u64 64),Z6833,(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R (R u78 (R Z703 u74 74) 78) u110 110),(R (R Z4140 u32 32) u96 96),(R Z7686 u64 64),(R (R u78 (R Z703 u74 74) 78) u110 110)⟩,⟨Z1346,Z5297,Z1346,Z1346⟩,⟨(R u46 Z2299 46),(R Z6098 u64 64),(R u46 Z2299 46),(R u46 Z2299 46)⟩,⟨(R u124 (R u121 Z3028 121) 124),Z6986,(R u124 (R u121 Z3028 121) 124),(R u124 (R u121 Z3028 121) 124)⟩⟩,⟨⟨Z892,Z4416,(R Z7832 u64 64),Z892⟩,⟨Z1531,Z5504,Z1531,Z1531⟩,⟨Z2500,Z6424,Z2500,Z2500⟩,⟨Z3259,Z7242,Z3259,Z3259⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3292,Z7251,(R u1 Z9 1)⟩,⟨Z901,(R (R (R Z4428 u32 32) u96 96) u103 103),(R Z7841 u64 64),Z901⟩,⟨(R u78 Z1536 78),(R (R Z5513 u32 32) u96 96),(R u78 Z1536 78),(R u78 Z1536 78)⟩,⟨Z2505,Z6440,Z2505,Z2505⟩⟩,⟨⟨(R u65 Z207 65),Z3498,(R Z7433 u64 64),(R u65 Z207 65)⟩,⟨(R u117 Z1064 117),(R Z4574 u42 42),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u4 Z1836 4),(R (R Z5636 u32 32) u96 96),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u53 Z2726 53),(R Z6669 u64 64),(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨(R (R (R u10 (R Z466 u2 2) 10) u14 14) u42 42),Z3750,Z7567,(R (R (R u10 (R Z466 u2 2) 10) u14 14) u42 42)⟩,⟨Z1180,(R (R Z5122 u32 32) u96 96),Z1180,Z1180⟩,⟨(R u121 Z2121 121),(R Z5784 u42 42),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨Z2902,(R Z6847 u64 64),Z2902,Z2902⟩⟩,⟨⟨(R u79 Z735 79),Z4166,(R Z7696 u64 64),(R u79 Z735 79)⟩,⟨Z1367,Z5318,Z1367,Z1367⟩,⟨Z2332,Z6178,Z2332,Z2332⟩,⟨(R u121 Z3039 121),(R Z7000 u64 64),(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3337,Z7281,(R u65 Z27 65)⟩,⟨Z941,(R (R Z4452 u32 32) u96 96),Z941,Z941⟩,⟨(R u79 Z1595 79),Z5566,(R u79 Z1595 79),(R u79 Z1595 79)⟩,⟨Z2598,Z6484,Z2598,Z2598⟩⟩,⟨⟨Z291,Z3566,(R Z7467 u64 64),Z291⟩,⟨Z1105,Z4620,Z1105,Z1105⟩,⟨(R u46 Z1929 46),(R (R Z5662 u102 102) u103 103),(R u46 Z1929 46),(R u46 Z1929 46)⟩,⟨(R u117 Z2751 117),Z6719,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u10 (R u4 Z548 4) 10),Z3789,Z7606,(R u10 (R u4 Z548 4) 10)⟩,⟨Z1224,Z5173,Z1224,Z1224⟩,⟨Z2198,Z5837,Z2198,Z2198⟩,⟨(R u57 Z2922 57),Z6901,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u79 Z751 79),(R Z4268 u102 102),Z7739,(R u79 Z751 79)⟩,⟨Z1390,(R Z5357 u102 102),Z1390,Z1390⟩,⟨Z2404,Z6242,Z2404,Z2404⟩,⟨(R u124 Z3096 124),(R Z7030 u64 64),(R u124 Z3096 124),(R u124 Z3096 124)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3385,Z7347,(R u68 (R u65 Z115 65) 68)⟩,⟨(R u4 Z973 4),(R Z4488 u102 102),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1706,(R (R (R Z5599 u32 32) u96 96) u103 103),Z1706,Z1706⟩,⟨Z2648,(R Z6530 u64 64),Z2648,Z2648⟩⟩,⟨⟨(R u4 Z347 4),Z3620,Z7491,(R u4 Z347 4)⟩,⟨Z1126,Z4658,Z1126,Z1126⟩,⟨Z2000,(R Z5703 u102 102),Z2000,Z2000⟩,⟨(R u117 Z2784 117),Z6768,(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨Z599,Z3829,Z7641,Z599⟩,⟨(R u121 Z1274 121),(R (R Z5238 u32 32) u96 96),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2226,Z5994,Z2226,Z2226⟩,⟨(R u121 Z2941 121),(R Z6931 u64 64),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u79 (R u78 Z788 78) 79),Z4308,Z7770,(R u79 (R u78 Z788 78) 79)⟩,⟨(R u124 Z1436 124),(R (R Z5418 u32 32) u96 96),(R u124 Z1436 124),(R u124 Z1436 124)⟩,⟨(R u79 Z2437 79),Z6338,(R u79 Z2437 79),(R u79 Z2437 79)⟩,⟨(R u121 (R u117 Z3148 117) 121),Z7192,(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3441,Z7409,(R u68 Z161 68)⟩,⟨(R u68 Z1012 68),(R Z4534 u103 103),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z1788,(R (R Z5617 u32 32) u96 96),Z1788,Z1788⟩,⟨Z2689,Z6602,Z2689,Z2689⟩⟩,⟨⟨(R u10 (R u1 Z389 1) 10),Z3682,Z7529,(R u10 (R u1 Z389 1) 10)⟩,⟨Z1156,(R Z5061 u102 102),Z1156,Z1156⟩,⟨Z2055,(R Z5745 u103 103),Z2055,Z2055⟩,⟨(R u117 Z2834 117),Z6812,(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨(R u79 Z639 79),Z3878,Z7668,(R u79 Z639 79)⟩,⟨Z1316,(R Z5272 u42 42),Z1316,Z1316⟩,⟨Z2269,Z6058,Z2269,Z2269⟩,⟨(R u121 Z2981 121),Z6969,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z864,Z4362,Z7810,Z864⟩,⟨Z1495,(R Z5456 u103 103),Z1495,Z1495⟩,⟨Z2472,Z6394,Z2472,Z2472⟩,⟨(R Z3234 u64 64),Z7225,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3298,(R Z7256 u64 64),(R u1 Z13 1)⟩,⟨Z911,(R (R Z4434 u32 32) u96 96),(R Z7852 u64 64),Z911⟩,⟨(R u78 Z1546 78),(R (R Z5517 u32 32) u96 96),(R u78 Z1546 78),(R u78 Z1546 78)⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6450,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩⟩,⟨⟨(R u65 Z218 65),Z3505,Z7439,(R u65 Z218 65)⟩,⟨Z1070,(R Z4584 u42 42),Z1070,Z1070⟩,⟨Z1871,(R (R Z5641 u32 32) u96 96),Z1871,Z1871⟩,⟨(R u117 Z2737 117),Z6678,(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨Z517,Z3761,(R Z7577 u64 64),Z517⟩,⟨Z1192,(R (R Z5127 u102 102) u103 103),Z1192,Z1192⟩,⟨(R u121 Z2128 121),Z5795,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z2906,Z6857,Z2906,Z2906⟩⟩,⟨⟨(R u79 Z739 79),Z4196,Z7710,(R u79 Z739 79)⟩,⟨Z1372,(R (R (R Z5340 u32 32) u96 96) u102 102),Z1372,Z1372⟩,⟨(R Z2342 u110 110),Z6188,(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨(R u124 Z3084 124),Z7009,(R u124 Z3084 124),(R u124 Z3084 124)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3353,(R Z7291 u64 64),(R u65 Z31 65)⟩,⟨Z948,(R (R Z4463 u32 32) u96 96),Z948,Z948⟩,⟨(R u79 Z1599 79),Z5586,(R u79 Z1599 79),(R u79 Z1599 79)⟩,⟨Z2602,(R Z6492 u64 64),Z2602,Z2602⟩⟩,⟨⟨(R Z306 u15 15),Z3577,Z7472,(R Z306 u15 15)⟩,⟨Z1113,Z4630,Z1113,Z1113⟩,⟨Z1937,(R (R Z5666 u42 42) u102 102),Z1937,Z1937⟩,⟨(R u53 Z2755 53),Z6728,(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨(R u10 (R u4 Z557 4) 10),Z3799,Z7618,(R u10 (R u4 Z557 4) 10)⟩,⟨(R Z1232 u96 96),Z5186,(R Z1232 u96 96),(R Z1232 u96 96)⟩,⟨Z2210,Z5852,Z2210,Z2210⟩,⟨(R u57 Z2929 57),Z6906,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u79 Z755 79),(R Z4276 u42 42),Z7749,(R u79 Z755 79)⟩,⟨Z1394,Z5383,Z1394,Z1394⟩,⟨Z2412,Z6274,Z2412,Z2412⟩,⟨(R u124 Z3100 124),Z7174,(R u124 Z3100 124),(R u124 Z3100 124)⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3412,Z7368,(R u4 Z144 4)⟩,⟨(R u4 Z982 4),(R Z4498 u102 102),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R Z1735 u2 2),(R (R (R Z5603 u32 32) u96 96) u103 103),(R Z1735 u2 2),(R Z1735 u2 2)⟩,⟨Z2660,Z6542,Z2660,Z2660⟩⟩,⟨⟨(R u68 Z361 68),Z3637,Z7502,(R u68 Z361 68)⟩,⟨Z1130,Z4672,Z1130,Z1130⟩,⟨Z2032,(R Z5719 u103 103),Z2032,Z2032⟩,⟨Z2806,Z6781,Z2806,Z2806⟩⟩,⟨⟨(R (R Z622 u14 14) u15 15),Z3835,Z7645,(R (R Z622 u14 14) u15 15)⟩,⟨(R u121 Z1280 121),(R (R Z5242 u32 32) u96 96),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2235,Z6010,Z2235,Z2235⟩,⟨(R u121 Z2945 121),Z6940,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u78 Z799 78),(R (R Z4320 u32 32) u96 96),Z7785,(R u78 Z799 78)⟩,⟨Z1450,(R (R (R Z5433 u32 32) u42 42) u96 96),Z1450,Z1450⟩,⟨(R u79 Z2446 79),Z6350,(R u79 Z2446 79),(R u79 Z2446 79)⟩,⟨(R Z3180 u64 64),Z7197,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3447,Z7416,(R u68 Z166 68)⟩,⟨Z1018,(R Z4550 u103 103),Z1018,Z1018⟩,⟨(R (R Z1813 u100 100) u103 103),(R (R Z5621 u32 32) u96 96),(R (R Z1813 u100 100) u103 103),(R (R Z1813 u100 100) u103 103)⟩,⟨Z2693,Z6622,Z2693,Z2693⟩⟩,⟨⟨(R u1 Z398 1),Z3690,Z7540,(R u1 Z398 1)⟩,⟨Z1161,Z5081,Z1161,Z1161⟩,⟨(R (R (R Z2078 u100 100) u102 102) u103 103),(R Z5753 u42 42),(R (R (R Z2078 u100 100) u102 102) u103 103),(R (R (R Z2078 u100 100) u102 102) u103 103)⟩,⟨(R u117 Z2847 117),Z6821,(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R u78 Z681 78),Z3882,Z7673,(R u78 Z681 78)⟩,⟨(R Z1335 u74 74),Z5283,(R Z1335 u74 74),(R Z1335 u74 74)⟩,⟨(R u124 Z2278 124),Z6076,(R u124 Z2278 124),(R u124 Z2278 124)⟩,⟨(R u57 Z3011 57),Z6973,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨Z882,(R (R Z4372 u32 32) u96 96),Z7821,Z882⟩,⟨Z1499,(R Z5472 u42 42),Z1499,Z1499⟩,⟨Z2487,Z6406,Z2487,Z2487⟩,⟨Z3243,Z7229,Z3243,Z3243⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R u124 Z3307 124),Z7266,(R (R u1 Z18 1) u2 2)⟩,⟨Z916,(R (R Z4439 u32 32) u96 96),Z916,Z916⟩,⟨Z1566,(R Z5525 u102 102),Z1566,Z1566⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6462,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩⟩,⟨⟨(R (R Z249 u2 2) u14 14),Z3534,Z7447,(R (R Z249 u2 2) u14 14)⟩,⟨Z1088,Z4594,Z1088,Z1088⟩,⟨(R u53 Z1881 53),(R (R Z5646 u32 32) u96 96),(R u53 Z1881 53),(R u53 Z1881 53)⟩,⟨(R u117 Z2741 117),Z6702,(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R u79 Z525 79),Z3776,Z7586,(R u79 Z525 79)⟩,⟨Z1205,(R Z5134 u102 102),Z1205,Z1205⟩,⟨(R (R Z2184 u74 74) u110 110),Z5802,(R (R Z2184 u74 74) u110 110),(R (R Z2184 u74 74) u110 110)⟩,⟨Z2910,Z6869,Z2910,Z2910⟩⟩,⟨⟨(R u79 Z743 79),Z4220,Z7721,(R u79 Z743 79)⟩,⟨Z1377,(R (R Z5344 u32 32) u96 96),Z1377,Z1377⟩,⟨Z2347,Z6206,Z2347,Z2347⟩,⟨(R u124 Z3088 124),Z7016,(R u124 Z3088 124),(R u124 Z3088 124)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3372,Z7305,(R u68 (R u65 Z62 65) 68)⟩,⟨Z956,(R (R Z4468 u32 32) u96 96),Z956,Z956⟩,⟨(R u1 Z1668 1),(R (R (R Z5590 u32 32) u96 96) u102 102),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨Z2610,Z6506,Z2610,Z2610⟩⟩,⟨⟨(R Z330 u103 103),Z3586,Z7477,(R Z330 u103 103)⟩,⟨Z1118,Z4642,Z1118,Z1118⟩,⟨Z1947,(R Z5675 u102 102),Z1947,Z1947⟩,⟨(R u53 Z2759 53),Z6750,(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R u4 Z564 4),Z3805,Z7625,(R u4 Z564 4)⟩,⟨(R u57 Z1239 57),Z5203,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2217,Z5954,Z2217,Z2217⟩,⟨(R u121 Z2933 121),Z6912,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R (R (R Z779 u14 14) u15 15) u32 32),Z4284,Z7756,(R (R (R Z779 u14 14) u15 15) u32 32)⟩,⟨(R Z1418 u60 60),Z5395,(R Z1418 u60 60),(R Z1418 u60 60)⟩,⟨(R Z2423 u15 15),Z6302,(R Z2423 u15 15),(R Z2423 u15 15)⟩,⟨(R u124 Z3104 124),Z7180,(R u124 Z3104 124),(R u124 Z3104 124)⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3418,(R Z7387 u64 64),(R u4 Z153 4)⟩,⟨(R u4 Z989 4),(R (R Z4516 u42 42) u103 103),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R (R Z1760 u100 100) u102 102),(R (R (R Z5608 u32 32) u42 42) u96 96),(R (R Z1760 u100 100) u102 102),(R (R Z1760 u100 100) u102 102)⟩,⟨Z2665,Z6562,Z2665,Z2665⟩⟩,⟨⟨(R u68 Z371 68),Z3644,Z7510,(R u68 Z371 68)⟩,⟨Z1136,Z4686,Z1136,Z1136⟩,⟨Z2039,(R Z5730 u103 103),Z2039,Z2039⟩,⟨(R u53 Z2810 53),Z6787,(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R u79 (R u78 Z627 78) 79),Z3861,Z7650,(R u79 (R u78 Z627 78) 79)⟩,⟨Z1299,(R (R Z5247 u102 102) u103 103),Z1299,Z1299⟩,⟨Z2239,(R Z6028 u64 64),Z2239,Z2239⟩,⟨(R u124 (R u121 Z2973 121) 124),Z6953,(R u124 (R u121 Z2973 121) 124),(R u124 (R u121 Z2973 121) 124)⟩⟩,⟨⟨Z833,Z4334,Z7797,Z833⟩,⟨Z1470,(R (R Z5437 u32 32) u96 96),Z1470,Z1470⟩,⟨(R u46 Z2456 46),Z6364,(R u46 Z2456 46),(R u46 Z2456 46)⟩,⟨Z3206,Z7203,Z3206,Z3206⟩⟩⟩,⟨⟨⟨(R (R u68 Z174 68) u100 100),Z3472,Z7423,(R (R u68 Z174 68) u100 100)⟩,⟨(R u53 Z1038 53),(R Z4558 u42 42),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R Z1817 u103 103),(R (R Z5626 u32 32) u96 96),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u124 Z2703 124),Z6634,(R u124 Z2703 124),(R u124 Z2703 124)⟩⟩,⟨⟨(R u65 Z428 65),Z3721,(R Z7551 u64 64),(R u65 Z428 65)⟩,⟨Z1166,(R (R Z5102 u32 32) u96 96),Z1166,Z1166⟩,⟨Z2083,(R Z5760 u42 42),Z2083,Z2083⟩,⟨Z2878,Z6826,Z2878,Z2878⟩⟩,⟨⟨(R (R u78 (R Z700 u74 74) 78) u110 110),Z3886,Z7679,(R (R u78 (R Z700 u74 74) 78) u110 110)⟩,⟨(R Z1339 u74 74),Z5292,(R Z1339 u74 74),(R Z1339 u74 74)⟩,⟨(R u124 Z2287 124),Z6092,(R u124 Z2287 124),(R u124 Z2287 124)⟩,⟨(R u57 Z3015 57),Z6979,(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R Z889 u2 2),Z4394,(R Z7826 u64 64),(R Z889 u2 2)⟩,⟨Z1509,Z5493,Z1509,Z1509⟩,⟨Z2497,Z6416,Z2497,Z2497⟩,⟨Z3247,Z7233,Z3247,Z3247⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3321,Z7275,(R u65 Z23 65)⟩,⟨Z930,(R (R Z4444 u32 32) u96 96),Z930,Z930⟩,⟨(R u79 Z1591 79),(R Z5540 u103 103),(R u79 Z1591 79),(R u79 Z1591 79)⟩,⟨Z2576,Z6470,Z2576,Z2576⟩⟩,⟨⟨(R u78 Z256 78),Z3548,(R Z7460 u64 64),(R u78 Z256 78)⟩,⟨Z1100,Z4602,Z1100,Z1100⟩,⟨(R u117 Z1914 117),(R (R Z5655 u102 102) u103 103),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u117 Z2745 117),(R Z6712 u64 64),(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨Z535,Z3783,Z7597,Z535⟩,⟨Z1212,(R Z5144 u103 103),Z1212,Z1212⟩,⟨(R (R Z2188 u74 74) u110 110),Z5821,(R (R Z2188 u74 74) u110 110),(R (R Z2188 u74 74) u110 110)⟩,⟨(R u57 Z2918 57),Z6876,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u79 Z747 79),(R (R Z4262 u32 32) u96 96),Z7733,(R u79 Z747 79)⟩,⟨Z1384,(R (R Z5348 u32 32) u96 96),Z1384,Z1384⟩,⟨(R u46 Z2362 46),Z6222,(R u46 Z2362 46),(R u46 Z2362 46)⟩,⟨(R u124 Z3092 124),Z7024,(R u124 Z3092 124),(R u124 Z3092 124)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3378,Z7333,(R u4 (R u1 Z89 1) 4)⟩,⟨Z967,(R Z4478 u102 102),Z967,Z967⟩,⟨(R u65 Z1694 65),(R (R (R Z5594 u32 32) u96 96) u102 102),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2634,Z6512,Z2634,Z2634⟩⟩,⟨⟨(R u4 Z340 4),Z3594,(R Z7482 u64 64),(R u4 Z340 4)⟩,⟨Z1122,Z4650,Z1122,Z1122⟩,⟨Z1990,(R Z5687 u102 102),Z1990,Z1990⟩,⟨(R u53 Z2763 53),Z6762,(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R u68 Z589 68),Z3823,Z7633,(R u68 Z589 68)⟩,⟨(R u121 Z1265 121),Z5228,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2222,Z5974,Z2222,Z2222⟩,⟨(R u121 Z2937 121),Z6919,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R (R Z783 u15 15) u32 32),Z4290,Z7761,(R (R Z783 u15 15) u32 32)⟩,⟨(R u124 Z1424 124),Z5401,(R u124 Z1424 124),(R u124 Z1424 124)⟩,⟨Z2430,Z6318,Z2430,Z2430⟩,⟨(R u57 (R u53 Z3122 53) 57),Z7188,(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3425,Z7400,(R u4 Z157 4)⟩,⟨(R u68 Z1004 68),(R Z4524 u103 103),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z1765,(R (R (R Z5612 u32 32) u42 42) u96 96),Z1765,Z1765⟩,⟨Z2670,Z6577,Z2670,Z2670⟩⟩,⟨⟨(R u68 Z378 68),Z3658,Z7520,(R u68 Z378 68)⟩,⟨Z1151,Z4714,Z1151,Z1151⟩,⟨Z2046,(R Z5736 u103 103),Z2046,Z2046⟩,⟨(R u53 Z2820 53),Z6800,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R u78 Z633 78),Z3874,Z7661,(R u78 Z633 78)⟩,⟨(R u10 Z1305 10),(R Z5261 u103 103),(R u10 Z1305 10),(R u10 Z1305 10)⟩,⟨(R Z2264 u42 42),Z6046,(R Z2264 u42 42),(R Z2264 u42 42)⟩,⟨(R u121 Z2977 121),Z6961,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u65 Z849 65),Z4342,Z7803,(R u65 Z849 65)⟩,⟨Z1474,(R (R Z5442 u32 32) u96 96),Z1474,Z1474⟩,⟨Z2463,Z6377,Z2463,Z2463⟩,⟨Z3211,Z7213,Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u1 Z186 1),Z3489,Z7428,(R u1 Z186 1)⟩,⟨(R u117 Z1056 117),(R Z4567 u42 42),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u4 Z1828 4),(R (R Z5631 u32 32) u96 96),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u53 Z2721 53),(R Z6652 u64 64),(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨(R (R u10 (R Z461 u2 2) 10) u14 14),Z3727,(R Z7556 u64 64),(R (R u10 (R Z461 u2 2) 10) u14 14)⟩,⟨Z1176,(R (R Z5118 u32 32) u96 96),Z1176,Z1176⟩,⟨(R u121 Z2112 121),(R Z5767 u42 42),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨Z2893,Z6834,Z2893,Z2893⟩⟩,⟨⟨(R (R u78 (R Z704 u74 74) 78) u110 110),(R Z4142 u102 102),(R Z7687 u64 64),(R (R u78 (R Z704 u74 74) 78) u110 110)⟩,⟨Z1347,Z5305,Z1347,Z1347⟩,⟨(R u46 Z2304 46),(R Z6099 u64 64),(R u46 Z2304 46),(R u46 Z2304 46)⟩,⟨(R u124 (R u121 Z3029 121) 124),Z6990,(R u124 (R u121 Z3029 121) 124),(R u124 (R u121 Z3029 121) 124)⟩⟩,⟨⟨Z894,(R (R (R Z4422 u32 32) u96 96) u102 102),Z7834,Z894⟩,⟨(R u78 Z1532 78),(R (R (R Z5509 u32 32) u96 96) u102 102),(R u78 Z1532 78),(R u78 Z1532 78)⟩,⟨(R Z2501 u110 110),Z6425,(R Z2501 u110 110),(R Z2501 u110 110)⟩,⟨Z3260,Z7246,Z3260,Z3260⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3293,Z7252,(R u1 Z10 1)⟩,⟨Z903,(R (R (R Z4430 u32 32) u42 42) u96 96),(R Z7842 u64 64),Z903⟩,⟨(R u78 Z1543 78),(R (R Z5514 u32 32) u96 96),(R u78 Z1543 78),(R u78 Z1543 78)⟩,⟨(R Z2506 u110 110),Z6442,(R Z2506 u110 110),(R Z2506 u110 110)⟩⟩,⟨⟨(R u65 Z208 65),Z3500,Z7434,(R u65 Z208 65)⟩,⟨(R u117 Z1065 117),(R Z4576 u42 42),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R u4 Z1837 4),(R (R Z5637 u32 32) u96 96),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u53 Z2729 53),(R Z6670 u64 64),(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨Z493,Z3754,Z7568,Z493⟩,⟨Z1181,(R (R Z5123 u32 32) u96 96),Z1181,Z1181⟩,⟨(R u121 Z2123 121),Z5789,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z2903,Z6848,Z2903,Z2903⟩⟩,⟨⟨(R u79 Z736 79),Z4170,Z7699,(R u79 Z736 79)⟩,⟨Z1368,Z5319,Z1368,Z1368⟩,⟨Z2334,Z6182,Z2334,Z2334⟩,⟨(R u121 Z3040 121),Z7003,(R u121 Z3040 121),(R u121 Z3040 121)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3341,(R Z7282 u64 64),(R u65 Z28 65)⟩,⟨Z942,(R (R Z4454 u32 32) u96 96),Z942,Z942⟩,⟨(R u79 Z1596 79),Z5568,(R u79 Z1596 79),(R u79 Z1596 79)⟩,⟨Z2599,Z6486,Z2599,Z2599⟩⟩,⟨⟨(R Z302 u15 15),Z3568,Z7468,(R Z302 u15 15)⟩,⟨Z1107,Z4622,Z1107,Z1107⟩,⟨Z1931,(R (R Z5663 u42 42) u102 102),Z1931,Z1931⟩,⟨(R u117 Z2752 117),Z6720,(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R u4 Z551 4),Z3791,Z7615,(R u4 Z551 4)⟩,⟨(R Z1229 u96 96),Z5174,(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨Z2204,Z5839,Z2204,Z2204⟩,⟨(R u57 Z2926 57),Z6902,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u79 Z752 79),(R Z4272 u103 103),(R Z7740 u64 64),(R u79 Z752 79)⟩,⟨Z1391,(R Z5371 u103 103),Z1391,Z1391⟩,⟨Z2406,Z6246,Z2406,Z2406⟩,⟨(R u124 Z3097 124),Z7034,(R u124 Z3097 124),(R u124 Z3097 124)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3386,Z7351,(R u68 (R u65 Z116 65) 68)⟩,⟨(R u4 Z976 4),(R Z4490 u102 102),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1712,(R (R (R Z5600 u32 32) u96 96) u103 103),Z1712,Z1712⟩,⟨Z2649,(R Z6532 u64 64),Z2649,Z2649⟩⟩,⟨⟨(R u4 Z351 4),Z3632,Z7492,(R u4 Z351 4)⟩,⟨Z1127,Z4660,Z1127,Z1127⟩,⟨Z2001,(R Z5704 u102 102),Z2001,Z2001⟩,⟨(R u117 Z2786 117),Z6773,(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨Z619,Z3830,(R Z7642 u64 64),Z619⟩,⟨(R u121 Z1276 121),(R (R Z5239 u32 32) u96 96),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2230,Z5998,Z2230,Z2230⟩,⟨(R u121 Z2942 121),Z6934,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u79 Z791 79),Z4310,Z7776,(R u79 Z791 79)⟩,⟨(R Z1441 u96 96),Z5424,(R Z1441 u96 96),(R Z1441 u96 96)⟩,⟨Z2439,Z6342,Z2439,Z2439⟩,⟨(R u121 (R u117 Z3149 117) 121),Z7194,(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3443,Z7411,(R u68 Z162 68)⟩,⟨(R u68 Z1013 68),(R Z4536 u103 103),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z1789,(R (R Z5618 u32 32) u96 96),Z1789,Z1789⟩,⟨(R Z2690 u60 60),Z6606,(R Z2690 u60 60),(R Z2690 u60 60)⟩⟩,⟨⟨(R u10 (R u1 Z392 1) 10),Z3683,(R Z7530 u64 64),(R u10 (R u1 Z392 1) 10)⟩,⟨Z1157,(R Z5063 u42 42),Z1157,Z1157⟩,⟨Z2056,(R Z5746 u103 103),Z2056,Z2056⟩,⟨(R u117 Z2836 117),Z6818,(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩,⟨⟨(R u79 Z640 79),Z3879,Z7670,(R u79 Z640 79)⟩,⟨Z1319,(R Z5275 u42 42),Z1319,Z1319⟩,⟨(R u124 Z2271 124),Z6062,(R u124 Z2271 124),(R u124 Z2271 124)⟩,⟨(R u121 Z2982 121),(R Z6970 u64 64),(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨Z873,Z4364,(R Z7816 u64 64),Z873⟩,⟨Z1496,(R Z5460 u103 103),Z1496,Z1496⟩,⟨(R Z2479 u64 64),(R Z6398 u64 64),(R Z2479 u64 64),(R Z2479 u64 64)⟩,⟨(R Z3235 u64 64),(R Z7226 u64 64),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R u124 Z3301 124),Z7259,(R u1 Z14 1)⟩,⟨Z913,(R (R Z4435 u32 32) u96 96),Z913,Z913⟩,⟨(R Z1548 u96 96),(R (R Z5519 u32 32) u96 96),(R Z1548 u96 96),(R Z1548 u96 96)⟩,⟨(R u57 (R u53 Z2525 53) 57),Z6454,(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩⟩,⟨⟨(R u65 Z219 65),Z3527,Z7442,(R u65 Z219 65)⟩,⟨Z1076,(R Z4586 u42 42),Z1076,Z1076⟩,⟨(R u53 Z1874 53),(R (R Z5642 u32 32) u96 96),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u117 Z2738 117),Z6682,(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R Z518 u15 15),Z3762,Z7578,(R Z518 u15 15)⟩,⟨Z1195,(R Z5130 u102 102),Z1195,Z1195⟩,⟨Z2164,Z5796,Z2164,Z2164⟩,⟨Z2907,Z6860,Z2907,Z2907⟩⟩,⟨⟨(R u79 Z740 79),(R (R Z4202 u32 32) u96 96),Z7712,(R u79 Z740 79)⟩,⟨Z1373,(R (R (R Z5341 u32 32) u96 96) u103 103),Z1373,Z1373⟩,⟨(R Z2344 u110 110),Z6190,(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨(R u124 Z3085 124),Z7010,(R u124 Z3085 124),(R u124 Z3085 124)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3355,(R Z7292 u64 64),(R u65 Z32 65)⟩,⟨Z950,(R (R Z4464 u32 32) u96 96),Z950,Z950⟩,⟨(R Z1601 u96 96),(R (R (R (R Z5587 u32 32) u96 96) u102 102) u103 103),(R Z1601 u96 96),(R Z1601 u96 96)⟩,⟨Z2605,Z6494,Z2605,Z2605⟩⟩,⟨⟨(R Z307 u15 15),Z3581,(R Z7473 u64 64),(R Z307 u15 15)⟩,⟨Z1114,Z4632,Z1114,Z1114⟩,⟨(R u46 Z1939 46),(R (R Z5668 u42 42) u102 102),(R u46 Z1939 46),(R u46 Z1939 46)⟩,⟨(R u53 Z2756 53),(R Z6730 u64 64),(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R u10 (R u4 Z560 4) 10),Z3800,Z7620,(R u10 (R u4 Z560 4) 10)⟩,⟨(R Z1233 u96 96),Z5192,(R Z1233 u96 96),(R Z1233 u96 96)⟩,⟨Z2212,Z5855,Z2212,Z2212⟩,⟨(R u121 Z2930 121),Z6907,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u79 Z756 79),Z4278,Z7751,(R u79 Z756 79)⟩,⟨Z1396,Z5388,Z1396,Z1396⟩,⟨Z2413,(R Z6292 u64 64),Z2413,Z2413⟩,⟨(R u124 Z3101 124),Z7176,(R u124 Z3101 124),(R u124 Z3101 124)⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3413,Z7383,(R u4 Z145 4)⟩,⟨(R u4 Z984 4),(R Z4506 u102 102),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R (R Z1736 u2 2) u42 42),(R (R (R Z5604 u32 32) u96 96) u103 103),(R (R Z1736 u2 2) u42 42),(R (R Z1736 u2 2) u42 42)⟩,⟨Z2661,Z6544,Z2661,Z2661⟩⟩,⟨⟨(R u68 Z365 68),Z3639,Z7503,(R u68 Z365 68)⟩,⟨Z1132,Z4674,Z1132,Z1132⟩,⟨Z2033,(R Z5723 u103 103),Z2033,Z2033⟩,⟨(R u53 Z2807 53),Z6782,(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R (R Z623 u14 14) u15 15),Z3837,Z7646,(R (R Z623 u14 14) u15 15)⟩,⟨Z1282,(R (R Z5243 u32 32) u96 96),Z1282,Z1282⟩,⟨Z2236,Z6018,Z2236,Z2236⟩,⟨(R u57 Z2951 57),Z6941,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z811,(R Z4322 u102 102),(R Z7786 u64 64),Z811⟩,⟨Z1455,(R (R Z5434 u32 32) u96 96),Z1455,Z1455⟩,⟨(R Z2448 u103 103),Z6354,(R Z2448 u103 103),(R Z2448 u103 103)⟩,⟨Z3197,Z7199,Z3197,Z3197⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3469,Z7417,(R u68 Z168 68)⟩,⟨(R u53 Z1027 53),(R Z4552 u103 103),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R (R Z1814 u100 100) u103 103),(R (R Z5623 u32 32) u96 96),(R (R Z1814 u100 100) u103 103),(R (R Z1814 u100 100) u103 103)⟩,⟨(R u124 Z2694 124),(R Z6626 u64 64),(R u124 Z2694 124),(R u124 Z2694 124)⟩⟩,⟨⟨(R u1 Z405 1),Z3691,Z7544,(R u1 Z405 1)⟩,⟨Z1163,(R (R Z5089 u32 32) u96 96),Z1163,Z1163⟩,⟨(R (R (R Z2079 u100 100) u102 102) u103 103),(R Z5755 u42 42),(R (R (R Z2079 u100 100) u102 102) u103 103),(R (R (R Z2079 u100 100) u102 102) u103 103)⟩,⟨(R Z2857 u103 103),Z6822,(R Z2857 u103 103),(R Z2857 u103 103)⟩⟩,⟨⟨(R u78 Z686 78),Z3883,Z7675,(R u78 Z686 78)⟩,⟨Z1336,Z5285,Z1336,Z1336⟩,⟨(R u124 Z2280 124),Z6077,(R u124 Z2280 124),(R u124 Z2280 124)⟩,⟨(R u57 Z3012 57),Z6975,(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R Z885 u2 2),(R Z4374 u102 102),(R Z7822 u64 64),(R Z885 u2 2)⟩,⟨Z1500,Z5476,Z1500,Z1500⟩,⟨Z2488,Z6410,Z2488,Z2488⟩,⟨Z3244,Z7230,Z3244,Z3244⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z3314 u96 96),Z7270,(R u65 Z20 65)⟩,⟨Z917,(R (R Z4440 u32 32) u96 96),Z917,Z917⟩,⟨Z1568,(R Z5528 u102 102),Z1568,Z1568⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6466,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩⟩,⟨⟨(R (R Z250 u2 2) u14 14),Z3538,Z7448,(R (R Z250 u2 2) u14 14)⟩,⟨Z1090,Z4596,Z1090,Z1090⟩,⟨(R u53 Z1885 53),(R (R Z5648 u32 32) u96 96),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u117 Z2742 117),(R Z6706 u64 64),(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R u79 Z526 79),Z3778,(R Z7587 u64 64),(R u79 Z526 79)⟩,⟨(R Z1207 u32 32),(R Z5136 u102 102),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨(R (R Z2185 u74 74) u110 110),Z5816,(R (R Z2185 u74 74) u110 110),(R (R Z2185 u74 74) u110 110)⟩,⟨Z2911,Z6871,Z2911,Z2911⟩⟩,⟨⟨(R u79 Z744 79),Z4236,(R Z7722 u64 64),(R u79 Z744 79)⟩,⟨Z1378,(R (R Z5345 u32 32) u96 96),Z1378,Z1378⟩,⟨(R u46 Z2350 46),Z6208,(R u46 Z2350 46),(R u46 Z2350 46)⟩,⟨(R u124 Z3089 124),Z7020,(R u124 Z3089 124),(R u124 Z3089 124)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3373,Z7318,(R u68 (R u65 Z64 65) 68)⟩,⟨Z961,(R (R Z4472 u102 102) u103 103),Z961,Z961⟩,⟨(R u1 Z1677 1),(R (R (R Z5591 u32 32) u96 96) u102 102),(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨Z2611,Z6508,Z2611,Z2611⟩⟩,⟨⟨Z334,Z3589,(R Z7478 u64 64),Z334⟩,⟨Z1119,Z4644,Z1119,Z1119⟩,⟨Z1982,(R Z5680 u102 102),Z1982,Z1982⟩,⟨(R u53 Z2760 53),Z6752,(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R u68 Z577 68),Z3806,(R Z7626 u64 64),(R u68 Z577 68)⟩,⟨(R u57 Z1242 57),(R (R Z5209 u32 32) u96 96),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2219,Z5962,Z2219,Z2219⟩,⟨(R u121 Z2934 121),Z6914,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R (R Z780 u14 14) u15 15),Z4286,Z7757,(R (R Z780 u14 14) u15 15)⟩,⟨(R (R Z1419 u32 32) u60 60),Z5396,(R (R Z1419 u32 32) u60 60),(R (R Z1419 u32 32) u60 60)⟩,⟨(R Z2425 u15 15),Z6306,(R Z2425 u15 15),(R Z2425 u15 15)⟩,⟨Z3105,Z7181,Z3105,Z3105⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3420,Z7390,(R u4 Z154 4)⟩,⟨(R u4 Z990 4),(R Z4518 u103 103),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R (R Z1761 u100 100) u102 102),(R (R (R Z5609 u32 32) u42 42) u96 96),(R (R Z1761 u100 100) u102 102),(R (R Z1761 u100 100) u102 102)⟩,⟨Z2666,Z6564,Z2666,Z2666⟩⟩,⟨⟨(R u68 Z372 68),Z3647,(R Z7511 u64 64),(R u68 Z372 68)⟩,⟨Z1137,Z4694,Z1137,Z1137⟩,⟨Z2040,(R Z5731 u103 103),Z2040,Z2040⟩,⟨(R u53 Z2817 53),Z6788,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u79 (R u78 Z628 78) 79),Z3866,(R Z7651 u64 64),(R u79 (R u78 Z628 78) 79)⟩,⟨(R u10 Z1300 10),(R Z5251 u102 102),(R u10 Z1300 10),(R u10 Z1300 10)⟩,⟨Z2240,Z6034,Z2240,Z2240⟩,⟨(R u124 (R u121 Z2974 121) 124),Z6957,(R u124 (R u121 Z2974 121) 124),(R u124 (R u121 Z2974 121) 124)⟩⟩,⟨⟨(R u65 Z840 65),Z4336,Z7800,(R u65 Z840 65)⟩,⟨Z1471,(R (R Z5438 u32 32) u96 96),Z1471,Z1471⟩,⟨(R u46 Z2458 46),Z6366,(R u46 Z2458 46),(R u46 Z2458 46)⟩,⟨(R Z3207 u110 110),Z7204,(R Z3207 u110 110),(R Z3207 u110 110)⟩⟩⟩,⟨⟨⟨Z175,Z3477,Z7424,Z175⟩,⟨(R u53 Z1041 53),(R Z4560 u42 42),(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨(R u4 Z1822 4),(R (R Z5627 u32 32) u96 96),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u124 Z2707 124),Z6642,(R u124 Z2707 124),(R u124 Z2707 124)⟩⟩,⟨⟨(R u65 Z430 65),Z3722,Z7552,(R u65 Z430 65)⟩,⟨Z1167,(R (R (R Z5115 u32 32) u96 96) u102 102),Z1167,Z1167⟩,⟨(R u57 Z2095 57),(R Z5761 u42 42),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R Z2880 u64 64),Z6827,(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R (R u78 (R Z701 u74 74) 78) u110 110),(R Z3935 u42 42),Z7680,(R (R u78 (R Z701 u74 74) 78) u110 110)⟩,⟨(R Z1340 u74 74),Z5293,(R Z1340 u74 74),(R Z1340 u74 74)⟩,⟨(R Z2290 u100 100),Z6094,(R Z2290 u100 100),(R Z2290 u100 100)⟩,⟨(R u124 (R u121 Z3026 121) 124),Z6980,(R u124 (R u121 Z3026 121) 124),(R u124 (R u121 Z3026 121) 124)⟩⟩,⟨⟨(R Z890 u2 2),Z4396,Z7830,(R Z890 u2 2)⟩,⟨Z1518,Z5494,Z1518,Z1518⟩,⟨Z2498,Z6418,Z2498,Z2498⟩,⟨Z3257,(R Z7237 u64 64),Z3257,Z3257⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3323,Z7276,(R u65 Z24 65)⟩,⟨Z935,(R (R Z4446 u32 32) u96 96),Z935,Z935⟩,⟨Z1592,(R Z5549 u42 42),Z1592,Z1592⟩,⟨Z2581,Z6471,Z2581,Z2581⟩⟩,⟨⟨(R u78 Z262 78),Z3550,Z7461,(R u78 Z262 78)⟩,⟨Z1101,Z4608,Z1101,Z1101⟩,⟨(R u117 Z1917 117),(R (R Z5656 u102 102) u103 103),(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u117 Z2747 117),Z6714,(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R u79 Z538 79),Z3784,Z7599,(R u79 Z538 79)⟩,⟨Z1215,(R Z5146 u103 103),Z1215,Z1215⟩,⟨Z2189,Z5822,Z2189,Z2189⟩,⟨(R u57 Z2919 57),(R Z6877 u64 64),(R u57 Z2919 57),(R u57 Z2919 57)⟩⟩,⟨⟨(R u79 Z748 79),(R (R Z4263 u32 32) u96 96),Z7734,(R u79 Z748 79)⟩,⟨Z1387,(R (R Z5350 u32 32) u96 96),Z1387,Z1387⟩,⟨Z2401,Z6224,Z2401,Z2401⟩,⟨(R u124 Z3093 124),Z7025,(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3380,Z7337,(R u4 (R u1 Z90 1) 4)⟩,⟨Z968,(R Z4482 u102 102),Z968,Z968⟩,⟨(R u65 Z1698 65),(R (R (R Z5596 u32 32) u96 96) u102 102),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2635,Z6522,Z2635,Z2635⟩⟩,⟨⟨(R u4 Z341 4),Z3596,Z7486,(R u4 Z341 4)⟩,⟨Z1123,Z4652,Z1123,Z1123⟩,⟨Z1995,(R Z5691 u102 102),Z1995,Z1995⟩,⟨(R u117 Z2780 117),(R Z6763 u64 64),(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩,⟨⟨(R u68 Z590 68),Z3826,Z7635,(R u68 Z590 68)⟩,⟨(R u121 Z1268 121),(R (R (R Z5235 u32 32) u96 96) u102 102),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2223,Z5978,Z2223,Z2223⟩,⟨(R u121 Z2938 121),Z6920,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R (R Z784 u14 14) u32 32),Z4291,(R Z7762 u64 64),(R (R Z784 u14 14) u32 32)⟩,⟨(R u124 Z1429 124),Z5402,(R u124 Z1429 124),(R u124 Z1429 124)⟩,⟨(R u79 Z2431 79),Z6322,(R u79 Z2431 79),(R u79 Z2431 79)⟩,⟨(R u57 (R u53 Z3123 53) 57),Z7189,(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩⟩,⟨⟨⟨(R u4 (R Z158 u2 2) 4),Z3427,Z7401,(R u4 (R Z158 u2 2) 4)⟩,⟨(R u68 Z1006 68),(R Z4526 u103 103),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z1773,(R (R (R Z5613 u32 32) u42 42) u96 96),Z1773,Z1773⟩,⟨Z2678,Z6578,Z2678,Z2678⟩⟩,⟨⟨(R u68 Z379 68),Z3672,(R Z7521 u64 64),(R u68 Z379 68)⟩,⟨Z1152,Z4716,Z1152,Z1152⟩,⟨Z2047,(R Z5737 u103 103),Z2047,Z2047⟩,⟨(R u53 Z2821 53),Z6804,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u78 Z635 78),Z3875,Z7665,(R u78 Z635 78)⟩,⟨(R u10 Z1308 10),(R Z5263 u103 103),(R u10 Z1308 10),(R u10 Z1308 10)⟩,⟨(R (R Z2266 u42 42) u60 60),Z6050,(R (R Z2266 u42 42) u60 60),(R (R Z2266 u42 42) u60 60)⟩,⟨(R u121 Z2978 121),Z6964,(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨(R u65 Z851 65),Z4344,Z7805,(R u65 Z851 65)⟩,⟨Z1475,(R (R Z5443 u102 102) u103 103),Z1475,Z1475⟩,⟨(R u46 Z2465 46),Z6378,(R u46 Z2465 46),(R u46 Z2465 46)⟩,⟨Z3229,Z7215,Z3229,Z3229⟩⟩⟩,⟨⟨⟨(R u1 Z193 1),Z3491,Z7429,(R u1 Z193 1)⟩,⟨(R u117 Z1058 117),(R Z4568 u42 42),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u4 Z1831 4),(R (R Z5632 u32 32) u96 96),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u53 Z2722 53),Z6654,(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨(R (R (R u10 (R Z462 u2 2) 10) u14 14) u42 42),Z3729,(R Z7560 u64 64),(R (R (R u10 (R Z462 u2 2) 10) u14 14) u42 42)⟩,⟨Z1177,(R (R Z5119 u32 32) u96 96),Z1177,Z1177⟩,⟨(R u121 Z2115 121),(R Z5768 u42 42),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z2894,Z6837,Z2894,Z2894⟩⟩,⟨⟨(R u79 Z732 79),(R Z4150 u42 42),Z7688,(R u79 Z732 79)⟩,⟨Z1349,(R (R Z5314 u32 32) u96 96),Z1349,Z1349⟩,⟨Z2306,(R Z6100 u64 64),Z2306,Z2306⟩,⟨(R u121 Z3036 121),(R Z6991 u64 64),(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨Z895,(R (R (R Z4423 u32 32) u96 96) u102 102),Z7835,Z895⟩,⟨Z1533,(R (R (R Z5510 u32 32) u96 96) u103 103),Z1533,Z1533⟩,⟨(R Z2502 u110 110),Z6426,(R Z2502 u110 110),(R Z2502 u110 110)⟩,⟨Z3261,(R Z7247 u64 64),Z3261,Z3261⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),(R u124 Z3295 124),Z7254,(R u1 Z11 1)⟩,⟨Z905,(R (R (R Z4431 u32 32) u42 42) u96 96),(R Z7847 u64 64),Z905⟩,⟨Z1544,(R (R Z5515 u32 32) u96 96),Z1544,Z1544⟩,⟨Z2507,(R Z6446 u64 64),Z2507,Z2507⟩⟩,⟨⟨(R u65 Z212 65),Z3501,Z7436,(R u65 Z212 65)⟩,⟨(R u117 Z1067 117),(R Z4582 u42 42),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u4 Z1838 4),(R (R Z5638 u32 32) u96 96),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u53 Z2732 53),(R Z6671 u64 64),(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R Z514 u15 15),Z3756,Z7572,(R Z514 u15 15)⟩,⟨Z1182,(R (R Z5125 u32 32) u96 96),Z1182,Z1182⟩,⟨(R u121 Z2125 121),Z5790,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z2904,Z6850,Z2904,Z2904⟩⟩,⟨⟨(R u79 Z737 79),Z4174,Z7703,(R u79 Z737 79)⟩,⟨Z1369,Z5322,Z1369,Z1369⟩,⟨Z2336,Z6184,Z2336,Z2336⟩,⟨(R u121 Z3041 121),Z7007,(R u121 Z3041 121),(R u121 Z3041 121)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3351,Z7285,(R u65 Z29 65)⟩,⟨Z944,(R (R Z4456 u32 32) u96 96),Z944,Z944⟩,⟨Z1597,Z5571,Z1597,Z1597⟩,⟨Z2600,(R Z6489 u64 64),Z2600,Z2600⟩⟩,⟨⟨(R Z303 u15 15),Z3574,Z7469,(R Z303 u15 15)⟩,⟨Z1108,Z4624,Z1108,Z1108⟩,⟨(R u46 Z1933 46),(R (R Z5664 u42 42) u102 102),(R u46 Z1933 46),(R u46 Z1933 46)⟩,⟨Z2753,Z6724,Z2753,Z2753⟩⟩,⟨⟨(R u4 Z554 4),Z3794,Z7616,(R u4 Z554 4)⟩,⟨(R Z1230 u96 96),Z5179,(R Z1230 u96 96),(R Z1230 u96 96)⟩,⟨Z2207,Z5848,Z2207,Z2207⟩,⟨(R u57 Z2927 57),Z6903,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u79 Z753 79),(R Z4274 u42 42),(R Z7747 u64 64),(R u79 Z753 79)⟩,⟨Z1392,(R Z5376 u42 42),Z1392,Z1392⟩,⟨Z2407,Z6254,Z2407,Z2407⟩,⟨(R u124 Z3098 124),(R Z7035 u64 64),(R u124 Z3098 124),(R u124 Z3098 124)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3388,Z7353,(R u68 (R u65 Z117 65) 68)⟩,⟨(R u4 Z978 4),(R Z4494 u102 102),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1724,(R (R (R Z5601 u32 32) u96 96) u103 103),Z1724,Z1724⟩,⟨Z2658,Z6534,Z2658,Z2658⟩⟩,⟨⟨(R u4 Z352 4),Z3633,(R Z7500 u64 64),(R u4 Z352 4)⟩,⟨Z1128,Z4668,Z1128,Z1128⟩,⟨Z2030,(R (R Z5716 u42 42) u103 103),Z2030,Z2030⟩,⟨(R u117 Z2788 117),Z6779,(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨(R (R Z620 u14 14) u15 15),Z3831,Z7643,(R (R Z620 u14 14) u15 15)⟩,⟨(R u121 Z1277 121),(R (R Z5240 u32 32) u96 96),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2232,Z6002,Z2232,Z2232⟩,⟨(R u121 Z2943 121),Z6935,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u79 Z793 79),Z4312,(R Z7781 u64 64),(R u79 Z793 79)⟩,⟨Z1447,(R (R (R Z5431 u32 32) u96 96) u102 102),Z1447,Z1447⟩,⟨(R u79 Z2440 79),(R Z6346 u64 64),(R u79 Z2440 79),(R u79 Z2440 79)⟩,⟨Z3158,Z7195,Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3445,Z7412,(R u68 Z164 68)⟩,⟨(R u68 Z1015 68),(R Z4540 u103 103),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z1790,(R (R Z5619 u32 32) u96 96),Z1790,Z1790⟩,⟨(R Z2691 u60 60),Z6610,(R Z2691 u60 60),(R Z2691 u60 60)⟩⟩,⟨⟨(R u10 (R u1 Z395 1) 10),Z3684,Z7533,(R u10 (R u1 Z395 1) 10)⟩,⟨Z1158,(R (R Z5075 u32 32) u96 96),Z1158,Z1158⟩,⟨Z2076,(R Z5749 u103 103),Z2076,Z2076⟩,⟨(R u117 Z2843 117),Z6819,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u79 Z641 79),Z3880,Z7671,(R u79 Z641 79)⟩,⟨Z1325,(R Z5276 u42 42),Z1325,Z1325⟩,⟨(R u124 Z2274 124),Z6070,(R u124 Z2274 124),(R u124 Z2274 124)⟩,⟨Z2999,Z6971,Z2999,Z2999⟩⟩,⟨⟨Z875,Z4368,Z7818,Z875⟩,⟨Z1497,(R Z5462 u103 103),Z1497,Z1497⟩,⟨Z2485,(R Z6400 u64 64),Z2485,Z2485⟩,⟨Z3237,Z7227,Z3237,Z3237⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R u124 Z3302 124),Z7263,(R u1 Z15 1)⟩,⟨Z914,(R (R Z4436 u32 32) u96 96),Z914,Z914⟩,⟨Z1553,(R (R Z5520 u32 32) u96 96),Z1553,Z1553⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6456,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩⟩,⟨⟨Z225,Z3530,(R Z7443 u64 64),Z225⟩,⟨Z1077,Z4590,Z1077,Z1077⟩,⟨(R u53 Z1877 53),(R (R Z5643 u32 32) u96 96),(R u53 Z1877 53),(R u53 Z1877 53)⟩,⟨(R u117 Z2739 117),(R Z6686 u64 64),(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨(R Z519 u15 15),Z3763,Z7579,(R Z519 u15 15)⟩,⟨Z1198,(R Z5131 u102 102),Z1198,Z1198⟩,⟨Z2176,Z5800,Z2176,Z2176⟩,⟨Z2908,(R Z6862 u64 64),Z2908,Z2908⟩⟩,⟨⟨(R u79 Z741 79),(R (R Z4204 u32 32) u96 96),Z7715,(R u79 Z741 79)⟩,⟨Z1374,(R (R (R Z5342 u32 32) u42 42) u96 96),Z1374,Z1374⟩,⟨(R Z2345 u110 110),Z6194,(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨(R u124 Z3086 124),Z7013,(R u124 Z3086 124),(R u124 Z3086 124)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3357,Z7295,(R u65 Z33 65)⟩,⟨Z952,(R (R Z4466 u32 32) u96 96),Z952,Z952⟩,⟨Z1659,(R (R (R (R Z5588 u32 32) u42 42) u96 96) u102 102),Z1659,Z1659⟩,⟨Z2607,Z6498,Z2607,Z2607⟩⟩,⟨⟨(R u79 Z315 79),Z3583,Z7474,(R u79 Z315 79)⟩,⟨Z1116,Z4634,Z1116,Z1116⟩,⟨(R u46 Z1942 46),(R (R Z5670 u42 42) u102 102),(R u46 Z1942 46),(R u46 Z1942 46)⟩,⟨(R u53 Z2757 53),Z6748,(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨(R u10 (R u4 Z561 4) 10),Z3801,Z7621,(R u10 (R u4 Z561 4) 10)⟩,⟨(R Z1234 u96 96),(R (R Z5195 u32 32) u96 96),(R Z1234 u96 96),(R Z1234 u96 96)⟩,⟨Z2215,Z5903,Z2215,Z2215⟩,⟨(R u121 Z2931 121),Z6910,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u79 Z757 79),Z4280,(R Z7753 u64 64),(R u79 Z757 79)⟩,⟨Z1397,Z5389,Z1397,Z1397⟩,⟨Z2415,Z6294,Z2415,Z2415⟩,⟨(R u124 Z3102 124),Z7177,(R u124 Z3102 124),(R u124 Z3102 124)⟩⟩⟩,⟨⟨⟨(R u4 Z147 4),Z3415,Z7385,(R u4 Z147 4)⟩,⟨(R u4 Z986 4),(R Z4508 u102 102),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R (R Z1738 u2 2) u42 42),(R (R (R Z5606 u32 32) u96 96) u103 103),(R (R Z1738 u2 2) u42 42),(R (R Z1738 u2 2) u42 42)⟩,⟨Z2662,Z6546,Z2662,Z2662⟩⟩,⟨⟨(R u68 Z366 68),Z3641,Z7506,(R u68 Z366 68)⟩,⟨Z1134,Z4676,Z1134,Z1134⟩,⟨Z2036,(R Z5724 u103 103),Z2036,Z2036⟩,⟨(R u53 Z2808 53),Z6785,(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R Z624 u14 14),Z3839,Z7647,(R Z624 u14 14)⟩,⟨Z1288,(R (R Z5245 u32 32) u96 96),Z1288,Z1288⟩,⟨Z2237,Z6022,Z2237,Z2237⟩,⟨(R u57 Z2953 57),Z6944,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u1 Z814 1),(R Z4326 u103 103),(R Z7790 u64 64),(R u1 Z814 1)⟩,⟨Z1461,(R (R Z5435 u32 32) u96 96),Z1461,Z1461⟩,⟨Z2454,Z6358,Z2454,Z2454⟩,⟨Z3199,Z7200,Z3199,Z3199⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3470,Z7418,(R u68 Z169 68)⟩,⟨(R u53 Z1032 53),(R Z4554 u42 42),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R Z1815 u100 100),(R (R Z5624 u32 32) u96 96),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u124 Z2697 124),(R Z6628 u64 64),(R u124 Z2697 124),(R u124 Z2697 124)⟩⟩,⟨⟨(R u65 Z424 65),Z3692,Z7546,(R u65 Z424 65)⟩,⟨Z1164,(R Z5090 u102 102),Z1164,Z1164⟩,⟨(R (R Z2081 u100 100) u103 103),(R Z5756 u42 42),(R (R Z2081 u100 100) u103 103),(R (R Z2081 u100 100) u103 103)⟩,⟨Z2859,Z6823,Z2859,Z2859⟩⟩,⟨⟨(R u78 Z692 78),Z3884,Z7676,(R u78 Z692 78)⟩,⟨(R Z1337 u74 74),Z5287,(R Z1337 u74 74),(R Z1337 u74 74)⟩,⟨Z2281,Z6078,Z2281,Z2281⟩,⟨(R u57 Z3013 57),Z6976,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R Z887 u2 2),(R Z4380 u103 103),Z7824,(R Z887 u2 2)⟩,⟨Z1505,Z5488,Z1505,Z1505⟩,⟨Z2489,Z6412,Z2489,Z2489⟩,⟨Z3245,Z7231,Z3245,Z3245⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3317,Z7272,(R u65 Z21 65)⟩,⟨Z926,(R (R Z4442 u32 32) u96 96),Z926,Z926⟩,⟨Z1571,(R Z5535 u103 103),Z1571,Z1571⟩,⟨Z2560,Z6468,Z2560,Z2560⟩⟩,⟨⟨(R Z251 u2 2),Z3540,(R Z7452 u64 64),(R Z251 u2 2)⟩,⟨Z1093,Z4598,Z1093,Z1093⟩,⟨(R u53 Z1888 53),(R (R Z5649 u32 32) u96 96),(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨(R u117 Z2743 117),(R Z6708 u64 64),(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨(R u79 Z531 79),Z3780,Z7588,(R u79 Z531 79)⟩,⟨Z1209,(R Z5137 u102 102),Z1209,Z1209⟩,⟨(R Z2186 u74 74),Z5817,(R Z2186 u74 74),(R Z2186 u74 74)⟩,⟨(R u57 Z2914 57),Z6872,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u79 Z745 79),Z4248,Z7730,(R u79 Z745 79)⟩,⟨Z1379,(R (R Z5346 u32 32) u96 96),Z1379,Z1379⟩,⟨(R u46 Z2351 46),Z6210,(R u46 Z2351 46),(R u46 Z2351 46)⟩,⟨(R u124 Z3090 124),(R Z7021 u64 64),(R u124 Z3090 124),(R u124 Z3090 124)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3375,Z7330,(R u68 (R u65 Z65 65) 68)⟩,⟨Z964,(R (R Z4474 u42 42) u102 102),Z964,Z964⟩,⟨(R u65 Z1689 65),(R (R (R Z5592 u32 32) u96 96) u102 102),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2613,Z6509,Z2613,Z2613⟩⟩,⟨⟨(R u4 Z335 4),Z3591,Z7480,(R u4 Z335 4)⟩,⟨Z1120,Z4646,Z1120,Z1120⟩,⟨Z1984,(R Z5681 u102 102),Z1984,Z1984⟩,⟨(R u53 Z2761 53),Z6753,(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R u68 Z580 68),Z3808,(R Z7631 u64 64),(R u68 Z580 68)⟩,⟨(R u57 Z1244 57),Z5215,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2220,Z5966,Z2220,Z2220⟩,⟨(R u121 Z2935 121),Z6915,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R (R (R Z781 u14 14) u15 15) u32 32),Z4287,(R Z7758 u64 64),(R (R (R Z781 u14 14) u15 15) u32 32)⟩,⟨(R (R Z1420 u32 32) u60 60),Z5397,(R (R Z1420 u32 32) u60 60),(R (R Z1420 u32 32) u60 60)⟩,⟨(R Z2426 u15 15),Z6310,(R Z2426 u15 15),(R Z2426 u15 15)⟩,⟨(R u57 (R u53 Z3110 53) 57),Z7182,(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3422,(R Z7397 u64 64),(R u4 Z155 4)⟩,⟨(R u68 Z999 68),(R Z4520 u103 103),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R Z1762 u100 100),(R (R (R Z5610 u32 32) u42 42) u96 96),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨Z2667,(R Z6568 u64 64),Z2667,Z2667⟩⟩,⟨⟨(R u68 Z373 68),Z3649,Z7512,(R u68 Z373 68)⟩,⟨Z1143,Z4704,Z1143,Z1143⟩,⟨Z2042,(R Z5732 u103 103),Z2042,Z2042⟩,⟨(R u53 Z2818 53),Z6791,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u79 (R u78 Z629 78) 79),Z3868,Z7654,(R u79 (R u78 Z629 78) 79)⟩,⟨(R u10 Z1302 10),(R Z5259 u103 103),(R u10 Z1302 10),(R u10 Z1302 10)⟩,⟨Z2241,Z6036,Z2241,Z2241⟩,⟨(R u124 (R u121 Z2975 121) 124),(R Z6958 u64 64),(R u124 (R u121 Z2975 121) 124),(R u124 (R u121 Z2975 121) 124)⟩⟩,⟨⟨(R u65 Z843 65),Z4338,Z7801,(R u65 Z843 65)⟩,⟨Z1472,(R (R Z5439 u32 32) u96 96),Z1472,Z1472⟩,⟨Z2459,Z6370,Z2459,Z2459⟩,⟨(R Z3208 u110 110),Z7205,(R Z3208 u110 110),(R Z3208 u110 110)⟩⟩⟩,⟨⟨⟨(R u1 Z176 1),Z3486,Z7426,(R u1 Z176 1)⟩,⟨(R u53 Z1043 53),(R Z4564 u42 42),(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨(R u4 Z1825 4),(R (R Z5628 u32 32) u96 96),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u124 Z2710 124),Z6646,(R u124 Z2710 124),(R u124 Z2710 124)⟩⟩,⟨⟨(R u65 Z431 65),Z3725,Z7554,(R u65 Z431 65)⟩,⟨Z1172,(R (R (R Z5116 u32 32) u96 96) u103 103),Z1172,Z1172⟩,⟨(R u57 Z2099 57),(R Z5762 u42 42),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R Z2881 u64 64),(R Z6828 u64 64),(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R (R u78 Z702 78) u110 110),(R (R Z4138 u32 32) u96 96),(R Z7681 u64 64),(R (R u78 Z702 78) u110 110)⟩,⟨Z1341,Z5294,Z1341,Z1341⟩,⟨Z2295,(R Z6097 u64 64),Z2295,Z2295⟩,⟨(R u124 (R u121 Z3027 121) 124),(R Z6981 u64 64),(R u124 (R u121 Z3027 121) 124),(R u124 (R u121 Z3027 121) 124)⟩⟩,⟨⟨Z891,Z4406,(R Z7831 u64 64),Z891⟩,⟨(R (R Z1521 u14 14) u32 32),Z5495,(R (R Z1521 u14 14) u32 32),(R (R Z1521 u14 14) u32 32)⟩,⟨Z2499,Z6422,Z2499,Z2499⟩,⟨Z3258,Z7238,Z3258,Z3258⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3331,Z7278,(R u65 Z25 65)⟩,⟨Z938,(R (R Z4448 u32 32) u96 96),Z938,Z938⟩,⟨(R u79 Z1593 79),Z5557,(R u79 Z1593 79),(R u79 Z1593 79)⟩,⟨Z2582,Z6474,Z2582,Z2582⟩⟩,⟨⟨(R u78 Z268 78),Z3551,Z7462,(R u78 Z268 78)⟩,⟨Z1103,Z4616,Z1103,Z1103⟩,⟨(R (R Z1919 u102 102) u103 103),(R (R Z5657 u102 102) u103 103),(R (R Z1919 u102 102) u103 103),(R (R Z1919 u102 102) u103 103)⟩,⟨(R u117 Z2748 117),Z6716,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨Z543,Z3786,Z7603,Z543⟩,⟨Z1218,Z5158,Z1218,Z1218⟩,⟨Z2194,Z5823,Z2194,Z2194⟩,⟨(R u57 Z2920 57),(R Z6882 u64 64),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u79 Z749 79),(R (R Z4264 u32 32) u96 96),Z7735,(R u79 Z749 79)⟩,⟨Z1388,(R (R Z5351 u32 32) u96 96),Z1388,Z1388⟩,⟨Z2402,Z6226,Z2402,Z2402⟩,⟨(R u124 Z3094 124),(R Z7026 u64 64),(R u124 Z3094 124),(R u124 Z3094 124)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3382,Z7341,(R u4 (R u1 Z91 1) 4)⟩,⟨Z969,(R Z4484 u102 102),Z969,Z969⟩,⟨(R u65 Z1700 65),(R (R (R Z5597 u32 32) u96 96) u102 102),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2639,Z6524,Z2639,Z2639⟩⟩,⟨⟨(R u4 Z345 4),Z3603,(R Z7487 u64 64),(R u4 Z345 4)⟩,⟨Z1124,Z4654,Z1124,Z1124⟩,⟨Z1997,(R Z5692 u102 102),Z1997,Z1997⟩,⟨(R u117 Z2781 117),Z6766,(R u117 Z2781 117),(R u117 Z2781 117)⟩⟩,⟨⟨(R u68 Z592 68),Z3827,Z7637,(R u68 Z592 68)⟩,⟨(R u121 Z1270 121),(R (R (R Z5236 u32 32) u96 96) u103 103),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2224,Z5982,Z2224,Z2224⟩,⟨(R u121 Z2939 121),Z6921,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u79 (R u78 Z785 78) 79),Z4296,(R Z7767 u64 64),(R u79 (R u78 Z785 78) 79)⟩,⟨(R u124 Z1430 124),Z5403,(R u124 Z1430 124),(R u124 Z1430 124)⟩,⟨Z2433,Z6326,Z2433,Z2433⟩,⟨(R u121 (R u117 Z3136 117) 121),Z7190,(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩⟩,⟨⟨⟨(R u68 Z159 68),Z3428,Z7403,(R u68 Z159 68)⟩,⟨(R u68 Z1008 68),(R Z4528 u103 103),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z1782,(R (R (R Z5615 u32 32) u42 42) u96 96),Z1782,Z1782⟩,⟨Z2679,Z6594,Z2679,Z2679⟩⟩,⟨⟨Z384,Z3675,Z7522,Z384⟩,⟨Z1153,Z4732,Z1153,Z1153⟩,⟨Z2050,(R Z5741 u103 103),Z2050,Z2050⟩,⟨(R u53 Z2822 53),(R Z6805 u64 64),(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R u79 Z637 79),Z3876,(R Z7666 u64 64),(R u79 Z637 79)⟩,⟨Z1310,(R Z5266 u103 103),Z1310,Z1310⟩,⟨(R Z2267 u60 60),Z6052,(R Z2267 u60 60),(R Z2267 u60 60)⟩,⟨(R u121 Z2979 121),Z6965,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u65 Z854 65),Z4346,Z7806,(R u65 Z854 65)⟩,⟨Z1476,(R Z5446 u102 102),Z1476,Z1476⟩,⟨(R u46 Z2467 46),Z6382,(R u46 Z2467 46),(R u46 Z2467 46)⟩,⟨(R Z3232 u64 64),Z7220,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z202 65),Z3493,Z7431,(R u65 Z202 65)⟩,⟨(R u117 Z1059 117),(R Z4570 u42 42),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R u4 Z1833 4),(R (R Z5633 u32 32) u96 96),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u53 Z2724 53),Z6662,(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨(R (R u10 (R Z464 u2 2) 10) u42 42),Z3732,(R Z7565 u64 64),(R (R u10 (R Z464 u2 2) 10) u42 42)⟩,⟨Z1178,(R (R Z5120 u32 32) u96 96),Z1178,Z1178⟩,⟨(R u121 Z2117 121),(R Z5770 u42 42),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z2899,Z6839,Z2899,Z2899⟩⟩,⟨⟨(R u79 Z733 79),Z4154,Z7691,(R u79 Z733 79)⟩,⟨Z1358,(R Z5315 u102 102),Z1358,Z1358⟩,⟨Z2313,Z6170,Z2313,Z2313⟩,⟨(R u121 Z3037 121),Z6992,(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨Z897,(R (R (R Z4424 u32 32) u96 96) u102 102),(R Z7836 u64 64),Z897⟩,⟨(R u78 Z1534 78),(R (R (R Z5511 u32 32) u42 42) u96 96),(R u78 Z1534 78),(R u78 Z1534 78)⟩,⟨(R Z2503 u110 110),Z6430,(R Z2503 u110 110),(R Z2503 u110 110)⟩,⟨Z3263,Z7248,Z3263,Z3263⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p40292 ok40292)
