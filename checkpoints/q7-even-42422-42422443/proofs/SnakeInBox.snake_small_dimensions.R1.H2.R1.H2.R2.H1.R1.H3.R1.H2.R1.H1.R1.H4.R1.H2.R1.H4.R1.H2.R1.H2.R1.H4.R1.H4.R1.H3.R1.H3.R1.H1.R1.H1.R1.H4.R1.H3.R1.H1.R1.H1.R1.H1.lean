import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H4_R1_H3_R1_H1_R1_H1_R1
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
private def s21404 : Store4 := (node (node (node (node (node (node (lf 155659) (lf 7896044232040197341236) (lf 155659) (lf 155659)) (node (lf 103915728511117) (lf 846773497706807344) (lf 103915728511117) (lf 103915728511117)) (lf 44535523106831) (lf 17114783975)) (node (node (lf 927837191354318991) (lf 140752723230734) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 1482805) (lf 1153029269363392572) (lf 1482805) (lf 1482805)) (lf 12618104419557713788998) (lf 3178773)) (node (node (lf 10805780631) (lf 140752723509296) (lf 10805780631) (lf 10805780631)) (lf 139100906021045) (lf 1859747) (lf 3514795)) (node (node (lf 99517413499043) (lf 1153022669206519822) (lf 99517413499043) (lf 99517413499043)) (lf 12027736550504854519879) (lf 7449927727) (lf 139650057355316))) (node (node (node (lf 1188989886728962064) (lf 9372026965513663807564) (lf 1188989886728962064) (lf 1188989886728962064)) (node (lf 34637904994319) (lf 140750106132540) (lf 34637904994319) (lf 34637904994319)) (lf 62127843434573) (lf 139104664395965)) (node (node (lf 11879587985) (lf 1022418280549646358) (lf 11879587985) (lf 11879587985)) (node (lf 9002857885867424759956) (lf 1153042465382170712) (lf 9002857885867424759956) (lf 9002857885867424759956)) (lf 5973401685) (lf 3195173)) (node (node (lf 10671579275) (lf 1022435875822960708) (lf 10671579275) (lf 10671579275)) (lf 4228243487) (lf 7584161895) (lf 3539315)) (node (node (lf 3288670247) (lf 1153024868632461332) (lf 3288670247) (lf 3288670247)) (lf 7047028805) (lf 13577312605488510795824) (lf 1687630))) (node (node (node (lf 10403045515) (lf 1022395190134030348) (lf 10403045515) (lf 10403045515)) (node (lf 131404458745999) (lf 140751448309840) (lf 131404458745999) (lf 131404458745999)) (lf 14295916739) (lf 17249067199)) (node (node (lf 14161240211) (lf 124807724400708) (lf 14161240211) (lf 14161240211)) (lf 12416516248) (lf 1728667) (lf 3350935)) (node (node (lf 88521357582479) (lf 720654015100207116) (lf 88521357582479) (lf 88521357582479)) (lf 1144019321196232862) (lf 1941731) (lf 3539327)) (node (node (lf 12416589993) (lf 7674674279463350894614) (lf 12416589993) (lf 12416589993)) (lf 13758980291) (lf 974965) (lf 138553901154406))) (node (node (node (lf 918828891648401546) (lf 1044959917515800588) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 132503030833321) (lf 8117504232420335550502) (lf 132503030833321) (lf 132503030833321)) (lf 121510599237829) (lf 3211529)) (node (node (lf 5838725143) (lf 140752723410980) (lf 5838725143) (lf 5838725143)) (lf 855787295844221098) (lf 2089167) (lf 3440975)) (node (node (lf 88521290481808) (lf 1153042460281896972) (lf 88521290481808) (lf 88521290481808)) (lf 8338874188302428700867) (lf 892973) (lf 1409068)) (node (node (lf 6862972516324592599178) (lf 7674674281662374150170) (lf 6862972516324592599178) (lf 6862972516324592599178)) (lf 114912724082829) (lf 1024117) (lf 138549069316126)))) (node (node (node (node (lf 548899) (lf 116560312827956) (lf 548899) (lf 548899)) (node (lf 130304812884109) (lf 990888685782925360) (lf 130304812884109) (lf 130304812884109)) (lf 14027448519) (lf 1024123)) (node (node (lf 3288473615) (lf 1022413882368851988) (lf 3288473615) (lf 3288473615)) (node (lf 33538661720085) (lf 8117540273311982485564) (lf 33538661720085) (lf 33538661720085)) (lf 14564384967) (lf 3326229)) (node (node (lf 12416393365) (lf 1022425979412856888) (lf 12416393365) (lf 12416393365)) (lf 138551150198964) (lf 57731273252903) (lf 3457383)) (node (node (lf 98967590576290) (lf 1153035863346249742) (lf 98967590576290) (lf 98967590576290)) (lf 963883583378350274) (lf 16175194343) (lf 1523770))) (node (node (node (lf 1384601) (lf 9372026966613175435342) (lf 1384601) (lf 1384601)) (node (lf 105015240155307) (lf 990896382364319806) (lf 105015240155307) (lf 105015240155307)) (lf 132505178595533) (lf 1153060609204125884)) (node (node (lf 1204243) (lf 1044959918186889238) (lf 1204243) (lf 1204243)) (lf 4228325415) (lf 12691760790363645214744) (lf 3309863)) (node (node (lf 837756402512576650) (lf 1022438074980466758) (lf 837756402512576650) (lf 837756402512576650)) (lf 4228341791) (lf 131957033582760) (lf 3219847)) (node (node (lf 3825541157) (lf 7969687076654419230742) (lf 3825541157) (lf 3825541157)) (lf 13490512069) (lf 141303419347153) (lf 126458065109076))) (node (node (node (lf 13624369291) (lf 124805308317708) (lf 13624369291) (lf 13624369291)) (node (lf 8781505959783715651726) (lf 1044956070567280732) (lf 8781505959783715651726) (lf 8781505959783715651726)) (lf 14430134419) (lf 141304359002353)) (node (node (lf 1243039678253408274) (lf 124809335013468) (lf 1243039678253408274) (lf 1243039678253408274)) (lf 94905178124558541550665770) (lf 6241820749) (lf 3547567)) (node (node (lf 10805829775) (lf 855771899526365196) (lf 10805829775) (lf 10805829775)) (lf 4228358193) (lf 1958091) (lf 113260301500446)) (node (node (lf 3154485291) (lf 1153025968278323222) (lf 3154485291) (lf 3154485291)) (lf 1695947) (lf 2023669) (lf 2064508))) (node (node (node (lf 25840603766799) (lf 124805308334094) (lf 25840603766799) (lf 25840603766799)) (node (lf 1080961229026328720) (lf 1153025970023153712) (lf 1080961229026328720) (lf 1080961229026328720)) (lf 119311307415701) (lf 3326217)) (node (node (lf 963857191877664914) (lf 1022424878693253158) (lf 963857191877664914) (lf 963857191877664914)) (lf 855786745484361882) (lf 14430101663) (lf 3473751)) (node (node (lf 10805772432) (lf 7969687072256372719630) (lf 10805772432) (lf 10805772432)) (lf 117111747289283) (lf 16980517101) (lf 117659421818926)) (node (node (lf 26941055082509) (lf 1153035864151556122) (lf 26941055082509) (lf 26941055082509)) (lf 121510062301325) (lf 958517) (lf 7822257251347178405932)))) (node (node (node (node (lf 1597579) (lf 8855355991966666555450) (lf 1597579) (lf 1597579)) (node (lf 8707709976289488486540) (lf 855785095008075832) (lf 8707709976289488486540) (lf 8707709976289488486540)) (lf 13893198023) (lf 14020088513050675347548)) (node (node (lf 5436219409) (lf 1022435872601735188) (lf 5436219409) (lf 5436219409)) (node (lf 99517816152213) (lf 1153030369009254462) (lf 99517816152213) (lf 99517816152213)) (lf 135804250415255) (lf 3277079)) (node (node (lf 14564139161) (lf 1022424880169648188) (lf 14564139161) (lf 14564139161)) (lf 1564735) (lf 131407277777063) (lf 3375473)) (node (node (lf 127005338427555) (lf 828750302298963988) (lf 127005338427555) (lf 127005338427555)) (lf 1035945575865442498) (lf 17114718439) (lf 117661435084876))) (node (node (node (lf 1138699) (lf 126458065109076) (lf 1138699) (lf 1138699)) (node (lf 131403519221927) (lf 990899680899203140) (lf 131403519221927) (lf 131403519221927)) (lf 1080978823360118984) (lf 1720444884832141422)) (node (node (lf 10134659219) (lf 1022418280818081818) (lf 10134659219) (lf 10134659219)) (lf 11437512784544570687526) (lf 977398781112287384) (lf 3309873)) (node (node (lf 34636696870927) (lf 1044959922079203408) (lf 34636696870927) (lf 34636696870927)) (lf 4228243487) (lf 131957033337000) (lf 3473789)) (node (node (lf 7046897705) (lf 855771900197453846) (lf 7046897705) (lf 7046897705)) (lf 14027399365) (lf 132506789224625) (lf 139652204838996))) (node (node (node (lf 1207006482650996746) (lf 1022418279878557708) (lf 1207006482650996746) (lf 1207006482650996746)) (node (lf 26941189365801) (lf 1153024869706203172) (lf 26941189365801) (lf 26941189365801)) (lf 51133264076869) (lf 17249059056)) (node (node (lf 117110136283283) (lf 1022413883442593828) (lf 117110136283283) (lf 117110136283283)) (lf 105016045559979) (lf 14832804045) (lf 3211591)) (node (node (lf 105014032031887) (lf 990879888347725836) (lf 105014032031887) (lf 105014032031887)) (lf 175926021685304) (lf 1663147) (lf 98967589650476)) (node (node (lf 11611234467) (lf 828750302701617178) (lf 11611234467) (lf 11611234467)) (lf 1679437) (lf 2023651) (lf 98966650126366))) (node (node (node (lf 9961593097067841052682) (lf 1022418280012775438) (lf 9961593097067841052682) (lf 9961593097067841052682)) (node (lf 434227) (lf 1153040263674527792) (lf 434227) (lf 434227)) (lf 9003002018649834406084) (lf 3260685)) (node (node (lf 1253401) (lf 140752723427366) (lf 1253401) (lf 1253401)) (lf 8389107771) (lf 6241853521) (lf 3227993)) (node (node (lf 11476967587) (lf 846764700405825550) (lf 11476967587) (lf 11476967587)) (lf 116561655931074) (lf 16980484269) (lf 112162266251316)) (node (node (lf 97318390292645) (lf 855774099891798052) (lf 97318390292645) (lf 97318390292645)) (lf 130305886822541) (lf 16443416757) (lf 9298239971626505338924)))) (node (node (node (node (lf 106663500726410) (lf 113263388508236) (lf 106663500726410) (lf 106663500726410)) (node (lf 26941189349415) (lf 855787294031331388) (lf 26941189349415) (lf 26941189349415)) (lf 16040714383) (lf 141304224719037)) (node (node (lf 14026940559) (lf 1022401787874983958) (lf 14026940559) (lf 14026940559)) (node (lf 134702591025301) (lf 8117540284307098763344) (lf 134702591025301) (lf 134702591025301)) (lf 14430036119) (lf 3244315)) (node (node (lf 10404224882845061103626) (lf 1022431477373730878) (lf 10404224882845061103626) (lf 10404224882845061103626)) (lf 8523341883) (lf 9076870068535266394310) (lf 3359091)) (node (node (lf 126455515512999) (lf 972865490375082004) (lf 126455515512999) (lf 126455515512999)) (lf 5973286983) (lf 16040714415) (lf 138552156323916))) (node (node (node (lf 9597722763) (lf 126458199326806) (lf 9597722763) (lf 9597722763)) (node (lf 105015105904807) (lf 140750777221190) (lf 105015105904807) (lf 105015105904807)) (lf 1080978823225868432) (lf 17249067255)) (node (node (lf 10403111059) (lf 124806382223408) (lf 10403111059) (lf 10403111059)) (lf 101716906541208) (lf 119311240331416) (lf 3440955)) (node (node (lf 88521357615255) (lf 140752723837016) (lf 88521357615255) (lf 88521357615255)) (lf 140200551866543) (lf 909355) (lf 3408255)) (node (node (lf 15637749927) (lf 1044923084547358742) (lf 15637749927) (lf 15637749927)) (lf 15638077641) (lf 8892402629997261095088) (lf 138552827412566))) (node (node (node (lf 95117487743115) (lf 1022425976460066828) (lf 95117487743115) (lf 95117487743115)) (node (lf 91882494582086001678942224) (lf 8560118003799113007142) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (lf 51132995510293) (lf 3416479)) (node (node (lf 116560313360530) (lf 1022425978070679588) (lf 116560313360530) (lf 116560313360530)) (lf 103916399583387) (lf 138553297895628) (lf 3375437)) (node (node (lf 12819095703) (lf 1153022669072302092) (lf 12819095703) (lf 12819095703)) (lf 13356277955) (lf 7584194637) (lf 116559775957036)) (node (node (lf 12550791339) (lf 972865490777735194) (lf 12550791339) (lf 12550791339)) (lf 51132458639373) (lf 1859763) (lf 112160789856286))) (node (node (node (lf 113811198828687) (lf 1022431474152505358) (lf 113811198828687) (lf 113811198828687)) (node (lf 12148170915) (lf 1153025970560024632) (lf 12148170915) (lf 12148170915)) (lf 9003002017000365523092) (lf 3244303)) (node (node (lf 3825410069) (lf 1022431476434206768) (lf 3825410069) (lf 3825410069)) (lf 8389107765) (lf 23623073872) (lf 3375457)) (node (node (lf 12013887651) (lf 990879888481943566) (lf 12013887651) (lf 12013887651)) (lf 56630687948871) (lf 7584211023) (lf 126455917625396)) (node (node (lf 103915460059277) (lf 846768000148668454) (lf 103915460059277) (lf 103915460059277)) (lf 8707854109071898132620) (lf 8523800663) (lf 9371783754641110941742))))) (node (node (node (node (node (lf 286731) (lf 7822338320538517733428) (lf 286731) (lf 286731)) (node (lf 130304812916909) (lf 855780696961564720) (lf 130304812916909) (lf 130304812916909)) (lf 12322920481182758551622) (lf 17114783959)) (node (node (lf 927837191354310794) (lf 124805308383252) (lf 927837191354310794) (lf 927837191354310794)) (node (lf 33538930286629) (lf 1153030368875036732) (lf 33538930286629) (lf 33538930286629)) (lf 12618104419557713788950) (lf 3195157)) (node (node (lf 12416393367) (lf 1022420481854636088) (lf 12416393367) (lf 12416393367)) (lf 139100906021037) (lf 7046996005) (lf 3424613)) (node (node (lf 99517413531813) (lf 1153024868229808142) (lf 99517413531813) (lf 99517413531813)) (lf 118211393151171) (lf 8523735119) (lf 112162668904506))) (node (node (node (lf 1253521) (lf 116562057658446) (lf 1253521) (lf 1253521)) (node (lf 34637770711055) (lf 891817190561988670) (lf 34637770711055) (lf 34637770711055)) (lf 7583965263) (lf 139104127525053)) (node (node (lf 14027071633) (lf 1022421579084578838) (lf 14027071633) (lf 14027071633)) (lf 9002839869819446395028) (lf 5973401673) (lf 3260709)) (node (node (lf 12550660251) (lf 1022438074846249028) (lf 12550660251) (lf 12550660251)) (lf 8523341871) (lf 7047274569) (lf 3252619)) (node (node (lf 3825541159) (lf 1153035863748902932) (lf 3825541159) (lf 3825541159)) (lf 5973352521) (lf 141303419363537) (lf 138552290541646))) (node (node (node (lf 11476787339) (lf 1022398488668962828) (lf 11476787339) (lf 11476787339)) (node (lf 7010555477762724118670) (lf 990910676015480920) (lf 7010555477762724118670) (lf 7010555477762724118670)) (lf 14295916691) (lf 17114783935)) (node (node (lf 7748434236364146507923) (lf 124807858618438) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 101716906541208) (lf 1663131) (lf 3375425)) (node (node (lf 105014166282391) (lf 1152999579327774732) (lf 105014166282391) (lf 105014166282391)) (lf 139650795946142) (lf 1941707) (lf 95668115193886)) (node (node (lf 15637815465) (lf 1153022669743390742) (lf 15637815465) (lf 15637815465)) (lf 1679563) (lf 958515) (lf 139653412798566))) (node (node (node (lf 112161729912970) (lf 140752723214348) (lf 112161729912970) (lf 112161729912970)) (node (lf 132503030833297) (lf 8560118009296671146032) (lf 132503030833297) (lf 132503030833297)) (lf 134705007239381) (lf 3227913)) (node (node (lf 10256777031044749778962) (lf 1022413883576811558) (lf 10256777031044749778962) (lf 10256777031044749778962)) (lf 855787295844221082) (lf 1695903) (lf 3457359)) (node (node (lf 10805821592) (lf 720658413281001486) (lf 10805821592) (lf 10805821592)) (lf 1613893) (lf 8389501005) (lf 138550008840236)) (node (node (lf 1417261) (lf 1153022670011826202) (lf 1417261) (lf 1417261)) (lf 121510062301381) (lf 8389566549) (lf 139648580960286)))) (node (node (node (node (lf 1161964990027153418) (lf 117659824472116) (lf 1161964990027153418) (lf 1161964990027153418)) (node (lf 6936768500368374268044) (lf 1044931881311469616) (lf 6936768500368374268044) (lf 6936768500368374268044)) (lf 114912858267791) (lf 1040507)) (node (node (lf 5435957263) (lf 1022418280415428628) (lf 5435957263) (lf 5435957263)) (node (lf 101716973740181) (lf 1153040264479834172) (lf 101716973740181) (lf 101716973740181)) (lf 16577667287) (lf 3162391)) (node (node (lf 14563877013) (lf 1022431476971077688) (lf 14563877013) (lf 14563877013)) (lf 138551150198956) (lf 13208400242012188368966) (lf 3391851)) (node (node (lf 98967590600869) (lf 720658413683654676) (lf 98967590600869) (lf 98967590600869)) (lf 1035941177416278210) (lf 17114734831) (lf 138550948364346))) (node (node (node (lf 1646745) (lf 138552290541646) (lf 1646745) (lf 1646745)) (node (lf 97318524510351) (lf 140750240350270) (lf 97318524510351) (lf 97318524510351)) (lf 132505178595529) (lf 1153060608667254972)) (node (node (lf 1543675923) (lf 140752723296278) (lf 1543675923) (lf 1543675923)) (lf 4228325399) (lf 119311441764553) (lf 3375405)) (node (node (lf 1302559) (lf 1044959921408114758) (lf 1302559) (lf 1302559)) (lf 8523341883) (lf 1080992019110232232) (lf 3375485)) (node (node (lf 7046766629) (lf 792721505414152214) (lf 7046766629) (lf 7046766629)) (lf 14027399367) (lf 132507057660081) (lf 131955623329876))) (node (node (node (lf 7453250302387237781643) (lf 1022407284762116108) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 8781505959783715618958) (lf 140752253616220) (lf 8781505959783715618958) (lf 8781505959783715618958)) (lf 1728707) (lf 141304291885296)) (node (node (lf 10182981059645284720658) (lf 127558583844968) (lf 10182981059645284720658) (lf 10182981059645284720658)) (lf 94905178124558541550665754) (lf 8389369941) (lf 3227973)) (node (node (lf 12819112095) (lf 882793497290637324) (lf 12819112095) (lf 12819112095)) (lf 4228325425) (lf 1958059) (lf 117658348077086)) (node (node (lf 3959791659) (lf 8560181045397803286550) (lf 3959791659) (lf 3959791659)) (lf 13893197963) (lf 2007267) (lf 2080894))) (node (node (node (lf 43433863553039) (lf 1022407284896333838) (lf 43433863553039) (lf 43433863553039)) (node (lf 1080961229026295952) (lf 1153029268558086192) (lf 1080961229026295952) (lf 1080961229026295952)) (lf 134704738771093) (lf 3178765)) (node (node (lf 117657945956498) (lf 1022431475763118118) (lf 117657945956498) (lf 117657945956498)) (lf 1548349) (lf 17114521759) (lf 3490135)) (node (node (lf 1335331) (lf 747685508603494414) (lf 1335331) (lf 1335331)) (lf 117111747322053) (lf 16175177933) (lf 131953073193006)) (node (node (lf 33538393350157) (lf 747687708834709540) (lf 33538393350157) (lf 33538393350157)) (lf 130306155323533) (lf 7852433461) (lf 116559775957036)))) (node (node (node (node (lf 1335443) (lf 8855364999165921312826) (lf 1335443) (lf 1335443)) (node (lf 8707709974640019669132) (lf 936849888300892216) (lf 8707709974640019669132) (lf 8707709974640019669132)) (lf 13893197967) (lf 14020088513050675347516)) (node (node (lf 9731956877) (lf 1022438071625023508) (lf 9731956877) (lf 9731956877)) (node (lf 103916265447589) (lf 1153035866970128452) (lf 103916265447589) (lf 103916265447589)) (lf 14430134471) (lf 3326231)) (node (node (lf 1269787) (lf 1022431477239513148) (lf 1269787) (lf 1269787)) (lf 516155) (lf 135805324288199) (lf 3408241)) (node (node (lf 95668787273890) (lf 846764700808478740) (lf 95668787273890) (lf 95668787273890)) (lf 1646665) (lf 16040911055) (lf 126457528238156))) (node (node (node (lf 1006739467) (lf 131955623329876) (lf 1006739467) (lf 1006739467)) (node (lf 105015240155279) (lf 140750643003460) (lf 105015240155279) (lf 105015240155279)) (lf 941365585509941392) (lf 14093884496544902529086)) (node (node (lf 10403094675) (lf 1022424877887946778) (lf 10403094675) (lf 10403094675)) (lf 11437512784544570687510) (lf 119311374647448) (lf 3424567)) (node (node (lf 34636696838159) (lf 140752723771472) (lf 34636696838159) (lf 34636696838159)) (lf 8523341871) (lf 909421) (lf 3506557)) (node (node (lf 11342766245) (lf 936836693490270230) (lf 11342766245) (lf 11342766245)) (lf 14564270277) (lf 141303419117745) (lf 126458199326806))) (node (node (node (lf 9887797121270329483274) (lf 1022420478901846028) (lf 9887797121270329483274) (lf 9887797121270329483274)) (node (lf 3288719405) (lf 6789194543922755797030) (lf 3288719405) (lf 3288719405)) (lf 51133264076821) (lf 17249042672)) (node (node (lf 117110136316053) (lf 1022418281489170468) (lf 117110136316053) (lf 117110136316053)) (lf 105016045559963) (lf 16980353237) (lf 3227975)) (node (node (lf 10671579279) (lf 140748226920460) (lf 10671579279) (lf 10671579279)) (lf 175926021685296) (lf 1071986468854513834) (lf 102266124582956)) (node (node (lf 12550774955) (lf 846764701211131930) (lf 12550774955) (lf 12550774955)) (lf 51132727140421) (lf 2023635) (lf 9297996769550045495326))) (node (node (node (lf 9961593105863934074890) (lf 1022421578547707918) (lf 9961593105863934074890) (lf 9961593105863934074890)) (node (lf 3959857203) (lf 1153042462697816112) (lf 3959857203) (lf 3959857203)) (lf 8117540287063797563540) (lf 3326221)) (node (node (lf 1677910037) (lf 1022418282294476848) (lf 1677910037) (lf 1677910037)) (lf 33539064504365) (lf 193520221225040) (lf 3277145)) (node (node (lf 12013838499) (lf 855771899660582926) (lf 12013838499) (lf 12013838499)) (lf 116561924366530) (lf 15906480301) (lf 113261777895476)) (node (node (lf 103915728511147) (lf 972867690203643940) (lf 103915728511147) (lf 103915728511147)) (lf 8707854109071898132676) (lf 138554908508340) (lf 98967723868206)))) (node (node (node (node (lf 204817) (lf 9371873843126332932172) (lf 204817) (lf 204817)) (node (lf 26941189349391) (lf 936852087324147772) (lf 26941189349391) (lf 26941189349391)) (lf 8781587041621250719886) (lf 141304224653533)) (node (node (lf 10805715085) (lf 124805308399638) (lf 10805715085) (lf 10805715085)) (node (lf 103915996881045) (lf 1153040265822011472) (lf 103915996881045) (lf 103915996881045)) (lf 16577650839) (lf 3277083)) (node (node (lf 102815008776339) (lf 1044959920871243838) (lf 102815008776339) (lf 102815008776339)) (lf 516143) (lf 8781695141208057757862) (lf 3391859)) (node (node (lf 126455515504802) (lf 1044923084413141012) (lf 126455515504802) (lf 126455515504802)) (lf 7047028807) (lf 1974385) (lf 139651667968076))) (node (node (node (lf 10403029131) (lf 138552827412566) (lf 10403029131) (lf 10403029131)) (node (lf 105015105904783) (lf 972891879459455056) (lf 105015105904783) (lf 105015105904783)) (lf 5839167571) (lf 141304358953151)) (node (node (lf 12013723795) (lf 124806919094328) (lf 12013723795) (lf 12013723795)) (lf 12416614568) (lf 1810643) (lf 3473723)) (node (node (lf 88521357615247) (lf 1044959922884509788) (lf 88521357615247) (lf 88521357615247)) (lf 140200551768223) (lf 614443) (lf 3441023)) (node (node (lf 11879653541) (lf 140748227002390) (lf 11879653541) (lf 11879653541)) (lf 15638143177) (lf 9445818464107209818288) (lf 139652339056726))) (node (node (node (lf 112711552835723) (lf 1022431474018287628) (lf 112711552835723) (lf 112711552835723)) (node (lf 97318524526761) (lf 1153022670817132582) (lf 97318524526761) (lf 97318524526761)) (lf 121510599237843) (lf 3514795)) (node (node (lf 116560313385109) (lf 1022435873675477028) (lf 116560313385109) (lf 116560313385109)) (lf 105015911276715) (lf 1761487) (lf 3457357)) (node (node (lf 12819095695) (lf 1153024868095590412) (lf 12819095695) (lf 12819095695)) (lf 13624729795) (lf 7584194605) (lf 117659287601196)) (node (node (lf 11745452171) (lf 990879889287249946) (lf 11745452171) (lf 11745452171)) (lf 100344827939109294114947140) (lf 1728691) (lf 116558836432926))) (node (node (node (lf 783713206245908618) (lf 1022435872199081998) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 12148170899) (lf 7969930289725995352120) (lf 12148170899) (lf 12148170899)) (lf 9003002018649834291348) (lf 3260687)) (node (node (lf 5972893717) (lf 1022435874480783408) (lf 5972893717) (lf 5972893717)) (lf 8389107757) (lf 23623041104) (lf 3408225)) (node (node (lf 1351717) (lf 140748226936846) (lf 1351717) (lf 1351717)) (lf 12027664488512367419458) (lf 7584210991) (lf 131953475846196)) (node (node (lf 103915728511141) (lf 936839992696242214) (lf 103915728511141) (lf 103915728511141)) (lf 8707854107422429315212) (lf 1040503) (lf 7600977388355065577518))))) (node (node (node (node (node (lf 548875) (lf 7822347327737772490804) (lf 548875) (lf 548875)) (node (lf 130304007577741) (lf 936845490254381104) (lf 130304007577741) (lf 130304007577741)) (lf 12322920481182758551566) (lf 16577781975)) (node (node (lf 1187857) (lf 1022407285298987028) (lf 1187857) (lf 1187857)) (node (lf 33538930286613) (lf 7969930291925018607676) (lf 33538930286613) (lf 33538930286613)) (lf 12618104419007622332438) (lf 3227925)) (node (node (lf 14563877015) (lf 1022421581366280248) (lf 14563877015) (lf 14563877015)) (lf 139100905971885) (lf 1603345246266621988) (lf 3457381)) (node (node (lf 94569275629730) (lf 7969849201842958352398) (lf 94569275629730) (lf 94569275629730)) (lf 127007486173379) (lf 8523735087) (lf 113262180548666))) (node (node (node (lf 1384593) (lf 117661569302606) (lf 1384593) (lf 1384593)) (node (lf 91277957943850287122169894) (lf 936853186835775550) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (lf 7583965261) (lf 1153060609204256988)) (node (node (lf 14027202705) (lf 1022424877619511318) (lf 14027202705) (lf 14027202705)) (lf 9002857884217955877012) (lf 5973385289) (lf 3162407)) (node (node (lf 12550627475) (lf 1044959921273897028) (lf 12550627475) (lf 12550627475)) (lf 8523341855) (lf 7047274537) (lf 3449251)) (node (node (lf 7046766631) (lf 1153049057888632852) (lf 7046766631) (lf 7046766631)) (lf 7047094345) (lf 132507191877809) (lf 139651802185806))) (node (node (node (lf 13624270987) (lf 1022399588180606988) (lf 13624270987) (lf 13624270987)) (node (lf 8781505959783715651750) (lf 1044953871544025176) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 1761491) (lf 17114718399)) (node (node (lf 1220629) (lf 124808529707088) (lf 1220629) (lf 1220629)) (lf 1531963) (lf 120960373571738) (lf 3408193)) (node (node (lf 10805829783) (lf 792721504743063564) (lf 10805829783) (lf 10805829783)) (lf 1144019321196232862) (lf 1941675) (lf 102265185058846)) (node (node (lf 15637881001) (lf 1153024868766679062) (lf 15637881001) (lf 15637881001)) (lf 13758980235) (lf 974899) (lf 1966192))) (node (node (node (lf 112161729937549) (lf 1022398488803180558) (lf 112161729937549) (lf 112161729937549)) (node (lf 797232803100295312) (lf 1153022671488221232) (lf 797232803100295312) (lf 797232803100295312)) (lf 121510599237781) (lf 3260681)) (node (node (lf 118208171548823) (lf 1022418281623388198) (lf 118208171548823) (lf 118208171548823)) (lf 855787295844155546) (lf 2089119) (lf 3244369)) (node (node (lf 10805821584) (lf 7969669057857863204878) (lf 10805821584) (lf 10805821584)) (lf 5704884293) (lf 8389500973) (lf 139649520484396)) (node (node (lf 26941055131661) (lf 1153024869035114522) (lf 26941055131661) (lf 26941055131661)) (lf 130306155323589) (lf 8389566517) (lf 9297942734051098345516)))) (node (node (node (node (lf 1204363) (lf 126455917625396) (lf 1204363) (lf 1204363)) (node (lf 8707709976289488486564) (lf 140749300826160) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 16040730831) (lf 1007675)) (node (node (lf 3288473613) (lf 1022420479438716948) (lf 3288473613) (lf 3288473613)) (node (lf 103915996995749) (lf 1153042463503122492) (lf 103915996995749) (lf 103915996995749)) (lf 14564384919) (lf 3211543)) (node (node (lf 12416458905) (lf 1022438074040942648) (lf 12416458905) (lf 12416458905)) (lf 1135011022429913260) (lf 13208400242012120989734) (lf 3457387)) (node (node (lf 6912598055) (lf 738678309751390228) (lf 6912598055) (lf 6912598055)) (lf 1035945575462789314) (lf 16175194319) (lf 139650460008506))) (node (node (node (lf 1646761) (lf 117661971955796) (lf 1646761) (lf 1646761)) (node (lf 105015240155303) (lf 936856485370658884) (lf 105015240155303) (lf 105015240155303)) (lf 132505178595473) (lf 1139544861982818492)) (node (node (lf 1812111379) (lf 124805308432410) (lf 1812111379) (lf 1812111379)) (lf 3825524759) (lf 119311441764505) (lf 3391789)) (node (node (lf 17044242358287) (lf 1022435876628267088) (lf 17044242358287) (lf 17044242358287)) (lf 69823216705583) (lf 128108541313192) (lf 3391869)) (node (node (lf 3825606697) (lf 828750302433181718) (lf 3825606697) (lf 3825606697)) (lf 14564270279) (lf 141303419314385) (lf 1736788))) (node (node (node (lf 1155085) (lf 1022408384273760268) (lf 1155085) (lf 1155085)) (node (lf 8781505959233624260750) (lf 140753058922600) (lf 8781505959233624260750) (lf 8781505959233624260750)) (lf 1728659) (lf 17249059068)) (node (node (lf 1243039680132481045) (lf 17181728928) (lf 1243039680132481045) (lf 1243039680132481045)) (lf 94905178124558541550600218) (lf 8389369933) (lf 3342661)) (node (node (lf 87421577519247) (lf 936836692819181580) (lf 87421577519247) (lf 87421577519247)) (lf 4094107697) (lf 1859787) (lf 1294366)) (node (node (lf 3959808043) (lf 1153035863883120662) (lf 3959808043) (lf 3959808043)) (lf 1663171) (lf 2007251) (lf 139654889193596))) (node (node (node (lf 43433863667727) (lf 1022408384407977998) (lf 43433863667727) (lf 43433863667727)) (node (lf 1080961228892078224) (lf 1153030368069730352) (lf 1080961228892078224) (lf 1080961228892078224)) (lf 121510330671253) (lf 3195149)) (node (node (lf 117658348617879) (lf 1022435873809694758) (lf 117658348617879) (lf 117658348617879)) (lf 4094124085) (lf 17114456223) (lf 3178841)) (node (node (lf 2617548835) (lf 792721504877281294) (lf 2617548835) (lf 2617548835)) (lf 954875284611965122) (lf 16175177901) (lf 1425454)) (node (node (lf 33538124849165) (lf 828752502127525924) (lf 33538124849165) (lf 33538124849165)) (lf 130306960629957) (lf 16980549845) (lf 117659287601196)))) (node (node (node (node (lf 1597587) (lf 116560715481146) (lf 1597587) (lf 1597587)) (node (lf 8707709976289488437388) (lf 972878685319921720) (lf 8707709976289488437388) (lf 8707709976289488437388)) (lf 16040714439) (lf 14020088513050675216444)) (node (node (lf 10805715087) (lf 1044959918052671508) (lf 10805715087) (lf 10805715087)) (node (lf 103916265447573) (lf 1153042464039993412) (lf 103916265447573) (lf 103916265447573)) (lf 14430134423) (lf 3162395)) (node (node (lf 10404224882845061103626) (lf 1044959920737026108) (lf 10404224882845061103626) (lf 10404224882845061103626)) (lf 4228341807) (lf 135805324288167) (lf 3457393)) (node (node (lf 1035923583082487970) (lf 855771900063236116) (lf 1035923583082487970) (lf 1035923583082487970)) (lf 4899528773) (lf 16040911023) (lf 131955086458956))) (node (node (node (lf 1812045835) (lf 138552693194836) (lf 1812045835) (lf 1812045835)) (node (lf 131404458762415) (lf 936857584882286662) (lf 131404458762415) (lf 131404458762415)) (lf 1080978823360118928) (lf 1720444884832141374)) (node (node (lf 12013707411) (lf 124805576917028) (lf 12013707411) (lf 12013707411)) (lf 466997) (lf 977398781112287384) (lf 3359035)) (node (node (lf 1288063580369010710) (lf 1022438076188426328) (lf 1288063580369010710) (lf 1288063580369010710)) (lf 8523341855) (lf 1007725) (lf 3359103)) (node (node (lf 11879653543) (lf 972865490509299734) (lf 11879653543) (lf 11879653543)) (lf 15638012101) (lf 9445818464107210014928) (lf 131955757547606))) (node (node (node (lf 1207006484530044938) (lf 1022421578413490188) (lf 1207006484530044938) (lf 1207006484530044938)) (node (lf 7583703087) (lf 8560081975002093977638) (lf 7583703087) (lf 7583703087)) (lf 64327403610181) (lf 3195139)) (node (node (lf 98966248267922) (lf 1022420480512458788) (lf 98966248267922) (lf 98966248267922)) (lf 103916399648939) (lf 16980353229) (lf 3260743)) (node (node (lf 12819095707) (lf 1153018271025725452) (lf 12819095707) (lf 12819095707)) (lf 1597507) (lf 925805) (lf 112161729380396)) (node (node (lf 11611234443) (lf 855771900465889306) (lf 11611234443) (lf 11611234443)) (lf 44535388872717) (lf 2023603) (lf 9371783745845017919518))) (node (node (node (lf 9961593105864873607183) (lf 1022424877082640398) (lf 9961593105864873607183) (lf 9961593105864873607183)) (node (lf 483379) (lf 1153049059767681072) (lf 483379) (lf 483379)) (lf 9003002018649834406036) (lf 3162383)) (node (node (lf 3825410071) (lf 1022424879364341808) (lf 3825410071) (lf 3825410071)) (lf 68723570860085) (lf 193520221225040) (lf 3342681)) (node (node (lf 11476983971) (lf 936836692953399310) (lf 11476983971) (lf 11476983971)) (lf 116561924391109) (lf 7584211047) (lf 116560312827956)) (node (node (lf 97318390292621) (lf 140748495519780) (lf 97318390292621) (lf 97318390292621)) (lf 8117504253868195217548) (lf 2023543) (lf 7527109347266800336942)))) (node (node (node (node (lf 335889) (lf 117661435084876) (lf 335889) (lf 335889)) (node (lf 34637904994343) (lf 972880884343177276) (lf 34637904994343) (lf 34637904994343)) (lf 1712209) (lf 141304224653501)) (node (node (lf 11879456909) (lf 1022407285433204758) (lf 11879456909) (lf 11879456909)) (node (lf 6936804533563976614036) (lf 1153042464845299792) (lf 6936804533563976614036) (lf 6936804533563976614036)) (lf 9076770979996205891734) (lf 3359007)) (node (node (lf 10671579283) (lf 1022425980218163268) (lf 10671579283) (lf 10671579283)) (lf 516127) (lf 9076870067985174806694) (lf 3424627)) (node (node (lf 1384489) (lf 140748226986004) (lf 1384489) (lf 1384489)) (lf 5436416069) (lf 62129454063665) (lf 116562057658446))) (node (node (node (lf 11476770955) (lf 139652339056726) (lf 11476770955) (lf 11476770955)) (node (lf 105015105872015) (lf 990906277968969808) (lf 105015105872015) (lf 105015105872015)) (lf 14430150867) (lf 17249067247)) (node (node (lf 14161207443) (lf 124807187529788) (lf 14161207443) (lf 14161207443)) (lf 12416614552) (lf 1810635) (lf 3506491)) (node (node (lf 105014166282395) (lf 140752723869788) (lf 105014166282395) (lf 105014166282395)) (lf 105015844126878) (lf 13355992209000642461738) (lf 3473791)) (node (node (lf 12416524453) (lf 1153012774138593302) (lf 12416524453) (lf 12416524453)) (lf 5302231115) (lf 9445818464106941382832) (lf 131956831289446))) (node (node (node (lf 94567664820362) (lf 1022435872064864268) (lf 94567664820362) (lf 94567664820362)) (node (lf 97318524526737) (lf 1153024869840420902) (lf 97318524526737) (lf 97318524526737)) (lf 119311307530437) (lf 3547567)) (node (node (lf 1237015) (lf 1022438072698765348) (lf 1237015) (lf 1237015)) (lf 105015911276699) (lf 2089175) (lf 3359055)) (node (node (lf 7010483411371519295630) (lf 1153029266142167052) (lf 7010483411371519295630) (lf 7010483411371519295630)) (lf 14161600707) (lf 1024109) (lf 126455380754476)) (node (node (lf 12550758563) (lf 140748227035162) (lf 12550758563) (lf 12550758563)) (lf 100344827939109294114947084) (lf 1108019663920054450) (lf 117658348077086))) (node (node (node (lf 927828394321764490) (lf 1022438071222370318) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 12550824099) (lf 1153035866164822072) (lf 12550824099) (lf 12550824099)) (lf 1761367) (lf 3293455)) (node (node (lf 5973155865) (lf 1022438073504071728) (lf 5973155865) (lf 5973155865)) (lf 68723570810925) (lf 1892579) (lf 3473761)) (node (node (lf 3557138469) (lf 1153012773601722382) (lf 3557138469) (lf 3557138469)) (lf 12027736546106405347394) (lf 8523735143) (lf 1474612)) (node (node (lf 97318390243469) (lf 972868789715271718) (lf 97318390243469) (lf 97318390243469)) (lf 8707854109071898083468) (lf 7986798679) (lf 112161863598126))))) (node (node (node (node (node (lf 286739) (lf 113261777895476) (lf 286739) (lf 286739)) (node (lf 103915460010125) (lf 972874287273410608) (lf 103915460010125) (lf 103915460010125)) (lf 114912858300559) (lf 139654554501334)) (node (node (lf 1140973581) (lf 1022408384810631188) (lf 1140973581) (lf 1140973581)) (node (lf 31339638464533) (lf 1153035866433257532) (lf 31339638464533) (lf 31339638464533)) (lf 14564384979) (lf 3277077)) (node (node (lf 10805780629) (lf 1022424879901212728) (lf 10805780629) (lf 10805780629)) (lf 103916332548268) (lf 1892455) (lf 3424615)) (node (node (lf 98967322140834) (lf 1153025967741452302) (lf 98967322140834) (lf 98967322140834)) (lf 127008023109831) (lf 7449731119) (lf 116560715481146))) (node (node (node (lf 1646737) (lf 9371981930616901648462) (lf 1646737) (lf 1646737)) (node (lf 97318524510375) (lf 972881983854805054) (lf 97318524510375) (lf 97318524510375)) (lf 101553901283135817486237712) (lf 1153060609204256956)) (node (node (lf 7674638256168252850316) (lf 1022431474689376278) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 9002857885867424645268) (lf 5973385241) (lf 3211559)) (node (node (lf 12550627467) (lf 140752723673156) (lf 12550627467) (lf 12550627467)) (lf 4228341807) (lf 131957033582792) (lf 3187075)) (node (node (lf 3288670245) (lf 720660612841160726) (lf 3288670245) (lf 3288670245)) (lf 7047159881) (lf 132507057856721) (lf 117661971955796))) (node (node (node (lf 11476885643) (lf 1022401787203895308) (lf 11476885643) (lf 11476885643)) (node (lf 8781442908838841073806) (lf 140751985180760) (lf 8781442908838841073806) (lf 8781442908838841073806)) (lf 14430134467) (lf 1153061708850118846)) (node (node (lf 1243022086067363858) (lf 124809066578008) (lf 1243022086067363858) (lf 1243022086067363858)) (lf 34638710399003) (lf 1810525) (lf 3522881)) (node (node (lf 105014166282383) (lf 846764700271607820) (lf 105014166282383) (lf 105014166282383)) (lf 4228358201) (lf 1958115) (lf 112160789856286)) (node (node (lf 1400875) (lf 7969849206241004863510) (lf 1400875) (lf 1400875)) (lf 13893198019) (lf 13651140118578578735154) (lf 139654083887216))) (node (node (node (lf 1171471) (lf 1022399588314824718) (lf 1171471) (lf 1171471)) (node (lf 1080961229026328744) (lf 1153024870511509552) (lf 1080961229026328744) (lf 1080961229026328744)) (lf 134704738771141) (lf 3293449)) (node (node (lf 86871620378770) (lf 1022421580158320678) (lf 86871620378770) (lf 86871620378770)) (lf 846779546229620890) (lf 17114521807) (lf 3424599)) (node (node (lf 88521290481808) (lf 720660612304289806) (lf 88521290481808) (lf 88521290481808)) (lf 11953868503918762827842) (lf 7315497005) (lf 113261375242286)) (node (node (lf 33538393350181) (lf 7969849208440028119066) (lf 33538393350181) (lf 33538393350181)) (lf 114912724033677) (lf 958549) (lf 7822230229749414133804)))) (node (node (node (node (lf 1335435) (lf 7600977394952135344186) (lf 1335435) (lf 1335435)) (node (lf 8707655931444491223180) (lf 846777895753318456) (lf 8707655931444491223180) (lf 8707655931444491223180)) (lf 14027448463) (lf 2072701)) (node (node (lf 5435957261) (lf 1022424877485293588) (lf 5435957261) (lf 5435957261)) (node (lf 103915996995733) (lf 1153049060572987452) (lf 103915996995733) (lf 103915996995733)) (lf 119311441649815) (lf 3227927)) (node (node (lf 14563942553) (lf 1044959920468590648) (lf 14563942553) (lf 14563942553)) (lf 138551150149804) (lf 131407277777095) (lf 3285391)) (node (node (lf 10847144907794660253730) (lf 792721505279934484) (lf 10847144907794660253730) (lf 10847144907794660253730)) (lf 1035945575865450695) (lf 16175194287) (lf 116561923440716))) (node (node (node (lf 109962438312080) (lf 9371909876321398472788) (lf 109962438312080) (lf 109962438312080)) (node (lf 97318524477583) (lf 972885282389688388) (lf 97318524477583) (lf 97318524477583)) (lf 132505178579089) (lf 2089087)) (node (node (lf 1812127763) (lf 1022408385213284378) (lf 1812127763) (lf 1812127763)) (lf 4228177943) (lf 119311374647496) (lf 3457327)) (node (node (lf 34636696870935) (lf 1022438075651555408) (lf 34636696870935) (lf 34636696870935)) (lf 69823216705567) (lf 1080992019110232232) (lf 3416479)) (node (node (lf 7046832169) (lf 846764700942696470) (lf 7046832169) (lf 7046832169)) (lf 15638012103) (lf 141303419314353) (lf 138552693194836))) (node (node (node (lf 1206988890464952330) (lf 1022413881831981068) (lf 1206988890464952330) (lf 1206988890464952330)) (node (lf 1450033) (lf 1153018272636338212) (lf 1450033) (lf 1450033)) (lf 1744981) (lf 141304291885296)) (node (node (lf 117108257235091) (lf 1022408385884373028) (lf 117108257235091) (lf 117108257235091)) (lf 94905178115550791936065562) (lf 68725718556749) (lf 3162439)) (node (node (lf 10671579287) (lf 972865489838211084) (lf 10671579287) (lf 10671579287)) (lf 1441185969646010416) (lf 1859755) (lf 139648580960286)) (node (node (lf 11745468587) (lf 1153049058022850582) (lf 11745468587) (lf 11745468587)) (lf 1663115) (lf 2007219) (lf 9297942726354516951070))) (node (node (node (lf 9961448981879765196810) (lf 1022413881966198798) (lf 9961448981879765196810) (lf 9961448981879765196810)) (node (lf 1466419) (lf 1153035865627951152) (lf 1466419) (lf 1466419)) (lf 134705007206549) (lf 3244301)) (node (node (lf 117658348609682) (lf 1044959919260631078) (lf 117658348609682) (lf 117658348609682)) (lf 4094124077) (lf 139652339712158) (lf 3211609)) (node (node (lf 11208532131) (lf 828750301896310798) (lf 11208532131) (lf 11208532131)) (lf 112163609419970) (lf 16980484301) (lf 102266661453876)) (node (node (lf 90673421238059478307651620) (lf 846766900637040676) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 121509793800333) (lf 16980549813) (lf 126455380754476)))) (node (node (node (node (lf 1597603) (lf 117660227125306) (lf 1597603) (lf 1597603)) (node (lf 1433647) (lf 140749837697080) (lf 1433647) (lf 1433647)) (lf 13893165199) (lf 14020088513050138345532)) (node (node (lf 11879456911) (lf 140752723279892) (lf 11879456911) (lf 11879456911)) (node (lf 101716973625493) (lf 1153035867104346182) (lf 101716973625493) (lf 101716973625493)) (lf 16577650887) (lf 3195163)) (node (node (lf 1270031589404983306) (lf 1022424880303865918) (lf 1270031589404983306) (lf 1270031589404983306)) (lf 4228341791) (lf 128108608413863) (lf 3482023)) (node (node (lf 126455112851618) (lf 936836693356052500) (lf 126455112851618) (lf 126455112851618)) (lf 5436416071) (lf 17114718383) (lf 1671244))) (node (node (node (lf 1812062219) (lf 139652204838996) (lf 1812062219) (lf 1812062219)) (node (lf 131403519221903) (lf 1044943975939375174) (lf 131403519221903) (lf 131403519221903)) (lf 1080978823360086160) (lf 1720444884832075838)) (node (node (lf 14161191059) (lf 124805711134758) (lf 14161191059) (lf 14161191059)) (lf 466985) (lf 119311374549144) (lf 3391803)) (node (node (lf 1288063580369010702) (lf 1044959922616074328) (lf 1288063580369010702) (lf 1288063580369010702)) (lf 105015911243935) (lf 892971) (lf 3383707)) (node (node (lf 12416524455) (lf 990879889018814486) (lf 12416524455) (lf 12416524455)) (lf 14564335817) (lf 9445818464107210014896) (lf 1753174))) (node (node (node (lf 1207006484530069517) (lf 1022424876948422668) (lf 1207006484530069517) (lf 1207006484530069517)) (node (lf 7583703085) (lf 1153018272770555942) (lf 7583703085) (lf 7583703085)) (lf 48933972254741) (lf 3326211)) (node (node (lf 116558434312338) (lf 1022424878559035428) (lf 116558434312338) (lf 116558434312338)) (lf 103916399648923) (lf 139103053717709) (lf 3342663)) (node (node (lf 10671546511) (lf 7674674273965792755724) (lf 10671546511) (lf 10671546511)) (lf 4765294659) (lf 8389533805) (lf 113261241024556)) (node (node (lf 11745452195) (lf 936836693758705690) (lf 11745452195) (lf 11745452195)) (lf 51132727140365) (lf 1859795) (lf 7600977379558972555294))) (node (node (node (lf 9961593105864873598986) (lf 1022425976594284558) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 12550840499) (lf 1153024871048380472) (lf 12550840499) (lf 12550840499)) (lf 9002984002601856041108) (lf 3211535)) (node (node (lf 5972893719) (lf 1022425978875985968) (lf 5972893719) (lf 5972893719)) (lf 4094074925) (lf 23623073880) (lf 3318163)) (node (node (lf 12013854883) (lf 972865489972428814) (lf 12013854883) (lf 12013854883)) (lf 1630279) (lf 8523751535) (lf 117659824472116)) (node (node (lf 95119232770189) (lf 792724804620124198) (lf 95119232770189) (lf 95119232770189)) (lf 8707800064226900869260) (lf 8523800679) (lf 9297996778346138517550)))) (node (node (node (node (lf 598033) (lf 126457528238156) (lf 598033) (lf 598033)) (node (lf 26941189316623) (lf 990895282852692028) (lf 26941189316623) (lf 26941189316623)) (lf 5436465229) (lf 141304224522429)) (node (node (lf 14026940557) (lf 1022413882503069718) (lf 14026940557) (lf 14026940557)) (node (lf 9002857885867424759972) (lf 1153049061915164752) (lf 9002857885867424759972) (lf 9002857885867424759972)) (lf 1777753) (lf 3490079)) (node (node (lf 102815008776331) (lf 1022431477776384068) (lf 102815008776331) (lf 102815008776331)) (lf 1040447) (lf 1908841) (lf 3506547)) (node (node (lf 2751782949) (lf 1153018271562596372) (lf 2751782949) (lf 2751782949)) (lf 5973286981) (lf 13577312605488510992464) (lf 131955220676686))) (node (node (node (lf 13624254603) (lf 138554572243056) (lf 13624254603) (lf 13624254603)) (node (lf 131403384938639) (lf 1044949473497514064) (lf 131403384938639) (lf 131403384938639)) (lf 1745107) (lf 141304358887615)) (node (node (lf 12013756563) (lf 124807321747518) (lf 12013756563) (lf 12013756563)) (lf 101716906541208) (lf 1810587) (lf 3522875)) (node (node (lf 10805829787) (lf 140753059471464) (lf 10805829787) (lf 10805829787)) (lf 139650796044446) (lf 1958125) (lf 3506559)) (node (node (lf 15637749925) (lf 1153018271696814102) (lf 15637749925) (lf 15637749925)) (lf 13893214411) (lf 9445818463007429755056) (lf 1884262))) (node (node (node (lf 112159850864778) (lf 1022438071088152588) (lf 112159850864778) (lf 112159850864778)) (node (lf 132503030849709) (lf 1153025969352065062) (lf 132503030849709) (lf 132503030849709)) (lf 119311307530389) (lf 3383707)) (node (node (lf 47830836387863) (lf 1044959919126413348) (lf 47830836387863) (lf 47830836387863)) (lf 105015911211163) (lf 1761439) (lf 3408207)) (node (node (lf 88521290481808) (lf 1153035863212032012) (lf 88521290481808) (lf 88521290481808)) (lf 14161633475) (lf 893005) (lf 131952938975276)) (node (node (lf 12550758539) (lf 1153018271965249562) (lf 12550758539) (lf 12550758539)) (lf 121510062301387) (lf 2007157) (lf 126454441230366))) (node (node (node (lf 927837190414786698) (lf 1044959917650018318) (lf 927837190414786698) (lf 927837190414786698)) (node (lf 12550824083) (lf 1153025970828460092) (lf 12550824083) (lf 12550824083)) (lf 48934106488855) (lf 3326223)) (node (node (lf 10268893333) (lf 1044959919931719728) (lf 10268893333) (lf 10268893333)) (lf 103916399665325) (lf 1859779) (lf 3490145)) (node (node (lf 10773132750418941878306) (lf 1153018271159943182) (lf 10773132750418941878306) (lf 10773132750418941878306)) (lf 12027736550504451858498) (lf 7449927759) (lf 138550545711156)) (node (node (lf 130304007577765) (lf 828759099197292592) (lf 130304007577765) (lf 130304007577765)) (lf 1695823) (lf 974935) (lf 9298239972726016966702))))))
set_option maxRecDepth 524288 in
private def p21404 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2a35fc6bf0d921d045914b4d8c162d32164c60d05910b2e30682ca859f183416746118c12184230bc6090c2d2d5e2b58b56971f073c5c74231836a08c2586c09d16192cae2c18b2a960f06cc5834239808e08e2575c1b915d52b760e28adc95871354561436189fe0d8228ec4fd0a39146e27e851a8a3313f428c42fd8c120bf25e1c07b00861ffe02285528fe3008406386830cc11f963f8825504ae1f923f8c7ff04a61fc25e0c38d09fe0d742ee4bbf8bba030c5dd4bbd8a9e077c0ee85dd0893111c22480189777153c2a6804b1659101e04c84071773011403e45618ac205f40f74bb78a02153c0c3820e880b0ef420f8404930f261c10f8a5e976b043c0b44b73944625cc2008a2496af163421485ba8e6b18245ab472d96e61cb235ac6090e69197e32f86b4976717842ae86138c12184a5d8ca5113420a1c53b46158c12185255bc1cd156d2c4e0f985528e6b184c58987348dc71c5c3714b5796ae1ad25d7c1cb05de2df25d6c54b0b752eae0cf88ee97472e8c0104ba980422e8c02b4ba78b16191a5d2c4c915951c1638b87048cc71c8c33180208dcb1b940104b9780422e5c0bf422d845a0652345c7270d152e760868b9c8e371cbc38d85c68d071ca43414ba38cda19825d0c0ab01c52e7e08280e68d671c94359471d8e4a1c742e346f18e461bc233ac7270ce919b6394866c973b02840174b9b814600ba5ccc66d0e521a325cbc6a10cc11b9633187230dc92e5614082b897272ab41a74b91822200ba5c7c25f08f7163c124447388e6173423d4b8d96da13142a9844d089607540e8801897170d741ac84709713028c0b3802b086d2e1e13f827d07892cf62cb8b3c970b18042c886469707183419586fe962b134c58a46e78142059a355c7250dcd14f62bc84210a7a1aac2014b818d921afa384c7170e112c5e306832b162d1cd639a86b50c67182c31985c505912dfe39b87350c612df63068313162d2dee052843916f300b41364b77827e058a5bacb2d0aa52dce39786fa96630ce42cb855309860f3c1e68b3105d11b7639b86dc96e317dc2be863096df025c03e4b3184fa2cc25b6c54d0bae1312285c3790a152dae2e7827d08e22da61b4801896cf14a45b2c1c105852d8e1da802e96c30f0c21f84d109892a9e38582e7154e09f459c4aa58ad2194234ac7270d29199633280208e1715440ee81df15491aae385872f0dbd197e32f86aa96bf15ac2da4b5d8aee18c2386c70d0a792d6e2b685938792164a32cc6590e592d6621085a096af197c395861296ab07642a946378c1618da5a9c1df024e0b9a5a8c027169f00ac0b04b4d8b0618da5a5c6090aca0bec129861706a61cb439786c49693163457e46ff8bf618d232dc65b0dfd2d1e05c80ee968b15dc5a1c5fb0c6112ce09182e6895f17b423a44438942120a220c4af005612ca134c44108860062133c269004a099a5a0c56d061d0cce2c2860b0bf60ccc31945938b1a154a1e5c3cb078e00621c3c4fd0b260e1c302851c967f0efc5924b3d8672191a59dc4fd0a02065259cc27f166b0f3c59a4b378092049459ac3cd00310f161e283c100312cce2ee835f80920d7c0608018966309fc00c4b2f8e0e1cea596c4ff0a020062595c5f90c611b6e38b86da9653047c00c4b2795561c42592c57315f92c8e30586329643095c2d04b1f96261cd258ec34d05611c1e39287069637073411242bd857a14f258cc3790a192c5e13a82c8890310ec24046318c1618c258ac5ed0c491b6639a87370db12c4e39b872a8d5f1c5c3574b11832616540cb46658e1e1992288c359071508c6288823103290a9e0d9816f030d0a7614e85cf054d2c3e0508168961b080402e40b7816e02d42ee4b0b84ee0b82243c4870916177251dcb0b148a0e9451d4b0b874e0e8c51f4b09821200ba575c517075e2baa583c16f03092c1627f836e960706d40d9820c8823230c1cb88c486b710441ad8388847308e416f817503c12c065518aff071e0e34204835907e52bfe1d483ab07e52a8e2088aa295fb074c2a94ae5839e2b924f5c1a1034e27aa57dc1b7005d2be605980d495ef04a416f8af58986154a579c0b315e3042406a4aef839e15cc576c3c30aa52bae0cb801707192ba624b84930bb92b9e1d58409086d2b962ca824695c729342ce8a4095c319045064adf89fa18042ee4add877216b429746a18e521a8256cc1b315b12b6e086816695b305bc0cb46cf8e4e1b3a56bc06d026d2b561dc802e8e331cac32f87190b8d2b4e29b85c705921c7439286b895a3008c2584acf823a048400c44358e6e1ad2218c431004e10d255ac41f09f117a62f4856115692b3613b82a4959712842794ac98a8a18b2563c68f0e4619e2562c3c309892b0e2b783c30c5a1b1e2e684c48cbb19743634ac195561be255fc0e102692ae625f82e685fb17942b282fd0c252ace21f84c48d6f182c55c865f0e562acc35b86590e7218d431b85c10a66184a559c2cb0b862aca55ec73915771cbc35b4ab98c161ad439a82cb0b8a18d255bc27305912ad60be850495670b3429b8612857b1cbc38542bb857a00a415d4ab184fa065a557c2530b0a0c8c1a78633155b1b0c555c7370e692aa62f6862c954f13142ed82e6954b13142258165889a00620b1c16300460592551c35b072114a6011802904d9149e293802d0a51) (ReplayFast.packedGroup 6 0x39c26f80ea8ff7109421187fa8e2b2d8426887149a4f15cc109471584ee176c2e7871506d211e4692c10b15f12dd60518b749a47026c1fc4d218b5616942a94d1f81422ed261cc4fd0c0a30e268ec47707de11d268dc569060230ca61cc43d187116fe5f286308b7b16fc29f85bc9a3326bc50c813312e1345e2ed84bb09821c2c1744cad8cb232b23b4c4dd0ed1345608180ec959b06045664d1389822a9a688c3bd0805343e2b784d50c59343626b8aa89a17134c5544d0983760992683cb230a720b220f7c25703dd341630285189a0706fc0c54d01876a0dd267fc3b506dd33f61bc8b2b0e7a1b8c2014cfb89c210c267cc1cb059133de0e282c099eb0f0c679c3cd06dd0cd619a8abe99e3175414f4acd84ee2b3414f810901ad33be087873699db0b9c09183428feb0cac3fa4ceb8bca0bd43094b27964e18c2674c2f10c2d339e22285dc99cb132c2f1861099c704b46474ce1850e05fa66fc0bd0176177265dc0390126017402f8c8700f619fe1df859919750ff6358867e87eb0ff42a183f499bb09f40ee82e699730e541ab80c919720d9a66dc10701ad3366284818e857f06dc15f4cd78cae335634180c88d531ac434942598cc21aa412c4cd386ce1b04339452f8a5e334601484b6999f008c25b4ccd87d210e2665c09f086d33260868168998f0ebc1c74cc58b92174c23a4cc3821e32dc660c02702d132fe29f854907f132f63f584a10fd932ee2b98c2c99731b043444cb7821e12da34ac0ad0d2932d60168025086d2e7e05c8b9e84d702841358cb3805205a2658c09b176932be1cd8662995b155c2f282f90c2532ae2b885ef0c5932a61f083eb0aa5329e0d480f50cc9117622e84670bb932961e183f8994702fc2ee4ca1815603220b9c173030d327e14880d4993b06cc0c94c9b88d2035a64cc0c70002013a64bc0b301ad325605680c89927102424c8388992300ec02f4c8f806601c40288c8d8cda19da645c0c7189a038a644c46501ad045e057811701c61a3c34c4695806a013c08b86950cd5321e01c809300f918ce30686f50d761cf43194c859646320e55e82c8990306ec0c34c7f837a061230ac5e3099618522e2c5c5059131f60848295058531ee01b807098f304241524c7788a6032263ac02b005a0b02637c02518dd31ce08182c098e3030c00c4c6f80460b02636c02b05811c5e1d4871698d705b40bf4c6983fa0612633c8950512237a632c2ed05ee1d4a631c63718c32b0427c4c5f84ee317617386e505c5316e2b286169697074c62a8b4a98b3042c06d4c5783a60b9262ac5cf05cd1c8e391824898a7026c0324c51820203b2627c09501013136341868c9897024c0324c498b0a2c8a4b9c12d12e530fe18e8c3e988f06ac33244f7894213da282c55f0a0931163388686988709cc17682ca9883076417446f38cca1bca61fc0e10bfe09c2379c6f3095130f620f8a40969715c41818626902702e407442b386422d2a138c2b504e20aca408c813083e204261dc5710c4d30e62f885dc986f0eec2984c35866a1bda619c5ef0c4d30c60e78210985f073c1244c2d839e154a282c3650a0930ae16b85dc98530f2c2a94c2780b60842612c4fd184718142ee4c218072006260fc0ff01cd307613b82e29837077c1724c1981de2d1c05d82e28ccf00b401484b88b0f01b42c384048907199c241444381c217fc21d8442982f15441084c15820a03b25bac09b07ed2cce012802902c118fe093812505be2dd231dc63f0c762ccc57e4c13804e059a608c36f08e50d3e129834e981f04341604c0d804610e2605c2770541302608080e6980f008c25c4c05860218b2601c5990aa53006169833e8e2b10fc5b084d1024e1c525ffc2770bb92ff62f184a10c2a1cb427b46e583b20d0a213c6e5084d2fee2ae85e10c212fe6021808297ef074c5854bf5830208325f9c5e30bf2128437d84f697e30c945a64bef8aca0bec3094bed957a18d237dc6fb0df2196455586110a6618c25f5c16314552fa628f83770a312f9e21f847097cb2c7c30946eb86b20e22333c6eb0ccd2f8e2c886010a3a14645f0c1b90a612f7e21e847097bb06e40c94bdb86ce1b040104bd9887e0dac26884709473291c51c847f13752f5e020807a97ab06f41604bd3822212e25e8c1c50a552f3e124824b03ae065a5e6c1d905c12f2e0208082979302dc06a4bc78caa19da5e2c56f0c492e760208b6e96d7010403e4b31899a2bde2b1861095a715bc26a8624959702640404ab78ade189a557c56f09ae189239bc0a302c11cbe24484b68e53132c565472789ae0dc2392c0b901cd1c8e04a802e8e43070c297471f812e020238bc35907191c5613f8b6a8e1f055457b470d83b22cc229ec3bd0a7914d629a8ad28e07182c557450b8bfa142a380c60d156d1bfe0e08b9c8573040c15c46f78c161bfa166c60d059918d630586348d5b1cbc356469d8e6e1a72351c70f0d4519c638786708cf71c3c33d46d58e1e1b52365c7230d951a3e391868e8d0b1c8c34246d38e461b4a375c7010dd51a7e380869e8deb1c5c38646d78e2e1c52366c7250e051b0636086cc8d931b0437a46b18d821b5a354c6f70d611a9637b86a88cab1ca432a46978e521a5a334c7270d49171e39085c68ccf1c7c2e340218cd20082330c6670041195e33080208017195c00546558caa)) (q (ReplayFast.packedGroup 6 0x240c144888a9903084c48d8210976f16744624bab910603ec4634ba3850a03e4063481f8a42207a498cdaf124a0e7449849379b622eac46f48db851231aa2bec5af0a4d09ae049803900f508b601a804e83fb07f42b885cb0afa08b43168dab0a9e176413585f70542246c109809d176a236a48dc501190117de0858465097109ae27f85710b9615f4316822d04d607f42a785d90a02009c015802d0bee246c108820d00be061c0068c890541246e1db802d0a02203446d8c691b51236e45e88bb0bb2172c14f88b505061df22fbc22d077600b427f85710b9615f4316826b03fa176428085f70542061c4068839918220c645a8503119520360158cc08bef13fc2b885cb0afa18b4116826b0a9a0edc1fb8627075a0eec016802b004e07f42a385d909fa14042fb829f18d216e440688f31216243c484859d0f7a065c6c8480d89fa14046bf819702d222fc15488b68e4f0244044887884d70ecc393422d83fa15c42e5857d0c5a17442eb84fd0a0213fc0f1826b11b61c9c013802b005a0e4c1d883b50752246c116880d06e60f441f78169118e232c45b88c3174614243f98831093a128441c480d89fe1c9c1d483b5005a00ac01385d909fa14042e5846d02d20a8445d88cb116e230c0c388850a12203248dc4ff0ae2172c2be862d04d61c9c015802703fa246c0b488ba8e4f1c9c1b7491b8ae215f42e5862d03fa09ac46d854f0bb2140449b8213123606ec1508186923713fc2368371004e246a49bc57d0ae2172c31681fd04d6236c04e83ef160a246e0158169117a0d1c45f48db8a9e176428084ff0b96084410683ef1b4a2c14150802d030d1ff648d82a911dd1fce07f80b101ad09ae2b885cb0afa18b426981fd0ae2172c2be86271b561fcc13588c7118217642e587fd0542355c446c0a1110f041c0b447fd8a021ff413588bb117a0a141418883116a36cc0c3426b8a8e153c13581630ca2096c19d8d811067052412647fd90661ff45db8cb28ffb20cc6c98501030e1ff2419c4fd0a4e354446547fd89fa149c6a8889508ae20ca3f9cdab03fa15c42e5857d0c4e176427e85010b5e09842d9826304be06543fe81690202041c15081870fe6353448747f38bb2172c15088850fe6236c49b850312411fce3f988e9055a2292442c887111a0a0c4424887850a0a1c46a47f389fa202440687f308ae063444347fd8a0213f40ca854d1182232c46288b71b7231a442483f707aa207c0c687fc9b73140c45a4dab83fa15c42be854f042236ac6368db7820e36d604d81689b6700a40c180da9b5715c42a7857d041a07f42e585d90a020a840c38025005205a4636c8bb117a0d3445c41fd83fa2c0e27e81c518da14b20fec5710a9e15f427e8501160607f26d3c3e900bd07f62b8854f0afa172c31686271b4e36ac6cd8547116e07f42d983e9013e22e402f803910d2091c10f876c83fb15c42a7857d0b96369c6d58d9b0a8e17642dc81c103fa31e615d8c79058136c60d581a5119d36be1d283a1123d2e5e0b68b969b5715c42e5857d0c4e153c6d38d9b0a9a08442d98dab07ee36a26d5c5010ae215f42a78213037a13f42e5862d0c4e369c6cd821104be06546a382810b660a5c27f81e31b560f4426b837107260ecc5d1c8cb1092220c46288b7118e023c02b81a501f62e8a6d5c4ff160a0dcc1c983b3089e232c4248883118a22dc463808f034a03ec6d586569b5b198c32b866f19331a0c64c4dab8d0603326d4c849118a23041ea87969b4f04340b480a1013608426d2c46d07de0dca6d1c2971a8d36860848d9f83820b026cec03900fd2c0e58181969b3735744654d6d8b3a35b26cccd9911fe06844774d99835e06944714d71875a35c26cbc02b005a0b0a6cac1010286057a6c9c10701b5364628488e49b1f02cc06c4d8d810e199269ac0ff1a69362e27e81c50a5a00ac1614d478a02351a6c4c00d00bd361e205838a9b0b17442eb84fd09fe12746c1c4090715360627e8501032d35fe32086509ac723246b188c69afb14046bdc1bf030d35e60df820e9273249c22b89389aef098c2dd4d7589fe11841b84d738a1216743de4d7189fa13fc244838c9adb087c12c457d8afa187c2b88d6709fa35b46b8852d004e00ac6b74d71804a00a46b7c169119935b62a384ff0b6a16dc49f81fb11c2140c4938d6b87c635a61d8836e9acf13f42938d439aba24fa2bec303060a172c2b886251a8619242be4d65855a226a2bec54d0bae13f43e5877d0f1215f43df4d6389e223126b0c54d0bae35042624d438ae20c142808d571a862edc0b48029020e061c3be84fd0a4e35746af483389fa149c4198809106214846afc8df112a0a1c4874d579aae357627e8d5b8f8a356629087be9aaf13f429388ca9aab042406d4d5389fa1eac29087a89aa313f43bd85210ef1353e39c8abb059535364698503120d333604f8ccc9a97044401781c1037a083a6a4c09f0865351e0de81869a8b22ec45a82871105350e5db8cc89a8302cc69fc03b165934f627e802b005214aa5dbc0250142026c5db4d3b804a05a22fbc46518b115f62fb83190afa2c8c39c8abb1886044c2624d39814a10da69bc53f0a8a092269ac0b101a934ce1ac83709a6306dc0cb40eb816203fc0754aaf8bda2aba697c09d00b934b613e81dd05c134ae08380d497bb14745ee85189a53) (q (ReplayFast.packedGroup 6 0x1c6a683cb6d1d4a131238ec58f15dd1c0e17b87028b8f171c38e8b810e76341a5aac58f16a93b065458a8108ae268267cc58f19f13afe1d984b89d7b165c5aa4ebb8b2e2bba569c5ef15a53ab675682e885b30b642a94ea58896113475285528fa715ac21487d29d730ec41ba4eb78a522c3a750c10f02cd2f3673083bb1d410ce619c8bcc9d6b164428c4c2d8ae207f46164a85950a187c54c4eb387660dd22bdc2550af61682758c09517852f4e6cb8bd28e13073c6178709190e05bc107434f86360d3a757c58f06851c666e580628a6b0bc4304831304ea17fc29a87190c253ab60e9830e9d5738c42ee42e585d20b9413b830e9d530a4c18446978aa2083a08ac69702293a9e05680c69d4b076c0eb801881af003406b4ea380563a8601485309d3f14a46cf478185da1e0274ec25706a53a6e17787629d33004400a81288fa70efc1fc47cf9d321f4c18a87ce9d330c5c19087f695db15ac5764e8d8052008c1324b379d1a060459b863e9d2f31bc1324e958ace1bd2749c1c104c93a460e9827705fe0b9a5fbc2ff17ed2d662bc8b5898830ce462049cb86f2272a747cdcb00bd3a36659803b04253a2e04e80649d1314fc2a483f295932b241734e87866e39e2742c5290dcd3a0e50a834b140d0126024803b07f13a061088dd9185d2dbe052826c8e1309145b7824c8a1b1c242864e7f83b20cdc1744e7d8076018a73dc2ef0eb133c62b685ba97eb172467841d183a22fd273cc1d9161503a605880e896fb345407680ff054110d62fd8aab086a2c8c29c8b7c9cef0f0c2b5863e9ceb0f0c5924e7398f20a7a738c56d1cdf074c1064b938aee0bdc12b8b9297cb0bc4309872b086a0c642fd8b7d0a722f9267cc1cf0ada154a61ac613163e30d25a4c56d07922d225f2cbe516450bce13982f319f11bbe07d86ee9b9f0e546e74bfd89962ff229ec5590a791afe2fd86be9c930e9c7244dfd811637f26e1c0371b8539b60a5816299c7021c6714c1f8162307a67ec58319f914be1dd852e9a2712ec6894e6384ea398a735c5770c6d390607c8e409b5f03e46d74e1987d238626ffc08b1bfd37160458dc497af0e845eb4db181ee36c2029c08b00a5384e1e68e129cd304fc0b048db833e236a6a8c0971aa1323e0438c8e99b3069466c4ce183523382733c1bf1ca139960878dd49baf024c6eb4c9b8216326a6f8c1b91be131ae0cf8c6a91a715044694d9182a63642285c57f0a152d2e1818b4a98d306ec6344ba181e62e826dfc0391b7d36760838c9680ff025c03f4d33875234ca6bac0931b3934361d98d74962f15bc68646eb87521baa288c3a90a211afe19586bf162d398e0e5832b059138c613d8e309c372e0470d4c3184be30c2619c305186514ce2998537190939861dd84b8972307045c84e5f8b2a146a72ec36f0022018272dc3b90b6239660e185308533042406d82991ba5395e04f80649cab0edc25a4e53875610241c74e51876a14b2727c0f70cc508fe0ed823f0ffd393604c840f1c97054c5b54c77815a03ec63b4e498362391e07e86629c8b15b42dc4e43813a383a720c287019938fe05181689c7b19b47024e3b813e0fa46484e3997c6149a71bc0a317692b560e18ad49c6b012402385529c67028c21c4e3184f20062717c017030932760b78c9c9c5b103c04c84329c5716341df8e298ad6154a713c125003138960808b9a9c47180c5d34e218456025c5e143db877a0f6a70fc3ab07153876083815e999f11cc23885f115f1092e0138cce8487092c2a582429c371d0431b4e1987d600ec5b68dca9c1b38341f94e1789fe0dc270ac101017b02f440984c4866b30d419a869f0e7d384e0088015089604a42624e118136383e01d805c9c1b15cc02e83f49c1704fc2624ca181e63282704c0d718720352703c49901d1328e143880a818303046514e058066381269dc0291a75381604380509c0732a402f4e01875a00ba6ffc0371b8937f60988dc499270eac6494dfb828a05826fcc4170292321a010c6b10041369e04f8da6842b335c337844f00a20f441b6420b8416151410a4df7821e36f2377c4a919aa1bba6fac507032d37ce006805c9be3145c0cb4def82220b026f6c3af071937ae04d805c9bd30d641d4836c9bcf0f9c2194de5876612c26f1c08f07aa01426f0c03500a1377e1cb837a9bbb07140174ddb875a0e226ecc0390126017a6ebcc87066e36726eac3b7096d32260598c889ba702dc06b4b9f829e2e7a64cc66d193137461db80a30865373e1ab8bda9b9b07142964af3852a2bca6e5c03d007e154a6e4c3b506e1371e111806e9b8b10040384dc3825a087c0374c7b825a31ea5ebc3570a120df20a8c15117ad326e0598c9a80a700cc1ea80529aef15b46bb4dc18bda18a26dfc09300b936f604d802e9b770edc21c470185da0c543804b938bf60c7c15a8b93164532ae1828caa845708ac11b85529b7302b46d9c4591971204e0a788129b6311fc0714daf815a0a1c0634c47802e061a24ac0f7074e311a05ec495017a03a26d5c413177136a630f864c9913042c6444ad1804e2b42609c10f182632da6c9c4ef079213126c8c41716d501fe021822b00fd355e1d484170dd52b560528ad49aa308bc0ca800f00fd330601b806e99670834109809d00bd320625f80c29207010459648d38a9e3202442c88511a6) (ReplayFast.packedGroup 6 0x3dbe30f864a9aab0a546aa48e1927e249c28188e0823f046c08f8b2c9113222447d4f6d838a320a7b5c1c3166d3da62808bb69ecf055c040493989fa071472849139a3a0dba429c85312220f5448948979272225a7b2c849117207a445a4195837206527b1c3bb166d3d860da8b3a9ebf009c0128b369ebb0d8c23b4f5b8a9e15041088183013e00ba247c3e706dd0e3627e84ff091e0e327acc8cf0a0623a27abc563099a185a7aac4691e25209e080815e84c3153c2a0820f04be098459d45758aea15e44134f53812600ba444c88908ae23d2480c8e1120207a44314f5183722cea0a1c5d10bae17642e58143027a2efa7a7c4fd004e00942954f138766385a75ec59d120107ee28081fb176f06ec0c2492391962edc45c48dd91ba140c4914ead87fe0202481c0b912051c8e2a3854f0e462cea755cc0719cb0edc21b4c8387722cda217c4d116c20f0c2b583f307f610bc7074c558a8a152c2db4c319d5a0b8a615c43d095d303e26e84b6959b2cb409b85dd089610fc566801897f7187c3294b1d80be01942b68dca822f03dc08b4b1b963a2c6a5f2caaf162e17b431c8c2a976715c4316455f8992157a179c31905e52e262b8830303a6315431645c18b822c8a5a5c3ab0719205e2fe8816968704dc2a683cf1d55171e21d85f90b8d08961a682248e6b1cd41674b3789fa14b258cc5e117c91ad635a8b190b86320a58ccb230b821ad2309c5570c2520fe09b8c9d032606dc14f483d837e061241dc27d03ba0ba2415c137054a0a840de8c0e902f15fc58c47df82462d2a2f8c2ff0be11e66250883c8ed33c4c3c64299826e0a7c14c82a48be317c474847298b122f7234ec56d186118360b881e08be32cdc5fb45c589f21cb45fd455589921e6227bc31f0c6904de39481370aaa15742ef8c350e9a173c39481370aaa2ecc39584f71d8a1e245558b8289ef1ca409b855517661cac55584f68aab1ca417d85c50e5204dc2ae85550be2172c3b087ad1d222d2467281230f421cac3a68aab17e117fe58f86368b8b1ca429cc2f10f1113de199876c86cb18dc31a85390b8904de3e585f10f5a137409b872905e22ecc399865b099613dc3db4137826e1ca42ae860c826f3d4439484cb17f61ccc32d813709ee137440b41378e5215742658bfb0e621b6c1b287330cb61cac34e85ff026e1af6272874c826f132c27b832100da0acc09b81131d2213743f645ff8e52132c5fd87330cb617fc26e84f7103917fe2aa856b0e52132c5fd87330cb613dc2e583c31d7a1da2286c65b0d79121628684848aab15547a845ef8a421f7a2aac5ef0f921f142aa8ce50bfe1f14411c5770e562aac5a147298bde1f222ffc5ff105615743e5860d8be2138441184cb19ca1ccc32d84f709ba2092241c43b0942120a2ffcf510f9620ac2ae87c509ba1edc2118ce50e5a1ca2241c60d04ea03842ff8482905717bc2f888350ca63d3c41f87cb09c220ac21184dd107611042508a9b1712291a7a8c5f10f593d3e27287ca9e9b163c5764f4b82463a427a4c55719c92cde16f8b369e8f15ac5aa4f45814209b27a1cc45194137761dc8ddc96b3095c5ac4ba5883e2e925aec5f916b93d062dc85bd0ad2193279fc3250f192e5e0cf8b9680df00cc0374f3d8402390a5c8c3b3012e2e4279dca71133e115c5354f3986063c8279bc10715f13cd634380ca9e670efc21483f29e63003401180d49e5f0d0c5854b5f885216345af4c0383b2300a796c4d319553cae36b86ba9e530bbc3b24f278156335a792cc87041d3a6e1788e9a9bfb00dc6fe4dc38112370a761c5f91d8514162f38504899f178c2674f23804a14c2790c5711551157e2af83648597044c165470984be1c2275ac6011d693c7e26487709e3b13243c84bc58bde2f121edc59b0ca50d961b283da9e37008c2194c07804e301a1edc41f07b53c6666f80e69e2f13742204c8b8156322a78ac1cd05912d662ac8b589e270bc43e64f1185da1dd2787c2ed0efd3c361ac836e9e171a146504833829620ca784c58d08353c1e21185a086db0ec41b64f0589fa16545774d11883e3442614c58d1851034e2f8847108ea0dac0694d7b82de35ea314c5ef0c513c0e1d9847881a7034c0174e81839e3a02780c36308f130ce2b88c329dff0cfc5f54efd8b3230ba77dc1cf0b1e097c1224ef98b1e091a731ce6317021d045c14ef783e207fc2a9451b8b12146a74ac5831d293bd62b784d50c553bce0e98264958705545614ef1898618fa777c5991859308e27e8c229a0b165468240bb817603ba6efc56d0b6d18462ab861087070e0c1b04c23888a308a010c0211bbd3bb6009812897d30ef42cf8be908051ba666f80ee8a1b14343744eeb990e39341fc4ee9877210ca773c3c919f13a5630681cb077a3a52772c4fd0a4e24fa771c3c309aa1312770c32f05e532161968585039a321276fce3502513b762a582109db715b41074ed98ada08426a8c1b51aa12bde04a807c899f133c57b4ed78c9a292a35bc3190d6d3b566808375076216e201fc0631cfa00fc2624ed39cae3a2c2dd4ed18c061772767c5690c921892766c56701fd3b2e25f8c5c8c6719ec03740ff8b060ef431940e981fe03a2552c629154a18b2764c09b19913b1e0e7856d04be3a02762c1231cfd3b0e2c18b229d4b163421485b88b8f182c2e3471b8c1a)))) (q (q (ReplayFast.packedGroup 6 0x3d544418ca111360e0445d80f90362198a1c0cd3111960e6c1bb8f77070211f468a49218736175c2e5849f1c9211d445d8da3116a06ac7278c1f1135247e27f83ef101a0dba48ec46d1b39245e2eb84ff0b960dcc489c36f076611d2488c54d06ee151c033841d120f106c3d048f589e2231a474c1b9048d235e04d8e1c918324fc75e8932914b13fc01580290046043c70b88a506dd22ce2a6854109fe0ea41b7840907f122c65638ba0914b175c2e5836b08ea223e083802e891f13fc1d8848e90eb04fc67748578bae13fc2e583b5122637223b5cc1f09391a86083813f0e6d1a6e09c81608d33323402742c78a9a175c5bb84c48003000446042a787d2136208cc10b1ba900061538001111e151c2a084fd020e04640b08b5116660284051852d11ea247c49285b90b3a14843de411989fa13fc09584e3029204fc0a5814509be0e4443a88b3122e229448e8037015e1a8448882c702321a6434d868f0cf636c46ff89211cca247a350c5d70a9a382c6d48926854f2304117c4e502c508b60588b2c81af035c02e415f8292058a062c5ad0a4d01a61f48e568013041c71f400789fa13fc5a540018002002448380c5035a06a447a8f9111ad00060af891f0012241c07c8001114a02ac1168857045e031c34380070d4601a2117c009120e14041408287050a235c4888207031108b600088a50156057c48f8009120e03e40478007018e0a0414388d7054e0ab447440078012241c07c86870cca24c415688af11d100060af891f0012241c07c822d11621a1c11786570d42000446b82871b5e031c45980a9000e05fc69f885703d23e5c47a400182be247c117822d0012241c07c8caf10ea195c33688b10d0e03142a3854f0a82140427f8f9111ea35b414080c7015200040568019116600ec42b804f03c620f458389250b7223a4123859d043e1daa6b6c009018a3e4447a890701f214041538d7d031223a449281e31ad932be0af891f045e22c4343822d0012241c07c85011d5a23d46c388d7120622cc05680c705020a141538d7d03122444474892503c6081c7cc88570cda32ba6c3c8b10d0e00246c389069d5b002448380c51f22235c6c3cdaf120622ca117c009120e0214048808b011e23d443a885711823e4c01c814111d208bc03d48b182be247c35188b100d30244045806911ea21d44748d83836a31ae1178b3a9163057c48f822d0012241c07c8664845b0e4c1d183971f2a24820afc009120e03e406285d90b96360c75688b3015a08b414082a3018e3e4434388f502be21d404486651182028c0b4810f02023e1a0afc009018a17642e5822d05463e4447a89070696057c4604523891a12da116c8c10012241c7cb8d8711ae3ab445980ad0012241c07c822d018e1a1c33888f50a46215c0f48cae8a47028c2a385231cae1de670c805c8a4723d46c388d71d5a22cc0568009120e03e411680c70d0e1a8c3418d8309fa078c63588e90ef2148c45789248a47002448380f90a4622c432b4d879d5a22cc0568009120e03e411680c70d0e19c406285011f22062447a81e3195e215c103834d122132be01a808d009d08b675688b30012241c6c180f9018a17442eb85d909fa140427f85cb050e0a1446b89111f22061c6be8189040e23d4016892503c6215c046822d0cde198c6578f75123a361c5df4f8983da1d42756cb771181209e05188269b0713f40ce81b1035a249447a85b1077214aa004c8c10012028c66448db84660542004c8c119923e6c47a8d3111d2002435080690cda026c04a885710ea236c5e0c033009d236e28081e303d231fc46b4069923e1404048808b011e23d443a88571f1231a47c5891111ae078c46d40099a6223a47cf88a501e63e3c6c1865700123e8448f4009801223a47cf88a501e63e3c6c18657010a02ac5e08217010a1a3436883b707560ee4490891d124a36c423f8509025601a41c08ead10e900264748f9f114a03cc7c78d830cae02147d08009123d3e8604888f51f373de446040099f3e360c45288e90d4e1b445e083b707560ee4490891d124a11fc66c850900120dfa5e0cf9f114a1a3405585d10bb213f42e58fa1124236145e0891d1b6204ac7cd4fa19f3e229434681111f4211f425b4fa182222e8409581611181360e27e84ff07263e847b689250736360c48e4f87872617442ec84fd0b9624841cc8d851f0d3e8627e8dcd12613e7e4608f9d828a058a7c7c1a1034a23d47c789249f372b6c4604f99834a195a7cbcf8111d23e4e7c988c09eeb0e4c7ba839b1f2b0e3448e4f938552245c15688a5014236527c8c5d90b9607ec150891a9f1f13f42be8926916302241a588c110ea057e4588916828f0c240af814705d13e360a386e69f1700e46974f8980722c322d7c1c30b5e14aa7c3cbc1123909361268f8104913e1648788df05062452290c5210f893e0e189878c8fab0c7418987d491430abc4504f8189fa14040da81969ef73dec45d411f8bb2047a7bfc89b025a21a2020c50109fe010405980189efb13f429348b1828e058a457c4fd0a0206e40cb4899915e226415688b09ef7359445b4f779eee230a6b5c4ff1ad53de60868b0e9eef22dc28488ca9eeb0e841d389209a6313f42808d309ee71ec426587cc9ee30444160802d0971047e08f8e7e9eb715042a78547005e098c7228f5b0419) (q (ReplayFast.packedGroup 6 0x195c3368683057222b46f0815119290ae66c188b7012e240c44d82af11b622fa0bfc0cd00ae151c2a78541124616e47b2820f0ebd054622783d106e5033644180cd01e203cc07d889b118e0ecc29140cd89fe140401c80190152220c46288cb00ae22d40d585d70b96033404888b91b0622dc0b68151042e08cc0ab82b9018e1a0434386690d4633640bf88c303c60ea4699838d1a3a312a15cc2811a8a070415c4157917e360c45b82af113505466c188b709fe140401c80190126175c2ec807b02ae226c061815105270abc45f40cd9bb2232c02b88b5035623141d284ff0a0200e400c80a911060fbc06688f511910336789844f19ad015e06688c91196015c462854d0a8214040698c6910920fe41eb8796819b232c06688bb0362015c46283a50a0213fc68688c701fa034c7c88c691ed211b442481e306e6023c1e88ba881a7151c2a089230b721f12066c8cb00ae231428081bd1a8e368c0c282810526220c06688c701f6034c3ae83ef1bb11d760f183a50a9e15044248211011e32647cc8c6b116d034e46388831196151c2a685d70a8214042e588c908ea245c22983f91aa631a472240cd8a9a150427f83b31a1a04441b78f5307f1015e2eb84ff076235ac04c8e1706de015c0de8d47005e0444069405789fa04ec461839b091e21241d88e17089e140445d805703c63da40c48b0711720a0445b808d03d622f414d888301f203343418f9880af22ec0d884fd0276230c1cd84ff07620dbc1e8848f1092015c7aa88831f2203e445c86d3811a2ea202bc4ff07620dbc70b8d6b0bae172c23a804116c1015603386d31199000e7aa888309fe0dbc1e88e17089e21243ae86870ce21a8c02b8055011a000c45c8ce1172222ea3aec8830a9e150427e8ca11c82226c45d838d020a352c57d8f770eb9218e0e28b088e2f0a6c6be46ff891e0ec433186f1109222e404684ff06de0f4470b844f1eaa3db444188bb01f2015c3378685019a0a046be8d448de314040f1883d1ec91b4e0af888088170dbc0a0c54d0a82028c69140758a0213fc01c80748277102c28840758032175c2ec81410276030a039c5b51a85019e000807300ea00040338381901a385a033c0010a9a150427f838100ce041c236880d06de36d41fc406782c6176409f85d70ba2051403385cb177e175c2e586d3123e11d2369cd0d0a9a150427f83b306de32c41fc4381800200246b580a3070119f60798c8a8703175c2e58bb508e901d627e83ff0a2213fc4618401118a0ec46b5848f1c2e0dbc424844f07a2381433786850de201d47aa88c707320e0444d847f01ee12a21c0c06701622eec0a78c1e80eb113c2a685d70b96220c23a8ca111362e7c2624073800201cc03a88c3070213fc1d4836f1a6613f438b88c51ae21264463889b0cfa0fbc34dc4f1119119f61e8844f0a9a150442483f91c0a11b43378f0b11050e061c088c280eb000427f8075076235ac051848f06de0f441c08859114a323a1c0c4fd0a22123c6b588b280eb000403385470a9a0e0403a89068703019c2a3854d120e01de2e885d70bb213f427f85cb07521c5c699836f1ae2126468e8b77177d01d62a684fd0a221c5c27484ff07520dbc699854108da348c3b3407380ce00042a3854d06ee24441c08075120e175c27f85cb076235ac0518e1706de0f440398c8f025601dc750847480ef041c03984ff07620dbc1e88c8f02561cda039c48f014621841cd8077109e02240d780730cfa040434d467d8762385c227848f108a1a84421867581e63c9a039c0890762385c227848f108e01cc422812d18f619e4342868f0ce901ce4238037035e02241cd80a300ce38940808bbb015202c44218cd701f2214457d81bd109a212c10f816d00e63364352867c80ef123c1d88e17089e019c3698847006e16c403b801b00e219e4342868f0cea21145dd86ff0162214407c884280ef123c0518077042e3d84426822310aa365403385d10bae17642e5814b0dce041c5df46d3827e249203bc3b11c2e113c2478067108e16c401b80770cf21a143478675108a2eec05480b10192210a2d8c0a3026204b442a8d95108901d61bb83b500ea021c04486d3091e198c427407589fe0ed41b783d106ee16c433786791c0a1b4c6b580a3091e198c427886300ea2296095876690c7085c10f8f5110991b4e27f83b506de019c36945b189fe0ed41b783d106ee019c2d8812b191e218c369c85b07de22946de81c303721b4c47c821f11d5218e24788ed0b5a218a33acca1015e210c6d888e88b630ddc03385b10cea248401986d3124b35ac05187669243019c1bb86750b6213fc1da836f07a213f403986770cda014436980a302ce00a429648ed8d0a13fc6e4844f076a13f42958bd1033a06fc428884b1c8219ac42188e99eaa21723b3c8a502c11b4e27f83b506de151c2a6854f0836216c1f788a50ece23a46de4675876a3daa2d8c3b5042e3d442d888eb043e3dac47c45b1876a16c4331c4fd0cc516c62d880a3042e3d44471867511ca06b43358ea111d919d60518ada8b63028c10f8f7d0b6219d456d88f28ceb068c3358ea111f519ae1cc8e46870313f427f88c5076235ac2478e1706de21241e88033010e0144647866f0cd604ac33a8073042e0e047a888b7043e22e4331c5b10e410e0634286d3089e232c1cd8921118e) (ReplayFast.packedGroup 6 0x5a40158029030a360459b8055071a02244794007803e01040a18e5707d20f44042805d001a383c00e800b003600041b185d70a02172c63481411f022ed4238819f19b6001c1c68899121224346dc888a8287050c163800a82870104005801f010a0fa40a18147821e37442718160828707f400f804107d213642e585d7001600041b1811d801211da035c8fd011221f2020c01f0082021400083630a9a175c2a083f319221312020c06b0016021400083630bae172c0208bb508ed0106005801f0082314c0fe84d88083002c042816900823e0400f806b001601340b185470a9e20cc746404d8bb2175c02d8b2d018604740b1404180d6007c2eb85d9009a3204020406b8016041c0bf404d8e4e21bc04588f8803b002c0428cc88017007c042800b118a022c04888691172360c45b804d0525002e0a888ad015e007c2a685d7028e22b400f8501008221a40448037117231a40a088b51f02050c00088c306ae232c00e88b71eee05b400586550d621a9c5eb806b031d05460a888c5003e14040b38869011222e4634815682cf054472688c482af00041b1814110710546042808b012221a445c88db02ad051e00681468083140427f8c20803f007c04682b902a2067c003804111ee227c04688fb08fe021c43788b9010a059c046800106c6175c2e5847711121e9a020c1510572067c00384fd028201047c08f791136231c7bb88c308fe1eca020c151003e021c7c081411ef60e04020836f1ed207f400188ab055a23c21b7c38d06dd01067c088711f1a01021c6c00106c60ab47ac88ee833f17442eb819f09390e067c08141020e3e441c0836f86de22a21c0c36f11de0ab44874151803e0234043808f010a2314453887911f2360c4758151055a242a0a8c10d02a10ae600f82b9011e23140468d1f11f10ae60428bb505710dbe00083630a063d646a682ad11390ae61db801f011a021c04288691172103c21b80b18b66233200fc01f10b221240588d7102922104045885b000e067e1d58d8482ff02140b440b1803e216427e84ff02fe001c058839082ff007c42c8d71109213f427f8b5107163614058c41710b6022c420401f9092007c0af8840803f007c4228849010a022c044885b109e02c40b488430bb2172c015810d021e36147c888510546328c42540b18112213c424847f1a3e217200fc845003e11f423f885d02fe2104045811910b5007e00f885b011605fc420401f909200041ab88450036007c0bf88410112213c0a088610d42211c05785b101c61a4436a837f0a1202c20bfc849010a059e083815182920582026c039046601320a1c4090285051e6d384c4828713f427f8e1e82830ee4331413b86ae0dea062c4fd0189034e27e8501033a065c6cc40cf9ae224aa066cc451bc102c67c0884c81270e6c332407b812e236a03bc7a70f520de43ce4067833e238a02bc19d167624da02ac5d90b960a8c2eb847510f621f4438886510d6114c1438808809b056c03d404191ca228448240038b66194a000c00302be00040338003008201346b58d0d00aa175c27f85cb101a01dc70b836f10ee347402b8873012604040868867055621c2049c87910fe151c2a084fd02d20094050872310de16e46b9886c809b015402681690bae172c015810f08ea385a02ac54d0bae01540268e0b0ecd01562368380809b13fc013840a8083000c00084ff076a37241b7804108da050444340418002019c02a8003008201341da8093127221c42a3854f10ae015c43982491ea20aa443640578286058a026c3b5127213fc1b784fd1a1a050429681b90ece052c4368871055221ca020c05500020ed427f836f000615342a08095009a010402b8d0d021e0fe403a816680af000402a8003009a01041da84ff06de37242eb85cb09a211d2020c095076a024c27f836f1b9215342a785d90a821404083804108da2d8c1fc8dbf037e00e40fe820d003203440a3404d8006025402a85ad1a7a05a2001c05500ce00042eb84ff0b9621a400183b51b920134049893900ae35ac37f8474812713f42d74057800201540338869009a000c1da8b37117622e40d688c50122220c07c84ff1b92113c1da836f0a9a150428081b9037e22dc45a8d4500ae231c68683f90072006405480cb0d0e199420882ad071a226a02bc8b90122127c1d188570de22e5a026c4ff00060ed41b78dc90a9a1504280846d009a0fe40498039003202c4067889b16c607140dc88bb055a22da026c4ff00063d5446383b506de0f4427e848f0b5a04ec56e8663109214ac46188bb11721bc40ce839901fa1b4a001c04d09fa04ec0018d831eee1efa001c3b11c2e02642478d6b00ae22d42eb85cb1eca03340018474819b35ac2a685d700821312026c0d3019a13fc462804d011e21247aa88c71b4a1a6a026c0571b0622dc04b80cd0a0213fc026884900720064058889b055a368445d404d9eaa231c46284ff02a222ec026837308da1a6a026c04d116e15342a083f908da1fcc6b2415191960e9445a81ab116e05fc33086a5009a05b42a781c116120ea44618f7719b2054410b8c7d1a4e09920bfcf55118e03f407b88bb1136070458483a91eee05441b587f282a313f427f837308da23241eb8792819b232c46283a511060334424808f02fe054407c80fb11762e44463415180ae22d446581ab09fe))) (q (ReplayFast.packedGroup 6 0x25140478a0491ef23e447b47d7884a108c3eb48f9811e022c4a048f7929a021c4ba467593ba25ec09689ba874b281450589ab074a19d247ac3bb096d013e4a9899d009e26ea478c8f1144123ce4e189e3025a2602478c34d142d1ffe0ed87ff048d0ea61d4802e91df181456c48ed84420132475c39b0ce90d76375838906ba11e2474c1eb1781239607d80f31369238e4cd86751371236e2b58f32918f12dc25c847d089e20665d08c4d19411dbe08284b68e57043c04a81688e530e741ab88548d9b190432646b98a8215341fb43fd880237fc1fe813a8cbf0d345034291826e0a442ee45e78bce197c0d781a114b1197e2f38a53034a298a2f3c1a3036206b452a450598360062241c7c5088710942118818870b31943b782ef0ea10a360a38131025e258a027cf43009d09be22c83d90f1d0896112826f12c20f4c4ae426f87aa0f5c54a42259526257c1ec8a9c83ab25fc2008a6c833f1f14158819f186632ac2b8843904f209ec2ec85d504de19243e585fb051a1e842c683cb185230b40e381d50eda00642c28c49190a08940c687bf070a1ca2146c4c7169a1cfc26a865b156a1e5a0cfc7c50562067c14687cb0ad21d845d786b90d562c5426e84e50f5a1edc221874c851b173c2b4862705d60ac40f7ce630ec1067e3e2864905621f2c0cf876082f70ac414684830a0a05ec0cf875e82f70ac4282817b03de1d82282c483051a30cc317865089071f2c158817b051a1f140f787611956134c26e87ad09ca1edc2f384830e9907be0e582ef175e197c0f7428d851a173c2b486270c921f2c14685cf0ad218b426a828d0ad21cac366817b0f2e141468587ac8e570ac439d8b828def1cac55586f6856309dc3c442258e761acc39e86af044a0ac23a1c15516c110e613b8313118e0c7c272878c86530ec421c432786520c9c3a148c7862609dc18e8744916f0f1459248b5821a028c6ee437d880237f41fe837c8d6338bc67f4673813e0ec46f343b5872a0d5c200805306fa1ac4339423182de08c41da8b071dee0f1467944b1821e12c2459c1371809142e67e859d0a15004e009800d03c101e62cc80788f0705dc0cb432b8f360cac3c148ab89922a72453ca2d07b22532452c97513f6087c50248a18a82189244fc02b01aa2172438c4d310e22c5244ec1b9005d01e603c8bce90232a0475c8a86901f20442128423101d226603c8d3691172624037895e911300b401484b0910308ec203855290ff20f414f487d826e09dc1808ac890f7196c55a487984f2061243bc4451da10b360e6832d059921ce55488718a862aca437c13706022a92164c27305da0b22396c3cd168510d626684348c2f13e439686168a67177423883630001046e13f811b05c510d618f85fb05e209d421a85330e5633a2436c5eb04e6171a435c02b1819219e0df81c5054521962b38b2090bb3c0c23a485b838206f410541f7813e07dc6e58e0290b302546c8453d86f214f242bc131009914de17a853690ab378c1ea8cd28cef042c2348de48c27051407441bb83760a7a08ac1150ced170e2e1861290a316242b485528a2b145456c484f807604a2285c50b165e2caa426c199033600b400b838a908f08440ea81d3025121162c58eae9087175c78080009083092c6dd46318b0617e43188ac117491c264bd813313751a8e2b68708858f131c163401b8216006a023c0470d4520e62ae8b188fab0c7c3ea4555820237ea223c4cb0aa9031e07980c6815b02b45d1413b872a04ea1c1c447070501be043806e8f2704dc6054767826e2ffa14fc137053d0a9609b82a4854304dc15045f3826e17ca384c58f0e111c3e71a870e8ebb054c7754727826e2df20f7c55b03dd10d618f84348dff132c5f940c78156031a20dc58d085215ac1e184d50fa60fcc1b18001197634cc20d45378cb22aec1398ceb0a6e0b22378c459015603cc65c46d38b92173424e46a792a228f41ea8a308d4b3d2458f8b5c8d470774713409d96be2d5c0e184290ad616341df87d307e602741b18001167e2d5413244198832104c2a942a3826e0a8a34dc48d18291a663ed84a10fb9126e08180e701da126c66f4669800221541ea89188cc7101c040807d086e10cc021858f1c51002e085800b00350dee17c82fb0ea1001633d86d500e200141bd466188d2042c75f44a79cae017c1028dca8043129c25080208cab09dc61c461198c239aa2d8c10b08be006a210c5790dae1b8c2108be88b5f028c70e4523899a1f32247ca2b0696285a240c39f06cd11de2b981d500b6083a208c13704f60a92205c0f701c50e361ea839d17b50e064b6822313ed0dbe2a883f68573179430842938c4a15c4183428984e632120cfc31f175e2e043a086f6831f155c30b416d862e3a6c50c416793da0a245074161887e11e20abc2f11e1d05462e485d308f1051e4ea89731361050e272812882830de4240411d89c20156272807c809b00cc043869900dd01061d48f0c803f046c13f8e7e803b2c4461781928037316409b8dd28017117c23585dc800f001c44d801f010a002c453808b10ce37646df8169020e0132005c0071136007c042800106c6175c2e5800b07d2314c0fe84d9028e0472005c007058e226a003c00b010a2ed400f80410286395c1f48dbf000e021402e800d003a002c00083630bae14042e5847119b6) (q (ReplayFast.packedGroup 6 0x6e41c349118b36214626d8eaa81f327344d180ab01f11e2e2cd84dd0ca1184619286108d47003c35146b785e21ada358c09b122109362a3824c8c7706fc35845b189fa21421e3c5d30b610e0e1e3838285bb0b7431d438d811e0e323c3c78709961e2a4c8c7d714810b5e2ee80c105ad263e18b8f3e931b166c4c4c4dd0c9d258e26d84309143172c450494b814610da02fcc071d56017a453c48f1419213628b884c8feb026467246a7929207a44f840cd811e03321b8c3b306e23aca1e2c4ef07922aca14ec3230fe9029e35383c5114d0156053805484bb097412d802e82f70a740bd82a087d70fac4c7493f964e1682488cd8919b5220609e80d48e43028c672464587761c820a8c151088117be1858309040e0a8a298c08b012225fa25ac88117850f5e1eb811105410f5e1508bd505490a4e14985ed06110a4e149830881f3089453e89a3153a2a5c54980f91b6501566bc802e8077262402a8997193600ec644824b0232130c02f43d38216263425a8e5513350f161eb83d3129501564c4899700aa054c2708c8680ab166c298805480bb00ec125805c80ab262425f89970b3624fc48883c3088213b412589971312015432186451322383c2b983f308ce0f1202ac441122201542728989173e2e144b183b3196e1c242f78a4c93370ecc1fa49978b3614c4270844112220f0c1258989132e166c67289670b36092c672874500aa09b41b74913922611e24cbc13f1825264e4a98a4b07ae290213ec27d0031264673a8e0e85af00ec16b8128851b2e14146437187ea15bc1fc83c106e11d4e74d875305f61e2a4c4c9890881263e6e5805c931b046423483f493132d8448849738b9617642eb8bbe92db3dfc456496b997600e447d49678ae61fec23083f692c73a240a8864692c315cc108495d939e26fc2ce89cc87e3152429f80a301360fc24a0c2af055a29e2154c9c9137a0aa44e143f187e22dd2478c6450aa508ce119871e81ab23c450640b581aa02d42f3493193ba26ec0978a2a924711ac49349099212267a488c59b1082015427284e11826242e2218a40921326942ce89a291f30804745489d8b2e30b2421c9b312ea04b44eb452b8b360c3c185876704ee13f446088670a5514be172830a86df2b8c50642d585aa118c22d84610d72177216ac4ed121505ce3b388c280ab138402a4061807601820b0c54506dd0156220805502e6092c0328e0f16c101560b0805505a90f6e44e823d014d01561ed845f00aa04dc49884e50b3621040b181730c7214bc4848923124d0f6e3a28def07b61d1402a817310f10f6e49c83db11f201521edc3b3096e04443a2805502e621e42cd86530766015458283010c3a0ecc23081370c7218f40a18cf515650b563a2859b108205cc66189091bde24420d2c1c51bdd015602a846b08ca042c57c863916da230a02ac05502c3166c1ed84d70ade092c6728ca480ab166c32984d304962ed448c859b0c8221044a0859b0ca617b4421824b0c7a18e40b983070c3a058422e82d50aa606940228054834b05cc18386390b36194c2f688430c8218f40b0845d04fa0b543758909034a14bc1248bdc834b05cc183859b0ca617b4421824b176a246448486390e8a210422783b30dd6117425b8eb5156204140d249518a8215341f9434b869628024a6c5410a9a0fea43cc879054125161bd876305ee1dfa1f8c461197d0f1621f884308f20fc40a141e5878a2da40f245059a5a046c282487990f20a72126c54f049905ce0b9844091f717642eb88fa927f0edc2708cca84f309e4151461b84062c4a0b9c93f02e6166c30d49418886243249fc1731273166c5fd461b8ca6186c685493785f21e2a3a2c02d19a10c9e1938744926738c45c38308924f249c005493189fa180456f8927851e230a492c7c912431e2417a877c923f26dc514812f13b524660888d97096d245e10e822112d5244622188e2921b284c51283471435241e14d820e8bcf2be46188308842715042a7821282e7166c0b98f210ca508160fa82050aa508262a0854f042102de08580b7193e002a02fce0d00bd07e62a18c1683e714fc76e41738b3618e40b9846b021607cc06a80b703fa194a0f9ccab0ca505ce125863d09da05cc10481f91b96154c1e1805e82e718e431e84ed07b617b479c8571028632ac0f985e70766117425b802902e60a0c55945e78bda05820f9c6390c7a13b41ed85ed1e7215c40a181f30aa610fc5b089068287030471a8142834b179c0d2438f875a0e3a485c45d07e9230e0858bc8876b00047bb8869118a230c1da884891f304dc0b047fb8ae60fe234bc045010515d62bb85748507150c34b421b84aa1fea0f2c01904d20d82026c1e5043601320b3c167131a264414189928e5f04144094285830e05cc14241a591f20692298c3bb0a6238e4014872e921314a448448f991f20244046894c9213092c5bc84b6920f217467984789207000447f850311a11cbe1d6872e89db172c421426b84d613b46ba48fb81862cb2475c12f13a5238e5028a13069a286a146c597179d051e0a3828d12ce04cc4d348558456099a0d2c1a510aa28d44d9899711d628fa42ac59d11c60e5c51b42858a0217720b3c167050a0a1c4f747098e1228aa1d2c1d7039e06120d2c98f13ee282c0d283a4809f0e7442a403392f6254c019804e91f3) (ReplayFast.packedGroup 6 0x200209ac5f909421a6440a8809064a2fb462140df9486287427784c30b1a154c23084ef0b1a17e4089859b064a18d4513873f06820f3c114823b0472196c34f821703ae3b54503897709f604d40c48a2f011227ac06f89f3073a079c12c41e5883613ba0c0c1810c9e0a64510844d154e048c2778409081a0f9473a851b05f60dec3ad8765026e079437f87588a37288414c8a47128a1ee409b84a103ca1eba1f2c29910d6204c52583e5099a28e43c843e594721ee20f2caa7024a049c0f28be71a5a0f94778444d8302193c51087530302193c510851b0ed2292c29c829909c610c4523851d089a14a625087b88a3b2d840aa831f1455146e0c0864f144214e432784ef1496146c7098299144221ac223844d087e0f146b48cce8a3719fc1a087cf14550a6614c8a4a89572d24277449183ae3d320c0ced709222a9c09184c309de16340c08477144239342d985a9180618fc50c8a0112e208843b641818302193414c418183021244553812309de16342618d13024a10a4215842d0812111c32684ab0a36251409b84750539146e5788b0910c61d9c0db85198a36181a255c0d5142e16ac1a3863f145512460c0864d0ea62882231c02b1e3506060c08aa71692048c27743cf89de3b9c1a0418183023b5a14ec7af099a1e3a0c0c463030215b43b48447089a193414c829d09de384c1e2858d08563b7c0598c10853b0a64223844d0ada138c14e8ab30aa215241e78cb303ee0844131843307622f9c09b8924853b130c0aa8cf914560a7418c8323099a1fda247c0b31dbd11363c382f10f5d0d361a68349068e27fa1a6ca11069a280a0c0c64d089a13bc2558180889b10a471584910fa506061e1856d16c22b145c685db0ba61134225854b091e060414c80190b4a309a255c7690c9a1c740aa8a2b06461db2248c54b03ea33c214cca4709e229020c0c1810531123e0ab8786822b02bc08a4477943a13c450d44638c9a28821d0c5a3074111863ec84c90fb50fe600085031b9e2362126c54f0a8213f4280819b15b23c9412643f588ee07921f9c821083e20a21edc3f90b46154a1e0c0990cc50e862d48552872b0eec1db85b8870f0edc716437187760edc2de42d580020e841ca892a84bb158c266841f0c2d09063538a02846f15ac752421b862a3c5207fc41f18c5029e0078eec80ff159c0e580fe80ab166c02a807f09fa00041b182411a3e191410d823703fa0f04255825d0c3e254447c88cb014e207a12ec1fd04ce07ec2e885d911422cf42fb83071d3e0a8a11bc59b0ca60b5210dc59b0ca2359a07cc2a3061d01fe26d84dd0912122c03f824100aa166c10d80f9095617b43288625155e396429f84430a32097207cc21b0912122c246807f048201542cd801b07e6080418282370ca20dc45e9844301f108de32883f4843701fc2458621124e187c31180551a3e1234120847d09aa137c25f84bd11f2086c0f183030c3608dc47b8387028e1f5c4d1895f0d2a27a21c3c2350681086e2cd826710aa085c16b81470fae086a115cbb9045509766ac8a9e80ff136c02a8387095612b426f807f09be123402a8d1f0b36194c4cd84df04ba0b4c26e833e84bb137c24680551a3e166c32986750e9901fe119807f173a09721c3c59b131201541f984df07b6090423e848d0916006c485820104060f441e18ca50c3612fc1c38237846e1c7a1f9c0550b360f0212ec71f04ba14ba1edc10f0dcd0f062948c0716f212e21c3c67511ee1e2a1bec4250846206a16bc229046a154a120c59b00aa0edc26d8d3880ab0b5c2f980550482230471b88cc85ab13f42cd8d591dc9090602a859b1a7a3d3c6b7421d930e0874110897c8437268c44588b1139906e63478ba0834b0e5c1be405580aa137c0b1405585ae12fc16b859b17f60b5c26f8055118e118c256821b1bb2069416b83f300aa086c2cd83bb199a137c2cd81b91321086e16b84d1118d0696248867480ab0fcc0d283f30b36149c48482d707e6137c4638387077617dc02a84db0c0a12b41dd89911482283433a84890436123c12083db0a39015623084ad087a0eec2cd84d702c2149c302852b12ce15cc02a8045078224cc16a438787e6166c1c34909918e12b416b846309be1242463c3f30b362f321bfc357072a0dfa3c5c99d12a627743c589ba90a308ec20c43f387e6166c4b182d709a22142248c4911e3121462cd885107e712341f9812b05ae248c23284ad0956244448488c712b90fce16b893907e5248e26f82d7131a248c30f84d8931b137c16b891109a2248e6038ea106dd244649c82d68ff704ac0b147f597420014348478b97422e646f045f38c3e263216bc59b0f160b5c27e85f30a4e23022f9c2d700020d8c3c584df0b360edc46685f3129a38ca2f9c09b1d410b5e24682d6888b111456243f5955e0dc41fa42d785ae1fd426f81630f1624440858e6106dd0b5e3fa84df0f160b5c0b18a4109b6110a1f9c16306dd0b5e3fa84df02c61e2c49185f3095610f456283c3091614ac2b9896707e6119c16b41b9986e06e429345f38f16137c0b187f5088a2b141e1848b0be60eec1b745f382c6248c29587fb0be60b5a491c59b155e2f341b749118916248a3fac4df0f16058c2cd89971222136c3fa899b8e121d324cbc59b12c52446488843d09be13746008ac4870f149c61b8cb50373))))) (q (q (q (ReplayFast.packedGroup 6 0x58c0a48bbe809708b42a6854f04c6097c25f851d1ece012a02cc22d00b2016c28e860d0c9a139426e80e88c1b151c2a085b71dd216ea28ec4e309b603a2246c5470a821232156c54f0a8e091425f896d064e241445182ad11cd093627e8501049a066c2078efc8a2722ec07a889a893b028c2aa84e908123a8424e448f9e12144c6f6851c8827162c2b5841317f21a5a209c4130b1a103c71085ba84db1d146f7826c85530aa4155878684f3152c2a2848e83c3183413c81e08fcf11b41f184d8891b12343f347eb82221d1416040d984960a62031c063162e0362237c2df11e1036e06d846f17911fa60c3820a8d2f154c20c86968fa30ad43e845938b2613ba097c9ad025e27423f3c3950edd188e3118b408fbb27444b7812d135909b63a2824b04da229a3edc0a315cd1f5e50c88eb135d1f3e2b6858b1d1e027c6bb47ab94be25044e447a7951a2a2c2788a868d8f1b1c31243e987d23522206c40d12951d5e2b58ca488ef17b43ab8c2a85e711dc1798a148a2714742898f088f3302cc427405580aa00ea3c6c0a11c390e2e57f838a8ee7003457887728a0b2ca4282417388d605ca3c5c02b0a591e1e1578a5a87fb0ff4537421d843a29a452b822312fd0ff6536897f14d60ff44ef47838a8a2eb20cac51703291e0621e847881b3036c06c80231be51dde24588c28eeb168c1f547738c2e372a3b4ce7f03b2090c29d878286fb203c18c837c8eaf13b4243474f856a201a315c8e50c5603dc4c541f383fa07ca39ac1b7162107e62208a4683e7074c2b881f303f2154a23ac43f08e91c6e0838bc884ff0c241878c311076176413f88b68e07163c76346ff9d1a2c3a00fc123003d03fe2c180fe8dd3160c631429389a60a4c6e041418bfa050236cca8515351ae6091863e865b0cb470d8f14871f0e3c35c406380c63cc403246b997160e4229dc595049109662fc83191d86096439c41d79e5615ea0c0c1d703010b36754820e85070cb4166411f84be2e3c77d8cf91bb22b64141401f823e007c19b853b16a91a9e15a87028a7720ec59a450b8a76142a210c5590841096621d82588a67174429946958bda134c76746638b12181a2f5c1d91de50f7e1ef83a084b317ac12c46378b1e097c678430386062eca22dc3191a9e18da166cec3157a0b321fdc5dd08ba116c1fd465f8a8615242da46458bda30ea31fc4d310e518ae47289988c3704dc37446178b96175c7ae8000895f00041b186b884d309a425745f39a2e1312294c529106914ce2e585d90bae14ca2edc5d91ed20a9221bc02b004610da098c8ad026221a22e6c9d9144e04bc4da45398a7217344e3812d13091736097813112c9171e0b88bb6869b0d344b74567944e276409889768ac700d401b894285b7337416d81df18e114e64b489e7026626a2295c2d7068114762a2854b0b710dd64ee897b026228aa1a6c9d1026228421a5c34d14320d2c507437386ea0dcc0168c468a3717941398734895712843db4471814a11c223bc0f708ed0fae04f83eb1cad11de07e89ac88e3129c10283ea88c30fcc45284f112ee087c4fe442d8b6634e2215c42b085a2c22226c5d308e100fe21f8b61007d0fce5048a0509e2281a1f2c0271e450df61be83f2879f289c11c8a28864328fc52484f11489018604f806085e703d44da42298c621e820f2c29f17ea176c39684c48303064412341358a8a091a06fccff1ad216e203fc07f0b961504316864d119901fe03f818101be0bcc114856f03ca04d2114c2f300fe2a9c0c0822906420c8e09b8aa4864304d42b88321079e0c8c3d843cf879e0c8e25083230eee1d6c17b8a1e879f1d643ba8b930f550c8e2508f1c864304d42b88e7d1b1e04d42b8894f1332290c1378a2f06ea009c01683b11b2e09b41e7422985e601fc553812501be06042b488b3095639f419082290d3232f4192832309de163438743239a5a252450c818903da27c2190c07f154e06042b480df09de130c2c68c031de21db4513832306421d3a179c2f303010f3e23b865f1429037e0918aa680ff060403f80de84b309cc38d407f80fe1e3403f83cf04b208a47948a1c84b33ca412c43cf8f1a3c841148cab0f02287203fc3e500fe1e22179c5ed154901fe18c807f1a1e2b0c09b8385143101fe18c844d154a177c09b84e305e6202c176881d0fda01fc41242f389c60c642fc83cf0c6a1cf4179846109423c7c544446190061f9c74a880485e70c642fc86350e722aec17982730b8e1faa226caa909c610fc58b85ed17ce09642a185690862010417784c502aa054c5b9875687cb1e246558f2106320f945618a1905da1ddc18c8f110942289a1f2c31909c63c841f2882d103a20942af86d916990f9618c8bb30bbe32ac79083cf0f5a12842e38a8904e63c7a1e7c3190bf218d439e86db09c60bb440487710abe1dca12ccaa9162e15a42718431047711dc50f40df8302037c09a8571154a194409b8385144104d6328862a81bf060455281370b9a15a45548d931d32363c0f2837301be04d4114c799047620ba09ac999145e290c22c87b081bf15a455481e5154a17346c98e9906e604dc6c780df0fba0c9409a856915520cfc514899508a61e9a09ac999145e290c50e8a2708b208a41e78e7b0fd1037e2e68d93022604dc09a80de8477128441b423989e22892114c2f705de) (ReplayFast.packedGroup 6 0x140440287551f2231a47b484af03c61b34326865309b21c0c13186171a6213942708d7101020ed2003c0590a8e153c0038b0f02c62ddc7c0810710661f0410086fe800f01640fd805b00020d8c003804b0c3e2382025c1fb00061e1a003c05b0a8e1504039805900c61fb40fd805b0a9e176427e84ff097e1e1c366864d0ca614bc17482630402097c257804b00ae137427284e109b2001c465851300ce0e44227866907f1018e069805b00b2024405880628123194c6a1406380b6151c2a0806300e7187c039406380b6151c2a7854100c612fc6cd85b50d9a14ba031c05b00b207ec2a3854f0a82078c10084af097e136430b8d71119635742da82610c9a1394270871f0769016e02c8f6b00562c3c27e857d1199016602d80b5001215042a380630b72016c05a810700b2172c048862703fa153c2808d7f1a7620346db8163030a1c8c41989030f660b0407486fb026102d602d805900c6024430687548123151c2a0861f01f1018e02d8059012215042e5862709fa018c05a85e70a3a1e2c57c406380b6016404880630a82172c31380c503fa140441e854f0bb20b9c06b80c30bcd035e1c2817c8187016c05ac10919ed018e2a085cb0c4e07f427e80630bce04246e6802701ae135c032409183fa140441e84fd0a4e151c2a0861f0b7601a4061405980b6016400480b50122151c2a085b90ca504c627e85210fdd03a627e850103361ff448740b580b6016400480910a82151c2db88c10f8902461168059919a016402d86cd18da17642a782e10a82368c106827e80b3016c2a38541012201641ca85f680b315042a3805b012203a42dc88cd0a9e1b3409880b500b212fc2974059919a1b3402d854f0a8201646a0820e816b17442eb85cb05360a1401480b480b302442a785d90a820ba4184829b041e369c02c803902ba093415641318d9a0a5457982cc81d3233402d84bf0a9e1b34326852f01d21c5c04885470a9e17642a0820f1a82016417488af048a09ac0ae82ac81d3071463e40c392021d82048c4fd0a4e079a02dc05b012232c407440918122069c0fe813101861d520d3c09101a7187c466409180b6024408785d10a8e175c2a080d3072a32dc0d385b9093a1cdc43a83e90f81069e59b84df1665034e069805b012213f429381a70186082404d8ea109ca192c15340d38122016c2a3854101a60e5410381899c6e16e2069c4fd0a4e0a8a061c5d90a02202c0c4409180b6034c06185470bb2150428082a704260a8432983950b721d540c48187041202443a2421380b6030c06985470a8204440f383950eaa084c6a381bd1eb5079e32982a6834f153c2ec8541054a08346ae88ff122a237c63381e70ea1034e061805b09fa0eec6e68c6c818712fc02d80c3064e35c416a85d10a8e175c2ec85410b96069c15185b9091a1dcc003851311f62efc018838701a60f4432b866d00a22122151cbfb054d069e153805b093e131c2a3854f0bb21504151830f041e0e741ca85b9083a0fa40d384e109e61f2a1cec5d90546192c6ae80551abe1dea193c2a70a8e1504088864d0ca60e5460742a78a8e150407cc5b71a85030e02d83bb166e199c27e8dcd0a4e12340df87451ae212fc2ec85d70a9e150428080c301f2083c1fa8dd909be25b43a641a78a9e1504107809189b60fa202dc05b0bb2140404881a703fa0c9c664809b01d32ddc07441a78122069c117864c8123016c2ec8501012207f41538327854206243fb42a780b6176404881fd0426200a048c091034e016c25f854f0bb20b9c30b85470a82194c2dc82a7042209fe3a988bc81230244116c80d040f34ec59b409180b60244098c1fd101e31b2048c05b0a9e176425f82e7117a2c0c150892480cf0204098832680b7016c0d3861f0c2e131c26c84bf00ce0a9c0748067083a185c366864d059a137445f8e830b8a14a2033c00106c6151c2a685410b720fdc6ae80671195016e0d38617018a12fc30f800106c615342a084d907ee016c033cec90459016e062839d17560244441800106c603142a6854107ee151c2a786cd04fe14bc140805b040e2cb445780a900ce1fc20d3c6170a8e15040d385b71029069e30b85470a8213f429385bb054e151c2a084fd0a4e16ec2a78c83037e083c30b869680cf069c03388d0902b00041b188971aa63b92407c5d90a0220f41528d8a9017084c1504809838231e2403cd9f053d20162a3854100e5200e15282ba9003176415287f7910a1df238fc71f0466097c29747ed838231f23e0c5d1029205144b9445188a200023d9c00111aa140c48a4347917e22ec1a388bc8f0f00041b188e08df7079c0f5884a89e71e1c27e8b710f661f0427985f90bc21bea3c3c73f0cb613ca3b9c20700d114762ec80290a3911660e085b316dd0b362a785d90a820ba4166852e88a3114422c88908eab20c400042138a0231fa048c8c5012222e20bec21300020d8c2a6854107ee214c46a877102fa1d521cec001073a0e7c496469780020d8c44b89010eb118366d18c6c8bdf06fc14f45e78bb214040fe861f10fd14760df829f15f10a5608485470bb215046aa8295061e1dcc2f382011b4e19047228f6e81d317442eb85d90b96058c0a280e8845b153c2ec8e6d04590a9e15381fd00d108b617485ee81f31764280883d01f1069e0d381a1119d05660ac82e281d3)) (q (ReplayFast.packedGroup 6 0x2f1a056c14b14d210640cc8b85062501c609f89df029225fc01b8f9d137e02bc0a58a69025605a4538840b0d2219ec0568a6f0a6237fc6e38cc100e229b452b821707fe213409f89df02563e744df80af02d229c420586910cf605244bf80ad14de14c40a58a69006e371c52b8cc1042e29d424a8c9d149d02b6095813f13be05a40568a7082d304fc0a484190256043c0b48b9b025604fc0a48169021e277c0a58f9d137e106453781d51c0212246fb8ad106b625540dc8a6b07aa1e444b38161155e0b94297875314cd06e624483f90cee19e40dc899e83ab052453785311f3a26fc09f897f025629b41fe81d5072e1fd4330899e82d30edc1d983ad07f902b67ce89bf015e102c34686830146127c0b48cc9001229944cf8c77015a328433e8a7314ce113c79d828107c60ca468084630b1a188c2db41d58292075220ccd3b141908b6207822c812706c40494139817204e46044413852e293a1fdc02d033a0e241aa8bda87f3355c375897f0a620ffc63d4117806a045a143c0ab194e0a1c79a43f78ad208221dfc4df0fb1081617b837b0efd05f62b583bf0b1a2d5c0be82051a5d0fd62cc85950a210fae3668641154903be08280ee87d30bbc74e421b9cd62ab474e413d827a3a42041cabb0cb2170c10d404597f20114041431386360c4a1efc5fb0f950c4e18f83128703245c1c040058116100400243db826e39ca05dc56d01750f667468bb7100d0c4e18987f8808b011405843a18b160e8476943c7992e1e4a001c7bf0f5a1edc3d0857f031a0de421d800280d70c24035830a878302645b54001800221421dac00108dd036e00080da874300043e7439d8002164a1cac00108250e2e0008eb084f3000413c438780020f7a16cc00105b105ce0008172868f00043bb432d80021c6a193c0010ee90bd600083fa823f000408f42e1800214aa148c00105210b76000861a85af000424842d580023d32166c00108e108160008204858f00041f542ad80020e82153c00116b50a8e0008ede853b00041ed429b80023a3a14ac00109690a160008718816f000405b41438002050a13fc00115e909ae00087fe84c7000443b4231800208c20fbc00103ed0986000849a849b000425342458002106211fc0011e8d08ce0008ef6845b00041e0422b80020f1a005c0010015006e000801a8427000458e420f80022f92106c00119cd08260008b54840f000438e4203800238d20fec00115dd07ee0008eba83db000433f41e780022bb20d3c00119f1066e0008b48831f000411f4189800238aa0c0c0010ecd05f60008dca81830004060415d8002374a098c0011a4104160008cde81f7000465d40f980021172074c0011951035e00082dc81a700045e140cf80021c32062c00115d1030e00084868177000457e40b580021c3a058c0010aa5025e00085dc80bf04ac02f40918e9a2fc43d040759a5a1412039c56d17ee21142f8406b8ada073c12f89070d3901a6084829716c9019e2bb85ff031d018e00080970455018618e8abe80bf19d4119893080b7000410182d680b30bd428d40578b0a0cb2025c0bb0e4d00e62ca8180804307c42e3400d872e0082003c2771599000e2fe84848003012c163804b0002000c2a38541001a24ec0038d1f0312194c025850103fa34ec0c2805a801b00040258f5f17690006001804b00020d8c02f895100ae0024001893b00020d8c4a6895107a224d4299804b0a9a150427e84ff1126003422b80fb11b60e2c49480070b660164035807500722bda02bc00106c6000c02b895080bf000c299804b0002017c358885f0f2e0f54004892e80bf000c00089350a66224c22b87ac80af031449e404b800600041b18063129a3584001800106c6018c4a88057076e17442eb85d90b9613b433384b90222012c15082851001012e02b80630096000c276844100020d8c4a8851f129a027c2a3854d16da38643bc84dd09b63cf402f81fd0c9a377a025c00300020d8c031894d00ae012c1e88951076e0184001800109da199c25c8f63020a225445486f1019d018e001804b00c613b4000806110920f643cb40638f2e13243d640618006358202dc00300020d8c46e4057800600041b18057129a012c02d8d6108a1016e00185330f59016600180011aa6373c2d981af11f9015e00185330096015c3cb800107b207f46b18b6d00c2212202bc4470539012e00188c8801b13f429380030a66000449a893b1126115c6a94007927a000e02c85410b96001c001804b001a07f431385b31d6d003602c80631236012c0018f79000e016c006805700122212006c91b1ef2234c3be8da7110a00346954063809601640018f79000e176400482a08097016400180070096246c3be8f79111a221202bc91b0efe0dec3d9404b80b2000c7bc80070bb20a7c7b481fd00b214042ec800700063de414f8c69095e0a843c68149097e2eec06884d88007001c02d80590bb215042e5804b000607f43138f6900d216cc22c829f1aba245446f8f851f122182001c0030097016402581fd1ed2016c3aa404b800e016c02588050d9a0d1a025c04b000e01642ec85cb1b462022025c00700b601642a085cb0096015c0fe86271ed2176c03484590b6622146ae8751122a237c0f6886080af012c001c05900062332025c05900b6012c0fe8f690ea9012e02c800700b6) (q (ReplayFast.packedGroup 6 0x133427c40cf819e18241de85790ab2070c3df853d06f2100c37086dd0e0e1c4440b82190b41070e30483bd0af21564300859108421cc421f84e50e9a133459885870572177c36f877d15be0af40e682b0815b01341e884d9009a086c1e8859b015a1ebc2188447057e070c26f803a83870afc54c84a109d61ee2056c21b07a2166c21884cd09ca0afa026c0ad009a1e8410d83d10b3610c42bc855903921b6c36b855f04fa167c2bd886505ee1eb41278d590eda1d840b185910ae2073c0e188e28393166c37e81d70f5a17b40e484c71b823c8431f843f09ba1d841f5863916ee00ec12b83cf012e24341f9843916cd0bde2bc855907a209f42cf857b10ca093c6ac876d0ec2164419d85711d01075e2648ab4815b01343d080ad0f5a13242af86db03931bf455a40ad8f96166c03086510c8a1d82031c0610ec1013610d83d10b3601342f686190c4210c445587ac809b02b426382eb0f42086c1e8859b0862013402a86d909a613741a8404d8f96182c5a28063009a1cf2067c4dd0f6d02b62cd80ad0f96194403086250ae21d82056c3d10b3610c43d0821b019e166c3d0821b03921d84655877d03ae1db444e84e5015a1d320e4cb590e262aec5d740cf80aa0bac3c4830306021df43b0825716b21c4c35685610ec2095c0e381c90eda165c17b861d019e1e2217bc59b05ee0a62026c3bd0af2156436d86e30dae1bd41ee8405009a09f217bca6f1d0a099c7a281b510650afe0b18a3c84370f44221416989be1d32030c06105f6095c18f83e906a501861ec87b700c2156c12b85f9057e108c10d874d05ee1db40b4833709c6048c68b84431dc61e8a0b4c0610e9a138c0b4878485ef078c2cd862f075d086e19c86c280c30c9403086c3155639aa030c3250aee0f642fd8b2302d21e243db873f0d3e078c2cd862f04360bdc3be827700c20ebe10b8651075d0186175876d03b20b9c089806087b30f6426d87a087d315dc36286c30cb22aac2e08bee84370c9410d43d98ab6095c26f874d17e21cf436b827c85df04ac18b81631432190451040ad82560c5c0b183c3086202b208dc31903960bbc7664075823601d2003cb53000d0f2e5a28cad0e710f1626684250df213e21dbc25f039e3b6a0a8c15112ed058666e827702c10cbe770832f1c350ebe2cd825703550e960b18a1686a312ac3d6429581320a5212ac31706a214dc362408385e20c5412a80830d8a0d4a041c2f101050e563c188b518a90e462c580ba86fb163c73c8277026e07642b680bb04be1a7473781d107960d7c6eb809711de091a1b2c54b0a8a0264069405784e60bb402b433995562d12194cb61024e1c5409442d9800601ca14dc255003908460a18b6083870aec6378cab060a135c14d82108007000c32086391a2e06020a8c4f112e9037608c8150800703742c581c309ca2e9c2e980dd1c460bfc68d858b0ad60f0c11f800305b22b143b6874b0f721d6c26382b283870b440f340dd81ba162c2b585b70b760ee41948b851b9a070a194c277026e344c189c643012d070e1dc8277053e06fc29640dd84ee0ce406e8cdd02c33a441ec40dd81ba162c73b40dd84ee0ce45fb8d2d04ee0f62001c58b0ad602c411f80bb08fa0b4416c8b85072a05841ca8b8508fa2d5c0b18b610eda1d340a380dd0005058616881df1d1a2c3437380ed028e05846ea8b61062505862b585b502c2070c72843138d32291a005c00b05410b962c580b0857f15dc49f42b5807e0f1208ac037022a370a147c4c708c109f62bc8f06825302fc13e8128851b0ad43be424384a61d7a11cc2550ed9088e09b8e31012d075e2ac842503ae1c020eac58b03cd06e62668b3110f61cca08bc6bb0e7a0d9206fc46d07de1ac2056ca250c822902031c4250c2100fe21e85ed09a62d84262803f0f022174679403f887a134c26284db09ba11f460f81630372122c056822301a2075431f887109a602b42ea8163079a154430e8b6117120ba4328803f068635a415d8c1f0a92045c11c806301bd045e15d87d10e921d1c20f895713c2270408b8a7a8447058c60f84d316c213142f6822310fa227c67942398fba210c3a7841f056a1dc2111c4d303ab1d3419f8147123e17344c78407047106e631f843d0bda025c0dc876b051e0d1a0dcc5ed09a62d84244804117bd06ae133801c834b0c0462f416b98123144082c603020905a618c83e8815b1724226407983d636b200eca0d003a058a038c47d088100e62878415198d00765068149029625fc534801d14ae090c111876c803b01c423e8f9d137e04fc4ef80af029629a40a4897f083204ac056828d003a005c0b5883b007205d423d824900f20e44536847f14e2043c3908169005e29bc25883f106f90076038847d034a007465b8a70803b01c47ce89bf08fe29b420c84a3094203dc0a58149015a34dc10b897f027e277c0958197003a2c446f8853b0b6e29d40ed87db1bd629bc4aa853100de19e43428e491c9e325453281ab133e043420982be834b02b410b80711f3a26fc09f89df029225fc0a5841902560e4c0d28a7108fe29b41d583af14de29d42988cc10cf239247278a6503561cd452783a5049106960a58149083204fc4ef897f14d20edc1d983ad14de29ac53683571bea0692056c419032604fc0a5883b015905a601b83b7076629bc5358dff06ae) (ReplayFast.packedGroup 6 0xfec5ed8367016200bc360810d0d1229dc06581ad03620a045d88a67151e07c46814041806200544e2801713421fec40c4035806200145458015138a11fc1cc8017134202ac3774031883a001454580171342113c760845308ae2a341f18810802300344c18005151600544e2801713420ffc0188409150611fc3fa812d13ca0044229806e802300540028a8b138a1024541847f07fe005c4d080311442028c05580f319ae0044540813b19aa1b42018c00515160e642048a8280230ec404d400d800a2a2c00b89a1002a271400683930746128c2528a8703ae2062006c0411506010c5438a2102922ddc04a8015002e279400883ff12d6256c0478071000a2a2c00b89a1002a271404d80ab01e600d466b809306aa0032008c095000a2a2c00a89c5002e268457b8c87002200c44ad824f011e024c04dc19d043604340174093815603cc7278214811f02545a74043800a2a2c00a89c5002e103c5108149190e08b44ad83b107723b0411840419442105c04a8df90292216457b8dab12b6313c4f2804300820eac1164041800a2a1c3d3807107ea02c41f6804080e3001400a89c5002e26840798a811d820f5406640538266009e7368a7e800b009c0298a8714421cac4c181630256001415b87eb14ed009e038802700a62a1c00a89c5002e268405580f319ae0e4c1cb8a83091232dc51040719442014c543808501163a840a48982804f28843fd844f00a600544e280171342026c013802b005a0eb41dd8a83011e01c45d0408f951e2a1c00a89c5002e2684079868d0d221a0c047809314ee2e54063408f802e0054047808b1442256c4c18e69029225aa04dc44f1442043c25c4005802a271400b89a1015603cc23e848901c62a0c3488397000901be25f8a8c80a738dc510404f9cb6035200bca21016e006c5108015138a01bc4f280a9010a028404a809b003a260c4ad812d009e2a2c07b83a301ea0ffc2008a830dd62a0400b868d0d2219b433d8d8d00a609446604017803601bc4f280a9010a2884050801d012a260c0278a8b074603d41ff802708022a0c1c48017002a27140968025015e102c07e8cc11b86085c0c98a5c81fb2884054809b12b6006c03789e5010a028400e80951306013c54583a301ea0ffc2008a830dd62a041ea802707120d5433c86cb0942120207ac015138a04b40578c7b0cf21a3c7278db1035e068454180df951e2bac52e404f80de279451080a9012a026c2b1895b1306009c20e801b002a27142588677089e1194540822519c60ffc200804f15060d546ed40a9910e2882037cb771441006e5108163144204fc4f280a9150601bc00d8a2100121e9a037c497092600544e280af00de2a0400d8a8b073e11f4510810701b6037c09b8291081603145288691051629dc0bf8ca6815300544e289e5015e01bc540801b151611f4510810706ee1b4c054844f08aa037c0ae840b039217d430186910daa04ec2bf80f5077e2adc26f87e10fc615742df40f59442107c05bc009150d02a60378a81002a2714057801b15160e7c07b847d01be102c34986c90951006e0378a8109122a0c1ab801b08d6030c2458465089e00544e28347016e0a2c5288a7701ea06a40f28a21027e1a8446b8a87071a256a037ca2100de11a41d98107097101be054895b151611f4510810101fa01bc35089e480df288400a89c5020e02bc01a840b0d2219ec037873681fb2a2c54387a7074611b407e406f9442041c0a4814b130629fc043806f1b8e088452e8a67014206d401783a907622a0c6e28a868203288406f89e50d4224743d340fd802a27145108d9d13ca02bc54580f708fa041c543808f01be102c3488665033a0b0410d40df944200544e2812b025a387404a89828153288406f81070f4e1cdc27486728037122c00d4051876603e425c40159442051434d8a21028a0054028895b011e209c5434015802a256c028c27d1441005613d8a77151603f409c89e5144204040a280511506126410c8e070c26005405489a119262a1c15c80cd07aa2a0410d8cd6857329dc54580fd089e3b046ab821b1bd2260c32b83d11c79014609c89e5006a09ec53b8a8b01fa28840a28399057219ac332866f0d0e01441e882bd089e307c4d08ec11b5e3a9c528828106e50af613d8a77151603f41cc82b90cca1a1c09c89e51442051464a8c1f13410ae609c89e5006a09ec53b8a21020205140d681b1183e086c5338a8f049e2b5454341398272288213ec09b0aa909ee510814518e6009456d424f95023b04394421b94ee06a410d8a5084330e8c10c8c93150d08c65478a8108fe03dc1cd82310d9e1bb425442318462299c1cd837f0276141c284852507fe29743798d51010e260a118c39b011a06bc379421b94ee068c0d681b114ba299c5478231002a35ec6e4823104f6034415041ff83fe20f210cc399073e2a0c1ac8a80819b033464a4111822212da04fc3e70762027c72e41d7825608b20e4cdb10d5211fc1bf41c39d2213040c041b982aa0f3a026c04d0f9206e40e481c30f5906e63d081d70efa17940dc41d7839210fc3d08219030217d40eb4219839220e43c441d78af22dfc1e241c9815a1f2a0e1c823099d033e0c0833e815b01343e480ad0f42086c067876d09ba1edc0e186e30dfa133455a41c38b2e0ef42bc840306f21efc30084210dfa)))) (q (q (ReplayFast.packedGroup 6 0xc2c03f401b89a22d8421780590092006c1f38e110531006e2688757000a016403684ef0e9a15ac1e18b610eba01040598c1f0d421c2405a858f0b4a02a400d82d306890106268805900922abc23a8137061e010400640498ad60f0c5b084d100b201b43ae842f06d200145cf805d0e9a13bc0288329017e04a415180490b1e21d41a2870880db05f43e9405d885e2d8464d8059155e0dac1b480050786137c3a181230242054c56782d700ba01b40bb8175015603e2036c76d00e204440f08131043901765b084d109be017202cc42f06d60da40028b61078610fc26880590e9a138c26f87431c16054c56786eb05ae1db4036808500bb01743ab408588ce15ac1e182ad013e16b40ba81790a320bd2036c56b078601b43ab829d085a05d40b88381048101b61938e4303720fcc110815112f1016621783690ad600145b084d1025601643ab80491c1e384409480250046029c0368085015e02cc7048e51147502be2688b610ad610bc1b4812b0eae01247078129014e021426d8023019202da042ce111c8636fc21f84ef010a0e72053c051049501b65b084d1025601643ab8e111c8636fc2b58049085e0da4002843f00da136c0c4808580fe011c01b80a70f32088c134830c80db2d84268812b00b21d5c7078023000a02bc27780c909a22d843ab8e111c860fcc7078085004600942178369025615ac02481291b7e166c1e183d1016e02cc3cc8e09047e06643b6828f04a225e410f806d084e298205bcb610eae38442178369087e347423b81370da614442c481e7008e0e14186823a80b310bc1b4856b000a2d8408983c309a210a42d182ad09de080c0e38047025209e423b805108ea04dc3c4877d0f92159402c4051895a0142057c42f06d215ac5b083c3015e10a42d182ad09de080c023812904f211dc32640af81e210bc1b4856b16c21d5c0248e431c1e38440948025015e02dc028c48b00a102de07880b7019302e469440b781e20b0417940af81e215ac277839d102608dc02388f50f3218aa055c66303cd02a64a981eb003902863e2800500c21f2a002c4dd015e001401d87c4800b138426880a10efa00142f680af01562d840548127016d02ae055873105fa1f22055c363015502de5b083c3087e333c01184371c1902a605780050bda1344050877d087e13845b081130f120e1418681cb04e60b3c35d8705016e11cc6678f37015102de1b185e8815f02843be8b61022610bc0ea836306d2071c0238789070a09cc16786bb01571c142f4400589a202842728b61015615ac21786950b1607541b48047070a0c3413c814308ea18e400240ab89a2028405584dd09ca1d3421f84e1016e11d442e835d0ede02ba05bc0ab09ba13943a684e116c2349469a8be717b21bac05740ab89ba13845b0859b007611d45f38bd915f23cdc3758be31d4610dc6ac8320815310dc11d40a1826e10fc26884dd16c202845f384790496383c1e940a189a213740548b6109ca2d1c3a684e106d61bac05587450222198443c80af0d2a0282057c79f0f6a2f8c71c80e10f7a14844e540ab96c2139409b847501a21f142b5858b00060a8a054cb6109ca134426e8b47026e1d34270859b00762f9c5ec86eb0f6e2f8c71c87a10f7e356407089ca81430c2c001830e8137099c5704095968a2c7c67440938ade2c5458b80930ca20c1c103876c81272d8458b811305d60a0a045c60f0c9e0c24490800c80cb289c4d8847f1445015604581370c4a15a43148301178a015419f87970f8a138c0264055811632ac09b86250ad2023c19d81630c522f1403284e708620a6402a819f018501960b18cfb0532092c032816300aa21044c98794811f099c00e876d0472090a045c62919562f1418081370c4a15a4047809501261f1404584e90135024e3e280930116026c136829916f6007444c8238813701341958a2a811f04dc31285690a7e2f1432384e50c06058c0478b470e9a1384384843101b2392a04ac1370c4a15a465580939a763d143e2801d04ae1d82047c1370c4a15a429f8bc502c6023c32386030e9a24c40768c1510d60a62047c1630c520c04045c74d131e28aa043c4291d7101c6186801480df02042c680d280a7112c1b0404385da0952018c2d1006101060f18204807308ac0b940378aa2123a01ac3370ed100c616f82da804f07dc163401785521eaa00ac38500190046073810501d90036510800d010a057c4c1808b010e0224543895b14ce004400a880d08190056163824d03ea03a2008c5a504260f84166400d804e29dc0028a8b00221284510800d130600544e28017134202ac7bc801d006204ac09f814b0816279453f8691006e0884319403182c62882013ca21002a27141558026802300544e28017134202ac07980c9000a2a2c00a89c5006211fc541847d00222a1c1d18017134203cc3438665006a29dc14381a3035a06c45288a5d14ce2a3c0b78517032a00e40ff8aa3044e02c201ac015138a005c4d080f3000a2a2c0088a8707461a1c332803108fe2a0c23e8a211ef200740d781a101bd00c60028a8b144200344c18015138a005c4d080ab00621a043458053081500c600a89c5002e32844d0401194420044018803515060eac0028a8b002a271400b89a1015603cc05187db086615ac1e8804108fa128c37583891ca60d6c54083550b12) (q (ReplayFast.packedGroup 6 0x3b3c22084bb02c60d440cf8313144d012e2cd8137002600042778163033e083461185f50096014409b87cb0c6a1cf439d87390d5e1acc55d87890f7e2ebc3b083051a1e286438180710ed9014643784bf0349012e2b4833f108a3bc40d240378c820f3c3f5890c80270c743a640018002004c30f84e302c6134c26d80728027000425f84e309c200dc0d2800109a6136c22080130fe6138c0b184e10e9a0d4419f85cc806f018c3be40138026000426980630efa3dc40bd401389b6004c00084e302c61384031877d009612fc20b8c5f067e017403287b680270004271816309c2018c25f8013067e317c3be40138efa1d3402581468003018c27080010ca201543be400189c601e427084db00c60f242b4858d0efa004c655800080271d344c780511a0e11041a880748003018c27183c900f215a42c6877d026e02c470982790982000400289128003018c2718163079201e42b4858d0efa04dc15180c1016209e400984e10e9a263c70984db083611041a88285148626644a78a2704de0b840008a2f06da00da03cc4e100c621bc3be40758682289c70a838b0a71018e03a806305da1e22031c07509b61384031856909c6058c14083c900f20d0477783071a1611041a88a1c80f301d4270806309c6058c14083c90faa28643e5878907be0c1c14481a70ed901d627083c900c60fdc0cd876d0f960f7c353876080c7138403184e300ea136c3da40758f8e1d3419285f90c6a1cec3598c3e80c7138c0b184e10b3619443e5806309b615c458a807386a207e2038c275031a160458d406f826e2fdc06b8e9080d31c245e58930808f134c028804705950056183801480a7099c14d404f81420f6a026c04d0f2d011e1758f21070900be0568796805b1d4c038402b825e2842014c59b17c1009e0158c75078d00860138277003200843c1802905cd009e13b8019004216f41b88027021600b40128def00420352016c02f10c617ba013c277003200842de88671bde0a82010c02d04ee04dc0618021004e00b408582770142006409b8441049623d422f85eb1c02197c04b8b0b00f63c24259864309dd0086016827701420b9c6f78020805b00640168298808309dc09b82e309760c4a016c02704ee0284016806907b500c625f8e90805b09dc55c82770043008414f402784ee0a8405080271d220b9c0ec8e96804f00640138029897e0a62013c277054202846f7401984ee00642d285ab005209fc1734019808200b40048d1b004e0064057827701aa00c462a82e7008e0a5c0278a4d13ea140c519404f8fce01fa023c0d51a2a0a04315807f001a007471d8a4d148e26744a981af074e023403c40318012010406a802d004e006405785a70062011c14b80d504ee0a0403f800d003a26744bd8d151376031c3438671009e254c71d8c5c809f02244744047805a002402080d5038a009c00c8277054a10ac2774041808200b60048277011e00a462a83b9008e028c1ca882b005a0a7a023c08f0052002462a83b903ba074c13b80d518de218c0e28185054901060518adb0b5e1e4a004c0270032193413b8041008e013c0ac8008808f1ae41a84009808200242d980af008e26d2027c1230081011e13b84b303ba3a1c09582c5140e28741a48a2702b6055441f897713b204544fe4041804e02bc004801900fe09dc7654031880e0264104806e801309dc051800919920a82016c1bf111d009e0138643004e000c272807304ee18042e98019161630742a88029008e18e462a84e11ca63ba41b080250c760f6a013c277026e344c04b4023830a0f6a00cc277026e098c26f80230a8609dc00c82e7161621147784023803204c413b82e7161621141a180b11c9a0104054807d07b5006601484df03b20d0c26f802304ee3074029802d009e00940ef81dd0032008c26f8737183a1c940ec83650a8a009c018874c80a71cdc160834a804f04dc6878d0b004d013e0598411037a0a82018c64d0e1100a613b80a5014217aa013c433010e0e0a011c277026e00a40118027016a15440ef81dd177a1124302805301ca01d41ed85eb18aa399c0278109014e00c2027c1d3009d01d613b8137177a18140ef81dd089207640e9855100ea02fc14f809f016d02fe3028551004600a409b8c791d2602de62a8e67014f125c1b0405384ee04dc05a8bbd0c0a07640e98027004600a405b8c1d014e31e47498c551cce09dc09b8bbd0aa2011c24b8052814f02d40ec827703a6009c3c9829f020e029a05bc6e5016b09dc17381231e5e09dc173802907b601f42c78e4d048e130c098407d84ee0b9c09b816f15b218140c280c106f9009e0118277026e168c2d985a9004e042415284db016a2c2c173820319da3a1c03e824702de2b642248c24816b00a40e980b4804f00a413b829f004e136c23140278b52168c01385b3026e193431681f3070e02d60ee8184815f09dc1eb8277026e030c08c40ab838a17ba054c1b703660a7a053c09f01a902860e081ba811f09dc259404f84ee0a7c19b809f11020b9c0478277053e027c3c98c550012013a04fc0a51a1102163268753001901c6185800c80db00143cd405d863e3e0a02cc31b0ed9014626982b48093076c135818f0491010629f8134803734b43f4401380260a8a002c76116c20f0c21f84d1000a028402c8aaf0092006c26f8e0b0246) (ReplayFast.packedGroup 6 0x58c03a80210a4e356c526401185f61d82001ce9105d6000c031831f00221d6437b8614802315943d685e31869000e095816304ee3a4409b8003008e0154027800f09ba3104028876d0942094c07780e1136a26ac603888904c9000e13b82eb000631043e540038256058c748876d0036131c00884cb099a00dc3ac878f04a6000c04d401b9d220acc3b2875909ba2ff43ad4011810e01b403d400980c61e2417880110f9600243b681cd0b0a1afa004c0110f121f2c01787c50012081c21a87968023002401787c50036097c0e7858b0ada078c3c482f109ca1d340b18043026e079c1538049007a0e8400684dd003a18dc03589530f6e0a54231808d17fa0044019401b805e1f14272833d003500be3c4802f01061db2017c04b0b3600240fd84e1005d012e2ab878900961f2c04a84cd0f2d012e3c480830eda166c038805702d21e24004859b00e2022c02b81ed0f6e016c7828573026e0174033804b01462a44268838e80cf0bc403386a50d6e131c0898b0116c201dc548405b9e0a15d43a683c305e2166c038800d0aae0c443a1805b003a028c35286b50f52142c3ce405782560cfc02b4049811200f2021c77d051a010a01ec00900fa01cc2b6858b0036097c0d382071df601241e68703023e064401e8601012501f63c484e50e9a0c5c5f540578256263c5f5401b8f121db418a801b09ca2faa00dc58b0f1200242b682f109ba13943a6816305de00f409b84e10c7201140a182dd028d002600480570035002603a800880af019404286410011006e032878909ca1d340b1807c802f216c00d400f801e190c27284bf014d003e31c80570c06003c00b84cb0f59005e22083511541003e31c86430c02180c2ea809f18822ddc05587eb0e8a092c3978017032e003c272811d1335027e32180370c72190c300860316ee02ac3f587450e5e027a055c6390c86180c662829901d6393438486bc814f18e405385d50b9231043a6876d01c2138419880ab139205ac1ba405789ca18e43218beb063a015a055c09717960ba2053c6030f6d029600a80010019028e02387b10bc610ec29a40a1827a2fda04fc199002d026603a800c80f301e40d5409783b22fe2003c277000d024e0b282228123018402a408f867e033c17f8d12800300044a2408580020212035c00100d5022600086cc810f0004291407d800205b203dc0011ee501e600087e480eb000432640738002194a038c0010c9d0196000830a80c700043e4405780021f8202ac0010ec5014600087b8809f00043d7404780021f3201fc00109b100f60008308806f1c2c41d85f316720ba2016c4bf0475008e000877d02ae251462b8936803f00045868201007a14ba00ac001061d004e027820a801300b4000c001007e1eda000c00900021e82004c009006e18bc3288013002a15c46198b150efa1eb43ef82590f1100560048001005e002401b862f0ca2004c2b784d507862b4c36381230029002600f85690046342c1758009006e0c643178001007e1edc1ef80470c6a045c39d86e30f421acc2c1811b1a221d8423f8f2d04e21df2023c01f001200dc18c80010bf218d439f865b0f42107c27d401f806e00fc00482c500461edc31780010f421e5c00f809280471eb401b8023007e000402380511955011e3d68037007e0004023805189aa1e5c11487b6808f00dc317802300120c8c17581ee804700fc00480370f5a0c643be82ed10da1eda00fcf2d000900263c48009002615a400f876d006e0ccc39d87410d56197401f802309a63ce4685876105d60a341a7403f89be004a011c7ad00021e8401b801302460d443db863102821e5c3df84d507861c2c2d84009802615a400f8123006e18bc68d830104ee3a4466e80090966152c0b0802301563d0201bc7cb09ca004a017c04d0f89004e009800102c6011c01b803f09ba190432487c51a2e00bc01d84d5158a289c1078350807f00dc328800109de011c3a680130f421f2c048873d0e7e1b8c32d869f007e1e5c26a83c3088a08fc0898ad70ed900fe00087a10ad2011c3a68ab50b0e13243b687ad03b2163c13f803e806f00dc0b1800100a2137402a87c5005e00ec5238aaf06a1015634a844106a20aec1468a1480a300043d0804702c6004c27787cb012228ac39f865b00a21e5c0268ab50f8a13242b48b150f59014626a844505a63bd2023c0370efa058c0008051008e0a4c3d687a10f1209cc176805509de1f2c2c18a4b08b6132408984450f2d015614984dd00e5011e01b877d02c6004c000878905da011c32086490c7218f450c87c50c321874017821100a9011e01b877d0f1209cc00087a10e9a004c3e586510122015c2c187390eda0cbc55d858f0ec2011c0fe87ad0f2e1324031405182c6004c00084c709aa134c028805500c71e843cb80ff0f950156320806280a312f426984d5098e00dc3be80130002015420e84310ad2014427782e50f120d440e384f50a1a0b22028c055083a131c009800109ba01443d0405589aa058c00087a1187a1e5a028c6e90f95012e3d287c306f21eea01bc04b002600dc02886511dfd00de0b1805509ba012c09b8013000228ac31e863900c610fc269872d030213140a1856f0c3a120c218803680c713742208351144d015602580010c822b4c218816309062902025c1370026166c025869509ba))) (q (ReplayFast.packedGroup 5 0x285c09f814b029234ec62b89e314f2260402c8217006a215c00f89588027002c15d828d02c6285c0b1800b05760a340e9804f00ea0224024804b00ee004c07d8071008a01ac0128055030d004e3a684c30699002e0e98e9105fe2c2c005804f0092006400e806700a607440378f4b01f6009c034805106be004c067851500f1009e0e982ff00ae2c2a00ec00b009e074c17f8b0b1d22010c0aa801383a60bfc585806d0685002e00580a102c5002e0188f4b05fe008400881d3161609dc74883430016096c11a83db098608ca005c1d305fe2c2c01080111e960d0c13b8e91004e007407d823d0102004c0268183082e01746f78e5f0c0e002a00ecf4b004e0bfc010801103a62c2c00e8607011d00767a5802705fe008400e81d3161600441a1827715ca02a4014805d1bde29343c9800b0b3a19dc06e8a4080530bfc010801100fd009e0e982ff161600840088f4b068609dc7488137018a030c040803b0caa34145728027005102067268298809b2584026403b80763564526407180e209145dc407d8022002203dc075074901e677c87c48023166c008407787221f1200cc0190f8901ce0ea87c480e30b943e2402180421f12036c2d90f8901ae1db87c480d302ec3e240679db21f12032c2d50f89017e15387c480bb166c61b405b813a1f1202bc8450f89015635187c480a739c43e240519c8a1f12027c59b00e5012e2c587c4809315b43e2404384be1f12020c5b30f8900ee2cd852680230044039803c80231db403980108007003c0c08041087e000a008c4e509c2004402187c509ba00ec10b874d0092130c25f8163053210c421b8573017a0ed403440498092058c3e2867500be020456583e506dd012615d8c51051a285a008c043042e004403c40438f8a010c00781c280230dec0084043842e014a00fcf3d003d01060208aa6807b003c59e40338292313a011c2eb183a008a00bc00906960aec01980171a5a39e413b883f007a26bc15789f8807b0d244d582af13ed00ce01980b90696040c0a780e6806700f40198022807b005c1a58043007a10e415d4043802e280400680730696010c4a380b9009223b43b089710ada05344234049869628044a3810303d22f544f740438256251c0818261026e0b0c0de885b13de07a43b0403d85c60022019cc1d0011005e50c8a03129207ac003834b0066015400b80088067280c4a481eb000e01545fb8008805f001c006401b80ca060400a4011802a0032003c00905f21df4008800700363d2c3a68e9102260cd2003c2eb1d220494003800f0f95006e004801105f21df41758e91024a001c0078f4b05e20ac43db81371846) (q (ReplayFast.packedGroup 4 0x14001809917d6136c168834300ca1e8412e8796800300043e54005800a01f40238091001b002c0044005809e001400480110f950016017800900c20f2c3be82ff0ec1000603e8000800701d402780018012004c27280030982003c0c081630096130c0348001002a12fc11d800d00820b1c32080168007001400480030c8200dc00d801f007d006e27281630035000e272874d0012000c00e84e109ba00f414680250036314447940258066285a00fc4e109ca01cc04b8008803b13943a6800900060aea00dc4e50e9a006c32080090006006200dc4e509ba1d34009800506a2159a009cf17000b00140078008800b08bc00e843f000a002427284dd0016006400f801b0c823062002c01d000a08bc272874d09ba1a6c00c8919051a19040154005803a00241178013087e130c03b801b000a137448c87450efa062c0b34005803a00242618077000210fc00d822f09c2137400f80051026118c0164013803a10fc00980091a6a00e400fc01f0c82006600c8008803f138400484e50e9a002c00d80010fae34641e0802c8027007479b810700120cb406d870b0025007621f81810011006600580a48027173c09b82e7002a002e0e980130016004402f400b8026002c14682bb09c601ea009c0130032139403a40198026002c15d828d03c6) (ReplayFast.packedGroup 2 0x3180070006002c000862f09de000400680090c5e001400784f70e7219647ab8c5b098e01d402d8796801f17ec000400d801a1d82005c00900161d842b285e1000200243178075003209dc2fd8ec50eda16142df8123000a0bac011814b0041000e26f800900021d3419280070c5e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok21404 : (runProg 6 (evenMask 217) (s21404,get4 s21404 0) p21404).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H4_R1_H3_R1_H1_R1_H1_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z141 := (m.pinC 3 0 (by decide))
  have Z142 := (m.pinC 3 1 (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z158 := (m.lowC 3 0 [2, 1, 7, 11, 19, 35] (by decide))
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
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z253 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z257 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z289 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z291 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z307 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z327 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z329 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z330 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z332 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z346 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z347 := (m.upC 7 0 [5, 3, 39] (by decide))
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
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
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
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z640 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z717 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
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
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z750 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z752 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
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
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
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
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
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
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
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
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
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
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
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
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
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
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2442 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2445 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
  have Z2723 := (m.upC 52 0 [53, 60] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
  have Z2735 := (m.upC 52 0 [36, 20] (by decide))
  have Z2736 := (m.lowC 52 0 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2737 := (m.upC 52 1 [53, 54] (by decide))
  have Z2738 := (m.upC 52 1 [53, 48] (by decide))
  have Z2740 := (m.upC 52 1 [53, 36] (by decide))
  have Z2741 := (m.upC 52 1 [53, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 48] (by decide))
  have Z2744 := (m.upC 52 1 [54, 36] (by decide))
  have Z2745 := (m.upC 52 1 [54, 20] (by decide))
  have Z2747 := (m.upC 52 1 [48, 36] (by decide))
  have Z2748 := (m.upC 52 1 [48, 20] (by decide))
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
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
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
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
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
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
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
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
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
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4037 := (m.poolC true [13, 59] [1] 0 0 (by decide))
  have Z4038 := (m.poolC true [13, 59] [1] 1 0 (by decide))
  have Z4039 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4040 := (m.poolC true [13, 59] [2] 0 1 (by decide))
  have Z4734 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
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
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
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
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6066 := (m.poolC false [6, 30] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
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
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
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
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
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
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [6, 30, 43] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  intro h14 h16 h32 h60 h64 h78 h91 h96 h109 h111 h112 h114 h124
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u45 := (R u109 Z2295 109)
  have u47 := (R u111 Z2401 111)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u125 := (R u121 (R u117 (R u109 Z3148 109) 117) 121)
  have u2 := (R (R (R (R Z4037 u14 14) u60 60) u78 78) u124 124)
  have u66 := (R (R (R (R Z4038 u14 14) u60 60) u78 78) u124 124)
  have u3 := (R (R (R (R Z4039 u14 14) u60 60) u78 78) u124 124)
  have u67 := (R (R (R (R Z4040 u14 14) u60 60) u78 78) u124 124)
  have u27 := (R (R (R (R (R Z4810 u14 14) u60 60) u78 78) u91 91) u124 124)
  have u48 := (R (R (R (R (R Z4886 u14 14) u60 60) u78 78) u112 112) u124 124)
  have u50 := (R (R (R (R (R Z4891 u14 14) u60 60) u78 78) u114 114) u124 124)
  have u49 := (R u57 (R u53 (R u50 Z2512 50) 53) 57)
  have good : Claims4 f s21404 := ⟨⟨⟨⟨⟨⟨(R u1 Z12 1),Z5331,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1116,(R Z7424 u16 16),Z1116,Z1116⟩,Z1984,(R u121 Z3036 121)⟩,⟨⟨(R Z332 u67 67),(R Z6098 u64 64),(R Z332 u67 67),(R Z332 u67 67)⟩,⟨Z1288,(R Z7747 u64 64),Z1288,Z1288⟩,(R Z2210 u47 47),Z3412⟩,⟨⟨(R u68 Z577 68),(R Z6490 u64 64),(R u68 Z577 68),(R u68 Z577 68)⟩,Z1533,(R u121 (R u117 Z2551 117) 121),Z3763⟩,⟨⟨Z895,(R Z6991 u64 64),Z895,Z895⟩,(R Z1790 u3 3),(R u53 Z2819 53),(R (R Z4798 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u4 (R (R Z158 u2 2) u3 3) 4),Z5704,(R u4 (R (R Z158 u2 2) u3 3) 4),(R u4 (R (R Z158 u2 2) u3 3) 4)⟩,⟨Z1137,(R (R Z7452 u16 16) u64 64),Z1137,Z1137⟩,Z2033,Z3203⟩,⟨⟨(R u68 Z377 68),Z6190,(R u68 Z377 68),(R u68 Z377 68)⟩,⟨Z1337,(R Z7845 u64 64),Z1337,Z1337⟩,(R u48 Z2243 48),Z3489⟩,⟨⟨(R u109 Z640 109),Z6610,(R u109 Z640 109),(R u109 Z640 109)⟩,(R u32 Z1561 32),(R u50 Z2667 50),Z3841⟩,⟨⟨(R u4 Z976 4),(R Z7136 u64 64),(R u4 Z976 4),(R u4 Z976 4)⟩,(R u4 Z1834 4),(R Z2883 u64 64),(R (R (R (R Z4856 u14 14) u60 60) u78 78) u124 124)⟩⟩,⟨⟨⟨(R u65 Z212 65),Z5954,(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1175,(R (R Z7478 u16 16) u64 64),Z1175,Z1175⟩,(R u121 Z2117 121),(R u111 Z3247 111)⟩,⟨⟨(R u65 Z431 65),(R Z6318 u16 16),(R u65 Z431 65),(R u65 Z431 65)⟩,(R (R (R Z1445 u91 91) u96 96) u124 124),(R u111 (R u109 Z2334 109) 111),Z3613⟩,⟨⟨Z736,(R Z6716 u16 16),Z736,Z736⟩,(R Z1603 u96 96),(R u117 Z2738 117),Z3886⟩,⟨⟨(R u68 Z1013 68),Z7242,(R u68 Z1013 68),(R u68 Z1013 68)⟩,(R u117 Z1903 117),(R u57 Z2914 57),(R (R Z4896 u14 14) u78 78)⟩⟩,⟨⟨⟨(R Z277 u66 66),Z6022,(R Z277 u66 66),(R Z277 u66 66)⟩,⟨Z1221,Z7619,Z1221,Z1221⟩,Z2173,Z3352⟩,⟨⟨(R u27 Z512 27),(R Z6398 u64 64),(R u27 Z512 27),(R u27 Z512 27)⟩,(R Z1495 u125 125),(R u111 (R u109 Z2441 109) 111),Z3683⟩,⟨⟨(R (R Z806 u78 78) u112 112),(R Z6880 u64 64),(R (R Z806 u78 78) u112 112),(R (R Z806 u78 78) u112 112)⟩,Z1706,(R u53 (R u50 Z2760 50) 53),(R (R (R (R Z4765 u14 14) u60 60) u78 78) u124 124)⟩,⟨⟨Z1070,Z7347,Z1070,Z1070⟩,Z1954,(R u57 (R u50 Z2951 50) 57),(R (R Z5054 u60 60) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z5379 u60 60) u124 124),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1122,(R Z7430 u16 16),Z1122,Z1122⟩,(R u111 Z2008 111),(R u57 (R u53 Z3110 53) 57)⟩,⟨⟨(R u4 Z340 4),Z6122,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1305,Z7759,Z1305,Z1305⟩,(R u111 Z2220 111),Z3420⟩,⟨⟨(R u68 Z586 68),Z6506,(R u68 Z586 68),(R u68 Z586 68)⟩,(R (R Z1549 u78 78) u96 96),Z2623,Z3789⟩,⟨⟨(R (R Z915 u66 66) u114 114),(R Z7026 u64 64),(R (R Z915 u66 66) u114 114),(R (R Z915 u66 66) u114 114)⟩,(R Z1813 u67 67),(R u117 Z2833 117),(R (R (R (R Z4823 u14 14) u60 60) u78 78) u124 124)⟩⟩,⟨⟨⟨(R u68 Z171 68),Z5749,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1157,(R Z7457 u16 16),Z1157,Z1157⟩,Z2059,(R Z3207 u125 125)⟩,⟨⟨Z387,Z6226,Z387,Z387⟩,(R u27 Z1346 27),(R Z2266 u60 60),Z3505⟩,⟨⟨(R Z646 u78 78),Z6638,(R Z646 u78 78),(R Z646 u78 78)⟩,(R u27 Z1565 27),(R (R Z2714 u114 114) u124 124),Z3868⟩,⟨⟨(R u4 Z984 4),Z7183,(R u4 Z984 4),(R u4 Z984 4)⟩,(R u68 Z1848 68),Z2899,(R (R Z4863 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z219 65),(R Z5970 u16 16),(R u65 Z219 65),(R u65 Z219 65)⟩,⟨Z1179,(R Z7484 u16 16),Z1179,Z1179⟩,(R u121 Z2125 121),Z3292⟩,⟨⟨(R (R Z462 u2 2) u14 14),(R Z6334 u16 16),(R (R Z462 u2 2) u14 14),(R (R Z462 u2 2) u14 14)⟩,Z1469,(R u48 Z2359 48),Z3620⟩,⟨⟨(R u111 Z740 111),(R Z6784 u16 16),(R u111 Z740 111),(R u111 Z740 111)⟩,(R u32 Z1608 32),(R u117 Z2744 117),(R (R Z4740 u14 14) u78 78)⟩,⟨⟨(R u53 Z1027 53),(R Z7264 u64 64),(R u53 Z1027 53),(R u53 Z1027 53)⟩,(R u117 (R u109 Z1911 109) 117),(R u121 Z2930 121),(R (R (R (R Z4901 u14 14) u60 60) u78 78) u124 124)⟩⟩,⟨⟨⟨Z289,(R Z6042 u16 16),Z289,Z289⟩,⟨(R Z1232 u96 96),(R Z7659 u64 64),(R Z1232 u96 96),(R Z1232 u96 96)⟩,Z2177,Z3359⟩,⟨⟨(R Z541 u67 67),Z6418,(R Z541 u67 67),(R Z541 u67 67)⟩,(R Z1499 u125 125),(R u111 Z2445 111),Z3721⟩,⟨⟨(R (R (R Z810 u78 78) u96 96) u112 112),Z6927,(R (R (R Z810 u78 78) u96 96) u112 112),(R (R (R Z810 u78 78) u96 96) u112 112)⟩,Z1743,(R u117 Z2781 117),(R (R Z4775 u14 14) u78 78)⟩,⟨⟨Z1088,(R Z7387 u64 64),Z1088,Z1088⟩,Z1965,(R u57 (R u50 Z2955 50) 57),Z5105⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z5528,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1126,(R Z7435 u16 16),Z1126,Z1126⟩,(R u111 Z2014 111),(R Z3179 u64 64)⟩,⟨⟨(R u4 Z353 4),Z6150,(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1322,(R Z7781 u64 64),Z1322,Z1322⟩,Z2225,Z3427⟩,⟨⟨(R u68 Z592 68),Z6538,(R u68 Z592 68),(R u68 Z592 68)⟩,Z1553,Z2646,Z3826⟩,⟨⟨Z956,(R Z7071 u16 16),Z956,Z956⟩,(R Z1817 u67 67),(R u117 Z2843 117),(R (R Z4840 u14 14) u78 78)⟩⟩,⟨⟨⟨Z175,(R (R Z5780 u60 60) u124 124),Z175,Z175⟩,⟨Z1162,(R Z7464 u16 16),Z1162,Z1162⟩,(R Z2077 u112 112),(R (R Z3232 u47 47) u64 64)⟩,⟨⟨(R u65 Z415 65),Z6250,(R u65 Z415 65),(R u65 Z415 65)⟩,(R u27 Z1363 27),(R Z2290 u112 112),Z3550⟩,⟨⟨Z719,Z6666,Z719,Z719⟩,(R u27 Z1570 27),(R (R Z2718 u114 114) u124 124),Z3877⟩,⟨⟨(R u4 Z990 4),(R Z7193 u16 16),(R u4 Z990 4),(R u4 Z990 4)⟩,(R u68 Z1857 68),Z2904,(R (R Z4867 u14 14) u78 78)⟩⟩,⟨⟨⟨(R (R Z250 u2 2) u14 14),Z5986,(R (R Z250 u2 2) u14 14),(R (R Z250 u2 2) u14 14)⟩,⟨Z1183,(R Z7530 u64 64),Z1183,Z1183⟩,Z2147,(R (R (R Z3315 u96 96) u112 112) u124 124)⟩,⟨⟨Z476,Z6354,Z476,Z476⟩,Z1475,(R u109 Z2379 109),Z3644⟩,⟨⟨Z745,(R Z6789 u16 16),Z745,Z745⟩,(R (R u32 (R Z1629 u16 16) 32) u64 64),(R u117 Z2751 117),(R (R Z4752 u14 14) u78 78)⟩,⟨⟨(R u117 Z1056 117),(R Z7296 u16 16),(R u117 Z1056 117),(R u117 Z1056 117)⟩,Z1924,(R u121 Z2936 121),(R (R Z4949 u60 60) u124 124)⟩⟩,⟨⟨⟨(R Z303 u3 3),Z6058,(R Z303 u3 3),(R Z303 u3 3)⟩,⟨(R u57 (R u27 Z1239 27) 57),(R Z7681 u64 64),(R u57 (R u27 Z1239 27) 57),(R u57 (R u27 Z1239 27) 57)⟩,Z2183,Z3376⟩,⟨⟨Z546,(R Z6446 u64 64),Z546,Z546⟩,(R u32 Z1504 32),(R u48 Z2465 48),Z3727⟩,⟨⟨(R u65 Z843 65),(R Z6936 u16 16),(R u65 Z843 65),(R u65 Z843 65)⟩,(R (R Z1762 u66 66) u114 114),(R u117 Z2788 117),(R (R Z4787 u14 14) u78 78)⟩,⟨⟨Z1103,(R Z7402 u16 16),Z1103,Z1103⟩,Z1969,(R u121 Z2982 121),Z5188⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u67 67),(R (R Z5660 u60 60) u124 124),(R (R (R u65 Z34 65) u66 66) u67 67),(R (R (R u65 Z34 65) u66 66) u67 67)⟩,⟨Z1130,(R Z7444 u16 16),Z1130,Z1130⟩,(R u111 Z2023 111),Z3197⟩,⟨⟨(R u68 Z367 68),Z6170,(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1330,Z7833,Z1330,Z1330⟩,(R u111 Z2233 111),Z3445⟩,⟨⟨(R Z625 u45 45),Z6578,(R Z625 u45 45),(R Z625 u45 45)⟩,(R u32 Z1557 32),Z2660,Z3833⟩,⟨⟨(R (R Z968 u67 67) u91 91),(R Z7077 u16 16),(R (R Z968 u67 67) u91 91),(R (R Z968 u67 67) u91 91)⟩,(R u4 Z1827 4),(R u117 Z2848 117),(R (R Z4847 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z202 65),(R (R Z5808 u60 60) u124 124),(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1166,(R (R Z7473 u16 16) u64 64),Z1166,Z1166⟩,(R Z2082 u112 112),(R u111 Z3243 111)⟩,⟨⟨(R u65 Z424 65),(R Z6302 u16 16),(R u65 Z424 65),(R u65 Z424 65)⟩,(R (R Z1441 u91 91) u96 96),(R (R Z2294 u112 112) u124 124),Z3593⟩,⟨⟨Z732,(R Z6686 u64 64),Z732,Z732⟩,Z1594,(R u53 Z2729 53),Z3882⟩,⟨⟨(R u68 Z1006 68),(R Z7200 u16 16),(R u68 Z1006 68),(R u68 Z1006 68)⟩,(R u68 Z1863 68),Z2908,(R (R Z4874 u14 14) u78 78)⟩⟩,⟨⟨⟨Z257,Z6002,Z257,Z257⟩,⟨Z1205,Z7586,Z1205,Z1205⟩,Z2154,Z3331⟩,⟨⟨(R (R Z491 u66 66) u78 78),Z6374,(R (R Z491 u66 66) u78 78),(R (R Z491 u66 66) u78 78)⟩,Z1481,(R (R Z2400 u78 78) u112 112),Z3671⟩,⟨⟨(R u111 Z750 111),(R Z6838 u64 64),(R u111 Z750 111),(R u111 Z750 111)⟩,(R u65 Z1689 65),(R u53 Z2756 53),(R (R Z4758 u14 14) u78 78)⟩,⟨⟨(R u117 Z1064 117),(R Z7302 u16 16),(R u117 Z1064 117),(R u117 Z1064 117)⟩,Z1942,(R u121 Z2943 121),(R (R Z4999 u60 60) u124 124)⟩⟩,⟨⟨⟨Z327,Z6078,Z327,Z327⟩,⟨(R u121 Z1270 121),(R Z7704 u64 64),(R u121 Z1270 121),(R u121 Z1270 121)⟩,Z2187,Z3385⟩,⟨⟨(R u4 Z560 4),Z6470,(R u4 Z560 4),(R u4 Z560 4)⟩,(R u32 Z1513 32),(R (R u48 (R (R Z2478 u16 16) u47 47) 48) u64 64),Z3758⟩,⟨⟨(R u65 Z854 65),(R Z6942 u16 16),(R u65 Z854 65),(R u65 Z854 65)⟩,Z1782,(R u53 Z2809 53),(R (R Z4794 u14 14) u78 78)⟩,⟨⟨Z1110,(R Z7413 u16 16),Z1110,Z1110⟩,Z1974,(R u57 Z3011 57),Z5234⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),Z5353,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z1117,(R Z7425 u16 16),Z1117,Z1117⟩,(R Z1998 u47 47),(R u121 Z3037 121)⟩,⟨⟨(R Z333 u67 67),(R Z6110 u16 16),(R Z333 u67 67),(R Z333 u67 67)⟩,⟨Z1299,(R Z7753 u64 64),Z1299,Z1299⟩,(R Z2212 u47 47),Z3413⟩,⟨⟨(R u68 Z580 68),Z6494,(R u68 Z580 68),(R u68 Z580 68)⟩,Z1535,(R u50 Z2576 50),Z3778⟩,⟨⟨Z901,(R Z7000 u64 64),Z901,Z901⟩,Z1802,(R u53 Z2820 53),(R (R Z4814 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u68 Z168 68),(R (R Z5714 u60 60) u124 124),(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1146,(R Z7454 u16 16),Z1146,Z1146⟩,(R u48 Z2038 48),Z3204⟩,⟨⟨(R u68 Z378 68),Z6198,(R u68 Z378 68),(R u68 Z378 68)⟩,Z1338,(R u48 Z2247 48),Z3493⟩,⟨⟨(R u109 Z641 109),Z6614,(R u109 Z641 109),(R u109 Z641 109)⟩,(R u32 Z1562 32),(R u50 Z2669 50),Z3854⟩,⟨⟨(R u4 Z978 4),(R Z7162 u64 64),(R u4 Z978 4),(R u4 Z978 4)⟩,(R u4 Z1836 4),Z2893,(R (R Z4857 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z213 65),Z5958,(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1176,(R Z7479 u16 16),Z1176,Z1176⟩,(R u121 Z2119 121),(R u111 Z3256 111)⟩,⟨⟨Z436,(R Z6322 u16 16),Z436,Z436⟩,(R (R Z1446 u96 96) u124 124),(R u111 (R u109 Z2336 109) 111),Z3614⟩,⟨⟨Z737,(R Z6730 u64 64),Z737,Z737⟩,(R (R Z1604 u91 91) u96 96),(R u117 Z2740 117),(R (R Z4734 u14 14) u78 78)⟩,⟨⟨(R u68 Z1015 68),(R Z7247 u64 64),(R u68 Z1015 68),(R u68 Z1015 68)⟩,(R u117 (R u109 Z1905 109) 117),(R u57 Z2918 57),(R (R Z4897 u14 14) u78 78)⟩⟩,⟨⟨⟨(R (R Z279 u66 66) u78 78),(R Z6026 u64 64),(R (R Z279 u66 66) u78 78),(R (R Z279 u66 66) u78 78)⟩,⟨Z1224,Z7641,Z1224,Z1224⟩,Z2174,Z3353⟩,⟨⟨(R Z515 u3 3),Z6402,(R Z515 u3 3),(R Z515 u3 3)⟩,(R Z1496 u125 125),(R u111 (R u109 Z2442 109) 111),Z3684⟩,⟨⟨(R (R (R Z807 u78 78) u96 96) u112 112),(R Z6902 u16 16),(R (R (R Z807 u78 78) u96 96) u112 112),(R (R (R Z807 u78 78) u96 96) u112 112)⟩,Z1712,(R u53 Z2761 53),(R (R Z4766 u14 14) u78 78)⟩,⟨⟨Z1076,(R Z7352 u64 64),Z1076,Z1076⟩,Z1961,(R u57 Z2952 57),(R (R Z5055 u60 60) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u2 2) u3 3),(R (R Z5387 u60 60) u124 124),(R (R (R u1 Z18 1) u2 2) u3 3),(R (R (R u1 Z18 1) u2 2) u3 3)⟩,⟨Z1123,(R Z7432 u16 16),Z1123,Z1123⟩,Z2010,(R u57 (R u53 Z3116 53) 57)⟩,⟨⟨(R u4 Z341 4),Z6126,(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1317,(R Z7762 u64 64),Z1317,Z1317⟩,(R u111 Z2221 111),Z3422⟩,⟨⟨(R u68 Z587 68),Z6510,(R u68 Z587 68),(R u68 Z587 68)⟩,(R (R Z1550 u78 78) u96 96),(R Z2634 u49 49),Z3803⟩,⟨⟨(R (R Z916 u66 66) u114 114),(R Z7038 u16 16),(R (R Z916 u66 66) u114 114),(R (R Z916 u66 66) u114 114)⟩,(R Z1814 u67 67),(R u117 Z2834 117),(R (R Z4824 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u68 Z172 68),(R (R Z5750 u60 60) u124 124),(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1158,(R (R Z7460 u16 16) u64 64),Z1158,Z1158⟩,Z2062,(R Z3208 u125 125)⟩,⟨⟨(R u1 Z389 1),(R Z6230 u64 64),(R u1 Z389 1),(R u1 Z389 1)⟩,(R u27 Z1347 27),Z2270,Z3527⟩,⟨⟨Z705,Z6646,Z705,Z705⟩,(R u27 Z1566 27),(R Z2715 u114 114),Z3873⟩,⟨⟨(R u4 Z986 4),(R Z7190 u16 16),(R u4 Z986 4),(R u4 Z986 4)⟩,(R u68 Z1851 68),Z2901,(R (R Z4864 u14 14) u78 78)⟩⟩,⟨⟨⟨Z225,Z5974,Z225,Z225⟩,⟨Z1180,(R (R Z7485 u16 16) u64 64),Z1180,Z1180⟩,(R u121 (R u109 Z2126 109) 121),(R (R Z3311 u112 112) u124 124)⟩,⟨⟨(R Z464 u2 2),(R Z6342 u16 16),(R Z464 u2 2),(R Z464 u2 2)⟩,Z1470,(R u48 Z2360 48),Z3635⟩,⟨⟨(R u111 Z741 111),(R Z6785 u16 16),(R u111 Z741 111),(R u111 Z741 111)⟩,(R u32 Z1611 32),(R u117 Z2745 117),(R (R Z4742 u14 14) u78 78)⟩,⟨⟨(R u53 Z1032 53),Z7276,(R u53 Z1032 53),(R u53 Z1032 53)⟩,(R u117 Z1913 117),(R u121 Z2932 121),(R (R (R (R Z4902 u14 14) u60 60) u78 78) u124 124)⟩⟩,⟨⟨⟨Z291,Z6046,Z291,Z291⟩,⟨(R Z1233 u96 96),(R Z7666 u64 64),(R Z1233 u96 96),(R Z1233 u96 96)⟩,Z2178,Z3372⟩,⟨⟨(R (R Z543 u67 67) u91 91),Z6426,(R (R Z543 u67 67) u91 91),(R (R Z543 u67 67) u91 91)⟩,Z1500,(R u111 Z2446 111),Z3722⟩,⟨⟨Z811,(R Z6933 u16 16),Z811,Z811⟩,Z1749,(R u117 Z2782 117),(R (R Z4780 u14 14) u78 78)⟩,⟨⟨Z1090,(R Z7398 u16 16),Z1090,Z1090⟩,Z1966,(R u57 Z2956 57),(R (R Z5154 u60 60) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z5538,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1127,(R Z7438 u16 16),Z1127,Z1127⟩,(R u111 Z2018 111),(R Z3180 u64 64)⟩,⟨⟨(R u68 Z361 68),Z6154,(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1325,(R Z7807 u64 64),Z1325,Z1325⟩,(R u111 Z2226 111),Z3430⟩,⟨⟨Z599,Z6546,Z599,Z599⟩,(R u32 (R u27 Z1554 27) 32),Z2647,Z3827⟩,⟨⟨(R (R Z964 u67 67) u91 91),(R Z7072 u16 16),(R (R Z964 u67 67) u91 91),(R (R Z964 u67 67) u91 91)⟩,Z1818,(R u117 Z2844 117),(R (R Z4844 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u1 Z176 1),(R (R Z5783 u60 60) u124 124),(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1163,(R (R Z7467 u16 16) u64 64),Z1163,Z1163⟩,(R Z2078 u112 112),(R Z3233 u64 64)⟩,⟨⟨(R u65 Z418 65),Z6262,(R u65 Z418 65),(R u65 Z418 65)⟩,(R u27 Z1364 27),(R (R Z2291 u112 112) u124 124),Z3575⟩,⟨⟨Z722,(R Z6670 u64 64),Z722,Z722⟩,(R u27 Z1571 27),(R u53 Z2721 53),Z3878⟩,⟨⟨(R u68 Z999 68),(R Z7196 u16 16),(R u68 Z999 68),(R u68 Z999 68)⟩,(R u68 Z1859 68),Z2905,(R (R Z4871 u14 14) u78 78)⟩⟩,⟨⟨⟨(R Z251 u2 2),Z5990,(R Z251 u2 2),(R Z251 u2 2)⟩,⟨(R u32 Z1184 32),Z7567,(R u32 Z1184 32),(R u32 Z1184 32)⟩,Z2149,(R (R (R Z3316 u96 96) u112 112) u124 124)⟩,⟨⟨Z482,Z6358,Z482,Z482⟩,Z1476,(R u109 Z2380 109),Z3645⟩,⟨⟨(R u111 Z746 111),(R (R Z6792 u16 16) u64 64),(R u111 Z746 111),(R u111 Z746 111)⟩,(R (R u32 (R Z1630 u16 16) 32) u64 64),(R (R u117 Z2752 117) u125 125),(R (R Z4754 u14 14) u78 78)⟩,⟨⟨(R u117 Z1058 117),(R Z7297 u16 16),(R u117 Z1058 117),(R u117 Z1058 117)⟩,Z1935,(R u121 Z2937 121),Z4977⟩⟩,⟨⟨⟨(R Z304 u3 3),Z6066,(R Z304 u3 3),(R Z304 u3 3)⟩,⟨(R u57 Z1242 57),(R Z7684 u64 64),(R u57 Z1242 57),(R u57 Z1242 57)⟩,Z2184,Z3380⟩,⟨⟨(R u4 Z548 4),Z6450,(R u4 Z548 4),(R u4 Z548 4)⟩,Z1505,(R (R u48 (R Z2475 u47 47) 48) u64 64),Z3729⟩,⟨⟨(R u65 Z845 65),(R Z6937 u16 16),(R u65 Z845 65),(R u65 Z845 65)⟩,(R (R Z1763 u66 66) u114 114),(R u117 Z2789 117),(R (R Z4788 u14 14) u78 78)⟩,⟨⟨Z1104,(R Z7406 u16 16),Z1104,Z1104⟩,Z1971,(R (R Z2998 u114 114) u124 124),(R (R Z5205 u60 60) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u4 Z152 4),Z5662,(R u4 Z152 4),(R u4 Z152 4)⟩,⟨Z1132,(R Z7447 u16 16),Z1132,Z1132⟩,Z2026,Z3198⟩,⟨⟨(R u68 Z371 68),(R Z6174 u16 16),(R u68 Z371 68),(R u68 Z371 68)⟩,⟨Z1331,(R Z7836 u64 64),Z1331,Z1331⟩,(R u111 Z2234 111),Z3446⟩,⟨⟨Z637,Z6594,Z637,Z637⟩,(R u32 (R u27 Z1558 27) 32),Z2662,Z3835⟩,⟨⟨(R (R Z969 u67 67) u91 91),(R Z7080 u16 16),(R (R Z969 u67 67) u91 91),(R (R Z969 u67 67) u91 91)⟩,(R u4 Z1828 4),Z2859,(R (R Z4848 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z206 65),(R (R Z5814 u60 60) u124 124),(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1169,(R Z7474 u16 16),Z1169,Z1169⟩,(R u57 Z2086 57),Z3244⟩,⟨⟨(R u65 Z427 65),(R Z6306 u16 16),(R u65 Z427 65),(R u65 Z427 65)⟩,(R (R (R Z1442 u91 91) u96 96) u124 124),(R u111 (R u109 Z2322 109) 111),Z3594⟩,⟨⟨Z733,Z6694,Z733,Z733⟩,Z1599,(R u53 Z2735 53),Z3883⟩,⟨⟨(R u68 Z1008 68),(R (R Z7201 u16 16) u64 64),(R u68 Z1008 68),(R u68 Z1008 68)⟩,(R u68 Z1864 68),Z2909,(R (R Z4875 u14 14) u78 78)⟩⟩,⟨⟨⟨Z264,Z6006,Z264,Z264⟩,⟨Z1209,(R Z7587 u64 64),Z1209,Z1209⟩,Z2163,Z3337⟩,⟨⟨(R (R Z492 u66 66) u78 78),Z6382,(R (R Z492 u66 66) u78 78),(R (R Z492 u66 66) u78 78)⟩,Z1484,(R u111 (R u109 Z2438 109) 111),Z3675⟩,⟨⟨(R u111 Z751 111),(R Z6847 u64 64),(R u111 Z751 111),(R u111 Z751 111)⟩,(R u65 Z1698 65),(R u53 Z2757 53),(R (R Z4759 u14 14) u78 78)⟩,⟨⟨(R u117 Z1065 117),(R Z7303 u16 16),(R u117 Z1065 117),(R u117 Z1065 117)⟩,Z1945,(R u121 Z2944 121),(R (R Z5018 u60 60) u124 124)⟩⟩,⟨⟨⟨(R Z328 u67 67),Z6082,(R Z328 u67 67),(R Z328 u67 67)⟩,⟨(R u121 Z1271 121),Z7718,(R u121 Z1271 121),(R u121 Z1271 121)⟩,Z2188,Z3386⟩,⟨⟨(R u4 Z561 4),Z6474,(R u4 Z561 4),(R u4 Z561 4)⟩,(R u32 Z1515 32),(R (R u48 (R (R Z2479 u16 16) u47 47) 48) u64 64),Z3759⟩,⟨⟨Z864,(R (R Z6945 u16 16) u64 64),Z864,Z864⟩,(R Z1787 u3 3),(R u53 Z2810 53),(R (R Z4795 u14 14) u78 78)⟩,⟨⟨Z1113,(R Z7417 u16 16),Z1113,Z1113⟩,Z1975,(R u57 (R u27 Z3012 27) 57),Z5247⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),Z5363,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z1118,(R Z7428 u16 16),Z1118,Z1118⟩,(R Z2001 u47 47),(R u121 Z3039 121)⟩,⟨⟨Z334,Z6114,Z334,Z334⟩,⟨Z1300,Z7754,Z1300,Z1300⟩,(R Z2215 u47 47),Z3415⟩,⟨⟨(R u68 Z581 68),Z6498,(R u68 Z581 68),(R u68 Z581 68)⟩,Z1544,(R u50 (R Z2585 u49 49) 50),Z3780⟩,⟨⟨(R (R Z913 u66 66) u114 114),Z7004,(R (R Z913 u66 66) u114 114),(R (R Z913 u66 66) u114 114)⟩,Z1803,(R u53 Z2821 53),(R (R Z4815 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u68 Z169 68),(R (R Z5722 u60 60) u124 124),(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1151,(R Z7455 u16 16),Z1151,Z1151⟩,(R u48 Z2044 48),(R Z3205 u125 125)⟩,⟨⟨(R u68 Z379 68),Z6202,(R u68 Z379 68),(R u68 Z379 68)⟩,Z1339,(R u48 Z2253 48),Z3498⟩,⟨⟨(R u109 Z644 109),Z6622,(R u109 Z644 109),(R u109 Z644 109)⟩,(R u32 Z1563 32),(R u50 Z2670 50),Z3861⟩,⟨⟨(R u4 Z980 4),(R Z7172 u64 64),(R u4 Z980 4),(R u4 Z980 4)⟩,(R u4 Z1837 4),Z2895,(R (R Z4858 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z214 65),Z5962,(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1177,(R Z7481 u16 16),Z1177,Z1177⟩,(R u121 (R u109 Z2121 109) 121),(R u111 Z3257 111)⟩,⟨⟨Z440,(R Z6326 u16 16),Z440,Z440⟩,Z1447,(R (R u109 Z2346 109) u125 125),Z3615⟩,⟨⟨(R u111 Z738 111),(R Z6781 u16 16),(R u111 Z738 111),(R u111 Z738 111)⟩,(R Z1605 u91 91),(R u117 Z2741 117),(R (R Z4737 u14 14) u78 78)⟩,⟨⟨(R u68 Z1016 68),(R Z7256 u64 64),(R u68 Z1016 68),(R u68 Z1016 68)⟩,(R u117 Z1907 117),(R u57 Z2922 57),(R (R (R (R Z4898 u14 14) u60 60) u78 78) u124 124)⟩⟩,⟨⟨⟨(R (R Z280 u66 66) u78 78),Z6030,(R (R Z280 u66 66) u78 78),(R (R Z280 u66 66) u78 78)⟩,⟨(R Z1229 u96 96),(R Z7642 u64 64),(R Z1229 u96 96),(R Z1229 u96 96)⟩,Z2175,Z3355⟩,⟨⟨Z526,Z6406,Z526,Z526⟩,(R Z1497 u125 125),(R u111 (R u109 Z2443 109) 111),Z3691⟩,⟨⟨(R (R (R Z808 u78 78) u96 96) u112 112),Z6912,(R (R (R Z808 u78 78) u96 96) u112 112),(R (R (R Z808 u78 78) u96 96) u112 112)⟩,(R u50 Z1729 50),(R u53 Z2762 53),(R (R Z4767 u14 14) u78 78)⟩,⟨⟨Z1079,(R Z7361 u64 64),Z1079,Z1079⟩,Z1962,(R u57 Z2953 57),Z5071⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z5409 u60 60) u124 124),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1124,(R (R Z7433 u16 16) u64 64),Z1124,Z1124⟩,(R u111 Z2011 111),(R u57 (R u53 Z3123 53) 57)⟩,⟨⟨(R u4 Z346 4),Z6130,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1319,(R Z7765 u64 64),Z1319,Z1319⟩,(R u111 Z2222 111),Z3424⟩,⟨⟨(R u68 Z589 68),Z6518,(R u68 Z589 68),(R u68 Z589 68)⟩,(R Z1551 u78 78),(R Z2639 u49 49),Z3806⟩,⟨⟨(R u27 Z935 27),(R Z7068 u16 16),(R u27 Z935 27),(R u27 Z935 27)⟩,(R Z1815 u67 67),(R u117 Z2835 117),(R (R Z4825 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u68 Z173 68),(R (R Z5758 u60 60) u124 124),(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1160,(R Z7462 u16 16),Z1160,Z1160⟩,Z2066,(R Z3209 u125 125)⟩,⟨⟨(R u1 Z392 1),(R Z6234 u16 16),(R u1 Z392 1),(R u1 Z392 1)⟩,(R u27 Z1349 27),Z2272,Z3528⟩,⟨⟨Z716,Z6654,Z716,Z716⟩,Z1568,(R (R Z2716 u114 114) u124 124),Z3874⟩,⟨⟨(R u4 Z987 4),(R Z7191 u16 16),(R u4 Z987 4),(R u4 Z987 4)⟩,(R u68 Z1853 68),Z2902,(R (R (R (R Z4865 u14 14) u60 60) u78 78) u124 124)⟩⟩,⟨⟨⟨Z228,Z5978,Z228,Z228⟩,⟨Z1181,(R (R Z7488 u16 16) u64 64),Z1181,Z1181⟩,(R u121 (R u109 Z2128 109) 121),(R (R (R Z3313 u96 96) u112 112) u124 124)⟩,⟨⟨(R (R Z466 u2 2) u14 14),(R (R Z6346 u16 16) u64 64),(R (R Z466 u2 2) u14 14),(R (R Z466 u2 2) u14 14)⟩,Z1471,(R u48 Z2362 48),Z3641⟩,⟨⟨Z742,(R Z6787 u16 16),Z742,Z742⟩,(R u32 Z1617 32),(R u117 Z2747 117),(R (R (R (R Z4748 u14 14) u60 60) u78 78) u124 124)⟩,⟨⟨(R u53 Z1038 53),(R Z7282 u64 64),(R u53 Z1038 53),(R u53 Z1038 53)⟩,(R u117 (R u109 Z1914 109) 117),(R u121 Z2933 121),(R (R Z4903 u14 14) u78 78)⟩⟩,⟨⟨⟨Z301,Z6050,Z301,Z301⟩,⟨(R Z1234 u96 96),(R Z7672 u64 64),(R Z1234 u96 96),(R Z1234 u96 96)⟩,Z2180,Z3373⟩,⟨⟨(R (R Z544 u67 67) u91 91),Z6430,(R (R Z544 u67 67) u91 91),(R (R Z544 u67 67) u91 91)⟩,(R u32 Z1501 32),(R u111 Z2447 111),Z3725⟩,⟨⟨(R u1 Z814 1),(R Z6934 u16 16),(R u1 Z814 1),(R u1 Z814 1)⟩,(R Z1760 u66 66),(R u117 Z2783 117),(R (R (R (R Z4781 u14 14) u60 60) u78 78) u124 124)⟩,⟨⟨Z1093,(R Z7400 u16 16),Z1093,Z1093⟩,Z1967,(R u121 Z2978 121),(R (R Z5162 u60 60) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R Z5548 u60 60) u124 124),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1128,(R Z7439 u16 16),Z1128,Z1128⟩,(R u111 Z2020 111),(R Z3181 u64 64)⟩,⟨⟨(R u68 Z365 68),Z6162,(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1326,(R Z7814 u64 64),Z1326,Z1326⟩,(R u111 Z2228 111),Z3441⟩,⟨⟨(R Z620 u14 14),Z6562,(R Z620 u14 14),(R Z620 u14 14)⟩,(R u32 Z1555 32),Z2648,Z3829⟩,⟨⟨(R Z966 u67 67),(R Z7073 u16 16),(R Z966 u67 67),(R Z966 u67 67)⟩,(R u4 Z1822 4),(R u117 Z2845 117),(R (R Z4845 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u1 Z180 1),(R (R Z5786 u60 60) u124 124),(R u1 Z180 1),(R u1 Z180 1)⟩,⟨Z1164,(R Z7468 u16 16),Z1164,Z1164⟩,(R Z2080 u112 112),(R (R Z3234 u47 47) u64 64)⟩,⟨⟨(R u65 Z421 65),(R Z6294 u16 16),(R u65 Z421 65),(R u65 Z421 65)⟩,(R u32 (R u27 Z1395 27) 32),(R Z2292 u124 124),Z3589⟩,⟨⟨(R (R Z728 u16 16) u47 47),Z6674,(R (R Z728 u16 16) u47 47),(R (R Z728 u16 16) u47 47)⟩,(R u27 Z1572 27),(R u53 Z2723 53),Z3880⟩,⟨⟨(R u68 Z1002 68),(R Z7197 u16 16),(R u68 Z1002 68),(R u68 Z1002 68)⟩,(R u68 Z1860 68),Z2906,(R (R Z4872 u14 14) u78 78)⟩⟩,⟨⟨⟨(R (R Z253 u2 2) u14 14),Z5994,(R (R Z253 u2 2) u14 14),(R (R Z253 u2 2) u14 14)⟩,⟨(R u32 Z1191 32),Z7576,(R u32 Z1191 32),(R u32 Z1191 32)⟩,Z2150,Z3319⟩,⟨⟨(R (R Z487 u66 66) u78 78),Z6362,(R (R Z487 u66 66) u78 78),(R (R Z487 u66 66) u78 78)⟩,Z1478,(R u109 Z2382 109),Z3647⟩,⟨⟨(R u111 Z747 111),(R Z6828 u64 64),(R u111 Z747 111),(R u111 Z747 111)⟩,Z1659,(R u53 (R u50 Z2754 50) 53),(R (R Z4756 u14 14) u78 78)⟩,⟨⟨(R u117 Z1059 117),(R Z7298 u16 16),(R u117 Z1059 117),(R u117 Z1059 117)⟩,Z1937,(R u121 Z2938 121),Z4978⟩⟩,⟨⟨⟨(R Z306 u3 3),Z6070,(R Z306 u3 3),(R Z306 u3 3)⟩,⟨(R u57 (R u27 Z1248 27) 57),(R Z7687 u64 64),(R u57 (R u27 Z1248 27) 57),(R u57 (R u27 Z1248 27) 57)⟩,Z2185,Z3382⟩,⟨⟨(R u4 Z554 4),Z6462,(R u4 Z554 4),(R u4 Z554 4)⟩,Z1507,(R u48 (R (R Z2476 u16 16) u47 47) 48),Z3732⟩,⟨⟨(R u65 Z849 65),(R Z6940 u16 16),(R u65 Z849 65),(R u65 Z849 65)⟩,(R (R Z1764 u66 66) u114 114),(R u53 Z2807 53),(R (R Z4789 u14 14) u78 78)⟩,⟨⟨Z1105,(R (R Z7410 u16 16) u64 64),Z1105,Z1105⟩,Z1972,Z2999,Z5223⟩⟩⟩,⟨⟨⟨⟨(R u4 Z153 4),(R (R Z5677 u60 60) u124 124),(R u4 Z153 4),(R u4 Z153 4)⟩,⟨Z1134,(R Z7448 u16 16),Z1134,Z1134⟩,Z2030,Z3199⟩,⟨⟨(R u68 Z372 68),Z6178,(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1335,(R Z7839 u64 64),Z1335,Z1335⟩,Z2239,Z3460⟩,⟨⟨(R u109 Z638 109),Z6602,(R u109 Z638 109),(R u109 Z638 109)⟩,(R u32 (R u27 Z1559 27) 32),Z2665,Z3837⟩,⟨⟨Z970,(R (R Z7081 u16 16) u64 64),Z970,Z970⟩,(R u4 Z1831 4),Z2878,(R (R Z4849 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z207 65),(R (R Z5815 u60 60) u124 124),(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1172,(R Z7475 u16 16),Z1172,Z1172⟩,(R u121 Z2112 121),(R u111 Z3245 111)⟩,⟨⟨(R u65 Z428 65),(R Z6310 u16 16),(R u65 Z428 65),(R u65 Z428 65)⟩,(R (R (R Z1443 u91 91) u96 96) u124 124),(R u111 (R u109 Z2323 109) 111),Z3595⟩,⟨⟨Z734,(R Z6698 u64 64),Z734,Z734⟩,(R (R Z1600 u91 91) u96 96),(R u53 (R Z2736 u49 49) 53),Z3884⟩,⟨⟨(R u68 Z1010 68),(R Z7226 u64 64),(R u68 Z1010 68),(R u68 Z1010 68)⟩,(R u53 Z1874 53),Z2910,(R (R Z4894 u14 14) u78 78)⟩⟩,⟨⟨⟨(R (R Z275 u66 66) u78 78),Z6010,(R (R Z275 u66 66) u78 78),(R (R Z275 u66 66) u78 78)⟩,⟨Z1211,(R Z7596 u64 64),Z1211,Z1211⟩,Z2164,Z3339⟩,⟨⟨Z493,Z6386,Z493,Z493⟩,Z1485,(R u111 (R u109 Z2439 109) 111),Z3680⟩,⟨⟨Z752,(R Z6862 u64 64),Z752,Z752⟩,(R u65 Z1700 65),(R u53 (R u50 Z2758 50) 53),(R (R Z4763 u14 14) u78 78)⟩,⟨⟨(R u117 Z1067 117),(R (R Z7306 u16 16) u64 64),(R u117 Z1067 117),(R u117 Z1067 117)⟩,Z1948,(R (R u121 Z2945 121) u125 125),(R (R Z5026 u60 60) u124 124)⟩⟩,⟨⟨⟨(R Z329 u67 67),Z6086,(R Z329 u67 67),(R Z329 u67 67)⟩,⟨(R u121 Z1279 121),(R Z7722 u64 64),(R u121 Z1279 121),(R u121 Z1279 121)⟩,Z2189,Z3388⟩,⟨⟨(R u4 Z566 4),Z6478,(R u4 Z566 4),(R u4 Z566 4)⟩,Z1518,(R u121 (R u117 Z2544 117) 121),Z3761⟩,⟨⟨(R u50 Z882 50),(R Z6970 u64 64),(R u50 Z882 50),(R u50 Z882 50)⟩,(R Z1788 u3 3),(R u53 Z2817 53),(R (R (R (R Z4796 u14 14) u60 60) u78 78) u124 124)⟩,⟨⟨Z1114,(R Z7418 u16 16),Z1114,Z1114⟩,Z1976,(R u57 Z3013 57),(R (R Z5255 u60 60) u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R (R Z5370 u60 60) u124 124),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1119,(R Z7429 u16 16),Z1119,Z1119⟩,Z2007,(R (R Z3050 u91 91) u124 124)⟩,⟨⟨(R u4 Z335 4),Z6118,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1302,(R Z7758 u64 64),Z1302,Z1302⟩,(R u111 Z2216 111),Z3417⟩,⟨⟨(R u68 Z583 68),Z6502,(R u68 Z583 68),(R u68 Z583 68)⟩,(R (R Z1547 u78 78) u96 96),Z2613,Z3787⟩,⟨⟨(R (R Z914 u66 66) u114 114),(R Z7008 u64 64),(R (R Z914 u66 66) u114 114),(R (R Z914 u66 66) u114 114)⟩,Z1808,(R u53 Z2822 53),(R (R Z4816 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u68 Z170 68),Z5746,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1156,(R Z7456 u16 16),Z1156,Z1156⟩,Z2053,(R Z3206 u125 125)⟩,⟨⟨Z384,Z6210,Z384,Z384⟩,Z1340,(R u48 Z2255 48),Z3500⟩,⟨⟨(R u109 Z645 109),(R Z6626 u64 64),(R u109 Z645 109),(R u109 Z645 109)⟩,(R u27 Z1564 27),(R (R Z2713 u114 114) u124 124),Z3866⟩,⟨⟨(R u4 Z982 4),(R Z7173 u16 16),(R u4 Z982 4),(R u4 Z982 4)⟩,(R u4 Z1838 4),Z2897,(R (R Z4859 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z218 65),Z5966,(R u65 Z218 65),(R u65 Z218 65)⟩,⟨Z1178,(R (R Z7482 u16 16) u64 64),Z1178,Z1178⟩,(R u121 Z2123 121),(R Z3259 u125 125)⟩,⟨⟨(R (R Z461 u2 2) u14 14),(R Z6330 u16 16),(R (R Z461 u2 2) u14 14),(R (R Z461 u2 2) u14 14)⟩,Z1450,Z2348,Z3619⟩,⟨⟨Z739,(R Z6783 u16 16),Z739,Z739⟩,(R u32 Z1607 32),(R u117 Z2742 117),(R (R Z4739 u14 14) u78 78)⟩,⟨⟨Z1023,Z7260,Z1023,Z1023⟩,(R u117 Z1909 117),(R u57 (R Z2929 u49 49) 57),(R (R Z4900 u14 14) u78 78)⟩⟩,⟨⟨⟨Z281,Z6034,Z281,Z281⟩,⟨(R Z1230 u96 96),(R Z7651 u64 64),(R Z1230 u96 96),(R Z1230 u96 96)⟩,Z2176,Z3357⟩,⟨⟨(R (R Z540 u67 67) u91 91),Z6414,(R (R Z540 u67 67) u91 91),(R (R Z540 u67 67) u91 91)⟩,(R Z1498 u125 125),(R u111 Z2444 111),Z3719⟩,⟨⟨(R (R Z809 u96 96) u112 112),(R Z6917 u16 16),(R (R Z809 u96 96) u112 112),(R (R Z809 u96 96) u112 112)⟩,(R Z1734 u2 2),(R u53 Z2763 53),(R (R Z4773 u14 14) u78 78)⟩,⟨⟨Z1087,Z7365,Z1087,Z1087⟩,Z1963,(R u57 (R u50 Z2954 50) 57),Z5078⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z5521,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1125,(R Z7434 u16 16),Z1125,Z1125⟩,(R u111 Z2012 111),Z3158⟩,⟨⟨(R u4 Z347 4),Z6138,(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1320,(R Z7768 u64 64),Z1320,Z1320⟩,Z2224,Z3425⟩,⟨⟨(R u68 Z590 68),Z6526,(R u68 Z590 68),(R u68 Z590 68)⟩,(R (R Z1552 u78 78) u96 96),Z2645,Z3823⟩,⟨⟨(R Z940 u3 3),(R Z7070 u16 16),(R Z940 u3 3),(R Z940 u3 3)⟩,(R Z1816 u67 67),(R u117 Z2836 117),(R (R Z4839 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u68 (R (R Z174 u66 66) u67 67) 68),Z5760,(R u68 (R (R Z174 u66 66) u67 67) 68),(R u68 (R (R Z174 u66 66) u67 67) 68)⟩,⟨Z1161,(R Z7463 u16 16),Z1161,Z1161⟩,Z2072,Z3211⟩,⟨⟨(R u1 Z398 1),Z6242,(R u1 Z398 1),(R u1 Z398 1)⟩,(R u27 Z1358 27),(R (R Z2289 u112 112) u124 124),Z3540⟩,⟨⟨Z717,Z6658,Z717,Z717⟩,Z1569,(R Z2717 u124 124),Z3875⟩,⟨⟨(R u4 Z989 4),(R Z7192 u16 16),(R u4 Z989 4),(R u4 Z989 4)⟩,(R u68 Z1854 68),Z2903,(R (R Z4866 u14 14) u78 78)⟩⟩,⟨⟨⟨(R (R Z249 u2 2) u14 14),Z5982,(R (R Z249 u2 2) u14 14),(R (R Z249 u2 2) u14 14)⟩,⟨Z1182,(R Z7511 u64 64),Z1182,Z1182⟩,Z2136,(R (R Z3314 u96 96) u112 112)⟩,⟨⟨Z470,Z6350,Z470,Z470⟩,Z1472,Z2365,Z3642⟩,⟨⟨(R u111 Z744 111),(R Z6788 u16 16),(R u111 Z744 111),(R u111 Z744 111)⟩,(R (R u32 Z1628 32) u64 64),(R u117 Z2748 117),(R (R Z4750 u14 14) u78 78)⟩,⟨⟨(R u117 Z1053 117),(R Z7292 u64 64),(R u117 Z1053 117),(R u117 Z1053 117)⟩,(R u117 (R u109 Z1917 109) 117),(R u121 Z2934 121),Z4935⟩⟩,⟨⟨⟨(R Z302 u3 3),Z6054,(R Z302 u3 3),(R Z302 u3 3)⟩,⟨Z1235,(R Z7677 u64 64),Z1235,Z1235⟩,Z2181,Z3375⟩,⟨⟨(R (R Z545 u67 67) u91 91),Z6442,(R (R Z545 u67 67) u91 91),(R (R Z545 u67 67) u91 91)⟩,(R u32 Z1502 32),(R (R u111 Z2452 111) u112 112),Z3726⟩,⟨⟨(R u65 Z840 65),(R Z6935 u16 16),(R u65 Z840 65),(R u65 Z840 65)⟩,(R (R Z1761 u66 66) u114 114),(R u117 Z2787 117),(R (R Z4785 u14 14) u78 78)⟩,⟨⟨Z1098,(R Z7401 u16 16),Z1098,Z1098⟩,Z1968,(R u121 Z2979 121),(R (R Z5184 u60 60) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R (R Z5556 u60 60) u124 124),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1129,(R (R Z7443 u16 16) u64 64),Z1129,Z1129⟩,(R u111 Z2021 111),(R Z3182 u64 64)⟩,⟨⟨(R u68 Z366 68),(R Z6166 u64 64),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1328,(R Z7822 u64 64),Z1328,Z1328⟩,(R u111 Z2232 111),Z3443⟩,⟨⟨(R (R Z621 u14 14) u45 45),Z6570,(R (R Z621 u14 14) u45 45),(R (R Z621 u14 14) u45 45)⟩,(R u32 Z1556 32),Z2649,Z3830⟩,⟨⟨(R (R Z967 u67 67) u91 91),(R Z7076 u16 16),(R (R Z967 u67 67) u91 91),(R (R Z967 u67 67) u91 91)⟩,(R u4 Z1825 4),(R u117 Z2847 117),(R (R (R (R Z4846 u14 14) u60 60) u78 78) u124 124)⟩⟩,⟨⟨⟨(R u1 Z186 1),(R (R Z5787 u60 60) u124 124),(R u1 Z186 1),(R u1 Z186 1)⟩,⟨Z1165,(R Z7472 u16 16),Z1165,Z1165⟩,(R Z2081 u112 112),(R (R Z3235 u47 47) u64 64)⟩,⟨⟨(R u65 Z422 65),(R Z6298 u16 16),(R u65 Z422 65),(R u65 Z422 65)⟩,(R u32 (R u27 Z1399 27) 32),(R (R Z2293 u112 112) u124 124),Z3591⟩,⟨⟨(R (R Z729 u16 16) u47 47),Z6682,(R (R Z729 u16 16) u47 47),(R (R Z729 u16 16) u47 47)⟩,Z1593,(R u53 Z2725 53),Z3881⟩,⟨⟨(R u68 Z1004 68),(R Z7198 u16 16),(R u68 Z1004 68),(R u68 Z1004 68)⟩,(R u68 Z1862 68),Z2907,(R (R (R (R Z4873 u14 14) u60 60) u78 78) u124 124)⟩⟩,⟨⟨⟨(R (R Z254 u2 2) u14 14),Z5998,(R (R Z254 u2 2) u14 14),(R (R Z254 u2 2) u14 14)⟩,⟨(R u32 Z1197 32),(R Z7577 u64 64),(R u32 Z1197 32),(R u32 Z1197 32)⟩,Z2151,Z3327⟩,⟨⟨(R (R Z488 u66 66) u78 78),Z6370,(R (R Z488 u66 66) u78 78),(R (R Z488 u66 66) u78 78)⟩,Z1479,Z2391,Z3651⟩,⟨⟨(R u111 Z749 111),Z6833,(R u111 Z749 111),(R u111 Z749 111)⟩,(R u1 Z1663 1),(R u53 Z2755 53),(R (R Z4757 u14 14) u78 78)⟩,⟨⟨(R u117 Z1062 117),(R Z7301 u16 16),(R u117 Z1062 117),(R u117 Z1062 117)⟩,Z1939,(R u121 Z2942 121),Z4991⟩⟩,⟨⟨⟨(R Z307 u3 3),Z6074,(R Z307 u3 3),(R Z307 u3 3)⟩,⟨(R u121 Z1268 121),(R Z7696 u64 64),(R u121 Z1268 121),(R u121 Z1268 121)⟩,Z2186,Z3384⟩,⟨⟨(R u4 Z555 4),Z6466,(R u4 Z555 4),(R u4 Z555 4)⟩,(R u32 Z1511 32),(R (R u48 (R (R Z2477 u16 16) u47 47) 48) u64 64),Z3756⟩,⟨⟨(R u65 Z851 65),(R Z6941 u16 16),(R u65 Z851 65),(R u65 Z851 65)⟩,Z1765,(R u53 Z2808 53),(R (R Z4790 u14 14) u78 78)⟩,⟨⟨Z1108,(R Z7411 u16 16),Z1108,Z1108⟩,Z1973,(R u57 Z3010 57),Z5233⟩⟩⟩,⟨⟨⟨⟨(R u4 Z154 4),(R (R Z5699 u60 60) u124 124),(R u4 Z154 4),(R u4 Z154 4)⟩,⟨Z1135,(R Z7449 u16 16),Z1135,Z1135⟩,(R u48 Z2032 48),Z3200⟩,⟨⟨(R u68 Z373 68),Z6186,(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1336,(R Z7842 u64 64),Z1336,Z1336⟩,Z2242,Z3465⟩,⟨⟨Z639,Z6606,Z639,Z639⟩,(R u32 (R u27 Z1560 27) 32),Z2666,Z3840⟩,⟨⟨(R u4 Z973 4),(R Z7117 u64 64),(R u4 Z973 4),(R u4 Z973 4)⟩,(R u4 Z1833 4),(R Z2880 u64 64),(R (R Z4855 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z208 65),(R (R Z5869 u60 60) u124 124),(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1174,(R Z7477 u16 16),Z1174,Z1174⟩,(R u121 (R u109 Z2115 109) 121),Z3246⟩,⟨⟨(R u65 Z430 65),(R Z6314 u16 16),(R u65 Z430 65),(R u65 Z430 65)⟩,(R (R Z1444 u91 91) u124 124),(R u111 (R u109 Z2325 109) 111),Z3596⟩,⟨⟨(R u111 Z735 111),(R Z6710 u64 64),(R u111 Z735 111),(R u111 Z735 111)⟩,(R (R Z1602 u91 91) u96 96),(R u117 Z2737 117),Z3885⟩,⟨⟨(R u68 Z1012 68),(R Z7237 u64 64),(R u68 Z1012 68),(R u68 Z1012 68)⟩,(R u117 Z1900 117),Z2911,(R (R (R (R Z4895 u14 14) u60 60) u78 78) u124 124)⟩⟩,⟨⟨⟨(R (R Z276 u66 66) u78 78),Z6014,(R (R Z276 u66 66) u78 78),(R (R Z276 u66 66) u78 78)⟩,⟨Z1212,(R Z7604 u64 64),Z1212,Z1212⟩,Z2166,Z3341⟩,⟨⟨Z500,Z6394,Z500,Z500⟩,Z1487,(R u111 (R u109 Z2440 109) 111),Z3682⟩,⟨⟨(R (R Z805 u78 78) u96 96),(R Z6873 u64 64),(R (R Z805 u78 78) u96 96),(R (R Z805 u78 78) u96 96)⟩,(R u65 Z1703 65),(R u53 (R u50 Z2759 50) 53),(R (R Z4764 u14 14) u78 78)⟩,⟨⟨(R u117 Z1069 117),(R Z7342 u64 64),(R u117 Z1069 117),(R u117 Z1069 117)⟩,Z1952,Z2946,(R (R Z5048 u60 60) u124 124)⟩⟩,⟨⟨⟨(R Z330 u67 67),Z6094,(R Z330 u67 67),(R Z330 u67 67)⟩,⟨(R u121 Z1280 121),(R Z7740 u64 64),(R u121 Z1280 121),(R u121 Z1280 121)⟩,Z2198,Z3390⟩,⟨⟨(R u68 Z574 68),Z6486,(R u68 Z574 68),(R u68 Z574 68)⟩,Z1531,(R u121 (R u117 Z2550 117) 121),Z3762⟩,⟨⟨(R Z885 u2 2),(R Z6981 u64 64),(R Z885 u2 2),(R Z885 u2 2)⟩,(R Z1789 u3 3),(R u53 Z2818 53),(R (R Z4797 u14 14) u78 78)⟩,⟨⟨Z1115,(R Z7423 u16 16),Z1115,Z1115⟩,Z1977,(R u57 (R u27 Z3015 27) 57),Z5308⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p21404 ok21404)
