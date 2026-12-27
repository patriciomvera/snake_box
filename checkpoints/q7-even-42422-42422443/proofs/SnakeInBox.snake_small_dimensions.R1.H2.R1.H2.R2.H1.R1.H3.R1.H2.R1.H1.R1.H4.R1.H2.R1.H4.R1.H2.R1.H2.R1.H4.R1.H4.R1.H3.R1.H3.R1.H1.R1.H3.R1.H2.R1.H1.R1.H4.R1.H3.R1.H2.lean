import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H3_R1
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
private def s23454 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 918829990421299246) (lf 90117) (lf 90117)) (node (lf 11745452195) (lf 1022405086409916438) (lf 11745452195) (lf 11745452195)) (node (lf 8707854109071898132676) (lf 120958896750614) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 811091)) (node (node (lf 1812062219) (lf 113261375242286) (lf 1812062219) (lf 1812062219)) (node (lf 7583703085) (lf 1022431476971077688) (lf 7583703085) (lf 7583703085)) (node (lf 1761367) (lf 7231916400593078714404) (lf 1761367) (lf 1761367)) (lf 3383707)) (node (node (lf 10403094675) (lf 14630764634) (lf 10403094675) (lf 10403094675)) (node (lf 1531963) (lf 6493974566855176880140) (lf 1531963) (lf 1531963)) (node (lf 122610177982670) (lf 999920076709412932) (lf 122610177982670) (lf 122610177982670)) (lf 3342663)) (node (node (lf 1318945) (lf 113258154393678) (lf 1318945) (lf 1318945)) (node (lf 98531217821732469624815622) (lf 6789095454835348815892) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 893027) (lf 1089543))) (node (node (node (lf 1335443) (lf 98964972994612) (lf 1335443) (lf 1335443)) (node (lf 103915460059277) (lf 1022425977399590938) (lf 103915460059277) (lf 103915460059277)) (node (lf 122609573945543) (lf 990879889286758426) (lf 122609573945543) (lf 122609573945543)) (lf 8389566565)) (node (node (lf 5167751181) (lf 126455917625396) (lf 5167751181) (lf 5167751181)) (node (lf 1482931) (lf 1022439174357893188) (lf 1482931) (lf 1482931)) (node (lf 999917328870719638) (lf 936852088397889584) (lf 999917328870719638) (lf 999917328870719638)) (lf 3227927)) (node (node (lf 98966248267908) (lf 918828890439909420) (lf 98966248267908) (lf 98966248267908)) (node (lf 12685099188) (lf 855787292689154060) (lf 12685099188) (lf 12685099188)) (lf 1777825) (lf 3473755)) (node (node (lf 99517413499043) (lf 125352782299236) (lf 99517413499043) (lf 99517413499043)) (node (lf 7047028807) (lf 8560009907512451268628) (lf 7047028807) (lf 7047028807)) (lf 1958059) (lf 13825531982))) (node (node (node (lf 319495) (lf 126452763508820) (lf 319495) (lf 319495)) (node (lf 1433647) (lf 138003474546720) (lf 1433647) (lf 1433647)) (node (lf 1712209) (lf 990906277566218266) (lf 1712209) (lf 1712209)) (lf 1908953)) (node (node (lf 113811198697611) (lf 117661435084876) (lf 113811198697611) (lf 113811198697611)) (node (lf 103916265447589) (lf 127558584336488) (lf 103916265447589) (lf 103916265447589)) (node (lf 12765696389844703002698) (lf 8191210153817619808312) (lf 12765696389844703002698) (lf 12765696389844703002698)) (lf 3457325)) (node (node (lf 5972893717) (lf 1026916381008625710) (lf 5972893717) (lf 5972893717)) (node (lf 175926021652528) (lf 990873291411587086) (lf 175926021652528) (lf 175926021652528)) (lf 128108474179749) (lf 3309929)) (node (node (lf 15503515811) (lf 124809334849548) (lf 15503515811) (lf 15503515811)) (node (lf 8560262142083443769540) (lf 855787293226024980) (lf 8560262142083443769540) (lf 8560262142083443769540)) (lf 7315497005) (lf 15435874311))) (node (node (node (lf 1384583) (lf 126452763689062) (lf 1384583) (lf 1384583)) (node (lf 105015105904807) (lf 1022431475763118118) (lf 105015105904807) (lf 105015105904807)) (node (lf 5704933395) (lf 8191183119025716002848) (lf 5704933395) (lf 5704933395)) (lf 208915598835820)) (node (node (lf 5436219409) (lf 14630469716) (lf 5436219409) (lf 5436219409)) (node (lf 12013854871) (lf 7674512144379207122956) (lf 12013854871) (lf 12013854871)) (node (lf 9224371956933029609626) (lf 120960776110168) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 3473723)) (node (node (lf 6107389979) (lf 981896874993287244) (lf 6107389979) (lf 6107389979)) (node (lf 46734412128323) (lf 990893082621181966) (lf 46734412128323) (lf 46734412128323)) (lf 1071984270166999206) (lf 3187075)) (node (node (lf 12416524455) (lf 1022399588717477908) (lf 12416524455) (lf 12416524455)) (node (lf 8043708269824413548682) (lf 1044956069761974292) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 16040911055) (lf 837764097616855084)))) (node (node (node (node (lf 90119) (lf 963865986695086126) (lf 90119) (lf 90119)) (node (lf 12550758539) (lf 1022431474689376278) (lf 12550758539) (lf 12550758539)) (node (lf 8707854107422429315212) (lf 8191237156723686408214) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 2056437)) (node (node (lf 11476770955) (lf 125356003328046) (lf 11476770955) (lf 11476770955)) (node (lf 97318524526761) (lf 124807724630084) (lf 97318524526761) (lf 97318524526761)) (node (lf 48934106488855) (lf 120958896865316) (lf 48934106488855) (lf 48934106488855)) (lf 3260681)) (node (node (lf 12013723795) (lf 15301853284) (lf 12013723795) (lf 12013723795)) (node (lf 11585104749883086422042) (lf 7969714092754625363980) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 1827033) (lf 999920076843630662) (lf 1827033) (lf 1827033)) (lf 3244369)) (node (node (lf 2617548835) (lf 125351842578516) (lf 2617548835) (lf 2617548835)) (node (lf 127007486173379) (lf 990876590349172756) (lf 127007486173379) (lf 127007486173379)) (lf 909387) (lf 11543830572))) (node (node (node (lf 1089541) (lf 927843786745823290) (lf 1089541) (lf 1089541)) (node (lf 130304812916909) (lf 138003474497562) (lf 130304812916909) (lf 130304812916909)) (node (lf 122609439695047) (lf 990882088310046746) (lf 122609439695047) (lf 122609439695047)) (lf 7852564533)) (node (node (lf 918813498284261508) (lf 112162668904506) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 1532083) (lf 124809335324742) (lf 1532083) (lf 1532083)) (node (lf 12691760790363645214744) (lf 1044938479454978096) (lf 12691760790363645214744) (lf 12691760790363645214744)) (lf 3162395)) (node (node (lf 1252047977019793414) (lf 963864885774172204) (lf 1252047977019793414) (lf 1252047977019793414)) (node (lf 1564735) (lf 120958896668684) (lf 1564735) (lf 1564735)) (lf 843875) (lf 3244383)) (node (node (lf 125906229502117) (lf 1022399588180606988) (lf 125906229502117) (lf 125906229502117)) (node (lf 5973352521) (lf 990882087907393556) (lf 5973352521) (lf 5973352521)) (lf 1663147) (lf 14362001413))) (node (node (node (lf 1368199) (lf 8456404997) (lf 1368199) (lf 1368199)) (node (lf 25841409253391) (lf 1022413883442593828) (lf 25841409253391) (lf 25841409253391)) (node (lf 12396716465226540187664) (lf 6789140497428692369440) (lf 12396716465226540187664) (lf 12396716465226540187664)) (lf 134155989614776)) (node (node (lf 927837190414786694) (lf 13691125836) (lf 927837190414786694) (lf 927837190414786694)) (node (lf 103915996881045) (lf 846754804666581004) (lf 103915996881045) (lf 103915996881045)) (node (lf 104576584825607806998102042) (lf 999920075904106552) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (lf 3457327)) (node (node (lf 10268893333) (lf 927840484922605620) (lf 10268893333) (lf 10268893333)) (node (lf 1597507) (lf 990876589946519566) (lf 1597507) (lf 1597507)) (lf 9003056068993060733092) (lf 3457387)) (node (node (lf 2751782949) (lf 1022398488803180558) (lf 2751782949) (lf 2751782949)) (node (lf 6107553867) (lf 120958896734228) (lf 6107553867) (lf 6107553867)) (lf 130307430383788) (lf 917511))) (node (node (node (lf 1384581) (lf 102266124582956) (lf 1384581) (lf 1384581)) (node (lf 131404458746023) (lf 1044959919260631078) (lf 131404458746023) (lf 131404458746023)) (node (lf 14430134419) (lf 972880884343177248) (lf 14430134419) (lf 14430134419)) (lf 14093884496544902529118)) (node (node (lf 14026940559) (lf 1015892) (lf 14026940559) (lf 14026940559)) (node (lf 101167016493206) (lf 8559955859918876213260) (lf 101167016493206) (lf 101167016493206)) (node (lf 14832845004) (lf 127558114312296) (lf 14832845004) (lf 14832845004)) (lf 3350935)) (node (node (lf 102264984453258) (lf 963883575726997582) (lf 102264984453258) (lf 102264984453258)) (node (lf 97926681115941660810297348) (lf 990900779202691086) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 57731273498665) (lf 3416479)) (node (node (lf 15637749925) (lf 1022413882368851988) (lf 15637749925) (lf 15637749925)) (node (lf 12249124497688531386436) (lf 7969714098252183502870) (lf 12249124497688531386436) (lf 12249124497688531386436)) (lf 62129856913457) (lf 963864887183458348)))) (node (node (node (node (lf 1138821) (lf 95666438127662) (lf 1138821) (lf 1138821)) (node (lf 11068532859376786292772) (lf 1130525562327777302) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 44535523139599) (lf 8191291199919214952470) (lf 44535523139599) (lf 44535523139599)) (lf 2056419)) (node (node (lf 13624270987) (lf 11677974574) (lf 13624270987) (lf 13624270987)) (node (lf 797232803100295312) (lf 16846127292) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 122609976631495) (lf 990888686185218086) (lf 122609976631495) (lf 122609976631495)) (lf 3244301)) (node (node (lf 7748434236364146507923) (lf 1015920) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 103916399583387) (lf 990882087370522636) (lf 103916399583387) (lf 103916399583387)) (node (lf 14832836817) (lf 999920077514719312) (lf 14832836817) (lf 14832836817)) (lf 3424599)) (node (node (lf 8338730055520019054755) (lf 8456634452) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 8486430125394151096454) (lf 6789122476433113088020) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 109412288176133264657432618) (lf 12080701492))) (node (node (node (lf 565253) (lf 102263507779642) (lf 565253) (lf 565253)) (node (lf 130303739076749) (lf 1022413883174158368) (lf 130303739076749) (lf 130303739076749)) (node (lf 131405532684431) (lf 846777895350632474) (lf 131405532684431) (lf 131405532684431)) (lf 16443547829)) (node (node (lf 1171471) (lf 119859250413626) (lf 1171471) (lf 1171471)) (node (lf 12550824083) (lf 138003474939984) (lf 12550824083) (lf 12550824083)) (node (lf 1777879) (lf 7674737344151785357360) (lf 1777879) (lf 1777879)) (lf 3195173)) (node (node (lf 963853893275631750) (lf 810743598894448686) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 69823216705583) (lf 990899679556829196) (lf 69823216705583) (lf 69823216705583)) (lf 1859747) (lf 3391845)) (node (node (lf 1368103) (lf 1022408384273760268) (lf 1368103) (lf 1368103)) (node (lf 14027399367) (lf 7010555462912068419604) (lf 14027399367) (lf 14027399367)) (lf 8389533805) (lf 14630469637))) (node (node (node (lf 204805) (lf 1035945570965700694) (lf 204805) (lf 204805)) (node (lf 91277957943850287122169870) (lf 124809335046180) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 14027448465) (lf 6789194540624220913696) (lf 14027448465) (lf 14027448465)) (lf 1007675)) (node (node (lf 2214731791) (lf 117661569302606) (lf 2214731791) (lf 2214731791)) (node (lf 9002857884217955877012) (lf 7969633027961332547596) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 121510733439179) (lf 120959433932868) (lf 121510733439179) (lf 121510733439179)) (lf 3522869)) (node (node (lf 10805780629) (lf 98963563380788) (lf 10805780629) (lf 10805780629)) (node (lf 13356277955) (lf 990879888481452046) (lf 13356277955) (lf 13356277955)) (lf 108203214782563847118798918) (lf 3441009)) (node (node (lf 3288670245) (lf 1022408384407977998) (lf 3288670245) (lf 3288670245)) (node (lf 13758980291) (lf 990896381558767636) (lf 13758980291) (lf 13758980291)) (lf 7584211023) (lf 1015815))) (node (node (node (lf 1646737) (lf 119858310889516) (lf 1646737) (lf 1646737)) (node (lf 8781442908838841073806) (lf 1022431476434206768) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 48933972369429) (lf 990896382364074016) (lf 48933972369429) (lf 48933972369429)) (lf 115457101795695841518534718)) (node (node (lf 11879587985) (lf 126458199326806) (lf 11879587985) (lf 11879587985)) (node (lf 3825639465) (lf 6493947545257412608012) (lf 3825639465) (lf 3825639465)) (node (lf 69825364451407) (lf 990910678028714046) (lf 69825364451407) (lf 69825364451407)) (lf 3547567)) (node (node (lf 2214813717) (lf 8486466157483194499150) (lf 2214813717) (lf 2214813717)) (node (lf 8412634141899923931268) (lf 999920073085534222) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 62129454227497) (lf 3539325)) (node (node (lf 3154485291) (lf 1022424877485293588) (lf 3154485291) (lf 3154485291)) (node (lf 121509793849485) (lf 8191093041535610290198) (lf 121509793849485) (lf 121509793849485)) (lf 13577312605488510795824) (lf 94566926385196)))) (node (node (node (node (lf 1204359) (lf 98964972666932) (lf 1204359) (lf 1204359)) (node (lf 103915728511147) (lf 1022408385213284378) (lf 103915728511147) (lf 103915728511147)) (node (lf 52232104534031) (lf 6789122479731647971354) (lf 52232104534031) (lf 52232104534031)) (lf 1859763)) (node (node (lf 1155085) (lf 12080283700) (lf 1155085) (lf 1155085)) (node (lf 1466419) (lf 1022425980218163268) (lf 1466419) (lf 1466419)) (node (lf 999917878962176198) (lf 990893084902883376) (lf 999917878962176198) (lf 999917878962176198)) (lf 3260687)) (node (node (lf 810731505810817156) (lf 7895990184446622285868) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 9224218816401005428890) (lf 846773496364531724) (lf 9224218816401005428890) (lf 9224218816401005428890)) (lf 14832771233) (lf 3342681)) (node (node (lf 55528894341157) (lf 1035945570361720918) (lf 55528894341157) (lf 55528894341157)) (node (lf 1646665) (lf 7674566191972782178324) (lf 1646665) (lf 1646665)) (lf 1941675) (lf 13691314252))) (node (node (node (lf 1613957) (lf 113258624057422) (lf 1613957) (lf 1613957)) (node (lf 8707655931444491223180) (lf 1022425977802244128) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 8781587041621250719886) (lf 120958896783386) (lf 8781587041621250719886) (lf 8781587041621250719886)) (lf 2007273)) (node (node (lf 81605370723237347941498886) (lf 12483264570) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 11363716796102272647188) (lf 1022439175700070488) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 1777865) (lf 936852088934760504) (lf 1777865) (lf 1777865)) (lf 3260711)) (node (node (lf 3825410071) (lf 95665968021550) (lf 3825410071) (lf 3825410071)) (node (lf 4228325425) (lf 999920072951316492) (lf 4228325425) (lf 4228325425)) (lf 107598678076773038304280612) (lf 3359079)) (node (node (lf 10847144907794660253702) (lf 1022424876948422668) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 14564270277) (lf 7231952420594004721684) (lf 14564270277) (lf 14564270277)) (lf 7315693645) (lf 15301640197))) (node (node (node (lf 598033) (lf 125353251962980) (lf 598033) (lf 598033)) (node (lf 97318524477583) (lf 1022413883576811558) (lf 97318524477583) (lf 97318524477583)) (node (lf 1728595) (lf 8191147090228696973344) (lf 1728595) (lf 1728595)) (lf 1711436586065756268)) (node (node (lf 3288473613) (lf 13825343566) (lf 3288473613) (lf 3288473613)) (node (lf 12819308711) (lf 6493920523659648335884) (lf 12819308711) (lf 12819308711)) (node (lf 122610245001371) (lf 999907981544636486) (lf 122610245001371) (lf 122610245001371)) (lf 3326265)) (node (node (lf 14563942553) (lf 1035926878798266420) (lf 14563942553) (lf 14563942553)) (node (lf 14161600707) (lf 846773496498749454) (lf 14161600707) (lf 14161600707)) (lf 131407277777063) (lf 3424627)) (node (node (lf 7046832169) (lf 1022435872199081998) (lf 7046832169) (lf 7046832169)) (node (lf 14698537163) (lf 8191291198819703324692) (lf 14698537163) (lf 14698537163)) (lf 7449927727) (lf 1032199))) (node (node (node (lf 7379454317793767374980) (lf 11543756844) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 1450033) (lf 1044959919931719728) (lf 1450033) (lf 1450033)) (node (lf 12544182333624451366932) (lf 990906277968871456) (lf 12544182333624451366932) (lf 12544182333624451366932)) (lf 3326211)) (node (node (lf 1543675923) (lf 125358956118106) (lf 1543675923) (lf 1543675923)) (node (lf 1515689) (lf 7969687071156861091852) (lf 1515689) (lf 1515689)) (node (lf 14967070935) (lf 990906280384790596) (lf 14967070935) (lf 14967070935)) (lf 3162439)) (node (node (lf 156132798840852) (lf 1026933973194670158) (lf 156132798840852) (lf 156132798840852)) (node (lf 1630279) (lf 846759203250028564) (lf 1630279) (lf 1630279)) (lf 15638241481) (lf 3441023)) (node (node (lf 11745468587) (lf 124809334915092) (lf 11745468587) (lf 11745468587)) (node (lf 121510062301325) (lf 990893083158052886) (lf 121510062301325) (lf 121510062301325)) (lf 958515) (lf 94566456066055))))) (node (node (node (node (node (lf 155653) (lf 927837189676056622) (lf 155653) (lf 155653)) (node (lf 12550791339) (lf 1022408384944848918) (lf 12550791339) (lf 12550791339)) (node (lf 8117504253868195217548) (lf 999902481436360726) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 811059)) (node (node (lf 2885902347) (lf 11677630510) (lf 2885902347) (lf 2885902347)) (node (lf 7583703081) (lf 1022435875017654328) (lf 7583703081) (lf 7583703081)) (node (lf 52232775721031) (lf 7969786163542802956324) (lf 52232775721031) (lf 52232775721031)) (lf 3178761)) (node (node (lf 12013707411) (lf 126459138850916) (lf 12013707411) (lf 12013707411)) (node (lf 11585104751532957909034) (lf 6789122472035066576908) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 14967087321) (lf 990906280519008326) (lf 14967087321) (lf 14967087321)) (lf 3440973)) (node (node (lf 270361) (lf 1026938369496236116) (lf 270361) (lf 270361)) (node (lf 98531217821735768226848774) (lf 846761402273316884) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (lf 893003) (lf 126452763508743))) (node (node (node (lf 1597587) (lf 98964973010996) (lf 1597587) (lf 1597587)) (node (lf 103915728511141) (lf 1022431474957811738) (lf 103915728511141) (lf 103915728511141)) (node (lf 114912858267791) (lf 8191075029336124031002) (lf 114912858267791) (lf 114912858267791)) (lf 8389566549)) (node (node (lf 81000834017446539126980612) (lf 12080513076) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 12550840499) (lf 1044959921273897028) (lf 12550840499) (lf 12550840499)) (node (lf 1777753) (lf 972880885416919088) (lf 1777753) (lf 1777753)) (lf 3277079)) (node (node (lf 1237015) (lf 927836089694666796) (lf 1237015) (lf 1237015)) (node (lf 12685099180) (lf 882808890453426188) (lf 12685099180) (lf 12685099180)) (lf 1712289) (lf 3490139)) (node (node (lf 125905692565667) (lf 126452293927014) (lf 125905692565667) (lf 125905692565667)) (node (lf 5436416069) (lf 6493992585651732906004) (lf 5436416069) (lf 5436416069)) (lf 1859787) (lf 688133))) (node (node (node (lf 581639) (lf 7516880901) (lf 581639) (lf 581639)) (node (lf 34637904994343) (lf 1022439171941974048) (lf 34637904994343) (lf 34637904994343)) (node (lf 62127843434573) (lf 990910675612794906) (lf 62127843434573) (lf 62127843434573)) (lf 1908921)) (node (node (lf 783705509597364358) (lf 119860458373196) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 103916265447573) (lf 1044959923018727518) (lf 103916265447573) (lf 103916265447573)) (node (lf 12765696389844703002650) (lf 990899682509619256) (lf 12765696389844703002650) (lf 12765696389844703002650)) (lf 3522861)) (node (node (lf 3825475609) (lf 1035923579323858990) (lf 3825475609) (lf 3825475609)) (node (lf 175926021652512) (lf 6124994650483552600078) (lf 175926021652512) (lf 175926021652512)) (lf 9003074085041039229124) (lf 3342697)) (node (node (lf 15503581351) (lf 138003474382860) (lf 15503581351) (lf 15503581351)) (node (lf 1663051) (lf 882808890990297108) (lf 1663051) (lf 1663051)) (lf 15906676941) (lf 15436144742))) (node (node (node (lf 1646727) (lf 126452159528967) (lf 1646727) (lf 1646727)) (node (lf 96218744414351) (lf 124809335062566) (lf 96218744414351) (lf 96218744414351)) (node (lf 6107619411) (lf 855787294031331360) (lf 6107619411) (lf 6107619411)) (lf 69826975227999)) (node (node (lf 9731956877) (lf 15301640276) (lf 9731956877) (lf 9731956877)) (node (lf 12819161239) (lf 7969660049559096819724) (lf 12819161239) (lf 12819161239)) (node (lf 9224362949183415074970) (lf 999917877149286488) (lf 9224362949183415074970) (lf 9224362949183415074970)) (lf 3506491)) (node (node (lf 10404369013426299748362) (lf 112158642438220) (lf 10404369013426299748362) (lf 10404369013426299748362)) (node (lf 46734412161093) (lf 990896381156114446) (lf 46734412161093) (lf 46734412161093)) (lf 1071983720075411622) (lf 3219847)) (node (node (lf 15637749927) (lf 1022401787740766228) (lf 15637749927) (lf 15637749927)) (node (lf 1679437) (lf 990876590483390486) (lf 1679437) (lf 1679437)) (lf 16040911023) (lf 918828887084204039)))) (node (node (node (node (lf 548875) (lf 1026916381478387758) (lf 548875) (lf 548875)) (node (lf 1417261) (lf 1022435872735952918) (lf 1417261) (lf 1417261)) (node (lf 8707854109071898083468) (lf 8560172038198548529174) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 2007267)) (node (node (lf 13624254603) (lf 126455514972206) (lf 13624254603) (lf 13624254603)) (node (lf 97318524526737) (lf 124808529936464) (lf 97318524526737) (lf 97318524526737)) (node (lf 52232641372183) (lf 999920074561929252) (lf 52232641372183) (lf 52232641372183)) (lf 3293449)) (node (node (lf 14161207443) (lf 15435956326) (lf 14161207443) (lf 14161207443)) (node (lf 105016045559979) (lf 990879888347234316) (lf 105016045559979) (lf 105016045559979)) (node (lf 14967054497) (lf 990910679236673616) (lf 14967054497) (lf 14967054497)) (lf 3342673)) (node (node (lf 11208532131) (lf 125352782102612) (lf 11208532131) (lf 11208532131)) (node (lf 127008023044291) (lf 8191048004439824875540) (lf 127008023044291) (lf 127008023044291)) (lf 909355) (lf 11678031918))) (node (node (node (lf 106501) (lf 102260219002885) (lf 106501) (lf 106501)) (node (lf 130304007577741) (lf 1044959918455324698) (lf 130304007577741) (lf 130304007577741)) (node (lf 113813078204559) (lf 990883187821690906) (lf 113813078204559) (lf 113813078204559)) (lf 7852433461)) (node (node (lf 7527046280383705464964) (lf 113262180548666) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 1466531) (lf 1022439174492110918) (lf 1466531) (lf 1466531)) (node (lf 12691760790363645214744) (lf 990896383437815856) (lf 12691760790363645214744) (lf 12691760790363645214744)) (lf 3277083)) (node (node (lf 118207768879251) (lf 981879285223211052) (lf 118207768879251) (lf 118207768879251)) (node (lf 4228341807) (lf 999902480765272076) (lf 4228341807) (lf 4228341807)) (lf 1876195) (lf 3318163)) (node (node (lf 6641602578041397330052) (lf 1022401787203895308) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 7047094345) (lf 846767999343181844) (lf 7047094345) (lf 7047094345)) (lf 9224444023323630321834) (lf 14362386518))) (node (node (node (lf 1630343) (lf 8926511188) (lf 1630343) (lf 1630343)) (node (lf 34637770711055) (lf 1022418281489170468) (lf 34637770711055) (lf 34637770711055)) (node (lf 12396716465226405969936) (lf 990882088712699936) (lf 12396716465226405969936) (lf 12396716465226405969936)) (lf 1024123)) (node (node (lf 927837190347636870) (lf 13691224140) (lf 927837190347636870) (lf 927837190347636870)) (node (lf 9002857885867424759972) (lf 7231763265011608305676) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 122610379350227) (lf 1044956072177893432) (lf 122610379350227) (lf 122610379350227)) (lf 3211569)) (node (node (lf 10805780631) (lf 927840487606960180) (lf 10805780631) (lf 10805780631)) (node (lf 4765294659) (lf 6493974567954688507918) (lf 4765294659) (lf 4765294659)) (lf 9003074083391570215076) (lf 3285391)) (node (node (lf 3288670247) (lf 1022399588314824718) (lf 3288670247) (lf 3288670247)) (node (lf 6107521091) (lf 999902481302142996) (lf 6107521091) (lf 6107521091)) (lf 1957999) (lf 1106032))) (node (node (node (lf 1646725) (lf 113261241024556) (lf 1646725) (lf 1646725)) (node (lf 131403384938639) (lf 1022418282294476848) (lf 131403384938639) (lf 131403384938639)) (node (lf 14698569923) (lf 120958896832544) (lf 14698569923) (lf 14698569923)) (lf 14093884496544902529086)) (node (node (lf 10805715085) (lf 1032276) (lf 10805715085) (lf 10805715085)) (node (lf 104465954029718) (lf 846759202713157644) (lf 104465954029718) (lf 104465954029718)) (node (lf 1826911) (lf 1044957171957956702) (lf 1826911) (lf 1826911)) (lf 3375425)) (node (node (lf 119857170497674) (lf 113258019848270) (lf 119857170497674) (lf 119857170497674)) (node (lf 125907840311491) (lf 990906276760911886) (lf 125907840311491) (lf 125907840311491)) (lf 62129454243913) (lf 3441021)) (node (node (lf 12416589993) (lf 1022418280415428628) (lf 12416589993) (lf 12416589993)) (node (lf 12249124497688531386380) (lf 990879889018322966) (lf 12249124497688531386380) (lf 12249124497688531386380)) (lf 62129454063665) (lf 1026915279751708679)))) (node (node (node (node (lf 1204357) (lf 95665967710215) (lf 1204357) (lf 1204357)) (node (lf 90673421184014633310388236) (lf 1044959918186889238) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 52232238784583) (lf 990910675344359446) (lf 52232238784583) (lf 52232238784583)) (lf 2056403)) (node (node (lf 11476885643) (lf 102266661453876) (lf 11476885643) (lf 11476885643)) (node (lf 97318457409680) (lf 138003608993886) (lf 97318457409680) (lf 97318457409680)) (node (lf 122609976631447) (lf 8560081975002093977638) (lf 122609976631447) (lf 122609976631447)) (lf 3162383)) (node (node (lf 1220629) (lf 1032304) (lf 1220629) (lf 1220629)) (node (lf 105015911276699) (lf 846767998806310924) (lf 105015911276699) (lf 105015911276699)) (node (lf 1810649) (lf 999920078051590232) (lf 1810649) (lf 1810649)) (lf 3178841)) (node (node (lf 1351717) (lf 8456732756) (lf 1351717) (lf 1351717)) (node (lf 8486466154191170060422) (lf 846764700808249364) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 1958125) (lf 12483338298))) (node (node (node (lf 1155205) (lf 1026932871938015239) (lf 1155205) (lf 1155205)) (node (lf 130304812884109) (lf 1022418281220735008) (lf 130304812884109) (lf 130304812884109)) (node (lf 131406606491791) (lf 990893083426488346) (lf 131406606491791) (lf 131406606491791)) (lf 8523800679)) (node (node (lf 43433863553039) (lf 125356808634426) (lf 43433863553039) (lf 43433863553039)) (node (lf 1482805) (lf 1022439175163199568) (lf 1482805) (lf 1482805)) (node (lf 14564384921) (lf 990906279042613296) (lf 14564384921) (lf 14564384921)) (lf 3227941)) (node (node (lf 1253401) (lf 918829989951537198) (lf 1253401) (lf 1253401)) (node (lf 1432213954964701230) (lf 990900779068473356) (lf 1432213954964701230) (lf 1432213954964701230)) (lf 1876069) (lf 3424613)) (node (node (lf 10846892702916925472774) (lf 1022413881831981068) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 14564270279) (lf 990888684977258516) (lf 14564270279) (lf 14564270279)) (lf 7584194637) (lf 14630821978))) (node (node (node (lf 598021) (lf 117656670568534) (lf 598021) (lf 598021)) (node (lf 91277957943850287122137102) (lf 138003474579492) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 14027432137) (lf 846773497706709024) (lf 14027432137) (lf 14027432137)) (lf 2056411)) (node (node (lf 3288473615) (lf 119860592590926) (lf 3288473615) (lf 3288473615)) (node (lf 12819308723) (lf 990869992742436876) (lf 12819308723) (lf 12819308723)) (node (lf 121510733439131) (lf 999906882033008708) (lf 121510733439131) (lf 121510733439131)) (lf 3178809)) (node (node (lf 12416393365) (lf 98964502904884) (lf 12416393365) (lf 12416393365)) (node (lf 13624713411) (lf 990882087504740366) (lf 13624713411) (lf 13624713411)) (lf 108203214782563847118798886) (lf 3457393)) (node (node (lf 3825541157) (lf 1022413881966198798) (lf 3825541157) (lf 3825541157)) (node (lf 14698520779) (lf 990899680093700116) (lf 14698520779) (lf 14698520779)) (lf 7584210991) (lf 1106044))) (node (node (node (lf 1384601) (lf 126455380754476) (lf 1384601) (lf 1384601)) (node (lf 8781505959783715651726) (lf 1022435874480783408) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 48933972254741) (lf 8191210140623480274976) (lf 48933972254741) (lf 48933972254741)) (lf 3162371)) (node (node (lf 14027071633) (lf 14362214486) (lf 14027071633) (lf 14027071633)) (node (lf 3825639449) (lf 6789095450437302304780) (lf 3825639449) (lf 3825639449)) (node (lf 69825364418639) (lf 7674737355146901635140) (lf 69825364418639) (lf 69825364418639)) (lf 3178821)) (node (node (lf 2214813709) (lf 963883577471844430) (lf 2214813709) (lf 2214813709)) (node (lf 1026930679425286276) (lf 1044956069359321102) (lf 1026930679425286276) (lf 1026930679425286276)) (lf 13282128667113555558440) (lf 3359103)) (node (node (lf 3959791659) (lf 1022425976996937748) (lf 3959791659) (lf 3959791659)) (node (lf 121510062301381) (lf 8191102048734865047574) (lf 121510062301381) (lf 121510062301381)) (lf 974965) (lf 94565516541959)))) (node (node (node (node (lf 1204363) (lf 1026919680013271092) (lf 1204363) (lf 1204363)) (node (lf 97318390292621) (lf 1022413882771505178) (lf 97318390292621) (lf 97318390292621)) (node (lf 52232104501263) (lf 846764701210902554) (lf 52232104501263) (lf 52232104501263)) (lf 1728691)) (node (node (lf 5167489035) (lf 117659824472116) (lf 5167489035) (lf 5167489035)) (node (lf 3959857203) (lf 1022431477776384068) (lf 3959857203) (lf 3959857203)) (node (lf 999917878962176150) (lf 8191183127821809025072) (lf 999917878962176150) (lf 999917878962176150)) (lf 3326223)) (node (node (lf 83572884127876) (lf 783720901618548780) (lf 83572884127876) (lf 83572884127876)) (node (lf 9224227823600260169882) (lf 990888684440387596) (lf 9224227823600260169882) (lf 9224227823600260169882)) (lf 1810593) (lf 3359067)) (node (node (lf 88253503491431971867082756) (lf 117656200904790) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 4899528773) (lf 7969714097152671875092) (lf 4899528773) (lf 4899528773)) (lf 1958115) (lf 13825064965))) (node (node (node (lf 1105927) (lf 117653516222469) (lf 1105927) (lf 1105927)) (node (lf 8707709976289488486540) (lf 1022431475360464928) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 8781650092566125297806) (lf 1044938477978583066) (lf 8781650092566125297806) (lf 8781650092566125297806)) (lf 2007257)) (node (node (lf 9961593105863934074886) (lf 12483280954) (lf 9961593105863934074886) (lf 9961593105863934074886)) (node (lf 11363716797751741415444) (lf 1044959922616074328) (lf 11363716797751741415444) (lf 11363716797751741415444)) (node (lf 1777817) (lf 999902483718062136) (lf 1777817) (lf 1777817)) (lf 3309863)) (node (node (lf 5972893719) (lf 963865985285799982) (lf 5972893719) (lf 5972893719)) (node (lf 4228325409) (lf 1044956069225103372) (lf 4228325409) (lf 4228325409)) (lf 107598678076771388835266596) (lf 3408231)) (node (node (lf 11745435815) (lf 1022425976460066828) (lf 11745435815) (lf 11745435815)) (node (lf 15638012101) (lf 7969822183543728963604) (lf 15638012101) (lf 15638012101)) (lf 7315693613) (lf 15301910628))) (node (node (node (lf 79791760605869320014184452) (lf 125351842578439) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 131403519221927) (lf 1022418281623388198) (lf 131403519221927) (lf 131403519221927)) (node (lf 5839167571) (lf 846777895753285664) (lf 5839167571) (lf 5839167571)) (lf 208915598884980)) (node (node (lf 5435957261) (lf 13825441870) (lf 5435957261) (lf 5435957261)) (node (lf 12819308695) (lf 6789068428839538032652) (lf 12819308695) (lf 12819308695)) (node (lf 120410684874907) (lf 972891881338503248) (lf 120410684874907) (lf 120410684874907)) (lf 3359035)) (node (node (lf 14564139161) (lf 927843785336537146) (lf 14564139161) (lf 14564139161)) (node (lf 14161633475) (lf 7305703364793423233038) (lf 14161633475) (lf 14161633475)) (lf 128108608413863) (lf 3539315)) (node (node (lf 7046897705) (lf 124809334865934) (lf 7046897705) (lf 7046897705)) (node (lf 13893197963) (lf 990910675210141716) (lf 13893197963) (lf 13893197963)) (lf 8523735119) (lf 1106046))) (node (node (node (lf 1138699) (lf 98967723868206) (lf 1138699) (lf 1138699)) (node (lf 3288719405) (lf 124807187726392) (lf 3288719405) (lf 3288719405)) (node (lf 12544308436063486623764) (lf 990910676015448096) (lf 12544308436063486623764) (lf 12544308436063486623764)) (lf 3416479)) (node (node (lf 1812127763) (lf 126458467762266) (lf 1812127763) (lf 1812127763)) (node (lf 1515673) (lf 990876589812301836) (lf 1515673) (lf 1515673)) (node (lf 14967070927) (lf 8560226106682844512324) (lf 14967070927) (lf 14967070927)) (lf 3227975)) (node (node (lf 156132798840844) (lf 1035941172315209806) (lf 156132798840844) (lf 156132798840844)) (node (lf 56630687948871) (lf 7969669061156398088212) (lf 56630687948871) (lf 56630687948871)) (lf 15638241449) (lf 3473791)) (node (node (lf 11611234467) (lf 138003474448404) (lf 11611234467) (lf 11611234467)) (node (lf 130306155323533) (lf 8191183113528157863958) (lf 130306155323533) (lf 130306155323533)) (lf 974947) (lf 94567060717612))))) (node (node (node (node (node (lf 286725) (lf 95663149137925) (lf 286725) (lf 286725)) (node (lf 11745452171) (lf 1022424877619511318) (lf 11745452171) (lf 11745452171)) (node (lf 8707800064226900869260) (lf 990896381692985366) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 679987)) (node (node (lf 9597722763) (lf 117659421818926) (lf 9597722763) (lf 9597722763)) (node (lf 7583703057) (lf 124809335210040) (lf 7583703057) (lf 7583703057)) (node (lf 65427317923927) (lf 990888686051000356) (lf 65427317923927) (lf 65427317923927)) (lf 3211529)) (node (node (lf 14161191059) (lf 15301738596) (lf 14161191059) (lf 14161191059)) (node (lf 11585104751532957909018) (lf 846764700271378444) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 1827037) (lf 990910678565584966) (lf 1827037) (lf 1827037)) (lf 3457357)) (node (node (lf 270353) (lf 1035945568885194836) (lf 270353) (lf 270353)) (node (lf 118211393167559) (lf 7674539170375017906196) (lf 118211393167559) (lf 118211393167559)) (lf 892971) (lf 8926511111))) (node (node (node (lf 1597603) (lf 98965107228724) (lf 1597603) (lf 1597603)) (node (lf 97318390243469) (lf 1022435873004388378) (lf 97318390243469) (lf 97318390243469)) (node (lf 122609573945487) (lf 8560009910810986151962) (lf 122609573945487) (lf 122609573945487)) (lf 8389566517)) (node (node (lf 112711552835723) (lf 12080611380) (lf 112711552835723) (lf 112711552835723)) (node (lf 12148170915) (lf 1022431477910601798) (lf 12148170915) (lf 12148170915)) (node (lf 48934106603593) (lf 120958896963632) (lf 48934106603593) (lf 48934106603593)) (lf 3293463)) (node (node (lf 1252013892092182534) (lf 94565516869676) (lf 1252013892092182534) (lf 1252013892092182534)) (node (lf 103916332548268) (lf 936852085981970444) (lf 103916332548268) (lf 103916332548268)) (lf 999920078052524192) (lf 3539291)) (node (node (lf 125906229436579) (lf 1022395190134030348) (lf 125906229436579) (lf 125906229436579)) (node (lf 5973286981) (lf 6789140490831622602772) (lf 5973286981) (lf 5973286981)) (lf 1859755) (lf 1089620))) (node (node (node (lf 1171591) (lf 8926396500) (lf 1171591) (lf 1171591)) (node (lf 26941189316623) (lf 1044959918857977888) (lf 26941189316623) (lf 26941189316623)) (node (lf 62127843418129) (lf 999920073890840602) (lf 62127843418129) (lf 62127843418129)) (lf 1777849)) (node (node (lf 927820697673220230) (lf 125358016593996) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 101716973625493) (lf 5460875833932270125068) (lf 101716973625493) (lf 101716973625493)) (node (lf 12765696389844702937114) (lf 990906279579484216) (lf 12765696389844702937114) (lf 12765696389844702937114)) (lf 3359023)) (node (node (lf 5972959257) (lf 1035923580263383086) (lf 5972959257) (lf 5972959257)) (node (lf 175926021586976) (lf 8191029986742780477454) (lf 175926021586976) (lf 175926021586976)) (lf 9003074085041039229092) (lf 3359083)) (node (node (lf 8486285992611741450374) (lf 1022439170599796748) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 5302231115) (lf 936852086518841364) (lf 5302231115) (lf 5302231115)) (lf 15906676909) (lf 917509))) (node (node (node (lf 1187973) (lf 8926494832) (lf 1187973) (lf 1187973)) (node (lf 105015105904783) (lf 138003474595878) (lf 105015105904783) (lf 105015105904783)) (node (lf 14698602707) (lf 882808891795603488) (lf 14698602707) (lf 14698602707)) (lf 69826975227967)) (node (node (lf 10805715087) (lf 15435874388) (lf 10805715087) (lf 10805715087)) (node (lf 104465954128038) (lf 990873291277369356) (lf 104465954128038) (lf 104465954128038)) (node (lf 9224371956382669815962) (lf 1044953873423073368) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 3522875)) (node (node (lf 120409073868947) (lf 8486466156383682871372) (lf 120409073868947) (lf 120409073868947)) (node (lf 55531042086981) (lf 990899679691046926) (lf 55531042086981) (lf 55531042086981)) (lf 1908841) (lf 3375485)) (node (node (lf 11879653541) (lf 1022405086275698708) (lf 11879653541) (lf 11879653541)) (node (lf 44535388921869) (lf 6789122477532624715798) (lf 44535388921869) (lf 44535388921869)) (lf 16040714415) (lf 94563637493765)))) (node (node (node (node (lf 548883) (lf 1035923580733145134) (lf 548883) (lf 548883)) (node (lf 26941055082509) (lf 124809334931478) (lf 26941055082509) (lf 26941055082509)) (node (lf 1695823) (lf 8191246163922941165590) (lf 1695823) (lf 1695823)) (lf 2007251)) (node (node (lf 10403045515) (lf 11677859886) (lf 10403045515) (lf 10403045515)) (node (lf 797232803100295312) (lf 14765490275) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 103367511432038389123694614) (lf 1044956070835716132) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (lf 3326217)) (node (node (lf 12013756563) (lf 15436054630) (lf 12013756563) (lf 12013756563)) (node (lf 105016045559963) (lf 8191075021639542636556) (lf 105016045559963) (lf 105016045559963)) (node (lf 1827025) (lf 8191327260602071187536) (lf 1827025) (lf 1827025)) (lf 3424597)) (node (node (lf 12013838499) (lf 126452293746772) (lf 12013838499) (lf 12013838499)) (node (lf 127008023109831) (lf 8559982885914686996500) (lf 127008023109831) (lf 127008023109831)) (lf 811051) (lf 11678048302))) (node (node (node (lf 172037) (lf 102263507550266) (lf 172037) (lf 172037)) (node (lf 103915460010125) (lf 1022407286104293408) (lf 103915460010125) (lf 103915460010125)) (node (lf 122609439694991) (lf 846773497304055834) (lf 122609439694991) (lf 122609439694991)) (lf 2007269)) (node (node (lf 918828891447050372) (lf 12482936890) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 1466515) (lf 1022435876628267088) (lf 1466515) (lf 1466515)) (node (lf 1549287205854838808) (lf 8191210149419573297200) (lf 1549287205854838808) (lf 1549287205854838808)) (lf 3490077)) (node (node (lf 14429659287) (lf 1035922479812231212) (lf 14429659287) (lf 14429659287)) (node (lf 8523341883) (lf 1044938477039058956) (lf 8523341883) (lf 8523341883)) (lf 1892579) (lf 3514795)) (node (node (lf 8412490009117514285188) (lf 1022405085738827788) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 7047159881) (lf 6789194534027151147028) (lf 7047159881) (lf 7047159881)) (lf 1941613) (lf 14362001415))) (node (node (node (lf 139271) (lf 8456404999) (lf 139271) (lf 139271)) (node (lf 91276186993368266130636814) (lf 1022424878559035428) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 14027448525) (lf 846768000148488224) (lf 14027448525) (lf 14027448525)) (lf 1040507)) (node (node (lf 1187857) (lf 13691240524) (lf 1187857) (lf 1187857)) (node (lf 9002857885867424759956) (lf 7305550241306580729868) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 122610379350219) (lf 936853188714823742) (lf 122610379350219) (lf 122610379350219)) (lf 3309873)) (node (node (lf 12416393367) (lf 927840487741177908) (lf 12416393367) (lf 12416393367)) (node (lf 5033746499) (lf 846764700405596174) (lf 5033746499) (lf 5033746499)) (lf 1892455) (lf 3375473)) (node (node (lf 3825541159) (lf 1022401787338113038) (lf 3825541159) (lf 3825541159)) (node (lf 6107521035) (lf 1044938477575929876) (lf 6107521035) (lf 6107521035)) (lf 7584211047) (lf 1015813))) (node (node (node (lf 1253521) (lf 11543412780) (lf 1253521) (lf 1253521)) (node (lf 7010555477762724118670) (lf 124807187660848) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 14698569875) (lf 999902482107449376) (lf 14698569875) (lf 14698569875)) (lf 14093884496544902398014)) (node (node (lf 11879456909) (lf 119861129461846) (lf 11879456909) (lf 11879456909)) (node (lf 104465551376534) (lf 990874390789013516) (lf 104465551376534) (lf 104465551376534)) (node (lf 52232909938767) (lf 990899682912272446) (lf 52232909938767) (lf 52232909938767)) (lf 3408193)) (node (node (lf 119859250946194) (lf 113258154065998) (lf 119859250946194) (lf 119859250946194)) (node (lf 125907840344261) (lf 990910674807488526) (lf 125907840344261) (lf 125907840344261)) (lf 62129454243881) (lf 3473789)) (node (node (lf 15637815465) (lf 124807187431444) (lf 15637815465) (lf 15637815465)) (node (lf 12249124496039062568972) (lf 8191075027137100775446) (lf 12249124496039062568972) (lf 12249124496039062568972)) (lf 13577312605488510992464) (lf 1035922481221517356)))) (node (node (node (node (lf 1597573) (lf 95666572345390) (lf 1597573) (lf 1597573)) (node (lf 11068532859376786292748) (lf 1022405086678351898) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 44535523106831) (lf 8560289131788860375062) (lf 44535523106831) (lf 44535523106831)) (lf 2056371)) (node (node (lf 13624369291) (lf 112162266251316) (lf 13624369291) (lf 13624369291)) (node (lf 97318457376912) (lf 1022424880303865918) (lf 97318457376912) (lf 97318457376912)) (node (lf 118211661586583) (lf 8560118003799113007142) (lf 118211661586583) (lf 118211661586583)) (lf 3211535)) (node (node (lf 5704458261) (lf 1032316) (lf 5704458261) (lf 5704458261)) (node (lf 9224227824150620029098) (lf 990883186882166796) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 14832836769) (lf 1044957174105440350) (lf 14832836769) (lf 14832836769)) (lf 3227993)) (node (node (lf 55528894275619) (lf 8486529212276024311894) (lf 55528894275619) (lf 55528894275619)) (node (lf 8486466157489772093574) (lf 7010483405318030360596) (lf 8486466157489772093574) (lf 8486466157489772093574)) (lf 1941731) (lf 13691297868))) (node (node (node (lf 1220741) (lf 112159112429644) (lf 1220741) (lf 1220741)) (node (lf 6936768500368374268044) (lf 124807187529760) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 8781650092566125297862) (lf 936852086921494554) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 8523800663)) (node (node (lf 9961448974183116652550) (lf 126456320278586) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 31339638464533) (lf 1044959922079203408) (lf 31339638464533) (lf 31339638464533)) (node (lf 14564384969) (lf 990910677089189936) (lf 14564384969) (lf 14564384969)) (lf 3162407)) (node (node (lf 1677910037) (lf 927837189072076846) (lf 1677910037) (lf 1677910037)) (node (lf 12819325103) (lf 990906276626694156) (lf 12819325103) (lf 12819325103)) (lf 57731139018789) (lf 3457381)) (node (node (lf 88859811084653856798556166) (lf 1022418279878557708) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 15638012103) (lf 846777894947979284) (lf 15638012103) (lf 15638012103)) (lf 7584194605) (lf 14630469639))) (node (node (node (lf 204817) (lf 119855693824090) (lf 204817) (lf 204817)) (node (lf 105015240155307) (lf 1022439172210409508) (lf 105015240155307) (lf 105015240155307)) (node (lf 14027432081) (lf 7674638256163890004000) (lf 14027432081) (lf 14027432081)) (lf 2056379)) (node (node (lf 5435957263) (lf 125358150811726) (lf 5435957263) (lf 5435957263)) (node (lf 12416606375) (lf 8190993956846249820172) (lf 12416606375) (lf 12416606375)) (node (lf 121510733373595) (lf 972886383780364358) (lf 121510733373595) (lf 121510733373595)) (lf 3227961)) (node (node (lf 14563877013) (lf 981883683269722164) (lf 14563877013) (lf 14563877013)) (node (lf 14161584323) (lf 846767998940528654) (lf 14161584323) (lf 14161584323)) (lf 108203214782563297027211302) (lf 3482023)) (node (node (lf 7046766629) (lf 1022424877082640398) (lf 7046766629) (lf 7046766629)) (node (lf 13758980235) (lf 990900779605344276) (lf 13758980235) (lf 13758980235)) (lf 8523735143) (lf 1032197))) (node (node (node (lf 1646745) (lf 11543642156) (lf 1646745) (lf 1646745)) (node (lf 8781505959783715618958) (lf 124809335144496) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 64327403610133) (lf 990899680899006496) (lf 64327403610133) (lf 64327403610133)) (lf 3195139)) (node (node (lf 14027202705) (lf 14362312790) (lf 14027202705) (lf 14027202705)) (node (lf 1405154423310975000) (lf 846761401736445964) (lf 1405154423310975000) (lf 1405154423310975000)) (node (lf 1576312102422495310) (lf 8560181070686570725444) (lf 1576312102422495310) (lf 1576312102422495310)) (lf 3227973)) (node (node (lf 1812111373) (lf 963883578277150798) (lf 1812111373) (lf 1812111373)) (node (lf 1026932878448541828) (lf 5903633724897170210836) (lf 1026932878448541828) (lf 1026932878448541828)) (lf 13282160193960214593576) (lf 3383707)) (node (node (lf 3959808043) (lf 1022431474555158548) (lf 3959808043) (lf 3959808043)) (node (lf 130306155323589) (lf 990888685111476246) (lf 130306155323589) (lf 130306155323589)) (lf 958563) (lf 94566926483500)))) (node (node (node (node (lf 1335435) (lf 1035926879268028468) (lf 1335435) (lf 1335435)) (node (lf 103915460059301) (lf 124807187480602) (lf 103915460059301) (lf 103915460059301)) (node (lf 114912858300615) (lf 7674566195271317061658) (lf 114912858300615) (lf 114912858300615)) (lf 1126034062429536434)) (node (node (lf 3020038157) (lf 119858847760436) (lf 3020038157) (lf 3020038157)) (node (lf 3557187619) (lf 1022435875822960708) (lf 3557187619) (lf 3557187619)) (node (lf 972895731106496662) (lf 8560118009296671146032) (lf 972895731106496662) (lf 972895731106496662)) (lf 3162391)) (node (node (lf 810731505810817156) (lf 918828887621337132) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 103916399665325) (lf 846777894411108364) (lf 103916399665325) (lf 103916399665325)) (lf 1777873) (lf 3391835)) (node (node (lf 88255274378863047984037892) (lf 1035947769384976474) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 5436416071) (lf 990879888884105236) (lf 5436416071) (lf 5436416071)) (lf 2056431) (lf 13825515598))) (node (node (node (lf 122887) (lf 125351037140997) (lf 122887) (lf 122887)) (node (lf 8707709974640019669132) (lf 1022435873407041568) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 8781650092566125265038) (lf 990899680496353306) (lf 8781650092566125265038) (lf 8781650092566125265038)) (lf 2007225)) (node (node (lf 9961593105863866925062) (lf 113263388508236) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 101716973740197) (lf 124809469722718) (lf 101716973740197) (lf 101716973740197)) (node (lf 1794139) (lf 1044938479991849016) (lf 1794139) (lf 1794139)) (lf 3326247)) (node (node (lf 2214797333) (lf 963865986225324078) (lf 2214797333) (lf 2214797333)) (node (lf 4228259873) (lf 846758103335731214) (lf 4228259873) (lf 4228259873)) (lf 130307766132933) (lf 3424615)) (node (node (lf 11745419427) (lf 1022431474018287628) (lf 11745419427) (lf 11745419427)) (node (lf 14564335817) (lf 990893083023835156) (lf 14564335817) (lf 14564335817)) (lf 8389501005) (lf 15435874309))) (node (node (node (lf 1187975) (lf 125353252061284) (lf 1187975) (lf 1187975)) (node (lf 105015240155279) (lf 1022424878693253158) (lf 105015240155279) (lf 105015240155279)) (node (lf 6107603027) (lf 7969822190140798730272) (lf 6107603027) (lf 6107603027)) (lf 208915598884972)) (node (node (lf 3288604689) (lf 13825458254) (lf 3288604689) (lf 3288604689)) (node (lf 12416508055) (lf 846758103201513484) (lf 12416508055) (lf 12416508055)) (node (lf 9224371956933029675210) (lf 120960239239248) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 3391803)) (node (node (lf 7969822190145161576596) (lf 927843786141843514) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 8338874188302428700867) (lf 7674638246268285353998) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 131407143297191) (lf 3252619)) (node (node (lf 11342766245) (lf 138003474399246) (lf 11342766245) (lf 11342766245)) (node (lf 14698504387) (lf 8191327227616722354196) (lf 14698504387) (lf 14698504387)) (lf 8523735087) (lf 783720902088310828))) (node (node (node (lf 1006739467) (lf 102266258800686) (lf 1006739467) (lf 1006739467)) (node (lf 62125695688749) (lf 1022424879901212728) (lf 62125695688749) (lf 62125695688749)) (node (lf 12544308434414017740820) (lf 999920074293493792) (lf 12544308434414017740820) (lf 12544308434414017740820)) (lf 3514795)) (node (node (lf 5570256915) (lf 14630649946) (lf 5570256915) (lf 5570256915)) (node (lf 12416622761) (lf 8191048000041778364428) (lf 12416622761) (lf 12416622761)) (node (lf 14967038159) (lf 990910678431367236) (lf 14967038159) (lf 14967038159)) (lf 3260743)) (node (node (lf 156132396138508) (lf 1035941172449427534) (lf 156132396138508) (lf 156132396138508)) (node (lf 98530627489893313900199942) (lf 990874391325884436) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 1049465172316979368) (lf 3506559)) (node (node (lf 12550774955) (lf 1022439171136667668) (lf 12550774955) (lf 12550774955)) (node (lf 121509793800333) (lf 891816090379272214) (lf 121509793800333) (lf 121509793800333)) (lf 974931) (lf 810743599364210734))))) (node (node (node (node (node (lf 548869) (lf 95666437783598) (lf 548869) (lf 548869)) (node (lf 12550758563) (lf 1022425977131155478) (lf 12550758563) (lf 12550758563)) (node (lf 8707854109071898132620) (lf 8191210135125922136086) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 111830139851395718072385586)) (node (node (lf 10403029131) (lf 119858445107246) (lf 10403029131) (lf 10403029131)) (node (lf 91882494582086001678942224) (lf 138003474743352) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 52232775720983) (lf 990893084097576996) (lf 52232775720983) (lf 52232775720983)) (lf 3227913)) (node (node (lf 10403111059) (lf 15301836900) (lf 10403111059) (lf 10403111059)) (node (lf 11585104751532957843482) (lf 7674566187574735667212) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 14967087265) (lf 8191327255104513048646) (lf 14967087265) (lf 14967087265)) (lf 3178833)) (node (node (lf 10805772432) (lf 117655261069396) (lf 10805772432) (lf 10805772432)) (node (lf 118211393151171) (lf 7969687075554907602964) (lf 118211393151171) (lf 118211393151171)) (lf 909411) (lf 11543814188))) (node (node (node (lf 7158066364012550996100) (lf 918836587491065914) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 103915728511117) (lf 124809334964250) (lf 103915728511117) (lf 103915728511117)) (node (lf 131405666967695) (lf 6789140494130157486106) (lf 131405666967695) (lf 131405666967695)) (lf 7852564565)) (node (node (lf 774698310208405636) (lf 12080627764) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 12148170899) (lf 1022435875957178438) (lf 12148170899) (lf 12148170899)) (node (lf 48934106603545) (lf 999902483181191216) (lf 48934106603545) (lf 48934106603545)) (lf 3326231)) (node (node (lf 10256777027746147745798) (lf 94566456393772) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 12685050028) (lf 972880883000999948) (lf 12685050028) (lf 12685050028)) (lf 827491) (lf 3162463)) (node (node (lf 125905692598437) (lf 1022398488668962828) (lf 125905692598437) (lf 125905692598437)) (node (lf 7047028805) (lf 846766899831537684) (lf 7047028805) (lf 7047028805)) (lf 2056395) (lf 1106004))) (node (node (node (lf 1237127) (lf 8926494804) (lf 1237127) (lf 1237127)) (node (lf 34637904994319) (lf 1022408385884373028) (lf 34637904994319) (lf 34637904994319)) (node (lf 12396576851988690042896) (lf 6493992592248802672672) (lf 12396576851988690042896) (lf 12396576851988690042896)) (lf 15638143161)) (node (node (lf 7600842263877932630150) (lf 126457528238156) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 134702591025301) (lf 5903597691702104670220) (lf 134702591025301) (lf 134702591025301)) (node (lf 12765696388194831515674) (lf 990910677626060856) (lf 12765696388194831515674) (lf 12765696388194831515674)) (lf 3408175)) (node (node (lf 5973155865) (lf 95665968250926) (lf 5973155865) (lf 5973155865)) (node (lf 175925618933792) (lf 846761401870663694) (lf 175925618933792) (lf 175925618933792)) (lf 8707908163813707907236) (lf 3391851)) (node (node (lf 1384489) (lf 1044959917515800588) (lf 1384489) (lf 1384489)) (node (lf 6107537483) (lf 972880883537870868) (lf 6107537483) (lf 6107537483)) (lf 15906480301) (lf 1089648))) (node (node (node (lf 1253509) (lf 95669054717996) (lf 1253509) (lf 1253509)) (node (lf 105015105872015) (lf 1022439172344627238) (lf 105015105872015) (lf 105015105872015)) (node (lf 14430134467) (lf 936852087324147744) (lf 14430134467) (lf 14430134467)) (lf 69826975096895)) (node (node (lf 11879456911) (lf 917588) (lf 11879456911) (lf 11879456911)) (node (lf 104465954128022) (lf 8191020978444014092300) (lf 104465954128022) (lf 104465954128022)) (node (lf 14832853197) (lf 122060556173406) (lf 14832853197) (lf 14832853197)) (lf 3277119)) (node (node (lf 120409073868939) (lf 1026932873548824652) (lf 120409073868939) (lf 120409073868939)) (node (lf 97926681079912863791333380) (lf 7969885230639977381902) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 62129454243941) (lf 3391869)) (node (node (lf 12416524453) (lf 1022407285298987028) (lf 12416524453) (lf 12416524453)) (node (lf 44535388872717) (lf 846764700942467094) (lf 44535388872717) (lf 44535388872717)) (lf 131407076245678) (lf 94566926155820)))) (node (node (node (node (lf 77978150488493595035746308) (lf 95665967710213) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 11068262641749675245580) (lf 1022439171270885398) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 52232238784587) (lf 990906277297782806) (lf 52232238784587) (lf 52232238784587)) (lf 2007219)) (node (node (lf 11476787339) (lf 11677958190) (lf 11476787339) (lf 11476787339)) (node (lf 97318457409704) (lf 15235514556) (lf 97318457409704) (lf 97318457409704)) (node (lf 119311441649815) (lf 6789194543922755797030) (lf 119311441649815) (lf 119311441649815)) (lf 3195149)) (node (node (lf 14161240211) (lf 15436071014) (lf 14161240211) (lf 14161240211)) (node (lf 103916399648923) (lf 8560009903114404757516) (lf 103916399648923) (lf 103916399648923)) (node (lf 1826977) (lf 8560262142076933308496) (lf 1826977) (lf 1826977)) (lf 3490133)) (node (node (lf 11476983971) (lf 8322416724) (lf 11476983971) (lf 11476983971)) (node (lf 7896134315035445444742) (lf 6493974571253223391252) (lf 7896134315035445444742) (lf 7896134315035445444742)) (lf 614443) (lf 12080685108))) (node (node (node (lf 303109) (lf 963872583764852794) (lf 303109) (lf 303109)) (node (lf 130304812884133) (lf 1022408385615937568) (lf 130304812884133) (lf 130304812884133)) (node (lf 122609439662223) (lf 990888685379911706) (lf 122609439662223) (lf 122609439662223)) (lf 2007221)) (node (node (lf 918828891648401540) (lf 117660227125306) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 12550824099) (lf 124809335406672) (lf 12550824099) (lf 12550824099)) (node (lf 1549287205720621080) (lf 990899681972748336) (lf 1549287205720621080) (lf 1549287205720621080)) (lf 3178789)) (node (node (lf 14429642899) (lf 94566456623148) (lf 14429642899) (lf 14429642899)) (node (lf 8523341871) (lf 990896381021896716) (lf 8523341871) (lf 8523341871)) (lf 1859779) (lf 3375461)) (node (node (lf 8412526037914533249156) (lf 1022407284762116108) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 13490512069) (lf 846773496901402644) (lf 13490512069) (lf 13490512069)) (lf 7584194661) (lf 14362402902))) (node (node (node (lf 335879) (lf 9060728916) (lf 335879) (lf 335879)) (node (lf 91277957943850287122169894) (lf 1022425978070679588) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 14027448521) (lf 990883188224344096) (lf 14027448521) (lf 14027448521)) (lf 1007707)) (node (node (lf 1140973581) (lf 13825114190) (lf 1140973581) (lf 1140973581)) (node (lf 9002839869819446395028) (lf 7674485122781442850828) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 122610379350171) (lf 972885284268736580) (lf 122610379350171) (lf 122610379350171)) (lf 3424565)) (node (node (lf 14563877015) (lf 1026919677798547508) (lf 14563877015) (lf 14563877015)) (node (lf 5570617411) (lf 7674566188674247294990) (lf 5570617411) (lf 5570617411)) (lf 57731273252903) (lf 3408241)) (node (node (lf 7046766631) (lf 1022405085873045518) (lf 7046766631) (lf 7046766631)) (node (lf 13893214411) (lf 7231979442191768993812) (lf 13893214411) (lf 13893214411)) (lf 8523751535) (lf 1089660))) (node (node (node (lf 1384593) (lf 117659287601196) (lf 1384593) (lf 1384593)) (node (lf 8781505959783715651750) (lf 1022424879364341808) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 981902380672499858) (lf 1044938478381236256) (lf 981902380672499858) (lf 981902380672499858)) (lf 14093884496544365527102)) (node (node (lf 14026940557) (lf 125358687682646) (lf 14026940557) (lf 14026940557)) (node (lf 1515577) (lf 8191029985643268849676) (lf 1515577) (lf 1515577)) (node (lf 69825364451415) (lf 990906279982137406) (lf 69825364451415) (lf 69825364451415)) (lf 3522881)) (node (node (lf 119859250946186) (lf 8412679181188222074958) (lf 119859250946186) (lf 119859250946186)) (node (lf 918844288368394372) (lf 8191327224318187470862) (lf 918844288368394372) (lf 918844288368394372)) (lf 62129454227529) (lf 3506557)) (node (node (lf 1400875) (lf 1022421578950361108) (lf 1400875) (lf 1400875)) (node (lf 112713566560397) (lf 846766899965755414) (lf 112713566560397) (lf 112713566560397)) (lf 13577312605488510992432) (lf 1035922479140667399)))) (node (node (node (node (lf 1138823) (lf 98961684070405) (lf 1138823) (lf 1138823)) (node (lf 11068532859376786243596) (lf 1022407285701640218) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 52232238784527) (lf 6493974574551758274586) (lf 52232238784527) (lf 52232238784527)) (lf 1859795)) (node (node (lf 7453250302387237781643) (lf 113261777895476) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 97318323159184) (lf 138003474792510) (lf 97318323159184) (lf 97318323159184)) (node (lf 122609976533143) (lf 990896382766727206) (lf 122609976533143) (lf 122609976533143)) (lf 3244303)) (node (node (lf 5704687637) (lf 783720898799976492) (lf 5704687637) (lf 5704687637)) (node (lf 9224227824150620029082) (lf 8560036924712169029644) (lf 9224227824150620029082) (lf 9224227824150620029082)) (lf 1810641) (lf 3277145)) (node (node (lf 55528894308389) (lf 1026938371241181270) (lf 55528894308389) (lf 55528894308389)) (node (lf 8486466157489704943750) (lf 7231844334202947633172) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 1941707) (lf 13690830855))) (node (node (node (lf 1351813) (lf 112157702848519) (lf 1351813) (lf 1351813)) (node (lf 8707709976289488486564) (lf 1022424878290599968) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 8191291231262545068174) (lf 972880883940524058) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 7986798679)) (node (node (lf 9961593089371192508422) (lf 12483166266) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 11363716797751741530132) (lf 124809335472216) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 14564384921) (lf 999920075367235632) (lf 14564384921) (lf 14564384921)) (lf 3211559)) (node (node (lf 2214797335) (lf 927837189206294574) (lf 2214797335) (lf 2214797335)) (node (lf 12819316910) (lf 990910674673270796) (lf 12819316910) (lf 12819316910)) (lf 107598678076773038304280644) (lf 3506533)) (node (node (lf 10847144904496058220550) (lf 124807187365900) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 14027399365) (lf 7010591491709087449108) (lf 14027399365) (lf 14027399365)) (lf 8389501029) (lf 14630838362))) (node (node (node (lf 335889) (lf 1035953267547095140) (lf 335889) (lf 335889)) (node (lf 105015240155303) (lf 1044959919126413348) (lf 105015240155303) (lf 105015240155303)) (node (lf 941365585509941392) (lf 990888685782564896) (lf 941365585509941392) (lf 941365585509941392)) (lf 1711436586065756268)) (node (node (lf 2214731789) (lf 126457662455886) (lf 2214731789) (lf 2214731789)) (node (lf 12416606359) (lf 6051198665889813790732) (lf 12416606359) (lf 12416606359)) (node (lf 122610245066907) (lf 120959568150598) (lf 122610245066907) (lf 122610245066907)) (lf 3277113)) (node (node (lf 12416458905) (lf 1026919679543509044) (lf 12416458905) (lf 12416458905)) (node (lf 13624729795) (lf 990883187016384526) (lf 13624729795) (lf 13624729795)) (lf 131407277777095) (lf 3359091)) (node (node (lf 3825606697) (lf 1022431474152505358) (lf 3825606697) (lf 3825606697)) (node (lf 13893198019) (lf 990906277163565076) (lf 13893198019) (lf 13893198019)) (lf 7449927759) (lf 1089662))) (node (node (node (lf 1646761) (lf 11543740460) (lf 1646761) (lf 1646761)) (node (lf 8781505959233624260750) (lf 138003474677808) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 12544308436063486623812) (lf 990900780410650656) (lf 12544308436063486623812) (lf 12544308436063486623812)) (lf 3260675)) (node (node (lf 1204243) (lf 14362329174) (lf 1204243) (lf 1204243)) (node (lf 1515701) (lf 7674539165976971395084) (lf 1515701) (lf 1515701)) (node (lf 1576329145188302926) (lf 7969930296323065118788) (lf 1576329145188302926) (lf 1576329145188302926)) (lf 3260741)) (node (node (lf 2214764557) (lf 8486529207877977800782) (lf 2214764557) (lf 2214764557)) (node (lf 1026932878649892996) (lf 6789077440436839301140) (lf 1026932878649892996) (lf 1026932878649892996)) (lf 15638257893) (lf 3408255)) (node (node (lf 3154468875) (lf 1022435872601735188) (lf 3154468875) (lf 3154468875)) (node (lf 114912724033677) (lf 8191147084731138834454) (lf 114912724033677) (lf 114912724033677)) (lf 958547) (lf 94566926499884)))) (node (node (node (node (lf 1597579) (lf 98964972896308) (lf 1597579) (lf 1597579)) (node (lf 95119232770189) (lf 1022424877887946778) (lf 95119232770189) (lf 95119232770189)) (node (lf 114912858300559) (lf 7969714100451206758426) (lf 114912858300559) (lf 114912858300559)) (lf 2007157)) (node (node (lf 5167521805) (lf 125356405981236) (lf 5167521805) (lf 5167521805)) (node (lf 3557187603) (lf 124809335308356) (lf 3557187603) (lf 3557187603)) (node (lf 999917878962077846) (lf 891816092124102704) (lf 999917878962077846) (lf 999917878962077846)) (lf 3211543)) (node (node (lf 98966046916740) (lf 918828889500385324) (lf 98966046916740) (lf 98966046916740)) (node (lf 103916332548268) (lf 990893082486964236) (lf 103916332548268) (lf 103916332548268)) (lf 14564335777) (lf 3440987)) (node (node (lf 88255274414891845003001860) (lf 1035953267077333092) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 5973286983) (lf 8191075026037589147668) (lf 5973286983) (lf 5973286983)) (lf 1958091) (lf 13825064967))) (node (node (node (lf 188423) (lf 125353251864660) (lf 188423) (lf 188423)) (node (lf 8707709976289488437388) (lf 124809335013408) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 8781650092016033906830) (lf 990900780007997466) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 16443580633)) (node (node (lf 113811198713999) (lf 13690896460) (lf 113811198713999) (lf 113811198713999)) (node (lf 103915996995733) (lf 138003609256030) (lf 103915996995733) (lf 103915996995733)) (node (lf 52232909840411) (lf 990896383974686776) (lf 52232909840411) (lf 52232909840411)) (lf 3375405)) (node (node (lf 3825410069) (lf 981880384734838830) (lf 3825410069) (lf 3825410069)) (node (lf 3825606689) (lf 7305577264003856629774) (lf 3825606689) (lf 3825606689)) (lf 130307766132901) (lf 3457383)) (node (node (lf 127005338427555) (lf 1022435872064864268) (lf 127005338427555) (lf 127005338427555)) (node (lf 15638077641) (lf 8560117993903508357140) (lf 15638077641) (lf 15638077641)) (lf 8389500973) (lf 15436128358))) (node (node (node (lf 1253511) (lf 126452763590758) (lf 1253511) (lf 1253511)) (node (lf 131404458762415) (lf 1022425978204897318) (lf 131404458762415) (lf 131404458762415)) (node (lf 5704933443) (lf 990893083829141536) (lf 5704933443) (lf 5704933443)) (lf 1711436586065756268)) (node (node (lf 5436088337) (lf 14362001492) (lf 5436088337) (lf 5436088337)) (node (lf 12819259543) (lf 7231790286609372577804) (lf 12819259543) (lf 12819259543)) (node (lf 9224371956933029675162) (lf 999913479102775376) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 3440955)) (node (node (lf 1269787) (lf 963872583160873018) (lf 1269787) (lf 1269787)) (node (lf 1613893) (lf 990888684574605326) (lf 1613893) (lf 1613893)) (lf 1071984270166999238) (lf 3449251)) (node (node (lf 11879653543) (lf 1022439170734014478) (lf 11879653543) (lf 11879653543)) (node (lf 14698504331) (lf 999920073488187412) (lf 14698504331) (lf 14698504331)) (lf 7449731119) (lf 810742499852582956))) (node (node (node (lf 1812045835) (lf 112161863598126) (lf 1812045835) (lf 1812045835)) (node (lf 7583703087) (lf 1022425979412856888) (lf 7583703087) (lf 7583703087)) (node (lf 12544308436063486509076) (lf 1044956070567280672) (lf 12544308436063486509076) (lf 12544308436063486509076)) (lf 3547567)) (node (node (lf 10134659219) (lf 14630748250) (lf 10134659219) (lf 10134659219)) (node (lf 12416622745) (lf 8559982881516640485388) (lf 12416622745) (lf 12416622745)) (node (lf 122610245099727) (lf 8560262135479863541828) (lf 122610245099727) (lf 122610245099727)) (lf 3293511)) (node (node (lf 156132798791692) (lf 113258020077646) (lf 156132798791692) (lf 156132798791692)) (node (lf 98531217785703672605851654) (lf 6493947549655459119124) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 909421) (lf 3539327)) (node (node (lf 11611234443) (lf 1044959918052671508) (lf 11611234443) (lf 11611234443)) (node (lf 130306960629901) (lf 972880883672088598) (lf 130306960629901) (lf 130306960629901)) (lf 974899) (lf 837765197128482862))))))
set_option maxRecDepth 524288 in
private def p23454 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x39667188021020e07141764e5785f201e272acbdf02ee2ce25e9c017003205aa598cbd3187a05d459846db8c961b6a6cac64b1b29394e31085b70cb3192c32c46c18eaa1b0260bc3c91a512e3e0ba8a149603305c5c7817516013946721878e9c9f348c1a1465b8c96196a69ac1f51a69086610c85aa9c9b118c27784c29b2b19643b9cd950ee537ce197832d0ffd306e277866895eb2bd4582817518352bd60b8817715e91b6e6f986da9c971dc4724c67f0681391e0d8826e9c8718bc7214e4184f63902722c3210479390e01a80370542390a362c7750d89390e17b82ce94d307245344ba7806a00dc08b8327174d39060f8824e8e6b1d5439a4693807a1d8434980b69c7f17542a846878eba1a1c02d4e218892388402d4e2780b6389c0cd4e3d9b1e0ba271dc7330ebe1daa71cce370959095e12b81c49c6f1c4c34ec7610d3938d607c81269c670e4c21f4e31808e012417647598ebe1d643034e2f895e1a5c38ac75d0e2938b63b086928d1f1d8c3474e2b86be11da714c05b033a389e35886849c4b12bc344c05b0d121c5a710ce210d0d388e38a8e218eba1c22359c75d0d65387e07480789c3b348c1a0415b82b601e2391c6530caa05b20b7c63509de118c26187230e5a1b8c3be83070b1619c20b6c16f003605b270dc227064538660f983068caf34a431185830cad385e2328359071d385617682e5020e05340984e138b7e19726a7c32d1a9e0c12388c75f0e211b9637886e48e7f1d5439f4e1184f60942707c5970b2610d428e849e8ee71dcc36d866b8c9a19ac2ff83029c1b35543b24e0b8bde09e41374da38b6a368a6cdc5291b35382631985d50cd1381e07380c49c0b168c30b84e29bcb0dec2a84dbb9bca36ea701c5670bdd380613d83449bff0f3c2004d1f8caa347418c8d1f055e0ac46e746a98ec21aa26fec68900b5347632a85a9040e082468e46d58eba1b526fdc5cf0e3537e634086688e93173c33445918e9216426fbc64b0c6a19b26e5c6550c360abc1588dcb09c937d623580268ecf195426f861b063519ee33d87669b33110c2f846818c9e1dcc3bb86810cf61d9438e8d990b0619726d4c64f078e16f46d44df38d0237ca38dc64f1bca36ec38d86690d0217cc6f9c7650cad37c63ba871a9b77193c26284c30b1236ea6a8c65502ce0f7c6a88dee8cdf19343374def8caa08240b383189bdb0e3468c4deb8bb619ba6f4c3451bcf1d9c3b486ec9bcb192c3b987770d0219ec3b2871d1bc934ce32a8d329bcb131426185830bee195a149c10702d50a3e149806f051d378e2de8de087af0f6c1eb80269bc3193432b8d9f1bbf193431985d50cd5155629485549bbb14b42f0838d0ac5198631186609bb7078c0ee85449bb314b429881c48e8b1a043a285908cfb19f43914dd78b7a3756278864d1ba6195c3b286810e361dcc6a44dd389e20f242ed864d0be617dc3348d53098137463b4871c9b9f0f7c6e54dcd812a05946e5c3dd004d37261ea83d1004d371e3348d539aa61c726e2c02302d5370e04a835b021e009a6e0c2810bdd36fe2b385529b7b1cf43bc4dbb8bfa19a26dcc52f0a62009a6dbc63509e619a26dac76d0e0b1d543824db38bde36c63b387690e9d36be690874c9b5b16d46ce85ef0d8a1dd43a64dab8b8e35da6d4c7770cf61c743b986810eca195c2fb84c09b4f173c6d2c64d0cd5368e14085f09b4314ac2e28d769b3f36543b9473d8ebe1cf26cec1f104fa093a3a3c7470b21366e1bd85549b33193c26085f70cb519a632686689b2f1c6c6cac7750ec91b263aa86c89b271b243aa877a8d131d2c3444d9186a20e426c7c03703ba062c0d740a78066089c0534d8d88ca137a6c5c105020618726c4c2a30629361e15082e69b0b00d431781209b0700d40a980788abb14b42ae85aa9b03062c0d64d7f8c5e0b326bec04b06ae0f3c1c74d7b94720e7451d442988520d5c1c74d79875e0ec42004d778caa07f42d54d758bc235ce1e785aa9ad307e46b44119820204626b8c10102a604626b7c1f90b8e0f4c2d54d6d892218726b5c157030d35a62f182709acf012c1da80789acb089c14b4d63845a35726b0c101058a04626afc0eb030d357601980a68d631d8c35846f98ec21be236fc45300f1197e1df80788b03160432f87650d021b6c3ab83030b1a181a2c0c5810b0a181c18187590ebe1b7a6adc0ff023d350632984fb1a8135662f2843e9aaf12d424c4d558eea1b6a6a9c67b0eed354630d84e49a37346c2724d4f8bfe19aa6a6c2a305a1150e29585429a97194c1e984e29a9319342ed83c90cd217f426046ef8efe0d1433fc67f0ddd351e154861c9a8b19742c283029a870dac01344ff8ca6119427f8d4187b2137269fc65308ca13fc1ec84e49a7b18942df86589a6f195415483148dbb193469b86810eca34c436e867b0eee19b433785f30afe1962698c3050bf234c269dc7771a731da436e4d378c9a1b6c3b983050bfe19b269ac29b060534ce1548203062934c618385850cb134be326871b0e3a1a0433d87650eee195c2bf86689a5b1a4c3b087069a5716443bb87478ed21d1a694c64f08ba1302693c351075e18b41b94d2584f6177419783410cd6348e3758d218eea1dca68fc4e30c360c6268ec4e31a3711ac23680269a3314b42f181c30ac525de2e685d112ed345e0368073052d) (q (ReplayFast.packedGroup 6 0x196a78ec0eb015d3c6e2f08f198382158a78bc5e10b553c5607180ae9e27045c15b4f1185520b9a6cdc6371b353c3e3118e869e1b16e476d4f0b85360c12784c06d05293c1e19a820306353c161e383ec9e07045c23e446f821e11bc00f816a9e03070c1764eff8b7a197277ec10702613bee69a81c5003a05aa77cc2f71ddd3bde0c982ba9deb01b408d4ef38bc20e342af4629833218a429c4ef18bba19ba777c2a11afd3bb631c855e9dd7247c32e4ee98c46196a773c2a105ee0b2a772c1f904e53b8e318861c9dc3041c1734edf83f216aa48fc5bd123d3b7622e84c29db70d9429d4ed983520b4276bc30f0c393a263188e889dab19646cf866c9da739cc18c4ed1889a0f3c753c5e11d4d3b3e04280269d9b18943118950928717744a1416f82c205ba765c6250cb137960d48544923f16fc48f45df8bbe3792764c5650ac13b1e312865a9d8b1a1c34b4ec38b5208ea760c5870cd13afe1c480269d7b0a8c1664ebb9b3e37da75cc22f0b553ade0d48eb58b8a152a759c5c306e53ac63118e7b1b2e3592757c5e50b553ab60fe83149b1307f46c44eab8112357232bc45d0cad38d61e98e349d531dbc356817a9d4f0e3421a463f8bc218341c6855f0c7e1262697c35506dd130669784c10b061624752c6591b3e19a2750c62b0eb1195e31186571a5e13043bb8ea08de31bc43844ea39a421304750c5890cd13a7e08b81789d3b367c32c4e9b822e11f432c870f8e1e1dba74cc351071d3a5e32c8e0d06093a566e884c09d27170c1b685429d2302340614e8f82a60472746c08d01953a2e6c5811c9c2716e47094e8983520b2a743c5bf0cb1195e6e8867b0cad3a160938e838d3a19e2740c08d1c0d39fe04680c49cfb11341e784348e6f14dc23b870f0e6d39ee2de86589cf3365c32d4e6f9b2e196272cce0d060d393607480c89c7f0f1c2604e3589ce1372719c1ed0af938661e484c09c2b13e423284dc9c270d9429b4e0f81ce03226f2c1f10b2110de2cf84369b5b0d441c94d9d8ce619e26b2c3c71a512e9e1598ba69a9f19446a745818c9616026a2c64b1a8935860228e789a93005c7194d35855a3962698ce311c2905be328816e8caf192c32b4d2584fa36b268dc6531a351dd63258d308ed3193469247638c6e37923b0c4fd1c1d1d7e2788d488ebb14a4737475b8ca234d23abc03f1c691d562948e3e84af012412b47538c9a39323a5c6511c311d0e3258e128e83174c6ce473982a63582398c0ed1ac90c1e32883068a6f149c29b45518a5215420cec02f0339067e017819e833700bc0cd436780620d9a1b4c03106d1028e01580a2824f00fc0934129807e04a2092c03f024902d601e80b4817300f405c40b7807a02da05ec03d017902ee01e80ba836b01040da41b7808206da0d9c041036506e602081b886ff010c1bf438180860e021bec04306f90e0e02183828cdb193433645538a52154a396c7690e611a2e3ba868a8dfb1dd439c46778e9619da37bc74b0ded1ae63a586b88d331d2c34c46fb8e961bf237ac75d0de91a863ae86a08de31d7437d46d18de21b42361c6f10d851c3e396870e8d5b1cb435645918eaa1642399c7550ea51b3e3af86ce8e1b1d7c386472b8ebe1cca374c6e90e851c6637487188e171ba438547018dd21c02393c72b0e811b3639586cc8d771cac35d46758ec619d2339c7610ce51ad63b087268d1b1d8435a46078eb6181a345c7570c0d016e346805a8d0b1a2c02d46838d0a016a33cc68300b5003e33c800e8cef19dc00746758cea003a6dfc5cd0a5236fa38ec7770ed21c742644deb8c9a37aa181c65106050c16328830486131944184465d8c961972338c64d0ce1131632784c48993193c26444c18c9e1302261c64f0985131e32784c68a73149c29c453b8a4e14ea20ec04b083939ae0228e6a9c0f01147034e178096385a053c0ed014d376e2958dda9b23012c6c84db78bb636da6c6c6531b19362632a8d888853012c2144d8183ba36026b8c0351ae1046601a8118838b01240e2439380960e4a1cbc04b072d0e460258390871f012c1c7439580960e520d6c0370359138632984e089bf194c26f431b8caa0c6a272c65309c9137632984dc89c7194c27140ad806602b2054c03301510646298819086bb14bc1ae411f806a047a08dc0350235031e02280c68197011406545638a5a158a6adc0351ab504c602381308193011406440c3808a030a062c045018902ae01980aa815f00cc057411d806a0472090c0350241151629585448a9314ac2a445618a5a15822afc52d0abd06ae01b81aa835f00dc0d7437180720dc21b7c03906dd0dd601c837486e700e41b9437780720dda18ac65506290c5e32a83168633195418c4d3d8c9634f22a3c52b0a8d152e295854a9cdb01147364e058ca638126ecc0491bb1349e01c8d268ce719cc0074e798186023c73bc0910b55133e267816c9ceb0e4c29783590c3939ce2d28209040e1874738c46708d2009a737c5d50aa539b6074841f1cd5107620e8357072139ae04880c49cd3080c19a82729ccf236c27988f49ccb16ec0cc82109cbf397c731c04b093d266631986351331395e17d8e569917345464585351a01398617d812d05d112de09684b69c67007c1ed8e329cbf127c24d8359072139765978bd102ee31c272dc17102ee2bea25bc4b7093d) (ReplayFast.packedGroup 6 0x41aa811c0ef204541c621280e9018941be31d8108847f108c0624235846a166411f506d82ee2c62835d0610cf141a600d8d5ca0cf0eec1b95065876a0e4a7e7c1ab1f9e06ba831c3fd0151418634e8124a0bf05c46294ee385423b8a82ec351075e0dba82dc39d06f941660848130a0af0b7c30e5055810a038c054505381fe04c2828c7db0fae01e281fc101207d004e009801900f10046008801700f1413e6c5811aa09b0e7420984469ae304746c28d8a857b0af40d7408b858635c2044c089011616aa7e3c417016d15061dd854083bb07747e3504b882a02da1bfc34b0a9e0dfa824c07d07ce028a823c14f1df941160718d5ca08700cc0758078883f107c21385aaa0830cb40f9866a8d630d541ba442b885610c42d54217841a028a107c20f0b0a085a0cdc18900821a0c34286b10d76066c13d81b28927124c0858130a07f055408d503d885e0e3a81dc1c5003a030a0cfc1c90312067a003c6fb1bfa001c1be465f81ea197a81cc031074a37f281bc08101690b1e1638feca06b08dc11e80ed015140ce0468db88d4303443504fd7a0223f5a818c0d113ad40be2f58a3aa05b0bdc7ef502b9ed6280280fc13501f20492713ce2715460e8c55a4a69a03e29a452b4f2b828a04f44fb4a7b81c63caa536ca7b067e29b27a3c52b0a623d1a814c0e101a6275a813c2cd05ce3dae0a48f6aa04b052c37046d79bfa1b5c17a496988e625a2811c3f901514086295852f202d407e0ea81cf148d389e1d583a7153528760c48e2693db27b40b88a1ca03b054c7ab501b81ae037c4de50198036046a80bc3fd06e9405651a9013936e05dc4f65011802e0174054500f8c2e12642cd85a3086a279451d8a39147a3fcc4b48a42858b0b147ef49d1808200f44e8500d810a031a805c6ed04e140263518126a00f28dc0b88a1ea00b27dc0b88a24a0072abc2f58a7492d3104c2418968a003049c7ffce3709513ff6080811e9ff70edc7f84fdf8a5614c47ef49eb936a05dc4f54ff9803602a27fbc535146d3fd6021803f140d108630b852d0a5e127424d842107211cde295853103d206ba2dcc5b906ca1cda7f9ca3708e628f27f8c52b0a5e0dca393c7270d090fce1f983b706e13fbe0a582e69fb300d47ec4fed82a604827f5c52b0a5a262c4c8856713193fa63bb8d3906093f9e295852d00c601842be4fe59faa19227f1c52b0a5e0ee41b94fe1947e2a16542833f14e93f7e0f381ae9fbb28cc51682b513c93f6e5558ab90912283a7ecc1011faf021c6dc4fd58a5614b47e9c07500e615f26f2c6311bc91a2634484a88de31bc42234fd18b2616641394fcf8b8a150a7e6c35106e51bde37b87169f970f6421d4fc9892a18727e3c18b03553f16157820706293bb6776861c9f8718f430e4fc18b52081c6fa84dc9f7f0f4c27384e09b97186c6e54fbd8b52081c1048d1a9f7714a43b14fb9829604c2265c61b0996135c68e831a9f6f365c2634e198cb2365c70c4fb59d0e36c46e0419d83aa06727d9cdb91a8d372e27283df1b953ec623284989f5f06841654fad871a126260dc63518353eae2e2823a9f5315942f64fa78382009a6bac52d1ae93e96372877f1b49363627c8d8c9f47159c2e68dc08d9713e471a4287850e1a3c3654fa19b4a162c1814f9f850208426e0c5b51b813e76697836f06a212627cdc5cf065a19427ccc5770c913e5e14083409f2b07cc1814dff8aca09e42f74d4d889a37fa165c2a31a9a0b2c0a9811a9f2716c432e4f918352171411b4f8f8e5a1d3a7c6c5670a6d3e2e17b8d869f1336bc3344de58b8a37927c3c021003604ac7984f859b163dca7c1c393071e35f478b41098216042430e4f81810a038c6ae80a90dda030c7bfc3cf0bca3b7a7bec5e304dd3dee07281869ef33dbc33c4f778b26167c202440b8ac615f21ffc40b0b2e100a1f8c3ff07e216aa7bac2af040e0c627b9c15102353dc62a781b507061af638086bc9ae70dcc1b785c31ae53dbe34681b30482030a714c02b01b619e221ec5990b52101a21bc43708793036021803f18191b3634286cd050d0676020802f031238a40da868d0d5e19e42b7819c9e1301cc7844f6d8b26167c2034edf8b8e3b7a714c02f0ad6159c714469381021a4a7b5c0ff02353d162d88f449ed316c47654f6785420b927b2c5e3038615827b1c64705d53d86086861c9ebf17842b04f5d854218727adc18d035d3d6631685449eaf040408d42d785ae18722a0c54106e53d5604380a89ea7024c0b541b7836e3d4634686ae9e9f0ab401340b980fa02e2352c1270d4a06e635d81b88ddb021407180c48cd734846aa866a8dd71bb43758d391a4219aa370c61905d119463288f4d0b221b843bd866a9e9b17ec3018f4b9b4a3d2669d83029e8f07940d74f459b6619627a1c1e703591a8609b8f3901f61a5c3508126801b37f402d86a30e02049c006837c9e830ea406f8e209e7f02146ae4f3d88ca126a79dc5ff0605315606980d118a93ce604080b69697037c06a8b4a9e6f0ea455a4f35831206da2bac6850e4e15d2799ca09090e2aca798ce7109353a6e3128e9a9e5f18cc6ef8dbd0ea93cb60fa82509e5702140614dad875e36b2794c18903353c9e11281ac9e4b0de42464d478caa351a775c15502413b3632d8eeb063a3b32791cd9f0cb93c1e1548f069e430ac418c4f1f9b3e))) (q (ReplayFast.packedGroup 6 0x366a8b0c33b02f1457e6c5811ea2bb0f6427d84e0a2b708141008026a2b3110c84a51579ec205a27c7c6270b663e3c7094ee78c5e3b9a8aac33b18ad0c1e19581f5060d454e232861ca2a313e47d84d699ad21bb411c514f898e163c183513b8ba244ea8a6c5e507b216aa8a5c37307fd45267b2890ea28f0cac448514582c244628a1c1c305d145066328177178544fe19f8c6ea27b179421a513b888617b289ccc331ffa2ef289bc16112013b260ba847c8e83174c36487330e8237040d88ec8a26b0f242635111879e447a1f7c1f92222171c0fc852b1d6e06a41f751118a56171475b9111225944ce1ff83af08050f961f285f0a263007c01181689dc73adc6f28ee322570d54895512f82da171c27383d31c6a42fc08781ff02d144b675b8de522570eec1b749678b6616bc4b34ed9879e101a318c6311db144a618e8d328b8302842e08214a24f2f24594817718d544960f5828ca247244413f888ea24307f4151831d0631362618e8d889b3317446cc511f889a10ea88ecfbd1b960c626a1c6311a85446e5d98c2f02ea2c6a88cc45d2229445e6198c5f02e62c7a88ac3c7098d444e04480a8847b40d4043823c9f1f3e3c2f7511186a616aa887c0ed015d44362c9859f0801442e1a98374a213064c16551078ba617ba6a1c5c30a86350c2a24d33866a34ca882c28110f1371600f8dc4a207016c3858446a2030b9c2589046a1ff01c4873c075030d251e62b8bb302e230ba497c94721ce24ba393c3ab0e4d43f65de8c3302ea2c7a87dc1e1038943e60778d06a1ef3604137827703ca436a87acf6b059d43ce2d785671f463e3c31446fd8dfa1d32878c14f026143be68b80f181e2061a7bec1c31ef9251e140827b128d42fe85f84dca1db331c5de8473198543ae22e84c6a1d303d414b47678ece16a427050e784fe246a6fac655063618747b081671be943961378e0704ed438e00f80c4a1c30abc855831a9bb7376c0e250df8b6a085286ec3ff080e00e46e450db81ce0a5a86ccfbd1b960c6a6a1c1a51a85435e1548f0708ca059c2358d31037a009a86accb5176611cc65750d39836118c2778e959d2a1dda868c0870159432e15081a12195433e0e190b905da0b9401190cd829a04c26ffc5e304de37fc2b050cb840206f40c844299eca34641da8e170852138a864ce530eca355469086210b6e3a5c18385ff0b163692863c5b70c4214e26e7c17306890a9e30d82a71b9e1392835c5d320d543161ef8026a18711ac1ee84dca1830f4c6d550bf8c2e16aa36fc4550dbd3dd68558f74a17b09ec0f88e649c17178c7b281c30aca382a7d2c7650b163e9285dc1fd1a6d42e668c8f6521630ed41c74e0384fe380a2ecc5d90ace41aa365c4650d9542ae00e802102d542962ee827f0dde19ba849c01d03f640d274ec1f104fa34f473286c38d861dc2706ce9d1b491d6e7658e0d0eb53e5614d8f949da719547694d2b8c9a34aa003c39f000d1bfe1d786fea0c304e48304fc184123f02776c52d1dd93d060a28f409ce719547394e75809639d21b4c39f06d1423e1cf90a4a10716c4849506b8b62423a7c3c0fb20d53d360338f868b0f161c7a64d258ba634921fdc13b21610fe61fc83faa0ef035483b421781b2085a825c0d520953f1e06a8fc686ff0e9c1bf4ee38a563b8a824c0d520913f5e1ee90828ec700cc7eb45d78bae1d8a112c0ed0449414e1da90aa857b079c15e41498292414a794c1c91e513d9e17b8f669f77175c7dd40b9819e02e2793c1e51e4d315606a8c54969703845a5491f8b62247a3aec6330eb91d5e09a87568eab18cc3aa425783be095a39cc0350e711cc60f58730a013038c8045045810a411285bc1511ead3f361d78fcca01b038c8064eb78c623ada74cc3af1d3110761d8841c9b230ebc6c84d81806e3602695c5291a56377a725c27f1c963da284dc2a7213542d60bb8bb487df3b7c1f782389f4b355418146f7865a05847d28306895715fc2c28f4a82b707ac0ad422583ca089414b436982760d2c24483690dee12aa163c153058d42ce07780ae858f0b1c82750b1891242be07d8126a013021437685e5018500362f28e90800f010c244800d000e000c80450ad807e04ec3434e7780ee01c42f2829484d708141358e769f4f01247d350ab8ab60e42854c5970875429e258849ea14b120c25650a381da341a850c0e71d2134b67e38d2d088d427e07783f91ea9197e0f6865ea13b025404985aaa0e703bc839509b854a009a84ccd1b212f05940135095878a0fa2849c2811d0e42466d885f0a11f09fc2f7508d87620e42845c8f711ba13b4480427582a2061a136c2750b4209b2844c5d304a1421e2bb8f649c0b1dfc33743fb8ca60fec0438e050111420684084008927052c249813108da1372842c1a303213ace75984068807100c20385c31f993e362d78f8c8927052c2498efd09c5420e00f802308d605a42714d0d81d6341e0438d5c96df2dbc68684151a0d42062e38d5d07fd41fe6fe8717095935f621b8dad20ba35f42f0843a8dff3a641a88d72837306e437f4f71818a030c20682411ee1418617a90610da51c9e3938572a0fb0e3c7af83929ec3043c7b0421f843e16aa83dc41320b541e60c481b2a0ef0204825506b8056037c09b906aa0bf30b482f8baea0eb0ec4211838ea0e70fdc054506b807e) (q (ReplayFast.packedGroup 6 0x3b840b546d5865209e419c8ee501ca35ac876425b9d3e253210ac3291c62149422085f106720cf45ce8c5f147e31ec239863d05f60be463a861d00720edc36f8d2e822b057c31185b10cb21d946f8845d098e0f2c2c4858f226a44643b8867f0ede1ab43b5870d0eda1ccc36088dd0dfe24bc43c85ef0be208547cf83ab01b6075422387090daa1bd412d847d1d3604540bb82f5068d1bfe2c483c32156057c1548655065207f46c488a706c217bc2f8856508821bfc29284e90b8e35d4383816b020e34d417c82e68e0f171c052808d080a447c21b859b1b5a349c7e68fc91bb60bb237fc181068e0bbc17282e70d06052c0838131030e3eb40378efa89b319148804361867a3a7a12dc53506cd05ee37f8434813b22ec04e85090a0a24542d8862302f6136412d84fb0cb21db43b887330cfe0d84882834105de21e446688dd07a6174438384e286c3059c154910506c234cc19a83271c62390c31784a686c30a3c1b047079b821594341c60d0c9117a61d5868689b305ec04e850d0a12141448a85b10c46096c27c86590eda1dc4399867f09b2448478385e904fe41ac1a0856505de233432483d30c1a138a2f4c933127a24c41e985c70802116c1af8e9a89b3059c26c88cd0fb61f5c47b85c70802129c22d835f0c5e3a6c45345c182ea2c2a253c16509ae3eca12dc17b013a245448086230b6219643b28df109d63b74383918082f7027427589150c4616c432c87651be235943b687330a1a141448084fb02f60cd4448827f1b3223720bdcf2d11b9027645d809d02f6096c15485c11202129c7838335119a05947188e350fae435a253c28f119a139c1b08fbe84b705ec32a89150c4616c432c87710cfe1dac386876d0e6607f412d84a706820bbc46684e707a638d42e390bf0c1a11642e585ef0be2159422086490802128c71544a7855209fc4488f071a660cd40b2831d1c623ff446684e71c6a2f4486b81171045096e04e890082f7027448a86230b6219643b6817b0552096c7838d33066a24040b38165064e38c472184a684b71704360825a8b830a04497892b0fee1fec7838d33066a059c0b28327094f36e486b83eb8c5e351a1b1c5e508750d86655830d1949096e43c85c1112105ee04e89150c4616c432c87710cfe1db439a82a902f60d041a282ef06c20d8c7838d33066a3ff417288a7022e24045e889ef17621354114825b1aed0d8e31185b10cb21db439a873305de0d8438283eb02860f8c3b5870d114e0bc4448836320d614ac31685c50aca19246a385e90a850d8e08b85b10c4622443ec87d5121241ac1b2856f1d3611fc22d907e86c30aa418e8ee71d1206fa0bdc9150b62188c32c876d0e6a027439983e30ede1ab43b586cf0e1a1c1413c8283050a09fc48d83611e0e0cd47fe817b067e229c08b8bb717a227bc31e84e909a6351a1b0c5b10c4624fc40a880f102620444988117104a2504295862d0b8a351c22c846b08ca11b474d847b127a0d7c1b18361094e152c341819303460ae4013829f053a01ec33a4825822e16c43118e1306ca159c2f58e9b08fe251484a845908b6128c49b8fad127917a625c8d2e837f064c76d890882f709e40fe815f02f605e404c811710462554412816702ca36e4491830f061a06fc4ab862d0b8a08e40d18df4837f20944118e1306ca159c2b285e90bd6256484a85e31bfe157c4a681bf1d7d248e11a823b0326171476d8956923707f4317831d22423e44484890102ca442476d409d917634a448a917523020aa432a845d0c4616c432c87651be21db43609119098e44d42c783c3013a34cc1018335064e3e2c7b3862f05ee3dac0dd81bd059e064c0d6852b1f3e248449185c31d5d027631185b10cb21d946f8845d098e16242c791190ed61c348b387710cfe1db439986c11026246c4978547042a08446e09083068a050c04e817703a60eac276847aa2eb34a48ba918182be3c1c4485175922a188c2d886590eca37c46948655223244d44488f071a660cd418e8ffd114e233446e811713de3dfa696c3a520fd34a648a86230b6219643b5870d08ba459c3b8867f0eca37c43b687330d9209fc2e9906b0be20eac8c08d291a5a0d041a281db01be050c27691749a53110431185b10cb21dac386845d097a1dc433f87651be20f8c88c84e9068a060429284a322e91c1e31185b10cb21db436487651be209fc2e9873320d617c469683ab182e34a42c782510d27035422386930e0d34b61d5845d1dba131c89a858f079a094406a8d2ca303010401e825289db1a1c83f870909da111a8bfc60f0c9113b62768c16878b0f142c84f2d888633ba3adc6230b6219643b8867f0eca35543b5870d0eda1ccc36481f504fe1d6c2e98f2d20d60c0c1a283410be200f406881db0c0a060c1d591670dad3b1679c81431d8945f6709836507da0fa40b985eb068945ee0b09134a2f307cc140874b1b9e437a8bbcd551be211740b0914ea2eb05c423d51738aca3d928b8c0490096158a8b7c5a904711ae60d986b90d4545b60c98190a2d701dc0e2513588ba44d28aac36508f917060f885c09f2f45546554de78ace384a2a3ce871bce3e5a222c5c50a8d0fae22280d70be216241f5516986720cfc6385167805a00c423e51658b86151a762c3ab1d891bf67dd86fd0bdd34960d88d24a2c717442f74d9b8b9a) (ReplayFast.packedGroup 6 0x35be329852d0bc635ba75fc13b20010f162de83c49d3f0f6427d84e49cb317941374e2b871a12826ffc5db09e219c26f3c1f904e137962e785db11b1376e27e8ed08fb70de43ed85f086d7170c6e4836b004d371e0fe8faa86d70dac2004d9b895638326b2c5af0a71084e0f8827d042534d629691529a57028456e42d18b621962165c2a305a204041654d29870e0d72693c02102d11d4e3a98d53183533c62e78c1a996b0a6c15c4c65866217740fa8f4a977f11946a34b058b4208ea546c61b127a0f7427249ef8ed61c3423d4959a186431426e49579a663dfc19349558baa15524a6ce590cb525162e281ae92830394062493f83be0a4249ec2ab1e9d24ce88586b109c91b7619686dc9263410435f492f82e22f1a495c32f1045248e2ea8d2a9243371c6b2491b89e2305a2c3c64d0b0d20962778656904717746d248158b9e16c470646079b7a15522c3c5870c0e1d6437287791f41161e2c685868d5717741978f1f1b49184e03e80cf0145119e24d849f0c26185c234846700961aaa409c16702ca36e2153c2a706351aae8ad85aa8cef19dc355481199e20cf465a480f8d5a45823fdc27f220d1fde1dc83768fb7110421b47d584fe174c2f8475b8aca3bca383cb0518ce0f9c63246ff867e32d237ad0e5037a3732373c18b04711b461e984068baf04bc23481108abf1b443b84545867e30c227bc089015912963b28df1223211743b5870d0eda1c147648f0486f7168c30e4361875a41fa153c1fd064d027604e8912842b0a9415341bf8bc2157a0bfd09b0c39027648a86230b62027432c876b0d9e1c343b6873f0602192c1b0817f119a139c36588f708b60dec194832b112206fc19088a7151a0a6c08b8759056e11ec19d8485042906fe2738fd70d9618bc15082f71ece409c0e18323121e129429481be86f71b2c47b830109ce3f5c31185b10cb21dc433f87651aaa1db439f86c10dce45e43ad88791122129446e90b9072e06fc487832106f6335a252c4e70de906fe47b88dd2172243c2eb85650ace3794484417f813a0d8448a87d90faa194c25e86230b6219643b786ad0ed61b3c3b68733060206fc19088a70536045c15b82f105e6151419d833902f205fc10a8d9902be027c27b88dd0e52457469f86870a26146c47b84a518d1151604e891506c2194c0df88a70536188c2d886590ed61b3c08b82b903260f8c3eb87db0ee219fc3b28d550eda1b043828735060245e4785830310f2057c2c786ff22fa242431685c50a8a152c2bc836e837f0f8c31185b10cb21db439a83010c5e0a8417b870706523e2c8138f6b06460b3c77181be8e0f0f8c31185b10cb21dc433f87651aaa1db4360873522f21d6c43c88911dc6242470985650ace452237fc01f004a3f5c1ee85051a351bd68ae865309f617948974429a17210a486146e78b1a180c18146d58aca1502276c3d909c10d8648a86230b62027432c87651aaa37c43b6873f06c20ca41958901112245148bd816108ba233446e8edd098e179422683cf09d6163c2c4843506120de42ff829b114e3d9c0d881c30aaa243a1b0c6230b6219643b2917712010cce2588f3c813b027445d4215842a14142878c6a842b31b428d8ce6822b1594276409d813a0ca448a81150a0a143410a84f909f60aa4718836106360c5c0fe83331a390d8615483290b62188c0af86d51a623ff40d886590eda1dbc39f87330d5a0d8486788f711ba366c487436191ba229c1b081171b3205f45e489f9119a02641938f6d2181085608a850f0a0a027419482a9042a3c1c18d831703fa24bc1478327128e13667b58f8a842b245431185b10cb21d946f8811509d6057c76e8900822b02741948115055238c410a831b062e07f47de83339c860c9a10ac915013a045419482a91c6216c4311815f02ce059436a8ffd042a090432c876b0ede1c3436786ad09b2045c0be817901ae0cec0c182b705761f643eb83330c0a36e486b86e71d3611ec6a390390c7218f40ea8bbe89b3245431185b10cb21db439a82a91c62208c6dc90d71c6a351c46686390c5a3d944ab8de712b1085604e89150652045436a8ffd055213640af86550b62188c4538f690eda1dac3b787330d9e1ab408b836102fa05e40c0833b056e224430285d31d3617c410a83e709ce233236ac16502ce0aa47188e430c5e0bdc7c58f671b72351c7b5846b059e062c013456d9b020b3a2a0c62f05ee19221b0c27f06c224c2276c2ef0c91096e7cb8c98822b245431185b1013a19643b686c106520aa408a831b062e07bc0fe8879064e3e7c31782f71f16064c87a41159202245419482a909b237140af86230b6219643b28df10eda1ccc22e9119098e0f0c2c481151a66096c193862f05ee3e2c7b386491ed6041c2b282cf02d637042f68d810a82021c49084410b86101212dc9150c4616c432c876d0e66057c3b28df108ba131c2c483290552136408a82031c160f0c3b5870d22ce44d488c876f0d5a19546c48ffd0daa146c28b84e904b60cf43ec88dd114e243c2f785f1030606147bf81170ada15ac27689f684b7195412d85e51efe368421a89e51f9a3fca36ac3291b123ff448a82a909b204540af86230b6219643b28df108ba131c2c483c3226a1dc433f876f0d5a1db43998655042a0604291825b0bca368421a8fcd0daa10ec1a3808d05de)))) (q (q (ReplayFast.packedGroup 6 0x266e51d8a33147a0ea40eb814705ea1b6438c809d095d046628d851705661cdc04e82850506262c19f8fdd146a356c08c83210dc23c1c4cbc1e31bb1262e5258a8314662a040178145075212bc38b8dfd008601043c28a7f14b6078c6b349818a5614b4493c07100de15f2395cee70e5625e4296852b0aca244c04e89271316263431085cd1f6925f6295852f20cd1cae4bc852b1dce10e47ea809d131615942d2859512fa1cac86381930472357c7f0497d8ed6394a4bcc09d132525de296852f22e910e6296852b1dce1594489859b0b46165413c81ed1c6640cc1df83b5077610e437e8401013a258c4b68443155d1bf630b852b0a5a14146ab897d133e26844bc8977132e16c437e497d9302268c4be86211e9526062d785cd0bde1d443a7873d0cf6394c4c08fbb133545b6295809d131545160758274a15312c4324503381ce0a5430c825d04b20b92817c52b0a62088c0f281aca007400c5604f0d948a40bc5184ee78c1619242cd85a30c2e1864308852d0a26147425c84b10a1239d426e843521162af2772c5a30a56165429783b71dbb101c1ba4e1f946e26e40b98a1e9c23041c81943bd877a387a6f1c5b11ba934267048dbd12a926464a9898d124e2644879898a854f0a9c18b4b718b2642a233bc32f1c95157e6888b71082a342222fc44d086d0f16763855f057106560f88e108107020c488417b8b8a068c84940fd808e012c250409f908a188c41a8de310bd020e3e387cb02f6119445b84eb0552020c5df881306f5020e45b891309d605ec041890b0c5e228c3e587c711ce1b2c46487c90f8a18b4482809b02be027a041c2a90d9623242de87c90f8a192c25e8edd1dce236431785db1146239c744876d0e6a18b4482852706ca026c77283c51d3603f40418163032a117c33b463f836245b20d2c63f177d05ee45b891322020f643e387cb0ca613ac8c9816502ce36e44799197054646448618fc1034a11340bd8f0d063a3eba0bdc3ff1eda05ea786c44d1f02341c888843700e20b2e2f08392834b44041ec84eb09ba05943e387cb02ce430c013862f1b723c340d2919505953c3646488e7228a3c328c8c9132326465c26987cb0f8e466a786c8c90c5e239c4828ee503260b2c188831d23221724786519b82ce05946dc83eaa32f239c3e487c50f96059c3e381651b72057c451919709ce134c464809b120a46663168d46a32f228c88088e7022e059408f83d90f8e1f2c27584dd1792465618690d72321464e4898f0711e6464631a88e7111a463e31186aaa20323cc27988d89e27139c22683fe9d9b11941bd4d9d8c4a3c4c2af865a813f447486c83291bbe1ddc33d8ecc8137045c744876f0d5a05f404d809f02f21dac386876d0e6a188c2de836522023b9474d847f03aa0eb40ca845f08c205146ce518d8b8e35328c5c2ab0c393ebe6dc86530c5e18742358faf004d462608b8b3ca30f053477e425399a22f242398ce0849b094c2c5824ca30b17746ca51838c563c4a590c177164146063b28df122290d8e1e783629d43377c6de875c8db70ec41c9417f8c5e194c2d183df02fd0dee329837b09c919c622d86350b0d180e31986708c03117475045fb81ce0a522fac6db0611160630085f50bf6180c2c0517d9c2638ec7724f4983e60cb46cacd9522fa17e47a4517d9b4a17cc6ca50b184f2366279dc67d0efa1c943728f3a86af158c2b08357216145ee0f481ac9e430abc103831a9d533aa469e4ecb823e3ff47904e898b7a3b2a318c31d22420a8c318901d1d11454e04380269f4b194c8a94d9b8c0a17f42fb84ab865a12ac6cd8fa50cb145e63178037006a0b3a8bbc28110cd06de0c481b71e51132630284c8a2eb0ed41c845df8a4e177a8adc593086938662db8e18a2b302647bb5155a28a259a8a0c09d11d52c8e8a08b22a29b052c24d5149865a38328a2ce3b1c2544d647084ef11bd3a8e6f88ea29aa7354c80045df8b76177a778c32f1de13cee1968f3aa25f367c337511f81da3d52252c3650b6e129432c4f1b871a38ac7538f1b025e0f5a79dc66f0cda162c79d510b88ba4552884c4f11bd5432619690c89b6b16bc1b28db51c25209631a8824a20f173c337510584fa422270cc45d1c3136c66d88e7a9b6b36d48ac510192ce38ec32c4ed18ace3b4287ac3d909c943862d88660a19f44646cb8e12a18b347c283911c8ee717740fa83310ee63ba2860c0430082255285fc4e71a9540062ed84f10cd124de1e490008ba317442e98936a14b1db4399906aa14710d484dc3b30725425613f8d98a07316f42fe85f31cde38fa6d8cdb10fa940062ed90d29faf173c8694fbd8c6a1d227d9c32f21493eb62b282bc9f5709fc1a24fa184fe07c486f4a1d8392287203ec07d01693e7e11390a29f23088c0ee4f79808237f21dcc3b900720114073815a9ee3054408c4f4f81da0a5a7a6c01b00da04727a5c5d11e893abe1018eae9e5b431c71d8e529e3f081c8704f0d8ca64532782c05f1e993b9e3298d349dcb189c78649558c662552709c6231cf50cce27c833292cf189c70946298b62259a15ec5bb0c5106360c682bc9dc701047bc4ee1839e3dc20cdc02f0335395672a8c7c9db701d476d4edd89f211941ec84ff1f5a14447534edb80da115a768c5cd0bd90c0e0fa83029b3316cc6cc435186a20dc2764c5cf0bd9) (q (ReplayFast.packedGroup 6 0x3fc5008fe3147a290c516828d145e06240738a45075607ac6c183af1472122477046cd94860a341dc8a2f0082291451d83ab145a075401786cd0d0a1aec5178a4503aa14ac7e689531e691b367f18a3d027640aa1dcca4514760eac4f28a4b135a036c3668a1d027e050451983b9147928765218a2d051a28bc0c48a4503aa00bc5c7828d145e039c0468ee28d9b28ec52589ad01b6279452283ab148628b40ea802f008a00e42d285950a5a14c43058a311e1a176411c87f314b6384450081350d9a090451a8fe30c920c9c15982fd143a07145174a5d87c60dd252dc3f713592966146861905d9292e82a83fd147d291e30584a30c91290e521860b1fc61922521cfdf058228d250fc6471ef5281e295852d1c6525be55b848914190ede22d847c874302ec1d083b712de408451f4a058b6e18846f0496f8a5614bc30589ad07ee3f8c51a872b20ce19221dbc3b712dd25c62958fcc876f0edc05d464780ea3fc21dbc0eb21ce3fc215bc52b0a5e0edc15b43a1816202ec2cd85a30a5a191c1d0896f010e41cc21d8d91050a25bc4f886170a5a02ec2cd85a30162021c839843b1b2212844b8852d017636447f1856893ab2af4554848b141925c62cd85a3016210ec468496f8176146c7728ff0850b0a145598415155515a67ed85690906121c5034569954e122c505453782963bf21d0c647074200f405880bb0b36168c30b852b0a5a290c4f2802d13aa10ec51d8d9101aa105c51c8d7b1fc628f424c8141090625bc4b889750b6e1884729876d0e6a14dc2b385691c4127c60238107148d27561f98a3e8c8f143c2828a3e874302ec080c1011fe20b3603a811a850b105c20d8aa481772a7c16680bb0a2e2a6a05dc0bb13e2191c50f903f0a0a0e8405d89f11272275455084170b3611042d1843b050a185c091849b11a11b5e34e81288c8f141405d89f11ed62a842898a9d0c8e281452586d70d4e1c6428b8a9b149f0ea425646478176191c4f84a4d8c2e011c025849c946f011476749b981fe36e24cfc2b31ab5264680c8d5c927301144c846db8a5a14bc36d46d781f6292c0934647826e0e867b58a04850b2a8405d89f10902292c0a48a04817702ec53e828514de24e44cf42cd8a3628da142c285137205dc49c8a36850b0b3414283a10a462a6a166d0071f3e2a22142c647017629f408982cd149a0ad4527813f005a09c414286d68c8f010401e8646949f02ec53e811303ae074c53782cd1499291e298852f0066454a1d0c0bb14fa033407080d501b6037c53789d5137228dc1d0808514ba0964061464793aa2974146c1df04b2376205dc939146e0a3405d81771372427c54f448f84ba3a42146d0070176146454f40bb805a02ec52e8041148e0a3453781cb127228dc09e833d152a123c120824513aa29ec32389391c3d191e1468a6f017629740168041148e072c49c8a37027a2a6c19e8a95091e09144ea8241149e3a342068f410c8a2a72247ca9b149e191c34386970d9a082c2478a89137241144ea9037143e0c3419149398a362a7a247c52b0a62082c1068f4314990a36146848f146d0a3652c893913aa07ac05d8a5d148e0104323802d0a5614c479380ed149a072454482271f3e0a3450f8241010235ac51b813d0d0e1a5c05a49399272123c51b8a5982ee26e2523ca9b01c2035406d8a6f13aa26e449cc0a7151102ee3238a9b03c2376405d80e101aa29bc12c89d4817702ec16e8a05026a24e40168dfd0d46407a05dc1e11bb209042958531148e1a8c34c8a5914de09644ea807d017626e420684151e4e2a64526897703aa2a8a52cc52b03a2293452c8d8e8c8f2a6c1d48e270c8e2a72527c5eb149d29661608a88949f190c5514a4b890214b4297848709162a7484d8a98948f0b7480f8a049273010401f8a5d05ba28121d0c1b101e20bbc81242858a5614b41cc82851c662a8a142c39912720e841428a98859b1864305902f059a3d1a4f5c227051d268e1169044814f021405349a1839a06ca4cfc33f146d1bbe3778dde9337034406e89d2925b173c2ea892c932701cc0c3427581ca09d24c8c0350a6214bc0468101004d26360bb89ae92a7254c51c498b93160eb41d58aac93173cdc55d43f38a5614bc1f94953945e153c5224939874e0eb454e484f953214d4527484d937226fc23989a68e6f07ac874472b85863fb237ec19714890fde1fb868982ee05cc4f1431f81da089c7cf831f1e0e449231bc2f7064117664d68a31041a28b20d6c1ad058208ea247c15701e110e60f181c487ef2e3c4f243c183be376215bc3f706e10a16296852f091e0e4a141ca470a6a2972138c6190a5a14c417382570dc1065e7fb8a2c82330464321811905f640b417b82f905de244c8b68645013a16bc2cd85a50a5616542968feb13262644425884f12a621344c6884914ae2aec3108f690b9a065c3b6876b0e6a1cfc39986cf0a6e17642f685ef06be0e9449c844104f20a1411c82830aa615440d8837904e20f040718078850717fc31b82b702821a2208ccee7130210e4296852b1faa244c320872b0a2e146c08c8a7314d628c45388147013a037c1d484af0e2e0a0c2be81c703d2078c5248a59005e3de2141c5050a2e15942cd85a3076a10d437e41198a36145c29585310232266c06e809d05060cfc536898b0e6e45ec164822d13d5) (ReplayFast.packedGroup 6 0x185c30c852b0a6206e40ce80a70372285407d81ad014e285402a8033019a14ac29880bb139e034c0408a311e4e0b145168057001e012c36d83b102b6016202bc5310a563c9c03f835f058a1bf450a80330b3614bc02483c1004e3c1c4598161146a23e411383f92165003e03f80a714720d2c522804d00ae00c451789530312003c33a87010d6e0dfc05981b48373029c02a81eb037228ea0f5c0a7019a035407089cf1462123c52c41b9a13e28fa0d6c0a700aa006c8118a3e833b28ec06a80e1139e28c404280bb208a3c9c088820b033a029c516828d145e062402b80cd056607ac794419d9fda09c205dc0330a6214bc51b40598c2e067424e40558176029c02a80590a3e144451f405981b6029c2908a3a80ab02ec06d80a70c2e015424e849b09fa06e42878a3a80ab02ec05381ad050601641448055140214645064289947a146455b405980fe0d7c2d185950a2e102202ac0d9019e029c02a805900fe14ac2968523139e28c451c82c5051a0d2c2448953070225944ca86f906ca1c4c2544283835a02ec06780db014e01fc1af859b0b4616542028a3b1412275c5568aaf0a0e2acc21a8059019a0ee473f8a22835b02ec06780db00b201fc1af85a30b2a14b429786db20ca0e5c2028a0913ae2ab455a842f1566121c1dc8a23127227d4239897c8177029c4d680bb13760a0c4de80d5035a2692141c51f050506b605d89bb0512029c4d680590a4201fc1af85a30b2a06b420289c51352185c296852f137e126c2439065138e0ee44d58939109a25f21dcc48700fe14ac07d8ebf11de0d9446042838db606761d88420817726a430b83790176067427584a1014e26b4290848b00fe0d7c42688de833b029c4d68283138902ee4d480a7135a02ec2458489138a142c4df40bb80fe0d2c4d480bb137a03544d28939135603ec14489c508260672144c0a7135a0a0e28389c08177029c4d685191381029e05380d7136e029c06b80bb01a2269414689b120360b144e381ad1376153c03f852b0a5a40bc4d78535120504ae4d58171134d029e05d80df02560ee40538a8a83d73dbc357419d80aa01640ce412b81a204ac28b89da82b7056c13841ad884606e2095c12b213e01144f88033010a36e407b81eb035a28320f5c0bb010a381a095c085017604ac70341b98a5a14bc846412b83d600cc04280bb058a04ac5098a2b133e05c44ff412b8a6202ec2958f27058a02140f5840d084a108c1f986190c16185c1bd828d00ae033403f835f07fa0464061824102560a0c427837f0a9e06e2095c423084a011401980851b72185c29588f909de23bc24c812b089a0ef41448f1487fb408c50643f381760a3403f852b0a5a299c52a8aab158614d42a78902858b0efc50341eb8176021402280331b7214c42958f2701ee408c0f5419d833a049a15bc34b06f907ae05d828d00aa015c0668a5114c606240d680c704821ae409241ad8246015402c807f081a109421189d51552049c1a5819d8d461bec1be40bb81ba037c4cd896f14e202148118a7480ff02ec7f180bb0a5614bc833807e820326f40bb89f480ff02ec0f5852b0a5e405c03f8101033a26140ea83a1038e07640d69013205e26344f341ad8b4a14ac2ca8531149206b47ef4101833a0e8405d81eb00fe14ac297901702a63d5c08082c503aa26bc0b98a16833b0e8405d81eb07e6262c03f852b0a5e067455682b7202e054c4df8f57144a3e1c7b58a0a856f067405d81eb0a5614bc4fb837507fa1acc4df419d817614ac2978a5d017607ac1f9807f130e07ac05d83f313160e844c2864713661b3403f814505de26e450e82b7136a016c3858173033a27cc80e8a20833b0fcc4f182c502a63fc44b88f5700e201dc2258415142e27342f58a1b052e0a3414a820b143209040ce49e3881a27d44f1844b082a17ac4e48e8113d126d6366807f028a0bbc15b805b0e1626d250ed021017526e60f580bb07e6262c1d086470d9a01fc0a2852b0a5e00b402d870b0d66405c4dac0bb07e626f44dd904d0a0a27124d9c6cd00fe051417780bb07e614ac2978ff106ea01d41fe901b056e016c3858447137a05cc0bb8970856f00b4017802b056e269a366c6cd05ba3fd24c3c0cd0772406c0429062930b2614080c101138d261605d902103d5040603f80bb02ee05cc4ff8101145525c64fa8f5714451ace0bb807e8c8f25c405d41eb81763fec0f542b7935e0b144da41eb817614ac297859503d6168c76e41eb80fe02ec15b81eb01be2aba0f5c0bb0c8e3fc4038852b1f9a07ac15b807f15821acc4c1ca2702e227e2359c9f11a0e3fd43598ab71e56262c4fc802d151e08b452881d520fd25f6295852d130a260c2b389868c8f191c090897d05862a3a4cfc047137125f60f583a08c8f191c05d496f81ba035c4d946cd8086010452f46b392de2aa22ecc1c71bb229a21dcc0df20610e86305864880ff02ec03f8a1f074201fc28d89da83d725f405d407f874202ec295852f139e419c7fd8a45148628b40ea802f008a00e451d83ab07723f8c51e81eb1462291c070807f0d6642b450080ff1b7202142ec82dd145e267c794407f927228543488a3f0a5614bc80b8375135a0f8c03f821683d70ee451d8045007214c429786cd01b626b4042802701fe09c41dc80450a5e14c401c8a3b0d9a036c4d68085004e))) (q (ReplayFast.packedGroup 6 0x2192141c203066a3df2135c0e700ce0194034806b0eda1d9439a8d21057a159413540358416086c0328035006e00e40348281052e32045d18473190a144c64141bb9042027c40f821b0c4e3a1c3b6873301ce173c7d18fb522e6207204fc21b01ce00dc01c809f103618b42a481ad1042207c2b287df0c46173c7da409f813e1eec10d862b01ce019c0328037007201a4035862d0a92152c2bb81ad0b5a1fb43fa892d0c660a2204fc0e7006e00e404f81bb0e9a3484162862d0a9215dc430863305050b1604f885c8377027c3dd80e7006e00e4316854910ca1594148409f806e00e469e876d0e7e1ccc0dd862d0a96170c04f41bb9a7a1d94690876d0e66039c033806500d201ac42c82910aca06ea04fc5990b26082c0738065006e00e403482970b9218b42a485770aca0a4404f885f0652391c3ae42918b9e3702144c0111d4906b601b803903590a1e1058326850701a4033806500d6004407386690b9e219200ac06900ce0194035801101ce1db43b287331a42382414180150b9e3ef488387e9065207e47054015802a42e4034806700ca01ac00880e710a618d43368329065a0774418428381ce21447de885e8437390c034806700ca01ac00880e71032211c10d87e71a7a1db43b287351a42382442090871eca3eb441f421b908e390c40c862500d2019c032806b0022039c0fc88450b9e16c432c8ea50eda1d9431987331a42210410d866e84d700447b28e0910bd098e2e785b11d49086e1948e0a841b11cc68041eb807e3a120eecf07055237b40e18d30837700447048f6510ad06e65cd8b0902ea307a0dacb9d0b8230820d6c62d1d69056e2e3823881cf027442540a395ba2e4c0b98b82809f050c5dd403b8a4e1d1435f8e648053189c2dc40139eca070c7b14011809e01e42758011002600ec828864d035a0f643d2802902621eac31a845b01ce1e540da87bb06ca056c0518e5082b71eec3d5801500720e4c3df87c70afa056a051c52701463d940e1856512ce1cbc345829905360bb419a8792836b17940da90870f7d06d63e785bd002a00dc01c854d0baa0e4c21a84410f8e384c3b6862d0e663ea42a440298f4a028c1ec85e50f0200a469f815f0f9e039c3ca81690b7a19643b786ad1c861e3c08b809b02fa1eec0508da10f0d06b63ce87a50f9e028c27987ab0d961e542de81ad1e0e057c32c876d0ede1ccc3568e5104061e040198029006e045c04d817d0f7602843c385c5047242c43e341ad89e61eac27581690d961e542328035006600dc27285970b52168c0ce878f1c8a045c3c383251a55067631782a11f49056e2b38cf50916302a073c03300723c4a063c33502d102ee2d88de081670cb4055403b809e01e43d9803b20a213c43ce804f00f2004c00880bb0f6637b482887a50f7e1e4c22e80a30165030e1968dde81670cb405940bb82d63c1a059c6330b0e0a6c72840ab9b4a367c77440a38c563942027c04f20a1023e02480450b52167c13b404f809e023c048c7af09e61e82047c04b008e13ac25084650f4213c43db404f8096011402384eb1ab20f6485387af09de1eda01dd0510f6613bc3d54009808200f46068bf3168a023c004803b15de013c05185c31b0201345f88c1501562fdc10687f30fd6024429a8c1107ea3022055c0e7127d028e01e8b45181a028c60880e90175028e0518c15012202aa051c0a3009e00ec5778009011e00f45a2804117e6078c29e853f18122fc41f387e3041a2fdc07382908157013c01d8aef0fe6028441b40a3809e00ec577804117e630346c0804d17e23054048885b106e14d40ad83511811013e01d8aef011e01045f98c0d0b8e17140268c15009e0ec40ad8c11012220da027c08f0b8a171c01e8b45181a0d44604804f182203a4059404f981a01045f9808f0b8a013460a85c700762bbc04883e7106d00ee004808f007a2d140208bf3181a40342118c110076171c11885c517e2013460a80910186216a026c1e3076a156c2be403b807a41145a24009807a2d140048aef01c600ea004c0090416300c01e8b4500822fcc1338c0704b22fdc1068bf103ba0b0419c8bfa80770024105803d1e7e2d12004cc03011e00f45a2800915de038c0428233018e02aa004c04117e606ec0e1803d168a099c603825917ee09046068009009a013c01d833d06722fb45fd80e502ae067403c8d670762056c60a8c1101460244143419d8082010c3c28d090f05056e1d883af18220f9c60440c780822fcc0e1808f0086171c3fc8d090fdd030e29a8c09075e0d42047c03d168a023c0728bed01ce2fdc0208bf301860b6419f8bfa818700f45a2808f01ca2fb40738bf7067a301a047c03d168a01045f98c0d1422283c0ad808f08623582048c0c30bd62fda047c0c7003e007404780910aba45ac1c8415b807a2d140208bf3181a2844507826304d610ac06240c380822fcc01e8b4504b2077c2fd40bb876202ce211845681033bac317904e80b31954190405784363aaa02ac4f11c31003e053800f1402015403f835f0b4616542918a0901aa272c82a851b0801003e0078523001e015402c8057019a35aa02cc07f06be168c2ca840120aa2abc06a89da80af09c400780550066033402b80850dda030c2cd85a30b2a14b429785150a0e119c21a90e70725015e81489d301aa29c2007c055014e) (q (ReplayFast.packedGroup 6 0x2432301d183022e45822e9c2a9065238c433286670c6617fc2f9890d065e222c7838d3302be174c4398d891142242c47282d11b3a045c407876e8a3f17cc2fe851e8ba7057c31a863311e2243410585bf064e18bc1a5871b11f515fe32e865b0afe17cc6fc45818b8a3d62182c605060912de2ea860287b707cc2e782811262437a1dbcfcd06f90e361e38fb71cf500562f091711bba0e3477981c103c6005432783db1d4e10fc1df80e9096e01e200acef31bba078c0e0838d0bc245c43c184991c5604bc0a783d7002a10fa183c58103ea192c2d885d304fe19743b687650ee21b2439985911aaa19fc844824f0faa1fec18383450682035420881cf1d8902b605680af00363bd215cc6250789084e2da821282c70f1c86940018f9a00040b187a51085058e3de81630b621734017802d076e18947b4853b0eda1dac3b2883d0e7e1ccc3678d210c5a0aec15c879305de0a642ff882b0e1e15943fd8553100a06c419a82e48e1f1924258883b18362122354c02b005e0a0410743b78b6200ac01783b70502083c360876d0cb90ede0b188170fca058c2d8802b005a14ec32e883d0ede18c4356882b02c205f20b1c6230f1e1c3c168405381de115a028c08702d1000e1968da50eee34e433d865b0bf23512000c7cd0f46000c000805100a600ac018802d0c463ba43b5876f0e1a1ab48b38283076e05f425687130d52058c6cd809c8f4b188c3c7870d0ed63ba23cec6271f191e567dd8dbd1b6d1e4e017802d19691e3e22e91668a7716dc7298e3b005e00c4310853a842700ac0178212877b04ec0a08b7c802b00541de478b802a38423c3c0151f5d05fe00a817e8f0b005486c4783802a3c6a3c0c01521890dae00a836a8eb7005488e4745802a24f2397c01512b11c0600a8a8c88cf005423344a7802a129a37ec0151a851be600a90d68dbf005436f46f5802a37d210ac01504291b8e00a8fa68d6f005484c46b3802a3f0232fc0150cbd132e00a84ca8d5f00546e54679802a3b4a336c0151e61193e00a8e708c8f00547394601802a370a2fdc0151cad175e00a8d1c8ba3005468f43d7802a0f5a2e0c0151b9916ee00a8dc88b7300546dc4587802a346a2b6c0151acd009e00a802680f3005403c4557963632cc1f38cae8a9f328464f841516b107fe11d81ff03fa05a229ec30d06410f8604a83e08a3f39e42614519a25e0b42288c1390249129631384a48a1716f46d8444b8c5e112a263c64f0c01081e04982068957195475743578b3e0d5a0e4c531231506de0e481b6893b189c885423f81d208fa15bc39b056d08161ed820483bb0cd40ee448f839241e223fc5cf0ba101f6067807c855b0ab42eb44798c5e3af2004c03f0011112e1509026833707440cd44319fe235ca216d1691f2d001e09d800688570b247c844219a8e455a1fec6350955042e17682e5021643321fcc01502ce167c1ec86f487eb43843d343f3961631e41f38c74876738d47df83d30d963a6470b83b1076635e41ff85250b8e34321bec44d1cfa10dc8048f6c840f00541039096859f10cc21685aa84af0054025838f07ae095a05bc62f059d002e34c86fb016e002c1be43c18a6a11cc4a743b98056036c34243af8056033c33c438189e623b21bfc63d1ec102060aa808086a30bdc31782a91f163d9c6c481490ad90d2e00a88131f49091e0468d48848b091c1228c96864b2d7c5ab824316c50b162da81f104fa084207ec0150c3603f46948026851304ec0934205840a030404b428388fe17dc23c426b8dc61b9433e8771098e160c32e4257871e41f41c985570875086e173825705d106b66778b2f07ce33b20d2c6231cde43aa073d0a51ed101ae20d8cb080cb16a4202405582ee05c45784015802a1f5a01dc5bb007500e62d785350ff500de2d7832f0bba380c6d78dde80670a6c63240158f9e00543e385cf01ce015403280330072201c72187fd002a1f747da8565006e202c0cc8ba68073019415487c701ce015401c917905de0b443b8832f04fe392201cc0e700aa1f1c2e7806b04fa3d142b2878f1d3a1eec01bc03700724592035c0e700ca00cc3c34069a1220b42032c7c70b6201ac04f879280ab187c311862100aa20fa019c01500ca00cc01b80690b8e07f414a823881cf01ac19787951c86039c3bb867b1c263a2440c40e78f8e441c6d38ddf0c6a1eac27580e705521f1c3d287bf034a1ecc6eb879d1de615942bb91550f7506962968655034a34d43ce862d1b6a1eea073c01501ce20043ff8e430ffa37cc14d87c7002a201c70987651aaa188c2d88f951bc219c43ee880d101206b44058db522aa1d6c40140e78f8e16c404f80e7065e1f1c4168e130eca34843b687330c4616c46f08da7116a18d4417827f20d636642b28ef31051039e3e385b1104e027e19881f5230901ae00a878a80cf367c16840159c86005202ac0370072170c2a54015802a1f3a01ace1d0cdd005601a809f1ca609ac0fc87651a421db439985b70436039c033806500d201ac00880151c120a0c42f8f651bda159402a91551ade20d2141c0e700d2019c032806b002238242e791070652382c3df426b813e00d472987651a42039c033806500d201ac14b87f10022382488387ed065a0a0c3f040558436189c073885500aa20e20ddc5cf0bdd00d60dd809f033200d410d826b1e1e) (ReplayFast.packedGroup 6 0x1d946f88d210ebd131e14d84c6934f007469349a5816e0c9a1e8c3d1080d26860ce832087a30f448a5499f8b6236cc7c9425f8b6237ea12ac25504be16aa487c5b121223e4a2e6c5cf0b9a243a4cdc4e507be1c024cac3d722791f661e78e6a8f831f6486087c0931b170c76c498b8e8a0b9a28cc5cf0a31042e30d810a809f04f402747dd873e1f721f2c5b307c90ece27383b2870313c41c0485d81d62172088c10d02211fce09e87f28af712c48a841ab83ce06aa0d3c57b034d1e2e022878a813714ec04d46f9866a1be2253c167094d24f64fd893d1481261e0b989c0930b09f40b6497d808600f45b449718cba188c4f7402988ba00a24b7c1e9032125a65ea8c3f02ea2cca250cd2f20ba12823abc857082e217a309c5a30b3610ea13ec6551dad01f63ab869f0d461a3c34c861304fa01f24a9c953102e456a4b2cd1116720f9c6804805900a311c0e98c509033206464d8cc1067a31824accda71b5e06ea4a9c8170472168421a49438a5e14b42d1859b214524fe82a918d208924f60b88a28923309fc140891892732f246358171187124c66538ceb0bd6337a496cc4517be05c463e4917967231140b98c7c90cb014489341a7834e1602430cf890be1217e5a08ad302ea2d2242ecff91ee5106e20d8d0290b70c8c190822d016d21660d1854a9087210c63f40698b6201a2426c80b10a1106e20d8b6a907720ec0b9817115b5207e40f8b85109a307240fc81f109a05cc570481f903e2e62088c087061e05a2052c0a50222171c11085aa80ab015458047f98b8e08ea069c7f901a5097612e8e0e909305c45e64325844e443a122c245064a2124655485797ae2cd40ba8c40835306a43284855a1562f4c406c16b07ae20322adc55b05d1214e193831890a3314c8368bae909f430c6e248419fc610021eac84118f109ce1ff801f07aa3aca032c2731fa20192425cc6b165205cc61c483d9096315a344c68918dd0fde1fb884f1719015641e805502e62b62427c17715fd01ae0358b5c909b05c40bb8af690972c6c0bb8bb2880316542d184009093092c64841118c32185c088484793da28d2422c9f9138205dc51f4843967605dc5f0484197ae05c4620483f867a32fa0dac83f036908661148218907f396c5c4817315c920f602a8b7e90772bcc0bb8b808d132cb40bb8bcc87ef05c40b98ae882570fdc4d68689025520e65d7833f176920de576817716f920d619f8b1c848b091419248039006319a404c80918cd20c60438420905f194419043af875e32f2416d081015120ae5e28171186920a62cb8ec28ffb164c58241358ffa04d2413cba1161e05d46124821843a3ae240fc175160d20762e3840690370a8405b481990320ce419f8c72903332b419d8c58846317ac674421f8462087a40bc59722dd202640b8cb8900f2024403402d805a00c40158ade8b730b5430e85a50b71205e19d8ccc9027075c0e88ba4826b04d45ba81391721203e016802f00562b5a406c08d087516e61398dd88a6b14d40e981db1919044608885b8900300fc4004803900632e2405c27f22ed1fe606e87f881a7034c3fc4809867e0cf45db47fd827a1ff2403cbb106762eb2402c1d103ae3122069c0e101a5200e19f8ca0875f44fc65440b9875e38b405c4801808200f45a14535990e075466543698a6a0da2027c7cf009d04d609f813d026a2f923ffc1891341033e3ff80cf01b6035456340cf960e033c5a747ff81ae037c0688ace8ffb050c09b8b768ff331545a58b5c8feb04f43fa40d381a62d3a3fac141026a2fa23f9c137028a2dea3f8d06f02611fbe2e285438c5a150a3f6c7ed1932074464347ed83a6075c64241cf8fda073c0ec81cb1929073e3f68c8f039e32723f6c1cd03b6075c64945e983b617a23f5c2a90c8d028e57a80a28fd32b2c5628acd15aa25a456847e78502245a3f2c62b1e051f8e317852d1eb916ee2dd8daa8fc307e43efc52b0b8a16aa0f9c1f31b291f7609d8489095907960f28223052d1f5e1d681db20fd1f3e0a08145028e2e423e3c08d012609ca3e1c0e5207a10bc87147bf82123ee21fec29b0c4a0ff22bfcea30eca15fa3dec27903751eee89b88ba8f672ce4622817517bd1eae023804905d5078e02481e300f11e962f5820e8ce319c463147a38c4e14e23c9cb2b179605dc636478f99a62f2c2398ce28f0704fc0a38bdc8e37099473685aa8ce32c845e0417f87ba05fa328c2a105ee02da1f2c5cf03e60a04196904107b619443a683e484ef18ac14d867083bb178c101833503863c1c0ee90e5011a09da145c0bf0516379a387c32d1b4a34ec78546658baa173c4a141ab858206aa0fdc1fb2109198e01580d91bf9193e01f83fb073e3a0a2c8c5b30e660f942c8464b827612b471b828887f3080c7838335011e0fe22e9c52b0c5a18721e2c6330c963c1c445890d0ba617cc31a88f10cb61dac386876d0e6617fc2fe88e50c9e18bc31688a11206045c1e2847d0072242a327c4b112161dc433f876d0e66045613f906b022a0d02325c15f0c6a18cc47887c3055217cc32788a10c5e0d2c47d864b0cc612c44868541121615947da8f4510e609fc6c483351115193e0af86350c661f043de85ff0be617f4486890b0b62239432d876f0d5a1dac3868d9d1d36045c23d82f305e205f40bc83a501ae41fa325c6330a3e))))) (q (q (q (ReplayFast.packedGroup 6 0xc94052822d0f72016c4bb9065009a103424089a5147a28ec0708636934b029c802863780fe00c469684470082298202dc07f06be166c2d1900f086a029c37682e313a2010c52f839b154d010e03f803100b6010c556405b80fe00c402d87191c4a11cc4fe908f13e50c9630c852b0a6245ec4d24237846e143c28285090a1a0c9442284cf9502261a192c07f06be1004308860b20222abc55b83a9064a3f64525912101590c9682a89db007a28fc0a280a700fe00c44c189f91eaa11cc07689811c4a29d40ec8ac0846f141411b8a830a1e01fc1af850d080228fc4c18a8f064a1cac5424237950601fc1af85a30b4a16543058087099e29cc284850d105a03b44c086490c6e40b411b4a838a1e2a0c2828987930e28fa541c50f099e21142848a819eae40747ea83a094ff041c0284a478032017c08d424b8fe619c4523824b167a05dc5644987930e289a407c071015d14d640785350d0d297e1d48a5e94fb05cc58a4a2f966e28bc6214a7380fe0d7c86890f9080128e63fe8235105236840d749e793ce0b9a518c01b023d204e51c8b4c900b032c7a680c88dcf310c1e0c6e718f508c61188ca4856b0ad41e047b9900a075c40981d102e2309a29dc7b90a761f3250dc52d0ca60f6478b4231846233724f4c9e9146205c450d426584ca0b3a538c6470635298e6ad8eeb1e79209e5e28b2502ee319a0dcca6303710fde1fb88268dcf05cc59b405781da015c889418f831e1b9a51ac121023e01b48344679893628d430d86788fe72c4c5d5817718991f3e3f987ce94df17ac0414233844208cc2d5455b8ab61922336c49f009619b249fc3ff221a24fc8884a358c1a126a398cb29146a30e2106cbdf041a344a332cd0b17ae11cc67c46078cca377c319860683db089c39881ed1e9d299e6388173165d29765ed817118851fd61d4839d1a09106e3fa841a93972f540b88c3e8feb104c20b8b688f9f1fd44e5813b16e90e9e3e78a5d1a1e0e9c67b4a6394c62b8c0b98b8694c705dc0b88af88f9f0ea4531404f809e1f3c533492f925e31a2528ca5117cd01967bb806494db0bc483f4a6794ce3172535c41708262d6a533c13f02862e6a531c3a3075633fa021ca63008600f45b34a638d0e440c3848b6f209a105c5b34361a0fe0d841d28cfa94bf0e7c1d28cf294bb0e941d68cfa888f0ea42238e23149d296e0ec8360906b20d4634413d827a2e4c0a08c6894b30ea41d18cce94ab010401e8b54827b051409e8bc6905720ac633492f925e30da528cb7902ee2baa525cfed02423bac7f2915e906b2f1c0bb8b268a8b20d42a248399072200c4c584171699291e5a68c6304963132521cc31176a05c462d4a39967a05c45a34a378242047c7758f0487e3338c2448c0280af03b402b83f0946b05d45e44a3382a235c22ddc321064e0a9c7908619056216ea41ac173106928be0ba8bda80770f0c01d4a13865e284c6918822945b2f6c63d8177166d26be7fe811f08da352a181c331135e0c0a515c0a11d51289631685791d25120e241848b17fd288e03681209443315c6178173163524a65de8c5f02ee2c7a13dc27b1251287e58e90b518b5287619788231b26390250cc76b0ede1c3435687e502fa0d7c8ac4a17a3023a224d5cd2f0ba50e3622d8e9a8713057c1c641bf837e3d7c1c489aa942b1364328491d8e863bfc48e4a13865e3802508c09902ee3bdc11c4963813a258a507c6351c191c2e38584489413036c881463f8bba09ec720863f042113262ed8161079213c4264456b8ad61a4a503d065086d15fe31a84ef08c615fa500c4d312dd27fe0d88f6693db06140c191028cdf34644f68f0089933cec264866e92db02744b6477582c2366c196826b0eea365c18249fb8eca3484704876d0e661cfc319855108263b224fbd12d1d6e007c01283530b0d243e66c8cd5090e2ff232ccda70eee19ec7c945f58502243a195ce7906550c16182914e86570584195858309890cae32c87651be2058426284c30b1e18142fa430786560c1a4fac3ab0d2527be15482a693db048c79249e7a1f60bb24f1c5650ff515b6493857d0ada0efc21b49cf8c5a3e6241dc83b139d212661d884918dd275e63c8c4102e62cd24c1c983147d274e08b8970907320e40b885448cdf0cb47f4866e854b0c8419182a5034202da4c5c98b18d9273e5c88b0302ea30624e6c33f150d262e65d833f194d1eae3d5898a93971fcc3fa8b9a938f3e4c4e2cee911cd0826104809689c7132c2714737a1d21cdc0f6c1ed0c9126361b9898d1a5d02160428a7b037a009a006c435001a10da05ccb6301722cba42cc23f003e41d20a6c63d029a416241ac835163115162a28c2c8dfb171442c465f8dfa170c32f84069387051409b8c12937f17943f049bd8c7218724ddc0ef1ea925be3178f5c881725bc205494f8c461884312894e82df0cb40b749b98b9e1d4a4dbc8ad11660d9445449b58b62173c7a442ff8b7e3d2217ec2ff05f926ce8bf85411c790b5e16b864893630f2438e8dfe907f29040b989c2906f20dc5f5442d865e393c495425b84b62e7c58681751845096e12d8b8b02e62b9a12dc17702e22bf206ec42d18be10b441f825a81b3037462b80d91615037606e80d7163526be3728e04935b011402584369357070401349a9865a0cbc43e42fd85fa01e23afcdd30cb6) (q (ReplayFast.packedGroup 6 0x34e04480b591b6110c46540898b9e0ea42d88f930eda1d943998d210376369407081d70c6a1eb483f401d8012007427486530a0a18e43218111011241545b880e70b2e13943ad84590c3611946bf813b016a065c77f878f0c461dac3869167009e034c415905f1486204c4978a5903ae00f420b907f12da22ac1fe88968223002432185970b26194c088823309ca1724193861b0a7e02da073c22b221d007600484e90ca6007426684d507be134438089bc803b0024282863909d20074232833309ca351c53f408989a620c200ec00909d218e428280e70112168432190550aca194c00e85770af2152c112817b086e07cc1ac801f084213920bdc0090b96141482a84e90ca6179c1ca81c709a6021c7b090d106ba05ec01341c7827602d43c78197138e1db439f8733013a44042d981770652199c13685ed0362110c2a988d6832f20e446d41778c46205405d863511e102d641c88ce803b13a431c850501ce02242d09055016a139400e846b03e502d600486390ca6134c0438f551ec243444de806f00a240d41f58f5a803b190c027863920aa194c272875b0c3635fc29d882b1486204c4978a5901aa00742f18196803b002401e8fd3124e179c82c80a90482007403d80b50d2e1c5434384af095a071c0e9878f090e06bc5f7413b92c6230445f88bd09e61e3a044c0090ca613dc0448d770276424c8ab858681cf141431c84e90222139430d8ecd09d2044428284e50ca605dc2d0846b20aa07cc27481110c861414272861b10b6194c0bb863901ce15dc0f641f39436281a088c0090ca6134c08889bc81cf00242e585a10a0a1594274865309ca186c42d831b065207440f081ed0bc61564174905900da02bc18e80e703e6244448391231f1d07ce31185bd22aa383431a88ee81cf220c47488e701ce22620f6c05b0bcd07864bc88eb22aa24220e8c963118222fc46288c9119618d43138814832f179c19b855905c905de004823309ed04ee004821f09ed04ae226893e8233177418141018bba2872042c045010903be271876681d726b44ca40a79b5240e43a440a585461e1a03fc13b0c9d016e23686f8808706041d7400f8b7e07ca004c0430a42003c021903f0012144c4c340438086148c02d800f0012133a02dc5170087003c004823700fe168c30b804309ba14947b590b702a2126c08c8187156e270455e8aaf144e03941d2838107ce1a4c4ed4043801e2a0411b807f06be00242d18595080a185c30c860b06f613a2007c009001e21142908009001e211411b852300fe0d7c2d185950812185c26e8119156e27044fc8abd155e036c239814107ce258427884ef088d003e289851b001201fc1af85a30b2a145c20280090256405411b86190c1613a40078a4d06960ccc2bd83210f16184c4bb8540801f0024095800f230e041c1d08fd50261003e11b8009025640542d1852d0a6214bc007804b20ca0e5c309808d0d6e1504190400f846e0024095901500fe0d7c2cd85a30b4a1654298852f0c16403c21a856902022344142800f008a02347408e7f0d6e260419183210c920b0411c400f80fe0d7c3f481771391002602180090976003c08d801b046e14b429784b12136016c28e884080b72af47b5859b0b464154054843f01de106c4ea88d0801f14b429780090962426c11b807f06be168c30b804309ba016c4c180870c82147408c8401128620b482a80ed001e400c46c405b8a420022021c5130011003e142838113bd002602d8009148e3f62004c05b010e01fc1af85a30012003c07585231059003e02d80090b46185c11b84dd13e2003c24d807f00621f3c29280ef13761b6c2298ff50ad22f4c55b8d2d038e1b7c2fd815c8013146c02d909f046e27c43058119032e19240f083e309ce05b4004902d0c16192402d89f10f9e08dc30b849b0a5a14bc0218397081a184c052828d014e074453c81d51491002630b849b00fe00fc00489e1141611cc89a40a594d20294053404380fe0d7c713860b0c9208dc30b859b0b46184421a80430dda071c53485d91a660cd4328831f0b71078602d81970c161924274876321a2059481685a50b2a20bc11e4197846e016c32189811eaa139c4f889810c2e126c296852f20ca427c2d1800d1cfe05b4370859b132e09c4734405b846e01fc1af805b0a36148c200885d20aa276c5578ab7144e27e455e841701aa3ce41d18473028238ba02dc617046e01fc02d81970a4a3dac24d86db0ad22adc5138a0d074a06ae07d864a832f065c1d085650a2e016c08c82370b36168c30b852b0a5a14bc7b5849b20ca10d42b488f511e6234447788f10b6e19742e689fa832f016c305861105ee292a053c00f00fe0d7c713803122062ab47998360814b010401f8a0280b7260c305884703da27a430b807f06be186411b837b0a5614c428b84e907c6016c3248e2703a2010c05380a5148a065c78689e51fe62622053c22d035502962968531014a07840e286511e0e0c82052cf2b014e0f8c03f8237006214b429780a5208a184c4e88397090226946968ab9155a105c4ec40a58096166c2d18611014a0b6c50a85ba808701fc1af859b0b46403c3668435014e3cac376804283a307640e8902d14ad016e30c860b0c2e08dc1bd84e907c6145c42381ed13d2166c2d185a50c2214ac296852f0c863f9c42d804f0636) (ReplayFast.packedGroup 6 0x194c090811f1ffa3fb403a807300da008c010801b020611b474f80a9018a14141c784e50b2e16a42cf85431dda06bc2a182e90f56086c0e28329047239a40e883230a8a1c1a070c00906020fac04184d304b5031e1478093904e024c34440578b3e0f7c371856080a313cc44d404f803a13a40288333009e015c2a0815f09d2119432980c70c5a033e3e4891111ce2324451809b1209031e00482d680af007402784e900a2119428284e50b2e0f0c0bf85430f92244447388c9138e228c48285bd022e1db41b2809b0e0a2e5c0b983ec809f45042748051066615ec00e85050a82173c2748481074e12f4027840d1a7e033c084813d09ea1ca438a84ad19b620d4672911f0bd6328a027c057020e173c274846509020e9c32984bd019e042409e804f037e05a453f808d106a209c25687130d6a13d42218417117e462444a404f8012041c82b82db05c618b40278e8d011a031a027c04f074e14ec52a80e1039a287a070cf55223e03340e7907f19b6328c2f58ce4819f0024083815f06f2119432983210a7a0c9c0b382a90fde3f0c17281b1019e0f1407388e91196229408b80e081cf271c3b6873f0aaa1f040bb40cf87161b8a02bc4e908ca194c27285970b52167c1ee83df0a8618a402b80e71d9a187c09780cf004d015e00480a31056212402b85eb20bd033e2e78321064e27bc19482e30ac206441e2822d1c1a02d440f4051803a01442748505228223cc48888e70c6a271c31186ab0eda1d94446873f1a4236dc46c85410012194c1ec85e508763e0448888e711e6228c1fe88b70106096c3c7805b032d0146067801d0a0a45042a0805081a700241518fc308f101462e784e90ca6014447488cb114a23d408b863501a6057c269870f117203845e28bc3179a17ac1f38baf223e2b72070c0090a7a0c9c18787ef1f86241c1b28bcf17720cec5cb40d391ea18d422d88a51196173c1ec90f508d604ec19083270f0a1fbc19489071b4a0d943bc870d0fc9024e2f5885080a313a44e387651a42034c269815f0eda1cfc2e783d90ca6065c08480e10652199c0df913100a245fc17382e5020e04c40b4807500da024c046800d16e215741c940518012269c898815f0b9e3f0c31e837f05f21d1416a80511f9e023459185490876092c4db85e50e1e21ea0dfd0bb1a664344147884c81c336946ef863511e203847af85d305aa273a0cbc00902be0f6432983210a7a0c9c0b28167061e34c43f781bf1f8606c43e082e7026201b4006837912aa05de45088c711ca026c48140d38b9e0f6487a846b0d0604ec06983208277028c415884920aa17ac21d843720be39dc16540d38f0a0ca416c8da51ebe0f12067c01d0a82007406980ce82131e4c88f893081a7057c2829141015a271c3b687650d823484084862d0a921fbc0c990d1064e1e4c5918689104e04ec06983e70f4904260708db70f3e233c45e889701362352070c89b11821eb446f809b11dd033e00e850509d2450405680cf064220ac09d84431156225c1fe88d0819f45043ad8785064e0ca43f781d10c520cd404b40ad91b623a445288f5016a045c2798bd8812f173c4a782d11c1a1db431a873311a24254442401d801213a4329801d0c72413c036807322be14140848f6b066602b41ec80cf01c2025a067c00907b2194c1f582a309a6033c0f08f0705d210d42ac903a815b00242748653003a18e48af8a01001200740bb84e90ca618e4827915f0a0a08544de84d1012f085432981091ed60b9c174833704ce06f40e182610b0e3f4c04b8eb7015905de00484e90ca618e4827806d22be14140848f6b066615941f582a309a2134c89080ad0f0a0ca478382e9019206c410491410b0e3a840e0890d121605dc472410980120b1a07ec00904520952069c86f09e621aa067c3d921ea10ec5b8846b0b4207ca044c1b11d410076004801d09d2194c28286390c86034c044848106663e9469f8109040a03f40b4808d019e0b840278197143d03f61ec8d51055e03f2102c009061e26820f0c6430c7207820dcc6231029022600484e901a600742828639005a022405184d31a8e0382044c4e90c8618e40dc8089228107861da855b1ce906e600483d90ca60c8c19082a501c23a7c0738587016e081441083370bc210e408540e18012194c7b0913102d2024c0468b7103e50226321804f0c7204443c281b90602096c04183291076207c2b28f07011223d44659123090a16cc4ac40d3803a141427480d303c203820f6c00920ad078600486530c720ccc0848fb10c86287c0518481009e071c898816920a602340e6c0cf032d071e0048bbe832f00b459188350fe629540e68d2c81c30024069801d0a0a190c31c84e90ca61e4c05184d31ec226f4070896312da065c0b48b23104e02341f384171591065e05183010626020c221880881c3190c50f8793009e1594880802d106a209c070867102760cec383417b8012351a069c0090a0a18e427480d31f4a039c08889a081cf1abc10a832081a7007428286430c7200b42b284e901ce0c8c1908eb701a607844b140d38012007428284e90aca00b431c864301ce0c8419186531402013c12d81b9103e20ec10a9101016e088c02a833901a5039e180811104b6207c073808312c6110c4b641118012134c13e40e7809e096c0dc881f10761e1488080e18652))) (q (ReplayFast.packedGroup 6 0x9fc3f3427d822e2e4a138c90f09060fc2132c97f04fe24d2130c38111a5003628b800c84b713c446d425582c222e2004c00904c909460048a3284970024745414d8012053211ec009137908de004896e846700247e1422b80122612114c00904f9087e00490588433002410c421b8012208210ac0090fe10826004871a840700243df41e180120dfa0ecc009059d074600484aa833b00240ce4081801202020e7c0091f490736004909c834b002437a419780123dfa0bbc00907d505be004841e827700246b8411580123d82075c009209d03860048fc881a700247c040cf80123e12061c0091f0503060048d60817f00246c540b3801235b2056c0090b550216004861c80ef1754059401d89e2354c60b400f82c222aa006c00f003a139c47f800f228201dc00e800d010a236c26488b8810b02143bb8dd11a7222e40b0832d060902166ed88b901862432006c077001e450400e80850ef61de43bb877f0e1a374433f800d11d2246c46d400d8e661cfc2408ddb09fa0f3c00088e90fa2117400688a500aa045c31587e5111e448c23d83a5065e0d141a08183030a29b2006c9110b9e24342a085651b821d5443b83790c624484493800c810b01dc0079141003a139c282808511b613c48008deb078a0cbc051c1dd111d02166ed890d0c66377c1948f1f1256021402a888e810b00241f584690a823d9c7c58439092a03aa01cc12f0cd9003e8a08077003a139c28280ad0072021445888fd0f621ed44708307065a16c42e78623110e02ec0078d9511f621c40f78ddb1eca421c0e185c70aca23e40498f2d04f2064c6b44085807213c43ba88b702da22ac0678f930eca34842e786331bbe000c19489a9115617941b180b51cfa16ec05f80c1146e0e1c1c285fb0e8a0ab4051808505c902262b280888073034c47e8f930ee219fc3b5870d0eda1ccc470862301c2234c09d81090d5604542fe85ff0c5e18b444e88f9022e1f9401c82b882773e4c15486230ede1ab43b586cf0b9e16c431989fb017602d48c785650ace0ca4153889d110e23e40af8117040634cc2e18f5902fa05e4193822306762842070c8e11bb604ec1e280b5231e015444340d389e203844e388d90eca376c690890b1bbe0ca419780b501a50456197811481c33e4c3b8867f0eda1ccc2d883e301c204ec46b879b0f3e0774440832f04fe41ac3ea8341068a0eac0ed8143027b037c881413b80120aa432a8ddb11ca0f14311918f102a222c19485e500aa39f43178fc91f15038600482a90eca348432a854d0c66377c05a892b06520a9c0af80d3119e225c440845d034a045c69983c314323b7c19340d385520a9c0af8f1f00aa21ec4f38883022e04bc22e8a1902ed02d63b28d210eda1cfc36a8096815b00742738077228202b405a80c791fa013c07340b5816a1d7c3408e09018e256c067cddb1169031e0b086dc816b16c412f8dd502c21a0470488b51bb622aa056c01d09ce450405680af91fa3e4c07387651a4204ea056c01d00ee4504056875f0d0238244858ddb11b102b612f815f01ce0ca44f780a98c5e0a8c53840979bbe1d7419489fe8127173c4cf4077803a139c1f1807712f223fc48885cf11d223d40b7817f08ba24dc31a89b919e2434c751815f0ef6163c2c1874d0d923c1c4479123065e1f543fd89f504a101de8a0809311fa16c42e78f9311c223b43b286230c6a348435591491b6e221c45888d300ee0152049c0a907c616c42e78dd51f261db43b287710e66348433f8cf1032e237c468845d00ee226c02a8117110a25c4197827f0faa392c1a2814301be111a03bc0090caa25bc2a0846f0aca4484783880b133d0156004865512ad0076282801d09d241742bd914100aa01dc049832103e604f404b8933004a028c0e6892f105614cc1b7803d01aa0ea41dd88490b02089482f85eb03b21f142ba409783e64174274835f09aa44c41b7807100ea0e647aa800d040a209c41a879314a202d488084870c9616c446f889b08c23a6a049c093226244b41ba409393ee24ca03bd05d0af60d7c191809703e6082403b80250146203c1b74077a1a244c41b7807100ee0eec14b8092812f0c8c77c80090c5e194c0f04055860213a4282801d015e07f406381f3012e186c69784d30d6244ac18c80710b020794116805504b6207c53783f6812f00242748097233224ca04bc00909d2031c0f9905d0af6194c26a8165012e0c3c1868fc31a8e0b9c316813100ea0dda04bc16502be15ec8a0865301a60aa485d8d330ba60ca4067862903a2025c05640d3886a10dc2c985e520aa42840ff40c78ca64484318831d09a605941bb82cd01a502be27486530a0a0074063860d1a5e134c89581cf00e201dc3ad80af052e0c9c40f83f700aa17ac07040c78012141400e905d09d215ec329835f042a086c19382090eb643441548d33137a031a10dc0090ca625ba10ac00909d2194c4b781f2816b02d4488420991ce244445188f3123e0e32012c01f004a0f742c341f3823e048401181f2840b041c7d8813083e701d41b741e192de073e004912b058e19220e6c0a320aa204a0dfc009033a252a0cbc8af0eea23b20bfc8f509de23fa0bbd0ab101905be47a816f117104ee704832f021323ec0ee888681cf173c8978f92815315fc479404f865a22c200ec04f003a15042748f6b0666) (q (ReplayFast.packedGroup 6 0x55408e82c9024a05bc0ac40c183d603e441f80091ed6049c0ec84fd0181049e07c81eb107e445c0048f6b026604e42d68217024e10bc060412783d600242d6911701f23dac0998139042e275c8ae840d0b2e164c21a820909d6049c24485090781049e0f580f91ed604cc09c80fb02060ca41ce88f711da049c35186fb20b60e0c1a6834f1d2a12da10bc0f903d63dac8ae840d026603ec0898441084610942268209122e122c46088ed024e12fc35186a70df61c6415b83e90e061c343ee828311bd082663b817316650766211876082df074c017869f0d461a3c6fe839908ae0f8c10b8153867e2c2a082c24104ce1ffc0ba40c181021492004c1eb0012040c07c883f1ed6212c06082e904ce2014064862f00da03aa060c60f057e292a004c1eb107e212c08182550182149400481d906160cda060c427041203040b7410381f23dac08280f903d620fc53382550782054c88b810306762c2a0a9c153058618f4125425583d620fc0efc08101f1040e07c8103020a07ac88b8255026603ec288869d027200fc19a89d701d20bac0ef825905290bae0f580dc84ab074c0eb815908562882111c3a90d461a746fe833501be2c2a082c0f904ea212a081c0f904ea03e4081884b0586445c164815903a60acc7b5813301f64182081c0f91ab6040c0a982ea820703e408e80f9020604140f5883f1ab608cc17541eb84ea03e20baca7d189d05666258173162104ce576817317d5033e32980ce8247095447f40f9836a108407c80e502462b945be802b01f61cc42908a2f077a35ac03790fd0a1e148c3d98857090e036c1d481eb03a6075c5d482232235048e07c8175036a1084576812301ca1484517814121fe143c29187b310ae0d2c2398b3108064172091c0f902ea2ccc0da8521145e0fec35186a70df61c64517817516661224091839f028206d487f850f0a4612a43d9849f10ae11cc209907b166223441a4837d06dd03e60da80e5030e06d457d815902ae43f43988133087e03e20acc1b502b228bc0a58be300ea12042438489188a1f0c4b4443f80e6075c0e98c2f044630a2099c0db087d03e609981b502962f8c5c48afb01f20564517802b03d60ea421fc5231881088e11190da80df01bc4c944038fb2100a005c39d001510e644b8117119d10860a58f7a883f1594692434b8752121c1a544099bde0292202cf75035d10061da8bc887ef0f2c1e68672877311743f241b383661aec1dc43f59106077447241d1879e07421d1c3a306c10abe157889c87e3059c047428b8bca0a2a1f6cd19066d0fae8a1833687b712c400843d789fa0052060c5a10b3203a406043c3a1e2411c2368e9e877712c410ac14f04290ede26c8ef8876b141428b851b0a260042095c3b702550b2e05f8e8e8023004416542e380220b8a07fc01101fd0036008800c855b004415643af8022266a012c011004902a600880a88743004433c40ef802203ba1cbc0110cbd0bf600882fc872b004486e42078022081a052c01101490e360088784871700443c0436b80220daa1c3c0110eb50e16008874485c30044397429780221faa0d2c011094d016e008805a82c7004436f409180220692047c0110d6d01e6008904280cf004435940638022132a030c0110c8d017e008860080bb00442fd404b8022175a024c0110ba1011e00883d6808b00442e040278022009a00cc01100f1005e4088c7a802301140258011003210dc00b805f00ba018403187cb0f5e1e843e990511b6e1ddc33d83f48033017c02e806100c6414400b87af0f9613ac3d387d300ce3ef200bc04b008e1f2c2588017093d00462868010802f1f4c2d8805f00ba018403184f909fa41443db8dd50f410046008805d00960114031804900321e3404780171ab21b2c22b40498fa61f2c02f806100ba018c82885cf0f6e378c3d0844d0f32058c17087ae80331f2c3e9844100321e643d386230a1500660088049008a139c365824504f2017c030805d00c641443d786350f96173c3e985b1088217c41c2874f012219ec22687991c261e9a00bc05f00c2017403190510f5e18d43e587d30b620044220804b00920114047826d1ab209e40488384802314340088019002e05a4186851d070d004602f805d030e0a5c194805f00ba018403187cb0fa60cdc828801101cd0e1e0258047093e09c43d7429788820a5c3c887cb0fa63da42d8876d0e661f54783878c852f1f2c02e801700c244846ae8789052e0a0428b8a20870b173c43043818b5e3b42170c51d0a1a0b821bfc6451315067e0cf8f51091d0dee20a86a086eb119432985d286cb106c2af402991a622f4467802911a909ee13d893a86c73d6c11e436187ce28221aec1d703b617ba166c32d05990bb607082ec86973ffc0944335875238a2192c3a9028e1a1218fc4870251021615f8084860f051c3eb4305988a143462043039c2e137a17cc39d07ce1bc415b42e38a0e140c00642118b7e3a1c361821085c3011c73142d7a0ba128425a849e85ab02046bf42cf8b6644ea166c3db0502373c3a542cb801a1492163cf6703162852152c2a512250b0674382811bd10ae60b08c388017035420a800a855f13bc44d42ad8a260032152c8f309de23f2033c62300cd0a36317821f1f1508ae237822a84c3422c130908b070213bc46840ff804e19b407f82ac850b) (ReplayFast.packedGroup 6 0x150c1de8265088e233c8be88d48013120416c840d002a00240008a2f10ae446c59883bd1a5a111c52d81cb07ce2c5a060c261086e3d7c1ac839281230c84398407d8a1e01bc0608091030e03cc87f807900fa42ac190830f0e4643fc28d8233064e017c40e8d2e80fb0244060806f01e2061c07980e521fe01e48558321061a0c447b8806f0c7a146c3218fcf064e08e422280d31fa22dc424080db048a0b748a0832f07fe30146558b2f035a2f445b1807d1191036e1ff80f711190246060806f06420c34187831106021c8c078818701e6039487f807905de060431e851b0a1e08cc04881c7064e016c26d8d31103a063c0e08d2f0b8a2dc406d80e901ef220c447887f110236d444440e9a2820f1421640db8106259446440c19ee21c8c037818701e6039487f807901e2036c16d82d905a603040b689a722620ccc287851b0c7a07843228643046605a412b82731a5e3f3c03140c181e201bc87f8079030e190c07980c10a3608c2060cd3301ca03cc06d82d905b63dc40af90ff0302143c28d86450086213c07480c11f3a0292060d07d086e0302074cf6d0ac244441c88e5f018309c4060854f12e5036e06d8d370e46078428d850f00ce3d4a06dc63d226243fc7b886430e46057c0378181022a036c0b486450a3609cc1b780e38462029206dc235217607fc4d38944814b094c4c78951124a28ac45f408f84da40241374043846a371c414808f00860e1c0b28d510caa0ed4322863b096212ec26e821f014a186c71e4043811e1484047837f03fa371c3fc808f096201fc15287f70a42036432286410a3a155c40183f30bd6010a06cc5150559023e06d8dc7046a03a404782f701c5023e07481fd1b8e08d406d818d062a0c641da87f921fe213c1b886550466078406c88290ffa35ac072843b065208ec2d68d51011e385470b80a50316158c07b80f9883625b4733894f1bc2235a07bc96512c622fc46088cb0c6a188c76a40e981b2004206dc0d901d2036c00840e9846a3f146c48ead147207a48bf40db81b6448485b847881b708d46e3882901b6038e037840481b70ed46c7838b1c2a0c4c29b82e881b3148c06c80db0d06038c0bb849b1ab6003489340e381b208d46e380e30a82363a071c82901b2036c34181fd001a1374071844f046a371c3fe917f0632158412382931365038e0fe80d901b645fc18c87f91b8e08d476d8efd1365036e0fe8dc7046a063418c800d0e72449a06cc6551b8e08d40f483bf03fa15f441487f90c72036430d8319022a190c06d81a108f2023c23780151db6046a06dc6551b8e08d40f483bf03fa148c006863901b2186c32187fd1b1e28e420582e901c2052489340d983d219540bb836280ff01fc466408f9aa2023c26990c281a705b4237817a819705fc48a40c99e3a43fc193873104a637141b7407f918213bc4614063991233a46708c0119a2335c12983688073322466e8ce919c2300459480db0892075403f402180c605da00dc01b004200e2062c56712b1030648c827a8167001442f40a5863a0292022c04507e101ee276830280eb186c1d74071865e18fa01fcee9123900ae002875680471534303401f8bb627ea007cfd30ad9001e0028a29000e20fc548893d1482195402c8e1b0045001e287852313ba2afc32985a70b3a195421d8ab1082e003c4694005800a415482285c7000e007c110822714f64024376826f007e00ac2878d4d06fa070c6d6402b800a411400f822701a629dc003802b152d00fe00286ed09fa0014822900914f6415407187d90b8e00fc2588466807f00140698007152e411400f822714ee1084015c33d1481007e0028a9101a5001e002801f000d008e16189cd14ed007e19490450416034c53d86550ca6090413387bb0246299454889a30642294c15981b7140a067a003c0051452034a002c0f904ea001407c8c211096007c1618c330046001c015833f144100ae12c8e0e800f001407c884b003e0b0c61982c91852074c5148f6b000e00aa011c00501f2212c00f82c318660b2461482b314523dac011802b8102310a011cbe31856074c57d8c2101ae04dc01f8007004631047268241091e1a3436982f4804706240e983a90366066c1208e0f185d001e57d8c2101ae2f8c09b803f005610340038c3f084610bc6208c4504460c7a00fc0f9146203e408f800500e230f400f907101f2008c514807b086604840f98075087a10c203dc0b301f101c6002801f20e231046108071188603e457d80d71ed62f8c03d80b39446031203fd0ad0e1101ee206842f187e122417c4071800a28a40ef401f81f203dc0028f6b003e3bac07c401f988a2f8c621848705121a9c2928719047e1f7461f400581f207ac425872b000900261aa898c800b07ac88b883f1096040c07c800901820974510800513ae020400f402f84c2140448b401f907e075c12e80d91ed604cc01f83c10a4a0ea403d807f02b200bc19286bb020a201406480cb0c5e0afc038801f01660fec10440b3816640f203fc5970b260b2410d832680f7075c09c803f0d46198c0a9400583d6040c12e8a2103ae036407c8f6b026604e407d80e91c9a03141208267003e05d403d83c1000a082442c908d09021534352400580fe0fec00286b880f707ac07c8f6b0266040c07480c500f6006c12e80d9144204e407d803f1096)))) (q (q (ReplayFast.packedGroup 6 0x3561ce8c431692002e0a284a900161c5a003c723000d029e06a841520ee1a4c46e869b014e1c2a072c4fd09d603946dd825f0cfa1dbc76387431ca62414451863110e9039646e83c9098a19f43b78ec70e86394c45388790c622422051c4f911fe13f446d891509d623a448d867d0efa382448684c91de2028c45c40e3801e12cc8a640c5a15605ac083866c80833e2c02040c1829e087a059c3371f1501664d48058808302cc453403b8c660312000c0db01d2000406d80e900760cbc2e78da502021dec02086c1042603da01dc63501b60ed4071820b065e00ec4ba88c10bc211341e787410ef6441c27591111cfa41148994001876a038c0f88037050216d4000886312f603dc4cc84ff133a030407240f781c60cbc14085b50b9e36944ac8a130ed21dec2b8856f02861b043998fa11412368a079cddd083e3bca074c0db006e038c1f2864d0b9e0a0429380e90ef60cbc6d3863501e60f1406d832f0c9a173c140852701d21dec6d3863511ea00ee07183d7007503ce4ae88b507ae257a074c1f10d8216447d040e5878a22d2071c1f1065e149c2da85cf0c9a038c3ea874f0e9a1d1c69086c5220e106488240e383e20cbc29385b50b9e1934071877b220e103c20b87470d8e0652071c1f10d92177c208910480770ed40f8832f0502173c32684b101c61dec883807b037e00ec70a40e38d821ccc85e82910daa252a070c3d71219036e06d80e301c2036c1da828104160a3c65240e38b9e0bfc48340e19a6622ca06dc90701b60a042da85cf136a0a1c15980e100d23ed410883ab03aa038c2a38de1058215cc0a186e90db20bd2071c5650c5e0ca445982f721520d42070c62311c5036e0f88889120e082c19183270c5e036c477857f005623e206dc20b064e0a042e7899f0aca12c42a040d383321cd436082bd058a15947b2887c819f19346908ec10d1503361408346819319f43be87250dca173c6a740c39b1a13e403181ce81830cb42e786eb0cd63e6c1a283410e9a0f241ae81430bde17c42b7813c8173219c699886881670cb444940a588ba1c72048c05b07f21372042c2a10fc634640e182ed021501ee47f825b122901ae535806a80c7186c155810d05c1018632d865d0bee17e42c2826b0611010e3178084807b191416a403987be009a016c00d1c2900ae02d817a8013055c00440298d9613ec1ec865309ce170c7df8e351a9a0df422684072186021c087836d01860dac6be820114f500962438e390251003e09080f10012061c87f806f00f2009401580f301ca0604290851b0a1e213c00789cf00520dbc016839109fe0e4a016c2050af600b4190825304e2237a016c62d109e057c15480451e220ba437e81bd0a7a094c05288bf050a155a014c62d0e46273c87f816d055201ec0b6817b08b20aa4391815f00de034c01480430a7a0b9c17280e11df610dc4be8365048200b487690d50cca075c06787f5067202e2016c8e1117e252450b896a8053060401c400f804a146c287884f0a4203c4004818721fe01bc03c802b0e46057c07980e5019a06041b8802d001e018404890ab02da0f840d782a90fda00f42b2863901a60a5c24080ad0b92010c29e82e701c225f41b2802914be41fc0a38141227100f603790ab035e146c29090ff0a1e213c1b8802d0e46057c1d3868300c6120400d849902d60e440e6854d0b92082c05980c1227233145b08cc3163e331c20b803d02820d82060c3a7005a032401e80cf018241fc68540cf828e04fc5ed40c996da2d045b28b53056a2dca060c02d0a6a41fc3488cfd16da412459b40b3805a332464587831a2a259468888330e4d018e0b682a90a36143c427852121fe14dc1c78062812303c4004818721fe01bc03c8025005601840c080e501e6148428d850f001e213c1b88723012245fc34184dd016614dc1c789b300c70b9c29e80628167006c7d880570721024631c8927022a024423281c905c1024629b838f21723c6402282e1066e186c1734061a1fe146c287884f06e214842cf80611c2a124c26e861b0d060ba42ac892680c316842c9815f00de0604855816d035e08e401cc327019234cc05282851949003e4278371005a057c21b8b71007216842f0800f072613fc85581af04720c9c071403996e210344278723087607347e585a9070a42ac42a81af00be041c11c823d064e0e9c1188038805703cc01587230c5a170c08a851b0da242ac1ca402b81e643fc28d850f07fe213c1b94025830e03cc07280cd21fe01bc03c800901e2009428d90ff21fa143c29087b301220aa432a802b00f610f47b6827300c20c64888859706a60c9c13083d1102e068c07f407b93560dda015c02d0166215c88d802b166228bc01e81d7074a051c1b08e2508e62b92030c43d103a214a012c51b01223634154838b064e143c329802509c2137c2cb83df0c1a11b41018027031e0ba2004c51b001101668a388ba8013143c03e818701e6039406690ff00de01e4078800904a2361451b80cf0b3a169c02c843b04c22a4a004d0ff0f66024418082a9054e0ca416c8009070e36348ae8fbf004a138426f807b01060c9c1ef835708da009c0fd862901f100263d9809105520a9c16d82d910023c1c32a90ff0c7a19143218233018212041d08061064e002472f85610b263db411c82d7032628bc42b911b0056) (q (ReplayFast.packedGroup 6 0x23746f2804f065e22040ee83c5119e002c3118ea509d60984029c3b50121013e46e88db11b2002c029401591ba22ac46d832d002a234c02b889707fa013c468405791b2236c0ce805391a218d40dc88ce802b236c3ba88aa8017002c00a800b00ae1034027877500bd002e027805300161d7c46b400b809e12c43af800b11b215dc4e7854105de225c33b90871101017e45a83d71155015e27e804f0eea00544568ee9096202d44498117064228dc200401587ae0f141548655001613f402784bd096218b42e9801b138e11643b28df11a4224ac00a832901523c7c0af80c500be445404680570bca26fc42a87370f8d015e1eb84fd10fe279c24a845e80a7013c3af800b0a6618cc294854d097a19343cd879f119e015c311845d1dd2195c32a82a90ed61d94275870d0eb237c4690892b00a63c1c0af90eb219e0f2c1e688bd096228942e980b51cbe225c7fe8495053a0a7c1fb86750de61a5405e80c508720ee40468b3f07360d9a02bc75f1156233c46b863300ed014e4959001110100561e28ddf1b4e242a005c04f0eea271c3b28d2100a60f5c0058ddf116a240c48583c50115002e029800b009e12f4258801b0eea0ca419780151166241406d88890caa0aa40548f1f004234cc2f280c5008e08643e34015865e0ca41eb800b009e12f4258801b0eea188400a88b50172222c15480a9089a179442a4015809e271c2588775016a005445b88e7111a129402a88c8802b12c405a86330c421db4399873f00160e046df8015088206c415483db1cc2003a029c04f097a271c3b8867f0eca34843b687330e6a12c429d875f00161dd46f288ab119e235446c82a90b6e129445e805306520cbc0548881018a0774046808701a20e043ce856708820d7c2f7827900c9014e2db879f1bbe03440ee888104fe41ac3ea8fab0682076c2b789ec809f015c05784eb00a622c4470804f0c46196c3b9876d0eca221c47e87350e66173c2d889b5017619ac43888fb03de0f5c03481c31eca178c46988f90aca36d48b187a3118609e40c985c7201608e2034d08700d2221a029c465033a1b2c02b80af09d60ccc2bd8d5b0642038c1ed82ad076213fc0299126818f22a486488c4815f031c0ce84f906420ed4673405780ae02bc365819d09f211940e38a6301c6187c32d87651a42382477883f50af612c4156905d0419015e06a819d09d6119407182a90caa0ccc2bd82ad07b604bc70a90c300ae107206ac4eb09021ed43d888e10c463ba4258876b0eca1dbc47e80690e1a1b3c69086ad0b9e16c444381091e0e377c05a815f113a180c08b860502fa25c40bc847d01ae051419e833b1a5a3d140ea82ba80d30cbc2ee88fd05a209fc3b880690cfe12c422080ab1f55034647d8dd511ad03360c080cc818722140ee88f0815302a415340b987ea222c463845d07123c1a055c1810021029e1918177064d0086010887880af08f402b4021804221c43af857f10d621bc1eb802110e21dd4434857f10de21b47748873078a463c05c84b1016a0c9a045c621102900861da808b06520cb4197886910ce0084048408b90ea173c2d883b510da188c05585191bc218d4275887310de430c0618e150962006c31c8056804334cc010832680c3365c030405d85424514777914510b501462ee805100061d942f9865a80a307d419885dd0cd5005620687651a421db4399873f0e6a12042e785b10e92369c2758015116a159c7c687550eba431c2f782b704861af42474049802e1922004c6490a820022012c2a30811005e17b80490642194c31e8017038e053200bc0490c7a19143218051022208a426b80090a4a022c00b845508a6017200bc7cf061a26ec72a8843002e20dc1d6802480a33c1c0288883111e188c448888f076a2234199915d009611fc2d888850652283a028c30105de450419983b5065e457405380831cce392c0288896814f0cbc2ee8ef1006a1ddc13f91230cf62712025c04b1e4203bc18d83dd07be0ac401340498012194c31e80a7022a0ed402482cb10c9029e1da863d0ca60b2c004893880930ed405381e70c7a1914024873905f60694004801102c626ec89340a78c7a0aa40bd80a71bde0ed4236846b05b2012401382070321029e154817b1a6e0c5c235820681470a84777814907d6361a021c2db02923bba01cc35b08da00e2005c4f90086029c005816d09d64504051875f1dd21d946908ef11c12042200bca2d1f3e005a053c8eb11c21d7c474404389f2002c0b6815f09fa234c07288da8017002c286850f0a1213f417184f909d600145a88c7918f630841d4804317d6125c63b841511a6029c46d40438016143c171850d18f2142463d83a9184212040d5400b85c60014286850f0a1213f427c84eb0902034402184971ed6002c4e587f514ba03545a48b89082a11d423888d311b6237428f84c081ab05c45a0841511a6236c75886928087120427582e30a12143c28680d1000e001407680e918861b9c670817101aa2f6c248872b0086331c51a82270dfd03b65f18c0102e605c45768b7d0e562fe419f8bf501da089c68b899081d3270c36b8713149d034600283051a162dac4eb83d519ba05140688f6b0e56303c66290af0d461a6481b8241067e27ac65940d596da304c1bd8d048017001424084971ed6272c1ea839d01aa05c45ed800b1681) (ReplayFast.packedGroup 6 0x415086350ca608dc17b800d065a0c0419190cb0072015c6d3877b076a1cfc00c80fd00360ba48a181b104d224341f78dbf120d006e48a8001065a00140ce88f50c6a0c04191865300ae369c3bd873511d20bdc7b583bb0352206c2a08907032615943138d64803318bc7c58a151ed6080c1168e5c801b000418080050ca60cdc006862f033a08dc1db8f8b051a3d9c060832300e615041638a15043a07142ac8039045e02b2006c00106020cdc4478915065a2294190829b0066046431a84eb11ea28dc5e0811711d1000645c8057003200140008d3300b6029a000c019000a00340b288770b6a0aa43298915111e00041da862d06ea174c0d288f508d6019c31a804512561dec36086c900c1003600c88770b6a0a0415480050ca62454783888f051e0cbc00083b5002e0dd48ae88f51cce18d47d989590302159400689470102150200cc005055224540fe8019063a006c783831b111e0ca400e802d11ea18d4495800d0efe0bbc33f912306810036002802d11d2229408b80231ab6003402b402d80a63632006d123111e0014329891511ea18d4495877b0e6600b4306821f01823c240068bb2805b3a7c85f80151b32232a011c915111e177400288e9114a18ac329864d0fa21f341748333036223d431a845b12561dec3bc877f0d921ccc388867f004604ec09a805722463eac1a0824d049e061417885850b1a07dc3fd87d50eb20eac2f4829f1bfa1a5c3518fc7209614442464023911e2454002833311ea18d4495877b0e6612ec006815d22ba26bc00a88cb212a015a00ec2a903fa006c18d83291e0e223c00c831d000a24540c0800f02960ccc47a863512561dfc33f8fab00ad006e00c831d05520c3400d800f00d23fba00dc019063a00141548ffd061a23a445281170ca6245400d832f111e07741fc802b00ae24341e2802d0c5a23d469889070362159c6df87950e760054396819712ce232a00dcb95076a005c72e8227100d006600282a903fa23a418c8165004a229476581170801001602b807d11fe24542e780191196001443b83e5117223a401181dd1e0e0f140af84b1003a248488c801509d61c842f287331b46006c22088548047001447f801911960f1c48a888f065e00d2002c01900fa00c445c88e9119623fc48a84e9000a1c7c33e870d0efa008c44781dd22523c1c48688a50962382408b84eb00f6127406285e5120e02546d040238cfa1df439087330b66245419787fb212a208c2b280151de60f12002c8ff11d211740fe82a90b660f1c48a8e3f223213ac03d815f07ae3c1c890831b000a24344479123114a28dc19489230046045c1248b408063006446588ff122a0c0409180c9223223a200cc91511fe00ec03a80190106005200cc0192246223c01d80750b8e01f424088ff0fa2245404288b90caa07f46ba88e9121a117401b8ddf120e1de43bf86310e1a19fc452862b022e1f947d5834108f606140c182f10061021644788ff01c207d448a85cf0c661bda00cc03b00ea171c03e88ff122a02146f681d1032e243445c86090a5218cc6ef87790032159485482f7114a131c4744019807602140cb861500fa37b448685e5079e01d448a8ea11e5e06c41458e61010e241c51281a70031021e1bc89151bbe1dec3998381088213f421a40858076005448a88ff00ea020e88487771ba2246c47440758b8e23fc48a832d065e22e444781dd078a0744474801d002900ee04189150b9e23fc43b803b065a0cbc04288b9111e01ec0ee83c51e0e19a4474815f014900ee43b808300fa23fc48a803500760054884877b0eee1dfc3998d390cfe0a44166856511723d941e28f0711d2057c22e8074806b21dc2da8281122a173c03e888f03e200042588923121a0f5c4e7807b05de00d2041c07d11fe24541e48015010621dc14080850076223c079844d09fa24341ed81810ddd00ee14089151bda243401d8ddf120e1ddc3bf85c31a7219fc0e882cd1171021648a832d065e22e444781dd03a224342e189071f4643cc2b387510e9a229439e8d21012d020e2e388ff079200542c789150b9e01f42268ddb09fa0f6c48681810c661bdc45c81d1111e448c19786ee80fb23fc48a88f5019618d423189371d4600543a6807d0106163c2c18589078e306c3a988cb0ef6057c2e386c900ae048c32a82a903fa3c1c18d8d75111e448c194890d0ff61f542b59088810723d447f89151fae015a03ec87711fe23d423189150c6a032c75186bf00ae3f5c4dc82810b1e057c09190df1e0e05cc509888e80ef01dc448800b111d01de448807709d6195402b888f110e22142d8863509e600541ec88830cc21d946908da706520e340b283b509ba183400b8f11040604c478480dc80ef22442778884807716bc01d407589e226c2012c31d004901c6317808480c7018c03a406982ae01f2032c0f503c9008e2e78ddf0ef61ccc364824f0b0a093405882410fb6008a030c1f100e100c60188d2c80bf0cac0b085f700c2130a02bc05711cd00a627380290255015e48880570016027202bc8f308b6244431189130afe18d477488fd0d561dac3b2888d0e2234846db801500ae020c19680030b1625340af83b522b9015e6908635122237dc0678e0906520a64337890a805b12c4016405389620032010c02110ed013e2758052802b236c46c85b1002a))) (q (q (ReplayFast.packedGroup 5 0x238447686230c6a34cc35588868013015c18e80210c5e0004140800d0a42450404985650011003618e80210502003c00640179c123ef4061400f8a1200048a086d50125003618e80210502001c1518655076a18bc00080052282173c2fa84410a4a1914040822b016e06d41128946800f001c010912102ca0092003c3b50002015c003801722821954317820b050200340b38019001e11e40758d1719490066287852321de00a41d98cb7002a2504035400d802e0f4c27085090019003e15183b500ae001c0ce8017001e02dc140820b07a619540b38165061a0c4400c8d6300da0a3200cc83d051e345c03283971eda43da007c00100ae0a041da8007033a005c8a0865502920204006830d1f1500362d883d30096352c27083290d0613ac2b285190be62562003c19d076a0a8c32a862f000205dc22c846d004a008401f876d0ed61b04399870d00ae0a043549141002e0a442e785650bea012425185090a4208540408135016e064c1078099014239544948797118222fc27981db0746188c23b4003876a000c0068021060200040b6800f000a001c13085010032006c00e802f19ce0b0c1138819065245040738056803b148c0a8914501e2207421e815b059220a200dc92d0f6601bc87f807902ae0172007c003060205b400083210572240444e83fd000a23b2003c00300020a84002800f0302148c28780070226052413a914516e23b6400c807f1dfe1d943b787711a421ab433f8179226e058419680510686377c44382ef228623ea003c00f21fe01bc2908005054218bc003800d00420c042a086430352080c2be82e705d201341f6400f8542000c180816d001e06d449c82f710b5003e00282a10c5e001c006802106020524007801b089e114417e82e70a820cdc05f82e903f2432c2f29143008e078c3ef8fd2803700140078149000e00340108301002213ac00c819701650066001800100be240446188ed065a3aec77f400f8102001e1da80068007015c001830100b200042d880052282196404f86351109000e02b800d004245041da80050b9e0cb400085b106023e4c001876d0be617fc31a86330e663a5c478815f22ba3d942b28d6f0bc6070c3298001002a0d5c21482cf0fc2057c06388cc801b000402b89b522810016000800b228100060008301000a194c3e887cd122a0cb400688a50642005c00c8f6b11d209dc08b88f517822ed4232812d05be07b4007823d0c7609f45e68bc7030a0c1a00cc001001a229448a832d000a23a413b833311e9003648a8001065a0c040028653033a0bdc150800d089600f402180a30a820ba4044890c801b2454002819d11ea) (ReplayFast.packedGroup 4 0xc4498f690eca3484312800701b212e425888ad117622bc41286351b6e3ef44588815002a13ac276806321860ca402c85e51a820f0c0878d31002606f41238026800f0004002800311263da43b8867f0eca34843b687330b6222ec003832f1de21f547d584eb088202aa003c0031176173c000800511263da43b28d210eda1ccc39f86250b6221f400688b30c5a421c45a86331c1237842758329001e00840fc80070aca06ec2a9801f04f206c472c8014800f18b40008003009222c460d8006801f173c7b487710cfe1db439986250522420c2b284410c92004417780cc801b0004002800311263da43b68733001a00847d180d311690036001887d1176000400288931ed21db439985b103f2003c2b387bd0019003e001887d1176173c000800511263da43b28d210eda1ccc2d888b51c160ca46d38635000d00360fc85cf00023da43b28d210eda1ccc39f87350c4a16c43198e090ace0e046df8de10aa213ac29c801f088206c41948379032600540478952800b000c00288bb0006001400488af0c6a015c1598001115a188c41282d1102a098c458832900b213cc329804100e200541e180b5116900260058000800f002c45740058002002402b85b1000e0a8c32a8005228200f47c9876d0e6600342bf8d330a82278c442400d8002)) (q (ReplayFast.packedGroup 3 0x98c31a86330016030a007c00d065e001c00180010b62001443d81dd11423c8c704400d800e00140008519001318940064007800600140048007002a003c31a889a802b00042d886251ed220546f0876d0ee217f431a87330cfe1eb43d480c30faa19dc7d583ab05e60bc406f907f13a6237a003c5650012001c001832f00ee00047b4876f0d5a1dac367876d0e7e0014008826105523d9478387c100aa01fc009c15f0caa000489a846f0c06174c3028a17013623e2008c04f0005003e2e780010b6200140038e0d001b188c44c40078aca000c0028001065e01dc7b2800b11420abc2b3802b0c5a227a001c001000a) (ReplayFast.packedGroup 2 0x15c8a080050006002400040038006000400580070b620b443b687650e6634843fd801700ee004400380010b620b443b687330ff6000c2e78fb500421dbc356876b0d9e1cfc154800b0caa001403b82af04c2077478381970f820f1403f80131029001e0018001000e0034197800f0c4a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok23454 : (runProg 6 (evenMask 217) (s23454,get4 s23454 0) p23454).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H3_R1.H2 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 19] (by decide))
  have Z149 := (m.upC 3 0 [1, 11] (by decide))
  have Z151 := (m.upC 3 0 [1, 35] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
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
  have Z192 := (m.upC 4 0 [0, 12, 20] (by decide))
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
  have Z237 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z242 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z243 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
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
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z323 := (m.upC 6 1 [4, 22, 38] (by decide))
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
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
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
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z648 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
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
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1173 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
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
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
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
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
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
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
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
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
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
  have Z1977 := (m.sepC 38 (by decide))
  have Z1979 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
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
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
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
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2195 := (m.upC 42 0 [43, 46, 58] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2483 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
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
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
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
  have Z2749 := (m.upC 52 1 [60, 36] (by decide))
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
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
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
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3899 := (m.poolC true [14] [1, 2] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [1, 2] 1 0 (by decide))
  have Z3971 := (m.poolC true [62] [1, 2] 1 0 (by decide))
  have Z4050 := (m.poolC true [14, 21] [1] 1 0 (by decide))
  have Z4052 := (m.poolC true [14, 21] [2] 0 1 (by decide))
  have Z4054 := (m.poolC true [14, 22] [1] 1 0 (by decide))
  have Z4056 := (m.poolC true [14, 22] [2] 0 1 (by decide))
  have Z4058 := (m.poolC true [14, 25] [1] 1 0 (by decide))
  have Z4060 := (m.poolC true [14, 25] [2] 0 1 (by decide))
  have Z4066 := (m.poolC true [14, 28] [1] 1 0 (by decide))
  have Z4074 := (m.poolC true [14, 37] [1] 1 0 (by decide))
  have Z4075 := (m.poolC true [14, 37] [2] 0 0 (by decide))
  have Z4076 := (m.poolC true [14, 37] [2] 0 1 (by decide))
  have Z4077 := (m.poolC true [14, 38] [1] 0 0 (by decide))
  have Z4078 := (m.poolC true [14, 38] [1] 1 0 (by decide))
  have Z4079 := (m.poolC true [14, 38] [2] 0 0 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4081 := (m.poolC true [14, 41] [1] 0 0 (by decide))
  have Z4082 := (m.poolC true [14, 41] [1] 1 0 (by decide))
  have Z4084 := (m.poolC true [14, 41] [2] 0 1 (by decide))
  have Z4085 := (m.poolC true [14, 42] [1] 0 0 (by decide))
  have Z4086 := (m.poolC true [14, 42] [1] 1 0 (by decide))
  have Z4087 := (m.poolC true [14, 42] [2] 0 0 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4089 := (m.poolC true [14, 44] [1] 0 0 (by decide))
  have Z4090 := (m.poolC true [14, 44] [1] 1 0 (by decide))
  have Z4091 := (m.poolC true [14, 44] [2] 0 0 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4097 := (m.poolC true [14, 49] [1] 0 0 (by decide))
  have Z4098 := (m.poolC true [14, 49] [1] 1 0 (by decide))
  have Z4101 := (m.poolC true [14, 50] [1] 0 0 (by decide))
  have Z4102 := (m.poolC true [14, 50] [1] 1 0 (by decide))
  have Z4103 := (m.poolC true [14, 50] [2] 0 0 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4105 := (m.poolC true [14, 55] [1] 0 0 (by decide))
  have Z4106 := (m.poolC true [14, 55] [1] 1 0 (by decide))
  have Z4107 := (m.poolC true [14, 55] [2] 0 0 (by decide))
  have Z4108 := (m.poolC true [14, 55] [2] 0 1 (by decide))
  have Z4113 := (m.poolC true [14, 61] [1] 0 0 (by decide))
  have Z4114 := (m.poolC true [14, 61] [1] 1 0 (by decide))
  have Z4115 := (m.poolC true [14, 61] [2] 0 0 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4117 := (m.poolC true [14, 62] [1] 0 0 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4119 := (m.poolC true [14, 62] [2] 0 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4143 := (m.poolC true [21, 37] [2] 0 0 (by decide))
  have Z4149 := (m.poolC true [21, 41] [1] 0 0 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4167 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4171 := (m.poolC true [21, 50] [2] 0 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4175 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4187 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4213 := (m.poolC true [22, 41] [1] 0 0 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4249 := (m.poolC true [22, 62] [1] 0 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4251 := (m.poolC true [22, 62] [2] 0 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4273 := (m.poolC true [25, 41] [1] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4378 := (m.poolC true [28, 38] [1] 1 0 (by decide))
  have Z4381 := (m.poolC true [28, 41] [1] 0 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4491 := (m.poolC true [37, 49] [2] 0 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4499 := (m.poolC true [37, 55] [2] 0 0 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4553 := (m.poolC true [41, 42] [1] 0 0 (by decide))
  have Z4565 := (m.poolC true [41, 49] [1] 0 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [1] 1 0 (by decide))
  have Z4573 := (m.poolC true [41, 55] [1] 0 0 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4585 := (m.poolC true [41, 62] [1] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [2] 0 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [1] 1 0 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 61] [2] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4904 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [14, 21, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [14, 22, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [14, 22, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [14, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [14, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [14, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [14, 37, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [14, 37, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [14, 38, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [14, 38, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [14, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [14, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [14, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [14, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [14, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [14, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [14, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [14, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [14, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [38, 49, 50] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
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
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6016 := (m.poolC false [5, 45] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6088 := (m.poolC false [6, 45] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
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
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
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
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 45] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 45] [60] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 45] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 46] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 45] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 45] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6556 := (m.poolC false [29, 45] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [29, 46] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 45] [60] 0 1 (by decide))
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
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6660 := (m.poolC false [39, 45] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6692 := (m.poolC false [45, 46] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6713 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [5, 10, 29] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [6, 27, 45] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 29] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 29, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 43, 45] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 45] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 45] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 45] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  intro h14 h15 h30 h32 h46 h64 h78 h79 h91 h96 h106 h112 h124 h128
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u27 := (R u91 Z1341 91)
  have u48 := (R u112 Z2454 112)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u124 (R u121 (R u91 Z3029 91) 121) 124)
  have u60 := (R u124 Z3052 124)
  have u127 := (R u128 (R u124 (R u112 Z3296 112) 124) 128)
  have u126 := (R u128 (R u124 (R u112 Z3302 112) 124) 128)
  have u120 := (R u128 (R u124 (R u112 Z3307 112) 124) 128)
  have good : Claims4 f s23454 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z4206,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u117 Z1062 117),Z6174,(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z1971,(R (R Z7253 u30 30) u46 46),Z1971,Z1971⟩,(R u57 Z2926 57)⟩,⟨⟨(R u1 Z186 1),(R (R Z4926 u15 15) u79 79),(R u1 Z186 1),(R u1 Z186 1)⟩,⟨(R u32 Z1197 32),Z6510,(R u32 Z1197 32),(R u32 Z1197 32)⟩,⟨Z2189,Z7504,Z2189,Z2189⟩,Z3341⟩,⟨⟨(R u65 Z418 65),(R (R (R Z5035 u15 15) u79 79) u127 127),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1447,Z6781,Z1447,Z1447⟩,⟨(R (R Z2453 u79 79) u127 127),(R Z7812 u46 46),(R (R Z2453 u79 79) u127 127),(R (R Z2453 u79 79) u127 127)⟩,Z3651⟩,⟨⟨Z758,(R (R Z5752 u126 126) u127 127),Z758,Z758⟩,⟨Z1789,Z7057,Z1789,Z1789⟩,(R u53 Z2722 53),(R (R Z3899 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4306 u126 126),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1110,Z6266,Z1110,Z1110⟩,⟨Z2008,(R Z7303 u46 46),Z2008,Z2008⟩,(R u57 Z2951 57)⟩,⟨⟨(R u14 Z248 14),(R (R Z4947 u15 15) u79 79),(R u14 Z248 14),(R u14 Z248 14)⟩,⟨(R u121 (R u91 Z1265 91) 121),Z6618,(R u121 (R u91 Z1265 91) 121),(R u121 (R u91 Z1265 91) 121)⟩,⟨(R Z2241 u123 123),(R Z7646 u30 30),(R Z2241 u123 123),(R Z2241 u123 123)⟩,Z3425⟩,⟨⟨(R (R Z492 u78 78) u106 106),(R Z5137 u127 127),(R (R Z492 u78 78) u106 106),(R (R Z492 u78 78) u106 106)⟩,⟨(R (R (R Z1549 u78 78) u96 96) u126 126),(R Z6839 u30 30),(R (R (R Z1549 u78 78) u96 96) u126 126),(R (R (R Z1549 u78 78) u96 96) u126 126)⟩,(R u128 (R u112 Z2499 112) 128),Z3738⟩,⟨⟨Z895,(R (R Z5862 u126 126) u127 127),Z895,Z895⟩,⟨(R u4 Z1828 4),Z7080,(R u4 Z1828 4),(R u4 Z1828 4)⟩,(R u117 Z2745 117),(R (R Z4080 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R Z4570 u106 106),(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1129,(R Z6336 u46 46),Z1129,Z1129⟩,⟨Z2030,(R Z7384 u46 46),Z2030,Z2030⟩,(R u128 (R u124 Z3095 124) 128)⟩,⟨⟨Z323,(R (R Z4993 u15 15) u79 79),Z323,Z323⟩,⟨Z1325,(R Z6694 u46 46),Z1325,Z1325⟩,⟨(R Z2316 u46 46),Z7702,(R Z2316 u46 46),(R Z2316 u46 46)⟩,Z3531⟩,⟨⟨(R u4 Z561 4),(R Z5302 u127 127),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R (R u32 (R Z1628 u30 30) 32) u64 64),(R Z6897 u46 46),(R (R u32 (R Z1628 u30 30) 32) u64 64),(R (R u32 (R Z1628 u30 30) 32) u64 64)⟩,Z2602,Z3799⟩,⟨⟨(R u91 Z958 91),(R Z6014 u46 46),(R u91 Z958 91),(R u91 Z958 91)⟩,⟨Z1865,(R Z7128 u30 30),Z1865,Z1865⟩,(R u53 Z2763 53),(R (R Z4103 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u68 Z162 68),(R Z4702 u126 126),(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z1166,Z6426,Z1166,Z1166⟩,⟨(R u57 Z2093 57),Z7441,(R u57 Z2093 57),(R u57 Z2093 57)⟩,(R (R (R Z3184 u30 30) u46 46) u64 64)⟩,⟨⟨(R u4 Z353 4),(R (R (R Z5013 u15 15) u79 79) u106 106),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨(R u91 Z1381 91),Z6742,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2345,(R (R Z7759 u30 30) u46 46),Z2345,Z2345⟩,Z3594⟩,⟨⟨(R u14 Z609 14),(R Z5664 u106 106),(R u14 Z609 14),(R u14 Z609 14)⟩,⟨Z1717,(R Z6988 u46 46),Z1717,Z1717⟩,(R Z2661 u123 123),Z3866⟩,⟨⟨(R u68 Z1004 68),Z6102,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z1919,(R Z7168 u46 46),Z1919,Z1919⟩,(R u117 Z2844 117),Z4134⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z4218,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u117 Z1069 117),Z6210,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z1975,Z7269,Z1975,Z1975⟩,(R u121 Z2931 121)⟩,⟨⟨(R u65 Z207 65),(R (R Z4931 u15 15) u79 79),(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1209,(R Z6538 u30 30),Z1209,Z1209⟩,⟨Z2198,(R (R Z7527 u30 30) u46 46),Z2198,Z2198⟩,Z3355⟩,⟨⟨(R u65 Z427 65),(R (R (R Z5046 u15 15) u79 79) u127 127),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R Z1472 u30 30),Z6788,(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨(R u128 (R u112 Z2486 112) 128),(R Z7827 u46 46),(R u128 (R u112 Z2486 112) 128),(R u128 (R u112 Z2486 112) 128)⟩,Z3691⟩,⟨⟨(R u1 Z814 1),(R (R Z5775 u106 106) u120 120),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1803,(R Z7064 u46 46),Z1803,Z1803⟩,(R u53 Z2728 53),(R (R Z4052 u15 15) u79 79)⟩⟩,⟨⟨⟨Z35,Z4378,Z35,Z35⟩,⟨Z1117,(R Z6280 u46 46),Z1117,Z1117⟩,⟨Z2014,(R Z7316 u46 46),Z2014,Z2014⟩,(R u57 Z2955 57)⟩,⟨⟨(R Z276 u78 78),(R (R Z4967 u15 15) u79 79),(R Z276 u78 78),(R Z276 u78 78)⟩,⟨(R u121 (R u91 Z1274 91) 121),(R Z6638 u46 46),(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨(R Z2264 u48 48),(R Z7650 u30 30),(R Z2264 u48 48),(R Z2264 u48 48)⟩,Z3441⟩,⟨⟨(R (R Z518 u15 15) u27 27),(R Z5161 u120 120),(R (R Z518 u15 15) u27 27),(R (R Z518 u15 15) u27 27)⟩,⟨Z1553,(R (R Z6844 u30 30) u46 46),Z1553,Z1553⟩,(R u57 (R u53 Z2518 53) 57),Z3753⟩,⟨⟨Z908,Z5962,Z908,Z908⟩,⟨(R u4 Z1836 4),(R Z7091 u46 46),(R u4 Z1836 4),(R u4 Z1836 4)⟩,(R u117 Z2751 117),(R (R Z4085 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R (R Z4585 u106 106) u127 127),(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1141,Z6354,Z1141,Z1141⟩,⟨(R Z2055 u48 48),Z7400,(R Z2055 u48 48),(R Z2055 u48 48)⟩,(R u124 (R Z3102 u123 123) 124)⟩,⟨⟨(R Z332 u79 79),(R (R (R Z4998 u15 15) u79 79) u120 120),(R Z332 u79 79),(R Z332 u79 79)⟩,⟨Z1331,(R Z6721 u30 30),Z1331,Z1331⟩,⟨Z2321,(R Z7727 u46 46),Z2321,Z2321⟩,Z3540⟩,⟨⟨(R u68 Z574 68),(R Z5363 u106 106),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1659,(R Z6928 u46 46),Z1659,Z1659⟩,Z2610,Z3806⟩,⟨⟨(R u4 Z973 4),Z6030,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u53 Z1885 53),(R (R Z7133 u30 30) u46 46),(R u53 Z1885 53),(R u53 Z1885 53)⟩,(R (R Z2805 u120 120) u126 126),(R (R (R Z4107 u15 15) u79 79) u120 120)⟩⟩,⟨⟨⟨(R u68 Z166 68),(R (R Z4907 u15 15) u79 79),(R u68 Z166 68),(R u68 Z166 68)⟩,⟨Z1173,Z6442,Z1173,Z1173⟩,⟨(R u121 Z2125 121),(R Z7448 u30 30),(R u121 Z2125 121),(R u121 Z2125 121)⟩,(R Z3232 u64 64)⟩,⟨⟨(R u68 Z367 68),(R (R (R (R Z5019 u15 15) u79 79) u106 106) u126 126),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨(R (R u91 Z1391 91) u123 123),Z6746,(R (R u91 Z1391 91) u123 123),(R (R u91 Z1391 91) u123 123)⟩,⟨(R (R (R Z2399 u78 78) u106 106) u126 126),(R (R Z7764 u30 30) u46 46),(R (R (R Z2399 u78 78) u106 106) u126 126),(R (R (R Z2399 u78 78) u106 106) u126 126)⟩,Z3613⟩,⟨⟨(R (R Z646 u78 78) u79 79),(R Z5708 u106 106),(R (R Z646 u78 78) u79 79),(R (R Z646 u78 78) u79 79)⟩,⟨Z1736,(R Z7018 u46 46),Z1736,Z1736⟩,Z2670,Z3875⟩,⟨⟨(R u68 Z1012 68),Z6122,(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R Z1945 u46 46),Z7197,(R Z1945 u46 46),(R Z1945 u46 46)⟩,Z2866,Z4154⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4250 u127 127),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z1098 u30 30),Z6224,(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨Z1981,Z7280,Z1981,Z1981⟩,(R u121 Z2939 121)⟩,⟨⟨(R u65 Z214 65),(R (R (R Z4936 u15 15) u79 79) u127 127),(R u65 Z214 65),(R u65 Z214 65)⟩,⟨(R Z1231 u120 120),(R (R Z6556 u30 30) u46 46),(R Z1231 u120 120),(R Z1231 u120 120)⟩,⟨Z2226,(R Z7574 u46 46),Z2226,Z2226⟩,Z3375⟩,⟨⟨Z436,(R (R (R (R Z5052 u15 15) u79 79) u120 120) u126 126),Z436,Z436⟩,⟨Z1481,(R Z6802 u46 46),Z1481,Z1481⟩,⟨(R u112 Z2491 112),(R Z7837 u46 46),(R u112 Z2491 112),(R u112 Z2491 112)⟩,Z3719⟩,⟨⟨Z859,(R (R (R Z5785 u106 106) u120 120) u127 127),Z859,Z859⟩,⟨Z1814,Z7071,Z1814,Z1814⟩,(R u53 Z2736 53),(R (R Z4060 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R Z4406 u120 120),(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨Z1121,Z6302,Z1121,Z1121⟩,⟨Z2022,(R Z7343 u30 30),Z2022,Z2022⟩,(R u121 Z2981 121)⟩,⟨⟨Z281,(R (R Z4971 u15 15) u79 79),Z281,Z281⟩,⟨(R u121 Z1280 121),(R Z6660 u46 46),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u124 (R u112 Z2274 112) 124),Z7667,(R u124 (R u112 Z2274 112) 124),(R u124 (R u112 Z2274 112) 124)⟩,Z3489⟩,⟨⟨(R Z541 u79 79),(R Z5207 u127 127),(R Z541 u79 79),(R Z541 u79 79)⟩,⟨Z1568,(R Z6859 u46 46),Z1568,Z1568⟩,(R u121 (R u117 Z2551 117) 121),Z3776⟩,⟨⟨Z917,Z5978,Z917,Z917⟩,⟨(R u68 Z1851 68),Z7109,(R u68 Z1851 68),(R u68 Z1851 68)⟩,(R u53 Z2755 53),(R (R Z4089 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u4 Z149 4),Z4602,(R u4 Z149 4),(R u4 Z149 4)⟩,⟨Z1153,(R Z6386 u46 46),Z1153,Z1153⟩,⟨(R u112 Z2065 112),Z7423,(R u112 Z2065 112),(R u112 Z2065 112)⟩,(R u57 (R u53 Z3123 53) 57)⟩,⟨⟨(R u4 Z339 4),(R (R Z5003 u15 15) u79 79),(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1339,Z6726,Z1339,Z1339⟩,⟨Z2326,(R (R Z7744 u30 30) u46 46),Z2326,Z2326⟩,Z3570⟩,⟨⟨(R u68 Z583 68),(R (R Z5378 u106 106) u120 120),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨(R u65 Z1689 65),(R Z6942 u46 46),(R u65 Z1689 65),(R u65 Z1689 65)⟩,Z2634,Z3828⟩,⟨⟨(R u4 Z982 4),Z6050,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u117 Z1903 117),(R Z7141 u46 46),(R u117 Z1903 117),(R u117 Z1903 117)⟩,(R u53 Z2809 53),(R (R (R Z4115 u15 15) u79 79) u126 126)⟩⟩,⟨⟨⟨(R u68 Z170 68),(R (R Z4913 u15 15) u79 79),(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1178,Z6470,Z1178,Z1178⟩,⟨Z2140,(R Z7457 u46 46),Z2140,Z2140⟩,Z3237⟩,⟨⟨(R u68 Z377 68),(R (R Z5024 u15 15) u79 79),(R u68 Z377 68),(R u68 Z377 68)⟩,⟨(R u32 Z1405 32),Z6767,(R u32 Z1405 32),(R u32 Z1405 32)⟩,⟨Z2415,(R Z7787 u46 46),Z2415,Z2415⟩,Z3620⟩,⟨⟨(R u14 Z653 14),Z5720,(R u14 Z653 14),(R u14 Z653 14)⟩,⟨Z1761,(R Z7031 u46 46),Z1761,Z1761⟩,Z2679,Z3879⟩,⟨⟨(R u53 Z1027 53),Z6138,(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z1959,Z7212,Z1959,Z1959⟩,(R Z2883 u64 64),(R Z4174 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4274 u106 106),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1104,Z6242,Z1104,Z1104⟩,⟨Z1992,Z7296,Z1992,Z1992⟩,(R u121 Z2943 121)⟩,⟨⟨Z228,(R (R (R Z4942 u15 15) u79 79) u106 106),Z228,Z228⟩,⟨Z1235,Z6602,Z1235,Z1235⟩,⟨(R Z2236 u123 123),(R Z7639 u46 46),(R Z2236 u123 123),(R Z2236 u123 123)⟩,Z3386⟩,⟨⟨(R Z487 u78 78),Z5064,(R Z487 u78 78),(R Z487 u78 78)⟩,⟨Z1498,(R Z6819 u30 30),Z1498,Z1498⟩,(R u112 Z2495 112),Z3732⟩,⟨⟨Z882,(R Z5809 u126 126),Z882,Z882⟩,⟨Z1818,Z7076,Z1818,Z1818⟩,(R u117 Z2741 117),(R (R Z4076 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R Z4538 u120 120),(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1125,Z6322,Z1125,Z1125⟩,⟨Z2026,(R (R Z7358 u30 30) u46 46),Z2026,Z2026⟩,(R u128 (R u124 Z3089 124) 128)⟩,⟨⟨Z304,(R (R (R Z4977 u15 15) u79 79) u126 126),Z304,Z304⟩,⟨(R Z1313 u30 30),Z6678,(R Z1313 u30 30),(R Z1313 u30 30)⟩,⟨(R u124 (R u112 Z2285 112) 124),(R Z7691 u30 30),(R u124 (R u112 Z2285 112) 124),(R u124 (R u112 Z2285 112) 124)⟩,Z3503⟩,⟨⟨(R u4 Z554 4),(R (R Z5276 u106 106) u127 127),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R u32 Z1611 32),(R Z6878 u46 46),(R u32 Z1611 32),(R u32 Z1611 32)⟩,Z2582,Z3784⟩,⟨⟨(R Z942 u27 27),Z5998,(R Z942 u27 27),(R Z942 u27 27)⟩,⟨(R u68 Z1859 68),Z7120,(R u68 Z1859 68),(R u68 Z1859 68)⟩,(R u53 Z2759 53),(R (R Z4097 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u4 Z154 4),(R Z4678 u120 120),(R u4 Z154 4),(R u4 Z154 4)⟩,⟨Z1161,Z6402,Z1161,Z1161⟩,⟨Z2083,Z7431,Z2083,Z2083⟩,(R (R Z3180 u30 30) u64 64)⟩,⟨⟨(R u4 Z346 4),(R (R (R Z5008 u15 15) u79 79) u120 120),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R u91 Z1372 91),Z6736,(R u91 Z1372 91),(R u91 Z1372 91)⟩,⟨Z2336,(R Z7751 u30 30),Z2336,Z2336⟩,Z3587⟩,⟨⟨(R u68 Z590 68),(R Z5411 u127 127),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R u65 Z1700 65),(R Z6972 u30 30),(R u65 Z1700 65),(R u65 Z1700 65)⟩,Z2646,Z3837⟩,⟨⟨(R u4 Z989 4),Z6082,(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u117 Z1911 117),Z7160,(R u117 Z1911 117),(R u117 Z1911 117)⟩,(R u53 Z2819 53),(R (R (R Z4119 u15 15) u79 79) u127 127)⟩⟩,⟨⟨⟨(R u68 Z174 68),(R (R (R Z4920 u15 15) u79 79) u127 127),(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1182,Z6486,Z1182,Z1182⟩,⟨(R Z2158 u46 46),(R Z7475 u46 46),(R Z2158 u46 46),(R Z2158 u46 46)⟩,Z3327⟩,⟨⟨(R u1 Z389 1),(R (R Z5030 u15 15) u79 79),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u124 (R u91 Z1429 91) 124),Z6774,(R u124 (R u91 Z1429 91) 124),(R u124 (R u91 Z1429 91) 124)⟩,⟨(R u112 Z2428 112),(R Z7804 u46 46),(R u112 Z2428 112),(R u112 Z2428 112)⟩,Z3642⟩,⟨⟨(R (R (R u14 Z675 14) u30 30) u46 46),(R Z5742 u127 127),(R (R (R u14 Z675 14) u30 30) u46 46),(R (R (R u14 Z675 14) u30 30) u46 46)⟩,⟨Z1765,(R Z7043 u30 30),Z1765,Z1765⟩,(R u124 Z2706 124),Z3883⟩,⟨⟨(R u117 Z1053 117),(R Z6154 u46 46),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z1965,(R Z7244 u46 46),Z1965,Z1965⟩,(R u57 Z2918 57),(R Z4187 u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4210,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u117 Z1064 117),Z6182,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1972,(R Z7254 u30 30),Z1972,Z1972⟩,(R u57 Z2927 57)⟩,⟨⟨(R u1 Z192 1),(R (R (R Z4927 u15 15) u79 79) u106 106),(R u1 Z192 1),(R u1 Z192 1)⟩,⟨(R u32 Z1200 32),Z6514,(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨Z2194,Z7507,Z2194,Z2194⟩,Z3351⟩,⟨⟨(R u65 Z421 65),(R (R Z5042 u15 15) u79 79),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R Z1469 u30 30),Z6782,(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R u112 Z2481 112),(R Z7819 u46 46),(R u112 Z2481 112),(R u112 Z2481 112)⟩,Z3674⟩,⟨⟨(R u32 (R u14 Z770 14) 32),(R Z5755 u106 106),(R u32 (R u14 Z770 14) 32),(R u32 (R u14 Z770 14) 32)⟩,⟨Z1790,(R Z7058 u30 30),Z1790,Z1790⟩,(R u53 Z2724 53),Z3955⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4310 u127 127),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1113,Z6270,Z1113,Z1113⟩,⟨Z2010,Z7304,Z2010,Z2010⟩,(R u57 Z2952 57)⟩,⟨⟨Z251,(R (R (R Z4948 u15 15) u79 79) u120 120),Z251,Z251⟩,⟨(R u121 Z1268 121),Z6622,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2242,(R Z7647 u30 30),Z2242,Z2242⟩,Z3427⟩,⟨⟨Z493,(R Z5147 u127 127),Z493,Z493⟩,⟨(R (R (R Z1550 u78 78) u96 96) u126 126),(R Z6840 u30 30),(R (R (R Z1550 u78 78) u96 96) u126 126),(R (R (R Z1550 u78 78) u96 96) u126 126)⟩,(R u128 (R u112 Z2500 112) 128),Z3739⟩,⟨⟨Z897,(R (R Z5868 u126 126) u127 127),Z897,Z897⟩,⟨(R u4 Z1831 4),Z7083,(R u4 Z1831 4),(R u4 Z1831 4)⟩,(R u117 Z2747 117),(R (R (R Z4081 u15 15) u79 79) u106 106)⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R (R Z4573 u106 106) u120 120),(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1134,Z6338,Z1134,Z1134⟩,⟨Z2033,(R Z7388 u46 46),Z2033,Z2033⟩,(R u128 (R u124 Z3096 124) 128)⟩,⟨⟨(R Z328 u79 79),(R (R Z4994 u15 15) u79 79),(R Z328 u79 79),(R Z328 u79 79)⟩,⟨Z1326,Z6702,Z1326,Z1326⟩,⟨(R Z2318 u46 46),(R Z7708 u46 46),(R Z2318 u46 46),(R Z2318 u46 46)⟩,Z3534⟩,⟨⟨(R u4 Z563 4),(R Z5303 u120 120),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R (R u32 (R Z1629 u30 30) 32) u64 64),Z6904,(R (R u32 (R Z1629 u30 30) 32) u64 64),(R (R u32 (R Z1629 u30 30) 32) u64 64)⟩,Z2607,Z3800⟩,⟨⟨(R u91 Z961 91),(R Z6016 u46 46),(R u91 Z961 91),(R u91 Z961 91)⟩,⟨Z1871,(R Z7129 u30 30),Z1871,Z1871⟩,(R u117 Z2785 117),(R (R Z4104 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u68 Z163 68),(R Z4703 u126 126),(R u68 Z163 68),(R u68 Z163 68)⟩,⟨Z1167,(R Z6434 u46 46),Z1167,Z1167⟩,⟨(R u57 Z2095 57),(R Z7444 u30 30),(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3228⟩,⟨⟨(R u68 Z361 68),(R (R (R Z5015 u15 15) u79 79) u106 106),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R u91 Z1384 91),Z6743,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2346,(R Z7760 u30 30),Z2346,Z2346⟩,Z3595⟩,⟨⟨(R Z625 u15 15),(R (R Z5671 u106 106) u127 127),(R Z625 u15 15),(R Z625 u15 15)⟩,⟨Z1723,(R Z7005 u46 46),Z1723,Z1723⟩,(R Z2665 u123 123),Z3868⟩,⟨⟨(R u68 Z1006 68),Z6106,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z1924,(R Z7184 u46 46),Z1924,Z1924⟩,(R u117 Z2845 117),Z4143⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4230,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z1076,Z6214,Z1076,Z1076⟩,⟨Z1976,Z7270,Z1976,Z1976⟩,(R u121 Z2932 121)⟩,⟨⟨(R u65 Z208 65),(R (R Z4932 u15 15) u79 79),(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1211,(R Z6546 u30 30),Z1211,Z1211⟩,⟨Z2207,(R Z7561 u46 46),Z2207,Z2207⟩,Z3357⟩,⟨⟨(R u65 Z428 65),(R (R (R Z5047 u15 15) u79 79) u120 120),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1475,(R Z6789 u46 46),Z1475,Z1475⟩,⟨(R u112 Z2487 112),(R Z7833 u46 46),(R u112 Z2487 112),(R u112 Z2487 112)⟩,Z3696⟩,⟨⟨(R u65 Z840 65),(R (R Z5778 u106 106) u127 127),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1805,Z7065,Z1805,Z1805⟩,(R u53 Z2729 53),(R (R Z4054 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R Z4381 u106 106),(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨Z1118,Z6286,Z1118,Z1118⟩,⟨Z2016,(R Z7328 u46 46),Z2016,Z2016⟩,(R u57 Z2956 57)⟩,⟨⟨Z277,(R (R Z4968 u15 15) u79 79),Z277,Z277⟩,⟨(R u121 (R u91 Z1276 91) 121),Z6642,(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨(R Z2266 u60 60),(R Z7656 u46 46),(R Z2266 u60 60),(R Z2266 u60 60)⟩,Z3446⟩,⟨⟨Z523,(R Z5171 u127 127),Z523,Z523⟩,⟨(R u32 Z1555 32),(R Z6845 u30 30),(R u32 Z1555 32),(R u32 Z1555 32)⟩,(R u121 (R u117 Z2538 117) 121),Z3756⟩,⟨⟨Z911,Z5966,Z911,Z911⟩,⟨(R u4 Z1837 4),(R Z7097 u30 30),(R u4 Z1837 4),(R u4 Z1837 4)⟩,(R u117 Z2752 117),(R (R Z4086 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R (R Z4586 u106 106) u127 127),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1146,Z6358,Z1146,Z1146⟩,⟨(R Z2056 u48 48),(R Z7407 u46 46),(R Z2056 u48 48),(R Z2056 u48 48)⟩,(R u57 (R u53 Z3110 53) 57)⟩,⟨⟨(R Z333 u79 79),(R (R (R Z5000 u15 15) u79 79) u126 126),(R Z333 u79 79),(R Z333 u79 79)⟩,⟨Z1336,Z6723,Z1336,Z1336⟩,⟨Z2322,(R Z7728 u46 46),Z2322,Z2322⟩,Z3546⟩,⟨⟨(R u68 Z577 68),(R Z5371 u126 126),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R u1 Z1663 1),Z6934,(R u1 Z1663 1),(R u1 Z1663 1)⟩,Z2611,Z3823⟩,⟨⟨(R u4 Z976 4),Z6034,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u53 Z1888 53),(R Z7134 u30 30),(R u53 Z1888 53),(R u53 Z1888 53)⟩,Z2806,(R (R (R Z4108 u15 15) u79 79) u120 120)⟩⟩,⟨⟨⟨(R u68 Z167 68),(R (R Z4910 u15 15) u79 79),(R u68 Z167 68),(R u68 Z167 68)⟩,⟨Z1174,Z6450,Z1174,Z1174⟩,⟨(R u121 Z2126 121),(R (R Z7449 u30 30) u46 46),(R u121 Z2126 121),(R u121 Z2126 121)⟩,(R Z3233 u64 64)⟩,⟨⟨(R u68 Z371 68),(R (R (R (R Z5020 u15 15) u79 79) u106 106) u127 127),(R u68 Z371 68),(R u68 Z371 68)⟩,⟨(R (R u91 Z1392 91) u123 123),(R Z6754 u30 30),(R (R u91 Z1392 91) u123 123),(R (R u91 Z1392 91) u123 123)⟩,⟨Z2401,(R Z7766 u30 30),Z2401,Z2401⟩,Z3614⟩,⟨⟨(R (R Z647 u78 78) u79 79),(R (R Z5715 u106 106) u126 126),(R (R Z647 u78 78) u79 79),(R (R Z647 u78 78) u79 79)⟩,⟨Z1744,(R Z7023 u46 46),Z1744,Z1744⟩,Z2672,Z3876⟩,⟨⟨(R u68 Z1013 68),Z6126,(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R Z1948 u46 46),(R Z7198 u46 46),(R Z1948 u46 46),(R Z1948 u46 46)⟩,Z2878,Z4167⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4251 u127 127),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1099,Z6226,Z1099,Z1099⟩,⟨Z1982,(R Z7283 u46 46),Z1982,Z1982⟩,(R u121 Z2940 121)⟩,⟨⟨(R u65 Z218 65),(R (R Z4938 u15 15) u79 79),(R u65 Z218 65),(R u65 Z218 65)⟩,⟨(R (R Z1232 u96 96) u120 120),(R Z6560 u30 30),(R (R Z1232 u96 96) u120 120),(R (R Z1232 u96 96) u120 120)⟩,⟨Z2228,Z7576,Z2228,Z2228⟩,Z3382⟩,⟨⟨Z440,(R (R (R (R Z5053 u15 15) u79 79) u120 120) u127 127),Z440,Z440⟩,⟨Z1485,(R Z6808 u30 30),Z1485,Z1485⟩,⟨(R u128 (R u112 Z2492 112) 128),(R Z7843 u46 46),(R u128 (R u112 Z2492 112) 128),(R u128 (R u112 Z2492 112) 128)⟩,Z3725⟩,⟨⟨Z864,(R (R (R Z5788 u106 106) u126 126) u127 127),Z864,Z864⟩,⟨Z1815,(R Z7072 u30 30),Z1815,Z1815⟩,(R u117 Z2737 117),(R (R Z4066 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z4491,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨Z1122,Z6306,Z1122,Z1122⟩,⟨Z2023,(R Z7349 u46 46),Z2023,Z2023⟩,(R u57 Z3010 57)⟩,⟨⟨Z291,(R (R Z4973 u15 15) u79 79),Z291,Z291⟩,⟨Z1288,Z6662,Z1288,Z1288⟩,⟨(R u112 Z2275 112),(R Z7674 u46 46),(R u112 Z2275 112),(R u112 Z2275 112)⟩,Z3491⟩,⟨⟨Z546,(R Z5257 u127 127),Z546,Z546⟩,⟨(R (R Z1579 u15 15) u27 27),(R Z6865 u46 46),(R (R Z1579 u15 15) u27 27),(R (R Z1579 u15 15) u27 27)⟩,Z2560,Z3778⟩,⟨⟨(R Z938 u27 27),Z5982,(R Z938 u27 27),(R Z938 u27 27)⟩,⟨(R u68 Z1853 68),(R Z7114 u46 46),(R u68 Z1853 68),(R u68 Z1853 68)⟩,(R u53 Z2756 53),(R (R Z4090 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u4 Z151 4),(R Z4606 u120 120),(R u4 Z151 4),(R u4 Z151 4)⟩,⟨Z1154,(R Z6388 u46 46),Z1154,Z1154⟩,⟨(R u112 Z2067 112),(R Z7424 u30 30),(R u112 Z2067 112),(R u112 Z2067 112)⟩,(R u121 (R u117 Z3148 117) 121)⟩,⟨⟨(R u4 Z340 4),(R (R Z5004 u15 15) u79 79),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R u91 Z1368 91),(R Z6727 u46 46),(R u91 Z1368 91),(R u91 Z1368 91)⟩,⟨Z2328,(R Z7745 u30 30),Z2328,Z2328⟩,Z3581⟩,⟨⟨(R u68 Z586 68),(R (R Z5381 u106 106) u127 127),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R u65 Z1692 65),(R Z6955 u46 46),(R u65 Z1692 65),(R u65 Z1692 65)⟩,Z2635,Z3829⟩,⟨⟨(R u4 Z984 4),Z6054,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u117 Z1905 117),(R Z7148 u46 46),(R u117 Z1905 117),(R u117 Z1905 117)⟩,(R u53 Z2810 53),(R (R (R Z4116 u15 15) u79 79) u126 126)⟩⟩,⟨⟨⟨(R u68 Z171 68),(R (R Z4916 u15 15) u79 79),(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1179,Z6474,Z1179,Z1179⟩,⟨Z2151,Z7458,Z2151,Z2151⟩,Z3317⟩,⟨⟨(R u68 Z378 68),(R (R (R Z5025 u15 15) u79 79) u120 120),(R u68 Z378 68),(R u68 Z378 68)⟩,⟨(R u32 Z1406 32),Z6768,(R u32 Z1406 32),(R u32 Z1406 32)⟩,⟨Z2418,Z7797,Z2418,Z2418⟩,Z3632⟩,⟨⟨(R u14 Z654 14),(R Z5721 u120 120),(R u14 Z654 14),(R u14 Z654 14)⟩,⟨(R Z1762 u106 106),(R Z7032 u46 46),(R Z1762 u106 106),(R Z1762 u106 106)⟩,(R Z2690 u60 60),Z3880⟩,⟨⟨(R u53 Z1032 53),Z6142,(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z1961,Z7224,Z1961,Z1961⟩,(R u57 Z2914 57),(R Z4175 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4290,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1105,Z6246,Z1105,Z1105⟩,⟨Z1995,(R Z7297 u30 30),Z1995,Z1995⟩,(R u121 Z2944 121)⟩,⟨⟨(R u14 Z237 14),(R (R Z4943 u15 15) u79 79),(R u14 Z237 14),(R u14 Z237 14)⟩,⟨(R u57 Z1242 57),Z6606,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R Z2238 u123 123),Z7640,(R Z2238 u123 123),(R Z2238 u123 123)⟩,Z3390⟩,⟨⟨(R (R Z488 u78 78) u106 106),(R Z5072 u127 127),(R (R Z488 u78 78) u106 106),(R (R Z488 u78 78) u106 106)⟩,⟨Z1499,(R Z6825 u46 46),Z1499,Z1499⟩,(R u128 (R u112 Z2496 112) 128),Z3733⟩,⟨⟨Z885,(R (R Z5816 u126 126) u127 127),Z885,Z885⟩,⟨(R u4 Z1822 4),Z7077,(R u4 Z1822 4),(R u4 Z1822 4)⟩,(R u117 Z2742 117),(R (R Z4077 u15 15) u79 79)⟩⟩,⟨⟨⟨Z88,(R Z4553 u106 106),Z88,Z88⟩,⟨Z1126,Z6326,Z1126,Z1126⟩,⟨Z2027,(R Z7360 u30 30),Z2027,Z2027⟩,(R u128 (R u124 Z3090 124) 128)⟩,⟨⟨(R Z306 u15 15),(R (R (R Z4978 u15 15) u79 79) u127 127),(R Z306 u15 15),(R Z306 u15 15)⟩,⟨(R Z1314 u30 30),Z6682,(R Z1314 u30 30),(R Z1314 u30 30)⟩,⟨(R u124 (R u112 Z2287 112) 124),(R Z7694 u30 30),(R u124 (R u112 Z2287 112) 124),(R u124 (R u112 Z2287 112) 124)⟩,Z3505⟩,⟨⟨(R u4 Z555 4),(R Z5281 u120 120),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R u32 Z1612 32),(R Z6879 u46 46),(R u32 Z1612 32),(R u32 Z1612 32)⟩,Z2585,Z3786⟩,⟨⟨(R u91 Z948 91),Z6002,(R u91 Z948 91),(R u91 Z948 91)⟩,⟨(R u68 Z1860 68),Z7123,(R u68 Z1860 68),(R u68 Z1860 68)⟩,(R u53 Z2760 53),(R (R Z4098 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u4 Z158 4),(R Z4679 u120 120),(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z1162,Z6406,Z1162,Z1162⟩,⟨(R u57 Z2086 57),(R Z7434 u30 30),(R u57 Z2086 57),(R u57 Z2086 57)⟩,(R (R (R Z3181 u30 30) u46 46) u64 64)⟩,⟨⟨(R u4 Z347 4),(R (R (R Z5010 u15 15) u79 79) u126 126),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨(R u91 Z1373 91),Z6737,(R u91 Z1373 91),(R u91 Z1373 91)⟩,⟨Z2339,(R Z7754 u30 30),Z2339,Z2339⟩,Z3589⟩,⟨⟨(R u68 Z592 68),(R Z5538 u120 120),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R u65 Z1703 65),Z6975,(R u65 Z1703 65),(R u65 Z1703 65)⟩,Z2649,Z3841⟩,⟨⟨(R u4 Z990 4),(R Z6086 u46 46),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u117 Z1913 117),(R Z7163 u46 46),(R u117 Z1913 117),(R u117 Z1913 117)⟩,(R u53 Z2820 53),(R (R (R Z4120 u15 15) u79 79) u127 127)⟩⟩,⟨⟨⟨Z175,(R (R Z4921 u15 15) u79 79),Z175,Z175⟩,⟨(R u32 Z1184 32),(R Z6494 u30 30),(R u32 Z1184 32),(R u32 Z1184 32)⟩,⟨(R Z2159 u46 46),(R Z7479 u46 46),(R Z2159 u46 46),(R Z2159 u46 46)⟩,Z3331⟩,⟨⟨(R u1 Z398 1),(R (R Z5031 u15 15) u79 79),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u124 (R u91 Z1430 91) 124),(R Z6775 u46 46),(R u124 (R u91 Z1430 91) 124),(R u124 (R u91 Z1430 91) 124)⟩,⟨(R u112 Z2429 112),Z7806,(R u112 Z2429 112),(R u112 Z2429 112)⟩,Z3645⟩,⟨⟨(R (R (R u14 Z676 14) u30 30) u46 46),(R Z5745 u126 126),(R (R (R u14 Z676 14) u30 30) u46 46),(R (R (R u14 Z676 14) u30 30) u46 46)⟩,⟨Z1782,Z7048,Z1782,Z1782⟩,(R u124 Z2707 124),Z3884⟩,⟨⟨(R u117 Z1056 117),(R Z6156 u46 46),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1966,Z7245,Z1966,Z1966⟩,(R u57 Z2920 57),(R Z4188 u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4213 u106 106),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u117 Z1065 117),Z6202,(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z1973,(R Z7261 u46 46),Z1973,Z1973⟩,(R u57 Z2928 57)⟩,⟨⟨(R u65 Z202 65),(R (R Z4928 u15 15) u79 79),(R u65 Z202 65),(R u65 Z202 65)⟩,⟨(R u32 Z1202 32),(R Z6518 u46 46),(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨Z2195,(R Z7508 u46 46),Z2195,Z2195⟩,Z3352⟩,⟨⟨(R u65 Z422 65),(R (R (R Z5043 u15 15) u79 79) u120 120),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R Z1470 u30 30),(R Z6783 u30 30),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u128 (R u112 Z2483 112) 128),(R Z7823 u46 46),(R u128 (R u112 Z2483 112) 128),(R u128 (R u112 Z2483 112) 128)⟩,Z3675⟩,⟨⟨(R u32 (R u14 Z772 14) 32),(R Z5756 u106 106),(R u32 (R u14 Z772 14) 32),(R u32 (R u14 Z772 14) 32)⟩,⟨Z1796,Z7062,Z1796,Z1796⟩,(R u53 Z2725 53),(R Z3971 u127 127)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4312 u127 127),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1114,Z6274,Z1114,Z1114⟩,⟨Z2012,Z7305,Z2012,Z2012⟩,(R u57 Z2953 57)⟩,⟨⟨Z264,(R (R (R Z4950 u15 15) u79 79) u126 126),Z264,Z264⟩,⟨(R u121 Z1270 121),Z6630,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2244,(R (R Z7648 u30 30) u46 46),Z2244,Z2244⟩,Z3428⟩,⟨⟨(R (R Z514 u15 15) u27 27),(R (R Z5153 u106 106) u120 120),(R (R Z514 u15 15) u27 27),(R (R Z514 u15 15) u27 27)⟩,⟨(R (R Z1551 u78 78) u126 126),(R Z6842 u30 30),(R (R Z1551 u78 78) u126 126),(R (R Z1551 u78 78) u126 126)⟩,(R u112 Z2502 112),Z3741⟩,⟨⟨Z899,Z5954,Z899,Z899⟩,⟨(R u4 Z1833 4),Z7084,(R u4 Z1833 4),(R u4 Z1833 4)⟩,(R u117 Z2748 117),(R (R (R Z4082 u15 15) u79 79) u106 106)⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R (R Z4574 u106 106) u120 120),(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1135,Z6342,Z1135,Z1135⟩,⟨Z2046,(R Z7392 u46 46),Z2046,Z2046⟩,(R u128 (R u124 Z3097 124) 128)⟩,⟨⟨(R Z329 u79 79),(R (R Z4996 u15 15) u79 79),(R Z329 u79 79),(R Z329 u79 79)⟩,⟨Z1328,Z6713,Z1328,Z1328⟩,⟨(R Z2319 u46 46),(R Z7719 u46 46),(R Z2319 u46 46),(R Z2319 u46 46)⟩,Z3536⟩,⟨⟨(R u4 Z564 4),(R Z5306 u127 127),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R (R u32 (R Z1630 u30 30) 32) u64 64),Z6914,(R (R u32 (R Z1630 u30 30) 32) u64 64),(R (R u32 (R Z1630 u30 30) 32) u64 64)⟩,Z2608,Z3801⟩,⟨⟨Z966,Z6018,Z966,Z966⟩,⟨(R u53 Z1874 53),(R Z7131 u30 30),(R u53 Z1874 53),(R u53 Z1874 53)⟩,(R u117 Z2786 117),(R (R (R Z4105 u15 15) u79 79) u120 120)⟩⟩,⟨⟨⟨(R u68 Z164 68),(R (R Z4714 u120 120) u126 126),(R u68 Z164 68),(R u68 Z164 68)⟩,⟨Z1169,(R Z6436 u46 46),Z1169,Z1169⟩,⟨(R u121 Z2121 121),(R Z7445 u30 30),(R u121 Z2121 121),(R u121 Z2121 121)⟩,Z3229⟩,⟨⟨(R u68 Z365 68),(R (R (R Z5016 u15 15) u79 79) u106 106),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨(R (R u91 Z1389 91) u123 123),(R Z6744 u46 46),(R (R u91 Z1389 91) u123 123),(R (R u91 Z1389 91) u123 123)⟩,⟨Z2347,(R Z7761 u30 30),Z2347,Z2347⟩,Z3596⟩,⟨⟨Z644,Z5675,Z644,Z644⟩,⟨Z1729,(R Z7012 u46 46),Z1729,Z1729⟩,Z2666,Z3873⟩,⟨⟨(R u68 Z1008 68),Z6110,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z1928,Z7191,Z1928,Z1928⟩,(R u117 Z2848 117),(R Z4149 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4234,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1088,(R Z6218 u46 46),Z1088,Z1088⟩,⟨Z1977,Z7275,Z1977,Z1977⟩,(R u121 Z2933 121)⟩,⟨⟨(R u65 Z212 65),(R (R (R Z4933 u15 15) u79 79) u120 120),(R u65 Z212 65),(R u65 Z212 65)⟩,⟨(R Z1229 u96 96),(R (R Z6553 u30 30) u46 46),(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨Z2215,(R Z7562 u46 46),Z2215,Z2215⟩,Z3359⟩,⟨⟨(R u65 Z430 65),(R (R (R Z5049 u15 15) u79 79) u126 126),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1476,Z6790,Z1476,Z1476⟩,⟨(R u128 (R u112 Z2488 112) 128),Z7834,(R u128 (R u112 Z2488 112) 128),(R u128 (R u112 Z2488 112) 128)⟩,Z3710⟩,⟨⟨(R u65 Z845 65),(R (R Z5782 u106 106) u127 127),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1808,Z7066,Z1808,Z1808⟩,(R u53 Z2732 53),(R (R Z4056 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R Z4382 u106 106),(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨Z1119,Z6294,Z1119,Z1119⟩,⟨Z2018,(R Z7333 u30 30),Z2018,Z2018⟩,(R u124 (R u121 Z2974 121) 124)⟩,⟨⟨(R Z279 u78 78),(R (R (R Z4969 u15 15) u79 79) u106 106),(R Z279 u78 78),(R Z279 u78 78)⟩,⟨(R u121 (R u91 Z1277 91) 121),Z6654,(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨(R (R Z2267 u48 48) u60 60),Z7657,(R (R Z2267 u48 48) u60 60),(R (R Z2267 u48 48) u60 60)⟩,Z3456⟩,⟨⟨(R u91 Z529 91),(R Z5183 u120 120),(R u91 Z529 91),(R u91 Z529 91)⟩,⟨(R u32 Z1557 32),(R Z6846 u30 30),(R u32 Z1557 32),(R u32 Z1557 32)⟩,(R u121 (R u117 Z2544 117) 121),Z3763⟩,⟨⟨Z913,Z5970,Z913,Z913⟩,⟨(R u4 Z1838 4),Z7107,(R u4 Z1838 4),(R u4 Z1838 4)⟩,Z2753,(R (R Z4087 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u4 Z144 4),(R (R Z4587 u106 106) u127 127),(R u4 Z144 4),(R u4 Z144 4)⟩,⟨Z1150,Z6370,Z1150,Z1150⟩,⟨(R u112 Z2058 112),(R Z7413 u30 30),(R u112 Z2058 112),(R u112 Z2058 112)⟩,(R u57 (R u53 Z3116 53) 57)⟩,⟨⟨Z334,(R (R (R Z5001 u15 15) u79 79) u127 127),Z334,Z334⟩,⟨Z1337,Z6724,Z1337,Z1337⟩,⟨Z2323,(R Z7735 u30 30),Z2323,Z2323⟩,Z3550⟩,⟨⟨(R u68 Z580 68),(R Z5372 u127 127),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R u1 Z1672 1),(R Z6936 u30 30),(R u1 Z1672 1),(R u1 Z1672 1)⟩,Z2613,Z3826⟩,⟨⟨(R u4 Z978 4),Z6038,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u53 Z1891 53),(R Z7135 u30 30),(R u53 Z1891 53),(R u53 Z1891 53)⟩,(R u53 Z2807 53),(R (R (R Z4113 u15 15) u79 79) u126 126)⟩⟩,⟨⟨⟨(R u68 Z168 68),(R (R (R Z4911 u15 15) u79 79) u106 106),(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1176,(R Z6454 u30 30),Z1176,Z1176⟩,⟨(R u121 Z2128 121),(R Z7450 u30 30),(R u121 Z2128 121),(R u121 Z2128 121)⟩,(R Z3234 u64 64)⟩,⟨⟨(R u68 Z372 68),(R (R Z5021 u15 15) u79 79),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R (R u91 Z1393 91) u123 123),(R Z6760 u46 46),(R (R u91 Z1393 91) u123 123),(R (R u91 Z1393 91) u123 123)⟩,⟨Z2412,(R Z7772 u46 46),Z2412,Z2412⟩,Z3615⟩,⟨⟨(R (R Z648 u78 78) u79 79),(R (R Z5716 u106 106) u127 127),(R (R Z648 u78 78) u79 79),(R (R Z648 u78 78) u79 79)⟩,⟨Z1750,(R Z7027 u46 46),Z1750,Z1750⟩,Z2673,Z3877⟩,⟨⟨(R u68 Z1015 68),(R Z6130 u30 30),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R Z1949 u46 46),Z7199,(R Z1949 u46 46),(R Z1949 u46 46)⟩,(R Z2880 u64 64),Z4170⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4252 u127 127),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z1100 u30 30),Z6234,(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨Z1984,Z7290,Z1984,Z1984⟩,(R u121 Z2941 121)⟩,⟨⟨(R u65 Z219 65),(R (R Z4940 u15 15) u79 79),(R u65 Z219 65),(R u65 Z219 65)⟩,⟨(R (R Z1233 u96 96) u120 120),Z6570,(R (R Z1233 u96 96) u120 120),(R (R Z1233 u96 96) u120 120)⟩,⟨Z2230,Z7586,Z2230,Z2230⟩,Z3384⟩,⟨⟨(R u14 Z453 14),(R (R (R (R Z5056 u15 15) u79 79) u126 126) u127 127),(R u14 Z453 14),(R u14 Z453 14)⟩,⟨Z1495,(R Z6814 u46 46),Z1495,Z1495⟩,⟨(R u112 Z2493 112),(R Z7849 u46 46),(R u112 Z2493 112),(R u112 Z2493 112)⟩,Z3727⟩,⟨⟨Z873,Z5802,Z873,Z873⟩,⟨Z1816,Z7073,Z1816,Z1816⟩,(R u117 Z2738 117),(R (R Z4074 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R Z4498 u120 120),(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨Z1123,(R Z6310 u30 30),Z1123,Z1123⟩,⟨Z2024,(R Z7356 u30 30),Z2024,Z2024⟩,(R u57 Z3011 57)⟩,⟨⟨(R Z302 u15 15),(R (R Z4974 u15 15) u79 79),(R Z302 u15 15),(R Z302 u15 15)⟩,⟨Z1302,Z6666,Z1302,Z1302⟩,⟨(R u124 Z2276 124),(R Z7678 u46 46),(R u124 Z2276 124),(R u124 Z2276 124)⟩,Z3498⟩,⟨⟨(R u4 Z548 4),(R Z5266 u126 126),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R u91 Z1590 91),(R Z6870 u46 46),(R u91 Z1590 91),(R u91 Z1590 91)⟩,Z2576,Z3780⟩,⟨⟨Z940,Z5986,Z940,Z940⟩,⟨(R u68 Z1854 68),(R Z7118 u30 30),(R u68 Z1854 68),(R u68 Z1854 68)⟩,(R u53 Z2757 53),(R (R Z4091 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u4 Z152 4),(R Z4634 u120 120),(R u4 Z152 4),(R u4 Z152 4)⟩,⟨Z1157,Z6390,Z1157,Z1157⟩,⟨(R u112 Z2071 112),Z7428,(R u112 Z2071 112),(R u112 Z2071 112)⟩,(R u121 (R u117 Z3149 117) 121)⟩,⟨⟨(R u4 Z341 4),(R (R Z5006 u15 15) u79 79),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨(R u91 Z1369 91),Z6728,(R u91 Z1369 91),(R u91 Z1369 91)⟩,⟨Z2330,(R Z7749 u30 30),Z2330,Z2330⟩,Z3583⟩,⟨⟨(R u68 Z587 68),(R Z5396 u127 127),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R u65 Z1694 65),(R Z6961 u30 30),(R u65 Z1694 65),(R u65 Z1694 65)⟩,Z2639,Z3830⟩,⟨⟨(R u4 Z986 4),Z6070,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u117 Z1907 117),(R Z7154 u46 46),(R u117 Z1907 117),(R u117 Z1907 117)⟩,(R u53 Z2817 53),(R (R (R Z4117 u15 15) u79 79) u127 127)⟩⟩,⟨⟨⟨(R u68 Z172 68),(R (R (R Z4917 u15 15) u79 79) u120 120),(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1180,(R Z6478 u46 46),Z1180,Z1180⟩,⟨Z2152,(R Z7464 u46 46),Z2152,Z2152⟩,Z3319⟩,⟨⟨(R u68 Z379 68),(R (R (R Z5027 u15 15) u79 79) u126 126),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨(R (R Z1418 u27 27) u60 60),(R Z6769 u30 30),(R (R Z1418 u27 27) u60 60),(R (R Z1418 u27 27) u60 60)⟩,⟨(R (R Z2423 u15 15) u48 48),Z7801,(R (R Z2423 u15 15) u48 48),(R (R Z2423 u15 15) u48 48)⟩,Z3635⟩,⟨⟨(R u14 Z657 14),(R Z5723 u126 126),(R u14 Z657 14),(R u14 Z657 14)⟩,⟨(R Z1763 u106 106),Z7038,(R Z1763 u106 106),(R Z1763 u106 106)⟩,(R Z2692 u60 60),Z3881⟩,⟨⟨(R u53 Z1038 53),Z6146,(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z1962,(R Z7234 u46 46),Z1962,Z1962⟩,(R u57 Z2916 57),(R Z4182 u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4294,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1107,(R Z6254 u30 30),Z1107,Z1107⟩,⟨Z2004,Z7301,Z2004,Z2004⟩,(R (R u121 Z2945 121) u123 123)⟩,⟨⟨(R u14 Z242 14),(R (R Z4944 u15 15) u79 79),(R u14 Z242 14),(R u14 Z242 14)⟩,⟨(R u57 Z1244 57),Z6610,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R Z2239 u123 123),Z7641,(R Z2239 u123 123),(R Z2239 u123 123)⟩,Z3422⟩,⟨⟨(R Z490 u106 106),(R Z5128 u106 106),(R Z490 u106 106),(R Z490 u106 106)⟩,⟨Z1531,(R Z6829 u30 30),Z1531,Z1531⟩,(R u128 (R u112 Z2497 112) 128),Z3735⟩,⟨⟨Z887,(R Z5830 u126 126),Z887,Z887⟩,⟨(R u4 Z1825 4),(R Z7078 u46 46),(R u4 Z1825 4),(R u4 Z1825 4)⟩,(R u117 Z2743 117),(R (R Z4078 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R Z4565 u106 106),(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1127,Z6330,Z1127,Z1127⟩,⟨Z2028,(R Z7373 u46 46),Z2028,Z2028⟩,(R u128 (R u124 Z3091 124) 128)⟩,⟨⟨(R Z307 u15 15),(R (R Z4991 u15 15) u79 79),(R Z307 u15 15),(R Z307 u15 15)⟩,⟨Z1316,(R Z6690 u46 46),Z1316,Z1316⟩,⟨Z2295,(R Z7695 u30 30),Z2295,Z2295⟩,Z3506⟩,⟨⟨(R u4 Z557 4),(R Z5284 u127 127),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R u32 Z1614 32),(R Z6891 u30 30),(R u32 Z1614 32),(R u32 Z1614 32)⟩,Z2598,Z3787⟩,⟨⟨(R u91 Z954 91),Z6006,(R u91 Z954 91),(R u91 Z954 91)⟩,⟨(R u68 Z1862 68),(R Z7124 u46 46),(R u68 Z1862 68),(R u68 Z1862 68)⟩,(R u53 Z2761 53),(R (R Z4101 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u68 Z160 68),(R Z4686 u126 126),(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z1163,Z6418,Z1163,Z1163⟩,⟨(R u57 Z2089 57),Z7439,(R u57 Z2089 57),(R u57 Z2089 57)⟩,(R (R (R Z3182 u30 30) u46 46) u64 64)⟩,⟨⟨(R u4 Z351 4),(R (R (R Z5011 u15 15) u79 79) u127 127),(R u4 Z351 4),(R u4 Z351 4)⟩,⟨(R u91 Z1375 91),(R Z6738 u30 30),(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨Z2342,(R (R Z7755 u30 30) u46 46),Z2342,Z2342⟩,Z3591⟩,⟨⟨Z595,(R Z5540 u126 126),Z595,Z595⟩,⟨Z1706,Z6976,Z1706,Z1706⟩,Z2658,Z3854⟩,⟨⟨(R u68 Z999 68),(R Z6088 u46 46),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u117 Z1914 117),Z7164,(R u117 Z1914 117),(R u117 Z1914 117)⟩,(R u53 Z2821 53),Z4122⟩⟩,⟨⟨⟨(R u1 Z176 1),(R (R Z4923 u15 15) u79 79),(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1186,Z6502,Z1186,Z1186⟩,⟨(R Z2161 u46 46),(R Z7483 u46 46),(R Z2161 u46 46),(R Z2161 u46 46)⟩,Z3337⟩,⟨⟨(R u1 Z405 1),(R (R (R Z5032 u15 15) u79 79) u120 120),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R u124 Z1435 124),Z6776,(R u124 Z1435 124),(R u124 Z1435 124)⟩,⟨(R u112 Z2432 112),(R Z7808 u46 46),(R u112 Z2432 112),(R u112 Z2432 112)⟩,Z3647⟩,⟨⟨(R (R (R u14 Z677 14) u30 30) u46 46),(R Z5746 u127 127),(R (R (R u14 Z677 14) u30 30) u46 46),(R (R (R u14 Z677 14) u30 30) u46 46)⟩,⟨Z1787,(R Z7049 u46 46),Z1787,Z1787⟩,(R Z2715 u120 120),Z3885⟩,⟨⟨(R u117 Z1058 117),Z6158,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1968,(R Z7250 u30 30),Z1968,Z1968⟩,(R u57 Z2921 57),Z4190⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4214 u106 106),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u117 Z1067 117),Z6206,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1974,Z7262,Z1974,Z1974⟩,(R u57 Z2929 57)⟩,⟨⟨(R u65 Z206 65),(R (R Z4929 u15 15) u79 79),(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1205,(R Z6520 u46 46),Z1205,Z1205⟩,⟨Z2196,(R Z7518 u46 46),Z2196,Z2196⟩,Z3353⟩,⟨⟨(R u65 Z424 65),(R (R (R Z5045 u15 15) u79 79) u126 126),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R Z1471 u30 30),Z6787,(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R u112 Z2484 112),Z7824,(R u112 Z2484 112),(R u112 Z2484 112)⟩,Z3689⟩,⟨⟨(R (R (R Z805 u78 78) u79 79) u96 96),(R (R Z5757 u106 106) u120 120),(R (R (R Z805 u78 78) u79 79) u96 96),(R (R (R Z805 u78 78) u79 79) u96 96)⟩,⟨Z1802,Z7063,Z1802,Z1802⟩,(R u53 Z2726 53),(R (R Z4050 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4374,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1116,(R Z6278 u46 46),Z1116,Z1116⟩,⟨Z2013,Z7309,Z2013,Z2013⟩,(R u57 Z2954 57)⟩,⟨⟨(R Z275 u78 78),(R (R (R Z4951 u15 15) u79 79) u127 127),(R Z275 u78 78),(R Z275 u78 78)⟩,⟨(R u121 Z1271 121),Z6634,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2246,(R Z7649 u30 30),Z2246,Z2246⟩,Z3430⟩,⟨⟨(R Z515 u15 15),(R (R Z5156 u106 106) u127 127),(R Z515 u15 15),(R Z515 u15 15)⟩,⟨(R (R (R Z1552 u78 78) u96 96) u126 126),(R Z6843 u30 30),(R (R (R Z1552 u78 78) u96 96) u126 126),(R (R (R Z1552 u78 78) u96 96) u126 126)⟩,(R u57 (R u53 Z2512 53) 57),Z3750⟩,⟨⟨Z903,Z5958,Z903,Z903⟩,⟨(R u4 Z1834 4),(R Z7085 u30 30),(R u4 Z1834 4),(R u4 Z1834 4)⟩,(R u117 Z2749 117),(R (R (R Z4084 u15 15) u79 79) u106 106)⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R (R Z4582 u106 106) u126 126),(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1137,Z6350,Z1137,Z1137⟩,⟨(R Z2052 u48 48),Z7399,(R Z2052 u48 48),(R Z2052 u48 48)⟩,(R u124 Z3098 124)⟩,⟨⟨Z330,(R (R Z4997 u15 15) u79 79),Z330,Z330⟩,⟨Z1330,Z6716,Z1330,Z1330⟩,⟨(R Z2320 u46 46),(R Z7723 u46 46),(R Z2320 u46 46),(R Z2320 u46 46)⟩,Z3538⟩,⟨⟨(R u4 Z566 4),(R (R Z5309 u120 120) u127 127),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R (R u32 (R Z1632 u30 30) 32) u64 64),(R Z6922 u30 30),(R (R u32 (R Z1632 u30 30) 32) u64 64),(R (R u32 (R Z1632 u30 30) 32) u64 64)⟩,Z2609,Z3803⟩,⟨⟨Z970,Z6022,Z970,Z970⟩,⟨(R u53 Z1879 53),(R Z7132 u30 30),(R u53 Z1879 53),(R u53 Z1879 53)⟩,(R u117 Z2789 117),(R (R (R Z4106 u15 15) u79 79) u120 120)⟩⟩,⟨⟨⟨(R u68 Z165 68),(R (R Z4904 u15 15) u79 79),(R u68 Z165 68),(R u68 Z165 68)⟩,⟨Z1172,Z6438,Z1172,Z1172⟩,⟨(R u121 Z2123 121),(R Z7447 u30 30),(R u121 Z2123 121),(R u121 Z2123 121)⟩,Z3230⟩,⟨⟨(R u68 Z366 68),(R (R (R (R Z5017 u15 15) u79 79) u106 106) u120 120),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨(R (R u91 Z1390 91) u123 123),Z6745,(R (R u91 Z1390 91) u123 123),(R (R u91 Z1390 91) u123 123)⟩,⟨(R u112 Z2376 112),(R (R Z7763 u30 30) u46 46),(R u112 Z2376 112),(R u112 Z2376 112)⟩,Z3610⟩,⟨⟨Z645,(R Z5696 u126 126),Z645,Z645⟩,⟨Z1735,Z7017,Z1735,Z1735⟩,Z2667,Z3874⟩,⟨⟨(R u68 Z1010 68),Z6114,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z1937,(R Z7192 u30 30),Z1937,Z1937⟩,(R (R Z2857 u120 120) u127 127),(R Z4150 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4249 u127 127),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z1097 u30 30),Z6222,(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨Z1979,(R Z7279 u46 46),Z1979,Z1979⟩,(R u121 Z2934 121)⟩,⟨⟨(R u65 Z213 65),(R (R (R Z4935 u15 15) u79 79) u126 126),(R u65 Z213 65),(R u65 Z213 65)⟩,⟨(R (R Z1230 u96 96) u120 120),(R (R Z6554 u30 30) u46 46),(R (R Z1230 u96 96) u120 120),(R (R Z1230 u96 96) u120 120)⟩,⟨Z2224,Z7567,Z2224,Z2224⟩,Z3373⟩,⟨⟨(R u65 Z431 65),(R (R (R Z5050 u15 15) u79 79) u127 127),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1479,Z6791,Z1479,Z1479⟩,⟨(R u128 (R u112 Z2490 112) 128),Z7835,(R u128 (R u112 Z2490 112) 128),(R u128 (R u112 Z2490 112) 128)⟩,Z3713⟩,⟨⟨(R u65 Z849 65),(R (R (R Z5784 u106 106) u120 120) u126 126),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1813,Z7070,Z1813,Z1813⟩,(R u53 Z2735 53),(R (R Z4058 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z4386,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨Z1120,Z6298,Z1120,Z1120⟩,⟨Z2021,(R Z7339 u46 46),Z2021,Z2021⟩,(R u124 (R u121 Z2976 121) 124)⟩,⟨⟨(R Z280 u78 78),(R (R Z4970 u15 15) u79 79),(R Z280 u78 78),(R Z280 u78 78)⟩,⟨(R u121 Z1279 121),(R Z6658 u46 46),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R (R Z2268 u48 48) u60 60),(R Z7663 u46 46),(R (R Z2268 u48 48) u60 60),(R (R Z2268 u48 48) u60 60)⟩,Z3488⟩,⟨⟨(R u91 Z535 91),(R (R Z5189 u120 120) u127 127),(R u91 Z535 91),(R u91 Z535 91)⟩,⟨(R u32 Z1562 32),(R Z6852 u46 46),(R u32 Z1562 32),(R u32 Z1562 32)⟩,(R u121 (R u117 Z2550 117) 121),Z3775⟩,⟨⟨Z914,Z5974,Z914,Z914⟩,⟨(R u68 Z1848 68),(R Z7108 u30 30),(R u68 Z1848 68),(R u68 Z1848 68)⟩,(R u53 Z2754 53),(R (R Z4088 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u4 Z146 4),(R (R Z4588 u106 106) u127 127),(R u4 Z146 4),(R u4 Z146 4)⟩,⟨Z1151,Z6374,Z1151,Z1151⟩,⟨(R u112 Z2061 112),(R Z7419 u46 46),(R u112 Z2061 112),(R u112 Z2061 112)⟩,(R u57 (R u53 Z3122 53) 57)⟩,⟨⟨(R u4 Z335 4),(R (R (R Z5002 u15 15) u79 79) u106 106),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1338,Z6725,Z1338,Z1338⟩,⟨Z2325,(R Z7743 u30 30),Z2325,Z2325⟩,Z3566⟩,⟨⟨(R u68 Z581 68),(R Z5376 u106 106),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R u1 Z1674 1),Z6940,(R u1 Z1674 1),(R u1 Z1674 1)⟩,Z2623,Z3827⟩,⟨⟨(R u4 Z980 4),Z6042,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u117 Z1900 117),Z7137,(R u117 Z1900 117),(R u117 Z1900 117)⟩,(R u53 Z2808 53),(R (R (R Z4114 u15 15) u79 79) u126 126)⟩⟩,⟨⟨⟨(R u68 Z169 68),(R (R Z4912 u15 15) u79 79),(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1177,Z6462,Z1177,Z1177⟩,⟨(R Z2131 u106 106),(R Z7451 u30 30),(R Z2131 u106 106),(R Z2131 u106 106)⟩,(R Z3235 u64 64)⟩,⟨⟨(R u68 Z373 68),(R (R Z5023 u15 15) u79 79),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1394,Z6761,Z1394,Z1394⟩,⟨Z2413,(R Z7783 u46 46),Z2413,Z2413⟩,Z3619⟩,⟨⟨(R (R Z649 u78 78) u79 79),Z5719,(R (R Z649 u78 78) u79 79),(R (R Z649 u78 78) u79 79)⟩,⟨(R Z1760 u106 106),Z7028,(R Z1760 u106 106),(R Z1760 u106 106)⟩,Z2678,Z3878⟩,⟨⟨Z1023,Z6134,Z1023,Z1023⟩,⟨Z1957,(R Z7205 u30 30),Z1957,Z1957⟩,(R Z2881 u64 64),Z4171⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4273 u106 106),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z1102 u30 30),Z6238,(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨Z1986,Z7295,Z1986,Z1986⟩,(R u121 Z2942 121)⟩,⟨⟨Z225,(R (R Z4941 u15 15) u79 79),Z225,Z225⟩,⟨(R (R Z1234 u96 96) u120 120),(R Z6588 u46 46),(R (R Z1234 u96 96) u120 120),(R (R Z1234 u96 96) u120 120)⟩,⟨Z2233,(R Z7601 u46 46),Z2233,Z2233⟩,Z3385⟩,⟨⟨(R u14 Z459 14),(R Z5063 u106 106),(R u14 Z459 14),(R u14 Z459 14)⟩,⟨Z1496,Z6816,Z1496,Z1496⟩,(R u128 (R u112 Z2494 112) 128),Z3729⟩,⟨⟨Z879,(R Z5806 u127 127),Z879,Z879⟩,⟨Z1817,Z7074,Z1817,Z1817⟩,(R u117 Z2740 117),(R (R Z4075 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R Z4499 u120 120),(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨Z1124,Z6318,Z1124,Z1124⟩,⟨Z2025,(R Z7357 u30 30),Z2025,Z2025⟩,(R u57 Z3013 57)⟩,⟨⟨(R Z303 u15 15),(R (R (R Z4975 u15 15) u79 79) u120 120),(R Z303 u15 15),(R Z303 u15 15)⟩,⟨(R Z1311 u30 30),(R Z6674 u46 46),(R Z1311 u30 30),(R Z1311 u30 30)⟩,⟨(R u124 Z2278 124),(R Z7682 u46 46),(R u124 Z2278 124),(R u124 Z2278 124)⟩,Z3500⟩,⟨⟨(R u4 Z551 4),(R Z5267 u127 127),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R (R (R Z1603 u79 79) u96 96) u127 127),(R Z6874 u46 46),(R (R (R Z1603 u79 79) u96 96) u127 127),(R (R (R Z1603 u79 79) u96 96) u127 127)⟩,Z2581,Z3782⟩,⟨⟨(R Z941 u27 27),(R Z5990 u30 30),(R Z941 u27 27),(R Z941 u27 27)⟩,⟨(R u68 Z1857 68),Z7119,(R u68 Z1857 68),(R u68 Z1857 68)⟩,(R u53 Z2758 53),(R (R Z4092 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u4 Z153 4),Z4674,(R u4 Z153 4),(R u4 Z153 4)⟩,⟨Z1160,Z6394,Z1160,Z1160⟩,⟨(R Z2079 u120 120),(R Z7430 u46 46),(R Z2079 u120 120),(R Z2079 u120 120)⟩,(R (R Z3179 u46 46) u64 64)⟩,⟨⟨(R u4 Z345 4),(R (R Z5007 u15 15) u79 79),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨(R u91 Z1370 91),Z6734,(R u91 Z1370 91),(R u91 Z1370 91)⟩,⟨Z2334,(R (R Z7750 u30 30) u46 46),Z2334,Z2334⟩,Z3585⟩,⟨⟨(R u68 Z589 68),(R Z5407 u127 127),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R u65 Z1698 65),(R Z6967 u46 46),(R u65 Z1698 65),(R u65 Z1698 65)⟩,Z2645,Z3833⟩,⟨⟨(R u4 Z987 4),Z6078,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u117 Z1909 117),(R Z7159 u46 46),(R u117 Z1909 117),(R u117 Z1909 117)⟩,(R u53 Z2818 53),(R (R (R Z4118 u15 15) u79 79) u127 127)⟩⟩,⟨⟨⟨(R u68 Z173 68),(R (R (R Z4919 u15 15) u79 79) u126 126),(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1181,(R Z6480 u46 46),Z1181,Z1181⟩,⟨(R Z2157 u46 46),(R Z7470 u46 46),(R Z2157 u46 46),(R Z2157 u46 46)⟩,Z3323⟩,⟨⟨Z387,(R (R (R Z5028 u15 15) u79 79) u127 127),Z387,Z387⟩,⟨(R u124 (R u91 Z1424 91) 124),Z6773,(R u124 (R u91 Z1424 91) 124),(R u124 (R u91 Z1424 91) 124)⟩,⟨(R (R Z2425 u15 15) u48 48),Z7803,(R (R Z2425 u15 15) u48 48),(R (R Z2425 u15 15) u48 48)⟩,Z3637⟩,⟨⟨(R u14 Z663 14),Z5738,(R u14 Z663 14),(R u14 Z663 14)⟩,⟨(R Z1764 u106 106),Z7042,(R Z1764 u106 106),(R Z1764 u106 106)⟩,(R u124 Z2694 124),Z3882⟩,⟨⟨(R u53 Z1039 53),Z6150,(R u53 Z1039 53),(R u53 Z1039 53)⟩,⟨Z1963,Z7235,Z1963,Z1963⟩,(R u57 Z2917 57),(R Z4186 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z4298 u120 120),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1108,Z6262,Z1108,Z1108⟩,⟨Z2007,Z7302,Z2007,Z2007⟩,Z2946⟩,⟨⟨(R u14 Z243 14),(R (R Z4946 u15 15) u79 79),(R u14 Z243 14),(R u14 Z243 14)⟩,⟨(R u57 Z1245 57),(R Z6614 u46 46),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R Z2240 u123 123),(R Z7645 u30 30),(R Z2240 u123 123),(R Z2240 u123 123)⟩,Z3424⟩,⟨⟨(R (R Z491 u78 78) u106 106),(R Z5134 u120 120),(R (R Z491 u78 78) u106 106),(R (R Z491 u78 78) u106 106)⟩,⟨(R (R Z1548 u96 96) u126 126),(R Z6835 u46 46),(R (R Z1548 u96 96) u126 126),(R (R Z1548 u96 96) u126 126)⟩,(R u112 Z2498 112),Z3737⟩,⟨⟨Z888,(R Z5856 u127 127),Z888,Z888⟩,⟨(R u4 Z1827 4),Z7079,(R u4 Z1827 4),(R u4 Z1827 4)⟩,(R u117 Z2744 117),(R (R Z4079 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R Z4566 u106 106),(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1128,(R Z6334 u46 46),Z1128,Z1128⟩,⟨Z2029,(R Z7379 u46 46),Z2029,Z2029⟩,(R u124 Z3092 124)⟩,⟨⟨Z317,(R (R (R Z4992 u15 15) u79 79) u106 106),Z317,Z317⟩,⟨Z1320,(R Z6692 u46 46),Z1320,Z1320⟩,⟨Z2310,(R Z7701 u46 46),Z2310,Z2310⟩,Z3527⟩,⟨⟨(R u4 Z560 4),(R Z5291 u127 127),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R u32 Z1623 32),Z6894,(R u32 Z1623 32),(R u32 Z1623 32)⟩,Z2599,Z3789⟩,⟨⟨Z956,Z6010,Z956,Z956⟩,⟨(R u68 Z1863 68),Z7126,(R u68 Z1863 68),(R u68 Z1863 68)⟩,(R u53 Z2762 53),(R (R Z4102 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u68 Z161 68),(R Z4694 u120 120),(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z1164,Z6422,Z1164,Z1164⟩,⟨(R u57 Z2091 57),(R Z7440 u46 46),(R u57 Z2091 57),(R u57 Z2091 57)⟩,(R (R Z3183 u30 30) u46 46)⟩,⟨⟨(R u4 Z352 4),(R (R (R Z5012 u15 15) u79 79) u106 106),(R u4 Z352 4),(R u4 Z352 4)⟩,⟨(R u91 Z1379 91),Z6740,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2344,(R Z7756 u30 30),Z2344,Z2344⟩,Z3593⟩,⟨⟨Z599,(R Z5557 u126 126),Z599,Z599⟩,⟨Z1712,(R Z6978 u46 46),Z1712,Z1712⟩,(R Z2660 u123 123),Z3861⟩,⟨⟨(R u68 Z1002 68),Z6090,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u117 Z1917 117),(R Z7167 u46 46),(R u117 Z1917 117),(R u117 Z1917 117)⟩,(R u53 Z2822 53),Z4126⟩⟩,⟨⟨⟨(R u1 Z180 1),(R (R Z4925 u15 15) u79 79),(R u1 Z180 1),(R u1 Z180 1)⟩,⟨(R u32 Z1191 32),Z6506,(R u32 Z1191 32),(R u32 Z1191 32)⟩,⟨(R Z2162 u46 46),(R Z7484 u46 46),(R Z2162 u46 46),(R Z2162 u46 46)⟩,Z3339⟩,⟨⟨(R u65 Z415 65),(R (R (R Z5034 u15 15) u79 79) u126 126),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u124 Z1436 124),Z6777,(R u124 Z1436 124),(R u124 Z1436 124)⟩,⟨Z2438,Z7810,Z2438,Z2438⟩,Z3649⟩,⟨⟨(R (R (R u14 Z678 14) u30 30) u46 46),(R (R Z5748 u120 120) u126 126),(R (R (R u14 Z678 14) u30 30) u46 46),(R (R (R u14 Z678 14) u30 30) u46 46)⟩,⟨Z1788,Z7056,Z1788,Z1788⟩,(R u53 Z2721 53),Z3886⟩,⟨⟨(R u117 Z1059 117),Z6162,(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨Z1970,(R Z7252 u30 30),Z1970,Z1970⟩,(R u57 Z2922 57),Z4198⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p23454 ok23454)
