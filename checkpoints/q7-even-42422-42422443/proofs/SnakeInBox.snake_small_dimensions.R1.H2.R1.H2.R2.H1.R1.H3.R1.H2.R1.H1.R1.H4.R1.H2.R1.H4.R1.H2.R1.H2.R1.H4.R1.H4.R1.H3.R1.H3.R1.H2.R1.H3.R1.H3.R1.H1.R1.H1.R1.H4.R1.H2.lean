import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H4_R1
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
private def s23476 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 837768495663366196) (lf 90117) (lf 90117)) (node (lf 1532075) (lf 16643981390) (lf 1532075) (lf 1532075)) (node (lf 8117540287063797563540) (lf 675618011578810382) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 2023603)) (node (node (lf 1812045835) (lf 119855693643854) (lf 1812045835) (lf 1812045835)) (node (lf 1482805) (lf 9150566961834990714964) (lf 1482805) (lf 1482805)) (node (lf 122610379350171) (lf 855768595756744730) (lf 122610379350171) (lf 122610379350171)) (lf 14020088513050675347548)) (node (node (lf 117110136316053) (lf 8412553061706957799468) (lf 117110136316053) (lf 117110136316053)) (node (lf 1423205656064065580) (lf 15234859020) (lf 1423205656064065580) (lf 1423205656064065580)) (node (lf 9003074085041039229092) (lf 114361557975096) (lf 9003074085041039229092) (lf 9003074085041039229092)) (lf 3408183)) (node (node (lf 6375858191) (lf 8855392017465150701620) (lf 6375858191) (lf 6375858191)) (node (lf 15638077641) (lf 1022418281623388198) (lf 15638077641) (lf 15638077641)) (lf 2056431) (lf 3260777))) (node (node (node (lf 1597575) (lf 1080962874132037637) (lf 1597575) (lf 1597575)) (node (lf 1062946280693907620) (lf 138552827412566) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 12617996333166656798742) (lf 9529950222) (lf 12617996333166656798742) (lf 12617996333166656798742)) (lf 7852564565)) (node (node (lf 9731940491) (lf 1135023662652096517) (lf 9731940491) (lf 9731940491)) (node (lf 828761849185206420) (lf 8855419057754612645974) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 16980353243) (lf 11140382752) (lf 16980353243) (lf 16980353243)) (lf 140203773386943)) (node (node (lf 3825410069) (lf 1080958476085739564) (lf 3825410069) (lf 3825410069)) (node (lf 4765294659) (lf 1022418280415428628) (lf 4765294659) (lf 4765294659)) (node (lf 9076843046387410583718) (lf 120959433146436) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3547567)) (node (node (lf 88255274414891845003001860) (lf 9298185932829023305780) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 62127843434513) (lf 15235219512) (lf 62127843434513) (lf 62127843434513)) (lf 16980517101) (lf 3408249))) (node (node (node (lf 122887) (lf 638981) (lf 122887) (lf 122887)) (node (lf 855780697633505422) (lf 138554572243056) (lf 855780697633505422) (lf 855780697633505422)) (node (lf 9076770979996205891734) (lf 96766955749396) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 17114783975)) (node (node (lf 3288604689) (lf 1035953267547095140) (lf 3288604689) (lf 3288604689)) (node (lf 8120639541) (lf 9371972930014716657754) (lf 8120639541) (lf 8120639541)) (node (lf 14967070935) (lf 8560081973902582349860) (lf 14967070935) (lf 14967070935)) (lf 3293449)) (node (node (lf 14698111115) (lf 9298140892434703007788) (lf 14698111115) (lf 14698111115)) (node (lf 1026930679425286276) (lf 1044959918186889238) (lf 1026930679425286276) (lf 1026930679425286276)) (lf 132506789404873) (lf 3424597)) (node (node (lf 15503515811) (lf 136351925076026) (lf 15503515811) (lf 15503515811)) (node (lf 6107586579) (lf 1022435876628267088) (lf 6107586579) (lf 6107586579)) (lf 1958119) (lf 3506559))) (node (node (node (lf 1187975) (lf 15436128358) (lf 1187975) (lf 1187975)) (node (lf 132503030833321) (lf 1117012562409111630) (lf 132503030833321) (lf 132503030833321)) (node (lf 136903762043033) (lf 90170020102166) (lf 136903762043033) (lf 136903762043033)) (lf 1121531563521933528)) (node (node (lf 14161191059) (lf 1144046255673950320) (lf 14161191059) (lf 14161191059)) (node (lf 94905178124558541550665754) (lf 9298276032309361573990) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1876195) (lf 108862791794726) (lf 1876195) (lf 1876195)) (lf 3195173)) (node (node (lf 6375612443) (lf 9371783757939645825076) (lf 6375612443) (lf 6375612443)) (node (lf 5973286983) (lf 124807857881120) (lf 5973286983) (lf 5973286983)) (lf 893003) (lf 3539291)) (node (node (lf 15637749927) (lf 9298122885732774887482) (lf 15637749927) (lf 15637749927)) (node (lf 51133264076869) (lf 639588115048153100) (lf 51133264076869) (lf 51133264076869)) (lf 1085498367650955440) (lf 981879285692973100)))) (node (node (node (node (lf 155659) (lf 12080021511) (lf 155659) (lf 155659)) (node (lf 1417261) (lf 119860995244116) (lf 1417261) (lf 1417261)) (node (lf 9003002018649834291348) (lf 82472901722126) (lf 9003002018649834291348) (lf 9003002018649834291348)) (lf 1859795)) (node (node (lf 10403029131) (lf 136347495546887) (lf 10403029131) (lf 10403029131)) (node (lf 31339638464533) (lf 8855464092651374805076) (lf 31339638464533) (lf 31339638464533)) (node (lf 9224371956933029675162) (lf 91269800181786) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 1139548161054703836)) (node (node (lf 5838675991) (lf 11543363628) (lf 5838675991) (lf 5838675991)) (node (lf 8523341883) (lf 1022408384407977998) (lf 8523341883) (lf 8523341883)) (node (lf 1892455) (lf 12751192124) (lf 1892455) (lf 1892455)) (lf 3227961)) (node (node (lf 2617548835) (lf 8486466143189543338036) (lf 2617548835) (lf 2617548835)) (node (lf 6107553867) (lf 15235072038) (lf 6107553867) (lf 6107553867)) (lf 1859755) (lf 3285391))) (node (node (node (lf 1335443) (lf 1135006070465789957) (lf 1335443) (lf 1335443)) (node (lf 1062946280693858444) (lf 136354072559706) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 135804653084887) (lf 108861181181966) (lf 135804653084887) (lf 135804653084887)) (lf 16712114405)) (node (node (lf 1171471) (lf 1026938369496236037) (lf 1171471) (lf 1171471)) (node (lf 1098977826827436180) (lf 8486529212276024311894) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 16980353237) (lf 491552) (lf 16980353237) (lf 16980353237)) (lf 1148555359906676926)) (node (node (lf 5973155865) (lf 8855392013067104190508) (lf 5973155865) (lf 5973155865)) (node (lf 14161584323) (lf 1022435872601735188) (lf 14161584323) (lf 14161584323)) (node (lf 66527500755045) (lf 118760544075846) (lf 66527500755045) (lf 66527500755045)) (lf 3342661)) (node (node (lf 99517413531813) (lf 9150666023434607001652) (lf 99517413531813) (lf 99517413531813)) (node (lf 16174948553) (lf 1859644) (lf 16174948553) (lf 16174948553)) (lf 16980484269) (lf 3219847))) (node (node (node (lf 1171591) (lf 14228168788) (lf 1171591) (lf 1171591)) (node (lf 1071961176731336846) (lf 139654889193596) (lf 1071961176731336846) (lf 1071961176731336846)) (node (lf 66526426882133) (lf 114359142055956) (lf 66526426882133) (lf 66526426882133)) (lf 2039929)) (node (node (lf 11879456911) (lf 1080989263955099748) (lf 11879456911) (lf 11879456911)) (node (lf 12416622761) (lf 9150666044325327929434) (lf 12416622761) (lf 12416622761)) (node (lf 139652943790294) (lf 855774093315112996) (lf 139652943790294) (lf 139652943790294)) (lf 3260685)) (node (node (lf 14832328853) (lf 9298194935630231552044) (lf 14832328853) (lf 14832328853)) (node (lf 1630279) (lf 124804904779802) (lf 1630279) (lf 1630279)) (lf 132506789388457) (lf 3490135)) (node (node (lf 3288670247) (lf 963872580610670650) (lf 3288670247) (lf 3288670247)) (node (lf 14295916691) (lf 16846028880) (lf 14295916691) (lf 14295916691)) (lf 13577312605488510992464) (lf 138547525812229))) (node (node (node (lf 1187973) (lf 16107044871) (lf 1187973) (lf 1187973)) (node (lf 16174686377) (lf 1080990361923141710) (lf 16174686377) (lf 16174686377)) (node (lf 136903762026649) (lf 101165136543766) (lf 136903762026649) (lf 136903762026649)) (lf 1121530463204868280)) (node (node (lf 12013756563) (lf 1144050653250650119) (lf 12013756563) (lf 12013756563)) (node (lf 105015911276699) (lf 1022395190134030348) (lf 105015911276699) (lf 105015911276699)) (node (lf 1876069) (lf 127554489745446) (lf 1876069) (lf 1876069)) (lf 3162407)) (node (node (lf 4228128783) (lf 119858847760436) (lf 4228128783) (lf 4228128783)) (node (lf 7047028805) (lf 811040) (lf 7047028805) (lf 7047028805)) (lf 909387) (lf 3514795)) (node (node (lf 12416589993) (lf 9371927876426256826426) (lf 12416589993) (lf 12416589993)) (node (lf 102762974726248130400632900) (lf 936825693675978764) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 811091) (lf 1026915279751708679)))) (node (node (node (node (lf 548899) (lf 954862082686615559) (lf 548899) (lf 548899)) (node (lf 33538393350157) (lf 136353669906516) (lf 33538393350157) (lf 33538393350157)) (node (lf 52232775721031) (lf 855761998686978062) (lf 52232775721031) (lf 52232775721031)) (lf 2007157)) (node (node (lf 11476787339) (lf 1026937269984591877) (lf 11476787339) (lf 11476787339)) (node (lf 93091568007182266614972436) (lf 9150621005030519259220) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 1810525) (lf 104463939911706) (lf 1810525) (lf 1810525)) (lf 1139548161054703836)) (node (node (lf 963853893275631750) (lf 125355869110316) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 2089151) (lf 15234875406) (lf 2089151) (lf 2089151)) (node (lf 13208364209366475784230) (lf 14496235580) (lf 13208364209366475784230) (lf 13208364209366475784230)) (lf 3440955)) (node (node (lf 12013838499) (lf 8412697181293080428596) (lf 12013838499) (lf 12013838499)) (node (lf 52232238784583) (lf 11811971120) (lf 52232238784583) (lf 52232238784583)) (lf 1941613) (lf 3457393))) (node (node (node (lf 106501) (lf 954865384510095418) (lf 106501) (lf 106501)) (node (lf 11879637135) (lf 131956697071716) (lf 11879637135) (lf 11879637135)) (node (lf 122609976631447) (lf 122055320911886) (lf 122609976631447) (lf 122609976631447)) (lf 16980549845)) (node (node (lf 1187857) (lf 1080981567373705302) (lf 1187857) (lf 1187857)) (node (lf 3825524759) (lf 9150621006130030886998) (lf 3825524759) (lf 3825524759)) (node (lf 6376087639) (lf 13288128544) (lf 6376087639) (lf 6376087639)) (lf 3293443)) (node (node (lf 12416393365) (lf 8043744281021662281772) (lf 12416393365) (lf 12416393365)) (node (lf 1613893) (lf 16845537300) (lf 1613893) (lf 1613893)) (node (lf 62129454227497) (lf 127557308317776) (lf 62129454227497) (lf 62129454227497)) (lf 3457359)) (node (node (lf 8412490009117514285188) (lf 9372080995515052818484) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 5839167571) (lf 15235317828) (lf 5839167571) (lf 5839167571)) (lf 7584211023) (lf 3441021))) (node (node (node (lf 204807) (lf 14362386518) (lf 204807) (lf 204807)) (node (lf 11216124826914660876304) (lf 1080980466318344270) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 12691900403601495359512) (lf 693636808134836246) (lf 12691900403601495359512) (lf 12691900403601495359512)) (lf 1693419988130136120)) (node (node (lf 14027202705) (lf 1135032458745249797) (lf 14027202705) (lf 14027202705)) (node (lf 136901614280857) (lf 9372081016405773746266) (lf 136901614280857) (lf 136901614280857)) (node (lf 14832836817) (lf 122056797306916) (lf 14832836817) (lf 14832836817)) (lf 3277077)) (node (node (lf 120956615032972) (lf 9372080991117006307372) (lf 120956615032972) (lf 120956615032972)) (node (lf 98531217821732469624815622) (lf 1022421579353014298) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 9150666052579048063176) (lf 3277145)) (node (node (lf 3825541157) (lf 1135009369000886330) (lf 3825541157) (lf 3825541157)) (node (lf 14698569923) (lf 15235481688) (lf 14698569923) (lf 14698569923)) (lf 132507191877809) (lf 837764097751072812))) (node (node (node (lf 1253521) (lf 16912449541) (lf 1253521) (lf 1253521)) (node (lf 3959857203) (lf 1135043453861691470) (lf 3959857203) (lf 3959857203)) (node (lf 1794139) (lf 104463671476246) (lf 1794139) (lf 1794139)) (lf 1007707)) (node (node (lf 10182836929063844724740) (lf 7896017206044386557996) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 1126004372998013082) (lf 1022407284762116108) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 107598678076771388835266596) (lf 107763951239216) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3457325)) (node (node (lf 4228079639) (lf 136351522422836) (lf 4228079639) (lf 4228079639)) (node (lf 13490512069) (lf 1022413883442593828) (lf 13490512069) (lf 13490512069)) (lf 614443) (lf 3457381)) (node (node (lf 3959791659) (lf 9372026955618059157562) (lf 3959791659) (lf 3959791659)) (node (lf 121510599237843) (lf 90169349013516) (lf 121510599237843) (lf 121510599237843)) (lf 2023669) (lf 1080958476085460999)))) (node (node (node (node (lf 1335429) (lf 1026919677798285319) (lf 1335429) (lf 1335429)) (node (lf 97318390292621) (lf 125358687682646) (lf 97318390292621) (lf 97318390292621)) (node (lf 52232641372183) (lf 90169483231246) (lf 52232641372183) (lf 52232641372183)) (lf 8121131061)) (node (node (lf 1155085) (lf 1080980467727859796) (lf 1155085) (lf 1155085)) (node (lf 101716973625493) (lf 9372026969911710318676) (lf 101716973625493) (lf 101716973625493)) (node (lf 14832853205) (lf 122056126218266) (lf 14832853205) (lf 14832853205)) (lf 1720444884831944766)) (node (node (lf 2214797335) (lf 138550008840236) (lf 2214797335) (lf 2214797335)) (node (lf 1556656) (lf 1022407285298987028) (lf 1556656) (lf 1556656)) (node (lf 135805189808295) (lf 120959030493246) (lf 135805189808295) (lf 135805189808295)) (lf 3178813)) (node (node (lf 1351717) (lf 9371927873127721943092) (lf 1351717) (lf 1351717)) (node (lf 100949364644900102929465358) (lf 882806688678707256) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 8389501029) (lf 3424627))) (node (node (node (lf 1155205) (lf 1035930177937129530) (lf 1155205) (lf 1155205)) (node (lf 12819194023) (lf 131956831289446) (lf 12819194023) (lf 12819194023)) (node (lf 135804116066455) (lf 972858889278324756) (lf 135804116066455) (lf 135804116066455)) (lf 16443416757)) (node (node (lf 5435957263) (lf 1144031962022789206) (lf 5435957263) (lf 5435957263)) (node (lf 1396149973103820822) (lf 9298276023513268551766) (lf 1396149973103820822) (lf 1396149973103820822)) (node (lf 69825364418639) (lf 14898937888) (lf 69825364418639) (lf 69825364418639)) (lf 3178761)) (node (node (lf 6107389979) (lf 9371909854331165917228) (lf 6107389979) (lf 6107389979)) (node (lf 125907571876035) (lf 1022408384944848918) (lf 125907571876035) (lf 125907571876035)) (node (lf 108807751456828358694338600) (lf 122060555403356) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (lf 3260753)) (node (node (lf 1368103) (lf 119859250413626) (lf 1368103) (lf 1368103)) (node (lf 6107619411) (lf 1022439174492110918) (lf 6107619411) (lf 6107619411)) (lf 16175194343) (lf 3383707))) (node (node (node (lf 598033) (lf 14630838362) (lf 598033) (lf 598033)) (node (lf 1450153) (lf 1117010363385823310) (lf 1450153) (lf 1450153)) (node (lf 14564384969) (lf 855766396733489174) (lf 14564384969) (lf 14564384969)) (lf 136905775325369)) (node (node (lf 5570224147) (lf 1144039658738401380) (lf 5570224147) (lf 5570224147)) (node (lf 1531963) (lf 9298276031209849946212) (lf 1531963) (lf 1531963)) (node (lf 14899937488) (lf 96768163708966) (lf 14899937488) (lf 14899937488)) (lf 3178785)) (node (node (lf 14765162636) (lf 8043618184630142189620) (lf 14765162636) (lf 14765162636)) (node (lf 1035945575462789254) (lf 124805710135328) (lf 1035945575462789254) (lf 1035945575462789254)) (lf 9150666052579047833768) (lf 3391835)) (node (node (lf 7046897705) (lf 9150539925943575281722) (lf 7046897705) (lf 7046897705)) (node (lf 51133264076883) (lf 1044959923018727518) (lf 51133264076883) (lf 51133264076883)) (lf 1085498367919587536) (lf 94567060324396))) (node (node (node (lf 1646745) (lf 17046741118) (lf 1646745) (lf 1646745)) (node (lf 12148170899) (lf 9298122900026426048596) (lf 12148170899) (lf 12148170899)) (node (lf 104576584825608357357961242) (lf 118757322850326) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 2056411)) (node (node (lf 12147925139) (lf 9297969755648862617644) (lf 12147925139) (lf 12147925139)) (node (lf 68723570860085) (lf 1022421578413490188) (lf 68723570860085) (lf 68723570860085)) (node (lf 134705812644005) (lf 120958090969136) (lf 134705812644005) (lf 134705812644005)) (lf 3375413)) (node (node (lf 6375858203) (lf 1080962874132250676) (lf 6375858203) (lf 6375858203)) (node (lf 14027399365) (lf 1044959919126413348) (lf 14027399365) (lf 14027399365)) (lf 2056429) (lf 3457383)) (node (node (lf 11611234467) (lf 14362001486) (lf 11611234467) (lf 11611234467)) (node (lf 119311307415701) (lf 104463000387596) (lf 119311307415701) (lf 119311307415701)) (lf 2007219) (lf 1135001672419213317))))) (node (node (node (node (node (lf 90119) (lf 837768490630152199) (lf 90119) (lf 90119)) (node (lf 1400971) (lf 16912449614) (lf 1400971) (lf 1400971)) (node (lf 9003002018649834406036) (lf 7010438366023221690382) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 2056419)) (node (node (lf 2885787659) (lf 125353251864654) (lf 2885787659) (lf 2885787659)) (node (lf 31339638579237) (lf 9298140914424935563348) (lf 31339638579237) (lf 31339638579237)) (node (lf 122610245066907) (lf 999883785980084250) (lf 122610245066907) (lf 122610245066907)) (lf 14020088513050675347516)) (node (node (lf 14295670933) (lf 8855274919476792344620) (lf 14295670933) (lf 14295670933)) (node (lf 1564735) (lf 1022399588314824718) (lf 1564735) (lf 1564735)) (node (lf 8707908163813707907236) (lf 118759604551736) (lf 8707908163813707907236) (lf 8707908163813707907236)) (lf 3424567)) (node (node (lf 10551960982613844508694) (lf 9298113875234985246772) (lf 10551960982613844508694) (lf 10551960982613844508694)) (node (lf 15638143177) (lf 1022425978204897318) (lf 15638143177) (lf 15638143177)) (lf 1958091) (lf 3309929))) (node (node (node (lf 1204363) (lf 1080962875541815348) (lf 1204363) (lf 1204363)) (node (lf 8707655931444491223180) (lf 139652339056726) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 12617996332616565440534) (lf 8191210130727875624974) (lf 12617996332616565440534) (lf 12617996332616565440534)) (lf 7852564533)) (node (node (lf 11610988683) (lf 1135023663256404052) (lf 11610988683) (lf 11610988683)) (node (lf 1098979476296319140) (lf 9150566962934502342742) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 16980353237) (lf 11811553312) (lf 16980353237) (lf 16980353237)) (lf 1148555360443678942)) (node (node (lf 5972893717) (lf 7896161321232462676012) (lf 5972893717) (lf 5972893717)) (node (lf 5570601027) (lf 124804502355988) (lf 5570601027) (lf 5570601027)) (node (lf 9076870067985174806694) (lf 122058944790596) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3195205)) (node (node (lf 99517413499043) (lf 9371972909123995729972) (lf 99517413499043) (lf 99517413499043)) (node (lf 1513254010252492816) (lf 16845832248) (lf 1513254010252492816) (lf 1513254010252492816)) (lf 16175177901) (lf 3424633))) (node (node (node (lf 188423) (lf 1089614) (lf 188423) (lf 188423)) (node (lf 1071961176731369638) (lf 139654083887216) (lf 1071961176731369638) (lf 1071961176731369638)) (node (lf 9076798002144061472918) (lf 101165002326036) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 17114783959)) (node (node (lf 5436088337) (lf 1035953267681312868) (lf 5436088337) (lf 5436088337)) (node (lf 8120639529) (lf 8855473103149164445786) (lf 8120639529) (lf 8120639529)) (node (lf 17114587355) (lf 96768029491236) (lf 17114587355) (lf 17114587355)) (lf 3326217)) (node (node (lf 14698373275) (lf 9371927868729675431980) (lf 14698373275) (lf 14698373275)) (node (lf 8412670170696942895236) (lf 10067140630) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 132506789404841) (lf 3408215)) (node (node (lf 1035920284480454790) (lf 138550948364346) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 14430150867) (lf 1044959922079203408) (lf 14430150867) (lf 14430150867)) (lf 2089199) (lf 3539327))) (node (node (node (lf 1253511) (lf 15436144742) (lf 1253511) (lf 1253511)) (node (lf 11879686289) (lf 1135026961187029070) (lf 11879686289) (lf 11879686289)) (node (lf 14564368585) (lf 91269531746326) (lf 14564368585) (lf 14564368585)) (lf 1121531563521933496)) (node (node (lf 10403111059) (lf 1144046255808168048) (lf 10403111059) (lf 10403111059)) (node (lf 94905178124558541550600218) (lf 9298276037806919712880) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1892579) (lf 118758396592166) (lf 1892579) (lf 1892579)) (lf 3227941)) (node (node (lf 2214780943) (lf 12080234548) (lf 2214780943) (lf 2214780943)) (node (lf 7047028807) (lf 124808529051680) (lf 7047028807) (lf 7047028807)) (lf 892971) (lf 3244381)) (node (node (lf 11879653541) (lf 8855419042361449857082) (lf 11879653541) (lf 11879653541)) (node (lf 51133264076821) (lf 7674485122781442850828) (lf 51133264076821) (lf 51133264076821)) (lf 1085497268139327664) (lf 981879285827190828)))) (node (node (node (node (lf 286731) (lf 12080701492) (lf 286731) (lf 286731)) (node (lf 33538124898341) (lf 125358553464916) (lf 33538124898341) (lf 33538124898341)) (node (lf 1761367) (lf 693632410088325134) (lf 1761367) (lf 1761367)) (lf 1859763)) (node (node (lf 11476770955) (lf 138546787237893) (lf 11476770955) (lf 11476770955)) (node (lf 33538661720085) (lf 9150611997831264501844) (lf 33538661720085) (lf 33538661720085)) (node (lf 9224371956933029609626) (lf 96767358402586) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 139105000128748)) (node (node (lf 188435) (lf 116559775957036) (lf 188435) (lf 188435)) (node (lf 1040447) (lf 1022413881966198798) (lf 1040447) (lf 1040447)) (node (lf 57731273252903) (lf 13153894460) (lf 57731273252903) (lf 57731273252903)) (lf 3277113)) (node (node (lf 2885984291) (lf 8855401024664405458996) (lf 2885984291) (lf 2885984291)) (node (lf 14698504387) (lf 16845684774) (lf 14698504387) (lf 14698504387)) (lf 2056363) (lf 3375473))) (node (node (node (lf 1597587) (lf 12483338298) (lf 1597587) (lf 1597587)) (node (lf 12819243179) (lf 138553095848026) (lf 12819243179) (lf 12819243179)) (node (lf 122610110881943) (lf 114358739402766) (lf 122610110881943) (lf 122610110881943)) (lf 16712114389)) (node (node (lf 5301739535) (lf 1026938369496236039) (lf 5301739535) (lf 5301739535)) (node (lf 1098979476296204436) (lf 9298185951520720978006) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 1826911) (lf 999903577189629984) (lf 1826911) (lf 1826911)) (lf 3162371)) (node (node (lf 10268893333) (lf 9150539918246993887276) (lf 10268893333) (lf 10268893333)) (node (lf 13624729795) (lf 1022439171136667668) (lf 13624729795) (lf 13624729795)) (node (lf 66528037642343) (lf 120959567364166) (lf 66528037642343) (lf 66528037642343)) (lf 3162439)) (node (node (lf 125905692598437) (lf 9298239976024551850036) (lf 125905692598437) (lf 125905692598437)) (node (lf 16174948497) (lf 2056252) (lf 16174948497) (lf 16174948497)) (lf 1135039063399366828) (lf 3375485))) (node (node (node (lf 1237127) (lf 14227767303) (lf 1237127) (lf 1237127)) (node (lf 1071961176328683662) (lf 963886874261880910) (lf 1071961176328683662) (lf 1071961176328683662)) (node (lf 66526426865737) (lf 118757188632596) (lf 66526426865737) (lf 66526426865737)) (lf 66527500640313)) (node (node (lf 14026940559) (lf 1117018060839911524) (lf 14026940559) (lf 14026940559)) (node (lf 12416622745) (lf 9298239996915272777818) (lf 12416622745) (lf 12416622745)) (node (lf 14967087321) (lf 11006345252) (lf 14967087321) (lf 14967087321)) (lf 3326221)) (node (node (lf 14832328845) (lf 9298239971626505338924) (lf 14832328845) (lf 14832328845)) (node (lf 56630151028807) (lf 1022408385213284378) (lf 56630151028807) (lf 56630151028807)) (lf 136904835899593) (lf 3539287)) (node (node (lf 3825541159) (lf 981886979388588090) (lf 3825541159) (lf 3825541159)) (node (lf 14698602707) (lf 1022439175700070488) (lf 14698602707) (lf 14698602707)) (lf 13577312605488510992432) (lf 810742494416699399))) (node (node (node (lf 1253509) (lf 16643981317) (lf 1253509) (lf 1253509)) (node (lf 16174686353) (lf 1135033558256894030) (lf 16174686353) (lf 16174686353)) (node (lf 16711885001) (lf 990874387568099350) (lf 16711885001) (lf 16711885001)) (lf 2056315)) (node (node (lf 14161240211) (lf 1144052852273938437) (lf 14161240211) (lf 14161240211)) (node (lf 105015911211163) (lf 1022399588180606988) (lf 105015911211163) (lf 105015911211163)) (node (lf 57731139018789) (lf 8560118009296671146032) (lf 57731139018789) (lf 57731139018789)) (lf 3227943)) (node (node (lf 6375612431) (lf 125356405981236) (lf 6375612431) (lf 6375612431)) (node (lf 5973352521) (lf 1859616) (lf 5973352521) (lf 5973352521)) (lf 909355) (lf 3375461)) (node (node (lf 15637815465) (lf 8855464078357723643962) (lf 15637815465) (lf 15637815465)) (node (lf 102762974726248130400632852) (lf 9395503116) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 811059) (lf 1026915282100977708)))) (node (node (node (node (lf 77978150488493595035746308) (lf 981883683739484212) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 33538124849165) (lf 138552693194836) (lf 33538124849165) (lf 33538124849165)) (node (lf 52232775720983) (lf 936826793187606542) (lf 52232775720983) (lf 52232775720983)) (lf 8389599349)) (node (node (lf 13624270987) (lf 1026937272199315540) (lf 13624270987) (lf 13624270987)) (node (lf 101716973740197) (lf 9298194957620464107604) (lf 101716973740197) (lf 101716973740197)) (node (lf 68725718605909) (lf 114359544709146) (lf 68725718605909) (lf 68725718605909)) (lf 2089087)) (node (node (lf 117657945956486) (lf 126455380754476) (lf 117657945956486) (lf 117657945956486)) (node (lf 17114325179) (lf 16845488142) (lf 17114325179) (lf 17114325179)) (node (lf 131407277777095) (lf 14764703804) (lf 131407277777095) (lf 131407277777095)) (lf 3473723)) (node (node (lf 11476983971) (lf 8855419039062914973748) (lf 11476983971) (lf 11476983971)) (node (lf 44535523106831) (lf 15235153968) (lf 44535523106831) (lf 44535523106831)) (lf 7584194661) (lf 3482023))) (node (node (node (lf 172037) (lf 963872583764852794) (lf 172037) (lf 172037)) (node (lf 12819243151) (lf 136354743648356) (lf 12819243151) (lf 12819243151)) (node (lf 118211661586583) (lf 127552879132686) (lf 118211661586583) (lf 118211661586583)) (lf 16980549813)) (node (node (lf 1140973581) (lf 1117010364258517078) (lf 1140973581) (lf 1140973581)) (node (lf 3422871575) (lf 9298194958719975735382) (lf 3422871575) (lf 3422871575)) (node (lf 69825364451407) (lf 13959299104) (lf 69825364451407) (lf 69825364451407)) (lf 3416479)) (node (node (lf 14563877013) (lf 8412679162496524402732) (lf 14563877013) (lf 14563877013)) (node (lf 11953868501719538221060) (lf 1022401787874983958) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 66528037642313) (lf 120960775323736) (lf 66528037642313) (lf 66528037642313)) (lf 3490127)) (node (node (lf 8412526037914533249156) (lf 12482887738) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 6107603027) (lf 16845930564) (lf 6107603027) (lf 6107603027)) (lf 8523735143) (lf 3473789))) (node (node (node (lf 335879) (lf 14362001415) (lf 335879) (lf 335879)) (node (lf 1450157) (lf 1135023662652096590) (lf 1450157) (lf 1450157)) (node (lf 12691900403601361141784) (lf 7010456384819777716246) (lf 12691900403601361141784) (lf 12691900403601361141784)) (lf 1693419987324829752)) (node (node (lf 936845489248256140) (lf 1135032459349426276) (lf 936845489248256140) (lf 936845489248256140)) (node (lf 16711622825) (lf 9150621013826612281444) (lf 16711622825) (lf 16711622825)) (node (lf 122060556402896) (lf 127554355527716) (lf 122060556402896) (lf 122060556402896)) (lf 3293461)) (node (node (lf 14765211796) (lf 102266661453876) (lf 14765211796) (lf 14765211796)) (node (lf 963880284776317062) (lf 1044959918455324698) (lf 963880284776317062) (lf 963880284776317062)) (lf 9150666052579048063144) (lf 3293529)) (node (node (lf 7046766629) (lf 7896161328929044070458) (lf 7046766629) (lf 7046766629)) (node (lf 14698569875) (lf 16846094424) (lf 14698569875) (lf 14698569875)) (lf 132507057856721) (lf 11543814188))) (node (node (node (lf 1384593) (lf 16912523388) (lf 1384593) (lf 1384593)) (node (lf 483379) (lf 1144052852273938510) (lf 483379) (lf 483379)) (node (lf 52233044189267) (lf 107762206408726) (lf 52233044189267) (lf 52233044189267)) (lf 1007675)) (node (node (lf 10182981044251920580612) (lf 8043591158634331406380) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 1126002723126591642) (lf 1022408384273760268) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 130307766132933) (lf 108863462883376) (lf 130307766132933) (lf 130307766132933)) (lf 3211569)) (node (node (lf 6375563287) (lf 138550545711156) (lf 6375563287) (lf 6375563287)) (node (lf 14027399367) (lf 1022418281489170468) (lf 14027399367) (lf 14027399367)) (lf 109412288176133264657432618) (lf 3359079)) (node (node (lf 3959775267) (lf 9298276008120105762874) (lf 3959775267) (lf 3959775267)) (node (lf 119311307530437) (lf 96766418878476) (lf 119311307530437) (lf 119311307530437)) (lf 2056437) (lf 1080958477629521964)))) (node (node (node (node (lf 1138823) (lf 1026919680147488820) (lf 1138823) (lf 1138823)) (node (lf 97318390243469) (lf 126458199326806) (lf 97318390243469) (lf 97318390243469)) (node (lf 12617996333166656897094) (lf 91268994875406) (lf 12617996333166656897094) (lf 12617996333166656897094)) (lf 8389566565)) (node (node (lf 9887652990688889487364) (lf 1117009264746889300) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 134702591025317) (lf 9298276022413756923988) (lf 134702591025317) (lf 134702591025317)) (node (lf 16980353243) (lf 127553684439066) (lf 16980353243) (lf 16980353243)) (lf 14093884496544365527102)) (node (node (lf 3825410071) (lf 139649520484396) (lf 3825410071) (lf 3825410071)) (node (lf 12752191664) (lf 1130493676355878932) (lf 12752191664) (lf 12752191664)) (node (lf 9076870068535266394310) (lf 122058542137406) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3244349)) (node (node (lf 55528894341157) (lf 8486529193584326639668) (lf 55528894341157) (lf 55528894341157)) (node (lf 100949364644899552838074382) (lf 1022435875017654328) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (lf 7315693613) (lf 3506547))) (node (node (node (lf 1220741) (lf 1080966174210916410) (lf 1220741) (lf 1220741)) (node (lf 12819193999) (lf 136354877866086) (lf 12819193999) (lf 12819193999)) (node (lf 9076798002144061571270) (lf 9932374036) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 17114800375)) (node (node (lf 2214731789) (lf 1026940568519524357) (lf 2214731789) (lf 2214731789)) (node (lf 1396146674166186006) (lf 9372081014206750490710) (lf 1396146674166186006) (lf 1396146674166186006)) (node (lf 6376054863) (lf 15570108448) (lf 6376054863) (lf 6376054863)) (lf 3211529)) (node (node (lf 12550627475) (lf 8412697176895033917484) (lf 12550627475) (lf 12550627475)) (node (lf 125908377182403) (lf 1022425977131155478) (lf 125908377182403) (lf 125908377182403)) (node (lf 132506789404901) (lf 127558113624156) (lf 132506789404901) (lf 132506789404901)) (lf 3342673)) (node (node (lf 10847144904496058220550) (lf 125356808634426) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 5839151171) (lf 1044959921408114758) (lf 5839151171) (lf 5839151171)) (lf 17114734831) (lf 3408255))) (node (node (node (lf 598041) (lf 15301910628) (lf 598041) (lf 598041)) (node (lf 1450129) (lf 1135024762163740750) (lf 1450129) (lf 1450129)) (node (lf 16711885015) (lf 972859988789952534) (lf 16711885015) (lf 16711885015)) (lf 136905641238713)) (node (node (lf 10134659219) (lf 1080990363466727526) (lf 10134659219) (lf 10134659219)) (node (lf 33539064487979) (lf 9372081021903331885156) (lf 33539064487979) (lf 33539064487979)) (node (lf 14765719760) (lf 8560118003799113007142) (lf 14765719760) (lf 14765719760)) (lf 3211553)) (node (node (lf 2214813719) (lf 8412553066105004310580) (lf 2214813719) (lf 2214813719)) (node (lf 1646665) (lf 124806381305888) (lf 1646665) (lf 1646665)) (lf 9150666052578913616040) (lf 3440987)) (node (node (lf 11342766245) (lf 9371900854828492554298) (lf 11342766245) (lf 11342766245)) (node (lf 48933972369477) (lf 14898978910) (lf 48933972369477) (lf 48933972369477)) (lf 1085498367919587504) (lf 954857684640038917))) (node (node (node (lf 1646761) (lf 17046757502) (lf 1646761) (lf 1646761)) (node (lf 12550824099) (lf 9371909876321398472788) (lf 12550824099) (lf 12550824099)) (node (lf 104576584825608357357895706) (lf 120956346138646) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 2056379)) (node (node (lf 14295408787) (lf 9371756731943835041836) (lf 14295408787) (lf 14295408787)) (node (lf 68723570860077) (lf 1022425976460066828) (lf 68723570860077) (lf 68723570860077)) (node (lf 128108474179749) (lf 122057602613296) (lf 128108474179749) (lf 128108474179749)) (lf 3391797)) (node (node (lf 4228046863) (lf 1135006070466002996) (lf 4228046863) (lf 4228046863)) (node (lf 14564270277) (lf 15235055652) (lf 14564270277) (lf 14564270277)) (lf 1941707) (lf 3506535)) (node (node (lf 12550774955) (lf 14630469710) (lf 12550774955) (lf 12550774955)) (node (lf 134704738771093) (lf 114358605185036) (lf 134704738771093) (lf 134704738771093)) (lf 2056439) (lf 1135001672419213319))))) (node (node (node (node (node (lf 155655) (lf 12080021509) (lf 155655) (lf 155655)) (node (lf 12550758563) (lf 17046683726) (lf 12550758563) (lf 12550758563)) (node (lf 9002984002601856041108) (lf 7305586271203111387150) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 2056403)) (node (node (lf 5033271307) (lf 131950321729614) (lf 5033271307) (lf 5033271307)) (node (lf 33538930286629) (lf 9371927890719907987540) (lf 33538930286629) (lf 33538930286629)) (node (lf 122610245001371) (lf 10335027226) (lf 122610245001371) (lf 122610245001371)) (lf 14020088513050675216444)) (node (node (lf 7822230218758660702340) (lf 9150422824656682041388) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 516155) (lf 1022401787338113038) (lf 516155) (lf 516155)) (node (lf 9003056068993060733092) (lf 120958627840056) (lf 9003056068993060733092) (lf 9003056068993060733092)) (lf 3522871)) (node (node (lf 10551960982613441822734) (lf 9371900851529957670964) (lf 10551960982613441822734) (lf 10551960982613441822734)) (node (lf 8560262142083443769540) (lf 1022431475763118118) (lf 8560262142083443769540) (lf 8560262142083443769540)) (lf 1958059) (lf 3359083))) (node (node (node (lf 1335435) (lf 1116991672560844852) (lf 1335435) (lf 1335435)) (node (lf 1062946280693907596) (lf 125358956118106) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 122610110882003) (lf 104463134605326) (lf 122610110882003) (lf 122610110882003)) (lf 7852433461)) (node (node (lf 11611021453) (lf 1144030862511161428) (lf 11611021453) (lf 11611021453)) (node (lf 1098979476296319124) (lf 9298140915524447191126) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 1810645) (lf 972878680487821344) (lf 1810645) (lf 1810645)) (lf 1148555360443678910)) (node (node (lf 3825475609) (lf 8043735273822407524396) (lf 3825475609) (lf 3825475609)) (node (lf 13356277955) (lf 1022425976996937748) (lf 13356277955) (lf 13356277955)) (node (lf 1908841) (lf 127556503011396) (lf 1908841) (lf 1908841)) (lf 3227973)) (node (node (lf 125905692565667) (lf 8855473082258443518004) (lf 125905692565667) (lf 125905692565667)) (node (lf 12396716465226540187664) (lf 127558583386172) (lf 12396716465226540187664) (lf 12396716465226540187664)) (lf 16980484325) (lf 3449251))) (node (node (node (lf 319495) (lf 1105998) (lf 319495) (lf 319495)) (node (lf 1071953479747289230) (lf 138555109113976) (lf 1071953479747289230) (lf 1071953479747289230)) (node (lf 9076798001593970114710) (lf 9932603412) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 16577781975)) (node (node (lf 5436219409) (lf 1080989263820882020) (lf 5436219409) (lf 5436219409)) (node (lf 8120639513) (lf 9150621008329054142554) (lf 8120639513) (lf 8120639513)) (node (lf 17114587351) (lf 8560118002699601379364) (lf 17114587351) (lf 17114587351)) (lf 3195149)) (node (node (lf 981886983751221386) (lf 9298185928430976794668) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 1026937276495052932) (lf 15234940950) (lf 1026937276495052932) (lf 1026937276495052932)) (lf 136904835915977) (lf 3424599)) (node (node (lf 1384489) (lf 139650460008506) (lf 1384489) (lf 1384489)) (node (lf 14698586323) (lf 13959454800) (lf 14698586323) (lf 14698586323)) (lf 1974385) (lf 116557292929029))) (node (node (node (lf 1384583) (lf 16107044869) (lf 1384583) (lf 1384583)) (node (lf 16174686381) (lf 1144034160575987790) (lf 16174686381) (lf 16174686381)) (node (lf 16711885013) (lf 96767089967126) (lf 16711885013) (lf 16711885013)) (lf 1121531563521802424)) (node (node (lf 12013723795) (lf 1135043454465704056) (lf 12013723795) (lf 12013723795)) (node (lf 94905178115550791936065562) (lf 9372081028500401651824) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 1859779) (lf 120957419880486) (lf 1859779) (lf 1859779)) (lf 3260709)) (node (node (lf 4228128791) (lf 116560312827956) (lf 4228128791) (lf 4228128791)) (node (lf 5436416069) (lf 124809065988128) (lf 5436416069) (lf 5436416069)) (lf 909411) (lf 3277149)) (node (node (lf 12416524453) (lf 9150566947541339553850) (lf 12416524453) (lf 12416524453)) (node (lf 48933972254741) (lf 78074720927756) (lf 48933972254741) (lf 48933972254741)) (lf 958547) (lf 1026915279751708677)))) (node (node (node (node (lf 548875) (lf 98964972617780) (lf 548875) (lf 548875)) (node (lf 33538393350181) (lf 126458065109076) (lf 33538393350181) (lf 33538393350181)) (node (lf 48934106587207) (lf 7010456380421731205134) (lf 48934106587207) (lf 48934106587207)) (lf 1728691)) (node (node (lf 13624254603) (lf 963886877416013908) (lf 13624254603) (lf 13624254603)) (node (lf 93091568025198314593337380) (lf 9298185950421209350228) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 9224362949183415074970) (lf 101165404979226) (lf 9224362949183415074970) (lf 9224362949183415074970)) (lf 139105000128732)) (node (node (lf 712727) (lf 117659287601196) (lf 712727) (lf 712727)) (node (lf 1564859) (lf 1022425976594284558) (lf 1564859) (lf 1564859)) (node (lf 13208364209916567371846) (lf 13288128572) (lf 13208364209916567371846) (lf 13208364209916567371846)) (lf 3359035)) (node (node (lf 11208532131) (lf 9298122882434240004148) (lf 11208532131) (lf 11208532131)) (node (lf 14698504331) (lf 124806381404208) (lf 14698504331) (lf 14698504331)) (lf 1663147) (lf 3408241))) (node (node (node (lf 1597603) (lf 12483354682) (lf 1597603) (lf 1597603)) (node (lf 11879669903) (lf 139652607492186) (lf 11879669903) (lf 11879669903)) (node (lf 119311441649815) (lf 118756785979406) (lf 119311441649815) (lf 119311441649815)) (lf 16712114357)) (node (node (lf 9961593089371192508422) (lf 1035945568885194759) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 3825623079) (lf 9371972927815693402198) (lf 3825623079) (lf 3825623079)) (node (lf 52232909938767) (lf 12751192096) (lf 52232909938767) (lf 52232909938767)) (lf 3195139)) (node (node (lf 12416393367) (lf 9298113870836938735660) (lf 12416393367) (lf 12416393367)) (node (lf 14161600707) (lf 1044959918052671508) (lf 14161600707) (lf 14161600707)) (node (lf 62129454243881) (lf 127556637229126) (lf 62129454243881) (lf 62129454243881)) (lf 3211591)) (node (node (lf 125906229502117) (lf 9372026952319524274228) (lf 125906229502117) (lf 125906229502117)) (node (lf 131955422724240) (lf 1022431477776384068) (lf 131955422724240) (lf 131955422724240)) (lf 7584211047) (lf 3391869))) (node (node (node (lf 1368199) (lf 14228185172) (lf 1368199) (lf 1368199)) (node (lf 1450033) (lf 981901273039798350) (lf 1450033) (lf 1450033)) (node (lf 12691760790363645214744) (lf 122055723565076) (lf 12691760790363645214744) (lf 12691760790363645214744)) (lf 1693419988130267224)) (node (node (lf 11879456909) (lf 1117018059967332359) (lf 11879456909) (lf 11879456909)) (node (lf 16711622837) (lf 9372026973210245202010) (lf 16711622837) (lf 16711622837)) (node (lf 14967087313) (lf 104464611000356) (lf 14967087313) (lf 14967087313)) (lf 3162383)) (node (node (lf 14832279693) (lf 9298276000423524368428) (lf 14832279693) (lf 14832279693)) (node (lf 56630687948871) (lf 1022413882771505178) (lf 56630687948871) (lf 56630687948871)) (lf 136905372803273) (lf 3211609)) (node (node (lf 7046766631) (lf 1080966172667134010) (lf 7046766631) (lf 7046766631)) (node (lf 14430134467) (lf 1044959922616074328) (lf 14430134467) (lf 14430134467)) (lf 13577312605488510795824) (lf 837764097616855084))) (node (node (node (lf 1384581) (lf 16644087928) (lf 1384581) (lf 1384581)) (node (lf 1466419) (lf 1135039055815114830) (lf 1466419) (lf 1466419)) (node (lf 16711884953) (lf 10066821142) (lf 16711884953) (lf 16711884953)) (lf 1024123)) (node (node (lf 7748434236364146507923) (lf 98967589650476) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1126004372998078634) (lf 1022401787203895308) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 107598678076773038304280644) (lf 11811651632) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3309863)) (node (node (lf 6375858209) (lf 126455917625396) (lf 6375858209) (lf 6375858209)) (node (lf 7047094345) (lf 2056224) (lf 7047094345) (lf 7047094345)) (lf 811083) (lf 3391845)) (node (node (lf 15637881001) (lf 9150666026733141884986) (lf 15637881001) (lf 15637881001)) (node (lf 102762974708232082422267924) (lf 7231862344203410636812) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (lf 679987) (lf 1035922481355735084)))) (node (node (node (node (lf 1138821) (lf 1026919677798285317) (lf 1138821) (lf 1138821)) (node (lf 59927477723173) (lf 139652204838996) (lf 59927477723173) (lf 59927477723173)) (node (lf 48934106488855) (lf 999877188910317582) (lf 48934106488855) (lf 48934106488855)) (lf 8121131109)) (node (node (lf 11476885643) (lf 1026937269984591879) (lf 11476885643) (lf 11476885643)) (node (lf 101716973740181) (lf 9150666041026793046100) (lf 101716973740181) (lf 101716973740181)) (node (lf 191321265094740) (lf 118757591285786) (lf 191321265094740) (lf 191321265094740)) (lf 1720444884832075870)) (node (node (lf 117657878806662) (lf 131952938975276) (lf 117657878806662) (lf 117657878806662)) (node (lf 12819308721) (lf 1022399588717477908) (lf 12819308721) (lf 12819308721)) (node (lf 128108608413863) (lf 14898937916) (lf 128108608413863) (lf 128108608413863)) (lf 3506491)) (node (node (lf 12013854883) (lf 9150566944242804670516) (lf 12013854883) (lf 12013854883)) (node (lf 52232104501263) (lf 11812167728) (lf 52232104501263) (lf 52232104501263)) (lf 8389533805) (lf 3359091))) (node (node (node (lf 303109) (lf 1026922978548154426) (lf 303109) (lf 303109)) (node (lf 16040583345) (lf 138553766936676) (lf 16040583345) (lf 16040583345)) (node (lf 122609976533143) (lf 82473304375316) (lf 122609976533143) (lf 122609976533143)) (lf 16443547861)) (node (node (lf 2214731791) (lf 1135024762163740677) (lf 2214731791) (lf 2214731791)) (node (lf 4228177943) (lf 9298239994716249522262) (lf 4228177943) (lf 4228177943)) (node (lf 6376087631) (lf 14496235552) (lf 6376087631) (lf 6376087631)) (lf 3514795)) (node (node (lf 14564139161) (lf 8855401020266358947884) (lf 14564139161) (lf 14564139161)) (node (lf 11953940559313576148996) (lf 124804636344342) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 66528037642281) (lf 122060286967896) (lf 66528037642281) (lf 66528037642281)) (lf 3211601)) (node (node (lf 8412526040113556504708) (lf 116560715481146) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 5704933443) (lf 1022431477910601798) (lf 5704933443) (lf 5704933443)) (lf 7449927759) (lf 3539325))) (node (node (node (lf 598023) (lf 14362402902) (lf 598023) (lf 598023)) (node (lf 11879686289) (lf 981902372551442510) (lf 11879686289) (lf 11879686289)) (node (lf 14564384981) (lf 84672461881366) (lf 14564384981) (lf 14564384981)) (lf 136905775456473)) (node (node (lf 1543675923) (lf 1135032459483644004) (lf 1543675923) (lf 1543675923)) (node (lf 16711622809) (lf 9298194966416557129828) (lf 16711622809) (lf 16711622809)) (node (lf 14899970264) (lf 6789194543922755797030) (lf 14899970264) (lf 14899970264)) (lf 3326229)) (node (node (lf 14765211788) (lf 7822257255745224917044) (lf 14765211788) (lf 14765211788)) (node (lf 1035937878814244998) (lf 15234973722) (lf 1035937878814244998) (lf 1035937878814244998)) (lf 8855486620552901755048) (lf 3342681)) (node (node (lf 3825606697) (lf 8043735281518988918842) (lf 3825606697) (lf 3825606697)) (node (lf 8043744303020015894674) (lf 14764761180) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 132507057660081) (lf 11543830572))) (node (node (node (lf 1646737) (lf 16912539772) (lf 1646737) (lf 1646737)) (node (lf 12550840499) (lf 8043744303011894837332) (lf 12550840499) (lf 12550840499)) (node (lf 51133398278171) (lf 108861718052886) (lf 51133398278171) (lf 51133398278171)) (lf 2072827)) (node (node (lf 83418980840614172431630340) (lf 8412526040109193527340) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 9224227823600260169882) (lf 1022413881831981068) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 130307766132901) (lf 114361021104176) (lf 130307766132901) (lf 130307766132901)) (lf 3244337)) (node (node (lf 4228079631) (lf 139650057355316) (lf 4228079631) (lf 4228079631)) (node (lf 14564270279) (lf 124805576097828) (lf 14564270279) (lf 14564270279)) (lf 1958125) (lf 3408231)) (node (node (lf 3959775243) (lf 9372080998813587701818) (lf 3959775243) (lf 3959775243)) (node (lf 119311307530389) (lf 101164465455116) (lf 119311307530389) (lf 119311307530389)) (lf 2007267) (lf 1116987274514333740)))) (node (node (node (node (lf 1204359) (lf 1035926879268028468) (lf 1204359) (lf 1204359)) (node (lf 130304007577741) (lf 131955757547606) (lf 130304007577741) (lf 130304007577741)) (node (lf 12617996333166656897046) (lf 96766553096206) (lf 12617996333166656897046) (lf 12617996333166656897046)) (lf 8389566549)) (node (node (lf 1206973497100812292) (lf 1117009263874179079) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 134702591025301) (lf 9372062998708729348180) (lf 134702591025301) (lf 134702591025301)) (node (lf 1810651) (lf 11006148640) (lf 1810651) (lf 1810651)) (lf 14093884496544365527102)) (node (node (lf 5972893719) (lf 954857684640317484) (lf 5972893719) (lf 5972893719)) (node (lf 1507504) (lf 1022408384810631188) (lf 1507504) (lf 1507504)) (node (lf 9076870068535266394278) (lf 108864805060676) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3309885)) (node (node (lf 88253503491431971867082756) (lf 8855464075059188760628) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 1712209) (lf 1044959920468590648) (lf 1712209) (lf 1712209)) (lf 8389500973) (lf 3252619))) (node (node (node (lf 1351813) (lf 1116994971095728186) (lf 1351813) (lf 1351813)) (node (lf 12819161231) (lf 138553901154406) (lf 12819161231) (lf 12819161231)) (node (lf 8191327264458147414166) (lf 90169885884436) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 16712130791)) (node (node (lf 3288473613) (lf 1080983766262743130) (lf 3288473613) (lf 3288473613)) (node (lf 1396149972701069334) (lf 8855464095949909688410) (lf 1396149972701069334) (lf 1396149972701069334)) (node (lf 8523604055) (lf 91270471270436) (lf 8523604055) (lf 8523604055)) (lf 3227913)) (node (node (lf 14698111123) (lf 8855419034664868462636) (lf 14698111123) (lf 14698111123)) (node (lf 125908377215173) (lf 1022435872735952918) (lf 125908377215173) (lf 125908377215173)) (lf 136904835916005) (lf 3375445)) (node (node (lf 11342766243) (lf 126456320278586) (lf 11342766243) (lf 11342766243)) (node (lf 5839151123) (lf 15235334214) (lf 5839151123) (lf 5839151123)) (lf 1974511) (lf 3441023))) (node (node (node (lf 598057) (lf 15301927012) (lf 598057) (lf 598057)) (node (lf 1974449) (lf 1144031961552699470) (lf 1974449) (lf 1974449)) (node (lf 14564384921) (lf 999881586956828694) (lf 14564384921) (lf 14564384921)) (lf 136905641107641)) (node (node (lf 10403094675) (lf 1135033558995271782) (lf 10403094675) (lf 10403094675)) (node (lf 33539064422427) (lf 9298240003512342544486) (lf 33539064422427) (lf 33539064422427)) (node (lf 827491) (lf 11140562982) (lf 827491) (lf 827491)) (lf 3244321)) (node (node (lf 2214813711) (lf 8855274923874838855732) (lf 2214813711) (lf 2214813711)) (node (lf 4899528773) (lf 124806918242336) (lf 4899528773) (lf 4899528773)) (lf 909421) (lf 3473755)) (node (node (lf 11879653543) (lf 8043744288718243676218) (lf 11879653543) (lf 11879653543)) (node (lf 48933972369429) (lf 15571116136) (lf 48933972369429) (lf 48933972369429)) (lf 8892402629997261095088) (lf 954857687928700972))) (node (node (node (lf 7379454317793767374980) (lf 116557158711374) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 12550824083) (lf 8486484175180238897236) (lf 12550824083) (lf 12550824083)) (node (lf 104576584816600607743361050) (lf 122055857782806) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (lf 2072701)) (node (node (lf 12147957909) (lf 102266124582956) (lf 12147957909) (lf 12147957909)) (node (lf 68723570810925) (lf 1022431474018287628) (lf 68723570810925) (lf 68723570810925)) (node (lf 134705543946405) (lf 12348522552) (lf 134705543946405) (lf 134705543946405)) (lf 3424565)) (node (node (lf 6375530511) (lf 8043735278220454035508) (lf 6375530511) (lf 6375530511)) (node (lf 15638012101) (lf 16845668388) (lf 15638012101) (lf 15638012101)) (lf 1941675) (lf 3539303)) (node (node (lf 11611234443) (lf 15435874382) (lf 11611234443) (lf 11611234443)) (node (lf 134704470204565) (lf 127552744914956) (lf 134704470204565) (lf 134704470204565)) (lf 2023651) (lf 1135001673158066220))))) (node (node (node (node (node (lf 548871) (lf 12080685108) (lf 548871) (lf 548871)) (node (lf 12550758539) (lf 117661971955796) (lf 12550758539) (lf 12550758539)) (node (lf 9003002017000365523092) (lf 8191029986742780477454) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 2056371)) (node (node (lf 9597722763) (lf 136348368306254) (lf 9597722763) (lf 9597722763)) (node (lf 33538930286613) (lf 8486529211176512684116) (lf 33538930286613) (lf 33538930286613)) (node (lf 9224371956933029675210) (lf 90170288537626) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 114852565098911132447113276)) (node (node (lf 1237015) (lf 9371783753541599313964) (lf 1237015) (lf 1237015)) (node (lf 8523341883) (lf 124804099473422) (lf 8523341883) (lf 8523341883)) (node (lf 9003074083391570215076) (lf 122058139484216) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3211577)) (node (node (lf 158331889188880) (lf 8043744285419708792884) (lf 158331889188880) (lf 158331889188880)) (node (lf 1663051) (lf 1044959919260631078) (lf 1663051) (lf 1663051)) (lf 1859787) (lf 3457387))) (node (node (node (lf 1597579) (lf 1116991671687872519) (lf 1597579) (lf 1597579)) (node (lf 1062944631225090188) (lf 131956025983066) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 122610110881991) (lf 107761669537806) (lf 122610110881991) (lf 122610110881991)) (lf 16980582645)) (node (node (lf 774698310208405636) (lf 981902375437156438) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 9002839869819446395028) (lf 9371927891819419615318) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 2072797) (lf 12348489760) (lf 2072797) (lf 2072797)) (lf 1148555360443547838)) (node (node (lf 5972959257) (lf 8412670155297269645356) (lf 5972959257) (lf 5972959257)) (node (lf 13624713411) (lf 1022431474555158548) (lf 13624713411) (lf 13624713411)) (node (lf 62129454243941) (lf 114362497499206) (lf 62129454243941) (lf 62129454243941)) (lf 3260741)) (node (node (lf 125906229436579) (lf 9150620987438333214772) (lf 125906229436579) (lf 125906229436579)) (node (lf 1513271052884049936) (lf 811068) (lf 1513271052884049936) (lf 1513271052884049936)) (lf 15906676909) (lf 3187075))) (node (node (node (lf 581639) (lf 14227767301) (lf 581639) (lf 581639)) (node (lf 1071961176731369614) (lf 139654620758136) (lf 1071961176731369614) (lf 1071961176731369614)) (node (lf 1777753) (lf 108861583835156) (lf 1777753) (lf 1777753)) (lf 1144050661371723990)) (node (node (lf 9731956877) (lf 1080989262411497479) (lf 9731956877) (lf 9731956877)) (node (lf 11511308765289616048152) (lf 9298194960918998990938) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 140202699612375) (lf 101166076067876) (lf 140202699612375) (lf 140202699612375)) (lf 3244301)) (node (node (lf 10403094669) (lf 9371972904725949218860) (lf 10403094669) (lf 10403094669)) (node (lf 1026937276696404100) (lf 16845553686) (lf 1026937276696404100) (lf 1026937276696404100)) (lf 136905372803301) (lf 3473751)) (node (node (lf 2751782949) (lf 954865381221711930) (lf 2751782949) (lf 2751782949)) (node (lf 14295916739) (lf 15235416144) (lf 14295916739) (lf 14295916739)) (lf 62129454063665) (lf 119855827861509))) (node (node (node (lf 1646727) (lf 16107217008) (lf 1646727) (lf 1646727)) (node (lf 132503030833297) (lf 1135032458745249870) (lf 132503030833297) (lf 132503030833297)) (node (lf 14564368537) (lf 7969822184643240591382) (lf 14564368537) (lf 14564368537)) (lf 1121531562716496056)) (node (node (lf 14161207443) (lf 1144050653720461432) (lf 14161207443) (lf 14161207443)) (node (lf 94905178124557991190806554) (lf 9372081032898448162936) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 1859747) (lf 122056931524646) (lf 1859747) (lf 1859747)) (lf 3309861)) (node (node (lf 6375612439) (lf 117659824472116) (lf 6375612439) (lf 6375612439)) (node (lf 5973286981) (lf 127558583386144) (lf 5973286981) (lf 5973286981)) (lf 1007727) (lf 3318163)) (node (node (lf 15637749925) (lf 9298140900131284402234) (lf 15637749925) (lf 15637749925)) (node (lf 51132995510293) (lf 82472767504396) (lf 51132995510293) (lf 51132995510293)) (lf 958515) (lf 1026915281966759980)))) (node (node (node (node (lf 548883) (lf 954862085975212084) (lf 548883) (lf 548883)) (node (lf 26941055082509) (lf 131955623329876) (lf 26941055082509) (lf 26941055082509)) (node (lf 48934106587159) (lf 84671925010446) (lf 48934106587159) (lf 48934106587159)) (lf 9224480056518695862450)) (node (node (lf 10403045515) (lf 981901275925528660) (lf 10403045515) (lf 10403045515)) (node (lf 93091568025198314593337364) (lf 8855473099850629562452) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 9224371956382669815962) (lf 10335256602) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 139105000063196)) (node (node (lf 83573018345606) (lf 119858310889516) (lf 83573018345606) (lf 83573018345606)) (node (lf 17114325179) (lf 1044959917650018318) (lf 17114325179) (lf 17114325179)) (node (lf 13208364209916567371814) (lf 13959299132) (lf 13208364209916567371814) (lf 13208364209916567371814)) (lf 3391803)) (node (node (lf 11476967587) (lf 9371909858729212428340) (lf 11476967587) (lf 11476967587)) (node (lf 119860392116362) (lf 1044959919931719728) (lf 119860392116362) (lf 119860392116362)) (lf 9224444023323630321834) (lf 3441009))) (node (node (node (lf 7158066364012550996100) (lf 102263641718842) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 12819243175) (lf 126459138850916) (lf 12819243175) (lf 12819243175)) (node (lf 135804250415255) (lf 120955809267726) (lf 135804250415255) (lf 135804250415255)) (lf 16980549861)) (node (node (lf 79174434898054) (lf 1035945571099918422) (lf 79174434898054) (lf 79174434898054)) (node (lf 3825623063) (lf 8855473100950141190230) (lf 3825623063) (lf 3825623063)) (node (lf 69825364451415) (lf 13153894432) (lf 69825364451415) (lf 69825364451415)) (lf 3227907)) (node (node (lf 14563877015) (lf 9371900847131911159852) (lf 14563877015) (lf 14563877015)) (node (lf 14161633475) (lf 15234924564) (lf 14161633475) (lf 14161633475)) (node (lf 66528037642341) (lf 120960238452816) (lf 66528037642341) (lf 66528037642341)) (lf 3227975)) (node (node (lf 6641602578041397330052) (lf 9298276004821570879540) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1728595) (lf 1044959921273897028) (lf 1728595) (lf 1728595)) (lf 8523751535) (lf 3416479))) (node (node (node (lf 1630343) (lf 14362001413) (lf 1630343) (lf 1630343)) (node (lf 1369155862660448272) (lf 1035944469373550670) (lf 1369155862660448272) (lf 1369155862660448272)) (node (lf 103972048106303450790821912) (lf 127553281785876) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (lf 1693419988130267192)) (node (node (lf 14026940557) (lf 1117018060974129252) (lf 14026940557) (lf 14026940557)) (node (lf 136901614280873) (lf 9298276025712291807322) (lf 136901614280873) (lf 136901614280873)) (node (lf 14967054545) (lf 118758262374436) (lf 14967054545) (lf 14967054545)) (lf 3195157)) (node (node (lf 10335977612) (lf 9372062976718496792620) (lf 10335977612) (lf 10335977612)) (node (lf 98531217785703672605851654) (lf 124804905009178) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 136905372803241) (lf 3227993)) (node (node (lf 3288670245) (lf 1116994970222968890) (lf 3288670245) (lf 3288670245)) (node (lf 14430134419) (lf 14496325720) (lf 14430134419) (lf 14430134419)) (lf 132507192074449) (lf 837764092583575559))) (node (node (node (lf 1646725) (lf 16644104312) (lf 1646725) (lf 1646725)) (node (lf 434227) (lf 1144046255204073550) (lf 434227) (lf 434227)) (node (lf 9150562459341049888920) (lf 8191210135125922136086) (lf 9150562459341049888920) (lf 9150562459341049888920)) (lf 1040507)) (node (node (lf 1220629) (lf 7822230229749414133804) (lf 1220629) (lf 1220629)) (node (lf 1126004372998078618) (lf 124803965255692) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 107598678076773038304280612) (lf 104465416306736) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3326247)) (node (node (lf 1812127759) (lf 131953475846196) (lf 1812127759) (lf 1812127759)) (node (lf 7047159881) (lf 1022408385884373028) (lf 7047159881) (lf 7047159881)) (lf 811051) (lf 3424613)) (node (node (lf 1400875) (lf 9298239979323086733370) (lf 1400875) (lf 1400875)) (node (lf 102762974726246480931749908) (lf 7674584201973245181964) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (lf 13651140117477859147826) (lf 1080958476085460997)))) (node (node (node (node (lf 1204357) (lf 1026919680013271092) (lf 1204357) (lf 1204357)) (node (lf 90673421184014633310388236) (lf 119861129461846) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 47834326425623) (lf 9529720846) (lf 47834326425623) (lf 47834326425623)) (lf 8121131093)) (node (node (lf 13624369291) (lf 1035944471454072916) (lf 13624369291) (lf 13624369291)) (node (lf 99517816152213) (lf 9298239993616737894484) (lf 99517816152213) (lf 99517816152213)) (node (lf 191323345494106) (lf 120956614574106) (lf 191323345494106) (lf 191323345494106)) (lf 1720444884832075838)) (node (node (lf 1677910037) (lf 136350985551916) (lf 1677910037) (lf 1677910037)) (node (lf 1556664) (lf 124804502126612) (lf 1556664) (lf 1556664)) (node (lf 131407143297191) (lf 15570108476) (lf 131407143297191) (lf 131407143297191)) (lf 3522875)) (node (node (lf 8338730055520019054755) (lf 9298140896832749518900) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 100949364644900102929465414) (lf 124806918275128) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (lf 7584194605) (lf 3391859))) (node (node (node (lf 565253) (lf 1026922978682372154) (lf 565253) (lf 565253)) (node (lf 16040468623) (lf 139653278580836) (lf 16040468623) (lf 16040468623)) (node (lf 135804653068439) (lf 84672327663636) (lf 135804653068439) (lf 135804653068439)) (lf 16443547829)) (node (node (lf 3288473615) (lf 1135024762902249558) (lf 3288473615) (lf 3288473615)) (node (lf 1396149973103820838) (lf 9372026971011221946454) (lf 1396149973103820838) (lf 1396149973103820838)) (node (lf 8523604059) (lf 14764703776) (lf 8523604059) (lf 8523604059)) (lf 3383707)) (node (node (lf 1269787) (lf 9298122878036193493036) (lf 1269787) (lf 1269787)) (node (lf 97926681115941660810297348) (lf 1022407285433204758) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 108807456308923179341512744) (lf 127557845188696) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (lf 3244369)) (node (node (lf 8412526040113757855876) (lf 117660227125306) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 5704933395) (lf 1022435875957178438) (lf 5704933395) (lf 5704933395)) (lf 8523735119) (lf 3359103))) (node (node (node (lf 335889) (lf 14630821978) (lf 335889) (lf 335889)) (node (lf 16174686381) (lf 1080981565829988430) (lf 16174686381) (lf 16174686381)) (node (lf 136903762043093) (lf 828744798566613014) (lf 136903762043093) (lf 136903762043093)) (lf 136905775456441)) (node (node (lf 1812111379) (lf 1144039658604183652) (lf 1812111379) (lf 1812111379)) (node (lf 1116994424494424216) (lf 9298240002412830916708) (lf 1116994424494424216) (lf 1116994424494424216)) (node (lf 14899970256) (lf 8560081975002093977638) (lf 14899970256) (lf 14899970256)) (lf 3490079)) (node (node (lf 120956615032972) (lf 7896044232040197341236) (lf 120956615032972) (lf 120956615032972)) (node (lf 8486466154191170060422) (lf 124805575901216) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 9150634525732254580904) (lf 3359067)) (node (node (lf 7046832169) (lf 8855392020763685584954) (lf 7046832169) (lf 7046832169)) (node (lf 1744981) (lf 15235514460) (lf 1744981) (lf 1744981)) (lf 132506789224625) (lf 94566926106668))) (node (node (node (lf 1384601) (lf 17046683653) (lf 1384601) (lf 1384601)) (node (lf 12148170915) (lf 8855401042256591503444) (lf 12148170915) (lf 12148170915)) (node (lf 104576584825608357357961290) (lf 114359276273686) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (lf 2089211)) (node (node (lf 10182981059645284720644) (lf 8855247897879028072492) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 33539064504365) (lf 124803965485068) (lf 33539064504365) (lf 33539064504365)) (node (lf 134705812644037) (lf 118759067680816) (lf 134705812644037) (lf 134705812644037)) (lf 3309873)) (node (node (lf 6375563279) (lf 1026919677798498356) (lf 6375563279) (lf 6375563279)) (node (lf 15638012103) (lf 1022431475628900388) (lf 15638012103) (lf 15638012103)) (lf 1941731) (lf 3424615)) (node (node (lf 1417387) (lf 14227767374) (lf 1417387) (lf 1417387)) (node (lf 134704738771141) (lf 9395732492) (lf 134704738771141) (lf 134704738771141)) (lf 2007251) (lf 1116987274648551468)))) (node (node (node (node (lf 1335431) (lf 1035926879402246196) (lf 1335431) (lf 1335431)) (node (lf 792728653582860428) (lf 136353804124246) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 12617969311018801217558) (lf 101164599672846) (lf 12617969311018801217558) (lf 12617969311018801217558)) (lf 8389566517)) (node (node (lf 1206988890464952324) (lf 1117009264881107028) (lf 1206988890464952324) (lf 1206988890464952324)) (node (lf 134702322458773) (lf 9372081013107238862932) (lf 134702322458773) (lf 134702322458773)) (node (lf 14832853205) (lf 1044926379994693664) (lf 14832853205) (lf 14832853205)) (lf 140204310257855)) (node (node (lf 2214797333) (lf 963864884029276204) (lf 2214797333) (lf 2214797333)) (node (lf 1597507) (lf 1022413882368851988) (lf 1597507) (lf 1597507)) (node (lf 8781695141208057757862) (lf 118760409858116) (lf 8781695141208057757862) (lf 8781695141208057757862)) (lf 3350935)) (node (node (lf 88255274378863047984037892) (lf 9150611980239078457396) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 62127843434569) (lf 12348842040) (lf 62127843434569) (lf 62127843434569)) (lf 16175177957) (lf 3375481))) (node (node (node (lf 1613957) (lf 1144016568860000314) (lf 1613957) (lf 1613957)) (node (lf 16040386703) (lf 136355548954736) (lf 16040386703) (lf 16040386703)) (node (lf 9076798002144061571222) (lf 91269397528596) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 16712130775)) (node (node (lf 5435957261) (lf 1117012563281772634) (lf 5435957261) (lf 5435957261)) (node (lf 1515577) (lf 9298185953719744233562) (lf 1515577) (lf 1515577)) (node (lf 8523604047) (lf 6789194542823244169252) (lf 8523604047) (lf 8523604047)) (lf 3260681)) (node (node (lf 12550627467) (lf 9150566939844758159404) (lf 12550627467) (lf 12550627467)) (node (lf 954873085387358340) (lf 1022439171270885398) (lf 954873085387358340) (lf 954873085387358340)) (lf 136905372803303) (lf 3391829)) (node (node (lf 15503532199) (lf 131953878499386) (lf 15503532199) (lf 15503532199)) (node (lf 6107586627) (lf 16845946950) (lf 6107586627) (lf 6107586627)) (lf 17114718439) (lf 3473791))) (node (node (node (lf 79791760605869320014184452) (lf 15435874309) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 11879686313) (lf 1080983764853276750) (lf 11879686313) (lf 11879686313)) (node (lf 136903762043081) (lf 10066591766) (lf 136903762043081) (lf 136903762043081)) (lf 136904835801273)) (node (node (lf 12013707411) (lf 1144040758250029158) (lf 12013707411) (lf 12013707411)) (node (lf 94905178124558541550665770) (lf 9372026979807314968678) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 843875) (lf 107763280150566) (lf 843875) (lf 843875)) (lf 3277089)) (node (node (lf 4228128795) (lf 9297996781644673400884) (lf 4228128795) (lf 4228128795)) (node (lf 5436416071) (lf 15234203680) (lf 5436416071) (lf 5436416071)) (lf 893027) (lf 3490139)) (node (node (lf 12416524455) (lf 8855401027962940342330) (lf 12416524455) (lf 12416524455)) (node (lf 51132995625029) (lf 16846225512) (lf 51132995625029) (lf 51132995625029)) (lf 1085498367919390896) (lf 954857684640038919))) (node (node (node (lf 1006739467) (lf 117656804573262) (lf 1006739467) (lf 1006739467)) (node (lf 837768498751226002) (lf 8855419056655101018196) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 104576584825607806998102042) (lf 127553416003606) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (lf 68726792364093)) (node (node (lf 14295441557) (lf 7822257251347178405932) (lf 14295441557) (lf 14295441557)) (node (lf 1423171021246464044) (lf 1044959917515800588) (lf 1423171021246464044) (lf 1423171021246464044)) (node (lf 9003074085041039229124) (lf 108863999754296) (lf 9003074085041039229124) (lf 9003074085041039229124)) (lf 3359031)) (node (node (lf 6375858199) (lf 8412670159695316156468) (lf 6375858199) (lf 6375858199)) (node (lf 14564335817) (lf 1022413883576811558) (lf 14564335817) (lf 14564335817)) (lf 1958115) (lf 3178857)) (node (node (lf 1400995) (lf 16107044942) (lf 1400995) (lf 1400995)) (node (lf 9003002018649834406084) (lf 81373390077966) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 2023635) (lf 1144008872412823596))))))
set_option maxRecDepth 524288 in
private def p23476 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x188c46ec7a50f331e642f746fb8f5e1bea46ac79d0e9d1b363d386cc8d3b16cc220843f09560d2434e8dcb0a191d1e20d87470a191cd639a88398f521b1240fc81f095e385a40fcaa50972298a40dc7eb11a6180c2fd85810be6176c2ec86631c4a07a4068881b103e01f4005804f0a3a235446e481b9036207e01e803f17be2df42758bb2903703442f985fb0cc607a471286770c06160433d807d0016007c027851d059a099418a881b11aa20e446f881f0fda066c17c8307199123565ef8b8b0a162efa3f5c8d30c0617ec2c085f31c4e1fac2a385db0bb213fc331850103d2034401f807d003e206e0f482cd04ca06ba3f5c8d30b021fac40d81e90a9e176a469c5fb0b0217cc2a685d9106f0dfc330481b8fd6389c41b88d30cf62eac135881a906f1fac713858b0b0219ec2ef8a351756206c0678225059a20dc480895a906f0be4714481b859a206c6ba883505f2205a40dc83705f2206a3f5ce270bf617cc331854f0a9a1faa469c8d311aa38523f5cbab1c421fac17b82f91c562512710c67b1c420c723f5c6070b1617cc71482a500761fac46a8e2c8fd70bec01d8e2b0fd638b670a831c9c57099418e4e299036268440b82fb00fa385447a80a50449389e30385fb0cf617cc712854717560b543328ba302660a9459882871342256c18e82fb04ca23d2712c5fb0be6198409a866292030bf44804e238e7a0faa710c837106a385270fc6e10d7536866ab87008d7f1afc07987890da1236602f8da10ea11b8e3ce86e291af235c46c807c9c3b032c03e4e1b826a01f270cc25d0635385e2598a5a9c2b09ac134807c85c707c417d82e29c27095c708c5bd048d383e6a4861d0ac21a02204c1cf0339100620085f70811376633b85c31bb11c5e33882730272357423c87170e421d82706c6770c8216fc3524e0b8ce60c1c34c4e0983e207cc0ce46918cea1a42176c2ed0d491d163d287448e671da43994e07826a07a4068807c9c0b1c8438b47798f261de26d8c673060e36c2701c67304e60c1416f4e018f6e36fa6ffcd6b0f5537f62e5824d048537ee0a182f09b6b137c6da4df98b6635ca6fbc5870c1212326fac10d0579373e1a6850c9a7b0324057468b8b421a2a179c37d00f909ee33d8d3d05e634fc13d827d1b9d37ce6d0805e9a7b19ec2c68205040e34f26f8c6dd0e131e743844def877210726f6c5150aad11ee2d7847a85db18041764deb8b5e35ca3c3c5bd0bbd15ce3c385729bd316ec351468d89361a342fb84869bcf190c3514dcd8cf6183413d827d1b9a123a3d6c67b093a050c24584890b1a183417a46b38d661eb2178c67b04020c341784de58402163a23dc47b1ae5376e6ed87449bc7111c20147578f721d5a6f0c5691ae51a6e337869a8eb318c4254868c8d6f16dc34d447b8cda1edc3dd86b70d661eac3ac847a9b47017c6d182c688f711ec23c85610bca1a026efc0e30229377633d82f088870f1c1e4802e887b110c2ff843c9bb71e943de46978cde16cc34b451189be14426ecc3130d491e163ab878508ee17a42b94d418d6e1e142b9475f8ebe35046b946b58d6a1d7a6ebc46700f9375633d82f29ba712cc3378dd30d021eac35b87b70d29374e25983890b6e19bc2f28d731ace11da6e8c7af0eb1373e1c68dcd871600ba6b3cd670eb1372e3bb87bc9b931394273802e9b8f12e46b94dc58f5a1ebc3c64dc39a861e2a6e0c5af1b7f19bc34b4dbd9b521eda3bbc7a50eed36ee3de8d729b7316142ba82209b6f16142c082ec9b6b0d3428847478ef21e4c3a34db38ae61d743c987869b6309cc16f4daf825e043a6d6c3b108351a4625186909b571d5c6d4c7b90f55369e2e081c29b4b036c0824da38e1636863c486be9b3f0c941aa42ab807a076c0c681b285430a842fc82aa9b3b1b3c6cdc7a90db503861e5848881bf038406f860e9b3309d41764d9786e60eb26cac4250852183a6c9c0eb07e6120c1ea4d91807604c403e4d8f8a2a0ddc6c44d8d831a06c2387c2fb0e1d362e0ee81db0441361e0fb8d86993f07240eb8c9e9b1301346c4400b809a077c03e4001801600040e8819c8de71ea43794d89838600b41ab4d878b8209126c2c04f06ee01f26c1ccbb0b8e32ca370c7a90dc1006602680189b03076c026818d038500660e1801900f91cae3d3872a9aff19dc31d8d7a9afb1adc3d586868e1b19b438687150d6e1ad43d5875f08f211ec2f285610d0d35ee2e183110d4935e633a85a50c5e1a2a6bbc675094e189c3464d7585a60b5403e4d738cde0c2c34e4d71870201f26b7cd6f0d0e1eac35b870d0f2a0b7c2b785ee9adf157c2b185ef05be35b63cc87a50e2135ae3dc870c9ad319bc13982e71ab21a5a6b3c6b30f75154e2a9848e9acb138427f4d638206054a34ac66f0b6e1a526b0c2cd0549357e1bd86609abb04e41734183821a060a6adc6271aab19d43464d518c3e167417e86828e1f19bc6aa86b70f56354438786b30f761a626a8c2e10bce35426acc7bb1aaf1ebc3874d558cde1edc34c4d538cea1a2a6a8c2e30ac61a0a6a7c67b05d935361be85589a9719bc3ab87590d6e1acc3d587bb0d02157434a4d498ce20ecc24984769a8f0c941b886290c560d0a6a2c67102720b8a6a1c7b90f6d1a4631886909a831ad43e04d3f891a18341794d3d891a154e1e883d3005d15462a8807b0aa5) (q (ReplayFast.packedGroup 6 0x111c3334d93862235be2e186a89ad318bc2d284a10d1135763218d7a9a7f305c0b28c08977f189c3314bb383d6155240dc3b304c70e2423b425f84c6097c03e46f78056043a35dc0e3021d094635d86f704a10f3e21e843b079e043a3dcc4c10796121a3d7c6290aa91ea60f585588f4f0c941ab47a58892193234ec66f0d391e8e018881a8f3b19b46b7470d83e21c323a3c4df0e8d1e6e1d48bb28e2f0c1438b47958cda383a2a9c6790aa513fe27084fe8d1b19e434642ed8cee0bb23c9c67b1a7d1e463398d5c8f130c1c6b4478389be39023c0c4df177d1dce01a8e0885c719cc1714409806a1022212c4251b2513b626e84ec81e300cc078450d89be14320cfc035033d068601a81a0833b00d40ce4335806e0cd2199c03706650cde01b8336813700c404d409d8062027204fc031013d03d601980f4815b010405641bb808a06ea07bc03301ed03ce01980f2869f011c1a74351808e0d4234cc66f0d31143e26f850e8e7f1ebc39f476d8f5e1db2360c7b90d811da63dc87728dff1ee437f47278f121c9a372c7890dc91b263c486c88e731e243c0472f8f121ce2357c79d0d5d1c963ce87248dd71e7437547218f3a1cba382c7210e091d263b487488daf1da436b45738f2615ca3b7c7930f211d9e3d287a28dfb1e9437e47418f4a1d02394c7a50edd1c7e38f87288eab1c7c3aa473b8e3e1cea391c7670f051c763b3871c8def1d9c37b46ed8ece1bb2373c7670dcd1ab63d486ac8dd31ea439146ab8f4e1aaa361c7a70dd117be3cd85ee8d831e542f7405f8d86017a35dc6c100bd1ae635d805e8d631ae402f40138d62004a357c6af00251ab635680128d6f19bc35b42df8ce60b7a173c67305cd0b8633982e085cb19cc17246818cda1a02343c66d0d0d11fe338847e88ef19c423b44798ce211e223ec67108f913be26e84ee89e31374278432b809e0caa71ec0491c7936be0258dae9c6319dc71847eb8cee1faa69ec0491a791e1627187848b0319d42c04e1383ee384a345c6750d1537a633b8de89bcf19dc6f34da7809a369a3acc6750eb1369601d8da49b3f013c6cf4ddf8096377a6e3c5b71b8d038633c80e09b3319ec6cc4d8d83b636326c7c1e11b1d35ee33b8d7a838701340e14357809e0d5a1aac04f06a90d4e027835286b3013c1ac46a78cee1a9a352c6770d491aa633b86a88d4719dc35141b1807a06c2245c6790915122633c848885eb19ec17a448f8cf2123a243c679090d123633c848c832f139c0cb452389c6148a088c04b0221045602581148227012c08940af809202ba053c039014d041601d8104821f012c087450189c21402282c4e10a09148627185208a3f138c28f451d89c6147228dc4e30a3506be01e81ae836f00f40db41b3807a06ca0dac03d03690d0601f8340867f00fc19f4345807e0d121a1c03f06850d1e01f834685df19ec1774d518cda3542281c4e10a05141e27085068d1f19d434746898cea1a2271dc0491c7d38d63368e3a9abf19b46af4df7807a38d22c5c59f0b15366e2d18d9a9a8f19e46fb4d45807e351a386c2fb02721c346a24bf1842208345f846ab8d56004a049c0930b1d32266448ca102ba306a722c589040e081430783cd079e00ba379c123006e1bca721c15902a602240534e418b66143a71fc0cb1c790cae19583549c7b024c0574e3b8ce219cc4f34a5b897e12f452d4e398c52151c33042eb85d6163a6afc6710cde2b42692c04f0879337e66f8d2489ff18a46af84fe8cd318fc31584570cc9199e33385f10cd138de26d8ba388d62e8a71ac065003e06ca3dbc7b90f6e35ca6d4c66d1b5138b601d803f1c5938ce30d85990d0719b43414e2989c638a2718c63b0fd51c0e08687a50e060ae26ecc63b1bb11bc63c986f09c5f332c622828919f938b623284009c570e246a446858cda1a12714c53f0c7a1e12712c53f1c0316e42ed4da98d0636a470047318f261cc2710c4af1ae5120601d8039002e00540ac814f09020512379c3e50de5337e66f850b1a39387e13f860e9afb00ec01e8d7c9b3700e401e825703ee088a6bec2cd054135b62c285de8f331e941d78798979335b42f7486189d62f72424c1c7170d206e02f8e21013d1fae2dd86a48f0b16e428e466b8c7e116c33045fb8b7a09742ed458b89c218a42a384fe8b0317ec01c803d10361fac2c585810bae088c29f86790cee19ac302867b0be61e123b8c7930ee11e1601d803f10f2218441588730fa6215c2d981f10b32186c17d8bc9108621242598389092635f43c245818b0209742ef4bc988ca10125dfc5b30a191af63ce86bd00bd2d1e02f8e1f0339234e096807c8bf7206c6cd8b470b02177c46985fb0be609ac70a8d7508da19925d1c46d00f92d1e024804f1746197c5a38bbf1c491e5e3d787970bdd2efe5e48bbf07262c4a712c6050096013c2fd844110fe2f4c20a8bbe968f012c5a34ba380962d1c71282b1174538960268b8a9b37206c46983ab0bf617cc6cd86650bae38946ba46bf8d7e017a712c58b0b023322379ce2501e61d34367c7a90d9d1b1636286f304a1389e47d82f9120d38961b384529c4320e435d474f8e9e1e7470bc6dd030d366e2eb854f0b1616045d98cc980920134122439588320e5443f4bdf9b361b125d9c46d16fb0eac03e497b896625ea4adc2b90f7a24063d2870291bf) (ReplayFast.packedGroup 6 0x7f47934f899c0a1f0c6df4f87898203827c2cf6b0c993e0e6df856b05bd0f7637e876711ba0a3c1ee86508f1f193c3b3878e9f0316ec6f34f7f9e1636fa7bec4c30d453dee1be83469ef30df41a04f7783e20b7a7bac525049a172a7afc5af0a5e3d7c6df4f7387160d020c1c30b03053dc630082a29ec73d8c3df4f6f89f610123c6c1ad0b4e08823b6c76d0f193c5e78b87bc9edb14bc2764f6b8eda1e827b4c27901f20a927b3c3c5093e3aaa7b2c52709d93d8e3b785ca9ec3187c17c86829a77142c69d4ed58b4e3b527afcdc30b913d7630e86809eb704b432e86590222039607380e50c1d3d6628581ba9eaf169c2804003800602727aac12d03be0b5a289c51306a93d4e2e985cf0b1d3d4614c81049e9f167c2ab4f4d89a2177a7a5c6370a0d3d2619083328e3f0ccc365c71f0d953d1e2f885ff08053d162bd858d04413d0e0e880350086046c6f94f4183da0e0c32f855a87ef0fcc1fb860e9e7f13cc1a04f19818e3c6279ec4fb06853cee27d83409e7303a43074f3781aa03ca32ac6550ab60eac1a0802105e53cd60c881b29e6713e40d94f3189f6156a797c42d02213cb632f82d69e57035c0794f29864a1e9c29e83429e4f09e401740ad80fe02b2792c087018e02ba791c5eb1e4336fc78fcd5905bd3c760f181b285e700fc1794b1b806600d458d4f1b89f60d1a78cc087014d3c5e3b3864e9e2b0ee41d88a829e2715746df4f118d821e7a787c59d0c3a1a0a786ce590d091e0634b8dcb0f011e9e1b887a69e171d9c3de419d83120672757c21b03611d2624e8eaf094e1d245654c1182de3042784c26f1d9d17be26f85ee9d7b074c6f942ef861e0bba726c3b11d79377630e8e4c85df0bbc6ee86010b0a1a92783c0bf074e1cd404d4f0581c60442781c26f05713c0615f8eff821a0ae2757c4a71d5d3bf635a87c11c153bee0cd862309dd3be618586989def09bc46e4ef58ae20b9a774cd570f213abe2388ee885db0c3c75782ed1aa51c76180871d00253bce3198d529de307dc1124eef8176027a172c13905c93bb623286609dd706b41544ea382063a8a774ca410e931d245134ee78d0236f434c4ee5859a3b8e129831c8e9312943a48e8f141d2af622d8abc9dc318dc6b24ed18ada11da6dbc61f0b3a3b423a4c74914851cfe39f87428d531a9c35486011b6d1d263a48d929dbf16743404edd8b663b3c6dd441b8c52106a763c63d1db93ade1868ec68e931d245134ac9861a2b0e1298318957b18fc76e47498e92124425289ff14861a543dd8dd11036283a4f6c26f0c3e3b3a3a4c4cb092213143a48acb156a29b408683b9071211dc3ad89010e8a108c1a4834d15ba190470685bf0a460c0c18781b913de09cc15e4749892219b44f68aa1021a1d244f1830504e6129453f861d07621e7417d82f9127a264c3bd8ac9089210743a1874b0e7e1e5c38283eb09ba0ae40778abd057e1df60d682a08ef718ec76e4749821a297c1878e0d158616d41a68eb70a221dec3be87490e0a108c2f68e8105753ade18781b90b8635ec10086010496090c72482f493db12442528eb71d7e11dc3ad87451d6e19b42488def1afe3b0c4f64ebd821a3aee224841c9d5b09cc75e4def861e3ab24f6cebb13da275c4ef810d089237ba76ec62d059a199276dc5851b313b66086834d08453b5e095810e8ebf09d46ea471782721c5c23c856b0ebd3b560d685009da7191428e4ed185fa1a1a767c4df11b93b3618289f09d970abc46e4ec98c72040c2024ec784023662762c1f105f6380a75dc13904e63aea761c6130c3a2a52760c6c10f553afe1c489fe9d7b09bc4ae4ebb8e2e11e42b78e5c9ac318b46b04eb98b1a089275bc3b9076629da75ac10d1bdd3ace13982e09d6304bc08942ed8aea15f41764eaf8be217e46db86a49d5b170c10082ec9d5718e408184029d53100c2008ea78c6a0d02752c4550786100a751c63905493a8636786b89d3f06b42d385069d3b19443b387109d3709d43074e99859201f274bc6130ac13a563dd8e938d661a02748c5990c361a02747c3b31bc13a3624e84d49cff18f473f4e8b86520cfa744c6410b7e1a8a6a5c30d1c9515866a584770ac215a43408dbd1ae53a1e31288dc9bc3187424987951a9611dc3dd8de09d0b0b343314ddb9bb61072390c7210e6d3a0e1a4851a9cff14f473f4e81857e0c5a73fc5c10a3539f6223864c9cf70f141ff4e799b7a1a0a6d3c14304f5106e31e853d0cc2198c22382d308360d2428d85210aea369c0c685009cef0c941a94e758d0637fc17045ef8e9217ba739c5bf0c820dd41c1851a9ce316fc32085230a3639be0f0855a8a8b11ac2a286609cdb0f0c1ff4e6b82b631c2734c3111c19399e6598cb10726305a732c3330e3e017a731c5a50c5e1a22730cdcf0c9a397e3b4879e89ff152c27f4e5d8d6a17ba72dc0db021d396635987a09caf038c72ac12d021d15560f685548eeb1854294864e83f707ec6ea473387120ee43ba877b1ba21ccc3a4847f073605bc2114d499ba23522729c247049207fc0e14e51877211246a4841b0e8a1d6a727cdab0d0d39362ce86869c9708046a747959ba21acc3ca47af8c7e01dc23086670f5e1992724c08f1a79391e04780ae9c83170c31d86a29c7f11943334e098f7e38243de4e0f84b6096403e4e098ef21d143c0841b0a4a))) (q (ReplayFast.packedGroup 6 0x2ebe1be8f308dab035c09183e308631b5407940e78862039c0884bad81c636ba5cbc1c7031206825b9c1ed03ca14025a3c3711ced2cfe0688d70965b0e041d64b2b806e0d9c6f94b29882a2d02593c08f1b912bf657e8b73172e0a2c5904b258b8e2d8a58bcb1702462d92591c5f51aa52a1e2958a86956302fc04f4a3b850e0484078499d89c6267451f899f8a4e28ea4cec52f0a5228e24cdc4e109c6266c4cf852b13392abe5578baf06ca2f0a424cab110922de258fc28b03392c76093811f16512c662c484e309ce362c0e14b09807a00e4113470b9be6192c38582c6934f13842738f1c904f209c4d34afd95fa2c8c1428b1895fb0a1c1448b749563074c0e68b6e955f0db41b48bac955306245a34a8b95161ae2548c0bb01862bf2545c6cf01ed0e461c88b2a93530a6421948e9808a010458448d991b22e3c0e48b8691b3075c0e68b7e89fb0dd427e439189c62cb45938b1f163a171c59283910a1629a2466c0d70de5227627084e315522ac42978aae9113164c7af48379516149c54848278a4e26a2219c4e109ce10ca40cc04700862cea408cbdd17a2192c5d047a78ae211f239cc4e109ce079c0d9451997620f945e8451784ce177a27ec4e309ca109c1ab445386f20d02227c1c3048510e62fe85f5070220da219c1e503650ff65dc8bcb082a2cfa14fc7611c0a0b82080c141027a00ba07ac6371da9001602180051811014e46c844c80a315d42be8246800b2c4c5888047008a30a460d80510a2a146408080050cc2198c2168f5a800b2c4458980451836011c61480510a320404072800501ea30b2002c29f09d200140228c1b1eaa307c5888b13008e30a402885190202039428a8c330a120154029864b0a721ce43a8844f08a6044214fc005008a306c7aa8c1f008e30a4028851518660aac60c829f185a192c413828518410a7e0228c1b16222c4c0238c2900a2146408080e501e904060238c29008a306c028851518661464002829f16262c442fc862b0c6a3d541558c1f1832040461683f707f6309c40c8bfe83bf0aac7d3812d8b4e3592028c0451836011c6148b13162201440e18029032a04b42198d89022104b60238c29008a306c02881c3005203d46168d811832001414f862b0c6a3d5460f810118660ddc2ab41018c6a18ac466864b184e209c1fe828917fd03d60978f2e80a3011460d8d811832011c614807b00ee0144616842d06ae00ac0884051808a306c0ef8c1f03c230cc03b8005088e192c33388270512396c5ff4005808e30a45888b13053e001431c843901ca043c0228c1b16222c4c0238c29053e18e40028433032a10b403b8889038500160228c1b008e30a400284fd025a04bc6c48c1f185a14543258c32800b0a7c14083d7000a014427e810108a62ffc3a686cf01e913f627e829f0c72011460d804718522c4c58888e888a70a7c1eb805100aa04bc2298c2c889f0a7c1eb80471852014402a840b085a113c61644fd89fa011c614837506e201e414f8639080a0f0c1e4811089fb040c14f44f786ea11ba14fc7a7008e30a428b842d185a363c14f8bff1022309c6a283251f4a18dc27b84fd1865204614f8bff008e30a428b842d185a102c3d3804518360f946f68811113a13a41558c1909d60a246198c1f0cb63d526f6c3e5081600140288055050203d436ac6d50eaa113214fcd8f008e30a428b842d185a1e9c0228c1b1b4a0a7c14e862d0c6e306460f8fa5184e233461981e11bd9233632584eb11993e9619283429b1f011c6148517085a10d41b984d8913b001c0288055089a0cdc44ac7270ea1145e28b80790225145e7d48c2d008e30a40228c1b1b1e30cc28b8111025604b45ff8c1f0cce192c44e83e51cee309a28bc7a7008e30a4015802901b60d5c5ff851709fa18dc1a18c2707ca227444a864b09d6307c14d8c1889fb1e9c0228c1b1eaa307c325889d104e0f941448c27183213f41a14517808e30a40228c1b0a2e17c43168d450c523e946138c1907ca13ac44a4fa9808e30a40228c1b1b1e30cc3d3812f06ea044423780db0c5a351432e862917fe309c60f82ab1832206614484eb10311e9e0228c1b008e30a45898b110f4e04bc216837511d3044401580e50a320d5a219c4330872183a3d3c0451836011c6148b1316221e9c21984390c1e03940ca8889038601dc0874889808e30a421a8c3116222c4c21c80e5185a011460d85151f523a2461988890c96395460f488991d212fc44447a7808a306c0238c290f4e14645888b131157039408a47a7985a011460d804718521e9c6138fad1b02363c60c8505186613ac44a88ab089223326c4c07900ee36227d6cd8f1f5a04b43334fad8222363c01486671f57077c0e14fa98a2a14643304da5825636927d3c18d035d3e960d982ab03ce14727d1c50703ce35927b6c6151ed9373631d8f948aa7034418c42078c1a3732102c58d040a081c2a94fa1877211fa6f0c3b3096637827cfc2650bb53e763db879e9f3716e429f85d89de716847794e799cf235ca2f1ce150bc3178c2ba85e09b9f137c6e74f998c4e1a2a7cbc6811b56098a7cac30f0d4939663408e590c9939862d884df0a5639827c9c12d02251da63b487aa9b9b123c1c68dcc9f230f2c21d4e178d7a385a7c7c39d0a4a17227c6c52f0c993e2e09c8c549e4f0d3463a41fd83f2) (q (ReplayFast.packedGroup 6 0x131c353506b996a30b40b18c789c970f743d84de7898e379a2f5c5eb0f2d0c4e1898e4aa0d33c443d2434786f60d1a833c03f007a141a80ed01d04514196321843aa0c705cc15c5061843e05341504ebb87623aea82fc14304021d7a82ec64d07c213b2829c7a520a60fa26d5cdab1d21416e2498a2c8f3b09cc30e879ca0b3187433683b11d9d17ae2b785eb05bd1e761d8879ca0af0e742695055807200ec0a8500f8926403a829c5250662359228dc63d0a3541467c38a1e87b719341ed8f6ca09f01340278522a09b124c8264685a0961ec43424479826e11e2826c4b51035412e13783dca093050c0fd47358e6a0e8a823c5ad0a56143a822c49d02863e1a1f7c033006e0fba821c52b0c9d081e09c8206a08316c42e54e1f805600b470f500d89ba403281fcd911c8540f67889018a0770f2c3074f9189823e423d2c6170f49406630b901888fb1c4423e856d11b940e637380129ff309dc7fc503781ba04123b0c6730eb61d8446e8e050ade0b9a1eec61707b940d61a687331b9d3fe60fc8ff8a04713842d38e9f204640c20cbc1c1032d402e8058144a06700f401c821e9e97051406e815884533d2c1148500a0633a7c11480f4a05f164c51a502d80560512075c0eb02893bae31b8eeaa057087c0a382a08f0b19143c24ae3819a029a56ec4491575081e1d984b5071211fa102c205040e375256bcae315ae14a456e50298a5e2b82813c76f0b9940960cc82908edb164c2978f6d0eda172a811c3270b1d40861938344a03f05640668e42a03b069c017501b8c5214f473f8f3d0a0940662248650a02f14940cc8500a02b04cc082501380f611ba808c12f0221403e1d9847c865f0cbc1ea4acd94de2b342568ab69f473e8c2ac8d649cbf16b4295850f1cbe193a806d0090f41402e01383d4a01319c41d987969cc3185c73050078a0e3e8c0d74d419a821e2a802c2652007168c2ef4f718be23dc2800c7710ede13bc10685ca9fff16f412b85a30bb60884292819909153ff62b58dbe8917166430d84ee87a712747fd81010912122c1e9838d005d3fee1e8838b090d3fe60d1819683f709d40fd40f987160e34080802f01f2054a7f9cff30c1a121a7fbc2a11e8a087c7fac14709193fce24584870bee0f4415181a302013fc63418dff1c053fbe2978f179e2e37027f6c1ed0ab53d8e2d785931b8214bc7b14feb8b4216a44944fe98c761a927f3c1f70b46163a6dec6831b7a3be27f2c49d1b4d188e311852f1fbd3f8e3478d550aea17c43524fe18b36242a7b5c49b09861a36347857b0d191e3e3c785ca9df7166c311852f1fbe3dac77d4b7d87522df27bbc27105ee3dda543c52f150d3f7e160864e9e6707b4799469d89be1a727eec59508613f3e2ca8da8912b0d9c44a429d82620a7258cc577163119561bd86548e6712d43994edd8cde3b72722c67b1c89060e25e81829e4715947914717896e1c5a3d7c0790f5d3a561398e949f9b04847e64fc786f23f1a5dcc12117712c7e0e38b1e9eb307347ac4f2986fa3ca23a4c4ab0e91151631e85448f2b124c3ca4fa783ce3e9a7e1c1e71f9d3cfe1c08f3e9b1f04ac6c74baf83ce2eba796c1ed1e593e960f08fa4833b071c0ce4f6d8b263db27a8c1311ea1144e1bb85129b9f16d46e740ad816602b2757c1e31d5d1a5625f8694884b0ca421240058082001274fc6371d3d0cae1b9832a8b0315e42c04d9f86e2367a6c6c03d1b193e261838f891b613a560f8830705bd10c674a8dbe84f309e47e14123824610c2778c2571de13f6e31d8de89e433cf428d455d8aba158c7904e1b83d2386a28fc5c10a3d3f660f181ae9faf0e042eb81eb0ab53f5631a85049fa70dfc237435986e60d627d3c37d1f4d3b86021811d0d791b2e0d78ee103610176314850080af017402b809f0d960cd211fc203047e024a7e8c0cb1c8d3c6e1be8f1a9f9f13ec0d9433382521af2003c0370e4a1af400383329f9b0a2407b4fcb8d921d927e4c5c5075939c673885509f8f00fc067807d1f8b00841a04b3f819e029a04bc1eb167d025604b80950b1d3f0e13b802e9f8300b40d84fbf86ca0f8444ac89506653a6e33d8e9a9f7b04fc09d8dc89f7717dc2ff86649f73139427186090bfa10ec532c37306a929765328a5d096a2a9a532c4bb09622992124c5a10d210906124858504813ede6aa86270c6625c27d9c4bd1f650d0e27284e106853d962c98f6481cf039c782848c9f6b0f2c26384869f673be40c186d70f81384612e8e109cc311247304f37822e3cda79cc0c31c2d03ae0758f389f6301fc059809c9f5f0dd403e4fad8886100a7d4c0811e613dbe06580ae84530df419f421f843e15f41144f3b86fa3cea799cf2d03663ccc7b74fa789f6155a44ac89508993cb609a8f2c9f4b14540e14f5f86e60d4a7adc1af025a06ca7aac1350cbe0e0c2374f3d864a0dc419f4f31817e0272797c08101393cae0f6807c9e3b127c76ac3c5091939de2a3859f0bb5362e1b28d8b1bd9396e1ba83529bdb1b6c0c34d8f81b604426c5c8390dd20ccc006809c9b13005400d807c85370a6c149860e853b041414a829d0c1d023608f8f2a8117022c046858e9ae310ac11b4d5386fa3cf20edc1db1f4d1afe01986be8a2f168c28b4d458c62355211bc12f1e0908b611682370b1d2f2e067808d014d2ee606b828901e1) (ReplayFast.packedGroup 6 0x148485d849d09821ee426a857b1e5a17ea290c07300e20b5a10bc74b0dd622dc129825d049a0c1c30b864907ae2ad42d78dc121d21efc3de81f10b2e1bc43b787670f12172c2e681370a4a14ac1ce849d02aa054c26d809901fa111c27b82170ca2066415f8f71062e08bc2909061156522de8588ab5063a0b2c164864907ae12747e9848121a62df438288b6a1a717847aa84da956b0c1c139866f0c2e2ad425e83b121721d0c3a290d29fa713547e984d6a1630c1c13990a521ca43a48589061155543a68308936a1cb0c1c6e087bd120216bc13981f10f1204dc24e8155063a3c9415f82b902b605bc60b46eb8dd61d2a85fc0d109ad42ee260849d09aa135c22c83ac94db0a640ac46eb8dd629b27fecffd05cd418e0fb90330b4616f43c385fb0442332482b4d91a0c6193a536c49d14da03e43dc4a6d8982127453687b909aa135c2de825d21ce16345e58459075633241648d9102b11d2e3a589b8a0af079c5be47c9863a08bc18b474b8e96415c3e44a6381ba40523e4c307132e0b043e490bb14c62b2a85dcdc11e1642fa3e4c9970f922b2c1608a63860e09cc2de825d21ca25042d181f7044a298c7928695048a1ef40dc90baa1cb0c1c7bb8e050f861a54531474ba1ca28ac5138273060e42ac30b85bd04ba0c7415f82cb05921d2c32785250bf617842be85a307520eac66487e100f91d2e183879f1a8636fc2b586fe8e0b0c1c139810d2172439c3a582bf0e09418e2928b7d0bc11bfe18382730f421e7c6ab8d430dfe0b9c8318e0aa1cf097418e50e59456185c183859521ca14941838273214a439c07a8a24a1cf0c1c13990ab121d43966e087bf0ede16bc78b85cb21c70afc86ec24d063942fe55290bf132d1f263e49057a18a25a23e4c2730c2e265c16090e28e330c1c86290dc87a316bc4868a19206203d41e8838b0a4a35642e581ef049a1e32375c3071b821eec6ab87bd0ece24043df876f04e642942d7828109820f2c337861707ae127484a8f870f723fec09b813d0af61e2417085630ade07d40f981f10602415c46e871b0e3214ac29a83b7076a1bac0dd82bd00861aac3e4901d11a129b624e8f870f7229b409b85b70f1207c407c894a9613130418382730c2e0f5c8558b09214a42cc2488f870f723fec1c6857b027a03e448887d520392c261398307215612743dc891501f315ec2c68b090b06094c7a28cc9034603e2830c30b20c1438e1858dc11e2e1ef4292852b12022b1c15b864521c306e486fc5c10a39415e32685c9088e415a86ed0611315436e09982a49e070b04781501d8c6e4072701c2c10ce6412c2b1855f1e42380a86cc55d1b5110c61d98430a1af1eac2b58d6b1b611c1638282b8a1ab3f7c80b8290a17f0b0480c4eb5889209ee2588eb483f7050c82a827b217e055400d806103f6029a85fc14320aa054c13d87a7803a42fa23ec2730ce204e4853847d0f4d37fe6ff82dea1a71ef48578796a1a30bec7628dff9bfe1a1a84fc5b9213d433e85382069e2712c45e4443189263c4c2af8565086143362d4868ea19706e415b50858bee15ec2464f2385ee3c8a830d0b9097a1d148424ff7a0c23fda825c66d0c2e0b0417c8f611fe21ec42b7904a87b7165433686170d0237943d987b10ee21d9c1ed50c98a5e4002863c6fd0519431617c8f229c4718dc71150c38942369a860c5950d0142fe03181049d8307a46c84de589ba3b04748467b8cf6352c3058de49c47112430b8e22a153094c85850a18c2e42a27c1d0a11b813c8e160830704e619cc7c18f23209535661838273090e123425581371ab21a62852d0a51b8142f625090a2a177240415b50b9897a3932728c3891ca142de292859f0bf542d62de85fb048207847294e939d261e8284fc59f213d0f661ec88dca16716bc7ee50b183ee1e32857c5650d351e9e3d382e68f2307c43c850ad89562f221edc6170a5e0f6a7c2c3df1f0942ae0f882fb1e1e37fc16f4f858a5e3e147b64d599ab20b9a854c4b717930c141398673076604e4853847f0adb15c42b68bc90f213c4e336879711ba1eec3d88f12a14f0c1413981390ec141d63388d730f7a41d43dd50698c2e0ec4834505389c615445ee4e238d821cf43cf90528f0f09743c3475b8c2e0ec422486c11c450a0e29785930c2e1efc3de90a50ee21d9c27782830c9d11de46e875b08ed429629784dd0cde185c3df87bd0ee21d9c1ed88dca147168434750a18f76355c7bb509f8a76176a84ec2fb20f2377284dc2650631426612e8240a12f0ecc38b4f139e261a0284ac141071a123a849c5a304493a5e25b8e968a2316cc2884f0f85f63c3a728c34d1ca142461388ec11ec1423e07e82a085cb35ac172508d82a605640448144a11702540a750899e4a053a6c6c5f509c2363415141918322183a843cf25048942163de8698a10707dc7ff50819e4a089283fcfb50b06379a83ec58d07160e34584802e898f131c7c0507b8b421a2283ccdff05c54076833901ca0ef16342464f21a0961c426b2c5b90a763c846b2481b8966206a83ac8dd1da3374476845eb8ce6355c2f55073996a31e40ad8c949f9f16bc7e74d679ace098a7c1c7110f7a3e0a791c56f1e453bf677e8206a0e330840b58ca89bcb16f46f2506f9a22342c1f28c449fcf12dc747443d8b7a3f9a1e6c43f087a0f341aa506d8c86)))) (q (q (ReplayFast.packedGroup 6 0x382c2db84bd123d1c0e15f82c905963642348c50f064629043488323060e192413984a50eea18d42cf870320ce1eec6ab879104ca0c743fe815302b204dc05182e703de1e341108785034a018c2338fac8ffb18d408180ff0f091e461398649060e0c8c3ba87030f76355c3c886350b3e419c25287fd207e439a3c8c6350b3e419c252820903e20b9c09b815502a6040c07f878521be0c723c2cb7305ad1dd6191830704e624542de825d112a439c3de82bf12021d9c15b82b903721dd42d1893a8eeb251486b86150eea193c4a485250dd51a463c88323060e09cc34884e10b3e1c0c3de89010f0a2504132831d057e29ac15b478586460c1c139867921ce0afc15b82b903721bc486b82650b7a07dc7fe87868de31304584469186460c1c13986730d221ef448087670de22afc4a084dd0c2a099446e831d057e0adc15c87750ca2193c0dc8ac7081e14943c28aa48de30c1c13990e7057e0adc15c81b90de209942d18a4c8de30c8c4a28615021a1bc449b47039b7e1a5c2db825d0e051e460f88323060e09cc25286910f76355c7bb82e7026e1bfe0a9810312e51a4670584ab1612296a287c8ef141e23bc37f869112460c8c287861315960be444a87bd0ece242c13287908a1f167c496889504ca1efc84f8779152616cc6bc850f0a4a17ea6bcc26514d706e4526c5bd127707dc840824492471bfc48ac30704e607c444a8ee90f7523be85086fe8e07427c53546ff8d220c8c16c8217141e0c8c5098613159612a437f870305f21ef413287670f230c7415f864f0a4a03d44b247038dfe1ef4480830704e6249437890e71e02248a348c6910e061e441918a0b0c2a283c26e830704e619cc50988950f7e1ef43dd877111ba355c3598e9108ea0b9c0f78fff1215225625b8e0a8f234284381c6910f220c8c16c8217141e185426e832305b2085c18382730ce61c0c37f87bd0f7624043b388dd0d663a4424a876311aa439c15f82b90ca2193c08e840f06de113237fd0af060e36fc70586950ad612ac37f8651088e135424e8a4c8e070c8c1838273125a2a5c54182650de20c748628a79057e1c0c3de479186460b6410b8691151a2a244938acb04ca0be418e897f0596418a348c3230952284c85084a90c630c8c16c8217142512a617d8aca86470c1c139867311de24546e087bf0f7a1dc4191863109521a4473185a90f3224446e087bb1aae1e423ccc7670f310c8e6bc8307122a37043de87670f7e1dc447782730ce624ec50584dd0c2a3fbc7b68f8d11ba0b1419183b91129260630a83071b821eec6ab87bf0b5e165c86449158eb235e418390ef122a26044c88feb1e47129c3474915894e3554851868f0c6616a44b78f23122943be25390a31461260625390a31302438e3198d549323185413982c103363ddc17b90c70e2124ee85088ee8f33137430a879921dd23be87a88ef060e26446bc893a932318547b190e31fdd24ee253868f1aaa16a4319893b1f06264287ac8ef21ee1d6487a50f791de129c851868f1aaa16a4319893d1e46264a87aca7f21e7129c85150f18c323f7a864d0c91d2943be7b68f8d0662111c1ff4f8d8c2a3e32477c30704e619cc3ac849b1af21a34851868f1aaa12ac260857b0b5217dc30886331c1635643de856f03e21d9c46e90ef125223bc49350ef876224d4852893291df188c47750ed86f6101a875c07d05ae02940d6821ea1d304dc6b14d678e0a12cc6b350e59e4a0914155909f1b01437e134826b15c6006c6c48b7d08c6136a86bc10d126d434e0868aa496131294584503f8f0e17ec1d483ab03da40fa862c69514a542fe1988406a1770b2c87350b185962df2857c2bf21cd3ff621e8e3b04893fce0fb82208d1b126c346419f8312067a38ac4a50786115475546b59c0a1f0c38a86b5077212bc34d856908fd378e24884da9b0f38143e18711077212bc85788dc9613115426a4acb8c26120255ac52b1b9d1b9e6e08dbf0b6e24820cfc6ed0dce06ec3ba819e932f03bc6f1474b806a20a427880f511a11c664cb89411f062b2a382c5b709661a6a2e6c5b709721a6a2aec13302a1120613983070aba1a0c86b90d887a3127445b8fd300d6018c44e80f91fe5085e3a582170b9a09cc18390ab218a19241eb849d07a21c1438c8ab5063a22dc2558e0b0f7a1d9c24047059b821ef43b3848104a641844784481863a0afc80c896687a3127430b864907ae0f4487382bf05960b2445b84ab0902382c3de87672032194422384db10aa2df21e8c70504a60f5c324849d113a3f4c2558e0b0f7e1dbc83083d0913b01ac07e901e8e0b0f5c324849d063a0afc45b84ab1c161efc3de876f0ece40641e8c273060e42ac1eb8a1d0b2a42941e845cd8c2e1734378c4c1060e09cc24e8f8709aa439c09b8447057e19443d0879f1aae350c7fe45cd8c922c2485d86f10a43148418e42178e96085c2e6870511392ad61348265093a439c16b806b0262407a382c70514412ace0fb8244913b22741838ab515663e0c12990e8956741844c6489d8c920c74290889c916f3f4c09a84d4913b0c7415f830704e619e430b8649156a42946e090e51e2e43a43de852b03ee24043b382b7203206e4555889d1566169c2e08d871c7a163a2e6c74b0b9a0974378c4c1093a42fc85d45cd8e96085c2e646eb8c8a437a2e6c649063a) (q (ReplayFast.packedGroup 6 0x1ae419383bb12ee1c5450c43bb8eca258a0d2c273060e06146e087bb1aae0b9c0f881f303ea15c42b78563042e036435987bd0ce6069430990b31ec2237423983c1077e0ee41dd88ed0e2a24321ddcdc10f7a24040d587bf0e6216bc3ed80130d5a1aac376872d0e9a0b7429a85330a5606ec1a882b7058a2474358832787420e5a16ecdc10f7a1d9c3df876f0b5e17243268f1706d60b1422641a584e60c1c6e087bb1aae0b9c0f885711ba20c8c49681a50bca186423f88f9095e1c5449b41a584e60c1c6e087bb1aae0b9c0f883230ff207cc0fa856f05c21ef448081ab0ece19cc46e83c1077e069400982c11fbe1bb482182b70a6a06ea10bd0a101b106963fc81a48357011402182bc834b1fec38e40fb81b20c1c0c28dc10f7a09cc33980fb0c2610c485981a508ea237426e8a0a834b0c1c6e087bb1aae1ef43b387bf0ee209cc33982e70ade23741df83b914163fbc4448f6d1f1a0b147df40fb81f6082406c818502720c1c6e087bb1aae0c8c13982e70c6215bc2048617201103ee06c8185060e09cc07d8613086212a449387df0fb6143a07dc0d9030a04e41838dc10f76355c191827305ce18c40f88409214a251206cc307030a37043dd86b306460b6410b82dd094a03642ca8f61064e0eec0d2813702a6040c4b483c5091a163407d41a585ba0eec0c2832305b2085c06c83270b2a0c1c6e087bb0d663d843098d570f7e1dbc3de85af04e619cc17381ef0ade1d9446e83af01f718d42d39067094a25a44058253044208940d281ab014a0cf407d8420867b18d42038403067a375a1ddc18506460b6410b82dd01b216541838dc10f761acc7b084a5077a04dc0a9810307750ef60c2832305b2085c16e80d9064e16541838dc10f761acc7b08613094a355c3de876704e619cc173856f11ba0ebc1dd863902063aac0a981590e06111c231846700720294010865104be01f415f81a920550eee4b588090d210c9e2ca83071b821eec3598f610952184c2528327077604dc0a9810311d90eee31a84a5060e37043dd8d570f7a1d9c139867305ce15bc46e83af11da040c755815302b2101c223803901120cec32880a7057e018413c82a4864f16541838dc10f761acc7b084a90c2612943de89010f7e1dc41398673064e18e438a81030f3224cc0a987e50fd237d409b83071b821eec6ab87bd0ece09cc33982e70ade07d40f988dd075e3aac22383bd077619443268013058614ac37681ba864f23d43e5869081b30b742528307030a37043de87670dfa0c8c13983270c4618d42d380d9026e054c07785010582186486a4501894a1bfa06cc18505ba0c9c31185a70c6a0c8c16c8217060e37043dd8d570f7a1d9c48086fd0f7e1dbc2d782730ce60b9c0f785630ade191c16086191fbe3bdc15c86510a4a14cc20780d90a02048c81246478eca25ca311c4a5060e37043de876712020c8c1398647026e054c08189730582188c15c8abf1f0e04345554647864e12941838dc10f7e1dc43de832304e619cc31889730c721e643b08abe8c6309cc1838dc10f76355c173856f0f7a1d9c4808673058218643118fdf1dee410c15c82b70ca2149456a840f03721bac5554327894a171419183070d26192419384e10c6a18c409b815502a6415408180fb0e3219e41e28f87091a3c642c68583071a0e2c57180a700c200bc12281950382191c3074631860e37043dd8d5704e60b9c0f88918864f0c1c6e087bf0ee21ef42d7832703e23e0c4c0878921d22682193c76704e619cc4a286230f3218e447c42dd86460b6410b8307030a37043dd86b30c62184c7e7859521663d8424886e70de21e3416e8a0912ca3a7c8188327065235623c6c3071b821eec6ab87bf0ede16bc13982e703de1e164b2876581ea3dd43c646f18c620614183832305b2085c505884b0d211b9e31884a906460b6410b890a8d23184c8598dc10f7a1d9c3df87711ec63fbc4448f6d1f1a031416282c316561d9424a44098646260c49683071b821eec6ab87bf0ee209cc17082e70602158c0f990a90e361024546450f860e37043de87670f7e1dc4139867309ba18547b18fef11123db47c688dd018a0b1416183670772014a204c6e30c2a3d8c297840909dd061637886910a1e061425282d90dce18e408181f704a61e343b0908d00560f24381476184a607dc3c684a50206056405280390c720f147b3870308c6119c18e80211d311b9e56582f912dd108683e8ff4830b143c34886f1094a2b2c17c84a90c260c1c139867311ee1c54081893502a604dc0c2876112790616252810302a604dc38a89350fde1fc47b389210dce111c25c87bd0f8204347d989010e8a1d9c36b82b9030a108432682c5058602d41b18e168e0b088411281a3005e41f4044848c8e07100c203846306811bc6348850f0de2184c2388acb05f212a416c84a50e0609942d1831d03ee418c2fd822101fe119c165908d080200a47e14703860e097418e89090faa23b43e987051e161c0a3b0c3b9095e361c3b087759dea11fa378c6910a1e2b2c17c84a90c26129437882650b460c742de81f720c617ec110822501fe119c1658f25080209140c68fc28de31294349825d063a0afc37888f30fc61f8438a82c9059613245be84d68de30c1c13986f10eea1ef44808767057219442238f67021a23c23bac3071b7e) (ReplayFast.packedGroup 6 0x3e616183b1077a03644b380f901b20f5c32483db07d616ec261849d1efa3f4c45b84d50be2180486d43eb87b603e406c83d70c92130c24e83e989ae3f4c1dfc079077d0f6e16183b30762036450b43bd877a0b0c2f486170ce60b0417c8684877b0b0c1d883b301f203641eb83bd0c920f6c552898d0986127416088b71a090f6e2538f231ed6344c2d4898705ee24c21dec0d901f20b0c1d883b307ae19241dd8aa509861274193c8b709aa135c7e9831d06fe01c444e826507590b0e30b8327077a0f6c2af86810f621d043a2876707de0fa4328864d06d20b141618409083e2f3c5ea84d107d5102630b855f0d021ec43b3865105860b14326836909be03e406c8bcf17aa132c2688e8916d22f144568f3887b7185c1de867304e60f6c07c43eb96d23ce45e243bd8c2e0c9c13980d901f211241f5855f09be19cc6f28bd5093a0ef420482c10842261a204c6170d021ec43b3890101f209cc3278525081216fc3208e0d0a3a0c0c865440981b2412c4c443bd8abe1a043d88767174e0bec20483bd0c9d10262928a1901ea24321f5c67311ba1e5c3d887a11dbe1a042c88595143a16ec20485250c9e0afc1f5831c8813176c1f5c26512190c9e19380f907d62f545e784cb1b250fae339827301f20c9c30b83db8f2e1e8432883bd857e0c4418b432781f2036430b8273088e11241de83270c2e19cc79184a71ed616a47f18bd506062374388890d03e23ddc1738139130d0ef61dd8327877a127419343bd89aa130c193c30508fa2a9207cc01301b20c9c07c85c50c2e09cc33983bd1bca0f6c23a84090ade137c2af86810f621eac3a087671ad60fac1f486510c9a0da416185370e460b1436980f101ae11ca204c01301b20ef430b867304e637941ed8a230cfa23743d88681146e17942c88e2287b70364009844914450ef607c801321e6292207cc3bd01b2185c009827301f210243d8853307622adc2ca83db21a2412c55689392152263a299c49d0c2e09cc3398bd511b9107e0238043083d03e606c801301f20c9e1d88a2281f30ef424e80d9002609cc511832715ca03e456d8bd50892185c00982730ce623743cb86c10eb61c443d0873d01de40641f482c1066226c474f895102a607c409b8473860a0b9a193c49d064d0ef600980d90a66185c1398673077a379420487b10ece23742af8473154e2b0422487a508ea14944cc80f521a2250a299c3b307622a9a1dec3bd0c2e004c56883b308410ef600984a7064f433468983bd05ee246a114c5a520cd036619380d901c3379c2c1849d1f69036606c83270c46124429980e10c2e004c26087b909aa160c2c3844708ba08a44ba832385f2380a114c6790646152206cc3270c46038400982730ce6124485d861707ae192426087b901b2135426b90e7204238ec223845907560afc164865111ae1e8426e879707be32bc691816b184d03662cf86370796130424e80d909ae439c2438ffb179629b41144623864e0f2c260849d09ae32dc2438d391c7605ac6174549802626c44a882c1060a3a747bb43398b3a434206cd0310042167c31b906704ca40c474f80f5035a0ce42a480d91fed17960098a4908ea25d2299c0e1217a0c9a280c57b0d1103e61ed8a4881c30c14193849d0f7215ec26080e1026e3c8c299813d1ff60f2c84a8617002609cc07c85010b2a39d417c89748a030c9c24e87b90af63c8c0098a48877f01c41d640f98b0616342bd8327079619e41eb801304e619cc52490ab0bca03e4502887b10f228dc48d85b10e0a0efc126850081f3004c13983db01f1179681187ff203903e607c89468a67004c521450f8b5a1722280c3e10ed90efe30b8f85077d0c9e6ae83268953124c210447585820be47868650864f0c9c23a8013145911d600984750926292223ac3b308e7185c210c30508f91026340859514850b861708a72878326b44d183bf89ba3c447c64327860a129c30b8273077e43341e083b30bd61e84856861700260ef41608326877f129c30b90cd078242b41df43c19cc6004c5608943132235543198998877f129c7318617002609cc1de82c105ee0c9c8068946877b25d41ddc4a721c50c9e2538651088e1352191c5a3087a07dc6cd82571992176c2ef90571e890c062628f8085c30ecc86742dd86de014a10bc1030ef907ce19283408377355c6e88774825b18d409641a58b4616f47cf41858b5e172206cc2cb21d5004e06c8139002503ee2528d628027036418381851b821eec6ab8dd10f7e1dbc2d7832304e60b9c0f785630ae2069400980fb0bca185430c847f0966299c3b2897a81f7004c0d28273060e06146e087bb1aae0b9c0f881f303ea15bc2b182e1042e03643de890103561d9c191867311ba0f041df83b901f60b047ef904305720adc32885350a6604740dd844d0eaa1bba07dcdc10f7e1dc4180871b11aa1abc16e80370a4a1d2a009c1a504e60c1c0c28dc10f76355c173856303de085c35987bf0ede16bc7b080130f0a03ea009c0d90ce609cc18381851b821ef43dd8d5705ce15bc30988dd07720efc1e090b308e6158c3598f61034a07cc0fa857103de085c3df876f0ee216bc00980371eda0c9c3b28804864f205438a88a8802709cc1838dc10f7a24040d587bf0ede1cc42d7850f00261ab4376872d0e9a0b7429a85330a5606ec1a882b7058a))) (q (ReplayFast.packedGroup 6 0xf401d82a68d8303644df46b7983e31a40b18ca68c7303644f7463381b22782254c045095118b61dc813908fd17ce2d18ef0891f413450244898b463e7a0cbc49d0f71062e0cb818b0c723adc3768a15087703644e24387a092242a161c38913ed065e2fb85f30de212fc0cb83090c5a26ca0cbc1970be612fc25e89f9058627f20cbc43b0be612ac37885f7070e12fc2fc85f10b82413c421862d093a0f4c4d9848903fe065c09b81a30d82242221dc43b031617cc25f86330d6d10ee378848f0be50b0e2f984ab03160b0c29486110bee17c421d46f18be612dc2f984bf13f510ee3c0869706921ef421d87671cf9173629285cc8d6f004c4e845f39d6e18cc35b85f313851ade0c583870586184435b85990a5237e43df87bd0f761dc43b386b320ba3a4235bc30b0be61adc75b89bc8d6f0b0c0c586990c220e1c2cc8ee70f7e1dc43de876720ba14943a28e8f0be619bc26e86f10d6e0ec475d8ecb20311bc675b89b88d6f12442f886b709821ee42c1904f0a3a3adc0e0882b07a51ade82f89b68c5b12743164637892218b60a190770ebd17ce009818a870f062c0098eb7070d17362dc8e8287a337ac7858f8c870f18e44da418b8c5a1bb40c58a4683f712d41da41ab85f612020c5c18b0c5a18e4508418b87a20b0c378818b0c5a18e41c387130eba1ecc0fd8e9109221adc437886d1452245c1db86ff0612160c50085cd035507ee378862d0dde07ec31b84930be507ee31c862d093a07ea37fc49103f707ec4e046ef85f63a5231bc62d0d2a29821c3c3d10c5a0e1c75b89c0870f18b43b882c30de21664336818b09ba18dc50085b70ae60e1c1c48a29093a1ee450f83090b9918de0f89083122d17ce40d8a0087a31bc416187bb0d6638cc74886ef07a218b451487bb0d660b0c3788e910922062c31686390bee17d42f985f110de21b40fd89c11e1e245c1328637076d0f4631686391502062c31686391136227c37885f70bea17cc2f88fe513b20bec49582650c6e0f42377c6390c5a1bc435bc49314210ede2d183b687a3168c44f889b076f09941e843b59c56124c7274327861e1faa16dc5a31b72177a0fac49d09ad062e31c862d14221c1419384bf0dde18b451483270dfe16bc16185930c221bc473c862d0e320b0c382871d026e12742d785930cde137482f89c106121adc3df87bd0f761dc4359818b05b615cc1c381ab8f72287a0c5c2c31d22062c1ef866f09ba184446e418b920216bc16185930cde1374140861109da13c429880350f1209cc46e818b03ea1dcc0d583b5076e40e238ec49d20a11c6638282c30cde137431686111b8e0ec43de88dd10da21bc7f2827313811c163168a008ddf18b431c8a110dde0c9c316863314e21c1475b89f28e0b12cc77e47038766124c7cb4327864e1bc6319862d14890c9e316863914221bbc3168a29064e1bc237fc62d147d1bbe16186ef0c5a413450046f18c5a291a287c5270a1d1bbe2498daa8c6f0c7414d8db885870b0c31b862d14650b0e31b86390586282a376c5f11af51b9e18887ea8da7124c51246c1a0f23c3a247c4ab0bf217dc0a18dd50b1a123a357c5bb1ef90c9e2fb85f109860c9c7be46ad8b861a92161ceb70c6e0b0a355c595208e1da434046a38b6e12cc6b944799ba211e2161c2c313751a465448a950a522a3a344ca87106d1a16295852715b119f6232862b0cc913fe31484fe8c8f151c2f044ff8b7618ec27f4283850637aa318c37506ad188e13290928bd3051c20344ff8b3e151c73b8e3909fe1764703866281d7025407545e581c616a604781448b4b03fc20045879e4a30822b7c3811e551526618816318f914de23284da8a671a6c3ca87ba8a03185c2ca84931d261e92256cf0b1c4112a60e38aa88943044c087863f01c9121e313868885eb32bc65a83e5187509f613e82f488fb040c31c82a888eb431c3d841fd877212b413141ad82063a7c0d68eeb067607f2239c0d50d7d10862709052883f182c6c644098b2a40ba1f7c4a1028637542fc85010f2503e616480f8835b169c0818e9f035a089c775833b014609e21f5c2531fe50fa6039855a87b7130c24e907f07d10f4618e85df059242c21dec493144d0c9e24e8583090d0c8e1d984a881f3079c15040d98ce609cc06c82c306460c9c16083bd01f10c9e22483b10c2e0f5c324832681f30b0c07c801312ea25cc24989690783130c6c943bd864603e42488e6321463c8c6aa85750b5217c41e086a309560ef21e0c32308920ec41618617002609cc339891b07820bdc1608ba720790c8e06c82c312ce0c8c06c8a2101b203e4161896705820f4424886731e463f8c2d48303121a0bdc7bb8ba71e410f4600980d914450c9e80c87a10f2e2e7c5e7813520260b5a170c2f712a10b0e16180f9092203641eb864905c2124c19384ab0986285c1dec4490762036430b82730ce60f42170c2c301f2124406c83d70c920b84261832685c319241eb80d901f212441dd861704e619cc51083b108920c9c2558bc921a60ef2161c0f90922036430b83d700261924139867305860b842558a23076211241e8c10d07790b0e07c82c30026416a161c3bb01f2124406c861707ae004c32482730ce62aec1d884490586043417084ab077b39343a18797179e3ac45a142e187a222dc18e42c380260eec568861705c1) (q (ReplayFast.packedGroup 6 0x184c34182fb100e1e7c3e986130f9a16743408d51054e12b440782f10926050c40943d98f3e1f342ce80150fa6184c153866f007600f426f87f50f7e1ef43dd87790ece1acc6a886810d060bec3f086b50f06193c32682bf0542203c15683d88feb00543fa8696900f3adc41547f5861600523f0c8171d6e20d235ac4df007a00fc292852b0a0614142cf818b1132208c17e86b48f9b0a9c3e689410fb91f363e68941002a1e7c17881431fce1f823e6c7d3002a250400987cc8fa71f4c4a087f48fa71e7c153889b0c3a00543e98481107a201c6fd88be900f1e7c153889b002a378444347d38f3e0bf417d88251d6e20f23cfc873094e18be01d803902b112b66a8868305f62002153c86d002a00f401f82a710b608a47ea8635119621cc29288b310ce184c2d784ad0922126441f8856895b00ec01f84011172101c2238851078a193425688568b371a4c3178880854f185400a8879088e1154421879f0f563e343288867057e366c12487d310e6166c3408d5109220a9c403484390a200546a18dc7108521e601d803f0802124424c84a310ae21cc2cc883f9ba6210a146c2c104de0a323ebcd9b0fad005600a883f10f1232e01e803f0c6a167c28348c589ba237a459c5910b32165483388c4907f129441f8d7a914b05dc0b78c5c911f30540b98c00854f00ec01f818b054e1834203483f807600fc1f7c5f10bfe101a088cc811822316200ac0151afe21e200bc20107dd0056452883f114a044400b801507820512088c8a5116620c403580171aba0444446810d07823e2c44748b391ce20f46ae88b31196239430e8323078222fa465c2291ed6232c45f86211e25239e06c882a833f071c0cf47e78b3216743f348a580da01ac75b82d7061a0c5a41fc8a511ce036441f484b8b3a212a4a3c4a51c5925162538d54914f203425988129103229c25c88809283094c81948b9807600fc22a84008c5f12dc25888b8845318bc114493b894e433248ec30904e20be486c487f897a12fc43f47359f620e4c39a437181960eb20f9c37103e523060098954906f1e345b5437586ea0d523c6c0bb016a24ec5488ae90f1a2bac7e8891c8f1b02ec49d883715221e6457f80b515d208c4579892315f6142c46080490f1a2502460c34509c2138c01e88c109d62bc24a0c0bb12762bb449d80bb106e02d4574823302be2be249dc0b51e4a2c420ddc2730375248e27184e514c91e661c08798906f248c792883691e703040c34345976223cc1a24937925a3cda49ac35f1be524ce1b18df2926303dc496c6cf1bd924ae27084e711b23abc42444538ffe24521a2cbb108a612941a2492783ae073c0ea8b7913522e72461c4e109c614bc29588c288a72ec422984da9247030405d8af4923f049c08c8b3c923b056c5764919882a014a48ac047008a2e0a483c1251735055e5e68b291775021e043808f02ad209e271899b104e22b429789a4904f138c413899a91eb15fc270857709c615443f485de91e71384272837b068123c65e18393177511ce08b84728f331384271879886670d8419947998bae2eca20cc4e109ca3de2208cbdd0f322f1a1fec3fd083210442098b3a88332edc20c8b3c8de3012c07186f091df1d74220435786ea0d5a476c5fd0c12238e025804f08811bc627384e500721bc2470c081017a026a1a8c07f013500467ac850b00220d4246bc045039a1ae246ac103134d233630585f5054a269a45bc213033920de05a80c116151e1641b85770bf61e1c0f08784906f17f42fa87ff106e198a456c5290a4e28fa44ac89502b60574581489f8b96371438e47918bfa138427185f50f22198a44ec4e309ce07740e14895966a05bc583488984e6212e0f88dfe906f138c27381e103850b863f289f505c226c2404c5771645114e27084e508a51ff63fe8bdc8fff138c2738faa8ffb2e242858bbc8ff72f745d884eb16f51fe659788cd16a91ee62c4860b0f711fc64a7890701b224ba21dca150876291a3f7c3830fd11fae0f687848fd307ac3a0479589c2139c3ca47e59c4e0bf417d8960868b138427283448a33146459747e39682056c5a947df96662c140b18b48880b0cc420247db8bfa17d433247d58bae0c721abc4e309ca10b41ab47cb87f20d0a3dccfbd1ba91eb601a81d11c2d1e7627384e50f391e865bd8b93041e2c023cec1011a8d0d0e1bd83428f33171c5c9479583c606c23c9cb67164a2d6a3c8c66507062eca3c6c0e3164d1e161c087408f0315f42c285da8d4f1314353477d86fe3872288cdf91b9614423bac4570cc11dce31d8f7c8a9b15342a7807c8edb373c4de4769869a26f23b0c5bf0c82413a28dc53f0a3512567e5849481c31d8482280e0888b012c02784448d6b09bc16083dc81c303843b086b50ecb12f425f8a568d6b12ac47188e10d691d8607089f1097e2732070c761139a12ec07089de8ec30c3c3b084ab0f591d863b0906d13bd1d8625d89cc8ebb036c76b475b809e3eba35ac14304090b9e183879c837712bc1dc86b503760b9c3dd856b8ad61a6a3aac3111c31179e2f386828e9b0ecc743474b8c3a0ce23a0c4e309c2155a39ecdf1030d1cb66d48dbf0bce3c7a391c3071b811c762ca86828e3307b416b471383ce06c2382cc6d02c6308237fc5b51b6915861dc84af0ac11bc6044802e8ddb19e481d42a78316) (ReplayFast.packedGroup 6 0x35fc47544a190d6217c42d84f107da23442d984a1116a1a5c2a5469d8b660d3425c87468d2f119445083b1088e154e25e810d1bb621e22a5c85f10b60fb443584f111a2128445a85b30aa6152c3334553894222d429285b310f21efc3bc88728a970afc166882904de0c2c086895b10f11286314845b0c7e2af433586651052149415f830b09421ef434a888a894309bc01a80330dfa240414882b90c4a041c45083c30d390fb643583ed0941144606f9014894335fc43b43ed908221ac278885f0a2212fc25085b30d2a1efc3de87790a1a14941f6889108ca152c333861f059a20521f6c61d07da152e2d9803500661bf43bb850d0a4a199c15f82cd10da2052250c4df006e0d141a4834d1152116c31f8abd10fa205445d861f04de12cc2a588910c5619a41e1850305aa110408784a10eba00a47998b1a8a9719b41d98e5d1c550fb601b8033088e116c45483b11b5a1cfc1f6451190be21ac2a5834d0b66371c3df87790a1a14943de86fd097214441598847006a00cc2328667057e0b34402861f10d90ace3a283b120b20acc211454b909e116c2a5879f0f8a0f2c6f087c68a97116c31f8abd1c7218a433282bf0cc2149437c854b05aa0b4c2d9807d0aa6208430f88048aa71a5c6fc83030956154c26c48218b2a1efc3dd876f0d661724340839d1bc51be601a80331042187c13782910df2350c34a487d8c7e3e4243cc4bd1ae521ce6e7888a89e3216c43584f110e121b6137829090cf197c18e476b859a0c72278c85f1afe21dc2d9859909e21dac6a18d73097e210242dcd7710d513c601a80370c3613c224fc49f1065215e58f828b0dca1df636880f0802b00543be47b9802a1ee23cec0150f39153600a854c8eb700543ad44ff802a13fa2f1c0150bc50ede00a83b6835b00540d6433d802a0cf2102c0150409214600a90c287a700541e94843802a407a41fc0151fc920f600a8b7c84f3005413c4835802a386a419c0151b4d040600a8100812f005404b4831802a383a415c0151c89209600a8e4284bf005412f4823802a38da40ec01517451e6e00a879a902f005470a4443802a110a409c0151b91002e00a800a901f00546c2402f802a00ba03ec01500f920363fa890e841b08441068bee900f2fdc1078cca9003182485f83448fa718242ff86050bee22aa0bdcd3f02f605a462f474d808e1f4a338c6710e9901b62ce806c8667011c19944a9806a12a20fdc61d03f51c0e30e8702876b18741da43238c3a0c8a3fac5b520691aae30986aa81e3045c07840d781ae28ea353c6430d4d1f9e0c58e9a8fc3062c7b442a983160aa2152c18b05491e7e1e1879e8fbb164c80044318c3a10c23ebc59f1ac903c606a80f08fa7030c49a41818fa632b465c8181182d1f4e3e98d1b02d230c23e9c16d02d630922b1c6b31aae09c47b0856305bd1f3663d8c2f02c632da3bac3c308ae146a1e5c04f00960f2c3ba479f809e012c22b87758c7e1102396c42b1d611a0e2a18e008c5f084447045cb802a35d22b7c0150add0cde190835d066d166e1b280370186049435c432987f204cc1bd846f0cb20cfc194829c8a3b184c30e8a808a3718ac201450781763cba281c63f0c561dd2151c18b054512b601a8ebc894708041214487802a01f470d81eb0cc511d600a80d1012e386c331405d8b3e151c02e4473802a012c46944138c3a124c727900e835715d42c282268337187c860406f99862fcc1098cec80d316e428d40398c3606aa00cc2fb0e5900563cf8019002a00e47478412807f09bc4624039802a00fc2e284ab0072066c034806f0b360eb422d84d8807f00e400a803f117a12cc442403f8f3e00640cd8015007e366c2c587e708260ecc24984b3095e1f5c00a80190f3e1874337806d08e609bc6db87b1118a220a239c19b08e6200455e883288e700e400a8eb7114d104e01c8856807716bc1858fdc807300ec01c849d02b10f660c58e84857716bc2e542298b42121a036c30705f62222035c30d063100660cd8947003100f6021847280330aec0cd801500d601a401e803f00da01bc44982290b1618a480d88a31132141428380190b2a16bc29285750afa169c3ee83d9101e354417e861f0f663f3c3b783031bf90f666be819a857718bc15d83d909223a4425388a287bb18f429f866087b3066c716849109463a4443942bb8336251c3d58d43002a0aec1858dbe857700542db887c854f18ac776419b802a0a9c3cf87d30c261f3415d83d9002620c475b880f1aa20bf40cd82c104de11d21ecc2bb09ba1f3400a879f0fa619bc00983d90d06200417881431026378440643d99aa20bf4160826f1c950aee3e680150f3e1f4c30982a70cde01ac01f806d095a1ec43b3868305ae0aec449881705820bf41ee865085771a0c25687ab1a861ec43b3890107b200543cf87d30c260a9c01e803f0fea141428185f10bee15d42cf82bb0fc212b43d887670f3e1f4c3098413087f0b0432844138f3e1f3417e806d00d61a0c16b84ad0f6200543e986130cde00fc1eec6fd058209bc1ee828f07ca2e6215dc897101e226428e82c104de37ac0dc865109560aec2238107082610fc44647f5895a1ec43b3879f0fa6184c292864f058212b400a86830f56350c1ec881d0a761f8641186b586163702341c0150fa63adc009882a895b1e7c3e6859d0fa6))))) (q (q (q (ReplayFast.packedGroup 6 0xf241e2908c81db03b4409437d89ca387a006c03701860df2003c5c31ca5000e0038003001914b60eb81cf03aa077c66243539eb600b41a9400d806e1af4363809d001a3992001c6c7000513ce27981df838a077c44d44f383a20764660437d86ca385a13fc27f028906464d381e303223d6a0eec04d03ba01f21a8cc8b1946056c632417b82f63094656816318e102fe05f80b318550d060198a8a84ef0764385400b894a002a0d3c02500520512088c11102f61e6a0d1c0c304ed022e29a85310a5a2b4a043cbfb06a230aa005c1030116069c07a800b06820562005c1a70206022c07a8159014a06a427981a30ab6062c00580870aca0d5409a831c8017040c0d3808b01ea056405281a90ab6054c005837d063906a60d482c90541021e02480870885156e081821b09e50d0605181031d5610041e383c9117a0d0403388b889e7062c15482a10c1a04d4203c4070aca3f1403e447d88fa34c41b18d2688fb0db41af8d2c88d336240534419883211a405f80b917c111a65f480b31825106605d80c3016a2f8a0d3c419034d00461b1801082df321460b816f18bd106603981031049069e08181a702b10fc6615816318ed0df672b809486ab0124063807c84ef02d46154217917630ea0f9cbad02a5069e0818153034e002c38a846308ce3c140f9807d019a031c04a40b786f202da0d3ceab0c1a040c200815902a60aa404481f3034e01d441241f3820623920d3c3c70886069c1a0408b8206022c0f981590206062c05282770cbe0e0c234821705423a8c0f3860d00fa101c0108f7884ef040c75584010c1a0f1c79d82a883e7022c081818b059a3584150860d04ee101c27d871281f31654309889e812b3074651816318c9022e2e288e10706040c0c580f90ab6156404a84070c1a0aa427a81a7011502564708383020603e42ac85c10ab6062c4008baf09e60aa44998607012a23aa005d0dd059a002a05bc0cf016d02861be832503e614f41aa400b883211f41f985c5001643747a08e9f07e2183408182a902b20284412447d894a002c2e288e08833129400590dd03da10641c187410b8a3d04081818b080e13cc23e893302b1106600590dd03da040c2e28ec908320df46a68fed0b8213cc302860711fe24cc84546059d9211f600585c5175e11f2045c6090bfe18142e089310886022c04ac09502a124d670686a50aa215d47d148ff926a154447f8d4c926b170447549338c02181c2ad855906761704498808b04f124c62e0904e91a7324c4698cb291ff019419d827891d718041be904f04f20c9419d8e6f0a45239e27985aa8127080c0498244814301d403080a11fda069c22148e580c22092470c1031d5610043068baf0551234e0ad8c768017002c081828107ae360c46985c701ee312246fc1cf0f45027e108809e91a7313c07b8d82917b013445e48d180823012275c20f09d5232e01180a6918b0d8c01e432d968e0d4c19684068017129400548bf98fe058c61948bd84f200bc0c682a8917730d40b18bfe91733fe40518442816f362459f400ba1ba22e409a810302b2033c0a983d70e2a3c1445d813506fe002c14082c901ee00543ad8c9f197632c462f8c1706c602dc01e48bba1ba040c0a988b9026a1c5478284cf187631340b38c349173040c0ac815301123aac200860d078e0de459f8eeb068122d6023893281ef047c07b8d9d11e522ce08f89308e170dbc385459b8d9e166a3f0c4350229043e3f0810e915f105445748ab83160a5c30748a984362b8a44dc89b1152075c0e48cda9153226c66a81cd19d5226e0e581d903aa335a447c58f090a03aa3d6c1250f59201e3228440858b0b1415c811d0ca11e6e6298c8102c63032088c11102ea057c0b88c00822304440ae815b18051c7e379889b02b6058460346f38de6226c44746f3981631440be8c82801f1bcc1f28009001e1c7a037c06f17e2201a2f3c2cd0cf90b7e17d81f10b3a179c16f454d8a9a0ea41d5879b0b9609a418d44758c7a11d20ddc1390375229e27085a70b1d00660f880188e5707c417d8f8888a3047420a8450802b012400a46c389f63f0479d40118d861cac00848a581a2175c59648a38cda4242450c2c1147d226e0ae88a491330ec476c427f804a09fa0cac1950385225e13989529127318460c8163193909fe011827e91230e246d9473d8e7a0b1a446c30711fd222e10984eb89d62442444cc8b1926171c64d4887806e00d40188bec910b076c0db82590485220e3ac8a0e910309bc4a9487d84de256243bc23b1c76163a439c30306310a9e25282a690db1c4c15144818c3e0be4240486b87160e34017485b84ee06c2423c4a509b515361d583a90b96199c2eb831a85a30b3418b42a788ca0a9c2a58eab0a9a0b447dd484183aa385a3bbc60f07fe0cc41a247298eee1d9c767850d081a193230ac6150e521d9c277864f03320afc1514829a04e1efa410c52503721e0a2b2d0ed0805158e17c856288ef15a42b284768e3f1c7c79846278c7a14f4314866288eb189c29f8e251f36413c5df866106fe04d423a48158b661a6a402c5a10bbd1f1e04580a6854f119415384a50bfe3aaa3e2c30f1c611d1e1878edb1b991cfe2a385d88df318fc22d8e388d2f033c1d644d3877e134a2a5c3ab09b513c631d86ae8943373c6e58dc687db216c43583ed0942) (q (ReplayFast.packedGroup 6 0x184c295871d01f21ecc3d887790ede1d9c823850d0b92410c32681c906960e8409480d900a525060098a1e8e53062c76385450ed611b412f42ada0860ab439449358c021992338c7bd0f763b4433845fb84ba1bfc6e781b90a4a0b3c2fd47778bfa1dda451c61f1145128e2e184a2925b09cc46e491d8b960c72489c5bd2009035e0198ea101ad240e48280b3182d10162fa8609080a0d123bbc5f50c1618243bb47c783ce05ca108c0bd03aa08422eac3791d1508b671d85d50459084610886c50c5d196e20083791d51195e7b780271ebd174632d86570c1d05d66428c1702ea32b22b2c5d10ac9086606682190f8d23fe12e806a91eb308c6378163195523ae132876a91cf09743b5487d84e621f2472c61f007523563098dbc917f04740948c569177049408c8c66910f363c0a945658baa09942b2486d86163b32435c3c50a350fa603a83e8901b240c17e895c84ef04a413b47e3819e029a3e5c11b18b51e6e30e861b0c3e25fa39ac10d14451c7e100830d1c211c4e17d82fd12a907060e082448de7029406946c39386004c52241bd83fe06f2350cf9d0c9d181e08288248b5718ac73d42df8f76355c35982de8acb033c3e345498026036454c452f8af6160c2ef4505868a0cc45bd8b8915fa1fec5cb44fd8afe15dc47a85d889ef0e0c1bf85e0837b06f41224487868a0da41ae8bba84cf34ac69d8ce484c30984133807c89071f8c5b3447d9c7a08b223ac049090d0fce11a822f0a450776723817d82fa07742a443298f960ca212ac3f304a906ee18381ba88a30d8422844198b4211d21eac1e70d850d0e30f891c865f30bc65b815d192d077e6508c6302c6306a0e9c1df03a509fe297827e85d737046e182ba859f15d42be8242852f21ac76a41738f3606da075c0eb190a317c0b98cb881d703ac0ad816118f909fe4cf8a3283bb05ac0b38c088117022c6c941c3894a05620becc5f197205f460b41ab823e049462141918de61c7c075cc5502ce3262045c8bb1226051c07584cf1176244c09981910a5a11bc27b8e4706b610640458b0116222f1c39a8bbc811703ac45d81910a5a391c6b8808b0d3e05ea045c8bb1ae2244c09980eb032213dc2968e47099e0374082846f06f60e0c739835b0356070c443818b0a0a181c49683f103ba0c54469847d011622fa0e1c19103561a8445d891302660374082818b0cee0a5c3078f95090506ae45d80eb0a5a391c47241919176244c06e8191098637bc2d441918986244c1fc85c501d6133c0c884e309c215fc2fe84fd12821a94208822f12a22354208419183221a7c475419192260fd41fd83f90b8a03ac45d86770c1e118c0c881c31269064645d891307ea19dc1fd860f029235141fc85c5032214140d588eb0b561a844a741ab917606ac35281c385d209fa0c8c8bb12260fec1fa83f9099e35c433b860f052e064449640eb9176244c0a388bb122603ac06e8dd9098616a2075c2eb09ce138c48988bb01ba04cc23281050c7603ac270860b065e0b3c0e18f510cbe13f41a18950865f062c436866285d722ec48980dd0266119408282cd122622ec23286770c7625dc26784c301d61a8406e8133020a062c4ad8d710b8a198c29282eb0546183413a894f0aca239c2d58e5b0a7a0fc426186070832203435b8705065e234c47f800d06ca07444a48c18865f32741098bea85d7062c06e829703ce183c1ea832f090613d417540eb92261714075821d0e2626a43c840eb917625dc48980dd0266119408285c5059a03aa4a4c16317ce1cd463a41dd88322fac60b8735196103ae33b863b08d6130c35080dd026604140c586631bb203ac24185650b4e183c72d8949043e07742918bb292ef244c45d80dd02661194168810492b705246ad47058e0a32a24a8c7fb0ffa28ba4a7c60f05d203aa4a4c29703ce3cd2489c9131e4a25224a6cf55063909e613c82a892930c444754947917e32ea4a0c3831ce124ce632816519dd11f623e81a31c2d24b640088bf012a171c1f8491389960562484c3451c2e00341ae8bb4901b244c484880d1219241605a80bb17c923fe613816318e5120e241900a84ff03a4005827e91d722ec472cd7102f50fc61f88cb2912b329c62f82b11941001e70680068fbf22543ef48d38232049463448cb98fe31942e38c76853b0eec86688cb0209037e33180df053922ee26581531b1e22ec0aa48d1900222240ad88d306a2171c63f417191a2321462f8171195923865f98bfd0b8e2fea468c8d11922059462a48d182be39aa45cc8b9188122ee792816e9173313c2e38c48913f0574612485b941227dc50387f51419204e09c8e7482df05bc4098c0f02c63152409c15d02b63022243c0c9090d20066c18ca2814f022405343d581be0a5c0d8860f005a0f523cdc2a510b60a82076c60b0c1203b2303c0430c0d13ce03d84f28f27019c031846e8a5b01d4038846e89e701dc237425586f63a2a0e9c4f30a5a32fc0e98cea844f04946d141dd84aa077210ec5770b12089a10cc219043a163a389c5770b120892385c57b1d7114be297852b145d063e0c781b4889f18d47ab4091815e0094048844e8d8f253417c8904811b24b404646858d0a40a456a4607808e2342279c52d09e518162e284e30aa21e4a2b2c0272059156e1a2821f15ea2e345c7888b16e114d603d82d68a63) (ReplayFast.packedGroup 6 0x74c5b18aef0aaa2d245b38795010209fc1048f0683a7017c3c681d2841b26a410e405f801e1fa41bb804109c613842bf8551200a1e543c285c513321d7441b811d133e26243c6805e83a7241c4cc875d113a07644c3899e818b10e43dc814903ca1294253800f09c2166c20880c515de2d7c5a4860516b608445ae40c5920e16242bb8225018a26640c386db1072089c0e9841f1136267c0228af316fe18bc5a541d3920e15dc2bf85dd0b1208940628999001e0d1419884e109c6139c2fa8da5036a074c2418631133e1a14413820d05f21f3a208c59b09c226a42ad89270aee15fc2ee80c508221d74318c999001e138408e8483133e2674463443983ca129421c86630afe15dc3184663801e1384271825d0aa118c62ec8519801e0d1419885190b8f11d42104439887216242bb82250446166e007857f09c215dc27185078bbe154223ac00f09c2138c344847483cb05340a584e109ce079475782531e32141c18b822f11d2166a283cf1909c2139c757899513321ffc4748385868a00dc5b5891f070911ce1a28037070b1e3470b41e589b2003c2bf858909c215dc27185df087215440f28f190ffe09120f2c345066216242bb80a3014a088407681e508e60e1421a8f9289d709fc518405f80be26240c386df0e5e0e9c488405f868a00dc02f8e170e760e9c5b14475801e138427186908873003c2bf84e10aee138c2ef85510822204451f43fd85f6212a151c3fd10a908c61f08bd083b308c40ec81cd170108c65ce81cb170d089e57b8507169d00560e88226801f08c427084e7002a182c00782a31d5e16243c886230f29003e21c800f003a11d4232901488eb08c44d3801508722bf44054439846217f42fa80150cc6003c1c1879108da205a00ac00f0cbe00544d485f5026a08c42fe845b08d611d46c7821d028e1f7a10ec21d087100561668014890f11cc0c8c31502f500560c88231108608c44d3800f03d204d410e80cd090e0dfc00a8473099e05f2243c00f046207a44d3821d019a197c3ff884916d61e3409a875b08a60d1401b846b121211cc3d04439868a13845d48bdd1602222c5bd4191801e13440c88231134e003c32f87ff062a212412585550f1a003c32f834506622abc01b84e309ca116c318845312121b2c08c8eb11629092e2bf85891e32092a0c8c231134e0874066814b001e08c40f481350bfa17d423584cb08ea11cc0c8443396d61b2c597420d8c161384151855b1b4a13ac10685c7090508c611885fd0bea1f6c331800f068a00dc27184e508b618c424384530ffe23645b5878d1c2e04646c78b44846310cc00787db0aee15fc2ed823106fe1a5c0ac4433801e134411842238872088a118c7db0bfa17d43318231059a10ca118c4110afe15dc2ef84e1046228c23edc867001d1e8608f811916291ce64d482228d970d1401b878d023e385a332c11f024a2c822cdc34516d62f1c5bd8b2f16aa2e840e8859b1771088e2c4857704460d1419884e10f4108c61a2886116f5010602082311229155610e834509c22632275c34509c22bdc5ba84eb174910e61a283310aee139c0f286ca818b1e345b180c516b5003e3ed8665001e04c416687fa801f10e40ac800f0bfa17d433087990aee19942c487e304420b3439c4439801e17f427084e30bea1334330843903da15541d589231f7211cc1fe88550b9519962fe85f50cca003c3fc81310bfa138427185f50cc210e40f68555075620f423980490fbd22ee45d8344801f17f42fa800f0cc91fee06e8603020a05243bb400f801e1fec0a484da8ff7266c0aa84a5001e0b343fd445196ca2cd42288b608ff726a44cc84e309ce369441b811d1f56261c4cf89890ff60c544d0816502b62d424d0cb37038e2ce24cfc345006e1ae470b883916c62d247d48aee9337003c0a684da93132d5c0e38b58923f2dec0e38b888ff70d1401b81871c2e1b6c3fd883915ea141c5a6400f801e136c0a587f98c920d143fc8bd0823b247c08e49079312241c5b24041808e01045864999868a0d941b38bc0932b2c7458b400f868a2f441b38649068a2f445e38b2f001e2c02494c9d712521c3453f498f9506294c54987f514f126365ab8b5f15de222c5b349898252049c5ae411d96ca047459a4987808a010c59c4911970a071c5bb47fb839e07245b747a18ff61e8448847218afe15dc39085da8e83019c03287408e431fac2ef405180a242d20bac5bb117d05a65fc8ccd041e33ba08dc11b024a317a0afc17502d2057c60745358b3e401a1d2c5e103da16ec7068535117d0d3e1af834f0e420e9229ac0790a6922fe2f08f4f0bbd22ee1ae8367176d1b0e3618a488f9722fc45d87cb1949260e7bf8650916b073445a498188422bf4413497f920a240c5f5497b8afa35b24bbc36106ce34724b5c60d08811c66098871892b325644ca48bf824e22fa230c121024a30e222fc46108be01f2407c80f088118e631c8a9692b703644de495992fa03644ac495581b229f220cc5b9083110fe30c843e92a3398c4b5473f8b3e1cfa4a7c94f096612bc52b494f94be12e4550444f8a4a113a4a4ca7501b22a8a3b6c5250ed91c7606c8a608c67004c48b41ff957218cc53c41c183fe0702342c68515ad193606c8a068b93097c3b542bd84e63acc6d082bc8a1b004c4d7434b948e036450a40f98b2a))) (q (ReplayFast.packedGroup 6 0xb94181888d05a20c6c12187130f3606e40ca868708721ecc3d583af0ef21d5c3c18263149d05fe3c3859112260bbc19c830305a21f940bf433985de271448d813921390bbe4ed830513b61c3449742e592161c344da42ad8b3a243a154c8ff012d0a762a683ab07520a7448e421d902a359c3de8f0912c5060653f89e301b228fa0bfc3b5140905b600989b4812f05b409d816d012e127425284911afe147450483111bde2b0c4dc80d9067224fa0bcc71d139505b604b816d030205e42538491076635fc5228a2101b23ad425889c30e8611e41774179894a129c509416d812e05e40b684a5147e05fc3608a0e82db025c0b68181898a190c74484d9077e0f3c1b98a650dee0f320b6c0971bde06046c984ab064616540b64181812e05e425284911af619045088a07041a28320bfc30f0e921aa20bccd7f012d05b638189b28277129c24e8a2a812f129c24e80971456025c24e8a270276025c24e84a509220874154851d21821eac6a18deb095642cc181817902da05fc0c08c850bca317a154c03b0b5e27541848019124a3b94198421d8276025c24e84a50922087401dc61d0075087675b83308277025c24e8a2c812f12942538491012e04ec10e89c3212e284a10ec21d137e425c507421d8b2a0aa41d9871704390aa64da813903c9055e09c861d04e20be434384130f5615c4172413b812e12942538a49142a0c8c4e24097894a129c248809702763adc0ab83b305520ab452042a982ae12dc18582a8855b3a5c51f413b8922129c2528097142a292452182ad21821eac3ab848e812f127409d809685530ecc2d78453055225ca229c5af0a65055e509896511ca283a09dc63f05e2352c035813b0bf218340ab825904b6395433082d5101d025e6a5806b0bf218040ab866105aa025c26484d888a318cc47e41c1838228fa222c64d143d0a76452829c887b0c2c47a4231897e08c20eec1dd01d5003e0078f528433003c10c4439801e1742116c00f045910ce00788aa8843003c2b2441f801e21da06fc00f01bd1046007888e8127003c0494405801e14421fbc00f0dd90e66007843c847f003c11f4395801e1f9a14dc00f0535039600780e48723003c1fb4385801e36521bfc00f0b1d0dde007860e86eb16540c240a981520e621b4c2c9059620f21abc4b50e050d164a489dc866329fc472897c855b184c30e8a9c855309bc151c6711ae50a7618a866680a70db40e6805284ff0454089802300e202ba125c639147d08c625e8a54844f377c0bd4223802626fa10ec9c50423374c4d9420d8c2643043d887670cda16b429582ad0d55079625b847a83b322f47fc41d3801e032423e41c18a92275a0c7c5c1114d057e5738add153d055e2fc893482530c0c0af40998132240a090c12908c104762e081c081db129c14e40d7810241d2062c18f110902062b384768033167400c404189762262007c0410102048426780c5009e012430485fd088a003c3a0804b16822c3c5dd839517b1020600780410e8215fc2bb85d90101031600784e109c621bc431852910b90206020811d0092013c0078741161e23c442240419012035c020808102ae15dc2bf85db018a0dfc40b8133119a22740764157801e047421040d781ae010604084e309ca0dd40e9857f0aee01045b385d9023b003c27184e104fe28c44568a3880831e340e9804107ae15fc2bb85d9068a0cc4557800f09c2138c5ee8bc704fe0762020c1d30afe15dc2ec8157001e010408e842083b3003c1a284e109c60e9c5188a390e6e22b43928f491775074e040800f0afe13842bb84e30fde141a08ec00f09c2138c3428475133a1b4a020c0410f3902060208345006e17f42bf857709aa136c49188bb03a6152c1d481e5098a1a941068d8f106e047440c80810bb63b04117881103b237cc3a8847308a1083602084db03a6152c2bf8825010212220f2c04109b61e7426a89230bfa18240f288ef0991079602084db0f3a135449185fd0c12132422081530de205620e9c60300821ddc1a281570462003c2e3415780822f5a040c00f01010486476800f0e82013c026804b09c62f445a287fd115e2ef2020c041009e012c00785fd0c12129409084450f260a8a090c00f00821d04027804b00ce138426584cd09fa23b4090885502ae230c4ce88ce824323b40078741009e012c27084e31162232446d88ad02ad03b61a2803716d62f745c485050f1a19941b486e111ad035e00784e109c602042a840c581a20dfc41a40818fd61f5202fc12101ad010602f8081018a1e64268814d01da241c18b822f03b22dac49188bb008211ca076c7990419020602f80c509a213842738081124622ec020826904ca1e140d889950709031600780ed018a003c27084e30aa2053439c831c81db017c0078081018b1c8418e408189a2101428c405f8afe017c00784e10aee138c04087ef0bb22f744ce84ea810302042bf805f001e1624270857709c63d342a8822504460c72040c14d00be15dc2bf800f0c16138427380811d5e1fbc15485d91302020418a8ac30ffe092a040c05f0aee15fc265800f068a0cc427084e309ce3d342a88aaf063a052c0408f191f5624ac474843281030c7400784e309c215441a28331155e028c0768b1906ae24ac22983910d962daa02fc999001e138427181e508720524062805f041a) (q (ReplayFast.packedGroup 6 0xabc0218933017e2e545c88e17061e061c1898bf30db61b7c41c872f1dde02741d183a70b2e021404190410b623502189c1cd047a3362187c0711e4a0252177c033006231040a38bf2854f0dac1af836519ee33cc6788149884e2d1a06dc0e31caa0522038c0711caa0c72038c0e31916057460e80db1882008c1538cf7009602bc03880cb19ea0dac089840b0daa03f467c42ed893a136a153c72d054d0abe05880ae854f04bc67d81610d76322a05fc119023e31943ae8c40810f02fc55880868547132c07e429d8bae136a0f4c3ab0a2d05fe22d863f02fe19ac2fb88e30cce07a42f083a90756172a0f4c45b02fe199c0f4863f0cd617dc47182d501fa20f426d417f82fe0c0422d829d0276136a14ec17f08b60a72114c62b08b61294736417f8a7e1be4180845b0b02008400d817f0f3e0f2c1c7887b05461334007822903de21d4337884d108a218c42e88590926206c2db84df0b322242151c45b07960c0443d804b0c7e013c22083af09b6124442288590616359a141c04b02dd09264de89d313aa1fd44e3423187c6113210fcc1b0562302210ec10d1e0503960728dae83f703f426a41f19942339c0b581491835079622d808a82ff012c6924169882e103463c40f99a52103c63a40d781ca0452040c081054503166bb8017018a035c3ac8a1081af035c4418ef30d16428c85e824912ca18442488a0904de0ee40f240d781ae129c3ac90e3219a259477d890a81af129c3ac8e63141503166bb8017018a41848798a3e818b005c1d88d770b5e031406b84490aa5035e1d8866f10de28a44288d69138228cc183827309ba188446e87bd1b8103162d78017076235dc33784af018a129c7318fb7146600fc6dd40c5895e0ec430b84491bd60f443de87450ece3aec21f8651055e035c24890e312a1005e0628a2102d207c450e817f143e03e45118941136e031451084a7002e398c3ac823114320a0c50341f1818a43cc510417f818a08720b4c3bb12cd03e60628a2105da26dc6bb8a1f0eb21932062c855018a288c0b489b701f205fc17d890d03e2087c50e41f1818a288c07c8169136e022c005877b088905fe0b489b702fe0a9c0fd8a1f0c263fc20bfc2ef143a03145118169136e19dc0f8817f12190bbe0b489b701f207ec50f800b0c990a9e07c80c5144621542ca859d143a243410fc5bb076d07ee07c80c514461dec0fd821f0b3228620fdc0c5144627e431d80f90bce1dec503808b03f628742788a1681f3031451180f91afe287a07cc2a7143a27e42d88169136e259c17c80c51446214c42780f91cd2286a153c967054e24340b489b703e2167417c861f1fe10aa632086ae854f0314511867702ff0c440bf4169818a288c0b48a1d064e0896300831282d305a40628a230b2a0c3c70689f9143616c41128a1f1d0214ac72f878f037209342514225818a35fc5114169818a288c309861f143e1d1c4b340c5818a26dc1398941044a287418588550902259c1538a07215623ac48640c5844a287412e8225143a0bbc2cf8575055224341858eb7061a1c7c0628f1902d10bbe1128a1d05cb1c7c3c38e3b0cf50aa61128a1d061a426a112c6b50f761acc1128967090235444db8ac912190a963ae816e844b08944db8855001620fc5038fe7142d089635a87bb1aae25047628ee51219087e42a84ff0116287210ecd771441079625780d683bb16846bd87871b2617c4266907a834f053c07e845d08b2134401d85e30a4a13443c38591122623fc24e8455088e12440d3843b03ba3f9c17241dd8a3a08720d3c6131cb106564bd8244829f03f4265803b094a14b475881dc82930c5c119831c81d725342f040e9929e2b32035c61d218100ee1548097007611b4235806a80db0ec413d85530e8615a46a4406b906201aa01dc2a9012e132c720849d0552025c236846b08ca116c26884cb0922053c036803b032a2714075830501d103ae17784b114f503a630e82731e260ff449c403b9d6212440be80eb026e05242d481e501d2358401d833080db1244154809708b6119424e84d108d611b40a7886d00da27c454c83230329053e4188ee303ee172c0a786f280db253c036414f9062172477186590cba0b4c1aa821f044a15e42d384050366069c0a7406d925218744df832300da24f2118ca5d054a08c2154c0fd08da11ac268881710ce178a152c4b714b9098e56780d913cd03f60ab80970276098c2668de90c020ea41b4831d01fa0a92131c13b012e13646bd869f04ba0c620abc0970276055c6c984cd0eaa0c4412e83a482af35fc09dc4a702ae29240ab84a5094e284c04b8157094e124409d88ff07661c5c4e1413b8276055e04b84a502ae098c47f843a81fb03f440b42638552025c13185a304ca16f40fb85f3076e4394110426382ae129413182e5936a0ab60098a1084c7055c24e84911fce187415686810f56350c77c84bf02f108764f2806d127d055e04b849d094a12441548157043905fe0bf8912843b239c10e829d1225087643e81950b7a097473b879b1372243c18483fc832b2a144a1874b13d1055e04b8157053a13620bfc3991c76384a0abc0970552127425284a7092213342558d5f04ba1e1c2f085910a7e05fc0ca88e710e618741d984ab043a26f40ab896c832b09742f0853f0a9e14943c3859112f616f439f89130b02) (ReplayFast.packedGroup 6 0x284403389b503de004c50a41ef860207ba033c1ef0c8a019c1938a1480cf19140c5827507ee28241ca83af00ce12dc3af8d99026e0c0c34c87bb1ba20b0c23f41ef844228540f78a070072284412285ff002626d412b859d070d095e00989b5061612f430986371dcd09160c587d7141616645038221142a12f401c8a110026043477c89b50f7a09d41ca87450c2a0ebc2e6842284430aa40f7c9f714120e2450384b100722844309866d0442285426486950ac216dc5ed87bf0f7637447d08137027226d43af8d1503de19fc2b942218c820e2425883b9007228443098327136a04e48538fa0807314fc31e84191c52284c01c8a151fb638c4357817f1412281c4fb8389044225940c583dd099e08bc2f042219c620c0c7ed84ab04421f144da4221827209c417c829f1f4100e601c89b50a7e0882120c5e109b609ac134806084430c3412e81a10bc100e620c8a130b7214fc244890b00d23cf42c580391415086e4da8d77055906fe2dc8543037e3b4a102c25d0f0e178441082ce83f7126426a400980120a8a0fcc00903f50736004849e8043002401041a78012069a09dc0090275071e004836882af00240ab40fd801203f204bc009012d053e004814e8077002401d41c58012117a0dbc0090e5106c60048260835f002414b41ad801209e20d0c0090a990656004856e831b00240d6418980120cf20b4c0090409044600483d28203002441e40bf801220ca05bc0090201027600482f280fb00244184067801220aa032c00904bd018e004882280c3002440e404d8012205a025c00908850126004807c8037172c004c063003621d40048065009a01240258067017e0904088883b04a604dc18487f305c638143e1806080cf002403280b700ce0c0c0b4883b021a004c1398a3f013a236c40a87bd0f7624046ab82b90dde0afc77187f282d30c0c05b804d0092062412e85bd048a1e0429280610f7e1eec3bc8d5702d2373c0c681951059063603287ed013a06320cac30305be01820b4c82f1d8a1f62030c06500ce1a62004c0090b8a018200dc06700ca0124025830d003610f20a2c119024e31e200dc01b00ca1a4c6fd84c8816f006c00b4067803605a200ec5930a1d006e025801b009205f200dc0670012007400d84cf098202dc6a5814482d321fc03240f982d203e20c6c7d100261fda0c4c1f704ae16f4664406580ca21ea033c04905050196032800900c3018403383ac80130024422406380c6018400e84a707761d64866860681cb129429b404f8b7a0652004c049009e399c004804b07e2058c1c98c7481a334041c98cfe817f01340249098816f013c025860112d5027631e893080cb16ec3b0804900ca09741888e52813305545318158812b27bc4d582f71295023e0fc85f30b7a3c942d1825715660634110408788ce1692042c12501822102040ccad113e324202bc625076609bc040403d81ca10bc758402f88ae022a010c635005e0cec29a401f89b6135c1c28f548013308460b804f1852007c0328009010a30640d78df7041213a401e8be5120a021c5ff8021184e0c8402b804f1852309c1ae82090096302408c80050f4500860268c1b09f630cc0e68020810f00c46fb84e900ca007c0d782090096302408c804f1852013460d80050f4e0f5c0438c2709f60fe46198c2d039a105416e4087809e30a43d3809507ae00c40028321066e1ba402b86b8807b00240428c191bee019400f81af009a306c0258c09043601c40e480c1007a023c5ff403d809630240278c290042309c1ae803d02de0f9c0a58c2e8043013c614804b1812008403384fb067e30cc1eb88c4810b012c6048119009e30a40268c1b00c6019401a81c7010e309c04c809d17fe215c04282090da202dc3a68c2a813b012c604808f828e023a04cc087184e013460d81c7006a00240258c090232013c614800517ca2414109885717fe1e9c1eb809507f224646164087809a306c0e3804b181204640278c29000a0d740438be5120a084c3d14087810e02745ff4087809a306c0258c0900c601840328067013100260268c1b00963024031806100ca019c05f8bff001224140608071010e306404cc857041211a2043c01b11510026140804b181202fc5ff80f10da21c9c36486cf0066046404c8c1f009e30a40268c1b0042001445a8c3301a2306414981890d723cec6138321001213a419a4009809a306c0e480710132307c0278c29003e01940d88eaf04122f9404380091fae197c6164189809e30a4031802100ca2c4c1ae835f06c2309c6158c2d1aa613ec32a839081a30a040258c09017e2ffc07886d10dca00cc08c804f1852013460d806300ca00140e38189116e06843a68df317ca13a4615835d1f8e309a05fc2810096302408c8099183e013c614804d1836008403382990206306405f809d17ca084c254835d067e309a05fc905013b051c1414099809a012c10f409586ba0d8461383f91859023e0ad8c0e8013071400481c9183e01c41c080d1090d00261b08c17023e0264018800503961ae4370800907ae0f946138f1b18320a245cb84e91ef500260028099182e047c01886b90dd220e46f986d11f9a1afc1a08c1900120a040f3809b04120f540db8c2709d20cda042c28b01e1020e1fa837680e3328c0388351012a0bbc632816719f63f4467a82a7011e)))) (q (q (ReplayFast.packedGroup 6 0x438c33a8759128a1a340b385f10bf2130409e808302b220943f18240810740dc04180a8848314b40ad41679aaa4214347403b8a8e00ec0b341519e0a363c0a8406f8ece1bf4878901700dd03f601d80fc8437132c04b41f58486130c10d40418bde01020a4c4c1093a3e1c120849d1f0e13040a481f48487130424e824309ad01960328ae28487065c71d84c102fa171424e84c11f0e2eb426986ba84832eb40fc423f88aa022a0dfc273060a06fa118c5630e023c0a0dfc3b90ada06fc1dc90a6825336042a0853b02520aaa10fc0110d61024e2de80928437022c0fc420588b607e2094c2cb05920122040c1290101080e66f885e8393075c0e48ce8832706c4801416781aa199a049c203012608fc12340e181c203a2041d01507f6020a098c131206d056e04b84da81ab035409d415782fe0b54169815702023d5409d415785aa040412041499fa205f201dcf990076132c7ed8a4902fe1194268803b093a005c78a8447003e1784292853f147a1a74501413b81fa136a08bc52705d503ce268809681bf25dc68f835d1a51037617c801481b7007c18e849101b6178432f84da81b7007c18e80d585aa0b4c080401f803e01861888e30803f09ac134801f00c10216339892c80df18641464063843e307a030c06102760a74333401f84d209ac166801f00c2055c031401f85aa09a40804015840a007c6888015188a01bc04283e301fa344a042c01f1a22036c6368015188a03545d5812306d60d9c1b783610462343c6858d171a1a3cfc289819319ba0ad4684841f0e0901be00f8d1101b631b400a8c4501aa045c021840b082a343406e80f30da20214595806e810b021465440dd803e344406d8c6d082a343420580150489021606d8c6d0e0a05940428d08803f32a412180db18da005462281170066010c38281651a1208cc03880dd1c2e32a406d8c6d02b6323c00f8d0f02ce34541af83651a1a052468540dd839208f466e401f9fa2007a042c233047a09540384015802a0f5c12b80db18da32a408c8243094a09b45fb808507f2133c6858d8b1a1d021665480db18da136c00f8fd104bd01be5a38d0a803f036c382401581b631b4654825f002a344406d8c6d1952046402180dd028e2fdc01880bb02ca1c146848fd10466343c038836b010a33f47a88ccb00de237a00acca901b631b412f801f1a160dec12b84cf1a1e132c09980db18da2eac0a380dd084a0264130832919fa005410d8f711b020ac466e401586f604cc237818b01b631b45d580df08663ca46658d0d06be0052130c25701ba036c21484c1072a16a4382401f9952036c636826104ae133c68784cb06ca00dc654824301b631b408c804317562fdc0aa809901ba062c0b287051a1208cc038808519fa0a5400f8f511a2e01bc0eb87a284db036c6368ca904c3051c12fc15b191d095e06d8c6d1952059c68a4205848632a206dcca9040a3454838816101b6323a12ac1c919b909165a3906e840b08146ef82051b1e32a4647815d21123082102c75d085610d46868ca90486311468883611952049c20582050012344a121c0bb016a161c5fb40f1812e135200ac03506f632a41218bab008603c4099846f0c92056c64780dd0652041467e8281002903c6622837b1952046402182431756091409a8f5508de345c12a86590cba12b419f83770da205940ad80f11a12323c14082e906f90916622819919fa38bc7a1877c8487030c2678d0e84630d841b38d0d064a342a114ca2909262912110c04706c2021210dc63d0c8a11ba0c9c3250a263cfc7d2851503260cac1bf42058e9e08c20eec95300160062033c6270a7a0b3403341db97ce2f940b18bea837f12c431640d781ae3ac43ae8f46834325142fc8d4a80af12dc02b41158c3e184c4b8800b147d044e6c78eb1022a044c3e98403080200ac03c8ea682db0f0c262822920ca3a246cf40c59e960552054c3bf09b5006605480191aba2852054c019142a35fc508831100723834506852b1b26130c42d4019803228440548eb702d902a600c8a1112ca186401c80a9136a0c341008dfb1a9e28241368601096e0b0418586991e2e1ef4292852b1202283487082b68153259401c85af05b20d0c10d8a12803335dc50980390b5e02a475b82cd136a0c2400c8ee3121502a64b28d771426187c01c830b09023f3c4da82fd1592242a033c6290a8a189c335901b1cfe0b4c79e8352807300e4507806703ba2852033c0391aee284450785a100260b944da4039807228345078067142a0c441808d93140e27dc26185b5069a17ec3998a0880cf019c5088a0f04ba16f400989b5061a1c7c75b82012136090c78c890b03b601ba033ca0f007228340bf8a0700ce26d43e28a150b6621e43df8779061a0684102406780ce35fc50a406780722834507817f140e12f418488150f76355c3de8901142609cc0868ec50572242c15f8ee28073283c0338221142a03144b28039142206fc4fb85b7097e09141ce810108ba07e40098d73098226d43df8a090e3e1cc41c480a8848b097484f8a0b007228442dc9005100a242c7f08a1305fa2352110c301018b031450a81ef8c821b9a062c0c51426281c4b289f70072284430c85b9097216dc6e387bf0f761dc43598d5112160994244909f0a4a282c24586a1050a38ca033ca0f00ce3bcc50940678072) (q (ReplayFast.packedGroup 6 0x947d540098012008c231846700fa0c62004c06100461ab42ff8d6f001217c41ff815b06f20dc2011c6ad044a35bc00484c30956170c7f48e0d0d4e0184011808b02aa01040ff806f00d20aa4059852b034101a6076806905123984149406f84c62822020c29700de28241a2851d02f20ec40478091158a09cc0204091941239844aa408f937a39844f2406f8b2a01a403789d906ae273a037c9bd0b2a14ac124850106ae02a2034c139060a3242011c297147e008c761809900d203640df8a7680d326f44e689df1ca2275a003c5c31c1a01d403d8091000d019e2e18fe91c1a177c0ba85e103c20b3a030c6a70075017672b827d1ca900ee1138080805f0294311401d803a26ec03389bd136600bc4e2824300de37e43de87bb0ece1acc03080190076129431a89c100d2005c38a895300ba35448788199089e23f2034c03b138200744dd89b300de019c4de802f138a37e43df8779156a128485b89be80bb090c30987670dfa254c440824b058210fc1d78997052100ee0308019136601bc03389bd005e27146fc87bb0d661efc3b787bd003a26ec2db82430c5200ec4df859500ba1244005846512a6092c1d7851b07fe059c3ae8d9f0c7e03e400b4061936601bc03389bd005e27146fc87bf0ef21ef41218de11372052400b834d05661bfa02ec243033603c4860403b81b6162c02e803b0a8e367c6c08266803b019c4de89b300c2220403489c100de090c30d802f138a37e476e87bf0f761dc43b786b31d22036c4df8f65003a0f7c1ce80e5003101be01789c50966023a034c06112a6090c30d8067137a00bc4e289b30b6e0b0429484a10d42005c259814913710186121802f138a26cc03389bd00d2270429484a1002e052438a8061137101a61218599005e271447382d10ed626fc181824d022d019e4d980670486065c4a9861f036626fc440802f138a16dc33681b7002e12e46e38e790f7a1eec2c8855f0b3216743cb89bb11fa0ec429d80190c6a04b40378b4700d227020dbc2430c3e00bc4e285b7029205fc4dc89c1096637843518e7900321ef42c88599137618d403741b3805e2714121830b1f9d065e033802f138a26cc2db8243032e26fc2ca800b003218746f08e79011f26e425c8149002d019e03389bf011e065e01789c5136616dc121825d02da167c4dd861b11ce270418e8319034e0afc0e3830309b6111c4c1416d84ba1e1c0e3831c811f019c4df824312a60bf447e85a307d6097484f8683011e06ca033c02f138a26cc2db80670486002c4a9861f110200bc4e2816d13820b0435a830b0f7a3c5c4808525056e0ae40dc810d0dd6005a0b6c02f138a090c2ca85c50c7a11940b381f90f1612ac3db4067805e271412189b3003237844dc8149002e0ec403389b90292005c00c802f138a41844e041678c5611943308f8f02b503c630e81dc80c3378400c402f81e2005c01783c1137226cc03081ef137901861a685b50e660c442fd402f937e00bc0fa89b8805f26fc030849101e2005c086802f1382090c04584930032002c089895309b60b041df816705ae31a2030c02f1382090c30980f1002e430410687ab137a1d5c2df86411efa26cc0fe89b8805f00bc03089be81e303c418089be81e305b44dc82430b8a165426289b301e20d5c11f801882db131c4df81fb032d00be121816d1372019c1d983b9003200bc00b416d8b8a079426180f0805f00bc0b6406780ce35fc4e2406780ce006433681b7002e052455e85031372254c440861f136612cc3518edd0f7a26f401f853d137506de03380190cda26cc25c8dc70f7a1d1400589530c3e00fc78489bb083626f2033cd7f138a06dc22d8066836f35fc4e285c5036e03c426080679366019c00b41b7938a16544dc84930421019e30e83d70b62165433684b91b8e0ac473c87bf0f7a26f431e80671376137446e888107b206dc29287dd11f90ac61a684b91bd63b7470482cd110107ee0fd85830ee617141ed41fb898608fc0fd42af850e22ca156ce3d1c8e3c7209ac383026a0122125c66d13d9008e011824a8453008c114409580460252131c02304c5057e011815e8557008c36142a98046263a0ffc02303fd0a9e011850c8547008c363429f80460b8214ec02308110a5e0118e34852b008c40f429380462742146c02314890a2601189f28507008c4af427980462a7a13ac02315cd09b60118aba84d7008c4fa426980462922130c0231361097e01188f884af008c501425580462902123c0231455091601189728487008c4e14241804628f2116c02310e106f60118a348343008c54d40b380462a4a03fc07f01661b1404d418192e206846ae8180834325c44608971034206f48308956837b008c0d0895f1fce05244ac41a18d2625c40c0801312e106064b080d9130905567e884da81db008c4ad8ae0809b16f402681bc808f011c0218422810b0ec43108084819f09c42f540c59a0634141f18c428153296452580d91391026631d8180810704bc21581508047129c01184db094e0eec6bb87590132020c06685208107129c49d822d1049008e25390cd01520684871867521e61d644a285f10bf2033c3f180c502b2008c04140cf8eb243cc253815302aa033c1df80ec845b04cc07640a98936428c0544093845a024c7b740a9927602a20b3c07b00e60eb2054cd770936) (ReplayFast.packedGroup 6 0x2adc24c846510d609cc52b80ef0d2a1ef437e80011316007c30f82f9057e0a3a028c7011202355c3de856b1b6100e601a8038808b16dc2d98a68806b00d4028800700c6290a01ac05504aa0ef401a8051000e011402a80e91486095402b806d088e13240fc40578002264a01ac051021a011412a8035029e007c7c98c6a806b001c521805700aa0954028803513c60bf4564893c80ab004402a4063a0c228fa02ac045000e21b402a89df0762038452182550c3a19b477c87bd0e8a42e451f800112ba3c2401f89bd083627aa02ac0071486011402a87010f761a5452b827300bf043402dc2b9057e007a02ac49d008a095400b805500b3377c3ae815280ab09cc30e866d076204345a1879680a3005c022cd5d04aa00f47f38a42807b0524513401f803e0c7201ac2f905cd00063b5800105a100ce1d48846803f000418b4011817e050c3a48168800308cc01a80050002007c1178091002a0c54129875d006604840088b6d17162cc45e980b503960152019c12f1b5e043c02240118002078c18a8253003e1d740b984e904ba00d41178091006630ec61f8c4b02ba05ac0e58c37189a1aec6ef8435086e01e42058c4707e60d843d78559189e142c32580110efe14e2019c01f0eba0244090803504ba094c11a822b007a00040f1831502e60c34002822f0066014465a8ce302ba05ac0e58c951a6a1aec6ef8435086e01e42058d2907e61ebc2ac8d3706c6087a028c015050e00cc3ae8121000a09dc0288055039632240f88ce91bbe10dc27a84f9082101561438055055e112c39e40558066385a028c0330242328404281cb09f632bc17a8367068100f63ae80b5017232cc0798842806b000400f822f03c6024400a8315182e2c4c1298c1b024a072c186875d02e62ffc143803d185a00d44bf8099034500f6097803d1d62043c31a8629030101160148fd8806b00cc0028277186613ec613836707ca0d0200fc253006a024418a825b04ba08bc1198045003e25fc08d8c5f17ce318c01881cb02fa133c0c38c790dba0ccc6cb8c74808b00d4119897f000a08bc12d8091023600040f18315008a30245f38c6318ee00c40e580510d7220e47d8405186b60dac1b68365009231e44a38c73026613ec3e34045846608bc18a801f803e058c0314035819a08cc053816e80030c54022800100a2007e11788948003011418a83110122094c00f805900b600045f580cd00aa005464e8285006a2db465a808506d60d846598cb11796023c0078d9680a30244022831500a20c44129801f00b2016c0008beb019a0d6c5b6812f175a012404d81eb19660db465d405180a2011418a83110122094c00f805900b600045f58147046605ba028c045062a0c440488253003e016402d800117d6033402a835b002a327414280351b1e04ac02481eb197602141b1842d1961000664e81d1002a0a1410980010e0e0b1c324809305b2014400982a102061fc200fc045062a007c15087c90eba225200fc091002a011464e828504a60c4418a8303049a017c12f88fb01260b64028809f003e23dc2ca82eb0a4a199c18a825b04b208bc0e28eb11129017e0488045193a0054142825306220c5410a820b00be08cc60b830d04c20c0c126825d0506025411782a70b5e0bac44a87890a4a05dc333872d1971017e02f801505f6011464e821504a60c441198c1701720c34126829f04ba20342d788290d69017e00a82fb008a32741098beb042a024414281d1006a094c188831506060934186829f1006017c12e880d045e0bac44a85250eba07cc042405f82960534642805f187501161298045014601f404b830d0466024418883150606093412e822f015901f605d83150542028c0228091002a08cc054807d0eba051c1ad80b281770c5484740b3800a074401a81250d7200040ed40ad800a1eb405681f103be1cb40718ce30fc20d8467040ad802a04940c3829f03a20a1436d86dd0dc21c245cb82c71ec601444068094812f028c048804504ba08cc002816f0eba054c3d6835b00fa04bc04b40a984660c5415282a0814708cc4bf8253034602d404c409b82a610840794099967e02240b78c0f0eba05840a984cd186100063708839050a084c000809a808b024400a8315045e32f4022825d0466026460c81630152318403c812b025e30f40518ccf00660a1c0718ddf02d609dc6688cd3086e1f841f987af0f51028e0518c188153058c63086bb01470574643409f854625c204cc0b504663062049c015193a0a1417f871b0dc606743e48ca081230c546538099012208cc60f815d191a35c418a8ca701262fd400a82330112307c0a580b5028e310c06288b3051622a46634091994e341c0b5809081270c54049809984661ada049c315194e02ec04981870db21b34119825d183e02b40ae816b191a341c07186bb0fc20efc068409383561d7446940918466307a047c58d0b0a15f410c4037806e080a045cd2b06b234ba040c17b1ae20202042cca7196a09dc65d406f817a027a030c76500c101a60ab846501a9019e32f80d480c32adc25d8a6e80971294081846703863aac0518103078e0f240ec804a80a3004c14f402380460a8a020c4dd0109008e17e82f7051100262d1826503ee16f40d283eb0be607a40949086800f0c440048e0d0cee0974003805100ce024c7b78755059e))) (q (q (ReplayFast.packedGroup 6 0x1c00a801f0152023c14f4011893a006c02980450022031c026c159003e040c38c4011800e009400d849d017e0044029803b099e03540508f1d008a016c28480b10282130423380e7009a01c41eb80d307e2051c00a801f042e0a7c0608281031606b407b832d063e399c1a78cb080b701cc06a80630149011600d80d5007600f418e403b80a6004424e83c5004a130433c8093108e0ab4037806d00b601dc07f80451e8e06245a38f730aae0dfc29182390075016e423849d0126065404d4053893a016c232886b0b56024c07f809c80370094260801b0087133c01c400d80e232dc6978d0518f634840ea80430019006e292849d09b601e4037806b00e2127426d8053073a024c01284c1019a0234324801b00fa02ec68283ed011632dc1108d32811b127405f80250982001c04a826b04da09d40af82610ce609c40464095893a02fc01284c1000e19b400e8a47002e25d41388449011b2f3c834406b893a00942618279017e276c06680dd1309011e01280c3017e130c26080470032136c05683811f9202540a880cb0f9a41ac0b783e3027a085c08280010875011e00c85af004a149426084ab08e2005c6b987bf0ede01ac023808d06e9011e29285af1ae61ef43b387a507621d1402387bf0ede1dc4146822d04ae125c2508763048214f414e81bd030a0aec31084ed09de0e7c1d083e1039e107408486bc80d7009426080170a4a16bc2558d730f7a1d9c3d287bb0d661efc3b7806b051a095c25082410a7a0a74046818480531f34782832e804b052424e80290222009405780cb09ad00a60be811100524044746408d873a02e203dc01d04e2225a032c57b03a638ec050405d862e01740c84061809a126426d404d89320f14231846508ce013406c8065016a0264028808d00c2079c2ab8fa70c6a17a2032c065009b119423184990cf211c41eb820900f612146b88087009a02261f881db0f9a1254558407b88ce130424c807b02a205ba03dcf1d071a34f4385404d855a39240fb804d00e601ec0c7809e80cb0364044846708c6002c00f80651e5a013206ccf250982126406bc88702dd03061e2867905360a641ea83ee817b02f40608bea806732dc63d81651a310046019801080cf019c00840d584ba0042004c009002103462e28166805f00bc00840cd82da0042025c04b0021031607e80108187171410d40bb81b60042034c069002102e62e2815a816b064c00840b382fe0042010c021002102b62e283be8157069c008404f809e004201cc039002102a60e38010801f003c00840a5917e0042051c97b002102862978010813f17141f4409b8faa004204cc1b10021025e27b8010812b171434b40938a960042048c6470021023e0d28010811b0b6c008408787320042042c101002101f6712801080f717142ac40798bae0042037c5d3002101b62e7801080c716f400840618b72004202dc54f002101561d5801080a70ea400840518bc20042026c4a507ae136c400846708aa01c406080531172047c028811f0099014e03888011b1e232c08c88d1028e0054470806f17be23ca028c8cb1e0a0234444404d818224da019c4630065012e03d804c808b1294043403d83da04d201cc25d01d500460038010806b040c0d4818d0316129402581590a6202942034011948600e4022803d002219a451f4011808a00f422a80510f96004425b82551df21eec35987bd0ece240437e840b061600d4324861300a609bc6a8843f21e23c0c45082b706de113408587530246067c14840538e2a25ba028c011096e00f477c87bd12021c54252830b020e1d743ba8a3f1e0625ba022c4a5008a1d7472b8152808b004425b8255007a3be43de8767007e045415f8a3f0c9e1c5448084550786102c1858051100e25bc0228a3904de142c15b4051807a1c5401f8255022a0afc51f840b0692011600884b71df21ef43b386510c9e24043df8731061600d4432886912de3afc4ff826f0b6e0e5c1cd82b7058a02ac029403f88aa12941e1863f0eea1d742208455094a18ac73680a10a0500f61858011096e095477c87bd12021d1400b83b9037609ec00e8447007a00fc4b7821d049628fc20d8a38807f12940818d63031a070c09f8b3f027500f600884b71df21ef412a8017077219b4518803f1d6e25ba008ca270022073402a804507820144086803d002221b412a8a3f006a01844f8805b04623ac426789ad18be31dc06188b3020630d2030c045044628fa02dc051021a004412a8045147e27c41188f671359015601e80110932044c1e08051021a018463e4051808a28fc01e89df00262ada008c045006a282400883c10381004601a8011141101160228011144d01166bf8055021a21b402884650089014601a89d715322944139805a808b0154086886d144e19e401e82550c56126443585ab01ae03bc5a3804513e229bc139805105721c0437d8001135a187c17c828e80a3043415f867d0c7a3c9c56f4045807a018402a810d10da01144e686950f7e1ef43bc89010e8a014415c82bf0cfa38fc31e876c80a317b475684231d8e1da2022c03d00c20154086886d04aa09cc0318045057e0b3415c897905f20142022c06300aa095433e863d008a21e43dd8d571d8a3b8c490406384e60154086886d00b71a543de80579202016a02aca27007a00d412a8a7713be) (ReplayFast.packedGroup 5 0xb0413889911eee28dc38886350dfa24041478f0301de3a9439a400d803a09c430f82f90006003c0068149002e1cd400a801300320ec4067870100bd00560018231148d004e00e800f001a12740a48113002e165417c84650b562d1c5d380f911450036001859504e2187c17c88131459000e0028015003a0034240801312d20c1c03d800302921c8c00b87bd021a015a009c015003a003424080130966258a009c01d002606ec00b4013803a0c1c006801500f610c400c8481002625c470587bf0ede18fc05985af0b2a034200ac01d00260c1c0068001002a16bc6e0859500161cac3de87bb0032245c3598f5d0452052400b80410762154c5198447008e03d200ac001003a004c1838273001a035418e82bf015204ec0518051007a00bc22882fb1d2a1c4470289010f6a005400c80391bba052411440158e2a006a006c00d002a004400085af048a09bc010869b0f7a1eec4808dd1000a007400f82bf1dfe005c0a48257048e00fc1038018804300542558025040a0a5200dceff002d00563498005055500460628069003d003600683070039003e182801c800b0c340028318801b0c0c18c8303000b0bc41008e4900b9000e01284c1093a016400682ed093a024c002800302de003c0b78159003e02a4098400f804a121433c8087014d003600280250982010a002c49d000600940068005099e020c007816e800b00141e2849d0006009426088470cb6363c07f816f010a012c05b4005804a00ac24e802d035e003c2678f67004e000c00684c101aa00ec03880051b1e070a002c97f000a076c835894700620dbc0eb801104a201fc0a28c16802308241078021036a224a007c137001a0f5c24e80031bf6004401284c1095611c400384db01ca020411b83030112007438782aa801b0f5c24e80031bf6004401284c109560034013802b005a0e2c0d78147026e005400784db01ca01842238081046e2b8c18182170d3201c402887bd0f8214943b386d7003e0afc3298017004603dc0c1400f8cf2021c59f400d893a000c01284c101ae0f1424e8025028e003403084cf0cb5003605b814100061f8c0538ae301ca01d408e805a8007000c15680c900aa03940288f25093a0132001c49d004a130406a8003001a055413f81708007009411d8f2501aa01c405e867900ca130400682ed02aa195c007848d047a147c0e485d50fa6093c06f803720e61bd47708002801b009479284c1001a13cc29680971c8e1574024400398be31ec6398be7024e0f84001400d817632dc01284c10cf2133c236802900ca039c0198c7b046604640488051068e019c00640118022127405f80d500a2)) (q (ReplayFast.packedGroup 1 0x2c01a810301f61cd406a891b038604dc17d8f190fc60af40dc804e80130034055861f003a0be4001800f0022291c1a580131236002400f40138006) (ReplayFast.packedGroup 0 0x18001000e09a2000c005000e0074001800912ea0004007834b0e2a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok23476 : (runProg 6 (evenMask 217) (s23476,get4 s23476 0) p23476).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H4_R1.H2 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z207 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z208 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z213 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z214 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z218 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z219 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z256 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z262 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z268 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z290 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z329 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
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
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z372 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z373 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z379 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z384 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z505 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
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
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z633 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z634 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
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
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z721 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z724 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z731 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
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
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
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
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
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
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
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
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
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
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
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
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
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
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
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
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2296 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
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
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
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
  have Z2600 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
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
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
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
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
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
  have Z2727 := (m.upC 52 0 [54, 60] (by decide))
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
  have Z2750 := (m.upC 52 1 [60, 20] (by decide))
  have Z2751 := (m.upC 52 1 [36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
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
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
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
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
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
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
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
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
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
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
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
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3934 := (m.poolC true [41] [1, 2] 0 1 (by decide))
  have Z3942 := (m.poolC true [44] [1, 2] 0 1 (by decide))
  have Z3966 := (m.poolC true [61] [1, 2] 0 1 (by decide))
  have Z4127 := (m.poolC true [21, 25] [2] 0 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4135 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4136 := (m.poolC true [21, 28] [2] 0 1 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4144 := (m.poolC true [21, 37] [2] 0 1 (by decide))
  have Z4146 := (m.poolC true [21, 38] [1] 1 0 (by decide))
  have Z4148 := (m.poolC true [21, 38] [2] 0 1 (by decide))
  have Z4149 := (m.poolC true [21, 41] [1] 0 0 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4151 := (m.poolC true [21, 41] [2] 0 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4160 := (m.poolC true [21, 44] [2] 0 1 (by decide))
  have Z4165 := (m.poolC true [21, 49] [1] 0 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4167 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4168 := (m.poolC true [21, 49] [2] 0 1 (by decide))
  have Z4172 := (m.poolC true [21, 50] [2] 0 1 (by decide))
  have Z4173 := (m.poolC true [21, 55] [1] 0 0 (by decide))
  have Z4175 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4176 := (m.poolC true [21, 55] [2] 0 1 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4180 := (m.poolC true [21, 59] [2] 0 1 (by decide))
  have Z4181 := (m.poolC true [21, 61] [1] 0 0 (by decide))
  have Z4183 := (m.poolC true [21, 61] [2] 0 0 (by decide))
  have Z4184 := (m.poolC true [21, 61] [2] 0 1 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [2] 0 0 (by decide))
  have Z4265 := (m.poolC true [25, 37] [1] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 37] [2] 0 0 (by decide))
  have Z4268 := (m.poolC true [25, 37] [2] 0 1 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4289 := (m.poolC true [25, 49] [1] 0 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [2] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [2] 0 1 (by decide))
  have Z4297 := (m.poolC true [25, 55] [1] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4305 := (m.poolC true [25, 61] [1] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 37] [2] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [2] 0 1 (by decide))
  have Z4404 := (m.poolC true [28, 50] [2] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4469 := (m.poolC true [37, 38] [1] 0 0 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4473 := (m.poolC true [37, 41] [1] 0 0 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4475 := (m.poolC true [37, 41] [2] 0 0 (by decide))
  have Z4476 := (m.poolC true [37, 41] [2] 0 1 (by decide))
  have Z4477 := (m.poolC true [37, 42] [1] 0 0 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4479 := (m.poolC true [37, 42] [2] 0 0 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4484 := (m.poolC true [37, 44] [2] 0 1 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4492 := (m.poolC true [37, 49] [2] 0 1 (by decide))
  have Z4493 := (m.poolC true [37, 50] [1] 0 0 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4497 := (m.poolC true [37, 55] [1] 0 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4499 := (m.poolC true [37, 55] [2] 0 0 (by decide))
  have Z4501 := (m.poolC true [37, 59] [1] 0 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4504 := (m.poolC true [37, 59] [2] 0 1 (by decide))
  have Z4505 := (m.poolC true [37, 61] [1] 0 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4509 := (m.poolC true [37, 62] [1] 0 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4514 := (m.poolC true [38, 41] [1] 1 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4522 := (m.poolC true [38, 44] [1] 1 0 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4543 := (m.poolC true [38, 59] [2] 0 0 (by decide))
  have Z4545 := (m.poolC true [38, 61] [1] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [1] 1 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [1] 1 0 (by decide))
  have Z4565 := (m.poolC true [41, 49] [1] 0 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [2] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [1] 1 0 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4580 := (m.poolC true [41, 59] [2] 0 1 (by decide))
  have Z4581 := (m.poolC true [41, 61] [1] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4597 := (m.poolC true [42, 49] [1] 0 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [2] 0 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [2] 0 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4613 := (m.poolC true [42, 61] [1] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4625 := (m.poolC true [44, 49] [1] 0 0 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 59] [2] 0 1 (by decide))
  have Z4685 := (m.poolC true [49, 61] [1] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4729 := (m.poolC true [61, 62] [1] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 38, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [37, 38, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [38, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [38, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6229 := (m.poolC false [10, 63] [48] 0 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6345 := (m.poolC false [15, 63] [48] 0 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [60] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6501 := (m.poolC false [27, 33] [48] 0 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6529 := (m.poolC false [27, 63] [48] 0 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6565 := (m.poolC false [29, 63] [48] 0 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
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
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6669 := (m.poolC false [39, 63] [48] 0 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6685 := (m.poolC false [43, 63] [48] 0 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6697 := (m.poolC false [45, 63] [48] 0 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6705 := (m.poolC false [46, 63] [48] 0 0 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 63] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  intro h15 h27 h38 h59 h64 h78 h87 h91 h94 h96 h102 h103 h112 h128
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u79 := (R u15 Z705 15)
  have u80 := (R u112 (R u96 (R u78 Z800 78) 96) 112)
  have u23 := (R u87 Z1129 87)
  have u32 := (R u96 Z1606 96)
  have u48 := (R u112 Z2454 112)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s23476 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z4258,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u117 (R u87 Z1064 87) 117),(R (R (R Z5660 u38 38) u102 102) u103 103),(R u117 (R u87 Z1064 87) 117),(R u117 (R u87 Z1064 87) 117)⟩,⟨Z2184,(R Z6902 u80 80),Z2184,Z2184⟩,(R u121 Z2938 121)⟩,⟨⟨(R u1 Z180 1),(R Z4522 u103 103),(R u1 Z180 1),(R u1 Z180 1)⟩,⟨Z1288,Z5765,Z1288,Z1288⟩,⟨Z2325,(R Z7298 u80 80),Z2325,Z2325⟩,(R Z3179 u64 64)⟩,⟨⟨Z482,Z5109,Z482,Z482⟩,⟨(R (R Z1526 u14 14) u32 32),(R (R Z6026 u64 64) u128 128),(R (R Z1526 u14 14) u32 32),(R (R Z1526 u14 14) u32 32)⟩,⟨Z2608,(R (R Z7722 u64 64) u128 128),Z2608,Z2608⟩,Z3574⟩,⟨⟨(R u15 Z725 15),Z5378,(R u15 Z725 15),(R u15 Z725 15)⟩,⟨(R u68 Z1863 68),Z6406,(R u68 Z1863 68),(R u68 Z1863 68)⟩,(R u117 Z2743 117),Z3797⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4297,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z1124 u94 94),(R (R Z5678 u38 38) u102 102),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R Z2214 u59 59),(R (R (R Z7000 u64 64) u94 94) u128 128),(R Z2214 u59 59),(R Z2214 u59 59)⟩,(R u57 Z2954 57)⟩,⟨⟨(R u78 Z256 78),Z4581,(R u78 Z256 78),(R u78 Z256 78)⟩,⟨(R Z1335 u94 94),Z5792,(R Z1335 u94 94),(R Z1335 u94 94)⟩,⟨(R u78 Z2384 78),(R (R (R Z7422 u64 64) u80 80) u128 128),(R u78 Z2384 78),(R u78 Z2384 78)⟩,Z3257⟩,⟨⟨(R u4 Z560 4),(R Z5144 u103 103),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R u1 Z1663 1),Z6126,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2663,(R (R Z7814 u64 64) u128 128),Z2663,Z2663⟩,Z3620⟩,⟨⟨Z888,Z5406,Z888,Z888⟩,⟨Z2040,(R (R Z6530 u64 64) u128 128),Z2040,Z2040⟩,(R u117 Z2781 117),Z3859⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R (R (R Z4469 u38 38) u102 102) u103 103),(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u87 Z1176 87),(R (R Z5703 u38 38) u102 102),(R u87 Z1176 87),(R u87 Z1176 87)⟩,⟨Z2239,(R (R Z7117 u64 64) u128 128),Z2239,Z2239⟩,(R u121 Z3036 121)⟩,⟨⟨(R u4 Z351 4),Z4674,(R u4 Z351 4),(R u4 Z351 4)⟩,⟨(R u27 Z1398 27),Z5827,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R u112 Z2428 112),Z7510,(R u112 Z2428 112),(R u112 Z2428 112)⟩,Z3357⟩,⟨⟨(R u78 Z634 78),Z5170,(R u78 Z634 78),(R u78 Z634 78)⟩,⟨(R Z1761 u102 102),Z6226,(R Z1761 u102 102),(R Z1761 u102 102)⟩,Z2698,Z3710⟩,⟨⟨(R u87 Z956 87),(R (R Z5529 u38 38) u102 102),(R u87 Z956 87),(R u87 Z956 87)⟩,⟨(R u57 Z2102 57),Z6654,(R u57 Z2102 57),(R u57 Z2102 57)⟩,(R u117 (R u87 Z2845 87) 117),Z3885⟩⟩,⟨⟨⟨(R u68 Z160 68),(R (R Z4494 u38 38) u102 102),(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z1221,(R Z5729 u103 103),Z1221,Z1221⟩,⟨Z2278,(R (R Z7214 u64 64) u128 128),Z2278,Z2278⟩,(R Z3099 u128 128)⟩,⟨⟨(R u65 Z422 65),Z4718,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1470,Z5866,Z1470,Z1470⟩,⟨(R u121 (R u117 Z2538 117) 121),(R (R Z7617 u64 64) u128 128),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3489⟩,⟨⟨(R u15 Z709 15),Z5339,(R u15 Z709 15),(R u15 Z709 15)⟩,⟨(R u4 Z1827 4),(R Z6322 u80 80),(R u4 Z1827 4),(R u4 Z1827 4)⟩,(R u53 Z2724 53),Z3741⟩,⟨⟨(R u68 Z1006 68),Z5557,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z2147,(R Z6716 u80 80),Z2147,Z2147⟩,(R Z2910 u128 128),Z4158⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z4267 u38 38) u102 102),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1076,(R (R Z5664 u38 38) u102 102),Z1076,Z1076⟩,⟨Z2188,(R (R Z6916 u64 64) u128 128),Z2188,Z2188⟩,(R u121 Z2942 121)⟩,⟨⟨(R u65 Z206 65),(R Z4543 u103 103),(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1302,Z5775,Z1302,Z1302⟩,⟨Z2344,(R (R Z7331 u64 64) u128 128),Z2344,Z2344⟩,(R Z3205 u128 128)⟩,⟨⟨(R u15 Z500 15),(R (R (R Z5127 u38 38) u102 102) u103 103),(R u15 Z500 15),(R u15 Z500 15)⟩,⟨(R u15 Z1569 15),Z6050,(R u15 Z1569 15),(R u15 Z1569 15)⟩,⟨Z2613,(R (R (R Z7740 u64 64) u94 94) u128 128),Z2613,Z2613⟩,Z3583⟩,⟨⟨(R u1 Z814 1),Z5385,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u53 Z1885 53),(R (R Z6446 u64 64) u128 128),(R u53 Z1885 53),(R u53 Z1885 53)⟩,(R u117 Z2748 117),Z3823⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4305,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z1128 u94 94),(R (R Z5684 u38 38) u102 102),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z2221,(R (R Z7021 u64 64) u128 128),Z2221,Z2221⟩,(R u121 Z2974 121)⟩,⟨⟨Z281,Z4597,Z281,Z281⟩,⟨(R Z1339 u94 94),Z5802,(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨(R u78 Z2393 78),(R (R (R (R Z7452 u64 64) u80 80) u94 94) u128 128),(R u78 Z2393 78),(R u78 Z2393 78)⟩,(R Z3261 u128 128)⟩,⟨⟨(R u4 Z566 4),Z5153,(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R u65 Z1694 65),Z6150,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2668,(R (R Z7826 u64 64) u128 128),Z2668,Z2668⟩,Z3641⟩,⟨⟨Z901,Z5412,Z901,Z901⟩,⟨(R u112 Z2073 112),(R (R (R Z6566 u64 64) u94 94) u128 128),(R u112 Z2073 112),(R u112 Z2073 112)⟩,(R u117 Z2788 117),Z3868⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R (R Z4474 u38 38) u102 102),(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u87 Z1180 87),(R (R Z5707 u38 38) u102 102),(R u87 Z1180 87),(R u87 Z1180 87)⟩,⟨Z2245,(R (R Z7162 u64 64) u128 128),Z2245,Z2245⟩,Z3052⟩,⟨⟨(R u68 Z366 68),Z4680,(R u68 Z366 68),(R u68 Z366 68)⟩,⟨(R u96 Z1431 96),Z5832,(R u96 Z1431 96),(R u96 Z1431 96)⟩,⟨(R (R Z2453 u79 79) u103 103),(R Z7522 u94 94),(R (R Z2453 u79 79) u103 103),(R (R Z2453 u79 79) u103 103)⟩,Z3376⟩,⟨⟨(R u78 Z685 78),Z5185,(R u78 Z685 78),(R u78 Z685 78)⟩,⟨Z1765,(R Z6234 u80 80),Z1765,Z1765⟩,Z2705,Z3722⟩,⟨⟨(R u4 Z976 4),(R Z5533 u103 103),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u121 Z2119 121),(R (R Z6672 u64 64) u128 128),(R u121 Z2119 121),(R u121 Z2119 121)⟩,(R Z2880 u64 64),Z3966⟩⟩,⟨⟨⟨(R u68 Z164 68),(R (R Z4499 u38 38) u102 102),(R u68 Z164 68),(R u68 Z164 68)⟩,⟨(R u96 Z1226 96),(R Z5743 u103 103),(R u96 Z1226 96),(R u96 Z1226 96)⟩,⟨Z2284,(R (R Z7247 u64 64) u128 128),Z2284,Z2284⟩,(R Z3104 u128 128)⟩,⟨⟨(R u65 Z430 65),Z4727,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1485,Z5954,Z1485,Z1485⟩,⟨Z2560,(R (R Z7632 u64 64) u128 128),Z2560,Z2560⟩,Z3498⟩,⟨⟨(R u15 Z713 15),(R (R Z5355 u38 38) u102 102),(R u15 Z713 15),(R u15 Z713 15)⟩,⟨(R u4 Z1834 4),(R (R (R Z6345 u64 64) u80 80) u128 128),(R u4 Z1834 4),(R u4 Z1834 4)⟩,(R u53 Z2728 53),Z3763⟩,⟨⟨(R u68 Z1013 68),Z5565,(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z2157,(R Z6787 u80 80),Z2157,Z2157⟩,(R u57 Z2926 57),Z4167⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4275,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1090,(R (R Z5669 u38 38) u102 102),Z1090,Z1090⟩,⟨Z2194,(R Z6937 u80 80),Z2194,Z2194⟩,Z2946⟩,⟨⟨(R u65 Z213 65),Z4565,(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1312,Z5780,Z1312,Z1312⟩,⟨Z2348,(R (R Z7369 u64 64) u128 128),Z2348,Z2348⟩,(R Z3209 u94 94)⟩,⟨⟨(R Z543 u91 91),(R (R Z5132 u38 38) u102 102),(R Z543 u91 91),(R Z543 u91 91)⟩,⟨(R u96 (R u87 Z1588 87) 96),(R (R Z6098 u64 64) u128 128),(R u96 (R u87 Z1588 87) 96),(R u96 (R u87 Z1588 87) 96)⟩,⟨(R Z2639 u59 59),(R (R (R Z7762 u64 64) u94 94) u128 128),(R Z2639 u59 59),(R Z2639 u59 59)⟩,Z3593⟩,⟨⟨(R u65 Z845 65),Z5391,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1982,(R (R Z6489 u64 64) u128 128),Z1982,Z1982⟩,Z2753,Z3829⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z4382,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u87 Z1161 87),(R (R Z5694 u38 38) u102 102),(R u87 Z1161 87),(R u87 Z1161 87)⟩,⟨Z2228,(R (R Z7035 u64 64) u128 128),Z2228,Z2228⟩,(R u121 Z2978 121)⟩,⟨⟨Z334,Z4608,Z334,Z334⟩,⟨(R u27 Z1349 27),Z5808,(R u27 Z1349 27),(R u27 Z1349 27)⟩,⟨(R u15 Z2414 15),(R (R (R Z7473 u64 64) u80 80) u128 128),(R u15 Z2414 15),(R u15 Z2414 15)⟩,Z3325⟩,⟨⟨(R u68 Z586 68),Z5157,(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1712,(R (R Z6168 u64 64) u128 128),Z1712,Z1712⟩,⟨Z2679,(R (R Z7842 u64 64) u128 128),Z2679,Z2679⟩,Z3684⟩,⟨⟨Z913,Z5417,Z913,Z913⟩,⟨(R u57 Z2086 57),(R (R Z6626 u64 64) u128 128),(R u57 Z2086 57),(R u57 Z2086 57)⟩,(R u53 Z2809 53),Z3876⟩⟩,⟨⟨⟨(R u4 Z145 4),(R (R Z4478 u38 38) u102 102),(R u4 Z145 4),(R u4 Z145 4)⟩,⟨(R Z1208 u32 32),(R Z5713 u103 103),(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨(R Z2267 u48 48),(R Z7173 u80 80),(R Z2267 u48 48),(R Z2267 u48 48)⟩,(R (R Z3075 u59 59) u64 64)⟩,⟨⟨(R u68 Z379 68),Z4685,(R u68 Z379 68),(R u68 Z379 68)⟩,⟨Z1436,Z5837,Z1436,Z1436⟩,⟨(R u112 Z2491 112),(R (R Z7565 u64 64) u128 128),(R u112 Z2491 112),(R u112 Z2491 112)⟩,Z3417⟩,⟨⟨(R (R u78 Z700 78) u80 80),Z5192,(R (R u78 Z700 78) u80 80),(R (R u78 Z700 78) u80 80)⟩,⟨Z1789,Z6258,Z1789,Z1789⟩,Z2713,Z3729⟩,⟨⟨(R u4 Z984 4),(R Z5540 u103 103),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u121 Z2126 121),(R (R Z6686 u64 64) u128 128),(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z2895,Z4136⟩⟩,⟨⟨⟨(R u68 Z168 68),(R (R Z4505 u38 38) u102 102),(R u68 Z168 68),(R u68 Z168 68)⟩,⟨(R u57 Z1242 57),(R Z5750 u103 103),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2295,(R (R Z7264 u64 64) u128 128),Z2295,Z2295⟩,(R u57 (R u53 Z3122 53) 57)⟩,⟨⟨(R Z461 u14 14),Z5079,(R Z461 u14 14),(R Z461 u14 14)⟩,⟨(R Z1497 u94 94),Z5974,(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨Z2585,(R (R Z7666 u64 64) u128 128),Z2585,Z2585⟩,Z3531⟩,⟨⟨(R u15 Z717 15),(R (R Z5360 u38 38) u102 102),(R u15 Z717 15),(R u15 Z717 15)⟩,⟨(R u68 Z1848 68),Z6354,(R u68 Z1848 68),(R u68 Z1848 68)⟩,(R u53 Z2735 53),Z3780⟩,⟨⟨(R u53 Z1032 53),Z5583,(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z2163,(R (R Z6805 u64 64) u128 128),Z2163,Z2163⟩,(R u121 Z2930 121),Z4175⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4291,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1105,(R (R Z5674 u38 38) u102 102),Z1105,Z1105⟩,⟨Z2207,(R (R Z6958 u64 64) u128 128),Z2207,Z2207⟩,(R u57 Z2950 57)⟩,⟨⟨Z228,Z4574,Z228,Z228⟩,⟨Z1328,Z5785,Z1328,Z1328⟩,⟨(R u112 Z2375 112),(R (R Z7396 u64 64) u128 128),(R u112 Z2375 112),(R u112 Z2375 112)⟩,(R (R Z3234 u59 59) u64 64)⟩,⟨⟨(R u4 Z551 4),(R (R Z5136 u38 38) u102 102),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R (R u96 (R (R Z1656 u80 80) u94 94) 96) u128 128),Z6114,(R (R u96 (R (R Z1656 u80 80) u94 94) 96) u128 128),(R (R u96 (R (R Z1656 u80 80) u94 94) 96) u128 128)⟩,⟨Z2659,(R (R Z7793 u64 64) u128 128),Z2659,Z2659⟩,Z3598⟩,⟨⟨Z864,Z5396,Z864,Z864⟩,⟨Z2001,Z6501,Z2001,Z2001⟩,(R u53 Z2758 53),Z3837⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z4404,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u87 Z1166 87),(R (R Z5698 u38 38) u102 102),(R u87 Z1166 87),(R u87 Z1166 87)⟩,⟨Z2235,(R Z7077 u80 80),Z2235,Z2235⟩,(R u121 Z2982 121)⟩,⟨⟨(R u4 Z341 4),Z4618,(R u4 Z341 4),(R u4 Z341 4)⟩,⟨(R (R u27 Z1364 27) u59 59),Z5814,(R (R u27 Z1364 27) u59 59),(R (R u27 Z1364 27) u59 59)⟩,⟨Z2418,(R (R (R Z7487 u64 64) u80 80) u128 128),Z2418,Z2418⟩,Z3351⟩,⟨⟨(R u15 Z615 15),Z5164,(R u15 Z615 15),(R u15 Z615 15)⟩,⟨Z1741,Z6182,Z1741,Z1741⟩,⟨Z2690,(R (R Z7850 u64 64) u128 128),Z2690,Z2690⟩,Z3692⟩,⟨⟨Z917,(R (R Z5524 u38 38) u102 102),Z917,Z917⟩,⟨(R u57 Z2095 57),Z6642,(R u57 Z2095 57),(R u57 Z2095 57)⟩,(R u117 Z2833 117),Z3881⟩⟩,⟨⟨⟨(R u4 Z154 4),(R (R Z4484 u38 38) u102 102),(R u4 Z154 4),(R u4 Z154 4)⟩,⟨(R u96 (R u87 Z1213 87) 96),(R Z5722 u103 103),(R u96 (R u87 Z1213 87) 96),(R u96 (R u87 Z1213 87) 96)⟩,⟨(R u112 Z2273 112),(R Z7193 u80 80),(R u112 Z2273 112),(R u112 Z2273 112)⟩,Z3088⟩,⟨⟨(R u1 Z402 1),Z4692,(R u1 Z402 1),(R u1 Z402 1)⟩,⟨Z1447,Z5860,Z1447,Z1447⟩,⟨(R (R u112 (R Z2505 u80 80) 112) u128 128),(R (R Z7577 u64 64) u128 128),(R (R u112 (R Z2505 u80 80) 112) u128 128),(R (R u112 (R Z2505 u80 80) 112) u128 128)⟩,Z3469⟩,⟨⟨(R (R (R u78 Z704 78) u80 80) u94 94),Z5332,(R (R (R u78 Z704 78) u80 80) u94 94),(R (R (R u78 Z704 78) u80 80) u94 94)⟩,⟨(R Z1816 u103 103),(R Z6298 u80 80),(R Z1816 u103 103),(R Z1816 u103 103)⟩,Z2717,Z3735⟩,⟨⟨(R u4 Z990 4),Z5548,(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z2137,Z6702,Z2137,Z2137⟩,(R Z2906 u128 128),(R Z4148 u103 103)⟩⟩,⟨⟨⟨(R u68 Z172 68),(R (R Z4510 u38 38) u102 102),(R u68 Z172 68),(R u68 Z172 68)⟩,⟨(R u121 Z1271 121),Z5759,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2318,(R (R Z7286 u64 64) u128 128),Z2318,Z2318⟩,(R u121 (R u117 Z3148 117) 121)⟩,⟨⟨(R u78 Z472 78),Z5086,(R u78 Z472 78),(R u78 Z472 78)⟩,⟨Z1507,Z5994,Z1507,Z1507⟩,⟨Z2601,(R (R Z7684 u64 64) u128 128),Z2601,Z2601⟩,Z3563⟩,⟨⟨(R u15 Z721 15),(R Z5369 u103 103),(R u15 Z721 15),(R u15 Z721 15)⟩,⟨(R u68 Z1857 68),Z6394,(R u68 Z1857 68),(R u68 Z1857 68)⟩,(R u117 Z2739 117),Z3789⟩,⟨⟨(R u117 Z1056 117),(R (R (R Z5654 u38 38) u102 102) u103 103),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z2177,(R (R Z6855 u64 64) u128 128),Z2177,Z2177⟩,(R u121 Z2934 121),Z4181⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z4259,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u117 (R u87 Z1065 87) 117),(R (R (R Z5661 u38 38) u102 102) u103 103),(R u117 (R u87 Z1065 87) 117),(R u117 (R u87 Z1065 87) 117)⟩,⟨Z2185,Z6908,Z2185,Z2185⟩,(R u121 Z2939 121)⟩,⟨⟨(R u1 Z181 1),(R Z4530 u103 103),(R u1 Z181 1),(R u1 Z181 1)⟩,⟨Z1290,Z5766,Z1290,Z1290⟩,⟨Z2334,(R Z7304 u80 80),Z2334,Z2334⟩,(R Z3180 u64 64)⟩,⟨⟨(R u78 Z485 78),Z5111,(R u78 Z485 78),(R u78 Z485 78)⟩,⟨Z1553,Z6034,Z1553,Z1553⟩,⟨Z2609,(R (R Z7726 u64 64) u128 128),Z2609,Z2609⟩,Z3575⟩,⟨⟨(R u15 Z728 15),Z5380,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u68 Z1864 68),Z6422,(R u68 Z1864 68),(R u68 Z1864 68)⟩,(R u117 Z2744 117),Z3799⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4298,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1125,(R (R Z5679 u38 38) u102 102),Z1125,Z1125⟩,⟨(R Z2215 u59 59),Z7006,(R Z2215 u59 59),(R Z2215 u59 59)⟩,(R u57 Z2955 57)⟩,⟨⟨(R u78 Z262 78),Z4582,(R u78 Z262 78),(R u78 Z262 78)⟩,⟨(R Z1336 u94 94),Z5793,(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨(R u112 Z2386 112),(R (R (R Z7433 u64 64) u80 80) u128 128),(R u112 Z2386 112),(R u112 Z2386 112)⟩,(R Z3258 u128 128)⟩,⟨⟨(R u4 Z561 4),Z5148,(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R u1 Z1668 1),(R Z6130 u94 94),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨Z2665,(R (R Z7816 u64 64) u128 128),Z2665,Z2665⟩,Z3633⟩,⟨⟨Z895,Z5407,Z895,Z895⟩,⟨(R (R Z2052 u38 38) u48 48),(R (R Z6532 u64 64) u128 128),(R (R Z2052 u38 38) u48 48),(R (R Z2052 u38 38) u48 48)⟩,(R u117 Z2783 117),Z3860⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R (R (R Z4470 u38 38) u102 102) u103 103),(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u87 Z1177 87),(R (R Z5704 u38 38) u102 102),(R u87 Z1177 87),(R u87 Z1177 87)⟩,⟨Z2240,(R (R Z7127 u64 64) u128 128),Z2240,Z2240⟩,(R u121 Z3037 121)⟩,⟨⟨(R u4 Z352 4),Z4676,(R u4 Z352 4),(R u4 Z352 4)⟩,⟨(R u27 Z1403 27),Z5828,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨(R u112 Z2430 112),(R (R Z7511 u64 64) u128 128),(R u112 Z2430 112),(R u112 Z2430 112)⟩,Z3359⟩,⟨⟨(R u78 Z635 78),Z5171,(R u78 Z635 78),(R u78 Z635 78)⟩,⟨Z1762,(R (R Z6229 u64 64) u128 128),Z1762,Z1762⟩,Z2699,Z3718⟩,⟨⟨(R Z967 u91 91),(R (R Z5530 u38 38) u102 102),(R Z967 u91 91),(R Z967 u91 91)⟩,⟨(R u121 Z2112 121),Z6666,(R u121 Z2112 121),(R u121 Z2112 121)⟩,(R u117 (R u87 Z2847 87) 117),Z3886⟩⟩,⟨⟨⟨(R u68 Z161 68),(R (R Z4496 u38 38) u102 102),(R u68 Z161 68),(R u68 Z161 68)⟩,⟨(R u96 Z1222 96),(R Z5730 u103 103),(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨(R u112 Z2279 112),(R (R Z7226 u64 64) u128 128),(R u112 Z2279 112),(R u112 Z2279 112)⟩,(R Z3100 u128 128)⟩,⟨⟨(R u65 Z424 65),Z4720,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1471,Z5869,Z1471,Z1471⟩,⟨(R u121 (R u117 Z2544 117) 121),(R (R Z7626 u64 64) u128 128),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3491⟩,⟨⟨(R u15 Z710 15),(R (R (R Z5352 u38 38) u102 102) u103 103),(R u15 Z710 15),(R u15 Z710 15)⟩,⟨(R u4 Z1828 4),(R Z6326 u80 80),(R u4 Z1828 4),(R u4 Z1828 4)⟩,(R u53 Z2725 53),Z3745⟩,⟨⟨(R u68 Z1008 68),Z5562,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z2149,Z6725,Z2149,Z2149⟩,(R Z2911 u128 128),Z4160⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R Z4268 u38 38) u102 102),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z1081,(R (R Z5666 u38 38) u102 102),Z1081,Z1081⟩,⟨Z2189,(R Z6917 u80 80),Z2189,Z2189⟩,(R u121 Z2943 121)⟩,⟨⟨(R u65 Z207 65),(R Z4545 u103 103),(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1305,Z5776,Z1305,Z1305⟩,⟨Z2345,(R (R Z7342 u64 64) u128 128),Z2345,Z2345⟩,(R (R Z3206 u94 94) u128 128)⟩,⟨⟨(R u27 (R u15 Z505 15) 27),(R (R Z5128 u38 38) u102 102),(R u27 (R u15 Z505 15) 27),(R u27 (R u15 Z505 15) 27)⟩,⟨(R u27 (R u15 Z1572 15) 27),Z6054,(R u27 (R u15 Z1572 15) 27),(R u27 (R u15 Z1572 15) 27)⟩,⟨Z2623,(R (R (R Z7747 u64 64) u94 94) u128 128),Z2623,Z2623⟩,Z3585⟩,⟨⟨(R u1 Z817 1),Z5386,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u117 Z1914 117),(R (R Z6448 u64 64) u128 128),(R u117 Z1914 117),(R u117 Z1914 117)⟩,(R u117 Z2750 117),Z3826⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4374 u38 38) u102 102),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u87 Z1157 87),(R (R Z5685 u38 38) u102 102),(R u87 Z1157 87),(R u87 Z1157 87)⟩,⟨Z2222,(R (R Z7026 u64 64) u128 128),Z2222,Z2222⟩,(R u121 Z2975 121)⟩,⟨⟨(R u15 Z290 15),Z4599,(R u15 Z290 15),(R u15 Z290 15)⟩,⟨(R Z1340 u94 94),Z5805,(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨Z2401,(R Z7458 u80 80),Z2401,Z2401⟩,Z3317⟩,⟨⟨(R u68 Z574 68),Z5154,(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R u65 Z1698 65),Z6158,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2671,(R (R Z7829 u64 64) u128 128),Z2671,Z2671⟩,Z3642⟩,⟨⟨Z903,Z5413,Z903,Z903⟩,⟨(R u112 Z2076 112),(R (R (R Z6568 u64 64) u94 94) u128 128),(R u112 Z2076 112),(R u112 Z2076 112)⟩,(R Z2805 u102 102),Z3873⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R (R Z4475 u38 38) u102 102),(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u87 Z1181 87),(R Z5708 u103 103),(R u87 Z1181 87),(R u87 Z1181 87)⟩,⟨Z2256,(R (R Z7166 u64 64) u128 128),Z2256,Z2256⟩,Z3072⟩,⟨⟨(R u68 Z367 68),Z4682,(R u68 Z367 68),(R u68 Z367 68)⟩,⟨(R u96 Z1432 96),Z5833,(R u96 Z1432 96),(R u96 Z1432 96)⟩,⟨(R u112 Z2481 112),(R (R (R Z7530 u64 64) u94 94) u128 128),(R u112 Z2481 112),(R u112 Z2481 112)⟩,Z3380⟩,⟨⟨(R u78 Z687 78),Z5188,(R u78 Z687 78),(R u78 Z687 78)⟩,⟨Z1771,Z6242,Z1771,Z1771⟩,Z2706,Z3724⟩,⟨⟨(R u4 Z978 4),(R Z5534 u103 103),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u121 Z2121 121),Z6678,(R u121 Z2121 121),(R u121 Z2121 121)⟩,(R Z2881 u64 64),Z4127⟩⟩,⟨⟨⟨(R u68 Z165 68),(R (R Z4501 u38 38) u102 102),(R u68 Z165 68),(R u68 Z165 68)⟩,⟨(R u96 Z1228 96),(R Z5745 u103 103),(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨(R u112 Z2285 112),(R Z7253 u94 94),(R u112 Z2285 112),(R u112 Z2285 112)⟩,Z3105⟩,⟨⟨(R u65 Z431 65),Z4729,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1487,Z5962,Z1487,Z1487⟩,⟨Z2576,Z7641,Z2576,Z2576⟩,Z3501⟩,⟨⟨(R u15 Z714 15),(R (R Z5357 u38 38) u102 102),(R u15 Z714 15),(R u15 Z714 15)⟩,⟨(R u4 Z1836 4),(R (R (R Z6346 u64 64) u80 80) u128 128),(R u4 Z1836 4),(R u4 Z1836 4)⟩,(R u53 Z2729 53),Z3775⟩,⟨⟨(R u68 Z1015 68),Z5573,(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z2159,(R (R (R Z6792 u64 64) u80 80) u128 128),Z2159,Z2159⟩,(R u57 Z2927 57),Z4168⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4282,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1093,(R (R Z5670 u38 38) u102 102),Z1093,Z1093⟩,⟨Z2196,(R Z6940 u80 80),Z2196,Z2196⟩,(R u57 Z2947 57)⟩,⟨⟨(R u65 Z214 65),Z4566,(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1316,Z5781,Z1316,Z1316⟩,⟨Z2354,(R (R Z7387 u64 64) u128 128),Z2354,Z2354⟩,Z3211⟩,⟨⟨(R (R Z544 u79 79) u91 91),(R (R Z5133 u38 38) u102 102),(R (R Z544 u79 79) u91 91),(R (R Z544 u79 79) u91 91)⟩,⟨(R u87 Z1594 87),(R (R Z6100 u64 64) u128 128),(R u87 Z1594 87),(R u87 Z1594 87)⟩,⟨Z2645,(R (R (R Z7765 u64 64) u94 94) u128 128),Z2645,Z2645⟩,Z3594⟩,⟨⟨(R u65 Z849 65),Z5393,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1984,(R (R Z6490 u64 64) u128 128),Z1984,Z1984⟩,(R u53 Z2754 53),Z3830⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z4386,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u87 Z1163 87),(R (R Z5695 u38 38) u102 102),(R u87 Z1163 87),(R u87 Z1163 87)⟩,⟨Z2230,(R (R Z7036 u64 64) u128 128),Z2230,Z2230⟩,(R u121 Z2979 121)⟩,⟨⟨(R u4 Z335 4),Z4610,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R u27 Z1355 27),Z5809,(R u27 Z1355 27),(R u27 Z1355 27)⟩,⟨Z2415,(R (R (R Z7478 u64 64) u80 80) u128 128),Z2415,Z2415⟩,Z3331⟩,⟨⟨(R u68 Z587 68),Z5159,(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R Z1734 u38 38),Z6170,(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨Z2683,(R (R Z7845 u64 64) u128 128),Z2683,Z2683⟩,Z3686⟩,⟨⟨Z914,(R (R (R Z5521 u38 38) u102 102) u103 103),Z914,Z914⟩,⟨(R u57 Z2089 57),(R (R Z6628 u64 64) u128 128),(R u57 Z2089 57),(R u57 Z2089 57)⟩,(R u53 Z2817 53),Z3877⟩⟩,⟨⟨⟨(R u4 Z146 4),(R (R Z4479 u38 38) u102 102),(R u4 Z146 4),(R u4 Z146 4)⟩,⟨(R u96 (R u87 Z1210 87) 96),(R Z5715 u103 103),(R u96 (R u87 Z1210 87) 96),(R u96 (R u87 Z1210 87) 96)⟩,⟨(R Z2268 u48 48),Z7179,(R Z2268 u48 48),(R Z2268 u48 48)⟩,(R (R Z3077 u59 59) u64 64)⟩,⟨⟨(R Z384 u80 80),Z4686,(R Z384 u80 80),(R Z384 u80 80)⟩,⟨(R u96 Z1438 96),Z5854,(R u96 Z1438 96),(R u96 Z1438 96)⟩,⟨(R u112 (R Z2502 u80 80) 112),(R (R Z7566 u64 64) u128 128),(R u112 (R Z2502 u80 80) 112),(R u112 (R Z2502 u80 80) 112)⟩,Z3418⟩,⟨⟨(R (R (R u78 Z701 78) u80 80) u94 94),(R (R Z5328 u38 38) u102 102),(R (R (R u78 Z701 78) u80 80) u94 94),(R (R (R u78 Z701 78) u80 80) u94 94)⟩,⟨(R Z1813 u103 103),Z6286,(R Z1813 u103 103),(R Z1813 u103 103)⟩,Z2714,Z3730⟩,⟨⟨(R u4 Z986 4),Z5542,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u121 Z2128 121),(R (R Z6688 u64 64) u128 128),(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z2897,(R (R Z4142 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u68 Z169 68),(R (R Z4506 u38 38) u102 102),(R u68 Z169 68),(R u68 Z169 68)⟩,⟨(R u57 (R u27 Z1248 27) 57),(R Z5752 u103 103),(R u57 (R u27 Z1248 27) 57),(R u57 (R u27 Z1248 27) 57)⟩,⟨Z2296,(R (R Z7271 u64 64) u128 128),Z2296,Z2296⟩,(R u57 (R u53 Z3123 53) 57)⟩,⟨⟨(R Z462 u14 14),Z5080,(R Z462 u14 14),(R Z462 u14 14)⟩,⟨(R Z1498 u94 94),Z5978,(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨Z2598,(R (R Z7672 u64 64) u128 128),Z2598,Z2598⟩,Z3546⟩,⟨⟨(R u15 Z718 15),(R (R Z5361 u38 38) u102 102),(R u15 Z718 15),(R u15 Z718 15)⟩,⟨(R u68 Z1851 68),Z6358,(R u68 Z1851 68),(R u68 Z1851 68)⟩,(R u53 Z2736 53),Z3784⟩,⟨⟨(R u53 Z1041 53),Z5584,(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨Z2164,(R (R Z6828 u64 64) u128 128),Z2164,Z2164⟩,(R u121 Z2931 121),Z4176⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4292,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1114,(R (R Z5675 u38 38) u102 102),Z1114,Z1114⟩,⟨(R Z2210 u59 59),(R (R Z6970 u64 64) u128 128),(R Z2210 u59 59),(R Z2210 u59 59)⟩,(R u57 Z2951 57)⟩,⟨⟨(R Z249 u14 14),Z4578,(R Z249 u14 14),(R Z249 u14 14)⟩,⟨Z1329,Z5786,Z1329,Z1329⟩,⟨(R u112 Z2377 112),(R (R Z7397 u64 64) u128 128),(R u112 Z2377 112),(R u112 Z2377 112)⟩,(R Z3235 u64 64)⟩,⟨⟨(R u4 Z554 4),(R (R Z5137 u38 38) u102 102),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R (R u96 (R Z1657 u80 80) 96) u128 128),Z6116,(R (R u96 (R Z1657 u80 80) 96) u128 128),(R (R u96 (R Z1657 u80 80) 96) u128 128)⟩,⟨Z2660,(R (R Z7795 u64 64) u128 128),Z2660,Z2660⟩,Z3601⟩,⟨⟨Z882,Z5403,Z882,Z882⟩,⟨Z2003,Z6514,Z2003,Z2003⟩,(R u53 Z2760 53),Z3840⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z4408,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u87 Z1169 87),(R (R Z5699 u38 38) u102 102),(R u87 Z1169 87),(R u87 Z1169 87)⟩,⟨Z2236,(R (R (R Z7081 u64 64) u80 80) u128 128),Z2236,Z2236⟩,(R u121 Z3026 121)⟩,⟨⟨(R u4 Z345 4),Z4625,(R u4 Z345 4),(R u4 Z345 4)⟩,⟨(R (R u27 Z1365 27) u59 59),Z5816,(R (R u27 Z1365 27) u59 59),(R (R u27 Z1365 27) u59 59)⟩,⟨(R u15 Z2419 15),(R (R (R Z7488 u64 64) u80 80) u128 128),(R u15 Z2419 15),(R u15 Z2419 15)⟩,Z3352⟩,⟨⟨(R u78 Z631 78),Z5166,(R u78 Z631 78),(R u78 Z631 78)⟩,⟨Z1746,Z6206,Z1746,Z1746⟩,⟨Z2693,(R (R Z7851 u64 64) u128 128),Z2693,Z2693⟩,Z3696⟩,⟨⟨(R Z940 u23 23),(R (R Z5526 u38 38) u102 102),(R Z940 u23 23),(R Z940 u23 23)⟩,⟨(R u57 Z2097 57),Z6646,(R u57 Z2097 57),(R u57 Z2097 57)⟩,(R u117 Z2834 117),Z3882⟩⟩,⟨⟨⟨(R u4 Z156 4),(R (R Z4490 u38 38) u102 102),(R u4 Z156 4),(R u4 Z156 4)⟩,⟨(R u96 (R u87 Z1216 87) 96),(R Z5723 u103 103),(R u96 (R u87 Z1216 87) 96),(R u96 (R u87 Z1216 87) 96)⟩,⟨(R u112 Z2274 112),(R Z7197 u80 80),(R u112 Z2274 112),(R u112 Z2274 112)⟩,Z3093⟩,⟨⟨(R u65 Z415 65),Z4696,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1452,Z5862,Z1452,Z1452⟩,⟨(R (R u112 (R Z2506 u80 80) 112) u128 128),Z7586,(R (R u112 (R Z2506 u80 80) 112) u128 128),(R (R u112 (R Z2506 u80 80) 112) u128 128)⟩,Z3470⟩,⟨⟨(R u15 Z706 15),Z5334,(R u15 Z706 15),(R u15 Z706 15)⟩,⟨Z1818,(R Z6302 u80 80),Z1818,Z1818⟩,Z2718,Z3737⟩,⟨⟨(R u68 Z999 68),Z5550,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z2138,(R (R Z6705 u64 64) u128 128),Z2138,Z2138⟩,(R Z2907 u128 128),Z4149⟩⟩,⟨⟨⟨(R u68 Z173 68),(R (R Z4512 u38 38) u102 102),(R u68 Z173 68),(R u68 Z173 68)⟩,⟨(R u121 Z1279 121),Z5760,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2319,(R (R Z7289 u64 64) u128 128),Z2319,Z2319⟩,(R u121 (R u117 Z3149 117) 121)⟩,⟨⟨(R u78 Z473 78),Z5087,(R u78 Z473 78),(R u78 Z473 78)⟩,⟨Z1509,Z6002,Z1509,Z1509⟩,⟨Z2602,(R (R Z7686 u64 64) u128 128),Z2602,Z2602⟩,Z3564⟩,⟨⟨(R u15 Z722 15),(R Z5371 u103 103),(R u15 Z722 15),(R u15 Z722 15)⟩,⟨(R u68 Z1859 68),(R (R Z6398 u64 64) u128 128),(R u68 Z1859 68),(R u68 Z1859 68)⟩,(R u117 Z2740 117),Z3791⟩,⟨⟨(R u117 Z1058 117),(R (R (R Z5655 u38 38) u102 102) u103 103),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z2178,(R (R Z6873 u64 64) u128 128),Z2178,Z2178⟩,(R u121 Z2935 121),Z4183⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R Z4265 u38 38) u102 102),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u117 Z1067 117),(R (R (R Z5662 u38 38) u102 102) u103 103),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z2186,Z6910,Z2186,Z2186⟩,(R u121 Z2940 121)⟩,⟨⟨(R u1 Z182 1),(R Z4538 u103 103),(R u1 Z182 1),(R u1 Z182 1)⟩,⟨Z1299,Z5767,Z1299,Z1299⟩,⟨Z2336,(R (R (R Z7306 u64 64) u80 80) u128 128),Z2336,Z2336⟩,(R Z3181 u64 64)⟩,⟨⟨Z490,Z5112,Z490,Z490⟩,⟨(R u27 (R u15 Z1565 15) 27),Z6038,(R u27 (R u15 Z1565 15) 27),(R u27 (R u15 Z1565 15) 27)⟩,⟨Z2610,(R (R Z7729 u64 64) u128 128),Z2610,Z2610⟩,Z3579⟩,⟨⟨(R u15 Z731 15),Z5381,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1865,Z6426,Z1865,Z1865⟩,(R u117 Z2745 117),Z3801⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4302,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z1126 u94 94),(R (R Z5681 u38 38) u102 102),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z2216,(R (R Z7008 u64 64) u128 128),Z2216,Z2216⟩,(R u57 Z2956 57)⟩,⟨⟨(R u78 Z268 78),Z4586,(R u78 Z268 78),(R u78 Z268 78)⟩,⟨(R Z1337 u94 94),Z5794,(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨(R u112 (R u78 Z2387 78) 112),(R Z7439 u80 80),(R u112 (R u78 Z2387 78) 112),(R u112 (R u78 Z2387 78) 112)⟩,(R Z3259 u128 128)⟩,⟨⟨(R u4 Z563 4),Z5149,(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R u65 Z1689 65),Z6142,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2666,(R (R Z7817 u64 64) u128 128),Z2666,Z2666⟩,Z3635⟩,⟨⟨Z897,Z5408,Z897,Z897⟩,⟨(R Z2055 u48 48),(R Z6562 u94 94),(R Z2055 u48 48),(R Z2055 u48 48)⟩,(R u117 Z2784 117),Z3861⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R (R (R Z4472 u38 38) u102 102) u103 103),(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u87 Z1178 87),(R (R Z5705 u38 38) u102 102),(R u87 Z1178 87),(R u87 Z1178 87)⟩,⟨Z2241,(R (R (R Z7136 u64 64) u94 94) u128 128),Z2241,Z2241⟩,(R u121 Z3039 121)⟩,⟨⟨(R u4 Z353 4),Z4678,(R u4 Z353 4),(R u4 Z353 4)⟩,⟨(R u27 Z1404 27),Z5829,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨(R u112 Z2433 112),Z7520,(R u112 Z2433 112),(R u112 Z2433 112)⟩,Z3373⟩,⟨⟨(R Z651 u79 79),Z5181,(R Z651 u79 79),(R Z651 u79 79)⟩,⟨(R Z1763 u102 102),(R (R Z6230 u64 64) u128 128),(R Z1763 u102 102),(R Z1763 u102 102)⟩,Z2700,Z3719⟩,⟨⟨Z970,(R (R Z5531 u38 38) u102 102),Z970,Z970⟩,⟨(R u121 Z2115 121),(R (R Z6669 u64 64) u128 128),(R u121 Z2115 121),(R u121 Z2115 121)⟩,Z2859,Z3934⟩⟩,⟨⟨⟨(R u68 Z162 68),(R (R Z4497 u38 38) u102 102),(R u68 Z162 68),(R u68 Z162 68)⟩,⟨(R u96 Z1223 96),(R Z5731 u103 103),(R u96 Z1223 96),(R u96 Z1223 96)⟩,⟨(R u112 Z2280 112),(R (R Z7237 u64 64) u128 128),(R u112 Z2280 112),(R u112 Z2280 112)⟩,(R Z3101 u128 128)⟩,⟨⟨(R u65 Z427 65),Z4722,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1472,Z5871,Z1472,Z1472⟩,⟨(R u121 (R u117 Z2550 117) 121),(R (R Z7629 u64 64) u128 128),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3493⟩,⟨⟨(R u15 Z711 15),(R (R Z5353 u38 38) u102 102),(R u15 Z711 15),(R u15 Z711 15)⟩,⟨(R u4 Z1831 4),(R Z6330 u80 80),(R u4 Z1831 4),(R u4 Z1831 4)⟩,(R u53 Z2726 53),Z3746⟩,⟨⟨(R u68 Z1010 68),Z5563,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z2151,(R (R Z6730 u64 64) u128 128),Z2151,Z2151⟩,(R u57 Z2917 57),Z4165⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4270 u103 103),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z1087,(R (R Z5667 u38 38) u102 102),Z1087,Z1087⟩,⟨Z2191,Z6923,Z2191,Z2191⟩,(R u121 Z2944 121)⟩,⟨⟨(R u65 Z208 65),Z4554,(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1310,Z5777,Z1310,Z1310⟩,⟨Z2346,(R (R Z7352 u64 64) u128 128),Z2346,Z2346⟩,(R (R Z3207 u94 94) u128 128)⟩,⟨⟨(R u27 (R u15 Z512 15) 27),(R (R Z5129 u38 38) u102 102),(R u27 (R u15 Z512 15) 27),(R u27 (R u15 Z512 15) 27)⟩,⟨(R u96 (R u87 Z1581 87) 96),Z6074,(R u96 (R u87 Z1581 87) 96),(R u96 (R u87 Z1581 87) 96)⟩,⟨(R Z2634 u59 59),(R (R (R Z7753 u64 64) u94 94) u128 128),(R Z2634 u59 59),(R Z2634 u59 59)⟩,Z3589⟩,⟨⟨(R u65 Z840 65),Z5388,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u117 Z1917 117),(R Z6454 u94 94),(R u117 Z1917 117),(R u117 Z1917 117)⟩,(R u117 Z2751 117),Z3827⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z4376 u38 38) u102 102),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u87 Z1158 87),(R (R Z5686 u38 38) u102 102),(R u87 Z1158 87),(R u87 Z1158 87)⟩,⟨Z2224,(R (R Z7030 u64 64) u128 128),Z2224,Z2224⟩,(R u121 Z2976 121)⟩,⟨⟨(R Z304 u23 23),Z4603,(R Z304 u23 23),(R Z304 u23 23)⟩,⟨(R u27 Z1343 27),Z5806,(R u27 Z1343 27),(R u27 Z1343 27)⟩,⟨Z2412,(R (R (R Z7460 u64 64) u80 80) u128 128),Z2412,Z2412⟩,Z3319⟩,⟨⟨(R u68 Z580 68),Z5155,(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R u65 Z1700 65),Z6162,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2673,(R (R Z7832 u64 64) u128 128),Z2673,Z2673⟩,Z3644⟩,⟨⟨Z908,Z5414,Z908,Z908⟩,⟨(R (R Z2079 u102 102) u103 103),Z6606,(R (R Z2079 u102 102) u103 103),(R (R Z2079 u102 102) u103 103)⟩,(R u53 Z2807 53),Z3874⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R (R Z4476 u38 38) u102 102),(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1182,(R Z5709 u103 103),Z1182,Z1182⟩,⟨(R Z2264 u48 48),(R (R Z7171 u64 64) u128 128),(R Z2264 u48 48),(R Z2264 u48 48)⟩,(R (R Z3073 u59 59) u64 64)⟩,⟨⟨(R u68 Z372 68),Z4683,(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R u96 Z1433 96),Z5834,(R u96 Z1433 96),(R u96 Z1433 96)⟩,⟨(R u112 Z2482 112),(R (R Z7538 u64 64) u128 128),(R u112 Z2482 112),(R u112 Z2482 112)⟩,Z3382⟩,⟨⟨(R u78 Z696 78),Z5190,(R u78 Z696 78),(R u78 Z696 78)⟩,⟨Z1782,Z6246,Z1782,Z1782⟩,Z2709,Z3726⟩,⟨⟨(R u4 Z980 4),(R Z5538 u103 103),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u121 Z2123 121),Z6682,(R u121 Z2123 121),(R u121 Z2123 121)⟩,(R Z2883 u64 64),Z4134⟩⟩,⟨⟨⟨(R u68 Z166 68),(R (R Z4502 u38 38) u102 102),(R u68 Z166 68),(R u68 Z166 68)⟩,⟨Z1235,(R Z5748 u103 103),Z1235,Z1235⟩,⟨(R u112 Z2287 112),(R (R (R Z7256 u64 64) u94 94) u128 128),(R u112 Z2287 112),(R u112 Z2287 112)⟩,(R u57 (R u53 Z3110 53) 57)⟩,⟨⟨Z436,(R (R Z5076 u38 38) u102 102),Z436,Z436⟩,⟨(R Z1495 u94 94),Z5966,(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨Z2581,(R (R (R Z7651 u64 64) u94 94) u128 128),Z2581,Z2581⟩,Z3505⟩,⟨⟨(R u15 Z715 15),(R (R Z5358 u38 38) u102 102),(R u15 Z715 15),(R u15 Z715 15)⟩,⟨(R u4 Z1837 4),(R (R (R Z6348 u64 64) u80 80) u128 128),(R u4 Z1837 4),(R u4 Z1837 4)⟩,(R u53 Z2731 53),Z3776⟩,⟨⟨(R u68 Z1016 68),Z5581,(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z2160,Z6798,Z2160,Z2160⟩,(R u57 Z2928 57),Z4172⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4289,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1094,(R (R Z5671 u38 38) u102 102),Z1094,Z1094⟩,⟨Z2198,(R Z6943 u80 80),Z2198,Z2198⟩,(R u57 Z2948 57)⟩,⟨⟨(R u65 Z218 65),Z4567,(R u65 Z218 65),(R u65 Z218 65)⟩,⟨Z1317,Z5783,Z1317,Z1317⟩,⟨(R (R (R Z2370 u14 14) u38 38) u48 48),(R (R Z7391 u64 64) u128 128),(R (R (R Z2370 u14 14) u38 38) u48 48),(R (R (R Z2370 u14 14) u38 38) u48 48)⟩,(R (R Z3232 u59 59) u64 64)⟩,⟨⟨(R (R Z545 u79 79) u91 91),(R (R Z5134 u38 38) u102 102),(R (R Z545 u79 79) u91 91),(R (R Z545 u79 79) u91 91)⟩,⟨(R u96 Z1637 96),Z6102,(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨Z2649,(R (R (R Z7767 u64 64) u94 94) u128 128),Z2649,Z2649⟩,Z3595⟩,⟨⟨(R u65 Z851 65),Z5394,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1995,(R (R Z6491 u64 64) u128 128),Z1995,Z1995⟩,(R u53 Z2755 53),Z3833⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z4398,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u87 Z1164 87),(R (R Z5696 u38 38) u102 102),(R u87 Z1164 87),(R u87 Z1164 87)⟩,⟨Z2233,(R (R Z7052 u64 64) u128 128),Z2233,Z2233⟩,(R u121 Z2980 121)⟩,⟨⟨(R u4 Z339 4),Z4613,(R u4 Z339 4),(R u4 Z339 4)⟩,⟨(R u27 Z1358 27),Z5812,(R u27 Z1358 27),(R u27 Z1358 27)⟩,⟨(R u15 Z2416 15),(R (R (R Z7482 u64 64) u80 80) u128 128),(R u15 Z2416 15),(R u15 Z2416 15)⟩,Z3337⟩,⟨⟨(R u68 Z592 68),Z5161,(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R Z1735 u38 38),(R Z6174 u80 80),(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨Z2684,(R (R Z7847 u64 64) u128 128),Z2684,Z2684⟩,Z3690⟩,⟨⟨Z915,(R (R Z5522 u38 38) u102 102),Z915,Z915⟩,⟨(R u57 Z2091 57),Z6630,(R u57 Z2091 57),(R u57 Z2091 57)⟩,(R u53 Z2818 53),Z3879⟩⟩,⟨⟨⟨(R u4 Z147 4),(R (R Z4480 u38 38) u102 102),(R u4 Z147 4),(R u4 Z147 4)⟩,⟨(R u87 Z1211 87),(R Z5717 u103 103),(R u87 Z1211 87),(R u87 Z1211 87)⟩,⟨(R u112 Z2269 112),(R (R Z7187 u64 64) u128 128),(R u112 Z2269 112),(R u112 Z2269 112)⟩,Z3086⟩,⟨⟨(R u1 Z389 1),Z4688,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u96 Z1439 96),Z5855,(R u96 Z1439 96),(R u96 Z1439 96)⟩,⟨(R (R u112 (R Z2503 u80 80) 112) u128 128),Z7567,(R (R u112 (R Z2503 u80 80) 112) u128 128),(R (R u112 (R Z2503 u80 80) 112) u128 128)⟩,Z3420⟩,⟨⟨(R (R (R u78 Z702 78) u80 80) u94 94),Z5330,(R (R (R u78 Z702 78) u80 80) u94 94),(R (R (R u78 Z702 78) u80 80) u94 94)⟩,⟨(R Z1814 u103 103),(R (R Z6290 u64 64) u128 128),(R Z1814 u103 103),(R Z1814 u103 103)⟩,Z2715,Z3732⟩,⟨⟨(R u4 Z987 4),Z5543,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z2131,(R (R Z6697 u64 64) u128 128),Z2131,Z2131⟩,Z2901,(R (R Z4144 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u68 Z170 68),(R (R Z4508 u38 38) u102 102),(R u68 Z170 68),(R u68 Z170 68)⟩,⟨(R u121 Z1268 121),Z5753,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2302,(R (R Z7277 u64 64) u128 128),Z2302,Z2302⟩,(R u121 (R u117 Z3136 117) 121)⟩,⟨⟨Z464,Z5082,Z464,Z464⟩,⟨Z1499,Z5982,Z1499,Z1499⟩,⟨Z2599,(R (R Z7677 u64 64) u128 128),Z2599,Z2599⟩,Z3547⟩,⟨⟨(R u15 Z719 15),(R (R Z5362 u38 38) u102 102),(R u15 Z719 15),(R u15 Z719 15)⟩,⟨(R u68 Z1853 68),(R Z6362 u94 94),(R u68 Z1853 68),(R u68 Z1853 68)⟩,(R u117 Z2737 117),Z3786⟩,⟨⟨(R u53 Z1043 53),Z5586,(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨Z2166,(R (R Z6838 u64 64) u128 128),Z2166,Z2166⟩,(R u121 Z2932 121),Z4178⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4294,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1118,(R (R Z5676 u38 38) u102 102),Z1118,Z1118⟩,⟨(R Z2212 u59 59),(R (R Z6981 u64 64) u128 128),(R Z2212 u59 59),(R Z2212 u59 59)⟩,(R u57 Z2952 57)⟩,⟨⟨(R (R Z250 u14 14) u38 38),Z4579,(R (R Z250 u14 14) u38 38),(R (R Z250 u14 14) u38 38)⟩,⟨Z1330,Z5787,Z1330,Z1330⟩,⟨(R u112 (R u78 Z2378 78) 112),(R (R (R Z7410 u64 64) u80 80) u128 128),(R u112 (R u78 Z2378 78) 112),(R u112 (R u78 Z2378 78) 112)⟩,(R Z3237 u59 59)⟩,⟨⟨(R u4 Z555 4),(R Z5138 u103 103),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R (R u96 (R (R Z1658 u80 80) u94 94) 96) u128 128),Z6118,(R (R u96 (R (R Z1658 u80 80) u94 94) 96) u128 128),(R (R u96 (R (R Z1658 u80 80) u94 94) 96) u128 128)⟩,⟨Z2661,(R (R Z7802 u64 64) u128 128),Z2661,Z2661⟩,Z3603⟩,⟨⟨Z885,Z5404,Z885,Z885⟩,⟨Z2030,Z6526,Z2030,Z2030⟩,(R u53 Z2762 53),Z3854⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z4410,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u87 Z1172 87),(R (R Z5700 u38 38) u102 102),(R u87 Z1172 87),(R u87 Z1172 87)⟩,⟨Z2237,(R (R Z7094 u64 64) u128 128),Z2237,Z2237⟩,(R u121 Z3027 121)⟩,⟨⟨(R u4 Z346 4),Z4634,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R (R u27 Z1367 27) u59 59),Z5824,(R (R u27 Z1367 27) u59 59),(R (R u27 Z1367 27) u59 59)⟩,⟨(R u15 Z2420 15),(R (R Z7500 u64 64) u128 128),(R u15 Z2420 15),(R u15 Z2420 15)⟩,Z3353⟩,⟨⟨(R u78 Z632 78),Z5168,(R u78 Z632 78),(R u78 Z632 78)⟩,⟨Z1752,Z6214,Z1752,Z1752⟩,Z2694,Z3707⟩,⟨⟨(R u87 Z944 87),(R (R Z5527 u38 38) u102 102),(R u87 Z944 87),(R u87 Z944 87)⟩,⟨(R u57 Z2099 57),(R (R Z6650 u64 64) u128 128),(R u57 Z2099 57),(R u57 Z2099 57)⟩,(R u117 (R u87 Z2836 87) 117),Z3883⟩⟩,⟨⟨⟨(R u4 Z157 4),(R (R Z4492 u38 38) u102 102),(R u4 Z157 4),(R u4 Z157 4)⟩,⟨(R u96 (R u87 Z1217 87) 96),(R Z5724 u103 103),(R u96 (R u87 Z1217 87) 96),(R u96 (R u87 Z1217 87) 96)⟩,⟨(R u112 Z2275 112),(R Z7199 u80 80),(R u112 Z2275 112),(R u112 Z2275 112)⟩,Z3094⟩,⟨⟨(R u65 Z418 65),Z4704,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1455,Z5864,Z1455,Z1455⟩,⟨(R u57 (R u53 Z2512 53) 57),(R (R (R Z7596 u64 64) u94 94) u128 128),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,Z3471⟩,⟨⟨(R u15 Z707 15),Z5336,(R u15 Z707 15),(R u15 Z707 15)⟩,⟨(R u4 Z1822 4),(R Z6306 u80 80),(R u4 Z1822 4),(R u4 Z1822 4)⟩,(R u53 Z2721 53),Z3738⟩,⟨⟨(R u68 Z1002 68),Z5551,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z2140,(R (R Z6710 u64 64) u128 128),Z2140,Z2140⟩,Z2908,Z4150⟩⟩,⟨⟨⟨(R u68 Z174 68),(R Z4514 u103 103),(R u68 Z174 68),(R u68 Z174 68)⟩,⟨(R u121 Z1280 121),Z5763,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2320,(R (R Z7291 u64 64) u128 128),Z2320,Z2320⟩,Z3158⟩,⟨⟨(R u78 Z478 78),(R (R Z5103 u38 38) u102 102),(R u78 Z478 78),(R u78 Z478 78)⟩,⟨Z1518,Z6006,Z1518,Z1518⟩,⟨Z2606,(R (R (R Z7696 u64 64) u94 94) u128 128),Z2606,Z2606⟩,Z3566⟩,⟨⟨(R u15 Z723 15),Z5374,(R u15 Z723 15),(R u15 Z723 15)⟩,⟨(R u68 Z1860 68),(R (R Z6400 u64 64) u128 128),(R u68 Z1860 68),(R u68 Z1860 68)⟩,(R u117 Z2741 117),Z3792⟩,⟨⟨(R u117 Z1059 117),(R (R (R Z5658 u38 38) u102 102) u103 103),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨Z2182,(R (R Z6883 u64 64) u128 128),Z2182,Z2182⟩,(R u121 Z2936 121),Z4184⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),(R (R Z4266 u38 38) u102 102),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u117 Z1069 117),(R (R Z5663 u38 38) u102 102),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z2187,Z6914,Z2187,Z2187⟩,(R u121 Z2941 121)⟩,⟨⟨(R u65 Z202 65),(R Z4542 u103 103),(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1300,Z5774,Z1300,Z1300⟩,⟨Z2342,(R (R Z7319 u64 64) u128 128),Z2342,Z2342⟩,Z3183⟩,⟨⟨Z493,Z5114,Z493,Z493⟩,⟨(R u27 Z1566 27),(R Z6042 u80 80),(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2611,(R (R Z7731 u64 64) u128 128),Z2611,Z2611⟩,Z3582⟩,⟨⟨(R (R (R Z784 u14 14) u32 32) u48 48),Z5382,(R (R (R Z784 u14 14) u32 32) u48 48),(R (R (R Z784 u14 14) u32 32) u48 48)⟩,⟨Z1871,Z6442,Z1871,Z1871⟩,(R u117 Z2747 117),Z3806⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4303,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z1127 u94 94),(R (R Z5683 u38 38) u102 102),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2220,(R (R Z7015 u64 64) u128 128),Z2220,Z2220⟩,(R u121 Z2973 121)⟩,⟨⟨(R Z277 u102 102),Z4590,(R Z277 u102 102),(R Z277 u102 102)⟩,⟨Z1338,Z5795,Z1338,Z1338⟩,⟨(R u112 (R u78 Z2390 78) 112),(R (R (R Z7443 u64 64) u80 80) u128 128),(R u112 (R u78 Z2390 78) 112),(R u112 (R u78 Z2390 78) 112)⟩,(R Z3260 u128 128)⟩,⟨⟨(R u4 Z564 4),Z5151,(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R u65 Z1692 65),Z6146,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2667,(R (R Z7822 u64 64) u128 128),Z2667,Z2667⟩,Z3637⟩,⟨⟨Z899,Z5409,Z899,Z899⟩,⟨(R (R Z2056 u38 38) u48 48),(R (R (R Z6565 u64 64) u94 94) u128 128),(R (R Z2056 u38 38) u48 48),(R (R Z2056 u38 38) u48 48)⟩,(R u117 Z2786 117),Z3866⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R (R Z4473 u38 38) u102 102),(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u87 Z1179 87),(R (R Z5706 u38 38) u102 102),(R u87 Z1179 87),(R u87 Z1179 87)⟩,⟨Z2242,(R (R Z7157 u64 64) u128 128),Z2242,Z2242⟩,(R Z3050 u91 91)⟩,⟨⟨(R u68 Z361 68),Z4679,(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R Z1420 u32 32),Z5830,(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨Z2439,(R (R Z7521 u64 64) u128 128),Z2439,Z2439⟩,Z3375⟩,⟨⟨(R u78 Z683 78),Z5182,(R u78 Z683 78),(R u78 Z683 78)⟩,⟨(R Z1764 u102 102),(R (R Z6232 u64 64) u128 128),(R Z1764 u102 102),(R Z1764 u102 102)⟩,Z2703,Z3721⟩,⟨⟨(R u4 Z973 4),(R Z5532 u103 103),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u121 Z2117 121),(R (R Z6670 u64 64) u128 128),(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z2878,Z3942⟩⟩,⟨⟨⟨(R u68 Z163 68),(R (R Z4498 u38 38) u102 102),(R u68 Z163 68),(R u68 Z163 68)⟩,⟨Z1224,(R Z5741 u103 103),Z1224,Z1224⟩,⟨(R u112 Z2281 112),Z7243,(R u112 Z2281 112),(R u112 Z2281 112)⟩,(R Z3103 u128 128)⟩,⟨⟨(R u65 Z428 65),Z4726,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1473,Z5872,Z1473,Z1473⟩,⟨(R u121 (R u117 Z2551 117) 121),(R (R Z7631 u64 64) u128 128),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3495⟩,⟨⟨(R u15 Z712 15),(R (R Z5354 u38 38) u102 102),(R u15 Z712 15),(R u15 Z712 15)⟩,⟨(R u4 Z1833 4),(R Z6342 u80 80),(R u4 Z1833 4),(R u4 Z1833 4)⟩,(R u53 Z2727 53),Z3756⟩,⟨⟨(R u68 Z1012 68),Z5564,(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z2154,(R (R Z6763 u64 64) u128 128),Z2154,Z2154⟩,(R u57 Z2918 57),Z4166⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4274,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1088,(R (R Z5668 u38 38) u102 102),Z1088,Z1088⟩,⟨Z2193,(R (R Z6931 u64 64) u128 128),Z2193,Z2193⟩,(R u121 Z2945 121)⟩,⟨⟨(R u65 Z212 65),Z4558,(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1311,Z5779,Z1311,Z1311⟩,⟨Z2347,(R (R (R Z7361 u64 64) u94 94) u128 128),Z2347,Z2347⟩,(R (R Z3208 u94 94) u128 128)⟩,⟨⟨(R (R Z540 u79 79) u91 91),(R (R Z5130 u38 38) u102 102),(R (R Z540 u79 79) u91 91),(R (R Z540 u79 79) u91 91)⟩,⟨(R u96 Z1583 96),Z6094,(R u96 Z1583 96),(R u96 Z1583 96)⟩,⟨(R Z2635 u59 59),(R (R (R Z7758 u64 64) u94 94) u128 128),(R Z2635 u59 59),(R Z2635 u59 59)⟩,Z3591⟩,⟨⟨(R u65 Z843 65),Z5389,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R (R Z1919 u102 102) u103 103),Z6486,(R (R Z1919 u102 102) u103 103),(R (R Z1919 u102 102) u103 103)⟩,(R u117 Z2752 117),Z3828⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4380 u103 103),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u87 Z1160 87),(R (R Z5693 u38 38) u102 102),(R u87 Z1160 87),(R u87 Z1160 87)⟩,⟨Z2225,(R (R Z7033 u64 64) u128 128),Z2225,Z2225⟩,(R u121 Z2977 121)⟩,⟨⟨(R (R Z329 u79 79) u103 103),Z4604,(R (R Z329 u79 79) u103 103),(R (R Z329 u79 79) u103 103)⟩,⟨(R u27 Z1344 27),Z5807,(R u27 Z1344 27),(R u27 Z1344 27)⟩,⟨Z2413,(R (R (R Z7467 u64 64) u80 80) u128 128),Z2413,Z2413⟩,Z3321⟩,⟨⟨(R u68 Z581 68),Z5156,(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R u65 Z1703 65),(R (R Z6166 u64 64) u128 128),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2677,(R (R Z7839 u64 64) u128 128),Z2677,Z2677⟩,Z3645⟩,⟨⟨Z911,Z5415,Z911,Z911⟩,⟨Z2083,Z6622,Z2083,Z2083⟩,(R u53 Z2808 53),Z3875⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R (R Z4477 u38 38) u102 102),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R (R Z1207 u23 23) u32 32),(R Z5712 u103 103),(R (R Z1207 u23 23) u32 32),(R (R Z1207 u23 23) u32 32)⟩,⟨Z2266,(R (R Z7172 u64 64) u128 128),Z2266,Z2266⟩,(R (R Z3074 u59 59) u64 64)⟩,⟨⟨(R u68 Z373 68),Z4684,(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1435,Z5835,Z1435,Z1435⟩,⟨(R u112 Z2485 112),(R (R Z7560 u64 64) u128 128),(R u112 Z2485 112),(R u112 Z2485 112)⟩,Z3413⟩,⟨⟨(R (R (R u78 Z699 78) u80 80) u94 94),Z5191,(R (R (R u78 Z699 78) u80 80) u94 94),(R (R (R u78 Z699 78) u80 80) u94 94)⟩,⟨Z1788,(R Z6254 u94 94),Z1788,Z1788⟩,Z2710,Z3727⟩,⟨⟨(R u4 Z982 4),(R Z5539 u103 103),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u121 Z2125 121),(R (R Z6685 u64 64) u128 128),(R u121 Z2125 121),(R u121 Z2125 121)⟩,Z2891,Z4135⟩⟩,⟨⟨⟨(R u68 Z167 68),(R (R Z4504 u38 38) u102 102),(R u68 Z167 68),(R u68 Z167 68)⟩,⟨(R u57 (R u27 Z1239 27) 57),(R Z5749 u103 103),(R u57 (R u27 Z1239 27) 57),(R u57 (R u27 Z1239 27) 57)⟩,⟨Z2292,Z7262,Z2292,Z2292⟩,(R u57 (R u53 Z3116 53) 57)⟩,⟨⟨Z440,Z5078,Z440,Z440⟩,⟨(R Z1496 u94 94),(R Z5970 u80 80),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨Z2582,(R (R Z7659 u64 64) u128 128),Z2582,Z2582⟩,Z3506⟩,⟨⟨(R u15 Z716 15),(R (R Z5359 u38 38) u102 102),(R u15 Z716 15),(R u15 Z716 15)⟩,⟨(R u4 Z1838 4),Z6350,(R u4 Z1838 4),(R u4 Z1838 4)⟩,(R u53 Z2732 53),Z3778⟩,⟨⟨Z1023,Z5582,Z1023,Z1023⟩,⟨Z2161,Z6800,Z2161,Z2161⟩,(R (R u57 Z2929 57) u59 59),Z4173⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4290,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1099,(R (R Z5672 u38 38) u102 102),Z1099,Z1099⟩,⟨Z2204,(R (R (R Z6945 u64 64) u80 80) u128 128),Z2204,Z2204⟩,(R u57 Z2949 57)⟩,⟨⟨(R u65 Z219 65),Z4570,(R u65 Z219 65),(R u65 Z219 65)⟩,⟨Z1322,Z5784,Z1322,Z1322⟩,⟨(R (R (R Z2372 u14 14) u38 38) u48 48),(R (R Z7394 u64 64) u128 128),(R (R (R Z2372 u14 14) u38 38) u48 48),(R (R (R Z2372 u14 14) u38 38) u48 48)⟩,(R (R Z3233 u59 59) u64 64)⟩,⟨⟨(R u4 Z548 4),(R (R Z5135 u38 38) u102 102),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R (R u96 (R (R Z1655 u80 80) u94 94) 96) u128 128),(R Z6110 u80 80),(R (R u96 (R (R Z1655 u80 80) u94 94) 96) u128 128),(R (R u96 (R (R Z1655 u80 80) u94 94) 96) u128 128)⟩,⟨Z2658,(R (R (R Z7768 u64 64) u94 94) u128 128),Z2658,Z2658⟩,Z3596⟩,⟨⟨Z859,Z5395,Z859,Z859⟩,⟨Z1998,(R Z6494 u94 94),Z1998,Z1998⟩,(R u53 Z2757 53),Z3835⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z4400,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u87 Z1165 87),(R (R Z5697 u38 38) u102 102),(R u87 Z1165 87),(R u87 Z1165 87)⟩,⟨Z2234,(R (R Z7067 u64 64) u128 128),Z2234,Z2234⟩,(R u121 Z2981 121)⟩,⟨⟨(R u4 Z340 4),Z4616,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R (R u27 Z1363 27) u59 59),Z5813,(R (R u27 Z1363 27) u59 59),(R (R u27 Z1363 27) u59 59)⟩,⟨(R u15 Z2417 15),(R (R (R Z7485 u64 64) u80 80) u128 128),(R u15 Z2417 15),(R u15 Z2417 15)⟩,Z3341⟩,⟨⟨Z599,Z5163,Z599,Z599⟩,⟨Z1736,Z6178,Z1736,Z1736⟩,⟨Z2689,(R (R Z7848 u64 64) u128 128),Z2689,Z2689⟩,Z3691⟩,⟨⟨Z916,(R (R Z5523 u38 38) u102 102),Z916,Z916⟩,⟨(R u57 Z2093 57),Z6634,(R u57 Z2093 57),(R u57 Z2093 57)⟩,(R u53 Z2820 53),Z3880⟩⟩,⟨⟨⟨(R u4 Z153 4),(R (R Z4482 u38 38) u102 102),(R u4 Z153 4),(R u4 Z153 4)⟩,⟨(R u87 Z1212 87),(R Z5721 u103 103),(R u87 Z1212 87),(R u87 Z1212 87)⟩,⟨Z2271,(R Z7191 u80 80),Z2271,Z2271⟩,Z3087⟩,⟨⟨(R u1 Z392 1),Z4690,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R Z1444 u91 91),Z5858,(R Z1444 u91 91),(R Z1444 u91 91)⟩,⟨(R (R u112 (R Z2504 u80 80) 112) u128 128),Z7576,(R (R u112 (R Z2504 u80 80) 112) u128 128),(R (R u112 (R Z2504 u80 80) 112) u128 128)⟩,Z3465⟩,⟨⟨(R (R u78 Z703 78) u94 94),Z5331,(R (R u78 Z703 78) u94 94),(R (R u78 Z703 78) u94 94)⟩,⟨Z1815,(R Z6294 u80 80),Z1815,Z1815⟩,Z2716,Z3733⟩,⟨⟨(R u4 Z989 4),Z5547,(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z2136,(R (R Z6698 u64 64) u128 128),Z2136,Z2136⟩,Z2904,(R Z4146 u103 103)⟩⟩,⟨⟨⟨(R u68 Z171 68),(R (R Z4509 u38 38) u102 102),(R u68 Z171 68),(R u68 Z171 68)⟩,⟨(R u121 Z1270 121),Z5757,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2316,(R (R Z7282 u64 64) u128 128),Z2316,Z2316⟩,(R u121 (R u117 Z3142 117) 121)⟩,⟨⟨(R Z466 u14 14),Z5084,(R Z466 u14 14),(R Z466 u14 14)⟩,⟨Z1505,(R Z5990 u94 94),Z1505,Z1505⟩,⟨Z2600,(R (R Z7681 u64 64) u128 128),Z2600,Z2600⟩,Z3550⟩,⟨⟨(R u15 Z720 15),(R Z5367 u103 103),(R u15 Z720 15),(R u15 Z720 15)⟩,⟨(R u68 Z1854 68),Z6378,(R u68 Z1854 68),(R u68 Z1854 68)⟩,(R u117 Z2738 117),Z3787⟩,⟨⟨(R u117 (R u87 Z1053 87) 117),(R (R (R Z5653 u38 38) u102 102) u103 103),(R u117 (R u87 Z1053 87) 117),(R u117 (R u87 Z1053 87) 117)⟩,⟨Z2176,(R (R (R Z6847 u64 64) u94 94) u128 128),Z2176,Z2176⟩,(R u121 Z2933 121),Z4180⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4296,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z1123 u94 94),(R (R Z5677 u38 38) u102 102),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R Z2213 u59 59),(R (R Z6991 u64 64) u128 128),(R Z2213 u59 59),(R Z2213 u59 59)⟩,(R u57 Z2953 57)⟩,⟨⟨(R (R Z254 u14 14) u38 38),Z4580,(R (R Z254 u14 14) u38 38),(R (R Z254 u14 14) u38 38)⟩,⟨Z1334,Z5788,Z1334,Z1334⟩,⟨(R u78 Z2381 78),(R Z7421 u80 80),(R u78 Z2381 78),(R u78 Z2381 78)⟩,Z3256⟩,⟨⟨(R u4 Z557 4),(R Z5139 u103 103),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1659,Z6122,Z1659,Z1659⟩,⟨Z2662,(R (R Z7811 u64 64) u128 128),Z2662,Z2662⟩,Z3613⟩,⟨⟨Z887,Z5405,Z887,Z887⟩,⟨Z2036,(R (R Z6529 u64 64) u128 128),Z2036,Z2036⟩,(R u117 Z2780 117),Z3858⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z4418,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u87 Z1174 87),(R (R Z5702 u38 38) u102 102),(R u87 Z1174 87),(R u87 Z1174 87)⟩,⟨Z2238,(R (R Z7106 u64 64) u128 128),Z2238,Z2238⟩,(R u121 Z3028 121)⟩,⟨⟨(R u4 Z347 4),Z4638,(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1394,Z5826,Z1394,Z1394⟩,⟨(R u15 Z2421 15),Z7501,(R u15 Z2421 15),(R u15 Z2421 15)⟩,Z3355⟩,⟨⟨(R u78 Z633 78),Z5169,(R u78 Z633 78),(R u78 Z633 78)⟩,⟨(R Z1760 u102 102),Z6222,(R Z1760 u102 102),(R Z1760 u102 102)⟩,Z2697,Z3708⟩,⟨⟨(R u87 Z950 87),(R (R Z5528 u38 38) u102 102),(R u87 Z950 87),(R u87 Z950 87)⟩,⟨(R u57 Z2100 57),(R (R Z6652 u64 64) u128 128),(R u57 Z2100 57),(R u57 Z2100 57)⟩,(R u117 Z2843 117),Z3884⟩⟩,⟨⟨⟨(R u4 Z158 4),(R (R Z4493 u38 38) u102 102),(R u4 Z158 4),(R u4 Z158 4)⟩,⟨(R u96 Z1219 96),(R Z5728 u103 103),(R u96 Z1219 96),(R u96 Z1219 96)⟩,⟨Z2276,(R (R (R Z7201 u64 64) u80 80) u128 128),Z2276,Z2276⟩,Z3098⟩,⟨⟨(R u65 Z421 65),Z4708,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1469,Z5865,Z1469,Z1469⟩,⟨(R u57 (R u53 Z2518 53) 57),(R (R Z7611 u64 64) u128 128),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,Z3472⟩,⟨⟨(R u15 Z708 15),Z5338,(R u15 Z708 15),(R u15 Z708 15)⟩,⟨(R u4 Z1825 4),(R (R Z6310 u80 80) u94 94),(R u4 Z1825 4),(R u4 Z1825 4)⟩,(R u53 Z2722 53),Z3739⟩,⟨⟨(R u68 Z1004 68),Z5555,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z2141,(R (R Z6712 u64 64) u128 128),Z2141,Z2141⟩,(R Z2909 u128 128),Z4151⟩⟩,⟨⟨⟨(R u1 Z176 1),(R Z4520 u103 103),(R u1 Z176 1),(R u1 Z176 1)⟩,⟨(R Z1282 u91 91),Z5764,(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨Z2321,(R (R Z7292 u64 64) u128 128),Z2321,Z2321⟩,Z3178⟩,⟨⟨(R u78 Z479 78),Z5105,(R u78 Z479 78),(R u78 Z479 78)⟩,⟨(R (R Z1521 u14 14) u32 32),Z6022,(R (R Z1521 u14 14) u32 32),(R (R Z1521 u14 14) u32 32)⟩,⟨Z2607,(R (R Z7717 u64 64) u128 128),Z2607,Z2607⟩,Z3572⟩,⟨⟨(R u15 Z724 15),Z5376,(R u15 Z724 15),(R u15 Z724 15)⟩,⟨(R u68 Z1862 68),Z6402,(R u68 Z1862 68),(R u68 Z1862 68)⟩,(R u117 Z2742 117),Z3793⟩,⟨⟨(R u117 (R u87 Z1062 87) 117),(R (R (R Z5659 u38 38) u102 102) u103 103),(R u117 (R u87 Z1062 87) 117),(R u117 (R u87 Z1062 87) 117)⟩,⟨Z2183,(R (R Z6900 u64 64) u128 128),Z2183,Z2183⟩,(R u121 Z2937 121),Z4188⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p23476 ok23476)
