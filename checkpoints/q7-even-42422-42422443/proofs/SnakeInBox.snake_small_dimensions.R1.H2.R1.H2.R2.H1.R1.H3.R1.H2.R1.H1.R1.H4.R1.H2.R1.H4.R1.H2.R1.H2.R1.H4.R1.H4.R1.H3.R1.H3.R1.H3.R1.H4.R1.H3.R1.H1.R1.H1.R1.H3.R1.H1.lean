import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1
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
private def s13179 : Store4 := (node (node (node (node (node (lf 155659) (lf 1515697) (lf 1007667) (lf 119860592590926)) (node (lf 1812111379) (lf 8117504253868195217548) (lf 1148555360443678942) (lf 1022413883442593828)) (node (lf 125356406538405) (lf 16711885001) (lf 3408215) (lf 5903651735997144842254)) (node (lf 12550824099) (lf 1117024664420122824) (lf 131956025983066) (lf 7674638252865355120666))) (node (node (lf 1646745) (lf 1026932878649893058) (lf 8389566565) (lf 1022413881831981068)) (node (lf 963870386017198226) (lf 8781587041621250719886) (lf 3260685) (lf 1022424879364341808)) (node (lf 3825606697) (lf 14832853197) (lf 3457383) (lf 936833390257324052)) (node (lf 11437512781245968695334) (lf 2056429) (lf 8412553062806469427246) (lf 7674728328156437577760))) (node (node (lf 13691363466) (lf 14564270279) (lf 16712130775) (lf 124804636262420)) (node (lf 12416458905) (lf 1761491) (lf 3162407) (lf 1022435875822960708)) (node (lf 12550758563) (lf 140202699612367) (lf 3416479) (lf 6493947550754970746902)) (node (lf 12416622761) (lf 1024109) (lf 9371783757939645825076) (lf 12416622761))) (node (node (lf 3288604689) (lf 14698504387) (lf 1007707) (lf 1022405086678351898)) (node (lf 6375563279) (lf 103367511432038939215151126) (lf 3211577) (lf 6125039685380314759180)) (node (lf 8781442908838841073806) (lf 15906676933) (lf 102266795671606) (lf 7674638250666331865110)) (node (lf 8389107771) (lf 7449731119) (lf 113262180548666) (lf 8389107771)))) (node (node (node (lf 1335435) (lf 12685090977) (lf 2056439) (lf 139652339056726)) (node (lf 12013756563) (lf 8707854109071898083468) (lf 8389599345) (lf 1022425978070679588)) (node (lf 10847144912192706764834) (lf 104576584825608357357961242) (lf 3391835) (lf 8117261024846317568014)) (node (lf 33538930286613) (lf 1117024664419893416) (lf 2031736) (lf 7674692296060883664922))) (node (node (lf 1812045835) (lf 127008023109831) (lf 8523817079) (lf 1022431474018287628)) (node (lf 1677910037) (lf 62127843434573) (lf 3293455) (lf 1130525564072607792)) (node (lf 1384615) (lf 1826911) (lf 3457387) (lf 882793492458504212)) (node (lf 12416639127) (lf 2056431) (lf 8486430111093989425198) (lf 8191345250811324891172))) (node (node (lf 9961593105863934074890) (lf 1646789) (lf 17114783927) (lf 124805710135316)) (node (lf 6107389979) (lf 14698569923) (lf 3440943) (lf 1022439174492110918)) (node (lf 3288637453) (lf 139652943790294) (lf 3473791) (lf 7674539171474529533974)) (node (lf 11585104750433446281258) (lf 16980484325) (lf 139650057355316) (lf 11585104750433446281258))) (node (node (lf 10805715087) (lf 44535388872717) (lf 2056411) (lf 1022408385615937568)) (node (lf 2617548835) (lf 119311441748119) (lf 3359035) (lf 8191093036038052151308)) (node (lf 16174686377) (lf 13208400242012121219142) (lf 139650460008506) (lf 7674728322658879438870)) (node (lf 16980091061) (lf 17114718439) (lf 119859250413626) (lf 16980091061)))) (node (node (node (lf 1597603) (lf 13356277955) (lf 2056419) (lf 136355548954736)) (node (lf 151734215417874) (lf 52232104501263) (lf 3383707) (lf 1022418281623388198)) (node (lf 1035927981128999074) (lf 122610245001371) (lf 3539291) (lf 7674638246268285353998)) (node (lf 103915996995749) (lf 892971) (lf 139653278580836) (lf 8191093047033168429088))) (node (node (lf 10403045515) (lf 1035945575865450695) (lf 8523800679) (lf 1022405085873045518)) (node (lf 3825410069) (lf 132505178595473) (lf 3277077) (lf 1022431476971077688)) (node (lf 12416589993) (lf 69825364451407) (lf 3482023) (lf 936838887815544852)) (node (lf 1515577) (lf 1859755) (lf 8855473078959908634670) (lf 7674692312553558081592))) (node (node (lf 113261375774858) (lf 1663051) (lf 8121131097) (lf 124807723646996)) (node (lf 119859250946186) (lf 14832836805) (lf 3244337) (lf 6789041407241773760524)) (node (lf 1433647) (lf 843875) (lf 113261375242286) (lf 6493974572352735019030)) (node (lf 12685107355) (lf 8523751535) (lf 8412553067204515938358) (lf 12685107355))) (node (node (lf 11879456909) (lf 121510062301381) (lf 139104127525053) (lf 1022425977802244128)) (node (lf 12013854883) (lf 135804250415255) (lf 3522875) (lf 675618010907705358)) (node (lf 3691421747) (lf 16175128805) (lf 136353133035596) (lf 6493974574551758274586)) (node (lf 2089147) (lf 17114718383) (lf 139650460008506) (lf 2089147)))) (node (node (node (lf 1253521) (lf 1613893) (lf 1728691) (lf 124803965157388)) (node (lf 5838921751) (lf 122609573945543) (lf 3293449) (lf 1022431475763118118)) (node (lf 2751782949) (lf 9224371956382669815962) (lf 3424613) (lf 720658405899026452)) (node (lf 103366241173668) (lf 614443) (lf 6862999539014284247086) (lf 7231952427191074488352))) (node (node (lf 7453250302387237781643) (lf 5973286983) (lf 7986798647) (lf 1022425976594284558)) (node (lf 5973155865) (lf 1080978823360118928) (lf 3211553) (lf 1022425979681292348)) (node (lf 385067) (lf 6376054863) (lf 3187075) (lf 999913472794427412)) (node (lf 11511308765289616048152) (lf 7584194661) (lf 7896044232040197341236) (lf 11511308765289616048152))) (node (node (lf 3288473615) (lf 13893214411) (lf 16711884985) (lf 1022401787874983958)) (node (lf 6375612443) (lf 14765670596) (lf 3408183) (lf 999876089398591500)) (node (lf 11142328842320922066958) (lf 1859747) (lf 139649654702126) (lf 8117288050842128351254)) (node (lf 9224218816401005428890) (lf 7449927759) (lf 139650191573046) (lf 9224218816401005428890))) (node (node (lf 14027202705) (lf 130306155323533) (lf 2089087) (lf 1130524463487221792)) (node (lf 98967322140834) (lf 9076770979996205891734) (lf 3457359) (lf 5903633721598635327502)) (node (lf 12550840499) (lf 16711999657) (lf 131955220676686) (lf 7674584209669826576410)) (node (lf 139650460467374) (lf 16174948529) (lf 126457528238156) (lf 139650460467374))))) (node (node (node (node (lf 548875) (lf 1515681) (lf 811091) (lf 139651802185806)) (node (lf 10403111059) (lf 8707800064226900869260) (lf 8523849849) (lf 1022418281489170468)) (node (lf 1368103) (lf 16711884953) (lf 3424599) (lf 6493947546356924235790)) (node (lf 6863008549520194945170) (lf 1117024664420122792) (lf 1867876) (lf 8117360110635189665818))) (node (node (lf 1646761) (lf 1630279) (lf 8389566517) (lf 1022418279878557708)) (node (lf 117659959230615) (lf 8781650092566125297806) (lf 3326221) (lf 1022425978875985968)) (node (lf 11342766245) (lf 16980353243) (lf 3539303) (lf 999883785980035092)) (node (lf 11437512781245968695318) (lf 1941707) (lf 9371783754641110941742) (lf 7674737335355692335136))) (node (node (lf 13691388045) (lf 1646791) (lf 16712130743) (lf 124804904730644)) (node (lf 14563942553) (lf 1794259) (lf 3211559) (lf 1022439174357893188)) (node (lf 12550758539) (lf 140202699579599) (lf 3383707) (lf 6789095455934860443670)) (node (lf 16711622837) (lf 893005) (lf 112162266251316) (lf 16711622837))) (node (node (lf 5436088337) (lf 14698504331) (lf 1007675) (lf 1022424877887946778)) (node (lf 6375530511) (lf 103367511432038939215052822) (lf 3227961) (lf 6789122472035066576908)) (node (lf 7583703087) (lf 15369543845) (lf 1490998) (lf 8117360108436166410262)) (node (lf 8389107765) (lf 17114734831) (lf 8412643141396086767674) (lf 8389107765)))) (node (node (node (lf 1597579) (lf 12685025441) (lf 2023651) (lf 139652607492186)) (node (lf 14161240211) (lf 1695823) (lf 3416479) (lf 1022431475628900388)) (node (lf 10847144912193109426215) (lf 104576584825607806998102042) (lf 3440987) (lf 6493974567954688507918)) (node (lf 31339638464533) (lf 1117024664285675688) (lf 2064508) (lf 8117504225823265783834))) (node (node (lf 9597722763) (lf 963883583378350274) (lf 8121147495) (lf 124804099375118)) (node (lf 2214797335) (lf 12396576851988690042896) (lf 3178773) (lf 1022420481854636088)) (node (lf 11879653541) (lf 52232909938767) (lf 3539307) (lf 936836688792256532)) (node (lf 12282388631) (lf 1958091) (lf 131953073193006) (lf 7674674288259443916838))) (node (node (lf 95667176464522) (lf 14564335817) (lf 16577781975) (lf 124806381305876)) (node (lf 102264984453258) (lf 14698569875) (lf 3457327) (lf 1022439175163199568)) (node (lf 4094042125) (lf 139652943790286) (lf 3506559) (lf 8117261029244364079126)) (node (lf 11585104750433446281242) (lf 15906676941) (lf 9372080995515052818484) (lf 11585104750433446281242))) (node (node (lf 11879456911) (lf 51132727140365) (lf 2056379) (lf 1022413883174158368)) (node (lf 11208532131) (lf 122610110881991) (lf 3391803) (lf 7674674273965792755724)) (node (lf 16174686353) (lf 13208400242012121219110) (lf 1671244) (lf 7674737329858134196246)) (node (lf 138551150198964) (lf 16040911055) (lf 126456320278586) (lf 138551150198964)))) (node (node (node (lf 106663500726410) (lf 13624713411) (lf 2056403) (lf 138554572243056)) (node (lf 1243022086067363858) (lf 100949364644900102929465358) (lf 3211529) (lf 1022420480646676518)) (node (lf 1035927981531660455) (lf 9224371956933029675210) (lf 3342685) (lf 8117360104038119899150)) (node (lf 846777897163571364) (lf 909355) (lf 131956831289446) (lf 7231871362397781671968))) (node (node (lf 13624270987) (lf 1646665) (lf 8523800663) (lf 1022407284896333838)) (node (lf 5972893717) (lf 132505178579089) (lf 3293461) (lf 1022439173552586808)) (node (lf 1450153) (lf 6376087631) (lf 3424627) (lf 846773490995822612)) (node (lf 66524279136309) (lf 1663147) (lf 6863008549512073887796) (lf 8117504242315940200504))) (node (node (lf 1187857) (lf 5302231115) (lf 8120901689) (lf 124807857881108)) (node (lf 981886983751221386) (lf 120960776290500) (lf 3260721) (lf 7674485122781442850828)) (node (lf 26941189316623) (lf 1876195) (lf 1425454) (lf 6789122477532624715798)) (node (lf 103916399648923) (lf 7584211023) (lf 9371783759039157452854) (lf 103916399648923))) (node (node (lf 14026940557) (lf 130306155323589) (lf 139105000063196) (lf 1022431475360464928)) (node (lf 12013887651) (lf 122609976533143) (lf 3350935) (lf 693632409685622798)) (node (lf 3959857203) (lf 16711999717) (lf 139651667968076) (lf 7674566195271317061658)) (node (lf 1499311) (lf 1974385) (lf 117661435084876) (lf 1499311)))) (node (node (node (lf 1384593) (lf 1459208065542299714) (lf 1126035161941164210) (lf 1022405085738827788)) (node (lf 10256777044238889312274) (lf 122609573945487) (lf 3178765) (lf 1022435873809694758)) (node (lf 3288670247) (lf 1810525) (lf 3457381) (lf 828744798566531092)) (node (lf 103366442524836) (lf 109412288176133264657432618) (lf 8855247898978539700270) (lf 7674674284960909033504))) (node (node (lf 1207006482650996746) (lf 5436416069) (lf 7986667575) (lf 1022431474152505358)) (node (lf 10805780631) (lf 1080978823360086160) (lf 3244321) (lf 1022431477239513148)) (node (lf 483371) (lf 8523604055) (lf 3219847) (lf 999920069864292372)) (node (lf 16711622839) (lf 925805) (lf 8043618184630142189620) (lf 16711622839))) (node (node (lf 5435957263) (lf 14698520779) (lf 136905708208312) (lf 1022405086409916438)) (node (lf 2214780943) (lf 1761367) (lf 3424567) (lf 6789077436038792790028)) (node (lf 97318524477583) (lf 1876069) (lf 1474612) (lf 6789140491931134230550)) (node (lf 1548349) (lf 7449927727) (lf 7896125300132025040954) (lf 1548349))) (node (node (lf 7674638256168252850316) (lf 121509793800333) (lf 14093884496544902529118) (lf 1022439171941974048)) (node (lf 125355601207458) (lf 1549304248486395928) (lf 3244369) (lf 6493929531958414721038)) (node (lf 12148170915) (lf 16712081637) (lf 1753174) (lf 8191093043734633545754)) (node (lf 1548473) (lf 1085498367919390896) (lf 131955086458956) (lf 1548473))))) (node (node (node (node (lf 286739) (lf 1450145) (lf 679987) (lf 119861129461846)) (node (lf 12013723795) (lf 8707854109071898132620) (lf 8523849841) (lf 1022420480512458788)) (node (lf 56628540203047) (lf 1117012018962432152) (lf 3227993) (lf 6789095451536813932558)) (node (lf 1482805) (lf 1080990369708572840) (lf 1884262) (lf 7674674281662374150170))) (node (node (lf 109962438312080) (lf 56630687899719) (lf 7852564533) (lf 1022424876948422668)) (node (lf 117659959222418) (lf 8781650092016033906830) (lf 3162383) (lf 1022431476434206768)) (node (lf 11879653543) (lf 16980353229) (lf 3359083) (lf 747685501624123412)) (node (lf 11437512780695877238806) (lf 1941675) (lf 112161863598126) (lf 7674692301558441803812))) (node (node (lf 1171471) (lf 14027399365) (lf 17114783975) (lf 124805307432980)) (node (lf 14564139161) (lf 1728707) (lf 3260711) (lf 1022431477910601798)) (node (lf 837765199679471754) (lf 1144036915530088654) (lf 3408255) (lf 7231817313704694988822)) (node (lf 16711622825) (lf 16980517101) (lf 131953475846196) (lf 16711622825))) (node (node (lf 5436219409) (lf 8043708269824413548682) (lf 2072827) (lf 1022439171539320858)) (node (lf 158331889188880) (lf 103367511432038389123694614) (lf 3277113) (lf 7674566187574735667212)) (node (lf 11216124826914795094032) (lf 1062975421309026468) (lf 125356540198966) (lf 6936804516513626652694)) (node (lf 12685107381) (lf 16175194319) (lf 117660227125306) (lf 12685107381)))) (node (node (node (lf 1335443) (lf 12416589985) (lf 2023635) (lf 131956697071716)) (node (lf 945853788618670227) (lf 44535523106831) (lf 3514795) (lf 1022439172210409508)) (node (lf 819750800968704162) (lf 122610379350171) (lf 3473755) (lf 7674566188674247294990)) (node (lf 33538661720085) (lf 893027) (lf 2080894) (lf 8191327230915257237530))) (node (node (lf 10403029131) (lf 1035941177416278210) (lf 8121147479) (lf 1022399588314824718)) (node (lf 3825410071) (lf 12396716465226405969936) (lf 3195157) (lf 1022424879901212728)) (node (lf 12416524453) (lf 69825364451415) (lf 3285391) (lf 999887084514967572)) (node (lf 12282290327) (lf 1958059) (lf 138550143057966) (lf 8191291208715307974694))) (node (node (lf 113259362508938) (lf 1712329) (lf 16577650871) (lf 124806918242324)) (node (lf 119857170497674) (lf 14832836819) (lf 3522863) (lf 1130524467245318232)) (node (lf 4093943821) (lf 139652943757518) (lf 3539327) (lf 8191048005539336503318)) (node (lf 11585104750433446215706) (lf 16980484301) (lf 7896044233139708969014) (lf 11585104750433446215706))) (node (node (lf 14026940559) (lf 114912724082829) (lf 8389369917) (lf 1022420480244023328)) (node (lf 12013838499) (lf 122610110881943) (lf 3440955) (lf 8191183108030599725068)) (node (lf 1080961229026295952) (lf 15503777959) (lf 125358016593996) (lf 8117504223624242528278)) (node (lf 1532087) (lf 16040911023) (lf 131953878499386) (lf 1532087)))) (node (node (node (lf 335897) (lf 14161600707) (lf 1859795) (lf 139654083887216)) (node (lf 151736094490645) (lf 122609573945547) (lf 3227913) (lf 1022424878693253158)) (node (lf 1035927981531652258) (lf 9224371956933029675162) (lf 3318163) (lf 8117504219226196017166)) (node (lf 103366442524850) (lf 811083) (lf 139653412798566) (lf 7674593220167616217120))) (node (node (lf 11476885643) (lf 4899528773) (lf 8523800631) (lf 1022418280012775438)) (node (lf 3825475609) (lf 1080978823360118984) (lf 3162391) (lf 1130525564609478712)) (node (lf 1515689) (lf 8523604059) (lf 3252619) (lf 936845484885409812)) (node (lf 11511025036863824265240) (lf 9224444023323630321834) (lf 7527109350565335220276) (lf 8191291218610912624696))) (node (node (lf 1140973581) (lf 6107537483) (lf 16712130777) (lf 124808529051668)) (node (lf 2214813719) (lf 14765719762) (lf 3309873) (lf 792710503452540940)) (node (lf 11142328842871013457958) (lf 1892579) (lf 125356003328046) (lf 7231844335302459260950)) (node (lf 12550824091) (lf 7584210991) (lf 112162400469046) (lf 12550824091))) (node (node (lf 11879587985) (lf 114912724033677) (lf 139105000063164) (lf 1022435873407041568)) (node (lf 6778429477) (lf 9076798002144061571270) (lf 3547567) (lf 720654007852498958)) (node (lf 3959873587) (lf 16712081639) (lf 1687630) (lf 8117288053041151606810)) (node (lf 2089143) (lf 7583965233) (lf 119860458373196) (lf 2089143)))) (node (node (node (lf 1646737) (lf 13758931139) (lf 8389599349) (lf 1022407284762116108)) (node (lf 100065759912082) (lf 122609439694991) (lf 3195149) (lf 1130525563401519142)) (node (lf 3825541159) (lf 68725718605901) (lf 3408231) (lf 936831191234035732)) (node (lf 1499191) (lf 1958125) (lf 7896044228741662457902) (lf 8191183119025716002848))) (node (node (lf 9664831626) (lf 5973352521) (lf 17114800375) (lf 1022439170734014478)) (node (lf 12416393367) (lf 1080978823225868432) (lf 3326241) (lf 1022425980218163268)) (node (lf 3959808043) (lf 8523604047) (lf 3375485) (lf 5903651740395191353366)) (node (lf 136901614297257) (lf 8389501029) (lf 102266661453876) (lf 136901614297257))) (node (node (lf 2214731789) (lf 13758980235) (lf 1024123) (lf 1022424877619511318)) (node (lf 6375612439) (lf 52232775720983) (lf 3473719) (lf 5903651734897633214476)) (node (lf 11879702671) (lf 13134604257418382426180) (lf 125356405981236) (lf 6936714444521079078934)) (node (lf 4094124085) (lf 8523735119) (lf 112162668904506) (lf 4094124085))) (node (node (lf 1204243) (lf 130306960629901) (lf 17114783967) (lf 1130525562998865952)) (node (lf 1026919682362613922) (lf 16711885015) (lf 3293521) (lf 7674521152677973508110)) (node (lf 12148170899) (lf 16712081609) (lf 1785946) (lf 7674593216869081333786)) (node (lf 1548465) (lf 974931) (lf 139651667968076) (lf 1548465))))) (node (node (node (node (lf 1204363) (lf 12685090993) (lf 111830139851395718072385586) (lf 125358687682646)) (node (lf 14161207443) (lf 8707854107422429315212) (lf 8523817073) (lf 1022424878559035428)) (node (lf 10846928735012546469922) (lf 104576584825608357357961290) (lf 3293529) (lf 7674539167076483022862)) (node (lf 33538930286629) (lf 1117019166727536808) (lf 1966192) (lf 8191183115727181119514))) (node (node (lf 1006739467) (lf 56630687948871) (lf 2023543) (lf 1022425976460066828)) (node (lf 1253401) (lf 1712209) (lf 3211535) (lf 1022435874480783408)) (node (lf 12416524455) (lf 138553297944780) (lf 3391851) (lf 828750296124751892)) (node (lf 12416639143) (lf 1958115) (lf 113261375242286) (lf 8191291207615796346916))) (node (node (lf 5301985295) (lf 14564270277) (lf 17114783959) (lf 124805575901204)) (node (lf 1269787) (lf 14698602707) (lf 3440941) (lf 1130524466037358662)) (node (lf 4094042149) (lf 122610177982670) (lf 3441023) (lf 7305604289999667413014)) (node (lf 16711622809) (lf 16175177933) (lf 138550545711156) (lf 16711622809))) (node (node (lf 9731956877) (lf 1679437) (lf 2089211) (lf 1022407286104293408)) (node (lf 10805772432) (lf 122610110882003) (lf 3309881) (lf 7674584201973245181964)) (node (lf 16174686383) (lf 1892455) (lf 1523770) (lf 7674692293861860409366)) (node (lf 16980091067) (lf 16175194287) (lf 8412679170193105797178) (lf 16980091067)))) (node (node (node (lf 1597587) (lf 103366442483872) (lf 2023603) (lf 139653278580836)) (node (lf 1243022086067363858) (lf 52232238784527) (lf 3547567) (lf 1022413883576811558)) (node (lf 1035923583082487970) (lf 122610245066907) (lf 3490139) (lf 8117288046444081840142)) (node (lf 93091568025198314593337380) (lf 1007725) (lf 126459138850916) (lf 7674584212968361459744))) (node (node (lf 11476770955) (lf 1035945575462789314) (lf 8121147447) (lf 1022401787338113038)) (node (lf 2214797333) (lf 114912858316945) (lf 3227925) (lf 1022425979412856888)) (node (lf 1384613) (lf 6376087639) (lf 3457393) (lf 792723697592205332)) (node (lf 9076626847213796245654) (lf 1859787) (lf 139649654702126) (lf 8117504237917893689392))) (node (node (lf 113261375783055) (lf 1777865) (lf 2039929) (lf 124807186710548)) (node (lf 119859250946194) (lf 14564352197) (lf 3211569) (lf 5903597691702104670220)) (node (lf 11068532865974057386020) (lf 827491) (lf 112161863598126) (lf 6125039690877872898070)) (node (lf 11585104749883086422042) (lf 7584211047) (lf 8043618185729653817398) (lf 11585104749883086422042))) (node (node (lf 10805715085) (lf 121509793849485) (lf 114852565098911132447113276) (lf 1022424878290599968)) (node (lf 11476983971) (lf 119311441649815) (lf 3473723) (lf 7674692288364302270476)) (node (lf 1466419) (lf 9076870067985174806694) (lf 131955086458956) (lf 8191291199919214952470)) (node (lf 1532079) (lf 17114718415) (lf 138550948364346) (lf 1532079)))) (node (node (node (lf 1188989886728962064) (lf 8338874188302428700867) (lf 1859763) (lf 139654889193596)) (node (lf 1237015) (lf 114912858300559) (lf 3260681) (lf 1022425978204897318)) (node (lf 1384489) (lf 9224362949183415074970) (lf 3375461) (lf 693636807732150292)) (node (lf 101167217918116) (lf 811051) (lf 139654889193596) (lf 8117360113933724549152))) (node (node (lf 13624369291) (lf 5436416071) (lf 7986798679) (lf 1022424877082640398)) (node (lf 5972959257) (lf 941365585509941392) (lf 3211543) (lf 1022424880169648188)) (node (lf 1400875) (lf 69825364418639) (lf 3449251) (lf 990906273405468692)) (node (lf 11511308765289750265880) (lf 1941613) (lf 7600896326860307644468) (lf 8191345261806441168952))) (node (node (lf 2214731791) (lf 6107553867) (lf 16712130745) (lf 124809468690452)) (node (lf 2214813711) (lf 14497235140) (lf 3473717) (lf 936825693675880460)) (node (lf 11142328842871013457934) (lf 1859779) (lf 126455514972206) (lf 7674566193072293806102)) (node (lf 12550758555) (lf 8523735143) (lf 125356540198966) (lf 12550758555))) (node (node (lf 14027071633) (lf 121510062301325) (lf 139104999932092) (lf 1022438072430329888)) (node (lf 10773348927599102173218) (lf 9076798002144061571222) (lf 3260741) (lf 5682272792713718054926)) (node (lf 12282405043) (lf 16175128745) (lf 126457662455886) (lf 6493992588950267789338)) (node (lf 2089135) (lf 13577312605488510795824) (lf 125358016593996) (lf 2089135)))) (node (node (node (lf 1384601) (lf 15369609413) (lf 8121131061) (lf 1022408384273760268)) (node (lf 117657945956498) (lf 122609439662223) (lf 3244301) (lf 1022418282294476848)) (node (lf 3825541157) (lf 191323345494092) (lf 3424615) (lf 720660604922314772)) (node (lf 31339772698647) (lf 1941731) (lf 102266258800686) (lf 7305793446681575456800))) (node (node (lf 112159850864778) (lf 13490512069) (lf 16712130791) (lf 1130525561790906382)) (node (lf 14563877015) (lf 6107619411) (lf 3195173) (lf 1022431477776384068)) (node (lf 11745452171) (lf 140202699612375) (lf 3391869) (lf 6051225692985136201750)) (node (lf 136901614297241) (lf 893029) (lf 8412553066105004310580) (lf 136901614297241))) (node (node (lf 5435957261) (lf 14698537163) (lf 1040507) (lf 1130525562327777302)) (node (lf 1812127759) (lf 52232641372183) (lf 3522871) (lf 6493947545257412608012)) (node (lf 11745452175) (lf 13134604257418382426148) (lf 139650057355316) (lf 6789149499130388987926)) (node (lf 68723570860085) (lf 8523735087) (lf 8412634134196832010298) (lf 68723570860085))) (node (node (lf 1543675923) (lf 8707854109071898132676) (lf 17114718431) (lf 1022408385884373028)) (node (lf 125356406513826) (lf 14564384921) (lf 3342673) (lf 8117243010447808053262)) (node (lf 12550856883) (lf 16712081577) (lf 125358956118106) (lf 6936768489915630878746)) (node (lf 1548449) (lf 974899) (lf 117661569302606) (lf 1548449))))))
set_option maxRecDepth 524288 in
private def p13179 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x205e127838a86bf03d4212835e901b110c40648158856101a409c1e908e9204609e84fe901f06ec28c439187221172406c1bb08b520160f281790f811fe621f836e8b630f7c2d847f5887a1fc60e1845a8fdb10e408284d10fea0682308c611090618523f4c13b03c21fc23f2c04707c2055a3efc1b10a311f5604c843b0fbd0a4e12b804707c20a4a3dfc0bf01451ee603782828f4309641a34113824e044a3cec01b003e039a3c8c01905791dd60bc81948eb30744067402f805e00f2396c38307461f421f5c44507d21202170c3eb05c11c3e07680f88d9b084411546c787d211141b7812907151ad6094810c891b03c40864309891a0c222a5c3c908e51236246854b06891aa619184768d3b0c0422d4399826a0e121c9c399072512d607a84b48cfb00c4028454d802e124c0b24541823a0a5a1a6c1f7069909fe1e5827e8a7300c402643f187e214d621e84808a630c8415c452f80da013a1e6c3cd08e914b61f7850e8a570bac1824529879a0c94239451f82660e1228ac43d0a270fbc240450980d6013a282c211045d12d621284b4886f117c28f438f88c61fe21c6c38f0719089e21b822689ff118c3df429786a20a5a27bc4690a0912b623184ac86570d44195430988be0c2227ac3d50fa9073623181cc86bb0d3c1ae436986a20da21b5c35106d513ce29684f6898b14b426244a18a5a1282269c52d09a512be29a84ae89bf13d426f44f18a6214a226ac5310a5d13062798512893313cc27f44938a2a1352237c53909810e6e295839a802f126400b43ff8926005a1ccc4f109ea15341a24393866a03240e5840508be07341cc83ff07260d142a285410a120c2a0e7c463039d072e23181ca88bb1174237430b88c20c2a183c461060d0d7e1a7835e816f119405b467988ca1fa229fc4670a7d143e233850e8cbf01c401e463f82521e82240c46709010c562348314863311a418c431388d20c4a18bc469062d0e0e234838288ef119423b421786ae085a1b7c35506dd076623581d886cb0d4c1b2447588ca11d2239c46508e5180e23487e48c0311a43f6454383e2033a29dc40902b114de01983b48a670c340674521845e0d5c10a841a8a37106c04683b1075e00e43eb429787ae0daa0dfc06d052e00cc026414f877e03d40a741bd837e06f228cc44105fa116a282c2c3083506f60de802489f31e44396818b0f3913a63ba875901be1c3a271c3e505620fea268c35107b610e426844d786a2041421c83db09de14c4290836a89a304141b544c789d2150c25ac34f0a2e0d7a256c13d0f710c2615f832d0611125629884f888f7060c20d41c988c604f40e4418f831e146c29884d68827146429b84c68813132c277433182ee0cc21a2c45f08f50bd617e82f4866f14c428d43318376065a195c3d706d105ae29a8495002d02de05b83a907f60df4204816b02d20714169c30308b5030640380c108b506b629c84b48183030440240b786fa06b405b8409038a116a159c53b095902de1be81ad06ea014c03b82b10566113c20980b706360b5205bc41306621b341698679016e1e8c363823905f6141429a832a866311a4193432b897603920d6c3f906ea0dfc1f9844f08b20cc403b806d05620bf42348467068a0cac35a86a90cfa18fc05a81ad01b6197a0d6c33702a2054c34e81ad02250cde090805300320594268853509c606dc0ce80a286630dfc299432b88ce0cdc198860306561822198c32d066217fa19bc46908ce182c30083370c09202e05f809c8a670c0c01244db8a6e136a203c5370a66101a252c5390949147e21883d705f20bdc194822308f6147c1b44809838e05a224ec53b0939201e061880580ea0092401c077004920061fc820e89b313ac26c47ff855a141429a84fa8ffb01b401240c5818a00923fdc46908d6033a068c2fd05ed033e0688007019d05a60b5816900491fe60e6830b09e213d428847eb88761faa3e8c4690fa1140e29b850287070b0c1c147f789ea13c23fac4dd0fe714c4290453d8f8a14f23f8c1750fdf118c0e447ed875e105418b47eb81320692113c22706d11fa61e284748fcf092401247e584b60b0c1908316892f125c00b47e389761f8629a84e28a0f141c273c51509cd1f7e15f82e08fbb0f9c1fd45298a520e6a29fc3e30901122e245853e84ff087c13f43eb87d6140a3e7c01d0042039a292c0170f9e06e2052c08301490fae29b854684530d541f5822908960dba287c447090113361e284cc821f0d541ac810e89231244292839a891b123428747db8a8214223ecc26304c2004a28fc51f0a8d1f5e1ab83590025133623581e708e9123e24784cc8993132428fc5370a3d1f5609c816302a9149e293839a8fa704f40ba81ce8fa30c8c23944cb8a62132a3e7c4e5092f14b424b47a3842208b23d0c36d04861f3a3cfc12f070d0f1e1e38237046a1e821e3c7a304761e7a188c3cb078e0e120ebc0cb019a075c18883b48f9f0444008822e8f9b0d542338445083512fe29d84be8f9711941e48474838b07140e380248f93117c21a847a8f8f0934012438d871a0e4420381c90a6614dc27647c58a8613a215cc46905860c4a15ac2b5003a0ae23e1c17903311f060e181948f7f03240e747bd86a6087c1b247bb8a8a13ae2a084ea8f7305cc0e445278a82149a1c1c32306250e061c080230705) (ReplayFast.packedGroup 6 0x118c19980c904ae11ec277850d1022101418547e383de154a0dac0b501ca1f8c0da447b827a11ea184c32d06110c4e120822e84bf097c1a0831291570bf41a3427d85a209f2068c2c101a1224e051809d08820a22443c24700d60312418c07f0c9d205612a84f086bf0efc1af4813878a204a0c7c3bf06be03d40c7445d82ea224c30643c187821172095c12b041d18360ba81c8842308441104413895e20b21eec3dd082517161d58286898f118c09d83bb09e10e361c68402883f105c0ca438d890e0e3433c8586871b0e34201c4830b150e360f4838d083e156a1c6c4870b0e076c0f485c5071a156c2948403085e118c09d888709de131c2be881504aa0f0c278858307ae183240ac5f706e217e41eb8392871b121c2c381e90ab610bc0ed8175071a118c443839709da20542c1860d86e216122e2c1e9090e076c3f285c5110e131c191854b0c191f961e287d0898f03d41df84c68a7b058c3f241cf82ea073a206c34104be103444d445d83c21fa429e845c8c270e744188287048a0aea308c6110c26185a449c10509da136c0d0448b801a032a1c8c4eb09160e443f742b7849a0ada308c44f09121842209c25311250ee6243858c829f0ee40b1835f0826053a3eec1670fb922a601a80ca907f0efc1cbc52301ea131a1cac0c908c620441cb84ed072a0c2a23dc25708f50b26164883f0625229e223841a914b0f1423948a38322106a450c2c7067e0c62302c33b0c09227e2438586867b0cec19e489d8aea011c2a9489b8682144a287c33f0a1d22661e48364902b0d4440a417d82fa14461d7841a82fb05ec0be450b911e106a27ac3cb050511ee1f084f08857041427a436b879e10ac1b54407801e004423d4395872a101a1cbc4630a16144420387f7072e073a1c7c0c9071d0aae0b582aa912f002c00780ca81a7003c0694893878613c2206c40d06311e5e06a879683a710640e9831690cb213c1c447d986ca213c07c44dd89961372366c6cd032905f620c817d0fb20c6241fc26300250b261648261062505060a08009001a0332291c17303ba148a263c425098d141e0578864817302e4283426d80e609b22f4c37d107d10de1a8843689f702c427d4379881e0de22f2c5e50bd120de1278836891b10e42464393866a0e4a443c1750a4521461f4885090c302c4449482581622182297c261110d0246057809087b30a6c297422787b2089a3e9c12b01f51b3605e88248a8310c42a0429788620a5a195c4310655048e23187d281d7048c07543a1847e1b3205bc3a1016d1e8e11f87a290a31114428488f82fa223a149c3330525031609880c4808701cc021453980da0a6c29c4895817205aa442c07111090ece1d683b30549224e0c58094807f01cc13b803e907b030c41e489188b2083a3e3c0c301cd1b1e36383808117022c04a403782661f1a01ac037006a0ed203cc07902660fe40b6488f82f6004a446c12f01f5200e05d880289b305d40d284d90fdd222e206845a8033007400c415787aa055a309c4870c250b2e1658312911307842b348878016003c16480cb062d2216016803c910712142c3482d815220b2440c02711011ef61e587bc9103015401d487f8476125a43ec30d0a6607c41a4487b818621e603780e6811712cc27381b88113022c044487780be09a401d487585860c5a1a6c34d009d21ce120822a90e30acc437c4b901c90c56161831490db03b40c1486b84260882434c135070d20e6057883890cf0bb440c486581ca05ac25d450785f6141c0dc431f88da0c7a431c0b3047a193a40cc0bf103114b6037802486870d0c29648618102062c0474017802e139c0da485f853e14e23e3c0790f8d1a0e0c386830d560634326485d80ae18ea42dc41504320b5a327c49709620242033c0670056012a0c3c85b0c9e061c323485b8312062c34246938d26062432445ff848217fa17bc3f3073103f61a9835901f908b6205841506aa0d5c17c82f7053208b242cc35306b203fa42bc29b105117fe1aa835705d608ba138c271048a088219ec33d0bfd03f609680fc90ab0d4c1aa88538042007c1c245e5865a1792093c1270221214635a836e909f04bc1b2484d80e201e414147b980ee1ee2425c2d704f60b52424c2c10835089e1a8822682ff110c235817e820304bc080484783d211da162c2c5108b0924110484388ce1124420c1770835148e09d87ee81d703ac086448d89a2041429184df03490de61bc848d06dd202e04280bf013e202c17481ab107520fe1bf8024810f0ad415e806d054902160428087107520f603b80e69077115420d47f981420a26043808508350a060158067007909f61ce83ab050509be1c287f90715076614483a30501060613e826f076905060c0814103b113ee04781b509ce12ca155c06309f60aac1458828907302040484837871220d600f830480330064182483380e60aea136c26d057914c612d853090630e741d5828484f3008c00d82ba84db09b413c83b4859f0b3c20d482f86c20882044c089083520b603f8090905703b407e403f805a00fa084c19f01d20422414c02b00ce01320d7c417081606ba413c12d01f50c7618e856a8217046c08548258352028a411c13d02ad141611f85049043110c27b481f8176028a40ec02d0199206e1ef83449033020c04f47e582721f920bfc17f0835)) (q (ReplayFast.packedGroup 6 0x1f6236858a80e70c742c54065815a067c08381b7098a1392021c277008500fe01f80730d5a048408f86a10a221a1a01fc03f00e61ab4058807d0cba01fc06c808f00ca026a06cc073025a1ab204dc07f0d7e01cc35680b106aa0d5c25584b1035a125c11982370d7a08bc16d809b033a067c088869480fb01cc35680b101b2139425888af0d0e062c412808f0cc601f40878625029215a4350410f86b20d5c18540d9807e019406c410b824a056c08740d9807e1afc06c80730d5a02c424b40d9846608f411b85950d8100fe03980d9082e0654085803f0cc6020403986ad01b2061420b81970162023c15984b90a221a8407ec06101c9036601f8663010201cc3568127016203f404784b109a604c4337816b0d42018427d819d01b2035406b86c30cba18dc14d83d900da01340a8800702ca02741f9885482d701cc01f866301021ab405880fd011e12cc27381270ad104c610288590d0e1a8409881490c4904c620a804304ee0b6207ec07301fa1ab2096c18501fb062c42c8686807f00fc312812d0d0e03f40a686b681fb04b401f80fd0cde082c343862502921a82096c85900e6105c0ca80fd021707fc337403f882a00fa07ec0fd00c2017408586a0824f0d4c1aa811702421a841fc824d070903f603986ad016203f4072403f807e0b6207ec0730d5a02c41a9835509761f8405986870a221a840908859030a06e4227816b04661e7a059c4b905662182039c12701661a84039813509ba09340e2407380e60b72059c0b301fa042e442862481fb04c4343814d035102ce07e866f01661894112820d0d4103f633180b30c4a02bc07e8225040e1ada059c663034e083435080b3045a03f6040810b0566023c0c2818d01fa1a1a059c127016602a4360865d0496200c09686870412051c35b4207840e1a820d3c66f0cc6069c06b8636834f19bc331812710ae03643614127824e1a5403282010d42046c101866f015e069c0a881530c6e019c10086a105bb089431241a78d7e0fd40d3854c845b082435b422586a60d640a488270d0d06a610386b6826304c41a9835901f5019635f806500b6017c35086370abe18920d3c23305b9042e0858127834e049a085c695021619740548225045a0ffc10081a90d4108b611982dd045a0b7e09a845909b908b6119840b082e10441aa86c1047208b420f42dd86a60d5416e86be8217042c10086a08217042c0d4c06105bd042e34a811b0216133c0d482f707fd06a61a98355046606a217bc0af05bf080c337410b817a042c34a835306aa054410086a10236054c31b809d000e012c00e805300d201b433786bf015e0ffc16ec23d0d82116443441a985ee0592085c1a9021508961a983590232046c34387d30d41042e0ce8695098612dc205841708220d5432e80a900fe026c16d82010d42046c16e86c305be007402983130a420ffc31b86bd02a6089408542df85be080c31b80db0cdd0c4e205841708220d5400e805300da14842d783fe85bf080c337806101aa0ffc33185390d7e217c2cb42dd85b60d541ab82dd05be1b0418986bc8b5f1afc2cbc2370d7915a62b481b88b2b204435e4569889e22cc12784530d81157e015865e883f148435e4107823a067c08341df8ffa07cc08841af81b618ba0c3c0d501ae18b20a7c14f030e1762049c40b06a60d540494187883e22bc0f781df030e06bc2acc417032e07aa20fc5950b5d077e0c381e9030e079c2e4856906a620fc307411186aa0d640948110830f077c0d78417032a17240c281af0d5621640c341df883e1654456855903de157c2cb81df0ad1107e0d7841e8b2b0d541ac814f02a2045445d85950cfe06bc34886930ee919fe1a9835903ca03fc450867e8b2b04141aa85948eeb06bc3ba855e9177053c0a881f88c2f105416a427186a60d5c138412786aa0d6409341af835e06c40a78353073e070c0fd84750c1e17642e4861702e210940f1818e8d0b04d4205835306aa0e6406085ca835f0d541a98381026a13741d3839f0d09053e0a781af102617241a9860f03da22e641f8568914322842af48b7849e22ca45ac13509b922ce0998408835f06bc09a814f074e0e7c0dd84dd0d0b08041fd466786a60d5409a8249070d06d630d866b0292199a0d7c1b5040a06d40a783a7073e0fec03b81af0176039a0dac8af082e065c0da81ed03d5172e1d3839f07f506d610781ed115e1a0c45784170326053c0ce85cb0b820784342866d0d560fe408f86bb00c606d2458c40b08b522be1a98359111909d613a822090230d541ab82ef045d053e45781851022185442c81f30d06076c1a9860f029e16ba457c55f1022105c1a98359111a065a456c39f08e9228607a859090230d541a981bb070109be127826e835f06bc0f987fd8252043a308c35306aa183600e801b070914461a983590fa5024612382d480030004048450b849e0e12158c35306aa006c1588384829f04e40a744dd849a102225fc6110b110b2612587fc81ef033c06582c300120b22049c69d0a3d001605881b909c20acc25f8093000a03da234c7eb09ba05620aac3db02a90cfe23483af04c6142a163c4690a220c620bec469058e0cfc223817d114111ee218834488bb10e422e41cd827a0732204c35506a60e1a1fec2bf07290556306810508120552199c3fd06890c2e016801284af) (q (ReplayFast.packedGroup 6 0x5dc0c941ab8f9611940e187f1059a106c0cd817b111906a61eb847a834f0df427185e9037a0b4a07cc4611029003600680f8833b00b4065418f86760264170833b0f91046e08d81210f55051e0a581470dcd061e23388a6821703241c9846d030d030e061810a80cb0474032418788660c2204dc24d013505ae19787d4803b00741584035806a075a0b2c3ab0c25056e22f83dc82ab10940c7412d849e04cc403412781ae1bfa092c1ab083501b61438285048a01b415d410f82ee043a08cc07310ea15f2087c44d1091042e3e78304819b00b418680cc820f0b0422082f481c7007400d838881c30c0c07340d38016034a06ec2a90bc1036602380990df9031621d8394818312242c440b3827a0552053c3c507f50246094824306da0e12047c23f0421020e28983eb0461012602d887e802b0054000403f8002086420a87c705ad005610c80148057216c0004015882a0b62001c00304350006024803f0106043c015808f002a02bc059886f009200fc05382d10056023c00a80af0122099c1598001012a188c0c2818b10b21872059c0a705be020a000c49d0566000401d4083814e00fc04184590ccd020e041803f014e091c1a9835501b20e041c282fd022e04bc28280b30092005405780e50a0e12e411b82b3018902ce00a86b10d1602cc06040d98056172a062c0150d12218435740c18106012400a80af01c9020e015804900c601843524015807e029c1238049002a17fc408865701ba190200ac03f014e0b440488267009200ac32580610ca6020c32a823701820ab424c84bd09fa124c1cf83af050a039400a80ab02ca19040a880d90c86035c033862a818300ac1fa864a810700ac01f864b06a60d64087861902922234323402b807e029c1688091048e0ebc1cf802b033a0a12015c88500e200fc08780a7048e012420a84170182020c01587d7020e0232060c8850092030432180c501ae18aa062c35906a61f4c01f80a70182191c0878655110a0b440488267048e012420a84170056042c44387d70c9219340468119016a204432982370555030603880c1110a01c41ac83530fa600fc08780a7048e012406280e101c6035c32c803f014e01c41238107817e03de099802481c70124057803f014e091c31a862f0c7618cc316811f102218e411b808081c3012404b8187035d0306015815d009502ee4388094814f00fc30b827104920d541a980bb0a3e029c40488b2817700fc124861704e20d4c1aa80bb0b960e6205dc03f0c2e09c412480a788160492040c0810c9d026e4588408811f018402e86208107018c42e4049809200fc0418631011e043c122819d06a60d6444681b4811f0ebc1a9839f06ae0924110808f05a20a04142408f86a60d5c124822104ce0444227867308160e9c1cf83550cea116c11e839907e60fec03586170bd209ec053861b05f6017c3ff4083807e102c1d38353073e0d5404180c10492044422d8399041a0fea041c09b05a2049a024c03f0092020c01f80c106aa0a2c3d1808f020e105404d82d508160d4c1ab87cf0f3a08844258321068e0be40ff80bb01ce01d41ac835301f60d5414587a301c20a3435286bb029618a2070c6270d12053435c409b86a60d5c123809b044103060d6803e81070d5414587a306a60d5c338828d052219cc33d824504e2043c110861b04ce220424f84af075e105432282d5105a196c1768867062e0d1a024c03f00920304338808306a60d5c11f822106aa14143d18045074e0ebc20a82a30bfe0bcc32d884b04ce186c440849f08261912041c35306ae19c411f822104ce0d543d18271021e0a6433b861b0cf6220407080e30946198432d84c1010603dc0e8831f0cd9030601f81ad007e0d4c1aa8249018214143ce83870d0a1462060c3af074e01141508353007e0924205835501820e1c34282d3007e09241a98355070a0e9c1cf87e700ea0fea060c045074e0ec409981290d461a5c0b081530aa1012601f815b0092069a02cc0a91061012611182490092015402c80c1021e0674310404986a60d5c124822104ce088c024849f110206b4060c35306ae092411080450c5209ec096852d026604a40b586a502a61a62024c223008a06a40608049004e05ac0d6c271024d01260228223018206a41a983570492088413380490952129c249849d007605ac0878621035a0fcc0b281df0236187a0d6c4af06a609241aa8385073204bc311861d10c218620b5c35306ae092411083a7075e0ec4150862904f604b42a8816b0a59030612480c0835309240a887fd03521a640a980c10d4906a612481a9033b0d4c1aa819c835306a403b81510ffa1a3c1018691024206b43e3869a835301dc257815303520fe40db82030d3d06de08e81ad0f8e1a9a0d6c239112906a61a9824906aa0e141cc851f025e1a7c34088610c95069e1a9835506ae19cc122810f0442186c133802700aa00ec24d84a5009205443fe866902a619ac0cec3f90a3d024620a835306ae0244110416b825205820adc3af04460e9c02282a7054215d2098c3fb0701049e03b8126825b030c30b41278f8e185a092c45b02230e9c1a9839f06aa0e0445983fa821f0d4c1ab824504e9041e365828d0d910366041810e81370ebc1cf82d10186026a060c40b02660304459409b90f20a12047c28f05221b1201fc03f0ca1) (ReplayFast.packedGroup 6 0x139415988390e8a1bdc024874881671d4438c86f90eae1d3c0c5815307ea166a052c0b1016a1c62050c0cf089e06c4030c11f0e821cf43a287170e8e01840c582350a4902063b0876b0ed21c7403082350101003e07c81e7019e04e41a480a1014a06c4043813901f21d340fd87bf0002003a052c139010e158c04c857a810f03e40f484430376059c07c81e9010e160c41f855a810f03e40f3856680cb0c8c00082c305b1004619187d1074621d2007c88b05ad00160fd80f8800314a407c81e903ce119400282c5000206ec22b8144800303e42948005108a079c00083230a5d00060aa8139069203e42948005108a002c02081e701a607a404d8465058a021c0a2843f04920e14094801b057a041c22782190002004441d8195001e07fc08b842702aa156c0af84f900ba0504059815100ca06c4391878d0e9a01fc4314087820e03e42948005108a05540058041049221ac04781e9032a04e404d880d05a211cc1ce8349010e03e40f480a50306156a0aac529000a0b1407c81e903ce11940aa41078a52001416280f903d2079c232810702ab10f40fa8144820f04e4050400581f207ec002813907921f4410c800101f207a4083843d0141001607c81fb07921f441ad80f903d2065410c80010272079c2278107087a033c1a48004816706bc2c68567068a151427585230ab5029607c81e9016502160358024801f03e40f4819504320004294813903ce026c2278465010a20340528155001e041c1ad83c9087a1f441a480a1000b00140d8c567019215f2050c1b10c120cbc30540858606021404f400f908a0b140078145014210fc42940058e461e1c3bd811f031600120cac3630201060e0af8183032a062c39c826b0e7506563db826b0f69060e3d3826b0f51057e36c86ed03161ba20aac1c708ae1fe20a2c219108a0004203413982aa03e2079c0f3028a001e0038182825704a401240f988ee0c8c2be81bf069e11d40ca81ef0256057c1db8477063607042a9825507be04e407c850d0a920ccc18341c1832a0cd409541bf8f96160a0cac567032a1f2c41f8582832b06542ad415f832a0f34059c0b30b8503b607680fe828f051c0af41bd87aa0f4c1e785a883630cd430241ab8b560aa42d3419588ea0e7c23b81c30356103c0ca41a78ad60aa42ba41a182ea04ec27f40d18882034206ec0dd0bb9057e3d281490ddd01963d687b50f4e01943b740b3816615140af84eb0a45059e1a9810682bf02cc2a4833706be17740f387cb0bed056e21a81a0820f152c1e48465020d04de21e846506a60f243e5854b03f6041e22d82cd05a220ec074c7d901da0d92059c0e90256026c2fd85dd0bfa0eec0ee852303ee1f142d2813702c607d42fc80b30ba903a604d80e90a4613bc3e287f30bf60eec1e881370bf20d440d484c704a20ca404d85fb07a20e0c19484310bea0cb408385f2826f12d41b985f681d3026c2fd85dd07a2079c23b81ed0baa10d41a28323066a17d204dc09b1026156a04dc0e9107e026a008c00f0022060a074c37b0136204c1ba80e90b22163c2ae81f503ee148c2b284d70aa903a604d83750276204c2c7855d06a20f5c3f285290a4615fc2b684ef078603e204dc37b0cf2079c1ba85eb114a0c6c409809b080a04dc0fb81f301d214a43f2815b035215242a283370fb6057c18382550bbe0d7c2da415f8b7605c42e7415b8bca05560fd851881d3174c0b885c080cb03a40324137813605bc40981010cf2079c4528465026e20340fa81550b3216842d187e5101e0b3407a83490bca1a3441d4155826e19e40fe809b02de20340fa8443114a119416681a7029e20ea09bc09b080219e40f383750bd60d44409813702e216642df83db09a204e43f28529077e147429385bb04aa16d209bc67903ce158204dc67903ce0dd42f581db10260704406809b026e116c0d8815b0fda16cc0aa85d082b716640aa85a0826f07044068375013619e40f385eb102610f422087e50be217940d48549066e1fcc14b813706be166408285b2826f174426885a0813707041bf8679078a11941f387dd03f6116c04d844102be07dc0b383e70cf2079c1ba85eb06a2204c3f28529069217c42f281a90a920cdc3f982970656040c1118161026e0ecc0de822702b6176a0afc15f037e0ed20e0c1c102ce19e40f383750bd6204c1e287e505fa0c0c0eb85e90bca138c0d48549066e1fcc0de82270bce0d7c2dc41c186fa070418181690cf2079c18185e905fa1f941ba85eb10260f140eb85e50352138c2a483370fe606f411385cd09a216720ebc67903ce11541e287e505fa0c0c2f484e30be20d1c29f41c18cf2079c22a81f503fa17c433c81e70b3e069e33c81e706ea17ac1a88813078a1f94294880f034e17940d48549066e1fcc0de82270bb604e40ad41bd8b6e0d7c2f140fb82f603ea0dbc10507b604f40ba853b09fd050630788b9025707c409581bd0b9104ae0db817903ce1f2c0a081d70f8603ec0e0812a83af1e7410180fb032506f60f387cb036e07c430581e708c206f41a78475076e0f3433c81f103de18542b9855304aa04e41ea84910a2e0d7a0dec1f10c1d06de0f386a8804300843c84135825e04d40cb41b585fa16220d7c3d707a216c20bbc177032605ec0864119863601cc2fa82670231041e083822306d106b61a9841a82ef)))) (q (q (ReplayFast.packedGroup 6 0x7c4133805500ae080402e81b1002e01fc25882b3094212e407286dd004e00ea02bc20f00f60712019c19b025e0092006c3030602113c23e80030c060d1c12c83ef08ce0fcc073879d040a080c0f8805f03ea07fc0378069020e0a8431f800d06ce0dcc07d882b00ae06c4019882d095611bc03183f5023602cc0a5405780ae0fd405140578e5e1ccc0a686d4801b0c44006405184fa0592010c39d0b890036306821f0f71000e00183f3001a0144010840d064e1f2c00f405383ee05b2010c05100320fcc01081a703ee07d41a6805280a3003400183f3060607dc07c832706820ad402881a71122021c0fa80538f7e0122028c3f3056a07dc073879d00d2014c04f81a703ea01262ba85530ac603642bd400d801a000c23b8040801b000c23b846707e610f4180830303ee01641a082c310ea180415a81a704c602ac0f881f500a2003402480bb00fa1d9c06a8788801b0984073820500de015c19f800d028d0166039805900ee07d43df8085009101de001889080b3081403981f501ce207c03b806900b20fd43c5876d01be1c5202cc7130ec6037c3c1404f80e203da001c1fd00b2000c168846700460fcc029804f08e20b3400f883706ca11143e6806191461c3a027c0590006008c00c83f300420c9c1a080c3009e0d34007405f83ea1efa02cc05907e6000c2a5801e8043092c010830480b3000c020c0c10b15007615f80c4801f002c020800f003a0522029c3f306aa0d4c285404f817e093c012404187ea002a006c0b1025e0032019c74301521cfa00ec0d701aa0fd437e400f87ea02ea005c00f00be054c06f870a80070c0c180800b010a000c005829d05361034227800103ea07c40ff81fb064e04643df81eb030a00743d7873702421eca00ec3f50ec61e5c3c1400b87e60c04001840d001602ac00081ff064e01cc024400b8106007415e400383fa0fcc001800b03ee0d541a9860d009d002e21e834709ee05bc0558003105201141dd82c307e60ad40ed846703ee013c028805300d2002c004803310e60294168804103ea07940e188a310a201740de80610136016409d87ef09de13541fb80a101f901860de808101ba072427784cb07ea208a020c01103e207aa001c34700220fcc180800306aa0d4c20b838503e204d40f54003887a0fcc1a382c3002207dc0ff83bb03b6119c27b80ab02de07c40f581f5114605ec35a847f015a0b440018041001621cc1bc81bd0136069c09d84630fde13bc26584d500c20fdc1a884f102c61544129854e81771d5c38680df0ee5000e0f581c3030a0fcc15a8055034e000c05d80a2815b10f40564049823a012409384e8815b0d1c161815105b101661e3872b015a0162083c0b5059a0b44083841a82bf096413f415d8586097a0aac25d007104fe0e981ea81e30dbc42880f10f9902d600a80b481f703ec0cd407380e615f208fc30d064d023620b841501190476024874a815702fc04f4023804620d2042c1330109020e2ff8082813f119c04f87bf08920a2202ec0ab00b904262338089115104061208230816b0b3c0ec404d86aa006c094804d009e0fb409f40578f02015c38840b1816221b40d640ad8f36047c3c740a189720acc05a80a080bb017438c80ad0e4d007e127838b0d8e007c120852a81ff0bac1b740b381661d22046c08d0fad036e1ab8406816b20e4416874881671df4084877880ff20b403f40af87120e04097889880ff01fc04a40ab815e02aa058c0ed01fe0d6420d40a9823e062c045407f80fe1d6c0c6876480ff06240c5875c80c702cc3bf405f801e03540a9405b818216b200bc05b01b5000e02a80030e321cac39387290e4a02b40cf823b023a005a001c05d012a12c403180030f2a1d5c02f879a80c71d543cc879300bf01fc0cf811d09f5000e27984a1047621fc001810080bb02c405780a90ea5000e134800310ed016e02d80d701aa1bc202dc71901be1bd202bc0df0ec1015602b805500be016c36740558dca0154386405780ba018c02b86d2815702d4055871a817702bc05d41538ea2035c37d4151814a0d1c109833e82971ec40a586ea82430484045c0b10115036e379871f01b61c5a09fc13f0a6e0582040c3f30356169202cc0590eae1d24057808082931c1c06d8748828b0e84115821505b1050637186d101b61b6a09cc3f3097d04de12082ef024b02fc1824107873e0ebc14141018dc2047437140f58866063a069c255071d00a61748124804f00a4013870081671ddc0a686de814b21d445540a38e6a028639881490dad026e0bc8566812f00042c4409185860c8c12f408782ba1422041c3af074e0a82032c0eb025205da030c5930aae14f42bb400f8e061dc406d8740800f106c07983b4800b0024003400180ca0004007843d03ee03e40f380cf010e04e40f4809b000a059c08081fd036201841df855b01ea0e5c3bb859f02c617b2030c5d70132181a024c09709d2035406d87088003003c21e80f903ce033c09c81e9089e1194024853503fa07ec0ff8137074e1a7422d810110160004041809103620294030873e8123033c0484049801e10f40fb8087027203e40f481e701360d1c0fe81fb03fe04dc16980010146033c024809183621d0a024c101019e01240d8873e80930294067844f01420a7c14c8091016601240d887168093047c0c581b909c2) (ReplayFast.packedGroup 6 0x7ac02181ef07b200e2013c00d074e0d4c1cf835502610036014800d107a009a014c027001a04b401383a7073e00a2013c40b004e116a014c3fb0c220384006c02b06060034014802b049e016a014c2010019009e22c802a801b0034448802a801b005445783a7001a017c29a400d829e22bc20581fb0056009c006837f05fa092c1d383af082e10441cf81970002017c1818029006607ac0e8833d006d017e0fd8001082e065c205802b004e00341bf82fd04960e9c208839f00460c0c014804303d607b43df801e80bb1acc34680a90cad009e0fe83a7073e0fec006c02b0b0e0034013405b82d2024a02cc3a7073e22d41fd405785da093c092405587ca0ed414a83fa80a71e74204400d801a000a028c8b70055013e29482b6802f005c1b7404d8fea0302025c1f30aa5006600c84ac8073050c01c403380660dd4290404988862102022c8890b1500f62c588830b1900ee01e81e3007500f62e381e10b7900ee0ee85ee806f199433d80d70c7900d62b1838d0acd00ce1f282a4806306cc22e4029810a0b241fd4025808e06da00cc7bb10350026004848a801f0014132400d83fa0fcc01d800f05a20e7c1aa82fd0019003e0ff803b001e093c17e83f305fe0b443fd8759064600a40718389001a04ac1ce83a503a2143c44b81eb026a0094087803102c20062014c03b001e0c3417e83eb0271003e01d824f05fa00dc01482d105820fcc020846508e202bc2258045071600d4026800e80530bfc17e824f07e60bc409b803307020e2c094836f075200a201bc2fd007600f41f9803705a20b0412782bd056a038c1a1844b009100f61f9803705a20c9419083cb0f7a04e4006884f088e0d0c01e83ea80670bc401d803305fa0b44160804982720116232847103d203a420d403d85ce0d2c2338061030d00ee17e80410582093c1f9854b0a5211cc1c58381073a04a4225836f011e0b6201ac817006a0e0201bc381102e09e401ac129045100ce2238467017e00a2017c58d066a15f2014c28900520272010c113004100b60bf8892804b00944478134804f00042c684850b150086075811502f6064a00cc1d503f1003612788650701000e02f800d00060fcc038813300a5000e00c80030a2a003421e8535074e119c1f9802d005e00841668089004e106a017c277056900860018515001a20a4010800e805b000c29a83ab0a2a0034414802107e607c4016800f049620ca016c02d019e0b2c065402190f6003200cc3f300060fac41b400d80060fac00683f3106d0036001853507d61454080843d08ce0fcc181800d0a6200640178179019e008420c83ab075a0e7401a82d10506085c1648032806b0eac1d6839d050e01b410e803382aa223a017c003001a119c21e853500320fcc28a802106020fac1c2870f0f79008600d827900a100661d382cf004100360018535074e14541f8800d103200bc33e8019059a210c1f982b5034e0122017c003001a10f429a83a708ce022400c82cd0836075406581f50009006629a83ab0572150a006c0030a6a003416683ab06320062006c0030a6a0e7423983150a2a0fcc15a807303e2069c0d8878a8007003400181f107e611f423f81f703ea033c44b830f068221cc0788836801b000c006843d07e600ba010c41b059a0082017c47f03e2033c299830f0682005416c82b504e60422011c30d0eb10036006843d0006119c1f98023005a033401e86110111008e21e800308ce0054044800d004613dc013c1d50339008e21e800308ce0054044881d001b1164127843d0006219c063846707e611fc01181f7000207c40fa8027001a041c0b780cf06820c340a2867d04fe0de428f820f03b604fc04d813b039613bc2658049113a00ea013c1f1000211fc127843d0006047c0678897002a0c3c084882f05b1008e23f8303049e10f4001846707e621f400a8089004e02d40ec81f703ea150c1a0814506f2008a013c00310fa009c1b981f1019e225c187884505b1009e001887d0a8610f42338015011211fc18183f3061e0b64011c0e7006a0d84306401980020c9a00bc0ef0219003612d87a0801702642464003801a008c00c83f300a600340018603068e005c14d824b060a02fc061852903ee002c0b1805a803f105c20a851a802f005c00680030c060d1c1f782810032020c233801f005e060200fc00d0006180c1a383f302be007a00bc00d0006180c1a3825907e6007c10f84f4801b0c0c18080030c060d1c1f7846707e6003414d82af01ce009c01981f7006e005c0178277002a09b201bc1c300f2083a00bc3030386039c02e81f1030a113c301826703fa005c00580950962128409081410362220438240338f7e00940978330804f0c0c0018603068e003415780e703e2009c22c8037041d009e29481ea801b0c0c18080030c060d1c12c800d03ea1efc01381c3008a1f040cd820f006605ec446821f07962132022c00d03ea1efc0fb81fd008a019c00740458006180c1a3800d03ea1efc01381fd03b6070c23e818503e207dc22783ef08ce0fcc083816f02f6064435a87bd001e011414f826f022e026c0d8813b039613bc265803b0e42022c3c2403b87ea055c2a9402783e20c0c180847d0a5207ac013804f1121009e0f881f7060209641f7860308ce041c20b800501e60ed41e580ed004e012c0358890804f)) (q (ReplayFast.packedGroup 5 0x70c0f2809901ea0b942c280210d9a1d7c11c85410171004e2c681ed0ac600bc402855b02e21f8c008c435001e206c2a384db0fd6056c3ef857a801f04141ba8584801b00042c540058af607d41f18589085a10742b187e901320f040ba813b09de13b426c831b0fe6136c28181030346114c0b5857d02ba15d419c822705c61614111800c8003000400285890b1a004400080130af6003c2be82bf0a5215ac002802f0b1a16242b380150ab6121c4098586802b04ec0ee80d28027001400983290e5a00ba009c0130ace000423280050b1a005401a855b03ba162421480190095004e00080050b1a1624008c4cd113d003e00787e50b0d003e2c4800507710036222836e80130fac1f480fe800f11040144005801a0a2c003801707d60d1c22281f503e21194161801106461f3444b80090056211c0028012801b15d400b8445113607d404b8563000e15ec00b81f70aa6003c006842f02ea0fac194857d057e05ac2288394801b140427581a10af9001e0f88567068615d40038587007203240fb8553027a07d42b18123001a13ba01cc01707d2143c2be4017802e1612018c2570af9005e00b81f50ac5008e0fb8552802f10e41a8800f08c6001c000813b03ee154c1ed81050a52008c1e18589002e00c41cd825504a616040488578806305d424784df0fee05640d280df0245005e0828016804704142b78571002f0dac264842a801f07c42b34007801e16141e284750fca0f8c0fa8465088a0fac0fb81fd000e029c1bb834700720a6400b400f90260f140fa81f1000211d40fb81db0ace158c2c4855b0062154a003c7e503ea07c4223834305820f8c233852910260f1401180db001e001a006c0470996125414983f502ad001e00680068073003402a4037801a012201ac00d021d00ce0068820805b0034449402b801a0222014c00d1091009e00684f68047003420d401f801a0b04235851901a202f4016401b8866042a00ac0350b11003600a801f001a01d400d400d873e009c23a800c803700fc00f400d804e105c1ac8353111a066400683550702006c20583a709020164011814e804f07fc00f40238d06162424185c6803f007c0138023001a0d4c1aa8381116a2002011c00d004e137420b81350046079c1a985830ab620fc2b34023801a006c01384dd025e22d41d3840b0902053c20a84170ab20744163802f0806017200dc01b003f0034028401b80520e7c23a8029001a00ac2058411049e015c08884090086006c027829b0046007a014c02b0052093c0068052805300a4015800d06a60d541278869041d00a6006802b049e102420b813500ae0ebc0888023011a) (q (ReplayFast.packedGroup 4 0x161c02084d10fe2070c2c2806500110046006800b0aa6004c2b381cd09de132c00585530006001c00285870a7a0d0c2ba400d8006001c0078013018e05f40d84003800a161c0038003001e0134006400f8022163401180110b1a004c2b3813b0ab605cc0068423000200ec00285870fde0104277843d099614f42ba83430a26226c0fa857b065215f400e8562800b002c0028552801700440fb858c800b00442c681f50ac6004c2b381750002003409e800b0b0a0fac222832906e2160c21080150af610ec1fe857d113615d41f0804708d2003c0228004802b00340058585002216341b88583077a0d3c009856707c60d0c28780310ae9002e0098567002216340fa856307c6002c2bd83430a1e15d4012857c801705d40054013802207c42c6401188f2001e000803d0b1a100c2c480070af6162422080b7101e0b040da851906ea071c2c2802d086d001e2c6833b000200f400385670022158c1ba800d0b0a06a42a284eb0fd100462c6833b000200f400680070ace02dc1bd83750b0616141de842107ae06a400d85490a8a15f419b82c300660d7401b816f043200ec16c831b0721001e2c68013000e0ca419d801f0af5001e0f68563086a02dc22781ef0aa60f7c007881b002215242a3840502de05c43f98503000e009c2ad857b087e) (ReplayFast.packedGroup 1 0x680130ace002c2a9813d000e003c000801103ea158c0e784ef0fe6076c0018447000a)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok13179 : (runProg 6 (evenMask 217) (s13179,get4 s13179 0) p13179).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1.H1 := by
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
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z141 := (m.pinC 3 0 (by decide))
  have Z142 := (m.pinC 3 1 (by decide))
  have Z155 := (m.upC 3 0 [11, 19] (by decide))
  have Z158 := (m.lowC 3 0 [2, 1, 7, 11, 19, 35] (by decide))
  have Z168 := (m.upC 3 1 [7, 11] (by decide))
  have Z169 := (m.upC 3 1 [7, 19] (by decide))
  have Z170 := (m.upC 3 1 [7, 35] (by decide))
  have Z171 := (m.upC 3 1 [11, 19] (by decide))
  have Z172 := (m.upC 3 1 [11, 35] (by decide))
  have Z173 := (m.upC 3 1 [19, 35] (by decide))
  have Z174 := (m.lowC 3 1 [2, 1, 7, 11, 19, 35] (by decide))
  have Z176 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z180 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z207 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z214 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z218 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z219 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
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
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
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
  have Z599 := (m.sepC 12 (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z648 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z706 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z709 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z712 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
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
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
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
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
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
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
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
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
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
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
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
  have Z2722 := (m.upC 52 0 [53, 48] (by decide))
  have Z2723 := (m.upC 52 0 [53, 60] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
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
  have Z2751 := (m.upC 52 1 [36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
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
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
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
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3064 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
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
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4021 := (m.poolC true [13, 47] [1] 0 0 (by decide))
  have Z4022 := (m.poolC true [13, 47] [1] 1 0 (by decide))
  have Z4023 := (m.poolC true [13, 47] [2] 0 0 (by decide))
  have Z4024 := (m.poolC true [13, 47] [2] 0 1 (by decide))
  have Z4744 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [13, 38, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6092 := (m.poolC false [6, 46] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 45] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6522 := (m.poolC false [27, 46] [48] 1 0 (by decide))
  have Z6524 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6640 := (m.poolC false [34, 45] [60] 0 1 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [6, 12, 27] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 29] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 39] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  intro h14 h48 h64 h74 h78 h79 h86 h95 h96 h106 h112 h116 h122
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u31 := (R u95 Z1553 95)
  have u32 := (R u96 Z1606 96)
  have u42 := (R u106 Z2136 106)
  have u52 := (R u116 Z2666 116)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u128 := (R u64 Z3264 64)
  have u2 := (R (R (R (R Z4021 u14 14) u48 48) u78 78) u112 112)
  have u66 := (R (R (R (R Z4022 u14 14) u48 48) u78 78) u112 112)
  have u3 := (R (R (R (R Z4023 u14 14) u48 48) u78 78) u112 112)
  have u67 := (R (R (R (R Z4024 u14 14) u48 48) u78 78) u112 112)
  have u15 := (R (R (R (R (R Z4744 u14 14) u48 48) u78 78) u79 79) u112 112)
  have u22 := (R (R (R (R (R Z4761 u14 14) u48 48) u78 78) u86 86) u112 112)
  have good : Claims4 f s13179 := ⟨⟨⟨⟨⟨(R u1 Z12 1),(R u96 (R u95 Z1637 95) 96),(R u57 Z2925 57),(R (R Z5725 u48 48) u112 112)⟩,⟨(R u1 Z392 1),Z1972,(R Z3258 u128 128),Z6354⟩,⟨(R (R Z916 u66 66) u86 86),(R u106 Z2282 106),Z3718,Z6917⟩,⟨(R u121 Z1279 121),(R u116 Z2713 116),(R (R Z4879 u14 14) u78 78),Z7337⟩⟩,⟨⟨(R u68 Z172 68),(R Z1761 u66 66),(R u57 Z2951 57),Z5982⟩,⟨(R Z543 u67 67),Z2026,Z3376,Z6462⟩,⟨(R u4 Z987 4),(R u106 Z2379 106),Z3789,(R Z7062 u74 74)⟩,⟨(R Z1363 u31 31),(R u117 Z2739 117),Z5229,Z7462⟩⟩,⟨⟨(R (R (R Z279 u66 66) u78 78) u86 86),(R u68 Z1853 68),(R u121 Z3028 121),(R Z6102 u74 74)⟩,⟨(R u68 Z589 68),(R u121 (R u106 Z2112 106) 121),Z3498,Z6610⟩,⟨(R u117 Z1067 117),Z2441,Z3875,Z7176⟩,⟨(R u96 Z1431 96),(R u53 (R u22 Z2762 22) 53),Z5339,(R u96 Z1431 96)⟩⟩,⟨⟨(R u4 Z351 4),(R u117 Z1914 117),(R u57 (R u53 Z3122 53) 57),Z6234⟩,⟨(R u15 Z720 15),Z2212,Z3582,Z6780⟩,⟨Z1178,(R u116 Z2598 116),(R (R Z4799 u14 14) u78 78),Z7232⟩,⟨(R u22 Z1509 22),(R u53 Z2822 53),(R (R Z5535 u48 48) u112 112),(R u22 Z1509 22)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R u96 Z1644 96),(R u121 Z2935 121),(R (R Z5801 u48 48) u112 112)⟩,⟨(R u65 Z430 65),Z1976,(R u64 Z3275 64),Z6374⟩,⟨(R Z941 u3 3),Z2318,Z3735,Z6928⟩,⟨Z1300,(R u116 Z2717 116),(R (R (R (R Z4886 u14 14) u48 48) u78 78) u112 112),Z7356⟩⟩,⟨⟨(R u1 Z180 1),Z1808,(R u57 Z3000 57),Z6006⟩,⟨(R u4 Z548 4),Z2033,Z3388,Z6484⟩,⟨(R u116 (R u68 Z1006 68) 116),Z2401,Z3806,(R Z7074 u74 74)⟩,⟨(R u95 Z1373 95),(R u117 Z2743 117),Z5263,Z7561⟩⟩,⟨⟨(R Z304 u3 3),(R u116 (R u68 Z1860 68) 116),(R u121 Z3038 121),(R Z6118 u74 74)⟩,⟨(R u15 Z615 15),(R u121 Z2126 121),Z3539,Z6642⟩,⟨(R u22 Z1088 22),(R (R Z2450 u79 79) u112 112),Z3884,Z7182⟩,⟨(R Z1469 u31 31),(R u117 Z2784 117),(R (R Z5402 u48 48) u112 112),(R Z1469 u31 31)⟩⟩,⟨⟨(R u68 Z365 68),Z1937,(R u121 (R u117 Z3148 117) 121),Z6298⟩,⟨(R u1 Z814 1),Z2219,Z3589,Z6803⟩,⟨(R u96 Z1226 96),(R Z2634 u52 52),(R (R Z4825 u14 14) u78 78),Z7266⟩,⟨(R u96 Z1539 96),(R u117 Z2843 117),(R (R Z5559 u48 48) u112 112),(R u96 Z1539 96)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R u65 Z1689 65),(R u121 Z2939 121),(R (R Z5847 u48 48) u112 112)⟩,⟨(R (R (R Z462 u2 2) u14 14) u42 42),Z1995,Z3341,Z6406⟩,⟨(R Z967 u67 67),Z2336,Z3741,Z6976⟩,⟨Z1319,(R u53 Z2725 53),(R (R Z4893 u14 14) u78 78),Z7408⟩⟩,⟨⟨(R u65 Z212 65),(R Z1816 u67 67),(R u57 Z3010 57),Z6042⟩,⟨(R u4 Z560 4),Z2066,Z3417,Z6510⟩,⟨(R u68 Z1013 68),Z2415,Z3830,(R Z7089 u74 74)⟩,⟨Z1394,(R u117 Z2748 117),Z5303,Z7691⟩⟩,⟨⟨(R (R Z333 u67 67) u79 79),Z1871,(R u64 Z3064 64),(R Z6138 u74 74)⟩,⟨(R (R Z649 u78 78) u79 79),(R u106 Z2173 106),Z3547,Z6720⟩,⟨Z1129,(R u57 (R u53 Z2518 53) 57),(R (R Z4773 u14 14) u78 78),Z7190⟩,⟨(R u95 Z1476 95),(R u53 Z2808 53),Z5425,(R u95 Z1476 95)⟩⟩,⟨⟨(R u68 Z372 68),Z1961,Z3204,Z6322⟩,⟨(R u65 Z851 65),Z2225,Z3596,(R Z6884 u74 74)⟩,⟨(R u57 Z1239 57),(R u116 Z2693 116),(R (R Z4846 u14 14) u78 78),Z7295⟩,⟨(R u96 (R u95 Z1583 95) 96),(R u117 Z2847 117),(R (R Z5571 u48 48) u112 112),(R u96 (R u95 Z1583 95) 96)⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z1712,(R u121 Z2944 121),(R Z5958 u74 74)⟩,⟨(R u15 Z512 15),Z2008,Z3357,Z6426⟩,⟨(R u4 Z973 4),Z2347,Z3778,(R Z7038 u74 74)⟩,⟨(R (R Z1339 u74 74) u122 122),(R u53 Z2735 53),Z5194,Z7436⟩⟩,⟨⟨Z225,(R u4 Z1827 4),(R u57 Z3014 57),Z6074⟩,⟨(R u4 Z566 4),(R Z2080 u112 112),Z3470,Z6542⟩,⟨(R u53 (R u22 Z1027 22) 53),(R u15 Z2419 15),Z3866,(R Z7160 u74 74)⟩,⟨(R Z1420 u32 32),(R u53 Z2754 53),Z5331,(R Z1420 u32 32)⟩⟩,⟨⟨(R u4 Z340 4),(R u117 Z1900 117),(R u116 Z3098 116),Z6170⟩,⟨(R u15 Z709 15),(R (R u106 (R Z2187 u74 74) 106) u122 122),Z3574,(R Z6745 u74 74)⟩,⟨(R Z1155 u31 31),(R u121 (R u117 Z2551 117) 121),(R (R Z4783 u14 14) u78 78),Z7198⟩,⟨Z1498,(R u53 Z2818 53),(R (R Z5493 u48 48) u112 112),Z1498⟩⟩,⟨⟨(R u68 Z379 68),Z1966,Z3211,Z6336⟩,⟨(R (R Z911 u66 66) u86 86),Z2239,Z3684,Z6902⟩,⟨(R u121 Z1268 121),(R u116 Z2701 116),(R (R Z4855 u14 14) u78 78),Z7314⟩,⟨(R u95 (R Z1605 u79 79) 95),(R u116 Z2904 116),(R (R Z5688 u48 48) u112 112),(R u95 (R Z1605 u79 79) 95)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R u96 (R u95 Z1638 95) 96),(R u57 Z2926 57),(R (R Z5737 u48 48) u112 112)⟩,⟨(R u65 Z424 65),Z1973,(R u64 Z3265 64),Z6358⟩,⟨Z917,(R u106 Z2284 106),Z3719,Z6920⟩,⟨Z1282,(R u116 Z2714 116),(R (R (R (R Z4883 u14 14) u48 48) u78 78) u112 112),Z7339⟩⟩,⟨⟨(R u68 Z173 68),Z1765,(R u57 Z2953 57),Z5986⟩,⟨(R (R Z544 u67 67) u79 79),Z2027,Z3380,Z6466⟩,⟨(R u68 Z999 68),(R u106 Z2380 106),Z3792,(R Z7065 u74 74)⟩,⟨(R Z1364 u31 31),(R u117 Z2740 117),Z5234,Z7468⟩⟩,⟨⟨(R (R (R Z280 u66 66) u78 78) u86 86),(R u116 (R u68 Z1854 68) 116),(R u121 Z3029 121),(R Z6106 u74 74)⟩,⟨(R u68 Z590 68),(R u121 (R u106 Z2115 106) 121),Z3500,Z6618⟩,⟨(R u117 Z1069 117),Z2444,Z3881,Z7177⟩,⟨(R u96 Z1433 96),(R u53 (R u22 Z2763 22) 53),(R (R Z5356 u48 48) u112 112),(R u96 Z1433 96)⟩⟩,⟨⟨(R u4 Z352 4),(R u117 Z1917 117),(R u57 (R u53 Z3123 53) 57),Z6262⟩,⟨(R u15 Z723 15),Z2214,Z3583,Z6782⟩,⟨(R u22 Z1186 22),(R u116 Z2602 116),(R (R (R (R Z4806 u14 14) u48 48) u78 78) u112 112),Z7234⟩,⟨(R u22 Z1518 22),(R u117 Z2834 117),Z5536,(R u22 Z1518 22)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R u96 Z1646 96),(R u121 Z2936 121),(R (R Z5822 u48 48) u112 112)⟩,⟨(R u65 Z431 65),Z1977,Z3331,Z6378⟩,⟨(R Z942 u3 3),Z2321,Z3737,Z6934⟩,⟨Z1302,(R u116 Z2718 116),(R (R (R (R Z4887 u14 14) u48 48) u78 78) u112 112),Z7384⟩⟩,⟨⟨(R u65 Z202 65),(R Z1813 u67 67),(R u57 Z3001 57),(R Z6030 u74 74)⟩,⟨(R u4 Z551 4),(R Z2052 u48 48),Z3412,Z6494⟩,⟨(R u68 Z1008 68),Z2412,Z3809,(R Z7076 u74 74)⟩,⟨(R u95 Z1379 95),(R u117 Z2744 117),(R (R Z5294 u48 48) u112 112),Z7582⟩⟩,⟨⟨(R (R Z328 u67 67) u79 79),(R u68 Z1862 68),(R u121 Z3039 121),(R Z6122 u74 74)⟩,⟨(R (R Z646 u78 78) u79 79),(R u121 Z2128 121),Z3540,Z6662⟩,⟨(R u22 Z1090 22),(R (R Z2451 u79 79) u112 112),Z3885,Z7184⟩,⟨(R Z1470 u31 31),(R u117 Z2785 117),Z5417,(R Z1470 u31 31)⟩⟩,⟨⟨(R u68 Z366 68),Z1939,(R u121 (R u117 Z3149 117) 121),Z6302⟩,⟨(R u65 Z840 65),Z2220,Z3591,Z6833⟩,⟨(R u96 Z1228 96),(R Z2635 u52 52),(R (R (R (R Z4842 u14 14) u48 48) u78 78) u112 112),Z7272⟩,⟨(R (R Z1551 u78 78) u86 86),(R u117 Z2844 117),(R (R Z5567 u48 48) u112 112),(R (R Z1551 u78 78) u86 86)⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u67 67),(R u65 Z1692 65),(R u121 Z2940 121),(R (R Z5848 u48 48) u112 112)⟩,⟨(R (R Z464 u2 2) u42 42),Z2001,Z3352,Z6410⟩,⟨(R Z968 u67 67),Z2342,Z3749,Z6978⟩,⟨(R Z1336 u122 122),(R u53 Z2729 53),(R (R Z4894 u14 14) u78 78),Z7415⟩⟩,⟨⟨(R u65 Z214 65),Z1818,(R u57 Z3011 57),Z6046⟩,⟨(R u4 Z561 4),Z2072,Z3418,Z6522⟩,⟨(R u116 (R u68 Z1015 68) 116),(R u15 Z2416 15),Z3837,(R Z7108 u74 74)⟩,⟨Z1398,(R u117 Z2751 117),Z5313,Z7719⟩⟩,⟨⟨Z334,(R u53 Z1874 53),(R u64 Z3071 64),(R Z6142 u74 74)⟩,⟨(R Z651 u79 79),(R (R u106 Z2183 106) u122 122),Z3548,Z6725⟩,⟨Z1135,(R u121 (R u117 Z2538 117) 121),(R (R (R (R Z4777 u14 14) u48 48) u78 78) u112 112),Z7191⟩,⟨Z1479,(R u53 Z2809 53),Z5430,Z1479⟩⟩,⟨⟨(R u68 Z373 68),Z1962,(R (R Z3205 u122 122) u128 128),Z6326⟩,⟨(R u65 Z854 65),Z2233,Z3613,(R Z6885 u74 74)⟩,⟨(R u57 Z1242 57),(R u116 Z2694 116),(R (R Z4848 u14 14) u78 78),Z7301⟩,⟨(R u96 (R u95 Z1584 95) 96),Z2859,(R (R Z5673 u48 48) u112 112),(R u96 (R u95 Z1584 95) 96)⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),(R (R Z1734 u2 2) u42 42),(R (R u121 Z2945 121) u122 122),Z5970⟩,⟨(R Z517 u3 3),Z2012,Z3372,Z6430⟩,⟨(R u4 Z976 4),Z2348,Z3780,(R Z7042 u74 74)⟩,⟨(R (R Z1340 u74 74) u122 122),(R u53 Z2736 53),Z5204,Z7438⟩⟩,⟨⟨(R (R Z250 u2 2) u14 14),(R u4 Z1831 4),(R u57 Z3015 57),Z6078⟩,⟨(R u68 Z577 68),(R Z2081 u112 112),Z3471,Z6546⟩,⟨(R u53 (R u22 Z1032 22) 53),(R u15 Z2420 15),Z3868,(R Z7167 u74 74)⟩,⟨(R u96 Z1427 96),(R u53 (R u22 Z2757 22) 53),Z5332,(R u96 Z1427 96)⟩⟩,⟨⟨(R u4 Z341 4),(R u117 Z1905 117),(R (R Z3101 u122 122) u128 128),Z6174⟩,⟨(R u15 Z710 15),Z2189,Z3575,Z6753⟩,⟨Z1161,Z2560,(R (R (R (R Z4792 u14 14) u48 48) u78 78) u112 112),Z7204⟩,⟨Z1500,(R u53 Z2819 53),Z5523,Z1500⟩⟩,⟨⟨Z384,Z1968,(R Z3237 u31 31),Z6338⟩,⟨(R (R Z913 u66 66) u86 86),(R (R Z2268 u42 42) u48 48),Z3691,Z6905⟩,⟨(R u121 Z1270 121),(R u116 Z2703 116),(R (R (R (R Z4869 u14 14) u48 48) u78 78) u112 112),Z7317⟩,⟨(R u96 (R u95 Z1633 95) 96),(R Z2909 u128 128),(R (R Z5689 u48 48) u112 112),(R u96 (R u95 Z1633 95) 96)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R u96 (R u95 Z1640 95) 96),(R u57 Z2928 57),(R (R Z5789 u48 48) u112 112)⟩,⟨(R u65 Z427 65),Z1974,(R u64 Z3266 64),Z6362⟩,⟨Z935,(R Z2293 u112 112),Z3727,Z6921⟩,⟨Z1288,(R u116 Z2715 116),(R (R (R (R Z4884 u14 14) u48 48) u78 78) u112 112),Z7347⟩⟩,⟨⟨(R u68 (R (R Z174 u66 66) u67 67) 68),Z1773,(R u57 Z2955 57),Z5998⟩,⟨(R (R Z545 u67 67) u79 79),Z2029,Z3382,Z6470⟩,⟨(R u68 Z1002 68),(R u106 Z2391 106),Z3801,(R Z7069 u74 74)⟩,⟨(R Z1367 u31 31),(R u117 Z2741 117),(R (R Z5251 u48 48) u112 112),Z7525⟩⟩,⟨⟨Z281,(R u68 Z1857 68),(R u121 Z3036 121),(R Z6110 u74 74)⟩,⟨(R u68 Z592 68),(R u121 (R u106 Z2117 106) 121),Z3503,Z6630⟩,⟨(R Z1070 u86 86),(R Z2448 u112 112),Z3882,Z7180⟩,⟨(R u96 Z1438 96),(R u117 Z2781 117),(R (R Z5399 u48 48) u112 112),(R u96 Z1438 96)⟩⟩,⟨⟨(R u4 Z353 4),Z1919,(R u121 (R u117 Z3136 117) 121),Z6282⟩,⟨(R (R (R Z784 u14 14) u32 32) u48 48),Z2215,Z3585,Z6787⟩,⟨(R Z1207 u32 32),(R Z2611 u122 122),(R (R Z4807 u14 14) u78 78),Z7238⟩,⟨(R u96 Z1527 96),(R u117 Z2835 117),(R (R Z5552 u48 48) u112 112),(R u96 Z1527 96)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u96 Z1649 96),(R u121 Z2937 121),(R (R Z5839 u48 48) u112 112)⟩,⟨(R Z436 u74 74),Z1984,Z3337,Z6390⟩,⟨(R Z964 u67 67),Z2325,Z3738,Z6940⟩,⟨Z1305,(R u53 Z2722 53),(R (R (R (R Z4888 u14 14) u48 48) u78 78) u112 112),Z7389⟩⟩,⟨⟨(R u65 Z206 65),(R Z1814 u67 67),(R u57 Z3002 57),Z6034⟩,⟨(R u4 Z554 4),(R Z2056 u48 48),Z3413,Z6502⟩,⟨(R u68 Z1010 68),Z2413,Z3823,(R Z7079 u74 74)⟩,⟨(R u95 Z1384 95),(R u117 Z2745 117),(R (R Z5296 u48 48) u112 112),Z7620⟩⟩,⟨⟨(R (R Z329 u67 67) u79 79),(R u116 (R u68 Z1863 68) 116),(R u121 Z3041 121),(R Z6126 u74 74)⟩,⟨(R (R Z647 u78 78) u79 79),(R u106 Z2163 106),Z3543,Z6676⟩,⟨(R u22 Z1093 22),(R (R Z2452 u79 79) u112 112),Z3886,Z7185⟩,⟨(R Z1471 u31 31),(R u117 Z2787 117),Z5422,(R Z1471 u31 31)⟩⟩,⟨⟨(R u68 Z367 68),Z1954,(R u64 Z3174 64),Z6310⟩,⟨(R u65 Z845 65),Z2222,Z3593,Z6836⟩,⟨(R Z1231 u86 86),(R u116 Z2649 116),(R (R Z4843 u14 14) u78 78),Z7279⟩,⟨(R u96 (R u95 Z1580 95) 96),(R u117 Z2845 117),(R (R Z5568 u48 48) u112 112),(R u96 (R u95 Z1580 95) 96)⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),(R u65 Z1700 65),(R u121 Z2942 121),(R (R Z5849 u48 48) u112 112)⟩,⟨(R (R (R Z466 u2 2) u14 14) u42 42),Z2005,Z3353,Z6418⟩,⟨(R Z969 u67 67),Z2344,Z3756,Z7023⟩,⟨(R (R Z1337 u74 74) u122 122),(R u53 Z2731 53),(R (R Z4897 u14 14) u78 78),Z7417⟩⟩,⟨⟨(R u65 Z218 65),(R u4 Z1822 4),(R u57 Z3012 57),Z6058⟩,⟨(R u4 Z563 4),(R Z2077 u112 112),Z3422,Z6524⟩,⟨(R u116 (R u68 Z1016 68) 116),(R u15 Z2417 15),Z3854,(R Z7112 u74 74)⟩,⟨(R Z1415 u32 32),(R u117 Z2752 117),Z5328,Z7720⟩⟩,⟨⟨(R u4 Z335 4),(R u53 Z1879 53),(R u116 Z3086 116),(R Z6146 u74 74)⟩,⟨(R u15 Z706 15),(R (R u106 (R Z2185 u74 74) 106) u122 122),Z3550,(R Z6736 u74 74)⟩,⟨(R Z1151 u31 31),(R u121 (R u117 Z2544 117) 121),(R (R Z4778 u14 14) u78 78),Z7194⟩,⟨(R u95 Z1485 95),(R u53 Z2810 53),(R (R Z5447 u48 48) u112 112),(R u95 Z1485 95)⟩⟩,⟨⟨(R u68 Z377 68),Z1963,(R (R Z3206 u122 122) u128 128),Z6330⟩,⟨(R u22 Z882 22),Z2236,Z3620,(R Z6886 u74 74)⟩,⟨(R u57 Z1248 57),(R u116 Z2697 116),(R (R (R (R Z4852 u14 14) u48 48) u78 78) u112 112),Z7303⟩,⟨(R u96 (R u95 Z1586 95) 96),(R u64 Z2879 64),(R (R Z5680 u48 48) u112 112),(R u96 (R u95 Z1586 95) 96)⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),(R u106 Z1743 106),(R u57 Z2947 57),Z5974⟩,⟨(R (R Z540 u67 67) u79 79),Z2018,Z3373,Z6440⟩,⟨(R u4 Z978 4),Z2356,Z3786,(R Z7047 u74 74)⟩,⟨Z1341,(R u117 Z2737 117),Z5226,Z7441⟩⟩,⟨⟨(R (R (R Z275 u66 66) u78 78) u86 86),(R u4 Z1836 4),(R u121 Z3026 121),Z6090⟩,⟨(R u68 Z580 68),(R Z2082 u112 112),Z3475,Z6602⟩,⟨(R u53 Z1038 53),(R u15 Z2421 15),Z3873,Z7173⟩,⟨Z1429,(R u53 Z2758 53),(R (R Z5333 u48 48) u112 112),Z1429⟩⟩,⟨⟨(R u4 Z345 4),(R u117 Z1907 117),(R u57 (R u53 Z3110 53) 57),Z6202⟩,⟨(R u15 Z712 15),Z2196,Z3577,Z6764⟩,⟨(R u95 Z1163 95),(R Z2581 u52 52),(R (R Z4793 u14 14) u78 78),Z7205⟩,⟨(R u22 Z1505 22),(R u53 Z2820 53),(R (R Z5525 u48 48) u112 112),(R u22 Z1505 22)⟩⟩,⟨⟨Z387,Z1970,(R u95 Z3256 95),Z6340⟩,⟨(R Z914 u66 66),(R u106 Z2271 106),Z3694,Z6911⟩,⟨(R u121 Z1271 121),(R u116 Z2709 116),(R (R (R (R Z4876 u14 14) u48 48) u78 78) u112 112),Z7326⟩,⟨(R u96 (R u95 Z1634 95) 96),(R u57 Z2921 57),(R (R Z5692 u48 48) u112 112),(R u96 (R u95 Z1634 95) 96)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R u96 Z1643 96),(R u57 Z2929 57),(R (R Z5796 u48 48) u112 112)⟩,⟨(R u65 Z428 65),Z1975,(R u64 Z3269 64),Z6370⟩,⟨(R Z938 u3 3),Z2316,Z3730,Z6926⟩,⟨Z1299,(R u116 Z2716 116),(R (R (R (R Z4885 u14 14) u48 48) u78 78) u112 112),Z7350⟩⟩,⟨⟨(R u1 Z176 1),Z1782,Z2999,Z6002⟩,⟨Z546,Z2030,Z3384,Z6474⟩,⟨(R u68 Z1004 68),(R (R Z2398 u78 78) u112 112),Z3803,(R Z7071 u74 74)⟩,⟨(R u95 Z1372 95),(R u117 Z2742 117),(R (R Z5261 u48 48) u112 112),Z7554⟩⟩,⟨⟨(R u15 Z301 15),(R u68 Z1859 68),(R u121 Z3037 121),(R Z6114 u74 74)⟩,⟨Z599,(R u121 Z2121 121),Z3530,Z6640⟩,⟨(R u22 Z1087 22),(R (R Z2449 u79 79) u112 112),Z3883,Z7181⟩,⟨(R u96 Z1439 96),(R u117 Z2782 117),(R (R Z5401 u48 48) u112 112),(R u96 Z1439 96)⟩⟩,⟨⟨(R u68 Z361 68),Z1924,(R u121 (R u117 Z3142 117) 121),Z6294⟩,⟨(R (R (R Z806 u78 78) u79 79) u112 112),Z2216,Z3586,Z6800⟩,⟨(R u96 Z1217 96),Z2613,(R (R (R (R Z4819 u14 14) u48 48) u78 78) u112 112),Z7251⟩,⟨(R u96 Z1530 96),(R u117 Z2836 117),Z5553,(R u96 Z1530 96)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R u96 Z1658 96) u128 128),(R u121 Z2938 121),(R (R Z5842 u48 48) u112 112)⟩,⟨(R (R Z461 u2 2) u14 14),Z1986,Z3339,Z6402⟩,⟨(R Z966 u67 67),Z2334,Z3739,Z6942⟩,⟨Z1310,(R u53 Z2723 53),(R (R Z4889 u14 14) u78 78),Z7405⟩⟩,⟨⟨(R u65 Z207 65),(R Z1815 u67 67),(R u57 Z3003 57),Z6038⟩,⟨(R u4 Z557 4),Z2060,Z3415,Z6506⟩,⟨(R u116 (R u68 Z1012 68) 116),(R u15 Z2414 15),Z3829,(R Z7083 u74 74)⟩,⟨Z1391,(R u117 Z2747 117),(R (R Z5297 u48 48) u112 112),Z7674⟩⟩,⟨⟨(R (R Z332 u67 67) u79 79),(R u116 (R u68 Z1864 68) 116),Z3052,(R Z6130 u74 74)⟩,⟨(R (R Z648 u78 78) u79 79),(R u106 Z2164 106),Z3546,Z6716⟩,⟨(R u22 Z1098 22),(R u57 (R u53 Z2512 53) 57),(R (R Z4772 u14 14) u78 78),Z7189⟩,⟨(R Z1473 u31 31),(R u53 Z2807 53),Z5423,(R Z1473 u31 31)⟩⟩,⟨⟨(R u68 Z371 68),Z1959,Z3183,Z6318⟩,⟨(R u65 Z849 65),Z2224,Z3594,Z6842⟩,⟨Z1235,Z2665,(R (R Z4845 u14 14) u78 78),Z7280⟩,⟨(R u96 (R u95 Z1581 95) 96),(R u117 Z2846 117),(R (R Z5570 u48 48) u112 112),(R u96 (R u95 Z1581 95) 96)⟩⟩⟩,⟨⟨⟨(R u4 (R (R Z158 u2 2) u3 3) 4),Z1706,(R u121 Z2943 121),(R (R Z5852 u48 48) u112 112)⟩,⟨Z493,Z2007,Z3355,Z6422⟩,⟨Z970,Z2346,Z3775,(R Z7037 u74 74)⟩,⟨(R (R Z1338 u74 74) u122 122),(R u53 Z2732 53),(R (R Z4903 u14 14) u78 78),Z7430⟩⟩,⟨⟨(R u65 Z219 65),(R u4 Z1825 4),(R u57 Z3013 57),Z6070⟩,⟨(R u4 Z564 4),(R Z2078 u112 112),Z3424,Z6538⟩,⟨Z1023,Z2418,Z3861,(R Z7159 u74 74)⟩,⟨(R Z1419 u32 32),Z2753,Z5329,Z7727⟩⟩,⟨⟨(R u4 Z339 4),(R u53 Z1885 53),(R u116 Z3087 116),(R Z6158 u74 74)⟩,⟨(R u15 Z707 15),(R (R u106 (R Z2186 u74 74) 106) u122 122),Z3568,(R Z6742 u74 74)⟩,⟨(R Z1153 u31 31),(R u121 (R u117 Z2550 117) 121),(R (R Z4779 u14 14) u78 78),Z7196⟩,⟨(R u95 Z1487 95),(R u53 Z2817 53),(R (R Z5488 u48 48) u112 112),(R u95 Z1487 95)⟩⟩,⟨⟨(R u68 Z378 68),Z1965,(R (R Z3207 u122 122) u128 128),Z6334⟩,⟨(R Z888 u2 2),Z2238,Z3637,Z6901⟩,⟨(R u121 Z1265 121),(R u116 Z2699 116),(R (R Z4854 u14 14) u78 78),Z7308⟩,⟨(R u96 (R u95 Z1588 95) 96),(R Z2882 u52 52),(R (R Z5687 u48 48) u112 112),(R u96 (R u95 Z1588 95) 96)⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),(R u106 Z1755 106),(R u57 Z2950 57),Z5978⟩,⟨(R (R Z541 u67 67) u79 79),Z2021,Z3375,Z6450⟩,⟨(R u4 Z984 4),(R (R (R Z2374 u14 14) u42 42) u48 48),Z3787,(R Z7053 u74 74)⟩,⟨Z1349,(R u117 Z2738 117),(R (R Z5228 u48 48) u112 112),Z7461⟩⟩,⟨⟨(R (R Z277 u66 66) u86 86),(R u68 Z1848 68),(R u121 Z3027 121),Z6092⟩,⟨(R u68 Z581 68),(R u57 Z2095 57),Z3489,Z6606⟩,⟨(R u117 Z1065 117),Z2439,Z3874,Z7174⟩,⟨Z1430,(R u53 (R u22 Z2760 22) 53),Z5334,Z1430⟩⟩,⟨⟨(R u4 Z347 4),(R u117 Z1911 117),(R u57 (R u53 Z3116 53) 57),Z6224⟩,⟨(R u15 Z716 15),Z2207,Z3579,Z6767⟩,⟨(R u95 Z1169 95),(R Z2582 u52 52),(R (R Z4798 u14 14) u78 78),Z7216⟩,⟨Z1507,(R u53 Z2821 53),Z5526,Z1507⟩⟩,⟨⟨(R u1 Z389 1),Z1971,(R u95 Z3257 95),Z6350⟩,⟨(R (R Z915 u66 66) u86 86),(R u106 Z2272 106),Z3696,Z6913⟩,⟨(R u121 Z1274 121),(R u116 Z2710 116),(R (R Z4877 u14 14) u78 78),Z7333⟩,⟨(R u96 (R u95 Z1635 95) 96),(R u57 Z2922 57),(R (R Z5718 u48 48) u112 112),(R u96 (R u95 Z1635 95) 96)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p13179 ok13179)
