import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H3_R1_H3_R1_H3_R1_H1_R1_H3_R1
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
private def s36969 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3424567) (lf 7305658333195195957270) (lf 90117)) (node (lf 125906229436579) (lf 15436144742) (lf 125906229436579) (lf 125906229436579)) (node (lf 15638143177) (lf 1144040757645852726) (lf 15638143177) (lf 15638143177)) (node (lf 66528037642313) (lf 1022421581366280248) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 1384581) (lf 3424613) (lf 6789140497428692369440) (lf 1384581)) (node (lf 90673421238059478307651620) (lf 94563234922540) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 6107586579) (lf 125358956118106) (lf 6107586579) (lf 6107586579)) (node (lf 1941677) (lf 8190993956846249820172) (lf 1941677) (lf 1941677))) (node (node (lf 1812111379) (lf 11543830572) (lf 120957285662756) (lf 1812111379)) (node (lf 134702591025317) (lf 102259816349742) (lf 134702591025317) (lf 134702591025317)) (node (lf 51133398278171) (lf 1022398488803180558) (lf 51133398278171) (lf 51133398278171)) (node (lf 958565) (lf 7010456380421731205134) (lf 958565) (lf 958565))) (node (node (lf 14832378011) (lf 102263507337270) (lf 14764703804) (lf 14832378011)) (node (lf 8523341883) (lf 119858847760436) (lf 8523341883) (lf 8523341883)) (node (lf 53332287299617) (lf 124804905009178) (lf 53332287299617) (lf 53332287299617)) (node (lf 9408965512754617893054) (lf 8191029990041315360788) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 1138823) (lf 3277117) (lf 8117423158830949711894) (lf 1138823)) (node (lf 88859811084653856798556166) (lf 1080981565829988357) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 14832771269) (lf 136351925076026) (lf 14832771269) (lf 14832771269)) (node (lf 136904835899593) (lf 124809468690492) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 10403045515) (lf 3285391) (lf 8191183119025716002848) (lf 10403045515)) (node (lf 1062944631225090188) (lf 9371783753541599313964) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 103367511432038389123694614) (lf 139653412798566) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 1974385) (lf 7305649320498383061004) (lf 1974385) (lf 1974385))) (node (node (lf 12147925139) (lf 3624255493) (lf 118758396592166) (lf 12147925139)) (node (lf 93696104730989123407855638) (lf 14630469678) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1810525) (lf 999877189246369806) (lf 1810525) (lf 1810525)) (node (lf 7986798647) (lf 6125057700878335901710) (lf 7986798647) (lf 7986798647))) (node (node (lf 6375612443) (lf 131948911968261) (lf 8191291225207982391364) (lf 6375612443)) (node (lf 12349472928) (lf 9371954894725486215220) (lf 12349472928) (lf 12349472928)) (node (lf 1013431976446263456) (lf 1022425977802244128) (lf 1013431976446263456) (lf 1013431976446263456)) (node (lf 3195149) (lf 7010510426915794632724) (lf 3195149) (lf 3195149)))) (node (node (node (lf 1155205) (lf 3457359) (lf 127553416003606) (lf 1155205)) (node (lf 7046832169) (lf 1117018059967332359) (lf 7046832169) (lf 7046832169)) (node (lf 52232238784583) (lf 9372062984415078187066) (lf 52232238784583) (lf 52232238784583)) (node (lf 909355) (lf 15235334214) (lf 909355) (lf 909355))) (node (node (lf 1417357) (lf 3375485) (lf 7674737335355692335136) (lf 1417357)) (node (lf 11215841098488869093392) (lf 8043744281021662281772) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 8191327264458147414166) (lf 9150612001129799385178) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 1085497268139327664) (lf 8560172032700990390284) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 5972893719) (lf 123154228576302) (lf 118759067680816) (lf 5972893719)) (node (lf 16711622837) (lf 1144037459110920238) (lf 16711622837) (lf 16711622837)) (node (lf 6510338127) (lf 1022425976996937748) (lf 6510338127) (lf 6510338127)) (node (lf 136905641238713) (lf 8191147080333092323342) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 6375858191) (lf 1035930177937129530) (lf 120960775323736) (lf 6375858191)) (node (lf 1630279) (lf 1144016568389681206) (lf 1630279) (lf 1630279)) (node (lf 134705812644005) (lf 1022435873675477028) (lf 134705812644005) (lf 134705812644005)) (node (lf 3490079) (lf 108861583835156) (lf 3490079) (lf 3490079)))) (node (node (node (lf 335877) (lf 3440987) (lf 855768595756974106) (lf 335877)) (node (lf 3959775267) (lf 94563234857004) (lf 3959775267) (lf 3959775267)) (node (lf 12396644407632502259728) (lf 1117012562409111630) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 2056395) (lf 16846127196) (lf 2056395) (lf 2056395))) (node (node (lf 3288604689) (lf 1105925) (lf 747687702123823140) (lf 3288604689)) (node (lf 12550824099) (lf 12080021550) (lf 12550824099) (lf 12550824099)) (node (lf 136904298930391) (lf 1022398488668962828) (lf 136904298930391) (lf 136904298930391)) (node (lf 2007219) (lf 81373390077966) (lf 2007219) (lf 2007219))) (node (node (lf 14564139161) (lf 12080685108) (lf 972881979022753852) (lf 14564139161)) (node (lf 1126004372998078634) (lf 1035926877187260468) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 1144037465621479638) (lf 1022425977131155478) (lf 1144037465621479638) (lf 1144037465621479638)) (node (lf 208914994659388) (lf 107761669537806) (lf 208914994659388) (lf 208914994659388))) (node (node (lf 11476967587) (lf 139646433083397) (lf 11476967587) (lf 11476967587)) (node (lf 7047028807) (lf 1008923970718318646) (lf 7047028807) (lf 7047028807)) (node (lf 135805189808295) (lf 1130525563401519142) (lf 135805189808295) (lf 135805189808295)) (node (lf 3408175) (lf 6493974572352735019030) (lf 3408175) (lf 3408175))))) (node (node (node (node (lf 548871) (lf 3211577) (lf 8191147084731138834454) (lf 548871)) (node (lf 125906229502117) (lf 16643981317) (lf 125906229502117) (lf 125906229502117)) (node (lf 12175256455500754599946) (lf 963872580610670650) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 108807751488355205487591464) (lf 1022431476971077688) (lf 108807751488355205487591464) (lf 108807751488355205487591464))) (node (node (lf 1646737) (lf 3408231) (lf 7231871362397781671968) (lf 1646737)) (node (lf 90673421238059478307602444) (lf 1008900880973873196) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 14698569923) (lf 139652607492186) (lf 14698569923) (lf 14698569923)) (node (lf 7584211023) (lf 5903633720499123699724) (lf 7584211023) (lf 7584211023))) (node (node (lf 12013707411) (lf 1026915282100977708) (lf 8191147093527231856678) (lf 12013707411)) (node (lf 1098979476296319140) (lf 1008908577555300398) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 12765570287955625000986) (lf 1022405085873045518) (lf 12765570287955625000986) (lf 12765570287955625000986)) (node (lf 16712114357) (lf 84671925010446) (lf 16712114357) (lf 16712114357))) (node (node (lf 10805747853) (lf 9060335670) (lf 7969930293024530235454) (lf 10805747853)) (node (lf 8523341871) (lf 131953475846196) (lf 8523341871) (lf 8523341871)) (node (lf 12986944728738332016672) (lf 1022435873004388378) (lf 12986944728738332016672) (lf 12986944728738332016672)) (node (lf 3293443) (lf 6125039689778361270292) (lf 3293443) (lf 3293443)))) (node (node (node (lf 1204363) (lf 3195205) (lf 8191246163922941165590) (lf 1204363)) (node (lf 1035920284480454790) (lf 1080983766396960858) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 15906513037) (lf 8412679170193105797178) (lf 15906513037) (lf 15906513037)) (node (lf 9150666052579048063176) (lf 2056252) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 13624369291) (lf 3457393) (lf 990879885126238240) (lf 13624369291)) (node (lf 26941189316623) (lf 1026915279751987244) (lf 26941189316623) (lf 26941189316623)) (node (lf 122610110881991) (lf 8265123247394833252438) (lf 122610110881991) (lf 122610110881991)) (node (lf 13577312605488510795824) (lf 7231871351402665394188) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 3691192343) (lf 102263507337262) (lf 8117396151526836600880) (lf 3691192343)) (node (lf 31339772813337) (lf 16107044910) (lf 31339772813337) (lf 31339772813337)) (node (lf 15101305051) (lf 9530269710) (lf 15101305051) (lf 15101305051)) (node (lf 16712130775) (lf 90169483231246) (lf 16712130775) (lf 16712130775))) (node (node (lf 4228128783) (lf 139646432886789) (lf 114362497499206) (lf 4228128783)) (node (lf 14161584323) (lf 9371972909123995729972) (lf 14161584323) (lf 14161584323)) (node (lf 1876195) (lf 1044959918857977888) (lf 1876195) (lf 1876195)) (node (lf 3326221) (lf 6789194534027151147028) (lf 3326221) (lf 3326221)))) (node (node (node (lf 1105927) (lf 3260753) (lf 7674566195271317061658) (lf 1105927)) (node (lf 12416524455) (lf 1080990363332509798) (lf 12416524455) (lf 12416524455)) (node (lf 52232104501263) (lf 15301640270) (lf 52232104501263) (lf 52232104501263)) (node (lf 13355938164704931299370) (lf 1022439175163199568) (lf 13355938164704931299370) (lf 13355938164704931299370))) (node (node (lf 79174434898054) (lf 3473789) (lf 8117504229121800667168) (lf 79174434898054)) (node (lf 11879686289) (lf 8855419034664868462636) (lf 11879686289) (lf 11879686289)) (node (lf 9076798001593970114710) (lf 9372063002007264231514) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 958515) (lf 114358605185036) (lf 958515) (lf 958515))) (node (node (lf 3825475609) (lf 131948911902727) (lf 127555160834096) (lf 3825475609)) (node (lf 16711622809) (lf 1144039658134208558) (lf 16711622809) (lf 16711622809)) (node (lf 6376087639) (lf 1044959918052671508) (lf 6376087639) (lf 6376087639)) (node (lf 1121531563521933496) (lf 101164599672846) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 10551960982613441822734) (lf 1144016568860000314) (lf 127558113624156) (lf 10551960982613441822734)) (node (lf 118210990497987) (lf 123151745400886) (lf 118210990497987) (lf 118210990497987)) (node (lf 8707908163813707907236) (lf 15235055652) (lf 8707908163813707907236) (lf 8707908163813707907236)) (node (lf 3277089) (lf 122055723565076) (lf 3277089) (lf 3277089)))) (node (node (node (lf 598033) (lf 3195229) (lf 8191210137324945391642) (lf 598033)) (node (lf 11611234443) (lf 1116987273641312300) (lf 11611234443) (lf 11611234443)) (node (lf 16174948553) (lf 1144037459110920270) (lf 16174948553) (lf 16174948553)) (node (lf 1941613) (lf 15571116136) (lf 1941613) (lf 1941613))) (node (node (lf 10805715087) (lf 94566925844524) (lf 792723698397610020) (lf 10805715087)) (node (lf 33538930286629) (lf 1080962874132037678) (lf 33538930286629) (lf 33538930286629)) (node (lf 136904298930377) (lf 1022407284762116108) (lf 136904298930377) (lf 136904298930377)) (node (lf 2023603) (lf 6493929531958414721038) (lf 2023603) (lf 2023603))) (node (node (lf 6107127819) (lf 981883680853491717) (lf 936856480001851452) (lf 6107127819)) (node (lf 9224227823600260169882) (lf 102266661453876) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 139653010940118) (lf 1022438071759241238) (lf 139653010940118) (lf 139653010940118)) (node (lf 1720444884563640414) (lf 114358739402766) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 12013887651) (lf 14630821978) (lf 12013887651) (lf 12013887651)) (node (lf 5973352521) (lf 1008926169741606966) (lf 5973352521) (lf 5973352521)) (node (lf 9076843046387410583718) (lf 1022418282294476848) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3522863) (lf 7231844335302459260950) (lf 3522863) (lf 3522863))))) (node (node (node (node (lf 286739) (lf 3359035) (lf 8191183113528157863958) (lf 286739)) (node (lf 8412526040113556504708) (lf 17046683653) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 14698504387) (lf 1116994970222968890) (lf 14698504387) (lf 14698504387)) (node (lf 136905372803303) (lf 1044959920468590648) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 7379454317793767374980) (lf 3539303) (lf 6789194540624220913696) (lf 7379454317793767374980)) (node (lf 97318390243469) (lf 837764093925867564) (lf 97318390243469) (lf 97318390243469)) (node (lf 48934106587207) (lf 136354475212896) (lf 48934106587207) (lf 48934106587207)) (node (lf 7449927727) (lf 7969669056758351577100) (lf 7449927727) (lf 7449927727))) (node (node (lf 14161207443) (lf 1116987274514333740) (lf 972868784883204134) (lf 14161207443)) (node (lf 1098979476296204436) (lf 1144016568389681198) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 122610379350171) (lf 1022413881966198798) (lf 122610379350171) (lf 122610379350171)) (node (lf 8523817079) (lf 720654009731645454) (lf 8523817079) (lf 8523817079))) (node (node (lf 87971266199692) (lf 117653515976709) (lf 8191327250706466537534) (lf 87971266199692)) (node (lf 12819308705) (lf 8265105214304626065460) (lf 12819308705) (lf 12819308705)) (node (lf 123710025179297) (lf 16845586458) (lf 123710025179297) (lf 123710025179297)) (node (lf 3547567) (lf 7674566191972782178324) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1597587) (lf 3162439) (lf 8191291199919214952470) (lf 1597587)) (node (lf 2751782949) (lf 1026943869403299936) (lf 2751782949) (lf 2751782949)) (node (lf 1062970472298791108) (lf 8265123232001670463546) (lf 1062970472298791108) (lf 1062970472298791108)) (node (lf 9150666052579047833768) (lf 1022425980218163268) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 1206973497100812292) (lf 3252619) (lf 7969849211738563002400) (lf 1206973497100812292)) (node (lf 91277957943850287122169870) (lf 117659287601196) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 119311441649815) (lf 9371954913417183887446) (lf 119311441649815) (lf 119311441649815)) (node (lf 132507057856689) (lf 96766418878476) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 963853893275631750) (lf 9060335662) (lf 999895880608219184) (lf 963853893275631750)) (node (lf 66524279119913) (lf 1008926169741606958) (lf 66524279119913) (lf 66524279119913)) (node (lf 53332690034775) (lf 1022401787740766228) (lf 53332690034775) (lf 53332690034775)) (node (lf 2039929) (lf 7305658328797149446158) (lf 2039929) (lf 2039929))) (node (node (lf 4228079639) (lf 102259816349701) (lf 8117540284307098763344) (lf 4228079639)) (node (lf 8338874188302428700867) (lf 9150666023434607001652) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1876069) (lf 1022408385884373028) (lf 1876069) (lf 1876069)) (node (lf 3277077) (lf 101165002326036) (lf 3277077) (lf 3277077)))) (node (node (node (lf 581639) (lf 3490135) (lf 8560009910810986151962) (lf 581639)) (node (lf 15637749925) (lf 1144046255204073477) (lf 15637749925) (lf 15637749925)) (node (lf 100949364644899552838074382) (lf 17046683726) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 1941707) (lf 1022438076188426328) (lf 1941707) (lf 1941707))) (node (node (lf 1187857) (lf 3383707) (lf 8117540257918819696672) (lf 1187857)) (node (lf 1080961228892078224) (lf 9371972904725949218860) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 66526426882121) (lf 8855473106447699329120) (lf 66526426882121) (lf 66526426882121)) (node (lf 811091) (lf 120955675049996) (lf 811091) (lf 811091))) (node (node (lf 10805780631) (lf 139646903238702) (lf 104465953177656) (lf 10805780631)) (node (lf 33539064422427) (lf 1144046255204073518) (lf 33539064422427) (lf 33539064422427)) (node (lf 69825364418639) (lf 1022405086409916438) (lf 69825364418639) (lf 69825364418639)) (node (lf 1121530463204868280) (lf 9529950222) (lf 1121530463204868280) (lf 1121530463204868280))) (node (node (lf 15100813465) (lf 1105998) (lf 15100813465) (lf 15100813465)) (node (lf 1035937878814244998) (lf 14362001462) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 57731273252903) (lf 124805710315558) (lf 57731273252903) (lf 57731273252903)) (node (lf 3309861) (lf 693636810013884438) (lf 3309861) (lf 3309861)))) (node (node (node (lf 79791760605869320014184452) (lf 3318163) (lf 8191291202118238208026) (lf 79791760605869320014184452)) (node (lf 1417261) (lf 810742496161595436) (lf 1417261) (lf 1417261)) (node (lf 132506252353737) (lf 1144046255204073550) (lf 132506252353737) (lf 132506252353737)) (node (lf 893029) (lf 6051171644292049518604) (lf 893029) (lf 893029))) (node (node (lf 11879456909) (lf 94566925910060) (lf 101166076067876) (lf 11879456909)) (node (lf 93091568025198314593337380) (lf 5234933806) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 1117015867454570648) (lf 124803965485068) (lf 1117015867454570648) (lf 1117015867454570648)) (node (lf 1859795) (lf 7305586271203111387150) (lf 1859795) (lf 1859795))) (node (node (lf 12550627467) (lf 1026919677798285319) (lf 990906273405468732) (lf 12550627467)) (node (lf 4094074925) (lf 8855274923874838855732) (lf 4094074925) (lf 4094074925)) (node (lf 53332690051153) (lf 10067140630) (lf 53332690051153) (lf 53332690051153)) (node (lf 14093884494345342271550) (lf 120955809267726) (lf 14093884494345342271550) (lf 14093884494345342271550))) (node (node (lf 55528357437477) (lf 15033171975) (lf 55528357437477) (lf 55528357437477)) (node (lf 14027399367) (lf 1144034160575987766) (lf 14027399367) (lf 14027399367)) (node (lf 66527500755045) (lf 1022431476434206768) (lf 66527500755045) (lf 66527500755045)) (node (lf 3309873) (lf 8191075027137100775446) (lf 3309873) (lf 3309873))))) (node (node (node (node (lf 1138821) (lf 3506491) (lf 990874387568099350) (lf 1138821)) (node (lf 56628540153895) (lf 981902375571374166) (lf 56628540153895) (lf 56628540153895)) (node (lf 14027415693) (lf 123157785346106) (lf 14027415693) (lf 14027415693)) (node (lf 136904835915945) (lf 124807857881148) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 5033271307) (lf 3391851) (lf 96767761055776) (lf 5033271307)) (node (lf 792728653582860428) (lf 8264979109117012951084) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 48934106488855) (lf 136354743648356) (lf 48934106488855) (lf 48934106488855)) (node (lf 16175194343) (lf 6789122472035066576908) (lf 16175194343) (lf 16175194343))) (node (node (lf 1243006692703223812) (lf 98959536537605) (lf 8191210143922015158310) (lf 1243006692703223812)) (node (lf 31339772698647) (lf 126450682937390) (lf 31339772698647) (lf 31339772698647)) (node (lf 9224371956933029675162) (lf 1130512367651176462) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 8523800679) (lf 8117288046444081840142) (lf 8523800679) (lf 8523800679))) (node (node (lf 120957017686156) (lf 123154362794038) (lf 127556100358206) (lf 120957017686156)) (node (lf 12752191664) (lf 8486484157588052852788) (lf 12752191664) (lf 12752191664)) (node (lf 123709890896033) (lf 1022413883174158368) (lf 123709890896033) (lf 123709890896033)) (node (lf 3227913) (lf 7231862348601457147924) (lf 3227913) (lf 3227913)))) (node (node (node (lf 106501) (lf 3342663) (lf 8191345243114743496726) (lf 106501)) (node (lf 3288670245) (lf 1080989262411497477) (lf 3288670245) (lf 3288670245)) (node (lf 1062970471896088716) (lf 8855446063959214129210) (lf 1062970471896088716) (lf 1062970471896088716)) (node (lf 893003) (lf 1022435875957178438) (lf 893003) (lf 893003))) (node (node (lf 1155211) (lf 3449251) (lf 7305793446681575456800) (lf 1155211)) (node (lf 26941189365777) (lf 126455380754476) (lf 26941189365777) (lf 26941189365777)) (node (lf 122609976533143) (lf 8855473100950141190230) (lf 122609976533143) (lf 122609976533143)) (node (lf 1085498367919587504) (lf 999876089398919180) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 1253401) (lf 117653515911173) (lf 104465416306736) (lf 1253401)) (node (lf 11511308765289750265880) (lf 1144034160575987758) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 53332690001999) (lf 1022413882368851988) (lf 53332690001999) (lf 53332690001999)) (node (lf 13872496543863466033208) (lf 792711603769704462) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 6375858203) (lf 1008908577555300357) (lf 120960238452816) (lf 6375858203)) (node (lf 1459221259681832964) (lf 981886979388424246) (lf 1459221259681832964) (lf 1459221259681832964)) (node (lf 107598678076771388835266596) (lf 1022421580024102948) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3211543) (lf 104463537258516) (lf 3211543) (lf 3211543)))) (node (node (node (lf 1630343) (lf 3293529) (lf 7010555466210603302938) (lf 1630343)) (node (lf 1400875) (lf 1144050653854679160) (lf 1400875) (lf 1400875)) (node (lf 53331750412305) (lf 1144031961552699470) (lf 53331750412305) (lf 53331750412305)) (node (lf 1958091) (lf 15235481688) (lf 1958091) (lf 1958091))) (node (node (lf 5435957263) (lf 3506559) (lf 120957017227296) (lf 5435957263)) (node (lf 3959873587) (lf 9372062976718496792620) (lf 3959873587) (lf 3959873587)) (node (lf 12691900403601495359512) (lf 9372063007504822370404) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 2023669) (lf 5903624714399380570126) (lf 2023669) (lf 2023669))) (node (node (lf 12416393365) (lf 837768495663366196) (lf 120958627840056) (lf 12416393365)) (node (lf 11584825526706189451290) (lf 12080037940) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 123710025195735) (lf 1022413882503069718) (lf 123710025195735) (lf 123710025195735)) (node (lf 7852499005) (lf 104463134605326) (lf 7852499005) (lf 7852499005))) (node (node (lf 15100813457) (lf 125351037091845) (lf 15100813457) (lf 15100813457)) (node (lf 1646665) (lf 15435874358) (lf 1646665) (lf 1646665)) (node (lf 131407277777095) (lf 1130512369261789222) (lf 131407277777095) (lf 131407277777095)) (node (lf 3375405) (lf 8117261029244364079126) (lf 3375405) (lf 3375405)))) (node (node (node (lf 1384583) (lf 3490145) (lf 120956614574106) (lf 1384583)) (node (lf 33538393350157) (lf 8264952087519248678956) (lf 33538393350157) (lf 33538393350157)) (node (lf 6107619411) (lf 131955757547606) (lf 6107619411) (lf 6107619411)) (node (lf 1974509) (lf 7231763265011608305676) (lf 1974509) (lf 1974509))) (node (node (lf 14027202705) (lf 94567060324396) (lf 999889283538452516) (lf 14027202705)) (node (lf 101716973740197) (lf 123151745204270) (lf 101716973740197) (lf 101716973740197)) (node (lf 1794139) (lf 1022439170599796748) (lf 1794139) (lf 1794139)) (node (lf 2007157) (lf 8559964868217642598414) (lf 2007157) (lf 2007157))) (node (node (lf 120409073868939) (lf 1080962874132037637) (lf 999917870841004092) (lf 120409073868939)) (node (lf 4228341815) (lf 1008905279020580916) (lf 4228341815) (lf 4228341815)) (node (lf 53332689952801) (lf 1022407285701640218) (lf 53332689952801) (lf 53332689952801)) (node (lf 1148555360443678942) (lf 5903633724897170210836) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 88255274378863047984037892) (lf 15301640199) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 14564270277) (lf 1035953265466703926) (lf 14564270277) (lf 14564270277)) (node (lf 66527500754985) (lf 1044959919931719728) (lf 66527500754985) (lf 66527500754985)) (node (lf 3424565) (lf 6789140491931134230550) (lf 3424565) (lf 3424565)))))) (node (node (node (node (node (lf 548869) (lf 3473719) (lf 91269531746326) (lf 548869)) (node (lf 99517413531813) (lf 16107044869) (lf 99517413531813) (lf 99517413531813)) (node (lf 1663051) (lf 1144046255204073526) (lf 1663051) (lf 1663051)) (node (lf 66528037642281) (lf 1022424879901212728) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 1646725) (lf 3457381) (lf 738678303845810208) (lf 1646725)) (node (lf 90673421184014633310388236) (lf 11543167020) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 14698602707) (lf 126458467762266) (lf 14698602707) (lf 14698602707)) (node (lf 1957999) (lf 78074720927756) (lf 1957999) (lf 1957999))) (node (node (lf 1812127763) (lf 963864887317676076) (lf 122056797306916) (lf 1812127763)) (node (lf 134702591025301) (lf 12482723886) (lf 134702591025301) (lf 134702591025301)) (node (lf 51133398212635) (lf 1022399588314824718) (lf 51133398212635) (lf 51133398212635)) (node (lf 958517) (lf 7969687072256372719630) (lf 958517) (lf 958517))) (node (node (lf 10403094669) (lf 102263641554998) (lf 14898937916) (lf 10403094669)) (node (lf 4228309039) (lf 123157382692916) (lf 4228309039) (lf 4228309039)) (node (lf 12986944728738600517712) (lf 1022421579353014298) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3162371) (lf 82473304375316) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1204359) (lf 3309885) (lf 8191210135125922136086) (lf 1204359)) (node (lf 88859811120682653817520134) (lf 1144031962157006934) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 15906513093) (lf 139650460008506) (lf 15906513093) (lf 15906513093)) (node (lf 136904835899561) (lf 127558583386172) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 11476787339) (lf 3375473) (lf 8560118000500578123808) (lf 11476787339)) (node (lf 1062946280693858444) (lf 11543363628) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 122610110882003) (lf 136355548954736) (lf 122610110882003) (lf 122610110882003)) (node (lf 62129454063665) (lf 8191093036038052151308) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 12147957909) (lf 8925921326) (lf 122056931524646) (lf 12147957909)) (node (lf 93696104703966975552176150) (lf 15033172014) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 6510321755) (lf 1022439170734014478) (lf 6510321755) (lf 6510321755)) (node (lf 7986667575) (lf 6493992582353198022670) (lf 7986667575) (lf 7986667575))) (node (node (lf 2214780943) (lf 131950321729590) (lf 114362363281476) (lf 2214780943)) (node (lf 4765294659) (lf 8486529193584326639668) (lf 4765294659) (lf 4765294659)) (node (lf 1013430876934635680) (lf 1022431475360464928) (lf 1013430876934635680) (lf 1013430876934635680)) (node (lf 3244301) (lf 7231871355800711905300) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1220741) (lf 3490127) (lf 6493974574551758274586) (lf 1220741)) (node (lf 7046897705) (lf 1144039658134208517) (lf 7046897705) (lf 7046897705)) (node (lf 44535523106831) (lf 14362001486) (lf 44535523106831) (lf 44535523106831)) (node (lf 811083) (lf 16845946950) (lf 811083) (lf 811083))) (node (node (lf 3154255887) (lf 3391869) (lf 8560181050895361425440) (lf 3154255887)) (node (lf 11216124826914795094032) (lf 8265105209906579554348) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 9076798002144061571222) (lf 9371972930014716657754) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 974965) (lf 7969885229540465754124) (lf 974965) (lf 974965))) (node (node (lf 2214797333) (lf 125353251864622) (lf 8191345257408394657840) (lf 2214797333)) (node (lf 136901614280873) (lf 1035953265466703918) (lf 136901614280873) (lf 136901614280873)) (node (lf 8523620447) (lf 1022431474555158548) (lf 8523620447) (lf 8523620447)) (node (lf 136905641107641) (lf 96766553096206) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 10551960982613844508694) (lf 1080966174076698682) (lf 122060286967896) (lf 10551960982613844508694)) (node (lf 56630687948871) (lf 639030) (lf 56630687948871) (lf 56630687948871)) (node (lf 128108474179749) (lf 1022438072698765348) (lf 128108474179749) (lf 128108474179749)) (node (lf 3178785) (lf 114359142055956) (lf 3178785) (lf 3178785)))) (node (node (node (lf 598021) (lf 3473755) (lf 999883785980313626) (lf 598021)) (node (lf 3959775243) (lf 11543101484) (lf 3959775243) (lf 3959775243)) (node (lf 12396716465226540187664) (lf 1144034160575987790) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 2056363) (lf 1044959923018727518) (lf 2056363) (lf 2056363))) (node (node (lf 5436088337) (lf 1089543) (lf 7010510435711887654948) (lf 5436088337)) (node (lf 12550824083) (lf 981883680853491758) (lf 12550824083) (lf 12550824083)) (node (lf 123709622509721) (lf 1022399588180606988) (lf 123709622509721) (lf 123709622509721)) (node (lf 2056439) (lf 5682272792713718054926) (lf 2056439) (lf 2056439))) (node (node (lf 7969822190145161576596) (lf 12080021511) (lf 999903577189630012) (lf 7969822190145161576596)) (node (lf 1126004372998078618) (lf 1116991671687888948) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 123160269373654) (lf 1130512368188047382) (lf 123160269373654) (lf 123160269373654)) (node (lf 208914457788476) (lf 8191246159524894654478) (lf 208914457788476) (lf 208914457788476))) (node (node (lf 12013838499) (lf 139647037456462) (lf 12013838499) (lf 12013838499)) (node (lf 5436416069) (lf 1035945568885194806) (lf 5436416069) (lf 5436416069)) (node (lf 9076870068535266394310) (lf 1044959919260631078) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3440943) (lf 6789122477532624715798) (lf 3440943) (lf 3440943))))) (node (node (node (node (lf 155659) (lf 3227961) (lf 96767089967126) (lf 155659)) (node (lf 6641602578041397330052) (lf 16644087928) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1663171) (lf 981886979388588090) (lf 1663171) (lf 1663171)) (node (lf 132506789404901) (lf 1022435875017654328) (lf 132506789404901) (lf 132506789404901))) (node (node (lf 1384601) (lf 3424615) (lf 7969741125347505913888) (lf 1384601)) (node (lf 97318390292645) (lf 1035922479140749356) (lf 97318390292645) (lf 97318390292645)) (node (lf 14698569875) (lf 125359358771296) (lf 14698569875) (lf 14698569875)) (node (lf 7584210991) (lf 6051207673089068548108) (lf 7584210991) (lf 7584210991))) (node (node (lf 14161191059) (lf 1035922481221517356) (lf 96768163708966) (lf 14161191059)) (node (lf 1098979476296319124) (lf 1026922976333217838) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 12765570287955624935450) (lf 1022407284896333838) (lf 12765570287955624935450) (lf 12765570287955624935450)) (node (lf 16443547829) (lf 6125039686479826386958) (lf 16443547829) (lf 16443547829))) (node (node (lf 14832378005) (lf 442373) (lf 8191291221909447508030) (lf 14832378005)) (node (lf 17114325179) (lf 136351522422836) (lf 17114325179) (lf 17114325179)) (node (lf 123710025212121) (lf 1022438072027676698) (lf 123710025212121) (lf 123710025212121)) (node (lf 3416479) (lf 6493974571253223391252) (lf 3416479) (lf 3416479)))) (node (node (node (lf 1335435) (lf 3227973) (lf 8560181045397803286550) (lf 1335435)) (node (lf 126455112851590) (lf 1117012562409111557) (lf 126455112851590) (lf 126455112851590)) (node (lf 14832672909) (lf 8855401027962940342330) (lf 14832672909) (lf 14832672909)) (node (lf 9150666052579048063144) (lf 1022435875420307518) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 7453250302387237781643) (lf 3482023) (lf 999887084515196960) (lf 7453250302387237781643)) (node (lf 34637904994319) (lf 1035922479140945964) (lf 34637904994319) (lf 34637904994319)) (node (lf 135804653084887) (lf 8855419057754612645974) (lf 135804653084887) (lf 135804653084887)) (node (lf 13577312604388730732592) (lf 7969741114352389636108) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 5838921751) (lf 102263641554990) (lf 8191183127821809025072) (lf 5838921751)) (node (lf 66524279136309) (lf 16643981358) (lf 66524279136309) (lf 66524279136309)) (node (lf 1810651) (lf 15234875406) (lf 1810651) (lf 1810651)) (node (lf 17114783975) (lf 747675607495917582) (lf 17114783975) (lf 17114783975))) (node (node (lf 6375612431) (lf 139646903238710) (lf 118760544075846) (lf 6375612431)) (node (lf 13624729795) (lf 8855473082258443518004) (lf 13624729795) (lf 13624729795)) (node (lf 1892579) (lf 10738229280) (lf 1892579) (lf 1892579)) (node (lf 3178773) (lf 792714902304587796) (lf 3178773) (lf 3178773)))) (node (node (node (lf 122887) (lf 3342673) (lf 7969714100451206758426) (lf 122887)) (node (lf 15637749927) (lf 1117019160351539302) (lf 15637749927) (lf 15637749927)) (node (lf 100949364644900102929465414) (lf 15435874382) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 1958125) (lf 1044959922079203408) (lf 1958125) (lf 1958125))) (node (node (lf 79174434898054) (lf 3506557) (lf 8191291205416773091360) (lf 79174434898054)) (node (lf 16174686381) (lf 9150566939844758159404) (lf 16174686381) (lf 16174686381)) (node (lf 1777753) (lf 8486529217773582450784) (lf 1777753) (lf 1777753)) (node (lf 974947) (lf 8560262104693537964044) (lf 974947) (lf 974947))) (node (node (lf 5972959257) (lf 136347495284741) (lf 972878680487854136) (lf 5972959257)) (node (lf 1116994424494424216) (lf 1080990361923141678) (lf 1116994424494424216) (lf 1116994424494424216)) (node (lf 69825364451407) (lf 15234924564) (lf 69825364451407) (lf 69825364451407)) (node (lf 1121531563521802424) (lf 990869989521588238) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 1318945) (lf 1144016568994218042) (lf 127558247841886) (lf 1318945)) (node (lf 127008023060679) (lf 125351037091894) (lf 127008023060679) (lf 127008023060679)) (node (lf 9003056068993060733092) (lf 16845668388) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3195173) (lf 127553281785876) (lf 3195173) (lf 3195173)))) (node (node (node (lf 335897) (lf 3244381) (lf 104463939911706) (lf 335897)) (node (lf 12550758563) (lf 1144008871808188460) (lf 12550758563) (lf 12550758563)) (node (lf 16175079633) (lf 1117018059967332430) (lf 16175079633) (lf 16175079633)) (node (lf 7584194661) (lf 16846225512) (lf 7584194661) (lf 7584194661))) (node (node (lf 11879456911) (lf 94567060062252) (lf 8191147092427720228900) (lf 11879456911)) (node (lf 33538930286613) (lf 1116991671687872558) (lf 33538930286613) (lf 33538930286613)) (node (lf 136904298930329) (lf 1022408384273760268) (lf 136904298930329) (lf 136904298930329)) (node (lf 2056419) (lf 6789077437138304417806) (lf 2056419) (lf 2056419))) (node (node (lf 6107389979) (lf 1008905279020367877) (lf 13153894460) (lf 6107389979)) (node (lf 33539064504365) (lf 8043618184630142189620) (lf 33539064504365) (lf 33539064504365)) (node (lf 139652943790294) (lf 1022439171270885398) (lf 139652943790294) (lf 139652943790294)) (node (lf 1720444884563640382) (lf 8191327224318187470862) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 8338730055520019054755) (lf 14630469639) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 7047094345) (lf 1026940568519524406) (lf 7047094345) (lf 7047094345)) (node (lf 9076870067985174806694) (lf 124806381404208) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3178801) (lf 7674566193072293806102) (lf 3178801) (lf 3178801))))) (node (node (node (node (lf 548883) (lf 3391803) (lf 101165136543766) (lf 548883)) (node (lf 8412526040113757855876) (lf 17046741118) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 14698504331) (lf 1144016568389845050) (lf 14698504331) (lf 14698504331)) (node (lf 132506789404873) (lf 15235219512) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 1138699) (lf 3228009) (lf 7010555469509138186272) (lf 1138699)) (node (lf 130304007577765) (lf 102266124582956) (lf 130304007577765) (lf 130304007577765)) (node (lf 48934106587159) (lf 139653010145376) (lf 48934106587159) (lf 48934106587159)) (node (lf 8523735119) (lf 8191029985643268849676) (lf 8523735119) (lf 8523735119))) (node (node (lf 12013756563) (lf 1144008871808172037) (lf 11140562982) (lf 12013756563)) (node (lf 31339772796967) (lf 639022) (lf 31339772796967) (lf 31339772796967)) (node (lf 122610245066907) (lf 1022418280012775438) (lf 122610245066907) (lf 122610245066907)) (node (lf 8121147495) (lf 7010483402019495477262) (lf 8121147495) (lf 8121147495))) (node (node (lf 120957017735316) (lf 117656804573238) (lf 118760007204926) (lf 120957017735316)) (node (lf 12819243169) (lf 8855401024664405458996) (lf 12819243169) (lf 12819243169)) (node (lf 123710025113761) (lf 1022407286104293408) (lf 123710025113761) (lf 123710025113761)) (node (lf 3383707) (lf 8191075026037589147668) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1597603) (lf 3211591) (lf 114359276273686) (lf 1597603)) (node (lf 3288670247) (lf 1035951068658057312) (lf 3288670247) (lf 3288670247)) (node (lf 990906280788394124) (lf 8412697184591615311930) (lf 990906280788394124) (lf 990906280788394124)) (node (lf 9150666052578913616040) (lf 15235317828) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 1206988890263601156) (lf 3375481) (lf 8117423164328507850784) (lf 1206988890263601156)) (node (lf 91277957943850287122137102) (lf 119858310889516) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 135804250415255) (lf 8486529212276024311894) (lf 135804250415255) (lf 135804250415255)) (node (lf 132507057660081) (lf 7231952416195958210572) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 963853893275631750) (lf 376837) (lf 11811651632) (lf 963853893275631750)) (node (lf 11511025036863824265240) (lf 1035947767908483118) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 53332690034767) (lf 1022405086275698708) (lf 53332690034767) (lf 53332690034767)) (node (lf 66527500640313) (lf 8117315068041846112270) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 6375563287) (lf 12483338298) (lf 8191327260602071187536) (lf 6375563287)) (node (lf 1613893) (lf 9372026952319524274228) (lf 1613893) (lf 1613893)) (node (lf 57731139018789) (lf 1022413883442593828) (lf 57731139018789) (lf 57731139018789)) (node (lf 3293461) (lf 972858889278554132) (lf 3293461) (lf 3293461)))) (node (node (node (lf 1171591) (lf 3211609) (lf 87971265249306) (lf 1171591)) (node (lf 12416589993) (lf 1144046255204073479) (lf 12416589993) (lf 12416589993)) (node (lf 1712209) (lf 981902372551442510) (lf 1712209) (lf 1712209)) (node (lf 1941675) (lf 1022439175700070488) (lf 1941675) (lf 1941675))) (node (node (lf 1140973581) (lf 3408255) (lf 8191327234213792120864) (lf 1140973581)) (node (lf 1466419) (lf 9150620983040286703660) (lf 1466419) (lf 1466419)) (node (lf 66526426882073) (lf 9371981940512506298464) (lf 66526426882073) (lf 66526426882073)) (node (lf 811059) (lf 122055186694156) (lf 811059) (lf 811059))) (node (node (lf 12416393367) (lf 139647037456430) (lf 108863999754296) (lf 12416393367)) (node (lf 11584834534455804051498) (lf 1144050653250650158) (lf 11584834534455804051498) (lf 11584834534455804051498)) (node (lf 6376054863) (lf 1022407285433204758) (lf 6376054863) (lf 6376054863)) (node (lf 2089211) (lf 7969849201842958352398) (lf 2089211) (lf 2089211))) (node (node (lf 1319057) (lf 117653516173317) (lf 1319057) (lf 1319057)) (node (lf 8486466154191170060422) (lf 14630469686) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 108203214782563847118798918) (lf 1022421580158320678) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3162407) (lf 7010456384819777716246) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1106053) (lf 3375457) (lf 114359544709146) (lf 1106053)) (node (lf 33538124898341) (lf 98967589650476) (lf 33538124898341) (lf 33538124898341)) (node (lf 132506252353681) (lf 119861129461846) (lf 132506252353681) (lf 132506252353681)) (node (lf 7315693613) (lf 6124958620587021942796) (lf 7315693613) (lf 7315693613))) (node (node (lf 14026940557) (lf 94567060127788) (lf 855774093315112996) (lf 14026940557)) (node (lf 93091568025198314593337364) (lf 442414) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1117012018962432152) (lf 1022421578413490188) (lf 1117012018962432152) (lf 1117012018962432152)) (node (lf 1859763) (lf 7969669057857863204878) (lf 1859763) (lf 1859763))) (node (node (lf 14698111115) (lf 1026919680147488820) (lf 999913472794427452) (lf 14698111115)) (node (lf 1423171021246464044) (lf 9371783757939645825076) (lf 1423171021246464044) (lf 1423171021246464044)) (node (lf 53332690051105) (lf 15234940950) (lf 53332690051105) (lf 53332690051105)) (node (lf 140204310388927) (lf 8560289127390813863950) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 55528894308389) (lf 15033491552) (lf 55528894308389) (lf 55528894308389)) (node (lf 14564270279) (lf 1026943867054456886) (lf 14564270279) (lf 14564270279)) (node (lf 57731273498665) (lf 1022435874480783408) (lf 57731273498665) (lf 57731273498665)) (node (lf 3326257) (lf 8560009908611962896406) (lf 3326257) (lf 3326257))))) (node (node (node (node (lf 1204357) (lf 3522875) (lf 999881586957058070) (lf 1204357)) (node (lf 30239724199971) (lf 1008923973335646294) (lf 30239724199971) (lf 30239724199971)) (node (lf 14832722117) (lf 125356808634426) (lf 14832722117) (lf 14832722117)) (node (lf 136905372803301) (lf 124808529051708) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 1812062219) (lf 3441003) (lf 828750296393383968) (lf 1812062219)) (node (lf 1062946280693907620) (lf 8412553061706957799468) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 52232641372183) (lf 139653278580836) (lf 52232641372183) (lf 52232641372183)) (node (lf 17114734831) (lf 8191075021639542636556) (lf 17114734831) (lf 17114734831))) (node (node (lf 10182836929063844724740) (lf 98964972404782) (lf 104464745218086) (lf 10182836929063844724740)) (node (lf 34638307680295) (lf 136347495546926) (lf 34638307680295) (lf 34638307680295)) (node (lf 9224371956933029609626) (lf 1022431474152505358) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 8523800663) (lf 8191075022739054264334) (lf 8523800663) (lf 8523800663))) (node (node (lf 2214813719) (lf 125353251864630) (lf 7674737355146901635140) (lf 2214813719)) (node (lf 12752191648) (lf 9371927873127721943092) (lf 12752191648) (lf 12752191648)) (node (lf 123709622460577) (lf 1022418281220735008) (lf 123709622460577) (lf 123709622460577)) (node (lf 3260681) (lf 7305649324896429572116) (lf 3260681) (lf 3260681)))) (node (node (node (lf 172037) (lf 3162443) (lf 120956346138646) (lf 172037)) (node (lf 3825541157) (lf 1080989263820882020) (lf 3825541157) (lf 3825541157)) (node (lf 1062970472298741900) (lf 9371954898024021098554) (lf 1062970472298741900) (lf 1062970472298741900)) (node (lf 892971) (lf 1022438074980466758) (lf 892971) (lf 892971))) (node (node (lf 11610988683) (lf 3473785) (lf 7674728328156437577760) (lf 11610988683)) (node (lf 62125695688749) (lf 131952938975276) (lf 62125695688749) (lf 62125695688749)) (node (lf 135804653068439) (lf 8855446081551400173658) (lf 135804653068439) (lf 135804653068439)) (node (lf 8892402629997261095088) (lf 9395732492) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 1677910037) (lf 117656670355502) (lf 107763951239216) (lf 1677910037)) (node (lf 11511308765289616048152) (lf 1026943867054456878) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 69825498701911) (lf 1022418280415428628) (lf 69825498701911) (lf 69825498701911)) (node (lf 136905775456473) (lf 7010555459613533536270) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 4228046863) (lf 1026922978548154426) (lf 122059750096976) (lf 4228046863)) (node (lf 15369543875) (lf 1008908577555300406) (lf 15369543875) (lf 15369543875)) (node (lf 130307766132933) (lf 1022424878559035428) (lf 130307766132933) (lf 130307766132933)) (node (lf 3227927) (lf 7305793440084505690132) (lf 3227927) (lf 3227927)))) (node (node (node (lf 139271) (lf 3342681) (lf 8191147086930162090010) (lf 139271)) (node (lf 3154485291) (lf 810742494416715820) (lf 3154485291) (lf 3154485291)) (node (lf 62127843434513) (lf 1008926169741606990) (lf 62127843434513) (lf 62127843434513)) (node (lf 1958059) (lf 16846094424) (lf 1958059) (lf 1958059))) (node (node (lf 2214731789) (lf 3539327) (lf 8560289137286418513952) (lf 2214731789)) (node (lf 12550840499) (lf 98959670804526) (lf 12550840499) (lf 12550840499)) (node (lf 103972048137830297584074776) (lf 9372026979807314968678) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 2056437) (lf 6124985643284297842702) (lf 2056437) (lf 2056437))) (node (node (lf 14563877013) (lf 98961281417221) (lf 122058139484216) (lf 14563877013)) (node (lf 11584834533905444192282) (lf 963869282075590708) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 140202833862875) (lf 1130500273559961622) (lf 140202833862875) (lf 140202833862875)) (node (lf 7315628093) (lf 7305793436785970806798) (lf 7315628093) (lf 7315628093))) (node (node (lf 1335331) (lf 125353251864654) (lf 1335331) (lf 1335331)) (node (lf 4899528773) (lf 16107044918) (lf 4899528773) (lf 4899528773)) (node (lf 131407277777063) (lf 1022431475763118118) (lf 131407277777063) (lf 131407277777063)) (node (lf 3457325) (lf 8191048005539336503318) (lf 3457325) (lf 3457325)))) (node (node (node (lf 1646727) (lf 3514795) (lf 8560289133987883630618) (lf 1646727)) (node (lf 33538124849165) (lf 8412526040109193527340) (lf 33538124849165) (lf 33538124849165)) (node (lf 5839151171) (lf 136353804124246) (lf 5839151171) (lf 5839151171)) (node (lf 16175177901) (lf 7305550241306580729868) (lf 16175177901) (lf 16175177901))) (node (node (lf 7674638256168252850316) (lf 11543085061) (lf 11006345252) (lf 7674638256168252850316)) (node (lf 101716973740181) (lf 126450682740782) (lf 101716973740181) (lf 101716973740181)) (node (lf 52233044189267) (lf 1044959917515800588) (lf 52233044189267) (lf 52233044189267)) (node (lf 991349) (lf 82472901722126) (lf 991349) (lf 991349))) (node (node (lf 981886983751221386) (lf 1080962875541815348) (lf 14496235580) (lf 981886983751221386)) (node (lf 69823216705591) (lf 1080962874132250676) (lf 69823216705591) (lf 69823216705591)) (node (lf 53332555800657) (lf 1022408385213284378) (lf 53332555800657) (lf 53332555800657)) (node (lf 1148555360443678910) (lf 6051207677487115059220) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 88255274414891845003001860) (lf 15301927012) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 15638012101) (lf 1117018059967332406) (lf 15638012101) (lf 15638012101)) (node (lf 66528037642341) (lf 15235153968) (lf 66528037642341) (lf 66528037642341)) (node (lf 3473717) (lf 738672806287671318) (lf 3473717) (lf 3473717)))))) (node (node (node (node (node (lf 90119) (lf 3522871) (lf 7010555464011580047382) (lf 90119)) (node (lf 125905692598437) (lf 16107217008) (lf 125905692598437) (lf 125905692598437)) (node (lf 6107553867) (lf 1144050653250650166) (lf 6107553867) (lf 6107553867)) (node (lf 108807456308923179341512744) (lf 1022425979412856888) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 1253521) (lf 3539301) (lf 90170691190816) (lf 1253521)) (node (lf 90673421238059478307651596) (lf 963864884029079596) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 14430134467) (lf 131956025983066) (lf 14430134467) (lf 14430134467)) (node (lf 7584211047) (lf 666609714691473420) (lf 7584211047) (lf 7584211047))) (node (node (lf 10134659219) (lf 981879285692973100) (lf 127554355527716) (lf 10134659219)) (node (lf 134702322458773) (lf 963872580610506798) (lf 134702322458773) (lf 134702322458773)) (node (lf 50033349713947) (lf 1130485979371716622) (lf 50033349713947) (lf 50033349713947)) (node (lf 7852564533) (lf 8117261024846317568014) (lf 7852564533) (lf 7852564533))) (node (node (lf 14832328853) (lf 5234933765) (lf 15570108476) (lf 14832328853)) (node (lf 69823216672815) (lf 125356405981236) (lf 69823216672815) (lf 69823216672815)) (node (lf 12986944728738600517664) (lf 1022425977399590938) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 3195139) (lf 84672327663636) (lf 3195139) (lf 3195139)))) (node (node (node (lf 1335431) (lf 3350935) (lf 104463671476246) (lf 1335431)) (node (lf 92370185240710) (lf 1026940568519524357) (lf 92370185240710) (lf 92370185240710)) (node (lf 14027366541) (lf 8043744288718243676218) (lf 14027366541) (lf 14027366541)) (node (lf 136905372803273) (lf 811068) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 13624270987) (lf 3408241) (lf 101165807632416) (lf 13624270987)) (node (lf 26941189349391) (lf 963864884029276204) (lf 26941189349391) (lf 26941189349391)) (node (lf 119311441748167) (lf 139654083887216) (lf 119311441748167) (lf 119311441748167)) (node (lf 13577312605488510992464) (lf 90169349013516) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 810731505810817156) (lf 9060139054) (lf 127554489745446) (lf 810731505810817156)) (node (lf 93696104730988573316399126) (lf 15301640238) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 191321466445914) (lf 1130525561790906382) (lf 191321466445914) (lf 191321466445914)) (node (lf 17114800375) (lf 738668408241160206) (lf 17114800375) (lf 17114800375))) (node (node (lf 4228128791) (lf 136347495350277) (lf 122058944790596) (lf 4228128791)) (node (lf 5033730115) (lf 8855464075059188760628) (lf 5033730115) (lf 5033730115)) (node (lf 827491) (lf 1022435873407041568) (lf 827491) (lf 827491)) (node (lf 3260685) (lf 7305658332095684329492) (lf 3260685) (lf 3260685)))) (node (node (node (lf 1351813) (lf 3211601) (lf 720660606801412122) (lf 1351813)) (node (lf 11342766245) (lf 1144039658604183652) (lf 11342766245) (lf 11342766245)) (node (lf 52232238784527) (lf 14630469710) (lf 52232238784527) (lf 52232238784527)) (node (lf 811051) (lf 1022435876628267088) (lf 811051) (lf 811051))) (node (node (lf 3154239499) (lf 3416479) (lf 108862389141536) (lf 3154239499)) (node (lf 11216124826914660876304) (lf 9371909854331165917228) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 9076770979996205891734) (lf 8855473103149164445786) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 958563) (lf 8191246158425383026700) (lf 958563) (lf 958563))) (node (node (lf 3825410069) (lf 126452763508782) (lf 120958090969136) (lf 3825410069)) (node (lf 136901614280857) (lf 1080989262411497518) (lf 136901614280857) (lf 136901614280857)) (node (lf 52232909938767) (lf 1022435872601735188) (lf 52232909938767) (lf 52232909938767)) (node (lf 136904835801273) (lf 8191183109130111352846) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 10551960982613844508686) (lf 1116994970222804997) (lf 127557845188696) (lf 10551960982613844508686)) (node (lf 98530627489893313900199942) (lf 117653516173366) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 9003074085041039229124) (lf 1022439172210409508) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3211553) (lf 118757188632596) (lf 3211553) (lf 3211553)))) (node (node (node (lf 204817) (lf 3490139) (lf 10335256602) (lf 204817)) (node (lf 11611234467) (lf 963864884029014060) (lf 11611234467) (lf 11611234467)) (node (lf 12396716473473078722576) (lf 1080987063388209230) (lf 12396716473473078722576) (lf 12396716473473078722576)) (node (lf 1663147) (lf 15235530846) (lf 1663147) (lf 1663147))) (node (node (lf 5436219409) (lf 136348502523909) (lf 91270471270436) (lf 5436219409)) (node (lf 837768498751226002) (lf 1008905279020367918) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 136903762043081) (lf 1022401787203895308) (lf 136903762043081) (lf 136903762043081)) (node (lf 2023651) (lf 5903633721598635327502) (lf 2023651) (lf 2023651))) (node (node (lf 1269787) (lf 12080701492) (lf 1044939574134423612) (lf 1269787)) (node (lf 1126004372998013082) (lf 1144013269854765108) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 1144037465621479638) (lf 1022431474689376278) (lf 1144037465621479638) (lf 1144037465621479638)) (node (lf 1711431637323710524) (lf 108861181181966) (lf 1711431637323710524) (lf 1711431637323710524))) (node (node (lf 11476983971) (lf 14362001413) (lf 11476983971) (lf 11476983971)) (node (lf 5973286981) (lf 1080981565829988406) (lf 5973286981) (lf 5973286981)) (node (lf 9076870068535266394278) (lf 15235072038) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3457327) (lf 720658407778156566) (lf 3457327) (lf 3457327))))) (node (node (node (node (lf 286731) (lf 3277113) (lf 828744798835245078) (lf 286731)) (node (lf 8412490009117514285188) (lf 16643981319) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1794251) (lf 1026922976333381690) (lf 1794251) (lf 1794251)) (node (lf 136904835916005) (lf 1022439173552586808) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 1646745) (lf 3457383) (lf 8560036935707285307424) (lf 1646745)) (node (lf 97318390292621) (lf 1116987273641377836) (lf 97318390292621) (lf 97318390292621)) (node (lf 981902380672499858) (lf 126458870415456) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 8523735143) (lf 6124994649384040972300) (lf 8523735143) (lf 8523735143))) (node (node (lf 10403111059) (lf 1035922481355735084) (lf 101166210285606) (lf 10403111059)) (node (lf 9002839869819446395028) (lf 1080966172666970158) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 12765570287405265141786) (lf 1022408384407977998) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 136355885383860) (lf 6493974567954688507918) (lf 136355885383860) (lf 136355885383860))) (node (node (lf 14832377997) (lf 1089590) (lf 114361960628286) (lf 14832377997)) (node (lf 17047216314) (lf 139650057355316) (lf 17047216314) (lf 17047216314)) (node (lf 123710025212113) (lf 1044959918455324698) (lf 123710025212113) (lf 123710025212113)) (node (lf 3482023) (lf 6789122476433113088020) (lf 3482023) (lf 3482023)))) (node (node (node (lf 1597579) (lf 3260741) (lf 108861718052886) (lf 1597579)) (node (lf 126455045701766) (lf 1117012563281772634) (lf 126455045701766) (lf 126455045701766)) (node (lf 15906414733) (lf 9150548933142830039098) (lf 15906414733) (lf 15906414733)) (node (lf 8855486620552901755048) (lf 15235268670) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 1155085) (lf 3391859) (lf 10737909792) (lf 1155085)) (node (lf 34637770711055) (lf 1116987273641574444) (lf 34637770711055) (lf 34637770711055)) (node (lf 122610110881943) (lf 9150566962934502342742) (lf 122610110881943) (lf 122610110881943)) (node (lf 132507192074417) (lf 91268860657676) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 84023517546404981246148614) (lf 5234868229) (lf 101166881374256) (lf 84023517546404981246148614)) (node (lf 66524279136297) (lf 17046683694) (lf 66524279136297) (lf 66524279136297)) (node (lf 1843421) (lf 16845488142) (lf 1843421) (lf 1843421)) (node (lf 17114783959) (lf 7010510423617259749390) (lf 17114783959) (lf 17114783959))) (node (node (lf 6375858209) (lf 139646432886791) (lf 122059079008326) (lf 6375858209)) (node (lf 14161600707) (lf 9150620987438333214772) (lf 14161600707) (lf 14161600707)) (node (lf 1859779) (lf 15235022880) (lf 1859779) (lf 1859779)) (node (lf 3195157) (lf 8191147083631627206676) (lf 3195157) (lf 3195157)))) (node (node (node (lf 188423) (lf 3424599) (lf 8117288053041151606810) (lf 188423)) (node (lf 11879653541) (lf 1144040758115811430) (lf 11879653541) (lf 11879653541)) (node (lf 100949364644900102929465358) (lf 16107044942) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 1941731) (lf 15235416144) (lf 1941731) (lf 1941731))) (node (node (lf 9664848006) (lf 3539325) (lf 8560226086891635212320) (lf 9664848006)) (node (lf 16174686377) (lf 9371927868729675431980) (lf 16174686377) (lf 16174686377)) (node (lf 66526963769431) (lf 8855464099248444571744) (lf 66526963769431) (lf 66526963769431)) (node (lf 974931) (lf 118756651761676) (lf 974931) (lf 974931))) (node (node (lf 5973155865) (lf 136348368306222) (lf 999900278654730296) (lf 5973155865)) (node (lf 1531963) (lf 1117019159478976558) (lf 1531963) (lf 1531963)) (node (lf 6376087631) (lf 16845537300) (lf 6376087631) (lf 6376087631)) (node (lf 9187586568371679461560) (lf 999877188910546958) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 1297089471455625232) (lf 638981) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 127008023044291) (lf 136347495546934) (lf 127008023044291) (lf 127008023044291)) (node (lf 9003074083391570215076) (lf 1022413883576811558) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3227941) (lf 5903651740395191353366) (lf 3227941) (lf 3227941)))) (node (node (node (lf 598041) (lf 3277149) (lf 107762474844186) (lf 598041)) (node (lf 12550758539) (lf 810742494550982700) (lf 12550758539) (lf 12550758539)) (node (lf 15101206673) (lf 1144039658134208590) (lf 15101206673) (lf 15101206673)) (node (lf 925805) (lf 5534662810227242549260) (lf 925805) (lf 925805))) (node (node (lf 14026940559) (lf 810742499852582956) (lf 96768029491236) (lf 14026940559)) (node (lf 31339638464533) (lf 1144013269854748718) (lf 31339638464533) (lf 31339638464533)) (node (lf 1117015867454570696) (lf 1022413881831981068) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 2056403) (lf 675618013457858574) (lf 2056403) (lf 2056403))) (node (node (lf 12550627475) (lf 1008905281503756340) (lf 1044943972181000252) (lf 12550627475)) (node (lf 4094124085) (lf 8264979113515059462196) (lf 4094124085) (lf 4094124085)) (node (lf 1843297) (lf 1130525562327777302) (lf 1843297) (lf 1843297)) (node (lf 1720444884563509310) (lf 118756785979406) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 1351717) (lf 14630838362) (lf 1351717) (lf 1351717)) (node (lf 7047159881) (lf 1035947767908483126) (lf 7047159881) (lf 7047159881)) (node (lf 1908841) (lf 1022425978875985968) (lf 1908841) (lf 1908841)) (node (lf 3211569) (lf 7969714098252183502870) (lf 3211569) (lf 3211569))))) (node (node (node (node (lf 548899) (lf 3440955) (lf 855766396733718550) (lf 548899)) (node (lf 1368103) (lf 17046757502) (lf 1368103) (lf 1368103)) (node (lf 14027415749) (lf 117660227125306) (lf 14027415749) (lf 14027415749)) (node (lf 132506789404841) (lf 16845832248) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 1006739467) (lf 3309929) (lf 7674638256163890004000) (lf 1006739467)) (node (lf 130304007577741) (lf 7896044227642150830124) (lf 130304007577741) (lf 130304007577741)) (node (lf 52232775721031) (lf 126459138850916) (lf 52232775721031) (lf 52232775721031)) (node (lf 8523735087) (lf 82472767504396) (lf 8523735087) (lf 8523735087))) (node (node (lf 14161240211) (lf 1144008872278605868) (lf 7231979452087373643814) (lf 14161240211)) (node (lf 34638441930791) (lf 119852807864366) (lf 34638441930791) (lf 34638441930791)) (node (lf 122610245001371) (lf 124804099702798) (lf 122610245001371) (lf 122610245001371)) (node (lf 8121147479) (lf 7674566188674247294990) (lf 8121147479) (lf 8121147479))) (node (node (lf 120957017735308) (lf 119852807667717) (lf 120959030493246) (lf 120957017735308)) (node (lf 12416589985) (lf 9371909858729212428340) (lf 12416589985) (lf 12416589985)) (node (lf 123709890961617) (lf 1022408385615937568) (lf 123709890961617) (lf 123709890961617)) (node (lf 3178761) (lf 87970862596116) (lf 3178761) (lf 3178761)))) (node (node (node (lf 7158066364012550996100) (lf 3227975) (lf 8191327228716233981974) (lf 7158066364012550996100)) (node (lf 3825541159) (lf 1035953267547095140) (lf 3825541159) (lf 3825541159)) (node (lf 1062963874826322060) (lf 8855419042361449857082) (lf 1062963874826322060) (lf 1062963874826322060)) (node (lf 909421) (lf 16845930564) (lf 909421) (lf 909421))) (node (node (lf 1206988890464952324) (lf 3408249) (lf 8191210140623480274976) (lf 1206988890464952324)) (node (lf 91277957943849737030778894) (lf 123156845821996) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 122609976631447) (lf 9150611998930776129622) (lf 122609976631447) (lf 122609976631447)) (node (lf 132506789224625) (lf 7969822179145682452492) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 117657945956486) (lf 1089582) (lf 8117423173124600873008) (lf 117657945956486)) (node (lf 11511308765289750364184) (lf 1080983764853276718) (lf 11511308765289750364184) (lf 11511308765289750364184)) (node (lf 69825498701915) (lf 1022407285298987028) (lf 69825498701915) (lf 69825498701915)) (node (lf 13872496543863466164312) (lf 8191102044336818536462) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 4228079631) (lf 12483354682) (lf 118761215164496) (lf 4228079631)) (node (lf 1459205866317692932) (lf 102259816349750) (lf 1459205866317692932) (lf 1459205866317692932)) (node (lf 107598678076773038304280644) (lf 1022418281489170468) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3326229) (lf 999880487445430292) (lf 3326229) (lf 3326229)))) (node (node (node (lf 1237127) (lf 3227993) (lf 90170288537626) (lf 1237127)) (node (lf 15637815465) (lf 1144050653250650117) (lf 15637815465) (lf 15637815465)) (node (lf 53331750412361) (lf 1008923970718318670) (lf 53331750412361) (lf 53331750412361)) (node (lf 1958115) (lf 1044959922616074328) (lf 1958115) (lf 1958115))) (node (node (lf 2214731791) (lf 3441023) (lf 118757993938976) (lf 2214731791)) (node (lf 3691421747) (lf 9371981911925203976236) (lf 3691421747) (lf 3691421747)) (node (lf 66526963769417) (lf 9371981942711529554020) (lf 66526963769417) (lf 66526963769417)) (node (lf 679987) (lf 127552744914956) (lf 679987) (lf 679987))) (node (node (lf 14563877015) (lf 98964972421172) (lf 114361557975096) (lf 14563877015)) (node (lf 11584834534455804051482) (lf 837768490630168628) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 8523604055) (lf 1022408384944848918) (lf 8523604055) (lf 8523604055)) (node (lf 2056411) (lf 8117423154432903200782) (lf 2056411) (lf 2056411))) (node (node (lf 1843361) (lf 117656804573262) (lf 1843361) (lf 1843361)) (node (lf 1035945575462789254) (lf 15033172022) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 108203214782563847118798886) (lf 1022424878693253158) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3227943) (lf 7674539171474529533974) (lf 3227943) (lf 3227943)))) (node (node (node (lf 1187975) (lf 3408225) (lf 118757591285786) (lf 1187975)) (node (lf 33538393350181) (lf 7896017206044386557996) (lf 33538393350181) (lf 33538393350181)) (node (lf 1080987069898621072) (lf 123159664394326) (lf 1080987069898621072) (lf 1080987069898621072)) (node (lf 892973) (lf 6493893502061884063756) (lf 892973) (lf 892973))) (node (node (lf 11879587985) (lf 837764097616855084) (lf 936838887815741476) (lf 11879587985)) (node (lf 93091568007182266614972436) (lf 117653515976750) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 9150593986187843141784) (lf 1022431474018287628) (lf 9150593986187843141784) (lf 9150593986187843141784)) (node (lf 1728691) (lf 8117243010447808053262) (lf 1728691) (lf 1728691))) (node (node (lf 14698373275) (lf 1035926879268028468) (lf 1044949469739221052) (lf 14698373275)) (node (lf 1564735) (lf 12080234548) (lf 1564735) (lf 1564735)) (node (lf 53332690018385) (lf 16845553686) (lf 53332690018385) (lf 53332690018385)) (node (lf 140204310257855) (lf 122055320911886) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 55528894341157) (lf 15301640197) (lf 55528894341157) (lf 55528894341157)) (node (lf 15638012103) (lf 1117015860944044086) (lf 15638012103) (lf 15638012103)) (node (lf 66528037642343) (lf 1022438073504071728) (lf 66528037642343) (lf 66528037642343)) (node (lf 3375413) (lf 87970996813846) (lf 3375413) (lf 3375413))))) (node (node (node (node (lf 1335429) (lf 3195197) (lf 10066821142) (lf 1335429)) (node (lf 56628540203047) (lf 1026938369496236037) (lf 56628540203047) (lf 56628540203047)) (node (lf 13624713357) (lf 126456320278586) (lf 13624713357) (lf 13624713357)) (node (lf 132506789388489) (lf 124809065988156) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 9597722763) (lf 3457387) (lf 7231952427191074488352) (lf 9597722763)) (node (lf 8707655931444491223180) (lf 8855274919476792344620) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 103367511432038939215151174) (lf 131956831289446) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 17114718439) (lf 87970325725196) (lf 17114718439) (lf 17114718439))) (node (node (lf 1243022086067363844) (lf 98959536537607) (lf 108862791794726) (lf 1243022086067363844)) (node (lf 34638307581975) (lf 139646433083438) (lf 34638307581975) (lf 34638307581975)) (node (lf 9224362949183415074970) (lf 1022435872199081998) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 8523800631) (lf 8560009904213916385294) (lf 8523800631) (lf 8523800631))) (node (node (lf 2214813711) (lf 126452763508790) (lf 8191246189211708604484) (lf 2214813711)) (node (lf 12752126112) (lf 8486511179185817124916) (lf 12752126112) (lf 12752126112)) (node (lf 1013431976714764448) (lf 124805307662368) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 3293449) (lf 90169885884436) (lf 3293449) (lf 3293449)))) (node (node (node (lf 303109) (lf 3408207) (lf 8560289131788860375062) (lf 303109)) (node (lf 7046766629) (lf 1080989263955099748) (lf 7046766629) (lf 7046766629)) (node (lf 44535523139655) (lf 9371972912422530613306) (lf 44535523139655) (lf 44535523139655)) (node (lf 909411) (lf 1022439174492110918) (lf 909411) (lf 909411))) (node (node (lf 11611021453) (lf 3187075) (lf 8560172043696106668064) (lf 11611021453)) (node (lf 62125695688745) (lf 136350985551916) (lf 62125695688745) (lf 62125695688745)) (node (lf 135804116066455) (lf 9150593986731289870426) (lf 135804116066455) (lf 135804116066455)) (node (lf 1085498367919390896) (lf 104463000387596) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 2214797335) (lf 117656804573230) (lf 108863462883376) (lf 2214797335)) (node (lf 12416622761) (lf 1080987063388209198) (lf 12416622761) (lf 12416622761)) (node (lf 6510338135) (lf 124804502355988) (lf 6510338135) (lf 6510338135)) (node (lf 136905775325369) (lf 7674638246268285353998) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 6375530511) (lf 1026922978682372154) (lf 127557308317776) (lf 6375530511)) (node (lf 15369576645) (lf 1026922976333217846) (lf 15369576645) (lf 15369576645)) (node (lf 130307766132901) (lf 1022425978070679588) (lf 130307766132901) (lf 130307766132901)) (node (lf 3293463) (lf 8560172037099036901396) (lf 3293463) (lf 3293463)))) (node (node (node (lf 204807) (lf 3359067) (lf 96767358402586) (lf 204807)) (node (lf 3959791659) (lf 94561624244268) (lf 3959791659) (lf 3959791659)) (node (lf 62128917192777) (lf 1035947767908483150) (lf 62128917192777) (lf 62128917192777)) (node (lf 1859787) (lf 1044959922884509788) (lf 1859787) (lf 1859787))) (node (node (lf 3288473613) (lf 9060139013) (lf 122056528871456) (lf 3288473613)) (node (lf 12148170915) (lf 837768490630152238) (lf 12148170915) (lf 12148170915)) (node (lf 12691900407449987383320) (lf 9372063008604333998182) (lf 12691900407449987383320) (lf 12691900407449987383320)) (node (lf 2007267) (lf 8191020979543525720078) (lf 2007267) (lf 2007267))) (node (node (lf 12416458905) (lf 98964972617780) (lf 127555697705016) (lf 12416458905)) (node (lf 105015911276699) (lf 981883680853508148) (lf 105015911276699) (lf 105015911276699)) (node (lf 140202833862871) (lf 1022418280549646358) (lf 140202833862871) (lf 140202833862871)) (node (lf 208914994790492) (lf 7674728318260832927758) (lf 208914994790492) (lf 208914994790492))) (node (node (lf 2617548835) (lf 131948912164869) (lf 2617548835) (lf 2617548835)) (node (lf 5436416071) (lf 16643981366) (lf 5436416071) (lf 5436416071)) (node (lf 128108608413863) (lf 1022435873809694758) (lf 128108608413863) (lf 128108608413863)) (node (lf 3522861) (lf 8559982887014198624278) (lf 3522861) (lf 3522861)))) (node (node (node (lf 1187973) (lf 3375461) (lf 122056126218266) (lf 1187973)) (node (lf 59927477723173) (lf 9371756731943835041836) (lf 59927477723173) (lf 59927477723173)) (node (lf 5839151123) (lf 139652339056726) (lf 5839151123) (lf 5839151123)) (node (lf 1941733) (lf 7969633027961332547596) (lf 1941733) (lf 1941733))) (node (node (lf 1204243) (lf 11543814188) (lf 104464611000356) (lf 1204243)) (node (lf 99517816152213) (lf 136347495350318) (lf 99517816152213) (lf 99517816152213)) (node (lf 52233044189259) (lf 15234859020) (lf 52233044189259) (lf 52233044189259)) (node (lf 8121131109) (lf 5903651735997144842254) (lf 8121131109) (lf 8121131109))) (node (node (lf 10805797013) (lf 1144013270325116980) (lf 999920069864292412) (lf 10805797013)) (node (lf 4228341807) (lf 1144013269854961716) (lf 4228341807) (lf 4228341807)) (node (lf 53332555800609) (lf 1022413882771505178) (lf 53332555800609) (lf 53332555800609)) (node (lf 1148555360443547838) (lf 6124994653782087483412) (lf 1148555360443547838) (lf 1148555360443547838))) (node (node (lf 99517413499043) (lf 15435874309) (lf 99517413499043) (lf 99517413499043)) (node (lf 14564335817) (lf 1144039658134208566) (lf 14564335817) (lf 14564335817)) (node (lf 66527500738633) (lf 16845766704) (lf 66527500738633) (lf 66527500738633)) (node (lf 3359031) (lf 90170020102166) (lf 3359031) (lf 3359031)))))) (node (node (node (node (node (lf 155655) (lf 3178809) (lf 8117360108436166410262) (lf 155655)) (node (lf 125906229469349) (lf 16107233392) (lf 125906229469349) (lf 125906229469349)) (node (lf 6107521091) (lf 12482887738) (lf 6107521091) (lf 6107521091)) (node (lf 108807751456828358694338600) (lf 1130512370469748792) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 1384593) (lf 3359079) (lf 6789149504627947126816) (lf 1384593)) (node (lf 90673421238057828838834188) (lf 981879282806997036) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 14430134419) (lf 136354072559706) (lf 14430134419) (lf 14430134419)) (node (lf 8523751535) (lf 81373255860236) (lf 8523751535) (lf 8523751535))) (node (node (lf 10403094675) (lf 1026915281966759980) (lf 8117360117232259432486) (lf 10403094675)) (node (lf 828761849185206420) (lf 981886979388424238) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 12765570287955625001034) (lf 1022401787338113038) (lf 12765570287955625001034) (lf 12765570287955625001034)) (node (lf 16712114405) (lf 8191048001141289992206) (lf 16712114405) (lf 16712114405))) (node (node (lf 14832328845) (lf 8926117942) (lf 108864402407486) (lf 14832328845)) (node (lf 8523341879) (lf 126455917625396) (lf 8523341879) (lf 8523341879)) (node (lf 12986944728738600452128) (lf 1022431474957811738) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 3227907) (lf 6051252713483388846100) (lf 3227907) (lf 3227907)))) (node (node (node (lf 1597575) (lf 3547567) (lf 107762206408726) (lf 1597575)) (node (lf 1035920284480454790) (lf 1080983764853276677) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 14832771213) (lf 8265105217603160948794) (lf 14832771213) (lf 14832771213)) (node (lf 136905372803241) (lf 1859644) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 11476885643) (lf 3441009) (lf 855771894291857440) (lf 11476885643)) (node (lf 34637904994343) (lf 981879282807193644) (lf 34637904994343) (lf 34637904994343)) (node (lf 119311441748119) (lf 139654620758136) (lf 119311441748119) (lf 119311441748119)) (node (lf 13577312605488510992432) (lf 7010510422517748121612) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 1237015) (lf 102258474074117) (lf 828759092486406192) (lf 1237015)) (node (lf 1515577) (lf 15435874350) (lf 1515577) (lf 1515577)) (node (lf 15101305051) (lf 1044959917650018318) (lf 15101305051) (lf 15101305051)) (node (lf 16712130791) (lf 8560027918612425900046) (lf 16712130791) (lf 16712130791))) (node (node (lf 6375612439) (lf 136348368306230) (lf 127556503011396) (lf 6375612439)) (node (lf 13356277955) (lf 9150611980239078457396) (lf 13356277955) (lf 13356277955)) (node (lf 843875) (lf 1022439171941974048) (lf 843875) (lf 843875)) (node (lf 3293453) (lf 91269397528596) (lf 3293453) (lf 3293453)))) (node (node (node (lf 1613957) (lf 3244369) (lf 7010483408616565243930) (lf 1613957)) (node (lf 11879653543) (lf 1144039658738401380) (lf 11879653543) (lf 11879653543)) (node (lf 43435743043599) (lf 15033172046) (lf 43435743043599) (lf 43435743043599)) (node (lf 614443) (lf 1022438075651555408) (lf 614443) (lf 614443))) (node (node (lf 5301985295) (lf 3441021) (lf 7969930276531855818784) (lf 5301985295)) (node (lf 11879686313) (lf 8265123224305089069100) (lf 11879686313) (lf 11879686313)) (node (lf 9076798002144061472918) (lf 9150621008329054142554) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 958547) (lf 8560181039900245147660) (lf 958547) (lf 958547))) (node (node (lf 5972893717) (lf 131948911902725) (lf 122057602613296) (lf 5972893717)) (node (lf 16711622825) (lf 1117018059967332398) (lf 16711622825) (lf 16711622825)) (node (lf 69825364451415) (lf 1022438071625023508) (lf 69825364451415) (lf 69825364451415)) (node (lf 1121531563521933528) (lf 8560117990604973473806) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 10551960982613844475918) (lf 1144016568389681157) (lf 122060555403356) (lf 10551960982613844475918)) (node (lf 98531217821732469624815622) (lf 119852807864374) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 9003074085041039229092) (lf 1044959919126413348) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3244321) (lf 120956211920916) (lf 3244321) (lf 3244321)))) (node (node (node (lf 335889) (lf 3539291) (lf 7969849208440028119066) (lf 335889)) (node (lf 12550774955) (lf 981879282806931500) (lf 12550774955) (lf 12550774955)) (node (lf 15101206729) (lf 1117015860944044110) (lf 15101206729) (lf 15101206729)) (node (lf 9224444023323630321834) (lf 16846143582) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 9731956877) (lf 139647037456389) (lf 6789194542823244169252) (lf 9731956877)) (node (lf 1482805) (lf 1035926877187244078) (lf 1482805) (lf 1482805)) (node (lf 136903762043033) (lf 1022405085738827788) (lf 136903762043033) (lf 136903762043033)) (node (lf 2023635) (lf 6124994650483552600078) (lf 2023635) (lf 2023635))) (node (node (lf 6107127827) (lf 963869282075574277) (lf 12751192124) (lf 6107127827)) (node (lf 1126002723126591642) (lf 837768491972378676) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 139653010940122) (lf 1022435872735952918) (lf 139653010940122) (lf 139653010940122)) (node (lf 2089087) (lf 7969930266636251168782) (lf 2089087) (lf 2089087))) (node (node (lf 12013854883) (lf 14630469637) (lf 12013854883) (lf 12013854883)) (node (lf 7047028805) (lf 1117010363385823286) (lf 7047028805) (lf 7047028805)) (node (lf 8781695141208057757862) (lf 16845684774) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3506479) (lf 7010483406417541988374) (lf 3506479) (lf 3506479))))) (node (node (node (node (lf 548875) (lf 3309881) (lf 7969822184643240591382) (lf 548875)) (node (lf 8412526037914533249156) (lf 16644104312) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1663115) (lf 1080966172667134010) (lf 1663115) (lf 1663115)) (node (lf 128108608659657) (lf 1130525564609478712) (lf 128108608659657) (lf 128108608659657))) (node (node (lf 1646761) (lf 3506535) (lf 91270202834976) (lf 1646761)) (node (lf 95119232770189) (lf 1144008871808253996) (lf 95119232770189) (lf 95119232770189)) (node (lf 1761367) (lf 131956428636256) (lf 1761367) (lf 1761367)) (node (lf 7449927759) (lf 7231799293808627335180) (lf 7449927759) (lf 7449927759))) (node (node (lf 12013723795) (lf 1116987273641295877) (lf 855775192826740774) (lf 12013723795)) (node (lf 1098977826827436180) (lf 1116994970222805038) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 122610379350227) (lf 1130494775464869902) (lf 122610379350227) (lf 122610379350227)) (node (lf 2023543) (lf 6789122473134578204686) (lf 2023543) (lf 2023543))) (node (node (lf 14832279693) (lf 1105974) (lf 8117540274411494113342) (lf 14832279693)) (node (lf 12819308721) (lf 8043744285419708792884) (lf 12819308721) (lf 12819308721)) (node (lf 123710025179345) (lf 15234973722) (lf 123710025179345) (lf 123710025179345)) (node (lf 3514795) (lf 720657308266528788) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1335443) (lf 3342661) (lf 7969930271034297679894) (lf 1335443)) (node (lf 1384489) (lf 1117012563415990362) (lf 1384489) (lf 1384489)) (node (lf 15906611341) (lf 9371909862027747311674) (lf 15906611341) (lf 15906611341)) (node (lf 9150634525732254580904) (lf 16845881406) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 9887652990688889487364) (lf 3424627) (lf 7674701306558673305632) (lf 9887652990688889487364)) (node (lf 91277957943850287122169894) (lf 1144008871808450604) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 135804250415303) (lf 9371927891819419615318) (lf 135804250415303) (lf 135804250415303)) (node (lf 132507191877809) (lf 8191147079233580695564) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 83573018345606) (lf 8926117934) (lf 990888681219260464) (lf 83573018345606)) (node (lf 66524279136281) (lf 1080981565829988398) (lf 66524279136281) (lf 66524279136281)) (node (lf 1826911) (lf 1022399588717477908) (lf 1826911) (lf 1826911)) (node (lf 16577781975) (lf 7231871352502177021966) (lf 16577781975) (lf 16577781975))) (node (node (lf 1812127759) (lf 139647037456438) (lf 127556637229126) (lf 1812127759)) (node (lf 14161633475) (lf 9371981916323250487348) (lf 14161633475) (lf 14161633475)) (node (lf 1859747) (lf 16845635616) (lf 1859747) (lf 1859747)) (node (lf 3227925) (lf 96766955749396) (lf 3227925) (lf 3227925)))) (node (node (node (lf 319495) (lf 3473751) (lf 8191075029336124031002) (lf 319495)) (node (lf 12416524453) (lf 1144040758250029158) (lf 12416524453) (lf 12416524453)) (node (lf 100949364644900102929432590) (lf 16643981390) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 2056429) (lf 16846028880) (lf 2056429) (lf 2056429))) (node (node (lf 9597698182) (lf 3359103) (lf 114359947362336) (lf 9597698182)) (node (lf 16174686353) (lf 9371954890327439704108) (lf 16174686353) (lf 16174686353)) (node (lf 53332287348761) (lf 9371972933313251541088) (lf 53332287348761) (lf 53332287348761)) (node (lf 974899) (lf 8191345237617185357836) (lf 974899) (lf 974899))) (node (node (lf 10268893333) (lf 139646432821253) (lf 12348522552) (lf 10268893333)) (node (lf 34638710399003) (lf 1144040757645852718) (lf 34638710399003) (lf 34638710399003)) (node (lf 8523604059) (lf 1022401787874983958) (lf 8523604059) (lf 8523604059)) (node (lf 1121531562716496056) (lf 1044913185855340558) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 1319065) (lf 1089614) (lf 1319065) (lf 1319065)) (node (lf 963880284776317062) (lf 139646433083446) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 1892455) (lf 1022418281623388198) (lf 1892455) (lf 1892455)) (node (lf 3260709) (lf 6493947550754970746902) (lf 3260709) (lf 3260709)))) (node (node (node (lf 598057) (lf 3342685) (lf 7969930273233320935450) (lf 598057)) (node (lf 837764100167843978) (lf 6862999537914772619308) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 16174948497) (lf 1117019159478976590) (lf 16174948497) (lf 16174948497)) (node (lf 7584194605) (lf 5903597691702104670220) (lf 7584194605) (lf 7584194605))) (node (node (lf 10805715085) (lf 810742499986800684) (lf 828752495416639524) (lf 10805715085)) (node (lf 33538661720085) (lf 102258474139694) (lf 33538661720085) (lf 33538661720085)) (node (lf 1008925627905540248) (lf 1022418279878557708) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 2056371) (lf 7010438366023221690382) (lf 2056371) (lf 2056371))) (node (node (lf 14698111123) (lf 1026919680013271092) (lf 13288128572) (lf 14698111123)) (node (lf 4094124077) (lf 8412553066105004310580) (lf 4094124077) (lf 4094124077)) (node (lf 53332690051161) (lf 1044959918186889238) (lf 53332690051161) (lf 53332690051161)) (node (lf 1720444884026638398) (lf 8191345238716696985614) (lf 1720444884026638398) (lf 1720444884026638398))) (node (node (lf 29140078370853) (lf 15033475168) (lf 29140078370853) (lf 29140078370853)) (node (lf 13490512069) (lf 1117012562409111606) (lf 13490512069) (lf 13490512069)) (node (lf 62129454243941) (lf 1130512369932877872) (lf 62129454243941) (lf 62129454243941)) (node (lf 3244337) (lf 8117288050842128351254) (lf 3244337) (lf 3244337))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3473723) (lf 972859988790181910) (lf 77978150488493595035746308)) (node (lf 30239724216359) (lf 981902372551442437) (lf 30239724216359) (lf 30239724216359)) (node (lf 14832771275) (lf 119859250413626) (lf 14832771275) (lf 14832771275)) (node (lf 136904835915977) (lf 124807320944700) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 1812045835) (lf 3359083) (lf 8191147090228696973344) (lf 1812045835)) (node (lf 130303739076749) (lf 8043618180232095678508) (lf 130303739076749) (lf 130303739076749)) (node (lf 52232775720983) (lf 131956697071716) (lf 52232775720983) (lf 52232775720983)) (node (lf 7449731119) (lf 84671790792716) (lf 7449731119) (lf 7449731119))) (node (node (lf 7748434236364146507923) (lf 1144008872412823596) (lf 8117423167627042734118) (lf 7748434236364146507923)) (node (lf 34638441930775) (lf 123151745400878) (lf 34638441930775) (lf 34638441930775)) (node (lf 9224371956933029675210) (lf 1022425976594284558) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 8121147447) (lf 7969714093854136991758) (lf 8121147447) (lf 8121147447))) (node (node (lf 120956615032972) (lf 119855827861558) (lf 122058542137406) (lf 120956615032972)) (node (lf 104465954111648) (lf 8265123228703135580212) (lf 104465954111648) (lf 104465954111648)) (node (lf 123709890961569) (lf 792721501991600160) (lf 123709890961569) (lf 123709890961569)) (node (lf 3211529) (lf 6493992585651732906004) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1089541) (lf 3260743) (lf 118757322850326) (lf 1089541)) (node (lf 7046766631) (lf 1035953267681312868) (lf 7046766631) (lf 7046766631)) (node (lf 1062970472298791052) (lf 9150566947541339553850) (lf 1062970472298791052) (lf 1062970472298791052)) (node (lf 893027) (lf 1022431477910601798) (lf 893027) (lf 893027))) (node (node (lf 11610988683) (lf 3424633) (lf 104464342564896) (lf 11610988683)) (node (lf 1450033) (lf 125355869110316) (lf 1450033) (lf 1450033)) (node (lf 118211661586583) (lf 9371972927815693402198) (lf 118211661586583) (lf 118211661586583)) (node (lf 1085498367919587536) (lf 101164465455116) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 117657878806662) (lf 1105966) (lf 8191210149419573297200) (lf 117657878806662)) (node (lf 94300641405253634983526424) (lf 1117012562409111598) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 6510338139) (lf 1022408384810631188) (lf 6510338139) (lf 6510338139)) (node (lf 13872496543863466164280) (lf 91268994875406) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 6375563279) (lf 963872580610506757) (lf 8191345275000580702288) (lf 6375563279)) (node (lf 11953940559313576148996) (lf 12482723894) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 107598678076773038304280612) (lf 124805576097828) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3162391) (lf 9932603412) (lf 3162391) (lf 3162391)))) (node (node (node (lf 1368199) (lf 3277145) (lf 91269800181786) (lf 1368199)) (node (lf 15637881001) (lf 1144050653250650119) (lf 15637881001) (lf 15637881001)) (node (lf 62128917192783) (lf 1026938369496236110) (lf 62128917192783) (lf 62128917192783)) (node (lf 2056431) (lf 14496325720) (lf 2056431) (lf 2056431))) (node (node (lf 3288473615) (lf 3473791) (lf 8191345248612301635616) (lf 3288473615)) (node (lf 3959857203) (lf 9372026947921477763116) (lf 3959857203) (lf 3959857203)) (node (lf 12691792317210438467608) (lf 9372026978707803340900) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 13651122103079349665842) (lf 5534689832924518449166) (lf 13651122103079349665842) (lf 13651122103079349665842))) (node (node (lf 10805780629) (lf 98965106638900) (lf 118759604551736) (lf 10805780629)) (node (lf 11584834534455803985946) (lf 98961281433652) (lf 11584834534455803985946) (lf 11584834534455803985946)) (node (lf 8523604047) (lf 1130494776001740822) (lf 8523604047) (lf 8523604047)) (node (lf 2056379) (lf 8191210130727875624974) (lf 2056379) (lf 2056379))) (node (node (lf 15100813465) (lf 119852807864325) (lf 15100813465) (lf 15100813465)) (node (lf 1035945575395639430) (lf 15301640246) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 108203214782563297027211302) (lf 1022425978204897318) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3309863) (lf 7969687076654419230742) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1253511) (lf 3473761) (lf 8191345245313766752282) (lf 1253511)) (node (lf 26941055082509) (lf 8043591158634331406380) (lf 26941055082509) (lf 26941055082509)) (node (lf 1728595) (lf 125358687682646) (lf 1728595) (lf 1728595)) (node (lf 16175177957) (lf 639588116927201292) (lf 16175177957) (lf 16175177957))) (node (node (lf 14027071633) (lf 94566926106668) (lf 972867685371576356) (lf 14027071633)) (node (lf 93091568025196665124454420) (lf 119852807667758) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 1117015867454455960) (lf 1022435872064864268) (lf 1117015867454455960) (lf 1117015867454455960)) (node (lf 9224480056518695862450) (lf 8191029986742780477454) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 120409073868947) (lf 1035926879402246196) (lf 13959299132) (lf 120409073868947)) (node (lf 34638576148527) (lf 981883680853704756) (lf 34638576148527) (lf 34638576148527)) (node (lf 53332690018337) (lf 1022405086678351898) (lf 53332690018337) (lf 53332690018337)) (node (lf 140203773386943) (lf 127552879132686) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 88253503491431971867082756) (lf 15301910628) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 14027399365) (lf 1144037459110920246) (lf 14027399365) (lf 14027399365)) (node (lf 66527500755017) (lf 1130525564072607792) (lf 66527500755017) (lf 66527500755017)) (node (lf 3391797) (lf 6125057705276382412822) (lf 3391797) (lf 3391797))))) (node (node (node (node (lf 1597573) (lf 3244349) (lf 7969849206241004863510) (lf 1597573)) (node (lf 88858040197222780681601030) (lf 1035945571099918422) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 14832722061) (lf 131953878499386) (lf 14832722061) (lf 14832722061)) (node (lf 132506789388457) (lf 124809334456380) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 10403029131) (lf 3539307) (lf 7969822190140798730272) (lf 10403029131)) (node (lf 1062946280693907596) (lf 9150422824656682041388) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 103367511432038939215151126) (lf 136354877866086) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 139654084813030) (lf 6125057699778824273932) (lf 139654084813030) (lf 139654084813030))) (node (node (lf 10268876947) (lf 98965106622510) (lf 114360350015526) (lf 10268876947)) (node (lf 93696104730989123407855654) (lf 14362001454) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 9224371956382669815962) (lf 1022438071222370318) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 7986798679) (lf 87970459942926) (lf 7986798679) (lf 7986798679))) (node (node (lf 4228128795) (lf 126452897726518) (lf 108864805060676) (lf 4228128795)) (node (lf 104465954111648) (lf 8855446060660679245876) (lf 104465954111648) (lf 104465954111648)) (node (lf 1013431976714698912) (lf 1022424878290599968) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 3326217) (lf 6789149498030877360148) (lf 3326217) (lf 3326217)))) (node (node (node (lf 565253) (lf 3440975) (lf 122055857782806) (lf 565253)) (node (lf 3825606697) (lf 1117018060839911524) (lf 3825606697) (lf 3825606697)) (node (lf 44535523139599) (lf 9372026955618059157562) (lf 44535523139599) (lf 44535523139599)) (node (lf 909387) (lf 1044959921408114758) (lf 909387) (lf 909387))) (node (node (lf 1187981) (lf 3219847) (lf 107762877497376) (lf 1187981)) (node (lf 62125695688721) (lf 139649520484396) (lf 62125695688721) (lf 62125695688721)) (node (lf 9076798002144061571270) (lf 9371954915616207143002) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 1085498367650955440) (lf 7969876222341210996748) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 3825410071) (lf 119852807602181) (lf 114361021104176) (lf 3825410071)) (node (lf 12416622745) (lf 1117015860944044078) (lf 12416622745) (lf 12416622745)) (node (lf 69825498701903) (lf 1022421578950361108) (lf 69825498701903) (lf 69825498701903)) (node (lf 136905641238745) (lf 8117360104038119899150) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 6375858199) (lf 1035930177802911802) (lf 8191345279398627213400) (lf 6375858199)) (node (lf 1026930679425286276) (lf 1116994970222805046) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 134705812644037) (lf 1022431475628900388) (lf 134705812644037) (lf 134705812644037)) (node (lf 3408159) (lf 107762072190996) (lf 3408159) (lf 3408159)))) (node (node (node (lf 598023) (lf 3391835) (lf 101165404979226) (lf 598023)) (node (lf 3959808043) (lf 837764092583591980) (lf 3959808043) (lf 3959808043)) (node (lf 62128917192721) (lf 1080983764853276750) (lf 62128917192721) (lf 62128917192721)) (node (lf 1859755) (lf 15235514460) (lf 1859755) (lf 1859755))) (node (node (lf 5435957261) (lf 8925921287) (lf 127554087092256) (lf 5435957261)) (node (lf 12148170899) (lf 98961281417262) (lf 12148170899) (lf 12148170899)) (node (lf 123709622509769) (lf 1022395190134030348) (lf 123709622509769) (lf 123709622509769)) (node (lf 2007251) (lf 8559955861018387841038) (lf 2007251) (lf 2007251))) (node (node (lf 14563942553) (lf 12080021509) (lf 936853181466918972) (lf 14563942553)) (node (lf 105015911211163) (lf 1008905279020384308) (lf 105015911211163) (lf 105015911211163)) (node (lf 140202699612375) (lf 124804636573718) (lf 140202699612375) (lf 140202699612375)) (node (lf 208914994790460) (lf 8191237152325639897102) (lf 208914994790460) (lf 208914994790460))) (node (node (lf 11208532131) (lf 136347495546887) (lf 11208532131) (lf 11208532131)) (node (lf 5973286983) (lf 17046683702) (lf 5973286983) (lf 5973286983)) (node (lf 131407143297191) (lf 1022438072832983078) (lf 131407143297191) (lf 131407143297191)) (node (lf 3359023) (lf 84672461881366) (lf 3359023) (lf 3359023)))) (node (node (node (lf 1253509) (lf 3391845) (lf 127553684439066) (lf 1253509)) (node (lf 90671650296583557193433100) (lf 837764092583657516) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 6107586627) (lf 123159932829786) (lf 6107586627) (lf 6107586627)) (node (lf 15906676909) (lf 8117206980551277395980) (lf 15906676909) (lf 15906676909))) (node (node (lf 1543675923) (lf 11543085063) (lf 118758262374436) (lf 1543675923)) (node (lf 101716973625493) (lf 139646432886830) (lf 101716973625493) (lf 101716973625493)) (node (lf 52233044189211) (lf 16845471756) (lf 52233044189211) (lf 52233044189211)) (node (lf 8121131061) (lf 6493947546356924235790) (lf 8121131061) (lf 8121131061))) (node (node (lf 10805797005) (lf 1144013270459334708) (lf 1044956066809086012) (lf 10805797005)) (node (lf 69823216705583) (lf 117659824472116) (lf 69823216705583) (lf 69823216705583)) (node (lf 53332555735073) (lf 1022418280818081818) (lf 53332555735073) (lf 53332555735073)) (node (lf 1148555359906676926) (lf 6789077440436839301140) (lf 1148555359906676926) (lf 1148555359906676926))) (node (node (lf 125905692565667) (lf 15436128358) (lf 125905692565667) (lf 125905692565667)) (node (lf 15638077641) (lf 1117019159478976566) (lf 15638077641) (lf 15638077641)) (node (lf 66527500738601) (lf 124806918275128) (lf 66527500738601) (lf 66527500738601)) (node (lf 3408183) (lf 747680005542428694) (lf 3408183) (lf 3408183)))))))
set_option maxRecDepth 524288 in
private def p36969 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x242418553278d7a03dc1d0490986de010c993890901224c440e983a0a64f198c16583a103120a7a53dc97312de0dbc048931114f602f414f53258dde1b8c3ab86db2646186c71483490e9638540af815b061635341758b6f07420dbc1658a7aa6471b8c36d874702c21d2254dc37115354c866c8819b1ae94c7e2918c8098af151c2a58c56a63b26f44dd9310a6371f2c3cb5319a3ea1ffa3cdc79b023222843d8526180e2498442b4847908e1e6298bc855108f22c442347cd91621f32523ca45148e024298ac0ed01214c4e0b08090a6230b3c1668090a61f09741b78356a61b0d5c40d850ca6174b8428e866709161224134930984ca00d2983c2e305c24a9a982c2d902d6480c284881b9036209c43353038ea61cac34e877aa5bf0dec43c52958e464b7a1b0c3610ef5213645c884c912f19243529295112d4c0643d8842a5ff058412992fd81f2024297dc82710354be640192f79156223297ac37b24f94bce16c837906a54bc646788110ed64bbe3678352a5db485446052eb82d614dc28552e987863902973d29d0ccd4b960ba91e2a50b169c94252e38e321a343b452e18cba1bc428e52df82560c9296ec3c30ba54a7e278929ea5b702e405552d981d6032a8e9c3fb01214746296856686cf1d5c8e8836723a60b8417192aaa5af498403851d18eae1994135826d23a14b563e3880b9162202a969c0c71ee94b4642c880f90e2203a967c479093d4b362ee862ea59719e435b485d8d0e21721b0c6e906c14b263438768913b227432452c78d361de2954c72d0ef1230e3ab86f505c20b8c954851e8f171e2c46147938f2623043af485d89e2217494f51ed8d0247b2962c26723d9217642e87690f261b0c460875ca587234442e529f8a16142431f929ea5831a4c3b752bf8d361dfa95ec12b204521e638e876c89e3233c46987930f16230442f84f08f1f1e3c43c526380e2498c19d44f18a16142431c86c70eb913b6086813686cb1d5c1b244c789da023427844c1898e1b9c26052bb8d2a1c741c2876aa5731d743c692b78e321a343b552b58b4e175a959c24b048a171a113c5ab0b5e089a958c793112e1922432c78f10c94abe3ab8366a5471d5c95152098a964abc3ae88c10f2621744679208a55f152c20286930d861b1c3b4920f0a0d4ab6462885ea557104c954c41100694a9e207840b0069483e907885ea54b1a0493f52a382da0d9a950d28f11a94a7e3668768a53b16b42d78034a5371a9c94cc8c3118a229294bd1d711454a5646888a290271a0492447e98b5219fc924478da4e6233a223c5a71026205c3c5878d0fc2222444e82b50bae111c32447918f221fa2949c5d525231f8c947c8b911154a3612f82aea517096c15d82aea513196c325829aa50f196c32b83609133226432452858786175a941c88d1156213a940c77124d60aba93fc0c1054149f616c8352854b18ec32386a9054a113293dc25f05b20d6a93cc155025d49de32d864b23d949d642e927391a22302938c77124d60aca937c8ab0fc949b612f837f056a1dc4935c7e51156235a098c0cf019a00a40428130a4d30414092526780ae0892932c33900e2498e406926191421e6a92fc3a707a1176e02b85db044d0c46022824503be083a183c3070dc20c4292ec057048e0892085c4830a31042608581090ded01860338061012e02ba92dc2db06c1496637486f5097d495e25184ab0ded495608a85130919494e0218159012148f62ee83f5247949462d585df0ccd493e0ef820ca49b016492750cda492199c3aa817aa187091c122829aa17b493485e83e3219942e685c90c307b642f285cc3e107ce42e2927c3ab079d49361f583e7217547368e683d524970fbc1f88430a4931d5c1338666a47b015c91e524780ae09240485245847e0cca7c7c1831f1d00060068001047607da921c5150ccd49062068666a47f22fc3f6523d845200cc1e9523b87e211d291cc05907ea024291bd0df0d46433a91ac38f213148ce2d587530e561bda918c17d061d48be0c4830e8f9722fc3e5522b848a48aa916c391223548ae02b81df0451003e02b8247045500160078005000201c41e28795106322f4418522988ce0242913c35b03921efe40988c50f7d4896911850b06aa2174364879311821d92911c81110321e4c3c788c110ca142428586c70c721d92910c37d018e071290fc3470692024290ec71d070e1dc290dc3ff0121486645788b91029485e04284eea42b2344408521385b21c741ad9211a3ee1daa907c78b11a5473e8e7851ea3c71d5c8f1520d85b60c3a905c5a90b8947be3aa91eea4131a4c20287690d9a141a903c341061548161fc8746a40705ac1ad5201a3ae21ca8ffc3bb006947f60e78203012147ce381867506e21d7a8f5d1f30f2623048f588130f1647ee46991f98eda1dbc36186350ebd47ae1aa86c923d547de46991f5918a204a8f9c811119e0d54367876ca3e30b5c1a951ef881a14728f6c0c1053d47ae1ab863b0ebd47a63ab8360a3cf217442f87930f16230446991e58eba18d43b451e384ce0d928f0c16b04be142436a835aa3bf1a5412d876b23bb19244698899918a22628edc3a707de1c1c1df51d982d60d5a8ebc8d1119d47563c788d8a3a7147437a8366a3a314748e7c489091600d28e6c3ab07ad18ae12f825d14d118a6314808f0c55) (ReplayFast.packedGroup 6 0xbbc7d0488d80e6020400e82250082011402388cf130e1c74446891b12de25d434a825b070a169410e911521c63a9c2d982770baa4a44157488d80e6020400e8225149a250c4468a34949b07d43f283851269261e022895112fa291499a8a4c919f23a448a890b111b0e1410e910e9003011402093331336255449188f10ce207d412d837110020a0449180730102007411280450fca0a9c87248018fba209c46691f28fcb011487e45d780e6020400e807f044a4c6c02280412666011c375807d003600641ba838b019204bc99b89870e3a175c3f28371123625d434a825b043a20047fb8f211d3e06f413c92809003096c34a827504f64a0474681bd1ce51f9600c807d00e60324021804511d223b4485821d21ca0ba41778f9f1db63df41c881a31f11175e02386eb01020074039804500824ccc112931b07164cdc1ba85d7128625bc4838a3504b60b5410e91f30d2a1c7446488c7118222ac45c88d10fca200446782b526720c922ebc0470dd6020400e8073008a0104999822526360e2c99b871d06ea19c438085d716de246c4ba8695043a438444688ab11921d7a446c25b0b4a010402387e5111a0abc2ea82770b663aa25b7c04503ea43844ff821d1269175e38086710e3a0dd498d804511d223b44858695043a43843af82d50b4a232446388ab1172223440085d70baa0c7c1e085ed0b660bb45b7533b8e0219c43af4987808a01049998073003201f4064899b12aa248c478837103ea261c0638f24a67306f43b8533780e6020400e8225008a25444be8a45135624545268371266b07d410e90e0a63716ac98d53338596099c14e53318e4a358a997c5a510fa1f642db82810bda0adc35c50efa1de3fec18c90e0a65b1fec3edc8ab0fb54cae87d8fb705da453a994c041008e11ac21d532580860114384920ca3e3097c8f8500182560f0c800531b8c221c9c44552f1856e0aba949c6990d7149ce3af927325e1210645588408f271e4c40844a5894a1bda482c043008a241291fc2e50ded486612f837706a53ef616582a29f47010c0228e069cd7010c022920c91070bc444188ab0ff5383e10e90e49c0f0d041834dfd8cb61af26fbd26f102d1b5e90c86d69bdf1a44390821d25260aca3efc8d10fbd37862d98e689bb308c46f14a19943201c26b6c071143202d26b1c69b0ef52dbe02180471f463eec2e88fbc95371a6c47bc46b0d6d222e34c85e4907f1ca427087468dd716a437546ef911622e441f46eb8e0e186c2e246578cae010402280470dd61bbc3a986630cc22a6c35a829d0872148447b8b6f122924161a0830c91ef19c43aa8b6f11ee48244824b6f808201145b74caf9156220a5b7cdfd1b9609dc67f4a9b8cae0104023866108691e66458879900e1211e4238070932701c498d81f6924b220445c88c68dc7054c04846578dde1bac49289930cae1af454d87550ea61b8c36d82cf2622487c3a584e709d632ba4eace6b09b51ede45e87b6932f13ac04849938ce218442f685a500a601644c98745132e2dbc4ea48ad918a22b436b4b6f9c9e390c2218d2c93ab1bb402a80590dc613144ea8e5b0932390a4cbc0551ae9264e02a87550ea61b8c36d874b132635d44cb83191c29265e02b8de69327132c4d78997133e2624346854b1ac613844c9847907862dba6b1c9af1332356e2919208927b35d418c8de6924b1bac54d846f0dc61b6c492874b0d6a24f490f479b8f3601c249ece5b1bfa1bb4371805500a6015c02c8d751a5a379c72184c50552126449e4d579a0a0464692c8530f5b22fc3d647a18f4248fc1624d1986da2a62687ca7d06da2a82682c3e509b928664e0879690ab215445889318f8e0732492c46f0e8a1ad4313932909d6163c2709325247201540298d0f124a356c6b68d051ac60aa42248930924b014c4928d1914323492492cd0f1aae286470789251bed286624d8a189aaf37bc4928e0694331d543a989d51446152c50c4d0f80ae014c02a8d0f1aae37646f0849b08922752994d32900a6015c02a8e151bfa35d46968de7124b0c641548924a6531d543a9809109ce32be2b08e670ea632bc62cd3290a6214cc29a8c58a6534ca4634854519614ca62a3854b18a932be3aa8753195e32fc654cc5b0aa232a2657c7550ea64c9c29cccaf0a72318a993c53b0a7e314a992c4eb264711cc048531d91722002457c8b9115e1b5a3fbc8c50fed4a0e45888549cd7215445887c69c6b4bdc40b4b6f8e3e127494185d2908b21144e0c8bf0f4126f60af80f501211bae3778a9b0cae1ae435b86eb008a011c7358dcb0b6638d24bbc36f06da23b2375c0f90db61b8c3a4825326461d4c37586570eae0244923802500b217941a082cb071e26f45b789c1149e25dc4cf890d03ea0db41bd90f296df39ac6f385d11c851bbe54d86eb0dc6195c36d93250dde186c35c86b70b8a1d242e3825301f2011c0488025137b094c1a082cb04151bbe54d86570dde26f412986270d712a6e37186570db6189435b8a7b87fa1d1a4dec6ef14f61d5c71482cf137929ee37793250cc6195c3ab86bd1c5226f4079829f068229ec54d8b6e94f70db453d49bd868226f490f89bb06da25ba4dec9bd06da25ca484c0f701211bbe99286e30db61d2431386251c5224241b686ee9213195c3ab89bd13764c7499380908ddf1bbc33186db14f6)) (q (ReplayFast.packedGroup 6 0x6742c352c7895213d22c1c78f0b054b162948516a57f17447b252b39e3e069477d52a9847e4992945c24d042549ee12a862ca4f31014283527185920b1c048526d821a04ba934c7970fe20b1292ac4830a2d48d6383862ca427133439a51e184be0d6a8e7c2550c61473607580cca357096c4404fbda24217448d54f8f874e0f4a6b6c0391ad93a9e3aa930a854b1a5c1524def86fa47824cbc25d1d4d032602980c8911b16a4446490b86f24c12468c69524e123163aa91ce917f0e0c48545c58b52171245ec5a71bdd22e638f92dc86c31d4c1b048b78d2a49b2458c059239922ae1bd92129153169c4cb48a18cf63ef244fc67b26652276345928a82630154098489b86ee49ea44ac17f1f1d224e2519254910f0e4491a45b58b4a16d22e9c5a70ba507e601e81f883f700f40fd41f7807a07da1dac03f07690ede01f83b6816700e405940af807202ba058c039016102d601c80b4825b0134096411b8076046a110c04f0441088e0278222843f013c10f411d807604721dcc03f0771046601d8118878f01441e343c580a20f122eac5a70ba921fe462887e90f7234444347fd91a21ff2416c8a110591f3e45087ce8f4b22843d248499142212241bc8a1106d1e1e4588786906b22c4449482b916220aa3eac8b10fa91eee45887ba8f5f22c43d74827916220d2402c82710091f7641387dc90a321ec42847c190f61f02440c8ab113921c645588a890df22e445b47f991721fe2434c8b911012096412886e905f2094417485b904a216a425c825109520e64128838907721c444a482390e2208a3f8c8710fe11f5e43887d68fa321c43e84785917e1e12414c8bf10d1207645f88288fa722fc40e4409917a10223c1c8bd0f051e7e45e87d28c93227c324479d91361922204c83b081101c63cf80708f2f1e7403847958f2e01c23c4c79500e1005e3c480168f0f1e1c00b47858f0a005a92fc1ed0b71217e462885f0a1916de2d285b68b7316942dc498780b2261a3f2c5ad0fc9496e02a9278a49f1d4c9984d638ea6358a482c709120948f602992d8911716ac44552058d024b128edc679265147563a992bea22b1d4c96350e38ea64aa22edc2470bb543861229266a00316a49594ff7808649a27cfc05924bd13b602a84ec82171d540854f898eae496a7bec245249d3c86125923c8453015c114422d80ae08b21e9c05907a50f5e02c83d687a301641e843cf80b20f3a1eac05907a91df63a9877c8ef71d4c3bd477f8ea61dfa3bcc7530ef11e063a987808457015c115420d808a083228dc7550a3514663aa851886d31d5c1b4451f8eaa147a28bc7550a2d14763aa851c83d716bc0f543b18b5a0ec2067c053019d17ae2d585ea82670154099413780aa04da09ac0550269033602980cc8197014c065412580860492097c055025d171e2d485c68b9716a42e545e98b5617a22f3c5ab0bcd17962d585e48bc716ac2f1420b808a082a109c0450425083e022820e8423011410843bf808e0efa1b1c75706c517262d485c88b9b16a42e64447808a111a76dc75525c1089e02b82269d53011c8ed4ea786de05ac91191d89d3f09e413a8ea49d1b13347b647838f06005a064c0c9014602943334e73a0ae423c0ce8f369c1f4494351911e9aaf3ddc0ce907e96df45248a087332259293632f826d04d61bdc522c485090e00d24edd0ad22ee16048bd49bf8cbe26fa4e4c147007e355a4dfc65d01564a724cbc68d0ba9210e349844d0ee24754421498787560f4248ac6dd0dca1d1a485c6950aae031c90e926b056923a6383861b0e8d233e33981f5050122362d7865f041e0a723a8cf590552446a2e2c707240a17123a7c74f0db21d42408c7410e7e058a400c6eb0b451f961f983f907611bae27489968baf05540a9874a888f01e4012820e85ef41347f781af1e3108968eb887c806f010c0228e07006d01ce2d386910e42242a01bc6570bae011c37582f7006e4cc4039891b12de25644be86710e02097c15c40738cae00dc99885d705ee011c375870300e619d411289431376291412d82b986fe0ae2112c6570bae0bdc01b807303ea4cc4112892912a20e043f242258cae4cc4112837d07122722112c04503ea43f2039c041008a23a42eb880106fa233a01bc6570bae0bdc02386eb00e600740408375006e089498d8811123625bc4ac89750ce2097c16c8353043a1c84348844712b920460398081003a195c2eb82f7006e089498d8375008e1bac44686751022250c4dd8a3504b647c410e87210d22111c4ed4811926a195c2eb82f7006e22340fa801d0cea1c0c0398081044a0dd4020804704b624548f8881111a2230499787650cb2148421c491583ea4c6c0228e0f137d23a67de88e8921708742ea48df843a4002467c041008a3ef447a42f7808201147de897712b20dc447a40378bae233c01b895485731a5493940378cea0dd402386eb006e1cc438189811336237c491825f05ae47c42d281f51022234443e87d90fea16dc2dc828105e20bdc12083e70572051493248cf808201144468fbd11d922361ba88018bae01040228fbd0e06011c37588e911ea241c8f886710f25175e992807301020074112931b008a010499980470dd6175c9988801111a233c1b8891b12fa25d41c2821d21c609ec75348cf80860114474891511da242c1c2821d21c6) (q (ReplayFast.packedGroup 6 0x52a60f1820ea94f165427754a584a200bc08483052947170410754a18b8618ca3e8c06d00d201bc0fb87d10f661e9ca4fc11b001602baa4ec4b10265526e3e687a3016952663e887a6a92f1e8c0575495a8920462a49c5c3077d52460808118a91f12e41e7548d8f5a0462a45c7d10f6552261d38f8f0c1a0efaa43c09d01ce032aa42c76b290747dc1a95481853e0a84a3fc24d041d4a6e94d875ca8fb0c2c187824f04194f6e291853527b5474e02391d2a8f714b48f35479991a148c641547790de1cdaa3ac6350ed5425606b80d5212951ce07180d91e193e6601d803f007a3e62a38c3e91c9551be71c8ddd0ba23952a36c52b0ac951ae23c8c889f1f0fbc7c7546990de2352a33c1dd03ed5196148820ca8c7011c0208434a8c30df412f92210f7e0d5a900c76f2402161a03ac52b00e9517e41387eea8bb087445f545b8dc24abaa2cc1510269515e0fa8f24a8ab03a406647b982361eb43dc5453835e3c4a179c7f905e5514611e92d6a89f1bec3b0544d8716512e1b183650dd2196c3bd54498f4a1ec2a23c7110ed9511663c84cd1945510e0868132a8830b54190543f84b64f3aa1ec76f0eda18d4361875ca8770c9c0958320a873196c1b454378e22206a940c695250150d60f685b6a86707d438285b6a8630e1c43c542fa3ea480aa16c3890ed950a61c49428a8570db48f854298d2a1dbaa13c5ed0b6d509638988aea8470df412f9202a8430df412f886725f6480aa0fc63b0ec9507606d80b4a83705ac1ac541983ea0bc2a0bc209061d505616d8a4d1f114ff6202869708a14f9e2d883b6a6fb087494a46498f22192203ac07519094ce6385933890371d743c6876c80eb01d45ed881b070e1c74290937ca77b0db49d753b5808a010c183537da77a4f6a992ca4d255d01d65ed881b26fa01d49e39325070e1c7429082db278e4f6c3b6816511a64abc3c5826727ce1d7203ad37d17b601d437c93fd140a281c16d834127be0c2c63c8123025604d481f407590364df45ed8075264b0e1c38e852127b61db48cb91831712235c469837124de1e2c5948abb0eba1a54902863b056e0e4c158819d21b901d638e852105b61c241a0932506160c240c5818507424abc126826705a201d49ef93b50a0d504e27093f8a82319f4a06c70b24154dd63839374a7c31c0c33a93e0903732945ed940d0a42206aa07c36d171150369be928787161df43bf86e9250d502e392877ca813027401a54078182082415154058cea1d7240dcc4d1652307c202816b1035500e1c593ef0efd500606388bca7ff1c9c2f553fd8e062e229fdc72727e14fe639493f0a7ef0f741e353f58d2648729bec52d26f94fce39293f0a7830b649e053f18e120d043a553ef8cb63e229f6c14f025d4fae16d92aea6fb4df42b353e98412171a9f3c67515754f969508072a7c71cbc2f252f98e42087403992f9063d4f861b88764a7bf1d5c394870906820b6c526830b030a4aba98bc463262e13629eec2db06c54f6e278876ca3571a5c8d553d984da0d929ebc69725614f562f685e4a7a70de416c816b06b6191c97553d184ba0dbc97953cf818e1a5c15853cd8336067c80f53cb903e1ebc08d53c9826e13b40878362a78f1bec651537da6fa32129e2c2d925294efe047808b09ed4ee610e911aa6fb14845ed937d16524ee4647537da77e2ca45ed8c1f0706158c396877b0cb60d9499e937d18994efe9df8c84a7870c6439c481b9136206c28553c185aa2dc29dfc38b0a422f6c6478c1f16524ee60b593b8a77b05ac60f52078e12481a9ddc665053d4ee644d881910ca4ede9d58c4ca76b11e463c53b3880a031c34b844ca7630b641aa53afa4460d529d6c15502694eae20292eaa753092411552e78db21b84943877a82f305e40bb835f25cd4e9e13591e8a74b0824952503585b60c2a7b5d03503463daa9d1c151025d4e863d68794a73f08249cec67f0b994e6e04284f6a7330e2c9c153978cfa0efa9cac40d23cd4e4e0ba938ca723132c1938738a71f099c8f4538d881a14ac28e538b85b61bda423c84708c54e26469878b0eb94e1e33887010eb94e1605180cea707099c7c453758e4e4dd29c0c72b0d3a1de28f3c681018210da283d1e70a0e18e431f875d0f1a1da29bfc3410e9121ce43a88730f16475c8f253758c1a4dd29bec0c71eb14dd62f185e90c9640068009374a6f71e343af537983c6082a9bbc17506cd4dd693381df0b8d4dce16b836d26d94dc61d383cea6df160c465536d8ebe4bb41aa536b8802178a9b4c69d0e5617ac2f1824b0c654d9e27486170e8d4d960cd9024a6c704bc01480ce81f7061c07d53618496499a9afc8cb0eb94d760f39266a6b70ed44178070a6b30fcc1fa8746a6af0d043a75355a1aa431424c8ff48b8b18842e2535383aa168a9a8c67d077a482a9a7c32706114d363c588b4a69704349a4c153025d4d1e0b084f6a68b076490f534384ae18b29a0c267255d4cfe20284791112223c956930110a2143422881af0941127624e884d10c14cf605080ce8fe3437c86a873321490b0e3cb87f105854ce61048308a58b19649625337a04a12648c95335903a0ed2999c52d0b454cc629584308f6f04b43db8788a46b1ca404584e70e9e48d43a5532f8a4e4ca62068516a617028491e53058142032a970c7250ef14b7607680cca5b3) (ReplayFast.packedGroup 6 0x17ec6684ccd8be217d46664d9f8b66367aabec0e124d155ee37286f10b5616b41e884c4aaf339a472c87331c25391e72385810afe3942723ce470afa3912abbc5a90b5e094410755758a6211e428455738b5216b41df488d80fa021c07980f9111920ee41d8796aae316ac2d684a907a555be72c8e4d0b0236b2ab5c3191aa155a66e38d4905da3842ab1c3fd299e11d2a6fc3f7077d53762d485ab00f601e4316549d80825272701cdb50b66380aa4ec65d008e10e253dc6e50dba0ffc53d53598dca1b749ac53e987e61d1a62ac55718a94b46127820e99531d9c62c8ca8a59b366c6c982ed1a6535ae71e8e53093235aa930c5a90b563c86046808b0c5930c61ff86b5184f03e423a4c2582e605bc01a4a418d0e1c443b54a0d8e164fa24b8c5470a6a309a471cc250a7630c2004c04d00123bea2f0d26109ad177619c92d109b10b960f382e4896f19fc905431182aa527202ec3f309e5002625b80511eca17742588f6d141a00247b08ea914ae1c2c2df89711eed00265208ee1141a01447b285dd09623db425c8f75091e12dc0278f3711c600244b1805d0bc216c41888f290b660bb47bb8f490e82537202ec0550aee15d478f8f6902a203dc0489247048a3d241768f2880130024003805d00be0b9ca6f811a948328340288f650bba12c47b684b7009e3cdc7fb830506061c243858f291e92295c7b08a411eee092c9664a418e6616cc5204a57874e0efa506c0511eca17742588f6d09723dd4247804f1e6e0f2c1fa83f107de48ac7bb8f691ec23ca42ba85b30bc3002402e805f09ae0edc2efc82d10ad17762ee808d026917762ee8f6d00a23d940278f371e423ddc2ef813302a63d243a785e08bbf12dc0288f65006200bc1e985df12e21c2c1df8f61141a27e439985b31e920c047944971809e3cdca6e8f490bc31ccc50645df80a23d940278f370bbe1b643848ea90e0e55747b095691e5117760288f65009e3cdc7908f77096e05541f9813309e604143848ea90e861c1c7708f611e920c4479482ed0b6625c225bc04f1e6e01447b28d2d1a5612dc0aa84b107e604cc01894eb0bc20f4a25ed4eb025d12de0278f3700a23d946968d2b2ad612dc25e86f729d6079c2ee8229011604ba2eec0511eca12e47ba8d2b1a5a12f4a758f6d009e3cdc2ee956327023ddc52b873326923d2252bca570aae277aab5c04f1e6e01447b2956b0bc234ac696956da9d604daab5c04f1e6e01447b28f8f1ec248ac7908f290b963ddcab4c5b313f1559e1d683d6aacb092411455638bba17843a34ff7829e3fdaab0c1df0415557e12382550bd15576107831104a217929d3c2e1274d556e2f593610bc555662e682512415555e33e83bb0b99555634082a0aa1b1bf4a8655378e4a54da87cc0f701f20e7275cceb921f209dc898555381e203e421a555182ea14ac1b3554f81d24c12aa6c6b30d5e199a461c6f511852316332826b04da2312aa5c38b23a9552635f83950e9d551e90f80910c4e1d3aaa2c12f0981550e16586b8aa831c743b554fba9f622caa9fc72f26b9509e35f81ed284d54f633885f1269d141e38d84790a0d54ee9bd87688a0f148c28346c1a6221afe360864b0d7d23de33c88f6aa73169c45c52758eba49d493c553787161deaa9ac75d269a1cd296cc457080a1a2433685230eba232446088cb10824b0c3c7844d25b2142aa99c8650cda4d7aa98c55f0f0154be0a98134aa5b21ec460552b919221c435248c38a3e104c46149318f3224c2a94c4530bda1a92a93c5fb0e69042e2ac810a8fdb156499742c181ba0b0405789c10fd9549616f8109061d548e39b886f114d548630586990d6d547e34d90e2aa3b51a43b5551b8ab61de2426c2510425127e36486c30d8e1be498e884d0642127c19384cb0e95546612e8352aa2f17b4a8ac2b70d4d4a5e34387110bf64a5c3b55513876610e29a7c8d711aa32bc43785b70e6e07b49a755118dd20c22a7fd4ff11ad543e104867f053521fe43f88a4a8ef51dc46a550b8bf616dca858736aa1b17ec2da4aeb8df61c0c575550b90fe22d2a84c6a50af61cd2a1accaf2869541e8eb876aaa0b0b7c090830aaa07048c93855018bde16d2a7fc8710d4d53f613393a4a9f7475c3b454f98e060db43af525f8766497aa7bc175282b120c9c653e98cfe4fa29aec75728294a5e94b86a4900b01cc10e8891100a0c9230cc61926ba17aaa78d4f124b553d655a8523156553ce3138037012153c608781110e7f1cfc39d86f6a9df0bb40fb54ed826653ae088810f0ded4ffe07f811a8877192c32c8434886718b49ff8632885f10ec3288432883f10bc20f8666a9d30b8413592aea9cf046ca72c33329c7203c3d954e187b60e8c08c94dfa9860ed2a6ec15304920d2a40ec6530cca10da1dcc9c1103a02bc1dc82710b62084aa6dc2ff0249536633b862ea9af1c2c2e654d58d3a1e02a69c581238520be1da87a9905e1ea2a68c631011613d2a67c08509e93ef67de91c4a99b03cc23a54cb8a564e52a64c3f507a9531e3258659086d531655e84cd1561530e41787b4a983057c27a54bf8d46472aa5ec08f010e11d2a5dc7450c614a6e336929aa9730f843cc54b78256516481b54b58ca2199414d54b3867a0e5a214c4190852199aa58c23b007a013409f92d6a95f16ec1df54ad82261bdaa55c0ff0231)))) (q (q (ReplayFast.packedGroup 6 0x5972a51c2512945578e0af95e28177103c05d55ab829e5792a50c251294154e612b9602a8cf08c4a33488d8c9a2232a86c66b2a19548632695aaa9b70564a6d548f8d1e54e2a39c6772a4151961f8948ea7eb0934a32509581b2425252bc0e528e522a62ab93f48e331c6445448938752224a004c04b00110fbe1f78a56ad4f0fe4ab954d58e5653529cfc70b273d5a961f889868caf193c32b50e183be43827cfc3ef1f3d3df60228f7ca4230dec90892f4ad4709741bd8352ad431cacaad4f458346069c7a25389a7125502b2dc2df2cb54a8e953930725455a7e9bd9540a4d749ac9e75309818216a42068ea70872199c0b7817307764c22b4ec1651d4d4ece2a693b28ec34bec4668760ad371c9488a56998c3a4d42b4ac70b04124a94aab826904ca00d416f8121061d5a4e206852b0a3522e645c8675156922e63368c8f2d26324c34d88b91832501e133836187160d8245cc8b9102e19c4645866d191e0b2c334863b280e4bcc5ea48b98cda323c3388c8b0cd20b2cb498c930d361ae43058c8d188e17b435e84530c6e18d442092f7117231d4a8f855f0a5e31fc9d98b22ad2719b464782cb0ce2322c33496931832501cb4a9697290a1c745ea569786fe2c8ab4ac2d917a9501e1b6940717055a4e3368c8f2d230b2c90254858c6a18eca42568f818e1a5c1c485570ee2235c9378841056a191c228568d880213dab45c07319194c4e1299312ad130934105568787fe1ad4b42c2550c65595e2bd9656ad07587c1df568187fa13cab3fc3f107a959f69888630acf71ccc19c5679809a05043cc540d8416503410641f983ba07e2b3bc7070b8d59d6358829305a11ea60378067016a1ea41db567381da4c12b38c5c3041d59be0808147023159b60a68798acd73df4ab0870b26a159a60a6873309b94da69b48628accf009c1df566582be03dc8e9521b84aa486ab31c0a9014e199ab30c1ab1dd9597e07c82550d6a0b42b2ec6b5239d596e16e8034acb303cc0cc417782ee00d2484c15112114c6616c832526320d4ab2bc3e30bbf177c1da56558e5a358a9c5c757271549269a092492ca705c40b6929c819303ac0645651a5321aa2b27c6df0dce1d2ab26c5ad0b561bc437284bf2c970fc41e85649849e0a62a67c089299d591e34582b0ac8b1a7458c56438a3614742418568ac830b6c903563f8c221d3ab1ec1ff03d558ee9cb8436ac6f58dc0e255018cd65402b1cc4830abe145ab1bc7c111b158ce22b9632ac6b031c1c48f52ac67031c7b456318cf2095435a91d3086158be33694f8aa771beca9d40bb817609a4055562d84be22aaa55c13b295558ae25c8132ac534b5c42b84daac4f038c49856258cee171ab11c5b318ed52b608a94acac43025406980b0ac3f19f42e3428f851e199ab0ec03f07c64b5ab0dc3f30121586639e87430211585e0288930ac1300c4b045615812e57d2b09d4b92c231e8c058560f943257d2b06c2ed0675582e3d9880f067557660af84f685471004aec42998532194c151560989620f3ab03c031292557660af95d8ac0b00bc933548d89b2523442945df8bbe135ab01c1610e8a0d2ab00c3f507a157fe1fd83beabfb082c25b820eabf705843a2840109e557e61fa83ce93ab27540e655f787f213baafac0df016157ce04b80b0abe30f741e255ef84ae0242af6c0e9019557ae30d86770d7157a61f983ceabcf1f140e655e5820a04caaf1c3fd0b3613d2a5cc05129710c0600d80230121008600c802101210be618082f90ded527e4e0949ea9c7538c08e535b80a20e8c9ad55e1824a0bec18186f6abb712b4aed55df807607343e287c70f5a1e640038118a9270feca495561848a55823cdc03b0f35577604a80aeabb70554a2155d9808203bc04855d78df61d7aa4cc10129c102ce059949928cd0a2608082ed023509fe13f863b051152861fd94a0abab05542568132aba71e5c4078332aba3013c1f085d10f2e1f5c11155cf8116023cae6c3bf00620492ae5c033005e0efc04681249a4b051c08c8d2509ad5726086925aab8f0f541eb8089005a032a90bc089242d571611881dd03f520de12b824f0b8d000e41b92d700060f12ae1c4750cf210e29b8c3ef26e1486e07c921aab8308a4adfc02b019556f601f83e525ad56ee69b85d11a8156e624c8d6eab6f430c11455b59caa15dc73155b381424a72ad8cd890b02361aad5c65f2b5556be2c08e0aab5b565c6da8dff05de34eaad5c2a128fe0a7aad4cd33028e3692ad3c5f51929565606f80b4974f0bac0a2811a974b16a42d58ba397462e9c2fa8ba49bb356546ec8dc6802300440fb55a585de519aad1c14b02863512ad0c04500820a82acfd2d70e66203419d559d812e02baa3fc5a90b5e51faacdc15b09ed2ec607280d71a352eb65d88bacab330bbc5c25597ab2e34f41748d34ab2f0bac1768db6ab2b08f411b8db09b7700fc01e8dba932707744c9558fab1e1e52ac9c0db01c633d2ac8c7990f2a1e8ca4fc7ad293d563e3d6811cab1b1ec408d558b85fe3332ac4ce4b0b023952ac3d5871bf208cc6f15587848208dc6e6557187e655c2ac2ce491b4a369c2ba8da29c93561472285771c9156162c085791ca5560e6a285811a8556066a084991a5d55fe08089c8a52f19ac94b4cd1993217bc64f4bb18bde2ec2666c5a90b5e4b42665cccd1996) (q (ReplayFast.packedGroup 6 0x1cbc99257af8d2a1daabd6d0d5206e066c83a4c558aaa3152bd5c6870cda4deaa83d5071181483e9079278a3e347c42ab854f18b547c665f854d18d11d863b091f0af533d440d590acaf4f2b3c2a78ac6af4b025406980aeaf470fe427b57a18986130424283d0af3f03040ca579dacc605eabcdc17527b95e66206852b2c715e5e396855f0ef95e5686a97939eda068c81b57918abe438abc7c0c71ea15e3630586baa8c7020c023804100fa570ca31578b9eaa40840d190b2a4930b6c1339249254a07f4951570dae1a556abc4d73708715e1e15b978583da0a62bc1c69d0bc55e0692b84c6aeff011c02285ccaefb06cc190577b8532063c183577989164e32bbbc1df05395dd62068436aee7056409254258b4e5092b96c4372e5a10e2955d2ab2ee3197437b576f87da58a2bb6c7290e120b6c52693eaa5570b7495555598e0e5562bb5c3eb0f3140ae2f7902aaed3203c3d3576787ca58a2568cad10bde2b52bb2c7270bc50ace027804b05655d8e37086e90e995d8633e9676aebf06bc7b747d58faa088abaec69711015d6e02b80590bd5231634288c4aeb3087444e4845908a11822eac6850bea1c4c2ea57458bea1c4c39b523f8b4e5d12209c031006648fa208c4130822596c01a81fd06115d5e3859698aeab19cc65787db2eaa0a141d980ad085d5d5633985b4aea704841835751818220748f6541789061bda41bc70b273e28341049417267220dc1fd8299017a494aba7c64706ad544e2019512ae9b0efc217574b811a022c31957498cd617ec352487faa1a21fc35257478c8622bab7dc5e52df617aaba2c71f115d5d0e15792910ba95d0640b93d5a4de21c415786a7042a4f52ad0c52d01825ce4ad056d385ba5b4ab9fc69d0e561792b9ec10702495cee6fb93ce90c3218443388af25f619141ad533f87864cfca47573983a2048c7c955a18d02196ca6395552b42080c2364f1da1b63c740de8ff2ada70994b6957378ca219941505735a90e0652b80d70102f55cce022804105315cc60bd810703315cbe10a85e4ae2b596cb8a572d88ce0efab95c03102f55ca6a56817aa82f1c2ca0b52418cf24902b93d097208606cc7f0572583fa0a82b91c18305fe0a62b30cfed037a3c5a850cf111fca06f48554f4d9e323fbc0de90d69e8b3d14b30901a9e8b069c0d18f4c9dd73bac7a2501184060c1a7a2d0a11fc606f47874eeb9e8a40440d58eea9f2714b476cc0c103313a267bc8f93037a3b62737ce9b1cde06f474451ff83563ba2462c5f50d4d230e46288c3255d10b638591fe883b10742168666ae4321c4354550b8cd6542ab8fc87f0d4d5c76325971b8cb210c2b8cc3f9077d5c5e34586a6ae2b080418450a98c1a406639385e49e973d2c85481a3203147fe33e920b23fe171ab89c07110961182b88c1992e1f056c092570d80b20f3401a536b89e601749b5570b88a610bab84c87b11455c1e2fa8cd4815302a404f8436875f0ebc24657058cde0a12b81c42f086e011c95352b58d1e0f0c99f92b4ae0300b424656ff918a230c1b451ff840247faaacc5cd2ab2082ab7ed2f7256950d62fd86fd0cd653fc52082b711ae50d414d56fb87ea18cab7cc2cb0cf61af2b7bc25f05b20874b7ac31f055e5bce9378802ade343f413d8ebcaa231b64a8845b7995e21c42db82750d4d5bbe2f686a6addb3d24a978efaadd74cf406780a381464abab74c19d1ea15b9ea978135029e0c2ab72c25b0c9105e6206867902f15b8e320876aadc31c4438e8bdcadbf19c438085b6a5571bd416f92ab0a3d5b7629496dbadb2309428c851b0916104c01a56d98912104428b56d7881a03043408438adab00d402c96a0875b00cc1d696a0ada707f40f556d185b64d02914c46b01822074217925f254911b62369228ad9f04840c956cdad9a1bd428b56cba9fe290415e82bf11ae5b2c937804f00960ad2b66c51b0a2e1b7c244830903fa3092979c75f25da4bcab65ca4111ae32bca8688d510de53fc2fd87112d8e1cd40a695bd101a4912324c4050c924f3ab64c67b04ce0a6ab63c5fb28ef51dc52056c584ae18caa7fc6870cd629042fd94fead871c943bd56c18be201ca861c2670cf6430ab5fc75f0f1a50c2b5ec52926ed5aee8f9878d285158de34a8557018e58dc3b847ed89061fb2a40c68129015ae6345869519495ade32586d90ef5548ea9186a6ad6b0e14b4f946914815ace1b8825b057647cc46796b18fba23329bdd37b0ed54c8e2389322ad5f53e4976942aad5b17bc03956ab99061014625551985ae0daca8c56a985962ca2ad3c5fb2b4d5a7e19587170e6d59f612a967cabbf050caef45dd829a1772a79c62529e54c963ab932482f31d5c0bc53898cda4e22b3dc66d2d3d177e1f285dea91b051ca46535b87b64d6a059c2310165574611b95d0abc30564af0400380a2000aa73c14529cd18663748618a67f153499f4a4d8eae2932908c71d242154ee0a6967a92e31c44a9d48e392e2238aa68c40129a120163908804a5b3150496c5235811a48d2b51c2d92d455a8634e96a0aa831a1caa0567584aa59d2b35c0452cd559a61f6966892130154484564984a65922144c1450511569611895a4a93b1934a4e567182860462a77c23b29dd52ee12b94baa9130feca4440758a5e01d2b2ec54328614d9e3939366ac070944b3855e587fe) (ReplayFast.packedGroup 6 0x2904469878b29f261c40ea88d710e21a1c53988ff11fa2404559847b02ca06540c9812110da21ac55b486d8df65fec52088d510de235c657871729fe5b1c94b950d2a4e0394197832d2b7a21b4292447b86f6290446991f511aa1c5c16c835b0c8a098c13088af156623ec47f87ed0a4a11ec558486bae2a02e4a94842c88fb0dec52088d510de235c657871705b2169437e94ff2d8e4a5ca869527115e0394197832d07ca11e42f0447b90d611f423d8786ad3b1a04a1a543b83ee16e2249c2d9300258b446b849311a950be39a931130994b7e193833d067e61023fec0c702563bba280c16b2c59124e457850530d9042e24987fd0216124ca17850113e627bc55a985f06da5a545c145018e2e0b6437d81d525be2354469886f23ea50ec1658500a877508c531542f82160dec16c825d25be50bc469410b89260dec38b810b191e617cc38836d156a2e0cc3c8a0d11ae17b43058b2325ee5a2a085c10b0ffb2814503985f30e20db455d96951711042e0ea87170df661c43fe810b11aa0b2c437850187420c9cc22410b8ffa235498e81d506f61d9c38b82d9069a2acc085983f28762ac2249c71705b261c42498501191e22e455a8c8b0df60b2c2d291ed04b22c8c34a98012c5a235c46a98731101140627c837b0e2e5a742d286fd0a0219c4c198c4d1652235c202986c8a03169416c867125be235c46a88d3195e22bc3c593870a421404b16922914c54b7e2a792dead3b325c55b852d08d60304a6396f8892761c4c3a8493191e31fc4f989ef156a0b2c33d840d0a5647b4591865b2d3a58b2249c1d50dfa16941a6837b0ece1c5c16c87fd11aa234c98e886f115e1e2c9c3852510d64a0cc1f832706421ce439b814109260fb426b47fd83aa1d9c1a696e30ff961e63b58693188d61de12f986d08064a423fec37b0e2e1dac96f88a90c8214bc3fe8739099616742948c44b0eb0d34c388767192e322c55b81d52fcf0e34bf358738a0a22bac38c36f30bd540e5068209273e17b41fd8737064e0c1ca81863cb0df196421c586d8d2a097c440569f8dfe5a7ac35c25d0cde2202a93c6fd2a4d61a637e85b6b0cf13ccb8dc67908d610041fc971b11ed483ea42854b241d619619f983eb0c70cfc99158618a42168ac2fc7170df64bd2c19cc85189a5216349854b0ee1154634985510ee14bd616c837b290a1d7c97a9832adc70c9cc1f410b8ab20dec16c87670e2e14a4085859d307e059426583270e7222d445991f523ae5b8ac2ec6510cb21ae2c2dc087010a0d2ac2cc1d50735615e0ea839cb0ab1674b40859eb0a70a2c1498666a02305f48088090b0a30754c27c38d07395b8eb71835ab083610439b584d8bda1afac25c1d50741612692e83a0b08f041cb8758458e6e17b4c21c46b0d7d61062f693230d7d0f2e309872f0d320f2c2f1577d8a5a11ac2cf47fd86f60b6445a88b323ea475c3fe835b2efa4b7ac1fc38d07355c56206867d017e5c54218833d077a494ab16c6952c5950fe15d943eb07b02e42078436b07319f4953983900695c5638595050cfa10dc21880b907765c5401a583b818e155c7ab5839877610c2bc2c8c9253632bc15b97852dbd60de24197e2b06b031c9fe544186565102bded7bd2f2160cea42937aa5eb2304320921525e960c612f9506b05f096c15d8282b05b1a64397860b0bc560ae2a7942cafdb1a64bf6860b0e5e4974445582984ea4f3ac13c19b211d60960ba9823881a14acb21580b8046602a456c69b1159608616591ed0cb622b2c0cc10f026d605633c82cb115a6062a83d50706a55dee1b793d12a0f4bb43b251fda96e40dc1659814915b19ec16586b92df20ffc060846f300a22848fe83a08c7b0824bbd4637915a18dc31e95070eb921fe2fd887ea4ef49dc984581f8d0e59eac0ec12b30355cbe34e872b2e5d606e81b9779826e13b4bbc45b78bf616dac0cc6b9059614ac06091ed2dae22841329602a8c719e4a3158178a565e7ac0ad52f0741604e063903702623db2c08c0c7089d6036325980cb01f19b43ae580da98e10e41fb8474b01701dc092580984a6494ac03c08505a1601619f833d2622024423786bcb0070dc4bc742f385e6231ac00c3852f5d4a461bd82d90a2e1474297816525221db2b7ec3771681213eb7e884eafff0e1c5dd541fa3ea1e2ca0f83529c6b226c71a8072affb0dc49bd545d84b65172bf6c6772fd95fee34393889e5b08740638f2caff30594a0a57f78abe5f8a948d1f706b5480e94882b48daf08742ea46438c8e190c36b9202915b22b445788d3118e51d2bfac37905b205ac43052c98e224b22bf9c5ab0c5239a2bf8c3890ed55fbe15d86a6ae8f05aca118861102a5d1c28657ed8c161ae2bf5c8632ebb1014bae57e98ac61df2bf3c2cb07395f9632d829eafc714ac99457e18cee482aa3ad4750eb95f7e1dd83b0afbb1a4c2ab8768afb719ec14f57d982ca4e32bebd309059649da15cc36f04ba19d415c57d5a4be2282be9c5212f815f4629596d68ec30db43b057cf8cd62202be6c10129cd5f2e1b78ac6af93064c0cc809f02f55f1e1be96aeaf8b05ec0c857c3a90e0642be0d6390cb25e42bdfd17b230a1ccc8a757bd8cb25ed2bddc55f2a3d5ee639686f6a93b16b42d78edb293a3092bdbc52f10355ed6241855f0a3d5ece0228043061d54c63969530af63))) (q (ReplayFast.packedGroup 6 0x547abf9c38b1f12196c3c057db8dc21b7c0ba92af0cca147abebc52d01821a0491057d58d36546abdbc51f267a3dda962c6df0db2156c962951aaf3b23048eb978d87021db2a96c7130cda17d4a9a45d58cda1754a96875caf0f0e2c97357838f9e2082ad3cc97194617c464e4cd1ab4e334241dd7f50a191716383869b0e4a1712304c83b0c115e060d48f70aef71a1c2aa871b0ed15ca61f983d28d5719b42fd96df2f0e1aaaaf5c2cb23d94d7e16597daa5ff1c0c96c45c58cee186caf588e90b8a1adc97f8748a53f598cb9444f189e24a7c9ed876f10ca1b0c31a935eae9302840bd52c18aae4b02b9dd4871ea157be1ff95eeae2b3dd40d1903eadc7148c9c356d7848e079493356c7908211424c9c23113255aa609a812f0e5253aab4ec2e306d1595e0b293eaac6311e42a29278924b5b7c4929386aa1f19e4a87553d81fe1e6aa9dc5a92fe549063aa9240a8c7090ca9d45078a6a141a130c67704c1154638d8550a3b7476ca3154bb880252eaa7fc7012a794d3e37e934ea8670cf4a7f48838ce650cc0fa8882ac5b19e435c561f8be2335a65bc3a10d7a0cf4c314c6d98da151465b552984be5ceca15551f83aa14b406086811f260654083979caa2f1cacbc1522188d610dc21794c7081657fc47b47bf91361efc910550f88d61af2a84c6790d6e58c435e550384be5cec3224ea783aa11ac75398670b4553fe1288306a8eb609c801539b85a20e829cad0e12c3d4d4e2ad97e2a6131a6cb7c5291849a0e8293bc46b24b314b49a9521986f20d6a901c2d906f2066c1ad5001859647b432d98149d4f073cc324e57ae661d542959276967719d4bbd4a298c16172247dc089273522ae34484570d4921b61bb8aec90d7087490196c08fcf3db496e91b4889f1a742f29783042a0f0415a844f26021f9a419c0c105311e163c882b4897b1d4c39686f7099249640aa84bc8f07030487088a08c8b0b6490c463d8aba547a280c25f06a513ee34484572e9111f663f84cd18e511ee22b86a884c71a1c3524017802e14ac23d42618d325e3200bc26130be0db4c3886fb002e0dec38b82d908f61034131875b09f629cc385850108fa19f420686450b4e4a4455c86e70c1640044454501920219f4385977f0b521d542b6873115761a1c52088d711aa21c443795090bda171c905820107765b6c61291ef08ee1bd424188af2f02531472b426386f60b6413144fb8df661c4c2f837b0e2e1d6c55b85a508fb11f43b58693154511f616c88d711aa22bc23b987714c511ee13098711566005c13087170df661c42b694f508f618d431d847c88f70dec240875d1182475c1bd876b0d262a9a131c63708ee4a4428b863b2f6d098613086fb06f61c5c131847b0a42140427d867f141a1c2c2f6977f0e6e540c193863d0596281a27dc47b0a5613ea280c8b511661e2c8eb947489f7617c1b68ae10a022e0223dc47b04c60984c2f836d0e2e0304b6b804709f60824b4a88a1140d13ee20680c109f6097cb16929102ca122c0cb981702ae049227dd6d7008e1d5433f8ae9123e5f5a23dc26304c2617c1b6847b0cfe03045c0870b04125dfc4508a292d2911f60b588aa84c71c5c1bd80170df6098c33884fb0a4211f227dc26304c21bec00b871709f610349ca96d707ee0efc1d4929104b2097cb5491ec89f71a04060837b0ce212042d284fb3002235c657986d080610e4bea8c8489f71204590426388f6098c2958c8084c711ec38b826288f70dec38b847b002d120629a8523103511f62a1881a88f705ac9ed4261b0be0db437d801706f61c5c3438a410cda5fec46b88d50a42148c438886f021654242f6868704c22834131cb251902097c20693952dae4a441fb8489077d09864b08b81170a25943aa93950d02114c98486a90cb60adc8f642218182065a085ca4111aa21bc94b857b2a4d005e1bd810b1482234c3c5962f0442005cc388ab484430dec08586fb05b21c5c52088d5263a23fc00b822110da5fec290866d11ae21c4343826102ca31fc4f989ef1706322c33f950f0cb61994753426186f6042c16c87171482235498e88ff002e0884436866d11a647d446b88710d0e58b41ad825915ca543c59d422182d60b641bd86fb02165fec33680171482234c8fa88d710e21a1cb16835b04b22b94a87886a802f11ec0b5801705b20dec0858a4111a647d41ad863b04b258b43c588d710e21a1ca7c951708f9005e16c837b0216290446991f506b6097413082630c8e191431d962d08f6235438b86fb2ff622bc27d848108fe11e438b8a4111aa4c7447f88d710821a1c47d80170f0a1e0c3eb883310a653fc30186010bea08841e3831f065e2a8c3c4845b089553fe52088d510de235c43886870e2e1a9439a947707d20cbc26b48ff809e0134192447d88f607541bd810b08fa1becbfd852129fe21ae1bd8a4111a647d446a886f11ae32bc38b82d92c5a0d6c32288af08fe11e459296c7252e5434a93832f2cad11f623d810b30e22adc47f88fb08f911ee0ea837b02162904469878b0df619b4bfd94f90a4211ec43594ff06f6290446991f511ae21c434382d92c5a0d6c12c951795c2543e50695172a1d21ae23d86fb02160decbfd852103aa21aca7fc1652f3d21ae23d810b06f6290446991f505b258b41ad82592d3a2c9223dc6fb02160decbfd85210cda) (q (ReplayFast.packedGroup 6 0xe9638c8a82802b28b4469878b02f2113c99d93870a46148446a886f11ae1c441c4810b0b6a00542f88c1d13fe320c500836f0e322ae200ac44f02f228b446b88d510de234c3c5933b270e148429187110712042c2da85ff0bda19c465785a5176e0dbcc368015140a321450380c58e322aea00ac25f0712113c388817905ce1be436c86991116178c10a83c1250222dcb4780c501860b143f787eb0f9a102400a83a5287516d60bc8671195e113c38885a505ce1be436f87370e6a5b7c2da8327029a13540f6823b07660c1c59f8c17183e19e420691ef030610e259fd86d06660e9499a8808945b113c388876d2fba0e045da453f984a4e32227c44f145a14fc2a18a2d02f24cec46091d70e1250a45954a0f87024bba29fcb3f089e28b43848c2106de2af450788c123ae2cac34a837f0ede14fc6274a0f8e12282c507844f02f24e1c2918719190d2cfe2278a2d02f21c2436f8b2b167e50a4469878b270e148c9c98c86967f28b42a1844e8f1b1e343b74a2d8e1228b2227c709089e28b69e88ca68a970dbc97a444f8e1228b42278c670e1228b422786930a962cfc5fa4cbd86fe1dba59fc71d0ee20e1459f454b8e1228b422786df0a5e152cbf18cbc889f1c2436f844f218614bc997854f18c1430e3848b1b0d2a48745e6444fa186113c349870903aa5df429796e10ee1213e38587090dbe1b7436d86d90cf60b2cb9983a105f20cf419f884f25124c8c23886b92eb618baa13d31130953a9e12d8898945f0b2ca13884e945b1c2464888d72c8e234c3c58179270e148499d88d724de32bc338844f0b4a1c2437c8ea7145e28b4c10867908d62b2c59b825b0d2a0e2444c840308620ecc2dc982918c13a9e469878b02f24e1c29093d1089e1c2436f93930fda3a9ab23c1790ce2113c2d28709141e282cc108b2b157a096cbae8c4ea5df1dbc3b6864125dd4f4622786d9222a14bc6b1837527a21a6cbc896472d921c2436f8b2b18f62f7412f80c72faf0b6409597d9244d4f469e88709190d5b2622786d927561c2461053d18db21c240bc85a5089e19c49e8951f2d92591abaac25f2eb95b262028c9127563084595825f2fd64baab23c709189d547e2918c90996f19ec1658cb6a7a3113c36c93ab0db2113c34d951b02f21c2c38486f92a3e30dc9e897d715954f461b7825d0d3619e423588f70a5a1af42f682b72eaa205c9e88beea45314b4914551f889e18f43848c7b0df21c2422786d9189e101488a852f1ac60dd423c8c2117ba05ac16c872310c3218428653ab8716358a9a9c46b2665213e33d92890d791ee607f813b0f71128642784a0892714a40ea859e889f124c22787091946321c343935327565b843848c2102f2282c507876b11a61e2c9c3852126ed4eae9a9844f0e12328c0bc86710926321c2d286f90dbe2f74b7097fb2a82148446b987716554d4e22790c38e1240461c48b2a98ef1b7436d95a13001124e2278709092605e43388c910a4648246274493889e05e42d287090df2328c62786710d12124a624c5a506de61ac464933a892710142a58a0b141e2f74b70876911ae124c61095a1165646ac55e449389262caa60dc6870edd113e384844f189d1f9e12d82bb2c8d113e227870918425e1c3f3444f889e1c2459547df84ba0dbc979444f82f219c43f385a50e121b7c12f87df089e2f7464882d926a6321cbae881728451f7e3848ca2889f115c344854102f21c2c38486f90db2031c1be825f0fbe17b42278cd08fbf0df496c8c870ce222ac45388a310d21f7c2da943f07665f4455e49fb8a56158a4fcc12b244d234638f933e8e33030436f86dd0db61b64be8938d0e32532a3f3c709194d1c6680883f705f20cfcc1941798e121c2c0bc8c988bf31c7497a41798e161f9c64d8bd7164a4aec46b926f002e306c1c289fb13ee312463b8c8b02f2325ca1f95a1156d05e638587e71936312463b8c8b0aae2c9406386e117ae005c60d96eb257623643e088d725ee21041c2871713f627dc36f86d91eb217e438c88d1042a17ac1e093fd02f23202468c557164a031c5eb83851e6e22fc46890e104b60adcb648ab68e332c940638bd7192a0874a2e8f37156e430c11545f98d42155c063801718360e1438b89f513f2196c34c92af192a059410e945d0e3258dc0e488d10bee17e4094957c98ef155c3858b25018e2f5c95d88d710821a5436c93ab192e31dc31d8639117e114410a821d0782325434c85ea98ef1c2c37c8bd7164a005c60d838518ed4eae37c870b164a2f5c1c2866d002e306c63bc7170dbe12049c98c808fcf5e1c3f3870b18362c9412f86f917ae4eac64b866d25e60dbc55b82d90dba1b6c6409423102e4bec97b88cd0dae1d7464a85230d3a547c64547e78e164eac38486df258a322c5928c49018e325c62484572fee15b463b84c7099a1f9a9d5c6d90e162c945eb87170e121be46b1869b222a0dd41c58c1b05b24eac64097910ab631dc2638c49191604ac2669812a75714bca119747103211e44328c770aba322c6248523275560fe4608defa58648546f750118a560304a6597d107ee40440cc8305024660ce9388298a023073c0e99010afe31a54bf855a18d025682319c3f504a218cab7dd0e104065beac13c6b10ccd05e6293817923dd5686ad09248b02f05f41cb5815843a0e0c88d5801ab42) (ReplayFast.packedGroup 6 0x273e5818b1f15e605ac38a847910751c2e0bc83050e162c0c49b893516522c4c34492ef164210146248c7714c51c2e00a83050e16301c1be89cf258a31124e7c9cf13a20c14603817909f205ac96f8c7715454b7e1b7930f25da4cea385c697002a0c1422781790db21c2c1ba837d0efa4c0c60f855d0ab630742fd8c15182e1c4c99f470b818e1b6400a8305089e05e438587090dbe4b7c60f85fb2662305c2ad951b2702196431497b6a6630c1496f8c1f02f226cc4da86970ce2169427c8c7715260aecb7252df818e1a5c00a81790ce2113c2d2825f25be4e04977886b25eb153486152efa58a005296fc25f002a05e433885a50df214bc2ad90c313da27a45e992f306de31dc55950c382d61014baa881710c6430ca11486b990621ac5e950c38daa143247bc1752899228e063812b2dd9102609588f6860b5e1c00ac0152186030450a8a13081205e437c8719165a322496f8ca52d720c1464985232f0a4e1a182c01521862cb40bc8409142a284c38c8c8925be5ae465280c10ce216940ea95a118a23e4c6118405060a097c95882991146545296fca1514266082861c015157e00540bc86710df24bbc8618c2306de4bd2861c6f9089e005420492ef25be32940bc86df2726322499888bb11924e1c2918c9303aa4d4c26590c30e694cc600a8b2d0dbe4e4c64481790ce21694bae8c50a5bf005496f92ef84b62cb296fc179002a102499786a10ce2169436f92ef06de308c9c98c89165a5ae496f88a51132101462852ef8ce24cec464887125dd4cbe15d8b2ca5eb4bcc5ef52ef8d4e1a2462852dfad725fba928cc2324270dbc55f50c3802a113c38b8bde98cf230499d4c638e2a484a5fac2cb0d7d16d62d285b4967f0c1c3c1c1e104dd149e2068527086119ee33d95428a7f1994218440982f2113c2fd8015194a102429f8015191205e4338844f0be217b400a85a50db23284649888b0a464e1c4648b3f0f062afa59fcc51080a46ac59644098bda2cfc204844f02f217ec00a8ca4967f05e422785f1002a328229fc179089e17c400a8ca1002a113c0bc85fb0db217b429f85e30d32329229fc44f02f217ec00a8ca50e160fbc206867926621b642f6888b081a1b6c33c925103ca016400a86df167e0f34509853e967f1b7c295846b081a15a428b4a2d8a82318a4b8d34d2bad240638a847905b25d1a47bc0c71df522de2fd868b05764a6a3b6cbc7002e302a00ac0150eda0054297844f0aae2f0c00b97db180d1fae60c801717a91db62a7855718891da62a7855518e517fe60b8523183116d633991aa88131a6447b410b8292073496a8332802b1be40bc844f0216005417383810bfe005c5798bdb04be5b2a00ac10b0df205e422780150b6a1da44208017081219c43888381103614843b689f313de2ad4ba887191646114c63f93b3188d1db60ea884f15051da638887688b6b042c22787110b6a1da646b978c8b6b0adc085840924de0b2c1c08a6304be4f3c551410b8812113c0bc810b15261da42da8c1e8ed319c496486870bf6235c4698caf10e21e2c2dbd50d2dbe1a943539387076607b422982b70a4252d434084308b6b042c00a8c1908122a4c22781790ce21c4437c884f03b2301cbee8b03019a235c0638caf1eea164c5174409821600542048c19021610244da89b3089e05e433887110df21da42da86932fba235c46a926f0b6e21bc60f876d056e2c0c12d8389279d1db696f984a8ed3042c60345b582f219c437c96bf176d102622781790e220dbcbce933a874b0adca87410b881205e42278711074a4e0c1ba876d11ae32bc1338671002a1be434094352d22042c64743a5889e05e4338834d002a1c442d282e70df20e9455a8a6328520e2434a88d711a64dec97b92ad15065b042da8ab306e6207c4138aa310825d743b482592cad1da620280c7276614349fe847908fe4fda2dac8fd12025af21d2c6df2726148422781790ce2005438887670b4a1c2c37c83a518fe27b4590869528520e244b888d723be4bdc2db8bd308063214b6081d50cf211ac641977d26a61fac91043a58a42113c0bc8671002a1c443b385a50e1616d41d288d711aa4bdc43787690712096c8ef975d080619e46238bc313a2075423596c12efa4d4c91096ab0fd715ac27180bf0d3254223b4c44f0e221d9c37c8b23126a24dc0ea846b2efa4d4c2b584cb09be138ca1743a5889e1c44a1483a48b6b113c0bc86710e2217fc3b489710b6a235a2ffc6870d2a2ca22dac44f02f219c42d286f90b6e2ca412d975d1899042e13392a52452011450395a0802b005420485230dc2042c1ba838906c605d4590410b8a46113c2b6871102f21b7c0859393190a113c388876d11ae4bdc42081790ce214842d2870b0dbe1b7436d86d92d2219e49c994f51642477c34a840317a65b04a3c86990cce09acaad83c107de10c4229981118891026227871102f21be43389387103623041c491d7074b5f7458941c98e224b24a349526802b113c00a943111a61e2c46b92f7002e0e1c38881790df21b7c36e8671270e1204290810b182e47bc60f816516065b0460e869924820964603943111b21f0446a886f070e1c4406388bf2c6e07242be93c2802b05e451688d30f164e1c99d8015176e148c227871102f20e04085852116420dbc2068409126e0e92204d1db1409))))) (q (q (q (ReplayFast.packedGroup 6 0x89ab79c5a90b565bb604480870c5958062d585ad2c0133662d58cd899bb309476d4ad18b5216ac5684cd999b217ec2f78cdc99b316a42d5970719b15b963518dfaadc309341064ad783ea2b5a996c1f51b910bc616b870504ba07d4467932d05e15b2e32e864d07ee10dab38c00b2ce102dea8280b725395b262f8953aad831d2c200927aab670434ad956bf880218b2b5cc8fb2d570ff423a56a387fe47f2b47c6530cb61ae29aec0152f664d72b2bc55d0ef9591e1fe932309ed4c561fe9314a41319b49045637a6763202b0dd0d9237215e48e35609a1b247042c091b8aab719fc3069676aa8715fc2be91b4aa7f0bcc3b2551b8e4a546aa96c6250c4e0242a8acf69089246a2a84c6fb2a59520e8dd91ad08863dd2a34c483265150ee39484f6a86b01dc03d84eea85f1cb424193f6a85b17bc60e542780ee01ec279541b8d3a1cacbad4d579aae437aa0bc6112ec93a9e33a8ea686230fccb048310a7fb092493353f780aa016426453ed80e6307241bc7070c1a20da857c575215d14361c0942d23ee4782203c4070a194f661c49636a7a70c6411153d1820a4fb29e2c0592c354f0e07880f910394ede94a96f3056927e616c89f8a72b054ca21537b8da25d72912d74f244918ce0fe8632855f1a44157534d84a60b4299fc6752ff94cd60638eeca053154c095902888a31014228533186f24f1298cc55b2db94bce065930527b14bbe0ce8f56a5db51641cf43d387e20f4a96fc6c90ebd4b56095931893271c7c4c9451f8eaa5dc428f52ab802a1d54241855f0e5a4aacbda52cb82564072962c6750fbd4a162a6850aa4e71694be751d984be4f3c6fb91d8a44f02e421c47938f260d628fec5ab0b5218ba05ec0bd0531430e96a81cc8d8749cc36186c929051b0e3b586c324e531de1b796a298930decaa04bd18cda1d7a5dcc40d0a3d0eae2f585e5075657e2157c3770c8a08746fb82ae945f0054870926704920c22503c251041927be170826b06d127a680e81a31ea1273e1dd843893271a3c94243618d360d82480c09f006922de3aa9416913300540228043061921ae00a82db2f6654fa29ccc590a7118ce1008f7d0bd618cc2f248698af2462241bc72b0d3a4e542f247bfa5da1402384c67f106d16de543836f1771113e78b81bb1fd90c1634d85630ef10c0e7a49013034642920bcc04f1325031634d92ca802b03142db8303060a05e400a8c8f183e148c9c388c125864eda00ac0c5060605e43388305002a169437c86d9222a14bc227870918322c8c8618c468e1314bc3388523270e232446092c3242a1c24202850b080a210465785a502d62c0c8d593b31526114c5174709a7a6301a227c52f0ce216945db8af321862f0a062c0c517a6031422788690606005438486dd0f7e1a6c5e18af32f22031c2638bd1099a3db49c292408f7f03142db8bda818b1be40bc8015060a16dc43488b7018a307c34d97911131031637c8179002a0c142db8869089e22dc18186710e1203145898c4d04be1a6c979979106de131c6218aa3099a04ac8fe40c58df205e400a83050b6e22dc33887bf140a281c594825f25e60dbc06247bf8df205e400a83050b6e21a422788b706061c2434d9791098e1efc4358b1e8f7f1c2418186f902f2005418285b710d222dc34d9791098e1b643bc852f018e1b7c36e92410a564e349c28f7102ca3db42be87be916f19c46428b2113da27a460b825f25e60dbc4568ab291330c1422783030e12131c60a886b899a6072434c30318fe311c5918015060616dc647869b060a306436f86d904be358c3bc979106ea2f54063852f2fae31d2385c16b28361b5428446aba5e62f522dbc44f060605e4182870b0b6e1aac623484f83da20ca355c179089e0c14181870b0b6e301c4278179089e0c14181870b0b6e1aaa427c70b060605e4427938726760dbca7a484f8df205e4227830506061c2c2db88c9162621c42fd86710d161a9c42782bb29e9213e45b8aa28d5717ec34080c10f3a4e1c4648caf10e25434b6f86ab076607b4229973708691e762918c448b6f17ec33885b71156229c45288690f165434b6f938726760ecc0f685210a4617fc1b78ab301821c6634097888b6f1a242fd86710b4a31fc60c8b23080a5d5412f8c4911321e744648ab5114a21a42db470b889e05e42fd83030ce21c2c42786890e32232443888ab0d4e1a9459182bb08a6532c55a4719881a113c18181790ce2005437c9387267614841b7963910d627cc4f78719156921ae2fd88ab114e21a4437950d18c60eccbe88ab0909f113c0bc85fb0606005437c840d188e213c45388a510de1e2c631938718861484b1c484f889e05e42fd867116261a2c35386a50576114ca658aa28e17113c0bc85fb060619c418280150df2306438588ab180d1c2e2fd88a7114a21bc3c58c63270e5f4c60a43a588f205ac2864303860a005422786f90db21c2c6b197d50c7a44541ba852f0606301c5898c45188624045e14303802a1b6438591150a5e358c1ba863d2faa0c1422781790df20e9460b8b2113da27a45e98c7304be1a5c063871705b204ac435922702ca07544278ab306de2cec98c8521042a064c44583030246184ca1343a5880a005436c870b222a14bc6b183750c7a1a6c0bc8671060a113c2d286f9139e430c34b81d5109e2a4c12d83a50c91) (ReplayFast.packedGroup 6 0x16bc36e8c030e921d2c5a782550c4a0b2c1678091041a056c18495ad16c9300e36e85a903e61bcc2d78e2718020b2c1668a8f041a0dc41848b64980316ac60085a917fa5b246024b4f8dca16a42d586dd2d821d22568c5ab0b5e091c1144a4f949e366a52ccd51035e34224a9c0430b5e16b40508107006922360b585370a464eba178c25d2a0d02de178888d016e07cc37986dd14b2357c4a993d10615254e4a98aec94b307cc6ff85ab0b5e0c6452c49538b5616bc4a98a59845a37424a9c1f31bfe0b9c2d485af0632357c4a9812f0116053c107959692a70b9c0f98dff0b5216ac2d785ad020a565cabb820f1c46023c2e883d11c3102de05b82f10cbe1bcc576836d1622594c95740b785e2254c05b81f30de6226410c8b10939735546b785d11ac102de36e81f30de60c2405b97eb06160d344e5838d302d272e0f986f30dba0c2c9e881f30b561b7437983092456296405b816b03e61bcc44c836f2f122b3205bc6dd03e61bcc18481ed0cbe19344e580b7053d29666bd8d4f063235fa05bc6f311321b7405b49cb8b5216ac15b82cb16922d4466a86712c52272a527d56b1b29272eb8f96de911b16ac5a782f18b5622342d585af045a37920f9c1f31cd22b540f986550cbe16a432685ab15a230f417886b9199e336c6018341043a33346d8829b13950bc661e8ad1064e197c37985ab056e0e3c8f48a5905e2336c6018c3f0e421a441bb96f685e3094c527816106961bcc32f838f23d20adc32681f3064e19542d486b705960b3c01b83fd2622291c48b97db05e129661298a4f02c207cc32a86f30b5219342d586dd06825ecc66786b7059e0ff49888a59148d30f65688a4f02c207cc32a86f30c9a1b7461e825319ae0d04bd98ccf0d6e0b3c1fe89530121335e1298a4f02c20d2c5a8864d149e07cc32a86b7059e00dc1fe8953243d30f6568864d03e6195435c8b5095a31a8466a8cd9068248fc2d785a9068e083c32f86f30b562b441c791e91c4e0db4a168c3c95a3197c326829b15a2335c1b88dea99af0aec5684cd58b5216ac5a78b510bde2d22527c1f30dba1b943a38a4f1cd1334eadd8d4895af2b5c6d04ccf99b216a42d58ca32c3e336a5a0cb4107da0fac7224b41a8e2395256bcd950ba236a2511ca231cd12b562d585af2ac9294e71885b31b79293e2d485ab2f0a326a511cde50ba239024f1c5b31b8125fe7348e330b663722441cd9f1b5118be6a5957f1b1d11ceabf8d7c83e707cc31783412aee16a42d584732686537432f864d0536220c4bf49cb99ae2b5c5d948838106086632f86f32ef907ce23994dd2de6095c93091d30c5e0d04abb8dbb0b5216ac9a1935907fe0f64441856d0e8a1cc42d782290cbe1bcc1c7839523d2272c10c8ddd1bb6375c6d88dd31b2a3744028814b01c60c6c0f9886d90da2dca0f9c36d187a07cc498431b96ca0db45e042198de6197c8f485a90b56013c10c8bfd18022d945e0866b0e020b5c1b68db71c3208c470d42198b5216ac4f18cd51752086433687030635278e380866b13c6086418d49e38de6197c8f485ab175e30741b68e1706ee2d3a18dc04f0ada0c6c71b8e391b42052cb13431b843a1bcc32f91e906362c441b68aec8637013c70b831b1c35272e2d485ab19b6294c66b8c0317664f0461f870506da19c46e88e190432386a239c62f0e8a193423989cb06920b3ca7949cb8dca1bc42d5805500b2293c26289e325d2288a446cca1043a2f7a239c62f0c4a1d142d585af04ae08a4b0084730b5601544d78a4f12a655ec10e8a231bba355424c8dd688e718bc1a488830caa193435e847329e5220e31787450b5616bc12b82290b52220c1a083492aee2b544e583ff26862d044468ccf1c5922362d48b4912a222346e44ccf8b5216ac1ff93430d6a0a9c6fd4b418b5616bc12b82291bc92b5637985a90b56334c6678b4117ee2e8410e8dd31b620ddc0fa8c3b271e2b3a441c62f0bda0c9c32f85a90c9a0d041c7957705362b54b7a8ccf17ee2e8456782d50e0a0dc444156f58c5e0d04abb839106921d142d585af04ae08a42d496f52ade37946e483ff043a4d0c5a4895111195bd62d48bfd0c5e197c3268341071e55dc5b2829b1b9207d45474ad58b5216ac66a8baf265a2b524e5c62f068255dc3a2865f0de61934ab7839523d20a6c4bfcd0f1c4d2236576895303ea551c4468a6a8c5f16ac2d4862904ae5a8c3178401064e195432f86f30c9a5be435e82b7072a0e3cab791e9266632445678cd318762d045fb871305b20974348821d06ee5bd2178c97f05e2272ac00c4012fdd5fde12b96a2afdf09548fe57eb8b5216bcb7057dd9b3209d46ce4d0f9a1e5f6e1b8836f16e55f6632a864d0d795b2eab9852d2d95594e4a889532ca525c64b88736afaf353c68381a31aed5f4e20091fcaf9f16ac2d782cd04514a162029284af6f1b9436e874aaf6b1ad41d0579d9b9e17447024dd59b6216cc6ea578d8a22159abc4c52b19b95e1e399926494b3293c2f88a58af0b32842f88ca6aefb594c9574d9f9b3e364a91fc5a90b5648fabb8c2ed29cd5d6e37986dd06155d5601e823b1261489e32e864d244d33762d785ad19b95d3e1768dc0ac531a2c3428b4ea47f2ea42f78bae9c37386c70e856d0b46367429080e302961d94b1488c7092248fab83cdc91bf609dc67e42278496)) (q (ReplayFast.packedGroup 6 0xb9c1388cee92a73384002806b00ce08bc26c8e33199610842f985a90b5e56246a48b41199a0834173827112a633ec677d49f2bcd338600284d92b162d0656a8dd8800b39647198ccb084217cc0e5956f000911862628562800b38cc66584210be635ac6658e3308422d0426c8cef26b200146c485f302960c9c2308cf519c233f43ca80711382212caf98d1b1a8206146c24d1b8842346c0c28d8e9a37350c698846508861a8c680930b1a7133d62158e3288c3332c7198421168213649ac8d890be6052c01d87990f8e07342f940059b1217cc0a583271c661084023957300f610acac98ce10f2a01c44e0884b08c238dc67a95f31b0e02c4b1080051a361264ad98d6499c300ec01e8039247e33826c4cad51bad35ae215959299df38cc2d58f9f0be638cc66584211c96038c0a58b411c7e01444a98cfb00721e544e09573011202c4b1080930196349a4a9ce330856332a26cce331996254c26c8cef085633ea677ce331996254c26c86e50dba1d342f98421085633dc67a8cef0e66160470449538cbe16a432685ab0b5e08bc4a98243047a08dc6da8dcf2b6e08324a9c22f0b5616bc70882350452378a26cc4d90be638047198ccb08422d044a985f301b600e471985a907de585c71f49539c66332c210895309b217cc06d80391c022d046b596171c09254e26c85f301b600e437286dd0e9a38047198ccb0b5236247058d4507de38e4a5c87a312a5382e3998e098a5a32426c4c4d90be602b437286dd0e9a38047198ccb08422d046b58d890e665b2c6484d899c1238e226cc5f31c0238cc6658421168216a4ac48d892b0613647058e0907de38e2704c2430be6036c01c8e3300a252e43d180390f2a1eb42d485af2ae6023c0588d6d001609c408d820d2e9d13662f98e3319961084ac48e490ada036c01c8e011682160470487330486391c28893591c6e0144038885b09b2123c2b153599ad638ca723c5f31c66332c21080db0b5656c49ac80970072584a6c4c5f301b600e47008e33199610842d483ef030a56c404b80b10f463624a5c8e390b0238da6c4ce47048656ba4a9c0b12c42025c68e89531b1148fe674958b19dd391e121823d1c12562c6df4ccb9c6616a42d695ff1995370e1ef8930999738cc6e18cca9c7b052c09e8d669c6312642f04ccb8be6072c2d185f31c8e19543268cca9baf01440278dd69af335e471d4ccb922a324435b8ccb1cd138060a58bad8292382a5d5cc8d0be2322a5d2ce552b7238fa4d7cdcf135e3802050c09d0142065a555c5ab174a2aac60085fb175517ce2f98bad1b59358612b9252975b51546954aab8b562eb45d24aa980a64c422f9c5f31c6655cc1fb85ab1f3e39042218e4c90ff19ac43f4a198dca19541c9877a858308cc13c82a905811e7607f831929cd17ce71985ab0f3a17cc7cf8da08be738cc6e18e331a8e38c49e0865d0de2197c37985a90b5635ac71f8d41143206340bf80c10a3a361470c92af108e17cc60e836f1555211e554836f181917ce01d83eb01b2012c2f785f3108e04ec0a38d611c7206dc71e8591247d28666b58a191c7d50263d280ae94334f041f580d914314f062d593599f3e38da3cece330f3a4d62718c189031638c29accdc31c994c9e09d953c9ca31b942d485ab0dba11ac2cd862926861d2a6c0c5a90b56360270fc3df2cd9370e1fb95729b031ad493d479d8f3a36b26a3c5a90b5a57fa3cec79d1a8e38ca6bcce51093235a23b2c36f0ec9351e22983dd01b2351c50cc6f31c62060432f92af0a56062cb5385a90b5e16b4ab995ff011e35e41068a191a62338469e8d3504f62a9c0b58a909af3197c37986dd2a4247b41ca830a943300ec02585a90b5e08346bc8d8119e238747118db7013602c40a3823d143135e636e86f3061e197c957932d2b5a0bbc6bc81b5072236e26a3c65d0cbe1bcc2d485af0dba05fc0c68189255e387c6a391e728fa16a42d7821126b2370a3cec65d08a60f7406c804b1c661934290879d1b5a38c40bf81891a6260f48f393272ae54d66177932d96ce0dbc5385327808e16a42d785ad00f6023c1fd83f9006a08346c68d8901fa35e40a3823d0f354ba6350862c9c63197432684368f3b148432e86f102ca14743ce8e30a47f12b42b14e318a421bc432e81650a3a114c32f86f31c4e4abc603816b06de316ca3d8aa69ad716ac7cf4ca99cd25b947264497a64e32a224acd6b1c62125424b8d609c6338e424d8d669c370544a21490180aa04344804e178dca1bc402a80590989374e32e864d1ba537fe6658c909ba7062421c4dd180a650226ddc3fd2b3530b660e8c2d07863042665c5a90b56332a4a9c05312a50f4e2d585ad07a524062d785ad008224026bfc09701ba02ba6bdc1810871353e2c784ee99b7095c3a296a299b3013c11b879499af00340574cd58de61b74185947e987b09eca3342278caa1934be782270d71300e12596a2980317c42f78ca294b329640cd819d1a052ff6353929917a126be18e8d5c83e71b9436e87490e96056ca9640b7816e300c60086e50dba07cc3a4874b080226bc2d48bfd0cbe1bcc32685ab0742057c6678c3d0c59333e32a864d0d7a03dca794c01980616a405b8bfd03e6195432f86f30c9a1b7460086b90d7a5a8c61ec25105360c24547932d16c9300e05b89ab135e07cc37286f30b52) (q (ReplayFast.packedGroup 6 0x11c95d838511ae5fec43885212e161aa24b0c9350ed6270c68088fd0cda1a1c4c689610e3a0e1468449ff8bda4a6a4e1c041008a099caaa489f8e221ce23b5cd071386281447e876b0082011449a837f113e26ca3b5c679008a011c3b58671126a27dc2e48a290bda27fc95b88d725ee01cc4c6476b92c2010402287031a161dac469878b0eba1484b9b91da9a171c446854d0d8d32505a685c679006e282a4e1cd071a16010c020804511420c1c4e188f09a17341c021804513460c1c4e1c3411385341e6858d068d870dbc3614d0b802a24d44d789f70e02340415c89b29a131c0cbfe4d079a1225848f988c123ae282c68389349a13338c502476baf5e1dac349892e9a0f1c44bf84d03808601147038976945301140238a289a03005473549c3802a010c02080451a02005c90688f51142270a680c041008a328c450891099eb1a1c1c3938899cb1c1c4d74a0fa42a475c2a18a0e99c719e401b4cd391ae21c41314ccb802a4dfa2a5c71d0a95272e0228047139532ce10a931a97ff013499347b7809a1eda5fdc5f5146925c637d82ef05da25c25fcc27921d52ec633687628e174bac323870a974b06dc0d78ff095533c6c0d98ee494a74204177909a949f411ca298fe693971c1c9ce49af8cfa5dfa4cfc6710cea241a178c67505e12116b1084431089029605280ce933b53bca45828892cb1a8c1f582c291330364b0e446188c24684221919c88c31124222919a80cb33ec00286f10de616a42d786dd08c201946a8818902fe34bc08b8d5f133a340c06b88991ab235bc9fa8d53245e2e9244cc06501b2035c6b28ceb1ab1177639985dc8b33005c5b4406588c2019467d81891b5901962308cfb00ca05fc2cc8d9901ae521c684459999f636746998461000a0ecc37985a90b5e1b749fa88991b260c3c4d78d0880cb118467d86f10de6045c4ce8a4f0de21bcc08b859908c20104032865d0b5216bc36e818d0a3a267c06c80d714a6166c4e593f519d62b449178965035e362a4b2c005076616aca3c9227253a01646698059000a03fca7089651c320bbc6de49cb835e35f24cfc005133a01946808d0701fe53840d98cca8b33118402086f10de616a42d785ad0dba16649fa88991396045c554922f133e340468a8d0b05de259405c8034933f1bcc23085991132272c55486dd0b5e16a49fa922f000a03645298ceb133e39546a28dc11c3a2e962d9959894a706bc6c3499f8b5e11842d493f5000a25bc1e98ceb133e34d4ac096231a91267e00283b30b52267c71f8e191b7a294cacc4aa999f6293e52c8d76939716bc2d493f5000a0ecc36e8cfb0de605fc6998d931a12367418789af85de03645c28da319d6220a44cc46101a21bc4379899d260a045a2ccccfb0b32366469980e501fe368c67788991b411666230865d0de21bcc0c6817f0a3a045c4ce8599135e347424c89ca935f123c06c80d71be237cc1e984991bd9166603489af1396036406b8df112de16624e5cd111a2e34c45d849af8de201a437283c1098a166406b8d01133f03fc44c499d808216bc2d68dd091330194a7080048b3337cc69c8df501fe34942918c7288c333ec032800519c603742cc889912de0f4c2308ded1b32356468d818b1a7203fca704461913216644b783d319c6034c67d80d1000a0ecc2d485ab19d6118456883951aa234246d28da915ae368424c8cb31b3e4c14ac5819088c32264675859912de0f4c67180d319f6034437285ab0dba1d34568899d135e11846b38d6f1aba272c4cf49af8dca1b743a689af1b35118656886e519d61b743a6896f07a61184abc85a90b562fec5ff8be719ea2e924d7c5ab1b4a36a456b899f8e662ffa230ccd515a21b9467586dd0e9a25bc1e985ab2af22ffc5f3946f093212542308d16933b2b44527899d1ae60c646f2499d95a20e4c4d7496f8dca1bc467284c49133338c06f8e4c8b33338c06f8e4d0b32338c06e80d301a20ff46a1815f1132344402984752bb225bc00c80ca92df1954326952d0d7122666a1859919c6034c6778395133a33ac56889cb11322aa46938d170ba2343244ccad10de616a402280431132267c67a979d2b2e25ba4cfc6f31132010c0228de32ad2384418c8954933b33ac1fe86f30b5216ac5688395133e2aa40228043146a22644ce89752ad200141d985b31baa380c18c8d529553014c0af83fd137a2aa4a5e499f800a16a42d58d031a4e34346898319133e2fe44ce85b3137a09346854d4399f636b22ccccfb1a8200141d9865d0c9a10e42cc8dac9a8300141d98d378cba193421a4d3187a633961f8957a99c7338c67d8ce7000a0ecc32e864d1a6235ec6724d3181a206bc0668cde9a4703440664d1b800a0ecc66ec65d0c9a10e2230c053008600141d986e50cba1bc42c9818b2b8633741fe846099f733ec06d80d519be4b74ac94cfb81aa521c6954cf5800a0ecc52985d11ba933be2d585ad2c9533ae1ff8d80878b0e8c1e24ce193821eb4b3880b09997345cab88d2296835124af9495387ba4b5a26cc3e125ad01ae08e87ad2bcd001671996a71c66351c26c800500d6395411b8ad51bb901ae7198ccb085601aa2f9c5a90b5e561c9fa8dd880d700144a9823719c213647198ccb084217cc5a08ddb0b0201aa5a0cad509b101ae0358067045e16a42d78ad51a6e33ac6ec8ccd041a) (ReplayFast.packedGroup 6 0x1cb4b2b440788fe101a51fc015206928ee00a938a946b0054ae74a13802a5412187c015061d0c2e00a830a8e1b00543864a0b8abe50ba502c015294527de00a94fe93db00549a749cb86fa5d1a4e1c67d1cad26ee33c922093671964c0649af8dfe5ad24d5c0152dcd269e24794b693470054917499f871260ea3b0c7030ec11bf637e950a933b1c44a3b499b807e4d6a4c6c0152a49260600c840104aa26f24a9c0e312a525f64be90b721ba070478f497d92fa465c0d48f7492fb06b40d58f5892ef1e2c8fa82d729f218ec1a94971a0763dc40d190d892b340ec0d78f7092ab067477a4225a5920894a86494d8a4627b24a2c0ff128704eca7049418296052439c493b8352069477b49358af6432a0bbc01904d605da497c1dd13390c3600a830c925312b49d6492382a604bc09a84bb29d5185630a9292923709e46bf49078032487a482c0192bdd0ede1d183db076d23f60ee95c50be2088a47ac3e3007e038c0a4879491e3056c092801529b60fe427995fb0e7a5a0c1d495e0890b056c1fc84f709de1d0c39e87452c325784a6d84852d0523b63cc876b8f4658823b1c59b29791bbe04480870c61112e2e986ef08951c1637d8c868dc71bec3818b8a8c8b09ec059458d81b657ca18fc86f263a1c5c195969f063e17b4b97454b85560aa488b43099e7e3ccc1538f5485730b54195870483c70054184408387ca0ed2040c03d28a101fe14c829f03c2083a03ec01908da479a023c01901224c4c12a8748808b006407c921b26261d22020c6770c3659da01bc01900aa1b8a00fc02d081e60f4a6f8438803b00541c78307061609340f1820c8033006400a801d05a65eca00ec0370e0219c403e801f003a248c12f876b057200744d5807d008e0dbc02088f0803b0ae4509807d008a0dbc00e4045808e23f4020c019002a5ecc3748041008a5ccc1c780438ef6192c32d82a0803f01f40238521003e0dbc021804111fa06641ca9732803f01f401b933b1182485403f401d80fa00dc99d88c1242a007c463886f008e0c9c040801d24ce1c04322871711da1cda00fc01f129a19144d3407f931a191449a407d8a9626ca023d3b5003100de2a58037003226ec00a89ae806f006415c807f00fa010c020801d008a011c0408083123600dc9cf8a472e66499c4cd830711420adc1bb832706825b1451d973f0d16255451a40379236006402280470ec61634a6b890706de266c322881725f621c446695d7147e00dc51d868b057623d22c6c019002a16344d789068b1b1d8c00c8fa30b1923d600c89050dd20d0400a86a70bda1d222c6c36f1236007404092671252229447a892f06ee191497d88cd0ebe1bec2c68a3e925f266c33b89a291eb006400a82b900fe01f404080830d421a2c15d86a711ea17b45238a3f2e7e27da494d1f50f1619143af86fb134d246e00c8015135e250a3b1c019008a011c33494d7133d172629087628b1b01140238019002a172c2f694d70cee1b2437d85011946205c30692f7134601cc524454b9a02006200fcfa30031006e4948f76803325dc48d8043008a270c00d93030a9617242c68019128a19b400f894d0e263f2c4b891048b93011402385cb2d6e172200cc54b003a02044bb801b260608a449480188a9725dc00d93030a9600740238081010618b4318897d2d86192caac4929a3320ab4892458d92ee006c98189c30a9627dc00f8a4b0bde28fa00fc01b12ee152c2c64019803201f4065891b008601147938edf05de3d3a00dc93b010201fc4bb801f0696246c4c082d5003604bc1c583751386006403e80cb129a2bac494866d06560db49b68f49035e404a00fc91b13020b544bb807f003604bc1c583751386006403e80cb0a96020c00f8475127624bc4a089290e0619b422b836d20664db40d78f6892a31c0c4e5493b92ee26041c58a051385007e4c0897700fe006c097838b138625444ac8a050106007c1e8854b010224bc4a2893b19ca0f0c09589430c5a40aa502c91b12ba26ca4c0c9770716270c48d892312da26022c6c07d0082011c041940b2d86192c32c843b0872163423a49cb86da60c24e1c54b140925f602280470102020c4e5867f0c6217224bdc665086925de15c8a1292eb1c0cc07496d8cda5f1a4aec66d06ee5aba4aac7212ded246e4aa896d0a9625ec48d807d0032020c06584752c6625724aac91b057225f403e8019003a0204065895d12a208a44ba80c712aa087479b49598106007c4a883d100fe006c2ae84e12a89254600e801f0106270cb5048ed857225442f685f12e7e25122a5cce31416010402288a100fe02042a5834b12aa23b448d82b912fa01040228bfb12ee25641c583832de12fee040801d24ce01fc00d914f22260c64097901c8a97020403f834b0a96020403f834b229e0cac4c6476b86fa541a2a5c76b0a950abe12f82ae93ef27dc5fd4a298d165d02382c705283111862308f5d1ebe11047ad49f78bf617c452449c3a70225862ae83ce922343b4758827b226523d602280472efe172c33496ee8ed7010c02282e905d63e722a5c043008a43c41778fb0857327dc3b5896111ea152c15c82bb138626022a5c8f512c227dc494854b124523d649a8961131a27dc3b58687008201141c289c32cf60adc14c88f5002e340c48849f78df21c044d789f693871dac33686870082)))) (q (q (ReplayFast.packedGroup 6 0x75c4e28e3709d2166c36049c583b2075c6b38e3708e255224dcc34130b126de06780cd0056021c93349b18b9e08749d48f37267a033c066905700520214074812f28e926962ae90e2934308fc49845d384821782248c715251e21bca1285d309221cd24cad2670492092c3a449918952131a4c5d72111ad26161288257061925e61bb895092ef29dc1b78b6a92d70994b1e496987f6259e1d483be90db21b41bd838515b92596080977092bf078c16e926692bb03fc5d3495b8072037496b494f8afa052c2ef494b86da25da417c82f2be924fe0ba8e18927316a438386f6926719fcb3b492d84822592493c15b2bed24861cc8913849a078a487c7270c1a239e383874891cb236446585350a4650f2470c14d2ba5237e15d971691a303e4618935108e92226060973723cd1fde01c803f1d823acc3998ebe8feb0e2c92747dd87164fbca9b468d92d60db44dc45d783a6073c71b45a18cde39aa249c7252fa9118607882d085072824141868d0fea118450889fd007e001401d87530e4a27d438387470e9213a4270834127520f5443d8493127226441c1821d11c20e2c7d0449380762734499898b078608747d244618fea27d43118461135227842f689fd0d0a1a8401f894f0d3e08ac0638383043a01cc45e8891056e0aec3c88913056a19fc12c825f138e1fa4a5a829f0b86521c79744618c421c1c33689fd007e00142eb83d508c227342ad87250e0e17b42d093f30e960c9c24988df291e234444489950fee1f7246fc9910706237a2d0c55b0bda1d142c885a107160e6a2d0c5a70926168446889e68b4326dc97a8a16892724e4468893e88c31c943a987070bda19b4a05877906ea0e2c32d85a10e8a4eb42308939125a24841e1902888c3239423085ed30960adc4e683c328022642230c03911ce0754c2591cd121e124c2cf846113ae063c4e985491d89243e9d2965e88c3239c01c803d007e167c230818f0b863a82473c03d007e00ec47348e5807e001401e803b10f6238447283c311cf3e6c2e18fba91cb26144ad895d136123864c8896712ba26da43dc1092e1d1686a05838b06ea1c949f9874b064e0e442ce85a10a424b7447288e1130a21ec4ad48e58076248448c89270e060b541b6953e91c3031c46f83c30aa63d8a46fc99112ce21ee16a92f88baf1c943a985d68feb27f401f80050fea1d4c392887b0bda237c38386210c3627744a380c711c2175e270855d2f42175cb5448e193ba27f401c83d514420f0c2a988d1144e156c76294871ec5237e4ec8a390c7a5f5450e88d1144921ee4fa872513fa1c1c3a3874909d213849d693a907aa21ec33b8a9a90f727744a38bdb11be28823faca4311ce1fd4528468d8d1a27323fac7070c36610cb4c8d4309d63b7a3eec03d00760c9c1a087dd12d11a3614189f5131627f4504868d0aa224ca3eec70310f515461c285508d1b279447084e10e52504c47487070e960c9c3a385ed0fba18841a483470d1a02446ac88e50fea1c0c4af48e5a56e4b8c1ba852f21f216823fac66d11ae234c438878b0d4a1d7422998608fbb00f401d89a112f21c0c16a82f50fea475c45442838fba0a0a43dc2d505e91f763388e7110fa14b443d85b113fa24cc3ee8a032d5a262a3eec8e1137611ac0ea80bf26a61bac27584e90c4e1b02143c34130950a0e4fe86711ce222143ee887d10f6475c141890f1296269403985ed180211ac5fa428391ca00e401e8f33050e0a0c1b782b7138a35ec0ea8a2b073a252c4d2838b0e4260ac52a4f3384b6252a793c5531ee93b7e1a4874e9ce300f401f87010b7139ae01c803d305d395ead282ef0f9e39463d88aea9c9708cc18c81f385d6539a00cc01903e5392600c93148433006410c4e478032591a71bc0192a5938ce00c92aa9c63006498c4e1f80324f1270cc0192dfd171600c85c48d8300643604e118032568265bc019196d382e00c90009c130064c104e0780325c32456c0191159381600c9838918700644614e0380326012700c0192f6137d600c976c9be30064b6e4ded80324922208c019082110b600c842c88db00642364de380325b6a6eec0192da9376600c96bc9bab00649914dd180325b32484c019121136f600c92a29b6b0064b4a4d878032596a6c2c0192625360600c967c9aff00649bb4d7b80325542612c019184935ae00c921a9acf0064aa34d6580324c926aec01927bd291600c8a449ab300649a24a4d803229324dfc019137d351e00c92709003006440046eb80321baa4dec0191379351600c93069a870064988436780320d9a69ac019254d34ce00c929c9a6300649234d2f803248e201ac0190069024600c80909a3b05047184551843a154268dc03904f249a268bc27904ea39c268ad7690675344e75d827721f5264e3a997b88aa3264c95085509a234b744cf478d84564ea4125874e8ddb1bc437386ed0dbe55b2320c63b0c821e343ae4d0b80320ff497e4d09a56606ec0d48ff493f30de44fc46738ce661a24a9c05112a5341e1c1937c99c3036c670495185ae2542681c0511c3d340616d935c99cb0df48ec4179807a05e229cc56d0a7105de0538176890b5a9c2424899809622623b2c6750ec9338e1ff8e50875719641d548d18d1e23422eac6fb0ba92fee00a923095d704ec9ff4a4b82022e9a1e2c3db0789292616d81e2948f) (q (ReplayFast.packedGroup 6 0x13ca318c4010c6248e604584f2a417151c7ec4df99fba37e47e743a987f20ea4b4150b9adb23dca82dd0b91ad93f3e7e781a70336416a8edd6ab086945fe0b0834aa2eb0954585454b8a960c228b4c14924c50a56326865f05410a3614682950ccd449e326865f053d43d632893baa10f192cbf24f23a10e3c8a874c3f307a943063408436a1770c048ed4faba1d2449c1768faa852f1a8c8bf428f852e0a3a83dd0f522ea16cc8b45071977e2d8cbe38afca08b0db41b88a909f1b1c0c5e84f79abfa52a491f4a2180a22882791cf231ef204fc7c6503d8abe05ea7f5c64b30dd3dce016972a9df33dcc0d38ef89fbb3f740cd81a120793f767ee81a720f53c560d98fea9bf31a8c78a4db3800a0a646768deb1bf228946d94f9187e64b1a724c4a90bd5250e8608f912176250c7f54a4f9c92293a699d20b04dd14fe329853e822f045c69944138b5a104a44ac183112940c60d890449e2b3c540cd81a120613b9e0268ee69fab038c1f589309e2b41c40d38fd49c3300fc071923894af038452b4a4f949e386477e81bb1f99294e78a8a56912b294c44a4fcf9f9e06848045269833606940d39068a10f050c8434f1581ca3c52924c033079d491eb318034a47f16bc37b523987c624c2841c2eb200140360b880349ff717445b04ee7809e012c7734ff980ae091c0484f879ff63fe4177900c94a7294c17582ed2105225644a8f8d05d23e1a7fdc2eb05da3fea917d22f20b9416690386e927e14016802905903763f3a918cf4320ba06bc8055005836a06bc802522fa132066c8054a2b9a123d6485b81a32049280e5018a2aa443037c0698f68a43f00ecac7521b84863d7a908cfd7034a419a906c02b241700bc0bd51eba0fa3dd40da9196a103038c8404f23828a050c09d8fe29dbf3c8c76f51db804205ea8eccec92bba3da2585c0531615392670c8e490352069477151a183a611d28cec37915fd466e101833d060d0cde18c8336a1d743ac8de83e1235143ae1f583dd235d430e0e981d52d553cf606980df1e79428e1268253060d1d3600a83430e9913fe27f8524a137414c78f81af1fe942560d181a71e8142367b481a32065421e0a4813d1efd039e02980e70121420606a8f68a0ff46542bf918c9ec73d8c7ca4a57a12a295c79e4f0d9e1a3f840de909697fb19b437d8bfca06b3d0c84c81a3201540ae18c95d2a05304fc7c14fbba0e63eec86749218742057c4904ddd8ea61a74b318ddca0030514a71833a9e2b035c78a4fbb833640ca114c22924560c3a7d2c2391ad93bc613c80b49d8f0f7c7634a2180963bc213bc27714413e8e07f812c9a3b013468e4fa1a082068c7bb4f9b8356068c81e4f818356068c7c04e9383463a4a7b1cf8303463b82186c5af0c9a1bcca06830c89b3014426c406b828601aa7afc3ed2b3d3d762a48a6491eb1eb447a4f5b897204da7a7ca13025d04760a294e502392946383920a948729445214f3f8932287a79cc15f2bed24860e980908cc30cf4490464f8cc2193c21a4a2d8a6e28b2417c3e3074620ba799c01505fa1bda797c04f00963c2a792d10d046644b2791c2370486421a76fd08d046a428a762c1df24b93b0617583729d7f199c28a929e876f530c1db4eb9896a1bb2759c1492ea93a8e0aa8e1e9d43090cbb54e778476583273ac2912d1139c68588f530346407a735c72f098939267e9904703463c0270cce19036a067c0d88ee49c33293c0ce819b1ddd2b1e5548ac70336068477b4aa99c322b1c5544e199dfa3f340de904e9acf27240058013105d28465088f391cea09ec7914d61828a1e6a222d483088a11047b244439dc2110c7e04d59847608fc87649119222344e74f8d128c8f08742a983c30c8d34c633a825b080a1a5c698888110c6232493c86c7280934c636886c524e9345e45388aa997f0d041cd409d80a6027469a83b10069127623c849d2c613166078934c98ab0dbc12e867525be0d4a409cd3510252fe60ae80f712092fde2d4867f0ccd1b0e12e86c297eb09741b7921090074f9495d4709a73e283499c870907f60cfc6a34647818e1a5c94a93b71006191cb634bc180a639225dec03b2b212e9602c83f51ac12e3e0ef85db00ae170c7be8d3530a52dae0af84ee84974384125895e958f06745d24ac58116601a560ca7305762b82114c1e70451151e09382f70336068c782453b8ece14d42a38ac68a6b2b1429a853b15812b16566853115892c462c0907289bb0fa426e4b0b81d60242577d0a522ae16048aa484d8b862132561c0570496024254dc213109a0d1c3a74a558d161a243428b188a8f151c5614a5194a214d429d8b8e94a32e5c2a38b9094872e845cd8531172928e675c8a3904ea09ec7574a3997f23a8a421c0c7108528aea6991ba944f430c19d4a2584f628862d98ab6943b022404782d0942f417483986a320fd284668b8f2504ee39da504c1b9037e3f7a501c5790aee46d24fec38707122b6a4fac9e518765bf45fb49e5ad2e5ffa4f0c38306fa0e245e0461796220e1c57745e3845634c4393861727d2178a24fc49f139527762a18c54892f316424b49d9805a00cc1374539811e022c2774497892e14e465f49d7977a087458549d38712297a4e6c38915b917e6381836d0bf1271e2a18c1a938b0e048f544f18702150c0b584f083b30b7410641d783b2) (ReplayFast.packedGroup 6 0x8c08d95ab0a4a3e640c181891df13e660118525023656ac7cc91cd1f9f062c0c289e89f33149401192e10cb6502c392811b02b64e043508f99071e0654083812526220054274859f0e9249ecb2f8feb0b864a927ccc3932815149601192e10ea6046c32a85250312056c1d08f392c3204922cbc1830a8d149601192e10caa1c9408d87530a4a062c1d08f390e8621ea292c11b02b614942cb8107024a3ce61a083a0958f00c41df4597832a149601192e10d42165a08dd3ad02362b1c29281871e72008c77cd1cd13d12b1e08d8f3900464e04a4390e9158e10947d58fcf1b4f06ac0d38efa958f008c79c859f0236149407886a10a72030416845259e72046c29294870b2b061c2a345259fba008c08d8f991e7216549c086a121d2521cb558a211e1a18c4212856d1df23eac2928ac7048200fc6d38faa9fbb008c08d8f991e724e04350859f29a2521c9ac4f999e72046c01193810d421cc4a4390e914423e641fe80f308ea10942b682831e1a0e84a5d8ef91f562b1c1208da781c2369c4984fcf9f5614948d6903f128a3f227ccc11b290e3e6479cc0231e720e4ca058f1c9e73008c9c08f392bc6046ca4386a102fe0754a6892a69e73046c01186a125c23f3c3258659031a075479c8430888b1114a8a94829f9f0ff42cd94cc8b2b533c079859e8237165428a85950332057caf1811b09e53c760ea84c69df33be478e4fab9fea43740de8f1e9e7b3f747f94f2381ba037c89f477f8efe1df2473c0dd1e791dfe3bf86e9287120a6414911c8b2b008c970865b28161c9435085970b2a3c8c1c5838f03220664296852b0a72485c7b982d111ce5552791c6a100464b842ca83f90b2e0e840b084ef0a5a0662473d7192926239a2cac6590c963fac21a859526493c367918f0c8b2f19643258597242e3ce48ed45978b2e166ca634fa1872606627ccc3a10e8a4d62791d09523fe40226d3c143027a3e0a563c3e707c2467a554c14302923ec24f4caa9158e1cfe7ef81a720f9152e7e797268047152c01181830a96008c0c2815b0e7e13ccb40811a8e7f152c0118185020e056c092873f124e13bc44ac3fd085d1cfe392855b0b1e13a4217840f252a224c51d817a88b727a4856402388b6521c35080230e7e10048dc845b247248fcafd88949287369c7d5473f80461a844a19239247e0b442a5873f0b1e1644aed93589287030422d489581824e6a39fc023098d116e01185150d42116c2c795628a2b14b4263445b8a96008c0cc91b90302046e1fc842e808f3e8486f40238a96576c3a987250a2a15b42ad85910b1e162c27484eb2672027ca43935b1ee605ecaf4802f01fa04540898a2112725c640118f2314264a5405f8f930e7e42ec108822f1f32011c87590811261011e7cc8f23144242f47ca88951286046c3d892d708b603649968f108047008c3a28743008d4d6e28a9339290e152c2c895db071628aa9acd2371f4240d43519326a6734ce428a534fa67a28aa99cc58b0b22066228ac5150d424c9690b96aaa11b035406d8e8290530c6481645259ec2068c81345158d42149420087450a72485c5b5939b0a4a152c3a986a1080213bc9308b6b26721d1441487770ac60e8428a828c94a7144cb8048298e8a0e6a246c3ad091914962a59339030e485c29c9339290e4c942a595db0d42158c27c94cb05a248dc529908d12aa15fc89a8143039a1f144148524a68b030462c5339a64a152c2b185110331191e1c18646808f52b40238ca8a64f423486753258a9605fc0c08f39085d4c8e1c887489f532f240638af88a97152c2c8858b1f525cd4ad58546a63342947fa8319211d468ead58a4e9f53152c2c58591032527ee35191a28a971a8490b96ab098e1c9490b8539286a1d4c3508fa901820b442a593190e860d04483887b07f24c8c4fd8192a6470e440c6971d0ef54c662638fa90e4a521c98c93ad0a8d4c6629c9435098e0a8c0c687490dbe47bc2b15315881a158a7d4cfa90ac54c4e09d814520253ea62958fa8a623131c0ad970f09de005420087489f5347bc217977509120fe49cb4f97831a5c726d3cda71f520ba47cb4a5994b25f5a983c681053d4bf609e814920254b7e820900b0d4640ca52bc6a32331294e52b8a52a58f0c7418c9150a56f4094801831520254ace1a081e2a54f285c95392310d4641040d78f76a5571d2408495e0a54f3da483981af206525664ac9078808f03c402352a3a46e285c0cd8fbb245e1a8c82052a1849e4de2905d20b20a63fd40d890b6a4c73ac476a86a31d91482e905906b034a3f7a905c19f26c9472603d807709e944d689a8faea3731644a6051359f961a8c7e1509b833a3d624aad1b9228a1a8c8e4454b8d4216ac2d496bf1951151e84d85471e12068c7ef4547833a066c77d42f7a416151c4aa82f68613152c1849263226948de91b9098a53b41dc0cd90389f3714ac94f4e4b81fe392a78ccfef03763c6277ccf9b1df125ee329897aa52b5a9c938440f885e00b4207963a9a6f49c40c78d368157103c05552938bd65a840f39232a4e3193432e843083b30c2c0ec8306a4c70ab488341178de61bc408b50e79b0e0c2a7f9cff321b606cc8284be38e2a1c5c3898be29b4f3eac17782eb21cd36862d58da71b3636846a88d9515ae126c18c8be2944301345105239811e48e291fc089010a))) (q (ReplayFast.packedGroup 6 0x408c0d190b489bb036c0e687c513825072198c56913a606644ee875b22f242ac7da833122e603cc27693051e890cc60a580e307d201ac0e695df0f8a1f1c3d692832956137480d8331272a45324eec1990e7e15a451f9487272a369a3adc73f1afe274c76c94f506e22e0a39fc9d313ba15a439f90ab0eb6418c61d81928e7f1d6c0c985690e7e15a43ad8b3d13a65a4c5d04c3bab56066c80d473fab561cfa59ec75b2f3d27161658f388eb7271424b85692306274c3ad8b3c974353d41b78c188f275d74623475b938a3dcc906875b01821a046da8199003e041c01a475b938a483424b856913a65f9c06086810332041cad5817b2e06029c22991ed056e27d43c9838d0eb6458a4e2c9d3174205944e24ba18ad2274c3f58ba1068205bc2088dd0974315a46f18265174207fc9524ba181825f44ae58198938b27144eec9dd1962154c6344b9f8bf627b24f2d0211e325e2a4c5c2d306151e4e4fa838d21664084a43930b23391d6e3ad8b9f13ca262c3c94b9f98760db45d049c598322ad41b789c494f329e41b88d1894f32db41b78a78938b30644e28c92967b30641b78ab48f2730e45cf96af16790b5e38182d70f254f060428474a7770a447cc4e999e1e034c74c4fe382823f8a9dbc24329713f8e0a68fe2a01f052409e900e9fe3413c0d88ff0a33b46741cb53b5803e05ea73fc0db01aa39fa73ec0db01aa39f28cec199020e46721bfc37f23c14e961fb843893171a1c4c58c1a99a7334c60d539f8e4e0eaa9ced1c114e6252c549539b8bea30728d3c70317192d468d38b509d6b3ad474883191d55405e8a591110632405a9cbc1a503523bca8cec19929b60a6230bd19d0c2d4e2e4fe886d90da2d9290dc14d24354e2609f8feca6ff2cac2668b1e8f071c043818b8483d31e0c13781e903c54df61fb83f1076147061b7837116d146e633a91b893a715a42b949cd870227341b889d2a36f1beca1b51b38e2253ec39b50c99cbe39642be8dac8ae315c486451b1a36658222b9c57323810d168fa878b18a90d0e1a28342a1a31b7c3738746a19343248db85770af246c2864d0d121ae15d486449359c6e1d1a2b8c57112694dde237846901214d960f0824d28194d761328034a36f46dc2c091bea38343648e08577238d14662b48518a6b7464c2be90b6a367550c86a857b219d24d68d9893521a515ce9ad935c8ae315bc2b98571218d46ce2be857f23654d7686e857d238530fe3128c3ea6b715bc2b990d49a5736b472f8d730afe068c72696731a554d6678d81bb1fe14ce600b8ca4a64b194432c86bc9bff37fca9d5311800a0ecc6e48de52b5a25fcae252b58e224a028d3c381234d41de00283b30182337281cd0392ebe41da953d02d208217448015247a41a3dcc0869246a04340840d281a31ea9408681081a91de94a7677d82a920053abe07080db1d5d4a560ad97a2a47f10041fe86be912b0fe444a5239800a0f9c1ed8e3ea3ff0df43b051f18a6e150462f51ef8e062e0a8edc4170d790d0e1a1809092a30df44a851b98ce22ada8d3c389161930fe30d96671c6d2d4661f837d16a1467e2918c84a1d7288c51b466b8cd6548a205c40b086d436e18b8fb08817102cba650cbac36432c86785732375432e2b8857f21b942f6336885ca0871cb43be4f4d9e9a410c81c81a31edd42ee3369651176142860db8f12a12b0de41c286168ea31d4415382ab1e6d40160df81c11df53f7e8028fdf036206d477d4fdf9e1206ec7ef50059eb240940d7906a9dd340147744ff390620f1a7f7c6a129792b3e01680ce94132b3c5049025036641aa7d5c4a92d41369e7d58da72e293cf635096b89e2b120c8f74df9a32a40ec0dd8f708a9737e42a58f3d1fde3fcc3518f14a0a31bec94d401f8172007a478d6a711e121161ee88449e8b3d148504fdda7523f7273bc1451ced13c629184f09f471534c1a48df8cde237a455c66d11553cee38f92b49c6704ec7d141f9846207e2505c40b2fbd24ce5058e328c47188c4994eff8d164f52701c2092df501161fe804493ef0e0c9db48fd8cf2380a324c6970c911c4e38989f68d1f08dc47e444b8d1e112a385c5370e15211606f8844925b03944964e078e5e381a208c015082137b63408dec9b7b19946de4ee99e763ba40d88efea09b423c80181a31e6d41261c483810c2d410e0d381ab1de93e2ea7a82bb1985295e52b918c945b47c42a18a2c9d5302446c3898499872c8c2918b20998342440a28f8a98d71c1c311874898af09440f549698e52315c3a4862312d231aa4a6c94d13e532d61fe91a098673f24619915a98db1bec5e84c6b87de13223f5cc910fd6324a62bc7290dbe3aa426449fba34e27ec89d473b88021cec2794c3385da440a5a0c0df16812b3e83e9197036240fa303d1bb297e451a29dc3eb0c0d14d629d8535159d2fae6358c6d18ae30cc00b8bea98db31b46614c6b98d632d42a28cc09fe7436c84b86a321953fbe82190510d4641227eed0e1045a0b740f14f99849a084a499c20512653be6335866f156d084e0ec82128e7f1cfc94e81a1034e3f6239fd04d1fde06cc86b46318236414c7fa81b321b91496127917e82371cfc0cd81a1207d008e011811b0a4a131c0ad8f9930aa0614ad58ef90a4a046c0ad84c72d021a8401193810c623e64c2a81852b564a8a7cccf1d0a4b) (q (ReplayFast.packedGroup 6 0x9dc71149c99a7a272407f8d5e99bf16a437286dd0e8e16ac2398a7b26861a846758cfb1aaa061c7158005007e197c32685af053e281c6fd8e2706922b546f28db124da013c4b783d30b1a0b0cabe82a904f259cc66f4d55832611cc213819099cf33ec6cc80dd19cd34feb26849688e700141d9927108e600141d9865d0c9a061c21a44738282195432f86f308e60e3c957956f2d8627d469f4d53897204d242bc005076619342d7824f281911ce6a997d91c8a1cc437286dd0e8e55bc12b92612de64fc456a8d2f199a362423988569aa733ec6d180e51b3105060a097b69aa30d04b9e414182821b9436e874714f616a42d5846b268518be0298a588b1b38e400241418dca1b743a5862f028206142d141419aa218bc2b683412b1639142d585af1fee01940a095651bb6359c676858d071e354c0d2819b1b05354e6a982311aa9359e002803f0f2a24c44e08da31aee58546734d518c5e063c2d14ced9b2608c46ca458d800a00fc0e689310f8a36c44e08ced0b1a35f269ccd9d02963872317c56d1ace168c0c3862e93931cc40028e1d139234f2317c7310ada00143178e5890af38ac3988005007e4b5c49888571a0a3692239c0051b6237cc2398d38828338f40a04bad9aa22eb46d24e45800a0f8c1f28e449c57568cad44d67800a39641f28731000a39647268d4b1ace33f269fc731000a38ac69f957f1b05366e12881e29aa305340a58d9a828336940a08d509bb7013c0268d549b7f376c1188dbe9b6308e41198db097572eac648541da47e13d2a0cc4c70661287e2e88a1e94670fb4b3c4a31992228c42f88a32a82f25fcb838ab6a7f7195432693fb0d714ffe03d807923f94feebfb86bca7df1a6c33c93850149464e8c685812325483e37d920ea56f1ab4c135243859a4dda8edd2b7062e4f3280dc13f02923fd2792c67923b6199a30ac2cf0cb6194c6a1861d0d6e0fdcbf041e58ca6079430a4cb18eaa490a0d4d01b1e49067e65881a9033e3c2278ac5671e2a15a29f4c0f505a140c6843829921ea1fa410740a5814a199a80acafd15ea133457c4fe581ee48ea7e8d0151fa240c47f24b11962241d2963d11b258e40929c4d18122f615ec8bb5061811a023c1a54fd1834a067c7e85015a14e40540cd9060a25f51146474297852e44ba807c6bf29b21af271cc3db07ca38e27f1cfe3201e4e2484f53e58d36159a8b8d24b07a10a5e14b9170a7bf1c44a8e8738a38b47148da5313846e1362814d31320514f5601d803f1f7d4f3618e910c955754ecad68aaaa78b42346b08e9ca38b1a8c8e244af895e08b29e1c69505611d463a8913922160ab47a14dfd8e52593c26246158c2a499a3fbc6531bf9185630a822c895f0794bbb44a5895e1292141c7f705053f8e0a58fe2a783139c272809094a3183452853518e065fea8a5c45715013ece7d9914aa1ef0944105469f8bb21a7a5a1c5f50bf62d0a7d9cfb305da43da997c3f7234101fe340807ea53305842774d17a51e18e468b520f8bea603c94c88aaa3ef447cb3f911ca3bb4cbc55f51ab9a860e62431c7070c424d42248c5f509211c6e38d91f68d9b096c20288630d9a1b448ee948490c7101493c920f10c61b2c8d553a18df6603a9cbc46b0cf210da40ed3c3103a4e5623582d0a6cf597c3a751f78e3a47da97ccc87002e2f4a142c66f0576096c14252ef955a005c5404343802a0d0a39ac6fb0e690d0e1a1874aa423351c79c415382a653b28fbc71117cd46fe38897aea35f02446a18614a33b1c1c3a3517d8412556a8bcc01527f64d9c79c84eb1a8d2316b8488c4a2e70b6497c431f85aa0c7a248c6d72e12237a189d745062612428a6c5f52d3d450eb9f821506450a3e340828f0869435e374874a88970f0c22550b38bea2ff2855c651086141a606c9712a0cf1c8c16c88ae86ff47dc1bf4bb1a5f623345d8506384d60b840f542ab85560ab488446518ca2196435b504b802a0c2c3748748a0471a8c8d74edd8dbe1b9c3a44a5794ae44e2634cedd18d242d27e6cd19208e06fc7e65021a7fa6122160c0950581407e01d93a11495406e11a823f2215358684680d31e3d294e11f80d71ac1045608a8a529fe3449c79982989d0b00ec01c8e849faf313c2668c429f6b02349e04d33814e34ca7b7cc21099a30527a9cb7f099a2e2a4e9c9d3209642c40d88fec9e073c0c7b7901f035e3d4a7b7c1b1036a3bca740ce811edd3bb67768ed903623bda588cb1120a53a065018e809edf280c86a4f1984a2084a30fc0dd047e1e8230ec61f0c3a02420f0c1e12dc1026e04b809b1d05246e48d907c9e073c0c83381bb1fad246e48d91469ddb06d476c491b9da63f248c18eed22b51e8613c87a112353bb6525944912353b766348ff09db33d5c83481af20453b3e1fd8ac2889f4e5c2274e939d26067c9774e93a0d206a47834c6998d249a47ed81ad1fa53a0686e8575219d34660d981b91fcd32c68298f1f036a42da634c19f0336408a4eec19d03363bb24e9d3cd24211cfe7c08edc86631cfc1988d7f092d0cc62b4833103260654ad5948713d10cc62b489d3066245f486b91bf029627740c18ecf01b607343e289c12c4202d47b782792616450a61dc26726bd27760cc948709da3d32198c73f02e215a419895ab13b92e8616489b2967b3a6c7498e8093bb033c6d3475b9eae) (ReplayFast.packedGroup 6 0x63410cc29d043218bc48a862f000a00fc6d68d4b1cd233f467d814307ce28f4a3f97eb05ce09c4a4f8cd915aa379248accd5147923d6002803f1b5a39a46f2931119f623d41f387cb19b118be6758d4088eb39946d685771cb10a76213852d02ba08642d485af27ea0a7423a84958caa193435b44758b5216bc9fa829d0b5216bc9fa894c853b1bcc1878019300233acac289c9170508660ae852d0caa193410c82270d7225342328427224d089e00c85a90b56125431442198caa193435e80191bfe399472685791b59057614e814102ba062c0c6839519aa0a546758a1a82bb0a740a0815d0432063c0c28ceb147a51fc50992dd137d08660ae829d19aa5d6c0a08ceb084e24520aec29d028233ac53d86e5053a19541c7877b028214b4213978d0321050614e8141031608641ca8a1907263354ad686f306164e2c7164141800a0ecc296829d0432050469b815d19aa5d6c23a415d8032195437985a90b56600431497ef2ade1a84b7c822707ea5fac31781e314f205720a0c219053a14b448f8a7b0caa193435b85a90b5e05044a6ce69003200141d986f30b5216ac4bf830f13922e8a48fc0190dca16a42d598010c5255bc1c78d630fd505766ce8cfb02b911d600c86550c9a11d248ad5211435212607c83fd1b090a76424818b05390f4e1e98dcd047e373a14ec3a11092063c42b958b05391256bfb97b48537197c326829b000a0ecc2d48494920b051480f44658de616a42d78465042124061fe84f691df10049df91fc90931954326884911c7193400c86550cbe1bcc2d485ab0c521af49fd96a30616094414d95ad10ae0634b838a7290af00642d585a90c524fec32a864d2f6a1af2424c6b90b1905767228d3902b9163600c80b72a7511d635b8aaa816f00642d485ab19a202da232c857061505760ae8ced039a1f2442484651b7d0576002803f00e224c442584651b4502de00c85a90b56569a00cc65d000a0ecc3268475087202dc00c89010b3611d40ae805300aa163223ac01902ba062c290865f0de616a40c0818d255e26d423a830b088e5484ad6897312ae23bc48f82d906ee1c04178c36f05e111d600c818d11c602dc66d83950c9a057403c865f0b5216bc14f820d143502de0ae805300aa006400283b3016e11d466e858d82fe3b6c4a68d8b1ad206bc68f447580321b74372874719c611d205bc15d0dca1b743a394dd0d421d2c02c858d00aa019403c80190caa197c37985a90c9a16bc0c0818b031a4abc23a8ceb053e083418783910ef602dc4828deb1b6e34f46af823917fd241603c85af0b52083402a806500a627347748db91b0633cc11c87a088eb006432686dd02ba1b943a394dd0e9619541ca86bc82bb057400c890502be240407b83fd0b361b9436e80450e92333c23a4905af6e057600c890101ee05741fe890682bb00640ae890101ee241448a428985123882480c88311c700640c68d408a6b290c29a836b11c50a2600285a91cc633e45128dc482834fd46a04021847645a200cc9010b5216bc01086f30032078c9fa865f169e4d7cbf5401992021b9436e80210e9233ac00283b31a6e2404a3f86e50dba00843a48ceb003200141d99271000a0ecc32e864d086a0124144401992021b9436e80210e9233ac44189010dca1b74010874919d62d3c3268141000a0ecc32e9553086a0064a7981550172061c08b40219202050437286dd02c21d1412980212b162e9407c8ad5008a387c00283b30b5216ac4bf90ea974b220c01081410e8a29eeac5818f147b0a5450d4021868219340a0890104a6058400283b30cba0084aa9927107fa2f04180c037071e28aa010c90104a605040b080050766197432f86f30c9a554c51e8a7b07fa109c1808021071e47a429597c494f705044808253000a0ecc32e864d2aa61d1432a86b705a128f6480947f01820a5250dc0050b52389c7348cfd144a37224e4ce271a960bbc6e4490187420d040a080050766240493883fd19ba03cc4e4980b120d27260a087451202193432a86b9000a0ecc9388cdd07fa53340a0874515aa561c2d585ad0ada1384b948d89247236b44e48d4a92030e8432f864d1202109c14f81410e8a286a480c00507661bcc4808a3d1a6e0c2a51ec9011a8205043a28a3d0182215a51ec00507661bcc69b830e920324041d04289830e0a22480c005076634dc66681410e8a32a4bec8d410b5214b405c80bf030e29ec1a393c1120228f253dd435275a045a52cc27504f233a250dc85705392726002803f19f6050c49848f58286052469d4289800a36b47268dc91a96363c709823b11ea0a2214ec65f0c9a0a7400283b30b52505a480c0051bc23722441c005076649c20a0c1412f6d18be5688dd687a708d41198de882830f4c0ac8d510c5e05040ca44959b26220cbee8ab6828318bc1e9849501e63b6c0ac81410dca1b743a38a7b2192095c4828ba5006e385c50d894d1af118be1e98495031e056437286dd0e8e18bc4808905020a03b452c462f80aa18ba4b7c34114f1240648280ed137d125600283b30cba193421a83d3000a0ecc0c7927088e739742be8e5487a7337c8648d5508e605040cc85a90dca1b743a38ceb0b5e24044b789c907a6125483b8a06892b240432f86f30c9a0c3c14d8a7902ea08642b184951435337e66f8dac84ef00142d48cf11b6e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x278430b44658e02325a14acc6908ca0a520a0c3c3028129660c2854688e311c430c8a3f3096048c6a145ab871216aa521d1c115260db45394a3d90364ae438e8bec83fb07f40f142d782ca0b5a4a8cc17164225445c04a3b8d121a2c5894a378a9215346214a3182da4032512c7172881288e477874a943f4d9c1d04a1ba5f2305a25fc4bf19452676193899c943304ac9534a07979a31bc10e8b1a93f34c146d3444b8e3e112a4f8c7011931210e1c4884293c713b46d349c9821a49b49a49234937f59cc9368da6935759cc6d349a3871e47a24c9cce110a500160028cb0931b001495b497f800a3c924b9c00527dd029600280a4894b00142524153800a054a147c005051d25960028f32851b00141464957800a491a4a6c0051f35248e00292aa923f0014a764915800a3772480c0051d7d204e002881291eb00145c7487b800a21ea477c00512451076002841c91c70014c2948b7800a264a451c005116d220e00296a890af001494f44bd800a12f23d0c0052cc51e26002924081930014064473f800a28ea39bc00529590be600282f88def0014af046f3800a5862378c0052a991b9600294ea8dbb00144c646d5800a53c220fc005083d1b0e00294a4885300142144109800a0422333c00524ad197e00290cc8cbb00143334655800a1bda326c66d04c50d0e39483428c5f22943544619867a0cfc6ea45f3818e097c4fc45f189da4d3a2f1c21d209917861c1975885630aec15845df8df6329a1d4c6530cb61ada1b4c3a906d11756095821d1ffd174e10e8f3a82bb1b540ae45b585b2191a2d9c7370ba61ce22d7c4ed145516b664d8abf0b6a2cb22d5c38715ed0c4e37d980f118e21bc34285f5062617522d4c54f21791636a9992848a8b2d7410e8b988a3f1cfc74444bf97b64ce460f44a1894259840d581a71de512867b590d2893b1d9c82444958dc6603a23ad1cd0a8d0a5663482951f9a49a47e9429f800a032414f44738e221cda232c1ad1f990f4e1e98465037206b40e08efc88cb0f4c749904f036a3c6a1e9c3d308ca42848234465834206ac78043d39d2642d21d4c6e121ad067e1ba819e85af0db416b433782ca3bb2186d81913550a7630c976483cb5b5c0f2429b864e40a214ac1a11a310a260568d6084ef0b6490c4049827e0122113c6df0751078614581e0843309242f141f1891e228a0aec71f094101f6296807c8283151424e40658cea1b0a024c235066d006611d8964800b0064002807b00ee019427b815d000b0124002815f00ca006448081f1028212520f8c289009200140328cb48283019400c88ef000b09dc0f88219028252740328049003200141d9865d0b5219342d585ad28f233740bf917105362eac14a82268537001472a8d491b1a38fc0a3949884ef050402480050766374a0f8c219028252740328049003200141d986f30b5216bc83b927119ba281cbfb89a32b5a2e0c08bc523170102de06e87a080cb0754024c141003200141d985a90b5616bc08b807900ae01649ff804915ae36a451b8d9f20ee0832024c11700324ffc03b807900f602dc0a08005076616a432685ab0b5e019451880490afa41dca0684f700324ffc02c8057000a16a42d58dc128de16cc51b4049822e02dc00c82770092123c8e440658032045c9ff805500a635bc0d18d26809300649ff805924720154032805700920504002803f1ad2377c71d8e5d027a08dc1d185d11fe61e2208bc0b70282006400283b30b5219342d781f124e20ff483b959b022e4efc27b829b281a05846d4830d1b3e4b345c24117828200141d9922703e249c41fe80b7003216a42d5829d175613dc0aa8d2b022d0a7600c8005277e13dc14d81551a9235bc0d389451cc655c471f429b80325f4a14ac5f1263d089e0a080192a3e527464341f1828202dc00c85ab0b5207c48648baa83e3089c0a080b7000a00fc2d4864d0b5639746d48e5519f611cc1f2814b191627c4a4e907729ea07c42f0899b091e22c471f41f18b5216bc11781f1041a371a113c141016e006400283b30b5216ac2d6862924e211a467597f718060f448648bad07a632346238e410746266c1e18cfb0bbe369205bc0190dca1bc41138289016e163c9fb9426816f15b4235814100324ffc02c805700aa00141d98cdd0be602dc91c8065000a00fc72a8d6f1a3a38fa13bce1700324ffc02c805700aa05042d58e5d1bbe38ec6bc8a1e844f089c14482770b1a193432a86b910920ff46a1815b19aa2b4447a4227844e0a260a0888284ef05042d1846b0b19086672f8141828214b400c807700f613dc0a0815d9c2e00649ff805900ae01542d58e591ae6288c79f8e4082831bcc36e86f102ba1b9410c81850a3e062c0c782770a5a00640a08dbb19d6006437286550ef20a6c675958b052a34fc144429baaf211d464842778432062c14e821902ba14b400c8005007e0ecc37286f10cbe16a432685af0b5a339c14f8d411b76215c13b958b281a08447be8bad045e0b9c0908035012633bc91c84bf1bae1e54ad5862f0f3227043e380b11b4207342bb8cf684ef197c326829f0b520a6c6d9828904ee296455b8465156918be002803f1cc638347af8e5288cb0014ada857713c50a760c7821988ca086414e862f072a2452317c29d0c5e119632f864d053a0a7c47184650caa193435c894c853b) (ReplayFast.packedGroup 6 0x5a1412a82c91a5e0fd4395869d2702178c1c783930ea603042df88e303fe493469a84b909521b0c0b145bf8c661cac34e85e307160e4c3a99737054210d42df83a7129a108c08481908c6710bc21b85c32e6d17362de872b0d3a5a842f590e104ca0a843a98265083e22222dec3ff2d0e0eb4b5081ff04ca49fa1d6c2c90d3a4e043a9923b0aba14b49269371051a238c38c40b38e561a748e68753002a1ff4b9f85eb07ea5a141d683070dba078c9e882dd016619fc2de40b3875a0c1c9e887fd2e7e095417391cd08c2116c181904d06323bec7fe8e9504f6025405945bd8b9a0e9c45143ad8ffa5cfc395869d0bd60fd4b428255239a082431985bd08c21cac34e93810ea620cc00a872b0ea6259408493d1075a228e48a8546906700540c887a1167e24023fec24712bd1b5e46286d68fd73ed43c9ce8102f11dbe296870989da064a358c54705961a749c08753241a34cc810973f0c161ac438689008d9b066c82b45e387160e4c02a805300ae506c3668c1d1256178c4c146cd871e0e4c1ba898f2836280449b825f05b21c8410e869108221f8c3f0931d23ea0c948f0805700a6480c0d78f0a8d57175c99144d389961cd2228c97706e20db454b42818cea2d1cb58828088230e6c1d0837525e10c8e49c87070b9612dcbb182f925410c7e372813682f3114455a81791832134c9c786e90dc22f549d391e30822324c5918383063e4c0c4ca8c8d188e4cf4796431f964605e460c8451156a2f541c184d323c60c8c647841119260c7c623933d18ea4f243fe432382f23064228832289a71044649817907163062228c4d308a22e0a269c17918321044649838b0822324c5919303191a3f74c0a8bd488a305e460c845102ea31fc1b88b2304b622e48f988c91c4a1e4a228c17918321044a268c92882305e460c8b2307121a5445c89f30822323c22885211afe31fc2a7876f11ae32bc43884d3156a099c06091ed254a0adc0f690e10d52114c8f394c7085e35146de8ded076625ac8f785b91915134e20884d3191d11462088c8f08a22ad4269cbd516460aec12d8bed188d11462088c8f02f230644f98bd519ea47bc38082db0e12322a208c4110a4205e460c8b2307121a5445c89f32d2235ec55a8c7f0a9e1b34623441193e605e460c8d7f18fe153c3b3841117060b6c22888d713e605e460c8d7f18fe2c8c45c9691156a096c2b38c472dd6031c690975c88a32c8c34a921d17a910464f98179183235fc63f854f16465a44b5d8ab486475a4455a417982f2324c2288c8f17aa3124469878b23ea1a1c1a687eb17ea2ad446b841117062c8c12f889b09a6322c9c392730a42140c1918c7e89a705e46498451191e2f5462488d725ee1a1c1a687eb17ea2ad42088b83141a45f42f6968a89a30adc419417982f20ac4355417985622f546488451191e10445c18ab51646228c646869d0e56380c4998c7500460c3409590371ffa134c2688bd5025611446478b230d16097c16c8411188e031c4fb8efb1a4605e2499cb23114632349c0852f0d3a0ac464886fb17aa1c5c16c88b92f22311c63f89cb25e9228e1588c9117aa0de416c8451191e17d471a8805114604ac63a48a388222e0c0b2816b126631fa158c72517aa0de416c8451191e10445c1801527e60d040118b230e9213942738c4704be1a2c2f6824b018e228c1a9881724de4bdc1588073156a3234b698fab2701228e2088b83068227cc1b78ab52422351c490943304a2062414c450d80464fca228c45119262f5416c850d0d3622e41bc88a321c65e445918c470a5e31fc97a816b080a1b443658860914711446498411170627cc18688a306de22b455a48a397aa4b2c63a450d93e61bec3808c910b8a322a228c50d08222e0c4f9834108a23ce40e985d7171e1d3c29c8baa88a314345ea837b056e0b2c5918ab50d2a0dbc63b8df708a114363b3834d0fd51146157928d19663232208c8b916465abc1bc8bd4864700544f98341142610441918c930e4a4fccb1c8749004610046478b6b13890c8e5ea89f30682284c2088dd10a5e0b6438e83230dea14740b2850d16450c8e4f98341142610446e8801506460f0639488a286471d9c2b4431f97aa32441c58c470d1227cc3968d0117061bec350871705aa0cac5d088c9118e210498e886f2d3e5d142f68c8d2e7e545c34e94d5063e08541e095310a5e0c8c63f81bb08a12e869d388b913e647cc3ae8ab50a424e3c13382e323da03045d088128d570dbc33a825d19221bec35549cb8da2272a601c8b52d3d2e7e3888b9f14812fb61c3926b11512f0613a96de975b150c1c0836d141e252c46091fa8e17148c38540a5a70a02925d5d23f12412e960ca8193290e4f4417b4ba384be1c7c10e92d4912f16942fd889690a321943c788512aea16140cd92ce9733139427391aa934f04ac81b89a709da04c486a9075033a3db20fec2dd03f9257e870895e969b0e5451542f38e0647cc1b882f2968f19d43af4b458d124ac2564cac900462b325a1cb4318022d2c2fd8b4c96872d1c5a18b44971f0054394834127e21d242738e36884709a49ae44158846105432e4b8589be138c6a14b4f852a4d8c1e94b358df654d256bc19d1ee92b5698583a095a31afcafd83a095574eb44fcc9f90c6129ee5599211170116d661a8cab18be33142da8b348c2f)) (q (ReplayFast.packedGroup 6 0x17b461885cd15f22f24a948b5e8b9b46c44ed852106da4a6c3458ada8b4f2a6c2e68a8306de276a1d5d1cd003a178c1c782b706ea0b2c16782cd075617141898a8304ba0dbc2d385d52a32205c3ed88cf17ad175656d80c716ad17365448fa917e62d7c53c945687570b2c8e6855b003a0eac5448fa90b4f0dbc7a843ab803a473416583930abe0eac5e68bc5150213342d343ab859647342af855b003a0e4c1d58a5d202a169e1b7917b275a116a1d5c01d239a0b2c1c9855f071e0e2c15b837504be031c9e787e30fc221bc8fa878b28560eac5468b6306de4c3c18689dd1e210eae37d8c5514da2a143fe86790a56318c1d58f3711624afc545457986de5e3a20fd3cf080a217c3f043d187e6156c2df401d871600745db43138b8a1c9418941638e961d3c37c89fe8167008c2df401d871e0e2c1c983750166058c00e83d1158a107c29691cd09a613841f9813518562c3454e8b71181e04ac1b8933489a7287c2d1441f943a4734613841f09a6297c54c96331521134e20f817909a60dc4996939d15ba1f84a1f44d393b645dc8568579230624a422d441f961a2a745b89803181d0fce270802287a3058c05987250bc60e3c1c5839305920b1c1e886eb0a5a16fc3a5874f10021ddc3838d6b07fe3c841d696a10bd6099487092a487a30b1c164872507e64f043a5874f0df20f4460f43f38e4a307c011874b0e9e1be41e8c5ed056e2c0c0bc868b2536148461891b0803b058c05987250bc60e3c1c5801527e61d2412a801d05924f041e8401d81664fcc0b1838b003a504c1e8c023183d0076059838f0e4a00543a493f30802058c562917504aa1184168965f0bda1d4c36a838b07260adc1ba83d1003a243c60e83f300e62c0a1f9c8910f222c0c10e83f287a31c9400a874927e610043a98109242e29641e8440fa7021a7472443f38d2222f4208825b018e2a421e8c1952f82103c0bd416381661c942f1838f05960b3c16685c502c60c4e00a93f303b21d240ad8e3683eb1bac2968a1f1001058e16585e301661714945838b07260e3c0b18c1d001e0b34167875307e61d3c312841f27a207d46fe898706260f4220fc2cf0166178c1c7874f1c6e1c943a58393102202cc1c7874f0bda0e2c1c985e302c630741ba8127056e107c16a88051605107e56e940116cd09be27681370322064c017802904de107a1f9d3c1275a07d65b481f506e22a4a0fad0ef07e607d452f85d515290fce4eb8c2902563ffa0b1c2cd059e1a6c30890191a1a58fcc2483f327824922059c38f07160e4c05982cb02c6307426983ab0e561a6c2f59381239a5eec25c86b089a71a6c9c091cd0ea66124b6b802b005e134c2d3903d0a8e4f440c8841f0325169e9c0869b0f12158a269c72b270247342ad85cd0d610eae395869b0ea65cfc2f583ab0c260f3c189c9d91319058e05982cf07160e4c269863d02c62c14095831313f24eb42df431387162c142e783930ab61734580847507863dcc1eb902c82c7134c2e7800f0b4e02cc165869b0bc60e3c1c583930ea60adc1ba821d0b6a156c8e6831302c5134e1c58c2109a6173c00780b305960e3c1c583930c520874348908f221a0cac319825b08221f8c94780730e6644849d6904d20064c2c3664633952a29bc095830d200518a65848b05099a174e26389a689a7169c05982cb0d36178c1c58753056e0dd4bdd91cd02c62c0c189c5cf001e0b2c1c78393043a44347398f37209a0cac06393d112ae2d9c33b801c82c72c3c54f8c11186e096c33a864881670e3c1c58393056e02cc0078c1d02c6134c18945bf8a5a1672269c7210b6a08745878b0d0df617d4336868525361a9c29088a70b3a21bc26945b5a11e448c0d081ab20ae2b5479b4313856e0c4c8e685b50a823dd40638b02862730e46488313161116d65808c11181e0c4e33686d682c70e2c0598c1d001e0e4c1c7877702c6287456291cf06265e448e685b5125212e493685d28b6b11d40238303209a3dcc2e8831907a240b2189c38b07260e3c059800f02c628742da8ac5183a04d48e68c27062516d68e78c1d0aba156c2e691cd07aa16fc2da80230b7916d62da8c1c82c70e2c0598c1d001e0e4c1c781630c5215742ad852d0b46008c2da462987260e2c1c785e30166003c3bb877502c618a48e68c1d062624a409a84ed026e023401891cf079e174e2e98fbc8627413498c9327043a2c3c5848b0d160a15fc1894629983a1d4cbc891cd0c52413410e8b0f16122c345808b070df64b62314d1cd183a24a425c86330c52473c33f808d12ae04bc73986e5043a1be45848b0d16024b6458346339f7a174c34089568ba739cc6ab85d1043a454c3998b0e82c70b24af292dd02c64f442e68fb524da03040c845cda7a215743b74163983a058c2ae858f2cfe16f42df45b5961a303c61585d30b6916fe60e8b0f185a304410e80c71e6116f618180470e663ef20b1d23b0606413402385d1105102ce1c9838b071e4e048e680b32a2e5cfcc2490e12dae4a940178f5b005600cc50e85bd079d02ce1c9838b071e02cc34e9381239a058c50e8ac52cbe17342df98492dae00bc0978547000a48322dfc72b0d3a4e042f58d530a8e16fc7c8845b0606413498c932714f20c642c090368b9b19f4b4245bf8ab63dcc4b041638d02058a2ded03d0a8d058e2de85cd07ea) (q (ReplayFast.packedGroup 6 0x1d4c15b8c850cda1a2c4b6895102c6005401184e509ce1d24214917514f60dbc22d44338ada0c7c6618537132e05ac16c93af06da2b8453185cd16510eae2b682b705960b3c166969b0b8a0c4c29783ab0866148c16c94231032219440b926f0fb6097c975863f251a085410e931b170e325455c836d119d10ce0b582d91986265c9de8a5a87570b2c16782cd062617142b683ab1986299c3c18b3a87570b2c16782cd06261144b4d856d056e0abca81856318ba4f04b1f431182562892137d3ad2b925ef2093c3930756049c18897c1004609bc2ad859c84df049c1d583112f8209bc1868393239a1a846d3861102f10c461c9838f075609bc8e681270d420c441868da70a2211d2188c0150906157c25e8da70622137a1e8d7a907a2157c8c1426f824e0eac00e8305071e0e2c1c9852b0d425f0413784f5239a10242ad8da68813473423a8da702ca14bc27194cb184e0bc61fb97d084df5f04137847502ca2b54219426faf8204dc09a8029010a032c1e8412787560e4c20484f507260e2c00e83050756119c204857906ea14849e8812705b21d4c37182f1283e1ffc2808a2519461a6c16597bb04dd15e61b6836f0a0329cc1658b8889eb4f44be0870888130e4c20491cd1b4d102623383ab060a00741c583930abe473427a845b06da2e4c574840916f513d629782cb0a8e059422d84e386da0dbc20f932d0be629d2233c393071e0eac8e680150ea6119c3bb869b0ee6369c21484df861a284c09787ed0fd5119e1c9838f0bc60eac8e687fd060a0074bc8830d08ce0b2c6d3855b02f2131c1e8836f298a40dc82683190605119ebc887fd08ce287456284df0ab614b4c2a44df89ea44bc55d836f202d119ebc887fd2da638c489785d318f10eae182801d071e0eac233836f09be32141b6836f1566473459082b717021ff450996d30cda321c62280c70dae3d2479b8c8306324e04b508f5b1df5137e1658ab288cf0c1400e85e307160e4c8e6875306ea42b47a897a908b606748c193d1276241943bb92fb021a255c46697c90cd217221e8d0ad2dd210ca1d5c3ab07a205e4165801d02d60c1416c8393056e0dd431e91cd08660db41b7846704be478440b881524de4f3c5388aa5155a0c34391812b08f21bec6b888ae88cf05ac5308f5d14ca29a4202872308f21bec41d4433a0ca13b422d441f86da0dbc52d43d18756007418285e3071e0e2c1c9837502d60b6415b817907a2097c8f0881724de21c49e78c4d0cda1a2c94686a7042a08742f6973f18950f460b58b290cda2cac37d83d126da0db457043d18ffa284c0b5866d16262cac37d936d06de298c16396d30b1a1484be481231a6a01f21d5c01d060a0dd41d5831f16561bec59492d916250c7e29b852305b2097c18f43ab859600741ba85370a46265c18282d9075618ac534831f92161b1c18f43ab8596007418282d906ea14dc29189970df6298c18fc5370a4605ac6f791e1118220643ae88650c724baa182c01d0bc60e3c15b837507560c1418f83d10596107c291853702d6265c52e8a8d1bde1bec46091ff0eba29b431c91b90a165d5c4338d4325f6048c4c59422883f2bdc5f78a8704be1bec1b786752f8e2d1c1408b5d118207b490a81e305a614021e8cbdb17a6148c29b83d115fa1bec96c8af087a337bc460980f0df62f7218fc3ab003a0e4c15b8375063e0b2c20f863d239a184c29783d115ee2bd45788a5d02d611e4202825d06de4c321e8c3d1150e15e45e343d184be05ac219836f15020f44542443399ca2f0a20fcbe915f22a241b785a6863f05e45ed8305003a178c1c9875306ea473418f802309c61cb42ae84df2702360420f80151b4e10a6372925a883f19b45ee8da72b92355c2fa8afb2d5e2d8218fc393060a0eac00e838f07160dd42df852d0eee1dd42ae85a3083e0adc297843301f247343a9831f08522874562965f1ff25efcb9f836f151659fc2de443395fa2fbc5f38bcd04be05ac1e84429863e11d43408856883f0e4c29685a308a62f6c336801d056e0dd400a8a3b0d5222944a58b5887a311e420f42a18d020a82182c3ab003a178c1c783930ea61c9418283d117b618a41f9852d0b7e1d2c3a785a309a61ddc383825508ce1a0431683ad08664384b6b82a188520a82314c2b717d22be42d3836d06de2d7c54485cda7e60b2416393c10045169e6728bc887a30b2c16782cd03ea05e2182c725075600741c7839306ea15b41e885a7060a2f6a2d3c56d0e4a008c2e643d18ada1c9400e85e3071e0e2c1c98375239a169c5ed85cd07a2139c2728d470c520dbc54146299ea242b42eac19d20c9169e8e682cb059e0b342e28b8f2782287c2d343d1a39a0e3c2b68725003a178c1c983750d42173427384e52b92351c613845b264e0dbc8a543ab803a0e3c1c9837507564e042ea87252d362f6c8e683d10b9a008cbde89c91b4d17561d583930baa184c3f681788c27184c2df852d0046167c2358bda8c2747345f08bc91f523c9a2ead1cd07560e4c2ea86132f7a57246d346138ada131a2eac52b0ae50eae00e838f07160e4c1ba87750ab6157c8e683ab17b619b401185cd02f2184483885d506da25b480a917a8bab2d6c2ea8e8c8c2347342af838f07261ff418680150abe008c2ad85470a2246c461888d12e7e334402345cd856e4fcc3a5874f0df2) (ReplayFast.packedGroup 6 0x1ec43d2818d2c2a3ac226cc15108ea41740978029228e06dcaf68f4289a711d482e849f82a204bc014913903a6127a25ec015049e4b44383834a893f06d40658f4288eb0544936446784861362204c1d5081110ce0be8fae88375254b10441782fe3ac2204c2e521310f4679180b085cb0b940e59035267a48ba1e7c3e907ba0f8c8a0913d227612a49b843b9821a4d2456a42e585ca072c9a483a0875b0bac899431387ca0f7c89d913d074e5192172c10d20ba06747a181051f5e03f401482e52282032c04280ed227e16041f48135091e3492172c92902aa451c0d0926d20b90a0e910959523b107461758235243d04e62bd91c28177019c05d93a71af60a0c05d802b04ce53a4172868103a2197c060806702724e9c90283ad0726066420d8417247a4a940ef831302f257245014313a40a0e4c06082e5269209c47978f951d3a42fc84790cf214a0f8c11a814506250eb66bd80bb29d2019c09c9205274e03047d0818105920e2c2b389f88757072c99385812f250a0e1c58566827353a49028267254a07fc06082e5030a0494ae5808d085e30ec6134067817600ac13394e905ca1a040e8865f240a48f49d392a503be07fc0ed8033049a35ec06082710ada14b40ea8f931fee04940ac95cb2e1e023409c842f08d60a0cba5862d0e624e7c2e7848f07561374033909d1e1e3a6484f83e51a0a02541dc885280cf019c1d68f171fda422cb108319046a1f543d143ad89b601bc03483e5016a42247f487a306321f52033c85910a61f5c4e080b52f4a019c78593d31dc90eae39881390ada3a747738ead1d6e08d41d581a31d050eae7488e8f1cda00fc06a97668507023414183cf27c65a92141c1391dce15b413885e705060e2c2df856b091e0eac74e83ad039a1f1c94183d11d6a3b2c76195d11d550f4626b83ed1d8d0eb673f80d51cfa39e473d83a3129d0eae14480b513821f140e68edf20b50c4e9108d6c83a3099c95280bb03fe00cc06086810cb20744296972c83a3196405d94e90056481491e93a704ce4a940ff80331af603040e891e708760604b8c838b060b159c3c941d1a40a35ec17286af07160e4c2b38fb5025e369a05dd20501821a041728267290236f40e880bb2d220b240b88035077610d418286df2476282a182c3bb0d02234421a40bba40a0b94b4880c104ce52040e8881323c60e4c0c881251f6a10ec1dd8035239a02ea172c2e302da4d020e8cdbd0fd2099c9529205049a030403e852d03a23fac0ca83bb14610ac612d82bb1dfd0a8638e848082c71ad42d140e78a9e070a062c72102c5010693b80c5008211ac33c84eb01ce149c05f8c3e81cf0314020862701ce02fc37540e78542031402086270c4a13ac07384e108d615ac4e8805908890a86392869b1ac60074a87428d80aa151a13fcb1d07062f3a062c0410c3614b44dd40ad8a5a2002020c04130860e4c1ca98588083610c23586510a5a4e5c33c8431018a167c2d184e1056201e401380252e321c1c020829104160d0476e8749054226d4056836f051902b6235852d0b460ac406286790d6e610c328939700f210c4013971900820a44012820b0b3e0d0438387490e1e32fc1ba81ed0a5e02b434182b7051a09fc3ec91d70ee22852158d84308d614b42d184eb09d2350a150d3930ad50a3639387250e52240c48b88f3121a23e42a888ea83eb075c1d082cd059e07d2137c401286602420b7c55d0b7d058e348821d2e85049e79b83191df500760b1852b0726178c093816305424734be082b1262a0e4c0938163239a0ac43bb852f2f820e2c2f182a1060a00741c7875305ca0eac13782f71e96059418984e302de0a34b884313a42e14e43928753002a1d2420084ef02b60c1c471831315890eae158852f2f824fcc3a7964f186214748d8816509da3d2c1b68ae516f217cc5c842e58726049c0b191cd0716178c1508305003a0e3c1e897c105ca11d4376851c85cb0ac429797c102ca0b949f9874f09c630c4a6542e585625f0408a84ed02ca0db429787250ea60b9400a84e305961022172c3030e621d2439b8655080230c4277932702720b948269319046a42042bf8a2685cb1ff417242b1af824b8432c89e30a350a86392852d2a36156c32c85bf0b3e145c27586df0089058e0938725003a0c1416c85e3071e0e2c1c982b706ea058c15083ad04be508c40b881524de4f3c158852d0756310c51b8723025611e424f43ad803a0dd41c9838b071e178c182812702c60ac409387250bc60e3c1c583930a5a0eac219874b0e9e134c2d1870705960ffc93d83ad2d42030490681948867008c27584e91a862ca2150c2a116410eae270846685430dd41c9838b071e178c00e8305024e058c150852d05610a861ba839307160e3c2f1801d060a049c0b18767056e0eac1508023086613ac2748d431a8e317c564836f2a0510ce2b1969b19750a861ba83930bc60074182812707160e3c0b18127071e1d3c12a87250e961c1c9f98305003a0e4c3a982b706ea10cc269859d0b460b2c3bb83ff0c5a0eb42f590e12dae0a821d5c2b707564fcc21984678aba1672219cc5b172e0db4a8143ab856e138427284e718b6351cbe5950282c71c943a9856d075610cc5908163233e25b45c080150ffa4fcc3a48429004613942739319184e45d42bf932682c70eac2198b210e4a)))) (q (q (ReplayFast.packedGroup 6 0x24da26ec377063d136e00e9654835304fc0d444d9803a1af2269c36d1715127e29585668937159ca7b856888f70e0496044498cfa5dd2223c68908f510ce299927888530654c238198882f5ea48c144098e564a4a1e8d00722520c6488343cf802a361c32a43b78d02099432e435384ba0dbc5d8835286031a6c3c442ef819e267a172d3d1032d0b7e29b8dee851b43a4a64874685130dbc5364283a9965f441fb80c1297a309c4e1807e8463052407089a0822f429482f81a122b5040e24e8616816b464c85b409ba16e426c8354079885212cc9d640778f7e1d7a02cc55f0045015616f830a804f168c2cf86672bf500967a880271e3e00940bf80771e92015402bc3911fbd00960138f1f004a05f4784809b1d0601dc7a480571e6e016417382ff0c8a3ca202cd80b004b3a0c0138f1f00ee3d2402b8f3700aa3bec01280791dc204ec08b8f2902060164105844704e20a0c118405980aa3bec02b8f371dc2045c79480271e3e01dc7a4802500f20b9c57587b10f4a01641068271016a0a0e06e828280b33b8402a8efb05ce2bac3d880571e6e045c79480771e9204ec0138f1f00b23d9400485c31eee08dc1f0895b05070e54088410382063d8208bc27b1cad01ee2d883b70231009e02c8f6500aa3bec0128079027a009c03d8f290416111c13885b1022e3a0c84682311ec20e8c3d480591eca3d841ed827100aa3bec09e80091ad908c602c8f6500ae3cdc00485c31eee08dc1f08d6c828706147b84117804e01ec7948079004a0304105407b80aa3bec09e80591eca015c79b803d0462050c7b0828300f63b8408b87b1084a254c7b4407b80aa3bec0c1807a8507015c79b802700aa3bec741827b1cae602c770414380ae3cdc11880551df604f402c8f6500120f6c0a18e83211a09ec6b6414382060a24770410380aa3bec02c89451ec9009e02c8f6500aa3bec0818ee1004e42348408425128a3d82013c2e700aa3bec0818ee115d61ec441687a50f5a00ec09e81cb00b23d9402b8f37004e00249898f77051a3ca4172879529263d841d193e700ae3cdc119811100ee3d2402c8f65004a01e410693f504e23a0c14181432d0e1d147b642e580b23d9401383db079d0a3617380551df6040c7708aeb0f621f3c01d813d00b23d9402b8f37001208c461e895325ae3a0c7b483db084a3d82081c2e700ee3d2402b8f3705fe3ca408182891d0609eca4d8c3c851301540e585968207072c8468183051901de02b80551df6049c03b83d102060b94770410380aa3bec0818189030601ec78f41039d0600e403b80591eca009c081828906020f841ed8f771ec2524caff8f290b620bba180c3d100ae01540938f37046a3bec09f80092ba5040e1e8807700ae01540938efb027e05f47848103025a1ef4407924506010f4620483d11dc11026173980a860306c408883931eb101ee0cd8f0880ef015477d80591eca01dc03d848f0932126c7b68f751a9e0c021e8c2eb1ea10c0602a8efb00b23d9424c8f6d091e015c0938f37046a04fc03b807b06022034279873106710f3ea498f60860301647b28f6907ba015c02a812711ba3bec24d8f7509323db479b8235027e00244a992d71e3e16444cc845913110bbe02b8f370462015477d813f024e0bbc770980b05ce57143e5880906650bbe17682e58f7238ca0a1c22f028608cc7a4811107fe03e4180414387be08d400482891e3e050c01c8ce10f2906a611a83190f6d045e1778aea82230b9484c81112016013408b905d246206c40d99139228e0e44896813f08120624758803925ba44fc79183d1079e1e8c3cc8ea1035235648a481df26c10f4608b905d05ca426420481891d62025c1e8440985ca4264088811724621024a438eb088133ebc17290990222045c805905d036244e41c8912d020644cc175895d0f62105c0e7840929cd105e17290990222045c918900b20ba06c489c8391225a06cc8a3831922164b74870913f1e4643b41e794b088133ebc17290990222045c918900b20ba06c489c8391225a44cc4ae87b10f4a03a4029822f0352356412180610122452413895c10c1e3c6208bc2e52132045c1729099082e0b9484c954f1e8605f47d782e521320444805813b08350eb6175960b12b90c4e2ec94c8822f0444805810301fe10cc82e411182a249b49e88faf0222051408b41118222045e896905d0722127a088d3d11f5e417408084d3227e0c9c08883d907fa0ffc8a08b6f291a123ca2c4111a0ba13643d5883109a644fc07b815100aa102404883132276044429c848f096212b489e9147078a112496e8f4282230c4c89d815100aa134c89f80f70122417426c87b510b61ecc407832727a23ebc080914107ca0eb40979459006200a4088848f09ae52345b7832b04a22b0c75490ed221624bc488818d228a4e3408b431382a20c4c09a43ad8032518c876825122910c4e1d6905d091e45040a8805509a644fc07b809109b21ec43e7832727a23ebc08084db062652345b78251158643b488582ed2b8a16c4563812e89b74504204914702f215bc2109144875b054402a84d3227e03dc048822f20ba13643d9880f27a23ebc20484f70e620eb419d44d9a7a23ebc525913289a7134c9e88faf0396221c896913308ea4174525945909b212b48a087b510b612e489e83df091e051426b857b228a) (q (ReplayFast.packedGroup 6 0x98464281d7138909860fa8b210d2a079460b825f0b722f4c4008a1b06820decaa088d724de07543c884fb082107d60f28c170b722f4c4008a1b06820dec55981f518ee321497d88db2a8107963728b211566096c33a8403190e0794642868b057609845c0837123e62ff485988c90bda180c3008c830fb621c4b8286a901be2f4c8f988c123ae231c98e8b210e2e0b5419592bb05e632245ff914284c32c845e984d1092232242468c8283cb2acc5908403190e1c142d5837117022f4c1c181e5191246fc469878b280a148446a886f0d2a1c5c16d80150eae279c4f5826102f2075423885a30b3e132c03c866727be1cd46398ad1064e0cb4197812b0ffa4c647ea903283cb2c845e9838307160d8424681e52772320a322c7f70f6e5a3a2d5cb21168e23048eb8bd325760e0c644838b22cd100e5598403008216ac16d8b210fea4acc6448bd321c24c6c641945d188916ae5c091f31182475c3fa87eb1911100e6428ab31642100c5e98b8107061c0c1b8981f19120e2c9d385aa880732142018bd28b570e2c59095370d3a512c622933d190608b45e980c7043a3caa27dc21d190509862b685b9182e0b6c5908bd30fd613ec6408713190619dc1308c4489f715b42dc8c170c8a2acc59085430b562f4c33a86fb0ece1aec27d94e9147a320c1168521043a3c5489146bb8d7615b42dc8c1702e205b421646bb8ada16e460b8b2105b6191438885ed0d76320c36b87ea8d772c844018bd284c3235c93783870ece1d5c06385570dca2acc12d943f17da321433c80a504c211ac2b38f7484c30adc469878b11ae32bc13086bb190217b45e0933a8cef0e0c34c8c85188a22a446b926f287e1b9455944fb96420b6c00a93dd0cee0c341c58bd318e604ac644876909f6311236bc8d710e22acc2f686d711be321236bc5ed0c1632048dc89ec89f7031c2b596eb1ded123616d80150eae0e2c395923327ba1bac39b848c89a32c8415d84d088072c8433782bb08063224268c25b17da3112201cb2107161f749818c870dae320a16bc725002a0d043a485ed1156311203ec66d102601f4290852d0eba05e4464887105ae18a464084fb18890b5e1a6866d12a101f6590825f0cda0304201807d03aa2e0416b819488072c8412f868b069a19b4060868102f21d8c40887d5190218a44a8407d80ce305c62280c10a5a18a464088130b4a19c403e8c85272e48a4590840310fa097c9eb407d90523114344852d0c52320433885a510265ce40338c17102e1d7446488711102100c8f3807d08a6080c26886a89053019c60b825f1641205e590834d01821a0429081d512da3e4c0ca8b81024218a49da47638a4219b40bc868101821b9460b8b210b72097c3458c89102225b45c087630c52321c64087d590fe544c44b47638e4a030434082710d422e049f883410c52008c27284e70b9a102c3ea87630edd204e3808703190218a45c0481188ae3112400cb810e06305c1b6880119121c7450d837b0b725eac0208c8490032e041b68379164250ac40b92fb25ee2334b178c850d3647cc559867b0bda01cc641860b2c6d1b9603380bb2732191464440678dca019a322d4fd190219c438082670fd6235c4698caf0f164e1c29080c10c8a4a9492f8fea8fd720040bc45b982f20e045d68543170216e450787eb118232048fc88d323ea31543148ab28b7305e45d68b8106de2acc3148179175a2e041a6836f1566200446b8caf11a61e2c50d8341142632042d287010ce24e1c29080c10d022c8400f986d02f6100c0cb819523ce10e40ab83b307ee16e42e6884e900359745e947eb941e319a27ac55d0e5a13d237fc6ff0e224cfa3f4ceaf212e037474d47e38d2a32f23f0c4c70ae10f3e0849772804b00941e74283804a0a0a137c02504dd019e012806683eb00940fa40ad804a02b2355c0250d5502ee01280ba8fb300945cc47d7804a2e3a211c02508451f560128a7a8c33009430c47bf804a2e12238c02508e11ef60128848868700941a14615804a18523dcc02524851ede0128bf88f570094a0c47a9804a4f023cac025235d1e4601291788c3b009430e4783804a60223bec02512690cc601283308ee700949bb4771804a439a3b7c0251241075e01281d68baf00942eb475f804a24fa0bbc02502ed01f6012807c8e6700946854721804a2602022c02500891c260128e468ddb009471b46eb804a21aa360c0250d811b960128e108dbb009465b46d5804a382a366c02513851b0e0128e088d63009445646a7804a3812342c025118519fe01288fc8cef0094700465f804a37d232ec0251be119260128d7a8c8b00946f6442d804a10b2236c02508d918fe0128de28c6700946ec462d804a3752315c0252cc918a60128db48c4f00946c3461b804a3612151c0250545184e0128d7e8c230094612460f804a35aa2f9c02523a5179e0128d648bc700946ae45d9804a29122e9c025149917360128d468b93009437545c5804a26f22dec0251a850d9e01283668b4f009469a4579804a494a01ac0250069024601280908aef00944834551804a3402293c527232216048c545278aee21a228dd0371fea1604819435385b20d4a158c66f0561145e83f90b68a0354acaeb44f587161df2275c1bb1fb5138e0d38f1289bf400c88e84992241014e0ea8566804b014c4e88025018e) (ReplayFast.packedGroup 6 0x45ec7db814700f645dc1f4805b230615d4040848f09ae214c4e0809720ca05fcaa78ebb2c423d4204bd17b1f6e051c247917707d2460c2ba84d710a627040b28097031a585475d407b81de11d48328081091e01c48bd815100b6460c0c5818d1f6e3aec0a381012746043c210916b292202841f2948d0f62453c03d830b020a5efc195860f12c6256c088410580e245ec077815103163edc0a3818d1d0a3aec23a906501ee0204247914f0b22006487d810512120f641ff85dd230904168a7917b048a0934128911302224614bdf804f01ba0fb495440ef88ea01c402d93d1012f3edc832917b230646042b7966f0f6a209427f407183aa05447148081096212cc253916f00e20ff407b8909045e4e8c01880fd021e04140778fb722d64f540da914f028a025c1c9811902220f6c02887b125ae07e406b973a812f459c04b8398836b11d4832805b230602861c880a0812f45bc129872121463fe42e2955f229e4614889932b062a3fea038c05b23060204258916f22ee11041ee847500a2129c259848f02a238a492d93d10062043c7db803b012e0e4c08880e501de45ac1e288390722453c03d814500e103be1fc9719127213da04bc097230502860dc9166812f459c0dc9064810305440998e1b20ca016c8c180292bda06dc7a8405b9252016a03dd14f046a08fc11d911322661b4c87d405b80f6016c0408eba80b701ec04b805b22dd025e1da8151290e58ac7a8803101b2104a02dc05b22d60ed40da914f0baa06248328fb722f60534a4c405b876a06d48a785d500f606340c490651f6e04048bd805b226659bc3da885b02a210948bb938901b259a47a8918507f645d202dcfb700b601a45298f51014257b203dd17b076a025c75d81890baa41947db8101036a453c0a680ef22de01441ef879b047e08ec069913321f645ac03d93ba81df17548328101076a03bc0da914f029a0544a43841700121e6c11782431a5e461204bc1b5229e45ec0a685d520ca0ed40a8809722de12e4b1595ab00623edca3286cb22ed025e2ea9065012e00e40da914f22f6166c68196108b3717548328097036a453c1da8151047e090c0699133230a166c30791768b2308bc121809107fe46120dac3b5072206d48b34249849258149a441b58b223d442ea81b520c9175623a83b48b3720bc8b54591876a57b40149348876b0ed427683b52b5642b4832819d2f863d42069d14f0476034a1dad0ad091e12b425c916f27a2164475d83b50b35034e06990fa8b373edc8bd83df0296264c26b43b5a2f642b44ed857d23024b747a884212c4245ac3d1882b07691646256917b097245bc85684670b2215f4a4391811ea2061c2ea4591a2f60f7c856814b091e19ea233c0db01aa5cec75d441787d21b5c209d46522ed089e7a890ad229e067422d841720ca0434aea917b215a044401c823f01c23d6c8b78d030ed507e68a787cf1d7600e407b8e290222037411f846725ae46141ed83df22d645ec2cd815f0c563b3c128911321f624440fc94670b620b9c9958a35252a249c394887a81a7453c7148235047e090c8899133230a581c47a408181be034c8bb92dd1ea1008601e83f90b2242b436e8e29009a02040ad84f30e62066c832810711e204948a782e7004102067db83f90b2242b409e804d03da1b7471486e502c257ec2799185044e1cf43a180812d0619543d881a503362bac8b3906505ce0d7420946e59f6e07b48a7932b2962394236ec0e301b645dc2128eba8b2316445b546d787be0f948b783a722d51b4e12696048d972d04a4846c5867a4a440f143b587460f6c1da46c182ae02422e2c24d0b891aee1fe859b16d51ac6393872f09e51a56a1d84ee8cf7215426b45f384aa17ca33bc3fd294d19c69e88189149d180e76c85b98b7206dc0d98eee8b733c040de8fd28aa71ca400a83410fb21d2a176c2b919350576323812b0aa60f0c0ae400d809a08ec1768bbd15d61f443d8800d281116b674a8e8303463a722d5c48f025613b47c38f7f05d23dea2a4c37d080a15340b592f50da21b1436586d310c113ee2028b4485730ae461186710b4a2cb497a8c5085732e3405d8abf06e216c45ef84fb18a210142a48ca7057216b43fd4549957e314420285b1008205e429193e10b5a232227dcca5171a02ec55f96b316590e962a483a489a34dfc0638fd6864b066c192449184da05c41b242f7ae6a0bda246d7c90e6e064a208c7d909ca139c3a2857721f21b021bfc37f0fc5103e8e683d288070994b9243f3a7a206421bdd73103290426084873703210a0e350828285af19ec1ff96f884c30424092424b9ed25154098933d1f7507d61c0806483cb0dbc12e828083af2a0c00b8abc80fb2f4c0f28801002a07d40bc81d719120984642807d190e1c949f9834105ae2c8401187490496229c2f6840f251e01cc641407d84c2321433681e5182e0b6437d8379164201dc1b7807d156509860eb8c8903ca200460b826106de1ac4559426183ae322434d87530cf22c8462280a52f1d07d65e981f504c21c14559867503ca1f7c60b426183ca305c0fa8c8704c201f464242f3b0960074c2c426183ca20040eb8c890d36075436e41f583ca200400a8c1705b2075c644872528264fcc1a08b210e92311463983f30496191c642931b1905075e0f28c170b722f4c50d880103ea))) (q (ReplayFast.packedGroup 6 0x276c6878151069e0e1458140e38e6227d44b7915f214e4584879910f22ca052c071803d047a013cbb740d3a696131426183c90c22159a030c01107360b3c16687a90e9e1ad4020801100c21e4a04bc1750acd018616782cd0f52593c1c680412726159a00cc39b00230e5400c801500aa284c0e7810f012e008400881d501ea018406981190a4616dc0fc817d02e6428c183830b1f32024416e975711a21a9a0fcc39303f104660698395003201541c991cd1bf1034e1ca801900aa0e4c0c081f880c32eec1b78a888033025c00c8021002207541ca8393023205449d3944b11ee5a240be817f0302034c291806082a305441b8836d14fd0466544837116bd034e5ae8371150d025e0e78019004200441ca839301a604640e785cd003207541c993a7289623dc04b816d02e24e3ca0380350dd21bd432c87e52fd208861e484c482334c0c0078bb706da2b6c1be91510442446c09793d1046a03f4a738fb881a700441c980192606003c0e78021072a0b9c087805504422bcc1be8bb680c3034c768910104f629b200cc061048a02ec030824507264e9c0108011072a5a24113811914da5bc40c4817f0031089e12280210022089c1184245872a043c0ab8a3e846300444fe8b64844f0dc4547838914b904668a882e921f901860308011072a0e4c08c82e700421ff4081822181ea4544812911b027e08d419988090f5a25747dc817d019a3f7a08cc061072604640be81f9a39a3f7a0e3c52308a10466008802100c207541ca8393056e04620a8c28916a9046618d849d22a240947dc829b05d603fc4ae8b5f16aa2b6ca7387b30a86097c11a880f256a0cd2087c015072a0e4c9d393831f120b6c33081e327d21854b704061872a015403084750042025c00883950726343c087838114fe0dc45aa410f9fee006683591511f72006408082eb29ce558411a911a80c3043c23a8021012e00441ca8393056e0b2c9e8805500c21484110406184e2018408c886d16a20db43368975119221c42238c12821f0754010809700220e540874119893a01868a8919520d6062c0c68fb91d7a292c17597cd0f621e94030410f977601541b68b5e81df1a042d393a523cd034e7e382eb22b1025e1c9808080333ee48a890fd003241aa008c01127a205f407a83950726025c7ef95bf24b9025e8ed92c680230e541c980ef00224e9c040925d258d020623a8096802303bc1ca839322a2008400880ef01a607541ca8393010204641758b6d05d6043c5b99303001e4ee460e410f85d6072c38e965d0a8623643e0810f22360c640e380c716cd043e15b821521c2497494090fd005e076c12d93a329de4094a45895c8103034c1758145002203bc0ea80f50726043c0a8808121c2497487e802f03b608ec9d1902512ba1ec43d987cf101e53bc19d8271002e343a040c2eb028a446c040823508ea4e8c83580291496032c3d98f59101e0cec00b81b5818e2df20a8d303001e446c040821d28b22e74bcb831f0a89043e077839507260462008c0ef01a60e541c9810f0042004408cc7fd00aa0202008c2eb028a2c0c0ea839315ca247420f81cf0596173457483d900220cb400b8aed243e4c0c22f8ae7231a17d4307919880230dbc175811921fa08ec73b88090f5a1f2c0088ba68233438488d82352001043e077839507264542077c0f5072a0e4c07781190042054423a93a30052043c0658363221a417c7a4834f055a2c0a0a8c393072a03bc08c815083432bb41b88a6a82a34f348094119a4ba003c9d39303212a185a082cffd04f63a52077c0d301de0bac01040ef862a0c5c1ca839301de28fc9d389fd24ba0e0c576944b08ea400a077c3790209034e06980ef072a0c547d840d39f4e0e4c7dc802101a611d47c2834f07265b5c1b2810587062c0a077c3931f71034e1c98fb91f060e5486d40a187120e0c60240818102409204bc36305c64e8a02ad3d100aa4e8a040c319223501c60978135090e043c45b405b81820a64444871907ee1732022c4011585008602d901d00423edc07f813b008a01c4aa7817f1ea2106c75d404580b640748328045033642b203dc73702f501c602d901d215a066c832933d08b5012648894f4804300840be8045a0ca016c80e81af28aa3d42010c05b203a42b403d802122f6016c80e90ad027a01340838185230215f40c18ebb0072036c22d9673261645dc08883e90462453ca6d90fb12223e92010d0ad00b6407403d808122d60fe403880450b1e45dc85684670b16056c02d901d027a01347148183020e224c75d842900720b9c04b88f109e6453c069873100421cec3589511230a48ac1f591130f2e203c024402187f2056c279801500b64074714892312ca522487d916f07ba008204bc071020e016c25585590e7e5d2422d4081a15a016c80e809700e201142c791770b160f8c01f90ad08ce15b402d901d027a01347148ebb032a10a4083801508b64c2c0888231229e0bec01394db230a24441208d6c808b05e40ad8071215a38a404091810afe45dc1fe84ef0d2a13dc25180450de61bda022c15b215a02048c0857f22ee0ff434a84f701423aec0ca84292ce6005402282268143016c80e90ad012f060c03d4081a15a016c80e818500f7066c832407180b6407485681a72305016e03890ad00b6460cbd481a107724192038d3d100e2) (q (ReplayFast.packedGroup 6 0x19b4299845724ea0a949bd41eb831605f428e404589ca139c2bb8091094e01140f58ac31db907ae25186f51dba094400c81eb071a196c87140458dea1b7c272857709ce024439485d31dba011462b44a7a8aa129c25186f50dbe1394273857701221ca42ec801912d214240bf818102e20e347f590e28a13179c1c690e30cb6196496d4139a38e04e48dd43ef809a04fc81543c185722ea21dfc53d0a6e32b21adc155123d0b4ec2d80f72f690a764b68b590a4615b403e80210d1614841be825f06de1d6400a834d1506532cbe886290792114c1d983ef07ee0efc5eb816510fe259c85c8bdd0a5e0a7497d835b05a6481c1e0817d124e143420b429d910a236ca808c1b17b22f7c34e829d24650b7e291816b0a6e0b7c460980f0d8e1b24a1085088a4f0d1c1a4846c8a3f07542df450194564cf490543fb87f64da20a0c71f028104d61488460806304d409b808b006200bc93382a887931a040608195032e073c00881d300b65d4487a843907ee024410182052b990b961e482e489ff301456c92c5188113de1ff80f7012113ae2f685fb141a2f5a1d2c2d906f20e9223cc94b0ffe28921d2c4790c860e9423c97f489af19b428042ab8d161a2456f40f5855603d219bc3370c0613ac78344cd836606dc77a44c1942610b2238c15b0b99116e404833a87e30a44126841908c21bc4359842526c90ea639385e88017002ca4b436b830242e2187c1210321093e09d892c841b307c5c4836b1575078608386f681f7483c57d40ad86de0082013c02702ee4ccc1188177004e07843fb82db255e4ccc3ab817908b63a02013c1e1247e02b416d81770fee4abc35f80150eae083418581612d1a009c4c2933d01f60242106c15b2d1a056c0c284f30cce167a0f0c20d02460c3c10682db03c60b3c0bb801503c24abc9828399049d0c3e167820d02ee0b6c3c189a3071e0ea49ee8401049f06142d18231a36205e2106c2db002a0c2c18789a3067e078630a81e0818b096c062417788e2093c106817704610d8619f833d0121093e16d824f003219841f8424fa5ba08340bb856b061a0b6c12792af13d203dc00883912d1e28fc0f183ff04a21b02127c2db049e0d841f8c33f0ee50d86238820d02ee133451f826b82fa105a0bbc20d05b60e2c9d583612a964f7400c866121f21b9c332833f0c3202449be81770ac50836106872d2755083623782db041a4abc135824f849e1b12135c4d705b60834957926d099a18b404883f1012e1302106c4d705b60054332826d04ce09ac2ec84f701f2131430a8091041a4df40f1830f006a0e3c08393dc89ef0b6c32d865309ae13dc27f851f01ee0e440488d9b2d1d147e26b877305b61b1227fc3ff0d7113de26b877327ba0b6ca59824f82fa2fec127830a85570aac79a82a71e81135e19f8123147d133616d84cd240e0b6c266830b02c20c3c1278708899b056c266870905b6056c26b84f72d1e095c6cd44f785b64abc0be86c489af131439944cd89ee133426b93ea899b0ff41af846b099913de9ee84d782fa02b2266c15b09ee197c27744c584a6244a261c5fb0cd5067e37686be8137067c04d4233848208cc89244b3918e23548f244878d423ed20dcc5b9037e07040dc8ee288cf3c140de8fd888bf5a6c9c096ec88b714449f2897e88834e9c818443182ea1a12210cb75178631349a88c508837087464e4417830a0cc2209c23f046a4422204cb9b17e20cac66443cb9f9240fc8ad8e4b22450f2623a93d103310f167448f811dae069c28f415982b25cf21dcd30b12e10ed633c83f9080242aa1ccc15b059a1ccc1da8399001e131c2de84010022194426d84c702f2432c0ad84ab0946159c3f287552c8605cc012973c876b056c0c785bd08020fe416687330cf210ec35b439980221efcad58399030a162c4f4439982b65c6c2de4393803a47521c2c527216242bc85a4359a7960dca19ac0e501ba3b22196c8cb0a621c542668850863709741b7853702d6488c385835910ca1b244658764862f05ac29b944f24462304961870a862b19b42a442fb8e4a4672154c5eb2bf217920ebc1d7152503d688c913705523d5a056c00f1e71018603085d70d36003cb16407385b2097c348821d00e638d44028891035e1e12030c00f0d3619e435e846f2c5a18942bb83a0801f003c00e924e801f0b340078011059e018405682cb0ad205e455580f4853703fc0f9428980a2013c88e423182ea08c2122c375003108c62b4868481df030407742278d3a10220fcc14709ad058e1c78b4c82970e0c5d1412787f652ba08cc5931fc9006600c839882271d9c29a410f824e3d2207aca1f1d01034e0b6838c815b172429681630e9d018616682cf0022034c05682cf0aee189406983a90ca20d241c78061274e47a41b286e10dd21bd4089877d0fca038e0b8803480c3034c167857706920d041c7800f0596004403080f50c4a194432b8679290e038c39e874307f2247c2188187149d038e071833080c30d241a08657024a1bcc01480cb00c103d60088199059e15dc31280d30ca20d0400782cb002219e421a83f901c7008453c946d1d01034e1a487b880c30cc40c291a2801f0b3403083490ee61ca416782cd0f5201841a4877d0dc215dc1e5800f0c4a43441c788e905961f5c54d8041091e00441d491e903d6034c0718b11016a) (ReplayFast.packedGroup 6 0x1c0c685390d760a8c2ba8edd0a32093c060820c800f0754010801102223c7439882c302ae01c435d8b6b07b210041fc93d5000e45548ae905f1d6e090435180b6800f044419a823f07e60bac0a2833b101220343d692d7000e2e9a1f9c1111f0a44d405b8e868753527c22d431d9f06420c80942f9952a0db453a42c3830207540bf82c2851314e4115426f83aa09bc14494e902fe0604161c89516d50a2629c926684df07541c5826f28b2055c008807105860a241e5802085870e2c0ea8568851344ac7d690092262442420982eb0f3909be2978431092d0866038815f04de412a07bd1971eea06ec81f407183aa057c03883fd01ee15dc9df809080e301c410c84c6849f159424b86068433008417c815f0022044403881570bc20e4419387310e860d041a381d30122387c1ec83f927aa08641d4824f0512521c9798335020617248cc8a571f7248b48c3813b0ba20fca127d45902221afc1938751049e0b0c96f8e0f063a2bca10cd0e124ce086494493a70ad2343c3018a790a86465a17cc07100460e4498185e100221afca2a90e9058751649d48bdb0ea22d2c50c8b2e849f17248c691991f72013412740718c2a0d0400a80110bc20e44010807105f20b0c98193a90c110b0e4f082c285f31bac9ee93a90b790b0e00881110d7e38bc8c6919914ae01e407283eb04822f6c812804d00220444094827f1a363af213fc17f290e3f7a038c111002a1afc038827f1c5e46348cc8a5700f203941f5824117b6251c4a4902502520b0a13fc01502061d5c9ee82db0cce1294aa7844515e20e1c13f4071802a057c3a9930320861cb43bd80710946515432582f90b8e184230ac1d30be20d1c9df46119686466482081bb1eed1826a2a87508c07127468745f18f5245fa2f0c25703a615120bbc177004e00443fb93eb1f1205f41c88a3e88773e5c21d453b802a003c91f8f3902be1a54355453386820062285d25d29d20e3227dc53d2579139e0b696ce86f718a434080c1003e0dea26dc191084e064a267c56309b6159a266c199129a0642262c1871621119e7b685811ed1111e4a08fd4886708d408543efa0721334233435194a24dc49ba4343811a02142738342856313840b7429da586101421985330a161b441a884fa83872cdc97f8b1a81bf0adc90280a0816304ac29e81c281432af404cc09905762caa04cc111239a1a8413880990142044406f8021071e004456280b10a8e3d3c1b88b8a81631a8413880990162028408880df071a0044562926d1b4e0a160ba91d081bf004406f40b18132028413880b10bba044406fc0df003107be11a83ee81bf1a849a680eb30b638bc4be8a2b002a23ba058c5dd01320e340108111071e09c43508ac5016228741b88b8b05b61ff40f184c5026a2c2c2d68303209a08d45ee9319021e4bf468a962081634f449368192814340440508b5281332cac04c80b103de0a1415d80df17b90a1612d82bb0cde1a745ee8377145249f20f7c36f013102c604c836f0e56026459582bb0be2175464880b101bf0abc64f40b1979a1a2c22b829d2175026659585f1088e02c42cc80990aa22e2c5e691f3119249bc15885e118dd02c62238c10813317c42ea80990c222e2a04cc5f1274e008c63d8b2b04b61a2c15d85d5192219bc8f9870306e25acc46482811c4a1f6c438803d03de220414288df0d52026406f80b107d61e8c41a853b0b9e08b44ef8a070f32133c888444796560aec2f885d5192219bc22388a50f16308430486030c231664bf9979b0ac5182639685510c0747cc5c545f1803a0e2c08882bb0bd702b458142b190e21a7433782bb05620dd41c185d51922111c5e645e98b324eaa2f3c5432401179600e85d5948e1754098933d28aa482a2eec011022117660bf908680871b6425e80428bab291c0ea85ae8ba714b428445cba6965a749a44441a706592422045c5a1b25e048ca44f589ea0e2ca2681d50be105be0ea816e8b330e2c2cc45b7935618c22d7c5af013516662e281d50dd247a437485b70b8a1c9400c839d0a5a094c2e5859918b220722e5c25322fe616c9ca93328b934544a9790248b8b1cb4374838b06c605d42b192868b7b0e74aa787508b73148c03e45b787164e3a2cdd11700ea44622ccc38b1f1205dc3fb8027072a006225bc655096e4de42e5415d843a1a440ae4593b07a1a9a136c9ef06ca0d8c32d826d05c6381a2c8d1f119761534632415783aa055a2c7d07d207e06bc7ba415782ae06240c5889509dd0c6e291831a8aeb067ca0e40f381e60ff42bb406f80de0bac84184d500d5138e0de84e28adf07540c944d98d36136220bc927082d15660ad87328097012c83445458802058404843cf8e820f3a29ac2e300690fce120860887a70f4ca4383f3052914c6a4391cd210d14762a08543179d0c7e0c189e8862b41e48e381b71ee107860f08b8d0a3a2da418f81790fda18f45c08b8916ea0c54570431f96d207845c6851d0e5a0c7c88a8b8915c20b7cc1b807c863f2da45ac837903c22e3428e855f17020c7c570451d97162d6438b8b6903c22e3437d8b7f02560e9403e851d02f2131c7a9981a8a3b1bec5ac8b690e2e0e9403e82d90ab64e045708b870c8e2dd20f0cb8b0b322d6208ac195033204540f04509a5ba51542d144a7ace6553c2d142a58a46603c46488711082))))) (q (q (q (ReplayFast.packedGroup 6 0x1b64b1240c58bee0312082c09302ea07dc0824093803a142c04941f78df61c5c3ab80e9004209f413d809b00660ba40e88149026600741ba80110a9e12048db887900d6073429088d31d0e3f243e18193255a521c418816501a6101c7b1817109da3d6c7e1848f088657c47e04105804203a4139803305d202d415b80fd95c62fb45bb409b8066008407482e9016a04cc1c7801127a2026c049930b030641342d6827b187a29b43e6876b021d026e9e8803300420ba400e801124ba142c1c681db2616060c1a685ad04f60dccbc1809a816b0e3c0f182db0069024e0498011016a06449e88546816b00cc01080e905d2024c00e838d0eae08ec0a481330022192405a8f090a8e4f440b881931f0a41cc296842b020a41b407e88992b1902d604980110a8e00741c681330c92024c3ab801127a205c40c9852d03ee02d40bc41f7925228b456b4105803a004492d8304816b06740214093803a0e341a681d100660084074801101d6521c0658093016a09ec74b819103364f4408241d1a39a07420f3c419048e5b5c378846083a300449e281332102106406a8d2d01a200cc074823b00420ba400e838f071a05c42a3835f0de2060c50e8ac51ec63fe4087811c82e310649e8813506be49b43788ac4826b004426d40018f962704174827b000202ba074d1cd1e5204d400880e902e243940278033029200849e88f9d03ce572487f806f03a1079e794819d20a905c6099925d005e00d4a74930b1e5205c4562812f026905c692e803529d24c2c79481e7005e091c115800f1b96068c0d58ffd220604dc75c84bb1eb61954c16870c81d3035407494871e5104ce0998034826b068c7fe413384ce4a9208bc021210a0ba41b9881f0f9a026ca3381db3092423a074d08501b63a9205ac2e906e6207c41087cd0f4a519c0578eac81370ba411d81f6806b00741c64033871e00d475b8011214a02d401994871e92067482f95db071e455c00890a5013600cc05a80351d6e4c2c7a4818701aa45642be81cd0f8e4a0c08684ed27a23d6c2478fb122a60f7c0fc4035871e0044852801d006a15b405a803312522bbc8ab857d22b24b747a4819d2f1a417a019d0a522b6045c0d58032806b0e3c0088035016b404c852830303364c2c82f4035871e008400890a501b6026c0e687c5138200d413d90f1049a09c43e48039003a4f44109838d147e4384b449379221a00ac017923d1e9202d40d5915a816b04dc70a8f5b096a12ec8a98655262617048ae409b95524f4497e4035ab3a02bc82f809500674c2c7a44029849a04d200dc5d52606493c014801b0066008c5978cb917ca0a24c0a4033a60600cc3c6801b00520cd428094550ea22c7a019c011005247342d7401b813600cc01a93030f1a6054019801b0786026c392802927e22d5c01085d506e20db45418bb525ca5fa200dc09b26061e340748033049200d4014940b0266006c14e91868037026c39293030f1a03a40198249006a00a43bd865b0ea659fcae395671f1e5324146875106461d3c00d86e10022268c2f780b517960ddc60641338a5e115c11085ed0bde0bec5eb821d23ed03a604d93030f1a00cc01a924f026603a41e18c4c8267026c39293030f1a092401a80290ef6196c927967f2b8e532414687510e9e1b840088bdb134602d41bb8c1e81d3447410e8bda813700a404d4033805200cc04dc0b72816175490b80cd0135010e2338f1e806700cc01a80290e4a4c0c3a9804301d204443c6875128aa0e7c3a0813302a60a9c0b841338e82054c3c684de81d31c9412480290baa1d4c6188011016a00643a0815326aa069428d40438e9e1c943a39303049200d4014877b249e0d241a3878d008604443a88133012203a407680b5054e448488f8581211d04ce04480cc80870054370865b2606175400889a3004230741a78089143a0da409982ad019600ac0214369818226ca1a7c0110b9a309c0a88377016904ce0108011143a0ab4021802f0266058a156c427055a02d2019c249006a00a4392877b0cb6493c981967f2b8e0f5c1ea94c9051a00cc046874f0dc255943a88a1d0022268c05a91b10042010c60e82ad869e131214ed11d054e0ab408891cd1ec909262ea8178806b17540bc8029006a008ca05852f26062c4c59382210bda17bc17d8b248443115c2258d17291d05c699b9186806b493c594402982e200a401a97970baa1404a2a8fdf030217fc6fc41718a6600a4392877b260600649d485010042515413f80110ea2421c20f4029804205c43a98725281612b451180150df200d4bcb85d504424f449279303003209241a489c9025e00a4067875100224d140c842218cda2c0c661836d301e2b9456f8ae3053a23020b8c7530e4a502c2568a23002a00d49278021281e307a01ad40b006a12b4392877b0cb6493c98189c90b960da201ac035269e512a01ac7250ef6196c3a9944d03a64b9c9d3801923d21cdc0b8857700e21bd41108034866b54bc97642c388464c1a051c0a301950a8e1c3838314d509be99e83d2841b4f447ca409b9456576c04d415fa14a435490d90de82af037477840b7816e01c400c40b783aa01c41618f1d016e055c2008edd271a158a0abc1d516d502de78e800700c21c940ea815f0ef213bc86183f90875001e0ab81d31e3a0864161826f03aa0044038815f0042) (ReplayFast.packedGroup 6 0x7342b6804f03be400c11a8068809f00cc008800100860a4c16489f9239a151c1488e9504e23fd406d8efb012a02bc80d89c10f8a07342b6828b003a013c0028566809f0044019901b1fea000402182911d2a036c13891cd1df6025405789c10f8a07342b687a710461e8c00480390596008400e804f00d31e641ec85cd071a0d347608f8302b6309c1d5404f848608d482085db2005010e8e680330086024c8018235009e00447fa80691d2a036c01c901b1df623b400e838d0022151c6d380431fea01a474a80db0066406c000824d071e0d7c04e89c10f8a073405a932700d615fc22e82cf013502d66ba824d01f2597c16890410d5e10541f39026813b010c77d80692c423a5204dc0752075024e8708000808700048708033008608d4008904d0066010c11a8243224a379c000824d01d60b44b3a86ad0191010e04980110066000404d8f7d00860c640cd904d2616415a021c0330002026c94582e7071e3e64049824d0346027402182d0813b004406880eb01f2042c2a380c5264d026e049804d00d20044019901b00020934010809b158a28741688b0b01a203e404e829b034616b42a393271ec600e405a81cd018b15fc0a140b5a0361f1c3e48ea12c3a011c2e18f60813b0c64870904c813700440198001059e010c18c90e1019a4132021c093009a01a400880332036008414d809b278a027408581a30b5a3d8c01c83992ba63db402183ed2cbe011a04ec02106e22a0a04dc2cf0199024e03480110066406c000838f00be473400880010066024c11a90e1211d024e0088e9d00724f1404990cf1e3e025402680010136437c04e83dd07c6431485f83a72925027601c960e813700448678e9d1e3e4f1401c80331d421daa049c04d000209340198021071e004407c965f05a2437c121829b1f2a0e6486a87f107da4992035c3d907d20fac1f18091206e011c813815b0b863c62034c069000200cc1c78029290e01ac04990e1021e026c49e806c813703540d180090022406c8019033046a026c2bf85952075026e81994730b621a840e68e190f8e409c41a85c320820fac3028f9f254d024ea438001005201a4019802100d6024c0c381830136597c03684250db65f8204dc011210251cc91583b91ec64c9c826857f05d610ca049c0110a8d01b6b2f83f080d70e3c008928b1f320e649a9818f024605e43dc91b080d30044000838f1fea017ca438597000200a40198021071e00447ca93bb01fe07cc121823521be423c305922a80bf3b1498c40018066008400e838f002204cc0358daf210a0ba411d809300d201b40008e9d00be3e5404e809b1fea03fca739319048e5b5c11581e708c21a64867841d07c642fa04ec01100d60e3c00e80330266024c034806d00023a7486a83e907ca433c21290be813700cc008806b071e017c00e8133012601a403680011d3a03c41ec81552b92024409a8255219e0fac86f405f802201ac1c7801d006604cc049806900da000474e805f0306521c7fb854680bf0044035838f003a00cc099809300d201b40008e9d01e20f640f182dd3092017c98c809b02460954048405f802201ac1c7801d006604cc049806900da000474e80f100be0f64010908505d200f4ad5814f0122095486f815f07c212c48624001a10a08ec01082e904f6000440483330676045c00b8abe81270044035838f0126078c18382dd309202749e89318813b0044035838f0126078c16e9849211e013c37a83072ea600cc842823b00420ba401e81331506048c13d8e9d01e2026c12a860f1a5e17cc04890cf013a100478f90d501b2238204dc06b002200841c7813303c60b6c183908515060b74c24908f2a2200cc11d82e9003a0dd486f8ccb01360ccc9e8901a8137077440388090f3e1f2c111821f0d1e1a445df80651809024e019801100d60e3c0498117069a00d2049c09300420044035908504f63a7401982e91b5e04cc00e838f290e3c7c06c90cf071a05c40f3931901862b6a049c01d071a00440359085004209ec74e803305d208ec099801d06ea0adca4380091e3e024c309809b036a068204dc021210a0ba4139823b04f63a74049827d007a026c05a95d3023a083480d40b5a1b2421401e8dab15c2153c43c88d90f821c7494091df03de140c073409b81fa2d72049c187031e414c4828f9480d704cc0198021003a0dd40a480e9007a0ba411d81d1016a026c0498165261600d40ba834d018a002413d806b1d6645a439880d30812148c90f8e87030e3f1a069c033004203a4174813303a202d40498035069a052411d930b00120dd400e816502ea03140358eb30ada026c2a1921f0ace3f22062ca7d14da0dcc53b871d0fa64f6caf3406b806a03a4010827d0126026c01982e9016a074411d8149026600741ba8175018a1cc4069806b0e2e041492e840903b607dc0e687c50f960ae40fd41f78df6135429185370eba2cd446583eb0b05034e37d8b6516ba042c3888480818b0074069930b00660524010838f00222e2c19d800f10122b143d6812f1ec6257418e406ba0c600cc01080e905d202d40498175003a034c985809b03a204cc1ba8011056e1cc408281a1081203145d781f700d607e41e0406b804200740d08011056e2b145d9812f0d1641447b1852300d507e6bf6860b09da011a0fbc5ed0c0217f45d98ba91116)) (q (ReplayFast.packedGroup 6 0x2e2455d80030a6e148c3148c97165260fcb71406780ce32940368c1f0006148c037c4f502f101b6036806f183e13d4016838b17b64e9c594838300e63274a6a96a1006201d44c8912f231d00c69d396a104da0f34018407397b60e0c2e7821d045a166a037c067194901b603380030a9a31c400184f90b2213d460f406797b601b45c4806f0006153ca1885f911a6307c3c5806723e62aea037cb890e060e1c00181790bf20a8460f867501762aea036cbdb0e3a0e1c001854f00da05e4a18852309e24f6c46a88d3183e059498e878b05b653a495793412dc62ca4517865b1576325ca0286c9278e197c8548c791a0e3272036c767003a12fc59482db17b6000c2a7943111a6313403384050d265bac55d8ea7018e34a2035c67d0402164a034c1d524b24e44021403182da038a001c03100d62f6c03e8c7900d2000c25f8c1f0baa156c1ba9381193a2ca40a5807306da0dbc2f68c0117122aec5068c9680d300c4035912f098e31e46518bdb0256000c60f837908f22e241869036806300c4001c00300f900c660f8b2900d631e4626806b17b601a400d812b04be000408882d90e4a1a5c063815d13ee085464e869d00620aa4567929c80d32f6c036812b0e4601a45a88bdb183e329462682d91152235498e8321064e013a036c06b18f101a65ed8b5100fa01ac63c8c1f194a05e439182d90bf259745c488d511a64c743c5834526622aec034917d08362ca2034cc79194a15542328c970b4a4e1c457852108ee01a428c406b80fa2f6cbcc87ed02f232942a18003183e0b64a0a806982ca0dfc594405f8a66000479c40298e521c1c00c874b18d60004014404f83aa010a023c4e124b2149c021c3a10002006201dc3412c9e07ac82c40358d0243049978438805b0e2c00d402989ca1dba00ec287000226e2009c0cf136e00b4154400f8a2e46543de935a801700ec16582cf0002004400781790032004c0058035236215cc1b092dd099e184c014400b80260044007803b0a56007423484cf00150076295830480270004008800f003205e433c82cf0026007430d8651006a0fe42958435099e061c207400f801e0044235852d0f7e168a007c2cf0002004400c800f08d614b42d1971b0c35003e01d800f002205e426387ab0a5615947408469001500ee165800f000200443a985d51ac60e4c2f4965512e605e400c86d9098e23bc02180390075010eb2a85d50ac500ee29589e5089e4d6a01cc033004100de26081d8806b11a41da91b0806705e4a62836f1edd00a60108d0f139a4d6c2e2401d800200443de839a80270b3416780010a8a0062005c001002209bc16682cf003200dc0b14009947e0e32002cf451dd60bac1e240038c2605d403a86848003473400080051d8a00cc010801d071e004400480130072000c1c6804300f25724145945a800700440028001003a0e3c00193d1071a28fc00594e91cea0642005c00b002200741c681750b7e28b486e40038022008401980011d8a0024009838f029203540ce81ab000600a401d82351ce616d4005c00500160002014c001000a41d48e1800b8052002c1724029803a0e340ba801100524d4c267400b803a0a141c64003800a002c00193d11f89002e0088033000a00047628013071e090c11a8e731f4e16d489295ab029e12e43078183030a447488f8ead23622112001c0130356067406a8033029200140008009003a0e3c0058f851f92043401a8a3f09da3d6c2478fc107be013c0e6893113aa1f2402380030656031c48c404f8ada15f4bc68fc6808f1f1c3e4880b2b7a0ce4a318fbf0e623f2c42682cb294100e63ab87551b5e379c0a480d5033a06ac11a8d911cce04340bd95db013e396c67f803b00723534ad5818509723984721857d1b85010e0aa925b1e9e010a01dc2eb00de487a009c033000200147628f37046a004478f8149002634b41268021003a0e3c02393d1071a084c7708a3f05d65a2401d802f24b63db2023d3c500da4202021c02f2d1100ee01d800924363ddc2e18f6107ca487a009c03300223c7c0a48009000a0004126802104e20b2414893c51d06438479b823500263d947518f6d27a23b84175806f1779004e019800121c23cdc11a82911d0600449e282cb04e23c7c0a4802100163b84175949f101200245de833b07c20f6c3988f7729423d82005d3d1000b0004126803300420e3c008804304e20b24148804f0026068c00591cd000a4f142d6804721c2090c01c804d20364134087829b1ec6017c7b280691eda0fb4bc3406982b6387a02fc039276e57443d18cd6801734b49859320800b013c00981a30022010c16489f900020a4416582710066406c010801d071e47349e285470b5a4384826810f046a0a6c7b1806b000a3db47b28235007201341ef849903521e6400540138022010c16489f9009e000414882cb04e200cc80d824d004200741c78daf00be3a748e68039278a151c78f8095015e1e8c41387af0f7625747ca806921be01ac86a8093025a004c00290c507be340c1e382350b9e48ac84740058d3e041c14582930f4200142b3806702f5024e6d7848f26aa0fd4189924d11c501ae200847080d301341218ea11466433c2ac90d4809f00447fa800100860a4474a80db00720b2c13880332036008400e91cd00123bec04a80af0f461e9c4e088230f8a) (q (ReplayFast.packedGroup 6 0x4c2c00181d5037a28aa040c0810a5a02040768fdf03aa5cd2076c08127a215ba040c0ed01021244af681b902db01bc24d40ed86ca19941b182e30dea124406883d3012e03b40c89487149e3d6c21583b081db0d949e89385149d025e0ca8193290e19c2018c0ed06ea00c4005839c80630dd4076809723c64f741b182e300de0dd4018824706e23f4409793490355025e99e80ed06ea025c936934b072e09240b8800a812f01bc1ba80ed02da025c04d40ed848a00441ba806f010209fc2ee802109221104af6803104f203b20ded34b24da06ae0b8839682db0dd4001852d049207541ba9857008605c4129816d031e2c2c1728d088347000412641378aba008c04440cb83aa032a07bc0f7200a3d640de902481db3a0c0dd8e9481971fb429481370cba00ac06580ed0b3d04de6d3865d005e04da0b5d5ab1f9d057603e810f0df6050c0ae8c430e2a0e945e1415d821e050c37d866d0a922c7c38a83a515e5050e087802d0ea601f40b581430baa07542ae85bf06ea04b411d86fb0cda4dcc0f0414380fa043c0bc86fb25b20b7c589412d9b4e4cf4318410f805a043c0968c91134a1a746108143166e318466380c705e626c45f741438cda313c2a48b2a821f043c648812d80fa00b461082df1655043e63d8023005a043c0ea8bbf1606174c0218c11064e07c2087c0a1005a00841b68b8b03aa14b41bd40a7814e5cc2058c00b01b502262f280fd0285007e00f81d5003e156c005815d025a16fc0d184f302c2010a02bce6f167a069c0d58e6c803f0084044837500de002c121801f02ca157c0fc82590ca6053c0ed85ed07fe015c0e5817d02fe074c0e784f703a204cc12894330161015e00f8243267a01842af84ed00de09dc09980568113002c07e8019073a07ec087405780665e5200fc01f02161b9c9c6401f8486157c13b806f00c21d4c00580fd01f203a40a592dd011203c40fc80570eea077438681cf026614ac0da801f04a207a40f082610072290c7d941dd839e070a044d7790a8d015e121855f2a5e022402b854681135154121948700c205e4005827701fa1d4c0668089010e616c07681dd23621cac0c8830f0a1e1bda13dd7ad206e41d4a2a81af1ed907ee1ca81fa848709ec0d486e71771026e04d824284f709dc0bc827b050a09f2143c4a100663d12142c1810b6e3a0213ec1a90dce4ca213dc4ed01fa5e4213bc0fd2f22018426340b194f2054413b87c10162244417c42779032223c13b93ed160509ce0cc94871e8909be37d89f084db0644b24857884cf1b8c3ae41ad8b7205e2022c729008a13220a3c1470d95026e0d6809a84bf113c738409b81363bbc0d58fe6837306e419b4255892e1594121c2430eb50936008850083ff07fc35341b38c0e285c0d992de849302ec1338f8900024812123c9fd16ca0e0c576424392764d6211dc01500f108d613a8279147228440de8e8a845b4f4418f422ba26a036a0e0d08705322fdc10741ad813606b40e08ee4844709449744215824611b2025c8710d520fac93782b30fb6096c2d0889d0fce026410b804a80cb1a1c0328a628097111c6cb909111020cbc21f804a83d707ac10a93f88443199c2b2421f81821332062c4f90a46159c8e34003818a000a016c6a10059034e35080d281931a8406440358d4200d210ac53b000505de0bb80028017002c00142138d424d32106c4d90005009e013800284030b4c00141fb8c8a000a0fcc3010005025604a8002833f067c00141f7a612000a0f9c6a1084107ae2a9800280c3018400141e785ae000a0efc4110005024e04980028083010400141198d4204620eed00f0005019e033800283b71fdc00141d98d4246820e8c795000507368ea80028387187400141bfa64a000a0dac773000506a688a8002834748fc001419b8d42430a0c7c6a118b105c63508ac482db1a8450e415f8bae000a0aec4930005056ec2e800282ab1a84377414fad1e000a0a5d62d000505263508e028287543c001413fabd6000a09ad353000504ce36a8002825b18f4001411d8d86000a08bc67f0005043e3c48002821b18b4001410b9ac6000a082c8a1000503fe350923a81fb1a6c00140fb8d32000a07cc679000503c6237800281d711a400140e98d7a000a073c6b90005036e35f800281ab408c8d440c58016615a037c5e9005900c61518a82805b0e2c27a80c50b32000c06a86490ac6154400180c501aa01bc016838b09ea158c073803114aa19b437d80db15be2c6458a85f50a461d743c58c0315e1036e37d80db25b22cca06dc457241e17d429184d70176299c1b88ae281ab0e2c01684f50b32500c3c0875f29aa1dfc0b28cc301aa036c58b8c9116621bec2c640dba9aa039c37d980f118e230443792c301b6483c9428b3281cf070c5c540e3813229a206dcadf229a591206acaf915e203ec57e40d38b760fea068c2e10a69032632c864b24963e7c7f594cd2e3903161c5944d00324e9c9a5933d27fa058c3a840b5872202dc3a5407382d601ca057c17d082d027e2ab8842813b148c18b409b837e138a04ac3fd0769024e005984280eb095c2a24073a4460d5c31d922480db12dc7bc400d827e0032033c75312e5000e010806706da000c0b5806d17b607540218b891652007419e833f1136328c9e388150e2e21bc236806880db019c1b7836d02f2) (ReplayFast.packedGroup 6 0x1d4c0bc81d50baa02cc29680430eea030408a40958ada00ac036802d0ac6025422b80c1014a16e40ae8495021e30241968c0a812b01b4060802b010e15b42b1806d012a029600d92e10002421a04ac5b9005a057424a8f6f26dd021e29e85370a82314a015c06d0182025401580870dc615b401680a6810f114c03686810ea6006c0678001210e0a6487a8111095e029414783b70d46580c7bb912505823b52015c0950ada01b4396802d0ea6021c087801b0002421c14c90f500563fbc243807f10c600a40ec80b6810f02c404a866d005a1cc42dc8267119221c404386a502864e6a058c06d019e02c408740cf8d3a1cb43a9801b000220dc14c90f5076e5572058c0950ada00b439886fb014f050c0a28b02810f1a2c155836d160500ae7648753053243d408890e1223e0b047b480cf019a4e14015808703810256036809500360004058829921ea421c396802d0ea6029c04281d3008602de1db84bd04c20542053c06d012a006c00080b10532421c97090f5005a0ac434687310ea603348f683b7014e02dc02180290316060403f822f1fde0944147874f142e498c1159719074e12b447395f314424b7c3d181af02761e647b483ad07d63d1a05bc3470be2049c96840a7805a0f2401a80a681630304036409580da05e44d281d50bca05bc9448525008501c6822932c80db00b45214057838e29e2002ceeb1e1a08fc7a289e9030e06143f48057000a0f1413c83a8808302dc0204051816e010a020c043007f00fc0b0805100da0ff402084ee80db00fcafd80b080a300fc0b095fb2d0202c201fc03f0a2a058401f8677004601c4afd873d0e8601443ab81530102000491b92df2546069c1ae81750c0e162c1104051807e14b41a083470e861cf40b0803f0cee01c4afd929907f2014429580c10d0225ec3278109086a55541d7806c80a34a641fc816106821d0c39e803f0cee148401180712bf614ac4318ef900a2193c130819102ca0084687811310ba1142028c52b0046061c12787430e7a008c03880010ac2125c14a8e6706b500fe028803f0682008c03895fb0176192421480bf01e6063c0ad824e80a300fc1a0805125322254060805d94860082028c34100e2056c05f8428807f008c0b095fb064e132c263968100ba13cc1fc88952e3a03040289411007e0254343871b01aa038400b8bd715061c040e486fd0bf6549c261825d0a5e07b445d82b704ea49cc065907b052e45b427e843d0ed90386343826f113e22ec45a88b30f16475c63692c90a5e032c5f586731525035601f8c2102c213cc44a968107f25c74028803f012a030405681d6812b0304011809501322b6201fc05102c25a0427983f90a7e0b6c4d1803e812b0304afd816109e60fe4a088023064e132c13780d526d61c3c04a40d584de2f8c04ac739116a1e2c9288c6c80a3058483084f2807f57ec4aa89fb00e248dc0b0842f017e00fc2b6857f098e14e4727873d0e860d0470f815310f646a496f8945045500fe05f97512bf600fc038923702c202540ad805d09e60f6408880d501c20144a9792df027a24c41198239048259ac882415b89d215da04ad5fb098e485c94c873d07fa225404a80c10046332c109802114f2184c12741518d02087a0a2c07d02f20a9460341318d1619b415d83450c5d049e394870700521d1c3108576820340bc2769459026241bc863819d1ecd03b60d281b10376431c837954f1ecd035e2ad80ca800f002c79c853303d6057c003935681a703e421b40d19fde13da05ad2e3183a0e0423d944718dd02aebcc8179003e115c068848b0156143c28986e70dbe008c22991b1274651547ef80b51fae09ea068c01f08a61034a65852b271a03440bf8437085e1124008817902fa05fc22b9371004600b422980d701a604444aa857b2389035e010905900362a6c1c8932d02a2250c2d58e9f154903462958453003e008c11840abafc6114c37396930a5602ac0bc87e102fe531c3bc40ab803e008c29594cb2d26122437386f50dbe00b43a380ab02fe060c2b880d112de0c2c53c40d189da09ca055c40d086e049c21740a3a90e08b2029c00d0086014c9a5812c80a743740c8907d290e2b5a006c08100020e4402980a30222008405584752a9e05fc0be823501a23dd48ad8ed3207e3f2488180d7001903460ea80ab02ea01bc51640ab8102008400081110146014c124839100de1a140ea80ab01a2521c0768275220641540db8f2881db02ac02980810042028c1c8834d01da41f48ad8fc918660514080835881db014c037868503aa28b2068c0010222344c48d81712f4d02ae02981d303aa1a1403793d1019a28b42c740a383aa014c21880ed27a2014c12480810002074c0be818b01560b6c0bb80a307de3e2c08840ab810203b40be94e927a2014c124800121ee082c04780ab03b206ca055c08101da05f4a7482490416023c87b82110316074c0c4800101b6056c0a780cd2b864abc05583bb01a103b6029843101020e440378053000203b40c0818d145a246a0b8c53700f903b60408021000204441c8806f21c2014c0768475145a0f2a076c197290e06b418a405380de03b40ba805281db03b4295836681db01bc0294081810203b400c934b2616058a076c00300620204124839d02fe3af4088802104f205d40c094f52329000ec2b82490102)))) (q (q (ReplayFast.packedGroup 6 0x42600981a08207004c08141058026608a080c0130c2d03f6009984e81ef004c2ef40f580263c52079c013066103b60098a2c81cf004c28e40e58026343a070c01330a10366009964281af004ca3540d580262a82067c01317bd03260098b64817b004c60240b7802626b2059c013135102c6009838c8157004c61740a980262e52053c013163902960098c128147004c2b5409f8026159204ec0130acd02260098aec810b004c5cd407b80262df203cc01316e501ce0098aae80df004c566406d80262d22033c0131719018e0098c9a80c3004c55f405f8026308a02cc01318f901460098ca08093004c596403980720124028801301762afa028c01318a2004c1c68617018e01442b38f57267a0334a2a8085169d014600980c702f2608c2958165267a3d5461180c70d2e252cb57836d28c220f431c857f08990126009803902f229ac57f82d50092185c581838d06da223459c91630ad2014497d88cd2c5e4cec00586cd16910146bfc83548093004c05d8a6a807305e45d6803900922c0c05d805f14cd01260098179175a00e4024943111a61e2c38e805100b21d5c02f8567154e0034063806100c65baca4380cd0dc21ba40c8808504c1018e00689e927a2014a030d33d1ee9017e009982480b305e45d68a9280a3004c0bc8703175a02ec1c68051301e004c060800b027e04149c290e101ea127c18440518026030405d81790a420144c118165267a301c9ec81cb0afa10a4b1a405180261a042b38c0b0792344405482ee8073004c0bc8bad09f2159c01c8049950602ec5db40398e06141c2918bad0e3a0e1c67a82d527b6206c31b887309661904282863508fe4c7401c8b030176298a01cc0132862235c937816902ce05941c380390092161c0e5819d07a64f0c1c682b7240a2a8a024d43111ae49bc1c3804901ca03649e14049a862235c93782d5070e1c74024805127860ad410b82c480a30b540ce81af0b0a0c8451283e906524c5a024c8ff0fde1fcc425846300c60fa43c3858504360c9201cc38711ca4c0438e8bed117e027c7d18217043a115422c83c728be0b12016c01300820cc2015c0130ad100a6028874e803f02440e9804280370d041048a0d0c460c1c31081230122173405e4013802602240bc801300c201bc009801f00fa006c0148c0706362a8c009811c8053006c603801b005607840248c4e8037006c3968029005a00ac0f0803900930db404e40398a82004c08581e10016007c2dc80fd0ea62edc581832b018e34c4549814b00ce07dc060813f03ce3d24100810504ca09a41c8826d140a01ea016c72d0056004c00f85b901f2004c085800b0a8203f410680e708a60ffc01685870396045c021402d880a21dc43a8841255a4ecc9758b028057004c00f807c8053006c3968c210026007c2dc80290e0a004c00f810b17de0dd459b8b3b15961d8408e8b8a805330845ee84dd1655008e07c80e88037004c00f85b90112006c63d8023186e3dbc0a08c1d0e56158c0d440238026007c00d83bf0112158c009801f0b72008c5c5836d039a0dd4039807c8047004c04484c70045006e0098089098e007c00d8563010e008e8e1811d0071006e0098089098e007c2b1808700363dbc8e1401b80260224263801f238607841b6801a8027004c010401b82f211f404e8f6e8027004c014801b03aa02ca009c02b00520c3400d802d02f2004c0089455008a163c9c080f702223f741c88022808b14f42a08c4280470dac0be8771079605cc0434013805600a4186801b0026369ca43933d0321004e022802900560c342868023003600b400989e9050e058cb914013802600ac014850d061a006c02c4045805200ac186850d0046006c01680450026012402cd1cd019a4cf496e81550a950126143816b1e9a07f431f81ac802700ac014830d0a1a008c00d802d0d3a1caca6a80010146004c14381490531011601580290a1a0c34011801b002a00b43a9830b060e1ba437a8049008a1a740098149050d0126994848c808b00ac014801b06161bd428681790a425f8c0244029af3200ac00d872d002a1d4c02c93f305624b841a083431996017c44193810052117c10c80450316032202cc02b003600543a9805902f207540b7807902590166016815d021e01f437d92d9180d0126016815d1ede043ca848c1c8037016402485d50036043c016806c809301640158015005a1d4c3ba8777009226940ea82f30a5a04dc186848d022a14242cb404980b2158c3ba8001005600543a980a5099612b425484a3044e029c79c8341199613940e99455043200a4111818b02fa06247f8804912b1029e016810f02ba05e460e85b92a11029601693f3021e01b60ae8b030df6051202cc02b005a1d4c06b80ab0abe0164286817900da1dd405291b509a2092a052c30d25ba14ac0528033012a030408a8042814b121c7f7827b2f2a05cc0be839101a2025401b406d8056157c286830d00b2035c055802d00da029401980a71fde076408c945507fe3c0ca8b817f02fa08a489085dd1eda0b0476640a7a31203b408040a581ae532c04ac2f103b101b6021802b01ae157c2868179061a0164016806d0066097c4e985112ce646c2036c02b0abe0c343a980c100da4e142988681053d01b652781630a225c8c0cc402b80da00ac06b828280570254015806d005a) (q (ReplayFast.packedGroup 6 0x4600f85430cda1a1c00189c719a6235c46988d90bda21c43c5878f0d52162400884cb06821d3401b402b8ada14ac01794cb01e6114c0e585e6801f007c2ee8111000214ac007401f800605e40ea802b0fda01049998527003d00ae0bc81d50006011c0158178806718cc015c52d005500c60ea804300060d240ea84e126660d1c236401589f2000c33680152412356c290817903aa011c015c1d50082028c2ce4015805601042a78b13071213e4051851f02f213c42918c07010200049028c4317860054551812b061a0aec804402b8a9e2c4ca1488d30f160e24015817909e2148c2d481650006301c32f81368057000c00e813716ea00bc8f98aa2803f013c0bc4015a41204da008ca431f1a2b02001c0030df609bc37180990c522af2001c003003e0e2401588d30f16603c0178011003e005400081d500060e2401588d30f16603c2908097037a068a00fc00300220094015801f11aa234c229886f0f16603c018824901c61c44034403180060094581802f00c9009601883811605007e00186870cda00ac46b88d310e21e2c3548bd1301e009404c8a6901be007c2698b02804b00ac469878b301e148400188d710e219342f6868700224a5c0198249004a2b8437f8a62804b07542738025164900ce0018687160607d400b802f1505005600183890056234c3c5980f006600bc00a403380060e2401588d30f16603c01a871111aa21bc46b887124de1f6c343866d002207542b691f30b420aec44e87e711be0acc3548237018618042239093110e00cc84895d303de33049e88fe0802b004400a80e0807b02c41cb401580060e2401588d30f16603c01a88d510de4c743fc88d710e200442b68a830222005453982bd057e1c441c489af0622289419582d50c0201340948bff0b6600f417a4015b01e148433681d505b6139c5cf8ab7004a00542f6899c806b02640178abc8057000c00892c118362904297854f01963182001c0110056000c124800102320442015c05f006a02dc05980bd069a03dc336801103aa15b4024810301621a2c0158119022a2a0c0f2807717fa429c1a28131047a1b3c45a8446805700d405e834d0056012434580f70022007c275929b056e038201ac34d005603dc0088379006a043c058801f0a5a465201ac2d9005603dc962837900220754030801f2742230490a804923c2508c0b2807d0a522e92015c02b00cd00ce00882bb0e2e1a2c33681d50ada21c402588de805700ac124802106e20182015c05f069a078433697c700910056509801503aa19f401285ed04c6114c035983d03c6555c31340258cfa005421685c7017260f4103821503310046012802b013a03b401981d3002200340ec819b01fe04441fb91c3235a46941d1803500420e4402b8ed3290e05fc8f5405782ae1e8c4158082806b07641fb91a50022044424380d1239609040e980ff235a066c8e1915b029a00d476980dd133500d624380d11fde063406081890172471c010803700ad00ce02180251fde121c1a5802b01da027486e8025090e05e479e8573084e26fc08d830f269100ae01287550c920414b39802b006600d402d801511de058c07e405b806a00947f78487069500d60158042806714ac0bc8f3d0ae500ae2958649004a05e404a819b004200aca3480450066470a015c52b004a066c08281d9081a05fc1fb84390cfa19a40e980ff0042025432484530a5e00ac28984751cd6045c668813c804b05e402d8457004a0034038852b020a532c0bf8021089210bc03f8847076600d42978225014a0dbc03940358a5605e4a348045006901c6012805b013a03b401ac0110c0e073c0bc80352d1a04e201ac18d0302062cb468ed320fa3f240a391c2804b00d40bc805b08ae432c8d8809d01ea00ac28984ab0eaa1924a65840d02e600840218071004a1f949a3407f955a0dbc608405b82f2016c2958105011601fc865408ba99614ac0e781d30022553c0bf811100423da4224842f1d920b0413c911f156e3b3c8de85fb014101fe0158e4f02f246c425693270086521c0cc8485085d016e04e80ed237500d60bc852b013a03b409690dd006a3a0496e8f75033a41f49a58042806b14ac04e80ed1cce04b428a88fb04764efc2f88042805f007c29080c10176048c017808f01160b1c02d91ed21ea0814134807f024a06640cb817b006a04ca03fc681018243d45638438805f0304290808d005e01fc0488199020e0652048c6810182074c008809121ea0ef421c407f839e03ba017c08d005e030400f852100fe083c008805b01df047c0cc408d8182148407780110332002c091801f024a0234243868101820482091c0c1003e14840ea8f93032a0564021412188162224c1e81fe81df1a04060801f0a4243d416189cf00fd026e0608f7301360004161401f8a42030434084030282048c090805b01de0bfc101801e82831a04060919b0332073c0e9801101225d4487a93a4815f0d040fe8a1301de006c34080c10b4e10e44b380150246016c2e682fd040647b4048866303a619540ca8729015d04f624e8cd2800f15b400580070692067c06d953903a646c2009c013234d001e00980068277004c12a4137802607ca062c0130189046600991dc8013004c004411780264942057c013015d045600992128227004c135410f802613fa085c01305d9) (ReplayFast.packedGroup 5 0x2c00381d3036a067a003c00102f200441a48347001206d40034009800200441a38349001614ac0da809d01b61d14004401180020044000874f0052077c021800d016100460af8042801f003402993d1025900260008179036a3a02002c3610085000e0bb8001801e00ac000810b001e01240018001000a05e40ea852d0012010a002c031001e0004033837100260aec12d868b0056148c94d82810bda07b40024003801e017c0008011001e039400187070056005429181790cfa046402480cf055e0144306883f06a10056000800f0cda007a004c0030e0e07543ab80330e52138441f83cf266659640934005aec2000a000c0050056000c00e81790a460d04008800f002a000405880091492178c9e890e102320f4406740158056000c00e81790a46003c040810100290016001801d02f200ac27c800f061a027c018831b000a00340678101016213ec0554005800600740bc802b09f2021c04f830d0682284c002808100350016020800306820c347f1801d005a1cc400080b1000a0b6cb7540318022003c030402b8022003c010803101020034015864900dd00c6008800f000602c429980e48057004400780030002044415d80211e72042200dc09f02765d241e940158022003c03080cf06a6017a008c01b002a00440078059000600ac295809d0682284c0bc800f0bc60404058803100aa496c0978487070900c62958a0903024cf404d402b815e050200dc015005e19b400780bb003605e413880390a82039c0528979014d006e00780bb002a05e406480790036021426e808880370a0c00ac02f0022003c00181d5003a14b40218031015200cc01f952f01560bdc1b684a71e950046017848f00560044001801d2c825b4402081128023123c0208037002a19b4001802b003a1d744648871118e006c1a0801108a600d4057818b007900de00a866d00561d744648871118e003c15b801108a61aa434580488023003ca6580d70022017c06785a520cd00d600183410cda003c183920703da5d8c2f689250d4a1a2c036402b8cda003c05d801f80ce017c067897900910056380800f0026004600780030036018a007c0110d0e007c00780410056000c2b6840d0a5600545d681f5006a29ca00ac687003e003c02080030ada0054bbd88d30f1600ac206852b0c922a4c8f98b69006b00ec016402b804a00aa00ac649182a00541c0802a802b30540fa8ab0801f004400786490161003e0078011802a01f2007c081004a00441ce82b7001e0062008c01f0906000c39486870022114c22b8c07299607d455140118396007c01286870bce00bc9c6817302fa0042012c3890049))) (q (ReplayFast.packedGroup 4 0x2e2c1b88038800b000c0078009008600040048003001a1bec0058327180e1a4c8d985ed01b6053c07580f1027e001402e40118bda11ca006c001001a001c0108011069a0db40f0401180060044007c16d001d0046010800301ca01e41388038801b0024005802701f9000e01081790a8605e42a0800d00e60dbc1b880a5000601ea006c0010012002c1ce824901610026000800b02f20034004852f008a03b42a08543090602945dc818102fe008492a836f21ea01ca004c001001209c40e981cf00160444008802101f2052c00980e9038605fc0be87b71e323a7a009c00100160444004802104ea00440e780f902960414074809d09ee09448814011801a00242f586830cb200340048011018e004c0fa8c068027003405680a48023074c06680091eea02740088e8302fe063406c40118002002c088827900410026000800d03a6001c00480fb019a00440098a63002a031c741801901aa0df40588f5880330004005811103a6033400681cb016a009446c8f590f820e440e280210c3e3d2200ac07325de2a42009c0090022074c06681790cb205fc0c680d9018a027453392d3154d004600081d3019a1964005802f210e17640c680d9013a0c52004c001039e002c00481b50296095c00680b1003100260008022800f000400883470692) (q (ReplayFast.packedGroup 2 0x13c001c001001600241ce8009000600340028007002e1bec1ba944711aa234c4378345150600040058043027e0c9c008814e800f00040028009000e002c1ce804300420dd4193836d06de2e2c19f833d01f204740da8a8301b603a42f68a6901f645cc5694005800a001c61080010006002400380270042) (ReplayFast.packedGroup 1 0x80030126000c00081d5000a001c0b08134800f000c29680030002002c0028257021a06fc0ea85a300ea000405f80d2800b)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36969 : (runProg 6 (evenMask 217) (s36969,get4 s36969 0) p36969).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H3_R1_H3_R1_H3_R1_H1_R1_H3_R1.H1 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
  have Z150 := (m.upC 3 0 [1, 19] (by decide))
  have Z151 := (m.upC 3 0 [1, 35] (by decide))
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
  have Z182 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z213 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z214 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z218 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z219 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z253 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z262 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z268 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z269 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z274 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z289 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z295 := (m.upC 6 0 [4, 14, 22] (by decide))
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
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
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
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z614 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z633 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z634 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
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
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z730 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z731 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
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
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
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
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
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
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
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
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1417 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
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
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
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
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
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
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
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
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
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
  have Z2296 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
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
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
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
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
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
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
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
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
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
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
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
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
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
  have Z3177 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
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
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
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
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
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
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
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
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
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
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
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
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3915 := (m.poolC true [26] [1, 2] 1 0 (by decide))
  have Z3934 := (m.poolC true [41] [1, 2] 0 1 (by decide))
  have Z3935 := (m.poolC true [41] [1, 2] 1 0 (by decide))
  have Z3962 := (m.poolC true [59] [1, 2] 0 1 (by decide))
  have Z3970 := (m.poolC true [62] [1, 2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4124 := (m.poolC true [21, 22] [2] 0 1 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4128 := (m.poolC true [21, 25] [2] 0 1 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4132 := (m.poolC true [21, 26] [2] 0 1 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4146 := (m.poolC true [21, 38] [1] 1 0 (by decide))
  have Z4148 := (m.poolC true [21, 38] [2] 0 1 (by decide))
  have Z4149 := (m.poolC true [21, 41] [1] 0 0 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4151 := (m.poolC true [21, 41] [2] 0 0 (by decide))
  have Z4152 := (m.poolC true [21, 41] [2] 0 1 (by decide))
  have Z4156 := (m.poolC true [21, 42] [2] 0 1 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4168 := (m.poolC true [21, 49] [2] 0 1 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4172 := (m.poolC true [21, 50] [2] 0 1 (by decide))
  have Z4177 := (m.poolC true [21, 59] [1] 0 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4185 := (m.poolC true [21, 62] [1] 0 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4189 := (m.poolC true [22, 25] [1] 0 0 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4191 := (m.poolC true [22, 25] [2] 0 0 (by decide))
  have Z4192 := (m.poolC true [22, 25] [2] 0 1 (by decide))
  have Z4193 := (m.poolC true [22, 26] [1] 0 0 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4197 := (m.poolC true [22, 28] [1] 0 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4200 := (m.poolC true [22, 28] [2] 0 1 (by decide))
  have Z4209 := (m.poolC true [22, 38] [1] 0 0 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4212 := (m.poolC true [22, 38] [2] 0 1 (by decide))
  have Z4213 := (m.poolC true [22, 41] [1] 0 0 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4216 := (m.poolC true [22, 41] [2] 0 1 (by decide))
  have Z4217 := (m.poolC true [22, 42] [1] 0 0 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4221 := (m.poolC true [22, 44] [1] 0 0 (by decide))
  have Z4226 := (m.poolC true [22, 47] [1] 1 0 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4237 := (m.poolC true [22, 55] [1] 0 0 (by decide))
  have Z4239 := (m.poolC true [22, 55] [2] 0 0 (by decide))
  have Z4241 := (m.poolC true [22, 59] [1] 0 0 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4249 := (m.poolC true [22, 62] [1] 0 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [2] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4269 := (m.poolC true [25, 38] [1] 0 0 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4273 := (m.poolC true [25, 41] [1] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [2] 0 1 (by decide))
  have Z4277 := (m.poolC true [25, 42] [1] 0 0 (by decide))
  have Z4281 := (m.poolC true [25, 44] [1] 0 0 (by decide))
  have Z4285 := (m.poolC true [25, 47] [1] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [2] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [2] 0 1 (by decide))
  have Z4297 := (m.poolC true [25, 55] [1] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [2] 0 1 (by decide))
  have Z4325 := (m.poolC true [26, 38] [1] 0 0 (by decide))
  have Z4326 := (m.poolC true [26, 38] [1] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4329 := (m.poolC true [26, 41] [1] 0 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [1] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [2] 0 1 (by decide))
  have Z4333 := (m.poolC true [26, 42] [1] 0 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [2] 0 1 (by decide))
  have Z4337 := (m.poolC true [26, 44] [1] 0 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [2] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [2] 0 1 (by decide))
  have Z4353 := (m.poolC true [26, 55] [1] 0 0 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4357 := (m.poolC true [26, 59] [1] 0 0 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4365 := (m.poolC true [26, 62] [1] 0 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [2] 0 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4377 := (m.poolC true [28, 38] [1] 0 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [2] 0 1 (by decide))
  have Z4385 := (m.poolC true [28, 42] [1] 0 0 (by decide))
  have Z4393 := (m.poolC true [28, 47] [1] 0 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [2] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [2] 0 1 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4409 := (m.poolC true [28, 59] [1] 0 0 (by decide))
  have Z4417 := (m.poolC true [28, 62] [1] 0 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4513 := (m.poolC true [38, 41] [1] 0 0 (by decide))
  have Z4514 := (m.poolC true [38, 41] [1] 1 0 (by decide))
  have Z4516 := (m.poolC true [38, 41] [2] 0 1 (by decide))
  have Z4517 := (m.poolC true [38, 42] [1] 0 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4521 := (m.poolC true [38, 44] [1] 0 0 (by decide))
  have Z4529 := (m.poolC true [38, 49] [1] 0 0 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4537 := (m.poolC true [38, 55] [1] 0 0 (by decide))
  have Z4543 := (m.poolC true [38, 59] [2] 0 0 (by decide))
  have Z4549 := (m.poolC true [38, 62] [1] 0 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4553 := (m.poolC true [41, 42] [1] 0 0 (by decide))
  have Z4557 := (m.poolC true [41, 44] [1] 0 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [1] 1 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [2] 0 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [2] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [1] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [2] 0 1 (by decide))
  have Z4565 := (m.poolC true [41, 49] [1] 0 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [2] 0 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [2] 0 1 (by decide))
  have Z4569 := (m.poolC true [41, 50] [1] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [1] 1 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [2] 0 1 (by decide))
  have Z4573 := (m.poolC true [41, 55] [1] 0 0 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4576 := (m.poolC true [41, 55] [2] 0 1 (by decide))
  have Z4577 := (m.poolC true [41, 59] [1] 0 0 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4580 := (m.poolC true [41, 59] [2] 0 1 (by decide))
  have Z4585 := (m.poolC true [41, 62] [1] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4589 := (m.poolC true [42, 44] [1] 0 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4597 := (m.poolC true [42, 49] [1] 0 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4605 := (m.poolC true [42, 55] [1] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4625 := (m.poolC true [44, 49] [1] 0 0 (by decide))
  have Z4633 := (m.poolC true [44, 55] [1] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4637 := (m.poolC true [44, 59] [1] 0 0 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4640 := (m.poolC true [44, 59] [2] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4677 := (m.poolC true [49, 55] [1] 0 0 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4689 := (m.poolC true [49, 62] [1] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4717 := (m.poolC true [55, 62] [1] 0 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4725 := (m.poolC true [59, 62] [1] 0 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z5057 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [21, 38, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [21, 38, 50] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [22, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [22, 26, 50] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [22, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [22, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [22, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [22, 49, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 38, 49] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [38, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [38, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [38, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [38, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [38, 50, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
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
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6028 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6036 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6052 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6076 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6089 := (m.poolC false [6, 46] [48] 0 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6092 := (m.poolC false [6, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6097 := (m.poolC false [6, 63] [48] 0 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6188 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6229 := (m.poolC false [10, 63] [48] 0 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6292 := (m.poolC false [12, 63] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6301 := (m.poolC false [15, 23] [48] 0 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6345 := (m.poolC false [15, 63] [48] 0 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6508 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6522 := (m.poolC false [27, 46] [48] 1 0 (by decide))
  have Z6524 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6565 := (m.poolC false [29, 63] [48] 0 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6598 := (m.poolC false [30, 63] [48] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 63] [60] 0 1 (by decide))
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
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6685 := (m.poolC false [43, 63] [48] 0 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6714 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [6, 18, 30] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [6, 18, 46] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [6, 30, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 29] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 63] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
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
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h15 h42 h62 h64 h78 h87 h91 h94 h96 h102 h103 h106 h128
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u79 := (R u15 Z705 15)
  have u32 := (R u96 Z1606 96)
  have u38 := (R u102 Z1924 102)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u61 := (R u62 (R u57 (R u53 Z3110 53) 57) 62)
  have u126 := (R u62 Z3158 62)
  have good : Claims4 f s36969 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3575,Z7220,(R u1 Z4 1)⟩,⟨Z899,(R (R Z4572 u42 42) u106 106),Z899,Z899⟩,⟨(R u68 Z1864 68),(R Z5502 u91 91),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨Z2683,Z6498,Z2683,Z2683⟩⟩,⟨⟨(R u68 Z166 68),Z3778,Z7400,(R u68 Z166 68)⟩,⟨Z1098,(R (R Z5091 u91 91) u103 103),Z1098,Z1098⟩,⟨(R u57 Z2102 57),(R (R Z5762 u42 42) u106 106),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u117 (R u102 Z2789 102) 117),Z6728,(R u117 (R u102 Z2789 102) 117),(R u117 (R u102 Z2789 102) 117)⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4152 u42 42) u106 106),(R (R Z7563 u64 64) u128 128),(R u1 Z392 1)⟩,⟨Z1329,(R (R Z5224 u87 87) u103 103),Z1329,Z1329⟩,⟨Z2302,Z6030,Z2302,Z2302⟩,⟨(R u62 (R u57 Z2951 57) 62),Z6923,(R u62 (R u57 Z2951 57) 62),(R u62 (R u57 Z2951 57) 62)⟩⟩,⟨⟨(R u78 Z682 78),(R Z4314 u91 91),(R (R (R Z7765 u64 64) u94 94) u128 128),(R u78 Z682 78)⟩,⟨(R u15 Z1569 15),(R (R Z5374 u42 42) u106 106),(R u15 Z1569 15),(R u15 Z1569 15)⟩,⟨Z2472,(R Z6254 u94 94),Z2472,Z2472⟩,⟨Z3263,Z7050,Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3602,Z7261,(R u65 Z24 65)⟩,⟨Z940,Z4605,Z940,Z940⟩,⟨(R u102 Z1961 102),(R (R Z5548 u42 42) u106 106),(R u102 Z1961 102),(R u102 Z1961 102)⟩,⟨Z2706,(R Z6558 u94 94),Z2706,Z2706⟩⟩,⟨⟨(R u65 Z212 65),Z3823,Z7441,(R u65 Z212 65)⟩,⟨(R Z1127 u94 94),Z5114,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2215,(R (R Z5782 u42 42) u106 106),Z2215,Z2215⟩,⟨Z2859,Z6799,Z2859,Z2859⟩⟩,⟨⟨(R u78 Z472 78),(R (R Z4193 u87 87) u91 91),(R (R Z7626 u64 64) u128 128),(R u78 Z472 78)⟩,⟨Z1364,(R (R (R Z5269 u42 42) u87 87) u106 106),Z1364,Z1364⟩,⟨Z2348,Z6089,Z2348,Z2348⟩,⟨(R u57 Z3014 57),Z6946,(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R u15 Z709 15),(R Z4353 u91 91),Z7805,(R u15 Z709 15)⟩,⟨(R (R u96 (R Z1658 u94 94) 96) u128 128),Z5402,(R (R u96 (R Z1658 u94 94) 96) u128 128),(R (R u96 (R Z1658 u94 94) 96) u128 128)⟩,⟨(R Z2505 u128 128),Z6322,(R Z2505 u128 128),(R Z2505 u128 128)⟩,⟨Z3373,Z7098,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3684,(R (R Z7292 u64 64) u128 128),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u4 Z989 4),Z4683,(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z1982,Z5585,Z1982,Z1982⟩,⟨(R u53 Z2729 53),(R (R Z6650 u64 64) u128 128),(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R u102 (R u78 Z274 78) 102),Z3873,Z7468,(R u102 (R u78 Z274 78) 102)⟩,⟨(R Z1203 u32 32),Z5157,(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨Z2237,Z5825,Z2237,Z2237⟩,⟨(R Z2911 u128 128),Z6861,(R Z2911 u128 128),(R Z2911 u128 128)⟩⟩,⟨⟨(R u4 Z555 4),(R Z4226 u87 87),(R (R Z7681 u64 64) u128 128),(R u4 Z555 4)⟩,⟨(R u96 Z1433 96),(R Z5297 u87 87),(R u96 Z1433 96),(R u96 Z1433 96)⟩,⟨(R u15 Z2410 15),Z6142,(R u15 Z2410 15),(R u15 Z2410 15)⟩,⟨Z3093,Z6979,Z3093,Z3093⟩⟩,⟨⟨(R u15 Z725 15),Z4404,(R (R Z7845 u64 64) u128 128),(R u15 Z725 15)⟩,⟨Z1765,(R Z5430 u91 91),Z1765,Z1765⟩,⟨Z2601,Z6382,Z2601,Z2601⟩,⟨Z3465,(R (R Z7157 u64 64) u128 128),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u4 Z150 4),Z3737,(R Z7353 u94 94),(R u4 Z150 4)⟩,⟨(R u53 Z1041 53),(R (R Z5062 u87 87) u103 103),(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨(R Z2052 u38 38),(R Z5729 u103 103),(R Z2052 u38 38),(R Z2052 u38 38)⟩,⟨(R u117 Z2749 117),(R (R Z6700 u64 64) u128 128),(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R u4 Z351 4),(R (R Z3934 u42 42) u106 106),(R Z7491 u94 94),(R u4 Z351 4)⟩,⟨(R u121 Z1279 121),(R (R (R Z5198 u42 42) u87 87) u106 106),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2274,Z5958,Z2274,Z2274⟩,⟨(R u121 Z2934 121),(R (R Z6900 u64 64) u128 128),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u68 Z592 68),(R (R Z4274 u42 42) u106 106),(R Z7736 u94 94),(R u68 Z592 68)⟩,⟨(R Z1495 u94 94),(R Z5322 u91 91),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R Z2448 u103 103),Z6206,(R Z2448 u103 103),(R Z2448 u103 103)⟩,⟨(R (R u62 (R Z3181 u61 61) 62) u64 64),(R (R Z7015 u64 64) u128 128),(R (R u62 (R Z3181 u61 61) 62) u64 64),(R (R u62 (R Z3181 u61 61) 62) u64 64)⟩⟩,⟨⟨(R u65 Z843 65),(R Z4549 u103 103),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u4 Z1828 4),(R Z5474 u91 91),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2659,Z6440,Z2659,Z2659⟩,⟨Z3538,Z7190,Z3538,Z3538⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3582,Z7235,(R u1 Z11 1)⟩,⟨Z908,(R (R Z4577 u42 42) u106 106),Z908,Z908⟩,⟨(R Z1893 u38 38),(R Z5533 u103 103),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨Z2691,Z6510,Z2691,Z2691⟩⟩,⟨⟨(R u68 Z170 68),Z3786,Z7415,(R u68 Z170 68)⟩,⟨Z1102,(R Z5095 u91 91),Z1102,Z1102⟩,⟨(R u121 Z2126 121),(R (R Z5767 u42 42) u106 106),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u53 Z2809 53),Z6749,(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R u65 Z421 65),Z4168,Z7575,(R u65 Z421 65)⟩,⟨(R Z1336 u94 94),(R Z5228 u87 87),(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨(R Z2318 u61 61),Z6042,(R Z2318 u61 61),(R Z2318 u61 61)⟩,⟨(R u121 Z2976 121),(R (R Z6931 u64 64) u128 128),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R u78 Z689 78),(R (R Z4328 u91 91) u103 103),Z7782,(R u78 Z689 78)⟩,⟨(R u15 Z1573 15),(R (R Z5378 u42 42) u106 106),(R u15 Z1573 15),(R u15 Z1573 15)⟩,⟨(R Z2479 u64 64),Z6274,(R Z2479 u64 64),(R Z2479 u64 64)⟩,⟨Z3325,Z7069,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3633,Z7275,(R u65 Z28 65)⟩,⟨(R Z967 u91 91),Z4636,(R Z967 u91 91),(R Z967 u91 91)⟩,⟨(R u102 Z1966 102),Z5553,(R u102 Z1966 102),(R u102 Z1966 102)⟩,⟨Z2713,(R (R (R Z6568 u64 64) u94 94) u128 128),Z2713,Z2713⟩⟩,⟨⟨(R u65 Z219 65),Z3829,(R Z7449 u94 94),(R u65 Z219 65)⟩,⟨Z1135,(R Z5142 u103 103),Z1135,Z1135⟩,⟨Z2220,Z5789,Z2220,Z2220⟩,⟨(R Z2883 u64 64),Z6810,(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R u15 Z499 15),(R Z4198 u87 87),Z7639,(R u15 Z499 15)⟩,⟨Z1397,(R (R (R Z5273 u42 42) u87 87) u106 106),Z1397,Z1397⟩,⟨(R u78 Z2378 78),(R (R Z6097 u64 64) u128 128),(R u78 Z2378 78),(R u78 Z2378 78)⟩,⟨(R u121 Z3028 121),(R (R Z6958 u64 64) u128 128),(R u121 Z3028 121),(R u121 Z3028 121)⟩⟩,⟨⟨(R u15 Z713 15),(R Z4365 u91 91),(R (R Z7822 u64 64) u128 128),(R u15 Z713 15)⟩,⟨(R u65 Z1694 65),Z5407,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6342,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3380,Z7107,Z3380,Z3380⟩⟩⟩,⟨⟨⟨Z88,Z3692,Z7301,Z88⟩,⟨(R u68 Z1004 68),Z4694,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z1995,(R (R (R Z5711 u42 42) u103 103) u106 106),Z1995,Z1995⟩,⟨(R (R u53 Z2736 53) u61 61),Z6662,(R (R u53 Z2736 53) u61 61),(R (R u53 Z2736 53) u61 61)⟩⟩,⟨⟨(R (R Z328 u79 79) u87 87),Z3877,Z7475,(R (R Z328 u79 79) u87 87)⟩,⟨(R u96 Z1222 96),Z5168,(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨Z2241,Z5836,Z2241,Z2241⟩,⟨(R u57 Z2918 57),(R (R Z6873 u64 64) u128 128),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u4 Z563 4),(R Z4239 u87 87),(R (R Z7687 u64 64) u128 128),(R u4 Z563 4)⟩,⟨(R u96 Z1439 96),(R Z5302 u87 87),(R u96 Z1439 96),(R u96 Z1439 96)⟩,⟨(R u15 Z2414 15),Z6162,(R u15 Z2414 15),(R u15 Z2414 15)⟩,⟨(R Z3100 u128 128),(R (R Z6991 u64 64) u128 128),(R Z3100 u128 128),(R Z3100 u128 128)⟩⟩,⟨⟨(R u15 Z731 15),Z4418,(R (R Z7851 u64 64) u128 128),(R u15 Z731 15)⟩,⟨Z1793,(R (R Z5457 u91 91) u103 103),Z1793,Z1793⟩,⟨Z2609,(R (R Z6398 u64 64) u128 128),Z2609,Z2609⟩,⟨Z3472,(R (R Z7171 u64 64) u128 128),Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3743,Z7367,(R u4 Z154 4)⟩,⟨(R u117 Z1059 117),(R Z5070 u87 87),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R u102 Z2068 102),(R Z5737 u103 103),(R u102 Z2068 102),(R u102 Z2068 102)⟩,⟨Z2753,(R (R Z6710 u64 64) u128 128),Z2753,Z2753⟩⟩,⟨⟨(R u68 Z365 68),(R Z4122 u87 87),(R Z7502 u94 94),(R u68 Z365 68)⟩,⟨Z1299,(R Z5204 u87 87),Z1299,Z1299⟩,⟨Z2285,Z5974,Z2285,Z2285⟩,⟨(R u121 Z2938 121),Z6905,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u15 Z614 15),Z4281,(R Z7742 u94 94),(R u15 Z614 15)⟩,⟨Z1499,(R (R Z5330 u42 42) u106 106),Z1499,Z1499⟩,⟨(R (R Z2452 u79 79) u103 103),Z6218,(R (R Z2452 u79 79) u103 103),(R (R Z2452 u79 79) u103 103)⟩,⟨(R (R Z3232 u61 61) u64 64),(R (R Z7026 u64 64) u128 128),(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨(R u65 Z854 65),(R (R Z4558 u42 42) u106 106),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u4 Z1836 4),(R Z5481 u91 91),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2663,Z6450,Z2663,Z2663⟩,⟨Z3543,Z7194,Z3543,Z3543⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3589,Z7245,(R u1 Z15 1)⟩,⟨Z915,(R (R Z4585 u42 42) u106 106),Z915,Z915⟩,⟨(R u117 Z1914 117),(R Z5539 u103 103),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨Z2697,Z6526,Z2697,Z2697⟩⟩,⟨⟨(R u68 Z174 68),Z3792,Z7423,(R u68 Z174 68)⟩,⟨Z1114,(R Z5104 u103 103),Z1114,Z1114⟩,⟨Z2191,(R (R Z5771 u42 42) u106 106),Z2191,Z2191⟩,⟨(R u53 Z2819 53),Z6759,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u65 Z428 65),Z4178,(R Z7592 u94 94),(R u65 Z428 65)⟩,⟨(R Z1340 u94 94),(R Z5234 u87 87),(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨Z2325,Z6054,Z2325,Z2325⟩,⟨(R u57 Z3000 57),(R Z6936 u94 94),(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R (R u78 Z699 78) u94 94),(R Z4333 u91 91),Z7788,(R (R u78 Z699 78) u94 94)⟩,⟨(R u96 Z1638 96),Z5383,(R u96 Z1638 96),(R u96 Z1638 96)⟩,⟨Z2487,(R (R Z6292 u64 64) u128 128),Z2487,Z2487⟩,⟨Z3339,Z7076,Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3642,Z7280,(R u65 Z32 65)⟩,⟨(R u4 Z973 4),Z4652,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u102 Z1971 102),Z5559,(R u102 Z1971 102),(R u102 Z1971 102)⟩,⟨Z2717,Z6602,Z2717,Z2717⟩⟩,⟨⟨(R (R Z250 u14 14) u38 38),Z3854,Z7456,(R (R Z250 u14 14) u38 38)⟩,⟨Z1153,(R (R Z5148 u42 42) u106 106),Z1153,Z1153⟩,⟨Z2224,Z5801,Z2224,Z2224⟩,⟨Z2898,(R (R Z6828 u64 64) u128 128),Z2898,Z2898⟩⟩,⟨⟨(R Z541 u79 79),(R (R Z4212 u87 87) u103 103),(R Z7649 u94 94),(R Z541 u79 79)⟩,⟨Z1409,(R Z5285 u87 87),Z1409,Z1409⟩,⟨Z2402,Z6106,Z2402,Z2402⟩,⟨Z3052,Z6964,Z3052,Z3052⟩⟩,⟨⟨(R u15 Z717 15),(R Z4377 u103 103),Z7833,(R u15 Z717 15)⟩,⟨Z1706,Z5412,Z1706,Z1706⟩,⟨Z2560,Z6350,Z2560,Z2560⟩,⟨Z3417,(R (R Z7127 u64 64) u128 128),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3722,Z7305,(R u4 (R u1 Z92 1) 4)⟩,⟨(R u68 Z1012 68),Z4717,(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z2003,(R (R (R Z5716 u42 42) u103 103) u106 106),Z2003,Z2003⟩,⟨(R u117 Z2740 117),Z6674,(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨Z334,Z3881,Z7479,Z334⟩,⟨(R Z1231 u87 87),Z5182,(R Z1231 u87 87),(R Z1231 u87 87)⟩,⟨Z2250,Z5843,Z2250,Z2250⟩,⟨(R u57 Z2926 57),(R (R Z6880 u64 64) u128 128),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u68 Z577 68),(R Z4250 u87 87),(R (R Z7704 u64 64) u128 128),(R u68 Z577 68)⟩,⟨Z1455,(R Z5309 u87 87),Z1455,Z1455⟩,⟨Z2418,Z6174,Z2418,Z2418⟩,⟨(R Z3104 u128 128),(R (R (R Z7000 u64 64) u94 94) u128 128),(R Z3104 u128 128),(R Z3104 u128 128)⟩⟩,⟨⟨(R u78 Z797 78),(R (R (R Z4516 u42 42) u103 103) u106 106),(R u78 Z797 78),(R u78 Z797 78)⟩,⟨(R Z1814 u103 103),(R (R (R Z5464 u42 42) u91 91) u106 106),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨Z2623,(R Z6410 u94 94),Z2623,Z2623⟩,⟨Z3495,(R Z7178 u94 94),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3756,Z7385,(R u4 Z158 4)⟩,⟨Z1076,(R Z5077 u103 103),Z1076,Z1076⟩,⟨Z2073,(R Z5749 u103 103),Z2073,Z2073⟩,⟨(R u62 (R u53 Z2758 53) 62),Z6717,(R u62 (R u53 Z2758 53) 62),(R u62 (R u53 Z2758 53) 62)⟩⟩,⟨⟨(R u68 Z372 68),(R Z4130 u91 91),(R (R Z7521 u64 64) u128 128),(R u68 Z372 68)⟩,⟨Z1310,(R (R (R Z5211 u87 87) u91 91) u103 103),Z1310,Z1310⟩,⟨(R Z2291 u106 106),(R Z5990 u94 94),(R Z2291 u106 106),(R Z2291 u106 106)⟩,⟨(R u121 Z2942 121),Z6910,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u78 Z633 78),Z4291,(R Z7755 u94 94),(R u78 Z633 78)⟩,⟨(R u62 Z1518 62),Z5336,(R u62 Z1518 62),(R u62 Z1518 62)⟩,⟨Z2456,(R (R Z6229 u64 64) u128 128),Z2456,Z2456⟩,⟨(R Z3237 u61 61),(R (R Z7033 u64 64) u128 128),(R Z3237 u61 61),(R Z3237 u61 61)⟩⟩,⟨⟨Z877,(R (R Z4563 u42 42) u106 106),Z877,Z877⟩,⟨(R u68 Z1851 68),(R Z5487 u91 91),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨Z2668,Z6470,Z2668,Z2668⟩,⟨Z3550,Z7199,Z3550,Z3550⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3595,(R Z7253 u94 94),(R u65 Z20 65)⟩,⟨Z926,Z4592,Z926,Z926⟩,⟨(R u102 Z1954 102),(R (R Z5544 u42 42) u106 106),(R u102 Z1954 102),(R u102 Z1954 102)⟩,⟨Z2701,(R Z6542 u94 94),Z2701,Z2701⟩⟩,⟨⟨(R u1 Z182 1),Z3803,(R (R Z7433 u64 64) u128 128),(R u1 Z182 1)⟩,⟨(R Z1123 u94 94),Z5108,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z2198,(R (R Z5776 u42 42) u106 106),Z2198,Z2198⟩,⟨(R u117 Z2833 117),Z6782,(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨(R (R Z462 u14 14) u42 42),(R Z4189 u87 87),Z7602,(R (R Z462 u14 14) u42 42)⟩,⟨Z1349,(R (R Z5263 u87 87) u103 103),Z1349,Z1349⟩,⟨Z2344,Z6076,Z2344,Z2344⟩,⟨(R u57 Z3010 57),Z6942,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R (R u78 Z704 78) u94 94),(R Z4344 u91 91),(R (R Z7796 u64 64) u128 128),(R (R u78 Z704 78) u94 94)⟩,⟨(R (R u96 (R Z1654 u94 94) 96) u128 128),Z5392,(R (R u96 (R Z1654 u94 94) 96) u128 128),(R (R u96 (R Z1654 u94 94) 96) u128 128)⟩,⟨Z2495,Z6302,Z2495,Z2495⟩,⟨Z3353,Z7087,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3651,Z7287,(R u4 (R u1 Z36 1) 4)⟩,⟨(R u4 Z982 4),Z4677,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u102 Z1975 102),Z5568,(R u102 Z1975 102),(R u102 Z1975 102)⟩,⟨(R u53 Z2724 53),Z6634,(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨(R u102 (R u78 Z263 78) 102),Z3861,Z7461,(R u102 (R u78 Z263 78) 102)⟩,⟨Z1185,(R (R Z5152 u42 42) u106 106),Z1185,Z1185⟩,⟨Z2233,Z5807,Z2233,Z2233⟩,⟨(R Z2907 u128 128),(R Z6845 u94 94),(R Z2907 u128 128),(R Z2907 u128 128)⟩⟩,⟨⟨Z546,(R Z4217 u87 87),(R (R Z7659 u64 64) u128 128),Z546⟩,⟨(R Z1419 u32 32),(R Z5291 u87 87),(R Z1419 u32 32),(R Z1419 u32 32)⟩,⟨Z2406,Z6122,Z2406,Z2406⟩,⟨(R Z3075 u64 64),(R Z6972 u94 94),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R u15 Z721 15),Z4393,(R (R Z7839 u64 64) u128 128),(R u15 Z721 15)⟩,⟨(R (R Z1738 u38 38) u42 42),(R Z5423 u91 91),(R (R Z1738 u38 38) u42 42),(R (R Z1738 u38 38) u42 42)⟩,⟨Z2585,Z6366,Z2585,Z2585⟩,⟨Z3424,(R (R Z7144 u64 64) u128 128),Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3730,Z7334,(R u68 (R u65 Z118 65) 68)⟩,⟨Z1023,Z4728,Z1023,Z1023⟩,⟨Z2039,(R Z5724 u103 103),Z2039,Z2039⟩,⟨(R u117 Z2744 117),(R (R Z6686 u64 64) u128 128),(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u4 Z341 4),Z3885,(R (R Z7485 u64 64) u128 128),(R u4 Z341 4)⟩,⟨(R u57 Z1248 57),Z5191,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R Z2266 u42 42),Z5861,(R Z2266 u42 42),(R Z2266 u42 42)⟩,⟨(R u121 Z2930 121),Z6886,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u68 Z586 68),Z4258,(R (R Z7729 u64 64) u128 128),(R u68 Z586 68)⟩,⟨(R Z1472 u61 61),(R (R (R Z5317 u42 42) u91 91) u106 106),(R Z1472 u61 61),(R Z1472 u61 61)⟩,⟨Z2428,Z6186,Z2428,Z2428⟩,⟨(R u62 Z3177 62),(R (R Z7008 u64 64) u128 128),(R u62 Z3177 62),(R u62 Z3177 62)⟩⟩,⟨⟨(R u96 Z804 96),(R Z4529 u103 103),(R u96 Z804 96),(R u96 Z804 96)⟩,⟨Z1818,(R (R (R Z5468 u42 42) u91 91) u106 106),Z1818,Z1818⟩,⟨Z2645,Z6424,Z2645,Z2645⟩,⟨Z3527,Z7184,Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3762,(R (R Z7394 u64 64) u128 128),(R u68 Z162 68)⟩,⟨Z1090,Z5081,Z1090,Z1090⟩,⟨(R u57 Z2095 57),(R (R Z5757 u42 42) u106 106),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u117 (R u102 Z2782 102) 117),Z6723,(R u117 (R u102 Z2782 102) 117),(R u117 (R u102 Z2782 102) 117)⟩⟩,⟨⟨(R u68 Z379 68),(R Z4148 u103 103),(R Z7528 u94 94),(R u68 Z379 68)⟩,⟨Z1316,(R (R Z5215 u87 87) u91 91),Z1316,Z1316⟩,⟨Z2295,Z6018,Z2295,Z2295⟩,⟨Z2946,Z6915,Z2946,Z2946⟩⟩,⟨⟨Z645,Z4297,(R Z7760 u94 94),Z645⟩,⟨(R u15 Z1565 15),(R Z5366 u103 103),(R u15 Z1565 15),(R u15 Z1565 15)⟩,⟨Z2463,Z6238,Z2463,Z2463⟩,⟨(R Z3258 u128 128),Z7038,(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨Z887,(R (R Z4567 u42 42) u106 106),Z887,Z887⟩,⟨(R u68 Z1859 68),(R Z5494 u91 91),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨Z2675,Z6486,Z2675,Z2675⟩,⟨Z3566,Z7204,Z3566,Z3566⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3577,(R (R Z7226 u64 64) u128 128),(R u1 Z7 1)⟩,⟨Z901,(R (R Z4573 u42 42) u106 106),Z901,Z901⟩,⟨Z1871,(R Z5505 u91 91),Z1871,Z1871⟩,⟨Z2684,Z6502,Z2684,Z2684⟩⟩,⟨⟨(R u68 Z167 68),Z3780,(R Z7401 u94 94),(R u68 Z167 68)⟩,⟨Z1099,(R (R (R Z5092 u42 42) u91 91) u106 106),Z1099,Z1099⟩,⟨(R u121 Z2121 121),(R (R Z5763 u42 42) u106 106),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨Z2806,(R (R Z6730 u64 64) u128 128),Z2806,Z2806⟩⟩,⟨⟨(R u1 Z398 1),Z4156,(R (R Z7565 u64 64) u128 128),(R u1 Z398 1)⟩,⟨Z1330,(R (R (R Z5225 u42 42) u87 87) u106 106),Z1330,Z1330⟩,⟨Z2304,Z6034,Z2304,Z2304⟩,⟨(R u62 (R u57 Z2953 57) 62),Z6927,(R u62 (R u57 Z2953 57) 62),(R u62 (R u57 Z2953 57) 62)⟩⟩,⟨⟨(R u78 Z683 78),(R Z4316 u91 91),(R (R (R Z7767 u64 64) u94 94) u128 128),(R u78 Z683 78)⟩,⟨(R u15 Z1570 15),(R (R Z5375 u42 42) u106 106),(R u15 Z1570 15),(R u15 Z1570 15)⟩,⟨(R Z2475 u64 64),Z6258,(R Z2475 u64 64),(R Z2475 u64 64)⟩,⟨Z3317,(R (R Z7052 u64 64) u128 128),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3603,Z7262,(R u65 Z25 65)⟩,⟨Z941,Z4620,Z941,Z941⟩,⟨(R u102 Z1962 102),(R (R Z5550 u42 42) u106 106),(R u102 Z1962 102),(R u102 Z1962 102)⟩,⟨Z2707,(R Z6562 u94 94),Z2707,Z2707⟩⟩,⟨⟨(R u65 Z213 65),Z3826,Z7442,(R u65 Z213 65)⟩,⟨(R Z1128 u94 94),(R (R (R Z5138 u42 42) u103 103) u106 106),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z2216,(R (R Z5783 u42 42) u106 106),Z2216,Z2216⟩,⟨Z2878,Z6803,Z2878,Z2878⟩⟩,⟨⟨(R u78 Z478 78),(R (R Z4194 u87 87) u91 91),(R (R Z7631 u64 64) u128 128),(R u78 Z478 78)⟩,⟨Z1365,(R (R (R Z5270 u42 42) u87 87) u106 106),Z1365,Z1365⟩,⟨(R u62 Z2351 62),Z6090,(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨(R u57 Z3015 57),Z6947,(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R u15 Z710 15),(R Z4354 u91 91),(R (R Z7807 u64 64) u128 128),(R u15 Z710 15)⟩,⟨(R u1 Z1663 1),Z5403,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R Z2506 u128 128),Z6326,(R Z2506 u128 128),(R Z2506 u128 128)⟩,⟨Z3375,Z7099,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3686,Z7295,(R u68 (R u65 Z63 65) 68)⟩,⟨(R u4 Z990 4),Z4689,(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z1984,(R (R (R Z5708 u42 42) u103 103) u106 106),Z1984,Z1984⟩,⟨(R u53 Z2731 53),(R (R Z6652 u64 64) u128 128),(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨(R u15 Z289 15),Z3874,Z7472,(R u15 Z289 15)⟩,⟨(R Z1207 u32 32),Z5158,(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨Z2238,Z5827,Z2238,Z2238⟩,⟨(R u57 Z2914 57),Z6864,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u4 Z557 4),(R Z4230 u87 87),Z7682,(R u4 Z557 4)⟩,⟨Z1435,(R Z5298 u87 87),Z1435,Z1435⟩,⟨(R u15 Z2411 15),Z6146,(R u15 Z2411 15),(R u15 Z2411 15)⟩,⟨Z3094,(R (R Z6981 u64 64) u128 128),Z3094,Z3094⟩⟩,⟨⟨(R u15 Z728 15),Z4406,(R (R Z7847 u64 64) u128 128),(R u15 Z728 15)⟩,⟨Z1782,(R (R (R (R Z5454 u42 42) u91 91) u103 103) u106 106),Z1782,Z1782⟩,⟨Z2602,Z6386,Z2602,Z2602⟩,⟨Z3469,(R (R Z7162 u64 64) u128 128),Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u4 Z151 4),Z3738,(R Z7359 u94 94),(R u4 Z151 4)⟩,⟨(R u53 Z1043 53),(R (R (R Z5063 u42 42) u87 87) u106 106),(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨(R Z2053 u38 38),(R Z5731 u103 103),(R Z2053 u38 38),(R Z2053 u38 38)⟩,⟨(R u117 Z2750 117),Z6702,(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R u4 Z352 4),(R (R Z3935 u42 42) u106 106),Z7492,(R u4 Z352 4)⟩,⟨(R u121 Z1280 121),(R Z5200 u87 87),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2275,Z5962,Z2275,Z2275⟩,⟨(R u121 Z2935 121),Z6901,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨Z595,(R (R Z4275 u42 42) u106 106),(R Z7738 u94 94),Z595⟩,⟨(R Z1496 u94 94),(R Z5324 u91 91),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R (R Z2449 u79 79) u103 103),Z6208,(R (R Z2449 u79 79) u103 103),(R (R Z2449 u79 79) u103 103)⟩,⟨(R (R u62 (R Z3182 u61 61) 62) u64 64),Z7019,(R (R u62 (R Z3182 u61 61) 62) u64 64),(R (R u62 (R Z3182 u61 61) 62) u64 64)⟩⟩,⟨⟨(R u65 Z845 65),(R Z4552 u103 103),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u4 Z1831 4),(R Z5476 u91 91),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2660,Z6442,Z2660,Z2660⟩,⟨Z3539,Z7191,Z3539,Z3539⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3583,(R (R Z7237 u64 64) u128 128),(R u1 Z12 1)⟩,⟨Z911,(R (R Z4578 u42 42) u106 106),Z911,Z911⟩,⟨(R u117 (R u102 Z1903 102) 117),(R Z5534 u103 103),(R u117 (R u102 Z1903 102) 117),(R u117 (R u102 Z1903 102) 117)⟩,⟨Z2693,Z6514,Z2693,Z2693⟩⟩,⟨⟨(R u68 Z171 68),Z3787,Z7418,(R u68 Z171 68)⟩,⟨Z1103,(R Z5097 u91 91),Z1103,Z1103⟩,⟨(R u121 Z2128 121),(R (R Z5768 u42 42) u106 106),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u53 Z2810 53),Z6750,(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R u65 Z422 65),Z4170,(R (R Z7577 u64 64) u128 128),(R u65 Z422 65)⟩,⟨(R Z1337 u94 94),(R Z5229 u87 87),(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨(R Z2319 u61 61),Z6046,(R Z2319 u61 61),(R Z2319 u61 61)⟩,⟨(R u121 Z2981 121),Z6933,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u78 Z691 78),(R (R (R Z4329 u42 42) u91 91) u106 106),Z7784,(R u78 Z691 78)⟩,⟨(R u96 Z1583 96),(R (R Z5379 u42 42) u106 106),(R u96 Z1583 96),(R u96 Z1583 96)⟩,⟨Z2481,Z6278,Z2481,Z2481⟩,⟨Z3331,Z7070,Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3635,Z7276,(R u65 Z29 65)⟩,⟨(R (R Z968 u87 87) u91 91),Z4637,(R (R Z968 u87 87) u91 91),(R (R Z968 u87 87) u91 91)⟩,⟨(R u102 Z1968 102),Z5555,(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨Z2714,Z6582,Z2714,Z2714⟩⟩,⟨⟨Z225,Z3830,(R Z7450 u94 94),Z225⟩,⟨Z1137,(R Z5143 u103 103),Z1137,Z1137⟩,⟨Z2221,Z5792,Z2221,Z2221⟩,⟨(R Z2885 u64 64),Z6813,(R Z2885 u64 64),(R Z2885 u64 64)⟩⟩,⟨⟨(R u15 Z512 15),(R Z4200 u87 87),Z7640,(R u15 Z512 15)⟩,⟨Z1398,(R (R (R Z5274 u42 42) u87 87) u106 106),Z1398,Z1398⟩,⟨(R u102 (R u78 Z2383 78) 102),(R (R Z6098 u64 64) u128 128),(R u102 (R u78 Z2383 78) 102),(R u102 (R u78 Z2383 78) 102)⟩,⟨(R u121 Z3036 121),(R Z6961 u94 94),(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R u15 Z714 15),(R Z4366 u91 91),(R (R Z7826 u64 64) u128 128),(R u15 Z714 15)⟩,⟨(R u65 Z1698 65),Z5408,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u121 (R u117 Z2544 117) 121),(R (R Z6345 u64 64) u128 128),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3412,(R Z7108 u94 94),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3696,Z7302,(R u4 (R u1 Z89 1) 4)⟩,⟨(R u68 Z1006 68),Z4698,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z1998,(R (R (R Z5712 u42 42) u103 103) u106 106),Z1998,Z1998⟩,⟨(R u117 Z2737 117),Z6666,(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R (R Z329 u79 79) u103 103),Z3878,Z7476,(R (R Z329 u79 79) u103 103)⟩,⟨(R u96 Z1223 96),Z5169,(R u96 Z1223 96),(R u96 Z1223 96)⟩,⟨Z2242,Z5838,Z2242,Z2242⟩,⟨(R u57 Z2920 57),Z6876,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u4 Z564 4),(R Z4241 u87 87),(R Z7692 u94 94),(R u4 Z564 4)⟩,⟨(R Z1444 u91 91),(R Z5303 u87 87),(R Z1444 u91 91),(R Z1444 u91 91)⟩,⟨Z2415,(R (R Z6166 u64 64) u128 128),Z2415,Z2415⟩,⟨(R Z3101 u128 128),(R Z6997 u94 94),(R Z3101 u128 128),(R Z3101 u128 128)⟩⟩,⟨⟨Z758,Z4420,(R (R Z7852 u64 64) u128 128),Z758⟩,⟨Z1799,(R (R Z5458 u91 91) u103 103),Z1799,Z1799⟩,⟨Z2610,(R (R Z6400 u64 64) u128 128),Z2610,Z2610⟩,⟨Z3489,(R (R Z7172 u64 64) u128 128),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3745,(R (R Z7369 u64 64) u128 128),(R u4 Z155 4)⟩,⟨(R u117 Z1067 117),(R Z5072 u87 87),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u102 Z2070 102),(R Z5740 u103 103),(R u102 Z2070 102),(R u102 Z2070 102)⟩,⟨(R u53 Z2754 53),(R (R Z6712 u64 64) u128 128),(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R u68 Z366 68),(R Z4124 u87 87),Z7509,(R u68 Z366 68)⟩,⟨Z1300,(R Z5205 u87 87),Z1300,Z1300⟩,⟨Z2287,Z5978,Z2287,Z2287⟩,⟨(R u121 Z2939 121),Z6906,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u15 Z615 15),Z4285,(R (R (R Z7747 u64 64) u94 94) u128 128),(R u15 Z615 15)⟩,⟨Z1505,Z5332,Z1505,Z1505⟩,⟨(R (R Z2453 u79 79) u103 103),Z6222,(R (R Z2453 u79 79) u103 103),(R (R Z2453 u79 79) u103 103)⟩,⟨(R (R Z3233 u61 61) u64 64),Z7028,(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨Z859,(R (R Z4559 u42 42) u106 106),Z859,Z859⟩,⟨(R u4 Z1837 4),(R Z5482 u91 91),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2665,(R Z6454 u94 94),Z2665,Z2665⟩,⟨Z3545,Z7196,Z3545,Z3545⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3591,(R (R Z7247 u64 64) u128 128),(R u1 Z16 1)⟩,⟨Z916,(R (R Z4586 u42 42) u106 106),Z916,Z916⟩,⟨(R u117 Z1917 117),(R Z5541 u103 103),(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨Z2698,(R (R Z6530 u64 64) u128 128),Z2698,Z2698⟩⟩,⟨⟨Z175,Z3795,Z7425,Z175⟩,⟨Z1115,(R (R Z5105 u42 42) u106 106),Z1115,Z1115⟩,⟨Z2193,(R (R Z5773 u42 42) u106 106),Z2193,Z2193⟩,⟨(R u53 Z2820 53),Z6761,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R u65 Z430 65),Z4185,(R (R (R Z7596 u64 64) u94 94) u128 128),(R u65 Z430 65)⟩,⟨Z1343,(R (R (R (R Z5258 u42 42) u87 87) u103 103) u106 106),Z1343,Z1343⟩,⟨Z2334,Z6058,Z2334,Z2334⟩,⟨(R u57 Z3001 57),Z6937,(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R (R u78 Z701 78) u94 94),(R Z4336 u91 91),(R (R Z7790 u64 64) u128 128),(R (R u78 Z701 78) u94 94)⟩,⟨(R u96 Z1640 96),Z5386,(R u96 Z1640 96),(R u96 Z1640 96)⟩,⟨Z2489,Z6294,Z2489,Z2489⟩,⟨Z3341,Z7079,Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3644,(R (R Z7282 u64 64) u128 128),(R u65 Z33 65)⟩,⟨(R u4 Z976 4),Z4656,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u102 Z1972 102),Z5560,(R u102 Z1972 102),(R u102 Z1972 102)⟩,⟨Z2718,(R (R Z6626 u64 64) u128 128),Z2718,Z2718⟩⟩,⟨⟨(R (R Z253 u14 14) u38 38),Z3858,Z7457,(R (R Z253 u14 14) u38 38)⟩,⟨Z1154,(R (R Z5149 u42 42) u106 106),Z1154,Z1154⟩,⟨Z2225,Z5802,Z2225,Z2225⟩,⟨Z2901,Z6831,Z2901,Z2901⟩⟩,⟨⟨(R Z543 u91 91),(R (R (R Z4213 u42 42) u87 87) u106 106),(R (R (R Z7651 u64 64) u94 94) u128 128),(R Z543 u91 91)⟩,⟨(R Z1415 u32 32),(R Z5287 u87 87),(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨Z2403,Z6110,Z2403,Z2403⟩,⟨Z3072,Z6967,Z3072,Z3072⟩⟩,⟨⟨(R u15 Z718 15),(R (R Z4382 u42 42) u106 106),Z7834,(R u15 Z718 15)⟩,⟨Z1712,Z5414,Z1712,Z1712⟩,⟨Z2576,Z6354,Z2576,Z2576⟩,⟨Z3418,(R Z7132 u94 94),Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3726,(R (R Z7306 u64 64) u128 128),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u68 Z1013 68),Z4719,(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z2030,(R Z5717 u103 103),Z2030,Z2030⟩,⟨(R u117 Z2741 117),Z6678,(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R u4 Z335 4),Z3882,Z7480,(R u4 Z335 4)⟩,⟨Z1235,Z5184,Z1235,Z1235⟩,⟨Z2252,Z5846,Z2252,Z2252⟩,⟨(R u57 Z2927 57),(R (R Z6882 u64 64) u128 128),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u68 Z580 68),(R Z4252 u87 87),(R (R Z7717 u64 64) u128 128),(R u68 Z580 68)⟩,⟨(R Z1469 u61 61),(R Z5311 u87 87),(R Z1469 u61 61),(R Z1469 u61 61)⟩,⟨(R u15 Z2419 15),Z6178,(R u15 Z2419 15),(R u15 Z2419 15)⟩,⟨(R u121 (R u117 Z3142 117) 121),Z7004,(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨(R u96 (R u78 Z798 78) 96),(R Z4517 u103 103),(R u96 (R u78 Z798 78) 96),(R u96 (R u78 Z798 78) 96)⟩,⟨Z1815,(R (R (R Z5465 u42 42) u91 91) u106 106),Z1815,Z1815⟩,⟨Z2634,Z6414,Z2634,Z2634⟩,⟨Z3498,Z7179,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u68 Z159 68),Z3758,(R (R Z7387 u64 64) u128 128),(R u68 Z159 68)⟩,⟨Z1081,(R (R Z5078 u42 42) u106 106),Z1081,Z1081⟩,⟨Z2076,(R (R Z5753 u42 42) u106 106),Z2076,Z2076⟩,⟨(R u53 Z2760 53),Z6718,(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R u68 Z373 68),(R Z4132 u91 91),(R Z7522 u94 94),(R u68 Z373 68)⟩,⟨Z1311,(R (R (R (R Z5212 u42 42) u87 87) u91 91) u106 106),Z1311,Z1311⟩,⟨(R Z2292 u106 106),Z5994,(R Z2292 u106 106),(R Z2292 u106 106)⟩,⟨(R u121 Z2943 121),Z6912,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u78 Z634 78),Z4292,(R Z7756 u94 94),(R u78 Z634 78)⟩,⟨(R (R Z1521 u14 14) u32 32),Z5339,(R (R Z1521 u14 14) u32 32),(R (R Z1521 u14 14) u32 32)⟩,⟨Z2458,(R (R Z6230 u64 64) u128 128),Z2458,Z2458⟩,⟨Z3255,Z7034,Z3255,Z3255⟩⟩,⟨⟨Z879,(R (R Z4564 u42 42) u106 106),Z879,Z879⟩,⟨(R u68 Z1853 68),(R Z5488 u91 91),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨Z2670,Z6474,Z2670,Z2670⟩,⟨Z3551,Z7200,Z3551,Z3551⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3596,(R Z7254 u94 94),(R u65 Z21 65)⟩,⟨Z928,Z4596,Z928,Z928⟩,⟨(R u102 Z1955 102),(R (R Z5545 u42 42) u106 106),(R u102 Z1955 102),(R u102 Z1955 102)⟩,⟨Z2703,(R Z6546 u94 94),Z2703,Z2703⟩⟩,⟨⟨(R u1 Z186 1),Z3805,(R Z7434 u94 94),(R u1 Z186 1)⟩,⟨(R Z1124 u94 94),Z5109,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z2207,(R (R Z5778 u42 42) u106 106),Z2207,Z2207⟩,⟨(R u117 Z2834 117),Z6790,(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨(R Z464 u42 42),(R Z4190 u87 87),(R (R Z7604 u64 64) u128 128),(R Z464 u42 42)⟩,⟨Z1352,(R (R Z5265 u87 87) u103 103),Z1352,Z1352⟩,⟨Z2345,Z6078,Z2345,Z2345⟩,⟨(R u57 Z3011 57),Z6943,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u15 Z706 15),(R Z4346 u91 91),Z7797,(R u15 Z706 15)⟩,⟨(R (R u96 (R Z1655 u94 94) 96) u128 128),Z5396,(R (R u96 (R Z1655 u94 94) 96) u128 128),(R (R u96 (R Z1655 u94 94) 96) u128 128)⟩,⟨Z2498,Z6306,Z2498,Z2498⟩,⟨Z3355,Z7088,Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3661,(R (R Z7289 u64 64) u128 128),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u4 Z984 4),Z4678,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u102 Z1976 102),Z5571,(R u102 Z1976 102),(R u102 Z1976 102)⟩,⟨(R u53 Z2725 53),Z6638,(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R u102 Z264 102),Z3862,Z7462,(R u102 Z264 102)⟩,⟨Z1186,(R (R Z5153 u42 42) u106 106),Z1186,Z1186⟩,⟨Z2234,Z5819,Z2234,Z2234⟩,⟨Z2908,(R (R (R Z6847 u64 64) u94 94) u128 128),Z2908,Z2908⟩⟩,⟨⟨(R u4 Z548 4),(R Z4218 u87 87),(R (R Z7666 u64 64) u128 128),(R u4 Z548 4)⟩,⟨(R Z1420 u32 32),(R Z5292 u87 87),(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨Z2407,Z6126,Z2407,Z2407⟩,⟨Z3086,Z6973,Z3086,Z3086⟩⟩,⟨⟨(R u15 Z722 15),Z4398,(R (R Z7841 u64 64) u128 128),(R u15 Z722 15)⟩,⟨(R u102 Z1744 102),(R Z5424 u91 91),(R u102 Z1744 102),(R u102 Z1744 102)⟩,⟨Z2598,Z6370,Z2598,Z2598⟩,⟨Z3425,Z7145,Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3732,Z7340,(R u4 Z144 4)⟩,⟨(R u53 Z1027 53),(R Z5057 u87 87),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z2040,(R Z5725 u103 103),Z2040,Z2040⟩,⟨(R u117 Z2745 117),(R (R Z6688 u64 64) u128 128),(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u4 Z345 4),Z3886,Z7486,(R u4 Z345 4)⟩,⟨(R u121 Z1268 121),(R (R Z5193 u87 87) u91 91),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2267,Z5865,Z2267,Z2267⟩,⟨(R u121 Z2931 121),Z6888,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u68 Z587 68),(R Z4269 u103 103),(R (R Z7731 u64 64) u128 128),(R u68 Z587 68)⟩,⟨(R Z1473 u61 61),(R Z5318 u91 91),(R Z1473 u61 61),(R Z1473 u61 61)⟩,⟨Z2430,Z6188,Z2430,Z2430⟩,⟨(R u62 Z3178 62),Z7009,(R u62 Z3178 62),(R u62 Z3178 62)⟩⟩,⟨⟨Z811,(R Z4530 u103 103),Z811,Z811⟩,⟨(R u4 Z1822 4),(R (R (R Z5469 u42 42) u91 91) u106 106),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2646,Z6426,Z2646,Z2646⟩,⟨Z3531,Z7185,Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3763,Z7395,(R u68 Z163 68)⟩,⟨Z1093,Z5082,Z1093,Z1093⟩,⟨(R u57 Z2097 57),(R (R Z5758 u42 42) u106 106),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u117 Z2783 117),Z6724,(R u117 Z2783 117),(R u117 Z2783 117)⟩⟩,⟨⟨Z384,(R (R Z4149 u42 42) u106 106),(R (R (R Z7530 u64 64) u94 94) u128 128),Z384⟩,⟨Z1317,(R (R Z5217 u87 87) u91 91),Z1317,Z1317⟩,⟨Z2296,Z6022,Z2296,Z2296⟩,⟨(R u62 (R u57 Z2947 57) 62),(R (R Z6916 u64 64) u128 128),(R u62 (R u57 Z2947 57) 62),(R u62 (R u57 Z2947 57) 62)⟩⟩,⟨⟨(R Z651 u79 79),Z4298,(R (R (R Z7762 u64 64) u94 94) u128 128),(R Z651 u79 79)⟩,⟨Z1566,(R Z5369 u103 103),Z1566,Z1566⟩,⟨Z2465,Z6242,Z2465,Z2465⟩,⟨(R Z3259 u128 128),Z7039,(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩,⟨⟨Z888,(R (R Z4568 u42 42) u106 106),Z888,Z888⟩,⟨(R u68 Z1860 68),(R Z5496 u91 91),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨Z2677,(R (R Z6490 u64 64) u128 128),Z2677,Z2677⟩,⟨Z3568,(R Z7205 u94 94),Z3568,Z3568⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3579,Z7229,(R u1 Z8 1)⟩,⟨Z903,(R (R Z4574 u42 42) u106 106),Z903,Z903⟩,⟨(R u53 Z1885 53),(R Z5507 u91 91),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨Z2689,Z6506,Z2689,Z2689⟩⟩,⟨⟨(R u68 Z168 68),Z3783,(R (R Z7410 u64 64) u128 128),(R u68 Z168 68)⟩,⟨Z1100,(R Z5093 u91 91),Z1100,Z1100⟩,⟨(R u121 Z2123 121),(R (R Z5764 u42 42) u106 106),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u53 Z2807 53),(R Z6738 u94 94),(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u65 Z415 65),Z4158,(R (R Z7566 u64 64) u128 128),(R u65 Z415 65)⟩,⟨Z1334,(R Z5226 u87 87),Z1334,Z1334⟩,⟨Z2313,Z6036,Z2313,Z2313⟩,⟨(R u57 Z2955 57),Z6928,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u78 Z685 78),(R (R Z4325 u91 91) u103 103),(R (R (R Z7768 u64 64) u94 94) u128 128),(R u78 Z685 78)⟩,⟨Z1571,(R (R Z5376 u42 42) u106 106),Z1571,Z1571⟩,⟨(R Z2477 u64 64),Z6266,(R Z2477 u64 64),(R Z2477 u64 64)⟩,⟨Z3319,(R (R Z7067 u64 64) u128 128),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3613,(R (R Z7264 u64 64) u128 128),(R u65 Z26 65)⟩,⟨(R (R Z964 u87 87) u91 91),Z4625,(R (R Z964 u87 87) u91 91),(R (R Z964 u87 87) u91 91)⟩,⟨(R u102 Z1963 102),Z5551,(R u102 Z1963 102),(R u102 Z1963 102)⟩,⟨Z2709,(R (R (R Z6565 u64 64) u94 94) u128 128),Z2709,Z2709⟩⟩,⟨⟨(R u65 Z214 65),Z3827,(R (R Z7443 u64 64) u128 128),(R u65 Z214 65)⟩,⟨Z1132,(R Z5139 u103 103),Z1132,Z1132⟩,⟨Z2217,(R (R Z5785 u42 42) u106 106),Z2217,Z2217⟩,⟨(R Z2880 u64 64),(R (R Z6805 u64 64) u128 128),(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R Z490 u106 106),(R (R Z4196 u87 87) u91 91),(R (R Z7632 u64 64) u128 128),(R Z490 u106 106)⟩,⟨Z1367,(R (R (R Z5271 u42 42) u87 87) u106 106),Z1367,Z1367⟩,⟨(R (R (R Z2370 u14 14) u38 38) u42 42),Z6092,(R (R (R Z2370 u14 14) u38 38) u42 42),(R (R (R Z2370 u14 14) u38 38) u42 42)⟩,⟨(R u121 Z3026 121),(R Z6949 u94 94),(R u121 Z3026 121),(R u121 Z3026 121)⟩⟩,⟨⟨(R u15 Z711 15),(R Z4357 u91 91),(R (R Z7816 u64 64) u128 128),(R u15 Z711 15)⟩,⟨(R u1 Z1666 1),Z5404,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6330,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3376,Z7100,Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3690,(R Z7297 u94 94),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u68 Z999 68),Z4690,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1986,(R (R (R Z5709 u42 42) u103 103) u106 106),Z1986,Z1986⟩,⟨(R u53 Z2732 53),Z6654,(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R u15 Z295 15),Z3875,(R (R Z7473 u64 64) u128 128),(R u15 Z295 15)⟩,⟨(R Z1208 u32 32),Z5164,(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨Z2239,Z5828,Z2239,Z2239⟩,⟨(R u57 Z2916 57),Z6866,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u4 Z560 4),(R Z4234 u87 87),(R (R Z7684 u64 64) u128 128),(R u4 Z560 4)⟩,⟨Z1436,(R Z5299 u87 87),Z1436,Z1436⟩,⟨Z2412,Z6150,Z2412,Z2412⟩,⟨Z3098,Z6989,Z3098,Z3098⟩⟩,⟨⟨(R u15 Z729 15),Z4409,(R (R Z7848 u64 64) u128 128),(R u15 Z729 15)⟩,⟨Z1787,(R (R Z5455 u91 91) u103 103),Z1787,Z1787⟩,⟨Z2607,Z6390,Z2607,Z2607⟩,⟨Z3470,(R (R Z7166 u64 64) u128 128),Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3739,(R (R (R Z7361 u64 64) u94 94) u128 128),(R u4 Z152 4)⟩,⟨(R u117 Z1056 117),(R Z5064 u87 87),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R Z2056 u38 38),(R Z5734 u103 103),(R Z2056 u38 38),(R Z2056 u38 38)⟩,⟨(R u117 Z2751 117),(R (R Z6706 u64 64) u128 128),(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u4 Z353 4),Z3962,(R (R Z7500 u64 64) u128 128),(R u4 Z353 4)⟩,⟨(R Z1282 u91 91),(R Z5201 u87 87),(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨Z2276,Z5966,Z2276,Z2276⟩,⟨(R u121 Z2936 121),Z6902,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z599,(R (R Z4276 u42 42) u106 106),(R Z7739 u94 94),Z599⟩,⟨(R Z1497 u94 94),(R Z5326 u91 91),(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R Z2450 u79 79),Z6210,(R Z2450 u79 79),(R Z2450 u79 79)⟩,⟨(R u62 (R Z3183 u61 61) 62),(R (R Z7021 u64 64) u128 128),(R u62 (R Z3183 u61 61) 62),(R u62 (R Z3183 u61 61) 62)⟩⟩,⟨⟨(R u65 Z849 65),(R (R Z4553 u42 42) u106 106),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u4 Z1833 4),(R Z5477 u91 91),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2661,(R (R Z6446 u64 64) u128 128),Z2661,Z2661⟩,⟨Z3540,(R Z7192 u94 94),Z3540,Z3540⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3585,(R Z7238 u94 94),(R u1 Z13 1)⟩,⟨Z913,(R (R Z4579 u42 42) u106 106),Z913,Z913⟩,⟨(R u117 (R u102 Z1905 102) 117),(R Z5536 u103 103),(R u117 (R u102 Z1905 102) 117),(R u117 (R u102 Z1905 102) 117)⟩,⟨Z2694,Z6522,Z2694,Z2694⟩⟩,⟨⟨(R u68 Z172 68),Z3789,Z7421,(R u68 Z172 68)⟩,⟨Z1105,(R Z5099 u91 91),Z1105,Z1105⟩,⟨(R Z2131 u106 106),(R (R Z5769 u42 42) u106 106),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u53 Z2817 53),Z6751,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u65 Z424 65),Z4172,(R (R Z7587 u64 64) u128 128),(R u65 Z424 65)⟩,⟨Z1338,(R Z5231 u87 87),Z1338,Z1338⟩,⟨(R Z2321 u61 61),Z6050,(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨(R (R Z2998 u106 106) u126 126),Z6934,(R (R Z2998 u106 106) u126 126),(R (R Z2998 u106 106) u126 126)⟩⟩,⟨⟨(R u78 Z693 78),(R (R (R Z4330 u42 42) u91 91) u106 106),(R (R Z7786 u64 64) u128 128),(R u78 Z693 78)⟩,⟨(R (R (R Z1605 u79 79) u87 87) u91 91),(R (R Z5381 u42 42) u106 106),(R (R (R Z1605 u79 79) u87 87) u91 91),(R (R (R Z1605 u79 79) u87 87) u91 91)⟩,⟨Z2482,Z6286,Z2482,Z2482⟩,⟨Z3335,Z7071,Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3637,(R (R Z7277 u64 64) u128 128),(R u65 Z30 65)⟩,⟨(R (R Z969 u87 87) u91 91),Z4638,(R (R Z969 u87 87) u91 91),(R (R Z969 u87 87) u91 91)⟩,⟨(R u102 Z1969 102),Z5556,(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨Z2715,(R (R Z6598 u64 64) u128 128),Z2715,Z2715⟩⟩,⟨⟨Z228,Z3835,(R (R (R Z7452 u64 64) u94 94) u128 128),Z228⟩,⟨Z1146,(R Z5145 u103 103),Z1146,Z1146⟩,⟨Z2222,Z5793,Z2222,Z2222⟩,⟨Z2892,(R (R Z6817 u64 64) u128 128),Z2892,Z2892⟩⟩,⟨⟨Z517,(R (R Z4209 u87 87) u103 103),(R (R Z7642 u64 64) u128 128),Z517⟩,⟨Z1403,(R (R (R Z5276 u42 42) u87 87) u106 106),Z1403,Z1403⟩,⟨(R u102 (R u78 Z2389 78) 102),(R (R Z6100 u64 64) u128 128),(R u102 (R u78 Z2389 78) 102),(R u102 (R u78 Z2389 78) 102)⟩,⟨(R u121 Z3037 121),Z6962,(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R u15 Z715 15),(R Z4367 u91 91),(R (R Z7831 u64 64) u128 128),(R u15 Z715 15)⟩,⟨(R u65 Z1700 65),Z5409,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u121 (R u117 Z2550 117) 121),(R (R Z6346 u64 64) u128 128),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3413,Z7115,Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3719,Z7303,(R u4 (R u1 Z90 1) 4)⟩,⟨(R u68 Z1008 68),Z4706,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z2001,(R (R (R Z5713 u42 42) u103 103) u106 106),Z2001,Z2001⟩,⟨(R u117 Z2738 117),(R (R Z6670 u64 64) u128 128),(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R (R (R Z332 u79 79) u87 87) u103 103),Z3879,Z7477,(R (R (R Z332 u79 79) u87 87) u103 103)⟩,⟨(R u96 Z1226 96),Z5171,(R u96 Z1226 96),(R u96 Z1226 96)⟩,⟨Z2248,Z5839,Z2248,Z2248⟩,⟨(R u57 Z2921 57),(R (R Z6877 u64 64) u128 128),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u4 Z566 4),(R Z4242 u87 87),(R Z7694 u94 94),(R u4 Z566 4)⟩,⟨Z1447,(R Z5304 u87 87),Z1447,Z1447⟩,⟨(R u15 Z2416 15),(R (R Z6168 u64 64) u128 128),(R u15 Z2416 15),(R u15 Z2416 15)⟩,⟨Z3102,(R Z6998 u94 94),Z3102,Z3102⟩⟩,⟨⟨(R (R Z784 u14 14) u32 32),(R (R (R Z4513 u42 42) u103 103) u106 106),(R (R Z784 u14 14) u32 32),(R (R Z784 u14 14) u32 32)⟩,⟨Z1805,(R (R Z5461 u91 91) u103 103),Z1805,Z1805⟩,⟨Z2611,Z6402,Z2611,Z2611⟩,⟨Z3491,Z7173,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3746,(R (R Z7376 u64 64) u128 128),(R u4 Z156 4)⟩,⟨(R u117 Z1069 117),(R Z5073 u91 91),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u102 Z2071 102),(R Z5742 u103 103),(R u102 Z2071 102),(R u102 Z2071 102)⟩,⟨(R u62 (R u53 Z2755 53) 62),Z6714,(R u62 (R u53 Z2755 53) 62),(R u62 (R u53 Z2755 53) 62)⟩⟩,⟨⟨(R u68 Z367 68),Z4126,(R (R Z7511 u64 64) u128 128),(R u68 Z367 68)⟩,⟨Z1302,(R Z5207 u87 87),Z1302,Z1302⟩,⟨(R Z2289 u106 106),Z5982,(R Z2289 u106 106),(R Z2289 u106 106)⟩,⟨(R u121 Z2940 121),(R Z6907 u94 94),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u78 Z631 78),Z4286,(R Z7752 u94 94),(R u78 Z631 78)⟩,⟨(R u62 Z1507 62),Z5333,(R u62 Z1507 62),(R u62 Z1507 62)⟩,⟨Z2454,Z6224,Z2454,Z2454⟩,⟨(R (R Z3234 u61 61) u64 64),(R (R Z7030 u64 64) u128 128),(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨Z864,(R (R Z4560 u42 42) u106 106),Z864,Z864⟩,⟨(R u4 Z1838 4),(R Z5483 u91 91),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨Z2666,Z6466,Z2666,Z2666⟩,⟨Z3546,Z7197,Z3546,Z3546⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3593,(R Z7248 u94 94),(R u1 Z17 1)⟩,⟨Z917,(R (R Z4588 u42 42) u106 106),Z917,Z917⟩,⟨(R u102 Z1951 102),(R (R Z5542 u42 42) u106 106),(R u102 Z1951 102),(R u102 Z1951 102)⟩,⟨Z2699,(R (R Z6532 u64 64) u128 128),Z2699,Z2699⟩⟩,⟨⟨(R u1 Z176 1),Z3799,Z7428,(R u1 Z176 1)⟩,⟨Z1118,Z5106,Z1118,Z1118⟩,⟨Z2194,(R (R Z5774 u42 42) u106 106),Z2194,Z2194⟩,⟨(R u53 Z2821 53),(R (R Z6763 u64 64) u128 128),(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u65 Z431 65),Z4186,Z7597,(R u65 Z431 65)⟩,⟨Z1346,(R (R Z5260 u87 87) u103 103),Z1346,Z1346⟩,⟨Z2336,(R Z6062 u94 94),Z2336,Z2336⟩,⟨(R u57 Z3002 57),Z6940,(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R (R u78 Z702 78) u94 94),(R Z4337 u91 91),(R (R Z7793 u64 64) u128 128),(R (R u78 Z702 78) u94 94)⟩,⟨(R u96 Z1649 96),Z5389,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨Z2491,Z6298,Z2491,Z2491⟩,⟨Z3351,(R (R Z7081 u64 64) u128 128),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3645,Z7284,(R u65 Z34 65)⟩,⟨(R u4 Z978 4),Z4674,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u102 Z1973 102),Z5562,(R u102 Z1973 102),(R u102 Z1973 102)⟩,⟨(R u53 Z2721 53),(R (R Z6628 u64 64) u128 128),(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨(R (R Z254 u14 14) u38 38),Z3859,Z7458,(R (R Z254 u14 14) u38 38)⟩,⟨Z1155,(R (R Z5150 u42 42) u106 106),Z1155,Z1155⟩,⟨Z2228,Z5804,Z2228,Z2228⟩,⟨Z2904,Z6834,Z2904,Z2904⟩⟩,⟨⟨(R (R Z544 u79 79) u91 91),(R (R (R Z4214 u42 42) u87 87) u106 106),Z7656,(R (R Z544 u79 79) u91 91)⟩,⟨(R Z1417 u32 32),(R Z5288 u87 87),(R Z1417 u32 32),(R Z1417 u32 32)⟩,⟨Z2404,Z6114,Z2404,Z2404⟩,⟨(R Z3073 u64 64),Z6968,(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R u15 Z719 15),(R (R Z4384 u42 42) u106 106),(R (R Z7836 u64 64) u128 128),(R u15 Z719 15)⟩,⟨(R (R Z1734 u38 38) u42 42),(R (R Z5420 u91 91) u103 103),(R (R Z1734 u38 38) u42 42),(R (R Z1734 u38 38) u42 42)⟩,⟨Z2581,Z6358,Z2581,Z2581⟩,⟨Z3420,(R Z7134 u94 94),Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3727,(R (R Z7319 u64 64) u128 128),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u68 Z1015 68),Z4725,(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z2035,(R Z5718 u103 103),Z2035,Z2035⟩,⟨(R u117 Z2742 117),Z6682,(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R u4 Z339 4),Z3883,(R (R Z7482 u64 64) u128 128),(R u4 Z339 4)⟩,⟨(R u57 Z1239 57),Z5186,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2259,Z5856,Z2259,Z2259⟩,⟨(R u57 Z2928 57),(R (R Z6883 u64 64) u128 128),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u68 Z581 68),(R Z4254 u91 91),(R (R Z7722 u64 64) u128 128),(R u68 Z581 68)⟩,⟨(R Z1470 u61 61),(R Z5313 u91 91),(R Z1470 u61 61),(R Z1470 u61 61)⟩,⟨(R u15 Z2420 15),Z6182,(R u15 Z2420 15),(R u15 Z2420 15)⟩,⟨(R u121 (R u117 Z3148 117) 121),Z7005,(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨(R u96 (R u78 Z800 78) 96),(R Z4520 u103 103),(R u96 (R u78 Z800 78) 96),(R u96 (R u78 Z800 78) 96)⟩,⟨(R Z1816 u103 103),(R (R (R Z5466 u42 42) u91 91) u106 106),(R Z1816 u103 103),(R Z1816 u103 103)⟩,⟨Z2635,Z6418,Z2635,Z2635⟩,⟨Z3501,Z7182,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3759,(R (R Z7391 u64 64) u128 128),(R u68 Z160 68)⟩,⟨Z1087,Z5079,Z1087,Z1087⟩,⟨(R Z2081 u103 103),(R (R Z5754 u42 42) u106 106),(R Z2081 u103 103),(R Z2081 u103 103)⟩,⟨(R u62 (R u53 Z2762 53) 62),Z6719,(R u62 (R u53 Z2762 53) 62),(R u62 (R u53 Z2762 53) 62)⟩⟩,⟨⟨(R u68 Z377 68),Z4134,(R Z7525 u94 94),(R u68 Z377 68)⟩,⟨Z1312,(R (R Z5213 u87 87) u91 91),Z1312,Z1312⟩,⟨Z2293,Z6006,Z2293,Z2293⟩,⟨(R u121 Z2944 121),Z6913,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u78 Z635 78),Z4294,(R Z7757 u94 94),(R u78 Z635 78)⟩,⟨Z1553,(R (R (R Z5363 u42 42) u103 103) u106 106),Z1553,Z1553⟩,⟨Z2459,(R (R Z6232 u64 64) u128 128),Z2459,Z2459⟩,⟨Z3256,(R (R Z7035 u64 64) u128 128),Z3256,Z3256⟩⟩,⟨⟨Z882,(R (R Z4565 u42 42) u106 106),Z882,Z882⟩,⟨(R u68 Z1854 68),(R Z5491 u91 91),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2671,Z6478,Z2671,Z2671⟩,⟨Z3563,(R (R Z7201 u64 64) u128 128),Z3563,Z3563⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3599,(R (R (R Z7256 u64 64) u94 94) u128 128),(R u65 Z22 65)⟩,⟨Z935,Z4597,Z935,Z935⟩,⟨(R u102 Z1957 102),(R (R Z5546 u42 42) u106 106),(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨Z2704,(R Z6550 u94 94),Z2704,Z2704⟩⟩,⟨⟨(R u65 Z202 65),Z3806,Z7436,(R u65 Z202 65)⟩,⟨Z1125,Z5111,Z1125,Z1125⟩,⟨Z2210,(R (R Z5779 u42 42) u106 106),Z2210,Z2210⟩,⟨(R u117 Z2843 117),(R (R Z6792 u64 64) u128 128),(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R (R Z466 u14 14) u42 42),(R Z4191 u87 87),(R (R Z7617 u64 64) u128 128),(R (R Z466 u14 14) u42 42)⟩,⟨Z1358,(R (R Z5267 u87 87) u103 103),Z1358,Z1358⟩,⟨Z2346,Z6082,Z2346,Z2346⟩,⟨(R u57 Z3012 57),Z6944,(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R u15 Z707 15),(R Z4350 u91 91),Z7800,(R u15 Z707 15)⟩,⟨(R (R u96 (R Z1656 u94 94) 96) u128 128),Z5398,(R (R u96 (R Z1656 u94 94) 96) u128 128),(R (R u96 (R Z1656 u94 94) 96) u128 128)⟩,⟨(R Z2503 u128 128),(R Z6310 u94 94),(R Z2503 u128 128),(R Z2503 u128 128)⟩,⟨Z3357,(R (R Z7094 u64 64) u128 128),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3682,Z7290,(R u4 (R u1 Z38 1) 4)⟩,⟨(R u4 Z986 4),Z4680,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z1978,Z5576,Z1978,Z1978⟩,⟨(R u53 Z2726 53),Z6642,(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨(R u78 Z268 78),Z3866,Z7466,(R u78 Z268 78)⟩,⟨Z1189,(R (R Z5154 u42 42) u106 106),Z1189,Z1189⟩,⟨Z2235,Z5820,Z2235,Z2235⟩,⟨(R Z2909 u128 128),(R (R Z6855 u64 64) u128 128),(R Z2909 u128 128),(R Z2909 u128 128)⟩⟩,⟨⟨(R u4 Z551 4),(R Z4220 u87 87),(R (R Z7672 u64 64) u128 128),(R u4 Z551 4)⟩,⟨(R u96 Z1431 96),(R Z5294 u87 87),(R u96 Z1431 96),(R u96 Z1431 96)⟩,⟨(R u15 Z2408 15),(R Z6130 u94 94),(R u15 Z2408 15),(R u15 Z2408 15)⟩,⟨Z3088,Z6976,Z3088,Z3088⟩⟩,⟨⟨(R u15 Z723 15),Z4400,(R (R Z7842 u64 64) u128 128),(R u15 Z723 15)⟩,⟨(R u102 Z1750 102),(R Z5425 u91 91),(R u102 Z1750 102),(R u102 Z1750 102)⟩,⟨Z2599,Z6374,Z2599,Z2599⟩,⟨Z3428,Z7150,Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3733,(R (R Z7342 u64 64) u128 128),(R u4 Z145 4)⟩,⟨(R u53 Z1032 53),(R (R Z5058 u87 87) u91 91),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z2047,(R Z5727 u103 103),Z2047,Z2047⟩,⟨(R u117 Z2747 117),Z6694,(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R u4 Z346 4),(R Z3914 u91 91),(R (R Z7487 u64 64) u128 128),(R u4 Z346 4)⟩,⟨(R u121 Z1270 121),(R Z5194 u87 87),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R Z2268 u42 42),Z5867,(R Z2268 u42 42),(R Z2268 u42 42)⟩,⟨(R u121 Z2932 121),Z6898,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u68 Z589 68),(R Z4270 u103 103),(R (R Z7732 u64 64) u128 128),(R u68 Z589 68)⟩,⟨Z1485,(R Z5319 u91 91),Z1485,Z1485⟩,⟨Z2433,Z6190,Z2433,Z2433⟩,⟨(R (R u62 (R Z3179 u61 61) 62) u64 64),Z7010,(R (R u62 (R Z3179 u61 61) 62) u64 64),(R (R u62 (R Z3179 u61 61) 62) u64 64)⟩⟩,⟨⟨(R u1 Z814 1),(R Z4537 u103 103),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u4 Z1825 4),(R (R (R Z5470 u42 42) u91 91) u106 106),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2649,Z6430,Z2649,Z2649⟩,⟨Z3534,Z7186,Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3775,(R (R Z7396 u64 64) u128 128),(R u68 Z164 68)⟩,⟨Z1094,Z5087,Z1094,Z1094⟩,⟨(R u57 Z2099 57),(R (R Z5760 u42 42) u106 106),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u117 (R u102 Z2785 102) 117),Z6726,(R u117 (R u102 Z2785 102) 117),(R u117 (R u102 Z2785 102) 117)⟩⟩,⟨⟨Z387,(R (R Z4150 u42 42) u106 106),(R (R Z7538 u64 64) u128 128),Z387⟩,⟨Z1322,(R (R Z5219 u87 87) u91 91),Z1322,Z1322⟩,⟨Z2297,(R (R Z6026 u64 64) u128 128),Z2297,Z2297⟩,⟨(R u57 Z2948 57),Z6917,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u78 Z679 78),Z4310,(R Z7763 u94 94),(R u78 Z679 78)⟩,⟨(R u15 Z1567 15),(R Z5372 u103 103),(R u15 Z1567 15),(R u15 Z1567 15)⟩,⟨Z2467,Z6246,Z2467,Z2467⟩,⟨(R Z3260 u128 128),Z7040,(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩,⟨⟨Z895,(R (R Z4569 u42 42) u106 106),Z895,Z895⟩,⟨(R u68 Z1862 68),(R Z5498 u91 91),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨Z2680,(R (R Z6492 u64 64) u128 128),Z2680,Z2680⟩,⟨Z3572,(R (R Z7214 u64 64) u128 128),Z3572,Z3572⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3581,Z7234,(R u1 Z9 1)⟩,⟨Z905,(R (R Z4576 u42 42) u106 106),Z905,Z905⟩,⟨(R u53 Z1888 53),(R (R (R Z5532 u42 42) u103 103) u106 106),(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨Z2690,Z6508,Z2690,Z2690⟩⟩,⟨⟨(R u68 Z169 68),Z3784,Z7412,(R u68 Z169 68)⟩,⟨Z1101,(R Z5094 u91 91),Z1101,Z1101⟩,⟨(R u121 Z2125 121),(R (R Z5765 u42 42) u106 106),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u53 Z2808 53),(R (R Z6747 u64 64) u128 128),(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R u65 Z418 65),Z4166,Z7574,(R u65 Z418 65)⟩,⟨(R Z1335 u94 94),(R Z5227 u87 87),(R Z1335 u94 94),(R Z1335 u94 94)⟩,⟨(R Z2316 u61 61),Z6038,(R Z2316 u61 61),(R Z2316 u61 61)⟩,⟨(R u121 Z2974 121),Z6929,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R u78 Z687 78),(R (R Z4326 u91 91) u103 103),(R (R Z7781 u64 64) u128 128),(R u78 Z687 78)⟩,⟨(R u15 Z1572 15),(R (R Z5377 u42 42) u106 106),(R u15 Z1572 15),(R u15 Z1572 15)⟩,⟨(R Z2478 u64 64),Z6270,(R Z2478 u64 64),(R Z2478 u64 64)⟩,⟨Z3321,Z7068,Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3620,(R (R Z7271 u64 64) u128 128),(R u65 Z27 65)⟩,⟨(R Z966 u87 87),Z4633,(R Z966 u87 87),(R Z966 u87 87)⟩,⟨(R u102 Z1965 102),Z5552,(R u102 Z1965 102),(R u102 Z1965 102)⟩,⟨Z2710,(R (R (R Z6566 u64 64) u94 94) u128 128),Z2710,Z2710⟩⟩,⟨⟨(R u65 Z218 65),Z3828,(R Z7444 u94 94),(R u65 Z218 65)⟩,⟨Z1134,(R Z5140 u103 103),Z1134,Z1134⟩,⟨Z2219,(R (R Z5787 u42 42) u106 106),Z2219,Z2219⟩,⟨(R Z2881 u64 64),Z6809,(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨Z493,(R Z4197 u87 87),(R Z7633 u94 94),Z493⟩,⟨Z1394,(R (R (R Z5272 u42 42) u87 87) u106 106),Z1394,Z1394⟩,⟨(R u102 Z2376 102),Z6094,(R u102 Z2376 102),(R u102 Z2376 102)⟩,⟨(R u121 Z3027 121),Z6957,(R u121 Z3027 121),(R u121 Z3027 121)⟩⟩,⟨⟨(R u15 Z712 15),(R Z4358 u91 91),(R (R Z7817 u64 64) u128 128),(R u15 Z712 15)⟩,⟨(R u65 Z1689 65),Z5405,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6338,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3378,(R (R Z7106 u64 64) u128 128),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3691,Z7298,(R u68 (R u65 Z65 65) 68)⟩,⟨(R u68 Z1002 68),Z4692,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z1990,(R (R (R Z5710 u42 42) u103 103) u106 106),Z1990,Z1990⟩,⟨(R u53 Z2735 53),Z6658,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R u15 Z301 15),Z3876,Z7474,(R u15 Z301 15)⟩,⟨(R u96 Z1219 96),Z5165,(R u96 Z1219 96),(R u96 Z1219 96)⟩,⟨Z2240,Z5829,Z2240,Z2240⟩,⟨(R u57 Z2917 57),Z6867,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u4 Z561 4),(R Z4237 u87 87),(R (R Z7686 u64 64) u128 128),(R u4 Z561 4)⟩,⟨(R u96 Z1438 96),(R Z5300 u87 87),(R u96 Z1438 96),(R u96 Z1438 96)⟩,⟨Z2413,Z6154,Z2413,Z2413⟩,⟨(R Z3099 u128 128),Z6990,(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩,⟨⟨(R u15 Z730 15),Z4417,(R (R Z7850 u64 64) u128 128),(R u15 Z730 15)⟩,⟨Z1789,(R (R Z5456 u91 91) u103 103),Z1789,Z1789⟩,⟨Z2608,Z6394,Z2608,Z2608⟩,⟨Z3471,(R (R Z7169 u64 64) u128 128),Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3741,Z7365,(R u4 Z153 4)⟩,⟨(R u117 Z1058 117),(R Z5065 u87 87),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u102 Z2067 102),(R Z5735 u103 103),(R u102 Z2067 102),(R u102 Z2067 102)⟩,⟨(R u117 Z2752 117),(R (R Z6708 u64 64) u128 128),(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R u68 Z361 68),Z3970,Z7501,(R u68 Z361 68)⟩,⟨Z1288,(R Z5203 u87 87),Z1288,Z1288⟩,⟨Z2278,Z5970,Z2278,Z2278⟩,⟨(R u121 Z2937 121),Z6904,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u15 Z612 15),Z4277,(R (R (R Z7740 u64 64) u94 94) u128 128),(R u15 Z612 15)⟩,⟨(R Z1498 u94 94),(R Z5329 u103 103),(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨(R (R Z2451 u79 79) u103 103),Z6214,(R (R Z2451 u79 79) u103 103),(R (R Z2451 u79 79) u103 103)⟩,⟨Z3211,Z7022,Z3211,Z3211⟩⟩,⟨⟨(R u65 Z851 65),(R (R Z4557 u42 42) u106 106),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u4 Z1834 4),(R Z5478 u91 91),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2662,(R (R Z6448 u64 64) u128 128),Z2662,Z2662⟩,⟨Z3542,Z7193,Z3542,Z3542⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3586,Z7243,(R u1 Z14 1)⟩,⟨Z914,(R (R Z4580 u42 42) u106 106),Z914,Z914⟩,⟨(R u117 (R u102 Z1907 102) 117),(R Z5538 u103 103),(R u117 (R u102 Z1907 102) 117),(R u117 (R u102 Z1907 102) 117)⟩,⟨Z2695,Z6524,Z2695,Z2695⟩⟩,⟨⟨(R u68 Z173 68),Z3791,(R (R Z7422 u64 64) u128 128),(R u68 Z173 68)⟩,⟨Z1108,(R Z5101 u91 91),Z1108,Z1108⟩,⟨Z2189,(R (R Z5770 u42 42) u106 106),Z2189,Z2189⟩,⟨(R u53 Z2818 53),Z6756,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u65 Z427 65),Z4177,(R Z7588 u94 94),(R u65 Z427 65)⟩,⟨(R Z1339 u94 94),(R Z5232 u87 87),(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨Z2322,Z6052,Z2322,Z2322⟩,⟨Z2999,Z6935,Z2999,Z2999⟩⟩,⟨⟨(R u78 Z696 78),(R (R (R Z4332 u42 42) u91 91) u106 106),Z7787,(R u78 Z696 78)⟩,⟨(R u96 Z1637 96),Z5382,(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨Z2485,(R (R Z6290 u64 64) u128 128),Z2485,Z2485⟩,⟨Z3337,(R Z7072 u94 94),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3641,Z7278,(R u65 Z31 65)⟩,⟨Z970,Z4640,Z970,Z970⟩,⟨(R u102 Z1970 102),Z5558,(R u102 Z1970 102),(R u102 Z1970 102)⟩,⟨Z2716,(R (R Z6600 u64 64) u128 128),Z2716,Z2716⟩⟩,⟨⟨(R Z249 u14 14),Z3837,Z7455,(R Z249 u14 14)⟩,⟨Z1151,(R Z5147 u103 103),Z1151,Z1151⟩,⟨Z2223,Z5795,Z2223,Z2223⟩,⟨Z2895,Z6826,Z2895,Z2895⟩⟩,⟨⟨(R (R Z540 u79 79) u91 91),(R (R Z4210 u87 87) u103 103),(R Z7648 u94 94),(R (R Z540 u79 79) u91 91)⟩,⟨Z1404,(R Z5281 u87 87),Z1404,Z1404⟩,⟨Z2401,Z6102,Z2401,Z2401⟩,⟨(R u121 Z3039 121),Z6963,(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R u15 Z716 15),(R Z4368 u91 91),(R (R Z7832 u64 64) u128 128),(R u15 Z716 15)⟩,⟨(R u65 Z1703 65),Z5411,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u121 (R u117 Z2551 117) 121),(R (R Z6348 u64 64) u128 128),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3415,(R (R Z7117 u64 64) u128 128),Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3721,Z7304,(R u4 (R u1 Z91 1) 4)⟩,⟨(R u68 Z1010 68),Z4708,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z2002,(R (R (R Z5714 u42 42) u103 103) u106 106),Z2002,Z2002⟩,⟨(R u117 Z2739 117),(R (R Z6672 u64 64) u128 128),(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨(R (R (R Z333 u79 79) u87 87) u103 103),Z3880,(R (R Z7478 u64 64) u128 128),(R (R (R Z333 u79 79) u87 87) u103 103)⟩,⟨(R u96 Z1228 96),Z5177,(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨Z2249,Z5842,Z2249,Z2249⟩,⟨(R u57 Z2922 57),Z6878,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u68 Z574 68),(R Z4249 u87 87),(R (R (R Z7696 u64 64) u94 94) u128 128),(R u68 Z574 68)⟩,⟨Z1450,(R Z5306 u87 87),Z1450,Z1450⟩,⟨(R u15 Z2417 15),Z6170,(R u15 Z2417 15),(R u15 Z2417 15)⟩,⟨(R Z3103 u128 128),(R Z6999 u94 94),(R Z3103 u128 128),(R Z3103 u128 128)⟩⟩,⟨⟨(R u96 (R u78 Z796 78) 96),(R (R (R Z4514 u42 42) u103 103) u106 106),(R u96 (R u78 Z796 78) 96),(R u96 (R u78 Z796 78) 96)⟩,⟨(R Z1813 u103 103),(R (R Z5463 u91 91) u103 103),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨Z2613,Z6406,Z2613,Z2613⟩,⟨Z3493,Z7176,Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3749,Z7383,(R u4 Z157 4)⟩,⟨(R Z1070 u87 87),Z5074,(R Z1070 u87 87),(R Z1070 u87 87)⟩,⟨(R u102 Z2072 102),(R Z5744 u103 103),(R u102 Z2072 102),(R u102 Z2072 102)⟩,⟨(R u53 Z2757 53),Z6716,(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨(R u68 Z371 68),Z4128,(R Z7512 u94 94),(R u68 Z371 68)⟩,⟨Z1305,(R (R Z5208 u87 87) u91 91),Z1305,Z1305⟩,⟨(R Z2290 u106 106),Z5986,(R Z2290 u106 106),(R Z2290 u106 106)⟩,⟨(R u121 Z2941 121),Z6908,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u78 Z632 78),Z4290,(R (R (R Z7753 u64 64) u94 94) u128 128),(R u78 Z632 78)⟩,⟨(R u62 Z1509 62),Z5334,(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨Z2455,Z6226,Z2455,Z2455⟩,⟨(R (R Z3235 u61 61) u64 64),Z7031,(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩⟩,⟨⟨Z875,(R (R Z4562 u42 42) u106 106),Z875,Z875⟩,⟨(R u68 Z1848 68),(R Z5485 u91 91),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2667,Z6468,Z2667,Z2667⟩,⟨Z3547,Z7198,Z3547,Z3547⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3594,(R Z7252 u94 94),(R u1 Z18 1)⟩,⟨Z922,Z4589,Z922,Z922⟩,⟨(R u102 Z1952 102),(R (R Z5543 u42 42) u106 106),(R u102 Z1952 102),(R u102 Z1952 102)⟩,⟨Z2700,(R Z6534 u94 94),Z2700,Z2700⟩⟩,⟨⟨(R u1 Z180 1),Z3801,Z7431,(R u1 Z180 1)⟩,⟨Z1121,Z5107,Z1121,Z1121⟩,⟨Z2196,(R (R Z5775 u42 42) u106 106),Z2196,Z2196⟩,⟨(R u53 Z2822 53),(R (R Z6778 u64 64) u128 128),(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨Z436,Z4188,Z7601,Z436⟩,⟨Z1347,(R (R Z5261 u87 87) u103 103),Z1347,Z1347⟩,⟨Z2342,Z6074,Z2342,Z2342⟩,⟨(R u57 Z3003 57),Z6941,(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨(R (R u78 Z703 78) u94 94),(R Z4340 u91 91),(R (R Z7795 u64 64) u128 128),(R (R u78 Z703 78) u94 94)⟩,⟨(R u96 (R Z1653 u94 94) 96),Z5390,(R u96 (R Z1653 u94 94) 96),(R u96 (R Z1653 u94 94) 96)⟩,⟨Z2493,Z6301,Z2493,Z2493⟩,⟨Z3352,Z7083,Z3352,Z3352⟩⟩⟩,⟨⟨⟨Z35,Z3647,(R (R Z7286 u64 64) u128 128),Z35⟩,⟨(R u4 Z980 4),Z4676,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u102 Z1974 102),Z5563,(R u102 Z1974 102),(R u102 Z1974 102)⟩,⟨(R u53 Z2722 53),Z6630,(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨(R u78 Z262 78),Z3860,(R (R Z7460 u64 64) u128 128),(R u78 Z262 78)⟩,⟨Z1182,(R (R Z5151 u42 42) u106 106),Z1182,Z1182⟩,⟨Z2230,Z5806,Z2230,Z2230⟩,⟨(R Z2906 u128 128),(R (R Z6838 u64 64) u128 128),(R Z2906 u128 128),(R Z2906 u128 128)⟩⟩,⟨⟨(R (R Z545 u79 79) u91 91),(R (R (R Z4216 u42 42) u87 87) u106 106),Z7657,(R (R Z545 u79 79) u91 91)⟩,⟨Z1418,(R Z5289 u87 87),Z1418,Z1418⟩,⟨(R u15 Z2405 15),Z6118,(R u15 Z2405 15),(R u15 Z2405 15)⟩,⟨(R Z3074 u64 64),(R (R Z6970 u64 64) u128 128),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨(R u15 Z720 15),Z4385,Z7837,(R u15 Z720 15)⟩,⟨(R Z1736 u42 42),(R (R (R Z5421 u42 42) u91 91) u106 106),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨Z2582,(R Z6362 u94 94),Z2582,Z2582⟩,⟨Z3422,(R (R (R Z7136 u64 64) u94 94) u128 128),Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3729,(R (R Z7331 u64 64) u128 128),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u68 Z1016 68),Z4727,(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z2038,(R Z5719 u103 103),Z2038,Z2038⟩,⟨(R u117 Z2743 117),(R (R Z6685 u64 64) u128 128),(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨(R u4 Z340 4),Z3884,Z7483,(R u4 Z340 4)⟩,⟨(R u57 Z1242 57),Z5189,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R Z2264 u42 42),Z5859,(R Z2264 u42 42),(R Z2264 u42 42)⟩,⟨(R (R u57 Z2929 57) u61 61),Z6884,(R (R u57 Z2929 57) u61 61),(R (R u57 Z2929 57) u61 61)⟩⟩,⟨⟨(R u68 Z583 68),(R Z4256 u91 91),(R (R Z7726 u64 64) u128 128),(R u68 Z583 68)⟩,⟨(R Z1471 u61 61),(R (R Z5316 u91 91) u103 103),(R Z1471 u61 61),(R Z1471 u61 61)⟩,⟨(R u15 Z2421 15),Z6184,(R u15 Z2421 15),(R u15 Z2421 15)⟩,⟨(R u121 (R u117 Z3149 117) 121),Z7006,(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨(R u96 Z803 96),(R Z4521 u103 103),(R u96 Z803 96),(R u96 Z803 96)⟩,⟨(R Z1817 u103 103),(R (R (R Z5467 u42 42) u91 91) u106 106),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨Z2639,Z6422,Z2639,Z2639⟩,⟨Z3505,Z7183,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3761,Z7392,(R u68 Z161 68)⟩,⟨Z1088,Z5080,Z1088,Z1088⟩,⟨Z2083,(R (R Z5755 u42 42) u106 106),Z2083,Z2083⟩,⟨(R u117 Z2780 117),(R Z6721 u94 94),(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩,⟨⟨(R u68 Z378 68),(R Z4146 u103 103),(R Z7526 u94 94),(R u68 Z378 68)⟩,⟨Z1313,(R (R Z5214 u87 87) u91 91),Z1313,Z1313⟩,⟨(R Z2294 u106 106),Z6010,(R Z2294 u106 106),(R Z2294 u106 106)⟩,⟨(R u121 Z2945 121),Z6914,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z644,Z4296,(R (R (R Z7758 u64 64) u94 94) u128 128),Z644⟩,⟨Z1564,(R Z5365 u103 103),Z1564,Z1564⟩,⟨Z2461,Z6234,Z2461,Z2461⟩,⟨Z3257,(R (R Z7036 u64 64) u128 128),Z3257,Z3257⟩⟩,⟨⟨Z885,(R (R Z4566 u42 42) u106 106),Z885,Z885⟩,⟨(R u68 Z1857 68),(R Z5493 u91 91),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨Z2674,Z6484,Z2674,Z2674⟩,⟨Z3564,Z7202,Z3564,Z3564⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3601,Z7260,(R u65 Z23 65)⟩,⟨Z938,Z4604,Z938,Z938⟩,⟨(R u102 Z1959 102),(R (R Z5547 u42 42) u106 106),(R u102 Z1959 102),(R u102 Z1959 102)⟩,⟨Z2705,(R Z6554 u94 94),Z2705,Z2705⟩⟩,⟨⟨(R u65 Z206 65),Z3809,Z7439,(R u65 Z206 65)⟩,⟨(R Z1126 u94 94),Z5112,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z2212,(R (R Z5780 u42 42) u106 106),Z2212,Z2212⟩,⟨(R (R Z2857 u87 87) u103 103),Z6793,(R (R Z2857 u87 87) u103 103),(R (R Z2857 u87 87) u103 103)⟩⟩,⟨⟨(R u78 Z467 78),(R Z4192 u87 87),(R (R Z7622 u64 64) u128 128),(R u78 Z467 78)⟩,⟨Z1363,(R (R (R Z5268 u42 42) u87 87) u106 106),Z1363,Z1363⟩,⟨Z2347,Z6086,Z2347,Z2347⟩,⟨(R u57 Z3013 57),(R (R Z6945 u64 64) u128 128),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u15 Z708 15),(R Z4352 u91 91),(R (R Z7802 u64 64) u128 128),(R u15 Z708 15)⟩,⟨(R (R u96 Z1657 96) u128 128),Z5399,(R (R u96 Z1657 96) u128 128),(R (R u96 Z1657 96) u128 128)⟩,⟨(R Z2504 u128 128),Z6318,(R Z2504 u128 128),(R Z2504 u128 128)⟩,⟨Z3359,Z7096,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3683,(R (R Z7291 u64 64) u128 128),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u4 Z987 4),Z4682,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1981,Z5583,Z1981,Z1981⟩,⟨(R u53 Z2728 53),Z6646,(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R u102 (R u78 Z269 78) 102),Z3868,(R (R Z7467 u64 64) u128 128),(R u102 (R u78 Z269 78) 102)⟩,⟨Z1192,(R (R Z5156 u42 42) u106 106),Z1192,Z1192⟩,⟨Z2236,Z5822,Z2236,Z2236⟩,⟨(R Z2910 u128 128),Z6858,(R Z2910 u128 128),(R Z2910 u128 128)⟩⟩,⟨⟨(R u4 Z554 4),(R Z4221 u87 87),(R (R Z7677 u64 64) u128 128),(R u4 Z554 4)⟩,⟨(R u96 Z1432 96),(R Z5295 u87 87),(R u96 Z1432 96),(R u96 Z1432 96)⟩,⟨Z2409,Z6134,Z2409,Z2409⟩,⟨Z3092,Z6978,Z3092,Z3092⟩⟩,⟨⟨(R u15 Z724 15),Z4402,Z7843,(R u15 Z724 15)⟩,⟨(R Z1762 u106 106),(R Z5428 u91 91),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2600,Z6378,Z2600,Z2600⟩,⟨Z3462,(R (R Z7151 u64 64) u128 128),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u4 Z147 4),Z3735,(R (R Z7352 u64 64) u128 128),(R u4 Z147 4)⟩,⟨(R u53 Z1038 53),(R Z5059 u87 87),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z2050,(R Z5728 u103 103),Z2050,Z2050⟩,⟨(R u117 Z2748 117),(R (R Z6698 u64 64) u128 128),(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u4 Z347 4),(R Z3915 u91 91),(R (R Z7488 u64 64) u128 128),(R u4 Z347 4)⟩,⟨(R u121 Z1271 121),(R (R Z5197 u87 87) u103 103),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2273,Z5954,Z2273,Z2273⟩,⟨(R u121 Z2933 121),Z6899,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u68 Z590 68),(R (R Z4273 u42 42) u106 106),(R Z7735 u94 94),(R u68 Z590 68)⟩,⟨Z1487,(R Z5320 u91 91),Z1487,Z1487⟩,⟨Z2439,(R Z6194 u94 94),Z2439,Z2439⟩,⟨(R (R u62 (R Z3180 u61 61) 62) u64 64),Z7013,(R (R u62 (R Z3180 u61 61) 62) u64 64),(R (R u62 (R Z3180 u61 61) 62) u64 64)⟩⟩,⟨⟨(R u65 Z840 65),(R Z4543 u103 103),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u4 Z1827 4),(R (R (R Z5472 u42 42) u91 91) u106 106),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2658,Z6434,Z2658,Z2658⟩,⟨Z3536,(R (R Z7187 u64 64) u128 128),Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3776,(R (R Z7397 u64 64) u128 128),(R u68 Z165 68)⟩,⟨Z1097,(R Z5088 u91 91),Z1097,Z1097⟩,⟨(R u57 Z2100 57),(R (R Z5761 u42 42) u106 106),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u117 Z2786 117),Z6727,(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4151 u42 42) u106 106),(R (R Z7560 u64 64) u128 128),(R u1 Z389 1)⟩,⟨Z1328,(R (R Z5221 u87 87) u91 91),Z1328,Z1328⟩,⟨Z2299,(R (R Z6028 u64 64) u128 128),Z2299,Z2299⟩,⟨(R u57 Z2950 57),Z6920,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u78 Z680 78),Z4312,(R Z7764 u94 94),(R u78 Z680 78)⟩,⟨Z1568,(R (R Z5373 u42 42) u106 106),Z1568,Z1568⟩,⟨Z2469,Z6250,Z2469,Z2469⟩,⟨(R Z3261 u128 128),Z7042,(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩,⟨⟨Z897,(R (R Z4570 u42 42) u106 106),Z897,Z897⟩,⟨(R u68 Z1863 68),(R Z5500 u91 91),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨Z2681,(R Z6494 u94 94),Z2681,Z2681⟩,⟨Z3574,(R Z7217 u94 94),Z3574,Z3574⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36969 ok36969)
