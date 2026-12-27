import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H1_R1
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
private def s23134 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 138553498574944) (lf 90117) (lf 90117)) (node (lf 3288670247) (lf 138003609256028) (lf 3288670247) (lf 3288670247)) (node (lf 5839167571) (lf 140748226265120) (lf 5839167571) (lf 5839167571)) (lf 811059)) (node (node (lf 1384593) (lf 9371972909123995729972) (lf 1384593) (lf 1384593)) (node (lf 131403384938639) (lf 7010456380421731205134) (lf 131403384938639) (lf 131403384938639)) (node (lf 9224371956933029675210) (lf 140752387883046) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 2105585)) (node (node (lf 12013707411) (lf 140754333827084) (lf 12013707411) (lf 12013707411)) (node (lf 34638710399003) (lf 7305631310497920057364) (lf 34638710399003) (lf 34638710399003)) (node (lf 1876069) (lf 999913479639531588) (lf 1876069) (lf 1876069)) (lf 3244349)) (node (node (lf 120957017735308) (lf 124805576065060) (lf 120957017735308) (lf 120957017735308)) (node (lf 4899528773) (lf 972859988790181910) (lf 4899528773) (lf 4899528773)) (lf 1958059) (lf 3219847))) (node (node (node (lf 1204359) (lf 139654889193479) (lf 1204359) (lf 1204359)) (node (lf 1400875) (lf 999881590043754508) (lf 1400875) (lf 1400875)) (node (lf 102762974726248130400632852) (lf 1153035864554209312) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 2072821)) (node (node (lf 13624369291) (lf 1144052856300486714) (lf 13624369291) (lf 13624369291)) (node (lf 11879702673) (lf 999889286759481358) (lf 11879702673) (lf 11879702673)) (node (lf 123710025195735) (lf 1153040263674527792) (lf 123710025195735) (lf 123710025195735)) (lf 3162383)) (node (node (lf 12147957909) (lf 1022407285298987028) (lf 12147957909) (lf 12147957909)) (node (lf 4228341807) (lf 855765297222058004) (lf 4228341807) (lf 4228341807)) (node (lf 108203214782563847118798918) (lf 999920077514702928) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3424597)) (node (node (lf 1318945) (lf 855780692867924016) (lf 1318945) (lf 1318945)) (node (lf 15638012101) (lf 999913476552523798) (lf 15638012101) (lf 15638012101)) (lf 1941733) (lf 95666571952174))) (node (node (node (lf 1220741) (lf 1135030262943186988) (lf 1220741) (lf 1220741)) (node (lf 33538393350181) (lf 1153018271025725452) (lf 33538393350181) (lf 33538393350181)) (node (lf 122609976533143) (lf 8560081973902582349860) (lf 122609976533143) (lf 122609976533143)) (lf 17181769944)) (node (node (lf 81605370723237347941498886) (lf 1135030266030194778) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 1466531) (lf 8560145012202737745934) (lf 1466531) (lf 1466531)) (node (lf 1585320401323098144) (lf 140751984590904) (lf 1585320401323098144) (lf 1585320401323098144)) (lf 3244321)) (node (node (lf 5972959257) (lf 124809469149206) (lf 5972959257) (lf 5972959257)) (node (lf 17181425840) (lf 1153040261795479572) (lf 17181425840) (lf 17181425840)) (lf 62129454227497) (lf 3539291)) (node (node (lf 8338730055520019054755) (lf 124808529051708) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 15906513093) (lf 999895884634652698) (lf 15906513093) (lf 15906513093)) (lf 16175194287) (lf 102263641718842))) (node (node (node (lf 335877) (lf 1135033561612337198) (lf 335877) (lf 335877)) (node (lf 1433647) (lf 999880490666328078) (lf 1433647) (lf 1433647)) (node (lf 14564384969) (lf 792724797640802342) (lf 14564384969) (lf 14564384969)) (lf 1720444884832141374)) (node (node (lf 9731956877) (lf 1022399588180606988) (lf 9731956877) (lf 9731956877)) (node (lf 1098977826827436180) (lf 1153042460416114702) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 141302345474209) (lf 127558247841852) (lf 141302345474209) (lf 141302345474209)) (lf 3260721)) (node (node (lf 12550627467) (lf 124805307662368) (lf 12550627467) (lf 12550627467)) (node (lf 97926681115941660810297348) (lf 1153009475603660822) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 893027) (lf 3391851)) (node (node (lf 8412490009117514285188) (lf 124809469526084) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 12322920481182758518798) (lf 140752387784730) (lf 12322920481182758518798) (lf 12322920481182758518798)) (lf 132507057660081) (lf 16912539732)))) (node (node (node (node (lf 548871) (lf 1035953267547095140) (lf 548871) (lf 548871)) (node (lf 3825541157) (lf 138004280361064) (lf 3825541157) (lf 3825541157)) (node (lf 14698602707) (lf 7969876233336327274528) (lf 14698602707) (lf 14698602707)) (lf 2007267)) (node (node (lf 1646761) (lf 1144052855897833524) (lf 1646761) (lf 1646761)) (node (lf 8781505959783715651726) (lf 1153006176531857422) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 9224371956382669815962) (lf 140749299974192) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 3416479)) (node (node (lf 14161207443) (lf 1022407284896333838) (lf 14161207443) (lf 14161207443)) (node (lf 94905178115550791936065562) (lf 999887088138846228) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 107598678076771388835266596) (lf 1153049061109858372) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3260741)) (node (node (lf 2214813711) (lf 1022435873675477028) (lf 2214813711) (lf 2214813711)) (node (lf 5436416069) (lf 7674701301061115166742) (lf 5436416069) (lf 5436416069)) (lf 2056363) (lf 3408255))) (node (node (node (lf 1335435) (lf 1135002775152082988) (lf 1335435) (lf 1335435)) (node (lf 11745468587) (lf 7231844329804901122060) (lf 11745468587) (lf 11745468587)) (node (lf 48934106488855) (lf 999920074293477408) (lf 48934106488855) (lf 48934106488855)) (lf 16443547829)) (node (node (lf 1206973497100812292) (lf 138553900974158) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 16174686381) (lf 1153012773601722382) (lf 16174686381) (lf 16174686381)) (node (lf 1144037465621479638) (lf 1153049059767681072) (lf 1144037465621479638) (lf 1144037465621479638)) (lf 3277077)) (node (node (lf 10256777027746147745798) (lf 1022431474555158548) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 1564859) (lf 972858889278554132) (lf 1564859) (lf 1564859)) (node (lf 131407277777063) (lf 1153049061915164752) (lf 131407277777063) (lf 131407277777063)) (lf 3490135)) (node (node (lf 1319065) (lf 1044959919931719728) (lf 1319065) (lf 1319065)) (node (lf 1663051) (lf 999920073622388758) (lf 1663051) (lf 1663051)) (lf 1941677) (lf 138550142418951))) (node (node (node (lf 122887) (lf 9372026947921477763116) (lf 122887) (lf 122887)) (node (lf 90673421238059478307651620) (lf 140746884087820) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 999917878962077846) (lf 1044925280483213348) (lf 999917878962077846) (lf 999917878962077846)) (lf 1007675)) (node (node (lf 95667109314694) (lf 1144052858447970394) (lf 95667109314694) (lf 95667109314694)) (node (lf 1482805) (lf 1153029266276384782) (lf 1482805) (lf 1482805)) (node (lf 123710025212113) (lf 17181687864) (lf 123710025212113) (lf 123710025212113)) (lf 3227941)) (node (node (lf 14563877015) (lf 124804905009178) (lf 14563877015) (lf 14563877015)) (node (lf 17181311136) (lf 1153049057888632852) (lf 17181311136) (lf 17181311136)) (lf 128108608659657) (lf 3440993)) (node (node (lf 88253503491431971867082756) (lf 127558583386172) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 15906513037) (lf 122056125939738) (lf 15906513037) (lf 15906513037)) (lf 1144046262788341934) (lf 1026922978682372154))) (node (node (node (lf 598057) (lf 7896044232040197341236) (lf 598057) (lf 598057)) (node (lf 91277957943850287122169870) (lf 6493929531958414721038) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 1008925627905540248) (lf 1044926379994841126) (lf 1008925627905540248) (lf 1008925627905540248)) (lf 1153061709118554334)) (node (node (lf 10805715085) (lf 1022407284762116108) (lf 10805715085) (lf 10805715085)) (node (lf 12013854871) (lf 5903633724897170210836) (lf 12013854871) (lf 12013854871)) (node (lf 8302034753247350751392) (lf 8117459209618201296958) (lf 8302034753247350751392) (lf 8302034753247350751392)) (lf 3473717)) (node (node (lf 10805797013) (lf 1022425977802244128) (lf 10805797013) (lf 10805797013)) (node (lf 1630279) (lf 999890386807996438) (lf 1630279) (lf 1630279)) (lf 909355) (lf 3375473)) (node (node (lf 1368103) (lf 1044959921408114758) (lf 1368103) (lf 1368103)) (node (lf 62127843434513) (lf 8117306070738196004896) (lf 62127843434513) (lf 62127843434513)) (lf 141303419117745) (lf 138552827486294)))) (node (node (node (node (lf 286739) (lf 138553901228134) (lf 286739) (lf 286739)) (node (lf 7046897705) (lf 639588116927201292) (lf 7046897705) (lf 7046897705)) (node (lf 14698569875) (lf 1153029267484344352) (lf 14698569875) (lf 14698569875)) (lf 2056371)) (node (node (lf 1812045835) (lf 138550948036666) (lf 1812045835) (lf 1812045835)) (node (lf 62125695688749) (lf 7969714093854136991758) (lf 62125695688749) (lf 62125695688749)) (node (lf 15101305051) (lf 999903582692556848) (lf 15101305051) (lf 15101305051)) (lf 3227913)) (node (node (lf 1220629) (lf 1022425976594284558) (lf 1220629) (lf 1220629)) (node (lf 1126004372998078634) (lf 7231862348601457147924) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 134705543946405) (lf 1153040265150922822) (lf 134705543946405) (lf 134705543946405)) (lf 3227975)) (node (node (lf 4228128783) (lf 140752723410980) (lf 4228128783) (lf 4228128783)) (node (lf 7047094345) (lf 1153025968278323222) (lf 7047094345) (lf 7047094345)) (lf 7584194661) (lf 3539327))) (node (node (node (lf 1597603) (lf 9371756731943835041836) (lf 1597603) (lf 1597603)) (node (lf 11745452195) (lf 7010501415318493364236) (lf 11745452195) (lf 11745452195)) (node (lf 119311441748167) (lf 1153049058693939232) (lf 119311441748167) (lf 119311441748167)) (lf 17248985321)) (node (node (lf 1155211) (lf 138553498271828) (lf 1155211) (lf 1155211)) (node (lf 8855234388183685070992) (lf 1153018271159943182) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 139653010940118) (lf 14898659384) (lf 139653010940118) (lf 139653010940118)) (lf 3211543)) (node (node (lf 1677910037) (lf 140752723279892) (lf 1677910037) (lf 1677910037)) (node (lf 2089151) (lf 999903580813508628) (lf 2089151) (lf 2089151)) (node (lf 1071984270166999206) (lf 140752388325468) (lf 1071984270166999206) (lf 1071984270166999206)) (lf 3277145)) (node (node (lf 1843361) (lf 124808529051704) (lf 1843361) (lf 1843361)) (node (lf 1794251) (lf 1153049058022850582) (lf 1794251) (lf 1794251)) (lf 7584210991) (lf 98961684070407))) (node (node (node (lf 1171591) (lf 1135009372356165678) (lf 1171591) (lf 1171591)) (node (lf 130304007577765) (lf 1153035863212032012) (lf 130304007577765) (lf 130304007577765)) (node (lf 53332287332425) (lf 122056797028388) (lf 53332287332425) (lf 53332287332425)) (lf 2056379)) (node (node (lf 3288473615) (lf 1144052858850623584) (lf 3288473615) (lf 3288473615)) (node (lf 33538661720085) (lf 7969930266636251168782) (lf 33538661720085) (lf 33538661720085)) (node (lf 141302345490649) (lf 140750642249788) (lf 141302345490649) (lf 141302345490649)) (lf 3260711)) (node (node (lf 972865490711134356) (lf 124809469181978) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 14161584323) (lf 7674539171474529533974) (lf 14161584323) (lf 14161584323)) (lf 15638257833) (lf 3424613)) (node (node (lf 99517413499043) (lf 1022435875420307518) (lf 99517413499043) (lf 99517413499043)) (node (lf 990906280788394124) (lf 8560145018799807512602) (lf 990906280788394124) (lf 990906280788394124)) (lf 13577312605488510992432) (lf 123154362794062))) (node (node (node (lf 1253511) (lf 1080962874132299828) (lf 1253511) (lf 1253511)) (node (lf 105015240155303) (lf 7674521152677973508110) (lf 105015240155303) (lf 105015240155303)) (node (lf 12765696388745191309338) (lf 999903582021468198) (lf 12765696388745191309338) (lf 12765696388745191309338)) (lf 17249067249)) (node (node (lf 14027071633) (lf 1022421578413490188) (lf 14027071633) (lf 14027071633)) (node (lf 11946737814) (lf 999881590580625428) (lf 11946737814) (lf 11946737814)) (node (lf 827491) (lf 999913479236878398) (lf 827491) (lf 827491)) (lf 3277113)) (node (node (lf 14832328853) (lf 1022438072430329888) (lf 14832328853) (lf 14832328853)) (node (lf 127008023060679) (lf 999895884366217238) (lf 127008023060679) (lf 127008023060679)) (lf 1958125) (lf 3359091)) (node (node (lf 11745435815) (lf 138003609157712) (lf 11745435815) (lf 11745435815)) (node (lf 12396716465226540187664) (lf 1153012774809681952) (lf 12396716465226540187664) (lf 12396716465226540187664)) (lf 9445818464107209818288) (lf 1080983766396960858)))) (node (node (node (node (lf 1204357) (lf 138554572144647) (lf 1204357) (lf 1204357)) (node (lf 11879653541) (lf 6051198665889813790732) (lf 11879653541) (lf 11879653541)) (node (lf 51133264076821) (lf 1153030366995988512) (lf 51133264076821) (lf 51133264076821)) (lf 1126034062429536434)) (node (node (lf 10403045515) (lf 1135032462905999418) (lf 10403045515) (lf 10403045515)) (node (lf 11216124826914660876304) (lf 6125057700878335901710) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 16980353243) (lf 999907980739133488) (lf 16980353243) (lf 16980353243)) (lf 3195149)) (node (node (lf 83418980840614172431630340) (lf 140752723230734) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 9224227823600260169882) (lf 792714902036152340) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 9003056068993060733092) (lf 140752388145222) (lf 9003056068993060733092) (lf 9003056068993060733092)) (lf 3211601)) (node (node (lf 4228046863) (lf 1044959919260631078) (lf 4228046863) (lf 4228046863)) (node (lf 14564270279) (lf 8117459187627968741398) (lf 14564270279) (lf 14564270279)) (lf 16980517101) (lf 1026915279751708679))) (node (node (node (lf 172037) (lf 138550008512556) (lf 172037) (lf 172037)) (node (lf 12550758539) (lf 1153012773467504652) (lf 12550758539) (lf 12550758539)) (node (lf 119311441649815) (lf 792723698129174564) (lf 119311441649815) (lf 119311441649815)) (lf 140753864818904)) (node (node (lf 1417357) (lf 1135026967226826838) (lf 1417357) (lf 1417357)) (node (lf 12550840499) (lf 140747018305550) (lf 12550840499) (lf 12550840499)) (node (lf 53332555800609) (lf 140750239547448) (lf 53332555800609) (lf 53332555800609)) (lf 3408159)) (node (node (lf 2214797333) (lf 1022408384944848918) (lf 2214797333) (lf 2214797333)) (node (lf 17248542897) (lf 999907978860085268) (lf 17248542897) (lf 17248542897)) (lf 62129454243941) (lf 3391835)) (node (node (lf 11208532131) (lf 127558583386168) (lf 11208532131) (lf 11208532131)) (node (lf 14027415749) (lf 1153011674895384602) (lf 14027415749) (lf 14027415749)) (lf 8523735087) (lf 138550545784884))) (node (node (node (lf 139271) (lf 1135026964542472238) (lf 139271) (lf 139271)) (node (lf 8707655931444491223180) (lf 140752387670028) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 12691792317210304249880) (lf 999907979933827108) (lf 12691792317210304249880) (lf 12691792317210304249880)) (lf 1139548161054703836)) (node (node (lf 5435957261) (lf 1135039062928654438) (lf 5435957261) (lf 5435957261)) (node (lf 134702322458773) (lf 8117540248023215046670) (lf 134702322458773) (lf 134702322458773)) (node (lf 123709890961617) (lf 122060286918716) (lf 123709890961617) (lf 123709890961617)) (lf 3457325)) (node (node (lf 6107389979) (lf 140754333941786) (lf 6107389979) (lf 6107389979)) (node (lf 1613893) (lf 720658407509721110) (lf 1613893) (lf 1613893)) (lf 16175145161) (lf 3408231)) (node (node (lf 125905692598437) (lf 1022425980218163268) (lf 125905692598437) (lf 125905692598437)) (node (lf 1062970472298741900) (lf 1153035864151556122) (lf 1062970472298741900) (lf 1062970472298741900)) (lf 132507192074417) (lf 123154362794068))) (node (node (node (lf 1253509) (lf 1135026964945125428) (lf 1253509) (lf 1253509)) (node (lf 131403519221903) (lf 8559964868217642598414) (lf 131403519221903) (lf 131403519221903)) (node (lf 121510733439179) (lf 999913477626265638) (lf 121510733439179) (lf 121510733439179)) (lf 17249050849)) (node (node (lf 1812111379) (lf 1130522263121756172) (lf 1812111379) (lf 1812111379)) (node (lf 1405154423310975000) (lf 6051252713483388846100) (lf 1405154423310975000) (lf 1405154423310975000)) (node (lf 1876195) (lf 999920076306743358) (lf 1876195) (lf 1876195)) (lf 3440955)) (node (node (lf 14832377997) (lf 1044959918857977888) (lf 14832377997) (lf 14832377997)) (node (lf 8486466154191170060422) (lf 140747555143702) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 1941675) (lf 3506547)) (node (node (lf 15503581351) (lf 124809469689944) (lf 15503581351) (lf 15503581351)) (node (lf 16174948497) (lf 87964957212704) (lf 16174948497) (lf 16174948497)) (lf 974947) (lf 138553095938138))))) (node (node (node (node (node (lf 90119) (lf 138553498271751) (lf 90119) (lf 90119)) (node (lf 3825541159) (lf 1044959922884509788) (lf 3825541159) (lf 3825541159)) (node (lf 6107603027) (lf 999903581618815008) (lf 6107603027) (lf 6107603027)) (lf 679987)) (node (node (lf 1646737) (lf 1135033562014990388) (lf 1646737) (lf 1646737)) (node (lf 7010555477762724118670) (lf 7674539167076483022862) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 9224371956933029675162) (lf 1153049059096592422) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 2105569)) (node (node (lf 14161191059) (lf 1022399588314824718) (lf 14161191059) (lf 14161191059)) (node (lf 94905178124558541550665770) (lf 7674566191972782178324) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 57731139018789) (lf 999917877686108228) (lf 57731139018789) (lf 57731139018789)) (lf 3350935)) (node (node (lf 120956615032972) (lf 124805576097828) (lf 120956615032972) (lf 120956615032972)) (node (lf 5436416071) (lf 122055857504278) (lf 5436416071) (lf 5436416071)) (lf 1859787) (lf 3416479))) (node (node (node (lf 1335431) (lf 139654889267326) (lf 1335431) (lf 1335431)) (node (lf 3154485291) (lf 1153003977374351372) (lf 3154485291) (lf 3154485291)) (node (lf 102762974708232082422267924) (lf 8117540257918819696672) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (lf 2007269)) (node (node (lf 7453250302387237781643) (lf 16912121934) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 16174686383) (lf 8560027918612425900046) (lf 16174686383) (lf 16174686383)) (node (lf 140202833862875) (lf 999920075367219248) (lf 140202833862875) (lf 140202833862875)) (lf 3178773)) (node (node (lf 810731505810817156) (lf 124804502323220) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 69823216705583) (lf 990873288056438804) (lf 69823216705583) (lf 69823216705583)) (node (lf 108203214782563847118798886) (lf 1153042464845299792) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3490133)) (node (node (lf 6509830169) (lf 1022424879364341808) (lf 6509830169) (lf 6509830169)) (node (lf 14564335817) (lf 1153035863883120662) (lf 14564335817) (lf 14564335817)) (lf 15906676909) (lf 1008901983103090734))) (node (node (node (lf 1351813) (lf 1135032461966475308) (lf 1351813) (lf 1351813)) (node (lf 26941055082509) (lf 140746884055052) (lf 26941055082509) (lf 26941055082509)) (node (lf 999917878962176198) (lf 1153018272636338212) (lf 999917878962176198) (lf 999917878962176198)) (lf 2056315)) (node (node (lf 783705509597364358) (lf 1135032465053483098) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 1466515) (lf 1153025967741452302) (lf 1466515) (lf 1466515)) (node (lf 1585320401323032608) (lf 122060555386936) (lf 1585320401323032608) (lf 1585320401323032608)) (lf 3277089)) (node (node (lf 5973155865) (lf 138003608682518) (lf 5973155865) (lf 5973155865)) (node (lf 17181425824) (lf 999920073488171028) (lf 17181425824) (lf 17181425824)) (lf 13282160193960348811304) (lf 3195229)) (node (node (lf 1351717) (lf 124809065988156) (lf 1351717) (lf 1351717)) (node (lf 14027366541) (lf 1153018271965249562) (lf 14027366541) (lf 14027366541)) (lf 17114718439) (lf 102263507550266))) (node (node (node (lf 335889) (lf 1135039059170557998) (lf 335889) (lf 335889)) (node (lf 26941189316623) (lf 1153002877996924942) (lf 26941189316623) (lf 26941189316623)) (node (lf 14564384921) (lf 999895885439959078) (lf 14564384921) (lf 14564384921)) (lf 1720444884832075838)) (node (node (lf 10805715087) (lf 1022401787203895308) (lf 10805715087) (lf 10805715087)) (node (lf 134152566636692) (lf 1044957168870948878) (lf 134152566636692) (lf 134152566636692)) (node (lf 141302345441489) (lf 17181687868) (lf 141302345441489) (lf 141302345441489)) (lf 3309873)) (node (node (lf 14698111115) (lf 855771896774901792) (lf 14698111115) (lf 14698111115)) (node (lf 15369543875) (lf 999889287296352278) (lf 15369543875) (lf 15369543875)) (lf 893003) (lf 3457387)) (node (node (lf 8412526037914533249156) (lf 1044959921273897028) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1712209) (lf 1153049058291286042) (lf 1712209) (lf 1712209)) (lf 141303419314385) (lf 139647037456468)))) (node (node (node (node (lf 155659) (lf 138553767010404) (lf 155659) (lf 155659)) (node (lf 7046766629) (lf 17181728990) (lf 7046766629) (lf 7046766629)) (node (lf 14430134467) (lf 8117450185926272122912) (lf 14430134467) (lf 14430134467)) (lf 2007251)) (node (node (lf 7379454317793767374980) (lf 1080966172667134010) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 8781505959783715618958) (lf 6051252710184853962766) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 1810525) (lf 855780690384879664) (lf 1810525) (lf 1810525)) (lf 3514795)) (node (node (lf 12013756563) (lf 1022408384407977998) (lf 12013756563) (lf 12013756563)) (node (lf 94905178124557991190806554) (lf 1153009475469443092) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 130307766132901) (lf 999913479773749318) (lf 130307766132901) (lf 130307766132901)) (lf 3293509)) (node (node (lf 4228128795) (lf 1022438072698765348) (lf 4228128795) (lf 4228128795)) (node (lf 5973286981) (lf 8117423158830949711894) (lf 5973286981) (lf 5973286981)) (lf 1663147) (lf 3441023))) (node (node (node (lf 1597579) (lf 6862999537914772619308) (lf 1597579) (lf 1597579)) (node (lf 11611234467) (lf 7969714092754625363980) (lf 11611234467) (lf 11611234467)) (node (lf 12618104419557713788998) (lf 1153042461624074272) (lf 12618104419557713788998) (lf 12618104419557713788998)) (lf 8523800679)) (node (node (lf 1206988890464952324) (lf 138554572144718) (lf 1206988890464952324) (lf 1206988890464952324)) (node (lf 132503030833297) (lf 792711603769704462) (lf 132503030833297) (lf 132503030833297)) (node (lf 123160269373654) (lf 104457765879864) (lf 123160269373654) (lf 123160269373654)) (lf 3293461)) (node (node (lf 14429659287) (lf 1022435872601735188) (lf 14429659287) (lf 14429659287)) (node (lf 12819325103) (lf 990873288056471572) (lf 12819325103) (lf 12819325103)) (node (lf 128108608413863) (lf 999920078051573848) (lf 128108608413863) (lf 128108608413863)) (lf 3178841)) (node (node (lf 15100813465) (lf 140754334122032) (lf 15100813465) (lf 15100813465)) (node (lf 6107553867) (lf 1153042460952985622) (lf 6107553867) (lf 6107553867)) (lf 7584211047) (lf 138550143148078))) (node (node (node (lf 188423) (lf 1144052855360962604) (lf 188423) (lf 188423)) (node (lf 90673421238057828838834188) (lf 999903580276637708) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 999917328870719638) (lf 140748494667812) (lf 999917328870719638) (lf 999917328870719638)) (lf 2072827)) (node (node (lf 1187857) (lf 1135032465456136288) (lf 1187857) (lf 1187857)) (node (lf 33538930286629) (lf 7674737325460087685134) (lf 33538930286629) (lf 33538930286629)) (node (lf 141302345490653) (lf 140753058463800) (lf 141302345490653) (lf 141302345490653)) (lf 3260709)) (node (node (lf 10805780629) (lf 1022424877887946778) (lf 10805780629) (lf 10805780629)) (node (lf 4765294659) (lf 5903651740395191353366) (lf 4765294659) (lf 4765294659)) (lf 16175145191) (lf 3490145)) (node (node (lf 88255274414891845003001860) (lf 17181925436) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 15906611397) (lf 140747823611930) (lf 15906611397) (lf 15906611397)) (lf 1974385) (lf 138550948438074))) (node (node (node (lf 79791760605869320014184452) (lf 1135009372758818868) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 91277957943849737030778894) (lf 675618013457858574) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 1794139) (lf 140748628885542) (lf 1794139) (lf 1794139)) (lf 1153061709118554302)) (node (node (lf 11879456909) (lf 1022408384273760268) (lf 11879456909) (lf 11879456909)) (node (lf 12819161239) (lf 675621311724306452) (lf 12819161239) (lf 12819161239)) (node (lf 9445746397716005191840) (lf 999907981678657598) (lf 9445746397716005191840) (lf 9445746397716005191840)) (lf 3178809)) (node (node (lf 10805797005) (lf 1022431475360464928) (lf 10805797005) (lf 10805797005)) (node (lf 56630687899719) (lf 1153012774138593302) (lf 56630687899719) (lf 56630687899719)) (lf 811051) (lf 3441009)) (node (node (lf 10846892702916925472774) (lf 140754334302278) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 62128917192777) (lf 999889287967440928) (lf 62128917192777) (lf 62128917192777)) (lf 9445818464107210014928) (lf 138552827502678)))) (node (node (node (node (lf 548883) (lf 138553901244518) (lf 548883) (lf 548883)) (node (lf 11342766245) (lf 999877191997177868) (lf 11342766245) (lf 11342766245)) (node (lf 981902380672499858) (lf 7674737335355692335136) (lf 981902380672499858) (lf 981902380672499858)) (lf 1859795)) (node (node (lf 9597722763) (lf 1135024766324490298) (lf 9597722763) (lf 9597722763)) (node (lf 11215841098488869093392) (lf 8117288046444081840142) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 15101305051) (lf 1153025970023153712) (lf 15101305051) (lf 15101305051)) (lf 3260681)) (node (node (lf 46732801155093) (lf 1022431474152505358) (lf 46732801155093) (lf 46732801155093)) (node (lf 1126004372998078618) (lf 8117306064141126238228) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 9003074085041039229124) (lf 999920076843614278) (lf 9003074085041039229124) (lf 9003074085041039229124)) (lf 3408207)) (node (node (lf 1812127759) (lf 855775195309785126) (lf 1812127759) (lf 1812127759)) (node (lf 7047159881) (lf 7674728322658879438870) (lf 7047159881) (lf 7047159881)) (lf 7584194605) (lf 98965106622469))) (node (node (node (lf 7158066364012550996100) (lf 1135009372221947948) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 12550791339) (lf 999889286625263628) (lf 12550791339) (lf 12550791339)) (node (lf 119311441748119) (lf 747687702123823140) (lf 119311441748119) (lf 119311441748119)) (lf 17248985305)) (node (node (lf 11610988683) (lf 138553900974164) (lf 11610988683) (lf 11610988683)) (node (lf 1466419) (lf 122055320600590) (lf 1466419) (lf 1466419)) (node (lf 139652943790294) (lf 127550328635448) (lf 139652943790294) (lf 139652943790294)) (lf 3227927)) (node (node (lf 2214797335) (lf 140754333892628) (lf 2214797335) (lf 2214797335)) (node (lf 17114325167) (lf 1153025968144105492) (lf 17114325167) (lf 17114325167)) (node (lf 1044962122311188646) (lf 140753059430504) (lf 1044962122311188646) (lf 1044962122311188646)) (lf 3293529)) (node (node (lf 15100813465) (lf 124809065988152) (lf 15100813465) (lf 15100813465)) (node (lf 1663115) (lf 7010483408616565243930) (lf 1663115) (lf 1663115)) (lf 8523735143) (lf 1008905279020367879))) (node (node (node (lf 1237127) (lf 1080959575597367342) (lf 1237127) (lf 1237127)) (node (lf 130304007577741) (lf 999917873928011788) (lf 130304007577741) (lf 130304007577741)) (node (lf 103971162662587912732344344) (lf 140748494700580) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (lf 1153060609606975724)) (node (node (lf 5435957263) (lf 1135039062794436708) (lf 5435957263) (lf 5435957263)) (node (lf 93091568025198314593337380) (lf 8117504219226196017166) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 123710025179297) (lf 122059078811708) (lf 123710025179297) (lf 123710025179297)) (lf 3309863)) (node (node (lf 1269787) (lf 138003608715290) (lf 1269787) (lf 1269787)) (node (lf 13624729795) (lf 999883789738131478) (lf 13624729795) (lf 13624729795)) (lf 16175145189) (lf 3457381)) (node (node (lf 125905692565667) (lf 124809469476926) (lf 125905692565667) (lf 125905692565667)) (node (lf 1062963874826322060) (lf 1153025968546758682) (lf 1062963874826322060) (lf 1062963874826322060)) (lf 13577312605488510795824) (lf 16912523342))) (node (node (node (lf 1384583) (lf 138550545383476) (lf 1384583) (lf 1384583)) (node (lf 97318524477583) (lf 7969669057857863204878) (lf 97318524477583) (lf 97318524477583)) (node (lf 104576584816600607743361050) (lf 1153025969352065062) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (lf 2105599)) (node (node (lf 14027202705) (lf 1022424876948422668) (lf 14027202705) (lf 14027202705)) (node (lf 12752044182) (lf 1153003977911222292) (lf 12752044182) (lf 12752044182)) (node (lf 843875) (lf 1153035866567475262) (lf 843875) (lf 843875)) (lf 3309881)) (node (node (lf 14832328845) (lf 1130524463487221792) (lf 14832328845) (lf 14832328845)) (node (lf 127008023044291) (lf 1153018271696814102) (lf 127008023044291) (lf 127008023044291)) (lf 1941731) (lf 3391859)) (node (node (lf 11745419427) (lf 1044959922079203408) (lf 11745419427) (lf 11745419427)) (node (lf 15101206729) (lf 792721499374354464) (lf 15101206729) (lf 15101206729)) (lf 9445818464106941382832) (lf 138553095569413)))) (node (node (node (node (lf 1335429) (lf 138554572333168) (lf 1335429) (lf 1335429)) (node (lf 15637749925) (lf 666609714691473420) (lf 15637749925) (lf 15637749925)) (node (lf 48933972254741) (lf 8117504229121800667168) (lf 48933972254741) (lf 48933972254741)) (lf 7852564565)) (node (node (lf 11476787339) (lf 1135033562417643578) (lf 11476787339) (lf 11476787339)) (node (lf 11879702701) (lf 738668407972724750) (lf 11879702701) (lf 11879702701)) (node (lf 1843421) (lf 1153030368069730352) (lf 1843421) (lf 1843421)) (lf 3244301)) (node (node (lf 10182981059645284720644) (lf 140754333843470) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 33539064504365) (lf 792714902304587796) (lf 33539064504365) (lf 33539064504365)) (node (lf 9003074083391570215076) (lf 1153049061244076102) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3244369)) (node (node (lf 1288063580436119574) (lf 140754334040102) (lf 1288063580436119574) (lf 1288063580436119574)) (node (lf 15638012103) (lf 999907978994302998) (lf 15638012103) (lf 15638012103)) (lf 1974509) (lf 1080958476085460999))) (node (node (node (lf 303109) (lf 1135024765384966188) (lf 303109) (lf 303109)) (node (lf 6862972516324592599178) (lf 792710504258076684) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 122609976631495) (lf 792723698397610020) (lf 122609976631495) (lf 122609976631495)) (lf 17181868264)) (node (node (lf 1171471) (lf 1135030265761759318) (lf 1171471) (lf 1171471)) (node (lf 12148170915) (lf 7674701296663068655630) (lf 12148170915) (lf 12148170915)) (node (lf 53332555735073) (lf 122059078811704) (lf 53332555735073) (lf 53332555735073)) (lf 3490079)) (node (node (lf 3825410069) (lf 124804636573718) (lf 3825410069) (lf 3825410069)) (node (lf 17248542881) (lf 999913476418306068) (lf 17248542881) (lf 17248542881)) (lf 57731273498697) (lf 3440987)) (node (node (lf 11476967587) (lf 17181728824) (lf 11476967587) (lf 11476967587)) (node (lf 14027415693) (lf 999890387076431898) (lf 14027415693) (lf 14027415693)) (lf 7449731119) (lf 138550545121287))) (node (node (node (lf 204807) (lf 1135030263077404718) (lf 204807) (lf 204807)) (node (lf 1062946280693907596) (lf 5903624714399380570126) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 123709622509769) (lf 999917875538624548) (lf 123709622509769) (lf 123709622509769)) (lf 2089087)) (node (node (lf 3288604689) (lf 1144052859253276774) (lf 3288604689) (lf 3288604689)) (node (lf 99517749035156) (lf 999917874062229518) (lf 99517749035156) (lf 99517749035156)) (node (lf 141302345474265) (lf 140751984590908) (lf 141302345474265) (lf 141302345474265)) (lf 3457327)) (node (node (lf 50031738707979) (lf 1022407286104293408) (lf 50031738707979) (lf 50031738707979)) (node (lf 55531042054213) (lf 7010483406417541988374) (lf 55531042054213) (lf 55531042054213)) (lf 16175145129) (lf 3424615)) (node (node (lf 125906229469349) (lf 1022431477776384068) (lf 125906229469349) (lf 125906229469349)) (node (lf 44535523106831) (lf 999917874867535898) (lf 44535523106831) (lf 44535523106831)) (lf 132507191877809) (lf 125353251864660))) (node (node (node (lf 1384581) (lf 8412724202890844700724) (lf 1384581) (lf 1384581)) (node (lf 105015105904807) (lf 1153003977508569102) (lf 105015105904807) (lf 105015105904807)) (node (lf 122610245066955) (lf 1153035864956862502) (lf 122610245066955) (lf 122610245066955)) (lf 2105597)) (node (node (lf 1812127763) (lf 1130524462145044492) (lf 1812127763) (lf 1812127763)) (node (lf 171527639466008) (lf 720657307998093332) (lf 171527639466008) (lf 171527639466008)) (node (lf 1892579) (lf 1153042463637340222) (lf 1892579) (lf 1892579)) (lf 3473723)) (node (node (lf 14832279693) (lf 140752723378208) (lf 14832279693) (lf 14832279693)) (node (lf 1035945575462789254) (lf 882787994900594710) (lf 1035945575462789254) (lf 1035945575462789254)) (lf 1958115) (lf 3252619)) (node (node (lf 8486285992611741450374) (lf 138003609223256) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 132506252353681) (lf 122056528560160) (lf 132506252353681) (lf 132506252353681)) (lf 974931) (lf 1144034161180262490))))) (node (node (node (node (node (lf 155655) (lf 138553498591328) (lf 155655) (lf 155655)) (node (lf 7046766631) (lf 140754334482524) (lf 7046766631) (lf 7046766631)) (node (lf 6107619411) (lf 1153025968949411872) (lf 6107619411) (lf 6107619411)) (lf 111830139851395718072385586)) (node (node (lf 1384601) (lf 1135039059573211188) (lf 1384601) (lf 1384601)) (node (lf 8781505959783715651750) (lf 999883789201260558) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 9224371956933029609626) (lf 96761050234928) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 17248952545)) (node (node (lf 10403111059) (lf 1022401787338113038) (lf 10403111059) (lf 10403111059)) (node (lf 94905178124558541550665754) (lf 7969714097152671875092) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 107598678076773038304280644) (lf 999920076709396548) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3547567)) (node (node (lf 120957017686156) (lf 1022424878559035428) (lf 120957017686156) (lf 120957017686156)) (node (lf 5973286983) (lf 1044917583901851670) (lf 5973286983) (lf 5973286983)) (lf 1859755) (lf 3359103))) (node (node (node (lf 1597575) (lf 6641611587432091074604) (lf 1597575) (lf 1597575)) (node (lf 3959791659) (lf 1153006176397639692) (lf 3959791659) (lf 3959791659)) (node (lf 102762974726246480931749908) (lf 999917875270189088) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (lf 2007221)) (node (node (lf 1155085) (lf 138553095569486) (lf 1155085) (lf 1155085)) (node (lf 11879686313) (lf 1153011674090078222) (lf 11879686313) (lf 11879686313)) (node (lf 140202833862871) (lf 1153042462697816112) (lf 140202833862871) (lf 140202833862871)) (lf 3195157)) (node (node (lf 1237015) (lf 124804502355988) (lf 1237015) (lf 1237015)) (node (lf 8523341883) (lf 140747420925972) (lf 8523341883) (lf 8523341883)) (node (lf 108203214782563297027211302) (lf 1044957173300133968) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (lf 3408215)) (node (node (lf 6509830161) (lf 1022438073504071728) (lf 6509830161) (lf 6509830161)) (node (lf 15638077641) (lf 999917874599100438) (lf 15638077641) (lf 15638077641)) (lf 2072813) (lf 138550142418949))) (node (node (node (lf 1613957) (lf 1135033561478119468) (lf 1613957) (lf 1613957)) (node (lf 33538393350157) (lf 855760899175579660) (lf 33538393350157) (lf 33538393350157)) (node (lf 999917878962176150) (lf 855774093315080228) (lf 999917878962176150) (lf 999917878962176150)) (lf 1040507)) (node (node (lf 79174434898054) (lf 1135033564565127258) (lf 79174434898054) (lf 79174434898054)) (node (lf 12550824099) (lf 7674728318260832927758) (lf 12550824099) (lf 12550824099)) (node (lf 1585320401054597152) (lf 140752253059128) (lf 1585320401054597152) (lf 1585320401054597152)) (lf 3178789)) (node (node (lf 10268893333) (lf 140754333909014) (lf 10268893333) (lf 10268893333)) (node (lf 140750240481440) (lf 1153042460818767892) (lf 140750240481440) (lf 140750240481440)) (lf 132506789404901) (lf 3318163)) (node (node (lf 55528894308389) (lf 124809334456380) (lf 55528894308389) (lf 55528894308389)) (node (lf 15906611409) (lf 122056125906970) (lf 15906611409) (lf 15906611409)) (lf 16040911023) (lf 1008908577555300359))) (node (node (node (lf 598033) (lf 1144052855495180334) (lf 598033) (lf 598033)) (node (lf 34637770711055) (lf 5682272792713718054926) (lf 34637770711055) (lf 34637770711055)) (node (lf 15101272265) (lf 8560081975002093977638) (lf 15101272265) (lf 15101272265)) (lf 14093884496544902529086)) (node (node (lf 11879456911) (lf 1022405085738827788) (lf 11879456911) (lf 11879456911)) (node (lf 12819259559) (lf 140752387686414) (lf 12819259559) (lf 12819259559)) (node (lf 123709622460577) (lf 140753058463804) (lf 123709622460577) (lf 123709622460577)) (lf 3375413)) (node (node (lf 14698373275) (lf 1022421579755667488) (lf 14698373275) (lf 14698373275)) (node (lf 15369576645) (lf 1153011674626949142) (lf 15369576645) (lf 15369576645)) (lf 892971) (lf 3506539)) (node (node (lf 8412526040113556504708) (lf 140752723673156) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 53331750412361) (lf 738678303577374752) (lf 53331750412361) (lf 53331750412361)) (lf 141303419314353) (lf 1008923973335646294)))) (node (node (node (node (lf 286731) (lf 138553767026788) (lf 286731) (lf 286731)) (node (lf 3825606697) (lf 17181925598) (lf 3825606697) (lf 3825606697)) (node (lf 14430134419) (lf 999906880153747488) (lf 14430134419) (lf 14430134419)) (lf 2007219)) (node (node (lf 1138699) (lf 138550947987514) (lf 1138699) (lf 1138699)) (node (lf 8781505959233624260750) (lf 7010483402019495477262) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 53332555817045) (lf 122057602334768) (lf 53332555817045) (lf 53332555817045)) (lf 3178761)) (node (node (lf 14161240211) (lf 1022413881966198798) (lf 14161240211) (lf 14161240211)) (node (lf 105015911276699) (lf 6493992585651732906004) (lf 105015911276699) (lf 105015911276699)) (node (lf 134705812644005) (lf 1153035867104346182) (lf 134705812644005) (lf 134705812644005)) (lf 3342661)) (node (node (lf 2214780943) (lf 124809469263908) (lf 2214780943) (lf 2214780943)) (node (lf 7047028805) (lf 999903580947726358) (lf 7047028805) (lf 7047028805)) (lf 9224444023323630321834) (lf 3473791))) (node (node (node (lf 1335443) (lf 8486313016404165951532) (lf 1335443) (lf 1335443)) (node (lf 12550774955) (lf 999887087601975308) (lf 12550774955) (lf 12550774955)) (node (lf 12618104419557713788950) (lf 1044957170078908448) (lf 12618104419557713788950) (lf 12618104419557713788950)) (lf 8523800663)) (node (node (lf 95117487743115) (lf 139654889193550) (lf 95117487743115) (lf 95117487743115)) (node (lf 16174686377) (lf 7010555459613533536270) (lf 16174686377) (lf 16174686377)) (node (lf 1144037465621479638) (lf 108856349261880) (lf 1144037465621479638) (lf 1144037465621479638)) (lf 3326229)) (node (node (lf 14429642899) (lf 138003608666132) (lf 14429642899) (lf 14429642899)) (node (lf 17114325179) (lf 122055723286548) (lf 17114325179) (lf 17114325179)) (node (lf 131407143297191) (lf 1153042465382170712) (lf 131407143297191) (lf 131407143297191)) (lf 3211609)) (node (node (lf 1319057) (lf 15234203704) (lf 1319057) (lf 1319057)) (node (lf 6107521035) (lf 1044957169407819798) (lf 6107521035) (lf 6107521035)) (lf 8523751535) (lf 1144009971924451374))) (node (node (node (lf 319495) (lf 1135006073821233198) (lf 319495) (lf 319495)) (node (lf 97318390292645) (lf 1153025967607234572) (lf 97318390292645) (lf 97318390292645)) (node (lf 1777753) (lf 855774093315112996) (lf 1777753) (lf 1777753)) (lf 2089211)) (node (node (lf 1140973581) (lf 1135033564967780448) (lf 1140973581) (lf 1140973581)) (node (lf 33538930286613) (lf 999907978457432078) (lf 33538930286613) (lf 33538930286613)) (node (lf 123710025212065) (lf 140750239547452) (lf 123710025212065) (lf 123710025212065)) (lf 3162407)) (node (node (lf 14563877013) (lf 1022431474957811738) (lf 14563877013) (lf 14563877013)) (node (lf 13356277955) (lf 6493947550754970746902) (lf 13356277955) (lf 13356277955)) (lf 132506789404873) (lf 3514795)) (node (node (lf 88255274414894044227608580) (lf 1022424880303865918) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 14832672909) (lf 7674701303260138422298) (lf 14832672909) (lf 14832672909)) (lf 62129454063665) (lf 138550948454458))) (node (node (node (lf 1106053) (lf 138550545334324) (lf 1106053) (lf 1106053)) (node (lf 97318524510375) (lf 7010438366023221690382) (lf 97318524510375) (lf 97318524510375)) (node (lf 12765696388745191374922) (lf 122056931246118) (lf 12765696388745191374922) (lf 12765696388745191374922)) (lf 1153061709118423230)) (node (node (lf 14026940557) (lf 1022413881831981068) (lf 14026940557) (lf 14026940557)) (node (lf 12752142502) (lf 675621311992741908) (lf 12752142502) (lf 12752142502)) (node (lf 9445746397716005126304) (lf 1153030369009254462) (lf 9445746397716005126304) (lf 9445746397716005126304)) (lf 3211577)) (node (node (lf 14832378011) (lf 1022435873407041568) (lf 14832378011) (lf 14832378011)) (node (lf 56630687948871) (lf 792716001816215574) (lf 56630687948871) (lf 56630687948871)) (lf 614443) (lf 3457393)) (node (node (lf 88859811084653856798556166) (lf 1022435876628267088) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 62128917192721) (lf 1153011675298037792) (lf 62128917192721) (lf 62128917192721)) (lf 9445818464107210014896) (lf 1008926169741606919)))) (node (node (node (node (lf 77978150488493595035746308) (lf 138554572144645) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 11879653543) (lf 1152999579327774732) (lf 11879653543) (lf 11879653543)) (node (lf 51133264076883) (lf 8117459193125526880288) (lf 51133264076883) (lf 51133264076883)) (lf 1859763)) (node (node (lf 10403029131) (lf 1135026965347778618) (lf 10403029131) (lf 10403029131)) (node (lf 91882494582086001678942224) (lf 999887087736193038) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 16980353243) (lf 999906881227489328) (lf 16980353243) (lf 16980353243)) (lf 3293449)) (node (node (lf 10182836929063844724740) (lf 138003608616974) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 1126004372998013082) (lf 1153011674492731412) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 9003074085041039229092) (lf 1153042464174211142) (lf 9003074085041039229092) (lf 9003074085041039229092)) (lf 3457359)) (node (node (lf 4228079639) (lf 1022424878693253158) (lf 4228079639) (lf 4228079639)) (node (lf 13490512069) (lf 999906879482658838) (lf 13490512069) (lf 13490512069)) (lf 7315693613) (lf 16912523271))) (node (node (node (lf 1089541) (lf 138550008463404) (lf 1089541) (lf 1089541)) (node (lf 11745452171) (lf 1153011673955860492) (lf 11745452171) (lf 11745452171)) (node (lf 122610110881991) (lf 8560036937906308562980) (lf 122610110881991) (lf 122610110881991)) (lf 16443580633)) (node (node (lf 11611021453) (lf 138554572144724) (lf 11611021453) (lf 11611021453)) (node (lf 3959857203) (lf 140747018272782) (lf 3959857203) (lf 3959857203)) (node (lf 1843297) (lf 17180360760) (lf 1843297) (lf 1843297)) (lf 3277079)) (node (node (lf 3825410071) (lf 1022401787874983958) (lf 3825410071) (lf 3825410071)) (node (lf 17114325179) (lf 999906879348441108) (lf 17114325179) (lf 17114325179)) (lf 1071983720075411622) (lf 3342681)) (node (node (lf 15100813457) (lf 15235530808) (lf 15100813457) (lf 15100813457)) (node (lf 14698504387) (lf 999887088541499418) (lf 14698504387) (lf 14698504387)) (lf 7449927759) (lf 1026919677798285319))) (node (node (node (lf 1368199) (lf 138550142681134) (lf 1368199) (lf 1368199)) (node (lf 792728653582860428) (lf 1153040261258608652) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 12691760790363645214744) (lf 999903581887250468) (lf 12691760790363645214744) (lf 12691760790363645214744)) (lf 1153060609606975708)) (node (node (lf 2214731789) (lf 9372026978707803340900) (lf 2214731789) (lf 2214731789)) (node (lf 93091568025196665124454420) (lf 999913476015652878) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 141302345490641) (lf 140750776483900) (lf 141302345490641) (lf 141302345490641)) (lf 3375405)) (node (node (lf 3959644179) (lf 1044959918455324698) (lf 3959644179) (lf 3959644179)) (node (lf 14161600707) (lf 8559982887014198624278) (lf 14161600707) (lf 14161600707)) (lf 15638241481) (lf 3506533)) (node (node (lf 125906229436579) (lf 138003609010238) (lf 125906229436579) (lf 125906229436579)) (node (lf 1062970472298791052) (lf 999907979262738458) (lf 1062970472298791052) (lf 1062970472298791052)) (lf 13577312605488242360368) (lf 16912539726))) (node (node (node (lf 1646727) (lf 8043744285419708792884) (lf 1646727) (lf 1646727)) (node (lf 131403519221927) (lf 8117243010447808053262) (lf 131403519221927) (lf 131403519221927)) (node (lf 12765696388194831515674) (lf 999907980068044838) (lf 12765696388194831515674) (lf 12765696388194831515674)) (lf 17249067249)) (node (node (lf 1204243) (lf 1022425976460066828) (lf 1204243) (lf 1204243)) (node (lf 104465551376534) (lf 999883789603913748) (lf 104465551376534) (lf 104465551376534)) (node (lf 811075) (lf 999917877283455038) (lf 811075) (lf 811075)) (lf 3359035)) (node (node (lf 10805747853) (lf 124809469231136) (lf 10805747853) (lf 10805747853)) (node (lf 963880284776317062) (lf 82467399073814) (lf 963880284776317062) (lf 963880284776317062)) (lf 2056429) (lf 3424627)) (node (node (lf 127005338427555) (lf 140752723771472) (lf 127005338427555) (lf 127005338427555)) (node (lf 16175079633) (lf 999895885037305888) (lf 16175079633) (lf 16175079633)) (lf 9445818463007429755056) (lf 138553095921754)))) (node (node (node (node (lf 1597573) (lf 139654889193477) (lf 1597573) (lf 1597573)) (node (lf 15637815465) (lf 1153002877862707212) (lf 15637815465) (lf 15637815465)) (node (lf 51132995510293) (lf 999913477223612448) (lf 51132995510293) (lf 51132995510293)) (lf 7852564533)) (node (node (lf 13624270987) (lf 1135039059975864378) (lf 13624270987) (lf 13624270987)) (node (lf 132503030849709) (lf 738668408241160206) (lf 132503030849709) (lf 132503030849709)) (node (lf 16980386013) (lf 1153035865627951152) (lf 16980386013) (lf 16980386013)) (lf 3260685)) (node (node (lf 10268876947) (lf 1022405086275698708) (lf 10268876947) (lf 10268876947)) (node (lf 173726931255340) (lf 1153018271562596372) (lf 173726931255340) (lf 173726931255340)) (node (lf 1892455) (lf 999917878491414608) (lf 1892455) (lf 1892455)) (lf 3260753)) (node (node (lf 1288063580436119566) (lf 124806381371440) (lf 1288063580436119566) (lf 1288063580436119566)) (node (lf 14027399365) (lf 1153030366324899862) (lf 14027399365) (lf 14027399365)) (lf 16175177901) (lf 138550008913964))) (node (node (node (lf 565253) (lf 1135026964408254508) (lf 565253) (lf 565253)) (node (lf 1417261) (lf 7010555458514021908492) (lf 1417261) (lf 1417261)) (node (lf 122609976631447) (lf 7010555471708161441828) (lf 122609976631447) (lf 122609976631447)) (lf 17181868248)) (node (node (lf 3154255887) (lf 1135039061854912598) (lf 3154255887) (lf 3154255887)) (node (lf 12148170899) (lf 8117423154432903200782) (lf 12148170899) (lf 12148170899)) (node (lf 53332287299617) (lf 140751447654456) (lf 53332287299617) (lf 53332287299617)) (lf 3522847)) (node (node (lf 5972893717) (lf 137998776107030) (lf 5972893717) (lf 5972893717)) (node (lf 17248428193) (lf 1153035863748902932) (lf 17248428193) (lf 17248428193)) (lf 57731273498665) (lf 3473755)) (node (node (lf 12013838499) (lf 17181925432) (lf 12013838499) (lf 12013838499)) (node (lf 14832722117) (lf 1153012774407028762) (lf 14832722117) (lf 14832722117)) (lf 16175194343) (lf 138550545801268))) (node (node (node (lf 335879) (lf 9371954891426951331886) (lf 335879) (lf 335879)) (node (lf 1062944631225090188) (lf 6051198666989325418510) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 15101272279) (lf 1153040262869221412) (lf 15101272279) (lf 15101272279)) (lf 1720444884832141422)) (node (node (lf 5436088337) (lf 1144052859924365424) (lf 5436088337) (lf 5436088337)) (node (lf 134152566751396) (lf 1153040261392826382) (lf 134152566751396) (lf 134152566751396)) (node (lf 141302345474257) (lf 122060555386940) (lf 141302345474257) (lf 141302345474257)) (lf 3211569)) (node (node (lf 12550627475) (lf 1022413883174158368) (lf 12550627475) (lf 12550627475)) (node (lf 11953868501719538221060) (lf 7674566193072293806102) (lf 11953868501719538221060) (lf 11953868501719538221060)) (lf 8855486620552901755048) (lf 3457383)) (node (node (lf 125906229502117) (lf 1022435875822960708) (lf 125906229502117) (lf 125906229502117)) (node (lf 12322920481182758551622) (lf 1153040262198132762) (lf 12322920481182758551622) (lf 12322920481182758551622)) (lf 132507057856689) (lf 126452897726548))) (node (node (node (lf 1646725) (lf 1135030263480057908) (lf 1646725) (lf 1646725)) (node (lf 96218744414351) (lf 5903651735997144842254) (lf 96218744414351) (lf 96218744414351)) (node (lf 122610245066907) (lf 999917875672842278) (lf 122610245066907) (lf 122610245066907)) (lf 17249050865)) (node (node (lf 10134659219) (lf 138003608600588) (lf 10134659219) (lf 10134659219)) (node (lf 1405154423310975000) (lf 720657308266528788) (lf 1405154423310975000) (lf 1405154423310975000)) (node (lf 1859779) (lf 1044957172092174398) (lf 1859779) (lf 1859779)) (lf 3506491)) (node (node (lf 87971266199692) (lf 140754333990944) (lf 87971266199692) (lf 87971266199692)) (node (lf 1035945575395639430) (lf 891795194289553430) (lf 1035945575395639430) (lf 1035945575395639430)) (lf 2056431) (lf 3449251)) (node (node (lf 1384489) (lf 140754334449752) (lf 1384489) (lf 1384489)) (node (lf 1080987069898621072) (lf 140748226232352) (lf 1080987069898621072) (lf 1080987069898621072)) (lf 974899) (lf 1035951068658057312))))) (node (node (node (node (node (lf 286727) (lf 1144037459715145824) (lf 286727) (lf 286727)) (node (lf 3288670245) (lf 127558584352872) (lf 3288670245) (lf 3288670245)) (node (lf 5839151171) (lf 7674728328156437577760) (lf 5839151171) (lf 5839151171)) (lf 2056437)) (node (node (lf 1646745) (lf 9372026952319524274228) (lf 1646745) (lf 1646745)) (node (lf 8781442908838841073806) (lf 8559982882616152113166) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 9224362949183415074970) (lf 1044931877552980016) (lf 9224362949183415074970) (lf 9224362949183415074970)) (lf 3293443)) (node (node (lf 12013723795) (lf 1022405085873045518) (lf 12013723795) (lf 12013723795)) (node (lf 94905178124558541550600218) (lf 8117288049742616723476) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 107598678076773038304280612) (lf 140752388128836) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3227973)) (node (node (lf 2214813719) (lf 1022431475628900388) (lf 2214813719) (lf 2214813719)) (node (lf 7047028807) (lf 140747555176470) (lf 7047028807) (lf 7047028807)) (lf 2056395) (lf 3383707))) (node (node (node (lf 1204363) (lf 8264925065921484406828) (lf 1204363) (lf 1204363)) (node (lf 3959808043) (lf 6051252709085342334988) (lf 3959808043) (lf 3959808043)) (node (lf 1761367) (lf 1153040262600785952) (lf 1761367) (lf 1761367)) (lf 16980549861)) (node (node (lf 9887652990688889487364) (lf 138553498271822) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 11879686289) (lf 999890386271125518) (lf 11879686289) (lf 11879686289)) (node (lf 140202699612375) (lf 140752387964976) (lf 140202699612375) (lf 140202699612375)) (lf 3227925)) (node (node (lf 5838675991) (lf 1022424877485293588) (lf 5838675991) (lf 5838675991)) (node (lf 8523341871) (lf 855765297222090772) (lf 8523341871) (lf 8523341871)) (node (lf 131407277777095) (lf 140752388227152) (lf 131407277777095) (lf 131407277777095)) (lf 3424599)) (node (node (lf 1297089471455625232) (lf 138003608895536) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 15638143177) (lf 1153040261929697302) (lf 15638143177) (lf 15638143177)) (lf 16980484269) (lf 138550143131694))) (node (node (node (lf 1105927) (lf 1135039059036340268) (lf 1105927) (lf 1105927)) (node (lf 33538124849165) (lf 122055186415628) (lf 33538124849165) (lf 33538124849165)) (node (lf 972895731106496662) (lf 990882084149461028) (lf 972895731106496662) (lf 972895731106496662)) (lf 1007707)) (node (node (lf 95667176464518) (lf 1135039062123348058) (lf 95667176464518) (lf 95667176464518)) (node (lf 12550824083) (lf 999906878945787918) (lf 12550824083) (lf 12550824083)) (node (lf 123710025212121) (lf 127558247841848) (lf 123710025212121) (lf 123710025212121)) (lf 3195173)) (node (node (lf 10805780631) (lf 1022405086678351898) (lf 10805780631) (lf 10805780631)) (node (lf 140750240481440) (lf 140752387735572) (lf 140750240481440) (lf 140750240481440)) (lf 15638257893) (lf 3375457)) (node (node (lf 55528894341157) (lf 16846143548) (lf 55528894341157) (lf 55528894341157)) (node (lf 14832771213) (lf 140747823579162) (lf 14832771213) (lf 14832771213)) (lf 17114718383) (lf 1026922978548154426))) (node (node (node (lf 598041) (lf 837768492375031860) (lf 598041) (lf 598041)) (node (lf 91277957943850287122169894) (lf 5903633721598635327502) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 15101272217) (lf 1153018272770555942) (lf 15101272217) (lf 15101272217)) (lf 141304358756543)) (node (node (lf 14026940559) (lf 1130491476795719692) (lf 14026940559) (lf 14026940559)) (node (lf 12819259543) (lf 1153049057485979662) (lf 12819259543) (lf 12819259543)) (node (lf 141302345441441) (lf 999906882167013438) (lf 141302345441441) (lf 141302345441441)) (lf 3424565)) (node (node (lf 981886983751221386) (lf 1022424878290599968) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 1026930679425286276) (lf 747680005542428694) (lf 1026930679425286276) (lf 1026930679425286276)) (lf 909387) (lf 3285391)) (node (node (lf 8412526040113757855876) (lf 138003609075782) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 62128917192783) (lf 738678303845810208) (lf 62128917192783) (lf 62128917192783)) (lf 132506789224625) (lf 1080981567373705302)))) (node (node (node (node (lf 548875) (lf 1080990363466727526) (lf 548875) (lf 548875)) (node (lf 7046832169) (lf 6051171644292049518604) (lf 7046832169) (lf 7046832169)) (node (lf 14698569923) (lf 8560172043696106668064) (lf 14698569923) (lf 14698569923)) (lf 2056403)) (node (node (lf 1006739467) (lf 1080966172667183162) (lf 1006739467) (lf 1006739467)) (node (lf 1450033) (lf 7674566188674247294990) (lf 1450033) (lf 1450033)) (node (lf 1567305453124927572) (lf 140749300006960) (lf 1567305453124927572) (lf 1567305453124927572)) (lf 3211529)) (node (node (lf 7748434236364146507923) (lf 1022424877082640398) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 105015911211163) (lf 7010501419716539875348) (lf 105015911211163) (lf 105015911211163)) (node (lf 128108474179749) (lf 999917877820325958) (lf 128108474179749) (lf 128108474179749)) (lf 3162439)) (node (node (lf 4228128791) (lf 1044959919126413348) (lf 4228128791) (lf 4228128791)) (node (lf 5973352521) (lf 8560145016600784257046) (lf 5973352521) (lf 5973352521)) (lf 1941613) (lf 3506559))) (node (node (node (lf 1597587) (lf 1135006073687015468) (lf 1597587) (lf 1597587)) (node (lf 11611234443) (lf 1153009474932572172) (lf 11611234443) (lf 11611234443)) (node (lf 122610110882003) (lf 140752387833888) (lf 122610110882003) (lf 122610110882003)) (lf 7986798679)) (node (node (lf 11610988683) (lf 138553095569492) (lf 11610988683) (lf 11610988683)) (node (lf 16174686353) (lf 999895883829346318) (lf 16174686353) (lf 16174686353)) (node (lf 139653010940122) (lf 120952453562424) (lf 139653010940122) (lf 139653010940122)) (lf 3162391)) (node (node (lf 963853893275631750) (lf 1044959918052671508) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 1564847) (lf 140747420958740) (lf 1564847) (lf 1564847)) (node (lf 1071984270166999238) (lf 140752388292696) (lf 1071984270166999238) (lf 1071984270166999238)) (lf 3227993)) (node (node (lf 15100813457) (lf 124807723647032) (lf 15100813457) (lf 15100813457)) (node (lf 1663171) (lf 140752387751958) (lf 1663171) (lf 1663171)) (lf 7584211023) (lf 98964972666932))) (node (node (node (lf 581639) (lf 8855274920576303972398) (lf 581639) (lf 581639)) (node (lf 97318390243469) (lf 999907978323214348) (lf 97318390243469) (lf 97318390243469)) (node (lf 53332287348821) (lf 990882084149493796) (lf 53332287348821) (lf 53332287348821)) (lf 2056411)) (node (node (lf 2214731791) (lf 1135039062526001248) (lf 2214731791) (lf 2214731791)) (node (lf 31339638464533) (lf 1153030365788028942) (lf 31339638464533) (lf 31339638464533)) (node (lf 123710025179345) (lf 122058944577596) (lf 123710025179345) (lf 123710025179345)) (lf 3227943)) (node (node (lf 14563942553) (lf 1022435873004388378) (lf 14563942553) (lf 14563942553)) (node (lf 13624713411) (lf 7010456384819777716246) (lf 13624713411) (lf 13624713411)) (lf 15638257865) (lf 3375461)) (node (node (lf 125905424130211) (lf 1022431477373730878) (lf 125905424130211) (lf 125905424130211)) (node (lf 1062970472298791108) (lf 999903581216161818) (lf 1062970472298791108) (lf 1062970472298791108)) (lf 13577312605488510992464) (lf 1144016568389681159))) (node (node (node (lf 1187975) (lf 1008905279020630068) (lf 1187975) (lf 1187975)) (node (lf 97318524510351) (lf 7305586271203111387150) (lf 97318524510351) (lf 97318524510351)) (node (lf 12765696388745191374874) (lf 140748628918310) (lf 12765696388745191374874) (lf 12765696388745191374874)) (lf 1148555359906676926)) (node (node (lf 11879587985) (lf 124803965485068) (lf 11879587985) (lf 11879587985)) (node (lf 12752142486) (lf 7674521155976508391444) (lf 12752142486) (lf 12752142486)) (node (lf 9445746396616225063072) (lf 8117504245614475083838) (lf 9445746396616225063072) (lf 9445746396616225063072)) (lf 3227961)) (node (node (lf 10403094669) (lf 1130522264463933472) (lf 10403094669) (lf 10403094669)) (node (lf 98531217821732469624815622) (lf 7010555464011580047382) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 109412288176133264657432618) (lf 3482023)) (node (node (lf 10847144904496058220550) (lf 1022438075651555408) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 12396644407632502259728) (lf 999890387479085088) (lf 12396644407632502259728) (lf 12396644407632502259728)) (lf 8892402629997261095088) (lf 1008926172358901850)))) (node (node (node (node (lf 1138821) (lf 138554572316784) (lf 1138821) (lf 1138821)) (node (lf 15637749927) (lf 5903624713299868942348) (lf 15637749927) (lf 15637749927)) (node (lf 51133264076869) (lf 999907979665391648) (lf 51133264076869) (lf 51133264076869)) (lf 1728691)) (node (node (lf 11476770955) (lf 1135030263882711098) (lf 11476770955) (lf 11476770955)) (node (lf 11216124826914795094032) (lf 1153009475066789902) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 1810651) (lf 1153029268558086192) (lf 1810651) (lf 1810651)) (lf 3326217)) (node (node (lf 10182981044251920580612) (lf 1044959917650018318) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 1126002723126591642) (lf 1153012774004375572) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 8707908163813707907236) (lf 1044957172629045318) (lf 8707908163813707907236) (lf 8707908163813707907236)) (lf 3490127)) (node (node (lf 4228079631) (lf 1022425978204897318) (lf 4228079631) (lf 4228079631)) (node (lf 14027399367) (lf 1153029266813255702) (lf 14027399367) (lf 14027399367)) (lf 16175177957) (lf 94566926155820))) (node (node (node (lf 106501) (lf 1080958476085788716) (lf 106501) (lf 106501)) (node (lf 12550758563) (lf 999890386136907788) (lf 12550758563) (lf 12550758563)) (node (lf 122610110881943) (lf 1153012775078117412) (lf 122610110881943) (lf 122610110881943)) (lf 17248887001)) (node (node (lf 1187981) (lf 139654889193556) (lf 1187981) (lf 1187981)) (node (lf 1482931) (lf 122055320633358) (lf 1482931) (lf 1482931)) (node (lf 53332555800657) (lf 122058541875256) (lf 53332555800657) (lf 53332555800657)) (lf 3293463)) (node (node (lf 5972893719) (lf 1022405086409916438) (lf 5972893719) (lf 5972893719)) (node (lf 12819243169) (lf 1153029266679037972) (lf 12819243169) (lf 12819243169)) (lf 1908841) (lf 3359067)) (node (node (lf 2617548835) (lf 16846143544) (lf 2617548835) (lf 2617548835)) (node (lf 14698504331) (lf 1153009475872096282) (lf 14698504331) (lf 14698504331)) (lf 8523735119) (lf 1035926877187244039))) (node (node (node (lf 1630343) (lf 138550142730286) (lf 1630343) (lf 1630343)) (node (lf 1062946280693907620) (lf 999920072951300108) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 12691792317210438467608) (lf 1153025969217847332) (lf 12691792317210438467608) (lf 12691792317210438467608)) (lf 1153060609606910172)) (node (node (lf 3288473613) (lf 1144052859119059044) (lf 3288473613) (lf 3288473613)) (node (lf 99517816152213) (lf 1153035863346249742) (lf 99517816152213) (lf 99517816152213)) (node (lf 123710025113761) (lf 140751447654460) (lf 123710025113761) (lf 123710025113761)) (lf 3440941)) (node (node (lf 3959644171) (lf 140752723329050) (lf 3959644171) (lf 3959644171)) (node (lf 8338874188302428700867) (lf 1153006177068728342) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 15638241449) (lf 3359079)) (node (node (lf 99517413531813) (lf 1044959920871243838) (lf 99517413531813) (lf 99517413531813)) (node (lf 1062970471896088716) (lf 999913476820959258) (lf 1062970471896088716) (lf 1062970471896088716)) (lf 13577312604388730732592) (lf 139647037456462))) (node (node (node (lf 1187973) (lf 1135024765921837108) (lf 1187973) (lf 1187973)) (node (lf 105015240155279) (lf 999881590177972238) (lf 105015240155279) (lf 105015240155279)) (node (lf 122610379350171) (lf 1153030367398641702) (lf 122610379350171) (lf 122610379350171)) (lf 17249067233)) (node (node (lf 1543675923) (lf 1022431474018287628) (lf 1543675923) (lf 1543675923)) (node (lf 1405154423310975000) (lf 1153006176934510612) (lf 1405154423310975000) (lf 1405154423310975000)) (node (lf 811043) (lf 1153040264614051902) (lf 811043) (lf 811043)) (lf 3391803)) (node (node (lf 14832378005) (lf 138003608764448) (lf 14832378005) (lf 14832378005)) (node (lf 1035937878814244998) (lf 122055857471510) (lf 1035937878814244998) (lf 1035937878814244998)) (lf 1941707) (lf 3473779)) (node (node (lf 15503515811) (lf 1022438076188426328) (lf 15503515811) (lf 15503515811)) (node (lf 15101206673) (lf 1153018272367902752) (lf 15101206673) (lf 15101206673)) (lf 958563) (lf 138553095569415)))) (node (node (node (node (lf 1138823) (lf 139654889250942) (lf 1138823) (lf 1138823)) (node (lf 1044931881915957412) (lf 675616913946230796) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 102762974726248130400632900) (lf 8560226086891635212320) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 7852433461)) (node (node (lf 11476885643) (lf 9372026955618059157562) (lf 11476885643) (lf 11476885643)) (node (lf 11879702697) (lf 7305649321597894688782) (lf 11879702697) (lf 11879702697)) (node (lf 2072797) (lf 999917876343930928) (lf 2072797) (lf 2072797)) (lf 3326221)) (node (node (lf 12147925139) (lf 1130491477332590612) (lf 12147925139) (lf 12147925139)) (node (lf 1564735) (lf 81367887446036) (lf 1564735) (lf 1564735)) (node (lf 57731273252903) (lf 1153040265822011472) (lf 57731273252903) (lf 57731273252903)) (lf 3342673)) (node (node (lf 1288063580033433614) (lf 124806381404208) (lf 1288063580033433614) (lf 1288063580033433614)) (node (lf 14564270277) (lf 8117504223624242528278) (lf 14564270277) (lf 14564270277)) (lf 16980484325) (lf 138550008930348))) (node (node (node (lf 1155205) (lf 9371927868729675431980) (lf 1155205) (lf 1155205)) (node (lf 33538124898341) (lf 999895883695128588) (lf 33538124898341) (lf 33538124898341)) (node (lf 118211661586583) (lf 999895885305741348) (lf 118211661586583) (lf 118211661586583)) (lf 16376463576)) (node (node (lf 5301985295) (lf 1144052858179534934) (lf 5301985295) (lf 5301985295)) (node (lf 1532083) (lf 999903580410855438) (lf 1532083) (lf 1532083)) (node (lf 1585320401323098192) (lf 122060286918712) (lf 1585320401323098192) (lf 1585320401323098192)) (lf 3211553)) (node (node (lf 3825475609) (lf 1022424877619511318) (lf 3825475609) (lf 3825475609)) (node (lf 12752126112) (lf 999917874464882708) (lf 12752126112) (lf 12752126112)) (lf 62129454227529) (lf 3490139)) (node (node (lf 11476983971) (lf 124807723647036) (lf 11476983971) (lf 11476983971)) (node (lf 14832771269) (lf 7010555466210603302938) (lf 14832771269) (lf 14832771269)) (lf 17114734831) (lf 1144013269854748679))) (node (node (node (lf 598023) (lf 1135032462100693038) (lf 598023) (lf 598023)) (node (lf 1062946280693858444) (lf 7674512145478718750734) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 123709622509721) (lf 140752387866660) (lf 123709622509721) (lf 123709622509721)) (lf 14093884496544902529086)) (node (node (lf 5436219409) (lf 1022395190134030348) (lf 5436219409) (lf 5436219409)) (node (lf 134152566751380) (lf 999920073085517838) (lf 134152566751380) (lf 134152566751380)) (node (lf 123709890896033) (lf 140752253059132) (lf 123709890896033) (lf 123709890896033)) (lf 3244337)) (node (node (lf 14698111123) (lf 124805307629600) (lf 14698111123) (lf 14698111123)) (node (lf 11953940559313576148996) (lf 999887088273063958) (lf 11953940559313576148996) (lf 11953940559313576148996)) (lf 909421) (lf 3309929)) (node (node (lf 6641602578041397330052) (lf 1022438074846249028) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 12322920481182758551566) (lf 1044957169676255258) (lf 12322920481182758551566) (lf 12322920481182758551566)) (lf 141303419347153) (lf 16912523348))) (node (node (node (lf 1253521) (lf 1135032462503346228) (lf 1253521) (lf 1253521)) (node (lf 105015105872015) (lf 6493947546356924235790) (lf 105015105872015) (lf 105015105872015)) (node (lf 122610245001371) (lf 1153040263003439142) (lf 122610245001371) (lf 122610245001371)) (lf 17248952545)) (node (node (lf 10403094675) (lf 1044959917515800588) (lf 10403094675) (lf 10403094675)) (node (lf 1531963) (lf 7231844334202947633172) (lf 1531963) (lf 1531963)) (node (lf 1859747) (lf 999907982081310788) (lf 1859747) (lf 1859747)) (lf 3522875)) (node (node (lf 120957017735316) (lf 1022413883442593828) (lf 120957017735316) (lf 120957017735316)) (node (lf 1646665) (lf 936831191234347030) (lf 1646665) (lf 1646665)) (lf 1958091) (lf 3187075)) (node (node (lf 2751782949) (lf 124809469722716) (lf 2751782949) (lf 2751782949)) (node (lf 1728595) (lf 122056528592928) (lf 1728595) (lf 1728595)) (lf 811091) (lf 138553498271749))))))
set_option maxRecDepth 524288 in
private def p23134 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x30a1d4c3a9007e010c50780d515150ea601f804307511f2631d86250f7201141fd87c910151f1e02283fb101618ec00e87c70c4a34dc6f78d090c7618943dc87df0f2a098403b8041006a005c03680430186297454d81131b1537be3dc87c9838e1e7415487c89a6f1fd4684c56f0f4d16fe2df866a8feb02fc3e947c9807e010c2f6858104b11f1e40887df008a14ec1ad8d088ec715bc0fd43a9819e0334513401d8c761d640fc85bd0bd617b4297860d002e01b400d801d00fa09941ba8763103e0ea415486410b1a10e411d876586520bba3b1cdc7086a19023b0c3f50bd51d662de85308e6f1cdc3c38747097d190e22e86388adf170415185ec8a270aa428943fb89f20fea289c03f0086097a1d4c7d307c601dc01f801700da010c02283a90b1615fc2c183fb101613c4321854b0bce09643ce85950a26031419782888a2716dc32287a7044615bc3b087830f12144a321c0450b060fec40584f10afe0ea42db86450bda0aa4151879d0f4e1654111856f0ec61d943b7874d0f1a1c5c1ee83690a5e144e3d385b70c8a01b400d807b102207ec3158665063e0c8c3e582bf05d90fee31185530a2509961fd803f008601146f7854b0a6e1f1c327864d0c8616242c3857d0ca21f241f185e704b20f5c24584f10fea207c3e588110f3a1f4c112862b0b6616541d58d370f061c4c3ac878907be148c33280bb04ca07a414387a69bfb1dbc3a947c987f600fc022858707a514862d985208d231dec348806a8e371c6c03543fb87f638042be85f10f92193c32686071bce18f423184671bf9382e13881fa8d5f1dfc3574e0988ce022a3b9c7830ee618121fdcdef0f92181c1fd863c8d271a4c0354e079c0a045c6b7c72d0d4b1e0435246998d3235bc14c4e0587161162701cdeb0d1d1cbe397877b1bff1b040d343fb87f2156c6ff8e0107f537fe6ff8e0180aa014c30882f09bff193c326808b08c637f62548a0c9bf71bbc36f43fb88ce0fec0454df98c3a1dd63be87750c0937de3bd872e8d431dfc3504df58b0e0f526f8c7191bd71e0434c480d829e03bc04547c78c0e1f1c2a9863a8f9315f430385590bd60e8c31c47c79be2181c31d855b0ab226f44e587c7101a0c6c16688431bea24ca3e3c57d0ca21f243e38deb1bee022a406c6110afa181c43f82df008220340458de71bef17c407883489beb162415483491be705d412d4df18c22181c6f78553139618f44de814d05be24cc166887e9bdf181c31d4ded92b2061c4a24deb8f921f1c6f346938d26045c3b386a88e371c6c3484de98e5e1c6e3bd871a8d931dec3644de7855e0ab40454de588120d541ba4de39ba6121c2c68411081e08bc6f0c22b00650b1e16382c51b5d1bfe37f87050e81377e32685c30cd51c9e3be87269bbb03cc0454ddb8e0a1bfa3aec76f0eb9197e322865f0bfa0c0a6ecc3250605375e2e8828f050911c6324815908e10c560b283149b3b13cc6ce4dd58c5616cc32e4dd38b06184c2434dd186da14826dbc0e5018936c62cc867d0ca534e61d0808a9a6f1ce43b08db6862f194469b83171a720b141638db09b0f361c0354d378ca2162c11b82391a6d373e36086ef8ef61bba399c7330de71d143794dcd880a10b26e5c5ad0cb937263b1856e9b8f16fc33443158ca208cc19583149b8b08cc2c64d458b5235126e1c22d1a89198e32286629b8316dc331474b8652194415f83128d171a2c3a54d8980d6362417e4dbf8ca20c526dec44f085936ee322862b0b66197a292c4f30a4936e627d84ff03f536de23685ff0add1cfe345873e9b6b194418b4dad8ca236b26d9c7830e7136c61db83b5006536be1d983af00651a2634487389b2f16a46cb4dad82ba0c5a6d5c5390a4536a63ad878a9b4f13f427f80329b4b194419483149b4718b432e4da18f0a1da26cfc6450cbd0c4615f83108eb71df43ad4d9d86da14926cdc6651b22099a6ccc56f0e7a1dbc3b143118b0215f419483109b2f02e412e442b880210aa32ec6450cb936562c085711a891b6e3b786da9b271914113832304d619946c8c6db0ede1e326c7c0c9018e009c03f812e9b1b03f40914d8b85f601ac6c4c6f11b0f1d9c3494d858586186408482ee9b070d341bb452980aa14a413a81fa85c7010c10981b903c50b6e16d860d05c5040608181010c31018603180610122029a6c0c2b705dd35fe086847d082535f627d852d0b1935ee0dc81e103be18a416f4d798372078260fc0571af5303e6bc8c0f0712307a6bdc35306e909ee13d830f037e08ea6bcc391071a301a6bbc395072e0f3a6bac20d05ed35ce0b78afc800300340008209039135c623f858c9adf1e0436e4d6d872e0ff26b5c0570736022a363c7810d8d1c3e3bf870e9acf19346b34d6987e6022a6b3c5c7066619aa0cec321017e067224ec64b093a188432a4d65874a022a6b1c07f08d135863c386f49abf356425f46898d121e226a4c4f10c3a16546a44d5d89f2144a6a3c64f1a8d356e0ac830a9ab31e143a34d57893e35563108d3e9aa70d8c0194d518352353e0eb808a9a9b1e2437bc7830ded352e15a83029a93071c2844d478762121a6a2c0b904b534fe3258d3e9a870afc6a0c651062134fe2d286589a7b0d341ca862306cd1e163c387849a771a2c3c74d39890e185c18b4d37890e103c20880329a6b13ec2e281f90a69) (ReplayFast.packedGroup 6 0x38f60de81de862f059418b4e3b869a0dd271ccc2118320f6c54b4e379b6611b271ac35d0e0601aa719cc27183210a45b04e318b420d946ae4e2f8c8a0c9415a8d9f0ee61e22716c099018538ae04c80c89c531a3c37182969c4f126c277423384663502712c497079d388e31282de9c4304a435786869c3f124470ec3b1090136de04c8db69c37026406242a185420a7c0454e19856a0c2a70bc7230ea9385607380c69c1f0d1439e4e0b8b4a195a700ca97031e29ea6f1c20d1b15374610c81e69b9308742ae4dab8806366e1d5846c9b270a9c152808a9b1f1a3c37182989aff10242404d7b844e0c2a6b9c0e5018d356e111875e95330d341bc4a0f8e7e11b23c3c6210b4a194a1d4c03707511e0e3278de28f0319146cd477f80a2383a12cc4f904b11df60218d7a8ef718bc6e847798b72364a3bbc6491ab5148e27985228eaf19243ab452189e614823b8c59d15311dbe02a8e0a8edb0afc50745138c8a144a3b3c0531b1d1d360b58d728e3b10bc6bf43078c920c1a282c4f10a09045601c8114839700ec0e541c9807607221afc03d06bd0d7601e835c86c300f41b040a7806e029a054c037015102ae01b80aa8253012c094411980720462060c049018107b602681ec83df01340f741eb809a07aa08dc0390235073601d81cc822f00e408b436f809e0dba330c6450cc11a563c386948e131d9c38446d18ece1b42365c7670d951a763b3869c8dc31d9c37047118ece1c72383c77b0e0d1b3e3bd86ce8d671dec35946a78ef61a9a382c77b0e211af638286bc8e531d3439447238e9a1c8a35dc74d0d751d7e3b78dc88ea31dbc3b646e78efa1b9a390c77d0e411c363be87508e071c0c38647358e061cd238fc7030e3d1d163a2875e8dc71d1437146d38e8a1b4a3a1c7810e851b363bf86cc8c0b1de430246978eee181234ac7710c0901ae34b806a8d1f1a54035468d8d1e01aa343c68d00d5005634380148b5716ac2798daa8e731e243c1873908e937063228dc086071924181430b8c920c2a182c64906090c26324830888eb191c23a446d8c8e11b2237c64708dd11ce32384728a0f13c4283450989e214226f7c0571c01370e0288dee986b13f461a45bf8c9a16fa6dbc0511b6d192e2d48dc284cb192c1324de580ae37926d8c64b1b61371e3268dc68a5308542944d8d808236326c1c0571b0535e62db8da28cf3084c6bc427b813e09ea0fdc05503f50de602b837886fb015c1be437780ae0dda1bac05706e90dee02b837a8cdb1934336466b8c9a19aa334c64d0cd119be326866e83c3010c0f044858c9e1212241c64f09050c6632883188913193c24444818c9e1202243c64f090d19563258654838313fc0e0435789fa0d5a064c051019114d627d8534825f014c09740c780a2031a061c0510185031602880c482470104091451589f2145228cc4f90a3114ce27d85328a6313ec298452f89f614ba0efc04303bd079e02181e683c7010c0f141e5808607921b3c04506cd0c4e3288312893b19e424e451789f2145a28dc4f90a35196632586588caf192c32b46538c96194a701c0511c050fee2cb83fa9ba7193c6e94db980aa36e2709c6731acd34f60228d3c9c2309141208a349c1f030c04d8e0d813a16325decbbd17e206245544e0995ce06245f14e0786f213f41aa86189a77161411c82370c32102e205840d00651c5e6008cd7097a336a00ec13d007a0072291c5b30a45199632285b707be199469d87169c07039c6f74e0186a60dda6f7c09d01891c5627d81f90e2937662ca81c70491352e02b844884b313fc2c281e304b134de09582f09a1318d40a84c3587320e7c1ab4c3388ca382259dc1490c792c062ad863a94b72c0c52d83db16012a8e59d8a6107b62ce254fcabf19e20f6c6754a9d85460cbc1a047f58276362a374c6e90db31dbc36c475998a62cbc1678cb48eaf089c6a547158a961d62133c1e9051e099a37ac1c718a5144e202846e868b1dbc38a429d88ee059a00ec41b1c0d006e00e854b102214dc02283fb10160104021801b0b820a743ce82a31ace207c1a28a5d0b6618ac322859509e21874283874f0f0e1bd43ab832f0a4607a4142822104661f2c15a831b1bb10d160208043038e297200dc345003601b654d87b880371e9c03d806d003a152c00d81fb0fea14dc02283fb101613c430e8a9d05da0acc15f87cb0c92089c289879d0b2a0c6c283874f0f0e1bd41908302953b1e9c03b803f002e01b4021833706521f2c12f80c30f3a0c6c6198c3b04c62a7254cc2a904bd0d1654c82a3065e0d1254dc04100860b6a3a9c7530ede1ba214ec03f00860a7411482589533010402187a70fea297402283fb1016007429b83490c3a13c414782a90f3a165411185070ea21df436b824906360d0c19487ca95171d443be86d68feb010402187f514bb0b6c3dc47f5808a0fec40581c70a261e723e4c5810be11f1e1c781c48ec7071c4c1401d803a010c3e48990838b380c035401d8ade1e9c3fa801d102201ec036801b03f601141fd880b0c7618940e28def0c1a01e403b8017008601f40d8864105e2030c234843915322a8c28f8a9e875301ac70180aa838b0ea400e88110c7618943dc804507f6202c036801b008601ec29e81c51892080c3b18c3487530ea43e34a0f86520bb21d4c7c9075215bc03b801700da)) (q (ReplayFast.packedGroup 6 0x52421b812e8d1f01341c3851f0d1e3e3636981ee9f1702140448f8986ce00bc0914f87806200b41b38087024535be08b8d6f08a53e1621e8109025d3e0e10482f69ac7020c6b14f8183620cc42584f7f83fe06dc0e54f7d87fa3dee2cd83d69ef30e5471d4d6581e635927bbc2731eeb07ec01480c29ee700f41c58d8693a3274425e89ce9ee302646d3494f929e12f44a64f6d8b0a3db27b7c05300aa3aca39bc4030e6d26b64d884bd136524864908981135a0b444914913819e244a7b6c25d1d5a096a7b5c5cd12d53da648e813d12d93d9e2d38f658c1239227b1c2cd027604527adc7510e7927ce7ad89e3071227ca495c141027224aa7acc0e11eb13d76021803f04b93d0e2c2861509f213fc304825b04ae3d0c7ae4f6181aa3d7e04880a69d5b13e427f8eac9ebb0b7c0f149219eba249416589209ebb0b3416789829383270425e89c29eb70e441c689da91ef035406e88f69eb3024c06142958b9a0a52494c92b097a24a200ec0f900393d3613189169b1f358437249f781b6363a4f7c61309f613f41bb844692e327bc4b88f4d12d927be4f784bd097627da4f7c9ef097227b27abc4f909fe086c0f14f5592ce106c4b64f53880a11ba155c2ab0be13d4627c84fd06cd096603b808101da03cc12c47458e8a1a3a14ac26305293d3e6f580a69e9b12dc4b54f4380823d0a7a5c39d06cd3d2601f8583008a0f5a7a3c2e305093d1610a81fa9e8703fc04a8da69e83021c042855c9e7f0e942f38f3d81e60ff279dc6270cb13ce60b1815f0065398e3148e628c73012c31c8a7a8e670bec39984548f6b0b8c79785a31ab918e631c8625009a2aa455a8639009e2b3c7988a631e722b7469e86230c6a2b2417187b515cd3ce67988a63156a18e479d841b1e722b2279dc04d15521ec41678aa50c460b8a79cc639009e34f45674f378e120d7279ac34d06cd381e38487308f6b2a9416785030f6918e60268aa9009e2b3c48d863908720e6402982e90c7614ac7034919887e186231cc04d1552013c567891b123218e421f8ec68c730134554804f159e18e40268aa9009e2b3c48d891905d21864799c35506f918e629586389e6305146c64f2f8372077a796c2bf05dd37ee1628dfa9e57146c10d8d5c9e5316841b1851a9e4f16a412e46318c621862792ca4718a2090c6464f2381d603cc1e94f21868617a419f4f1f81c638b278ec5e10bb616322facde70be717d42b885f28ec3166c3b0477b89e61dea78dc6211b613c660a3812e9b3719cc33547378e6e366a6ffc6911bfd3a163288e849e2f07ec1764f158942387a36ec0d70526029c6f586dc9e27086c0f34f118a8e18fa787c2b70c313c3611283029e1714dc14785d09e130af408f82de9e0f16841e783d71aba03b42ab855501153c1612f825b03a208bc0194da19b421972781c2b302a60c2a780c4091c99398e2d18e629dff36842e74efd908220e4246883c8037156c00d808a9df718d430c4ef98212041c30c4ef78b8a0a12764c1491d913bd62b8857f07a50f6629a855c87a30f642bb83d09de70454778c2f71ddf1bcc3554eed87020d2c08b8edd06b93bae2bc858b07a93ba61a5835c8dc7013c0258b9a852b1a3c37182949dcf12f46974ee586ba1c0e381869e87530e341d44ee381da0ff2728c4971ca13b861cd837a9dbf15c42bf83d49dbb1c0c3564d338b9a34ca76dc08901020ff276cc3870d213b5e15b82ec9dab17140fc85309da70eec1e4858c9da304f407b842902511a5e3ae86969d9f042c30c4ecd89b211a216cc21b005a040416c8ecb8a1a078a764c439025d3b1e17486188d931b24762c69b014d3b0e74981169d83143c1b34ebf81f2045a75ec44106e93aee00580a88d8b07bc36686c495330d3454c854706cd3ae674980a88183023c0604eb79bd602a275ac09301c2031232fc7851ac2197a759c61505e13ac66cf8d4d06053abe12d825d1d5b08640f14d39808a34e2755c20103dd3aa624d8e449d4f101420088ae962300e401e803b16213a9620c81169d47102c22245218c5636ec6d485209d43089c1344a99872a2a6274fc1b703913a7612781e09d37198c6ac84c29d3310042104e9781c6031a358c1150d4a1ac274ac5b91b3d2a360c98a8c9d271a743544e919b0e1cc422a4e8f9a763502746c2bf04653a2e0fc82f49d130414097446d8bf6159c2364e8784463982742c2bf0c3139f63a0873f1bb61e3c73e47818b721e02741c2bf06523502740c1c70c3a141a2b6c56d061539fe19386609cfb0c943318e7b8cc215a42fe830a9cf30c9c2dc86629cef0adc71146318c6214ba73ac329068539ce16081fa8eef0c8411387769ce30adc16e4e6f8c521862736c159061139ae0d68215056207ec0dc8d969cd3071c1694e67880611ba72cc6291ab9171e2e38e589ccb189431e4e6383ba14526adc5bb1ab511c60ac830b0ada11c2730c0bf0b7609a272fc0b90b5208a414d825a9b7b10046de4e5d8b16096a72dc3ab017e16ec1ef4dfb846e350214ccdfb05310ae615c82de9cb30ccc3374e578d4a1a3272ac5a30a35394e2d083669ca30ec47224d3f844a0ad41844499893234fa727c22d1a8139361d88497090d392e15c86188e371c6c1f84e49893e1962723c09b019108ce19582329c8b16a405c83d49c87187c3ba4e419a9a198271fc73f08dd) (q (ReplayFast.packedGroup 6 0x41b60dc82f08cdf06e40fd4335866a19ba1f9c4d507e6408c1b3505d89e641720e0c2c1038141ae11a8231006541a633c8ed69c2f385c2845067876e0ed4059803303a20b72832c6251ce13bae05c8eeb1a89418e20486189c6f00c41b18e36a0c30b0c019505f86ce0f4282ec62f0ee90fde24d80b920b20fda82dc0ff024515ae324873b0e821dd46ed856b061541660d58121208d0fde2d485811dbe3c9c7ae81d707ed415e2bb858b04b9415675a8180a0a7010c01f8254a0a3059c07f8184a09f00bc0b3504d9d9e059a825cb83031a2ada15ec2bd17f541260eb82da857b0af45bb5047893602e40c24c959946327c20b8c948c53100c1d584748a2b18a428a46958d2a1d3a822c5710afe0f3a821c39f06cd354e2a385308a2b16846ae8d530a294106035871f07dd40fe31185471fcd40f60a68122a077015c1b98032a07314e446d5037829204ba81ac1f91ded40ce050809507a93cae01580c49a8738dc04483a103be1452337cd430b0219ba6a9c1d51aa538de28d8f2b03bd368e6d184051c6e1e22818c2a90b3a17c2817cc57048e2932816c1f905d93c2e2e282851e1614c2815c5370ba140a671580c9013636d20e0c23103e60702813c493090b408c79c8483090a1044812c3b70065408e20783b5090135a61d880b90b520f5a1fbc3f71ad13f2e7e5861709013f2e24284810c16103c16e81d11e713eb61118dd89baf171476a81f90a6e375a116c22d1a853c562048f149d5f16a47574f0d856a0c6c786473382861cca00dc55900353c1e3118f069d1f19447474dc78716371a347c2050d1d18c627d86309e8715cc7a14ef382763bca69dc6511a75381e1c28e069f4336e47e5477d84261df2737c21d1cdd2df60218b7c96f70e4c5bd4f9582763e527bbc0e51eed3d262b98f489edb04e408b4a9987422a625c2c21b17093b2e10d8eca9ea305147d64f35899e3e8274fc1ff1d3d09662b982589d7b15cc7b6477b8b6a1dea74ec3971d79030606680c09bc3086474e45238c56148a3b7c2150edd1c761a8871c8c73012431c4395872a3cd26c1c39f1ea109962ba826495670e546c14679808619e215ec18d156502ce15e80b29b5b36bc1638dac9adf04f46b74783817213e41d8878307ae16340af816306c63782810c62903ba365c794822f045600cc15e811f05c1407e1d88497090940763448d9ea037154c34090198c4618ea80bc21903bd381e09b834b08520d847038454a02b3f9c1b34fe9809604dc3484e5983be39640f04ea58c461452737c5dd04a20ac2381c70306bd383611a82811c1938ee02a81f7006535960738e1a9a7311742244b858a1e078a5c0c0f9027a3a925bfc1430d212df633c8f2f0c5238c25bdc14308b12db601e87070d2200241ae40bb81ca38b2051c0a316f60e345c2838b01752d9e0128366943f1b8436141ed829e03c469c40a381462df41c38b85070a02ee05d8b8081470dfc0f68d8301460f0479a8d3d0a8e145249ec0e7018524ee10e8d648d9f028404f858c886303cc10e85e7056107b61bf8b7f07222e1454c838f170210d45c140bb8c6e2e1a059c2bb0065028e1a680a316fe0e447608b84814740541a68057008a0dfc49e893b07820efc1dc8f351d8214445c28393170238ec6c184310c3206f4051803302023b3c0c140a3927a24ec0518a6b013616342e28e1481470234013893b127a2e141c98b810862186428e8a1f06fe02ec051809f0b1a35f42de85c516ce07b4059825b01e60ff422f8fa883db021476d81db09ca048c0c240b3837a019c03481df05920b5c5768fe90d361a9c3678115002207b41318b6d01e60ac2051c0b3014616042988e6f1e5d40561a68ec107862e141c88b7e9f93166c2c64dc79f920d72338c6711b8d392e3288e4aa02705840ae8da6a02303943bf500f8c1618f2145c39706ed0a0e145858105053cee2cf8f3aa01b1e44331500b890a121c20484b095b72b6c2148acca0131a042a58640a00f0afc1948e4ea00b394c1ea50039b4e34f41a68619058a00ca3b2c2bf0ec940066e58d5909893ffe0718e1a9ffb102425384808d771aec3c74ffb864a22427fcc60d05dd02ce059822f01453fde56d8d1d07b6343a7fac5bd0a5d3fce7c286189fe311040974fef9b0e1cc422b4fed9bd63ef2767c10d1d9d3fae0478fe89477033451d4fe9819a02a27f3c5a10a293f960db81ea9fc700f41c48d869fc30e640454fdf8cce12ba7eec6331df13f6e1cc814f086a134c2344fd98d3602a27ebc09101b23f560e28fbe9fa70b3c17e4fd1804e03127e7c0e70189097e1d38f9a84ab09542bc825e9f9b00bc7604f9b829e3e6a7e5c2c30c313f2670384529f8f14ac1cd83769f8b0e841b34fc3872e0dd2737c2b71cdd3f061cf84689f7f03640544fbd812202a27ddc0c7066612c27dcc0e301893ede022839f01153ed677c812e9f670b9c30c4fb18ce216fa7d7c39906e93eb607e812e9db3013c76c4fab803200840454fa9802e007c0454f4f85f63bcc376800b1e9d3e9e09d82cd1aea3bbc08d4fa582723afa7d1c4371f393e861d18149086e11a2760c3a11d813cbe1098f2e8d2700e43494f9f811e029a155c59d05553e760a48e889f3700fc074808a84df09bc13c858c9f3303e47cbc41d1dd93e5607c82cf02293e4e1cd852b1bdd3e4628682e29f1f) (ReplayFast.packedGroup 6 0xbb23a9c5851d06227c6f986150ea64514176833f042e451e14d8db8a28b37cc8a285851d06227c3a983391a89451627d84f90c120d248a1c63d074e37227b8c1051ee137ce27c85850c2a15cc27d86091d06227c8a18753228a39dc16e81d70aba0e9c31e833d1be545167ab88871d7a05d449047538a6e13e446a84ff10920b142ca9065110e187449082b5063604443a951438c1218ec7a6c67b11b926667a68998989f0b341678c4ea2830e8c1fe45ed8af216042f644a5894a19b2855cdd51b5242aa696cc2b1a5a12f469141f7806207dc1bb513f897612e468f513da0c2186289dc5590ab6022a689cd2115be0f6c68951399a4e34641ed8ae49c3b102470e513780e201d423451358812112a2e1c5c320e138267048c30982b063460a83db183544ce2a5852ea2631a0431d444b80a6015c225512f9ea239da896c3251cfe35346bd512b88522eba7f0c0571fc144a63c586e70f1a1b646fe8595044a0ad418d861d038e3a0412482d322420b54284838d041e1fd2738cdf708b115a631281d11ce1159e20285670ada0c2c3c485691b3d449e6dd8da90a4544961cb8378a24718b46cf45b58c5e16d2841c6250c9e160c1db90829c87100c721508d81620f5a05ac0b504a941ce6ef81faa0c70c946dd42c58436078211bc2c5046e0c626cecb87031a2ae24fbc36307ad16d62da8d9c8eef025401946c58c9e418a170c62505c11af61988d808d732ad45bc818d17f916ee00381c887cb06dc3628e9e834719240d1426b8b5242320cfc19f08e9068e0ac83ab20e61bec39e826b0eed06761908159075606740d186fb0e7a1af2135c60308e9068e0d180bf0b760eac19082270c9213c436d834520e6356c730826b1cb6164410083e513ed06760ac83ab033a1ae46d986f70d7b11d43018d7a833f1d0435e819e9ab713c46ad4e258762166c71251218496035c1244689a1161976344865c8f030c8c3c04d5b8b2a356a88fce8d21ad447609f8dcf834e373c17b4781844e1e0288dccf903222b7a88bc5b9222d3a662278e98a23305cc1e751178646198a183c225064a0c1a839c22720e515ae2b58474a22b0fd471351138f1a39e2358c0f702621ac2888c3251b81443e36586f0a21b1e24885c5ad0cc54426306902ca04317742c6501d809e01348554ea9866219aa289d01d0a25368e1d58da28e8b06c419f45438e8a150a44dcd57113512461ac90a487e7124475490a520420fca883c39906f13bfe2d68eff1b9544161548d44a15f0aa4857504d8d9e4132881c027025d440604c8166a1ff19d425750fd87b62e8a87dceb5157143e6198866ca1ef2b940c68bae9b4716dc6d150f58c5a372a09ec5371d01046609e80f9023143b62cd90eca1e703dc34950958c2a42521afc38d06bd38de2d08e36a1e318b486f50a3865e428a855c62b21553a062ca8e80a007015c80150ef8b3617b276fc1390d251d861fa83d507a23b7c1d78fc50ec143b61fa85f0a1d7086c16d50e98636212a750c1891d4121d60ac88748b3f167c84343f9855235142c083f88f07414c32784970f05173e2d783e70b9d0c0e11383028adb1bdc6d9856ca1cf0f9c2e950e58b5a173a2b6c56d08e9438e2bf83d68ebf192411285930ebd395e786879e8acf376c3c886fd0e7e10146cf856708e9046672b8118a1c30f9c25f50df8b6e367a86bc5b921ad43762bb857f0bd914c62e28530a1b706c41a150d9849a09442c650d78b6e215286ac1b10691434e07f903c8a9b0fd42f943718a9a16f41b8852ea1a3126c867c3f509d93a1e1488e86a19b02c41d983d48513162414450318b4236bc818803286b70d6c6ff503186c60f3a6cac409217535a62e2852e9aa30ec424b900a8b3b008486643f98b360aa46b4859d055217b481883a501720fe43b88d5106911e0e6ca87829ad317b41548497017235146b4877104562e12847c497211d14d681d8534a19b01c409150cb8b4a3922864c07f05613c2e3c48db30c52229a24cc3b1092a12643058480846308c478550c786421d5a862c67905e12a2e5458dd88ea7071c740875305a9363e15a8225038e0c246c782d49d630c947864657864616e41138eb08b33166433e8656a18735843a75073875641ca860c4ab0cd942fe1518282a17b160412d50bb892e387285cc1f305d942de30b9061076a122285ac36306ad40968119025090142ce0b183b7091119762db865ca163084477950af8b3a096a856c32719e942ae2d98524a1530a6c19f50a782ca1d2a852c4971ad1428e114829b2069428607c8ef2a13f3584736509d82fe061404a81669eef08547bb4d439a86421c045509b9d6a05f284cc0ef212f085415850958c1213e433c82dc9f630cc47d85061858241827a4c4fd09fe374c7a48f3885c3010c02082e088df056473e846ea1270da469a509199b6334420d8b2ea11f02e40c04ffd8762125c7fe506b95ba06345d344118762125c7268dd3081e1044835858c8dff1bfc733508da0ae0f5a845c48d1b55422615b812105bd421e02280430a3542161d883d49d530ec4754440d825a1034087508381661862840c40120b933f62e68cfc9e1707d4785507f8c4a18fa83ec5a107a50d7e281835ea0f7182c31f507987221a4283bc60d0c7d41d62d08ea4a0e716ec3af507180aa015c29a506f811207ea6f8cdf107dd)))) (q (q (ReplayFast.packedGroup 6 0xc7618e829513c213544f2431d93ba0de44b3831d052a12d412c892709f613f44ed84e9071e0374462894b0e0205bc48788f31fd61a7c38f83ef07b624344ec8f65127d23161bc89672026054c1bc831d03010de60d88294863b0a541bc89e0852b096449389e11382109c46689dd132a11044ec804f070a23140b8817702f6252c4df896711e6050401b80d5052a3d8434d8df70d22115c25e89db063a26ba462c259124e265407e89c1119a268c4624995938223342c186130ae624fc22389951aee27ba4d1c613130b014c02b8446919b27044f08437127e265412c8927130a160c2b989a2918b01048468da691672334459848d1189270612c89271ea224fc4ca89c11ba605a44c249c1895627824d1c17507ad265612c892702ee26164b3890d84b2249c0c3818d12961c0448746d181fa369a0f5c13503d60bec36886f08eef03f47c7470180a2392236fc4fb09fa449214ac23d048e09144c288d51345096614a825886f3132c4f24295935e0444106820913463d0c4c2425984b226bc09d8295127e03dc3808115121a03dc02589db135e04ec01c84fb09fa1a8c35486af1b0e0dfc1c189d906f2109c094429584b2276c4d7813b0072014c4e08d4f0d523d5436f890f00921a343638295130a0b3c7ca8115129603d400881c905be425447942df89fe13f401f8776852b09644ed8f5513821b7c48781110c2a182416f81111e86268c02489af027600e427c84ff05c63d5c0f2899513c608f414a46df9a9e1aa402989af0276277c4c280431ee2252c07c86df0229277e6a786a913be268c12c89db1eaa270402989af027600e41678f95022a252c00280111ee21a3401f86c711e6090c0e449df935e04447a189851f2a252c4ef80ba9eab037c06e89a31eaa259a6a7c259121a353a6dcc21504e636e26a7c25913b627044d7813b007218246c3804f13b2353c1cc839b0c7d353e01c825913b627044d7813b1b0e013c6a789d893830dfc1c783831382277212cc259129603e44d78701063a3bca4e6c09101ae029a380c6df135d096612c89670b0615cc380816d07ad1c0612c816b12cd096612c80cf218509664d7831d04b21b7e16689be863b13e427d81fd042208344f189a30bce0e942ae4259a1d227348a187010dbe096418e833913c90c764c289a3137e090418e4259822213e427f8f431346451c0f282e3047a09644ca829304c2098c716890ea28f04448a45143935e1bbc09d82f69fa704ec1048fd2a1d30644861cd65121d425612389bea07309dc71650139d6a0624487490d93b6036406e88f3121a259a7f7c4cf08d13dae07b813102513d96220837c9eab0cf44f24f4d801a029a4e0c9c113b13d0e30a860905be3ab2486c5830ae63daa0f5c20303d5241e06780db1219240e48381870312240a4e8c6090c7618f40a6913a92cb27444b24f05827e0fac6c545f18af615cc2f880f100353ace27c84fb0c12450c31d4907926e064c4834e49808213fc27e809901fe00ca6d8c8a121d222226a7c4fb09fa0dda4ccc4291fdd25567aa891c85c3161430a8954815b0b8405686091b6124d674090c31e19235627c84ff11a924164ae824112c1212649a8905031a251a418c21703f517964ad895f05962582155c209041a25fa056c0ad05c2185430482dd0bca24bc15482ab109220c2155c2e10bca0aa42c28e83015a0aac30480ad0c2a0b7444445e58b0a3a0c30480ad0c2a0b742b9825710962224155c4f91142452c4cc40ad8c120aac31f8f57015a182484440ad85c21824155863d0c7e179427c84ff058a15647ab80431ede185416f811f01590aae6a782e10c1244c40218f6f0af613e42b984ff0c1215642ad82c50c6e0aac2f8808b167624ba6a7c0431ede0b843048df31a9e03c40a7913b226137ce304863f0bc618f26a7c2e10c1244c44ebc6810bce0d224e0c4fb09fa10e41bc498f88ee12ba056cda70ae613f478280ad1a9d25568098db4925f185427d84ff05de1dbc759475393822582170c4f909f618243a982e10a6e18ec33d903911ad0b8627c84ff05c20b244aa89b9125e3d9c0f2898e925f25544dc82e10592185427c892f05da0b8c4c7c98f05962722497c3291142207c4aa89b905c20b247b7861509f213fc27e89c9059a0b2c18d892f131e212c1718ebd05e202bc6f9495592aa0b824ccc31b130525561648f571e9a2126798892085c3185427c84fb0c1221244aa82e1043a37241d3863d06720bb48a3909485c33dbc30a82e10b0a13e42b984ff0c120b7478482c51b4e02bc12d49558ae6182472488889093185427d84ff0c123d9444482df05ba45340eb8955053607ec42482ec92ab161474188a1103e27247b786150ae613ec27f89a904b63d0c4aa830113ae0cbc0fd886505e2266407e80931b4d4536304861505ba1d4c27c84ff109642540f082ed04320cbc4d4829110c93d962b98f64a297235c0e3884aa293185430482dea11b160c2b9908c9edb036c88e4f4d8c2a0bbc759832f1e993dae0bc83ce9e9b085c6dc4df381fa00ca4efc61504ee09cc17648d58432078244fc9791ed62572443c98b0a06277a3b1c00b1ed91d4e6f987531e9a0d223a9c7530c121d8c8a48849867218ea3b1c5851d06227c27c88d50c2a13fc304829f0536078442482dd110e0c6c3b1514989f6185427f91459e8a) (q (ReplayFast.packedGroup 6 0x160412e4017808a157400b83fb007d01161988016807f01dc01f804500fa19b46cd85710afe3bd41eb84c907f9157633980168a57162c1e9451985223eb21fdcfb1002f355c00b881e80f71874734406d91be2b1a021c3ab1b32422a00bcd57002d0106621867d1481005e54d80170f7100d66ed87912215005e03b806d002e01ec01a82b107f600fc021855c806b0fec01a804100862c3461d8495859a30e21fdc06d102e0fec24a403580da205c24a803507f70a3c28c40358082010c52e8495006a1e741fd82270c4d0fee0368817006a1e74295880b0b220fec02080450cae1da42968503166e0b44668465787f612542dc90070f960c8c32f82cb0cad00d60e38035101519f61238c8e87f701b400b8077007e010c03d83fb051e0ac42aed0570ab9189e80387ca8abb01b440b84950b7200fc022852b101615742c887690ba60f8c2d483d287f701b440b849507f6146614890530f390fee0368817092a16e4341855d0ed20fec40586230086011484385190b1e40aa2aec4950f0a39e21fdc5911002174c1f387d280db19f40368a9b0f7215742e5804307f61a0437a406d8cfa189c2ae849504820914036803f00860c6c3e58329064e28c233ec6270aba00fc33e87710f2a090c52447958aba189c33e87710086314a3b8c03f00863842313cf1b0c4d1b2616582cd1629195e020804318960b445924627892a157419382230b72198c3c686db1cc21f4a2cfc2b50cad157601f80431e361dc43ce4495802e355c3d343478b7a44ca03cc57907a500d631186c8802f3a3401a80170f9500d600b8a9b0f721e5401a859f0f3a01e41a3849522521b2440544958d02205c3cd832522150d1e2cf879d15361ee419787950f3600d41a340798b3e1e7454d87b9065e1e543cd803500f20d1e311910910162044894906280f3167c3ce822515361ee424a861f065e1e6c31d863d0a6e157440b80790b5a11740d887e9068e18b4200828f0c4e202c2a3881109e638ba2aec59f0f3a1e6c2e583fb064a24d203cc07d00f218f423486c90ab91e5e3c6875121c9157631e863b15361ee403d807d0086202c2ae81c71a6a10d462f469f8c4a18ea296c5ad0ba114ae02180450f31125629587de87f7011440583fb102d0066025869e802f3a3424a8041007e006400b849f11fd12562d2803f008a0ec424a83d68a572a6c3d7852b0f2e3a343e1831b0a5a1f6c0e3879b00860cbc1928c4c9217012c710490989e237e2483c245187d23fe0b3818291ef064c5af48f597ca0b445fc48f197662a345ad479b9c26355c40f47998c463952371c36d08551b262d090868c4f3a0418d8a8a8b4f189415b86c48b3f0a6c829452d8c4e167a295c2290b4e3d7217ac05500a6185c17a428d80aa01442c5857f051909f67e382710a5600c40fd42539fd60f6c6f841f7809a01243718b6914ee07dc13e852d14421b242cd85a10cf20ddc5b18bad11d62dc4121879b0f32094c2818ba107822e52475c0e5212d1b262d481f68a5b09f40248f5914ed0dde10b839b0a56157213ecb83009a2da40248a7704e62dc413e81f7009a2da411e824116c6168433c427d809229dc0268b6904e62dc4130800300ba1b7475a8a2083ef012453b804d16d21b8c4a1894106ee020c0fb827d050216347c98ed51bdd07de0248a7706ee0204041804d16d21b8c4a181f70092391c53b41f783ee07ec6be809d01910dde0248a77009a2da437189430a5a0dda129c2530b9a2dc21bbc0c3005600a404d809d1afa41bc1bb452d809229dc0268b691286250470680c484a701345b4804914ee25044a186e30a5a172c0268b69009229dc139821501ca0ac45bb82531442012453b823d0006016402e86c9009a2da4371800712862504296823d04a22e0c5b182cb039114b61398f770a5a4042474c5cd072238a2471c215066e0bca470c20d1ed9129619884a491bf34041ed8cfe86bf184c1af8446901309641ac870b8b0615cc1e9435f872e27ba049c5830ae60f5a031c0d5019e018c47b88df012623846b2892681270354031890711ee0c7447f80cf11be36e447589c111ea147c1af80511ee2024a1afc25909f213ec02188090a0623a2049c0d500c6238c03180d5120e033c46f88f70126062c478409384ee3852031c90701ba032c031890d01260d7c4a6893f0316273a1afc25906b2160c2b9911880c7018c483831d0e01018e483892f074609640678eb5138224441a58907063a245c27f84f91bc2242401f80cb00a6052404582151216147c031870b06bd018e0db80631f19270627d84fd051524fe13b80c2863b0e9418e4907927e3ad448347639bd61a943b180a8937f3a4c7de49af8706361a4d1c2771eb1265e0729038932b03e4349496789f213ec6f9855c8da3014c36843ef871e0fbc6f484528527069c50f829292970e146ff493f81b603544764927830e238a489c04f009a265a487c13f1365243606e891291e743fc1fe48cd812602640c145e38bc60ff2462c2c91e611c7e226863e84b3096427e84f91f8a360c380c6090c7d1a7e09890f2863b13e427d831c86f30e145bf431d8bce372216fc1471d110a56029810505bd09664f088c512960964487831d052a134c7d18967031a24fa12cc69f127e014412c89271c920de234fc259124e0c743bb89e086f3252c1bc818712cd) (ReplayFast.packedGroup 6 0x13e42d1858c8c4f18543134de7896e30926eec1bb03bd37160988f968bc70e942f14dc1837214a402a850f0cf2277c86c4d55829e11a26a9c5c51aa523de0c488f68ee70214864469589e20ad4324862f0d2a3552392c44f1abe43d2215c4f30c5e113c200836d0ee61c942154daf897a2f626d6c0e5011536a65fe8cc1097a32f26d3c50f1e25366e029805505e51bfe0ac86ff1cd9085e02a8217011536666af910a9467089418548818c36187c44049079e4a241c1208247147d241e4838a328ccb02fc3324d939dce349a6c7c61b0a0d32ae12385038a0617d23dfc08301120ac23dbc7b7203a1efa542cb53031a2a12593c089010a11a2421cc4d19560b3c59345f59aae210a0dac2bb03c106ce0da81b31b1e2e7c23284e50be9363e0da81b3173e19026bbc20d1bfd2e6e1da8b9a9ad705b45fb4d558a723a026a7cb2d059e314269dc3a106a30d441b34d2381ee3d8a68ac03701ae361a680c137070a10a422b4cef9dca3efa331c4f90c461862330ce3f0e2911b638a86610cc61cfc2364ce98b463a92474c20f11d122a60a68fc091170c8c74a4855891a399a429c54720311c56445878f1b76370433185b90e2a33a488588528e2b22a438a885491171e3c6748cef22163704331885390a605644454cefa21637044554ce999d21e3c8858dc10cc6214c446888b9e36222a429c5b9223e3a3478d885299d31e3c37e8e7b0f1e198a61fc2f105ba19be109866e986702e482b8e44982b06b40d48b9e97f303ac1584be5820240f24f1c3f50d0606c405b911513c6119c232855b0be9273601d803d0c3a1422374c2d50dd2092a0e2c0d7040207144e649d1859a3bca00bc01713a11b4600b86d085c3005c1704b9f802e44ea5cdc01721052e6600b8fe09727005c89e45f5802e17d21f9c01707e50fe600b83f88a6b005c29a4b7f802e40c25b6c01720c12da600b902496b7005c85b4aef802e34ea208c01708212b2e00b9026958b005c8334a9b802e40ea28ac0170a29121600b8484951b005c7e54a8b802e36b252fc0171c7502ce00b80b294bb005c8014317802e0c5a52dc0171e7124ee00b893a943f005c7834a17802e3a8a4f7c0171d1d102e00b840a8543005c15049e5802e364a4f1c0171865203600b880c858f005c16349e1802e379a4efc0171b5d277600b8da693b7005c6b54033802e00ca045c0170115144e2dc851287cb09041f249d99492090c62945b58b6a36a487849cf9ace41ca4e0c017074637724d7ce01033206445b047b9809e1ee24b3c6471c851d8e06a876286f3013c1bc41eb840607aa2b3c62d0acd144e3168512929b0e944b343e583fe0f92403c31b100d01160988044927f03e47b1492781ca24fa475c27311d5245e0ff8fe4881b0b0c206490d8c4a422215cc625057123fe3128e4a91bf18947c5481f8c4a3c220fbc04b03ed205e253913490231894765480b829a19023c1c5a10f051d862cd8760900f18746c747df802e0e9c10e880c808b03dc08a400f96da1a6c0548003001e01123eccf851d8d1f0e3128f908f7303744d746218c42196233ecbab15c20634615467b8ff212343f045a58cf6208c79d85a48cf71ee43ef867d0cf61f0c1f385a50762009403a881b0b361f6233ec8070fbe19f43e1867b004a014c03a83b12016202c408841d06ce0f445c9816b031a301a408c7c30b4a1f82405c67b0762402c012807520be015c028805302de05ac577818d14b5201e3e1802500a201d440383671589201e33d80510fbe2b54258840900a629c402b8acb0cfa0d646a383d102de297c400c41d01ee04c477647e98c16111a33ec05100a619f23efc7c30faa169633d802500ea0ec42d287d986ce0f3a33ecb9f15a6015c60a805700a2014c3ec83db1a2a19f45cc47d980ae01440298b9f1a4619f60cc833b0cf91f0e3e1805500a60adc17847c38f721f0c33d80570042014c79d87bd0fd21a0440d83e70fb220046e590010f121e3c0d086f70d1643843ef84b10812111c81e817f02ca1f3472883251cad200602b80550c56204c2a385328fb3015c029844d0fb212c43f58ba10852342a3ecc05700a61f623f4cf3b0f721f0c01180730fd2206c2a983fb0be60aa40ef47e980a2014c1f38ba315ae02fc0cc87ab065e33ca3ecc409088d1f0e79d87d48f73355440247af88523fda33dc05100a612bc3dc87c30cf61fbc3e887af0fa61fa46e087891b66200453b81870c521f62400c05700a606343fdcb9b07b62e823f4c05100a61f8e0c8818f14ed1ebe02b805500a20cf419d8a9f05060c9c3d1467b8cf6015402987d50f5e1f7c3e9833b05e51f7e028805309761f6e56a818d17411f4e02b8051183a2a541ed8c168f9712dc60e47c3895e201c3fd87d70f5e12343f147b9895e015c02891390f0e1f523d7c05700a2344a3d3c6251e611e7612289cc8f37380c06380c507fa026c2e08fc886c30d2c1c083608f330e2401e80dd027e1a32343c037019a1a1a3cac0370f231a443b8c69b1fd51da686084ac8deb0bcc73982ee8cfb33a455e83db19dd19b606a8fbc8cbf00e401b8a168caf164c11182910491189e00b8611058e371216ec62505b9165e12a825b0376078a2a6c67f0a99157600b893b0c750fee2cb85531d4901f672d8e0f0c5101de01583b3219a3d2c1eb4045807a0e2471a403f8ae2))) (q (ReplayFast.packedGroup 6 0x2aec5384b89832e064c5c44bad86622eb25a4cf8f005a041c1988b4897af2b5c5ec819317452f0613b8d72975b359c37a4b49939e0bb259ecb1d1692173459e4ba1994a2c7420e8c9695e72bcc5d08a89031a2d5a5d0c189030e29ea55dc195157515462a8808a96b3125c82649f193e22b8a295c5790a551c2e6c182c687670f4401583b32009184e163817b0e150b1e2b98583079d06d60da8e2280f30c4c16380791b7d06d60da82da821f1854309810e944f02cc711449595d20b4424a499f8096289a4bfc99f12fe2d625aed02313512d665b8818717811ed63da8c411872082c6434b4b843a302a58dc13f1b1109762b9858504b92c0e2bb8e5c94fb15c485e4a6f94de29f257ec39906f52bee2d483d495f33eac6114ae9987632141678b1a91eb23d457c8afb05962bf2513c04f144d29f65ac8ae9026a2bea253c4a702cd299e2b890e28f6b31043da4a19807200ec01b8a18935300ac827499f97be061c5d6497f8b9a299a476c25904aa23b44cf89a9195625fa532cc131606301c5ae8dc5183523c653288f0821f043c4ee474d82de1d32533cbd7030e2e82478c8f114ce29f40cc8b4a98d301cc5b6474d91ea1d32624c187031e2f3a149c0db052529be09c8a6e94f329c42e68a789883083c103820d040a3122060c049011e00dc34880c10d360a4405347b5988208160fe87b504093106104821118812f9e12085f48d430824167811a8d0f0b3408d40c18d0e1a840604b6f80aa085404548f591ea0b341678be68e9b1d3457d82cb15f12d365b78bbf03322d32602cab11786064c5b94b6f832e064c5b749af935e2b0c602818d1721319606c80cd15ad24b6108892c98c300a4016816692df03744b74b59827604e40988b5898473ea40b34c0b80a236b2536c055011529965338a6d0322063c5324c09835a0ff25f4cbe91a520e1c6864be987220e0c68d4b07835a06c48a04b059fd62ac2579cbb7152e064c5b04aaf831a2aba575cad7031a2e8a537c13f02662baa070c05101c2022a4b7c0cf15ad175e4b78b0a8bab06ac0d7808a8abf175c2af85d49457164c3cf435795360d5a514cbd914523082303c349029e181a514c1871745289e0248a6e9443090c2814a0b9762063457349f1831a2eb24cac18d15e125ce0c68a2092df2bcc0c68a62925b0e4c6c447f59fba04ba3ccc6a50f31046e09d8ef1023519b63118d5c8b0f04e47d289950d52002479b41c592de07142c38a0d096a27c449680dd097a12ec4fd8a01073205340b887f502f6254c23488fd0c6e10e450489b70cda07dc09f8aef0d3525be4db81c50b0e28344f884bd13f6271c166896f12863b2431b80f5216228224b7c9c7059a04e4691818f031a061c35589d5122a254c37989971aea269a47cc18712a507160e289768b0f161c0e28a0d12ee27c44f384bb01ba013c1c18a01136e04fc31b8a090422362c3fac039006e24b40bd88fc8c2300e43fa4587838a25dc4f884bd13f507160e289f1096a161c22189fb096e28040b6817702f2254c49688fd138e03e406c809101521a6c3538f63136d161e30885870aea0f3a308c5870aea05e41e94443829e3f020e2c9c7038a25bc0b685750c9e1944082903302cd071650681c5067a110a303c1ad0115110e4d389b712a624b4166820d127e04ec77841c592de27c40d081c511f2183c22584430c220bb407e8123035a0b74109808a8887181c22184610c7d110e30783a70736110a4b7ca0d067623ee30882ee91f3183c0a3814f0889239e1c48fd68cbf0e241a58cee838b197c0e288e712ea247c7a8465f91ce25da0e2c8e711f205ec0e288e7067230ba0e2c65f11ce23e40b882eb184a28b45f78bf5176a2fec1c7804d028607141228bfe91f3379c61448e791ce0cec0bb8d2f096e34c2473c0fd02ea3c640bb833b11ce282c48f48e787c615d46fa465f807200f401b865f11ce23e447d81750eee0cec52c491f9e62189470048fb80720cec5a384371f0123e647c833b168123e60a3825905ce05d447c8c6514a5239e32f8037007a12d447d896f1452239c515817b1845239e07e803d04b200ec4548433207a1894473817b12e6247c5f448e78c4a00f412c80370076239c48f8a269453302c0bd8a2892df23ec07e865f007a25bc5828c0d1f1e30224b7c9771f1e25ba582c8fb028a00f412c84b5160a31a46f34b0581fa00f412c803b115210cc21b903d17d62bfe312891f85ae186247dc65f007a096401c891f160a2c245858fdd1f1d197e01c84b711f63184583865f007a00e457f4c61807a096401b814518c2239c5168c698f4e0b9c7f94c61828a0964173817b185225cc63248fb98c205d40a382e7007a096401b817714ae23ec632c7a71fe5318601b803918c20cec50e4c61867605e45a24aff879a2bfa102cc65040a083c1008c68840b31946308205190d31961018211041a3192635cc6b04023222622cbfb04062fba5d9c2cd05a231125a7c58d08fe41321b0cedd06c12bbe108907895030afc577466188061982536cb4f176606345404a6794da065c0c5819514cd29b64788189030e29b2700c4331f6523de6fc88f7030e29da6fccbb511ee2a526f8c13b0d25310e104820d188527665d5841d172d003e1c4800e8083010470889d89bdf298c57b819315e51bfe24686fe9bd31a0c1a145a38452) (q (ReplayFast.packedGroup 6 0x384425c8bfb16be305c6068c2d0852105c108873284db327c25c8bf4842f2d0c05b815107b236740c2864b1b420ce4136832b061a40a410b426d81fe440410bcefd048a23fa05bcb430f9636746d083d902de02dc10b85e31e420cfc439907704da09d4176426d87862ba4769826d092a32fc59f8c7d1a06107416682030235085e5a187cb078605bc6ce8da107b2054419c8aa1042e0e5c1bd8ee30b7a2ba42ef830f14e52ba64fd84b912ed085e10b8b0917f62fd45748c0c94e71f2c6d080b70bc605bc1e18efd0792367470d866d14e52a8608283292139085e25c821694e74274630881f11fe07941208aa116c606345f5464b945a12e452943d982a202e472f81850c962d0c6d0833901763d446fc83d91529192e05c818501fe192c5398d44968705442544a75864635ea539c22f02cd299e1ce83d690e703cc21882b120ee085417647978f2e442a0a8c1511c19200619288328a3707e417944998c4a3c3a0a8c1510962407a1ecca75097229ca0a8c151096242ec79f907a82a3057c7078151030a12c48118da1090a42ec30b8edb20f60e942f18de500fe048c16e81b903aa3b0453383d882a3388470783c3016e05bc1e484b11b4242ec30586171c4605447718edb0bc638c40f34495897231145fd8b0907cb10643434151a176182c28d8151074a18fa10bcb3f1a562e9468188011a1d054624c90bb0c2e388c0af833f20f6085c0a88f4105d614746ce8e3507ca125464a887287cb2d0c25c8beb17de23d41f24b4399862d0c682841b1f4d38d665f8b3f193e34ac5748d02842f04bc10b82f094e7063c0c88a729c43351411584b109093846612818f174924b60a1892c9c1f383434089d70c81383625887ca9a430c946904e0187063622690c32710a11f2e3e58d209b3b367466e4df9980633d425c8cf89beb44bc6964de79ea23602696c2b7218a419268ecd1d1a5936866d08d309a4334846144dc58376086472c4dad845600ca690cd21097a34aa241c4b10905347689f8c27096e30823e5cd1d0f96309268ec4b90976347239cc3ab0e72437a6d0cc2f097234ba5b3c55916cd36765ff84b919b12a5654a819916bd213e192884e971709641ac80b901251e6e073879a8bbf0eec2ef858c957b05644604a7594ea063c0c68abc94eb2e2c0c88a74947f036c06a8a3e998f083c1068cc69b070e9c1d185f28e170e7c38549e984b20e341c089e89abb07c41794d47892e3d22699cddb20191cde24687369a5303dc1c3890a92cf0ad44b34d1b89821a2c38a484f864e213a5b3c55316ce2e7a42ec32110b93436192889c99fb12344634cef9b8609ba1d7c3af07a909e613c8d72875f0ebc82f4b5798522ea40c68ade969b2d345ab8195032e29ea5abca8903322d5a5a6cac31722064c5e94a69969a29a2674c34b07020dba542c27d150a37e24a9c97712a6062448a4b5ba1662d6a61dcc3b12ed321e87b8c2e98d310246a34c4199f62eac0cc8ae0981f2db4177497f92fe2caa007c0d9001d01de058807684a70e0c1294bd9a0962ffa47bc2b7181d1986246866084fb054c47b41b38d0206ca10ec21d04f92b161d790b4955b155c5ec4795819a1e52479c0e711e5046601c811884a7036412948e981be23a2208c64f08212a2e3128ac494bb194452e4a7f8b162a2a4e9c9d312a2062c4ba4a69955a29a40ca8a7e987727540c589529873226c29c889898372fc45b5818d155100d61928034860b446c6144035806a0c123dac5cb0f69215e60d88569847188c2ab863a8cf719ec4024c1d92fa25140c6891a8f6b039c8a04205840a1ed260dc85b091a21624dfc0d9137d304e6938d33194d303e6348e3c96ef04fc0998b76980f33c467e8c908ae315c42bc828497d33cbc71e82ec965730b45fa85cd18392c8e10c8b4896272cac59182cb16252f660ec8ce8975f36842e94b718b22164c2fa4b49836a079a32bc1c30cad2c466178be1030e2eba586c02f06cd2be60208f5e865b19cc19690f895d310747d34aaf81a6037c55849f193e230b2537c0d701b23272532c209040630da505d0431d82406247fcbf5155e2dc2251c139027e2c92196cb0d065a05bc586832d02e203fc0a68123094622a4234870b87460f42251c4a3099e11941e883b30e161c7447f81668e9b17d429c88448c9b36746004495892a2ba21f4ca0b18610cb65868fa30ce619345a484b50946134c26784c708ca119c5ec80951d6a0cb44d481671f5e00b407a810d0216382c4cf8663208629bc40f870b016e411c77d8af903ca07f458883e917d225bc6ff43e9962229bc4cf8c0f16161d3453281150d52361c1f4886c865b19cc5a48bd91d6a2c342698fa3065a26ba5eccbd916912f7e263818497b3131c2698184971309fc7154b499692172c6b1914096a3033c06a8a1496930cc47098b511eb22d245868fa30ce626ba5a8cb49161a12ac23b818495d72bac6104b49961a05ac0b6844307a12c3658684d3098e2d2482a86731ea22bca5a4cb0d098e134c0bf4b0d8b96358c8a08e13164e2c343398f5916a22d245794b51964e44dc12f81790c76182c6a384aa961b2c342554b19826204ec5bc4b0d892e351c1e89085081e0e7c729490382f2411224ac49516320b2c58648499206212255dc5a904b52a0e099813f16f129c65388b51150606645e64a719712) (ReplayFast.packedGroup 6 0x16142b9825b09f20794490825d06be13641f1848b089a0cfc339831f015a1eec1ad8d9911090d6e12c803d09f221bc1ad887a822b09641ac8615022a184c7114115901213e427f81150172079208ac609022a2484865825906b2182400e83490c6e08142b9857b0bde1eec442825906b227cc492803d113e2c6c2c3430182e60c022f2c5850ae6095c12c835909f227144d28a031316221c5f345bb920a256a2c3c9b1133a17344dc435f827204fc491430184b225ec4fa89911262255c4dd82090f323e5200ec25906b21c0400e830106be25342c382c686bf1854042821b05ba416a180c7010e620c041af85878e622cd4495801c86bf2ca44b843018c121c0439886151c463d5c49090cb10f9007600e87311669007600e811984b20d64163401d8e02182431e87310b0a185400e8db5023225341d2821b05ba125c798835f0dbe0aac49b896d128e17944b4842910d10aae42488f310e9081e4888db91225046600e811584b20d64309401d9292046438086151c463d5c49085851b6a182431e8731022a355c19c801d12ca1d4c4bc894712aa0c0443341158e0218547118f571242243c398823d1ece21f408a891d12aa257c350895a822b27b412c803d00c624a44a7895d01f2045435486a50d96081c10489ac840f16ec346411993da1c0430a8e231eae24843988925040e04642c387b3055504664b6891d128e255408c4587924a161a00ec5850c2a36d4187801c82331ec408c49798316253a2c3c20713da0964494894f12ba161c20d89b312d73e547778fd284bb097412c84f912f125764c484bd130d23be12c84f911de260c51089c892930f1c0be48e580c6257406b88e4925709641ac85830ae605cc1e9492580c625ac06f895c8e631824341863c803b09644e18925003a2522155c92b04b200f46c38dff0e6225b44aa8e04840f2c3c15582071301243e590890f12d924460278049122127b612c8389071627b2495c92b1ed1255612c835912a92cde10d82dc92f3256c4b088e5195625e259ac701165337cc76d894c9643050c0a0895e961f0aac4ce4939809a012c49c4aed87263fa238dc3db0e352ba62ec902095bf04d409f8b6095b3193c6b849f993f231aa569c4af18d212c2439c87317b917762ec85dd0d9d2afe66f8cdb096e335a55ec147025e00b40838f169543168c7974a99807200f459b4a9396a2265451742698b7209a23e4d00f088d15e62bc87c88a0733846288ccf120e140a546c14302762ca2545c13b026a2bb250bc44900ae285a539ce370066073e0e78fe694d700e401e8b3494c3118c230808a8aa3012c0248a6a8a9f153c2a84a5797662c3c1658b20943f08ac20545c98a4e1722509c39d1811165e2d485968dc718bc371495184223622191cd5f1ba90c0e1918d3306051c6e1c1871a8e3f14dc38f477593c20d0232bc6230aaa38c21eac3f50b360f522d5c4310c8113d66988b47083a341a203c1e90b56226a1dbc6d90cad0ed627a84070ee90a361db83b5051a00ca2b3c2b50acd1a5e20086969283188c78845eb9a9a29d22bfcd4f196115de2bb857f0bd509b6305863a816f09b405b8c0290eb25440c3894090d321d44344a01811e098c3e549ff9b36303a4e7c33106820bb410a89ce93f3080c1068c66932b2d440668a9692eb08340688df092e733f445a4699807200dc50d430d810e0c3215cc2b91352289a2efc6990bbe065453b48739b5e2eda2d1c5a304523d1a3e5c20d0db91e766c98c2e8e67086c5a446bb984a062c67a4699832e177a32cc2450d321e72325c04f00922b32136c0b704d9177e55f8bcf03262e3218bc63d0c1a0bc2182cfcf00563f0a0eacc8d156e098c63640b7816e31245a940b78316061c5c640ab932a298204fc0ab013e02dc30485730cb2096425689ff13f2105c45840b7813e02ac25689ff12ea12e44fc40ab9e92027e6ab809f0e96027c18b84b1016e075466e8c291a560504182816f1ea2295c5d480d5034e1afc6f58feb01562b7c1228ca3031e265c67c43059d1a06147ac8b5715420c1224aca2d12e6284a1eccabf171a063460141d5813e0c5c74680b71162234445d862d1182054c42b8f0b1cfd027e258809f030202dc80f817f112e23447a88abd150a0c947ac832f179d027e1ec809f103e07544d48c61213a277c0908df520ca41fc7608a1e87b302dc04f830f09622ffc66c8cdd03aa22c420c8b2d01fe3d44880904a813f075463089a9017216a40c280ff02ce277c04f807707ae365c3118ec10c7d075624a83d90962408c0b184850166289c16e8f5103aa34b224ac0b707b212c418788b119ba33645ff849508320504596816f1ea2291c5c180d5034e42ec360907b1bee2a646808cd287b312c41ec815f15162a321ecc4b1090a08ac1ec81d31b2d125666788b119ba105c66c43d9817242947c3818487931a04732430f90fa210418d889683371aec0cd40b79aae02da186c07f07f909d61278b22842f084476c40b7842e02dc7a8817e82a3054456c4217816e060475a821684db2ed40ca8b5e842f02dc5a18a8482a32b4c25e8a92816f05441ec8b430f9602dc10b8f51030a2a841dd83c91e420cfc4398a0104de0c1210bc7cb1aca2d5a05bc0b7030a3d4405b8b430f9636746d083d902a2085c6fc864b1dfa091413685e91e7e3cf41bf839d072e))))) (q (q (q (ReplayFast.packedGroup 6 0x110c5d046ab9ea23cc433fc4330931149e2938ee08993119c5b980fb01ee19fc5e1446788ce2c746448c8f0ea62f0c49f86ab0de613223a9c16b1482119c58e8fff1562323c7f5869b0dde3224264c13b059a0d0426482f68b47095453e8b030b45119e64489ab01fa0d0478c81750b0e0bac5208ca118ce27e4026832f035a119c0638ab088cf050c0668747193a1d4c2338ca68ea7050c01b88c51b111d1e06680370f8e3faa398ce710d81156e0d8855a8cff05a458e45d59d863faa2bbc16b1481156e2a68bf68ab329bc0544553886a3de22a6c1a10691132617589f888ff13241ce84fc88cf0e2c1c28c9719360d3474e44658ff629da1fdc1a115d612f483543d582561f221e7c3cf07aa154c33f849b0ec10f3e1ea855307ea166c33f826507f6278c02980250042015424d911521a218d482182f1079e0afc15b857308fd0fee1ea85590ab6175424d867f07aa01c41fd90ed01d20fd45b3904487ab0f542a683fb8cfe0cdc86d43d58a9a19fc1fa857709360f542cd83cf09de119403980250046410c1fd824f0d3e077a232c54d07ea126c33f84ef08ce11944f047298832114a380c5c515651b7e1d390eb01151b46127817c8d9f2ae460086cb83122f2a362c49b09d511fe84e847f02fd1a8660a863a8d2f2cec12e4695912a20f418d88788d0f18945408e828ccb014c6a543df87be0d14889465d8d02189431d8e65160224342ac89e10c0d19666ab88b08adb0564201856c8983113c24684c08ca7126c2744621844a0ad418d86fe8c3313cc31786970ef5130639f868b0e523d4c26081871b9915e6340846108c61dd21e4c6250d020f2431d8463173d0f061178dac87730f041dc82e088bf05c4542445b88b6117c4f042878af20a1a30ac94311f225da309cfd1206d18260fc85708be30d0c4cb83488bd317a458845ef8c1a0bb220dccf519ce106c59845ab8b560d222f4ce2d190d179619386648533083414c82fa8bc71d8c3964017802e2b622efc01715d1177600b85dc8b77005c7d945a7802e2bfa24cc0170931163600b8b588b0f005c48f4585802e2d3a2c1c0170fe915ee00b8dc08ae7005c5f24525802e1f6227fc01721b113f600b879a89f7005c2d344f9802e2e4a26fc0170d89136600b86ce8953005c808426f802e09ba24fc0171d9d103600b8ff2878f005c78e435f802e24621adc0171df10c7600b8e848607005c77d42d9802e0b62180c0170efd040600b810085f3005c6c242e1802e1632163c0170c310aae1138e18852b19746d5425d802e3ed212cd10f1fa5095e00b85a710d9087e1548348815702ac584420b9ae6081e00b80e519dd08161b98a5e83cb183431e41198b720c0a08ac1530bbd043e30b8b5a81db02944ca4063826a018a024c0490f2902c601c88e6815b187434a40938ce62eb2031c20305f1007606b8658803701bc03a83fc802f3dbc031801d002e006c07883a309ca1a041fe401d803a005c031814f003603c41d184e50ae61884304855d0c7617c41fe4063802e006c078873100c5007600b801b0c12024c0a7801d067a157200ec01702ee13fc30a8e2309f205e475e81e512420b84049844d0036137c24580ad0c6e23b4477849f003902b600b8093029e006c26f80f10ae61824329863b0be24502049c0170036137c07880638c1218f42f18700803b005c0d084fb061e19cc05684c10e8e1e146ea88828037046400b81791011005e7b7801d0036005c03180ed02320074049814d00c618540bd80b105ba08644e088088163024c79880b081db03cc2f49140816324bc031409380c609641ac80b1012605fc14a892e8163018c00e8017016203cc1d18615067203b42318b6f05d903b600b8063003a18dc00d80b1078e3d0c12e89210ce6125c07984fb09fa441c59384ad040e26341ad820b140d02c612c8359058e09641ac85830ae60f4c031801b002e19cc19c80b1092e05cc4ee840d0952274a00dc683002f018c27c84ff0c2a005c16e8de10b0a3acc85788d4802f018c304863b063a09641ac861300c63ab4304863b063a005c12c8359058e09641ac85830ae60f4c0238300802f018c304863b063a046403186090c760c7475985730ca6007412c83590b063c8c1e98017003605240588173021d018e30a811500c6388c16e825906b213e427f8b8b211a047c0f0807313b9018e08a84f909fe03b408a825906b2024c031816f1ba600741a48637058e138c2b986210b0a095c2f28efd0b76018c08a825906b20b1c049801d211a1b441a4816f1ba6138c1d182aa80c7045427c84ff00c603b65c581e480c709641ac8609003a0d2431b8205022a1794031891d12be258420e868680c70d2408a85730c4209641ac8609003a18dc1028673015a0cfc18f89210bca0b1c271809301da00f427d84ff09fa018c1af908d02fe0a5410f81e900aa00cc6a380f5116636ec31585b3224e1e341c6875d0f6e149458d8f971245087e12c83590c12081410f89390f7a0d6e0318259007a13ec27e8d4714c212b488389b513d22c6a08ac01d04b20d642c286150ae613fc08a84d9078e096c1a4863706b60b7472c86811db50d6e00e83490c6e16142b98115078e096c26c83a309f213fc0f2825d06b605c4798849705550d6e1a486810c12432c08a83c711ca00741a4863704b20d64304820509fe) (q (ReplayFast.packedGroup 6 0x5e45a68bd7066e27e46f7801916320a1c028806301a601543e887a107d6098c0608a38850f02fc1f387a2812716940288053012605b41978b4c812701440298c87135e2bcc195829c80e701b40d8878706da1f52023c5c300a601cc049402380da0a1c17a80230b7e1f5c19383350f41008e17a82870b9601b402b805100a6018c5c88cf319da0e0c011844b1665008e01182c9050e01b4679805719da0e0c028806301a6014c5c882f50b960114354871107e1008e143806d19e6015c676838300a2018c069805518e6014c5c882f50b96011c011807308ca2ccc01c813107e21c6c38c820103fe37ac00c8c571fd6077c1278a4c88cb0a1c0368cf300ae33b41c1805100c6014c5c882f50b96112e06983f10e3237ac0c98feb17a605bc52642f5850e01b402b805100a6018c17a819921fa2e7217accf307b633b2143c2f500da0cc43eb805100c6015405f836d0f5a0cdc2e0828686db014402b8e3900c6014c575818d07b62e7217ac65b00da1e1c1e782f50fc10cd602a8051217d0a76010801f053901b6339806d0d0613a425742f59046015c1a388130c5620143ea868909d21fe213ec617130901b6036867700da09f417a836d066a1f021b6c05300a20db419883d886db0c842e387a085eb0cec6cd427d80da09f417a85c300ae01442258acd15aa0f9c33a873306da203a225c05100ae014c232818d03321f4c19d8a9e85eb170c02b80510fde1ff440b87e506da2b3405f85c70f4509f603685c31aae015c028880505ea3fdc13e83e71a161cdc31b87dd0ec21d4a17acd5700da0bd402b8d5700a6113422487ea85eb2014028805700a61194213827d07ce0cb43d78d0a84fb19c440d406d9aae01b43ea805700a2014c411846505ea09f402b80531a710bd63f08823100a139c84587eb0e7e112c17a871489cf208c6d1848b0b4909f63f583ab00ae01440298d79080a1e246d9847504fa064c2738ada80db355c03687f88a670db4409406d90461f5427487e100ae015424991350fd635e43c5872700da113431b86e30a66204a22fc17708bd13a624b85a480db015c0288d13004a01d42748ff7082e10640368aa306ce05d42d0908485eb0c7c17a476180aa014428f8aa707b631e23a9c05700a2345c57183db1a491cce3f388170fe116be2d790e68e13102432786628cdb168433646f38302434c0c240b38c4a02cc16346b78b520b841178a1e8d632274442831b108d1a5e30f90808ba316e489143df8b6e02fc1ef459d9ca242941ce80b91db63cf43c185968b0f3034563818d172915de2c38f508ab703540678a471eb22ada2a6c13f01b635da29ac20d0422174227cc98509f113265c7819315810d6e1ad8433206d08d634b8d2c8463375c0fc8d350b8a08c411a83730a6a2db40968e8a86c3143c69d85a681db0d8408b407182e22b82031cab500a629ec031807101da132453140ed80a629ec076817502de156c54b40ed942a00dc0318057159e00942bb80ed0b3a0e1c1c08ae715923b047e28aa50a0215322cec07100aa014c554820314f604d431c8d888aef01c4031805314f604d40b48a8901f604a435b86f31aea15da038c59d00e2298a2cec2c90b3915de0ca8019066e2b0a2adc187151101c61668ab880c701c403182c900a6015401282f10b3a1834531863b059e156c5528ec11591018e0388ad700ae2b3c1c1805300aa0bcc53d8aa9040604d431c806305e21bc415b87930aee361a2adcad700a601541798a7b00ae2b3c5548203026a18e401e855b00c61bc47f185778f722abc19b8a968ab700f402b8acf15ae0e0c0298a7b00aa0bc45548203026a007c012863915720b2c5528d8b11ee3194557824f142901c602b8acf00a629ec2148add00ea01c42138fef15c9153602a8aa903fe014c53d81350a9a298c2ce82c91efe1b1c2acc6ed05ed153616784c98d623daa233c203121501263d3817c8033156c2a68bf708ce2dcc00c8bc3180a06540718c93194e370c02481770666156434d86b309910cce70a8333201612ba2acc019178615345fb804902ea29040488558899300645e1855b0a9a2fdc2338c0501c62dcc0ca8c93191204d465380fb0252109c7dd40498a9a2fdc2338019180a2dcc5e181951926322407d8b1d009229047ac8c8f04fe0b344fc8ef280932c742a68bf708ce00645b98bc3191203ec64782cd03523bcc58e854d17ee119c00c8c0516e62f0c0ca8c931912323c69186a90d3a038c02881fd13f2310c1088061011609fc654823d1eea15243994019994e15345fb816b1482323c2338b7302d22c7400c8d651562023c0668c891d72348a00cc54d17ee06a43b08ca10ea605a400c8ba1073e06b40b58a4108ce2dcc58e81310aee326c64e83831ffe2ac402481fd14da27e200cc761194215345fb81ad035205ac520846716e605a458e8131099215dc64d81170d521a743848763193a29bc1c18feb1dd200645588c9703fa01447db47638a9a2fdc2338b7302d22c7409884c9022e1aa434e816b1482359458247618a9a2fdc2338b7302d22c740988753194a13242bb8c9b0832045c35186af1da113262a684c917ed15de2a68bf70ea613242bb47538a9a35aa2bbc54d17ee15dc652854d17ee3ffc5588169163a1d8420c8ca1086a1d4a3b0c54d17ee119c5b981310ba91d4e2a68bf70ab6) (ReplayFast.packedGroup 6 0x7ac6478387006e33a428e851f0a7a31bc7488f77019a2ae20f5c387006e035c1078e9081c3011c83e400d82221d6465a8b87009600e4600813f031e19346668ce3132e359400c8cd701b608347b58427171231bc2e0826111d233941d3821b05f607ac07086ed001a3adc52445c181323d640618bdf1ac515ee65a89cb040608341088c6f191e33947e6857a87f33de466a40fb826a012c104803b0386134c0b481751796292407d859b00e61a346378deb07f22be22cdc9cb01b2033466b859989fa2ae22b7cb4b0c9915ae0b68bca87b70f6c285cfff15710b16128850b058913961c2838b19aa0d3466844b381ba0e0c8208eb507b62ae21aec9bf1d7d0d2e1a5838106b9014e10c805289130e8c2728d5488e7135c27e445b8e5e1ca21b0c36120c9102e1d18ecc87f3085402941bb873e0fdc5c28da7043606ec1fc8aba87eb2cc457a819515e10f16098803900960e144cc42079c2a0f1410342d38ce612da111c09d0911068e5118a15031a28ba0cec321075605640d185ff0bee17e4300856a81530674054846b03621a141a4849b0d0a0fd40d884ef219e116c259419d85a622b4169815b0152088c0ce421fa20a0aa410f84110bd906766d5881d033a1cf2169cf1b0151088e245848d0b3223420cec59b0c8e234445683ab033a401c4258d5b10ca17042058232833b208411188a11cbe0674432422391120b4c45040a99aae088c05490071141088e6ab849d08e6056c432856f11a2355c278859511ba16c411188ad0087191c021456f9aae02a42b788a0893b355c42544739aae02a474688a0815302a41d6cd57111102a6054824b9aae2372054c24b075a127417f850102b622046d8884b056a089484f80a8875b092c0ad8d5711a20b4e310884a815308940e38591056a1d3c36a86e5139a3a0489082d5104214fc2a081130151092e6ab88dd1cbe355c278859110ca068c456415b9aae22da054c22506360ad40e385950c3a1a4434d815b0152092c36b86e70c220b4a054c3ad0151056e112831b056a071c2ca861d100e1ba40ad80a8875b0c6c04883ad0806089415a880706121bec37e8dfd0e7e352420e84728043008456884bb1521058611c81611b7d197675883251a65196e1f3862b1dfd189e84e849f02fd181e2c985ae8c07355c42845eb8bd6445a20fc61b1c2e107a2e1d05103010406080849f02f916fe8458f5b0b5d169650787148a67172c299459d80da12622c1c21305e511c6080812288df11bc301832508e1076e2ab81db1d4915e66ab88ae89d31894328832909d2243412e8d808adf1a0c25b455da25e1af2270ca3f17ea035c51644dd888212c225bc4b70eca39d40a3876d0652401c0d68e8d06821efc5b744b79cea1d9419482bf06260b7c25b84110c81136e0a483fc899705242c140b38996137427084db0ca5006e00d80b28a9f006c35b453380361672118c01b0461145600d86de89f3006c35044e980361a1a273c01b0cb912de00d85788793006c1e443c180360f0222dc01b08b5121600d8a7288cf006c2a744658036298215cc01b0571027e00d809e821f006c087444b8036289a03cc01b00f1112600d86068367006c0d9441180363052205c01b0c4d0ff600d89c087f3006c7cd43f780361f7a1f9c01b0ab90fc600d8b9e87c3006c5cd436d80360fca19ac01b07f10cae00d87828647006c5bf42f58036350a150c01b16d90a7600d8b68850f006c208427d80362b2a131c01b0a29097e00d83f683db006c24240c1803607b2049c01b14fd022e00d825e80fb006c52d4075803624ea037c01b13dd01b600d840a80af006c150405580362792029c01b1019014600d89e0808f006c4ef4033803600ca011c01b0115008625c84b7151d007e67a84bd19e1006e010801b003e01b440d401f808e007c316802307c6014c012828f00a1014e00d80211cbe28aa028c01b00aa01441978282804b16b45d7401b803e008400d81b1008e008c1f187d50f56435c19390f10f1a1b6c1a280251036014c7438e5b0f3e1fe40b2908e80a70084012881b0046007c3ea8047064e43c43c683450db60f8c3e682271d0e02fc730879f07c20a3c05c826314fa41c2012c02307ea006a010c49d0037006c023865b226e01bc011807507fa1a0400f84b10125007e6ab87eb0037006c89a801f1aae201402b805300361124226804700460f8c06088130cf60c8a00fc0530036008c02881b1050e321a00dc27d004206c4023865b003612bc00f80250c9e102427c401b804206c46ab880500360684023802307c601f213ec0210362355c402801b0342011c01183e300ae014c3f4807d889a018c03687aa80c713146ac8e78803700840d8801a8043008c037807500420ff478d859b0faa008c028868100c602fc3d589d70add008614e815300460f8c010801f050e133c250878704fa059c119807c853b008c0288053053a0a1c579429d808e196c78084ae850f138c26a86648127015c02980931a5d0306037805700ea0302131c5330fa9011e0238683008e1a0400d40c1868e0ff2023c0470f0e208a049d12b1a3101f63f087d50ff201f43d5401b8036008a039c13508cd01b61978334804701b401180730f0e206a039c04700da014402980730b4a024c643898f15e5024e036804700e6024c2d2805100c60154029816d02ee))) (q (ReplayFast.packedGroup 6 0x105c0998cd0807b2f0413f81070031006e06d816919c62f2c00d8cd1007a336c1c5800f170e04dc21380db008212d42668cdf082e114c1d0872d149237ac0484041979600f400d80db02ee0fcc182403d88c2036c0b48bcb0036334401e8427001e2e1c02581751492338c26983810b3632d407d8fbd026a314c34d869100a6083400c401b81b601ac00d84d319c5006e4e580db00d605dc66f81691c16338c0ba842f003600bc1a7903d090e18942d3863b07ee09540208efc803705d41cf81772086282c3118c23202a15cc06083b3003501ae0358ce288ab05a406d444382d22f2a1f9c0db001e2e1c0a98193032a2ae4666817701c6370c1998abe80d7003c5c380db139605a45e5806b096a0fcc1ce83f9832616621f9c0db02ee2afa035c0db02d22f2c1d08a49006e003c5c38cdb026e109c0258193032a2ae466683f300d6135c0488cd71d2e2f0434d80d904fe0064083869080d7036c1f980e302ee370c01b800f170e04dc0258457066e1cd41998a6f077a01aa1f9c9cb06fe0e3c2398cd68123024426b8fbf19ad0fbe0b58bca874305d406d438187160e0466d843519a90d2e6b2834a86eb3de46684355801e193206dc00f170e300406d834a8267336c0078b87084e10a41fc40db81b6336c0078b871802012c0b88cdf097205bc5248037031e19346668d65132e335c00c838f0265036e600800f170e0d2c1aa8cd119c6036c26389cb02de1c7424c86f286ab30040078b870886338c06d84cf19ae131c1c4803d180212d40078b87009606040c7864d199a265c00c81338a9a32d206dc00f170e30041ba8cb501b6335c1aa814d001e2e1c600813300960e8423488a907320e9c6688cd519ca18ec01e82110c4a12cc37943a19802036c66b80dd06aa0534671800f170e04cc025843508c2061c66a8bcb070605bc52486f3006e18946bb863b0ade323a06dc355029a338c0078b87180204cc4e583a308d210bc65a83ef029a0b2431285a707e6006462180db1b9d0d560a68c010742337c25d8cd708aa29240c086f31aca18941f9835488ab003c5c38c01088705bc1a543efa07a03fc1a543a19802003c5c3837582e20d2e0c38bca860b337c66d8cd1082e196213cc5c11801003e0078ce2820f080463740ed8cc6410a074c21b0eb1003e00780e909a610dc7c7802d020e273c25840b18162110c66840e9860a003c0a38f85139603a40768a49019a036406b8ab919ae323c701827909ae081c19b84870cd612ba076c0e9069603b466a434b801e051c75a8ff1157200bc069837481db03b4668800f196a0c140bc817517962cbc66d8cdf02863e62076c00f196a0c14074817902ea2f2c59780f919b6337c20c80ed191e2e043568735028e0f0c66b8abf01a62dec55c8ce507422d2a076cb2f00b201944ba8ab9119a3ee2074ccdb001e0d2c5248175001e05e466f8b2f08320c145e58b2f01f232d40a180e919aa013c1c28693041a08241de8c8f18a6334413a850101d903a61828bcb01f2003c0748cb50286051c75a84550c721a4c0fe821113b633921a5ccb519b6050c1828bcb001e051c1a58cd508823fc47a8802f165e3a7466b835d07b73de4848434b860a2f2c0488037196a336c1a583791fb10d2e1828bcb012232d40078147041a084427283bd191e3394137807519ad0c1665a800f028e0b7c7d18169084e110466d8a8d165e3354027838502d629247ff816d1572337c0668419060a03c430881fd0422008c1d28ce4860b336c66b8abf07b60fba137ccd12122197a007cc01001e0c1466d84b919be12d4137834b08ee1da422dc33109590d2e1378f5118022f2c0c4909b15710c167d183050eee426a182cfa30d9d003e22d8cd504de30042e08cb5027e11fc66d84550a7a3de41828eb51ea233448488cd714920d2c02e800e8a7b116c66a847f19b61154600826f0b8218e47a8834a88ff116c66a826f02923ebc017812e88b730044e5804f08b605247d18bcb08fe2cbc01c8cb50312062c7c78f85157233340168027020e0b1c49380190a9a23841c387591022339223fc26f1ea1116e1378f5119b60e14600804f0b820d2e59780391802336c0a0834b212237fc1deccb504120ef21a5cc0102821cc40d3426f9802170421384370882336c66a8141009e0e1429e8b2f007232d42fb8a490696153422d8c8f04de337a1dec57b18a509be5978cdb070a272c23f9091077e0f2c1de8cd704a62ae41378d7288ff05042f184528697336c1c2804f1802272c38b84b919be11fc1038ab9077e3fac66890910d361c1c1a5447f9802336c25c8cdf0e2e32d45978141139600641aa820d1a2a11fc6b286a921223afc5e545f78a7a10dc66d844119aa30042e085f709723ad466f8ab902e61b2a2fbcb2f19b60e146008141084e116c66f85f7079a42422fbcd6f01f205cc5e545c181aa033c87d8a488a7b10f44e5852589323cc2272c1451396080c108820918de339462987c30a4911561c784e506eb3a7466b4355957218e46008cb50032272c05281890c9a338c5e581051f1e336c22a8c6f140208f4020853d19aa3fc4220808506aa021c1ba435580620d5424c81de8a7b00dc106813f01b60e146c54455980206441758ccc84e309c43b7866f005a419481e41eb99a2381c0258ce519a210a409b838703d61c3c395845483d7) (q (ReplayFast.packedGroup 6 0x3c78f80911e5e036c6d84091867a0cdc01288e301de06a40118061011a05b47fc82f300820b8c33785491c61023617980ef169a09cc063406b80c206a419b802511c60bcc47d8ff9067a05a4091810301223e82030c3371b0200960a380ef004a419410c8023066e3b5c0308b7d066e009476b906500c219e40a380ef04321554011402580c200940d8833d001e023406c83371b6201ac6908325053e0a8c68680c1005a03f480b80b1021204b472684ac8183051c077828f17d2070409180b11f1e3fc469a889b1baa1e343ae8751018214dc32040c18a4614b40f4858f16e217bc17a406b9e622f4c65c8b33018203e41668ef31e5e080c6394061828e0154030881f20ca39dc2b4824f02ee038a030c29b004a0cf4007808d01b20cdc030806b0916036479880e880d72284444806b19720b347988b3280c308f403080fb00d6228207dc0d300c332e467d8bd302ee05e45998a4d127e0b3485086a90d3a0182078c4650c7903a614d8337067a060c12780d3018100960a38337004a0154082816b01d205b4071822b03723c9a074c16d05da0b04071c5a9008e299c722406b86422192012c33d066e009403582ec804b0cf4007808d01b203bc0d8814702d239dc1878db102d63ffc0a98125066e06841478b6f1e5e0dfc06d82a303f2038c8178d0d064a164c44d862b004a0f9c44640e39b62038c400805281c720b44158dd5064a066a06dca190c7234845998cb900a6315c8178ac30276082441280bd1b1103660a380ef066e37ec3a58e8d045a0afc16f82ed042a2dbc84c837103f5034e19283270c0503065998cb918ae25ac5e940b197c22d1c664896b18bd02461398b4c811b0cf43c3406980d218f2035c1e50c1a01a61fb863a80a7295c421404181720954619826b073a015201ec2731ae5006e01e8279001f00f40078b8700362ae4066819307de292200dcfff1d6a00f400d89cb1492060c06c80d719ae081c647403d807a01040298abf0e2e01a455c800f170e064c2b5405380d2003c326806b00d22ae40078b8700362cbc07b8131022e064c3548bcb0d3a3fac029406b807a336c00d8b2f212210641df8cde80d3010425a803d19b6272c034837f071e13f466b4069808200f40348cd500d6335c38b803d19b6003c5c3801b165e3ee475a808d149209bc1de80391fd23f62035c03d19b6003c5c384b50036272c75a84fd14920e741d2909103d501a6020803d001e2e1c0348c0106961c5a034c041096a272c0718eb51ffe3ee46e18a491d2e2f2c04d8069072e13f2034c041007a272c66b8abf00d21c041e582e080d300f40078b8700362cbc098909106b901060358cd5007a336c00d8b2f008201a4848800f170e0ef41e2406b8082003c5c3801b165e00f466d806b00d2424420c8cdf077e335c1c783cd149204c422b816d0e5a3fb45e5406b803600f4034909119b62cbc20c8cdf079a003c4e5849b092e05f47bc8d3d0c9a338c08084af013210ec52e84a680d3003c5c3801b165e03dc09881170d461abc7b54041807a336c0078b8700362cbc07b81310096109c2148cd50082045c35480691ee60dd2034c00f170e006c59780f70262010408b86ad0e6a00f466d806908b1010601e8cdb001e2e1c2148cd5084e006c1ed403d801a00f460085c1096a003c5c3801b165e04c401c804b0c9a061c0c78bcb199a265c00c806b1bfe00f4600800f170e061c5e5804119ae338c1c1838919aa154c668406b841a32d2029c16b149100f60d8800d801a003c5c3801b165e03dc098805300d600f478f816b15721754524403d80d6014c007803c80d7003c5c38bcb00d6061c600406b9796014c0078b8703263a5c55c4053801a01ac66b800f170e006c59780f70262012c04880b11796064c0ca8ab9199a0cdc13f8019196a27e406f8693022e046c1bf80530d5102c6048816b1492003c5c3801b165e03dc098800d0baa142a048c00d00d6335c007864d001e2e1c00d8b2f1802037413080f70262012c08b86a90d4a063c37086bf199a069c13b827f003231bc1008edf07d60a5a006c06b001e2e1c0488c010c9a061c0c78bcb19c633340588d63086a3354006800f170e30040c38bcb007b38ac326400d80fe300466b800f170e006c5978131007200f43dc86a90d6a003402240b1801e2e1c600864d030e386c5e54091829e01ac66b801b165e024466f841d19a20e7c67180b101b2037c0698a49191e2ae402b8f588163006c597809119be1074668839f1aaa109c0358cd7001e2e1c07b813100723f6c66a8383077a242a048c06b19ae003c5c3801b165e04c401c804b02da05e45e58a49032a03646718ccd1fb60cdc66a8019196a0e0c1068d8701621ad42138f6a80a70b240078b8700362cbc0988039009632d43ac80530032037c1068d871fc60e4466881bb19c901ae1d1806b1796003c5c389cb07f101ae020816b149201ac1d180f1029e008c0fe800f170e006c597813100723ffc55c8ce3019a3fac21a869b19aa1a9c76c804501d23392035c489008335941aa401b81b6110c06d801b19ae03c40078b8702a6064c0ca8ce31572333426b81771b860cca00dc04107c6006c06d817719c6134c0ba88a907a1010606d81770742336c1c78a4901b2337c1f18abf08aa2f2c7de869b1bee003c5c38cdb026e036c0d8865908ae) (ReplayFast.packedGroup 6 0x5d688180c4825b0adc89782f081030edc37d402f872a020c04083510c6207ea013c02f004e04b44ff414b8362052c0ba81770e1611a20cbc64f095e26da078c8a901e106560a683fc832729c453485cd0326065c543819514f1065e0cc819716a9064e5348a710b9a13240c943e188f60f82012cd570049110e6ab86b08877355c34a42579aae095a21acd5712e510be6ab8d0c885b355c400430f9aae0c3a20bcd571871104e6ab88568823355c3a643f99aae36c21fbcd571df90fce6ab8ea687e3355c46543ef9aae20821edcd570fed0f566ab87f287a3355c40a43cf9aae235a1e6cd5710390f2e6ab88588793355c44643c79aae21b21e2cd57119d0efe6ab88c0877b355c40143bb9aae224a1d9cd5710d50e966ab88948743355c45c43979aae22121c5cd5710f90e066ab88d086eb355c44b43719aae22ea1b0cd57114d0d766ab885a86af355c43243559aae22fa1a9cd5711410d3e6ab88da8697355c45e43479aae234a1a1cd5711550d066ab8862867b355c45643379aae2272199cd5711490c666ab88c8862f355c463430d9aae2362182cd5710310c0e6ab887685eb355c43c42e59aae20ba170cd5711050b7e6ab882885a3355c41e42c39aae20ea160cd5710690abe6ab8840855b355c41942a39aae2112150cd57108d0a7e6ab88c2853b355c43f42979aae226214acd5711690a266ab88388507355c44842799aae228a111c497013d03263b380c90812088a13bcd8d02f909ce160906c84e310dc26540f981f22c4a137c49b030109061378271147a09045184271848e091461e426f989a322c1218a4484d70d4c019425d82a6354211bc14904b904de11b81370631096e12d893484cb0f9c3cb425f89be31a40b182a084b7071c2ca861d044a0c6c15a86fb0df237f436c86e71a923764890807b05aa0e34106861084ab33046628419164908ee2988d6903ea2a6a11ac62d080208a630f8e2e843f0c9410ec1590acd0856249864f0762097c82c90d509fe0102100c2b7065e40b20ffc24f17f107f630b82c102160a720ebc5a9017206040c181a9001e06b40208eeb16060f5c1ce802303ae07647c441f3806601b41ab41eb89c6321a0f2c14d00a90756127821907762fe41e385e107863712005c00b1d8907060b68b5c837f40d444d41bb8bea02a441f41b3911e21c418d8836833713ec8974043891a0a542fc804283272f445e685cd177d063e2be828882a302240408b370045051e0b480f0826f08e4019413387e217ca098cd570ffd045e0c68aa48213172c18641078cce402c7ef4103858242e207eceb5050503ee114825b0aea168a07ccc4f188e0b4465740f182e2027a076cbab185619f40c7899719f5007e00f8c0281af037c06b8a50804300840a840e9827638a2068c46d0f121bdc38a873f08dd018e3408062818f17443c587790e4e064c2164063953a018c034821f018e152c2de90ee818f12dc27380a320363ec46ab860310be1e943d4886110ca20a42d9862b1a4244a46cf40a39aae2132031c681096e406c273826500d23ec46ab8349034206cc20884f90be617b432080e904da0f8c22680a31a8a36c4031830e81470d242f98261014605e40b683bf1aa23a5c257809705c60752051cd83089207f41a48d5521ba17cc0d682610146031c6c18449069243742f980d102d605d407682e305e23cd40ea40ed95a62f246288b2d12d632c2068c1ad01a2237c7be40d1830626a40768f7a8147109c243848102d23c7c0b58f351fb6154405180f101a228ea078caab01ae2842051c69901462c7c5ba8cb3195a04c469440a38d322a2c17d8d8b0dd61bb405186af1bd63dac0948ebb143501a67d8806881df03dc4e840e98c1a18ea071c0b901c5036e1b08e7681b30c942b640c18c1e153a058c1b11bd101860308340812f0954281408d84c61212035c6330ae501a634082ad055e01a403580f108ca183432083f107aa087469b406b811a01a434082ad055e02c404b91310c1a0bc4035880b04e22e647fa406b801e0aa41518681096e0abc03580b1011a025c898860d05e20ab406080d90de6125c63089a903f63ebc7fa40d9811a025c898860d05e21a0413680b105460ab41e784b702e612c485d8b5d18c23ebc1a381fa81830234151800f02fa3d643408af2812f02c400782af05520a8c3408069011a0f3c80d84b704ca0fc42f38635029a025c31384b1217634ec712409784ca030417882c1012e03642ef40978476025c2ee817c81b30b0416180468183152c13282e510620c0c018802d037e104c23c85de8163003c15782a3055a1a0404683cf013e190431e831720120fc46848f7502e202462588a84811b0f3c03482eb0d020abc154806b1e62406c6e884b70546355c007808d0b5612c43ce830f17fe15fc6288c6d1962156c0ff911c811b1a0415782a900d63cc480d8dd11f3a12c4058406ba0361a041328625079208d2034c68100c3003c1a1402591ae02a4464400f867a01a419e8337001e359c7d88ea90b02377c73585ee801f018401288e301de06a401183371e5a0bcc7fc833d001e06c4046816b02da1954035829b04e607cc7978db1061e310404886951dfa12347fd902e8123057c03e828d081e30d431e406b867a009419b8ff911c603bc0d4802300c201ac046816d0caa05ac1bf8f2d05e6)))) (q (q (ReplayFast.packedGroup 6 0x3c57981a302de05cc2eb80ed1a46046c25d89d907862baa000c6c71bd60b2c1238001014d017619c805f0672006c832800f00ba00f41758a65186e013404d8aa5132e268c03c817c8137062462f8bb91f46317404b8f311629025e09f808380720b3408d8d8908a2447203cc14504ed0176067805d13462a9202fcb65031a061c5528997177101765f680d51469016e51181871449001e09f803b05960bdc37686c703923a7c0038d89019e035402ccaa9134628e201fc23d007a0ce400d800f00b6265c02c803f16c22fb409a803b0596082417b86ed0d4a1b1c0e68e9f0a022fc402e8d230bad01764cb8339001e2a5c31c805d019a05bc517405d855200f419c800f1b120dfc02a814d184e01e41c28377183100fe02c805b132e0aa4153823d007a0ce400d8331001e04fc02e80ff20ca05bc81e9057007e2d440b8805f034e1afc3608deb0dde020c1658f8281072a947cf8a3480bf12d468e809f1ada0304223405d80b2016c4cb823d007a0ce400d800f027e0174165820905ee1bb436381c900223bcc2eb405d822e2d9202cc33900b6265c31c823d007a006c007906505d63cc4532805d027e01645528b15019e00e4166811b1b1244741bf845100aa052462e405985960bdc37686a50d8e016202ecbed17e22c2c47a82591d3d016e83282a7053608f401e83390036003c02d8af31eb2030c04d8f2680b73cc4175804f027e1b2453282f70dda1a943638059162a24fc5dc405983923a7c0088f63162d013e5858bb712d62fb201ec339007a290c0078bfd00b233244d18ab503122f1c7d183391982003c5fe804f00b200f45218997012a041455a8173019e331425c81a70d7e1d0c194816702de11ac12a848e807b0ce44de800f17fa0cc4052803d096a0164664805b1b52330425c8cc5040e2ad40c4898f178d016e7d1817d05ce26f40a28cc90f4e103201ec339001e00f402ccb7917fa1ae40c38997178d00f619c801b001e2ff406a804f034e1afc6f5803d048e312c11e80a5137a0ca402c805b1cca0c3a02dc339001e029413789971fd62ad202cc1490aee39dc187901704ee06142498c60809f26f40a084a3150615dc660403d9ebe029c5e3808f132e2ad2015c21903fd007e0bb8a9680130f0455d4005827e050c612400383ee032401e80031d2e0bac19f40038192000c13f8fb9007a0cfa001c0c904fe07dc00180270012171c0fc82e90056026409b8097064a0fba001c0c903f207c40fb827f04c200f475a8005000601740278f51003e00ac04c837d19322ce45278cbb0f963bcc06f823d05922fa200fc1f7001203240fc804f018a3ee4041807f06f63a245ea818b182d002606481f904fe013c675800906f60df40418f2a801303240fc804f04fe33ac55989d503ee0ba4140803d1d6a109c21f849906be0024015809d1f8e0a2c55080d68013339c02c844d03ee002402d8fb91f9e007c6e387a70835016606481f701d20bac17481151e62016421c8afd205a1d9a02cc1f7009e279c59c8cbb00b20d6c1634059809e3ad452780c900120014001805900be017477982cf18b23cbc171823d0a021444053870319fd04560fb80e91e6203240fb8cbf1d6a294c01e8c9f05d603a4002800300ba2cfc77982cf18b63cbc11e86dd04c238ac74b86bb17b503a631280c903ee013c17582e9022a03a43b381f91e662bf44fd8498822b18944f38d0f05f219fc81b40e9887227ec1af40c981d23a5c0268bef01d2013c63a81f71c5638543b38e471776032463c843918fa194c25e8da50fda05643e240e9809e013463a8eb5065e03a47dc802b013602740078571050a3bdc380828b07a503a60268bef065e31c4074804d1d6a28dc130800300ba36dc63186dd048a31b2074c18b1775037e5ea8cbb167225ac62c40d780b2016c6488cb71496315460382430531025e026804f113642ac3e7408b879e12740e383ac804b188c012407997fa309c4968c30803b137c257400d8362053c234808b029e003c0d881ad07460e641cf83a706fe0074006814b00c218cc03c809704c2035c75a899f096229ac0c98a7114d20fd408a80df198e03a45e240d7846e05d40c74097801a0e8c1cc839f074e022404b82f10a5d025e55e86f480f300340d881a1089a003c0a5801d074e0e8c1cf8079092e060a03cc0890956195c03c852b1a8a06d40f38907012e06ec1db830e811705ac0b6870a803b003400cc67300c100360d8833b07fa003400c83a704da3934255401983623552006c00d1f620cec0d8814f0cd211a4583839f05e100360a581ad07f60ff4194833b0362003c0a7800d003205e459384891aaa022c099839f04da120c25683f7017213d40d9401983620cec006800f00320ff40a584891aaa0dfc1d3839f1532035c65e8ccb178e290c10785cd0039035e00c80d7041a10ec166813b05fa1bb437886a51b0e00147b1443b80322bdc59e801d14390ff60b681b102d61c2c6aa43fb829e0cec28a869e87ef12b460943b787ee10ec2168d1a85e3240c77a41fb835206b4011419980fa39320a8c15120fd06460c2858d02f904e62f88d1d0f3a11dc0cc8a55184e347c25a863915ba0fec0c88cf71b5204e4688844108b504e6613813901ba0e0c0fd82eb18fd07ee01c82030f21066668e8173184e21cc0c48eb515b905de56e84bd15ad) (q (ReplayFast.packedGroup 6 0x1d40b7817118ee31ec51c8d1d04a500860038189019e0ce40108af7168e00f409f8331067200ac0d384b50972263c5a2402b8d821bbc17d4021800e062401e813f001e0ce400d800b05d618e4009814500422f840b78a590e8e190403a8d268043002c00fc1451f0a1492009c6510c9e25f44cd813f019e06241018959141a04140b38fa3012a27f44808083006e24cc7a88171088228144f584b91295001e197800f0672000454b891b002600ec01e800b05d62aa4101813f0c72086400d80070aee136c00b8a6315ae2b3c01c82cd1c01001e0078a97123600ec101813f0c72086456e809714c605140038a15006e007c07984310562008c0158ae70b960dfc567851f0a85007e56e8a970c722b5c00f838f1bfd001e0078a97123600ec31c821901d6001c0bd8023004213bc1bf81311bfd00ee549800712dd005e21c8ec9225e00b480b4013807a0ce40078a97027e002c000801b047a093c5498a1505d62aa41018013159e005c015c91b1ea210fc2924013807a0ce4000800b05d62aa4101824f142a003c549823d152e04fc00d8013002f298c1668f4e80270ce4000824f142a00dc0078a93047a00f454b813f123618e40058577028a0bac56e8aa9070a080c0228dff15ce01d400f400b8002086401e83390036003c56f802b047a0a6c153824f04a2093401f804b0026063400b820b00162a4c57981a307d200dc108803b037219bc07785d701fe013456783871b1501366be80a104d500ee108803700962b7c60d80ef0bae0114567804d00762b72026c14d1731011601b82170d1e1a6c7a640179236265c6f6400b807e004c0c68339001e00ac153829b0bd200041268251049e0aa411e803d15be006c198820b15262bcc0d180451836080c07785d7009a005c56e8acf040600dc0258385085201cc348800a808b06e43e1852906521612009c339001e00ac153829b0bd200fc0008251049e0aa411e803d15be086400d833112fa28bc105803715262bcc54b808f014e1a6c38286a70d66348c585804518620134613804f0252004c00b8c19070a0de41b782030a3a19bc5f840178b9203fc126825109b2005c8038166809f25f42138e330736149c60f84fe809b0e9c0f24045809608445778aed18420654613403f8672003c5b080010056093c51180d5128a094411e803d15be082c53d808f014e1a6c377803f03722dac10182fa807f0ce401e800f000200ac1288945054e0a6c2f4820b15e6093c511823d16c2035453d808f014e2b7c6f586bf034e12d41268331007e005c257403f801e0ce401e8adf16c20004015824f1446035411e8251128a082c53d808f014e1a6c37782fb0422080c5d8852916d500ae1978d73007a0ce401f804516d6080c026800f16c200ac51180d5006e2b7c53d8791007e0cbc000833900a22e8c2188bb1009e0e4c5d3404f80a22e8c10c8195009e39dc6ee4051928a0e441c48bb1172e036c6d3404f928a0864079843105622ec42ed83b9071a2e5a022c0010cf20ce419788530cdd00fe1978001007a0ce40078045007e0844027866f0cf20ca40c38051132e23ac2a28be280a33cbc31281b907d2321c5798c1d058a14a413d8584809f00f401f82030672003c60d8339007a00fc101832f0422320c4cd8001043203941588e6f0bb212a201fc339007a00040278dd105922c8c022832f0432063401f800f01960394079911d15e60144575404f808a012c197802b001e0ce401e8adf0002086400d80690ee61efc1588c0b019603cc077818d03462bcc57585d7006e013c0d38051897601c2027cadf0d821b0c5778fe307d2143c5644045865e00ac0078339007a2b7c6b9800f067225f4000803d008a013c108820318622fc40dc8f2f0cf2036c73b82d901c1013e0078339145e2a4c0228c21152e023c0258001009e30c4028838307123064608834d1d81014601b8fd4809f003c19c8c21145e2a5c5498037007a2bbc3b8404580020864079803f80d20ac201dc3931b1500ae197800100d200aa003c43103a9000601e83390036003c0038bed0596011416d8b0b007e00ec0328067000228bc1bf820906520bdc027811b1de61bb40b980f5002203dc3638c2b213a072c5b08419083a14040288c2718220c3c7c783511c3d01160078007067200f401d806500ce0004517906502de268c7988af280032fb4104801b059600042ac403ba0ca00f40078339000e2fb4104801b059600ec01f832f008a091c51789a30c722a5c02c8d89017a028a02cc13b15be3cc4585404580362fb416582e4800f00f402e82090672006c165813f007e0cc4007832f0652419417b83f90dda1a9402d806501ba0354067800700b22bcc0d18a7b02de01142eb4059932e38545144007827e082416582f70dd61b3418f828f05d6001c11f8059036e245c0f782691b22375202dc03d027e082419c801b05960bdc37686c70dd61b34378803b063e003c88e800100b60bac02f86391b0e0dfc03c8051177a06dc7bf81ef0a02147429d8e0900d23722028c329020a02540b98167076201447d18f9d08661202028c4b506620ce4007809f1a3a04ac0288ee280f3285452c8a39031206dc7bf8a2503de3e8c29d8521070a295202fc2e7132e268c024817d14b224040a2840c80b700f419c801b00be265c4d1805a80bf04fc17b86ed0d4a) (ReplayFast.packedGroup 6 0x12c19f408f85a612ba041cb7105461044160865b055d01e60d88f15092601e4047827d0052024c49e808303d5024e2498092811f124c047827d0052031407380938d0613b2047c083065e01a2041c27d005a40dc24980798d0613aa03ac0bb00d101ce7a8845e805700ac0b6810e80e318cc163406980d20f62035c1d3064500160028b7717f5019e258806700d31f8c54a406789620f62028cd81065e014201bc18102fe3ad454288f1095e041c32783e100d5000e33986330c6e019c7ce8fa3020a10e42198e1d063a059c84e8003012a1aac798819712ee23f44f38a09059204fc06a8037070e2542033c18115a605fc75a89530d55019617085390539001609f8135000a04ec4bb8b5f0aee2c22031c5af0791017e24e829106ad01761b9807c80b702e40c8405983d2148c29b863e80a30adc61f40178b96005a005c0690015013e031800a809b172c8a0404b8b961dca01fc335001500f6340800a805f429c01784b70d06104c3a5816d02d2028c07c82bf045a1df43b6402fa14e0cfc25b8683007e05846fd8651057e393c1898d41202e1dcc3df815d0b02162c2098123014603e401e876d0eca3d145b7812f005e07ca022c4af142d00fe3408060807b05740b98033200e024c2d083630ee6405c1e980750a2d00ee0b480f080730c94068402b83fa043a001c0030c950086102812e803f0db410a401b8d06006a00cc0130691005e2d48afb14260f5a005c017062e007c19b815900160f1414a84351cce006418f8017062e1cfc38a83310495006600c824b003e0cdc00583c5002e0c5c0ac83250041007e169824b00160f1400b8317003e1d2c0a980218cc20a52005c6830015007e1938e8d0681002e00b8317001611742528e6504960e5c00f830d09e618ac0108dbb0f1612dc14a8967066d008600584a5049612dc217401f80161294125845d003e0c7c25b863d2212213a00fc017062e002c1a183ab094a092c2db845d004217ec00f86c51c4e0f8c015803906d20f743898db308ea05643b283368073002c1a180210bf6117400f86c50f9200ae00b83170756002c09284411a6a0d0405f819f02b212dc19b402180160d0c00b8317094a092c86f878d068a0eac2db845d0042389c1f185e507ba424c1a040218016007e22e81ab035e119c3204017801613ec01080390942005c1a08165003d005e00584fb072e00e400b824b068616dc0b2833700561974150402b865e0a6c01580fa8073002c01084a1002e3542010cd950015007e1cb8337056a005c125825d0bd5005e7fe800b803e0d0400a824b069618b400581e900420ca400b402186960054125801f068218b400581e900421d2c00bc017066d008600f8341002a092c1a5862d064e00841e2800b03d2054c01c8337214e0c5c2028739068500e63c0828f0e89008600a824b003e0d041a5862d00420c5c8538337001607a400bc0170ef100861a58021089e0a52010c021072e11ac00a824b069600e410f83368073005412584b5003e0d04194874b0eca12b47ce90ac80430d2c202846b002a092c316800b03d2007c1a084e9064e0cdc06384350a25002e005824b002b0cc400c400b825a0e5c005801f06820d2c00a876d066d0056316864511160ad43c586970529002e09683970016000400f8341064e0d2c3b68337043a0c5c316859f08860ad473f878b0c8a0a54200890906560d1a005c76d066e0d2c316801f06820ad4896815702aa0c9c73f878b0b7219141e88305052a100430f8229076a13dc4c980150da63aac00589a1001e258a00fc34b065e007c1cb8e13049618b40108337064a00e401d830d21460a847208eb080770c941cb8dbb0f121bdc75882a1053603f407d40399c26092c0108337064a0d2c0f481f9061a16d41a1402b82d60cfa010c3150696384c125801f072e0c5c10f8e8d066d007e00f855d0495007e1a1820106960c342748337064a0cbc2da81e91dad006e86a80010161005e05f834280270004030401194ea0c2c11282de801739fc3c686db0b720ad4750912c800f2f6415e82cd015500065e0800100160bac10c803d0672006c0078639000e004c00884db05ce15dc7118017020a3e8c7649139007a0ce4010801a802f002c000821909b600f419c801b003e405c00b802d1f1e44e4010c3c7059a2d1a00fc001001e1b42008c03d001e0ce4008800b05d6006c31c8007002630bc005803d001e0bac19c8bf10406006c0108bb7003e0b34850402180160b9c194803d001e0004175833917e2080c61386390662008401c847702e600ac549817118622c2c1c986108073309c00d8c2b013e0f9421e852516150086005803d001e0bac19c8bf10406309c00d849b18560f9400fc01f161500460078339003600f4005800105d618e40038013066204fc0678189004200e408882cd0022020c4968203177a3204641810506520b9c01d909d093600aa01dc47708fa06142dd850d04e900ae63084ad102210f416340118672033c5ee803d0002002c175833918fe080c697801b059a044401c813f04320cc40078e771de6362488e82f700220dfc25a81390dd6137407986cd1a22008c0f7812b06d60c0a010c007007a003c19c801b00160bac31c8013005600845a0801f1a5d00ae0078339007a002c17580070422080c5de8b171902320c7a881450882))) (q (ReplayFast.packedGroup 6 0xc9401c83a500d60eec27d83b301a625048518ed5052e04f42164023863e00bc19280d300720e9403583bb0eb601640818027051a13ec0208dcb0f1a1d44011833f21520a3c216859300c5008e0208dcb0f1e1a2c14183b300720e94204864503420f241f384c3098a122c20a8d7f1cbe0664484844100460a5a015c12b0812193c230807100ae00aa02ccd5d0a360bcc7fc889b00b2118423181fb00ae0cfa035c31f084e023c02090f50f161c9c316802f064a034c18f864507660a0c6de84010c3e0494177851b0566417444d405380860f2201fc5ad06060b0c32e803e8083006c01940398072008402083c8807b02e4029803d04ce2aea020c01b008200ca021c3c71d620b02020c32502b2198413c8039804200e400d803307ce0eac1ef86031cbe00e415685930506006c01983e707560f7c01c86030b5a1a2402185bf00da18ac110828f063e06fa01cc01b00660eac2d6832502b200e48888e7d00da1e3423a85ff00121d7c144403f80420eea016c00d0c0e0b92011ce370c162b1200bc2f50cba0e92005c03907960aac17a4009803e122c05c900700ea002c0448085054a01046a28b0303b208bc0118123030a060c0b380090676005c01f40098172122c00580850112007c80382a50082076410980230246061400481830382086c77585830bde3cd431f40238b5202e45818b0d07ad002e05c848b001600b40358023030a03fc0c040238b5202e40d6800f00462c0c1b283d680d706a4035402d801600b405c801f0916165c0f1800f008201ae08e8184801702e424580bf001e06140058075003e048c04381090b5202e403540759cbe16a405c801f091606c482381811e6203fc82d8087010a006405f800100ea1354035c3af1866433403540bf8b5202e400f848b160600244fb859680ef16a405c9049030a06a40d6800f00463bac5818a66803f007c245804d017216a403b80250572060a012c569103e038c02685a90172011c1eb83510c4a0484020805505ae35142c482c6803f007c245856903da13ec0344015802a0092022c0150089017e00a805e806f005401b401d802a0072045c015011502f600a81468153005405440bb802a354204fc015013d02de00a83f8816b005480540b3802a0fba058c015079d02be00a83cc8157005425640a7802a12ba052c01502b5028e00a8356814300541aa409d802a0d4a04dc015069d026600a833c812b005424e4093802a0c6203cc0150759019e197833e806700cc033403b802a001404f4033802a1964027803307020efc192803b07160ad406c910c807700cc1df803b009e1644280803506ba06741b0403d825a3b5c02980011a8900d6832832f1cbe41a2019c04f006a001400a8035044600cc01e8e6500c20cbc03c403d806a0cec04780930cb100ce01a864f00760254312803d0b22196430d8491103e15a424c90651cee0ffc20781c3022201f40198509015e1d5439184250846122c22681810c7a3d4419d8d80812b14cc01e4093802a00d4033803b09e20e041b8838b0b5a08d201ac4fb012601e424b803480f3019c17f830f071601e404a8f0d218e209a04ac06700760ef412d82ae806b13ec03382ff01260c3c0278409065e009c081828d090e054c04a8035056a0e2a04ac0150701024e027809189f614ca03cc01505fe034c42e4069802a12c2033c02106e9014627d819b009634b201ec03d007d01360ee8e63155a0b6c2aa81210046015405a403b87e2005401d8381004219641ba804b09f60efc0ac8e7d0c520d82025c04f1cee047c4868005025e2504028403b802a013c01d802106ea0e042d6838b0cba397c157403b802a0d741c5802106ea0ad41c0803b077e05642f5403b8042013c00a835d07160dd415a8381023214cc187400d81460a44172400787ce0cca002c32d009a024c00284d1095900160068067009600040028007136e271c4d3897712861854106818d122a3ad47158d6511fa09840e282450525001e0068093009601341968067000a0004034800d057a23fc1068a850d0618cc31b849f13e2001c01d80950042059a01dcbd911fe2a140fb84e1092a0614122803b0752161a003c2bd11fe08345ec8a8502e605c42708495000e02ac1228f4e80d33ad40348181016618dc3da897e80d302640108167021a042c038404b80ce003405b804b00d1019e049800d1f3a132c61d8953065e1d9a026c079001a0cb4327804d00ce0064265809080cf013403c8d63001a0cb430980670c6e12c43da80b7000225fa033c0791ac6184c033800d009a2c42033c079065a12c2026c0791ac6058c0628f9d00f2358c006832d003218dc2588067009a27c400088ff165617343ed409784e6077a03cc07909a2024e0068018811f379c73b406f8c4618fa02dc5a900b501b6201848d0b49009631280248057193c173827100560cfa029c589045e08ac2ce404b9b6e0cfa010c74b0eca401c274876d1e5e12dc19482bf005e19441198dfb1d060c4411c8f3100a60084007816b04820b92017c651063e3a340179007057e37ec3a58e83062208e425b87650eda0086082804b012604ac03680210c61012e025800b067d00be04781a9214e13a4803874b02d60afc0078e8d063e0b4c3b2876d005e3a24797806f064e188c48381ba811f429c00d808e8127451419f404b9d12) (q (ReplayFast.packedGroup 6 0x22c003809300f200140508591080202b404d800d0dae1be428c82491e1a34fc051828f063e054c2e28609050d003600180790016025400280a10002027420080ad0136089405b850101160ad430e859101661c343738e8105aa01ec29b853f0a82184476a912101461b546b090c68017000c03c809d056a19240038093092e000430e80050142164428090a51ca2397c05c81d7014a0d641ca839d0146054c1b383211af600c437d86f91d5e37f434b85810a0a026c29b852e800f000c0548000800b000c010809d000a024c0008159014a02a400d803310aa1cf436d8007012a397c05185b1044e0c8401e4007800600140498021013a056405280010152006c01988550e7a37f439d87210e82376c003850100160c8401a80a28017000c0028093003600cc24680010c36100c010809d02b2140411e8a330566243473b906502220784210844d02a1001e00180050126006c019848d0002186c20180150b2200c401482bb08960b7408881c308421c7c6c740059e02054c00190a7013a3c5400085910a0202cc05784fb00f214cc05282b50c3e025405b808b044a201c18481130df61be46fe86d90dce141c124912100f614fc6f14001800602c40068683000a001c002800d0016000400180b10042195c04e8623001e18dc2318fe700aa015c10c8be901463604190843713aa19fa007c003004202740498159001a1a0c0058033051e02c4311863f0a6e029442a873d0ea2157c1f38098800b003434180330016003c0018021013a192405880a10096001401d80791282125c15a809b014a0fcc04984f30c5e187c2608604801b004c005c003004202c400680a5002e01e430f809d056a40fc04d85a11d4a14dc324800b0142186404c400b8042000c0058e5f002e01e4058800d014a188c7948095013a006401986210126125c12f4017a0ca0036001800b0162168432b800d00f2076c0fd8066801b000c0058e5f0162188c1648f2f1aa6026c0068e3d002e1a0c00c80050c79006600186830162188c22e863c802f000c0108e5f012a027405886230066005c26f80930c42029200bc0330006028405280030042027415a86490c3e10ac04c400d8016000c05885570c4600343418643000a1902006c003016200842ab80a50c46073c72f82c91c6e027404a831b056a089401986ff0126125c1d8807d0169002e00180b10042168432b809d0c46028c00581fb155a155c0ed8321012a02dc7f3807901021d5a005c003016200842d0862300321a0c005804d1a8a02e419585890b0208ac117805b0202170c798903d08e201fc0228301015601ca005c003012a164c02f80190d0600cc19f831f014616c4010809d016602bc0058079016e3c345f98c850df606943a885d30a6a3c12005c003012a164c02f8051014a024c2df80988013009403b40078c4613ec24b85331c6e097a001c007001600e400183a1000a0104011910b0f1e1a2c2bc844f0021001e0058039000e0b442c98003008212d405583a107b60f54002802322161e2c393878d0ea215e402083eb07da18b42d6844f1b7a32fc09385351b15001e001803900160e840208009000e010401c87250af1002e00180050082008c2d6800d0015004625a84c5097e0684245809e801b12d424b80091ca2027c1f181a11d35002e00180050082008c88587890dee1e343a884b50b5a01a40058537214e42ec05d8617017a388c02985cf0ac2164c01f82ad051208d4172400b808212d40018069000a41ec85d40038042008c005800d0f2e14dc001400d8016009c020802322161e2437b84b5007215942b185910b26004400b800d0a66188c2fa401785a20ccc72f83df079500462c985910aca189400682d1009a0a7a006cf011e06137a005c0270082008c88587890dee00e41f183e70666394402182c904ad000e01380410046442c3c486f70f1a1d4401c85ad0006366474d844d034218fc0378625001608f42c9865d002e010c3cb802d00ca3c040b1815f0475002e31f862520f6009c020802322161e2437b84b50072003416880a71cbe02e4222800b02a60122006c041096a125c70e85330019000e01380410046442c3c486f7096a00e4245800900060b447808e1d02c6054c0af800d0c4a098c26f8083056608ec008400d80720b44780815f02a6058c01380410046442c3c486f7096a0b9415a80110476020c311806f20ea02347d180968007002424580270046442c3c486f70f1a1d4401c85ad0b2619742e987970006005c0068f0102c6054c0af823b146601941598708800716b4020910b0f1a1d442c985d30f1e1a2c3c486f7096a189440f869f0c7e113426281a1000600dc0a983071466091415984df1c460074880816f0929009e020802322161e3436d84b500720e94013860307923a1c04882ac804f009c2c98e5f0559009e01c83a5004e1c2402080230792099429b8f0120ea19b41b181bd00f9009e020802322161e343a882970b22009c20b85cf0791009e01c83a50082008c2e283c904ca14dc298852f1e0207d402e4023863e00bc19280d300d60eec031875b0e1a00e41d280610046016415985fd00561c241768027080e0a5a031c5ad0ed61e2c6ea889b21463b542a38b710461008e18f8061005e00e419283a501a601ac1dd870d0eb601640158027113618ac0114027805e) (ReplayFast.packedGroup 2 0x278003000214042c880050142001c00d881f014a00cc200861b089e243473b90651bea04440e181d1003e002405c85a9083e011c74c83590e420f4c3a483e308160042003c003000e024c8538003014a000c04e800b012a089405b80010a02))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok23134 : (runProg 6 (evenMask 217) (s23134,get4 s23134 0) p23134).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H1_R1.H3 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
  have Z150 := (m.upC 3 0 [1, 19] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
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
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z207 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z213 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z214 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z218 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z219 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z257 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z262 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z268 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z269 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z274 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z289 := (m.upC 6 0 [7, 14, 22] (by decide))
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
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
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
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z611 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z613 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z633 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z634 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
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
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z711 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z717 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z731 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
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
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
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
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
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
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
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
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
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
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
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
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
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
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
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
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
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
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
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
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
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
  have Z2483 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2496 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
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
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
  have Z2722 := (m.upC 52 0 [53, 48] (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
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
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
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
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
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
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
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
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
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
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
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
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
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
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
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
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3910 := (m.poolC true [25] [1, 2] 0 1 (by decide))
  have Z3967 := (m.poolC true [61] [1, 2] 1 0 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4167 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4175 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4184 := (m.poolC true [21, 61] [2] 0 1 (by decide))
  have Z4212 := (m.poolC true [22, 38] [2] 0 1 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4245 := (m.poolC true [22, 61] [1] 0 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4247 := (m.poolC true [22, 61] [2] 0 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [2] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [2] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 61] [2] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4311 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4395 := (m.poolC true [28, 47] [2] 0 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [2] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4419 := (m.poolC true [28, 62] [2] 0 0 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [2] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [2] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 61] [2] 0 1 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4623 := (m.poolC true [44, 47] [2] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4641 := (m.poolC true [44, 61] [1] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 61] [2] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4665 := (m.poolC true [47, 61] [1] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 61] [2] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4713 := (m.poolC true [55, 61] [1] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [2] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4729 := (m.poolC true [61, 62] [1] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [2] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z5057 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5972 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6012 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [5, 45] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6028 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6092 := (m.poolC false [6, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 29] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6292 := (m.poolC false [12, 63] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6313 := (m.poolC false [15, 30] [48] 0 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 45] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6413 := (m.poolC false [18, 30] [48] 0 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6457 := (m.poolC false [23, 30] [48] 0 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6522 := (m.poolC false [27, 46] [48] 1 0 (by decide))
  have Z6524 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6560 := (m.poolC false [29, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6590 := (m.poolC false [30, 46] [48] 1 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6664 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6680 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6692 := (m.poolC false [45, 46] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6717 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [5, 10, 29] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [6, 18, 46] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [6, 30, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 29, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 29, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 29, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 63] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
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
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 29, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h15 h47 h62 h64 h78 h91 h92 h94 h96 h102 h103 h106 h124
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u79 := (R u15 Z705 15)
  have u27 := (R u91 Z1341 91)
  have u32 := (R u96 Z1606 96)
  have u38 := (R u102 Z1924 102)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u124 (R u121 (R u91 Z3029 91) 121) 124)
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s23134 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4666 u62 62),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u4 Z976 4),(R Z6692 u47 47),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u57 Z2086 57),(R (R Z7452 u64 64) u94 94),(R u57 Z2086 57),(R u57 Z2086 57)⟩,(R u57 Z2927 57)⟩,⟨⟨(R u68 Z169 68),Z5407,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1174,Z6923,Z1174,Z1174⟩,⟨Z2342,(R (R Z7631 u47 47) u64 64),Z2342,Z2342⟩,(R u124 (R u96 Z3308 96) 124)⟩,⟨⟨(R u65 Z421 65),(R Z6028 u64 64),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1450,Z7075,Z1450,Z1450⟩,⟨Z2560,(R Z7805 u47 47),Z2560,Z2560⟩,Z3601⟩,⟨⟨(R (R u78 Z702 78) u94 94),(R Z6358 u92 92),(R (R u78 Z702 78) u94 94),(R (R u78 Z702 78) u94 94)⟩,⟨(R u4 Z1822 4),(R Z7252 u94 94),(R u4 Z1822 4),(R u4 Z1822 4)⟩,(R u117 Z2745 117),Z3868⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z4731 u62 62),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1023,(R Z6761 u47 47),Z1023,Z1023⟩,⟨Z2159,(R Z7478 u64 64),Z2159,Z2159⟩,(R u124 (R u121 Z2973 121) 124)⟩,⟨⟨(R u65 Z219 65),(R Z5586 u62 62),(R u65 Z219 65),(R u65 Z219 65)⟩,⟨(R u96 Z1216 96),(R Z6956 u47 47),(R u96 Z1216 96),(R u96 Z1216 96)⟩,⟨Z2428,(R Z7681 u64 64),Z2428,Z2428⟩,Z3382⟩,⟨⟨(R u78 Z478 78),Z6114,(R u78 Z478 78),(R u78 Z478 78)⟩,⟨(R u15 Z1567 15),(R Z7119 u92 92),(R u15 Z1567 15),(R u15 Z1567 15)⟩,⟨Z2634,(R Z7837 u47 47),Z2634,Z2634⟩,Z3710⟩,⟨⟨Z758,Z6457,Z758,Z758⟩,⟨(R u68 Z1860 68),(R Z7280 u47 47),(R u68 Z1860 68),(R u68 Z1860 68)⟩,(R u117 (R u102 Z2785 102) 117),(R Z4212 u103 103)⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R Z5176 u62 62),(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨Z1087,(R Z6828 u64 64),Z1087,Z1087⟩,⟨Z2233,Z7510,Z2233,Z2233⟩,(R u124 (R (R Z3103 u92 92) u123 123) 124)⟩,⟨⟨Z304,(R Z5821 u62 62),Z304,Z304⟩,⟨(R u121 (R u91 Z1276 91) 121),Z7007,(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨(R (R Z2477 u47 47) u64 64),(R (R Z7726 u64 64) u92 92),(R (R Z2477 u47 47) u64 64),(R (R Z2477 u47 47) u64 64)⟩,Z3471⟩,⟨⟨(R u4 Z564 4),(R Z6222 u47 47),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R u96 (R (R Z1654 u92 92) u94 94) 96),(R Z7166 u64 64),(R u96 (R (R Z1654 u92 92) u94 94) 96),(R u96 (R (R Z1654 u92 92) u94 94) 96)⟩,Z2679,Z3741⟩,⟨⟨Z859,(R Z6546 u94 94),Z859,Z859⟩,⟨(R u102 Z1962 102),(R Z7340 u47 47),(R u102 Z1962 102),(R u102 Z1962 102)⟩,(R u117 Z2836 117),(R Z4380 u103 103)⟩⟩,⟨⟨⟨(R u4 Z150 4),(R Z5305 u62 62),(R u4 Z150 4),(R u4 Z150 4)⟩,⟨Z1129,(R Z6898 u47 47),Z1129,Z1129⟩,⟨(R u124 Z2276 124),(R Z7567 u92 92),(R u124 Z2276 124),(R u124 Z2276 124)⟩,(R (R Z3234 u47 47) u64 64)⟩,⟨⟨(R u68 Z361 68),Z5962,(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R Z1339 u94 94),(R Z7033 u64 64),(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨Z2496,(R (R Z7766 u47 47) u94 94),Z2496,Z2496⟩,Z3548⟩,⟨⟨(R u78 Z633 78),(R Z6310 u94 94),(R u78 Z633 78),(R u78 Z633 78)⟩,⟨Z1736,(R Z7201 u64 64),Z1736,Z1736⟩,(R u53 Z2722 53),Z3803⟩,⟨⟨Z913,(R Z6618 u47 47),Z913,Z913⟩,⟨(R Z2002 u47 47),(R (R Z7396 u47 47) u64 64),(R Z2002 u47 47),(R Z2002 u47 47)⟩,Z2901,(R (R Z4584 u62 62) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z4674,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u4 Z984 4),(R Z6704 u47 47),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u121 Z2121 121),Z7463,(R u121 Z2121 121),(R u121 Z2121 121)⟩,(R u121 Z2932 121)⟩,⟨⟨(R u68 Z173 68),(R Z5417 u62 62),(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1179,(R Z6931 u64 64),Z1179,Z1179⟩,⟨Z2347,(R (R Z7642 u64 64) u92 92),Z2347,Z2347⟩,Z3331⟩,⟨⟨(R u65 Z428 65),Z6046,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1472,(R Z7079 u47 47),Z1472,Z1472⟩,⟨Z2585,(R Z7817 u64 64),Z2585,Z2585⟩,Z3637⟩,⟨⟨(R u15 Z707 15),Z6382,(R u15 Z707 15),(R u15 Z707 15)⟩,⟨(R u4 Z1831 4),Z7259,(R u4 Z1831 4),(R u4 Z1831 4)⟩,(R u117 Z2750 117),Z3882⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z5071 u62 62),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u117 Z1053 117),Z6785,(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z2198,(R Z7483 u47 47),Z2198,Z2198⟩,(R u121 Z2981 121)⟩,⟨⟨(R (R Z250 u14 14) u38 38),(R (R Z5745 u62 62) u103 103),(R (R Z250 u14 14) u38 38),(R (R Z250 u14 14) u38 38)⟩,⟨(R u96 Z1223 96),(R Z6970 u64 64),(R u96 Z1223 96),(R u96 Z1223 96)⟩,⟨(R Z2448 u103 103),(R Z7687 u64 64),(R Z2448 u103 103),(R Z2448 u103 103)⟩,Z3417⟩,⟨⟨(R Z517 u27 27),Z6146,(R Z517 u27 27),(R Z517 u27 27)⟩,⟨(R u96 (R u91 Z1580 91) 96),(R Z7132 u94 94),(R u96 (R u91 Z1580 91) 96),(R u96 (R u91 Z1580 91) 96)⟩,⟨Z2646,(R Z7842 u64 64),Z2646,Z2646⟩,Z3722⟩,⟨⟨(R u96 (R u78 Z796 78) 96),Z6486,(R u96 (R u78 Z796 78) 96),(R u96 (R u78 Z796 78) 96)⟩,⟨Z1871,(R Z7287 u47 47),Z1871,Z1871⟩,(R u117 (R u102 Z2789 102) 117),(R Z4247 u62 62)⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z5189,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1098,(R (R Z6847 u64 64) u94 94),Z1098,Z1098⟩,⟨(R Z2240 u123 123),(R Z7520 u92 92),(R Z2240 u123 123),(R Z2240 u123 123)⟩,(R u57 (R u53 Z3123 53) 57)⟩,⟨⟨(R (R Z333 u79 79) u103 103),(R Z5837 u62 62),(R (R Z333 u79 79) u103 103),(R (R Z333 u79 79) u103 103)⟩,⟨Z1288,(R Z7015 u64 64),Z1288,Z1288⟩,⟨Z2482,(R (R (R Z7731 u47 47) u64 64) u92 92),Z2482,Z2482⟩,Z3491⟩,⟨⟨(R u68 Z581 68),(R Z6254 u94 94),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R u96 (R (R Z1658 u92 92) u94 94) 96),(R Z7172 u64 64),(R u96 (R (R Z1658 u92 92) u94 94) 96),(R u96 (R (R Z1658 u92 92) u94 94) 96)⟩,Z2695,Z3760⟩,⟨⟨Z885,(R Z6562 u94 94),Z885,Z885⟩,⟨(R u102 Z1966 102),(R (R Z7359 u47 47) u94 94),(R u102 Z1966 102),(R u102 Z1966 102)⟩,(R Z2857 u103 103),Z4400⟩⟩,⟨⟨⟨(R u4 Z157 4),Z5331,(R u4 Z157 4),(R u4 Z157 4)⟩,⟨Z1153,Z6905,Z1153,Z1153⟩,⟨(R Z2290 u106 106),(R Z7586 u92 92),(R Z2290 u106 106),(R Z2290 u106 106)⟩,(R Z3258 u123 123)⟩,⟨⟨(R u68 Z371 68),Z5974,(R u68 Z371 68),(R u68 Z371 68)⟩,⟨(R u91 Z1381 91),Z7038,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2502,Z7778,Z2502,Z2502⟩,Z3568⟩,⟨⟨(R u78 Z679 78),Z6322,(R u78 Z679 78),(R u78 Z679 78)⟩,⟨Z1765,(R Z7224 u47 47),Z1765,Z1765⟩,(R u53 Z2729 53),Z3826⟩,⟨⟨Z917,Z6646,Z917,Z917⟩,⟨Z2040,Z7407,Z2040,Z2040⟩,Z2905,(R Z4614 u62 62)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4702 u62 62),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u4 Z990 4),(R Z6721 u94 94),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u121 Z2128 121),(R Z7467 u64 64),(R u121 Z2128 121),(R u121 Z2128 121)⟩,(R u121 Z2941 121)⟩,⟨⟨(R u1 Z180 1),(R (R Z5549 u62 62) u106 106),(R u1 Z180 1),(R u1 Z180 1)⟩,⟨Z1186,Z6941,Z1186,Z1186⟩,⟨(R u102 Z2376 102),(R Z7657 u47 47),(R u102 Z2376 102),(R u102 Z2376 102)⟩,Z3353⟩,⟨⟨Z440,Z6074,Z440,Z440⟩,⟨(R Z1495 u94 94),Z7087,(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨Z2606,(R Z7826 u64 64),Z2606,Z2606⟩,Z3645⟩,⟨⟨(R u15 Z713 15),(R Z6398 u64 64),(R u15 Z713 15),(R u15 Z713 15)⟩,⟨(R u4 Z1837 4),(R Z7264 u64 64),(R u4 Z1837 4),(R u4 Z1837 4)⟩,(R u53 Z2754 53),Z3886⟩⟩,⟨⟨⟨(R u65 Z33 65),Z5087,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u117 Z1062 117),Z6797,(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z2217,(R Z7488 u64 64),Z2217,Z2217⟩,(R u124 Z3089 124)⟩,⟨⟨(R u102 (R u78 Z263 78) 102),(R (R Z5772 u62 62) u106 106),(R u102 (R u78 Z263 78) 102),(R u102 (R u78 Z263 78) 102)⟩,⟨Z1231,(R Z6981 u64 64),Z1231,Z1231⟩,⟨(R (R Z2452 u79 79) u103 103),(R (R (R Z7694 u47 47) u92 92) u94 94),(R (R Z2452 u79 79) u103 103),(R (R Z2452 u79 79) u103 103)⟩,Z3424⟩,⟨⟨(R u4 Z548 4),(R Z6166 u64 64),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R u96 (R u91 Z1586 91) 96),(R Z7142 u47 47),(R u96 (R u91 Z1586 91) 96),(R u96 (R u91 Z1586 91) 96)⟩,⟨(R Z2661 u123 123),(R (R Z7850 u47 47) u64 64),(R Z2661 u123 123),(R Z2661 u123 123)⟩,Z3729⟩,⟨⟨(R u96 (R u78 Z800 78) 96),(R Z6510 u92 92),(R u96 (R u78 Z800 78) 96),(R u96 (R u78 Z800 78) 96)⟩,⟨(R u117 (R u102 Z1905 102) 117),(R Z7292 u64 64),(R u117 (R u102 Z1905 102) 117),(R u117 (R u102 Z1905 102) 117)⟩,(R u53 Z2810 53),(R Z4275 u106 106)⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R Z5233 u62 62),(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1115,(R Z6873 u64 64),Z1115,Z1115⟩,⟨Z2253,(R (R Z7528 u47 47) u94 94),Z2253,Z2253⟩,(R u121 (R u117 Z3149 117) 121)⟩,⟨⟨(R u4 Z340 4),(R Z5852 u62 62),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1305,Z7022,Z1305,Z1305⟩,⟨Z2486,(R (R Z7747 u64 64) u94 94),Z2486,Z2486⟩,Z3503⟩,⟨⟨(R Z595 u92 92),(R Z6282 u47 47),(R Z595 u92 92),(R Z595 u92 92)⟩,⟨(R u65 Z1694 65),Z7182,(R u65 Z1694 65),(R u65 Z1694 65)⟩,(R u124 Z2701 124),Z3778⟩,⟨⟨Z895,Z6582,Z895,Z895⟩,⟨(R u102 Z1972 102),Z7368,(R u102 Z1972 102),(R u102 Z1972 102)⟩,(R Z2881 u64 64),(R Z4528 u103 103)⟩⟩,⟨⟨⟨(R u68 Z161 68),(R Z5378 u106 106),(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z1160,Z6911,Z1160,Z1160⟩,⟨(R Z2319 u47 47),(R Z7602 u47 47),(R Z2319 u47 47),(R Z2319 u47 47)⟩,(R u124 Z3295 124)⟩,⟨⟨(R u68 Z378 68),Z5994,(R u68 Z378 68),(R u68 Z378 68)⟩,⟨(R (R (R u91 Z1391 91) u92 92) u123 123),(R Z7050 u47 47),(R (R (R u91 Z1391 91) u92 92) u123 123),(R (R (R u91 Z1391 91) u92 92) u123 123)⟩,⟨(R u57 (R u53 Z2512 53) 57),(R Z7784 u47 47),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,Z3585⟩,⟨⟨(R u78 Z685 78),Z6334,(R u78 Z685 78),(R u78 Z685 78)⟩,⟨Z1799,(R Z7235 u47 47),Z1799,Z1799⟩,(R u117 Z2737 117),Z3833⟩,⟨⟨(R u91 Z948 91),(R Z6664 u47 47),(R u91 Z948 91),(R u91 Z948 91)⟩,⟨(R Z2053 u38 38),(R Z7422 u64 64),(R Z2053 u38 38),(R Z2053 u38 38)⟩,Z2909,Z4636⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4715 u62 62),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u68 Z1008 68),Z6734,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z2149,(R Z7473 u64 64),Z2149,Z2149⟩,(R (R u121 Z2945 121) u123 123)⟩,⟨⟨(R u65 Z212 65),(R Z5575 u62 62),(R u65 Z212 65),(R u65 Z212 65)⟩,⟨(R Z1208 u32 32),Z6946,(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨(R u78 Z2384 78),(R Z7670 u47 47),(R u78 Z2384 78),(R u78 Z2384 78)⟩,Z3373⟩,⟨⟨Z464,(R Z6098 u64 64),Z464,Z464⟩,⟨Z1499,(R Z7107 u92 92),Z1499,Z1499⟩,⟨Z2610,(R (R Z7831 u47 47) u64 64),Z2610,Z2610⟩,Z3690⟩,⟨⟨(R u15 Z722 15),Z6442,(R u15 Z722 15),(R u15 Z722 15)⟩,⟨(R u68 Z1853 68),Z7274,(R u68 Z1853 68),(R u68 Z1853 68)⟩,(R u117 Z2781 117),Z4167⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R (R Z5155 u62 62) u106 106),(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u117 Z1069 117),(R Z6817 u64 64),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z2224,(R Z7501 u92 92),Z2224,Z2224⟩,(R u124 (R Z3099 u123 123) 124)⟩,⟨⟨(R u102 (R u78 Z274 78) 102),(R Z5794 u62 62),(R u102 (R u78 Z274 78) 102),(R u102 (R u78 Z274 78) 102)⟩,⟨(R u121 Z1268 121),(R (R Z7000 u64 64) u94 94),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2467,(R (R Z7704 u64 64) u92 92),Z2467,Z2467⟩,Z3462⟩,⟨⟨(R u4 Z557 4),Z6182,(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R u96 Z1641 96),(R Z7155 u47 47),(R u96 Z1641 96),(R u96 Z1641 96)⟩,Z2667,Z3735⟩,⟨⟨(R u65 Z840 65),(R Z6526 u92 92),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u102 Z1951 102),(R Z7319 u64 64),(R u102 Z1951 102),(R u102 Z1951 102)⟩,(R u53 Z2821 53),(R Z4306 u62 62)⟩⟩,⟨⟨⟨(R u4 Z144 4),(R Z5290 u62 62),(R u4 Z144 4),(R u4 Z144 4)⟩,⟨Z1125,(R (R Z6882 u47 47) u64 64),Z1125,Z1125⟩,⟨(R Z2268 u60 60),(R Z7549 u47 47),(R Z2268 u60 60),(R Z2268 u60 60)⟩,(R Z3209 u94 94)⟩,⟨⟨(R u4 Z347 4),(R Z5864 u62 62),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1334,Z7027,Z1334,Z1334⟩,⟨Z2491,(R (R Z7760 u47 47) u94 94),Z2491,Z2491⟩,Z3531⟩,⟨⟨(R u15 Z615 15),(R Z6292 u64 64),(R u15 Z615 15),(R u15 Z615 15)⟩,⟨Z1712,(R Z7191 u92 92),Z1712,Z1712⟩,(R u124 Z2709 124),Z3786⟩,⟨⟨Z903,Z6602,Z903,Z903⟩,⟨(R u102 Z1976 102),(R Z7387 u64 64),(R u102 Z1976 102),(R u102 Z1976 102)⟩,Z2892,(R Z4564 u106 106)⟩⟩,⟨⟨⟨(R u68 Z165 68),(R Z5395 u62 62),(R u68 Z165 68),(R u68 Z165 68)⟩,⟨Z1165,Z6915,Z1165,Z1165⟩,⟨Z2326,(R Z7620 u47 47),Z2326,Z2326⟩,(R u124 Z3302 124)⟩,⟨⟨(R u1 Z392 1),Z6012,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R (R Z1418 u27 27) u60 60),Z7068,(R (R Z1418 u27 27) u60 60),(R (R Z1418 u27 27) u60 60)⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z7791 u47 47),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3593⟩,⟨⟨(R u78 Z693 78),Z6342,(R u78 Z693 78),(R u78 Z693 78)⟩,⟨Z1815,(R (R Z7247 u64 64) u92 92),Z1815,Z1815⟩,(R u117 Z2741 117),Z3840⟩,⟨⟨(R u91 Z961 91),(R Z6678 u47 47),(R u91 Z961 91),(R u91 Z961 91)⟩,⟨(R u102 Z2072 102),(R (R Z7434 u92 92) u94 94),(R u102 Z2072 102),(R u102 Z2072 102)⟩,(R u57 Z2920 57),(R Z4644 u62 62)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z4667 u62 62),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u4 Z978 4),Z6694,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u57 Z2089 57),(R Z7458 u47 47),(R u57 Z2089 57),(R u57 Z2089 57)⟩,(R u57 Z2928 57)⟩,⟨⟨(R u68 Z170 68),(R Z5410 u62 62),(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1176,Z6926,Z1176,Z1176⟩,⟨Z2344,(R Z7632 u64 64),Z2344,Z2344⟩,(R u124 (R u96 Z3309 96) 124)⟩,⟨⟨(R u65 Z422 65),Z6034,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1469,Z7076,Z1469,Z1469⟩,⟨Z2576,(R Z7809 u47 47),Z2576,Z2576⟩,Z3613⟩,⟨⟨(R (R u78 Z703 78) u94 94),(R Z6362 u94 94),(R (R u78 Z703 78) u94 94),(R (R u78 Z703 78) u94 94)⟩,⟨(R u4 Z1825 4),(R (R Z7254 u47 47) u94 94),(R u4 Z1825 4),(R u4 Z1825 4)⟩,(R u117 Z2747 117),Z3875⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z4732 u62 62),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u53 Z1027 53),(R Z6763 u64 64),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z2160,Z7479,Z2160,Z2160⟩,(R u124 (R u121 Z2974 121) 124)⟩,⟨⟨Z225,(R (R (R Z5715 u62 62) u103 103) u106 106),Z225,Z225⟩,⟨(R u96 Z1217 96),Z6957,(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨Z2430,(R Z7682 u47 47),Z2430,Z2430⟩,Z3412⟩,⟨⟨(R Z490 u106 106),(R Z6126 u92 92),(R Z490 u106 106),(R Z490 u106 106)⟩,⟨Z1568,(R Z7124 u92 92),Z1568,Z1568⟩,⟨Z2635,(R Z7839 u64 64),Z2635,Z2635⟩,Z3713⟩,⟨⟨(R u15 Z765 15),Z6462,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R u68 Z1862 68),(R Z7282 u64 64),(R u68 Z1862 68),(R u68 Z1862 68)⟩,(R u117 Z2786 117),Z4228⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R Z5181 u62 62),(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨Z1088,(R (R Z6838 u64 64) u92 92),Z1088,Z1088⟩,⟨(R Z2236 u123 123),(R Z7511 u64 64),(R Z2236 u123 123),(R Z2236 u123 123)⟩,Z3105⟩,⟨⟨(R Z328 u79 79),(R Z5826 u62 62),(R Z328 u79 79),(R Z328 u79 79)⟩,⟨(R u121 (R u91 Z1277 91) 121),(R Z7008 u64 64),(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨(R (R Z2478 u47 47) u64 64),(R (R Z7727 u47 47) u92 92),(R (R Z2478 u47 47) u64 64),(R (R Z2478 u47 47) u64 64)⟩,Z3472⟩,⟨⟨(R u4 Z566 4),(R Z6224 u47 47),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R u96 (R (R Z1655 u92 92) u94 94) 96),(R Z7167 u47 47),(R u96 (R (R Z1655 u92 92) u94 94) 96),(R u96 (R (R Z1655 u92 92) u94 94) 96)⟩,(R Z2691 u60 60),Z3743⟩,⟨⟨Z864,(R Z6550 u94 94),Z864,Z864⟩,⟨(R u102 Z1963 102),(R Z7342 u64 64),(R u102 Z1963 102),(R u102 Z1963 102)⟩,(R u117 Z2843 117),(R Z4382 u106 106)⟩⟩,⟨⟨⟨(R u4 Z153 4),(R Z5308 u62 62),(R u4 Z153 4),(R u4 Z153 4)⟩,⟨Z1135,(R Z6900 u64 64),Z1135,Z1135⟩,⟨(R u124 Z2278 124),(R Z7575 u47 47),(R u124 Z2278 124),(R u124 Z2278 124)⟩,(R (R Z3235 u47 47) u64 64)⟩,⟨⟨(R u68 Z365 68),Z5966,(R u68 Z365 68),(R u68 Z365 68)⟩,⟨(R (R Z1340 u92 92) u94 94),(R Z7034 u47 47),(R (R Z1340 u92 92) u94 94),(R (R Z1340 u92 92) u94 94)⟩,⟨Z2497,(R (R (R Z7767 u47 47) u64 64) u94 94),Z2497,Z2497⟩,Z3550⟩,⟨⟨(R u78 Z634 78),Z6313,(R u78 Z634 78),(R u78 Z634 78)⟩,⟨(R u102 Z1744 102),(R Z7212 u47 47),(R u102 Z1744 102),(R u102 Z1744 102)⟩,(R u53 Z2724 53),Z3806⟩,⟨⟨Z914,Z6622,Z914,Z914⟩,⟨Z2030,(R Z7397 u64 64),Z2030,Z2030⟩,Z2902,(R Z4588 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4686 u62 62),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u4 Z986 4),(R (R Z6706 u47 47) u64 64),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u121 Z2123 121),Z7464,(R u121 Z2123 121),(R u121 Z2123 121)⟩,(R u121 Z2933 121)⟩,⟨⟨(R u68 Z174 68),(R Z5538 u103 103),(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1180,Z6932,Z1180,Z1180⟩,⟨Z2348,(R Z7643 u94 94),Z2348,Z2348⟩,Z3337⟩,⟨⟨(R u65 Z430 65),Z6050,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1473,(R Z7081 u64 64),Z1473,Z1473⟩,⟨Z2599,(R Z7820 u47 47),Z2599,Z2599⟩,Z3639⟩,⟨⟨(R u15 Z708 15),Z6386,(R u15 Z708 15),(R u15 Z708 15)⟩,⟨(R u4 Z1833 4),Z7261,(R u4 Z1833 4),(R u4 Z1833 4)⟩,(R u117 Z2751 117),Z3883⟩⟩,⟨⟨⟨(R u65 Z30 65),Z5074,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u117 Z1056 117),Z6788,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R Z2210 u47 47),(R Z7485 u64 64),(R Z2210 u47 47),(R Z2210 u47 47)⟩,(R u57 Z3010 57)⟩,⟨⟨(R (R Z254 u14 14) u38 38),(R (R Z5748 u62 62) u103 103),(R (R Z254 u14 14) u38 38),(R (R Z254 u14 14) u38 38)⟩,⟨Z1224,(R Z6972 u94 94),Z1224,Z1224⟩,⟨(R (R Z2449 u79 79) u103 103),(R (R Z7688 u92 92) u94 94),(R (R Z2449 u79 79) u103 103),(R (R Z2449 u79 79) u103 103)⟩,Z3418⟩,⟨⟨(R u91 Z529 91),Z6150,(R u91 Z529 91),(R u91 Z529 91)⟩,⟨(R u96 Z1581 96),(R Z7133 u94 94),(R u96 Z1581 96),(R u96 Z1581 96)⟩,⟨Z2649,(R Z7843 u47 47),Z2649,Z2649⟩,Z3725⟩,⟨⟨(R u78 Z797 78),(R Z6492 u64 64),(R u78 Z797 78),(R u78 Z797 78)⟩,⟨(R u53 Z1885 53),(R Z7289 u64 64),(R u53 Z1885 53),(R u53 Z1885 53)⟩,(R u53 Z2807 53),(R Z4248 u62 62)⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R Z5192 u62 62),(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1101,(R Z6853 u47 47),Z1101,Z1101⟩,⟨(R Z2241 u123 123),(R (R Z7521 u64 64) u92 92),(R Z2241 u123 123),(R Z2241 u123 123)⟩,(R u121 (R u117 Z3136 117) 121)⟩,⟨⟨Z334,(R Z5841 u62 62),Z334,Z334⟩,⟨Z1299,Z7016,Z1299,Z1299⟩,⟨Z2483,(R (R Z7732 u64 64) u92 92),Z2483,Z2483⟩,Z3493⟩,⟨⟨(R u68 Z583 68),Z6262,(R u68 Z583 68),(R u68 Z583 68)⟩,⟨(R u1 Z1663 1),Z7173,(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R u124 Z2697 124),Z3762⟩,⟨⟨Z888,(R (R Z6568 u64 64) u94 94),Z888,Z888⟩,⟨(R u102 Z1967 102),(R (R Z7361 u64 64) u94 94),(R u102 Z1967 102),(R u102 Z1967 102)⟩,Z2859,(R Z4414 u62 62)⟩⟩,⟨⟨⟨(R u4 Z158 4),(R Z5338 u62 62),(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z1155,(R Z6907 u94 94),Z1155,Z1155⟩,⟨Z2295,(R (R Z7587 u64 64) u92 92),Z2295,Z2295⟩,(R Z3259 u123 123)⟩,⟨⟨(R u68 Z372 68),Z5978,(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R u91 Z1384 91),(R Z7042 u92 92),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2503,(R Z7779 u47 47),Z2503,Z2503⟩,Z3581⟩,⟨⟨(R u78 Z680 78),Z6326,(R u78 Z680 78),(R u78 Z680 78)⟩,⟨Z1773,(R Z7226 u64 64),Z1773,Z1773⟩,(R u53 Z2732 53),Z3828⟩,⟨⟨(R Z938 u27 27),(R Z6652 u64 64),(R Z938 u27 27),(R Z938 u27 27)⟩,⟨Z2047,(R Z7408 u47 47),Z2047,Z2047⟩,Z2906,(R Z4616 u62 62)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4704 u62 62),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u68 Z999 68),(R Z6728 u47 47),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R Z2131 u106 106),Z7468,(R Z2131 u106 106),(R Z2131 u106 106)⟩,(R u121 Z2942 121)⟩,⟨⟨(R u65 Z202 65),(R Z5557 u62 62),(R u65 Z202 65),(R u65 Z202 65)⟩,⟨(R Z1203 u32 32),Z6942,(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨(R u78 Z2378 78),(R Z7659 u64 64),(R u78 Z2378 78),(R u78 Z2378 78)⟩,Z3355⟩,⟨⟨Z456,Z6078,Z456,Z456⟩,⟨(R Z1496 u94 94),Z7091,(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨Z2607,(R Z7827 u47 47),Z2607,Z2607⟩,Z3682⟩,⟨⟨(R u15 Z716 15),Z6413,(R u15 Z716 15),(R u15 Z716 15)⟩,⟨(R u4 Z1838 4),Z7266,(R u4 Z1838 4),(R u4 Z1838 4)⟩,(R u53 Z2757 53),Z3910⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z5113 u62 62),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u117 Z1064 117),(R Z6803 u47 47),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z2219,(R Z7491 u94 94),Z2219,Z2219⟩,(R u124 Z3090 124)⟩,⟨⟨(R u102 Z264 102),(R (R Z5781 u62 62) u106 106),(R u102 Z264 102),(R u102 Z264 102)⟩,⟨Z1235,(R (R Z6989 u47 47) u92 92),Z1235,Z1235⟩,⟨(R (R Z2453 u79 79) u103 103),(R (R Z7695 u92 92) u94 94),(R (R Z2453 u79 79) u103 103),(R (R Z2453 u79 79) u103 103)⟩,Z3425⟩,⟨⟨(R u4 Z551 4),(R Z6168 u64 64),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R u96 Z1588 96),(R Z7144 u64 64),(R u96 Z1588 96),(R u96 Z1588 96)⟩,⟨(R Z2663 u123 123),(R (R Z7852 u47 47) u64 64),(R Z2663 u123 123),(R Z2663 u123 123)⟩,Z3730⟩,⟨⟨(R u96 Z803 96),(R Z6514 u92 92),(R u96 Z803 96),(R u96 Z803 96)⟩,⟨(R u117 (R u102 Z1907 102) 117),Z7298,(R u117 (R u102 Z1907 102) 117),(R u117 (R u102 Z1907 102) 117)⟩,(R u53 Z2817 53),Z4287⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R Z5264 u103 103),(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1118,(R Z6875 u47 47),Z1118,Z1118⟩,⟨Z2264,(R (R Z7530 u64 64) u94 94),Z2264,Z2264⟩,(R Z3206 u94 94)⟩,⟨⟨(R u4 Z341 4),(R Z5858 u62 62),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1310,Z7023,Z1310,Z1310⟩,⟨Z2487,(R (R Z7751 u47 47) u94 94),Z2487,Z2487⟩,Z3505⟩,⟨⟨Z599,(R Z6284 u47 47),Z599,Z599⟩,⟨(R u65 Z1698 65),(R Z7185 u47 47),(R u65 Z1698 65),(R u65 Z1698 65)⟩,(R u124 Z2703 124),Z3780⟩,⟨⟨Z897,(R Z6590 u47 47),Z897,Z897⟩,⟨(R u102 Z1973 102),(R Z7369 u64 64),(R u102 Z1973 102),(R u102 Z1973 102)⟩,(R Z2883 u64 64),(R (R Z4546 u62 62) u103 103)⟩⟩,⟨⟨⟨(R u68 Z162 68),(R (R Z5380 u62 62) u106 106),(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z1161,Z6912,Z1161,Z1161⟩,⟨Z2320,(R Z7604 u64 64),Z2320,Z2320⟩,(R u124 (R u96 Z3297 96) 124)⟩,⟨⟨(R u68 Z379 68),Z5998,(R u68 Z379 68),(R u68 Z379 68)⟩,⟨(R (R (R u91 Z1392 91) u92 92) u123 123),(R Z7052 u64 64),(R (R (R u91 Z1392 91) u92 92) u123 123),(R (R (R u91 Z1392 91) u92 92) u123 123)⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z7786 u64 64),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,Z3586⟩,⟨⟨(R u78 Z687 78),Z6336,(R u78 Z687 78),(R u78 Z687 78)⟩,⟨Z1805,(R Z7237 u64 64),Z1805,Z1805⟩,(R u117 Z2738 117),Z3835⟩,⟨⟨(R u91 Z954 91),Z6666,(R u91 Z954 91),(R u91 Z954 91)⟩,⟨(R u102 Z2067 102),(R Z7424 u94 94),(R u102 Z2067 102),(R u102 Z2067 102)⟩,Z2910,(R Z4641 u62 62)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4716 u62 62),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u68 Z1012 68),(R Z6738 u94 94),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z2151,Z7475,Z2151,Z2151⟩,(R u57 Z2954 57)⟩,⟨⟨(R u65 Z213 65),(R Z5579 u62 62),(R u65 Z213 65),(R u65 Z213 65)⟩,⟨(R u96 Z1210 96),(R Z6948 u92 92),(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨(R u102 (R u78 Z2389 78) 102),(R Z7672 u64 64),(R u102 (R u78 Z2389 78) 102),(R u102 (R u78 Z2389 78) 102)⟩,Z3375⟩,⟨⟨(R Z466 u14 14),(R Z6100 u64 64),(R Z466 u14 14),(R Z466 u14 14)⟩,⟨Z1505,(R Z7108 u94 94),Z1505,Z1505⟩,⟨Z2611,(R Z7832 u64 64),Z2611,Z2611⟩,Z3691⟩,⟨⟨(R (R u15 Z728 15) u47 47),(R Z6448 u64 64),(R (R u15 Z728 15) u47 47),(R (R u15 Z728 15) u47 47)⟩,⟨(R u68 Z1854 68),(R Z7275 u47 47),(R u68 Z1854 68),(R u68 Z1854 68)⟩,(R u117 (R u102 Z2782 102) 117),Z4175⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R Z5163 u62 62),(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨Z1070,(R Z6819 u94 94),Z1070,Z1070⟩,⟨Z2226,(R Z7502 u94 94),Z2226,Z2226⟩,(R u124 (R (R Z3100 u92 92) u123 123) 124)⟩,⟨⟨Z281,(R Z5800 u62 62),Z281,Z281⟩,⟨(R u121 Z1270 121),Z7003,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2469,(R (R Z7715 u47 47) u92 92),Z2469,Z2469⟩,Z3465⟩,⟨⟨(R u4 Z560 4),(R Z6194 u94 94),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R u96 Z1642 96),(R Z7160 u47 47),(R u96 Z1642 96),(R u96 Z1642 96)⟩,Z2669,Z3737⟩,⟨⟨(R u65 Z843 65),(R (R Z6530 u64 64) u92 92),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u102 Z1954 102),(R Z7329 u47 47),(R u102 Z1954 102),(R u102 Z1954 102)⟩,(R u53 Z2822 53),(R Z4307 u62 62)⟩⟩,⟨⟨⟨(R u4 Z145 4),(R Z5296 u62 62),(R u4 Z145 4),(R u4 Z145 4)⟩,⟨(R Z1126 u94 94),Z6886,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z2273,(R Z7558 u47 47),Z2273,Z2273⟩,Z3211⟩,⟨⟨(R u4 Z351 4),(R Z5868 u62 62),(R u4 Z351 4),(R u4 Z351 4)⟩,⟨(R (R Z1335 u92 92) u94 94),(R Z7028 u47 47),(R (R Z1335 u92 92) u94 94),(R (R Z1335 u92 92) u94 94)⟩,⟨Z2492,(R (R Z7762 u64 64) u94 94),Z2492,Z2492⟩,Z3540⟩,⟨⟨Z619,Z6294,Z619,Z619⟩,⟨Z1726,Z7193,Z1726,Z1726⟩,(R u124 Z2710 124),Z3787⟩,⟨⟨Z905,Z6606,Z905,Z905⟩,⟨Z1984,(R Z7389 u47 47),Z1984,Z1984⟩,Z2895,(R Z4566 u106 106)⟩⟩,⟨⟨⟨(R u68 Z166 68),Z5397,(R u68 Z166 68),(R u68 Z166 68)⟩,⟨Z1166,(R Z6916 u64 64),Z1166,Z1166⟩,⟨Z2332,(R Z7622 u64 64),Z2332,Z2332⟩,(R u124 (R u96 Z3303 96) 124)⟩,⟨⟨(R u1 Z398 1),Z6016,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R (R (R Z1419 u27 27) u32 32) u60 60),(R Z7071 u92 92),(R (R (R Z1419 u27 27) u32 32) u60 60),(R (R (R Z1419 u27 27) u32 32) u60 60)⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z7793 u64 64),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3594⟩,⟨⟨(R u78 Z696 78),(R Z6346 u64 64),(R u78 Z696 78),(R u78 Z696 78)⟩,⟨(R Z1816 u103 103),(R Z7249 u94 94),(R Z1816 u103 103),(R Z1816 u103 103)⟩,(R u117 Z2742 117),Z3854⟩,⟨⟨Z966,(R Z6680 u47 47),Z966,Z966⟩,⟨Z2076,(R (R Z7441 u47 47) u92 92),Z2076,Z2076⟩,(R u57 Z2921 57),Z4648⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z4668 u62 62),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u4 Z980 4),(R Z6700 u64 64),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u57 Z2095 57),(R Z7460 u64 64),(R u57 Z2095 57),(R u57 Z2095 57)⟩,(R u57 Z2929 57)⟩,⟨⟨(R u68 Z171 68),(R Z5413 u62 62),(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1177,(R Z6929 u47 47),Z1177,Z1177⟩,⟨Z2345,(R (R Z7633 u92 92) u94 94),Z2345,Z2345⟩,(R u96 Z3310 96)⟩,⟨⟨(R u65 Z424 65),Z6038,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1470,Z7077,Z1470,Z1470⟩,⟨Z2581,(R Z7812 u47 47),Z2581,Z2581⟩,Z3620⟩,⟨⟨(R (R u78 Z704 78) u94 94),Z6370,(R (R u78 Z704 78) u94 94),(R (R u78 Z704 78) u94 94)⟩,⟨(R u4 Z1827 4),(R Z7255 u94 94),(R u4 Z1827 4),(R u4 Z1827 4)⟩,(R u117 Z2748 117),Z3880⟩⟩,⟨⟨⟨(R u65 Z27 65),Z5057,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u53 Z1032 53),(R Z6778 u64 64),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z2161,(R Z7480 u47 47),Z2161,Z2161⟩,(R u124 (R u121 Z2976 121) 124)⟩,⟨⟨Z228,(R (R Z5730 u62 62) u103 103),Z228,Z228⟩,⟨(R u96 Z1219 96),(R Z6958 u64 64),(R u96 Z1219 96),(R u96 Z1219 96)⟩,⟨Z2433,(R Z7684 u64 64),Z2433,Z2433⟩,Z3413⟩,⟨⟨Z493,(R Z6130 u94 94),Z493,Z493⟩,⟨(R u15 Z1569 15),(R (R Z7127 u64 64) u92 92),(R u15 Z1569 15),(R u15 Z1569 15)⟩,⟨Z2639,(R Z7840 u47 47),Z2639,Z2639⟩,Z3718⟩,⟨⟨(R u15 Z767 15),Z6478,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u68 Z1863 68),(R Z7284 u47 47),(R u68 Z1863 68),(R u68 Z1863 68)⟩,(R u117 (R u102 Z2787 102) 117),(R Z4245 u62 62)⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R Z5185 u62 62),(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1090,(R Z6839 u94 94),Z1090,Z1090⟩,⟨(R Z2238 u123 123),(R Z7513 u92 92),(R Z2238 u123 123),(R Z2238 u123 123)⟩,(R u57 (R u53 Z3116 53) 57)⟩,⟨⟨(R (R Z329 u79 79) u103 103),(R Z5830 u62 62),(R (R Z329 u79 79) u103 103),(R (R Z329 u79 79) u103 103)⟩,⟨(R u121 Z1279 121),Z7010,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R (R Z2479 u47 47) u64 64),(R (R Z7729 u64 64) u92 92),(R (R Z2479 u47 47) u64 64),(R (R Z2479 u47 47) u64 64)⟩,Z3488⟩,⟨⟨(R u68 Z574 68),(R Z6232 u64 64),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R u96 (R Z1656 u94 94) 96),(R Z7169 u64 64),(R u96 (R Z1656 u94 94) 96),(R u96 (R Z1656 u94 94) 96)⟩,Z2693,Z3756⟩,⟨⟨Z879,(R Z6554 u94 94),Z879,Z879⟩,⟨(R u102 Z1964 102),(R (R Z7350 u47 47) u92 92),(R u102 Z1964 102),(R u102 Z1964 102)⟩,(R u117 Z2845 117),Z4395⟩⟩,⟨⟨⟨(R u4 Z154 4),(R Z5312 u62 62),(R u4 Z154 4),(R u4 Z154 4)⟩,⟨Z1146,Z6901,Z1146,Z1146⟩,⟨(R u124 Z2285 124),Z7576,(R u124 Z2285 124),(R u124 Z2285 124)⟩,(R Z3237 u47 47)⟩,⟨⟨(R u68 Z366 68),Z5970,(R u68 Z366 68),(R u68 Z366 68)⟩,⟨(R u91 Z1378 91),(R (R Z7035 u47 47) u64 64),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2498,(R (R Z7768 u64 64) u94 94),Z2498,Z2498⟩,Z3563⟩,⟨⟨(R u78 Z635 78),Z6314,(R u78 Z635 78),(R u78 Z635 78)⟩,⟨(R u102 Z1750 102),(R Z7214 u64 64),(R u102 Z1750 102),(R u102 Z1750 102)⟩,(R u53 Z2725 53),Z3808⟩,⟨⟨Z915,(R Z6626 u64 64),Z915,Z915⟩,⟨Z2035,(R Z7400 u92 92),Z2035,Z2035⟩,Z2903,Z4596⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4688 u62 62),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u4 Z987 4),(R (R Z6708 u47 47) u64 64),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u121 Z2125 121),(R Z7465 u47 47),(R u121 Z2125 121),(R u121 Z2125 121)⟩,(R u121 Z2934 121)⟩,⟨⟨Z175,(R (R Z5540 u62 62) u103 103),Z175,Z175⟩,⟨Z1181,Z6937,Z1181,Z1181⟩,⟨Z2349,(R (R Z7649 u47 47) u94 94),Z2349,Z2349⟩,Z3351⟩,⟨⟨(R u65 Z431 65),Z6054,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1485,Z7083,Z1485,Z1485⟩,⟨Z2601,(R Z7822 u64 64),Z2601,Z2601⟩,Z3641⟩,⟨⟨(R u15 Z710 15),(R Z6390 u47 47),(R u15 Z710 15),(R u15 Z710 15)⟩,⟨(R u4 Z1834 4),(R Z7262 u47 47),(R u4 Z1834 4),(R u4 Z1834 4)⟩,(R u117 Z2752 117),Z3884⟩⟩,⟨⟨⟨(R u65 Z31 65),Z5083,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u117 Z1058 117),(R Z6790 u47 47),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R Z2212 u47 47),(R Z7486 u47 47),(R Z2212 u47 47),(R Z2212 u47 47)⟩,(R u57 Z3011 57)⟩,⟨⟨Z257,(R (R Z5752 u62 62) u103 103),Z257,Z257⟩,⟨(R u96 Z1226 96),Z6973,(R u96 Z1226 96),(R u96 Z1226 96)⟩,⟨(R Z2450 u79 79),(R (R Z7690 u92 92) u94 94),(R Z2450 u79 79),(R Z2450 u79 79)⟩,Z3420⟩,⟨⟨(R u91 Z535 91),(R Z6160 u47 47),(R u91 Z535 91),(R u91 Z535 91)⟩,⟨(R u96 Z1583 96),(R (R Z7134 u47 47) u94 94),(R u96 Z1583 96),(R u96 Z1583 96)⟩,⟨Z2658,(R Z7845 u64 64),Z2658,Z2658⟩,Z3726⟩,⟨⟨(R u96 (R u78 Z798 78) 96),(R (R Z6494 u92 92) u94 94),(R u96 (R u78 Z798 78) 96),(R u96 (R u78 Z798 78) 96)⟩,⟨(R u53 Z1891 53),(R Z7290 u47 47),(R u53 Z1891 53),(R u53 Z1891 53)⟩,(R u53 Z2808 53),Z4252⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R Z5206 u62 62),(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1103,(R Z6855 u64 64),Z1103,Z1103⟩,⟨Z2242,(R Z7522 u94 94),Z2242,Z2242⟩,(R u121 (R u117 Z3142 117) 121)⟩,⟨⟨(R u4 Z335 4),(R Z5845 u62 62),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1300,(R Z7019 u47 47),Z1300,Z1300⟩,⟨Z2484,(R (R Z7740 u64 64) u94 94),Z2484,Z2484⟩,Z3498⟩,⟨⟨(R u68 Z587 68),Z6270,(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R u65 Z1689 65),Z7176,(R u65 Z1689 65),(R u65 Z1689 65)⟩,Z2698,Z3763⟩,⟨⟨Z890,Z6570,Z890,Z890⟩,⟨(R u102 Z1968 102),Z7364,(R u102 Z1968 102),(R u102 Z1968 102)⟩,Z2878,(R Z4416 u62 62)⟩⟩,⟨⟨⟨(R u68 Z159 68),(R (R Z5371 u62 62) u103 103),(R u68 Z159 68),(R u68 Z159 68)⟩,⟨Z1156,Z6908,Z1156,Z1156⟩,⟨(R Z2316 u47 47),(R (R Z7594 u47 47) u94 94),(R Z2316 u47 47),(R Z2316 u47 47)⟩,(R Z3260 u123 123)⟩,⟨⟨(R u68 Z373 68),Z5982,(R u68 Z373 68),(R u68 Z373 68)⟩,⟨(R (R (R u91 Z1389 91) u92 92) u123 123),(R Z7043 u94 94),(R (R (R u91 Z1389 91) u92 92) u123 123),(R (R (R u91 Z1389 91) u92 92) u123 123)⟩,⟨Z2504,(R Z7781 u64 64),Z2504,Z2504⟩,Z3582⟩,⟨⟨(R u78 Z682 78),Z6330,(R u78 Z682 78),(R u78 Z682 78)⟩,⟨Z1782,(R Z7228 u94 94),Z1782,Z1782⟩,(R u53 Z2735 53),Z3829⟩,⟨⟨Z940,Z6654,Z940,Z940⟩,⟨Z2050,(R Z7410 u64 64),Z2050,Z2050⟩,Z2907,Z4623⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4713 u62 62),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u68 Z1002 68),(R Z6730 u64 64),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z2137,Z7470,Z2137,Z2137⟩,(R u121 Z2943 121)⟩,⟨⟨(R u65 Z206 65),(R Z5564 u62 62),(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1205,(R Z6943 u47 47),Z1205,Z1205⟩,⟨(R u102 Z2382 102),(R Z7664 u47 47),(R u102 Z2382 102),(R u102 Z2382 102)⟩,Z3357⟩,⟨⟨(R Z461 u14 14),(R Z6092 u47 47),(R Z461 u14 14),(R Z461 u14 14)⟩,⟨(R Z1497 u94 94),(R Z7094 u64 64),(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨Z2608,(R Z7829 u64 64),Z2608,Z2608⟩,Z3684⟩,⟨⟨(R u15 Z717 15),Z6418,(R u15 Z717 15),(R u15 Z717 15)⟩,⟨(R u68 Z1848 68),(R Z7269 u47 47),(R u68 Z1848 68),(R u68 Z1848 68)⟩,(R u53 Z2760 53),(R Z3967 u62 62)⟩⟩,⟨⟨⟨Z35,(R (R Z5146 u62 62) u103 103),Z35,Z35⟩,⟨(R u117 Z1065 117),(R Z6805 u64 64),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z2220,Z7499,Z2220,Z2220⟩,(R u124 Z3092 124)⟩,⟨⟨(R u78 Z268 78),(R (R Z5784 u62 62) u106 106),(R u78 Z268 78),(R u78 Z268 78)⟩,⟨(R u57 Z1242 57),(R (R Z6991 u64 64) u92 92),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2454,(R (R (R Z7696 u64 64) u92 92) u94 94),Z2454,Z2454⟩,Z3427⟩,⟨⟨(R u4 Z554 4),Z6170,(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R u91 Z1592 91),(R Z7149 u47 47),(R u91 Z1592 91),(R u91 Z1592 91)⟩,(R Z2665 u123 123),Z3732⟩,⟨⟨(R u96 Z804 96),(R (R Z6522 u47 47) u92 92),(R u96 Z804 96),(R u96 Z804 96)⟩,⟨(R u117 Z1914 117),(R Z7304 u47 47),(R u117 Z1914 117),(R u117 Z1914 117)⟩,(R u53 Z2818 53),Z4291⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R (R Z5266 u62 62) u103 103),(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R Z1123 u94 94),(R Z6877 u64 64),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R Z2266 u60 60),(R Z7536 u47 47),(R Z2266 u60 60),(R Z2266 u60 60)⟩,(R Z3207 u94 94)⟩,⟨⟨(R u4 Z345 4),Z5859,(R u4 Z345 4),(R u4 Z345 4)⟩,⟨Z1313,(R Z7024 u47 47),Z1313,Z1313⟩,⟨Z2488,(R (R Z7753 u64 64) u94 94),Z2488,Z2488⟩,Z3527⟩,⟨⟨(R u15 Z611 15),Z6286,(R u15 Z611 15),(R u15 Z611 15)⟩,⟨(R u65 Z1700 65),Z7186,(R u65 Z1700 65),(R u65 Z1700 65)⟩,(R u124 Z2706 124),Z3782⟩,⟨⟨Z899,(R Z6592 u47 47),Z899,Z899⟩,⟨(R u102 Z1974 102),(R Z7380 u47 47),(R u102 Z1974 102),(R u102 Z1974 102)⟩,(R Z2884 u64 64),(R (R Z4548 u62 62) u103 103)⟩⟩,⟨⟨⟨(R u68 Z163 68),Z5382,(R u68 Z163 68),(R u68 Z163 68)⟩,⟨Z1162,Z6913,Z1162,Z1162⟩,⟨(R Z2321 u47 47),(R Z7615 u47 47),(R Z2321 u47 47),(R Z2321 u47 47)⟩,(R u96 Z3299 96)⟩,⟨⟨Z387,Z6002,Z387,Z387⟩,⟨(R (R u91 Z1393 91) u123 123),(R Z7065 u47 47),(R (R u91 Z1393 91) u123 123),(R (R u91 Z1393 91) u123 123)⟩,⟨(R u57 (R u53 Z2524 53) 57),(R Z7788 u47 47),(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,Z3589⟩,⟨⟨(R u78 Z689 78),(R Z6338 u47 47),(R u78 Z689 78),(R u78 Z689 78)⟩,⟨(R Z1813 u103 103),(R (R Z7238 u92 92) u94 94),(R Z1813 u103 103),(R Z1813 u103 103)⟩,(R u117 Z2739 117),Z3837⟩,⟨⟨Z956,(R Z6670 u64 64),Z956,Z956⟩,⟨(R u102 Z2070 102),(R Z7431 u47 47),(R u102 Z2070 102),(R u102 Z2070 102)⟩,Z2911,(R Z4642 u62 62)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4729 u62 62),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u68 Z1015 68),(R Z6747 u64 64),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z2154,(R Z7476 u47 47),Z2154,Z2154⟩,(R u57 Z2955 57)⟩,⟨⟨(R u65 Z214 65),(R Z5582 u62 62),(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1212,(R Z6949 u94 94),Z1212,Z1212⟩,⟨(R u78 Z2390 78),(R Z7677 u64 64),(R u78 Z2390 78),(R u78 Z2390 78)⟩,Z3376⟩,⟨⟨(R u78 Z467 78),Z6110,(R u78 Z467 78),(R u78 Z467 78)⟩,⟨(R (R (R Z1526 u14 14) u32 32) u62 62),(R Z7117 u64 64),(R (R (R Z1526 u14 14) u32 32) u62 62),(R (R (R Z1526 u14 14) u32 32) u62 62)⟩,⟨Z2613,(R Z7834 u47 47),Z2613,Z2613⟩,Z3692⟩,⟨⟨(R (R u15 Z729 15) u47 47),(R Z6450 u92 92),(R (R u15 Z729 15) u47 47),(R (R u15 Z729 15) u47 47)⟩,⟨(R u68 Z1857 68),(R Z7277 u64 64),(R u68 Z1857 68),(R u68 Z1857 68)⟩,(R u117 Z2783 117),(R Z4182 u62 62)⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R Z5170 u62 62),(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨Z1076,Z6820,Z1076,Z1076⟩,⟨Z2228,Z7503,Z2228,Z2228⟩,(R u124 (R (R Z3101 u92 92) u123 123) 124)⟩,⟨⟨(R u15 Z289 15),(R Z5812 u62 62),(R u15 Z289 15),(R u15 Z289 15)⟩,⟨(R u121 Z1271 121),Z7005,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2472,(R (R Z7722 u64 64) u92 92),Z2472,Z2472⟩,Z3467⟩,⟨⟨(R u4 Z561 4),(R Z6196 u94 94),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R u96 Z1652 96),(R Z7162 u64 64),(R u96 Z1652 96),(R u96 Z1652 96)⟩,Z2670,Z3738⟩,⟨⟨(R u65 Z845 65),(R (R Z6532 u64 64) u92 92),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u102 Z1955 102),(R Z7331 u64 64),(R u102 Z1955 102),(R u102 Z1955 102)⟩,(R u117 Z2833 117),(R Z4308 u62 62)⟩⟩,⟨⟨⟨(R u4 Z146 4),Z5297,(R u4 Z146 4),(R u4 Z146 4)⟩,⟨(R Z1127 u94 94),Z6887,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u124 Z2274 124),(R Z7560 u64 64),(R u124 Z2274 124),(R u124 Z2274 124)⟩,(R (R Z3232 u47 47) u64 64)⟩,⟨⟨(R u4 Z352 4),(R Z5871 u62 62),(R u4 Z352 4),(R u4 Z352 4)⟩,⟨(R (R Z1336 u92 92) u94 94),(R Z7030 u64 64),(R (R Z1336 u92 92) u94 94),(R (R Z1336 u92 92) u94 94)⟩,⟨Z2494,(R (R Z7763 u47 47) u94 94),Z2494,Z2494⟩,Z3546⟩,⟨⟨(R u78 Z631 78),Z6302,(R u78 Z631 78),(R u78 Z631 78)⟩,⟨(R Z1734 u38 38),Z7196,(R Z1734 u38 38),(R Z1734 u38 38)⟩,Z2715,Z3789⟩,⟨⟨Z908,Z6610,Z908,Z908⟩,⟨(R Z1998 u47 47),(R Z7391 u64 64),(R Z1998 u47 47),(R Z1998 u47 47)⟩,Z2898,(R Z4572 u106 106)⟩⟩,⟨⟨⟨(R u68 Z167 68),(R Z5401 u62 62),(R u68 Z167 68),(R u68 Z167 68)⟩,⟨Z1167,Z6917,Z1167,Z1167⟩,⟨Z2334,(R Z7624 u47 47),Z2334,Z2334⟩,(R u96 Z3305 96)⟩,⟨⟨(R u65 Z415 65),(R Z6020 u47 47),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R (R Z1420 u32 32) u60 60),(R Z7072 u94 94),(R (R Z1420 u32 32) u60 60),(R (R Z1420 u32 32) u60 60)⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z7794 u47 47),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3595⟩,⟨⟨(R (R u78 Z699 78) u94 94),(R Z6348 u64 64),(R (R u78 Z699 78) u94 94),(R (R u78 Z699 78) u94 94)⟩,⟨(R Z1817 u103 103),(R Z7250 u94 94),(R Z1817 u103 103),(R Z1817 u103 103)⟩,(R u117 Z2743 117),Z3861⟩,⟨⟨Z970,(R Z6688 u64 64),Z970,Z970⟩,⟨(R Z2081 u103 103),(R (R Z7443 u64 64) u92 92),(R Z2081 u103 103),(R Z2081 u103 103)⟩,(R u57 Z2922 57),Z4656⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z4672,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u4 Z982 4),(R Z6702 u47 47),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u57 Z2097 57),Z7462,(R u57 Z2097 57),(R u57 Z2097 57)⟩,(R u121 Z2931 121)⟩,⟨⟨(R u68 Z172 68),Z5414,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1178,Z6930,Z1178,Z1178⟩,⟨Z2346,(R Z7641 u92 92),Z2346,Z2346⟩,Z3325⟩,⟨⟨(R u65 Z427 65),Z6042,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1471,Z7078,Z1471,Z1471⟩,⟨Z2582,(R (R Z7816 u47 47) u64 64),Z2582,Z2582⟩,Z3635⟩,⟨⟨(R u15 Z706 15),Z6378,(R u15 Z706 15),(R u15 Z706 15)⟩,⟨(R u4 Z1828 4),(R (R Z7256 u64 64) u94 94),(R u4 Z1828 4),(R u4 Z1828 4)⟩,(R u117 Z2749 117),Z3881⟩⟩,⟨⟨⟨(R u65 Z28 65),Z5066,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u53 Z1038 53),Z6779,(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z2189,(R Z7482 u64 64),Z2189,Z2189⟩,(R u121 Z2977 121)⟩,⟨⟨(R Z249 u14 14),(R (R Z5736 u62 62) u103 103),(R Z249 u14 14),(R Z249 u14 14)⟩,⟨(R u96 Z1222 96),(R Z6968 u47 47),(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨Z2439,(R (R Z7686 u47 47) u64 64),Z2439,Z2439⟩,Z3415⟩,⟨⟨(R u15 Z500 15),Z6138,(R u15 Z500 15),(R u15 Z500 15)⟩,⟨(R u15 Z1573 15),(R Z7128 u94 94),(R u15 Z1573 15),(R u15 Z1573 15)⟩,⟨Z2645,(R (R Z7841 u47 47) u64 64),Z2645,Z2645⟩,Z3719⟩,⟨⟨(R (R Z784 u14 14) u32 32),(R Z6484 u47 47),(R (R Z784 u14 14) u32 32),(R (R Z784 u14 14) u32 32)⟩,⟨(R u68 Z1864 68),(R Z7286 u64 64),(R u68 Z1864 68),(R u68 Z1864 68)⟩,(R u117 Z2788 117),(R Z4246 u62 62)⟩⟩,⟨⟨⟨Z88,(R Z5188 u62 62),Z88,Z88⟩,⟨Z1093,(R (R Z6845 u47 47) u94 94),Z1093,Z1093⟩,⟨(R Z2239 u123 123),(R Z7518 u92 92),(R Z2239 u123 123),(R Z2239 u123 123)⟩,(R u57 (R u53 Z3122 53) 57)⟩,⟨⟨(R (R Z332 u79 79) u103 103),(R Z5833 u62 62),(R (R Z332 u79 79) u103 103),(R (R Z332 u79 79) u103 103)⟩,⟨(R u121 Z1280 121),(R Z7013 u47 47),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2481,(R (R Z7730 u47 47) u92 92),Z2481,Z2481⟩,Z3489⟩,⟨⟨(R u68 Z577 68),Z6234,(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R u96 (R Z1657 u92 92) 96),(R (R Z7171 u47 47) u64 64),(R u96 (R Z1657 u92 92) 96),(R u96 (R Z1657 u92 92) 96)⟩,(R u124 Z2694 124),Z3758⟩,⟨⟨Z882,(R (R Z6560 u47 47) u94 94),Z882,Z882⟩,⟨(R u102 Z1965 102),(R (R Z7352 u64 64) u92 92),(R u102 Z1965 102),(R u102 Z1965 102)⟩,(R u117 Z2847 117),Z4398⟩⟩,⟨⟨⟨(R u4 Z156 4),(R Z5330 u106 106),(R u4 Z156 4),(R u4 Z156 4)⟩,⟨Z1151,Z6902,Z1151,Z1151⟩,⟨(R u124 Z2287 124),(R Z7577 u64 64),(R u124 Z2287 124),(R u124 Z2287 124)⟩,Z3247⟩,⟨⟨(R u68 Z367 68),Z5972,(R u68 Z367 68),(R u68 Z367 68)⟩,⟨(R u91 Z1379 91),(R Z7036 u64 64),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2499,(R Z7773 u47 47),Z2499,Z2499⟩,Z3566⟩,⟨⟨(R Z651 u79 79),Z6318,(R Z651 u79 79),(R Z651 u79 79)⟩,⟨(R Z1762 u106 106),(R Z7217 u94 94),(R Z1762 u106 106),(R Z1762 u106 106)⟩,(R u53 Z2728 53),Z3823⟩,⟨⟨Z916,(R Z6644 u47 47),Z916,Z916⟩,⟨Z2038,(R Z7401 u94 94),Z2038,Z2038⟩,Z2904,Z4608⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4696,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u4 Z989 4),Z6717,(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u121 Z2126 121),Z7466,(R u121 Z2126 121),(R u121 Z2126 121)⟩,(R u121 Z2940 121)⟩,⟨⟨(R u1 Z176 1),(R Z5547 u106 106),(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1182,Z6940,Z1182,Z1182⟩,⟨(R (R Z2370 u14 14) u38 38),(R (R Z7651 u64 64) u94 94),(R (R Z2370 u14 14) u38 38),(R (R Z2370 u14 14) u38 38)⟩,Z3352⟩,⟨⟨Z436,Z6070,Z436,Z436⟩,⟨Z1487,Z7086,Z1487,Z1487⟩,⟨Z2602,(R Z7824 u47 47),Z2602,Z2602⟩,Z3642⟩,⟨⟨(R u15 Z711 15),Z6394,(R u15 Z711 15),(R u15 Z711 15)⟩,⟨(R u4 Z1836 4),Z7263,(R u4 Z1836 4),(R u4 Z1836 4)⟩,Z2753,Z3885⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z5086 u62 62),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u117 Z1059 117),(R Z6792 u64 64),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨Z2216,(R (R Z7487 u47 47) u64 64),Z2216,Z2216⟩,(R u57 Z3013 57)⟩,⟨⟨(R u78 Z262 78),(R (R Z5766 u62 62) u106 106),(R u78 Z262 78),(R u78 Z262 78)⟩,⟨(R u96 Z1228 96),(R Z6979 u47 47),(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨(R (R Z2451 u79 79) u103 103),(R (R Z7693 u92 92) u94 94),(R (R Z2451 u79 79) u103 103),(R (R Z2451 u79 79) u103 103)⟩,Z3422⟩,⟨⟨(R Z541 u79 79),Z6162,(R Z541 u79 79),(R Z541 u79 79)⟩,⟨(R u96 (R u91 Z1584 91) 96),(R (R Z7136 u64 64) u94 94),(R u96 (R u91 Z1584 91) 96),(R u96 (R u91 Z1584 91) 96)⟩,⟨(R Z2660 u123 123),(R (R Z7847 u47 47) u64 64),(R Z2660 u123 123),(R Z2660 u123 123)⟩,Z3727⟩,⟨⟨(R u78 Z799 78),(R Z6502 u92 92),(R u78 Z799 78),(R u78 Z799 78)⟩,⟨(R u117 (R u102 Z1903 102) 117),(R (R Z7291 u47 47) u64 64),(R u117 (R u102 Z1903 102) 117),(R u117 (R u102 Z1903 102) 117)⟩,(R u53 Z2809 53),(R Z4274 u106 106)⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z5231,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1114,(R Z6866 u47 47),Z1114,Z1114⟩,⟨Z2243,(R Z7527 u94 94),Z2243,Z2243⟩,(R u121 (R u117 Z3148 117) 121)⟩,⟨⟨(R u4 Z339 4),(R Z5848 u62 62),(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1302,(R Z7021 u64 64),Z1302,Z1302⟩,⟨Z2485,(R (R Z7745 u47 47) u94 94),Z2485,Z2485⟩,Z3501⟩,⟨⟨(R u68 Z590 68),Z6274,(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R u65 Z1692 65),Z7179,(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R u124 Z2700 124),Z3775⟩,⟨⟨Z894,Z6578,Z894,Z894⟩,⟨(R u102 Z1971 102),(R Z7367 u47 47),(R u102 Z1971 102),(R u102 Z1971 102)⟩,(R Z2880 u64 64),Z4419⟩⟩,⟨⟨⟨(R u68 Z160 68),(R Z5375 u106 106),(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z1158,Z6910,Z1158,Z1158⟩,⟨(R Z2318 u47 47),(R (R Z7596 u64 64) u94 94),(R Z2318 u47 47),(R Z2318 u47 47)⟩,(R Z3263 u123 123)⟩,⟨⟨(R u68 Z377 68),(R Z5990 u94 94),(R u68 Z377 68),(R u68 Z377 68)⟩,⟨(R (R (R u91 Z1390 91) u92 92) u123 123),Z7047,(R (R (R u91 Z1390 91) u92 92) u123 123),(R (R (R u91 Z1390 91) u92 92) u123 123)⟩,⟨Z2506,Z7783,Z2506,Z2506⟩,Z3583⟩,⟨⟨(R u78 Z683 78),Z6332,(R u78 Z683 78),(R u78 Z683 78)⟩,⟨Z1789,Z7229,Z1789,Z1789⟩,(R u53 Z2736 53),Z3830⟩,⟨⟨(R Z941 u27 27),Z6658,(R Z941 u27 27),(R Z941 u27 27)⟩,⟨(R Z2052 u38 38),(R Z7420 u47 47),(R Z2052 u38 38),(R Z2052 u38 38)⟩,Z2908,Z4624⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4714 u62 62),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u68 Z1006 68),Z6733,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z2147,(R Z7471 u47 47),Z2147,Z2147⟩,(R u121 Z2944 121)⟩,⟨⟨(R u65 Z207 65),(R Z5570 u62 62),(R u65 Z207 65),(R u65 Z207 65)⟩,⟨(R Z1207 u32 32),(R Z6945 u64 64),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨(R u102 (R u78 Z2383 78) 102),(R Z7666 u64 64),(R u102 (R u78 Z2383 78) 102),(R u102 (R u78 Z2383 78) 102)⟩,Z3359⟩,⟨⟨(R Z462 u14 14),Z6094,(R Z462 u14 14),(R Z462 u14 14)⟩,⟨(R Z1498 u94 94),(R Z7106 u64 64),(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨Z2609,(R Z7830 u47 47),Z2609,Z2609⟩,Z3686⟩,⟨⟨(R u15 Z719 15),Z6422,(R u15 Z719 15),(R u15 Z719 15)⟩,⟨(R u68 Z1851 68),(R Z7271 u64 64),(R u68 Z1851 68),(R u68 Z1851 68)⟩,(R u117 Z2780 117),(R Z4150 u106 106)⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R Z5153 u106 106),(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u117 Z1067 117),(R Z6815 u47 47),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z2222,(R Z7500 u64 64),Z2222,Z2222⟩,(R u124 Z3095 124)⟩,⟨⟨(R u102 (R u78 Z269 78) 102),(R (R Z5788 u62 62) u106 106),(R u102 (R u78 Z269 78) 102),(R u102 (R u78 Z269 78) 102)⟩,⟨(R u121 (R u91 Z1265 91) 121),(R (R Z6998 u47 47) u94 94),(R u121 (R u91 Z1265 91) 121),(R u121 (R u91 Z1265 91) 121)⟩,⟨Z2465,(R (R Z7702 u47 47) u92 92),Z2465,Z2465⟩,Z3428⟩,⟨⟨(R u4 Z555 4),Z6174,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R u96 Z1640 96),(R Z7151 u64 64),(R u96 Z1640 96),(R u96 Z1640 96)⟩,Z2666,Z3733⟩,⟨⟨(R u1 Z814 1),(R (R Z6524 u47 47) u92 92),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u117 Z1917 117),(R Z7306 u64 64),(R u117 Z1917 117),(R u117 Z1917 117)⟩,(R u53 Z2820 53),Z4295⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R (R Z5275 u62 62) u106 106),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R Z1124 u94 94),(R Z6878 u47 47),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R Z2267 u60 60),(R Z7538 u64 64),(R Z2267 u60 60),(R Z2267 u60 60)⟩,(R Z3208 u94 94)⟩,⟨⟨(R u4 Z346 4),(R Z5862 u62 62),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1322,(R Z7026 u64 64),Z1322,Z1322⟩,⟨Z2489,(R (R Z7758 u64 64) u94 94),Z2489,Z2489⟩,Z3530⟩,⟨⟨(R u15 Z613 15),(R Z6290 u64 64),(R u15 Z613 15),(R u15 Z613 15)⟩,⟨Z1706,(R Z7187 u64 64),Z1706,Z1706⟩,(R u124 Z2707 124),Z3784⟩,⟨⟨Z901,Z6594,Z901,Z901⟩,⟨(R u102 Z1975 102),(R Z7385 u47 47),(R u102 Z1975 102),(R u102 Z1975 102)⟩,(R Z2885 u64 64),(R Z4552 u103 103)⟩⟩,⟨⟨⟨(R u68 Z164 68),(R Z5388 u62 62),(R u68 Z164 68),(R u68 Z164 68)⟩,⟨Z1163,(R Z6914 u47 47),Z1163,Z1163⟩,⟨Z2325,(R Z7617 u64 64),Z2325,Z2325⟩,(R u96 Z3300 96)⟩,⟨⟨(R u1 Z389 1),Z6006,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R (R Z1415 u27 27) u32 32),(R Z7067 u64 64),(R (R Z1415 u27 27) u32 32),(R (R Z1415 u27 27) u32 32)⟩,⟨(R u57 (R u53 Z2525 53) 57),(R Z7790 u64 64),(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,Z3591⟩,⟨⟨(R u78 Z691 78),(R Z6340 u47 47),(R u78 Z691 78),(R u78 Z691 78)⟩,⟨(R Z1814 u103 103),(R (R Z7245 u47 47) u92 92),(R Z1814 u103 103),(R Z1814 u103 103)⟩,(R u117 Z2740 117),Z3839⟩,⟨⟨(R u91 Z958 91),Z6674,(R u91 Z958 91),(R u91 Z958 91)⟩,⟨(R u102 Z2071 102),(R Z7433 u64 64),(R u102 Z2071 102),(R u102 Z2071 102)⟩,(R u57 Z2916 57),(R Z4643 u62 62)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4730 u62 62),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z1018 u92 92),(R Z6754 u94 94),(R Z1018 u92 92),(R Z1018 u92 92)⟩,⟨Z2157,Z7477,Z2157,Z2157⟩,(R u57 Z2956 57)⟩,⟨⟨(R u65 Z218 65),Z5583,(R u65 Z218 65),(R u65 Z218 65)⟩,⟨(R u96 Z1213 96),Z6952,(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨(R u102 (R u78 Z2394 78) 102),(R Z7679 u47 47),(R u102 (R u78 Z2394 78) 102),(R u102 (R u78 Z2394 78) 102)⟩,Z3380⟩,⟨⟨(R u78 Z472 78),Z6112,(R u78 Z472 78),(R u78 Z472 78)⟩,⟨Z1553,(R (R Z7118 u92 92) u94 94),Z1553,Z1553⟩,⟨Z2623,(R Z7836 u64 64),Z2623,Z2623⟩,Z3696⟩,⟨⟨(R (R u15 Z731 15) u47 47),(R Z6454 u94 94),(R (R u15 Z731 15) u47 47),(R (R u15 Z731 15) u47 47)⟩,⟨(R u68 Z1859 68),Z7279,(R u68 Z1859 68),(R u68 Z1859 68)⟩,(R u117 Z2784 117),(R Z4184 u62 62)⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z5171,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨Z1081,(R Z6826 u47 47),Z1081,Z1081⟩,⟨Z2230,(R Z7509 u47 47),Z2230,Z2230⟩,(R u124 (R (R Z3102 u92 92) u123 123) 124)⟩,⟨⟨(R u15 Z301 15),(R Z5816 u62 62),(R u15 Z301 15),(R u15 Z301 15)⟩,⟨(R u121 (R u91 Z1274 91) 121),(R Z7006 u47 47),(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨(R (R Z2475 u47 47) u64 64),(R (R Z7724 u47 47) u92 92),(R (R Z2475 u47 47) u64 64),(R (R Z2475 u47 47) u64 64)⟩,Z3470⟩,⟨⟨(R u4 Z563 4),Z6202,(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R u96 (R (R Z1653 u92 92) u94 94) 96),(R Z7164 u47 47),(R u96 (R (R Z1653 u92 92) u94 94) 96),(R u96 (R (R Z1653 u92 92) u94 94) 96)⟩,Z2678,Z3739⟩,⟨⟨(R u65 Z849 65),(R Z6538 u94 94),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u102 Z1961 102),Z7334,(R u102 Z1961 102),(R u102 Z1961 102)⟩,(R u117 Z2834 117),Z4311⟩⟩,⟨⟨⟨(R u4 Z147 4),(R Z5301 u62 62),(R u4 Z147 4),(R u4 Z147 4)⟩,⟨(R Z1128 u94 94),Z6895,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z2275,(R (R Z7565 u47 47) u64 64),Z2275,Z2275⟩,(R Z3233 u64 64)⟩,⟨⟨(R u4 Z353 4),Z5954,(R u4 Z353 4),(R u4 Z353 4)⟩,⟨(R (R Z1337 u92 92) u94 94),(R Z7031 u47 47),(R (R Z1337 u92 92) u94 94),(R (R Z1337 u92 92) u94 94)⟩,⟨Z2495,(R (R Z7765 u64 64) u94 94),Z2495,Z2495⟩,Z3547⟩,⟨⟨(R u78 Z632 78),(R Z6306 u92 92),(R u78 Z632 78),(R u78 Z632 78)⟩,⟨(R Z1735 u38 38),(R Z7199 u47 47),(R Z1735 u38 38),(R Z1735 u38 38)⟩,(R u53 Z2721 53),Z3799⟩,⟨⟨Z911,Z6614,Z911,Z911⟩,⟨(R Z2001 u47 47),(R Z7395 u47 47),(R Z2001 u47 47),(R Z2001 u47 47)⟩,Z2899,(R (R Z4582 u62 62) u106 106)⟩⟩,⟨⟨⟨(R u68 Z168 68),(R Z5406 u62 62),(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1172,Z6920,Z1172,Z1172⟩,⟨Z2336,(R Z7626 u64 64),Z2336,Z2336⟩,(R u124 Z3307 124)⟩,⟨⟨(R u65 Z418 65),Z6022,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1447,Z7074,Z1447,Z1447⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z7800 u47 47),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3596⟩,⟨⟨(R (R u78 Z701 78) u94 94),Z6354,(R (R u78 Z701 78) u94 94),(R (R u78 Z701 78) u94 94)⟩,⟨Z1818,(R Z7251 u94 94),Z1818,Z1818⟩,(R u117 Z2744 117),Z3866⟩,⟨⟨(R u4 Z973 4),(R Z6690 u47 47),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z2083,(R (R Z7450 u47 47) u94 94),Z2083,Z2083⟩,(R u57 Z2926 57),(R Z4665 u62 62)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p23134 ok23134)
