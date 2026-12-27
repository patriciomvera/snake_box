import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H3_R1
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
private def s36337 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3424597) (lf 122059750867004) (lf 90117)) (node (lf 88255274378863047984037892) (lf 8486313016404165951532) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 97926681079912863791333380) (lf 1022420480512458788) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15638003880) (lf 6936714443421567451156) (lf 15638003880) (lf 15638003880))) (node (node (lf 1253521) (lf 3408255) (lf 1253521) (lf 1253521)) (node (lf 6862972516324592599178) (lf 9298194936729743179822) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 112713566560397) (lf 127558583386174) (lf 112713566560397) (lf 112713566560397)) (node (lf 974931) (lf 6789194535126662774806) (lf 974931) (lf 974931))) (node (node (lf 14027071633) (lf 14362402902) (lf 14027071633) (lf 14027071633)) (node (lf 11879686313) (lf 981896874993238092) (lf 11879686313) (lf 11879686313)) (node (lf 134704738771093) (lf 7969732107153134878732) (lf 134704738771093) (lf 134704738771093)) (node (lf 14093884496544902529086) (lf 846764695037116448) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 14698143891) (lf 981896874993221660) (lf 14698143891) (lf 14698143891)) (node (lf 11585104751533025091626) (lf 1022425976460066828) (lf 11585104751533025091626) (lf 11585104751533025091626)) (node (lf 14967070923) (lf 7969714093854136991758) (lf 14967070923) (lf 14967070923)) (node (lf 3211559) (lf 936852087726637094) (lf 3211559) (lf 3211559)))) (node (node (node (lf 1335429) (lf 3375457) (lf 127558247841854) (lf 1335429)) (node (lf 88859811120682653817520134) (lf 116559775957036) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 98531217821732469624815622) (lf 114360350171174) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1958115) (lf 6936804515414115024916) (lf 1958115) (lf 1958115))) (node (node (lf 11476787339) (lf 138547391594524) (lf 11476787339) (lf 11476787339)) (node (lf 103915728511141) (lf 12080234548) (lf 103915728511141) (lf 103915728511141)) (node (lf 8707854107422429315212) (lf 14899871843) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 2056371) (lf 8560136009401529499670) (lf 2056371) (lf 2056371))) (node (node (lf 83417800140907063963435012) (lf 1144040758250029158) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 31339638464533) (lf 119853479051342) (lf 31339638464533) (lf 31339638464533)) (node (lf 12618104419007622332438) (lf 936852085981806604) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 3514795) (lf 972891879459455008) (lf 3514795) (lf 3514795))) (node (node (lf 1279039888305586188) (lf 786460) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 68723570810909) (lf 1022435872199081998) (lf 68723570810909) (lf 68723570810909)) (node (lf 1144036915530088606) (lf 7969786151448175050766) (lf 1144036915530088606) (lf 1144036915530088606)) (node (lf 3309873) (lf 8560118009296671146032) (lf 3309873) (lf 3309873)))) (node (node (node (lf 565253) (lf 3309929) (lf 127558248792168) (lf 565253)) (node (lf 3825541157) (lf 810743594062610478) (lf 3825541157) (lf 3825541157)) (node (lf 7047159881) (lf 124809335144496) (lf 7047159881) (lf 7047159881)) (node (lf 7315693645) (lf 8560172037099036901396) (lf 7315693645) (lf 7315693645))) (node (node (lf 918828891447050372) (lf 11677319175) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 26941189349415) (lf 13690830902) (lf 26941189349415) (lf 26941189349415)) (node (lf 6107603027) (lf 990869992742436876) (lf 6107603027) (lf 6107603027)) (node (lf 2023543) (lf 6493992592248802672672) (lf 2023543) (lf 2023543))) (node (node (lf 84023517546404981246148614) (lf 95661135872028) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 134702322458773) (lf 119861129461846) (lf 134702322458773) (lf 134702322458773)) (node (lf 9076798002144061571222) (lf 1044949472155336716) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 3260687) (lf 8560081973902582349860) (lf 3260687) (lf 3260687))) (node (node (lf 88521357582479) (lf 8043564129339985739806) (lf 88521357582479) (lf 88521357582479)) (node (lf 34638576082975) (lf 1044959918052671508) (lf 34638576082975) (lf 34638576082975)) (node (lf 107598678076773038304280612) (lf 999906878945787918) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3473723) (lf 1044949474571255856) (lf 3473723) (lf 3473723)))) (node (node (node (lf 204807) (lf 3424627) (lf 204807) (lf 204807)) (node (lf 1400875) (lf 9297996778346138517550) (lf 1400875) (lf 1400875)) (node (lf 13758980291) (lf 891816086956720188) (lf 13758980291) (lf 13758980291)) (node (lf 8523735119) (lf 7305631311597431685142) (lf 8523735119) (lf 8523735119))) (node (node (lf 783713206178758790) (lf 13690830855) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 131403384938639) (lf 1135009369000886330) (lf 131403384938639) (lf 131403384938639)) (node (lf 1744981) (lf 675616914080448524) (lf 1744981) (lf 1744981)) (node (lf 2056411) (lf 6789194540624220913696) (lf 2056411) (lf 2056411))) (node (node (lf 3825410069) (lf 112155286749212) (lf 3825410069) (lf 3825410069)) (node (lf 93696104730988573316399126) (lf 16912449636) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 977398781112287384) (lf 6124994650483552600078) (lf 977398781112287384) (lf 977398781112287384)) (node (lf 3490077) (lf 122059750670372) (lf 3490077) (lf 3490077))) (node (node (lf 10805829785) (lf 10604019742) (lf 10805829785) (lf 10805829785)) (node (lf 1515681) (lf 1022413883174158368) (lf 1515681) (lf 1515681)) (node (lf 9076843046387410583718) (lf 999881590580625428) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3162439) (lf 122059750834232) (lf 3162439) (lf 3162439))))) (node (node (node (node (lf 155655) (lf 3424599) (lf 1044957171957956668) (lf 155655)) (node (lf 99517413531813) (lf 837764092583657516) (lf 99517413531813) (lf 99517413531813)) (node (lf 117111478853827) (lf 124808529739812) (lf 117111478853827) (lf 117111478853827)) (node (lf 909411) (lf 990882087907393556) (lf 909411) (lf 909411))) (node (node (lf 1646745) (lf 3539327) (lf 1646745) (lf 1646745)) (node (lf 26941055082509) (lf 9372080992216517935150) (lf 26941055082509) (lf 26941055082509)) (node (lf 114912724033677) (lf 124809335308356) (lf 114912724033677) (lf 114912724033677)) (node (lf 679987) (lf 999895884366217238) (lf 679987) (lf 679987))) (node (node (lf 1543675923) (lf 14630838362) (lf 1543675923) (lf 1543675923)) (node (lf 3691421747) (lf 117661435084876) (lf 3691421747) (lf 3691421747)) (node (lf 134704470204565) (lf 990883186882166796) (lf 134704470204565) (lf 134704470204565)) (node (lf 17114783983) (lf 8560136014899087638560) (lf 17114783983) (lf 17114783983))) (node (node (lf 14698373267) (lf 6711525404) (lf 14698373267) (lf 14698373267)) (node (lf 12685107371) (lf 124809469067276) (lf 12685107371) (lf 12685107371)) (node (lf 139103053766861) (lf 936838891976294414) (lf 139103053766861) (lf 139103053766861)) (node (lf 3375405) (lf 114360349868070) (lf 3375405) (lf 3375405)))) (node (node (node (lf 1335431) (lf 3514795) (lf 122060556238916) (lf 1335431)) (node (lf 127005338427555) (lf 9371927868729675431980) (lf 127005338427555) (lf 127005338427555)) (node (lf 127008023044291) (lf 124809469280294) (lf 127008023044291) (lf 127008023044291)) (node (lf 1859787) (lf 999900282278576148) (lf 1859787) (lf 1859787))) (node (node (lf 1155085) (lf 837764097751072812) (lf 1155085) (lf 1155085)) (node (lf 130304007577741) (lf 117659824472116) (lf 130304007577741) (lf 130304007577741)) (node (lf 12322920480632667160590) (lf 124809469689944) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 9224480056518695862450) (lf 1044917583901868054) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 117110136283283) (lf 1144052852743716988) (lf 117110136283283) (lf 117110136283283)) (node (lf 93091568025196665124454420) (lf 819278) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 122610110881991) (lf 8560136003903971360780) (lf 122610110881991) (lf 122610110881991)) (node (lf 3227913) (lf 990910676015448096) (lf 3227913) (lf 3227913))) (node (node (lf 1302559) (lf 139646433263644) (lf 1302559) (lf 1302559)) (node (lf 12685107373) (lf 1022399588717477908) (lf 12685107373) (lf 12685107373)) (node (lf 193520556769312) (lf 828740400922951694) (lf 193520556769312) (lf 193520556769312)) (node (lf 3408183) (lf 936852088397725744) (lf 3408183) (lf 3408183)))) (node (node (node (lf 1613957) (lf 3506539) (lf 1613957) (lf 1613957)) (node (lf 7046897705) (lf 8043591159733843034158) (lf 7046897705) (lf 7046897705)) (node (lf 15638012103) (lf 846777891659677752) (lf 15638012103) (lf 15638012103)) (node (lf 7315497005) (lf 120960238911508) (lf 7315497005) (lf 7315497005))) (node (node (lf 43432789811215) (lf 12080685108) (lf 43432789811215) (lf 43432789811215)) (node (lf 34637904994319) (lf 14362001462) (lf 34637904994319) (lf 34637904994319)) (node (lf 5839151171) (lf 6124985642184786214924) (lf 5839151171) (lf 5839151171)) (node (lf 7986798679) (lf 936838893184253984) (lf 7986798679) (lf 7986798679))) (node (node (lf 118208171532435) (lf 98959670804508) (lf 118208171532435) (lf 118208171532435)) (node (lf 9002839869819446395028) (lf 138552827412566) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1777753) (lf 1044956069225103372) (lf 1777753) (lf 1777753)) (node (lf 3227925) (lf 8560118002699601379364) (lf 3227925) (lf 3227925))) (node (node (lf 14966579351) (lf 9297969747952281223198) (lf 14966579351) (lf 14966579351)) (node (lf 69823216672815) (lf 1022418280549646358) (lf 69823216672815) (lf 69823216672815)) (node (lf 108203214782563847118798918) (lf 1044949472289554446) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3277117) (lf 1044957171152650288) (lf 3277117) (lf 3277117)))) (node (node (node (lf 335897) (lf 3449251) (lf 335897) (lf 335897)) (node (lf 3959808043) (lf 11677581358) (lf 3959808043) (lf 3959808043)) (node (lf 14698504331) (lf 1022435875286089788) (lf 14698504331) (lf 14698504331)) (node (lf 16040911023) (lf 999887088273063958) (lf 16040911023) (lf 16040911023))) (node (node (lf 3288473615) (lf 1089614) (lf 3288473615) (lf 3288473615)) (node (lf 1071953480082866318) (lf 119859250413626) (lf 1071953480082866318) (lf 1071953480082866318)) (node (lf 12544308434414017740820) (lf 6125039685380314759180) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 14020088513050675347516) (lf 7969786161343779700768) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 5973155865) (lf 119852807667740) (lf 5973155865) (lf 5973155865)) (node (lf 11511025036863824265240) (lf 139654889193596) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 119311240331416) (lf 7305586271203111387150) (lf 119311240331416) (lf 119311240331416)) (node (lf 3490079) (lf 1044957170347343908) (lf 3490079) (lf 3490079))) (node (node (lf 2617548835) (lf 6641611587432091074604) (lf 2617548835) (lf 2617548835)) (node (lf 4765294659) (lf 124805307678752) (lf 4765294659) (lf 4765294659)) (node (lf 57731273498697) (lf 6493974571253223391252) (lf 57731273498697) (lf 57731273498697)) (node (lf 3342663) (lf 1044956072177893432) (lf 3342663) (lf 3342663))))) (node (node (node (node (lf 286731) (lf 3342681) (lf 122059078811710) (lf 286731)) (node (lf 810742502000967812) (lf 102266124582956) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 918844288368394372) (lf 124809469263908) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 811051) (lf 747678906165018644) (lf 811051) (lf 811051))) (node (node (lf 1006739467) (lf 116557158711324) (lf 1006739467) (lf 1006739467)) (node (lf 90673421184014633310388236) (lf 7822257255745224917044) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 130306960629957) (lf 1022435875957178438) (lf 130306960629957) (lf 130306960629957)) (node (lf 2007267) (lf 7969822184643240591382) (lf 2007267) (lf 2007267))) (node (node (lf 14161191059) (lf 1106016) (lf 14161191059) (lf 14161191059)) (node (lf 12148170915) (lf 1144026463994642508) (lf 12148170915) (lf 12148170915)) (node (lf 9002984002601856041108) (lf 7969786150348663422988) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 2089213) (lf 1044923081460006944) (lf 2089213) (lf 2089213))) (node (node (lf 119859250970770) (lf 116554944118812) (lf 119859250970770) (lf 119859250970770)) (node (lf 33539064504365) (lf 1022408384407977998) (lf 33539064504365) (lf 33539064504365)) (node (lf 138553297944780) (lf 936839991487938574) (lf 138553297944780) (lf 138553297944780)) (node (lf 3359023) (lf 120960239058982) (lf 3359023) (lf 3359023)))) (node (node (node (lf 1597579) (lf 3457381) (lf 122060556255302) (lf 1597579)) (node (lf 1035923583082487942) (lf 1144008871808598060) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 1035945575462789254) (lf 1022420481317765168) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 1663147) (lf 990895282047123476) (lf 1663147) (lf 1663147))) (node (node (lf 81000833945388945089052676) (lf 11543814188) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 130304812884109) (lf 12080414772) (lf 130304812884109) (lf 130304812884109)) (node (lf 14027423944) (lf 127558584336488) (lf 14027423944) (lf 14027423944)) (node (lf 8389566517) (lf 8560181045397803286550) (lf 8389566517) (lf 8389566517))) (node (node (lf 7822230218758660702340) (lf 810742494416699420) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 103915996995733) (lf 117661971955796) (lf 103915996995733) (lf 103915996995733)) (node (lf 119311441649815) (lf 1044912086343729164) (lf 119311441649815) (lf 119311441649815)) (node (lf 3178765) (lf 1044957170078908448) (lf 3178765) (lf 3178765))) (node (node (lf 34636696838159) (lf 1144052852273938460) (lf 34636696838159) (lf 34636696838159)) (node (lf 12685058221) (lf 1022418280415428628) (lf 12685058221) (lf 12685058221)) (node (lf 827491) (lf 990895281644470286) (lf 827491) (lf 827491)) (node (lf 3178809) (lf 8560136023695180660784) (lf 3178809) (lf 3178809)))) (node (node (node (lf 319495) (lf 3408241) (lf 319495) (lf 319495)) (node (lf 15637749927) (lf 9371756733043346669614) (lf 15637749927) (lf 15637749927)) (node (lf 14564335817) (lf 124808529903672) (lf 14564335817) (lf 14564335817)) (node (lf 138554371571884) (lf 999917874464882708) (lf 138554371571884) (lf 138554371571884))) (node (node (lf 81605370651179753903570950) (lf 138547391594550) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 91277957880799342247591950) (lf 126450683117622) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 14295916739) (lf 666609714825691148) (lf 14295916739) (lf 14295916739)) (node (lf 17114783959) (lf 6494001599448057430048) (lf 17114783959) (lf 17114783959))) (node (node (lf 963857191877664902) (lf 981883680853491740) (lf 963857191877664902) (lf 963857191877664902)) (node (lf 34638441930775) (lf 126458467762266) (lf 34638441930775) (lf 34638441930775)) (node (lf 53332287332425) (lf 6493920524759159963662) (lf 53332287332425) (lf 53332287332425)) (node (lf 3162391) (lf 990895283120865316) (lf 3162391) (lf 3162391))) (node (node (lf 1318945) (lf 102265185058846) (lf 1318945) (lf 1318945)) (node (lf 11732696719070832476190) (lf 1022425977131155478) (lf 11732696719070832476190) (lf 11732696719070832476190)) (node (lf 135805324288199) (lf 1044957168870948878) (lf 135805324288199) (lf 135805324288199)) (node (lf 3309887) (lf 999902483717783608) (lf 3309887) (lf 3309887)))) (node (node (node (lf 1187975) (lf 3391869) (lf 1187975) (lf 1187975)) (node (lf 11611234467) (lf 119858445107246) (lf 11611234467) (lf 11611234467)) (node (lf 1495237412451287052) (lf 124809469460540) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 1657385143260479536) (lf 738672806421889046) (lf 1657385143260479536) (lf 1657385143260479536))) (node (node (lf 9731956877) (lf 14228168788) (lf 9731956877) (lf 9731956877)) (node (lf 3288719405) (lf 1144016568389992506) (lf 3288719405) (lf 3288719405)) (node (lf 121510330785989) (lf 936836692818788364) (lf 121510330785989) (lf 121510330785989)) (node (lf 16980549853) (lf 6936804522011184791584) (lf 16980549853) (lf 16980549853))) (node (node (lf 14563877015) (lf 138546787041308) (lf 14563877015) (lf 14563877015)) (node (lf 1405154423310975000) (lf 1022399588180606988) (lf 1405154423310975000) (lf 1405154423310975000)) (node (lf 190223699632202) (lf 8559964868217642598414) (lf 190223699632202) (lf 190223699632202)) (node (lf 3244321) (lf 990888686185218086) (lf 3244321) (lf 3244321))) (node (node (lf 11476983971) (lf 9297942734051098345516) (lf 11476983971) (lf 11476983971)) (node (lf 13624729795) (lf 1022435873407041568) (lf 13624729795) (lf 13624729795)) (node (lf 7047258185) (lf 936836693355659284) (lf 7047258185) (lf 7047258185)) (node (lf 3457357) (lf 120958896029756) (lf 3457357) (lf 3457357))))) (node (node (node (node (lf 548899) (lf 3473755) (lf 127557308317758) (lf 548899)) (node (lf 30239724199971) (lf 981879282807193644) (lf 30239724199971) (lf 30239724199971)) (node (lf 1630279) (lf 846767996055027750) (lf 1630279) (lf 1630279)) (node (lf 1941731) (lf 792714902438805524) (lf 1941731) (lf 1941731))) (node (node (lf 1155211) (lf 229381) (lf 1155211) (lf 1155211)) (node (lf 97318390292621) (lf 9297996781644673400884) (lf 97318390292621) (lf 97318390292621)) (node (lf 8707854109071898132676) (lf 124809066971224) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 2023635) (lf 7231970436092025864214) (lf 2023635) (lf 2023635))) (node (node (lf 1466515) (lf 15436128358) (lf 1466515) (lf 1466515)) (node (lf 837768498751226002) (lf 139651667968076) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 48934106488855) (lf 936849886958518284) (lf 48934106488855) (lf 48934106488855)) (node (lf 3227907) (lf 8560172043696106668064) (lf 3227907) (lf 3227907))) (node (node (lf 18143888187405) (lf 14362001436) (lf 18143888187405) (lf 18143888187405)) (node (lf 68723570860077) (lf 1022424877082640398) (lf 68723570860077) (lf 68723570860077)) (node (lf 140202699612319) (lf 6789194530728616263694) (lf 140202699612319) (lf 140202699612319)) (node (lf 3506479) (lf 1044956070969933862) (lf 3506479) (lf 3506479)))) (node (node (node (lf 7158066364012550996100) (lf 3457383) (lf 14899970256) (lf 7158066364012550996100)) (node (lf 3288670247) (lf 9371981911925203976236) (lf 3288670247) (lf 3288670247)) (node (lf 5973286983) (lf 114361021259824) (lf 5973286983) (lf 5973286983)) (node (lf 1024109) (lf 120956211675156) (lf 1024109) (lf 1024109))) (node (node (lf 112711552868493) (lf 1135001673158066220) (lf 112711552868493) (lf 112711552868493)) (node (lf 8707709976289488486540) (lf 139650057355316) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 14027391120) (lf 6493893502061884063756) (lf 14027391120) (lf 14027391120)) (node (lf 16980549845) (lf 999917874599100438) (lf 16980549845) (lf 16980549845))) (node (node (lf 47832446984211) (lf 1035922479140667420) (lf 47832446984211) (lf 47832446984211)) (node (lf 101716973625493) (lf 14227898452) (lf 101716973625493) (lf 101716973625493)) (node (lf 135804653068487) (lf 999907978323214348) (lf 135804653068487) (lf 135804653068487)) (node (lf 3293453) (lf 6936768495413189017636) (lf 3293453) (lf 3293453))) (node (node (lf 1288063580368977934) (lf 9297933719155262193694) (lf 1288063580368977934) (lf 1288063580368977934)) (node (lf 1135011022429913260) (lf 1022425976996937748) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 1892579) (lf 120955809021966) (lf 1892579) (lf 1892579)) (node (lf 3309881) (lf 1044931877553029168) (lf 3309881) (lf 3309881)))) (node (node (node (lf 1368199) (lf 3506545) (lf 1368199) (lf 1368199)) (node (lf 12416589993) (lf 11677384750) (lf 12416589993) (lf 12416589993)) (node (lf 5302231115) (lf 1044959920468590648) (lf 5302231115) (lf 5302231115)) (node (lf 909391) (lf 6125039690877872898070) (lf 909391) (lf 909391))) (node (node (lf 6420178585566483398790) (lf 1135009369605242938) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 97318524510351) (lf 16912449590) (lf 97318524510351) (lf 97318524510351)) (node (lf 14430134419) (lf 990873291277369356) (lf 14430134419) (lf 14430134419)) (node (lf 1007707) (lf 936839992695898144) (lf 1007707) (lf 1007707))) (node (node (lf 2214797335) (lf 12080021532) (lf 2214797335) (lf 2214797335)) (node (lf 93694038668630720082395158) (lf 15435874400) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 12691792317210304249880) (lf 7969660050658608447502) (lf 12691792317210304249880) (lf 12691792317210304249880)) (node (lf 3293463) (lf 122056797044772) (lf 3293463) (lf 3293463))) (node (node (lf 53328528777241) (lf 116558836432926) (lf 53328528777241) (lf 53328528777241)) (node (lf 1548465) (lf 124809469149206) (lf 1548465) (lf 1548465)) (node (lf 131407143297191) (lf 675621312126959636) (lf 131407143297191) (lf 131407143297191)) (node (lf 3195205) (lf 122058139222072) (lf 3195205) (lf 3195205)))) (node (node (node (lf 1187973) (lf 3506557) (lf 1187973) (lf 1187973)) (node (lf 12550791339) (lf 11677728814) (lf 12550791339) (lf 12550791339)) (node (lf 114912724082885) (lf 124807857881150) (lf 114912724082885) (lf 114912724082885)) (node (lf 958563) (lf 7305658333195195957270) (lf 958563) (lf 958563))) (node (node (lf 10805715085) (lf 1035945571099918422) (lf 10805715085) (lf 10805715085)) (node (lf 11215841098488869093392) (lf 126456320278586) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 134705007239381) (lf 6493992581253686394892) (lf 134705007239381) (lf 134705007239381)) (node (lf 16980353213) (lf 7969822190140798730272) (lf 16980353213) (lf 16980353213))) (node (node (lf 12416458905) (lf 12482723868) (lf 12416458905) (lf 12416458905)) (node (lf 1531963) (lf 1022418279878557708) (lf 1531963) (lf 1531963)) (node (lf 14967087323) (lf 6789122473134578204686) (lf 14967087323) (lf 14967087323)) (node (lf 3227941) (lf 936849888703348774) (lf 3227941) (lf 3227941))) (node (node (lf 1351717) (lf 810742496161595436) (lf 1351717) (lf 1351717)) (node (lf 46734412161093) (lf 1022408385884373028) (lf 46734412161093) (lf 46734412161093)) (node (lf 15638249640) (lf 8560009907512451268628) (lf 15638249640) (lf 15638249640)) (node (lf 3440975) (lf 936857586761252924) (lf 3440975) (lf 3440975)))))) (node (node (node (node (node (lf 155653) (lf 3473749) (lf 1044949475376562236) (lf 155653)) (node (lf 88255274414891845003001860) (lf 98967589650476) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 97926681115941660810297348) (lf 1022424878559035428) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 909421) (lf 738671706910261268) (lf 909421) (lf 909421))) (node (node (lf 1384593) (lf 3441023) (lf 1384593) (lf 1384593)) (node (lf 1417261) (lf 9371981913024715604014) (lf 1417261) (lf 1417261)) (node (lf 121509793849485) (lf 1022425980218163268) (lf 121509793849485) (lf 121509793849485)) (node (lf 974899) (lf 6936768487716607623190) (lf 974899) (lf 974899))) (node (node (lf 14027202705) (lf 14630469637) (lf 14027202705) (lf 14027202705)) (node (lf 11879686289) (lf 13690847308) (lf 11879686289) (lf 11879686289)) (node (lf 134705007206597) (lf 999889286625263628) (lf 134705007206597) (lf 134705007206597)) (node (lf 1720444884832141374) (lf 936852087323983904) (lf 1720444884832141374) (lf 1720444884832141374))) (node (node (lf 12550660235) (lf 13690830876) (lf 12550660235) (lf 12550660235)) (node (lf 11585104750433446281258) (lf 124808529543180) (lf 11585104750433446281258) (lf 11585104750433446281258)) (node (lf 9224371956933029675210) (lf 990879888481452046) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3227943) (lf 990895283255083046) (lf 3227943) (lf 3227943)))) (node (node (node (lf 1597573) (lf 3408225) (lf 936857587298123844) (lf 1597573)) (node (lf 88859811120685952419553286) (lf 117659287601196) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 98531217821735768159698950) (lf 124808529756198) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 2056431) (lf 936849887495389204) (lf 2056431) (lf 2056431))) (node (node (lf 13624270987) (lf 10604290078) (lf 13624270987) (lf 13624270987)) (node (lf 97318390243469) (lf 1135006070466002996) (lf 97318390243469) (lf 97318390243469)) (node (lf 8707854109071898083468) (lf 15235530960) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 1859795) (lf 114359276126230) (lf 1859795) (lf 1859795))) (node (node (lf 83418980732527781374738436) (lf 16912523388) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 33538661720085) (lf 14630469710) (lf 33538661720085) (lf 33538661720085)) (node (lf 122610110882003) (lf 7969840193544191967244) (lf 122610110882003) (lf 122610110882003)) (node (lf 3383707) (lf 120960239009824) (lf 3383707) (lf 3383707))) (node (node (lf 1279055281669775380) (lf 138546787385372) (lf 1279055281669775380) (lf 1279055281669775380)) (node (lf 68723570745373) (lf 124809334865934) (lf 68723570745373) (lf 68723570745373)) (node (lf 139652943790238) (lf 990888684574605326) (lf 139652943790238) (lf 139652943790238)) (node (lf 3375413) (lf 846773491130138672) (lf 3375413) (lf 3375413)))) (node (node (node (lf 1155205) (lf 3359083) (lf 1155205) (lf 1155205)) (node (lf 7046766629) (lf 6862999539014284247086) (lf 7046766629) (lf 7046766629)) (node (lf 13490512069) (lf 138003474677808) (lf 13490512069) (lf 13490512069)) (node (lf 7315693613) (lf 936857584076898324) (lf 7315693613) (lf 7315693613))) (node (node (lf 918828891648401540) (lf 1135002772535476270) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 26941189349391) (lf 639030) (lf 26941189349391) (lf 26941189349391)) (node (lf 5704933443) (lf 999877191997177868) (lf 5704933443) (lf 5704933443)) (node (lf 8523800679) (lf 6789140497428692369440) (lf 8523800679) (lf 8523800679))) (node (node (lf 84023517546408279848181766) (lf 11677319196) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 6936804533563976614036) (lf 14362083414) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 9076770979996205891734) (lf 990910674673270796) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 3293455) (lf 6936804524210208047140) (lf 3293455) (lf 3293455))) (node (node (lf 122606352326807) (lf 95668115193886) (lf 122606352326807) (lf 122606352326807)) (node (lf 69823216705583) (lf 1022405086409916438) (lf 69823216705583) (lf 69823216705583)) (node (lf 107598678076771388835266596) (lf 999907978457432078) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3506491) (lf 999917876343930928) (lf 3506491) (lf 3506491)))) (node (node (node (lf 204817) (lf 3473779) (lf 204817) (lf 204817)) (node (lf 3154485291) (lf 9371783754641110941742) (lf 3154485291) (lf 3154485291)) (node (lf 14698520779) (lf 114361826566204) (lf 14698520779) (lf 14698520779)) (node (lf 8523735087) (lf 936836693489877014) (lf 8523735087) (lf 8523735087))) (node (node (lf 1187857) (lf 1135019265209892940) (lf 1187857) (lf 1187857)) (node (lf 792729753094504590) (lf 1144016568389845050) (lf 792729753094504590) (lf 792729753094504590)) (node (lf 48933972254741) (lf 936831195260567564) (lf 48933972254741) (lf 48933972254741)) (node (lf 2056379) (lf 6936768493214165762080) (lf 2056379) (lf 2056379))) (node (node (lf 5972893717) (lf 5234933788) (lf 5972893717) (lf 5972893717)) (node (lf 1515577) (lf 17046683748) (lf 1515577) (lf 1515577)) (node (lf 119311374647448) (lf 6493929531958414721038) (lf 119311374647448) (lf 119311374647448)) (node (lf 3522845) (lf 1044949473765949476) (lf 3522845) (lf 3522845))) (node (node (lf 10805829777) (lf 126454441230366) (lf 10805829777) (lf 10805829777)) (node (lf 1450145) (lf 1022418281220735008) (lf 1450145) (lf 1450145)) (node (lf 9076870067985174806694) (lf 8559964871516177481748) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3211591) (lf 1044949475108126776) (lf 3211591) (lf 3211591))))) (node (node (node (node (lf 286727) (lf 3490135) (lf 114362363183166) (lf 286727)) (node (lf 6641602578041397330052) (lf 11543167020) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 117111747289283) (lf 114360216150052) (lf 117111747289283) (lf 117111747289283)) (node (lf 909387) (lf 8560027921910960783380) (lf 909387) (lf 909387))) (node (node (lf 1646761) (lf 86870344319004) (lf 1646761) (lf 1646761)) (node (lf 33538393350157) (lf 837768490630168628) (lf 33538393350157) (lf 33538393350157)) (node (lf 130306960662733) (lf 124809469526084) (lf 130306960662733) (lf 130306960662733)) (node (lf 111830139851395718072385586) (lf 6936804516513626652694) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 10134659219) (lf 786437) (lf 10134659219) (lf 10134659219)) (node (lf 3959857203) (lf 119860458373196) (lf 3959857203) (lf 3959857203)) (node (lf 9003002018649834406084) (lf 6936768482219049484300) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 17114783967) (lf 114359947214880) (lf 17114783967) (lf 17114783967))) (node (node (lf 14698373259) (lf 639004) (lf 14698373259) (lf 14698373259)) (node (lf 12550824107) (lf 1044959917515800588) (lf 12550824107) (lf 12550824107)) (node (lf 139103053717709) (lf 999889286759481358) (lf 139103053717709) (lf 139103053717709)) (node (lf 3440941) (lf 120957419634726) (lf 3440941) (lf 3440941)))) (node (node (node (lf 1597575) (lf 3375461) (lf 972891882009591878) (lf 1597575)) (node (lf 783718705347707014) (lf 1035922479141093420) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 963880284776317062) (lf 1044959919260631078) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 1859755) (lf 8560117993903508357140) (lf 1859755) (lf 1859755))) (node (node (lf 42333143965709) (lf 918828890909671468) (lf 42333143965709) (lf 42333143965709)) (node (lf 103915460010125) (lf 119858847760436) (lf 103915460010125) (lf 103915460010125)) (node (lf 1504262753983479822) (lf 1044959922616074328) (lf 1504262753983479822) (lf 1504262753983479822)) (node (lf 2007157) (lf 936856484699471894) (lf 2007157) (lf 2007157))) (node (node (lf 117110136316053) (lf 86865042718748) (lf 117110136316053) (lf 117110136316053)) (node (lf 101716973740197) (lf 15435874382) (lf 101716973740197) (lf 101716973740197)) (node (lf 135804653084887) (lf 114358605037580) (lf 135804653084887) (lf 135804653084887)) (node (lf 3260681) (lf 999917875270189088) (lf 3260681) (lf 3260681))) (node (node (lf 18144022421519) (lf 15435874332) (lf 18144022421519) (lf 18144022421519)) (node (lf 16980091067) (lf 1022405086275698708) (lf 16980091067) (lf 16980091067)) (node (lf 23623114784) (lf 999900281875922958) (lf 23623114784) (lf 23623114784)) (node (lf 3424567) (lf 7969840213335401267248) (lf 3424567) (lf 3424567)))) (node (node (node (lf 1105927) (lf 3539307) (lf 1105927) (lf 1105927)) (node (lf 11342766245) (lf 8486313017503677579310) (lf 11342766245) (lf 11342766245)) (node (lf 14027399365) (lf 1022420481854636088) (lf 14027399365) (lf 14027399365)) (node (lf 16980484301) (lf 122059750539284) (lf 16980484301) (lf 16980484301))) (node (node (lf 43432789794827) (lf 12080701492) (lf 43432789794827) (lf 43432789794827)) (node (lf 34637770743823) (lf 14630469686) (lf 34637770743823) (lf 34637770743823)) (node (lf 5839151123) (lf 6493920523659648335884) (lf 5839151123) (lf 5839151123)) (node (lf 7986798647) (lf 990882088712699936) (lf 7986798647) (lf 7986798647))) (node (node (lf 711652314142883974) (lf 837768490630152220) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 9002857884217955877012) (lf 139652339056726) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 53332287348821) (lf 1044957168736731148) (lf 53332287348821) (lf 53332287348821)) (node (lf 3277077) (lf 846766894060372004) (lf 3277077) (lf 3277077))) (node (node (lf 14966579343) (lf 918821190502891550) (lf 14966579343) (lf 14966579343)) (node (lf 69823216672799) (lf 846759199962005526) (lf 69823216672799) (lf 69823216672799)) (node (lf 108203214782563847118798886) (lf 999917874062229518) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3162431) (lf 846777889176649784) (lf 3162431) (lf 3162431)))) (node (node (node (lf 598041) (lf 3187075) (lf 598041) (lf 598041)) (node (lf 3959775267) (lf 1144009971320078382) (lf 3959775267) (lf 3959775267)) (node (lf 981896882577490058) (lf 120958896332860) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 17114718383) (lf 8560009908611962896406) (lf 17114718383) (lf 17114718383))) (node (node (lf 2214731789) (lf 638983) (lf 2214731789) (lf 2214731789)) (node (lf 1071953480082833550) (lf 9371927876426256826426) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 121510599237843) (lf 6493974566855176880140) (lf 121510599237843) (lf 121510599237843)) (node (lf 1711436586065756220) (lf 990888685782564896) (lf 1711436586065756220) (lf 1711436586065756220))) (node (node (lf 10268893333) (lf 6442893340) (lf 10268893333) (lf 10268893333)) (node (lf 1405154423445291032) (lf 138001326563388) (lf 1405154423445291032) (lf 1405154423445291032)) (node (lf 1794139) (lf 936831195394785294) (lf 1794139) (lf 1794139)) (node (lf 3522847) (lf 6789194543922755797030) (lf 3522847) (lf 3522847))) (node (node (lf 11208532131) (lf 783720896786710572) (lf 11208532131) (lf 11208532131)) (node (lf 13356277955) (lf 1022424878290599968) (lf 13356277955) (lf 13356277955)) (node (lf 57731273498665) (lf 6789122476433113088020) (lf 57731273498665) (lf 57731273498665)) (node (lf 3375437) (lf 1044957171689521208) (lf 3375437) (lf 3375437))))) (node (node (node (node (lf 548875) (lf 3359067) (lf 118761215164478) (lf 548875)) (node (lf 810742502202318980) (lf 9297996777246626889772) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 954873085387358340) (lf 1044959919126413348) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 614443) (lf 936839991890591764) (lf 614443) (lf 614443))) (node (node (lf 2885787659) (lf 117656804573212) (lf 2885787659) (lf 2885787659)) (node (lf 90673421238059478307651596) (lf 8043618184630142189620) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 121509793800333) (lf 124809335324742) (lf 121509793800333) (lf 121509793800333)) (node (lf 2007251) (lf 990893083158052886) (lf 2007251) (lf 2007251))) (node (node (lf 1237139) (lf 1089636) (lf 1237139) (lf 1237139)) (node (lf 12148170899) (lf 13691027532) (lf 12148170899) (lf 12148170899)) (node (lf 9003002017000365523092) (lf 990888684440387596) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 2081020) (lf 7305793446681575456800) (lf 2081020) (lf 2081020))) (node (node (lf 119859250970762) (lf 1035944469373550620) (lf 119859250970762) (lf 119859250970762)) (node (lf 33539064504349) (lf 1022413881966198798) (lf 33539064504349) (lf 33539064504349)) (node (lf 138553297895628) (lf 990883187016384526) (lf 138553297895628) (lf 138553297895628)) (node (lf 3408175) (lf 122059750686758) (lf 3408175) (lf 3408175)))) (node (node (node (lf 1335443) (lf 3359079) (lf 120960776274008) (lf 1335443)) (node (lf 1035923583015338118) (lf 11543543852) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1035945575395639430) (lf 1130506872374657072) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 9224444023323630321834) (lf 999902481301864468) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 81000834017446539126980612) (lf 11543085063) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 6936768500368374268044) (lf 1144013269855141940) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 114912656949392) (lf 127558584352872) (lf 114912656949392) (lf 114912656949392)) (node (lf 7852564565) (lf 120960238927894) (lf 7852564565) (lf 7852564565))) (node (node (lf 954862087049461892) (lf 94561624227868) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 99517816152213) (lf 9371909876321398472788) (lf 99517816152213) (lf 99517816152213)) (node (lf 135804250415255) (lf 936856484028383244) (lf 135804250415255) (lf 135804250415255)) (node (lf 3195149) (lf 6936723459416915230756) (lf 3195149) (lf 3195149))) (node (node (lf 1288047087694561294) (lf 6641602572536254922782) (lf 1288047087694561294) (lf 1288047087694561294)) (node (lf 16980091061) (lf 846758100450377748) (lf 16980091061) (lf 16980091061)) (node (lf 843875) (lf 999902480899211278) (lf 843875) (lf 843875)) (node (lf 3211577) (lf 114361020956720) (lf 3211577) (lf 3211577)))) (node (node (node (lf 581639) (lf 3441009) (lf 581639) (lf 581639)) (node (lf 11879653541) (lf 837765192095285294) (lf 11879653541) (lf 11879653541)) (node (lf 15638077641) (lf 1022435875017654328) (lf 15638077641) (lf 15638077641)) (node (lf 1957999) (lf 122060555845652) (lf 1957999) (lf 1957999))) (node (node (lf 81605370723237347941498886) (lf 139647037456438) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 91277957943850287122169870) (lf 819254) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 14295916691) (lf 7231790286609372577804) (lf 14295916691) (lf 14295916691)) (node (lf 16577781975) (lf 6789149504627947126816) (lf 16577781975) (lf 16577781975))) (node (node (lf 963857191810515078) (lf 98962489376796) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 31339772698647) (lf 138553095848026) (lf 31339772698647) (lf 31339772698647)) (node (lf 53332287332377) (lf 6936642382528994508814) (lf 53332287332377) (lf 53332287332377)) (node (lf 3211543) (lf 999902482375606308) (lf 3211543) (lf 3211543))) (node (node (lf 53328528793629) (lf 9371783745845017919518) (lf 53328528793629) (lf 53328528793629)) (node (lf 11732696719070564040734) (lf 124808529625110) (lf 11732696719070564040734) (lf 11732696719070564040734)) (node (lf 135805324288167) (lf 5903633724897170210836) (lf 135805324288167) (lf 135805324288167)) (node (lf 3350935) (lf 8560136028093227171896) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1253511) (lf 3416479) (lf 1253511) (lf 1253511)) (node (lf 12550774955) (lf 9298140893534214635566) (lf 12550774955) (lf 12550774955)) (node (lf 1495254455082893324) (lf 1044938474623098940) (lf 1495254455082893324) (lf 1495254455082893324)) (node (lf 1657385143260479536) (lf 936838892513165334) (lf 1657385143260479536) (lf 1657385143260479536))) (node (node (lf 10805715087) (lf 14228185172) (lf 10805715087) (lf 10805715087)) (node (lf 3288719377) (lf 12483067962) (lf 3288719377) (lf 3288719377)) (node (lf 121510330785941) (lf 990879888347234316) (lf 121510330785941) (lf 121510330785941)) (node (lf 16980549821) (lf 828750296527601696) (lf 16980549821) (lf 16980549821))) (node (node (lf 10805780629) (lf 139646432886812) (lf 10805780629) (lf 10805780629)) (node (lf 12416622761) (lf 1022405085738827788) (lf 12416622761) (lf 12416622761)) (node (lf 1558312547387064394) (lf 6051252710184853962766) (lf 1558312547387064394) (lf 1558312547387064394)) (node (lf 3277089) (lf 999895885439959078) (lf 3277089) (lf 3277089))) (node (node (lf 12013854883) (lf 9371729710346070769708) (lf 12013854883) (lf 12013854883)) (node (lf 14161600707) (lf 124809335013408) (lf 14161600707) (lf 14161600707)) (node (lf 7047258153) (lf 7969714097152671875092) (lf 7047258153) (lf 7047258153)) (node (lf 3490125) (lf 122058407657532) (lf 3490125) (lf 3490125))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3490139) (lf 120960775290942) (lf 77978150488493595035746308)) (node (lf 56628540203047) (lf 11543363628) (lf 56628540203047) (lf 56628540203047)) (node (lf 47834058006599) (lf 1022420480646676518) (lf 47834058006599) (lf 47834058006599)) (node (lf 2056429) (lf 936845489448812564) (lf 2056429) (lf 2056429))) (node (node (lf 11476770955) (lf 1089564) (lf 11476770955) (lf 11476770955)) (node (lf 103915460059301) (lf 9371783757939645825076) (lf 103915460059301) (lf 103915460059301)) (node (lf 8117504253868195217548) (lf 14765654115) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 2023603) (lf 936852086652895254) (lf 2023603) (lf 2023603))) (node (node (lf 1728659) (lf 15435874311) (lf 1728659) (lf 1728659)) (node (lf 1482805) (lf 981901273039798350) (lf 1482805) (lf 1482805)) (node (lf 12618104419557713788998) (lf 990893082486964236) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 3416479) (lf 936857584882204704) (lf 3416479) (lf 3416479))) (node (node (lf 33537319477269) (lf 1144031961552699420) (lf 33537319477269) (lf 33537319477269)) (node (lf 68723570860061) (lf 1022425976594284558) (lf 68723570860061) (lf 68723570860061)) (node (lf 140202699579551) (lf 6936768483318561112078) (lf 140202699579551) (lf 140202699579551)) (node (lf 3211569) (lf 6936804530807277813808) (lf 3211569) (lf 3211569)))) (node (node (node (lf 106501) (lf 3539303) (lf 127558114476136) (lf 106501)) (node (lf 3825541159) (lf 138550008840236) (lf 3825541159) (lf 3825541159)) (node (lf 7047028807) (lf 124808529838128) (lf 7047028807) (lf 7047028807)) (node (lf 893005) (lf 122055723302932) (lf 893005) (lf 893005))) (node (node (lf 774698310208405636) (lf 95661135872005) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 8707709974640019669132) (lf 9372080995515052818484) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 114912656949392) (lf 639588117061419020) (lf 114912656949392) (lf 114912656949392)) (node (lf 16980549813) (lf 122060555862038) (lf 16980549813) (lf 16980549813))) (node (node (lf 47832447049751) (lf 11543085084) (lf 47832447049751) (lf 47832447049751)) (node (lf 134702591025317) (lf 126458065109076) (lf 134702591025317) (lf 134702591025317)) (node (lf 122609976533143) (lf 8560181039900245147660) (lf 122609976533143) (lf 122609976533143)) (node (lf 3162383) (lf 936845490522554404) (lf 3162383) (lf 3162383))) (node (node (lf 10805829783) (lf 6641611579735509680158) (lf 10805829783) (lf 10805829783)) (node (lf 34638576148527) (lf 124808529608724) (lf 34638576148527) (lf 34638576148527)) (node (lf 1859779) (lf 122055320649742) (lf 1859779) (lf 1859779)) (node (lf 3326265) (lf 936856486444302384) (lf 3326265) (lf 3326265)))) (node (node (node (lf 1630343) (lf 3539313) (lf 1630343) (lf 1630343)) (node (lf 15637815465) (lf 1135002771930923054) (lf 15637815465) (lf 15637815465)) (node (lf 6107537483) (lf 103360737296444) (lf 6107537483) (lf 6107537483)) (node (lf 909359) (lf 6493974572352735019030) (lf 909359) (lf 909359))) (node (node (lf 711647915559436422) (lf 1135009369739460666) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 97318524477583) (lf 17046683702) (lf 97318524477583) (lf 97318524477583)) (node (lf 14698569923) (lf 999880490532110348) (lf 14698569923) (lf 14698569923)) (node (lf 1007675) (lf 7969741125347505913888) (lf 1007675) (lf 1007675))) (node (node (lf 3825410071) (lf 1135006070465789980) (lf 3825410071) (lf 3825410071)) (node (lf 93696104730989123407855654) (lf 16912449632) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 119311441764553) (lf 990873291411587086) (lf 119311441764553) (lf 119311441764553)) (node (lf 3326231) (lf 1044925280483262500) (lf 3326231) (lf 3326231))) (node (node (lf 53328528777233) (lf 117658348077086) (lf 53328528777233) (lf 53328528777233)) (node (lf 1548449) (lf 1044959918186889238) (lf 1548449) (lf 1548449)) (node (lf 135805189808295) (lf 936831195797438484) (lf 135805189808295) (lf 135805189808295)) (node (lf 3227973) (lf 1044936275599540280) (lf 3227973) (lf 3227973)))) (node (node (node (lf 1253509) (lf 3539325) (lf 1253509) (lf 1253509)) (node (lf 11745452171) (lf 11677761582) (lf 11745452171) (lf 11745452171)) (node (lf 121510062301387) (lf 15235416126) (lf 121510062301387) (lf 121510062301387)) (node (lf 958547) (lf 936839992024809494) (lf 958547) (lf 958547))) (node (node (lf 11879456909) (lf 14362001413) (lf 11879456909) (lf 11879456909)) (node (lf 11879702701) (lf 138550948364346) (lf 11879702701) (lf 11879702701)) (node (lf 121510599237781) (lf 6936714439023520940044) (lf 121510599237781) (lf 121510599237781)) (node (lf 9335178535360133824700) (lf 990893083829141536) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 14563942553) (lf 1135009369000722460) (lf 14563942553) (lf 14563942553)) (node (lf 34638710399019) (lf 846753702403866636) (lf 34638710399019) (lf 34638710399019)) (node (lf 14832853203) (lf 6936696425724523053070) (lf 14832853203) (lf 14832853203)) (node (lf 3309861) (lf 990893084231794726) (lf 3309861) (lf 3309861))) (node (node (lf 55528894308389) (lf 7896017206044386557996) (lf 55528894308389) (lf 55528894308389)) (node (lf 55531042054213) (lf 1022413883442593828) (lf 55531042054213) (lf 55531042054213)) (node (lf 128108541313192) (lf 6125057704176870785044) (lf 128108541313192) (lf 128108541313192)) (node (lf 3457359) (lf 8560181066288524214332) (lf 3457359) (lf 3457359)))))) (node (node (node (node (node (lf 548869) (lf 3359063) (lf 122060556173372) (lf 548869)) (node (lf 88255274414894044227608580) (lf 9297969755648862617644) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 97926681115943860034904068) (lf 1022425978070679588) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 893003) (lf 7231862348601457147924) (lf 893003) (lf 893003))) (node (node (lf 1646737) (lf 3473791) (lf 1646737) (lf 1646737)) (node (lf 26941055131661) (lf 138550143057966) (lf 26941055131661) (lf 26941055131661)) (node (lf 121510062301381) (lf 124808530001988) (lf 121510062301381) (lf 121510062301381)) (node (lf 811091) (lf 792716001950433302) (lf 811091) (lf 811091))) (node (node (lf 7674638256168252850316) (lf 14630821978) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 797232803100295312) (lf 1144026463994495052) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 121510330671253) (lf 6936723446222775697420) (lf 121510330671253) (lf 121510330671253)) (node (lf 1720444884832075838) (lf 990895282852429856) (lf 1720444884832075838) (lf 1720444884832075838))) (node (node (lf 14698143883) (lf 1135019264605519900) (lf 14698143883) (lf 14698143883)) (node (lf 11585104751532957909034) (lf 1022435872064864268) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 121510733455565) (lf 999887087736193038) (lf 121510733455565) (lf 121510733455565)) (node (lf 3260711) (lf 999902482509824038) (lf 3260711) (lf 3260711)))) (node (node (node (lf 1138823) (lf 3473761) (lf 972891881875374148) (lf 1138823)) (node (lf 96218610196643) (lf 119858310889516) (lf 96218610196643) (lf 96218610196643)) (node (lf 118210990497987) (lf 1022435873809694758) (lf 118210990497987) (lf 118210990497987)) (node (lf 1958091) (lf 7969822183543728963604) (lf 1958091) (lf 1958091))) (node (node (lf 1400971) (lf 10604306462) (lf 1400971) (lf 1400971)) (node (lf 130304007577765) (lf 116560312827956) (lf 130304007577765) (lf 130304007577765)) (node (lf 43435743043599) (lf 127558584238184) (lf 43435743043599) (lf 43435743043599)) (node (lf 1859763) (lf 120956345892886) (lf 1859763) (lf 1859763))) (node (node (lf 83418980840614172431630340) (lf 17046741118) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 93091568025198314593337380) (lf 1144034160575987790) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 119311441748167) (lf 990895281510252556) (lf 119311441748167) (lf 119311441748167)) (node (lf 3178761) (lf 122059750637600) (lf 3178761) (lf 3178761))) (node (node (lf 1279055281669775372) (lf 126450683117596) (lf 1279055281669775372) (lf 1279055281669775372)) (node (lf 11658900734476825231388) (lf 124809469083662) (lf 11658900734476825231388) (lf 11658900734476825231388)) (node (lf 139652943757470) (lf 999895883829346318) (lf 139652943757470) (lf 139652943757470)) (node (lf 3424565) (lf 7231970450385677025328) (lf 3424565) (lf 3424565)))) (node (node (node (lf 1220741) (lf 3391851) (lf 1220741) (lf 1220741)) (node (lf 3825606697) (lf 810743595673223214) (lf 3825606697) (lf 3825606697)) (node (lf 14027399367) (lf 124809469362224) (lf 14027399367) (lf 14027399367)) (node (lf 8389501005) (lf 990900779605344276) (lf 8389501005) (lf 8389501005))) (node (node (lf 1171471) (lf 1144009971790233646) (lf 1171471) (lf 1171471)) (node (lf 34637904994343) (lf 14227767350) (lf 34637904994343) (lf 34637904994343)) (node (lf 5704933395) (lf 5903624713299868942348) (lf 5704933395) (lf 5704933395)) (node (lf 8523800663) (lf 6936714450018637217824) (lf 8523800663) (lf 8523800663))) (node (node (lf 118207768879251) (lf 1135002771930857500) (lf 118207768879251) (lf 118207768879251)) (node (lf 9002857885867424759972) (lf 14362116182) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 9076798002144061472918) (lf 999917873928011788) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 3178773) (lf 936849888569131044) (lf 3178773) (lf 3178773))) (node (node (lf 122606352326799) (lf 9297942726354516951070) (lf 122606352326799) (lf 122606352326799)) (node (lf 69823216705567) (lf 1022407285433204758) (lf 69823216705567) (lf 69823216705567)) (node (lf 1892455) (lf 120960238862350) (lf 1892455) (lf 1892455)) (node (lf 3522875) (lf 122060556075056) (lf 3522875) (lf 3522875)))) (node (node (node (lf 335889) (lf 3506547) (lf 335889) (lf 335889)) (node (lf 3020251171) (lf 112161863598126) (lf 3020251171) (lf 3020251171)) (node (lf 13758980235) (lf 124808529936444) (lf 13758980235) (lf 13758980235)) (node (lf 7449731119) (lf 7969714098252183502870) (lf 7449731119) (lf 7449731119))) (node (node (lf 1140973581) (lf 6443089927) (lf 1140973581) (lf 1140973581)) (node (lf 1071953480082866342) (lf 116560715481146) (lf 1071953480082866342) (lf 1071953480082866342)) (node (lf 12544308436063486623812) (lf 990874390789013516) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 2072701) (lf 792721499508572192) (lf 2072701) (lf 2072701))) (node (node (lf 3825475609) (lf 116553870131228) (lf 3825475609) (lf 3825475609)) (node (lf 31339772813353) (lf 138553901154406) (lf 31339772813353) (lf 31339772813353)) (node (lf 977398781112287384) (lf 6789077437138304417806) (lf 977398781112287384) (lf 977398781112287384)) (node (lf 3359007) (lf 122060555976740) (lf 3359007) (lf 3359007))) (node (node (lf 88521290481808) (lf 138549069316126) (lf 88521290481808) (lf 88521290481808)) (node (lf 103366442483872) (lf 846764697520144416) (lf 103366442483872) (lf 103366442483872)) (node (lf 1908841) (lf 6051252713483388846100) (lf 1908841) (lf 1908841)) (node (lf 3260743) (lf 999917876880801848) (lf 3260743) (lf 3260743))))) (node (node (node (node (lf 548871) (lf 3211609) (lf 122058944577598) (lf 548871)) (node (lf 774711505958748292) (lf 1135001672419295276) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 117111747322053) (lf 1022435873675477028) (lf 117111747322053) (lf 117111747322053)) (node (lf 909355) (lf 6494001592850987663380) (lf 909355) (lf 909355))) (node (node (lf 7379454317793767374980) (lf 98964972404764) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 33538124849165) (lf 12080037940) (lf 33538124849165) (lf 33538124849165)) (node (lf 121510062301325) (lf 1044959921273897028) (lf 121510062301325) (lf 121510062301325)) (node (lf 2023669) (lf 828744798969462806) (lf 2023669) (lf 2023669))) (node (node (lf 1220755) (lf 1089632) (lf 1220755) (lf 1220755)) (node (lf 3959873587) (lf 9371927886321861476428) (lf 3959873587) (lf 3959873587)) (node (lf 8117540287063797563540) (lf 792710504392294412) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 17114718431) (lf 120957016981536) (lf 17114718431) (lf 17114718431))) (node (node (lf 102265185779850) (lf 138546787237916) (lf 102265185779850) (lf 102265185779850)) (node (lf 1126003273486450858) (lf 1022405085873045518) (lf 1126003273486450858) (lf 1126003273486450858)) (node (lf 121510666338508) (lf 6936723447322287325198) (lf 121510666338508) (lf 121510666338508)) (node (lf 3457325) (lf 122056931262502) (lf 3457325) (lf 3457325)))) (node (node (node (lf 1204363) (lf 3391845) (lf 122059750948934) (lf 1204363)) (node (lf 8486285992611741450374) (lf 11543511084) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1035937878814244998) (lf 1022418282294476848) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 2056395) (lf 846758097967349780) (lf 2056395) (lf 2056395))) (node (node (lf 42334217805837) (lf 94566926106668) (lf 42334217805837) (lf 42334217805837)) (node (lf 130304812884133) (lf 12080382004) (lf 130304812884133) (lf 130304812884133)) (node (lf 1504262753983447054) (lf 14899970147) (lf 1504262753983447054) (lf 1504262753983447054)) (node (lf 8389566565) (lf 936857584211116054) (lf 8389566565) (lf 8389566565))) (node (node (lf 810731505810817156) (lf 10603446300) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 101716973740181) (lf 16912449614) (lf 101716973740181) (lf 101716973740181)) (node (lf 122610110881943) (lf 120955674804236) (lf 122610110881943) (lf 122610110881943)) (node (lf 3293449) (lf 122060555943968) (lf 3293449) (lf 3293449))) (node (node (lf 34636831121431) (lf 16912449564) (lf 34636831121431) (lf 34636831121431)) (node (lf 139100906021045) (lf 1022407285298987028) (lf 139100906021045) (lf 139100906021045)) (node (lf 193520556769312) (lf 846754799432466446) (lf 193520556769312) (lf 193520556769312)) (node (lf 3473719) (lf 990895283926171696) (lf 3473719) (lf 3473719)))) (node (node (node (lf 122887) (lf 3285391) (lf 122887) (lf 122887)) (node (lf 11879653543) (lf 98967723868206) (lf 11879653543) (lf 11879653543)) (node (lf 14564270277) (lf 1022424879901212728) (lf 14564270277) (lf 14564270277)) (node (lf 16980484269) (lf 1044949472692207636) (lf 16980484269) (lf 16980484269))) (node (node (lf 43433863667727) (lf 1144013270325116980) (lf 43433863667727) (lf 43433863667727)) (node (lf 34637770711055) (lf 786486) (lf 34637770711055) (lf 34637770711055)) (node (lf 14430150867) (lf 6789068428839538032652) (lf 14430150867) (lf 14430150867)) (node (lf 7986667575) (lf 999889287967440928) (lf 7986667575) (lf 7986667575))) (node (node (lf 7895918115861830975622) (lf 918833285130780700) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 9002857885867424645268) (lf 14630518874) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 53332287348809) (lf 5534689832924518449166) (lf 53332287348809) (lf 53332287348809)) (node (lf 3293461) (lf 936852087592419364) (lf 3293461) (lf 3293461))) (node (node (lf 122606218043535) (lf 981871586225602590) (lf 122606218043535) (lf 122606218043535)) (node (lf 69823216607263) (lf 1022420479572934678) (lf 69823216607263) (lf 69823216607263)) (node (lf 108203214782563297027211302) (lf 122060555796494) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3244351) (lf 936852088934596664) (lf 3244351) (lf 3244351)))) (node (node (node (lf 598057) (lf 3219847) (lf 598057) (lf 598057)) (node (lf 3959775243) (lf 116559910174766) (lf 3959775243) (lf 3959775243)) (node (lf 1679437) (lf 124809335242812) (lf 1679437) (lf 1679437)) (node (lf 139654017630382) (lf 6789140491931134230550) (lf 139654017630382) (lf 139654017630382))) (node (node (lf 3288473613) (lf 1105998) (lf 3288473613) (lf 3288473613)) (node (lf 1071952929991475342) (lf 12483035194) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 119311307530437) (lf 6789122472035066576908) (lf 119311307530437) (lf 119311307530437)) (node (lf 1711436586065690684) (lf 999895885037305888) (lf 1711436586065690684) (lf 1711436586065690684))) (node (node (lf 10805780631) (lf 126450682740764) (lf 10805780631) (lf 10805780631)) (node (lf 11511025036863824265240) (lf 1022395190134030348) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 1558312547387064394) (lf 990874390923231246) (lf 1558312547387064394) (lf 1558312547387064394)) (node (lf 3178785) (lf 6936768496512700645414) (lf 3178785) (lf 3178785))) (node (node (lf 11476967587) (lf 6862972516317008347180) (lf 11476967587) (lf 11476967587)) (node (lf 13624713411) (lf 1022425977802244128) (lf 13624713411) (lf 13624713411)) (node (lf 7047274569) (lf 6936696429023057936404) (lf 7047274569) (lf 7047274569)) (node (lf 3391821) (lf 882808885621538876) (lf 3391821) (lf 3391821))))) (node (node (node (node (lf 286739) (lf 3391835) (lf 14765654078) (lf 286739)) (node (lf 1368103) (lf 9371783753541599313964) (lf 1368103) (lf 1368103)) (node (lf 954875284410613892) (lf 1022413883576811558) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 109412288176133264657432618) (lf 990883187419037716) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 2885804043) (lf 9060515868) (lf 2885804043) (lf 2885804043)) (node (lf 90673421238057828838834188) (lf 837768493180338228) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 130305886822541) (lf 124809469542470) (lf 130305886822541) (lf 130305886822541)) (node (lf 2007219) (lf 999900282412793878) (lf 2007219) (lf 2007219))) (node (node (lf 12013723795) (lf 138547391594596) (lf 12013723795) (lf 12013723795)) (node (lf 12550824099) (lf 126457528238156) (lf 12550824099) (lf 12550824099)) (node (lf 9003002018649834291348) (lf 999895883695128588) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 3162371) (lf 936856485370560544) (lf 3162371) (lf 3162371))) (node (node (lf 119859250872458) (lf 14227767324) (lf 119859250872458) (lf 119859250872458)) (node (lf 68723570860085) (lf 846754801915494414) (lf 68723570860085) (lf 68723570860085)) (node (lf 140202699612375) (lf 999890386271125518) (lf 140202699612375) (lf 140202699612375)) (node (lf 3440943) (lf 1044949473900167206) (lf 3440943) (lf 3440943)))) (node (node (node (lf 1597587) (lf 3408231) (lf 122060287901784) (lf 1597587)) (node (lf 1384489) (lf 1144008871808630828) (lf 1384489) (lf 1384489)) (node (lf 1646665) (lf 1022424879364341808) (lf 1646665) (lf 1646665)) (node (lf 1941613) (lf 8560136008302017871892) (lf 1941613) (lf 1941613))) (node (node (lf 81000834017453136398098436) (lf 11543830572) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 8707709976289488486564) (lf 126455917625396) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 114912656949392) (lf 5903597691702104670220) (lf 114912656949392) (lf 114912656949392)) (node (lf 7852564533) (lf 122059750555670) (lf 7852564533) (lf 7852564533))) (node (node (lf 954862087250813060) (lf 837764092583575580) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 103916265447589) (lf 119860995244116) (lf 103916265447589) (lf 103916265447589)) (node (lf 122609976631495) (lf 999906878811570188) (lf 122609976631495) (lf 122609976631495)) (node (lf 3244301) (lf 8560036937906308562980) (lf 3244301) (lf 3244301))) (node (node (lf 1288063580436160534) (lf 774706000950558750) (lf 1288063580436160534) (lf 1288063580436160534)) (node (lf 16980091053) (lf 1022420479438716948) (lf 16980091053) (lf 16980091053)) (node (lf 811075) (lf 8560136005003482988558) (lf 811075) (lf 811075)) (node (lf 3227961) (lf 120958090723376) (lf 3227961) (lf 3227961)))) (node (node (node (lf 1171591) (lf 3457393) (lf 1171591) (lf 1171591)) (node (lf 12416524453) (lf 918829986595913774) (lf 12416524453) (lf 12416524453)) (node (lf 15638143177) (lf 124809335210040) (lf 15638143177) (lf 15638143177)) (node (lf 909415) (lf 1044956069761974292) (lf 909415) (lf 909415))) (node (node (lf 96216999387275) (lf 12482723845) (lf 96216999387275) (lf 96216999387275)) (node (lf 91277957943850287122137102) (lf 15435874358) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 14698602707) (lf 7305577262904345001996) (lf 14698602707) (lf 14698602707)) (node (lf 1024123) (lf 6936723457217891975200) (lf 1024123) (lf 1024123))) (node (node (lf 1253401) (lf 98962757812252) (lf 1253401) (lf 1253401)) (node (lf 65424767508503) (lf 139652607492186) (lf 65424767508503) (lf 65424767508503)) (node (lf 103971162662587912732344344) (lf 666610814337318926) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 3227927) (lf 8560136017098110894116) (lf 3227927) (lf 3227927))) (node (node (lf 53328528793625) (lf 112160789856286) (lf 53328528793625) (lf 53328528793625)) (node (lf 12685090993) (lf 1022435872735952918) (lf 12685090993) (lf 12685090993)) (node (lf 128108608413863) (lf 6789077440436839301140) (lf 128108608413863) (lf 128108608413863)) (node (lf 3547567) (lf 114361557827640) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1384583) (lf 3441021) (lf 1384583) (lf 1384583)) (node (lf 11611234443) (lf 95664223289390) (lf 11611234443) (lf 11611234443)) (node (lf 12249124496039062568972) (lf 1044959920737026108) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 202317522370608) (lf 999889287296352278) (lf 202317522370608) (lf 202317522370608))) (node (node (lf 11879456911) (lf 1135023663256404052) (lf 11879456911) (lf 11879456911)) (node (lf 3288703017) (lf 1135009369001066554) (lf 3288703017) (lf 3288703017)) (node (lf 117112149942421) (lf 999887087601975308) (lf 117112149942421) (lf 117112149942421)) (node (lf 16980484317) (lf 7231952427191074488352) (lf 16980484317) (lf 16980484317))) (node (node (lf 12416393365) (lf 918836583665713180) (lf 12416393365) (lf 12416393365)) (node (lf 12416622745) (lf 1022407284762116108) (lf 12416622745) (lf 12416622745)) (node (lf 1558312547387064394) (lf 6125039686479826386958) (lf 1558312547387064394) (lf 1558312547387064394)) (node (lf 3178789) (lf 8560081975002093977638) (lf 3178789) (lf 3178789))) (node (node (lf 12013887651) (lf 810742494550982700) (lf 12013887651) (lf 12013887651)) (node (lf 8338874188302428700867) (lf 138003608764448) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 13282128667113555558440) (lf 990879888884105236) (lf 13282128667113555558440) (lf 13282128667113555558440)) (node (lf 3359055) (lf 1044938474622795836) (lf 3359055) (lf 3359055))))) (node (node (node (node (lf 1138821) (lf 3539291) (lf 122060286918718) (lf 1138821)) (node (lf 88858040197222780681601030) (lf 1135001672419491884) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 56630687948871) (lf 1022424878693253158) (lf 56630687948871) (lf 56630687948871)) (node (lf 1941707) (lf 990888684977258516) (lf 1941707) (lf 1941707))) (node (node (lf 13624254603) (lf 229383) (lf 13624254603) (lf 13624254603)) (node (lf 95119232770189) (lf 112162266251316) (lf 95119232770189) (lf 95119232770189)) (node (lf 8707800064226900869260) (lf 15235514576) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 2056419) (lf 990895282181341206) (lf 2056419) (lf 2056419))) (node (node (lf 1220629) (lf 1135033558861054054) (lf 1220629) (lf 1220629)) (node (lf 33538930286629) (lf 14227767374) (lf 33538930286629) (lf 33538930286629)) (node (lf 12618104419557713788950) (lf 999900281741705228) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 3449251) (lf 990900780410650656) (lf 3449251) (lf 3449251))) (node (node (lf 33537319477261) (lf 14630469660) (lf 33537319477261) (lf 33537319477261)) (node (lf 33538661785629) (lf 114358739558414) (lf 33538661785629) (lf 33538661785629)) (node (lf 139652943790294) (lf 792711603903922190) (lf 139652943790294) (lf 139652943790294)) (node (lf 3244337) (lf 828759092620623920) (lf 3244337) (lf 3244337)))) (node (node (node (lf 172037) (lf 3211625) (lf 127558248693864) (lf 172037)) (node (lf 7046766631) (lf 139649520484396) (lf 7046766631) (lf 7046766631)) (node (lf 5973286981) (lf 114361021456432) (lf 5973286981) (lf 5973286981)) (node (lf 892973) (lf 1044916484390240276) (lf 892973) (lf 892973))) (node (node (lf 918813498284261508) (lf 11677319173) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 8707709976289488437388) (lf 12482723894) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1728595) (lf 936826797213990924) (lf 1728595) (lf 1728595)) (node (lf 16443416757) (lf 1044957169407819798) (lf 16443416757) (lf 16443416757))) (node (node (lf 84022336846697872777953286) (lf 1135001672419213340) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 134702591025301) (lf 138552693194836) (lf 134702591025301) (lf 134702591025301)) (node (lf 9076798002144061571270) (lf 120960238845964) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 3211535) (lf 7969786163542802956324) (lf 3211535) (lf 3211535))) (node (node (lf 10805829775) (lf 783713200205316126) (lf 10805829775) (lf 10805829775)) (node (lf 34638576148511) (lf 1022435872601735188) (lf 34638576148511) (lf 34638576148511)) (node (lf 1859747) (lf 1044913185855356942) (lf 1859747) (lf 1859747)) (node (lf 3359035) (lf 120960239140912) (lf 3359035) (lf 3359035)))) (node (node (node (lf 57349) (lf 3359091) (lf 57349) (lf 57349)) (node (lf 15637881001) (lf 1144009971319881774) (lf 15637881001) (lf 15637881001)) (node (lf 6107553867) (lf 882808887701962812) (lf 6107553867) (lf 6107553867)) (node (lf 7449927759) (lf 6789122477532624715798) (lf 7449927759) (lf 7449927759))) (node (node (lf 783705509597364358) (lf 13690830853) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 131403519221903) (lf 112162668904506) (lf 131403519221903) (lf 131403519221903)) (node (lf 14698569875) (lf 8559955859918876213260) (lf 14698569875) (lf 14698569875)) (node (lf 2072827) (lf 990883188224344096) (lf 2072827) (lf 2072827))) (node (node (lf 5972893719) (lf 1144013269854748700) (lf 5972893719) (lf 5972893719)) (node (lf 93696104730989123407855638) (lf 17046683744) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 119311441764505) (lf 999880490666328078) (lf 119311441764505) (lf 119311441764505)) (node (lf 3375389) (lf 936856485638996004) (lf 3375389) (lf 3375389))) (node (node (lf 10625473221738958618640) (lf 119857371365406) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 12416589985) (lf 1022407286104293408) (lf 12416589985) (lf 12416589985)) (node (lf 9076870068535266394310) (lf 7969669061156398088212) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3293509) (lf 936856486981173304) (lf 3293509) (lf 3293509)))) (node (node (node (lf 1384581) (lf 3359103) (lf 1384581) (lf 1384581)) (node (lf 12550758563) (lf 1144009971320258606) (lf 12550758563) (lf 12550758563)) (node (lf 114912724082829) (lf 15235514430) (lf 114912724082829) (lf 114912724082829)) (node (lf 958515) (lf 990883187553255446) (lf 958515) (lf 958515))) (node (node (lf 14026940557) (lf 14362386518) (lf 14026940557) (lf 14026940557)) (node (lf 11879702697) (lf 139650460008506) (lf 11879702697) (lf 11879702697)) (node (lf 134704738771141) (lf 7231862344203410636812) (lf 134704738771141) (lf 134704738771141)) (node (lf 2089087) (lf 999900283083882528) (lf 2089087) (lf 2089087))) (node (node (lf 14564139161) (lf 1144016568389681180) (lf 14564139161) (lf 14564139161)) (node (lf 94905178124558541550665770) (lf 1022420478901846028) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 14832853195) (lf 7231844330904412749838) (lf 14832853195) (lf 14832853195)) (node (lf 3326245) (lf 8560118003799113007142) (lf 3326245) (lf 3326245))) (node (node (lf 55528894341157) (lf 8043591158634331406380) (lf 55528894341157) (lf 55528894341157)) (node (lf 55531042086981) (lf 1022418281489170468) (lf 55531042086981) (lf 55531042086981)) (node (lf 128108541313192) (lf 6493992585651732906004) (lf 128108541313192) (lf 128108541313192)) (node (lf 3490127) (lf 972891881338503228) (lf 3490127) (lf 3490127)))))) (node (node (node (node (node (lf 90119) (lf 3408215) (lf 1044956072446328892) (lf 90119)) (node (lf 99517413499043) (lf 9371756731943835041836) (lf 99517413499043) (lf 99517413499043)) (node (lf 112713432342723) (lf 114360215953444) (lf 112713432342723) (lf 112713432342723)) (node (lf 892971) (lf 936838892378947604) (lf 892971) (lf 892971))) (node (node (lf 1384601) (lf 3506559) (lf 1384601) (lf 1384601)) (node (lf 33538393350181) (lf 139649654702126) (lf 33538393350181) (lf 33538393350181)) (node (lf 130306155323589) (lf 1022435875822960708) (lf 130306155323589) (lf 130306155323589)) (node (lf 811059) (lf 936845489583030294) (lf 811059) (lf 811059))) (node (node (lf 1204243) (lf 14630469639) (lf 1204243) (lf 1204243)) (node (lf 1466419) (lf 116561923440716) (lf 1466419) (lf 1466419)) (node (lf 134705007206549) (lf 747674508118507532) (lf 134705007206549) (lf 134705007206549)) (node (lf 14093884496544902529086) (lf 999902482107170848) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 14698373279) (lf 1144026463994478620) (lf 14698373279) (lf 14698373279)) (node (lf 12685107379) (lf 124809334849548) (lf 12685107379) (lf 12685107379)) (node (lf 139103053766869) (lf 8560009904213916385294) (lf 139103053766869) (lf 139103053766869)) (node (lf 3309863) (lf 8560136018197622521894) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1204359) (lf 3490145) (lf 1044949475913433156) (lf 1204359)) (node (lf 127005338443943) (lf 9298140892434703007788) (lf 127005338443943) (lf 127005338443943)) (node (lf 127008023060679) (lf 124809335062566) (lf 127008023060679) (lf 127008023060679)) (node (lf 1958059) (lf 990893083023835156) (lf 1958059) (lf 1958059))) (node (node (lf 1663115) (lf 783720902088310828) (lf 1663115) (lf 1663115)) (node (lf 103915728511117) (lf 9371900851529957670964) (lf 103915728511117) (lf 103915728511117)) (node (lf 1504262753983479878) (lf 124809335472216) (lf 1504262753983479878) (lf 1504262753983479878)) (node (lf 1728691) (lf 122055857520662) (lf 1728691) (lf 1728691))) (node (node (lf 83418980840616371656237060) (lf 17046757502) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 93091568025198314593337364) (lf 786510) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 119311441748119) (lf 999902480764993548) (lf 119311441748119) (lf 119311441748119)) (node (lf 3211529) (lf 1044949473497514016) (lf 3211529) (lf 3211529))) (node (node (lf 1279055281468375052) (lf 819228) (lf 1279055281468375052) (lf 1279055281468375052)) (node (lf 12685107381) (lf 1044959917650018318) (lf 12685107381) (lf 12685107381)) (node (lf 23623114840) (lf 8560081961807954444302) (lf 23623114840) (lf 23623114840)) (node (lf 3359031) (lf 7305757426680649449520) (lf 3359031) (lf 3359031)))) (node (node (node (lf 1351813) (lf 3457387) (lf 1351813) (lf 1351813)) (node (lf 7046832169) (lf 7896017207143898185774) (lf 7046832169) (lf 7046832169)) (node (lf 14564270279) (lf 1044959919931719728) (lf 14564270279) (lf 14564270279)) (node (lf 8389500973) (lf 8560181044298291658772) (lf 8389500973) (lf 8389500973))) (node (node (lf 25840603766799) (lf 1144009971924451374) (lf 25840603766799) (lf 25840603766799)) (node (lf 26941189316623) (lf 981902372551442486) (lf 26941189316623) (lf 26941189316623)) (node (lf 6107619411) (lf 6051198665889813790732) (lf 6107619411) (lf 6107619411)) (node (lf 8523800631) (lf 738678303980027936) (lf 8523800631) (lf 8523800631))) (node (node (lf 118208171548823) (lf 1144009971319816220) (lf 118208171548823) (lf 118208171548823)) (node (lf 9002857885867424759956) (lf 126458199326806) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 9076798001593970114710) (lf 122060555780108) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3195157) (lf 990893084097576996) (lf 3195157) (lf 3195157))) (node (node (lf 10671546511) (lf 98966650126366) (lf 10671546511) (lf 10671546511)) (node (lf 34638307647519) (lf 1022408384944848918) (lf 34638307647519) (lf 34638307647519)) (node (lf 57731273252903) (lf 122059750490126) (lf 57731273252903) (lf 57731273252903)) (node (lf 3244349) (lf 1044956071641022512) (lf 3244349) (lf 3244349)))) (node (node (node (lf 598033) (lf 3252619) (lf 598033) (lf 598033)) (node (lf 3959791659) (lf 1035923578652573742) (lf 3959791659) (lf 3959791659)) (node (lf 14698504387) (lf 972880880249536572) (lf 14698504387) (lf 14698504387)) (node (lf 17114718439) (lf 990879889018322966) (lf 17114718439) (lf 17114718439))) (node (node (lf 2214731791) (lf 638981) (lf 2214731791) (lf 2214731791)) (node (lf 8781442908838841073806) (lf 117660227125306) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 12544308436063486623764) (lf 999881590043754508) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 1711436586065756268) (lf 936845490254118944) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 5972959257) (lf 117653515976732) (lf 5972959257) (lf 5972959257)) (node (lf 31339772813337) (lf 139653412798566) (lf 31339772813337) (lf 31339772813337)) (node (lf 119311374549144) (lf 6936651389728249266190) (lf 119311374549144) (lf 119311374549144)) (node (lf 3408159) (lf 1044956070835716132) (lf 3408159) (lf 3408159))) (node (node (lf 1335331) (lf 139648580960286) (lf 1335331) (lf 1335331)) (node (lf 1597507) (lf 1022420480244023328) (lf 1597507) (lf 1597507)) (node (lf 7047274597) (lf 6125039689778361270292) (lf 7047274597) (lf 7047274597)) (node (lf 3293511) (lf 122060556140600) (lf 3293511) (lf 3293511))))) (node (node (node (node (lf 155659) (lf 3277145) (lf 114362497417278) (lf 155659)) (node (lf 810740302977712260) (lf 1144008871808253996) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 7822338331541218279556) (lf 124809335046180) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 811083) (lf 6936723450620822208532) (lf 811083) (lf 811083))) (node (node (lf 1138699) (lf 98965106622492) (lf 1138699) (lf 1138699)) (node (lf 90673421238059478307651620) (lf 837768491972378676) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 130306155323533) (lf 124808530018374) (lf 130306155323533) (lf 130306155323533)) (node (lf 2056437) (lf 936849887629606934) (lf 2056437) (lf 2056437))) (node (node (lf 12013707411) (lf 786439) (lf 12013707411) (lf 12013707411)) (node (lf 12550840499) (lf 13690994764) (lf 12550840499) (lf 12550840499)) (node (lf 9003002018649834406036) (lf 936845488911941644) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 1148555360443678942) (lf 122056528609312) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 119857371824266) (lf 139646433083420) (lf 119857371824266) (lf 119857371824266)) (node (lf 1548349) (lf 1022407284896333838) (lf 1548349) (lf 1548349)) (node (lf 138553297944788) (lf 7305658328797149446158) (lf 138553297944788) (lf 138553297944788)) (node (lf 3522861) (lf 972891879862108198) (lf 3522861) (lf 3522861)))) (node (node (node (lf 1335435) (lf 3424613) (lf 1044949476047650886) (lf 1335435)) (node (lf 1035920284480454790) (lf 1135001672419639340) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 8486466154191170060422) (lf 846773493613166640) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 2056363) (lf 936852086518677524) (lf 2056363) (lf 2056363))) (node (node (lf 80999653353768227677749252) (lf 954857687928700972) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 130303739076749) (lf 1135006070466150452) (lf 130303739076749) (lf 130303739076749)) (node (lf 12322920480632667160590) (lf 15235530972) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 8389566549) (lf 990900779739562006) (lf 8389566549) (lf 8389566549))) (node (node (lf 954846693886673028) (lf 1144001175226662940) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 103915996995749) (lf 17046683726) (lf 103915996995749) (lf 103915996995749)) (node (lf 135804250415303) (lf 122055186432012) (lf 135804250415303) (lf 135804250415303)) (node (lf 3326217) (lf 1044956070567280672) (lf 3326217) (lf 3326217))) (node (node (lf 34636831121423) (lf 17046683676) (lf 34636831121423) (lf 34636831121423)) (node (lf 139100906021037) (lf 1022408384810631188) (lf 139100906021037) (lf 139100906021037)) (node (lf 1859683) (lf 936852086116024334) (lf 1859683) (lf 1859683)) (node (lf 3522871) (lf 999902483180912688) (lf 3522871) (lf 3522871)))) (node (node (node (lf 188423) (lf 3375473) (lf 188423) (lf 188423)) (node (lf 12416524455) (lf 9297969756748374245422) (lf 12416524455) (lf 12416524455)) (node (lf 15638012101) (lf 1022425979412856888) (lf 15638012101) (lf 15638012101)) (node (lf 15906480301) (lf 990910675210141716) (lf 15906480301) (lf 15906480301))) (node (node (lf 81604190059559036492267526) (lf 1089590) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 91277957943850287122169894) (lf 139646433230902) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 14698586323) (lf 6936642381429482881036) (lf 14698586323) (lf 14698586323)) (node (lf 17114783975) (lf 8560027928508030550048) (lf 17114783975) (lf 17114783975))) (node (node (lf 963853893275631750) (lf 954862082686615580) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 34638441930791) (lf 14630551642) (lf 34638441930791) (lf 34638441930791)) (node (lf 53332287348761) (lf 6124985643284297842702) (lf 53332287348761) (lf 53332287348761)) (node (lf 3326229) (lf 7969840206738331500580) (lf 3326229) (lf 3326229))) (node (node (lf 999887088878010510) (lf 10603642910) (lf 999887088878010510) (lf 999887088878010510)) (node (lf 11732412989545260630046) (lf 1022424877619511318) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 131407277777095) (lf 1044956069359321102) (lf 131407277777095) (lf 131407277777095)) (node (lf 3277119) (lf 990895284463042616) (lf 3277119) (lf 3277119)))) (node (node (node (lf 79791760605869320014184452) (lf 3375485) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 11745468587) (lf 117659421818926) (lf 11745468587) (lf 11745468587)) (node (lf 1495254455082893380) (lf 122058407960636) (lf 1495254455082893380) (lf 1495254455082893380)) (node (lf 202317522370664) (lf 6936714444521079078934) (lf 202317522370664) (lf 202317522370664))) (node (node (lf 3288604689) (lf 14227767301) (lf 3288604689) (lf 3288604689)) (node (lf 1450033) (lf 1135009369001033786) (lf 1450033) (lf 1450033)) (node (lf 119311307530389) (lf 720652910354235404) (lf 119311307530389) (lf 119311307530389)) (node (lf 14020088513050675347516) (lf 8560081971703559094304) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 12416393367) (lf 442396) (lf 12416393367) (lf 12416393367)) (node (lf 1405154423445192728) (lf 1022398488668962828) (lf 1405154423445192728) (lf 1405154423445192728)) (node (lf 190223699632210) (lf 999881590177972238) (lf 190223699632210) (lf 190223699632210)) (node (lf 3211553) (lf 936845490656772134) (lf 3211553) (lf 3211553))) (node (node (lf 12013838499) (lf 95669054717996) (lf 12013838499) (lf 12013838499)) (node (lf 14161584323) (lf 124808529707040) (lf 14161584323) (lf 14161584323)) (node (lf 7047274537) (lf 720657308400746516) (lf 7047274537) (lf 7047274537)) (node (lf 3440973) (lf 114361826263100) (lf 3440973) (lf 3440973))))) (node (node (node (node (lf 548883) (lf 3440987) (lf 14899871806) (lf 548883)) (node (lf 30239724216359) (lf 112161729380396) (lf 30239724216359) (lf 30239724216359)) (node (lf 954875284611965060) (lf 1022418281623388198) (lf 954875284611965060) (lf 954875284611965060)) (node (lf 1958125) (lf 6936768486617095995412) (lf 1958125) (lf 1958125))) (node (node (lf 9597722763) (lf 126452897726492) (lf 9597722763) (lf 9597722763)) (node (lf 97318390292645) (lf 102266661453876) (lf 97318390292645) (lf 97318390292645)) (node (lf 130306960629901) (lf 1044959921408114758) (lf 130306960629901) (lf 130306960629901)) (node (lf 2023651) (lf 846759197478977558) (lf 2023651) (lf 2023651))) (node (node (lf 14161207443) (lf 15435874309) (lf 14161207443) (lf 14161207443)) (node (lf 12550824083) (lf 138552156323916) (lf 12550824083) (lf 12550824083)) (node (lf 1761367) (lf 6936804511016068513804) (lf 1761367) (lf 1761367)) (node (lf 3195139) (lf 990899680899006496) (lf 3195139) (lf 3195139))) (node (node (lf 981886983952547978) (lf 117654455762972) (lf 981886983952547978) (lf 981886983952547978)) (node (lf 33539064438813) (lf 1022420479036063758) (lf 33539064438813) (lf 33539064438813)) (node (lf 122610245099679) (lf 8560036925811680657422) (lf 122610245099679) (lf 122610245099679)) (node (lf 3457327) (lf 122060555993126) (lf 3457327) (lf 3457327)))) (node (node (node (lf 1597603) (lf 3424615) (lf 1044953874765250648) (lf 1597603)) (node (lf 2751782949) (lf 126455380754476) (lf 2751782949) (lf 2751782949)) (node (lf 4899528773) (lf 1022425978875985968) (lf 4899528773) (lf 4899528773)) (node (lf 893029) (lf 114359141908500) (lf 893029) (lf 893029))) (node (node (lf 112711552835723) (lf 1135001673023848492) (lf 112711552835723) (lf 112711552835723)) (node (lf 8707655931444491223180) (lf 138550545711156) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 14027423888) (lf 6124958620587021942796) (lf 14027423888) (lf 14027423888)) (node (lf 7852433461) (lf 1044949472826425366) (lf 7852433461) (lf 7852433461))) (node (node (lf 1237015) (lf 94564442800156) (lf 1237015) (lf 1237015)) (node (lf 103916265447573) (lf 14227865684) (lf 103916265447573) (lf 103916265447573)) (node (lf 122609976631447) (lf 990900779068473356) (lf 122609976631447) (lf 122609976631447)) (node (lf 3260685) (lf 6789194542823244169252) (lf 3260685) (lf 3260685))) (node (node (lf 1288063580436160526) (lf 94568603549726) (lf 1288063580436160526) (lf 1288063580436160526)) (node (lf 139100905971885) (lf 1022424877485293588) (lf 139100905971885) (lf 139100905971885)) (node (lf 811043) (lf 114358739255310) (lf 811043) (lf 811043)) (node (lf 3277113) (lf 122057602351152) (lf 3277113) (lf 3277113)))) (node (node (node (lf 1237127) (lf 3482023) (lf 1237127) (lf 1237127)) (node (lf 15637749925) (lf 981880382318624814) (lf 15637749925) (lf 15637749925)) (node (lf 1663051) (lf 124809469427768) (lf 1663051) (lf 1663051)) (node (lf 1040495) (lf 6051252714582900473878) (lf 1040495) (lf 1040495))) (node (node (lf 96217938911371) (lf 12483338298) (lf 96217938911371) (lf 96217938911371)) (node (lf 91277957943849737030778894) (lf 1135033558256894006) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 14430134467) (lf 936830095748923404) (lf 14430134467) (lf 14430134467)) (node (lf 1040507) (lf 747685503234785312) (lf 1040507) (lf 1040507))) (node (node (lf 1677910037) (lf 1035926877187244060) (lf 1677910037) (lf 1677910037)) (node (lf 34638307581975) (lf 819296) (lf 34638307581975) (lf 34638307581975)) (node (lf 12691760790363645214744) (lf 936830095883141134) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 3277079) (lf 114360215650340) (lf 3277079) (lf 3277079))) (node (node (lf 53328528793617) (lf 10603839518) (lf 53328528793617) (lf 53328528793617)) (node (lf 1548473) (lf 124809334931478) (lf 1548473) (lf 1548473)) (node (lf 135805726941351) (lf 6936651393026784149524) (lf 135805726941351) (lf 135805726941351)) (node (lf 3178821) (lf 120958627594296) (lf 3178821) (lf 3178821)))) (node (node (node (lf 1646727) (lf 3473789) (lf 1646727) (lf 1646727)) (node (lf 11745452195) (lf 1035923578652721198) (lf 11745452195) (lf 11745452195)) (node (lf 1495254455082844172) (lf 124807723647038) (lf 1495254455082844172) (lf 1495254455082844172)) (node (lf 974965) (lf 6936723451720333836310) (lf 974965) (lf 974965))) (node (node (lf 14026940559) (lf 117656804655190) (lf 14026940559) (lf 14026940559)) (node (lf 3288702993) (lf 1144016568390025274) (lf 3288702993) (lf 3288702993)) (node (lf 121510599237829) (lf 8560009903114404757516) (lf 121510599237829) (lf 121510599237829)) (node (lf 16980484285) (lf 936849888300695584) (lf 16980484285) (lf 16980484285))) (node (node (lf 14563877013) (lf 102261024309276) (lf 14563877013) (lf 14563877013)) (node (lf 101716906541208) (lf 1022413881831981068) (lf 101716906541208) (lf 101716906541208)) (node (lf 122610379350227) (lf 6493974567954688507918) (lf 122610379350227) (lf 122610379350227)) (node (lf 3195173) (lf 6936804525309719674918) (lf 3195173) (lf 3195173))) (node (node (lf 8338730055520019054755) (lf 6862999537914772619308) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1613893) (lf 1044959918857977888) (lf 1613893) (lf 1613893)) (node (lf 15638249672) (lf 999887088138846228) (lf 15638249672) (lf 15638249672)) (node (lf 3408207) (lf 936856487249608764) (lf 3408207) (lf 3408207))))) (node (node (node (node (lf 1204357) (lf 3318163) (lf 14899970110) (lf 1204357)) (node (lf 88859811084653856798556166) (lf 1144008871808450604) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 98530627489893313900199942) (lf 1022425978204897318) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1941675) (lf 8560081965106489327636) (lf 1941675) (lf 1941675))) (node (node (lf 1171595) (lf 1105948) (lf 1171595) (lf 1171595)) (node (lf 103915460059277) (lf 981883680853704756) (lf 103915460059277) (lf 103915460059277)) (node (lf 8707854109071898132620) (lf 16846127312) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 2056403) (lf 999902481436082198) (lf 2056403) (lf 2056403))) (node (node (lf 46732801187861) (lf 1144040758115811430) (lf 46732801187861) (lf 46732801187861)) (node (lf 33538930286613) (lf 14362001486) (lf 33538930286613) (lf 33538930286613)) (node (lf 12618104419557713690646) (lf 846753699920838668) (lf 12618104419557713690646) (lf 12618104419557713690646)) (node (lf 3482023) (lf 8560181050895361425440) (lf 3482023) (lf 3482023))) (node (node (lf 33537050976269) (lf 1144034160575987740) (lf 33537050976269) (lf 33537050976269)) (node (lf 68723570810925) (lf 124808529559566) (lf 68723570810925) (lf 68723570810925)) (node (lf 122610177982622) (lf 936845489046159374) (lf 122610177982622) (lf 122610177982622)) (node (lf 3260721) (lf 936849889374437424) (lf 3260721) (lf 3260721)))) (node (node (node (lf 303109) (lf 3228009) (lf 122060556402776) (lf 303109)) (node (lf 3288670245) (lf 9372080991117006307372) (lf 3288670245) (lf 3288670245)) (node (lf 7047028805) (lf 1022435874480783408) (lf 7047028805) (lf 7047028805)) (node (lf 8389501029) (lf 936856484565254164) (lf 8389501029) (lf 8389501029))) (node (node (lf 7527046280383705464964) (lf 11678031918) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 1433647) (lf 1135009369000722486) (lf 1433647) (lf 1433647)) (node (lf 5839167571) (lf 7969633027961332547596) (lf 5839167571) (lf 5839167571)) (node (lf 138554908508340) (lf 6125057710773940551712) (lf 138554908508340) (lf 138554908508340))) (node (node (lf 84023517438318590189256710) (lf 1144008871808172060) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 103915996881045) (lf 139652204838996) (lf 103915996881045) (lf 103915996881045)) (node (lf 8191327264458147414166) (lf 122059750473740) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 3244303) (lf 999895885305741348) (lf 3244303) (lf 3244303))) (node (node (lf 14966595743) (lf 7527055295275178770462) (lf 14966595743) (lf 14966595743)) (node (lf 69823216705591) (lf 124809334915092) (lf 69823216705591) (lf 69823216705591)) (node (lf 57731139018789) (lf 936856484162600974) (lf 57731139018789) (lf 57731139018789)) (node (lf 3391803) (lf 122059750768688) (lf 3391803) (lf 3391803)))) (node (node (node (lf 139271) (lf 3391859) (lf 139271) (lf 139271)) (node (lf 8560118009301034123428) (lf 102266258800686) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 5302214667) (lf 1022424880169648188) (lf 5302214667) (lf 5302214667)) (node (lf 7449927727) (lf 720658407912374294) (lf 7449927727) (lf 7449927727))) (node (node (lf 783713206245908614) (lf 13691297868) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 96218744414351) (lf 12482887738) (lf 96218744414351) (lf 96218744414351)) (node (lf 8043744303020015894674) (lf 6936651388628737638412) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 2089211) (lf 8560036935707285307424) (lf 2089211) (lf 2089211))) (node (node (lf 2214797333) (lf 102258474139676) (lf 2214797333) (lf 2214797333)) (node (lf 93696104703966975552176150) (lf 15435874404) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 119311374647496) (lf 5903633721598635327502) (lf 119311374647496) (lf 119311374647496)) (node (lf 3391773) (lf 120960239042596) (lf 3391773) (lf 3391773))) (node (node (lf 10625756950164750401552) (lf 10603986974) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 1515697) (lf 1022408385615937568) (lf 1515697) (lf 1515697)) (node (lf 9076870068535266394278) (lf 990874391325884436) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3342661) (lf 120960239206456) (lf 3342661) (lf 3342661)))) (node (node (node (lf 1646725) (lf 3383707) (lf 1646725) (lf 1646725)) (node (lf 12550758539) (lf 126455514972206) (lf 12550758539) (lf 12550758539)) (node (lf 121509793849541) (lf 15235530814) (lf 121509793849541) (lf 121509793849541)) (node (lf 974947) (lf 999890386807996438) (lf 974947) (lf 974947))) (node (node (lf 11879587985) (lf 14362001415) (lf 11879587985) (lf 11879587985)) (node (lf 11879702673) (lf 9372080998813587701818) (lf 11879702673) (lf 11879702673)) (node (lf 119311307415701) (lf 936838891842076684) (lf 119311307415701) (lf 119311307415701)) (node (lf 1720444884832141422) (lf 8560118000500578123808) (lf 1720444884832141422) (lf 1720444884832141422))) (node (node (lf 12550660243) (lf 112155421147164) (lf 12550660243) (lf 12550660243)) (node (lf 11585104751533025091634) (lf 1022424876948422668) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 14967070931) (lf 936836692953006094) (lf 14967070931) (lf 14967070931)) (node (lf 3162407) (lf 846767993571999782) (lf 3162407) (lf 3162407))) (node (node (lf 88253503491431971867082756) (lf 810742497369554988) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 97926090784102505085681668) (lf 846766896543399972) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 128108541313192) (lf 6789140490831622602772) (lf 128108541313192) (lf 128108541313192)) (node (lf 3391829) (lf 120960239239228) (lf 3391829) (lf 3391829)))))))
set_option maxRecDepth 524288 in
private def p36337 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1c7441b86228f2f0efc54642d18c2e06e41688ab70dde129455c906f0daa194c31387970c8e280c85a838f0e021bac3dfd0df10f91e5e30b81b904960b4455b86ef094a2ae483786d5049a194c313870110fa1c8c43786e9071e0ad4501879387462562377c6ad1561188e32985b321ed12961688ab70372092c12686530c4e188c30b8215119619ac3338aa1149a2ad431c85b3151a08cc0f986ef094a2a5c3358a4d0c4e188c1c690db0e1a3eda252c6cb0daa09a418684a506fa0e3c1cc90fc894b16cc3df87c10e361c7c3c98835108e0b5c25285cc8ddf1b541e383bb138e2a5c1c6838f0752061c5018aab04c6117430a8843108e1c8c38f886f10321bbc33d8572894b129430a42d183720b4450186270c2e440a168c79705a241bc55c42d18f2e2ac432186530cd6199c5268ab504c60bc487a86c915520b447b4879085a306e43338ab521ea19ac5268aa104a20934329821505a203344e3859b1f911e5e55886430b62194c10a8797157219ac3338a4d156a0bc487a85cb10663da6391884f0ce51e5e54681b904960944127824d0f2e0f241e583bf149a271c54b822707562ad41f290f5037e40247e482871ed11e5e36b81b9156216c432982150e0e220c442871d0e3e20dc3cb9109149a089c87b8ab4a21b172c3cac795221721a441b51098372194c3138617042a43bc5019103876a42d2877c26305e20b3a0dcc21521de06e452682290cd6440c55c50e5a1ca172a881cab50d8616cc32986ff11061c7441b90f6a1e7189c31183ab071906e646582bf03722ae43338230a0a3414430a45d7883a17320dccaa103722aac22e90ef20de175c36c81f303d6194c3138623042a2a341e48707110a1c7c3cb90f3059e09a41c68a96a1e7189c30b82ef05e243f2837c6c71519175e1c781b91556194c2eb906f152d175e0dc8aab0db2194c10a85d71406098c54690db07921c1c86c82cea1e315c4838c6151032215c423506f8db209a41e1906f0e0d175e1c786ff10fa2204391871b10de20542eb8ab7075e41c454b45d78db215b433d86ea837343bc0f58033042a43c455a85d90bae19a43338a4d15422ae454690f30372194c5508ab90d8e1b5c38388850e3e1e5c3fd910311021c6c3df887d0e46213c31386170b4a441416782ef05e2280c15a8187071e2a5c883c30d06f9441630386130cea0b0c25551038b2e271c06682d70c2612aa0dcca8d0d8e1b5c87986530e0e220444188870e361c7439087bf10be1eac3b49103097a13542678aa9154a2ac435985b10d160c340dc5103951a43fc554910103732a5c0c389c7019a04ec0dc510184d20c341c250ff951a232c29e854702e204dc0a58361030e0c3454b50f1a1e21b2c54650fd856a280a87dc63921f31b5437350f18b66194c10a90f121ef172c87ac5e7156143c6419872321e143ce1e683c3138e061c54b46ff8dae1bfa878cab1109e194c2f386370cdd43be46590d6a1db21f4391886f0dcd439636b90e4a1d7074c4ac50e98ada11cc873c81310fe1faa872c8370e3a220c37f50e38ade1bb4870c81321bf21fc43750dd90ae1e5a86dc2f10752280a86cc79710ae221286bc22b0cd208ba86ac059045619a484750d386de01bc868c7b70e57213439550cf87d610b21a6c047049607ac107434386861a541a640bb80860a9c05d50cd8e8e21b43b750cb81d60772087c111021e1aa2864c30f0719431e34d86a70a794316291852b0d51430e8618ee104923bba861c245048e3bfa860c04502ea023285fc5b90bb218ca85ec1eb041942ee1a182570bf942ce02d90b2a17316ec20850b7a15a18cc3708196a16b093412582b4a16342c47934f139e263c7c21b8f189e2710ec21f8f12a1670fc4215428183e20a02858c43f1e2942be12382431dc20a8c76150ad8dc609cc3194ebf9d7e3b7c11b8ece9d7f08f41218ebea157043409650a9848a0da2853c5810c65429608681750259428e137864f08c618ca850c5390a6a1aa284fc4450971427602d84490119426e2dc86df0d9e1aa284cc2ab2121425e08683390259425684880bd0c9e0ad2849c4530bfd424602180ba8eef21b43bb508d80b24232847c24b00b207ac117508d845e0084046508b80b2093411847e190d61f82844c38503721d9e3df88730ecd421e391908590de1bba841c6d50f7a1f0c391872110de206c2b785710cf6181437750818782415e06681b6905f0e0c344857288eb07f41ce84748fdf1b5c36383cb0e0d1e2e229808c88eb0ff435980ad0b62170c417871d0f161fbc82b861308e941fe3f986150e42212283ec181030a00e283dc87f0f7941e636b830d0d8e0e1482d8700a0c341842d3507790fe208225bc71b110112c62588085096d41d636b87bf0f861c6c390888110361bfc3058570a0af192482b50738c9a0ed415c50718dae0f0c33182690e0a41be82d8380a0a716c435a864320a541b6187834aa0d702a40fc82baa0d3152c2d350678eaa219c39f50658dae198422e86ff0d0215b2831c39d03fa047c7005061a092208282fc13b036941763588647073e1ba282dc88120b321cc3df5057815a0a5282ac30b06f9414e0fe85c2a0a321cc422504f861a0e0a826c315045d412e36c84c10ad9412643f887ca08f1ae437d5045815a0692821c5870b0517e622c841d094d17de2fb808b0bf1) (ReplayFast.packedGroup 6 0x232c2dc85bb156a10cc20e85791925173641385af157206d42ca8aa9154216644e386e3214e293406691370c66199c55a85b3083a1b2425687f90e3a20dc89e85cca26f16040da50a78dc619ac85348278cb22a823fac86f0f4f21fc3fa45d78b66175a390d1470dae1e9a383c0f501b51c1620e85c88373209c0dc45af8b5e44fa311c695062a142c20580388b5f25643118a4d04f206d437188c907560e3418b8a8d0b5e1c1430b864b0c9a0bb41728a9d1406072c07a809f015a271c061818f079615e469647058dc60eac3118a4d04f20e3434a8657151a1b1c36b81b50df615e489b8aaa8c47188c33186d70e0e1da439088870e09415e71c819b1e191c1e3118707138e25645568aa103a6415a8afc44f011944d60e985aa8e0f1c1c0c38aaa8e0f188c33186d7151a1b1c89a87068adb131c2b6515d8ee6456e395806e8f6b219c3da4845908a21cc3fb47b9903e1ee28acc5d50bf91e263918788a2af195c37f4847908e18528a0c6af1549446638d8870a22b09e43194c7f8dc609e4335838d0d361c3a2b1c87f102506e636c85710ade182c88a41b5a23225642b189c718fe2aac36c8aad03a606d40dc87111572195c8a98704a2330eac0da4c7f836a0eac2b189c712b206d44648c7f0b122a740c591191406030405681b91a5d44661398c7f036a162454e8587154a450437188cb1192453c3528315062e00e423386330ca644648aac711157144662b189c7155a25640e9911922a721f43919151904216aa8a7c273229b1b8c1c6514b8dae1c128a4c085011207928a0c563138e2ab44ac81d3036a18d43268a03156202b41fe847721ff1fb438d90e3904616aa63fc563138e06e480f47a78e062a3238fc1d31e1d06d655b8aad036a2aac41387a7203e31fc8a086d50ac6271c4ac859103a63c3c1ed8ff30746280c80486530e3e1c1455c47038d8e1c0a413c6d510fa2204391871b10de20548a447a7955a2adc2b189c721d61e9a0dacaad156e158c4e3895903a606d43d3c6d50ac6271c55681b921c621e42d583558e42209a0dcc1b9149a0f1c54641b98dc609e41c6869b151a0f2c55c866b0e1d06d62b189c7155a25640e9818903161b8c46588c9203e3c3c2bd83db07c60f847f98fd90746280c139838d0d360c5401c8a8d0b56208439187650f4e06d40db813b06aa0d4c0628aa91f1a43fc21481b905d220ca868c06f21a20dc28a4c5710ade181433d86e6a28703345505141956e158c4e391411572450c8a3c3cb15194516089818ea2871b548a18813102a1c8c38d886f11021c0c38286770c061b9a8a1c457203e15c42be8aaaa28318c43128563138e1b8c465870f0d361b44546838d155204ec89089c7155a25641ed81d31cd1448608981528ac7158c22b818702fe2aac36c857110262054391871b10de22048908ab70e222ae489cca8d225b195c36386fea2431b6431886250dc6232c46490e3071a1a6c18a912f08ca2ae454e91211541438e1c783a92259158e0c18563030e2aac36c86e3119623240bf911722722ae438f8633225e18d434d86d1071a2aa41c786f7098e438c55b471f8db2194c33586671542293455a845d0b6615c4409881510321c8c38d871f109e1fdc42391050c2a18e4898513f8dfa1c4a89ec21b151944e632b9138a2771ae42875139830e2aac36c8a8d0d8e44de37f913591021c6c40a8571226711745504563830e2aac313827304f209f450183890ac62a323c9c54b0a39158e52688cb0ac62ae489786cf156a08cc10d8f850f2644c63888ab68ac71b6433186c707921c1c7f9901f11021e4c38d8ab7102a15bc2b884c108b62a942c58a9c8abf157c044856289a713442698038a25f1b8c387512d9406191c376512ba1be1e422a2c84f0ce914fe2a286990a7d44a633186d70d8e0f24380512784b617f2892c0ad12b1448e2dc85bd0459210e39188430c29206e390881aa243191488fc6d722361b9c88ec86f0e46204c43e9064a237117433086d70cee19ec37f84b70ad9444e4398814a207029c0c48467007116be1a685ae88cb11942308038896f12dc40a50ed806a063a2d7c2150b5e09cc13c8a03149a195c36b86230e0a4364877506f875e193415a45afa2362a7431d91031406195c36b81b9042a16bc88990ad1562193455b86ad21da41ba889d11b153a18ec8818a030cae1b5c30e906f10fa1c8c427886f0cea0bbc15a838f075e444a88dd10314061b8c0dc82150c9e16bc88d863308c62aaa88dcaa108ba195c36b906f11021c6c88d51038cae41bc550910315561174440871b0dae446e40a8570a1cb179c2e545af8cae16bc2dc8ab1156a1b0c2f390e4a22b1a0437f5103a2062a7431e86570dae1b8c0dc88cb1192118c0c389c70312062c4ac91170c66192c55b83a3222a21bc391887d22331fbc54651178b7616f401c51158c96444e3768ab6a20706e488151118d8a1bfa887c8770fe3215c3f851038c7a195c8818675109e1c8c884c87d20df41bc37f510388b2195c17782f1149a0ba406284ab151a1fec363871f110a1bfa87ec63d08b202b423950f78ce2436e438887310a142d6824884ea013193c8564fc98cae3da636b8700906707cc11944a584f20ba2168c2f10ce906e62528ab905a206e4526862387922a320dcc1b9094a2ae48378653042a089c55a86ff1106)) (q (ReplayFast.packedGroup 6 0x88210ec0510439049e01e8126880b01042024205807e0812111c0510445048e01e81228843014c210441f80a6107a211c05308451d7e439875e8fdb21cc3f647ff90e61ffa414c87310591cbe43f872e900b21fc402476590fe1d923c2c84d0f091cde42687368f3f21343cf4741909a1d023f2c84d0fc9006e433801a8fb7219c41f47d590ce1f6a3c1c8670f051d5643387548e93219c3a447af8faa1eba3c7c7d50f1d1dae3ea876a8ec71f543b1480b9052202a3f9c8290fe51da641487688ec320a43b0484190ae211a400c85710a91e9643487a48fbf21a440047d38fa61f7a408c7d310211fa63e987e8903f207c42047d1903e1f423d0c81f0f411e1e40f87868ef7207c3bd471790da1c5a3ecc86d0fb11c5643587148f9721ac3e5477f90d61dfa345c8650d152126431868a8e5f2174345461590961852396c8490c2901be397806e8e4f1cb403747258e4e01ba38cc72500dd006e38c801a8e2f1c5c00d47c58f8a1f548d3c8891ed1439632a85b321c946961e2837f0d121b5c1c086130d0618347b48815910221cc40a857286fb1b6c1be43858db60e121bfc6db06fd0e0e36d83828ddb1b5437645718db215c22b7c6d90add15ce36c85728b8316c42e045c38b62170a23ac64908e90fc602d83f0a30f16ec8c3516780ae459a383c0550e0d20ce02c8832a1ab092c86a50d780b2435a05dc0fb0175411e36e9046a19f016c867506f84e641ba890c0572241432637190c8a17b092c85e50a5808a4292855c0452155468e12e9092a343026484c422b80b208aa116c059045908be02c822e84670164119442f80b610ba219c05b086510b602d842c8857016c215443180b610c2387c6df0e1d08c602c8230841b011c106504d80b241322c1c6e10b05410e37090428183010c06040bd808602f20fbc5bd03ed0fd62dd83f482670114099412f808a04ba096c0450259037602a80dc81c3015407045e38b72178a0a6c0570299053e02b814e82a7015c0a9415180ae054206fc05501bd036602a80d881b7015406d40bf808602fa061c043018504c602281308297015c0a5519f808a04d22f0c5b90bc1177e2dc85de8bbb16e42ee420b808e082a109c0470425083e023820e8423011c108441180921042207c049081d105602484148827012420944178092105a82ec6d520b91bee36e86faa247016489150b9809242e238ac7150035028e0518632a33b15e40c8519b885e16ec1f986a8a33318ac13f827d0d52465e26b84d900710fc61f8842ca32b015402c82e6a1b3198c06687ef21b20b5a8c9c64303fa0a3a8c8c05b0a7d463e2de862b041e0ada8c6c4590955462e2668510a31334b471c81991e19461e223844d07e9461672981991a8d42360128027031d421e36a908690e3423417245cb8b66197c36585ca8b5b16b438dc71b10e1172e10d85ca8e031b5438047bd82c2434a3c4c7890f791e563ca82cea10b1b5484251838d5a18fc374c6d50dd13cce7a18e6f06a63cca3c6c8570f19460622e904a8dd71b54375505584d2415286fc4c70add1c0637490df0e011fee42b87faa10f421c3de517f86321aa28bec6db04d20eec1be510da1ba1f0216ac65f0d96086c88682d48f2321fc3c8517b846e30aa8b5d16b00dd45e6037916b016945de31382b6a2eb011402485110a92169a873d0e708dd20de41b88690ff120c642b88308e53219c394806ea2e705bc04651718a5214c40e7475190d61d4242fc87310be1a2a8b0d1610ea945be406874790da1d1a8b6ca07072a28528b5c7330e4d077e3b881dea2d3042409f516782e2052a3d5c8690f55459635a886190d2218434551638eda1cee435873aa2c3219c3b8514790721f02399c86d0e6544f60bd80ff011944de080808c8ab31564395c06f0e56203a3bcc05505d915d64338778832705f40464191832600b40c84515870244242ba450d8a1a1a4c28a5133862e0c5423251098f8a1f5440e51078db60efc38150778b56204e83b8812901321a44045043899e410a422c6590c2a211425347fd90521ff2417c6db105d43ae3ea87c4a14f0bec172504f85f60ba241cc857107121f636d83bf220d1e5e36d830d077a0df238ec797152d06d60da8ab90c6a1c74325864d0dea1bdc5018657221221fc3f5884f153a2a8422c84730cea0a2c413c4b11ffd1c760da87128e0321f43de85cd8dae1c04341837c836b06d4898438d88da116425884ab035e40520dac1b5152e173455586ef0e3a271c546830d077a1b6c1c6837f0e4741ec437471d8c6a187c30d86170b322a341c6887710de215c43f883910aa1ef437786e70c1a18441348a4d15621c3c36086cf156a43942f382150ce20bbc17246ef87362562373c6db209d17360da8a970e222adc1c6886f10fe204c89985ae871b1b6c31a838c8b5f1b6c2b841b58c3e17345558aa108ba18740da8ab70daa18d42b8881310fe21bc1c6c6ef0dcd06d64ac85cd155616bc55c81b50e461c74371870d0df218cc352838c8e3b1734555871d0e471b6431a864b0c9a2a74501845b015a11cc3f58723102615c238ec5af157206d4371870d0c6616e45588ab50bee179c65845cd8b5e2ae42e691308e3721cc41145cd8e3a17342d78ab9036a2ab431a86d50b32271c55886ad0dce21c438d882321d616aa38ec5af157206d42ca8aa91542) (q (ReplayFast.packedGroup 6 0x4cee2438410a673173c216533781d600ec02781090e4a1d1c99953358c3e18c424f53338332048a998c4550bfd07ee0fd8402a65f1fa43ad532d8cce1c3a995c5ff2653021c2b35327820612ea992c48d09754c8e07e84b8a64304f400a821ca37f118c8df531f8c2e189424f531d9442152c511531b8c9e49ba98cc7d30e9d4c5e0bd8566a62b022c04184b8a627044c8b350f78c7243da988c43b0e514c3e30e863105694c361b983e4a6171934247c6bb0df511f623e848f0c654c2612e9280a60f058c084851902814c1627684fd0d514c0e24284b2a603046404c838703294bfe1898376a5fb1d2439f52fb82321aa297cc03508554bde0848122a5eb07bc10752f3866604b21a0c2570066043c1a0820ea5e3092c115473980d6019c03681ff0ef61d3439c92ef8242003c05752e980d6019c008801525d14bb6298814e8ba317442fe52eb821a04ba974c0af251a048a973c53b08554b9604c80bca5c7021c30052e1814a063a96fc35303d2088296ec7330e794b6e1f58412a5b3024406952d789f604ba96ac4b925a702042b352d1812e03c406d45cd90821f0444285cca59f3da4966d05b06f94b2e04d80fd01794b26129820ea1ef43dc87c52c784aa0832962c5c50bf9457e024915ea587456c03787570fd2050400b841ea58313542a052bf96ae152c59c52bd8d661ad455252bb8d7a134c28852b98db21b5c5aa52b781d2039c77352b58eaa04f24a7c4e3129d4ace01e8041007e3812958cc91184a171c65552afa32e150283cc44320f14ab60f481fea5570a8c10652a997820c8c60952a78de21ae42098498a54b454c8a552a387464a8632386eca53f05dc8cf529d8a96047c25f84e6a53703e4061529982da054294bc0f301bd4a5609092938e8e1d4a948c09f031d0c9e3d28326a3971abc8e5528f8a9616a2935c64124d54a3639b874aa50f456c943528b910e49f2944c11b09be00c40c75287901e155a402c80510414a16340860b0ae549061319240a5071af4354528188aa180293fc1fd0d6a170293ec3cb0e0549e61e69278a4f70e5442a52798cc6452a93bc3a9229d49d63038382a4e709bc15c527184de0ba2937c26f0c6549b6260856ea4d70ff42e15199861e46648645269870e1aa2933c45b0b5d499625b8570a4c71ed41b852618c1e15ca92fc09700714976335870ea4b7191c87c51e78d62479a92cc6610fdd495e1e39240a4ab191c1d1828ea4a705ac0a552518da6177a927c5b30d962182844c665211149362f285dea4970314174524984f24802923c3a1248b1ac4375524384ce0e643cb5241819a199416947c78f8e1d24090523f8e5e21ba8aed15d03b948f6394873ea477022c04385688d170334332918c8a3b1a2c28e523982761b343c9c4bf0f2548de31882b8a46b0c341bf523382e20542918c24f046148be041808703c948b610d8f7ea45705e40f2808306ed48a60428410a44f13342875225a1c215c2911c6bd068d4886205850aa43f020425d521d861e0d1a90dc3d905c948661568632a42f05b40a55215810215a2909c30b0705484626785850316188a907c30f0d51483631f86ad21f1482e1399200a41309f413f84d2a40f026c8485205840e0ad2901c761034948061d390c8a3ff0fbc20751fd805e0c628fdc5e5083217728fcc81b0add47de440911921f147d6267850a8f7f1efc37451f38cd217728f8c1ef041547be3288632a35b0fac215480ba35a21e2401c6e90e460dfa272c6410a961acc25f83fd09ca11bc3f888028d17202c34551ed8cce1b3c22384550bb909ee33386cf0bc61774128860081ab09ec06a82e8a3d7104428551e984a208aa8f3c3a10dd1479635791baa3c70ffc3e9806ea3c31fec2fc51df899e10342c2850a900f446440351dd822605bc0a551db84ba17fa8ecc8790dd1475e17482eb04ee08ba8eac7a10e4d474e0ba812ca3a309e48a651cf863200bc0c640e1813e03828e6c10f0259472e32386e8a3931c5c39e51c782821d4438c51c5813e036a8e1c1130319470617f82fd011946fe2c291bd899e160a822c1d32089204e40985a8a377191487c51b784d246da8dcd0e121f146de1cd86e9236b1c8c1c0517981ee037a825c45d22f2412a8d9c7fb103146c608081e4a35f14a42b351ad86aa169a8d5c4c72353116c2b9517990321fec25551698b16104a882c24521a544061298212a1df11742b950e986060c0404650df8fbe205a86cc113029542be22d8570a12f13542c1451b8ff2202428d509581ea037a844c263108141e61f5842ea0ab414441a487f8e2a1c62439c45b2095188e18b862290db00ec8bc45158db61452422c459108921ae332910490d31b6487448678db64222417c45b105d2196021909490c70f1c86c42d58b660b52382c6c90e09217612490ae90af0efc83c45f98cba17e242ac6db20a92136027916890971b5c86f456d8db215b2423c65b21dd20fe1dd91008e071b5c3814135808604d2416c175212d0e0636d8380824300f409045c98b661722100c03f0401080e01f820283ff00fc0ff4401808210021ffc04107fd100e0208402816700ec05940af807602ba058c03b016102d601d80b48283013c0a0413f809e04fa0a1c04f028504f6027813c824b00f409240cf809a033a069c04d01a5034602680d0843f014410f422180a2) (ReplayFast.packedGroup 6 0x2f4107802d25ae0d1a42ec45107c62fba102c7bb08a2111c22a8435011616ec3268691076a1bec5de943b0c5218ac35285bd08da1274a228347041e0ad41f18beb17da4f745ee83e917ee0a0c42e85bf040a4d1420054458b76193434883b50df61eec5de862908a21274044808528a142e60748b9e977b11348b447bb8b76193434883b50df61eec8b4808b28762ef42dc85bd045e42e41f18be2a2d345a420850b98c9a0ed434886fb28761eec5de862b0d4a16f485c82bb288a094ca30c347041d5116282946907c6519a85cc6a5076a193434886fb28761eec5de85bb054651141a2945d07c651825dec62b0d4a16f42dd869105720ad4249944521720d1c045820e8f7719341da862b0f760f8c15c80f9177a502e9c592e4977b1a9431583b50c9a0ad415c943b0d221bec2de940b068e083c045932528d62ef46288bbb0b7217dc18f8c7518be51b62719428977b314c634831f177951ae2dc85f721ea3292a05c64d0c560ed415c80f90d221bec0b994508f7716e41da85f7287616f45f58bf728421eeca14940b1756516ca34822f28cd51a60b5810b025d1eee1da943b0b72193434885f717ee2fac5f18bf12842011c124843d008205a435185bd09c24e2c288946b06360824095812906e21eec40885570a2e51a45f082fb045a053ca3354698c560bbc15c944128d151ae9e5834d28cd51a618d812906e2445c3db8097171a0134074915aa8cf2f7c2dc85f717ee2f8c5e1835328cb2b4ca31c5e715a951862dc85f717ee43d62dc90f4a8bf179c55a545da8ba2ed418e8baca8bb0c7c1908c00a8432f9c5f186a50d222f741a2831d2841516e0438209233d50eea1d94598b7217daa2bc48d01795156121823d17f1514e21f8c84a8a30434972858b025d50ee1f0943aa897512c392544f81d62e0aa26c7290e4a1cd4977c74725dd512e3a38126a87719341da862b28760f7c15a54458a0a124c20a494fa552253aa1dc64d0d220ed437d943b288a512624684b0a88f00f40208bb6a88b18ac1ef82b8a88750dc5be8199176950de0cd9436a877507c19c943aa883009403880bca87f0ce4a0f543b876a50eaa1ec051009a2e42a1dd43317dd50e604b80dca86f06745b75435a86a311c11c8c2aa86b091c11e8c14911f111c447543398ca32945dd819b27f92ea65dc8519175150c642087c1070550be0ac815f17aa4f2c5de542d82e6467aa15c7610f8550a62dc94279672179c59d5425821a04ca87ad0f51569508e855807327b150862df8ab0a79705ac9e5541f8b7a4f82a0ed07b0f45506e2df8beaa833056409f541780a6013c5e85415805a04b2a09c6970d4616e42dd842d0a8550462dc85bd045d503e2de940d84ae083a273d0df09cd502e5f584e317e15026263856ea80f16ec27b8412911f16e42dd8529085d2236446888f01195016242940388961042a00c35317854f6602293d8a7ff304c5e0832118b14ff62dc93fb934e179c4d553f98b364fde22892d4932705d48cf49918b722642202c06f0fa610124c8c9930bce26429fac5b912ae179c4aa53f3889603f424484baa7e341641bf53ef970e06645df53ed97e62e1c0cc93b5177d4c9607e9324a7d7475417c53e9869a0b929f3c0fd09654f963bf8718a7c706140c09116a7c3095410753df82be08f499b53dd97c62f741908baaa7b73254654851917b14f660868099222d4f5e27d929ea7ab11742b853d390ee21bc400907b24ea19ba9e8c45322b3040c25c472b889245622aac72b0aa94f3e39387b921514f3630b861f05d1203e21c83e909c610842ab87e5101d4bb60b892eca797042c09653c982e214c42238564a2b309448ac53c7849e08ba9e2c10b02d6053a9e1c1eb04154f0607d9090a77f0b347b653bd849a096c2f053bb862a09f48a653b98bc647a42ee53b78c9e0aea9dac17721553d4e6938f5305123eba9d9c0fb020612729d8cd851cd206c478753af8d8e3da29d6c4630b054eae12a8212a7531b4c8cc53a78066083a9d2c5b90da64a0a9d1c5110926143a941c4cd25054e863df86fea73f131c9ce47058b661c129ced0f921c243ba9cdc45d0c72489487c5399806608aa9cbc5950e1d4e561c39304a72704ec734539182de05429c7c877100219ba9c6c4d50a79077e39481dea717162c82353898b0e411a9c3c13b1d2d4e1639a80aea70703b417c80af0f371ccc3cd53818626043c1a5537f9ed218341be537d8236137a424c849106217029bdc7fb094d4de6877881b26ef21e437653758cae18ec337537384ce0df29b8c2b505760c0c05e536f88c6119c208536d88160fd282fc3cb20bd4dae34d8344a6d318e43765365861e4d929b3c4630316128424c80fd21214d96836834502ea04ba9b1c63921f21ab453d53619052214242dc78f10b54d7e15e82b9040e09d401c535d87361bb29adc6b1072a1ba285ad0b50dfd4d6631c86b121f146663719198a6af42d4337483b8d5e43e23d7c5cb043620ec3d78360828b00cc0168145255d4d1e0879346a6ab0c840ff5353829e045e08b81150d514d4633482e4a69f063492480d8a69b138c9a5c1090249128e30b86250939126e251861d0935125e24b84830c654d261b487b90e994d1e0b9812ea68b1dec3ee534385c24c6a9a0c5c7043d4cfe0b7824f06ed4cf63a8877f027a08740d482bf01b1)))) (q (q (ReplayFast.packedGroup 6 0x1aa42bc85fd0da6167a2b2c44f186605f42b294cea5ff04440898e83046a30cc2e28fab02fa533c22a8565a9d617f497f93a48223044470b856529a20c6ca6b8fa702263a0c01a94891f4a17149848faa82231594a688313046a00cc6188c3302220cf4a5386a91eda203e2e9822e8b8b1464034934d0e8a1f84a6a4565a9a2535c7d381131d0608d401980351f62538c121823d1e723db419c822f1c2e1714369820d0aca3eaca58864f101e53caa58c1131d06535c7d394d1063600cca718fb104863ce411a823d1eda08ac86b83391c2e08bc369820d0aca3eac13782b929e23b8ca5881131d0601a40838035186230cca3b87531f5a1d1c24b934d29e710547d254f1a4e253be0de92d08acb05f42b294e988a23ea2a6fd2d124e1203e0348519101d534611a803329a23ec412194dea9a353a4a6b8fa7046a53aca688faaa9db05d41bb54d182263a0c11a8033006a30c4619820f1e7208dc7b6822f0b8a174c0878e1703f65342a75c17d06ed07ee1f4806d0a3210843f187470fb207eaa74d4d7046a00cc34694e329cf0ddc0448600a9cb10849858402a9c708d47d8823d1eda08bc86b85dca9c3175411754df841e3ce2a6bd4df29ae08d46188c331f523ebc850909f01024bfaa6fc03529bb3ea4a6cc4450855535ea6b823529b20ddc04492f90d261a3408985411f5a1bc4a6dc5790b1d5366349868d186230cc19d8f39046e090c7b6872b1f61535e0be84470aca14a47d754d580da08d41f484210b8a17f4a69c4531f5107ee0368069269a138c0fd54d1a9123e92a67c17d299b11542b354cb892602f2a64c17d08aa159289bc027003e112c89b54c781f202f2a62c0db1b35530e1f08ee2a98306aca5fc1131d0552f627084e3081e3e92a5dc3eb0886103aa5cc25d011952de3dc8758a96b06ec0a854b3888e10aaa58c1a903564b446cd54af8226053aa56c09701e202f284ec257213952ae085814ea95311442b354a7847608dc7cd83391e71529604c8864a94704343f2531180a64c42a50c01f004e0232a4fc1ef0631527600e80250119526e087812e86770cec19586a8a9330724a4552ef8e664bbaa4bc451292b040425954938a5210aa8f1c05307d2478aa48c32b041d04c6098832d067a1aa2a47c11b099e0652a46c3372149027604d809d0c65522e2969232a913113c2095487859a033a9e1c24b2785521616380cea907021c0a8436d807a0db2a40c0f1212151fe2668546a8fb010c07c808ca8f71144259530b8fb21f8a16ec3b726150b6616c82dd0c6551e60e48150a8ef146409f5475851202ca5dec23b177951ce2278600a8e30144a37c72728d71ee41b454678f0e0882a30c0850106104c01b820ea5af09041a883688fcb05dc96b40058fca456c002841ea8bb028416c80dca35b110c8d6478b82061e2aa2ac2db045a00bc06e54538d76083a41ac51917b520a62e0882910690dae0b2836aa8a3027c88b53458c564d12a22d45d17fa312c1918bb0a877039c5cf5433886a4c943e4534585764f7415c49918d461a441fb84e30a222642956c4fb28d145ee16282f8a2d3055c084813c977b0d3c1b44b978bce2c523e4d45319491f1ea2a917b182507fe00a81fe8f770c8c956436da2b61d2c09140d981e2025c06c4205876a18ac326836d040a0aec12982b8840b19341da836d010601d434886fb28b2081497293d9091a50ca1b6c64d0d220ed437d943b0c561a941b68025004e01c43dd92e50b120e923ddc073004e00943268691076a1bec31586a50b7a0aec1078347025e161c1d2d14d03290db62dd864d0d220ed437d87c922d25164102943b0c56508435285bd05062ef41b6808101ea03ec15d820f06360d1c086812f222e13ec04783a5286e0594a058c7518d211043dd436d8c9a0ed4a1d8bbd0d221bec3e49459040a18aca1086e5011a0db43e392e5091a31940cd934486db055432683b5287616ec34886fb0f9245a4a2c82050c56508435285b90b7a0a0c15d820f06360d1c086816b02ee445c047809f074a50dca058c7518be2df46348b97179a1104124804101d601340d5871922b61cec3db80cf06da0afc1a9822d1835502e0ce8b8b16fe2e145b684410492502aa1bcc4b033a2de2a10c04700860aea3e4d459040a50ec3268691076a1bec31586a50b7a0a0c372807700fe0214044808b086a2ef4a1087c70576083c18d8347021a445c04783a5874a4ff463a43a58dca0e943e4873727fa2e2c07580ae8f8f1a943488283054602649ec8345222e041ca1b93450f8e31645fe832327e91f1e0af945d0f8e0e92a1bc6a50d220d1463a8c4b28ba4fd2a10d42118ea312c3dd92e5091a31923ddc165049218ac2de82bb28862df4107810d007603ac18d9117013e1eeaa10c62b0b7a06740cd9345057650dc5c58b79041e04341248165063604bc88b8505013e2dfc5b6940b8082013407390d0a68b4b949ec848d17752ef631586a50b7a1a4415c82b527b251823ddcb97009a4342102c5b9040a4d14893943b0c9a1a441da87bb0df64d14352820510ba0d1c9ee83e30b762ef45f5942117ed4f762de92c8a68b193434883b50df61eec102885d0d4a50ec1a3862b0b7a0ae415a820f0106021ca05856890bb05dc27d8568840b193434883b50df61eeca1d862b0d4a16f404280890116081442e82b9056a) (ReplayFast.packedGroup 6 0x53829a2c61926894ce622493388e0b197438252e7888a4b9a96cc0e525b14aae12992aa909b055c426483f8db620fa09ac173026920b6022882ca903025ca4054ff82e64baa96dc44325b550e60789438a80f1134a03532d8d9e4cb29c5c64b27150fc622283f0a1ab07ac86a50cf8886433a85ec047217953f61df87c510f953ee13383bf06f953e636793b8a9ef06ac6d551f7a3ee4ebaa49c313292553d60cc8e20a9e715c425b8f688c07180c30392cea9e3166c99654ed88aa15a20c9c259032553a6129820aa9c7096c30054dd8a66053a19ec175233e0cf4a4d54d781fa030a284c4f50a121aa2961c6d30bc10016961800500061d5c0a054d58066053aa2ec23d0b7e07a410040a381ea0374a2e80a2a9a703dca68c1cb2389533e12481690e51531602087d50e5200341ff52e981f63e9a39cd2e90e71530e1908126a98309ec2fb54bf8c2e189c15a479f8f3e1dcaa5ec0f701b91e2e12d878aa963029c0528632a94f121427b94ba8b8b03f42e25493862200e2978c1eb25e112ce07b84b2a91312c42c58712a65f062401c520f8dc6483a984c45908dd436e86d8674a47f479c184923ea5ff111421652fb8a1a142c35e90aaa5a71cec3a880d1001e04f2175c08525a50b8e175862705c50b4e32d82d29d07118c3258e830d261bea97cd0c90d76187c37d52f784de0bec9e682b8a46b22248a5505f9102416491a47ef8cd609e41f182e88ed7417c3b588890fdd3e6e7cd84988ed316ec20941b78ed206da911c16d21b145be07991c4a26f13542ca85828ed31da444350bb8d1a1a6c1a35097806200d40c64fb181f23e9e04c90909f4b09a442b4f9b8c9e424424d4e83837e160a619c597212d203e0ab92f68eb70c845544759806a488a3a2c32106e111f614182108237046c97d441f8122107a034cfa9262a01a220fc0e501610d0614e863285c307a410e42bd88fa02f2034c10d00d1088e223808c80d3044c034411183860792034d3091f62088c7d5932f1c2e041c01a8e8300d204447d284e3057a145c28c94dd1f4d0af622082bc822301a474182231f564cbc70b810705c20444771834102461d147d48751292621321a0c34108963ea21a0cfad006a107ca5e42e1806a145c28c8fa7088610aa088c11100d24c247d882231f564cbc70b8fa7088611040838035057a138420942bd824645bc2ab411180d23a0c1118fab265e385c083803502224c1c3a9874702463eb47d4844b090a52f2088ce831f5244dc0bc834080d33a0c70b80691f4e0b8477181111f4a0af43ac411184463eac28c93091f6211049978e1709c60fa40888f390b7e100c3ec880d0aad1d667d4844b25fd171624480bc80d301a42228fa880d3385c1708ee300d23eba170c02d294e3ea2034d2f90a2e3a0c02793091f62088c7d58441265e385c01e8069020e009c00f82e1027e1d643ab875b0f72456c40880e3011a05e47cd8557023e0dc2170cfad03523a0c08c919d23a23e8c0d892971b35088e1118fa7088e203a111d4bf005a385c85d8ee31f52529c228932f26123ec40348107004e007c0198c311866524ca4480e301d61714073808d1a1604f46cd817d0eb21d4c7cd87870e8e048418d83211e72082c14e9439057e52c41708222a963114423e84b2a91342ec7718fa9292600b470b94a72911524e0d49492a94f06646858fad28af03f4a2b5493805a53046cd8f6d81ee036a111cf6d0b8e088aa44c05300d24c247d8843b265e385c01e90bb22ba3b8aa3ec4e10ad142ee7d4845121754cbe70b81611f36057ca615309a9a61802962c7b906e14aee0bd85688acb11542b242bd82023ea2159c2b30c3e0af2911c53108550fe6048819900ce1ccc3a380b107f24cca85dc17b02025282407c03529263eba2edc08106ed17460168027003e00cc95d441f890a3ea2088c157007a00cc1f481110a32013c0348107005a1d143a587e10ea2456c20f947701c603240d494c48b8b009c00f80e3011a05f41a0cf9b06a23e8a0fdc141265e1082088c341269901a6019823502263a0c0348f9b0482092479c8fb10222112422a844f1f4e3eac7d281fb1c2e17141a0c31b041d07ee0348f9b04923ec41208f3904763db411a8033186230cc0fd411180d23e6c1248fb104823ce411d8f6d046a00cc6188c33022207ee4078340822307ec088456582f651f20fdc03500d23e6c1248fb103f652247d28e1704763db40898e8306360c4c1a390bb0d1a1a4c35d85d51f4e17147d5855f0a8e536c7d641fb80d204441899222822300cc0348f9b04823ce411a820e80d307ec7d882431e7200cc11a820f046a00cc0fd8fb1047a3db411782431e72009c00f802d0222134c2708069020e30c4619831b06261af4094833b274a426c70b85db024a3e9c3a285651f5605f4a7485668acb1d440898e8300d2041ca3b81a90b4a3eba0fdc027003e00cc016811109a608d46188c330aca385c0fd8fa7089253847b682371e72083c2e8833a8acb04a4a7641fb8066044c74182350aca0c6ca758fab26123e9410783771e72022496281faa61308d4227837701023ea497fd3031f59159608e811109c2044c7418069046a041c0168c31186604943a2875125fe3e942b28fab28ee06a47d7930906ee02040bc80db1dc653046cd5309889e009c00f8033005a134c18986bd0a1e)) (q (ReplayFast.packedGroup 6 0x293ab12d0970859176e04185daac471b4c213853c852f0a5c15286329f4b198c7d2524185e24902afcc6d30a81575e04095f8a36b0e6c8da95d6ac43180c3df561f90de183483d887cac3b4464906561b822a054a843d08706f91e5e1cc8796a63f185c98f504f8cd6413a948c1cb25214c7e98f84a1089612e2b0cd08f0565585e1d18f04ac2b047c1ce8e30a4af098c1789256ac2702b41ce8d24ac2318ac31386e3225e1b4408d92e0ac1f0dcc106560d81020c12b05c30f069604349b2555387be554ab04c17903c9581e0668dac864f0c9c43a56058ad2150ab01c5a50b05580632695308c13130418686db0c1157fe23185892b6a1a4c2c154fb872e53eaa98c2fb2a6157f632b94fcabf7099ca7e55f9828e0784ad855f7806606328fdc4590cde47ec25355f58c7243e4437904922ad57ce08b81528f8b1f141c25147907e451c2e5537f87364dfcaeb55f1a11e0b92304d1072b66220c3048860a4c321d443788610ac649828e5c2670732472c391837cabdf1b6c133954eabdb118c2c48c32aa9f1164aa75111909612dc88855eb8cae4442af4d4b1032956ce36c86ff110656cc4405557872e099c31e9556a98f0264a6350638422418aadac64b2b695076185826703fa0e0ca0e8328a59f0f0c3318269259d579ea58818cabcb4e5c3129136abc7199422c8842ab071174ac155e1a2c2050aaefc62705715486a8f95210b054dfe437904920f64dfaaeec6610dfd537e17d94df057155be2d9956eabb70c2caecc26907054f3e12293ceabaf0e6c37555d588c644daae9c20f0565472e1cc91caaba3438493655cf8c6e2102a2ac24d28a94d6e1e0935aab9b093418255cb8d2242f41a255c9a0e24602ae3c1ef0d51571636886a8aaeb1b8436891370c5211a4aba479784ce1e5aae1c32f0d515706a348542ab7f011c022834aab7b02b468f55bb8cd64e5e3689396aa4b05aca924d9d9dca3a140d58d9cab731a6c38755b7903621caadac5890df556ce430911324c156c60e795af813e0372ad6c09101ca02caad5c44d0ad156a63498546ab4f150429f84d7085956962d9845d2add568e36f866b2229568636f866b214546e68dc9180ab3f0e24319512f8da2166c8974f0d9b723a940d58f0ca52b04240ab9294ab3b52c4ab2559baa764ee2accc81324d94b8ea76845525c549be33385dca0671934102926e9ffb3ff437c9032a0ff41fc98455978da219acac95595900220921bdc37b1081564e2cd870eab231b4429e558f80e200e2ac6c463093d562e3f8846eaaaf555c1c15589a9261aa2ac3c5bf080128e61fe9308946b28d42f38a38ab0b116442055838cca2102ac0c05900b6178aabfc631056d1e1610e87850ead55f622d8472908f086c423557b83d608b2abcc0eb0cea182c2395295a52a04f2abbc10f026545fe01a803722fd55d608d818caae7138c794557189aa1aa2ab7c65d108555b632c866eaad701a40cc8d0b2ad302640ca5567805a04ba42dc85b0ce9559608d8194aa6702249715361a6c219baa98c26f2a6654c486a82b4a49b437440082cf0ce2085492655638cce1b3c2ef5561889a103aaafc61d0c620aeaaaec04700860acaaadd32d0bed556601a8196aaaf1a1c4205555815a192414940bf81f602faaa9c3432aa3094c1064f059c6234940cc8f04aa9f1924420554d833e3c12aa5ce9f035636caa7bcefd29ee3a52aa4c17525d5125632c86748903120424a8632aa8f200433a4eb1883a3ac266ec19b033a3372aa2c09d01794dc69b880990575550e9b08670aa8303ec061553f889a104aa9ecdb11e0a06ac74e50ed806243b21f6c3ed081d54ee02d8429007154e6127822caa6f03f47d35519aa32160aa9ac0a70132127aa99c2b9295a0b8aa98c2b9295a49c2a97c05700aa073aa96c103263d1c1e172870705d954ae01880daaa53126c24f804908c920be043824f025e0d2230ac45b0c2a21048758819105d205688884c710294dae187936b021a41b49638346a6d70c3c9b2820d010e09540978346a40b1a349b5427184e24812a93c27921915496085814caa4718fc35685c0aa4311a401c551f89b6119c2c1551d88c64022a8dc45b244a4832a8cc6a30c651e5e37487230f2d545e13982b48f2b086c3ca9508a8631b6ca18551584ba180228ad14b1f92183430586810a2906de33180cd036e3da2a89c64f276e4b2415c5511805e00cc0c7550f805e09c49b8550d815a0e7467d519381320302414c6370bce20a4a84478f873e098c178905d23261e3c43d550b869a52fa3dfc7bf1ed14d6e9ad872324f554262f385caa6e70c2c1c89372932315244c84005809e0012311c6a70c4547de31c91f6a8d70904a3543f982be0fe28f1c43723c504c60ba8130a54f192c953519b80b6466a422c63b108921a622d8868a9fb1b1ca7e54cf8882533a96bc15925ad051603d8144a66f056499b52538216494a998c25d26614cae22a932a8f5f1b2c3d7518f8c32463aa7dc30d29f553e633394f8a9870584a614e838b123a0aa3ac0ed28e951de0ae9476aa0f06fc0f247bb846e1eeaa17c167285d515607a9454a667057c999534d82ba4d329a0c23d26814d561209354a9e31b3ca7854dd82e2537299dc45326754be61d692f8aa0b05eca5445d182521742a48c2552921540e12e94eaaa03113c20854e184a2) (q (ReplayFast.packedGroup 6 0xe9c8a6862714f25a2428e8a71272e29ba135c79309ca18fc35586bb23721aec16b84e501262da41358a79159a0ef41868b4d0d2256848e58a2c84d719643c9863f06361aac346851d107621dc43a886f10f220043d5907b06aa19d4ab685ab0be6179c0eb81d504d62b2c52c8ac90b2a4972135c7fb077a0c34b2982f90f3a1ed43c18371070a0c341de861304d612ac10f81ab06b11aee16b879309ca18fc0498b690d7a1aac3488a6d158a19ac35d8b3521461e5c51046bb8d564e6a16bc4e516d20b5c27287930c7e0f0435591b712de20fc875887b10750b5e32c87930d7a1a3406683c104d21aec2f282d7284d1aee31f956d10a244649ae89948a3b20ec38d906889cb2da434187930b621aec35e86ab167a27942728b5316b6219c92495bb15f62d2425f854b15b21b6c186813b0d9a1472433c6bb0d1a2cb44f28695150a03344338afb074e45340708ad90c4e0f1c38785791b71219e35d8b2d15b22d6c3b389ac8c8b04ec43344e58f261aec35e8b3d165a18dc2d8865926fd024e5b487930d761af40498b3d162e18dc3228a85165a196422c85b116b64dfc2728b532b762d22322c0930d061aec35e8b3d0f262c5c1fe8637165a19143fb87ed2611191635d868b13c9024e34186bd1472276435e8b07163a116435e86590f26024c53680cd095658743fb40938d7a1e4c35582bf24922b9459b84590cb218fc36a85b1237621dc43c87f110021914af7835508e658fcab68093226a17cc9c14a398f261aac51c863f161e2c9c1fe91bb221f443c9844a39aba21e4c31f8b69107621dc41887f110025a5451c863f107621e41aa887710022c0cab690690bce2c2458a8595265928e63c983fd24d628e423b846f03f202a4305867505de0a2450d83b105655a5631f8b0b14722c8a5b4c68313ce1aec5b48793135e483443c8355226a2d72b49c5e70ff95a4636a85b12b0621dc90656078c7e4e72341c7930b621aec35e868d0d062da459e8637165a19649bf8b530b3249749968a8516ca179cab688532216542456c537f8db211748c088190ff621042558261018a480457d826904ce2a148278a3a8d071e4c35e86ab0c7e1a0c9bf96072d222c74906939d10ee131c4008b312ada53c4a1356918d7a1e4cb0395d18f26574490656898f26130431f86ab2739581e31f8b35169a2c8c41d865910ee21e440083550cde179c5a894f120d22d029bfc68316aa1af459f8793241a21bc8dac56321cb460459746838d06201635d87128d071a342cc932d24ba1c3c313865324021e4c906886f20f621dc400863f0d5620148da8671a41a21bc83d8877100220e431f8a6913162cac8db82690736179c1c186710d060b1487251b5aada179c53f883f15a9201657c8adf0bce55b23c9cad32d121af459c8793169e13043558b290c724e723c9d60715e60c34b4486ab0f262d8c36383bf26fe269a3c9c6bd16721a348da8a7b0cd649749cb859916ae2d144f0813b0d9a41a44028792a36b581c579826907765a2435591b5134d581eb449249074e29ecb488b4f030e27841e3969316520384b035693a41628cc1d189a6ad231af459c96890d56482c51995d124b5180e36386028893112412b8600ad1f18e441d568da402189c387568b8a5a157ab44c6bb16c15a1e2289158ad0b0f2c55e4a6b8cb2196c53556838bce2d828e1c09f23855a0604f818cacff4524a4a53578cae4d5c8ab567d90462084889904923521a047e4567ba51a203aa5cc453297159e639f966890d319240568868acef12c481c56758b3246fab39c6390b4e1c6c87c44e7a302047c26084e6ace30ed49c4566f89b20652b36c67b21f159ae017803303294c863aa8783264159a604880ceaccf0a9c97456658d52046c2bd8194acc70ebcb2a505582e642aa2e5d0550b95598607d849aacbf131c877565d90021f02866d0cd024d596e084836cacb3116c4204515878a1452ae5c6a52b95569636c95a4ab0f10fcac350a38dc2428aaa6c1992a9905160398144a4d71acc93550338dba40ca93fc64324fd52460f79490a8170594a05523f8d6248faa38c03f28e1589e17d9626acaf020c30056558c9a411a937d5b101ea073a43fc6411471032e8c28f2c8193116432c84ab094e0324065887ea1031b3c937476783a620fc3b390808c23205c40e886121d618441c156538c8e1e5a51fc391147d59460f88232aaf303bcabc564f8b125936325848eac9703346c25215810a4852247c3b3091d41fe22c907eac93208c2d356478e4645f2b22c30d077a0dfa3fec6550cdd1e661dd8a5085af199c2ef926f042a106416b84ad0ffa1e62b21c6df0da21aa42a390c702e2045c0a5517d861a45f2b20c26906f958fe31d8494a087410c30e9046ac7b0fac208563b8c7619d2b1cc6570cdd1e6e3cd82f8ac6f1b842dc866921451e7e3cf81dcac6b05f41f2412b8d7a142c287840d0255561604c80388c8b1914ac2550f8b621904a87563382360c62b18c4110a2558be31284a0aa1f1b6c33182691081081e103950ea9e71b6c133863d108141d6186907529e558b61cb8954ac57113428954f3870a183430994f2825704ac046562987ee144ab13c26f0569469622087288a2b469482d851490ff106c43f5621a19e1442b0fc6850ae557f613395fc8c070c341df86030dd2587cb104a4f8726) (ReplayFast.packedGroup 6 0x2ab43888b5b14f20d945a6818713be03244138a2d164e4904895905c89970d945a689a1104e28b43888b5b0746061c4ef80c924020e9c3139397159a44849c38b4286cf49241b28b4d2b762d0c33582791342061c4ef80c9104e28b4556839d159a448409d8e9707b20ba4172948127862d0c1b28b4d030e277c0648827145a2b34890813b19c23a141448e7086cb0d945ae856b104e28b43888b5b06ce0e9c8538aac86cf1c445ad8827145a26841d180c9122224349dd8ff10b1e132c1b3830f249248045668a792412426c5ac82332459132e04983668993086c683436796ae4eec0648827145a2ab4108839f03fa3d2a1b2c0c906be220488981b90ae249b45ad845b166e2c3c1d5938a86bf1c0c56642658cba175a064c0c9155a492453c82652516277a132c0c9155a492453c865b104e28b4900862720c62d6c323818713422d3456683a307922d748978b43164e1b5422e965f20fe206c33c91d8819349644ef80c916ba0f2c56640c9964e546c92c89df159a0f1c53c866b01920bb404f8706819349644ef906316b62b341e38a79104e28b410a95710d36497482e886f0ac603242ca882b169903264138a2d0d36417443a88090f5621dc41c87fb10624974184865913be1b545a1859f0d9a04ec2eb835f16b20d941b380c9083242042f2927f16ad03264138a2d12222434487890b0a42147c34284bf0992132c2a48b3724222c3c0648265108955c692c89df20c62d6ca8d8acd078e29e48a68827042a19ac5668659145a0f6482e82e910ee21bc06291c50ff620e42b1808510562d34add8b430d9a175c5ac9571083209eaab8c6590959546e92c89df04f229e4945c3c71599499623383f4a4b349640c38b4ca4b3418c5ad8827145a429e82e886f0ac620aa831c71116ba418c53c83c91599418e1d593bb104e28b4a938aad13420e748318b0f232602b45568a2d16ae08440fe8cfaa0c726845568827145a4e2c59b94251f0f418c5ab4827904e2d5a430c66b214d209e1d48826905758742b84827904e2d744308b0f159a20ac0c38b4d08b63e1c53c926522513e1e4158187169a2184a98864d1f0e2d6a415c9df2a362d6c326928b169a4e2459b882716ba2b344308b0f04e64dc40fc926b24b220aaa8dcacd104e2d744308b0f0c82482c55686b52ca62682945c82716ba2b3493b86951f0e2d6c32686fb2ae2206c9454f8790c2546c587482790c249dc34d871116b62b349058aad13420e8441389df09623fbc7ff83c70b2215e492e8a78904f1c445ad89a124162ab41d081870b22209a430cf8716ba2b3436389a124162ab4430938b16b60e8431f86b50dd221bc82495dd164d3e1e4d0920b155a21849c58b5b07422b343278911121a49dc35291332012568c3338a7910662d642fb85e704363e1a430c9a124162ab43718911121a2cdc08f914f0d2a0c1c34d86a5226655dc566900910c22d74388866716b62d642fb83a10bce38d2430c65324162ab435a85b10dae1b1cb448b4d0982218440b9181164d5a26363920b155a1ad4ada818716b6277c31f83a107961efab29c3a10dd221bc92cd04924b22c9ab0ec45d164d57463568b56aae349b42b88b3708b6162c587550f8dc255c2842c82f0dd11cbe18686d50e5e42129d4cb5d0a962d2a9cdc09f039d4dfe0498047008a0d22947c093061e56fc9d4433d81260d1419e834a889342f42f184490bbd20be39183828e93092c417406183a64a3a00dc7490036018409048678b62219a9b3c38324f31a242b751e58e46460a8b7c1bd22dd472e1ef8342a36f0f2c52a4295852a03b4147510f8b5603bc0758292896f460425b95dc92570f341e4892a941b0e5c50650f188b2543a873c2670dcd428e1e08380a0ff480413090f0a0d30e6c4d04b6994b20efc52f4a3981f64b92439c59924b91ffe3ff882290cf0ff4320907e900b221493c45cd8dae198422c85cc8f2f0efc5654793877e2b3235ec5e713c51aee8948ac88d07152c5a4409381261bf440246718d8e2b2a304c63707fa443c8f244e58c6e0ff422d90e710e50dee363860886b3274492489c285af0dec40c426b8cae452a049c26b01262c9a169c2f105a5024e16b826b0f2613940498b690d7a1aac3468b1d241a21bc2b1835915be4924905920114d2286c30f86270cb60bc438790f70bca179c9368b2b164642042bc92db26cd0d663c986bd163a4834437856306b249b459143598f261af458e86ab241a21e41aa898b03a64a3c58f85952b764e5c99686530ce10b5e135868313ad09ae2728b690d0609ac16b89dd0d7a277c3c9863f13b2483443b88012ada179c4f18667272e14744ed42d78d0609ac35e89d92d12139216ac9b724162742135c26b0f26139431f86bd05aa2b94576883b10f20d5489a897885ab2da404984e504d60d6416b80cd0f2618fc341868d074e482c90080e104c2189c38782d5145a5a445a689a10af20e8c6d842d5a41619643c9863f0d7a1aac9cd82d5166a289441d82f121b50b5634692010c4e1c3c30f83a72776482c06687930c7e1af49cb857926ce4b6c9dc86bb14422b1459d82f1078e0b5235dc51d1b6226641d18a2285ab179c16a435984d60d649248aec86b31af413583590f26139431f8b690d564e6c28e924915d256ec5734359a4922b9216bca5f0d7a29b43c9863f0d2a))))) (q (q (q (ReplayFast.packedGroup 6 0xf1c16489d317220734614482983f2281c56d95510b72514454183bb15fe2be457b86ad10514656a2c88c52aa216e42de919504662b6c8519690a32b2314310862b0d4a16e434895cb232a0b94174908f2ca5572e46282fb07b2572a9ffcc5927fe0d44ae855cb8c4218ac35286912b960d14a2882e4940f081456d9551118a16e450383b30bee428cae5969198b20d3c615568997fa304c1a7926317f1281e2de820504222b6caa888c50b7217dc8518c59069e30acb388a070df232c2b38c5b90b7a09341174779aa9e01643bc5401a8022f8a3bcc6210c561de4aa756538692587602285bd0b76027c0868038aa87188431582e8aa4729f40fe89f2a4c716e42de8251045d45b60b0926295771a9451f91d113e6250c1ce8a50947f45b457f8a3f157547265e38bdb0b8e2f42544c6210c560b92541c2050b720bbc17d8a7d15122a0c31f91c92a455006a008bdeaa47550ca91543798962f8c0cd943727b22ec2b02d3d900e23e9aaeec62b0d4a0f648a655518b72428c2fb8c80918b428c4624a5d8776251e57c821b14c523161eb862b0c420f7c5d682e507c251642dc8c2b18ea311c5fb8c81118e0b1452e88c506ae2f6c0899117013255444a34a838b722a0c2f38a7caba34f2c5ed5589ab12323aabbd57717d9573e65284411931563e21d8439195550162dd9404ab1332942e38c22aaef2f7c2e38bf6aae310fc2208c86975b16e42de93c6924316e42dd842c91a730342718bac918f234c490821b118d55460ce8b8aa3cf479c5fb554f82fe060c88b47998f322a6aa8dc5b9234553f612d85fca8a316f4aa8541b97c20a1c5f3516da2da0e7c1cc8a9aa75b2dcc5f0828917b94e1e2de85bb00f2563a19ac20d066a0ae29bbc25104594b3622a85fca51709348914a078c3218ac15a8a07188d49d66208c0f05122e1a92cc241048a2fea925c3f70a21281e34886a5068a31646098c75063a0a1c503524389121042916c5b90b7614c4217521189fe429a8f3d41b17b947661908c0ca393196c32a8a82a333076c869512f83362f04a518cb0a21b0ec410645fb810a020c2fd50f78caa1ab487b50a38b72428a51ac5b91469429e2268768a1472d8c2f38b66854316f41509550a13b303c2df8c88a0ff003c999506982265142831c31f06423d427c3d2151ed3114425c4f4b935e2ae408f8b3e9d0b024cadf91989ce303ac0af819903b922361cf83a3111934b6266913a864f0c9c3744b5d8bf220dc3824b5b90a21fdc32c963f231a0bbc9254b5983220634267802f2a412d5e26a93ac969b1b4426a8a2c9687592459bd113223246a433d91ba964f01dc0398566961f199c367958095db547c83e4acd808e42723acc4470eb24bb2556c24f045529e697882b2945b015c02d854693bf472406849a185f60ada0dbc3cd036d08861a982208447016c111491182965812487c0f31217176c1f2488991120f2c1e489c2911329641e689ce90c31624389482b875656d434a914c904f34bc0cf8e3a8f4b193437d46459fe234b40cf8e38864b047c7284295861a1912147c88120b2220c3d288850f1a20c4321826706160e4435a81fd24fe21f41478325052a0ca42e1843f048e1ef23c9c119031d197e2de82331851132e32f84ca8cef198c33b472fa4ea479a383c3d918fd12be22e965f236612ba381c1991a3d175e3269670870318ec32d82f110b655521afc5d716b603243888b5c8193032457687930bae2d6c4158b4d01922bb43838b5d0e06162439795b5071e0d7c440905907020dfc133830b145a0b74556472f8e0e2d744d080c915da024c556830b07260dfc875888906bd1c0e587863b0bae2d6c4158b4d0e061fcc3978a2d0c9a0ed49c48b3712164c24593472f8e0e2d7432b89a101922bb4133839710c11c1e2eb8b568e03111421745d78bae28b432389a101922bb41cd86ed0e0229e40648aed13420e6c41347018bae28b432380c915da099c38389a1073620ac5a686db0e0216644399597265a1b045a18acd16b216ccae886e90e5e21dc25f8b27166e19748df954f161d1c064ef85d7145a191c0648aed13420e6c376886f20f6490c56642658d9209922ebc70713420324576839b0c721bb443b886f107241ec3808a790bae243c4ef45d790562d34264821510e61b3c5ac959716861b0448885d7164d1c064d080c915da0e6c31c88270dd911de1cd870108ed209e437907b104d11a604986e10c5211a4ac44ce18b62573a5abc71116b5244632c8b2690571c0c40d882a921f5914566447784d2428a238c4770c0a11c22fec5b90bf9242e1fe8b5690c353f45664701a1d621ec37646778e0219dc33e92cc8cef3da433b87008e0f2d7456686570c72032457683bf0d8e3da44409119134203249ae8aec8e070324576870316b641a43834827a2fa2b32383c70316b618e49bb47038e222d740648aed0f261c445ae888706bd14861cc864704ce1f0c43c851f8dd219f41c144cb877645f410d910d059d1326137886086cf024c978822b049e0d121b2c257041903261b38365169a26844138a2d07564eec064938b2c9e2cdca128f87155903269dd84cb159a26840648827145a24445879193015a347c1ce8aad24924a3c53c8b59046613221b3c3670e25132e5668365169a061c4ef80c91686448409d8ea70af23a921b3c3670996) (ReplayFast.packedGroup 6 0x313461a804d0592533cb3c4a7d8e2229f2559c10b222d2a0eab3909094fb16e42fb8c8d27fa1c4c6448a0717d628fe51f8a638202321252ec4fb0b1d294622984b8947f00645db81732a0e322a503c20500322edc503960516fd28d624694d6940f067437c8c5e93a71a441ed86fa928f0d449e7492780aa5872380c5b90b761c022f4c45110b9006600c8b7f191251246424019803206645f5819f0bd1247e310862b0b7216f4a08922f037a22ee174823280330064642474d8b7a16ec02195848e8b093416d9122818f4b143a64019803231343a28beb018e0c7c2f4c3db18bd08761468930818f006408e86a50d2217a41a480c7189a22ec10e89489177300c5bf862b0c3230d415b8289126117a63a28beb018e2dfc4938019189a274c0b0803d0b7216f445d940f04220d346468283183a4bbc028872512ae17a44aa48bb8e8a2fac0638b7f124e00646268161128e2e6448f8c77118e22ea48fc94717320064352811d0d220d1c3a28beb189a28d45e78a07123e4a5251ac10102da0792503c1b118ed249e07683e318691d163a280e7124d251ea698c8a8e8b006462681610e8a251a4e9c5b9046a09248498c8c923f16e42de908f183a0d4c5e781130296021c8864745803231343b883d51806247c18d8744923f0064626811d054230d41228161007a16e42de85bb281e083c646808b2622274a3a2c019189a04741ea8c03054230d4122916d0ee10f563b887b502c209043a240198b72321400c8c3507c22fac0af891f140e1dc41ea91a31919281e077894783ba31dc0d789279916534c5cc43d5803230d412383e117d603bc0af83d5007a251c39440198032281c48fcc8503322dfc063d4491911006600c87470b7a031c5bf804301324aacb338c0318be0c8c1ee8beb02be04840838109222e015c5e740c780321ccc493891f17320244057828328a2300c14680c6923f247c00c874700aa027c1ee8beb02be04840838109222e2f3c03d81c70295249e0758a06923f0c6ca0f8c030646031a1eac051175a30720a0c7bb05064ba2063c3d518bd00665d68c85003230744938bcf02ae247c01e8051128e1c940848141057e038c3a98451088a321c64194770352031c06f8b98803300646424a0787ba2faa00cc927128e2f3c60e87810fc60504228844508a6321c6418c8d0a324d042e380190841050660e8927179e1d4c34b86a50d3a16e43488141190e504c8cd8c83140e4c1a0a0cc1d124e2f3c3a9817d0282145c2b341418212055c0a08a0786ae31da4a3c5b90b7610d44a3951b191a10ec4e9c42d1905251e2dc91db0f91249e6428c1d07be30d411c8051007a16e48d18c8d128e274c39280ef124d274e0af892787c22faa48fc23d28b23232466c051047a1c9245dcb990352247cb3492fd024108765db9671183a1a942dc869106c60874150821b18060d241908956843b08740b28a34843b08745e789271469087602b821d008a042c88b89d3140e494c45d88cd1732039c51ac3e317d5233604b81c116fe03ac5f548bba4a606a402b80450216445c047823b2c3a31dc10a80510c4218ac5cc82ed119a22ec91e4a078b7210d4893843522b21f2210ec363054208744e9c34f18ed251e21a9571087648b464142a18d4a1a44150834727b908765db81610476300c0f48321043a1dfc3d88368924f249c1a9823b06dd02ee04b80ba924f0d4c3d887510efe249c00a813d0356322c5cc94d31909249e11d83530439247e310862b123e0bb4b3882e8923f2e6463b88c7012203940d488cd0e7e1e0c00a85b90b7a08cc60e891f179e04241ab8bb7043a08ec11b8c4d105a300a48fc1c91915231e2dc85bd057e0b3446348cd8b7216f40679487057e231e1198c1c8f3f03bc3cf82f8918b3164609831d18e920a607380ef17251de62dc85bd124e231c48f88c510522334117807d0ef22bf2414c8c7057e20a48ca8a07071e2aea462c8c7124e2b6caa888c50c4218ac10a8357069e0bb40e38bc8923f231c4149195140e2b6caa888c50c4218ac1bc8a3f123e08541a782e507b2312a48fc927232a281c4148379118a554456d8a3f119a59c431088c70c560ba41dc83e5189607041a88bcc919b231c310862b15660b92463c5bd232a20a41088adb2aa216e411988c717f223341bc83bb2a461e62463c5bd232a20a41088adb2aa223141a78bfd146a16e4463892715b6554452e821b123e553a466c5b90b7a08cc8ca88290422249c56d9551118a305c5fc8351178e015c4a393cb2a9e2ebc19088cc928f1e6453e81fd142920a68ca8adb2aa2231435285b90b7a49dc52882330f322a0c5318947182e0d445e389d310522fe418e8ab387b2306a541d55115b629441dd8a8694fb2bdc1dd8a7c94a30bec52891951571294631095510c560b94931919515062b6c4628afe924f279caa8892715b60ef457e4927a32a2b6caa888c50c561a942de914d075208444f383c714a2249c5598affa1464ffa528c5bd232a084456d9551118a179457f9689146b548c52849278c561a948a683a9232a28d455c8adb2aa20d3c1a889e7078e18ac35285bd232a45341d48211124a249c5438a3d03fa2f145fc90692ce2550a51ac5bd232a08444628bfd18b22ae40fe8a3495ff1884315926324352a0e310862b0b72423c9ee82e493a7305456d95510776)) (q (ReplayFast.packedGroup 6 0x5014ae789210e62059c2dd8769007a1c9403787330e8e1fa440884150822138404285eb002e4b945c14017991e06649999337024e005c5e9831b08424cfcac448118032035ca02892116fe328c02486970d4611b42498b830332107c2bc8b9f00aa41a40e585430b3d1da6095801901ae50145dd85052a911cc65d68c1e8bd7145c00c9405191e14646518bd302de51e22acc0e32876513c04b94ca88fb006406b9405194904ae09580d7003250145e28b8282570d7c5bf8c8b0032035ca0295cf0b72328c652812b17761564629824908fa324483c92db0a76138499b8bd488fb09245bf819901d600ec00c85bd00a64c4439287350e8e17ac2709333024e530c007831b181a11f405745eb80761c943a385bd0b761da420a808b08da02c4436800f0506048410691d88ab32dfc00c80d7280a32940958bbb0332328c075803b0d2e322cae780490d4616e462882490af21564647805326221c9403787350e8e20442f584e10a9630d43b48b9f00ee022c83494110a8656245a345eb901e155c5e985170392167a2accb7f003216e483c92db0a76138499b8bd28257006406b85050ed2022497540d796fe006435186912182327422587690a1e035c5c3819d18da52342f580d716fe04ac0ec81db0d461a4400c8c9d08961da428784e10b7200ec6538cb118aa1104124892717460134037915b10221edc2ab83710636433c9e58c8c8257035c35186910032327422587690a1e13845bf812b007603ac0ce8ca718da059c493948d1746315402685eb1962110412485588bd72dfc06b86a30d22006464e844b0ed2143c4938ba301220674636948d18aa03ac2dd841108da53f49318c5f1882309c92c8c0f058e0a243cd9474825743045c340d7a8b2327486085b90b7a035c0418103045e17aa06bcb7f0e62059c2dd8019193a112c208846d0d461a443b4850f218216e42de812b214620d41178235170e310406b941320f2424ca0b89271849035e5bf90c1193a16ec00c844b08221cc43488835170e16e48478c870b7a08bc11a8087046604ac851816708da1a8c3b4850f0092042c559814b011e035c0588c3f127120d609590c10bd72e1ca1a8b7f2182428c39881670b76006464e844b082211b435186910ed2143c02485b900764434a0990792126307c39287330162107c04785eb021a445a2f5c055174504ae39890c10b7259c4095805700b6298c44b88951126472441a85190bd6448c5c0412bace2006464e844b0ed216ec20890c1009204ac5c39123ace22dfc39881670b76006464e844b082211b435186910ed2143c2dc803b01d64434a0990792126307c3928733083e249c5d1510d96fe03ac01d816700320124559808f01621ccc6588c270882233249cc93922d504ae35185bd046a1f1c095820e987f16e4029804d219e2e6a612c03b0e5221b439a82830512107c85e8b8e9743091c11f8245182650fc62c4939803216e486790928e6316ec00c8c9d0896104423686a30d221da428790c116fe2e1489187310e7624e4a7e8c3f22da2e840759263184a0b1cb3481a9035644328b6cc9d0032112c35186910ed2249c287510da4a62f5249cc6a30d22006464e844b0ed2143c2dd841108da43045c28b7f01d6448c3998921007632ac88690932562309449c88cca247107c8914939970a18ac30c85b9285e322c19b943f057631a4606828d1271443664e90c1170a24846558c9116fe16ec00c844b082211b435186910ed2143c8869123924e2e82886c0eb007616e42de841f0e6a08bc11a824f19164c42490c92100312ace02b8ab2a18300645fe8c9ca14703bc0758b76a127563c6488441192d307e0298051183d323660d8c929917059c644c16518a5321e01f803b16e9321611a91230f8d20d66558835192d320e2de820f037a48ba5f4c35717d131de12e90c098bf0cfca074c4da7fa3292625c101097130d62dd84e1082a32742368493083e2e0a614c1572cb51d0e3c38742983b09243944c1b994e14645eb4c158d4616ec3488415082211342874c03a0ce21325fec5bb0896490a5bfcb7f195e0064a028ca297f305b4a5a4bc58b760264249922929951d3602b81130e992dfe5bf80190d461a445e2844b280a1da42878bf3037e2fae0808bcd82f607925e2cb7f00322fbc5e28921888624825e2c1bf22921da491181bf0d2e1a8c2dd8691178a10445e685430a1e2f3e2bc859e979b18a430c940702f6127c5e4c0f903c92ede2f38b28975f1be42c84b7f803204345bf8505175e2edc5f9810d16fe141431486190b7605cc0df90ab178a104424f95352c0a482c0c64bc5837e45225dbc10d16fe14146574baf821a2dfc2828caf17e62e660b981bf23612dfe3b48089025d2bfe1178c2695ef06ec0f24a7da5ba02ba531c6970d46015c02d8542947f015492f4a078df2164a463c1772951006651f8beb003216e438985f7191a4ff45038c888033322c46385950b7216ec2198c8300322edc2cc9525179e31dc5318beb035a278c4ed841d13ad298e64588c700322edc2cc817314c60792463cc8b00322edc310862b190a31dc53e8beb02e604041f181e502220f840e28bcf189a2e6417488c715770d4452c4a7d86be322463b8c8500322edc2dc8a7d0b2229742468c8716fe00ec07585f7191a4ff40e9819d18be249c1eb83d91732) (q (ReplayFast.packedGroup 6 0x228cacb88fd11d2244c48284c72c0d20d62ba8871106a228a438c07b00fe56ec2b3486d8b0e144a41ac0450092133c439868d0a2120a626393788aeb007400f81a9031a063cadd807b008a012403f85670aea15e428648118752017a2d7c5af0c264d9a3f4cec306463bc23f3c6a70a251f1e34686990a251e16121877d887e4cda3bacec91e4e16fc78a451d8c7214723b4cf172ae637d202ec3b500b91d6e1ce941c8047008c492470782ca3892380c6d12581008e01188f111ae233c486807b00f201fc2b484b90e221c0449183bd0c72228cacb851d11f91c0602280492016404c2718e368047249401185758cd609e403d807900fa01fc996870710e1008e03e92490e2219ac13c86e3003e0074010802300fe1c043f782ed05d208bc82783d90aea063c2cd8733885609ea2bac02100fa19ac38082ed045e1b3c2ba941110e615e42c086330c6a1ccc49186af009201e403f84b90086126c87c91190eb622b45ad88aa8eb701ec03c8045008601f403f9617111a54f44454733808a010c47a88af2c2e2242380c079003a072c06d457580f6007c00e9479039256ec0c744438122039453e966881670ff4829405f85f6557202ec26f0c9a508200dc0e5180659a2009c0ed051251743be85750fa61cd4ac380130165003607a95cc80170ea40c64009888658f2003c05d001a002c004800700be0c8c0cf801b270917ae16382f88ac3020c04394152121156686b9271045511f694f809329350ffe8b081dc87bb13bc28086a883f70a6490340bb864238d2031c595237d00560318bd3002a512405d412b8c32274a05dcbd700c700541ee806329ae1234a40847d0bd5018e39983dd03f60054021801707ee1a8c35285bd0d221d6c095845102f61564289806325560a9c8748345004e04b2031c75b0ab213840fd80e3025605ec0f281a907ba005403195050a2e02ec09f87530fb20cd41ee81fb00ce005c34b86a30a8e07142b0949707d211b41ff40bb820e02ec2f54561986e03a45cd455983f6038c095817b03ca0f74228875b0d2e1a8c2b083e30bd60cd40e2854682571d6c39983dd03f6005400b83f70d461a942de86910a1607a43808769194e324c60d8775255604ac1a2942d0ab22cc23bac1fb0eb6005c1fb86910d46142c3b48733002a17ac30c862b056a1a943488775068e320a3bad45b28222a24a1c476987b607ea3adc01528920f72399c3e103f517ae62080e917450f761ee847d87c607ea1eec1fb002a53bc1ee441f8e1e1c4a1eed0b9187507ee00c8bef002a0064a248bf28177010c2de85bb147d005605d801501da03945c9801917c2038c0de91c4802b00642f580152ce20f745e18be917bd00562f580bb01ca006400a874507ba2e3200ac5eb08fa04ac20f81e90e020064031806700ca005c39983dd17e22f7cabb8bed07d2146421081fb0fce0054a3347338bd600641ee8bc28bd711f4095841f03d21c0400c96710bd60f8c2dc957715a917aeb3883e3280107a634b86a303d2150a2acc01711a6138c5e08ba90b7e2d1223ec47d0175107e05d841f08fb00645f780ed07c630ea20fc45101c612e20f4c445282502ee05d8b81066a2e0a0a0c17303c902ee5c18b890176534c5b640bb971202ec5b8801916e603a45bb814103d22dbc3528691011205e40bd941305422de41a4875b16e907a600c8b7301c6541a0a0cb8900322dcc0718519170a05eca8340bb970600645b98b991711006607580e70032513c5b694d31711006600c841f287602ec02a874518ca308c0f485bd255630249ec8141177507a620f85bd00324aac604943b0e8a308c0f480550086025c88b81070eea1d345e98c7b00c6019407183572679107e00c967101ce107c19a8b9b002e00640958ba70b7a4aac5c785bf1722171c2dc8b5e883f006404b80e301ba0bec97443358b7216ec97f412b88a653f2058c785027900660778829214630ec04b94571881005e00c8b7f0256005c2ac90a2802f006400b940701622f5ca4c8cae8163006400b940728b232c419a85eb170e11f485384e116fe4cdc21d80b0866b006400b94070256310430c9211182a18a42f5849f066a1f1ca8d8cb0866b08d4123824904860cd461640b196fe006400b9211280e17ac9f780b10ea6186460a8629093e11f423690a709c216e43b487330212203c0d5874b28321cdc28b841f20f22e02399c019002e11343998c95245a2f62399c88f29322f42058c019002e429c270847d16fe1d1ca039211182a11b4058880f0e661d345eb47338032005ca038b8681631ccc3a3907f01611f1e11a8019002e113412285fd18b11da600b80190ed22e6c4478ba48ed316e486794d3192904ae00c8017280e24846498b7f0032005ca0385eb170e03ac2269211182a53f4658847d02be00f4095846d08761da45d1841f0e6a1ccc98888cd0492309c5d68c548ed3006400b9407089a17aca7e8cb1170e11f485384e116fe012402a874520d2309c9ef8bd68bd700642accbfd002e501c64e447d8032005c9089407177d04ae00c8017280e48445bf93ef2cce2efc00c8017280e2dfc0cd8c6c802f516400b40d78b7a50d495587c6802f005c23e823d0032035ca028c23175a04aa19ac62b0c3216f45fd8335283d005e00b801901ae501464c40178032035ca028b7f0ab22dfc095801901ae) (ReplayFast.packedGroup 6 0xa5207ac0f5121d2e7e1ec9552973b18ecabc4b93833655aa28fc6470a3d22fe0bd88be8bd703a42f5447d82ee11f25c8c30f1d092e3e35791b88e93024c3a449919322005a464c0a511912bde0b68af6822305b4088465f8b72197a090c15702410aee04982ba801b0b6c0064007851a001a380c5950e0129ae32b8a6a971b0394b344b87812648725c1c093241d0d1604983448697024c1a5434781260d1a35fc0930d7d2dfe0de9296969b16545a64b79812650325b8c26f29bd2dbe36d955696db024c9b54b5b8daa48fa559c23f28e129f6312931e947f1b649304991823a26424e9c0932c15268636c958292731b84a8c49298082478a492c0932701248e0499364924318ec984491d84de413a090c10902412466049834c922b0a8c97449138d6e4a72486c6d32b01236646c88a4920b06bc0d88e6291fb08e48ea85ea91d31a34349854291bf074c79148d980aa371402b8eb30362405246bc519206923462d19038919f06bc0d68d6e8bf346ac8d985f89193007413e932e8a3f099c1cc851e8693024c1a448c3803a52e245fd1490acd0f760bb83dd08f90f560b0819907aa432a170c23f058a0b8245bc3e9086e100a458c03b01ca1c62453c0990af2063a41bc6e3061e4e922e4c5c9106e129a450c6b12281226e2289326912f00f401d8cc49123196440087fb23f5222e22c8659094d0dbe1b7882fa96e050a408c2c9058e3e2a3e1cda31b260b146dc479585f649c417190d5297d1e261c88267061620ba31fc01d0d4244cc88a44b5806200d40ca44a98c9e09d405b82b6876f027c0ca818d039646fa1d6c09306260d2a161c15d027d0aee1d6906c845b1f0c875881b10f615cc30286ec80ff09e417240478c9a0acc15c81ed041d011600e805722e5008e1a89168803f37141668f90803b007400f830700464dfa010c6170c4e0aea00fc047008a008448986ad0c7e007c45f88cf04d20eec8438399058622c2023c07f11ad011603f88d7003a011c022834307620e3c0108913113608b400f88bf0776233a116d1e506f901fe408801c80fb35dc1668ed080f3354470682cd1c31012613183972aaa1e248be4021914e007c461801d00420bbc17888b707625572010c8a7122a01f403f8601114e007c461865b076e24a400e802100fa204446c822b11a209a41dd95630f2a2472021cda71f720b347ba401d91d201e403f84b9003a2324453801f0086011c0248659124622fc46f86b10c7243e443b8801122619d43c782ef112222c200ec8e9111608b4178864904c601e400f807d003a0c14332845900fe11b425a8c3d187241444288674845b0074453822d116d007603c807f08da12d400e801f01ba011c11684a9180e302c6c48f570c760b24165963f2bc6213a254c01d00f2007c06e88c9008a010c02384a91aae225c1598e2f07be0c74711489787b238dc1648e1a89532324191832105863f340218d19114e0f6c45081991ded0b0e021804707ae0f7c159422d8c76232436a86b121f218ec332845900f201fc23684b5112e007400f80dd004201f443b886f0ff6200433a866f0bca0b0c2548b9d0832578c84082c1045a3642161c63b003e008403e82c3058e578c1158c209123193c44848f58c621272478c63926b5238e0d781b11cb5234e1908ec0899709a426548a78e22225a44dc01f04d2099c4534897876e249205dc0bb1fa60c8c71548938436099230ac6d90c29215622e95c88dcb386468681991dc90ede3728893076e23241da864d284209cc46b88550726226a42ac88b0dca224c1da864d284209cc46b83c3122618dc31382612aba0bbc1db88c90cc6228c42a86c10d861f049268918912722c444582f1076e2324458891300f2007c03e8305008e07f444b88931e71225e023804319f201146fe83db1136066476043b78dca20441db888b0cc622c446788d7112e57ea457c64f09391b963728922915b0c8c1908d169157024c83648a386164b3a44ac57d03290ede0228047076e472caae40bb863a02ea448d57f093919de1e186768dcb1b9489f488d87461bb2445c01f117d19de1348676902301140238093074e41b23adc309111501ee32b83cb23ed017e44288012c7101760278c288047024c1eb95be803f007c03d802311e21abc02e88b100be20441c788d70dd621bc8249107119d017600f8647119e01741d1889a80bb008c363801f00f623c435793a10cc223a200fc01f0eb60174458475b803e2244021804711c622dc137864f1341007e4918891122601ec47888df0d66007c46481fd111a0eac44d88d7023e1d6a446c01f119201ec4468893873a226a446c8f1008a011c4468e00803f007c00e92492c9e0652448c0231246224448983fd00ba22c4467889324920ecc46b83bf112a225e1cb889a912b01247f64893919211d444d489180f623c2446c11f113521b602791c680f7008c37e871300f6237c01180c90d7221b4482845b0cae205447e84cd22ea208c4109113209246a42bac68122ad01ee01186fd0e2601ec022804900fe1ae42c5850d0a2613342b34023804615d4492486d899e011402486b910d9222e2d8916490e307f4a86483585163cfa2bac711124620d42ba84cd11fa23a4482965f103621e490689128aeb21c42ba807b008a012403f85110ace565c4514871906a1c4449185750d56)))) (q (q (ReplayFast.packedGroup 6 0x12ea8b2d38b0e2545864b783bf135d45061de8972a27f44f449683bd12dd44f61878978a26706549328038a2470cb4852511788ca4022461c1790202230a31fc6a50c7d445604995c2a21b19a48195109899a156c288510383da082a87cc6950d4e142a874c249007a058498850cb82c6059c0b48deaa18313cc2c750b9813e029417450a3807a5132068c04f25a603440008718a12703cc0e2952b0855421e24992e4a0ff524435484cd089d41f67d8810d02e642ac9058c3aa0f3021cb06506d8d9a25ca834c54b20c257aa4f9c65722211ade35986b712a9212e1c19109109527b64f989ec930f07cc117496192c2261c1df8974a0bf35fc76c82c71dcd416e7b083211fc12856044812d1bf927b64f68a14a09f0bc42654b0182362c02810d39b03293d4e3f890fc9a470c2436395b29a07416c135425180b209440464cefa22642ba64ac1ef04212c8608d86a9160347f40ca4a9f9786348a533c65b0cb219545334a19833e06746fb48719c763fcc697819f10e120d67a98835050e0a3468a4835906a340a438ce3b1fe63d6464a902080930bc4024470396022c8454f8871143119ce3398cef1e02067c6f746738e06066c3394d279a4e38cc0cc8f06a0430c8c498501387220e5c4ae83bf12913fb651983912c593ee61468a8b8b7e28ca207c40f15153c5e042808b0609348e7a682891a4133f61448d228c2b0e5c30a49ed93da0f2450449f39e2e27ca520c041007e00ec67e49eb948227ac1c88a5286b71b1c1ad4ec79de63b1c1908dee9e7f10dc47e4f39a93a52840ca4a0fa01a40842df8f588c2b099c324861493e7283c1dd89f29e2f0f0c1df89ea9dcb416488985ae8c071ac41ca86028e071c0c7164ed1862208320fac1f50c6511a626a8bac83bf09140ef446788ce11a238dc5ab0e361bb2760d0cf2b213886354850b07ee005a668d37b10311ad682f9106867b0cf4049808704aa526c1a343298bce49fa148ccd105221c441949249241628f45aa86b5150d0ca6194915499a30ca43888ab907564eec388920b16324e2c5b64cc9821a063a491c45b10b7074c83b8570909309cc83946cb9a32067477b46b588b6248a339cdef033a3342320cde7033a3322274ce2d1c420d3c70744e78cb6210a194c71116c60ca418d82910e220eac35a8b5525722b6c320938b167e26bca128f4b09ce41bc17782fb150e2cbc32d8637098216c48c0845d1032205c3fd880110821f7c255867309d20b2c2df8e0289cf18dc26083090d6a0c6c0fc834d0d962d9c597918108ba19642738819275220c43fd85c1094e179420c92c28d9716c42f386cb1091190638883ab0c9a2c64a988a870c820a445aa82730cb6216c3f888012afa19d472dc0a905de41ca42dcb1908b620642b847a38c9a09cc1d5938b26e10ca6148871116aa1c445b1885b06361c441d581fd06524e2c58c89af2776464c108950c8653216c76083291cb511be3f9846e865307f435a830906361c444d78f4b073a0ca48da87a29d831c4459f4e5b8e222b6a491c63d0db2098c32d82f10cea2144889961f20a10a4614887110756248c72d85d72716464c4d78a3d2c262c6272dc3ab1246396c742c64d0df61a5493b4e5b8e222cfc38883ab12460a4451e831b284a58544d749238b0e1c444918b3e9c5712c4690438184c60e02491c9230e222d8a491c9231c4b1c444d749238b121c4458c8291023e16242c3831b0e220ff40c3942506be279c0e984b11c7e37c48a4841690b71c4451e42919c561c44712863b1572492454389af1246196c72d81f9147a02b413182f110b60a4272dc2730e220eac8648ab89c571c442c392f9157138963888b190e22593c55c4923875606244914e19aa8e2212706c58705b93816044921e9c03095c12e83488ffb18ec3fe4dfdac56143a3ccd2bd15621adc59c444f889e0fbc209440f8f320efc1e48a42857b1224207429d81fa0a7404e82bc908b16cc20e8844990f19646434da7a3f233e26d1d5b719f1364e1d38b9096df33e47e4914b10364a12058c819103a43ac5b7401184724c8439f80cf001e00440584d898a5a070ca924d51835a0d440a14d0d84a60d1267cc88704d5331622284b2993314a42ce4c959a5e0a347ac4c91927625649b98978991f092cabd4c8b8ba6423a643c5a72b2a19ba641c1e303c2023263dc6d92cb1317e23083f498a700ec01f8041007a382466384931c09314669b8d090b8e352261fd42b070530f601d804108e130ee04c818c987303ec18242e1807e01449f282e0986f0d4c94a4c35821a072c0c64c2d846208cc04580370859146e364841d0cba1174263851b094d007600e954e88d300742344223803a088a5acc01d16b12bb600e8aec98530074acd4c25803a41f2611c01d2a41308600e953a98370074a494193803a064a3c5c01d0f15305600e93e2981b00749af4c0b803a4822604c01d255d301e00e9196980700748e04bfd803a463a5f6c01d21d12fa600e913c97bf00748994623803a188a5eac01d2205119600e846489a700742694039803a00e2046c01d01192f4e37186e103212f1611c82451ef12f0e145828719fd2da65b483c907862af2235c0a708d52eee3519629002d2eb636f95c49753074c7964ba785d651ea34fc6a30d321a7c34995f29747056c09e490f8116122420b4295877a) (ReplayFast.packedGroup 6 0x388c1918fcc9b1f014c028804d1b1d48a601e80410076334a65ac20f25ea4982009c01319693f769148fdca6f72d7c8178437204d4dae0d681ab1b6d35a607194d1244535360298d6886db35340d681ab02120db46de53678a520bac84f4c37986e374c0ad8dea9d5b014c0278eaca6cb39cc9afce4d23f23f8c1908f62a6b7115430094c1010e46ba1f9d1ed07e5017675f805c9d7b37140d790169ba33af46e8405d9fba01746f84ef58bee4d6a761c23504623daa676cef51de23bfc7618fb919d94d6e7a485f31f423d067a48f40a66701440278e58a45303bc9144fdda66648a2739cfdd1ded02be911921b015e39ca9a4c5f316be1ca29a0c7851c9a35041ea8f62a67f375491181dd0ede1d1c0938e4c86db0d7c35e81d70be63fa41b6533d807a00fc01d8cc6a66f06b471d533381da33c2997c0312ab14ac69838f7928c530c692e92950da24ac25fdd1e7275a28ca5bbc01705662ddc6188c471f722fea993c17d263f09541bb4e1f9b0e4c7c7354de39bc6387a8d7c447235d0db61af8b5f0d7a35340ea836c8d7b1af44f053219d6e06b480c531f83623c427b3cea91b9d2d7e2f885ed16bd3b167628f66a633398c1b48ef69c730db46ef81ad1c7137267548dc8a6131a445dd530795a63de67478fd51d460d4c7c44e8f9ef23a3c1a78e7a9ef30d441ab8f789ef70d441ab8f7a9da70d441ab8ed2a5fb36a46f88ee71e4e091c02e47e78d2a1f9a977cf251b8a06ac75a52dd88a24c8a96cc4eb09f24cb40be86df06ee022c2b386d128fe45fc21652cf8bee39bc2f98efea58b05640b28e8ea57b10ac840517f8b7645fa95bcf1720f2159a957c4e11b5217dc95752b18116159a8f1c0f1012e478a093c80f024d4abe9578df09fd3013c7f452afa186017294ecd6b120a3a8a73cc04f1cf1466e077919aa52b4cb4949c66b23ad48461a78e589b5348448cd41279b52049a93fc6d1265a49fa6eac15f1ba94a160ac95e103b949fe8678546a3cb3c6c7318df123ca3c9a932c09f1ed93d26123823f048a0d347a44f41869a3d02931cc95042249862de86a8869b0d347b54f41848209247a0525f809a3d72063c241018d3f768618df11d92031e19080c68f0b3a3c7118fe31fba3d143c28d189ce70594739525b8f6a1f327aec03f0b7e10fc2024e739ce6381c67f8f5d1ec6013c08480eb087e09241b640af864202ba92cc8b10e764b6202ed0b100ba398a568c5c715a139e602980511cf13fa6028804d1ac13d9e7a382431fd13b1612082491ecd39be12082491d9d39b69ee82532b8e083a6afc04f1abd36a66d48e6d06463a2a3f4c7e9063e0c847624da9863e0c847374d659b5206b46b24d9f9b3e343a8c7d18f0a85490e02e91c11abf01346af523f80421c3a91ec05d238201346b551c1807a512a7ddc24923711c1e86587069bb738dc0d68dda9e7f08eca374dbf80ae05c4a57855b011930de0b0815f02ae39723bece1b1f823eec7cf91c11d0d1cde61b8e1a8be717cc2f78b5e815f0594093874b0e6e3cfc05780911b9236fc6b582490ef93cfe6a08d332382338a6bfcdf119e235fc79f8e62a38309248e04f6f84120dcc1a14c379f3e3a1c61b8f6e9b3f03946cf522d84a609641a143f387e64202914cee701d6343a65cccb91aee03946755223a44648a290ed21d1afd48a667880e51afd488e07580e71979487e7cf83511f6548764828f0a9bab05940ac8dd4a36f0154078808ca3374adc6cf50cd975a466a6ecc15f219a07726a6cdd9236e353228fc6390cea214482c9119230628cc28f8af2997303ac0738cb89c03024c700909b0bfd486e6f88ddb0356355a8eac15f23a9031e0b080c6a42303a46bf520f89125402904c987211e0d2a8fecbad0c421c3a8fdc1ad22b947e67268d411d6e40640d691c69c17057c0ee4a378bce28da6f1c0ef1bc6382c7208e4702b208fc4944d69809a35a2545c289151547de07480ed1969479621d805c87e746b421583f30a25478e92e80dc9e7f024479f4ebd83563af28edc1ab1bc147660d58ce6a3ab058c0ab8e649bbb05640b38ddc9bb306ac0d78dd8a39706b46b84ea9835606bc75451c98b7a1a941068348a38f057c8668e70a38310fc02e51b988824342063c0c7024d46de0d68d549a9f0b141648d4ea36b4c949f984510a2146ce29d8152a36305849a48126a353159c2b4851709c22134949880ea3371b7438951978dbe1b842d051638c3218a424e4f7d81260ccc35440bf854602fa7bac051009a35d27b5cf751ed6091c11c8f7c9ed73dd47b5823d1f413dd611d8249048a3dd245bc1dd22c6033a34fd319116d14de29b869ea32b088c22a91f2a31f072429e41ff849a08aa09ec24106a24b5c3d887b30ea21ddc0ff813c86d3055c1a88023296e0da24e5d181143526fe8c789cb079226fa8c7c3cd236d45d62608da6a2e71b4c2a1516d911209aa008c2c70021004e6bb8d731b0e35d40098d7c9e7f59ec0574e439c8638fc79f8e1289cf09a42735161881600e289fc64704c61b5422e8665227e210440c887721de19ec92d513f8d0a19e49ce42d7861e25e48b08711135a1a6c89f916122da565c43986db131626744cc86590c72131c22e939f26f243bc33c82d68feb196422e84a70fea43ea429c8532ad945b64b783bb128525b64b1896712d2146c4b6516b8896)) (q (ReplayFast.packedGroup 6 0x4ca41075411813a1be4a07c5790b214ffe9ff86bc9bbf377c1ee54058dbe16e4367909b1bbf0cc485f40c7a802031a672cce50332377a4bbc95313460e544bb5401935a25e41ca8958902320443e152f3a192083a8d7c7290f3a0be4869c2c5059235d269bc1991a6d3dde05b80b91f3535fe1a890d296b309344c3432d899e547c8df9630854b12c464e41c59c0e3b240cc8cfe813b35fc04e82eb1ed21c3438586df26b60a9428084ef09fe05dc8d785672102022c7bb92f3065a0f9445f8111038a49c41188b58865b0ce419683dd0c3218ac15a52f3825a32d401682b3261e33da7bbcd7f26b60a940bb91af210202741758f6907c60bec7bb90952a4a42ac086920b1876237c777892d246f4c8470f48df86be4fec46f86bc9eef35fc04e82fb07be0f8c15285991eed3f1e0bb814e9eef05dc9ad91af21020bac7b48549293242ac086920b032a422c04c8481a5623bbc7e342a5813a0a9424089fda3da4c5cb1a8566890335fc2408951837e22fa240c2a51afe4d6c04e82eb1ed20f940be85670116113476784810b3e133c6fe809306ed12063f392770b3212024a6c09326a5120604580991eee33dc0ca8dfd261e00cc049820e854b4c246bf809d2caa0bac7b4870d0dbe15241f183df05f61204a1c9095014602bc2cc82a50c9e0d0c930895b129a254c5a18950890335fc04e83df07c61c3438584808bd74e144fe93a689030bec180935b090247b413d9563085600dc1154481a9324c249ad82eb1ed2138436f84810b3e160414b85eb1f330a6415486328bd70a0c05792230bd64fec9af4481a9324c249ad82eb1ed21b7c2a485991f3248dc14c848125c948de057903da7f63f1a7ccc59905f6422c98496550fce49dc7cc82a9207a486435593a6a07b33cc7e3ca4912d93e660578f099ef225b26bfcd7f118e40e2782c6190c560ae2087c177021e4bcc1ee4eef9e5e35240ce90069bab3de44b74d7f9afe02746ea817d02f60f92767c0af1d6f4fec81d4dd58ace11343e38d7f05d63da404e8dd517fa1c3a6bfd32d07c60bac7b49309013a4cac6bf844d09fa159c0b88eb70dbe026414c92e5237e1204384866b023656c40c74eb7815e39ae9fd90409aff1f1c6bf8dd5813233dc6e7c6250e1d35fe05793fb207933de7cd80bc99e73cbc803819b1ca9336630e923697fb185caef45eb9afe02be2f580af1be917ae782819d03363362057d54d19e502967848df9033e33da04ec6df014a1c2c1758f69013a140427f81770ace022c1d8812d005a043c30c8629093202f41ec8bfc813b02bc158829f014a4c24386935b186e1c2c2f5809c986f47b475b45eb8d72598c90c409da612029438686df015e0a7c17582b1013a02f424082ab055a4d6c7b482a729a249c431984630b3e06fca4c870b050615241eb83a924320654355803304661e849bd93a70bd51e866ea8c368bd73dac7f492b31cd6466c39387a11b9e3f1c2f58f989cd73dac6d48f111d9e3bbc76f8e6b05c14e9e9c2967306bd02be1da80ae9cd73c447698e6aa4331b7c08d94b12bd216640c651b18e161b7c8bbc17126a502be052870b0e1a0f6c1eb83d9236202ba156c447086102be1d482eb29a2247405791ed055a166484b8732855b12d439940af85d653449848f690dbe4cac1568191212e160474580af05370a6c90c40af89c20a0c9d38f230f0a45dc05793ff83a60d7a8bbc6bd26810ab617594d126123da41c786df0352166425a917705360ab431995e908d604649b7d305093545de1758f690506367c74584b508664cac98482eb1ed245dc08d8195005e4dbc9d3c44d08214dbe99e8fdd26f608cc7f492b11e5e37546e78fc711fa3e628bbd32b05d63da427085490d5613f48bb921fa6823cba8d8d499014945de9c2835f10161baa85fc17723993fde996866b2be13f2e7bc8a8c814b0bac1ed83a9014a0a7c36f809925ca46fc0c88195021a044c98495b10cd6497424087c6814b0ec49da80a496b34ac481d40a587520f641ed83b105d63f2c0528dfd1fee159c34d811900e605c492e95b116b102961758699099e523c92e870f0322029430b95b11bca0ada7fbc3b107b60f641d48fcb26120bac36f8dfd0a261aa42b384b90e12021c7fb861d1b3e4dbc9d395e89fef160c74584b508213f2e175868d0d26497438786170c4e189415b85831f3f3794ad88190928f056c4a34f778132523a799d30509313ade36f9563210242cc85f4e8b8c9e127a660c1991981280630b917693fb1ab43588ab093f752bc0e7451b93f628044fe851b13f13a1e9ad955a948f291c8404a4994924062525c2131ed63de49308f9e94933f8c1a88eb6948f14a49964a4594962924522851b148d13a690f8e86818f3ccc27480c706833a2c7e583571eed0abe15783409b3f1874abf477d9b3e1df27a6ce431aad16fe7a690030b7e3fda7cfd3811c363ea47cf831f23611ebe1dd87aea7cb00e426983f4a7c710fc21d90229bdb565433a4deb82be05947114de582e2159c04594d5041d1fa63f48de51bd60c746f653ada41a2ac2930d3ad24c238bc1908f4ca7bf05c4a57537f9fc63d8c1908e4c9dc34dfc6f848d39bd2234c77053ada4c20c7c18e8e06a74b02ec7aa4f3b9c363e7c1908f3aa71f18e49c79244a70b5a0c5b25381949a0bc4501537f9dee0c8476452619e8a) (q (ReplayFast.packedGroup 6 0x27ac3be8ba7013a1c441f292b718fe292ca0090009497400496a8f2493d71df44a88ba7013a05ec1f083e3299a1c444f58de513eb498441a8a0293d74c5c8f6844d176222fc5258591030e45bc94a82311baa40047bc8fbf13d63c1417889f494972ec427087c724ba08c452592b11a9239540cf90068efb25445d882eb174e138404e83db1ab613dc37c85910772061c1eb83d9265a4cac1569233265a061c8e2929504621ef44a1877d1ef226d617889328f7b3dac7f48fdd245226d4a7b8dd127c63de43de921a9ba3374470f49b59ef23c9422189b505e226f26adc2eb07b625445d3809d0e220f5c1ec83b9265a4cac6ad9233238a032c977892c9ab70de417584e107124f7c0d48fdd0dfa56c43d09015057e3fdc1e887cb0eda356c0ee8e729ab7356c79149518e22503c4a84c37a6423c9a4a8cc37174e02744a880af1e820f94880926112b13d2658093049e8305f4a66856723da3b3a61bc711281e4c241eb83db013a1c441dc870d0e162e9c36f8389070e4c1461b859f0b0247ba61bc3b9071252645d884e10a9206a4328935b042630dc2f5921e9ab707143a68e4907aa34f2660ccc11ab5344e68981991c393cde30c862909313b4630c8629094136fe6df83469cc32a7c28d4e2388ca45849f24bbb97764dba6dfced1068535367918fff033a34f2687c2cd1ee132d660d834680230d4c0084c8582ee4baa63cc04f1a990fb622683ec989f19acad84bd186220d224fec053009e398204ec09d0abd1d3671181991a31110e68781991c3510169f1903a854f3d047a48f3704863e8214bcd3d0886371206bd115196902762a484e1013a13ec27c84eb09ee0a5c8da82eb17620a9c04c92e508da193c2c589fd0b7218aca23874d26560054a198c8507c205f41ef8bef04460ad4398941f0636482406b8405178231d40af912f2381101600b85b927f60d7c9c293a703b21ab420249fd813a0bac14b92e50b0a120c3278099054e13e462783e102fa27f4384870d17a127f604c84f909f61b7c85682af13fa065438583ad02264b62627c09d05d60a5c97285850906193c04c82a709ee13ac27c86df1b7e189c38486670e1a313c35482ad032a063c1fa93bb18f24f94a5f83e32a5d36fe04e82eb052e4b942c284830c9e02641538bb109f213ec27591b50dbe42b498d82af032a0d0c089939928213216a2386970c561a9436f8347196a2194a2283e305f64a2c87a9439190a50f45e08bf718b232040af801919e35a44a374c7997620a8c65a83e5183601dc98b42a7813a2ec417584f909f613ac14b91b509ee138415382ab053e0ac4959928107b60ec41eb83a901324b9423684830b0a4c040ca909b02263bd43d08c4f0c421a5ca198bef0e1e223c4574c4f8dbe046c384863297a31b7c08d89fd031e19aca5795b093fb42b4ace48af802a505c00b915b125228043db8c79180a313c5e8832125ad0a5e14b932d115e027414b89fd19e247b427584f9213613dc32782fb1b7e12749b3827a9b7f557c85981ef29f133c62bc87110b212ee66f8819f19e127f645789fd052d22be04e829707620ea474391ed09d613e484086cf0dbe45fc2154297813a13dc27d88af17720bac99483df052e36fc1a3869b0e1e3da42514dbfa65202745d888af268a2ee414b91bf0c9e13dc91f84eb09f236fcaaf9687093939b69a093849b7f193c36f8e6d041e1c2401995e8852f22bc04e932b17722ec47cf82eb09f613845d38297063636fc8fc4297813a2e9c4578bb126520bec1ef82eb09f60a5c8458dbf282349847e54cdd99ba34a40cc8e34a6830e6c54b4297915e4d1404e87110b224ca427584f90dbe39b4384857d052d48fe139927721921a6c97a923ea6533e7c04e8bb9265622bc27d84e117620f940be83770636159c22894af23f3400479292d527f647e296ac19b033a335a7cfc09d0e222ee445784fb07c654141f082b317fa1c3c847869b24ee0d1c6f28f7920022a344b78f0587260e8455f4bb9813a13dc45784eb09f213ec385870d0e220bac5dc83df281e193c782920b06860a8490c4f058c9e1c2c36f8e6d2abe367e7b4849c977302745d887110e1622bc27584f90dbe3c1466c82b30d52524465a831307ca4c5c03b9187281e193c6064bb181164ca2457c3d9076222ba500c01717722ec40b28928915f0bac7b488ae8b5b4e141af86390b5a1bb2457c8af013a280427b91bf07520bac1ed864f093a18c46cf8ff71f3d475e98a84a294030ec45004ed98c2e189c3109115056d28064578a010c421a5c3874d4b8332352a559c7a121623de47738ec91dc23bdc5598ed89403027427c84eb0df222bc2c883d709ee4cac77a83db174e3f7417584fb2452138414186df055a4b542b380770116280438494af0afa1e848c391d6a5ab027427c84eb0df222bc2c8932b174e13dc15683d71dea0f6c7ee82eb09f648a427082830dbe021c039815502e215f41fa8a010e12475e14d8f2525aa47148eb82311f7e3ab47bc8f4d20b62a3296ac28303523094ad881e7057e4d049bd8fdd24524fec75681c50f0a1ca4392879d0eee0be49aa8e1a94031b7c3878cb5140122be04e86f909ee13ac27c86df0e164b54045845107620f6465a8d9f115e503a96ad2d50e16027427b86df2822193c24e83d909d613e431486a90c62193c15b911503de) (ReplayFast.packedGroup 6 0x47147ee92fd1f7e372490d815f048e48f21f9d2d517710cde02e8bb1018e02746df40df866e00345e7405d866e049c9958bb105d60ab45d3800d117e031c04e86f907ae0f641d3923300ba503c6ea83f306921a6c92e80df0f790fce1068371805e57da19bd32b174e003445f8ecf07ae003409380c70126144c267859f24661f1c9958bb105d60ab45d388bf013a15241ec925d00ba037c3de8f08824f2ec4063809d089a159c0be81271b7d0a96049870d2431049e06383a7089a003484b841080bb423c4c38348801b003402e84ff09f6043e463849a80bb003402e91ed13d61b3c2dc80c705d63da424d84eb0b0a2e0c13d84b529650176156800d08da06a4063831b09c202742a482eb17624cac7b48711054a126c251916309d6049c6df920907c205f41ef85671fba01dc4a8810f075a0d2c0a7831108ca127430f82e5066e4fec02e8dd91bc50cde0528673270a4e9c3568ad315e60eec53d410f8dbe0cec106870b0066053c0874127818e0bac7b4800d054a458c24d858526560ab49bd9229013a2ec40d4831b07b60f5c1ec8fdd066e0d2434d898707e63dac0938ab30f4239e48ae915b0f6e0dc43a64337874e59ac10642a5813a031c00682eb1ed22ec41fb84f7089a005c99a8567262e05f40b88dbf07b20a941f995b10d363fdc1a442a5889a4c5c1758f69013a031c006932b1762159c0be8dbf07b205c40aa83f7002e13b427b82ad01260c6c27086df0e162eec88a8987038307049fd936483833dac73c8fdd1e4607040e2ce55033235220e0d33d16be1c9c0e2874d1ef251aa087d5b12a4e0b9413b952f273644ca006c1c102ee13ec5d382eb176253341119081054a00341f08d4d1d6d00360e082a502ee13ec5d3809d066e0f9408794ab039e00347bc8d4d12dd043e04e81c1054a0cdc1f2817705d62ec411194cd2102031c09484fb174e024c36f85490e16166408783451f8e261c240410fa8a2043a19bc1c109f62e9c0df9038854b07040bb82eb1762088ca669081018e13ec27f8ba7067e0f6c19b8a4107b20a947ee94ab2b620afc79192c5207617cc6188fc51a7a1e7417c83e785123d7a152c0c70126070419884fb09de1b7c38582a50d5107b66898eea8383031c04e82eb176207041f3851b1b7e05f41ef85eb0d3607b41a545eb8dbe497438795b10c42253228dc3e7018e07045d882eb013a0f5c1ec91c907e61a6c1a481ed841a00cc0f694dd1fee56c21f9c0930dbe1c3c8bb8c4e87cf031c0e08ba703520c6c270859907ce1c442c880af07e60b5c1a3817d0ace47b499885911d9d0fce71b8f0b238e34aa1f3c5990e1a1c2c06381c1174e02745d783d707b24d6c04983f3074e4c242cc8bb105d6024c2a4949929a248649e68a6704623c2479191891a2633944088f7b13de294c52a8a57193618520e0cbb1013a0f841ed8dbe818f4ed404e877d0382031c1f3851b0bd62ec4a7545eba37e064463f92b707c9146e3be83e7237e031c0e08bb10e2202741ec932d2a224cac1059233265a0bac28d892d27f647146e8451ba65a0ab41758f6908da13842a4851b0bd63c9c6a58de28a3713dc06543e7818e07041758f690e221df404e86df0e16167c2c2930909364d6ca4c94d1089a4c144f583e7015e24b49fd923687cf0e1c1dc40c7a7be031a093c49b09f2458c8d840c78a3607041758f6917621c443be84e1013a152409391bf265a313cad8939b265631fc0ca8213006608bc1f393fb12da031c96c8a48818f4cd417283df018d0f9e99682eb1ed202bc05292d9270a18e498385e70d5a2d1c5a8939f1655049e28d81a903822ec4388877d09c20274385859907ce1ed427c84eb09ee53ac9ad8bb10dbe0bac7b491630d5247c41f292b7024e3c9ca68933e824f0afc3d086df0dfa4fec8f6827b2ac652cc006917f24460de43ea81dd0eda1dbc3e5874707a2049c71b47d5a4461e848588df119da1fa412492428f6b02743be8711038206a428d870b0b320f9c1758f691762138424d8f41089a46b44f594c104264fec9af8f2687cf0bac7b48bb108da138436f86fd0a9202bc33984f909d613dca688d692452458c35491f126b602942f591ed04f6159ca59815502fa0f9c25a83e506f24adc15f83d10f9a1ed43ea8a45014a49840e2878525aa561c96b8e98948b42c46af8c1d19d9029666e80a48a374f7c28d83d70efa29148df932d1a7529161eb851b05d63da404e871107721df42cc8a451a770bac7b48549265640f228dd3df013a2ec43be851b265a4cac109933d055a1c441dc837903820bac7b483d91fba0f5c0d4846d09c21bf42a495b10f420afc6ad84f71dea17ac69d8f270332378a69dcd33125234ea6adc7a11fba46241e887cd208230c62f993492622013c7574a45a3da27ac24d84f909d60e1c84d49eba35a09ea28dc70b05d63da404e871107721df436f851b09f213ac27b916324d1146e9849395093507061758f6917621c443be809d0a9205ec1ed9317117e0f841f194cd089a47b424d82130b0a06fc4f593fb12da30c40e0929524c2291428d82f11f8130c69fd8a4893d70bac45f8bb102f6088c98b807712a22bdc1758f69262e11348f6849b0b0a2ec40bd854913d606f461849eb842608c498385bf13d649847308fc093d74e141d08e6c92a34eec0bf81831c451df65d894eb12a2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1ac4193496b8da630a24b2caf90bce2bd2471cd9d11c6358c0d68d7686ff0f141bf49418d52046c3e1468f9ad20642297ce1f1d52472a1bfcd0306fd01761eb805c8a372d5c25843ff812e03c48db9439290242649a1825e87db1c4c196c6d12b2508a634695a8813b1754616405d835201740e581bd038e027c04e84cd0ab608a436f86d124ba4cb438795e523c651fc0a380dd0c2e189c310842d010600dc25a8231070e2e0c10783dd056e12041f34229813a156c2ae805d039630c438983ab076a0ecc855832d04510f9e7bc851b136a2502114c55d21564c2438986dd09c2027c0e381bd0396065408d86d30a5e17dca4081a90f42051c7ee8481202a2f3c1ff8d12828f03dc7b4409d80ba027c0e5809d0da2497490a80dc813b30c402e81c7037a32143d081cb00aa06a490a8713076a0ecca40809d030213546198b57182a308c7c395b10c6218941f68fdd05ca48a40f982292a1e17dc2978ef509023c8c9bd8ead22b902760e381bd03963e1ca408fdd0352152428b8481013a3ad47f0901706a24a1202ec3db00b9027675a8fe1202e0d444b589652b3225a202ec05d02ee42ac6428093066213340bb8405183a166c8fe405d80ba02742ad85972bca30c4196409d80ba165c5ab818503024854972859716ae547cab09229096230cc31481a92bca45c4202952f039e30c4a878039028e07cc2b494ed1ed610d42408d5a80bb027498484050d1e0f9c34a8c310b364cb43878e87039e01740898eb7090202648c987d5875206521f3c09d26121014266851307ce4c04866930487cf0274984868f099a10146b48dc9039e044c6d487130dbe4974996870f175a20cc3ea8b01222a13bc4f78fbd07ce34f26d4cd691b5137262668d690b361c4c6d4c6dd07662c826b8c547193f111c216434d869a0a9a04ec09d080b14ac29981ce813b027437986be813b45c4347876d0352027402b81470226149c6a594ed032a02642408c9f1e4637ac0ee8771080a313435482d7160110168078e371faa43a480c409da42a45c434781a9039e166c29187130dba1bdc1d583b5076612d47d3809d2ac24b8c91486dd18f21e843b684811e4607749318771054e1014394409d813a29f4ace4d5b9b1e1db47928deb22b9352610290c48d1f3524258845126463e1c0e785331ab61a3c34a8a2b0e1e30c26adcd49039e14cc98a8f8709624a042289323035213349848d5b1ad31b8c9344d5b9ab61c4c36f8a47175a2c0419780cb07ab0b5c9fd8f5b1a623f6c78883d51c79356e36e964d164135267c384cd09623da403893090b3614ac61887130a26352436e964d1e91352e3718387003a1aa26a4c6e3070e00748624d3b86a20d3c73e4d07858e341a2e0c6a10d4a377a16fd3610b810a0616f82809a6f09141b44b6996d234dc57e83bb15b534de5b48a869a273f8472580231d69343e69b8e4499d7185c30f82e499bb3c940778fbe99ab057c0914cd39c3638dc8bd8e12999705940ac8e9299734bc41198311068931fe129895098874ba40574c379c62389c18e8e0898631bcc3894c1d8e260ecc8554bcfa18647925ddd0c30eda47925dcccd3125233525d3ce3f1c9a355c92f8e06972f42d433a4aef8c6e18f45194a77988631041ee49519b7e084a408c81105e2254253acb9716252956086819494a746fc0ca4a4b82023da2524c455224d29168df84f92ac928de5778393155d28ae310930509f21df20e2c1c51e5d27ae51b8a328f6b1ed465c496d88863b9a4a8ca330bce28aa4a6cb83032123d66d781ab1d35237e78c8f1f259e24a2463cec51c7122fe80a89051b89204653b85e714e91f563138617056e3b64a4f47cb83061f1e18a80388f8702641c3818c8f7b066c72447b788c6167a3dac0ef23ed1ec632782b88efb185cb17476da33636a2087cfbd021e03a46e2474d9fb63fd418f8e3c8e6f51045f69540821f043c7de45f38a02377a2f5c24522b9146e79d873689df20443e18d0f1f690db61b68d7089d713bc27c84eb09ee458c35444efa6124dba276cb83217d12067918e49033234f219bce670362360a0e0c1c1054b3c2c69581991c6d07067b581c11ef21d3485487b10f960f4c1628e7b06d2384a0e0d3191be1037e0e080df1996067470b41c19dc633ac0cf8de8824f547c876410f9d663f7c7c88dc50023056c00840df8332066c68540c78c3e23d204ed0a71e6d0036006855e80bb1b7c30b86250e123cca006c00d013a0bac7d3400d824e031c00693f700ba043c27b84a3176213ec06f91bf013a1c3c34d81c10695049e063800d00ba037c8df83a70321043e02e810f024e1a6c34c80c7012637f400680df237e02745d8856702fa0d240e0d5110419043e27f810e824f017406f82eb14fa1c3a06fc05d001a22fc06380930636138404e86df0e161c342cf82eb176216147b4849b266a4d6ca4c94d109fe11348d68bbb13d6159c188898702aa05f410682ed256e070202ec05d02ee159c8f694cd01be0034a9284fb174e22fc46f8c37125a1af477740df801a017406384fb09de2e9c45f80930dbe501499588df1962377c385904080bb031c04e805d23da037c5d8856702fa36fa06fc0c700ba027438883a7265a1b3c2dc8651054901765d3800d117e031c18d84e105d64cac093805d01be0cdc0be83df0ace10d49198a4b125a) (ReplayFast.packedGroup 6 0x293e225844507e927de1d189f692970e641cf894a853b1b842c190390c4a0a749874945928a293c5304b5fa71612c23ffc7ff0b4d2cce9d48b330a962cfa14ec29d19b12c0608695e695671ab49d04a459c763f641908f58940f36140d88e689283005c7ae892918090f561ea84a32b3923f66728e6691bf33046c148d19a1238540cc8edc918f2c440568a30917f3efc7c982c5202d22be123823f04723cd23e1c7c3058a0b2465b47c39a0e32ea3aecd4f1c220b1c6aa473584ce4212397c72f035a06ac6dc472f9d4a06bc6b646499d6a06b480b462da66e378230ec0ef01d6345230dc247048a3faa2f9cde7058a37ba2e6c4510965170600b843f086e325a2d6d0eb2469147e88d911d0dd513f6824906483470c2c0d1875d0ec641ec43d872e893f198443344438cc2192413393730b9a43ac33f91a687db20c482943e78ab61574a4e434d8c4a185c24f84a309ee163a06bcf2d1d7606ac6e6405d8c72436c9b4400b87b2002c34885b900ba501c2fb86f9002e010434b86210d461a9434e83d707b6035c3e48bef294637ac1f383ed0e264e5c3878baf0322163c294846d074e49dc270834d24c622ba06bc3db00ba1be400586210b720e3c2a48451264a5164a5183e707da035c5fb8b8b17822f6c6408199035a24b21f3c6970c4214b420f401b9a5636dc71b801b1d450f768338b8c87ab186c316849c8017002c02e86f91d0e1c4a0f3cf891b6e402c807843711f907061f484370841051e3f0842081af0f749fd400b80ba002c228885d264a0e3c2a486f90e260f5c1ed86df0da2291c2588f8709724c540a3846d0916121427084f9099a161407180d7175a07040d493f907da565c8b886270ca63b0c11885f31ad22c0415b8d8f011e0c6c1ea81e707ce110c2d68df8888707641af43e7a4522ee41f38e47125239021f3d349270a2d7c39a851f0e4e51d43dc8dff1c062ef46fd41e787ce079c0cc8d35125234e21f3c15f02c216b477f41e78b5a237a0e0c7130da21a3a005c5c103821d64296805700ba13f427d84f7099a13e400586f90e2616441f683d707b656eca788187175a1894761883307ea071c0c28d8f26f6309460d876d03ce07bc1dc92b305060f9c6f88e1b1bd63d321f3c3e702be058477b43e78eda363c393877b1fc24d547b041c18b8206a402e84fd09f613dc266855b09f2002c37c87130b220fb41eb83db0dfa1b7c36895bb0b3653c40c38bad0302185c31387a1039e151cad894ad085a020c07180d7006e261c15b831915660f9c18d81c1088517062e087590a5a017427e84cd09f21be4b2187128b83017427e800b099a156c27c86f90e2616443688595148e151c2168d69212d13f60058a0700b9002e02e86f90e260f5c1ed86df0da2291c27e85270a5a05c495687590e1e497429284a323c6002c04c85c10be713e46b48a448b833b0c0548525071e48542b4858f23423e9c0458435030e4acc1d882310b82363c3b68fe326fe40647ca8f2502ca0d3ca3745c1a70a509c9fd86390dda21bc43c907b0ec2069c08f8a97149a45f4546400b8eb214b4293800b09f2590a005d21502263e9c04c800a8a4b13dcad544fd80ba1be438984fd0b361654291805d0df21c4c368858f09f21a3a27ec05d0df21c4c52386d10dbe0f6c2e091e3039e13f42238525085a17cc27c894089fb51fc27e85468be700c490a90910752425a2e0c05d0df21c4c368870f094613dc93f84fd89aa163a235c76f1ce10ffe2f0866c86db005c1fb93231da212c202ec36d002e0fdc31486a30d2201741ed846b226e1c4c10283b3276a144c1ff446b80ba0db4315846b26124ed4900819088d70db47c38c9c86db0db426a805d07b657943898c310dee0ed41d983ab212e0ffc2ad93b509fa144c235958d0821146e2959633218913f637087c3232643145ab446b8dc2146c29590c50236473a1ffd21507fe47147c38f231d7a5a2c45f43ffa53e3e1c90a8fa7090224b21b6c36d00ba0f6c2e088d10dbe1b441ff8cb90be6120404c92d1031e044c45f43ff91a23a1c65c88d10b8201741ed836d20721c441eb8a470dbe1b442f9855d099a156c270852d0a521c343d0951103221a3c1d48b83070e0e2427e937b27f60844235861d0ca213ac04c83ff031e1db463c8bbb020e231a235d0ed0c6611ac27592d11ece4aba65cd2150b8201741ed836d20725a2c8e288be91a301741b688d08b8317047438cb88b8301741ed836d0b8232e436f86d107ae291c49685f309024b4404c95110322063c1d481131f4e020c515c22f021d170602e836d0b821b7c368847d242a0f6c496848103220ea47d3436d86da4c54940436d80ba0f6c1c785491f0e0db42e08711148e4b746818501038a0f769ff85ac86db3e1c27083dd00ba0f6c65c86df0da2291c96e9315028e12c49fd8d030d2a1404515870f0a5a3cbca888ea9045e0db2681c6d1099a1a3a65cc05d0b8332e438943dd80ba0f6c4968cb90e261b7c3688a4725ba1af40e285c107b932e61d58190986b552c78345c18d2a1702619d23119711f2e0bf87ca8e0f057c3834895814e2252614c1591aa1308e04f8c34916318e4ab64281809a22c211bc23725bd02860508280983b055c9a547c382321f0a60ac3b11edd2f3e0af8ddc857b112c15e49b58cb6493247ec05111f9172632e85c8864f)) (q (ReplayFast.packedGroup 6 0x29346db8a969bab2bec51d8a8515b2413c5b24a3f898e28fa6e8c3a107262bea6e4d2f1211648c415994c707c936de1cd8d1122f936a61cb8ee495332adc1d18a0293ef0e6c4fb4a4396aa2cfc93690df1225284e1d1920d146525164a283a10736290a425c30b10951a1e50986871531284e1ce83930742284a677ccef110136860ed93ea9b3b0b240f642df8c6e0b7a68dce271df6066468d4d8f9a2e53d47784a058d8a2812257c6d90cba12ba6c5c6690c7d2876551839d1439360e2f38b4e9aef19a417446158606242a308c45b0c2a0e5c3084d6d872e57ea6b1c4b526f9356e1788a24852718f41788263052534e643588409a2b19645aa8b4b147a1174058965e940b1b1c56446118cf21842343c393072e2812257c41d0b66131c87784af1a72206406282611072345417646118d0a19fc34386108f7f0efc36386390cae3f243df88810cfa4fc233bc39b0c723f2433b8d55910244649b140ab8c721164b1f90fd08e602ac9f549f393e62b2a547c3a107362a3a6a8cd4f0c0a15c2605d20118162e0a6a7c6e910de158c2b8856f0c261a2484249b58f82199c4da4d478c9e0abc24e46118c2215ca5adc6cd16b534e622e90712cbd34d626892208f470ebc9c587a301060c049728848912318ec44845c9883a1722425c84b0c1a4442698c39721cd184636d86109a4f0ed4b2a4bc58d2e2f1268ac21504c9343e6878f1c9a2753ac1f24b3396660ed47d347a3a4ee1e8c90592f489db1b8c2764227844e4d42688d0eb10f64da2684d66701f64e2c9724d039a7e392c0cc8f2499b7032c622c6f91433349c50c8cf50336336a5eccfd91a063a9a3e1c75d03321f0a5d2d1bf25c9197e62b8ba5188a2f64008865e9a0f36cc7e88e9f1f5e00447c24d0386a63e32008c0e90021340616482cd1ee5035686b80d499fb21e4054920299f7161c8214ccf9c7a067c6984caf979e47546f94c7f8d221a8c925801698a3005c1fb916298633bec6fa83211d951a0e3418b3c978b1a4435286a31c4122b666788ad19f52f0e7248fdf063e3ffa5d1c31f069e3cfa5afcb87265e32d2557c01707ee3b4254ac26f27d1295611f8245178a4f0c7a24a37889647fa173d3c305cd28be80c8f571fde34ac7dc900a92a70b1411c93ea817f02fc151802f29d124e61a88ba28c53476c6ae441783ee105c2ce8cae882f07dc31586290c32188449c85bb0b7a30942d241f783ee0d7a167c2cf12a6105a4ffccf523b2330a4d1cdbb1d4e06ac7874977813229524a9c2cf07420e8c4ff472f846613ba19bc72f066e3c3249bc977146e25dc1cd83a11529188e83c83e48b870f7c1a2441792a60e7c49b42cf945e268c1ce8aae851b1ac4185908483ef170c38981f7059e351c1469039200a40a4796903f033a105c6838bc2882f2d7c81c428d9a8e40e4802844b16be105c2098d072c9a192c01b84b5015e1bec34a914f127608441468f64859f170c81c90050e2607dc9f98b5f0c460b3c814903f1787394c271899496674e2cb2a80c294c30a8c63f40d182ba2982001d2d301a21c6439f8003256929860b48e5c92f730c47748d811df239940088eda92c305940ac8e90927f31447a78cfd1f5524f616b83468c47043404c95371982065493b920b0c4650923dec3df1fcd170e0fb859c891f362c73a81ab1d990e464bd895b072224f214ec0891a0107de0fb8713053a123c2e18fff127e593485287bc927f464c6a645c3aa6e02bc5af9548891f0a7438981f70bae552424787bd1ffd123e2eb9549015e0b7498a893e853b0a740c4818b030e344a14ec29d0e2607dc4b0903907be40542e1848f0b4a072c9e68b68925f0f2c1e2895e8b873ef481c85811ffe4eac4978d1115de2214418893b17860a1c8c995b50c961264355897907ee170c7f64961853a1c4c0fb89612c9a12c24b0d53719ca12c432584a10896176c25c429d8e2607dc3d2864d05ba1a4c34a83df053a49dc2c0897912c240542d281cb135e2984819950b05c529861e1894292c307dc38983df05ba4c54023893fa64602241bb42cf9e5a066c72941f783ee40e453081f7059e0f949748d4d127d2576325958c927f1c4c0fb82cf07ca0bbc80a8fff12ba56d449f89ae92bb024c4bc892f2026340a49fc6571a2222144b088012c7524be4be893f07222572167c1f70e261e9434a83e5202a49dc17d8b6883ef1c4c67283e503ee54dc25891590c96112c25041f7925e06040c281870e260f9408182ef19ca1b843d2864d0bae0bec3498695213e12c48ac844b094244cc14c82a303ee18cc10a8653059e2ccc5b4901a859f2da4135888521ba200433a86070c6e0b3c53d492f8e260f94684892f03160624689d3bb00721694a8f492f85de425c4978d0718862bbc4d786571c323446af589989a131c4c67287a50d26580a683d2eb284a5934702492fa7161ae4a0191f49257250c495892e9a0724d41df893292cf1b1436389669a03020425c4ce588c612c2570c39315c11ef63de8f2280bf017c1354cc181fa4b9265dc0852cad0b9e88182e6997310ec8154bc397863ef265bc64b08261282628cc511a220a3479e4c5185160a1c6804c31986203bc0738da098633ba40748d8086af3aec1ab8f96980b00ec6288916977b05a47dd4bbb82b639925dcca6d0a9629ba497c92f078e25ca530c1870b49) (q (ReplayFast.packedGroup 6 0x53c40e881a90ffe05fc9dd914d025a08cc0de86a70a82151c52582230bee097c1088bfd015221d40d283a1063e4e1472641a5834a1d8c43d9247270a400a43acd0707424e147f147ff83c600742cd95972bae1b446e887fd285a1ffc2c784d510a71c04425c547108348ec11147ff9f9e3fc474e8e3106a2047c56247fd8da2166c387862529e21b7c266947f0a82111c216917f09f244dc25a47df899a3b04286478984e619345fe8cd90c65143e267850e8c0b4efc6cd41fb81f607ec24b4551949e12e227ed0390df23c1a1c0cf230df23c0a192c44529290be62d588231042444c27e42eb9bda16aa147d10b0c0a214a0fed1532bd500761af801d051e0bac38881fd163e2d045988b4b140a12da175c01d051e07f45a08aa9163e117432c82eb0e224e2c2c5859d071e0ed41d58cad14462b9c31e8267061650c2175c01d03fa0a3c25882f916122c7c5a0859d169640e467786f920ca40042b19151033a066c69f8e4b25ca0204855428f803a1c441af81fd003a2d2c554828f1662047c2af88fb120223fc1758589284a0c940c38bbf1c9e07dc6fa8ae70aa2154c1c783b507ae0f640ed931d1c4e3874afe910485d70d7c00e81fd15520a3c598811f0abe12c41c0878905d60e4ca128e2e8f132cc42a9855111f623fc1c783b50df20eac1ed83d707b24c745738f231fbe3ef4afe82f523310e067fe839305d7061c573428f803a161c0fe85d705d62c24511919309621e220fec28f003a07f41c08aab2cbe206c44395eb22a90e061af801d051e0e04552871120d22ae21c0c1fd06be007414781b50bae0bac9c4871114062a741c78ab90702222a2d6c2670db655ba192c3db1d050a3e00e871103fa0d7c14783251486131e362915720d2220459a91132cbd0c9600e835f051e157c0fe87df11e62cfc1928b070b12061c5728393098e28841da82051d0607da263d5fd15890c963629157110e0d5444288010ff61b5c32c84591116169c4358ce1257d0a3e147859d003a07f4192829115fa0e4c68a83b51a4e5224800432583fa0d7c00e8659051e4ae42ce86c50dfe2204889965f064a4e2c1c783b50756289457495fd15950c9636286590dfe2204889965f110a20043fd84b11616328422c888b0c7634e2147c187003a161c2eb835f05d6464c25881fd051e2c643c48a3c851f196436286ff110a1fc41478add21fa2842147c6c50cb21bfc1c988a31116237450b88e1051e2c4a175c587099e1ae40c08a15064a0204175812d22750c96325858709722cccac641fd803a1c4455084c7064a15ac2ce801d165e07f44258ade83fb0eac3d18b2927764e2c1088a1b03fa12c47b044c786be0c942b5859d0abe16b455094251ca2047c58e43259542007426383250ffa162c6938b2f11d6239c56f8a1b2bd60a3c59447fd803a131c5918b030bae161c2588a1b23261e260568d3c898f131c55047039c9e3ca40cc8d42898f131c1af45ad8a962c72263c7df16390c9600e83ab27760c943d1938b0422464c0c38702864b2a84a12835f0abe061c2ce8b1b0a960c9217cc711003b0074554801d156e0074389835f05f2131c2d6965f10321fec22e8659094e107455a45ad898e18e428e8aab030e2ad45528a972cea4d7454e91e110ed131e33386cf161e4cb42cc8aab2cbe206c43c88190b7218e49b4889126ba0e3c54c8a9d152e4eec0bf911685f32a8400ec01d16921c4c00e8b1f06be0be40d4845d07421ac436a86590c72491c3fa93790e3621dc9c7805d0d0a076c0ec87fb1002091c42084ab10d60254067873f11f64c4217ccb410b324cb45a383a10cb24e3c2f38b4481570e8435886590c7259cc5c7805d271e1c6c220824703b60764943401d8e26131c00e80ab05f2597c40c87fb0b5a597c40e90eb103220043fd845d0cb2129c57d84190726420490985e50c0e55b217cc2f906be1f7c3c48b528fbf152c3ff478996ca2cf4b3a8b17270a2d7217cd32d0b322d4a055c0ab2cbe20643fd82f90b5b117432c84a7083a2d9217cc8010ff6117432c84a7083242042f2956d0c6e2d82055c18716a500761af8713098e0074055924710de158cb2f907b10ee20043fd83a10d6206a432c8639116259cc33a871b0bca15342a7824703b62ba448389030b5a1ca45a8879d210210643c484ad05f20b2493d40aba48e21d43ef891310ee21bc1d086b10b324cb483d88010fe206a432c8639116259cc33a871b0a9a153c12381db015616b617788390ff6107413285ad095a014410a873f018a0b1c39482e3117902ae57c8ad5122e246c59d917d2cea02ac58a401da48e21bc2b1965f10ee0e84358818710021fec1af81a90cb218e445896730cea1c6c2f284410a9e091c0ed8909120e240c00e87190e7616b45a886670d9e22448408b0b083212b4253845708be40246ad80ce8c1f59d425845ad90721fec20e8265094e12b422f9484898f2cb438984c706be491c437856307421ac42d68b231aa22b7a2d6d24710ea1f7c48985ad2cea2c722d6c599265a491c43b880116062cac5db87fc898f061c923886f0ac618e459184c70ada183c5ad8ac287870f0c2d6964090970e4c425488babd6221c1aa888510021fec3f88661187a4dd4490888b231a58fc2d390fd087e014c12380e90a9e4faa6ecc2f100b91ffe3ff891285a319641684db7951a) (ReplayFast.packedGroup 6 0xe7450443f58b7e3fe47c08ad120050f760df84b103450c7625883e5214a068e1f981a2834b3f3474d8fa9034a36ba034c0130f1206fc00e80130e261b74378938b00d214ac64c852324760fd418e848325d2081417d8f99164219b49dd928104564b0a18ec01d037e072c00987130dba1bc49c580691f0e148c1fa83df2476485429594250392145c0d4867318a243142a893bb0716083c9db831d060a0afc1ee455180261c4c37886dd18a22c821fad23b1a2501a600e80130e264e2ca1286f100d20f7c0fd855108f64c54242915900ee11143b093bb02fe060c01c8c0707e91d860df86730392072c00e8517035259ac107831d07ba0afc5b441fb8dba0264974820505f607ec33686d3023606549dd927718421a9c8c7455180261c4c9c594250ec24eec2a8431d8fd2066c0ce8ccd063a331a3b0c0130e264e2ca12966b0aa30f7c964926080d3007400987132716509437a81c9037e0f9403493bb02fe060c2ed8761180e119401c84a91f4e15443b644a9895249da3b6c71307ca212424e83eb080e45cca8a80a503460e744f5476180ea01cc1bb4069837e0f9403482af853a4c541bb4069acd606fc1f2801d00261c4c9c594250de21b740e481cb0eda1e3c04c84930906065408c85db21220a0c3ca8069040a046c85086d318f219b411982af25661d840cd8bcf1aae390c70d47619be20c8c7644069850604643b686dd00d2319408d90a10da631e43368233055e4acc2fb88af07023ff47f79003179e11043b0478f839606fc009871327165094339878f0faa4bdc5b447d5873a0e4c508478f837e004c389938b284a068a3c4c6f90e251df6a4082fb28711d8e2f38af28ec34fac4a98759859236322fdd2db0a85068e71781a3070113e66f88e631e2a213479087530e8e4d32254d4912a2d0f766c787e9115a06646eb8d5307ba30a21eac2050f110a3625a842d088a433c1ea81a7866a31420d2c0111f01068e0cc8d2080270074acb87110026068c0d28aa1156e2a9455593d521c25a3a0d1c013003a565c38881a3034b061c6db8ab68347007426680130e2253c4368859b0346002c2a095912796106444586ab15422adc3fa8aaa834706943ac84a880270074368859b0e1e194c38894f1034a565c00981330ec613e40c38dd1038e068c329835f051a002c9c68c2d0ec2491c0d380a90bf51d8659e8afb15b22d9408f83bb043638422fdc63900ba1f0c38d428d943202a40d39247167a2bec56c811f077638b20d3c86f10f241ec3b095db034e047c57241a386be2a145368a5914fe230452f88bd248e18e408f830927a60a3419381a300ba17bc2f6826702ca368227cc01d034a004c3b181490b361b4409987110b1e13e42588f231c9212040cd809923261f547ff44f9803a069400987630e22163c0e381490b361b44099870f29e2565c2fd877d09f21e3c9dd823310a617dc1d0938519e51df628b835f015722f405545fb8c2e59ac0ca8233013254d446880af0efa462453e8f8700a20f5c1ec90cf01c617ec3818d1b03da30140e2844121960d3c882478f87b20ea42778fa7010608c227cc0af2312237c1ec8d9c80270074368859b0e1e194cacb871129e2004c0c391bf1ba213e41ec83b90fbe2e9404182310f1d1f7e2cd91bf0da21c3c32986270c2e565c15b90d50f1f1e3c25888be8f1f2a1453f8a7b0bce4e3a27cc01d0b36004c8df81a509f2464c30a8ba489f300742cd95972bae42ac0d28a18802700740d2859b2b2e575ca788013095242ac00587de895300742cd952f2b2e575ca7886d121561f7c057809923c6073c8b88149032a4eec7118293a32618549724013803a069438894f12b2e145c2c88759071e0f5c1ec887502924f2c25483a9002602a4a248fa70106084c629835f0bee02ac1499247270a4dfa149c87710de1e342b182930f1e4f545124013803a53c4acb84cd0b360694388875907b2164443a8149095254bc36893cb1a9613e4ac88c2d0a06071c1d483d7071e1c3c329851709464c54109835f0bee11b445180130f86010c02e93848f1f2cb4594878f1435004e76388d30592004a451d22901572a1453488c1015629c2445c4cd2c425642254c591099a1b442cd870f0c421b7c1dc966b032a2c8404c84a90a06475c1074875899a1b442cd870f0c4254bc36f8541039e13e408d8d4b076d1d663888591003a1334368859b0e1e189c0d2952f2b2e575ca788875277605fc0c1914d1c4642ac34a90cf0a221d648b880f52b6121d63888591003a1334368859b0e1e188431394f1034a565c36f887507ca49bc0a484b52cd60654590809909f25644a898f17085921d63888591003a1334368859b0e1e188431395972bae1b7c1ef83770bb64c5412a8b21294a140c25148539f063fc41668db090273bf40cc8d1c874b1bec057869501320e920fac5b92962046cb32896b112a07d23b1d4f12b2e1b442cd95b1010a4854ad34701a7964f5c2a041458da21504380966e8267467c099929f0289069600e95970da2166c0d294f10e22575c0f183e307b61d8c526881309aa06ec4294813803a565c2c781bd09de08cc3ffd3bb2cd51d8e0d281bb0ec51ff65478aa28ec7007426686d10b3607443fe8541030e15241af8aab1542204c9ea41a583760f6c1f183e103c600742cd95972bae1c44368870f0c4e)))) (q (q (ReplayFast.packedGroup 6 0x1c4a14cd537076a1c4a034c4fd00361bc49da80af00d2310c15182a905320f7c00987131a120e940bf92610f1d1bc603484fd0036004c00e86f1015e4f2ca1290ab0e260224266965527161ae483c850b0822002425a85430d364742378c06925d20a8c154829907be13f400d80130e261bec6848695284a453480a83f5a4c20fd227ec3d900d3006c0348d4d09fa4ed427e80690036004c00e87130de61bdc1d59425099a142c855810d096a59ac04480732a52104227ec0690036120204bc7a5041e025a254c64d0c96464a09fc35110d901a604c801b00261c4c09f84a900d212d4b3580f12caa1e9490a923b2a7e33dca29930e80d30f940be80688953006c0098713027e026400e84fd2caa19343d284a90d1a1a4cb35918f25b60f949f0930f0c2a33da27ec13f12163e9a09fc0130e260f5c1da83ab0de652047d39569010604fa0fdd309218904fe00d801d00261c4c0a4966b0dba06a464e811b0da628aa04bd30f254d01a698f87e88037025c00994890036007404b80130e261bc409f8069284a336a09fc48d27ce515c9f9858d1c0a00b40969108812f0c6400d809700d21be409f8a1927960434810413f8632006c04b8069027e54bc37c801d2776060c6038c45284a42ac38087a30d36474483c413f812e0c6400d8069027e429466d409786321bc437c801b00d2004c00e809703f61df43fa41fbaa5e03ec9dd817f0132342497492e5210e00e460382fb18be49bc9e481fa812f0c6437a86f9003601a400e84a9012e04fc0be87f5295a4e2c91d8376827f006c18c86f907c903c604c909123264e2c90a4097803a006c18c86f90dea12a4034851703520f943fa948101e2025ca56828329964e2c24187d51326071cb3595690bee4f1c1af81070a564f8462984fd0e4a337409f472583b205768ea8caf02ba374a27ec8af1d7e2e4c70d413f89fa1d04394915b0f3a1d5c669813f03363a6a27ed33309fa456c39287570eee1dd409f8dd30f76395a3fac1cf029255a2295c52b206e10fc81247e987ae176c7d3827329491f7e1eb82552776083a3bace59109a379a38ed2290e521c749f190368edb47448a783048e8301440278e7a8e0f1dd47708ab08d0f49c486a82e289f31c1c8658740892708cc118802f0106037209acee109f103460b380d0816f1a1c6e889f68037004c1f183db0e261bd400d80b7091a4f9c965945729ae022c15a802f041d02de00d80130e260f6c034801d0eda163424180b7277605fc0de81bb01323ec4102927720121e5434d86a70cda30842a340b7803a004c38986dd0036078c7d382050de20f6c3b6858d016e065408d86d307c206f43ca8483092604d42c681d10cda351c93083dc8fab443406e478f954a2ae454b8aab0f320dec546476da716531a00dc0130e261bc41ed81e300d2007482a81bb0eda01a41ed801b2776004c38983e31092084482a83e113e9006e0dd905500261c4c37883db03c601a400e801b0edb1db43c787cf88a24aea3c7d09f0a7d1db6266938b28f645ac288401b837606f400987130de21bd436e83db07c60f8400e801b040a2ff4ace86d30566423c0d481a50ec33de45468393157907d696d853e8037007400983e1037a06ec0fa83e305c64f0c15f905507b6145c0d4926107ea006a0fac01300d21d84b3580130e261bc40fa81bb037a0f6c1f183e100d206a43b6923b0456341a3b6c1bb037a004c38986dd003a06a426681a52cd6247c11986d3164107d6b3581bb037a004c38986f10dea1b741ed83e307c201a400e81a90a7e1db40fa8d07081e1f54501839715222a4c8ba8a9a83eb08cc36985d903e91db600e8069037614fc82a80130e261bc41ed84cd271600242884761881e405a3aac009218d103e4f68397073a103a3a0cef902c205946f941e7997e079c6c0471d887210f48114551a5e24354252452b887a11048134523809e01346b341e783323562034c1bf03ce16445d784b100d20a4c0d14069803a079c2c684cd0b221bd436e84b1175e01a40e481bf27ae4294855810d07ca021c29187a32776060c83c91d10d36463c6108b591f95148e258966b151a3de4b3890d72bd1079e0df8069003a004c18c86f90dea1bc49c5835f07ba07640ed85230906079c9dd84a903f64ba4aee8c9924764a0485682fb04564b0c33644a987ca176c2548fa683cf120c249944901321b740ca811903ce07ec6a492e883cf02640ca81192cd64e2ca1286dd039606fc1f285db1f4e0a0c10287950236428436993c70cda351c9598b6903ce3eca291c01d06321be49c59425037e148c9dd817f0306068c14e9315090a0ddc1f2915900ee111401c8c0718bd148e18c86f900d24e2ca128013037e19cc1fac71d15710f761af8aa10b56208c8898aab23020be455343cfa422397218eca2f153e27b218cc0130e25050e07b909e80d301a45d781bf052606fc034859109622ebc0a193d70345050e00e80690b2216345d786f1037e072c0e4831d07be12c491184cd0dea1b7428b81a907ba42ac08685050112021c0aa831906f21e8c9dd81830422538c83c82bf23a21a6c8c78c2116b23de451783cf0f9a1f3c3aa8741028635acb348ce28633007400984cd07be072425a83190b721a5c216918e863359ac18c84cd09622c84af490a10da6435c336912705f6083c7bc83f50726) (ReplayFast.packedGroup 6 0x7b403491890e260e24a6988df05d20b243db82a90a1a0d7c3818bb90a2e02ac52642a980d212c42438479008d0a7e034838707560ea437185790afe16040c587130e1616543868d69008e0a7c85594250a12020414e8f9b0ca10a7e240829d096252a4243850d0d7d03ee77983531dad025e14e8ffe80d3004c07d919d2156020404487bb00d21e7404b84b91a9907166de8ea91e2103ee03483e300d2181404b81c501f6004c84b85810af215fc1b88c3b25d24b94013811305460f7c14f85950e1a0aa42dc94450bee43d4679429f86020bec07d86e10e26175c10287a51f321a34115829f1eee54fc2fd8416853f427c9e883fe838b15e4057409787b201a60098069012e1e2485281c4853702240458376838b025c0348605002615e41b883d7038a1c4496885db055e3e9c48e840f053d071603483d70026025c61d811306e218142bc85db05263e9c38992d12b6a103c9f0825d0d1a52fc67985df066e1af204bc069002642948ce86f080d3181404b85950026425c2bc8069229210ac0e2871105350a7e27789451ffd0a6e0099149189645bc82a853921020a6c05b8ffe8537004c8a48c4b245e247411884ef178629320e2c3db00d30f9400986050af2160404b86e100d21eec61d81c50e221c341dc829f0b7217dc65893ff17dd071608987a100264b4499184b12a6e4fcc228844508a611b41da82ab0a1a31e415390810d7e1c2c08d8015196225049ff876880d3025c38880691fba004c1b886050af2160484b80970b2a1b841dc82831d161c3424093cb284a4ed48558c23178a02240438155053610ac63c94c1082209ec153852b148208bc7de84ef27d501a600983710c0a15e42c080970b2a1b8498a829d096242aca3c80690e220ee2034c1ed1a3609143d08aaf29a61ed4141891d0c9e128422591ad18f2343c386918905364cf42ac94f90bfe071421d93eb0f8601a229cc013229248bc30041fba42a2f3204bc01303f645249178605212e15e41b886f71f62531c29c87d5012e1c4a3eac01303f61f3e8a48c4a8def18142bc87cf0dee14e469e8fff033e392237bc6050af21604009909703f64524a4a83db0e264e2c65b453987b607ee30280130b4a1f3c2c085790e2607ec05786f70a72120425884a10896425c2094539815e002c69641fb8e2618142bc8581002616943e786e11876046408981fb0faa3e1c07e9537076a14e23eac01301321c4c84b83e5076a1bdc7d380c10932021420945fbaa7e17ea0fdc6b903f634b23e7c0130c0a4ed4a128579215602242bf90970f9e1c4c35c91ea81a303444b08bbb1df11f3e3e786050e26192c2c483a52b191f3e00987bb821a30ea3dbc00b00191e7607f81408f1f163c63f84968f1303e4b0442a9855203ec8cb95450f6e3e623bec7110b45181600981908307060c01c43198632181228dc2c9058a146a320c641033e33a2280ce3b03323c3a276c50109d91dd608d956884bb0974a73476184e6481a3abc489297507d60c193bb229a1a6c0fa43418eae0d0474b83531efd14d67178d2103323c0a114c535108208a209fc15b027d1d6651282f114e11c060cc8d44826704cc38042438492090c7a1475786820d441a78e768e8317549bb4725a0ae3fc2379cf7b1a763a4a378c3d707c202ba28dc7c31ae9144e6af8d731eba35f2207c24f0ab10fd6363851a826713340994325902638a218cc2c50eb10ac67bf8fa3058e36b20dec0d103b225ea0aecd051c1e066476a40478dc6567a00ec017140224a40cc8b8080372f3c0ae401380360074009859716ae59da009c51307c6144c0dd81bd20aa006c0c382b1003a165c26a801303c2078c1f083db0632161c19287cf247653b429282230a8e011c369895120020fd4517432580360c640c3801d0a2606ec1f085970dea57b41ed81bd056213540d485410a7e1b4c192840f24e637243b08d06881f144c00d801d063257b40dd85970a7e0c941f084d50a821b4c2fb8013030e0f6c0de9055056240041fa8ccf13d60e5c1ce8a9687eb103c171908f07e9144e00d801d06320ac42cb8587284a2864009878885630ac400d801310c2531a1eeca8f15c21ff2158c01b00261c4c00e95ed0df20a4a14fc29f056218ca034cf75235d006e0349055003507d629f805b1811006e03481bf03ea006c034801307b61c4c00e86f107ba13342ad938b208e1ae430f851308220024a3f869b229a12d21eec01300d20f6c00d81f514960f720fac069037e07d229cc4b1213e192c47486fa83eb007400d80130e2634b429c801d0de207d229cc0130e2601a41ed801b003a14340f1853907bb0f840e88bc307b91bc60dd80688a7312c484f864b0df61a34349853c8a6b1a34349854080070d44001451b8d862b5214ccfb51b723f5c75280111f1501a603483a5053201a400d8013003a02bca9b80fd0a36427c9918f69231e01dc26b84d92ad21f2c93b451b8d1a13f63d2871286df0d441b7429980d20a641d2c29d21550a660098713075659ac37986dd003a01a414c801b074a4fb428d80ca874b007400980690532006c38983ab2cd61bcc36e83d9074a07240e5931503d213f429c8195004e14d229cc0130e260eac034801d05321bcc37b84b10036489c25a80a70942112c2094535a312301c8b9822f05c62da227ec5390a6a2c821d2c01319b6)) (q (ReplayFast.packedGroup 6 0x122c24881ed1fd208cc197820d08920d94275823508661c743e682a512da146c7bc83d28467024c1a486a7053d07b611582990466022c95e40ff852607dc00181cb039203fc1eb83d91a36237c8c481ed05921c341748abb11f90a7e3db85108527000c1d3919d05250a669788bd123d10a4e00183a70766024c0c88bd323120f640f687130e1a1c2c2ca811b2242063404f90b911be0cdc16489c284871aa438581348417189c317861f160107de00183a7026a189c30f800301261c2c90c41e789f6157a0d3c82f215104d600180ff87661c4a078c3b1000501a62bb90c0803b1a8408c95e8800701a400e86a50c56453403483ab003a005c1fb86210c56000c03486e301e21c4c04c942323263e9ca9b93871e6e06243db878e81e30ea40344033873a272200ec00300d21b8c009801d01f2531c7d88761006603fc4538497062e43ca019c069000600747d883a9298e193c07c876100262f2403980990e26453c08c8bdf0e1a42da00ec013003a1c440d3801d00d20eac001813523264e2c7d3808100e2021432580f12a6e1c4400986fb03ee1a34349803308264b6c01a8910806700cc24c4135803a1c440098135034f15e42d14135803a01a407fc3ab1d0900ce2c085a2803b000c03486e300264b44389870d01fe464c9748fa72a6e129404280830102176c86c83e50712125c00e822b046200dc0199511008e44dc39940ff8752453c1498119008e4022069c9cf0d8e279a053d44316e62f9c0cf8baa808f029c2c0818e803b0cdc087400380d2000c352862b229a0f6c00186a50c5601a48a683ab0dc6011ca078c5129a61a5c23694db09c2005c1fb83d90d221a8c93b92630b7217dc1eb82a717f61ed40d3829d215631fc00e94990f4102ae4948941192d011e1ed93ed178a5094002d3ef17e5000e00980ab0af21df40348047015615e400180d300265444a07922b000a03fc0f2813520f21fbc2d1413584e6544a069c0d316fd00160098003245e02ac2bc951100d2011c389870d03ce082c8a4940f29b6180415390ed0dc61fbc11595630b3e10b428b84cd000a124423f85032c2218ca002c0132292312c577922f0c0241540e88069018e4dec8a686950a221524a4c8bcd01c600149c2835f0b52208c88c8a1326d100160028c87059e400a002c005143a0e841d189f8800b38d47e98ffb1d420d040b080048007004c05585790efa004c0348047015615e409a824307be000a121d09501a74a4418b91d0800701a402380ab0af2004c09a94db09c2503c23682ef2a22423437183790e261bf4385870d05324f2c08690ab276a141c28284f3074a11940c79117011205543548c95093a023c83c94e30c6a0afc00186590b3e145c0698243059e28bc36582eb049206740e9836f19c5090e29592231482148c12187270fa228bc78188f507a1034e1549002800714ac9118a41053e0bfc16780031abe33b473785130e521cfc06940038a5606740e99223145e1b2c6718cbd0492013c00142ff8a46090c39387290fa21cfc0698d671b5a144c0d683d0853f14ac14f82a99e4e06746a0429f8a463f4c6948db51eaa090492c4299808e004c03480ab0e261c342bc813529b6503c846829923a20bf417f86950d4e046431f818f092214441f3800c85331c4c38694db281e0bbc00985792a22423403486e30b3e0a648a6869502322f7c88b86331e2e18d424894e3231602945238a6727fe0bac1af429984e6584478b850322b2031a09ac013015615e43be804700d202ac2bc86e30e26503ca6d870b026a534c94883170236453428180c6826b02ac0348579008e0f943ef80130e261c3438590a501be0acca8884a504ba02949c08135155a177a09acaef270a4ffc40883a10e3502ae02380ab07c645bc0348013245e04d413c91d105c635dc8264135802601a409a829120aa22243224135a2de004c91780692776415438981e704160f843f78645026a3f3c7d68e311a4a36c47a8906305120b244f44135826a004c3e741e7a4ee4bd4159413f87420e8c4d941359c92067c69e40ab808e02bc1d28d4c808f0f6c03483ab00260a7c02394250156141c279868f0e161c4a055c0472156021c14f8013021a063c94890a527960474a88806907120eac1c786e307b21c4c38682e9296208ac31a80ab053213bc4de89c5137634ec184832681574f2c19b404780260a7ca888069070e0e241d583a9071e1b8c1bc80ab281e536c23684e104220f641eb87130e161c3437e80471fba13ac2cf8517099a2eb428181e7252203848e2810702260afc65d82a7055214ac27c933d054a04d41e887850f9a04fca628eaa85530a943838ddb035a066467141e7a9b6140c009859f099a3f74a88940f0422138423682e903ce0aa429d896d06ee29548f483fe86ef0a944b68e8f0a3626f2154cfdd00265444108854305520a9c1ff42a9802654cc86c41e7a9b6140c009859f0a2e5444a07821109c211b41bb853b05522bbc2f294c1086a079c32c896d0cde2144889911927aa4da451382f114e5079e99e84f91fba0a944b68a5503ce3c6c4948f1483cf06bc0e981e711ca15521ffc4f90e0e2e9c0cc8cbd19fe350492f8d3285530a9c7ee84f9054a1c1c5d381af05510dde152921b120a4874154c1991979011e245847b008d02ae14f806907561c4c1ec870d0902) (q (ReplayFast.packedGroup 6 0x1c039807100ea01dc31586a500d24534053c5791e7101369ed8900800f0444a2c8007009a043c1029451014e28d41c34007821e081400381e7009a16f41f081e9041a42f4041922f151206a44938af70cbd07a608881e7021e0134102800728b2104c1c341e7821e1be410280a7146a0bfc0f39459000e01342de821d287e083410890bd054e022c0418235063612ec2c59469053e07a20f3c007009a1a5c35181e710ba111c956854683d3005c0208cb318ae46e465440a7809a328a003c00707c6001c02680a7021e08140f49459059e08765bb8377064d07a61028fb0821f013408740a787b6001e10e81e9014e001c352828705420e92143c3df000d087600392e9009a081408741e987b2001e315861928b204440f482b9014e0bfc167832f16ee0c9c1988a3308560cc400b8c1317822e2c954823f000e057c85183fb0e7107a608883e50222013434b862103d20b3c102841e83d30444352834b01320ffa088c04d0df2043e34b8621083d013608883e303d2516408886a5059a043c026820528a228d41ef834527fa31d460988c5043a2e2a026c10f02220b3414381e928b20c741b294510bd20cd4026836527ba0c6c15385c1002e01049fe82fb17ee3164640928b00320dbc678410fa8b20b3419a85c10222013414385e903d2005c020862b0d4a16f4001831b063a0d1415392ab28a20a64a1b82fb25160dbc8a6810f002a2ef4a37969119010b36a2c82cd18990d9617786a5068a4ff4462836c863b0f7c08842cd83d204443528003059a081420742cd873a0a1a0c9c10303250a1e08881e9050e0f7c150428787ce1a942de8003014e4aac1a5419388a2064a0f4c3d902230b34143831d03a20d942f4810102221c440f48779140a0d7c21dc65722a61bfa1b2c2cd040a516437c831d0b7a0f8421d800304220d949fe88c488770a1c16682050df20c741f081730d4a16f41a2820d0106541a209c17301f24a6c9c58a82863b0b341439459063a081451a86f907ca50fc1978b77064e0cc42158b8b033a24ea18ec287059a516437c94a3040a005c1fb8711063a2fbc6268003286e4f64493831b2816319218ec621002e0fdc31586a5287e45349ec892716ee0ba418e42cd850e0b345cc8412885716e44f542cd850e0b340f38a5d0b2a1c4a166c2cd07ca516416682870c561864a1f82b508260cd451a873116ee2e841938331127618ac30c82b516ee0c9c197801905320674a0794db02ce2e2c23684e11281104e143839da7b20e72197c62b0c320ad400b83f7065d0e76628940e859b0a1c034801707ee16e42fb93fd188e2fdc5d083d7190231640b282cd0f920cd42e042cd8032005c02082cd17b64f2c1d3810e859b013c8fd4287859a0e7410285b90bee0b3c143439d8df20b32167c6a50b7a104c10842cd859a0b3c38986a50c5645348ce859b00190a1e31586a50c320d2c15a800327fa311c63a8c1325520a1c49842cf859a1edc38942cd88761a942de842b040a0b341a3800304220e72166c42b040a516421d8c7f002e1a94167834b00060b349fe8cab129e2f0221dc6f9085731fca6d4413859e0d1a207d4510b850f9e1ef83e687ff18aca0f85db10c90f9e35283a586960e76a228958870f31c41bbc01719662e247dc8c10856f18ac30c82b724ea28ca1b7c36f049208f460b436f98b208ec615436d8b7225544ab895b27ea43da1b2d3f519490cc6143828b16e901360268745183d0cbe5ee91e7283628ca193c01716fa30045458c7485ff00645f080ed16e50b8629d8150859f16f496342cd98d231d44c88bb4854f0a9c6448bf0809b014c0268b9a85531144992429985322fc2092c4e302490a9e0b4816717c50a7e028804f178d0a665c2819d18d10a4e25486fa8487044c61d4233804e01cc09741f79dbe0b346c341ed83224b8486441bd8b8e23e2034c3db00d104d603b80750bf902ae22a854280d302ac0e4800307661c4c1eb80ab00d20e9c0f68134821f07248ce40ab87b2000c1d383b1076601a4310862b0b7216f405581bd0e26166c2cc83d703ee072c45d81a9002e0fdc0e5810f0b1e16442e8956918a107de2dc85f7002e0fdc3e480150d2e1a942de8bb10abe083411791c909f650d45f98c27199631f45eb8a7718aa303c1a982e083db16540c841bd800601a405583a7233a3272055c0690b7217dc00183b1076616f4258829d262a0cd4236820d03da08bc1eb87132392166ca54835f039650d40d49417002a005c0de92eb09c202aa0f6c06900060ec498a829d074e0f5c8e481f703d207b47c341f7a952005c1fb86a3233a4bec97541ed88a213ec1b64135aa4a0ec435285bd0692520c106406987b601a207fc57f251103c6028804d1b2101a600180ff06620e9c1d9838f0126308c08681ed026a1b7c2cc859b03ee59ac0ca80f107b21c3438590b92bd21aa431a84bd1ac601a427a849b262a08ac2778a710ade206c43c86ed150903c607f810d00060e9c0f681350b3203c436f83b30e1a1944af441ed81fe000c1d38331012606445e9857f048503fe09a80ff000607b41d381f78b321b7c00180930e161dd20f6c1350dbe03fc00183a7012630ec385811a81ff0f5c1ec813505261c2c3868003076603fc2cc858f0b22166c36f86fd035207dc1d380f10126072c0e484b52cd648643da82e90f42) (ReplayFast.packedGroup 6 0x44e22bac061155612442ba8ab90b522a7431e828310022ac432b823d152e06d446586752c724e042f38545156916a631e845b0a2a1fc4892957c892315d431e823d152e018455581b5119616a4335849123a2115c34d863f153a15c455088190cb22ac4400889128be19ba2d4ca4d00c22aac3888ab7227e2a822bac63d06be0e3c4ac8013138e074c31486f90e362ada2a2cd8b23a10f1632a95a50a8908f60308aab047a2a7422d85a9156e1c4455c8515078a2ac228ac819110a15d42b943c58b6216a455b87111572195c31d80611556116c36c87f110023384a79957d0cea098472d8a02847b08f42d48ab722aa018455585a9156e14541e29175071e4e2c55245a98dde16a22d7c66b16e116a60308aab26d221bc2b1907b0b5d08f64e381b380262562030c9590026271c1af81d322a21d944ac8619157244c431080611046446411e406192b2004c4e3835f03a6000c55280610b522aa42a484d50da2150409b81b32b76450c526462986be000c1ed8ba88c43256400989c7036a18841af800310f2074c8df93ad156e161c82383db09623c8a310c35512b2004c4e3913506bd186600990490c271c844e3450da43a4dac94e444f888a4c8a079c0f3028110ae2cb8cfa822f485c94c86d1022d053e199850d0856113a098c10b0262053a091c69f0245182e038807709762362302c013128517f60b391a48bf70c6c009453385662ff454a41318a66149c098445388a609422e8c1130376485a2e5c11b2ad1141e2839054859b15e416645c981d603946c245c79b4e33e43408689103615c4309860b0f89170e1df86c720e917061df8ac08663273c10d89c2803306bc1648018816f02dc19845bd88a215a22ddd1d105f642e43c945b98752545a2cfc0572321148625587fb1009039e07384aa86cb14841c1881b24f10cbe1b2832e8b030e6c1cb88b88aef1d0c5c6456f8cb2210a2afc96720da266a23cca7b0bce29fa1c8cd5524f901f6869807c86630cc41c84327890e11e41e4431d863a0f3419341e983d20f14b4289d08ab3196c6ec4555813e52f229dcac31656086c5344539899a5642291c6c90b9100762d982690b950016002801c8417001410544ed800a13b2289c005239914460028c0a8a1b00147be4509800a5512283c0051299140e00293528a030014ace44f5800a4862275c005222d11a60028468897b0014af444a9800a41fa19ec0050679126e0028bac88fb001423e4499800a543a24bc0052961124600295a288ff0014ad04447800a5472215c0050a11028e00280a2883f00145c142d9800a0b6208dc0050235104e002949a8677001419d4131800a04c2207c0052505045e002811687ff001449243fb800a4d1a1f4c00526850f9e002931a8793001431943c3800a1aa21e0c19919850e961f48420873b0e6c6a74387878e211a1bbc45912421fac3d384aa86df1b1c4b7436d8d5a2bca1b2c39b0746284209fd20b002500ce09f8033137104fe009813e867f0e9c5c34335835e3a32198c94b126a0e544984183a776060a197cafb072e28ea193c3cb14ad0c764e683c913810bfe88f898a859f04ec8908e6882671a5434d813323150b360869290856f00143718b8323990a9e3148df6854325e41df896e853f027c9a7429994222b7c7a98adc81ab030caa0808301a90a1e1d3830f11560d1c12a92772776083211ec8a121f508ce12393ea843b4cb4b124205a1f61abc4ca40d5a95a030406182e3005e03520f4c9d1077e273a0f3c62d1bed06f654383c115f9051e1e283cd14bd04f62808d2e826b45044be412b8cc60f0a025c15900950446081916a802b022400a404d8b122572025c1ad0279006607388b6802f1c34627401581164652003c3a92a61001600c800728b232c400283e3002e001c620804b261200549fe4017800a001c0954015802e10fc002800700821a5c31085b90e264e141f083db18aa31f43878c6d111e36241d0801517ae505c4a3404b800a001c34b86210abe07ec09595930e2500660038ca70d3a2f14002801700825164658804d285a51a418d801517ae013c5de83e118a900160038bf3000a1a74003801904662f145938517026a016c2e08057002a01640258007002e01045eb8c27192632c40ac823d07d2171c087c1470e310066002807300ee001c984856902210016003801707ee0014984801927b23b4200cc10f0032114444d93e7000e0064087800528b232c40de81e7010651ea0f3c007261218642de85bb041e0834094833f181906f6003801707ee427415b4019800e3272002c00717e60064087801707ee157c90a923b0a2e06f40f3808d08a23cdc00241e7802e001c9668cb1087e01042dc85bd02aa05dc0be8171177e31545eb8109049221b41a98afe800b001400b81e91305001690a8c85000906f6003810f24764b34a148cb0821f005c1fb8007021e3b4434e8bc5037a329ca1484e327b22efa087c1bd03ce043a0f4c3fd134d079e003869d178a0d7c64e8ca7066a005c34b86a303ce152c27183fd177e57045a241e7800e1a745e29429037b51640038cb08223298c09a805b00b2015c00385b91962309c6498c8d0379043e2dc8a74800b001c9728004809b16e42fb869d000e2f1400b8ca7196251b45df4007800e0134087889e809b016c02b86970d4628b4593804c821f))))) (q (q (q (ReplayFast.packedGroup 6 0x23439b80a70b4628644958870808b1b7435c8029099a1b4c1e18317062a20dc1d5938b0e2208441f0825d27c2474c3d19193008a093c11392c30852060c2d1887119b624aa022c5db05361334a758045231600248b94211875600a428390470dba1ae426686d307860c5c18a883727160a443888211041e41bc12f8429084e0c7433491930b020adc2d1888910e1097e18a883707160f948b78d7704564b0c65d953325020a1ca83813284230eac01484cd0da6020c043821107ca2bdca838546842300a428386d3106e1b74113855f0d7213341e183150bb2173c12f87a30421157e36e86b90052133436983c3062e0c5424b896a844f09e411345078dba1ae426686d307860c5c18a883707564e2c30b861f0dea285418e80870a261f9c004822727710c76369860124a2177411590b918410aee004947323e500a615d831d0e22141c2d086b9052228141d5938b0526157c32b86ff1102444c31186970d2600a44ee4697940a195c37f8881222627cc58490af158d1a4e32b876b161242bc5a0462383a246149da84168abf0a4450283ab27161a4a283c3ab052228149c5869c863b157c15d86f507561b74876831d23a219a424b8024863b0a4450290ed0e2216841d5938b0f46464c9dd82110dea1ae436e8697229a1a6c3538025092e194c37f888122260adc438831d215e26fa15bc2b7214a141c311455f8e220aec009855f07564e2c34982908d2f0eac9dd87a304224e2c14887110d2e1a7600986938d26267234bc5a125c20434438831d137e1a5c85742bb8576144234bc81b110e45b215dc3ab27160a4434b83ab27761e8c15d810d2716492418783670e221a740f642bb861e0eac1a3960f05751a769e284b10b3a29c445f83e324dd1a5e36086938052206c44391568d231b0c9ab44c7898e4f545a0468facba1252344c11b187511be2d883fd08de1cb2331c8010fe218ec239867501520bbc939449f8dae127a238c3fd10621fc4935906b08e1198683b93d48cbf044c01c461d8c3a3bb40768cf48c8b1104817463f941e29144aa4633a4920bec3ca8559a5a214ca1bec30d06f9009601285588a4300942904545804a1512310c0251b25060e0128182832700940c94613804a230a305c0251905144601285108b5300945af4417804a105a2cfc0251969160601287ca8acb00949f2453f804a388a275c02509d514ee012913289fb009446444f1804a31da233c02508cd137e0128aec89a7009494744b9804a309224ec025183511a6012856488cb00943c54411804a2e421e7c02518190a1e012915e83cb009460340fb804a300a053c02517d902360128be880ef00945ef4075804a2f52039c02508c901c601284d28073009401c405b804a023202cc11b03d9015e02b8ed301f5015e1e78e5e80ab1d8499a402b81261b7c3688469081e163a014d4090ae2116c58440278e224cb45968027005218e45348ac309222b7a014c013074e482c619853b14360e8c7c2402780262cac59692490c722b7c9ae887710025a4c594402583ca24040f2807300ee159c01284b900b6015c3098eb4804b14fc012802703ca061c2ce4025913e01a401381e50b3a01d4038807300ee029c24e807500e20154182889f004a424429f8013012607941af8073005200ac03b8059050e593445a8567041a104449f91f50b51016625c8ffe80ab227c0388025093a424425c807300b2015403a807705c60f8c1ec80a71a99127644f853f00260ec4013809300e601c403a8077014e13f2013c53f037e009a143c89f0b0222a41d188da804f14fc44f80130b3201cc038807500ee3ce41d3889f0a7e004c385807100e601d42cc80771e7207940158027083e137c388920b004a424418784b9229a3534318861f0972503c278849c83cb0a1c0f2805500ae14fc2cd81ce8a7f14fc45242878a7e22940f282870e26227c0098027004a54bc2cb81952a4e0a4418790f314d624341fa86ff1102444c48493d511d90a1e44f80690016167a0f2c07300e207940df82870c162d34389460b850e227c039807103ca004c049807500ee3ce41d390c92c221c4a143c59f113e01cc03881e5002601dc1d9856919f601cc44f807103ca004c013807500ee3ce497c87e5050d14fe039807103520794305853f035215e484644b980e201dc25c460b80aa015c19b453f80e201dc25c8073113e06a40f2805b00ae182c29f8f2503a623dc305805b00aa015c81a8eb50a32370c0d886208c17182c31991bf00e601dc2b4463383524232305c1a90c7e01c401280bd0352009c30587e50c6518fe038807303c918ce44f805500ae27fc1538199276118be79587011ca118b632b8b968c5718dcb494629a0c21bfa310c05b00ae404475385192039186675d90310a3240fa309c8d7205916a6479854b120115d640586ec8ab304643e3818c8997132c4d545218126306c1e144918736591c9ae43af8746156211ec99d281226620dcd01f1f2e0b147e241b58bce0b7a0d9c6592319063e33080cd0a4101860308aab047a2a5c2488a03031e256400986131102444c0dc90af156e2a741d7938b24da2a920c7c1b31572271c2488a03047a2a5c0da83a9151a16bc52683c7047a2a5c2488a030752453c18b8061138e0d7c13981b512b2063c00181d301323c3c1f182b88923124455c8575110a) (ReplayFast.packedGroup 6 0x1ba085c10d008205cc3e9812d18de06fc0008bcb009e01ac0a0879d01c630bc0378245047e312419c8bfe800331bc087816d000231742d981c305c2494c94c948b18c22ecc28b8c6708720e94985810a821f043c5f292531766000462e85b318c607340888c67087a138c0858c6f0fae1f4c3f0874f19aa041c89091b30a2e0e946304111a4a62ecc63181cd0002317403585b102e211448b392330a62041c630947d024500060008c62821f07246374001800205946334083a94e31aa000c44b022230bc03585d117ca020c0a7800124a62ecc0e690d902de31240ee824501de014c21c810f22b6077c28b874b0a96054c0838cd4821f16d42d98439021d053e01e803b17662dec0b580fd00b500060008c730882044461782470ba22f9412781dc800317445f28111185e2dac124800118320584630814f049e091411f8c4917fe05bc0f58b79191612a4281414f96d616cc01e803f122e07c45d98bff0ba600dc0a7940c849f014c0d480ef00d616d42d9915b0e321dcc3f084210a2e4f145d98227839a382a0f8c03b241e2dea0b0c3eb26724cec0b04001847200020b0d4e10baa07c41f883c88107044461785d117ca020c0438235044e0584639845318320004124c43903bb31841f592e718dd05860d4823501de01ac2db85b10882000460c824f049631245ff8131107a1f6c3bb8771040617ec0ee4001835203bc035800102c22e52000c0510b6e16cc163821f0efe1e0c38c873f0002033a113c08721b104466318c6b090a04420e6c19916f651246354169a35a31820b2d3df0a5a31ba0b0c1cd18dd057e21e810a82ab16dc2d88321040504c62d985b1049211042fa410b8b6a16c4271840280d705845f281591796057c5d9810b02ca31240b38c6700d605545b585b50b6616c49e2813125da145c27084ff18c2539462e416187c231240b4816102b6319c5d98bcb1b1231ba10dc9a325a234ba10ac4cd0a82151c2ad842c84231b3c2884095812a1c4c00ec89d113202544d6801d0422262c22c86590c76086c4a18227133208543fb87fb0f4e1fb488c8825109e19bc33a835f0b4e16ac3768473173a153c2a6828b0465085633584590cb2129c2558419083a26ac36788910bc61eb440c882510ee08544b791ab0d9a26742cc835f125a46ec09d85ab0cfa06bc1b04227935a11b42cd859506be24b42c8899d166e1fdc411838d0b55086e10d89990b361654496899d0d162cdc3fb421b8daa116432c863b043626ac422841d094e1fe43d3910b109e0994160867484371b5422c86590c761b3c3338891103221dc8d5899d099e166449691bb0d164d6435586790fee018484d905104d244f200ed32d0422089c00e85390da211b4258925d1286086c4d5401d844e1b4404a898b042211b4258925d128626ac1af89ad08b2196431d85491686267400e947f043725bc616821b1f2500764b7855d0daa26ac368925d128643640c3897927f60072113d32d131626644d593fb16b9084604a89ad1316265430489a68307565c4a140958e220066108898b0cb218ec23689af09620d7c0c18995134e21fc24f83fd0fd61fc43f983772092209442c80952296169c2d584950aa600620c1c9af134e060c49d86b90b62096c82386170526089c442836f22ad089e49d86d708b2196431d87fb100257bc84484ab092a4dd44bc8943018a0bbc54f93fb2492089c173425b88b219642c3899d00121454af7897883071b5c22c86590c9a175c4ce8515030633844d3421187660ed41d58711071e262c4bc893b00c226bc15084428307116432c87fb1002198c435894281f7180c4b140c98dbe024c0dd81168167137401c408d82fe060a014c4950052213a022c6d910a900a636c845d0add0026148800900522cd41af83ab2776265407d89d903a60be458e402985220324148865704221bfc440911324da0a4432b82110dfe2214418808d00c22d3c31b825b008a00a41d5866904be2894059825d1615097e1d585ba84b700a44ee808d052201840048a71079a2674a128003023e38ea108c029011a0a4400486c715960a4436186c70756084456a825b04bb192c2a2421185221b1c4448cf910364604561408d80524924148888922ea00a4924829122da220c404888510720eac5a789dd159629c4a84923916a2134c5a0402980120eac9dd8211011a0a4432b80130d6e00a4030425b8982195c03087991a462b042728ad2842300241d593bb133a03ee009808da4162db2014c4c10522348c4b7400980120a441fa83ab2716195c0148b4f162633bc37f40298f462bbc148865700120fd41d5938b0b62011437f88850fe220040148a7513d631ecb1d82852af901165a885e70d2100a631b963880130eac9c586b90e221b7401484cd106e1b4c1e18317008a0234045808705fa09649de825b04a61cdc28984290012462c29483e303062864495863e811b011436e86b90052133436983c3062e0c541d5808d030610a48c7855b0aba4a0407d822b0bc1023601480450dba1ae426686d307860c5c41b83ab27161c44046825f0c9a084412e850a84bf023401480450dba1ae426686d307860c5c41b83ab27161c4482387a3042209762d1813284231b4c00482bb0a8641e40a5408d8dba1ae401484cd0da60f0c18a8837041e01141d5938b0e22156c2ae84ed01f6)) (q (ReplayFast.packedGroup 6 0x1842678979016e0ee44cc826706160e0c3e088311072055404b92fa82ab0fdc20691ad20a609ec4c493fb0e0a26920a9c147029e5754006850f23ea477c85591ad04f654cc14e8eb6829f59d40a395d52242024c496800d23ea477c8d6899904f653044c5896f13564fec09d8eb0828f16144ce8147029e26ba0a3c15106f2051c89e85850b1600ac9248211128608f440c8839133225bc4d588931315051e0a3806112764174437856327aa262a0a8c58b135a25e449d82670732420c1b2414f927616144ce81470c8e0bfa0a3c58b135904e604a898482633e347db82c71b7503be07280ee824b1b6c2734123877e1ad2090c3b52c0100ce0098032822f1b7c08b411582c60492088c6e307a9043e4158008821711849b640fd8872191207bc1c723850056042801480a301445d140ef92be25c41cc893281d3257c4a4839512e10396072839b1419039650483a3157d02fe266855b084e45ca04ec3c7077a297a048c0932212156c206875480231bcc008408f828e06f2041c8271fe501c6530834280df2b641cd8abc80db02544c1406b8296054426c81150935019e32d86551501019699680232872423cb13403d87d250e2011c4c9287100467c586f31d4a0d4c7eb400f86260d12000cc6b18c600040118be50202003c62e844b260500060008bcb007a2ecc084806518ce019c16187530b6a16dc0008bcb007a2ecc0848011009e1c5c0078c5d18c6112c9f98b7b012231ac5ca8485096501966318065172a003c62e85cd090a31aa032c5b50b6e00045e5803d17660424008804f00ca2dec04887170ea61cf438a806f18c2318c035806d010621348b48b8d0a2e106c15f8281046a085c60c822b25e200bc5ff8071048230bc0c98c488107318c0d4802317d62f92036c5b50b6e00045e5803d17660424008804f00ca2dec04887170fc603940378c6118c616cc03684230046145ca828be480df003c62e808318c501960078c5d00de003c62e8c63057a00c4631800f0b8a317201ecc63001e31740328c6b090a16342bc8c6e8023003c62e803d176600440078c5d18c600f45d9803b16f6023c63384890b66245c0008bcb0eae28dc63091730a3223ea047c0fd089605dc27f890f00b501be27b8c6a80db16dc2da89de80cf003c62e80011796145c28c816880cb003c62e80118a0a31aa007cc63001e004463380650b6216d421e840108da3812032c01118ce16c42da800f087a100c270815f25d62eca008c00f0b6a16c4631845100ca2f94008840108da5252008cc6308a201945f2817b0202016c11a8011176610fc21b810b18e631843c08613159a1ddc624815517fd01966318065004700040118bca80cb00445d98c63039a11440008bcb00ca31240be91a880cb31ac2da85b1001e019c5bd806508da100421b8c6118c600445d9800117960424738876f07f2050c5ca406581d6318c0008bcb00222ecc084804100ca10dc6308cc5172a0fe423540678552318a032c1cd00022f2c027806b0bd6226c6174011802231cc2d885b5001e10fc03240118b6216d4007801100cb100c2708c84802311540bb85b70b6201b421b8c6318c21194617801117ca042c080878100b62b343bb8bff0406080418d8283051215845bd401180022f2c008802383562e54a698c6e802300445ca80f714a100460bb8465185e11540008bcb004613c41288c4900223062011c5b70b6603f45bd872b18320b1c2bb821e801f01040008bcb0fba1f5c3ec87870e761dbc0748be5001e10d40368067087a10fc21b8c6718c631cc6308023185e01bc5d9806501ee03f45ca8b7b03562e3415f82c7013a3062037c0011796013c2db85b50212089c38a81a90356023c7b68b9480cb00045e585b70b6605dc27882511892088460c4023801e10fc63993d118c5003e0078c6700462ecca518c6a804701043e980e917ca043c0078c670fae1d440008bcb009e01ac2db85b502121c54047884d0a2e01940378071185e008c624819318c5008e0008bcb0046316a032c0e917ca1f4c3a787dd0ef600045e5806501de03ac6178b7b18c607340c9812118920c6c6358155091a02fc5ff407196d6091411c8247047e312460c8c7317fe540c0f589192992322c19580710785043e0008bcb035a316a007c0e917ca1f4c3a780011796003c5d9810909c633540e68c62801f16cc0008bcb0fae1f840918c6100821f4c0748be50ea21cec3ee881f0ef6013c035810f010205d4624813118e604440378241047609145ff8c19185e07ac3a082bf05b6316c5ca81ad1272003c06741238a320702088c5b70b62019407780eb185e2dec7d38915050608045ff410f821e2dec635809928ae318a087d2eb21560c6c0498c6b18de00045e5804f00821f5c2db85b5059a2e54048871501d22f942bc84f309c21f6440687dd0f7201ac2ab800117962dac28b81390b3a0dac3858c4922460f0a074c7dd0f0e042c07484e1021e319c27194ff1765043e631817b0fba1e1c08580e909c216f2085c001179616cc21e843f086e319c6318c7318c205ec08084530c262b3460c8c49046e2ffa074c7d7008200045e5804f0b6e16d40858bb302121c540748b7b012245bc5ca40e982161f4c3a7800117962ecc4078041009e307418d801300d653bc7d88b95179205e4624832117fe0a8c617824501d2) (q (ReplayFast.packedGroup 6 0x2bf40038061076601245b48121232628f41cb80ad1c550126388829115fa2b6c58c86db000e01840488a870cb609a40248a3d1c1a2cfc5b18867165d02463888b1905222bf40038061076604848c98a3d072e56f2047c00700c20244b27835f03a606a41d98711011e0a44924865711124a92047c1a9212e0d7c04d8afd163244d441288230ebe02ac51e864d05ba38348ce8b3f16c610541fe8471201a09bc04740ab872e411204dc35f03a6195c0d481e9254902460d48090800f0c6c0098007012300240c840078636000c009871101220eac14895ff19f6509404d89e113aa276423a89b70c9a001c139888901a611c44428fc881370c6c001835f03a6026c50c8cc11e49026e18d800300260f8c8a4922f07c25254021821320b6392a048c31b0006004c1af87110122074c055809b071e57fc67d942515ca047c725967f1bed026e18d8003017a5094572811f013502f600180bc81570d7c388809103a60c6c001839306160dfc05580bd99f6161c8de83db19ca0e02055d4251e96026e6fb83db1c65024618d801313a2279c1c98123139d00b60048ae8803b02544c04015803a1c4c1ed8015002600740168e832716262c4d7899506de12dc4ce402d802a004c036401d802a018400983db07c6078c2cd9597265a1c4419689430c2e189c048802d01ba02f415c801d030e4eec2c8872e803b04e431c86b1016e1ba4437907b2bb600744ba402d8b36024425886d10e224cb400a806107c20f6c0dd81e1006200b410a812d0b262f0a048c0150026565c4a181bb03c2078c055809b012102ae19686270e22166c1ed81bb07c6061c0218fb103ea292c1a6409b8da20cb4388859b265a565c0dd83e303c600c401782150972163c53e91e30e5d0246368859b265a1b7c0a28091096a065410a822902350246368859b2cea1354425401587c20f6c0dd83e303c2078c0d480150dbe166cacb932d0e220cb4368968d0c2e189c0488215006212d4b3a80dd186612c405e82b91ef203bc0d240918126104c1a386a70a8e21042a0401586360f8428b81bb03a206a4389835f002a165cb2784b101362b6c32b8ac10c760244175409b8e260054b2784b10b2e0c6c1f0851703760f8c0d484e901233f8475a817d202d00560e8801506be0244597866116a902461fa843a80b72c8c56f85c315850056389805b0dba024c1f083db03760784369841306860d1c353801525e202442b481bf2bf1024636984270156178200ac6d3037619a4048860b084e00542a140918412112202dc71307b610ac004871300b60f6c9c586dd03760f8c0f1864d2a62024405e809b0a120ad4104866d017e182a048c64d07b60f8c13882dd01260f848398cd9056609d4104860b012204a428283cf084a1592048d1090812044202dc19307b61c4c9c584cd06360f840dd81e103c607440d480c3037a04741a1834701221a6c02d949502f208d40c08f7914150606800839715ba02b466b8d2b1a320da4671411d87b61c4c0e8938b032606f467d81e3018604740c081a1034e074431d81c11452198450f41c186360f841ed851703760f8c0e881a9015a07041cb8aeb21fe55f20e0cd1f19be345c0be8d0a834328c44638af1159e0684186839704ce30fa0c0c35f03a20f8c0dd83db07c21c4c0c9938b037a0c6c0d484cd0a2e16ac0c0882109f641242a086c122ad06f62cb81bd03822c0c58582f906bd07062cb835f0b562084824912d22ae1a045058869159506f62cb81a706be16ac41288230fe2444c0de8ae3143e36a459241bda1fa11642b88a28834f2c1458686611621064e1ed8713271601b208cc11902e5060675d901f1fce3f140bec35102b6069a0bcc24b25e2423c30580152c4505d6212805a82830dd41b9805a820304040a04173821a0eb412a834682df34046ca82c51b4905b6318827f04fa15920b5c2591a1904d6497813482d3116cac58514829f107c84b852082230acc2cf820e821f4b441714077a0c63d1c1918fce8087010c08880f904e6531ca528077010e082482a8bc9030e453c08786950d4e05a49d1858e80ef044407c8273294a482c97a914e8087044407c82730086482c99394a48087044407c8273294a04440b5817b0132531ca7793bb2416453c0a786870aa21a9c18b807700722f240b491870026149498b80611286317c61093fb00861d3416282c91b2d05ae12b846882d30c3c18a831701f209cca6394ef294a2f24275879521aa13bc302411182ca0444389416597fa56e48a74163a7760dc20b0c3e307b228620afc4df2041055619b892c82a70c7c030414fa0aa53fc086907d1f62531c04c81bf2416294a076c0ed05921e6cad640978afe107a005c93b133a025c0059164809b25e41cc89ac801726740a3814f2c9a054c005804d215634b20a9c99d028e025c0a7964d237e169435c84cf03022854026812d0ace143a026c081053a3e9c026414f812e051c0a9838f0c7a26b40aa865706de053c4d34155936226a44b9897d0d5a0c3439a4153875626bc0c5838f134e054c005815f07ee26b48c183a710ee0fb403041538cae259c4d6814f8c862aca04bc1472baa00340a395d5029e01840a986b902aa025c0c5815e82ab055443b905d135905561fb88311072414c0aa899682bf118c26792fb01020a747cd409782a61ae40a395d5029e) (ReplayFast.packedGroup 6 0x15e40e74179888232e20b4cfff0af24002083ca4926620f9205ac35f000a24b40d681d703a2143432492d119c63acc166940f29b615e46ed846d09c2051c9488283020e02d49468cd482a35a3c4039238828b14741af407780ee30da098d253066d04a69508a0a824743ec43b88010ff618e49ce886b0d0a2682090c09512fd047600a922e81ff094c97a40db810e27ea069c59901b5017e02f8e5d1af206c477940c5812a2c1a020c92d0082000c03480490e1603144e88411083e144407f40c5818a26dc00289e5125a0104001811f26d221bc83d90e7139d031600289e5125a01040018049023e4da443b87fb00d2273c31c920b13a212444e185af0f2a193c06289d50366275a020c00513ca01044f380d3023a57d2020c00513ca24b409089b7254621dc4008041139e00144f2892d024226dc951886f20f60e8c09180612492439c4e84123a4ba1b3c4f1800513ca24b409089b7254621dc418832913c10486496800513ca18e4090925d05f6247413786cf1fee4b444f182b30caa0e3c1d880610d7a4e3a090c9cf138612444e8920b0752453c030932d10660e844f183311f09047e1d1839b05a9047635689e082230a8c61c40eb833206bc0d68ce7295a35ba071c6eb0dda19ec33e8607045a0e0a061c1850a4102fe0499574817b0c6415840ad88ba1074668856c815704341a440a382de04c204dc0271315024633584a4811f3edc6d281af1dd9017e6b281ab066900b60168f2480b70a8c1298c38805b00b4a248f2c805b00b4024c0050e2500b667a85c91e4a00b492e8554805b33d4792802d0b9212c43278bf50c3a0bec38480a2805b00b479284b108f63cb2016cf250c3a038c0169315060900b667a8f250b9218745fa82d909623c942458f2c80333c9469f8d03033a52348004009800a16440a3858e800f12c46a640058e2200144d78019000e00141af893b0bae265400490691331002600287110012001400380191276175c4ca83b5113a226436b835f2c9e57b4ada806112de0dbc49686ab0612262c4d383cb24fa16c431b88851102017c316885f0ff620049fd85f1098a130cb1b894305e621ac0db8863031e075410c88cd08be1c5a00cc007000a1c44141896f005a24b41e5927d110a220486e90590032260cb27864b0b1232441d5898b0df6490434a91d1128500b60168005000e1c44af68008805b00141b7896f05061b5c003856b133257ac441802d2c9e002c0308995097e1d6c4d340418c7a270c16889d6805b001438880098032260a003c02d000e002400282a0805b001471240078e2200144d78009000a001c4ce8005005a0ed44bc8983271626544b7837b0d66269a016c02d19f2206c8c08005131500b6135888120b200144ca8c9113060544b2640078cae0d7c31d800719f205a422d967d1b46017c40d87f3008210fc40a851508e615cc2d392a5100202a434280eb02ce58ec63d82ef048e0984142928720e622ca003c99d000b0d7c02480050122023c004805b0156001c04d8885110e0d54677802d10024dd45a785f1120e195cb1d82830b56076c0ec823321e22c8a055cb0b0b8e2b72003c08f0122012404d8cef0122023c002800700c20ecc01680ab1449026e7e48b6f0ce1023e04880050092023c00380610e22026c4ea80ad136e195c4e780d31f922214440880120b258eca7d82f106b102b670689d901a63f2444287f113c221fc4eb409b812200140248657000e01841d9835f030e026c3268e0d024202fc10380ad157a297c572912920d222145738801002a4dd4b1d85e505de4c345798763045611c457c862724a102b60c380bf0c76195c36b80bd030e02b405fcadd15823e9453240bd958a296413480bd08de2b4a05ec459158502b68838885110241641868fa5070a29b453d826108e1026e0c38091000a012404d8abd0d8e3f2414c888481370d7c0248657000a001c0308187013602441d980ab1416441c44288012c760bbc05690150b0e28848348a2323260054152954907c902b600284b0815702b41cb8d1f29ae3fba04dcadd158235b450b40918e220244003806107660124002809b030e2da409080d50dba02ac2158597002a12c46a681a30dea51a4aa4857d039e0b641f240ab81562b9c1df8ac8815728141af86572bd641a40fe8629110207442a49059082e161c5108ae529f62b1204dc1e924922222048c009000a012432b809b012218ec22d8cef0a2a455c89687f110021a0433f957d2c7621a463d80a905de09848398a0a813701243cb802c8123170456e4005800a001c030964f001259342c580490e222da4048802d15963e9453840918b8e45d4572405b91aa171c4814005800e0184b278009096a192c36e8091092e0ecc25e810d0b3e0f7c04985010d8200140b9966b2c9a162c024865706be016c8ab888122264f54263802d15961b4c42b822f04c20b92048c00700c2593c00480490cd20fd48ab888511022004889805b27aa2d443158b4e80931c445b1871115b6001c03080492c9e0a445aa964d0b162cfc2608afd07661acc872881d012243ac6988a3c81231c441488afd061a1b6c40b881d249e43ac5b3883f150e443417d848319b101263888b1900922b6c5aa845b05222bf436d80910c2228f40908a8704d220fc3e08ce116c502463888659165d01263888b190522)))) (q (q (ReplayFast.packedGroup 6 0x5b40b981b9a97e0acc19689fb0b3205e638585ca82e70d7c1cd83390eba066c082416d86be026c09f839b05de004c0a283b107ca008c1598339020a155496a415d80260ec417783e5017a008c15983390ce60b140ae414587620f9436f923125e21b3c99682b307fe1664ab4414185de3c0416482c51af63b54a1c8a78823f026c09f835f03a20414056c39b015904162d588232232483457940ad83a2049c1af409b80920d7c002809b144224ec0f580ad002214440308013248e041402040ad800a24ec0f58639015a27ba04dc0051276026c020835f03d618e4082883a813700140f58639127627bc04d8759030e02b650884911415026e0f58639107621bc2b189ca81172a1c0d9839114b10016024809b06f2022c1788283015a1b3c0028397075e0852002c37912de001426540ad81360de4045826305e218f4056896f000a262c1dd868f06f902b604d808b072e0ebc04d83790116098c178863d050606dc10a83bb136a0df204dc08b06be026c042811f04c60bc431e898b03c62b7c446801110ee1e3492a81f9025202b4009804082530e9c28889d2823f0bc431e849510a2446408f81f512f2147482e8011132a1444030411f85e218f424a884f0f22214488c91130506597c08f888d036e070c0c392570081047e0ee821f0dd9026e04d81dd075e25e204dc6d104c60bc431e8621015a01040c3801329e2166c04d899d078a26aa056c061015a262c08f8003265902b613182f10c7a12540668851109e44643c8905d015a0b4a08fc63d1316078c5618b2b07461bb48958386815b0f1c0db408b8116297c4a1801103660d7c31e83a30dda21e41aa80ad010a0514536851100260104060c1d3024d02b6008835f0c42004c89a8040811729640d9863d04ce0e644a1935d10de41ec37340859332047c009808b015a549c03480c7010902b653781e10116047c09f818714462c7c89f8b4081170784573839b015a29bc045886f20f645f456440ad83c2047c1af8ae7073623fc47d82bf010a2c7c56480ad168221cc3678b470cba0304045885110de41ec09388b10bda01740ed81d9048e439c9f540ad963e0784573839b27aa206c43c80ac823f047c1af41278c721c6a08fc9db0116041643c8355226903f6008968c818f004492e40c1a2320784056d183168902160f08b4b010a2b9c1cd87bf1591021600981e1015a220488c8084815b2d2c35d924914dd022e0f08085a41a2d1201ac313062212741f5853e806705e407e903680230d7c0088033141608444b781b7074604a443788790ac60d5401a8acb030e44d44e74035acbe2b0a019c69b24ed004604282110d9e1b4434c80330e16448409380110b06339481c4011aa2200449e38357203d0046008822f01162ec4217861880671c2c019808504221b441c483db07ae02b433583d905d249948908034815b021401986d122420f6c10886cf015a010411480c117b102b68908231262a00d605680408067021434d927704221b3c36891d1229a4484b288035018e0f8c1f0922f1f622dfc1a081fd006624b2063c041027608a475380c1878e250a056d017272608a405a4035810a1a6c93b80c121da4eec01a80ad096103068a6827f277613f401c8cc902e6019e10683ac806b1a6c8e8808501c2453413f86d122424eec93b806704221b3c01a90ed015a03040d3810502da10c406391490a1a24b2082c4090a0a2e1c5cf83e1020a0502063c431229208a408f9000815b46fc5b640858d3649dc03382110d9e1b4436081870e1602b400983a724024eec046817f04fe06e40e681990a7e102c2188085088a481c06341b98d361b04367821100ce49dc0c3870b015a004c1d3924918661b440dc83e106ea40e42aa89fa83731b445c393c5002102b6004901f015a47448a689432ca23e5c0dc834f0f7902b61c783a700c20c2435886eb147e2672033c70b03ea08443678227030e004c924802700ce06f405681c2844f1a6c10886d1044e47441ed81df0453074c167422783be04ec0e98227078e06ca113c68d1d4e045c78742118da21a6c93b8a230422089c9518877107220c436786d115922d1c1148a6f249201841948b44845354245a242278da22662108c6d103c107f69dd822b03fa3fcc7db8bd91a5e0a2c50541fd83da07f474f8e891cfe3a54145834f141507f60d88da51b5636cc1458351141507b667381b1198506d60c881ed021a0cfa098c1a9026106860da81a1061a2b4a0daca670cfa0b7c0da8211061a07f20daca67036908860e693a3033102ce2cc8597082d013637080b30a410016002804c80cf0014033406f800a01ba072c00501c900ce002803281df001407740e9800a03a209cc005027100ae002802a843f001419740b7800a02da10cc0051289085e00283dc842b00146ea4213800a1a0a108c00512c9082600294da840f0014a004203800a4e12100c005126d07f60028ad683eb00144d641f1800a2d820f5c005147507a60028b1683c7001459641e1800a2d220efc00513c907760028afa83af00144b841d5800a26320e6c0050b1d070e0028b52838300144d841bf800a296a0dec00516c906de0028ad88367001454241ab800a0ee20d3c0050b25069600289f08347001432841a1800a2bd20ccc0050b21064e00286be831f1a2405741819d363fbc0d88dae82fb) (ReplayFast.packedGroup 6 0xd604c86d10e1e19ac36f8c3b2bae00c42908c1502e900c60098206805f1a9c26c84d5229e55a200fc6d10e1e4cb45fe80210606007c0178035006213540e68a7d2ced00c699686d10e1e2ff4010801f006200bc01a83030c4a185c0288c9f0a8e05c405380e300890146368870f265a56440dc909f219e128c0d3403586021b4436f8055041e024c20783331115007e368870f17fa0c04010866b0c4e4cb436f801f006a01442668541022606349dd92f280a300d499685f70dbe1b44387866b17fa0f7c00f83032b5e008464783010326046c02d83c30a82564497a9253213e433c18d84f91c96488c80090171fc203c4295922900a23e3c5de8f94806b1b7c99686d10e1e19ac5fe83df003e0c04010862500aa064c08d805b078607bc01a86d103261b7c1e192f502ee053a02dc6a709aa453c0cb40558aba156c053403583ca0c0418180a70446461c32f8546803f2ff401083032bae029c01a95b1026e07e417786530c4a185c02280e300aa128c203808d003d015684f90c7229e007a022c4b1034e40e201ac4cd0ab6463c21285210026003a00fc01f040606dc0d981bd03ba06843d7401f811618e486d401d87ae058ca9c40178d4e118c1ec800f00260c4400b8585030a12e401a815d003d005e1ef83d9001e004c189801d0d4e0f640078013062212e4189846307c6160c0229469025e49bc04083d9053a005a022c3d9001e004c1a1891502c100761ec800f0026061c34d83e30af2057c03880ae802f003c0098017096a0f7c2c2803105f64f0417e800f00260f8c6df9469041205f416d8169202e3f84072805706a206746734017aa4e482c187816b0609003e1f1804900b6061c9dd808d02fe00c4074800f0332073400480730a7e1344205830324ee13ac0ae86950cce128c1568017278a0882007c05b02fe02349dd801d00e6003c081931502ba1a9c3b6400f80b64eec0bf801d00e6023401880490022007c1f7840b083e066c030800f00aa453407f8182801f0204a3083df001d007eb308f9a803b016c0bf808d0092061c0d48139096200747ff9039003e0afc17d952701aa4a44030839f052d007e09084b11936405409c86391286199400f80c5008a0b2c825401f92864054018801127761444030810b025a02040ff80dd003d042e7ff8e4917860c8c9f08f5e81d3016c0468049030e166cacb832d09ae575c312815d207206640e680090216029a02dc06d0092002c2cd83df2b2e575c196814701d2003c02d952d14f903a61f180490016166cacb926f028e51a44bc94f113560cb4312861707be575c4a186d1039a15ec07b81490ad253b490a80c301c6018402d93fb274a451c074414992f2002c29e90cf2766427c80b9001077624f4074414780160f8c2cd959724de052419695d729e21b44b3a84cd038e051c053855b081a042c29e92ff2ad2128a0e3c5f71cd506e681c853d0206427a085c4cd084a042a0cdc17f284a04bca93920b20f1003e0078061233e01da0c1c3df00ed05ce61a94f7063e0a9a007c3df0686003c1a2920513a6057e350847d062251a41f181730f7625dc059815e82e704bc044831128d20f8c0b9815f0092166c00591591a9905ce097808107c60a7c098804082db093408981c90d3607cc0ff8987236647ca0b2c523051e1c120aeca4f22b1054600a800a827f027c09f92d102b6054450c415b813e0434166818d018e03820a7d0bb029d054600185790b5104fe0e381cb265a0f94937945505f60d0409f857d05b240040a2c48b096104460e38110828306a48ce8336827f282c31e8085036e2b2c4148ac2818713543709313080a05c42b491870185048e6f0819f1d3d047e0ad81571c51044604f914481c711346cf40d9894e106429c40ada2264464b3690ee81374384071400b8016266204ad22d02220d0a005c00b135e07d415086c51f92220488c920d134d002e4b78979013624b4005894304d2262c06682948017026c0c8856b013624b40fa835f02a202544c1899508fe002a04dc98b03ea0d7c28e809b00da59d44ca409b933a07d404d86ad134d026e31c939f0246060c4cc407b8086025404d83a905de09cc02189830f62047c4ce818701b20104223864f0b724bc4056806103ea1ac44a1896f078e0ea413987b103ea01ec4d784ef28921c3480b411f815a018402181f50d62250c091898a815b482c04d408ba41a43ec3578b38808702b4020808b023e0f1c082809b05de0ea4905835f0006010c38f411f820a022c056804101360bbc0db83a924160d7c001806103a6010c1d08140820b047c1af80ad0082074c04581050c7211dc020411f83ba02b402081b701160d7c3b381e2811706cc056804101360bbc08f83a90116482c1af800300c205940e99247074233f208fc04114b206cc52f839b1a225912056c09b05de004c08f81b30c7202b49058a5f027e0514534935d10ee2004ab685e52ac611e209fca5914be06cc5438b690d8e19da056c013241606cc0568a5e823f026c024813f023e07740f181b706be0eec0ae81d1002a198400681c30b32407480b860f042505761778013076204fc1f2814506ea05740b6802305660ce4339416d827e004c04982ef02da0ce4392875d0ce651240cd905e82db1b7c0dc411f8092026c09f86df0026024c17783b1023e0f941ba814502ba)) (q (ReplayFast.packedGroup 6 0x233c503400f80120034016802f2b2e166c36887b70dbe000c04980312cd6172c25a811b0072027c996870f003e408430b85270786013c00780af09fe1284003400f800630cc4bc89431276003c05e839903e9013e0048003001a1b443db86df08fa02bc16b901e80630034016859b0da2373a017c6d1226e13542338002805b0034004802d017e000a016c009032100761d48003803a0f6c0288003003a0f8c01680b7006200bc5bf94ef0a6500c600e803106e22fe4121811d2ba500be00e905500a200bc041901f2892405a017c02d00a200741f083e320aa00c4020802f024607b475d94491d6900be02081b1023e35746d28dab033e0c7c08483511b9a07b48548bc901f2421c3d9817b1b821d1c08a8dca805b0074018804122de00b47f98e9f036236ca016c5d1003b00b401880510082016401780b70402074c00e82fb212a0864b258216803b01440188041005a016401780490402074c99680b7003e0f9485293911dda013c10c801d0be6017c0cf821a80bf0104162807925a21902027c049006201440168059005e02dc2ac891c805f0104017968125a2043450c404b853a4362016c05900be012c028813d00b2017c02581ab050601440188041005a013c0d783c11ab9013e1ec808f19ea361402783d70649013e12280ed08da12c4681402d80b200c402080f703220144025805f0356079c02487b701c200b423f80ea805b18bc02081e71cd2055c01683d91dda225c1eb8061064a3cc430d8441009d0186aad804880bf0164018810d284a5a04855808101124f2c0c88051008246fc25d835f03a6281c80b404b806206ac15592d104861eec054828300820f5c02f81410082086c153848f0642281c0d7804b1add01660018050809f013c6bf405183ea01444bc8061061600c402086b1072a016431c8979026a200a02cc06112f200c402088f1128656ec0054051832200c6009800b006201840d5897900920e3c18580712bb243ac43d936903e900c60188013001e0144009815107ca0abc8004051802625e4030800b0b36165c028898f01f60752028c15112f20c2c0d4805903820f941b1812b03ae0efc363805106ba0d6cafe8f011f46056411c879e80b301644cf845d244a491202cc51f0c0625a202ac00503d5011e178839714bd0116675810f24e500860048048802300144f740098022011c00480211286011407e835f00c2270c0d983a10181011637180690006024c04b80588013015492480c70012062c03587ef008901ae07a80d2808b492402a804700124744add961b018e15e400181548013031c9248003008e24b4022805523a20c5c34a82790cd6002494887ef01220bb419b806b2a6605b202ac0c72492000c335804707b20f6c1eb83a9012201fc03093c32172534c02a800902224a4480a80b5021a30c202ac0c729a60184add85790312034c80a8081029a04b405a8c30808f011c06380550396024202ac3d907be022a023c055074e011a02ac0210c09011e9dd802100221b8c3028129061e482c02a833d04190096a9b90388043011c1ec83df0116010402383d907c60f7c045809b057e42540108189277601d40c5803909b60574012932d00221c3c313914d01fe01dc2fb908b06be074c80b81f7078e519203bc5f700c202349fd925301763d8a012c04707b24eec01080750312062c01c84db02ba0f7c04582bf212a026c0018579125a40546e283c7019a258a010c04707b20f7c045809b27760f8c15f8011212a43b4053827324ee03fc01280992a2600840cc870f000624b403b8060814f011c1ec83df01160afc84a809b27760f8c83c8f1725d242aca7180a703fe052cab1808d00062862053c04707b20f7c04582bf212a026c9dd83e300220c5c089914d0c4e07fc38785df0006023649693fb011901de09880768137004407e80970369023629781c48117003c009805503362e1a03ec0ad21c501ee80b82c91b8d011e15f807b008d01e603e81ad035e0b146b04047857e022c0d4804700f20384471407983520afc1ed83e1252e06a491782bf277608ac05e808d00f2026c5c380608137415402a94fe80f30c6c18f905500f102367ce8e8103623662023c08b057e174402381a901c2023a023c70d011606a437180110a6e107c89090d902261654023829d25c23ef41e481990c9e000c004408b811601040468639002601849ac8877100212544c5408b83be022c046c30f030e0afc1d380fd00aa4eec1b381cd039613ba045c01303e901e63ae807880a30efc02840738b2a0872038d597006a0ec4302405b88ba0e6c04d857080ab004428840518f521eac82c888310fa18349d74035802a00d2022c3a90c6500d62cd801e805f3c1c6d981af1fe5007e368870f0c4e185c99686df003e00bc01a8539089e433c02290c9229a04cc81c40458dbe1b4438786170c4e00d42668541022602640c695692cea2e9451c93710c2a0cec1f24035899a01542ae83e5056a0cec98f402f806a48547b49039006a007c36891e3005e1c3c3358625265a073402280512bae073c2b480c30536004c00783e480a3090c84b8d70808b007c0e68035294648ec36891e30e1e189c0c390c90312459ca75804102e6018201ac01f0da200bc38786270a825644089844f200240e4a3481a7039a392c05c8035030e43248ee81531fc1) (q (ReplayFast.packedGroup 6 0x1ca008c1a92292312c8b78180801f010c3ca821e800f0124008800f000e00248ce40118092003c2cc8000801f00840018093000e012400780190026512400d932d09620a7498a848b13f608c401586d10d4e0044146918f0bd2013cb438107003900464fd80352892018c00b92eb002205bc02186e4803b037c33980a50a3611e200dc0410092003c00c80130096016200cc00324ba1b4400c80412242016200cd25d0d9e1b4434d81cf13f64f140438375068e0f649494013801e01241af8003000e004c7f0801907b24cb480b8fbf00f6006c52c834f1f2620cc118802b01b5006e020809d14b1006600c804103a63c9200cd0010006073c1f28019278a02540114019806a087a009c00f0092000c1eb837507be405c7df900100f6011c52f839b037e06941de801f13f60102007c049000e03dc007801300361554014932d24de124c00c801c80470fcc29a401da02e3efc7478a0b05e2296200dc013000e012400780f70dbe000c92e869b0da21b3c00d801d00460d1c1f2813f021a014c44a84b109160b62011c0070092003c009925d0d9e006c00e866b00060dcc1ef82e504ee083434d8003000e0d2c0188835021a0edc28285f7146612c410f85be803b1a6c00182db211e0f941a58031021a0edc25880188037012400d80270cb206a492e86d1001a1b3c34c869b0cd60afc0098007001e03dc36f86fd00060c6c1c783d707b20074050908f0692043444a9021079218d40118037044a10cc0a280d11f7e405c7ee8fe1048a3ab401680250bca17fc337843510a21c9c9e793eb20b21f4487383d0804b00b40198024805b00fc01d8cfe804b09148684023845e1d242c281a2803b03dc06882bf00060c6c1728277003a3efc80b8fe11d1e0f4c92d90a8803b027c001814309624c54242853b041a02aa00dc04924ba1b4400686cf0d321a6c0098007001e03dc001831b06be01041b8968102b6074c5cf801b112e3bb401c814313fa00741eb832506920914847805714160bdca3784351c02017a00ec11900cd004e0038049001e03dc04f8003003a004c0208191212e0dc40ad802f009a167c01c86cf278e01148bc4013803a4cb400984c905f65862009c01d0aaa49bc80082b307ca20b41f9400f8dbe5204a568023090600f2003c007001e0144a4094ad0c9e012400e8064801f00840348025001e02cc00380130126012436f8178801f003c0244007805a001c0348051804a40e402481cf053a52bcaf28000805b001c0349677000e01a4010805d0195001e01280af021a01240048007005a072c02d402d800e0094024800f015e004c049802d039e4cb481c8055278a34d497f8538805b3534012801301260124004870b0e1a13d432780af021a003c0598195096a1ffc2cd94d9053a4c5424392eb041a43e41a283df21720d9ca7c91a31dde13bc23c402580822f4c012802d015e043492980490012003c001820b03225a0404980d71a9a1c34385857f053a12c41e192eb064e43e2016c069004a01040248009019604349299681005900960288069003a0092028cbd325a2010402480090f76090c028870b01ad017e7898485096101760868c2300b70edc02a4059828200b202ad2eb053a40e2029cf7901dd01460018093031d013e3db8048807306a4286802983224b44b40810d090215e4681400b9f86407475c8fe51a6e3942002c0490012002c0028595000100160248001009200244bc800b0da249744a1826900da07d400280930932018c18382d7070a1c8c10240058042000a000c009032200040148b51164600140428d8302c900160149597000a00d45124029800200a401c9597000a013c01a8a1a809f18e45c7804f0a920d7c31c80ad2c91013e22e959714ce166c31c835f015a013c3fb80d91675013e22e85170c7202b43fb882310a201f425380e70b4e55b402984190872059c2f7853911de4a1a01cc0290012021431c803900150006a788085005218e4004804f0016087c376886f0ac6502400494f1001600a41af8639009e087c376887906aa21dc40087fb0f1a06a4996806900022ba45128903120e2c8c00282670cb2049c24a956d057e443ca79857505ea17942fe845f21021cfc20c80cf0959013ea788085005218e4004800b00722ba4591839b0cb2017402a8104807300e49cf805b06d900e656f8b290d5a0e72014c1c30072014402781e30012077402a81b304d207d40f880430b6218dc01440558d9e49740e5891c80a300240ee81eb0072070c0f1845d0cb2013ca78808503ea02c4a04404f83c6070c1af845d00a2010201cc03903861b7c1af804f00820154335805907ce115c0284059838606f4101800903ba07ac31e81e308ba55b42d6884e80ab06cc00481dd037a080c8a381b680a3216c0fa404f809e18dc0f8404f8386078c0de800903ba013c0d9866b2b2e12bc042404f88ba06f42d98125109e080cab64039838607a401c804103c6013c0de85f9010a565c02a8035803a00d2027c0390082078c0f481c30d9e199ca788085112220648d5403983d2070c02780390379013e0f481c3001207741af86550b6618ec22d90af124620643f8880118f653ccabe963b0cde09a413685ef270500e600481dd0d9e199c0f188911032499a018c69b240a55241a5402f85f64252016c02d134500761d8801c805b) (ReplayFast.packedGroup 3 0x2800707b6012400480030126001c00081bb022d00060248001001e16640038013010a0034004835f00060f8400596750962400475a90171fc20d44037400b8b320f8c99681a9063645bca7f83470686002c34d908f0a9621cc0518a6c801f012400080090006024c36f800707c2003c3538699099e0fec1a3400f800e012400483e300060f84008869b0e160d1c07981012002003c7df4011800e01240008013010a002402083e3245e452400180930dbe0f0c0088c4b00de04ec2748f791d6a003c4c3909304f5004e00480030da2165426a80c92582151c00a81fb0ab6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36337 : (runProg 6 (evenMask 217) (s36337,get4 s36337 0) p36337).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H3_R1.H1 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z143 := (m.upC 3 0 [2, 1] (by decide))
  have Z144 := (m.upC 3 0 [2, 7] (by decide))
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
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
  have Z181 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z187 := (m.upC 4 0 [6, 0, 20] (by decide))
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
  have Z243 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z289 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z290 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z296 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z310 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z329 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z330 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z332 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z345 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z346 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z351 := (m.upC 7 0 [3, 15, 23] (by decide))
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
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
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
  have Z599 := (m.sepC 12 (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z640 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z648 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z711 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z727 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z731 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z732 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z735 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z738 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z744 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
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
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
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
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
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
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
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
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1152 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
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
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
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
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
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
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1417 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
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
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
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
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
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
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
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
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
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
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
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
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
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
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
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
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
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
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2822 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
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
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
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
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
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
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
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
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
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
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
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
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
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
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3974 := (m.poolC true [13, 14] [1] 1 0 (by decide))
  have Z3986 := (m.poolC true [13, 25] [1] 1 0 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z4010 := (m.poolC true [13, 41] [1] 1 0 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4028 := (m.poolC true [13, 49] [2] 0 1 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4037 := (m.poolC true [13, 59] [1] 0 0 (by decide))
  have Z4038 := (m.poolC true [13, 59] [1] 1 0 (by decide))
  have Z4039 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4040 := (m.poolC true [13, 59] [2] 0 1 (by decide))
  have Z4042 := (m.poolC true [13, 61] [1] 1 0 (by decide))
  have Z4110 := (m.poolC true [14, 59] [1] 1 0 (by decide))
  have Z4112 := (m.poolC true [14, 59] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4136 := (m.poolC true [21, 28] [2] 0 1 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4146 := (m.poolC true [21, 38] [1] 1 0 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4179 := (m.poolC true [21, 59] [2] 0 0 (by decide))
  have Z4180 := (m.poolC true [21, 59] [2] 0 1 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4184 := (m.poolC true [21, 61] [2] 0 1 (by decide))
  have Z4193 := (m.poolC true [22, 26] [1] 0 0 (by decide))
  have Z4241 := (m.poolC true [22, 59] [1] 0 0 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4243 := (m.poolC true [22, 59] [2] 0 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4304 := (m.poolC true [25, 59] [2] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4409 := (m.poolC true [28, 59] [1] 0 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4501 := (m.poolC true [37, 59] [1] 0 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4503 := (m.poolC true [37, 59] [2] 0 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4527 := (m.poolC true [38, 47] [2] 0 0 (by decide))
  have Z4541 := (m.poolC true [38, 59] [1] 0 0 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4543 := (m.poolC true [38, 59] [2] 0 0 (by decide))
  have Z4544 := (m.poolC true [38, 59] [2] 0 1 (by decide))
  have Z4577 := (m.poolC true [41, 59] [1] 0 0 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4580 := (m.poolC true [41, 59] [2] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4609 := (m.poolC true [42, 59] [1] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4611 := (m.poolC true [42, 59] [2] 0 0 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4637 := (m.poolC true [44, 59] [1] 0 0 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4639 := (m.poolC true [44, 59] [2] 0 0 (by decide))
  have Z4640 := (m.poolC true [44, 59] [2] 0 1 (by decide))
  have Z4661 := (m.poolC true [47, 59] [1] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 59] [1] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [2] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4697 := (m.poolC true [50, 59] [1] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4699 := (m.poolC true [50, 59] [2] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4736 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [13, 38, 49] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [22, 25, 50] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [38, 44, 49] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [38, 49, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [38, 50, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5914 := (m.poolC false [29] [48, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5989 := (m.poolC false [5, 29] [48] 0 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6077 := (m.poolC false [6, 39] [48] 0 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6309 := (m.poolC false [15, 29] [48] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6361 := (m.poolC false [17, 29] [48] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6377 := (m.poolC false [17, 39] [48] 0 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6379 := (m.poolC false [17, 39] [60] 0 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6425 := (m.poolC false [18, 39] [48] 0 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 29] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6469 := (m.poolC false [23, 39] [48] 0 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6471 := (m.poolC false [23, 39] [60] 0 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 45] [60] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6522 := (m.poolC false [27, 46] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6537 := (m.poolC false [29, 33] [48] 0 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6541 := (m.poolC false [29, 34] [48] 0 0 (by decide))
  have Z6545 := (m.poolC false [29, 39] [48] 0 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6557 := (m.poolC false [29, 46] [48] 0 0 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6561 := (m.poolC false [29, 51] [48] 0 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 45] [48] 1 0 (by decide))
  have Z6590 := (m.poolC false [30, 46] [48] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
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
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6657 := (m.poolC false [39, 45] [48] 0 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6660 := (m.poolC false [39, 45] [60] 0 1 (by decide))
  have Z6661 := (m.poolC false [39, 46] [48] 0 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6689 := (m.poolC false [45, 46] [48] 0 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [5, 10, 29] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [6, 18, 46] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [6, 30, 51] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 29] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 29, 33] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 29, 51] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 45] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 29, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 45, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  intro h40 h46 h47 h56 h60 h64 h77 h78 h91 h95 h96 h103 h112 h114 h124 h128
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u77 := posOk (f:=f) (i:=77) ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mpr h77)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u13 := (R u77 Z599 77)
  have u32 := (R u96 Z1606 96)
  have u53 := Z2719
  have u117 := Z2720
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s36337 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3710,(R (R Z7756 u40 40) u47 47),(R u1 Z4 1)⟩,⟨Z887,Z5083,Z887,Z887⟩,⟨Z1735,Z6362,Z1735,Z1735⟩,⟨(R (R (R Z2718 u114 114) u120 120) u124 124),Z7085,(R (R (R Z2718 u114 114) u120 120) u124 124),(R (R (R Z2718 u114 114) u120 120) u124 124)⟩⟩,⟨⟨(R u68 Z168 68),Z3882,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1070,Z5305,Z1070,Z1070⟩,⟨Z1957,(R Z6594 u95 95),Z1957,Z1957⟩,⟨(R u57 Z2921 57),Z7227,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u68 Z378 68),(R (R Z4612 u60 60) u124 124),(R u68 Z378 68),(R u68 Z378 68)⟩,⟨(R u96 Z1219 96),(R Z5655 u103 103),(R u96 Z1219 96),(R u96 Z1219 96)⟩,⟨Z2178,Z6801,Z2178,Z2178⟩,⟨(R Z3233 u64 64),(R Z7444 u95 95),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u77 Z638 77),(R Z4841 u78 78),(R u77 Z638 77),(R u77 Z638 77)⟩,⟨(R Z1471 u13 13),Z6002,(R Z1471 u13 13),(R Z1471 u13 13)⟩,⟨(R u77 Z2336 77),Z6941,(R u77 Z2336 77),(R u77 Z2336 77)⟩,⟨Z3500,(R Z7591 u40 40),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z3758,(R (R Z7794 u47 47) u95 95),(R u65 Z22 65)⟩,⟨Z941,(R (R Z5154 u60 60) u124 124),Z941,Z941⟩,⟨Z1789,(R Z6425 u40 40),Z1789,Z1789⟩,⟨(R u117 Z2742 117),Z7118,(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R u65 Z213 65),(R Z4042 u78 78),(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1113,(R (R (R Z5370 u60 60) u103 103) u124 124),Z1113,Z1113⟩,⟨Z1975,(R (R Z6661 u40 40) u47 47),Z1975,Z1975⟩,⟨(R u121 Z2941 121),Z7255,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z461,Z4708,Z461,Z461⟩,⟨Z1302,(R (R Z5726 u103 103) u114 114),Z1302,Z1302⟩,⟨(R Z2215 u47 47),(R Z6842 u40 40),(R Z2215 u47 47),(R Z2215 u47 47)⟩,⟨Z3337,(R Z7474 u40 40),Z3337,Z3337⟩⟩,⟨⟨(R (R Z674 u13 13) u46 46),(R (R (R (R Z4886 u60 60) u78 78) u112 112) u124 124),(R (R Z674 u13 13) u46 46),(R (R Z674 u13 13) u46 46)⟩,⟨Z1519,Z6082,Z1519,Z1519⟩,⟨(R Z2450 u112 112),Z6977,(R Z2450 u112 112),(R Z2450 u112 112)⟩,⟨Z3550,Z7641,Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3799,(R (R Z7849 u46 46) u47 47),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u4 Z984 4),(R Z5193 u91 91),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u4 Z1838 4),(R Z6478 u46 46),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u53 Z2759 53),Z7150,(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R Z279 u78 78),(R (R Z4243 u60 60) u124 124),(R Z279 u78 78),(R Z279 u78 78)⟩,⟨Z1130,(R (R (R Z5451 u60 60) u91 91) u124 124),Z1130,Z1130⟩,⟨(R u57 Z2089 57),(R Z6727 u46 46),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z2999,Z7399,Z2999,Z2999⟩⟩,⟨⟨Z517,(R (R Z4769 u78 78) u91 91),Z517,Z517⟩,⟨Z1334,(R (R Z5793 u60 60) u124 124),Z1334,Z1334⟩,⟨Z2238,(R Z6872 u40 40),Z2238,Z2238⟩,⟨Z3386,Z7510,Z3386,Z3386⟩⟩,⟨⟨Z736,Z4929,Z736,Z736⟩,⟨Z1567,Z6162,Z1567,Z1567⟩,⟨Z2582,(R Z7013 u47 47),Z2582,Z2582⟩,⟨Z3594,(R Z7676 u40 40),Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3837,(R u4 Z145 4),(R u4 Z145 4)⟩,⟨Z1023,Z5233,Z1023,Z1023⟩,⟨(R u117 Z1903 117),Z6541,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u53 Z2820 53),Z7195,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R Z333 u103 103),(R (R Z4503 u60 60) u124 124),(R Z333 u103 103),(R Z333 u103 103)⟩,⟨Z1174,(R Z5540 u103 103),Z1174,Z1174⟩,⟨Z2136,(R Z6755 u95 95),Z2136,Z2136⟩,⟨(R u121 (R u117 Z3148 117) 121),Z7423,(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨(R u4 Z560 4),(R (R Z4801 u78 78) u91 91),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1367,(R (R (R Z5860 u60 60) u114 114) u124 124),Z1367,Z1367⟩,⟨(R Z2290 u112 112),Z6904,(R Z2290 u112 112),(R Z2290 u112 112)⟩,⟨Z3456,(R (R Z7554 u40 40) u47 47),Z3456,Z3456⟩⟩,⟨⟨(R u96 Z790 96),(R (R (R Z5044 u60 60) u114 114) u124 124),(R u96 Z790 96),(R u96 Z790 96)⟩,⟨(R u128 (R u96 Z1651 96) 128),Z6302,(R u128 (R u96 Z1651 96) 128),(R u128 (R u96 Z1651 96) 128)⟩,⟨Z2663,(R Z7050 u47 47),Z2663,Z2663⟩,⟨Z3642,(R (R Z7720 u40 40) u47 47),Z3642,Z3642⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3719,(R Z7766 u47 47),(R u1 Z9 1)⟩,⟨Z901,(R Z5088 u91 91),Z901,Z901⟩,⟨Z1740,(R Z6378 u40 40),Z1740,Z1740⟩,⟨(R u53 Z2726 53),(R Z7091 u46 46),(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨(R u68 Z172 68),Z3886,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1088,Z5312,Z1088,Z1088⟩,⟨Z1963,(R Z6614 u46 46),Z1963,Z1963⟩,⟨(R u57 Z2928 57),(R Z7235 u47 47),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4640 u60 60) u124 124),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u57 Z1239 57),(R (R Z5677 u60 60) u124 124),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2182,(R Z6814 u46 46),Z2182,Z2182⟩,⟨(R u128 Z3242 128),Z7451,(R u128 Z3242 128),(R u128 Z3242 128)⟩⟩,⟨⟨(R u77 Z644 77),(R (R (R Z4853 u78 78) u103 103) u114 114),(R u77 Z644 77),(R u77 Z644 77)⟩,⟨(R u77 Z1481 77),(R Z6018 u47 47),(R u77 Z1481 77),(R u77 Z1481 77)⟩,⟨Z2382,(R Z6953 u40 40),Z2382,Z2382⟩,⟨Z3527,(R (R Z7599 u40 40) u95 95),Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3763,(R (R Z7812 u46 46) u47 47),(R u65 Z26 65)⟩,⟨Z956,Z5171,Z956,Z956⟩,⟨Z1805,(R Z6438 u47 47),Z1805,Z1805⟩,⟨(R u117 Z2747 117),(R Z7125 u47 47),(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨Z228,Z4136,Z228,Z228⟩,⟨Z1118,(R (R Z5387 u60 60) u124 124),Z1118,Z1118⟩,⟨(R Z2000 u40 40),(R Z6678 u47 47),(R Z2000 u40 40),(R Z2000 u40 40)⟩,⟨(R u121 Z2945 121),(R Z7263 u95 95),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z476,Z4730,Z476,Z476⟩,⟨Z1313,(R (R (R (R Z5740 u60 60) u103 103) u114 114) u124 124),Z1313,Z1313⟩,⟨Z2220,Z6846,Z2220,Z2220⟩,⟨Z3353,(R Z7479 u46 46),Z3353,Z3353⟩⟩,⟨⟨Z705,(R (R Z4893 u78 78) u114 114),Z705,Z705⟩,⟨(R u96 Z1528 96),Z6102,(R u96 Z1528 96),(R u96 Z1528 96)⟩,⟨(R (R (R Z2477 u46 46) u47 47) u64 64),(R Z6983 u95 95),(R (R (R Z2477 u46 46) u47 47) u64 64),(R (R (R Z2477 u46 46) u47 47) u64 64)⟩,⟨Z3574,(R Z7646 u40 40),Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3808,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u4 Z990 4),Z5200,(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u68 Z1854 68),Z6493,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u53 Z2763 53),(R (R Z7159 u40 40) u46 46),(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨Z290,(R (R Z4302 u60 60) u124 124),Z290,Z290⟩,⟨Z1137,(R (R (R Z5478 u60 60) u91 91) u124 124),Z1137,Z1137⟩,⟨(R u57 Z2097 57),Z6735,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u57 Z3013 57),(R Z7405 u40 40),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨Z532,(R (R Z4784 u78 78) u91 91),Z532,Z532⟩,⟨Z1338,(R (R Z5814 u60 60) u124 124),Z1338,Z1338⟩,⟨Z2242,(R Z6879 u46 46),Z2242,Z2242⟩,⟨Z3415,Z7520,Z3415,Z3415⟩⟩,⟨⟨(R u77 Z744 77),Z4950,(R u77 Z744 77),(R u77 Z744 77)⟩,⟨Z1571,Z6190,Z1571,Z1571⟩,⟨Z2634,(R Z7025 u40 40),Z2634,Z2634⟩,⟨Z3602,(R Z7685 u47 47),Z3602,Z3602⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3861,(R u4 Z155 4),(R u4 Z155 4)⟩,⟨(R u53 Z1038 53),(R (R (R Z5265 u60 60) u103 103) u124 124),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u117 Z1917 117),Z6550,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u117 Z2845 117),(R Z7199 u47 47),(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R u4 Z340 4),(R (R (R Z4542 u60 60) u103 103) u124 124),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R Z1179 u95 95),(R (R Z5563 u60 60) u124 124),(R Z1179 u95 95),(R Z1179 u95 95)⟩,⟨(R Z2161 u46 46),Z6780,(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R Z3180 u64 64),Z7429,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R u4 Z566 4),(R (R Z4805 u78 78) u91 91),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R Z1415 u32 32),(R (R Z5872 u60 60) u124 124),(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨(R (R Z2294 u112 112) u124 124),Z6910,(R (R Z2294 u112 112) u124 124),(R (R Z2294 u112 112) u124 124)⟩,⟨Z3465,(R Z7564 u47 47),Z3465,Z3465⟩⟩,⟨⟨(R u1 Z814 1),Z5057,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u1 Z1663 1),(R Z6314 u95 95),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2669,Z7070,Z2669,Z2669⟩,⟨Z3651,(R Z7728 u46 46),Z3651,Z3651⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3732,(R (R Z7779 u47 47) u95 95),(R u1 Z13 1)⟩,⟨(R Z915 u114 114),(R (R Z5112 u60 60) u124 124),(R Z915 u114 114),(R Z915 u114 114)⟩,⟨(R Z1761 u114 114),(R Z6390 u47 47),(R Z1761 u114 114),(R Z1761 u114 114)⟩,⟨(R u53 Z2732 53),(R Z7098 u95 95),(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R u1 Z176 1),(R Z4010 u78 78),(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1099,Z5330,Z1099,Z1099⟩,⟨Z1967,Z6634,Z1967,Z1967⟩,⟨(R u121 Z2932 121),Z7243,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u65 Z422 65),(R (R (R Z4664 u60 60) u112 112) u124 124),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u121 Z1270 121),(R Z5692 u112 112),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2186,Z6824,Z2186,Z2186⟩,⟨(R u128 (R u96 Z3294 96) 128),(R Z7459 u95 95),(R u128 (R u96 Z3294 96) 128),(R u128 (R u96 Z3294 96) 128)⟩⟩,⟨⟨(R (R u77 Z648 77) u78 78),(R (R Z4862 u78 78) u114 114),(R (R u77 Z648 77) u78 78),(R (R u77 Z648 77) u78 78)⟩,⟨Z1505,Z6050,Z1505,Z1505⟩,⟨(R (R Z2398 u78 78) u112 112),(R Z6965 u40 40),(R (R Z2398 u78 78) u112 112),(R (R Z2398 u78 78) u112 112)⟩,⟨Z3536,(R (R Z7619 u40 40) u46 46),Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3780,(R (R Z7827 u46 46) u47 47),(R u65 Z30 65)⟩,⟨(R Z968 u91 91),(R Z5177 u112 112),(R Z968 u91 91),(R Z968 u91 91)⟩,⟨(R Z1816 u103 103),Z6454,(R Z1816 u103 103),(R Z1816 u103 103)⟩,⟨(R u117 Z2751 117),(R Z7133 u46 46),(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨Z250,(R (R Z4178 u60 60) u124 124),Z250,Z250⟩,⟨Z1122,(R (R (R Z5405 u60 60) u114 114) u124 124),Z1122,Z1122⟩,⟨(R (R (R Z2077 u103 103) u112 112) u120 120),(R Z6694 u46 46),(R (R (R Z2077 u103 103) u112 112) u120 120),(R (R (R Z2077 u103 103) u112 112) u120 120)⟩,⟨(R u57 Z2953 57),Z7276,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z490,(R Z4752 u78 78),Z490,Z490⟩,⟨Z1320,(R (R Z5758 u60 60) u124 124),Z1320,Z1320⟩,⟨Z2224,(R Z6854 u95 95),Z2224,Z2224⟩,⟨Z3372,(R Z7486 u47 47),Z3372,Z3372⟩⟩,⟨⟨Z722,(R Z4903 u78 78),Z722,Z722⟩,⟨(R u96 Z1537 96),Z6126,(R u96 Z1537 96),(R u96 Z1537 96)⟩,⟨(R u57 (R u53 Z2512 53) 57),(R Z6997 u46 46),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3581,Z7650,Z3581,Z3581⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3827,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u68 Z1006 68),Z5207,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u68 Z1862 68),(R Z6510 u40 40),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R (R Z2805 u114 114) u120 120),(R Z7164 u47 47),(R (R Z2805 u114 114) u120 120),(R (R Z2805 u114 114) u120 120)⟩⟩,⟨⟨Z303,(R Z4362 u91 91),Z303,Z303⟩,⟨Z1152,(R (R Z5494 u91 91) u114 114),Z1152,Z1152⟩,⟨(R u121 Z2117 121),(R Z6739 u95 95),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u121 Z3037 121),Z7411,(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R Z544 u91 91),(R Z4791 u78 78),(R Z544 u91 91),(R Z544 u91 91)⟩,⟨Z1347,(R (R Z5829 u60 60) u124 124),Z1347,Z1347⟩,⟨Z2253,Z6889,Z2253,Z2253⟩,⟨Z3422,(R Z7527 u46 46),Z3422,Z3422⟩⟩,⟨⟨Z758,(R (R Z4976 u60 60) u124 124),Z758,Z758⟩,⟨(R Z1577 u32 32),Z6206,(R Z1577 u32 32),(R Z1577 u32 32)⟩,⟨Z2647,(R Z7034 u47 47),Z2647,Z2647⟩,⟨Z3611,(R Z7694 u47 47),Z3611,Z3611⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3874,(R u68 Z160 68),(R u68 Z160 68)⟩,⟨(R u117 Z1056 117),(R (R Z5289 u60 60) u124 124),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R (R Z1946 u40 40) u46 46),(R Z6558 u47 47),(R (R Z1946 u40 40) u46 46),(R (R Z1946 u40 40) u46 46)⟩,⟨(R (R u56 Z2881 56) u64 64),(R Z7206 u95 95),(R (R u56 Z2881 56) u64 64),(R (R u56 Z2881 56) u64 64)⟩⟩,⟨⟨(R u68 Z361 68),(R (R Z4578 u60 60) u124 124),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R u56 Z1186 56),(R Z5571 u112 112),(R u56 Z1186 56),(R u56 Z1186 56)⟩,⟨Z2167,(R Z6787 u40 40),Z2167,Z2167⟩,⟨(R u128 Z3196 128),Z7434,(R u128 Z3196 128),(R u128 Z3196 128)⟩⟩,⟨⟨(R u68 Z581 68),(R (R Z4811 u78 78) u91 91),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R (R Z1420 u32 32) u60 60),Z5962,(R (R Z1420 u32 32) u60 60),(R (R Z1420 u32 32) u60 60)⟩,⟨(R (R (R Z2319 u13 13) u46 46) u47 47),Z6915,(R (R (R Z2319 u13 13) u46 46) u47 47),(R (R (R Z2319 u13 13) u46 46) u47 47)⟩,⟨Z3471,(R Z7574 u46 46),Z3471,Z3471⟩⟩,⟨⟨(R u65 Z849 65),Z5071,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u65 Z1698 65),Z6330,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u56 Z2678 56),(R Z7076 u40 40),(R u56 Z2678 56),(R u56 Z2678 56)⟩,⟨Z3675,(R (R Z7737 u46 46) u95 95),Z3675,Z3675⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3738,(R (R Z7785 u40 40) u95 95),(R u1 Z17 1)⟩,⟨Z928,(R Z5140 u103 103),Z928,Z928⟩,⟨Z1765,Z6409,Z1765,Z1765⟩,⟨(R u117 Z2738 117),(R Z7109 u95 95),(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R u77 (R u65 Z206 65) 77),(R (R (R Z4037 u60 60) u78 78) u124 124),(R u77 (R u65 Z206 65) 77),(R u77 (R u65 Z206 65) 77)⟩,⟨Z1105,Z5338,Z1105,Z1105⟩,⟨Z1971,(R Z6654 u40 40),Z1971,Z1971⟩,⟨(R u121 Z2937 121),Z7249,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u77 (R u65 Z430 65) 77),(R (R Z4698 u60 60) u124 124),(R u77 (R u65 Z430 65) 77),(R u77 (R u65 Z430 65) 77)⟩,⟨(R Z1282 u91 91),(R (R Z5706 u60 60) u124 124),(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨Z2198,(R Z6833 u40 40),Z2198,Z2198⟩,⟨Z3321,Z7466,Z3321,Z3321⟩⟩,⟨⟨Z663,(R (R (R Z4873 u60 60) u78 78) u124 124),Z663,Z663⟩,⟨Z1509,Z6070,Z1509,Z1509⟩,⟨Z2443,Z6971,Z2443,Z2443⟩,⟨Z3542,(R Z7628 u46 46),Z3542,Z3542⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3789,(R (R (R Z7837 u40 40) u46 46) u47 47),(R u65 Z34 65)⟩,⟨(R u4 Z976 4),Z5186,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u4 Z1827 4),(R Z6469 u40 40),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u56 (R u53 Z2755 53) 56),(R (R Z7141 u46 46) u95 95),(R u56 (R u53 Z2755 53) 56),(R u56 (R u53 Z2755 53) 56)⟩⟩,⟨⟨Z270,Z4184,Z270,Z270⟩,⟨Z1126,(R (R Z5416 u60 60) u124 124),Z1126,Z1126⟩,⟨(R (R (R Z2081 u103 103) u112 112) u120 120),Z6719,(R (R (R Z2081 u103 103) u112 112) u120 120),(R (R (R Z2081 u103 103) u112 112) u120 120)⟩,⟨(R u121 Z2978 121),(R Z7284 u47 47),(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨Z509,(R Z4763 u78 78),Z509,Z509⟩,⟨Z1328,(R (R (R Z5776 u60 60) u114 114) u124 124),Z1328,Z1328⟩,⟨Z2232,(R Z6866 u47 47),Z2232,Z2232⟩,⟨Z3378,Z7502,Z3378,Z3378⟩⟩,⟨⟨(R (R Z731 u13 13) u47 47),Z4919,(R (R Z731 u13 13) u47 47),(R (R Z731 u13 13) u47 47)⟩,⟨(R Z1551 u78 78),Z6142,(R Z1551 u78 78),(R Z1551 u78 78)⟩,⟨(R u121 (R u117 Z2544 117) 121),(R (R Z7005 u46 46) u95 95),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3586,(R Z7658 u95 95),Z3586,Z3586⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3831,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u68 Z1013 68),(R (R (R Z5219 u60 60) u91 91) u124 124),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u53 Z1874 53),Z6526,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u56 (R u53 Z2809 53) 56),Z7189,(R u56 (R u53 Z2809 53) 56),(R u56 (R u53 Z2809 53) 56)⟩⟩,⟨⟨Z328,Z4414,Z328,Z328⟩,⟨Z1158,(R (R (R Z5506 u60 60) u91 91) u124 124),Z1158,Z1158⟩,⟨(R u121 Z2125 121),(R Z6744 u46 46),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u57 (R u53 Z3122 53) 57),(R Z7417 u40 40),(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨(R u4 Z551 4),(R (R (R Z4796 u60 60) u78 78) u124 124),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1362,(R (R (R Z5844 u60 60) u112 112) u124 124),Z1362,Z1362⟩,⟨(R Z2268 u60 60),Z6896,(R Z2268 u60 60),(R Z2268 u60 60)⟩,⟨Z3428,(R (R Z7536 u47 47) u95 95),Z3428,Z3428⟩⟩,⟨⟨Z771,(R (R Z5018 u60 60) u124 124),Z771,Z771⟩,⟨(R u128 (R u96 Z1647 96) 128),(R Z6222 u47 47),(R u128 (R u96 Z1647 96) 128),(R u128 (R u96 Z1647 96) 128)⟩,⟨Z2658,(R Z7044 u95 95),Z2658,Z2658⟩,⟨Z3633,(R (R Z7702 u47 47) u95 95),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3878,(R u68 Z164 68),(R u68 Z164 68)⟩,⟨(R u117 Z1064 117),(R (R (R Z5295 u60 60) u112 112) u124 124),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1951,(R Z6574 u95 95),Z1951,Z1951⟩,⟨(R u57 Z2916 57),Z7220,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u68 Z371 68),Z4604,(R u68 Z371 68),(R u68 Z371 68)⟩,⟨(R Z1203 u32 32),(R (R Z5578 u60 60) u124 124),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨Z2174,Z6794,Z2174,Z2174⟩,⟨(R u128 Z3200 128),Z7439,(R u128 Z3200 128),(R u128 Z3200 128)⟩⟩,⟨⟨(R u68 Z589 68),(R (R (R Z4823 u60 60) u78 78) u124 124),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨Z1447,Z5986,Z1447,Z1447⟩,⟨(R u77 Z2325 77),Z6935,(R u77 Z2325 77),(R u77 Z2325 77)⟩,⟨Z3491,(R Z7582 u40 40),Z3491,Z3491⟩⟩,⟨⟨Z864,(R Z5077 u103 103),Z864,Z864⟩,⟨Z1723,Z6350,Z1723,Z1723⟩,⟨(R (R (R Z2714 u114 114) u120 120) u124 124),Z7080,(R (R (R Z2714 u114 114) u120 120) u124 124),(R (R (R Z2714 u114 114) u120 120) u124 124)⟩,⟨Z3683,(R Z7748 u40 40),Z3683,Z3683⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3712,(R Z7757 u40 40),(R u1 Z5 1)⟩,⟨Z888,(R (R Z5085 u60 60) u124 124),Z888,Z888⟩,⟨Z1736,Z6370,Z1736,Z1736⟩,⟨(R u53 Z2721 53),(R Z7086 u95 95),(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨(R u68 Z169 68),Z3883,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1076,Z5306,Z1076,Z1076⟩,⟨Z1959,Z6602,Z1959,Z1959⟩,⟨(R u57 Z2922 57),Z7228,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u68 Z379 68),(R (R Z4637 u60 60) u124 124),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨(R u96 Z1222 96),(R (R (R Z5660 u60 60) u103 103) u124 124),(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨Z2179,(R Z6803 u47 47),Z2179,Z2179⟩,⟨(R (R Z3234 u47 47) u64 64),(R Z7447 u40 40),(R (R Z3234 u47 47) u64 64),(R (R Z3234 u47 47) u64 64)⟩⟩,⟨⟨(R u77 Z639 77),(R (R (R Z4846 u60 60) u78 78) u124 124),(R u77 Z639 77),(R u77 Z639 77)⟩,⟨(R Z1472 u13 13),(R Z6006 u40 40),(R Z1472 u13 13),(R Z1472 u13 13)⟩,⟨Z2342,(R Z6942 u46 46),Z2342,Z2342⟩,⟨Z3501,(R Z7593 u46 46),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3759,(R Z7797 u40 40),(R u65 Z23 65)⟩,⟨Z942,(R (R Z5162 u60 60) u124 124),Z942,Z942⟩,⟨Z1791,(R Z6426 u40 40),Z1791,Z1791⟩,⟨(R u117 Z2743 117),(R Z7122 u40 40),(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨(R u65 Z214 65),(R (R Z4110 u60 60) u124 124),(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1114,(R Z5371 u103 103),Z1114,Z1114⟩,⟨Z1976,(R (R Z6662 u40 40) u47 47),Z1976,Z1976⟩,⟨(R u121 Z2942 121),(R (R Z7259 u40 40) u95 95),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z462,(R (R Z4722 u60 60) u124 124),Z462,Z462⟩,⟨Z1305,(R (R (R Z5729 u60 60) u103 103) u124 124),Z1305,Z1305⟩,⟨Z2216,Z6843,Z2216,Z2216⟩,⟨Z3341,(R (R Z7475 u40 40) u46 46),Z3341,Z3341⟩⟩,⟨⟨(R (R Z675 u13 13) u46 46),(R (R Z4887 u78 78) u112 112),(R (R Z675 u13 13) u46 46),(R (R Z675 u13 13) u46 46)⟩,⟨Z1520,(R Z6086 u46 46),Z1520,Z1520⟩,⟨(R (R Z2451 u103 103) u112 112),(R Z6978 u46 46),(R (R Z2451 u103 103) u112 112),(R (R Z2451 u103 103) u112 112)⟩,⟨Z3563,(R Z7643 u95 95),Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3801,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u4 Z986 4),Z5194,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u68 Z1848 68),(R Z6480 u46 46),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u53 Z2760 53),(R Z7152 u40 40),(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R Z280 u78 78),Z4246,(R Z280 u78 78),(R Z280 u78 78)⟩,⟨Z1132,(R (R (R (R Z5461 u60 60) u91 91) u103 103) u124 124),Z1132,Z1132⟩,⟨(R u57 Z2091 57),(R Z6728 u47 47),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u57 Z3010 57),Z7400,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨Z518,(R (R (R Z4781 u60 60) u78 78) u124 124),Z518,Z518⟩,⟨Z1335,(R (R (R Z5799 u60 60) u112 112) u124 124),Z1335,Z1335⟩,⟨Z2239,(R Z6874 u46 46),Z2239,Z2239⟩,⟨Z3388,Z7512,Z3388,Z3388⟩⟩,⟨⟨Z738,(R (R Z4934 u60 60) u124 124),Z738,Z738⟩,⟨Z1568,Z6174,Z1568,Z1568⟩,⟨Z2585,(R Z7019 u47 47),Z2585,Z2585⟩,⟨Z3595,(R Z7679 u47 47),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3839,(R u4 Z152 4),(R u4 Z152 4)⟩,⟨(R u53 Z1027 53),Z5234,(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R u117 Z1905 117),(R Z6545 u40 40),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u53 Z2821 53),(R Z7196 u40 40),(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨Z334,Z4506,Z334,Z334⟩,⟨(R Z1176 u95 95),(R Z5541 u103 103),(R Z1176 u95 95),(R Z1176 u95 95)⟩,⟨Z2151,(R Z6758 u40 40),Z2151,Z2151⟩,⟨(R u121 (R u117 Z3149 117) 121),Z7424,(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨(R u4 Z561 4),(R (R (R Z4802 u78 78) u91 91) u103 103),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1394,(R (R (R Z5861 u60 60) u114 114) u124 124),Z1394,Z1394⟩,⟨(R (R Z2291 u112 112) u124 124),Z6905,(R (R Z2291 u112 112) u124 124),(R (R Z2291 u112 112) u124 124)⟩,⟨Z3458,(R Z7555 u40 40),Z3458,Z3458⟩⟩,⟨⟨(R u96 Z792 96),(R (R Z5048 u60 60) u124 124),(R u96 Z792 96),(R u96 Z792 96)⟩,⟨(R u128 (R u96 Z1652 96) 128),Z6306,(R u128 (R u96 Z1652 96) 128),(R u128 (R u96 Z1652 96) 128)⟩,⟨Z2665,Z7051,Z2665,Z2665⟩,⟨Z3644,(R Z7721 u40 40),Z3644,Z3644⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3722,(R (R Z7770 u40 40) u95 95),(R u1 Z10 1)⟩,⟨Z911,(R (R (R Z5099 u60 60) u91 91) u124 124),Z911,Z911⟩,⟨Z1743,(R Z6379 u40 40),Z1743,Z1743⟩,⟨(R u53 Z2728 53),Z7093,(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R u68 Z173 68),(R Z3974 u78 78),(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1090,(R Z5313 u91 91),Z1090,Z1090⟩,⟨Z1964,(R Z6618 u47 47),Z1964,Z1964⟩,⟨(R u57 Z2929 57),Z7238,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u65 Z415 65),(R (R (R Z4661 u60 60) u112 112) u124 124),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u57 Z1242 57),(R (R Z5684 u60 60) u124 124),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2183,Z6819,Z2183,Z2183⟩,⟨(R u128 Z3243 128),(R (R Z7455 u40 40) u95 95),(R u128 Z3243 128),(R u128 Z3243 128)⟩⟩,⟨⟨(R u77 Z645 77),(R (R (R (R Z4856 u60 60) u78 78) u103 103) u124 124),(R u77 Z645 77),(R u77 Z645 77)⟩,⟨(R u77 Z1490 77),Z6022,(R u77 Z1490 77),(R u77 Z1490 77)⟩,⟨Z2391,(R Z6956 u47 47),Z2391,Z2391⟩,⟨Z3530,(R (R Z7601 u46 46) u95 95),Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3775,(R Z7818 u40 40),(R u65 Z27 65)⟩,⟨(R Z964 u91 91),(R Z5173 u112 112),(R Z964 u91 91),(R Z964 u91 91)⟩,⟨(R Z1813 u103 103),Z6442,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u117 Z2748 117),Z7126,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨Z243,Z4142,Z243,Z243⟩,⟨Z1119,(R (R Z5394 u60 60) u124 124),Z1119,Z1119⟩,⟨(R (R Z2001 u40 40) u47 47),Z6682,(R (R Z2001 u40 40) u47 47),(R (R Z2001 u40 40) u47 47)⟩,⟨Z2946,(R Z7266 u40 40),Z2946,Z2946⟩⟩,⟨⟨Z482,(R (R Z4736 u78 78) u91 91),Z482,Z482⟩,⟨Z1316,(R (R (R Z5744 u60 60) u103 103) u124 124),Z1316,Z1316⟩,⟨Z2221,(R (R Z6850 u40 40) u95 95),Z2221,Z2221⟩,⟨Z3355,(R Z7480 u47 47),Z3355,Z3355⟩⟩,⟨⟨Z710,(R (R (R Z4895 u60 60) u78 78) u124 124),Z710,Z710⟩,⟨(R u96 Z1530 96),Z6110,(R u96 Z1530 96),(R u96 Z1530 96)⟩,⟨(R (R (R (R Z2478 u40 40) u46 46) u47 47) u64 64),(R Z6989 u47 47),(R (R (R (R Z2478 u40 40) u46 46) u47 47) u64 64),(R (R (R (R Z2478 u40 40) u46 46) u47 47) u64 64)⟩,⟨Z3575,Z7647,Z3575,Z3575⟩⟩⟩,⟨⟨⟨Z88,Z3809,Z88,Z88⟩,⟨(R u68 Z999 68),Z5203,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u68 Z1857 68),Z6494,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u117 Z2787 117),(R (R Z7160 u40 40) u47 47),(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨Z296,(R (R Z4304 u60 60) u124 124),Z296,Z296⟩,⟨Z1143,(R (R (R Z5485 u60 60) u91 91) u124 124),Z1143,Z1143⟩,⟨(R u57 Z2099 57),Z6736,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u57 Z3014 57),(R Z7407 u46 46),(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R Z540 u91 91),(R Z4785 u78 78),(R Z540 u91 91),(R Z540 u91 91)⟩,⟨Z1339,(R (R Z5815 u60 60) u124 124),Z1339,Z1339⟩,⟨Z2243,(R Z6881 u47 47),Z2243,Z2243⟩,⟨Z3417,(R Z7522 u95 95),Z3417,Z3417⟩⟩,⟨⟨(R u77 Z746 77),(R Z4954 u91 91),(R u77 Z746 77),(R u77 Z746 77)⟩,⟨Z1572,Z6193,Z1572,Z1572⟩,⟨Z2635,(R Z7028 u47 47),Z2635,Z2635⟩,⟨Z3606,(R Z7688 u95 95),Z3606,Z3606⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3866,(R u4 Z156 4),(R u4 Z156 4)⟩,⟨(R u53 Z1041 53),(R Z5267 u103 103),(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨(R Z1919 u103 103),(R Z6553 u46 46),(R Z1919 u103 103),(R Z1919 u103 103)⟩,⟨(R u117 Z2847 117),Z7200,(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R u4 Z345 4),(R (R (R Z4543 u60 60) u103 103) u124 124),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨(R Z1180 u95 95),Z5565,(R Z1180 u95 95),(R Z1180 u95 95)⟩,⟨Z2163,Z6781,Z2163,Z2163⟩,⟨(R (R Z3181 u46 46) u64 64),(R Z7430 u46 46),(R (R Z3181 u46 46) u64 64),(R (R Z3181 u46 46) u64 64)⟩⟩,⟨⟨(R u68 Z574 68),(R (R (R Z4806 u78 78) u91 91) u112 112),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R (R Z1417 u32 32) u60 60),Z5914,(R (R Z1417 u32 32) u60 60),(R (R Z1417 u32 32) u60 60)⟩,⟨Z2295,(R Z6911 u40 40),Z2295,Z2295⟩,⟨Z3467,Z7567,Z3467,Z3467⟩⟩,⟨⟨(R u65 Z840 65),(R Z5058 u91 91),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u65 Z1689 65),Z6318,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2670,Z7071,Z2670,Z2670⟩,⟨Z3671,(R Z7730 u47 47),Z3671,Z3671⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3733,(R (R Z7782 u40 40) u95 95),(R u1 Z14 1)⟩,⟨(R Z916 u114 114),Z5113,(R Z916 u114 114),(R Z916 u114 114)⟩,⟨(R Z1762 u114 114),Z6394,(R Z1762 u114 114),(R Z1762 u114 114)⟩,⟨(R u53 Z2735 53),(R Z7101 u40 40),(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R u1 Z181 1),(R Z4016 u78 78),(R u1 Z181 1),(R u1 Z181 1)⟩,⟨Z1100,Z5332,Z1100,Z1100⟩,⟨Z1968,(R Z6638 u46 46),Z1968,Z1968⟩,⟨(R u121 Z2933 121),(R Z7244 u46 46),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u77 (R u65 Z424 65) 77),(R (R (R Z4682 u60 60) u114 114) u124 124),(R u77 (R u65 Z424 65) 77),(R u77 (R u65 Z424 65) 77)⟩,⟨(R u121 Z1271 121),(R (R (R Z5695 u60 60) u114 114) u124 124),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2187,(R Z6825 u46 46),Z2187,Z2187⟩,⟨(R u128 (R (R (R Z3311 u112 112) u120 120) u124 124) 128),Z7461,(R u128 (R (R (R Z3311 u112 112) u120 120) u124 124) 128),(R u128 (R (R (R Z3311 u112 112) u120 120) u124 124) 128)⟩⟩,⟨⟨(R (R u77 Z649 77) u78 78),(R Z4863 u78 78),(R (R u77 Z649 77) u78 78),(R (R u77 Z649 77) u78 78)⟩,⟨Z1506,Z6054,Z1506,Z1506⟩,⟨(R (R Z2400 u78 78) u112 112),(R Z6967 u46 46),(R (R Z2400 u78 78) u112 112),(R (R Z2400 u78 78) u112 112)⟩,⟨Z3538,(R (R Z7620 u40 40) u47 47),Z3538,Z3538⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3784,(R (R Z7833 u40 40) u46 46),(R u65 Z31 65)⟩,⟨(R Z969 u91 91),(R (R (R Z5180 u60 60) u114 114) u124 124),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨(R Z1817 u103 103),Z6456,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u117 Z2752 117),(R Z7134 u47 47),(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨Z251,(R (R Z4179 u60 60) u124 124),Z251,Z251⟩,⟨Z1123,(R Z5407 u114 114),Z1123,Z1123⟩,⟨(R (R Z2078 u103 103) u112 112),(R Z6702 u47 47),(R (R Z2078 u103 103) u112 112),(R (R Z2078 u103 103) u112 112)⟩,⟨(R u57 Z2954 57),(R (R Z7279 u40 40) u46 46),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R Z491 u78 78),(R (R Z4753 u78 78) u91 91),(R Z491 u78 78),(R Z491 u78 78)⟩,⟨Z1322,Z5760,Z1322,Z1322⟩,⟨Z2225,(R Z6857 u40 40),Z2225,Z2225⟩,⟨Z3373,Z7491,Z3373,Z3373⟩⟩,⟨⟨(R (R Z727 u13 13) u47 47),Z4905,(R (R Z727 u13 13) u47 47),(R (R Z727 u13 13) u47 47)⟩,⟨(R u96 Z1539 96),Z6129,(R u96 Z1539 96),(R u96 Z1539 96)⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z6998 u47 47),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3582,(R (R Z7654 u40 40) u95 95),Z3582,Z3582⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3828,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u68 Z1008 68),(R Z5208 u91 91),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u68 Z1863 68),Z6514,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨Z2806,(R (R Z7167 u46 46) u47 47),Z2806,Z2806⟩⟩,⟨⟨Z304,(R Z4368 u91 91),Z304,Z304⟩,⟨Z1153,(R (R (R (R Z5496 u60 60) u91 91) u114 114) u124 124),Z1153,Z1153⟩,⟨(R u121 Z2119 121),Z6740,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u121 Z3039 121),Z7412,(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R Z545 u91 91),(R (R Z4792 u78 78) u112 112),(R Z545 u91 91),(R Z545 u91 91)⟩,⟨Z1349,(R (R Z5835 u60 60) u124 124),Z1349,Z1349⟩,⟨Z2255,Z6891,Z2255,Z2255⟩,⟨Z3424,(R Z7528 u47 47),Z3424,Z3424⟩⟩,⟨⟨Z762,Z4978,Z762,Z762⟩,⟨(R Z1578 u32 32),(R Z6210 u40 40),(R Z1578 u32 32),(R Z1578 u32 32)⟩,⟨Z2648,Z7038,Z2648,Z2648⟩,⟨Z3613,Z7695,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3875,(R u68 Z161 68),(R u68 Z161 68)⟩,⟨(R u117 Z1058 117),Z5290,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R (R Z1948 u40 40) u46 46),Z6561,(R (R Z1948 u40 40) u46 46),(R (R Z1948 u40 40) u46 46)⟩,⟨(R u56 (R Z2882 u40 40) 56),(R Z7209 u40 40),(R u56 (R Z2882 u40 40) 56),(R u56 (R Z2882 u40 40) 56)⟩⟩,⟨⟨(R u68 Z365 68),(R (R Z4580 u60 60) u124 124),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨(R u56 Z1192 56),(R (R (R Z5574 u60 60) u114 114) u124 124),(R u56 Z1192 56),(R u56 Z1192 56)⟩,⟨Z2169,(R Z6789 u46 46),Z2169,Z2169⟩,⟨(R u128 Z3197 128),(R Z7435 u95 95),(R u128 Z3197 128),(R u128 Z3197 128)⟩⟩,⟨⟨(R u68 Z583 68),(R (R Z4812 u78 78) u91 91),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨(R u96 Z1431 96),Z5970,(R u96 Z1431 96),(R u96 Z1431 96)⟩,⟨(R (R Z2320 u13 13) u46 46),Z6932,(R (R Z2320 u13 13) u46 46),(R (R Z2320 u13 13) u46 46)⟩,⟨Z3472,(R Z7575 u47 47),Z3472,Z3472⟩⟩,⟨⟨(R u65 Z851 65),Z5072,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u65 Z1700 65),(R Z6334 u46 46),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u56 Z2679 56),Z7077,(R u56 Z2679 56),(R u56 Z2679 56)⟩,⟨Z3677,(R (R Z7738 u47 47) u95 95),Z3677,Z3677⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3739,(R (R Z7787 u46 46) u95 95),(R u1 Z18 1)⟩,⟨Z935,(R (R (R Z5145 u60 60) u103 103) u124 124),Z935,Z935⟩,⟨Z1770,Z6410,Z1770,Z1770⟩,⟨(R u117 Z2739 117),(R Z7112 u40 40),(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨(R u65 Z207 65),(R (R (R Z4038 u60 60) u78 78) u124 124),(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1107,Z5339,Z1107,Z1107⟩,⟨Z1972,(R (R Z6657 u40 40) u46 46),Z1972,Z1972⟩,⟨(R u121 Z2938 121),(R Z7251 u40 40),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u77 (R u65 Z431 65) 77),(R (R Z4699 u60 60) u124 124),(R u77 (R u65 Z431 65) 77),(R u77 (R u65 Z431 65) 77)⟩,⟨Z1288,(R Z5709 u103 103),Z1288,Z1288⟩,⟨(R Z2210 u47 47),(R Z6835 u46 46),(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨Z3331,(R Z7468 u40 40),Z3331,Z3331⟩⟩,⟨⟨Z664,(R Z4875 u78 78),Z664,Z664⟩,⟨Z1510,Z6074,Z1510,Z1510⟩,⟨Z2446,Z6972,Z2446,Z2446⟩,⟨Z3546,Z7633,Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3792,(R (R Z7838 u40 40) u46 46),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u4 Z978 4),(R (R Z5190 u60 60) u124 124),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u4 Z1828 4),(R Z6470 u40 40),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u56 (R u53 Z2756 53) 56),(R (R Z7142 u47 47) u95 95),(R u56 (R u53 Z2756 53) 56),(R u56 (R u53 Z2756 53) 56)⟩⟩,⟨⟨(R Z275 u78 78),(R Z4193 u91 91),(R Z275 u78 78),(R Z275 u78 78)⟩,⟨Z1127,Z5417,Z1127,Z1127⟩,⟨(R (R Z2082 u112 112) u120 120),(R Z6722 u95 95),(R (R Z2082 u112 112) u120 120),(R (R Z2082 u112 112) u120 120)⟩,⟨(R u121 Z2979 121),(R (R Z7287 u46 46) u47 47),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z512,(R (R (R Z4765 u60 60) u78 78) u124 124),Z512,Z512⟩,⟨Z1329,(R (R Z5780 u60 60) u124 124),Z1329,Z1329⟩,⟨Z2233,Z6867,Z2233,Z2233⟩,⟨Z3382,(R Z7506 u40 40),Z3382,Z3382⟩⟩,⟨⟨(R u77 Z732 77),Z4921,(R u77 Z732 77),(R u77 Z732 77)⟩,⟨Z1564,(R Z6146 u40 40),Z1564,Z1564⟩,⟨(R u121 (R u117 Z2550 117) 121),(R (R Z7006 u47 47) u95 95),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3587,(R Z7661 u40 40),Z3587,Z3587⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3832,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u68 Z1015 68),(R Z5220 u91 91),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u53 Z1879 53),(R Z6533 u95 95),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u56 (R u53 Z2810 53) 56),Z7190,(R u56 (R u53 Z2810 53) 56),(R u56 (R u53 Z2810 53) 56)⟩⟩,⟨⟨(R Z329 u103 103),Z4416,(R Z329 u103 103),(R Z329 u103 103)⟩,⟨Z1161,(R (R (R Z5507 u60 60) u91 91) u124 124),Z1161,Z1161⟩,⟨(R u121 Z2126 121),(R Z6745 u47 47),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u57 (R u53 Z3123 53) 57),Z7418,(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R u4 Z554 4),(R Z4797 u78 78),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1363,(R (R (R Z5850 u60 60) u112 112) u124 124),Z1363,Z1363⟩,⟨Z2270,(R Z6897 u46 46),Z2270,Z2270⟩,⟨Z3430,(R Z7537 u95 95),Z3430,Z3430⟩⟩,⟨⟨Z773,(R (R Z5026 u60 60) u124 124),Z773,Z773⟩,⟨(R u128 (R u96 Z1648 96) 128),Z6226,(R u128 (R u96 Z1648 96) 128),(R u128 (R u96 Z1648 96) 128)⟩,⟨Z2659,(R Z7047 u40 40),Z2659,Z2659⟩,⟨Z3635,(R Z7703 u95 95),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3879,(R u68 Z165 68),(R u68 Z165 68)⟩,⟨(R u117 Z1065 117),(R (R (R Z5300 u60 60) u114 114) u124 124),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z1952,(R (R Z6578 u40 40) u95 95),Z1952,Z1952⟩,⟨(R u57 Z2917 57),(R Z7221 u40 40),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u68 Z372 68),(R (R Z4609 u60 60) u124 124),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R u96 Z1210 96),(R (R Z5584 u60 60) u124 124),(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨Z2175,Z6796,Z2175,Z2175⟩,⟨Z3209,(R Z7440 u46 46),Z3209,Z3209⟩⟩,⟨⟨(R u68 Z590 68),(R Z4824 u78 78),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1449,Z5989,Z1449,Z1449⟩,⟨(R u77 Z2328 77),Z6936,(R u77 Z2328 77),(R u77 Z2328 77)⟩,⟨Z3495,(R Z7584 u46 46),Z3495,Z3495⟩⟩,⟨⟨Z879,Z5079,Z879,Z879⟩,⟨Z1726,Z6354,Z1726,Z1726⟩,⟨(R (R Z2715 u114 114) u120 120),Z7082,(R (R Z2715 u114 114) u120 120),(R (R Z2715 u114 114) u120 120)⟩,⟨Z3684,Z7752,Z3684,Z3684⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3716,(R (R Z7763 u46 46) u47 47),(R u1 Z7 1)⟩,⟨Z890,Z5086,Z890,Z890⟩,⟨Z1738,Z6374,Z1738,Z1738⟩,⟨(R u53 Z2724 53),Z7087,(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨(R u68 Z170 68),Z3884,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1079,(R (R Z5310 u60 60) u124 124),Z1079,Z1079⟩,⟨Z1961,(R Z6606 u40 40),Z1961,Z1961⟩,⟨(R u57 Z2926 57),(R Z7229 u95 95),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨Z384,(R (R Z4638 u60 60) u124 124),Z384,Z384⟩,⟨(R Z1231 u120 120),(R Z5662 u103 103),(R Z1231 u120 120),(R Z1231 u120 120)⟩,⟨Z2180,Z6808,Z2180,Z2180⟩,⟨(R (R Z3235 u47 47) u64 64),(R Z7449 u46 46),(R (R Z3235 u47 47) u64 64),(R (R Z3235 u47 47) u64 64)⟩⟩,⟨⟨(R u77 Z640 77),(R Z4847 u78 78),(R u77 Z640 77),(R u77 Z640 77)⟩,⟨(R Z1473 u13 13),Z6010,(R Z1473 u13 13),(R Z1473 u13 13)⟩,⟨Z2379,(R Z6943 u47 47),Z2379,Z2379⟩,⟨Z3503,(R Z7594 u47 47),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3761,(R Z7803 u40 40),(R u65 Z24 65)⟩,⟨Z944,(R (R Z5169 u60 60) u124 124),Z944,Z944⟩,⟨Z1793,Z6430,Z1793,Z1793⟩,⟨(R u117 Z2744 117),Z7123,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u77 (R u65 Z218 65) 77),(R (R Z4112 u60 60) u124 124),(R u77 (R u65 Z218 65) 77),(R u77 (R u65 Z218 65) 77)⟩,⟨Z1115,(R (R Z5379 u60 60) u124 124),Z1115,Z1115⟩,⟨Z1990,(R Z6666 u40 40),Z1990,Z1990⟩,⟨(R u121 Z2943 121),(R (R Z7261 u46 46) u95 95),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z464,(R (R Z4726 u60 60) u124 124),Z464,Z464⟩,⟨Z1310,(R Z5731 u103 103),Z1310,Z1310⟩,⟨Z2217,(R Z6844 u46 46),Z2217,Z2217⟩,⟨Z3351,(R (R Z7476 u40 40) u47 47),Z3351,Z3351⟩⟩,⟨⟨(R (R Z676 u13 13) u46 46),(R (R Z4889 u78 78) u114 114),(R (R Z676 u13 13) u46 46),(R (R Z676 u13 13) u46 46)⟩,⟨(R Z1526 u32 32),(R Z6090 u47 47),(R Z1526 u32 32),(R Z1526 u32 32)⟩,⟨(R (R Z2452 u103 103) u112 112),(R Z6979 u47 47),(R (R Z2452 u103 103) u112 112),(R (R Z2452 u103 103) u112 112)⟩,⟨Z3566,Z7644,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3803,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u4 Z987 4),(R Z5197 u103 103),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u68 Z1851 68),(R Z6482 u47 47),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u53 Z2761 53),(R Z7154 u46 46),(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨Z281,Z4250,Z281,Z281⟩,⟨Z1134,(R (R (R Z5470 u60 60) u91 91) u124 124),Z1134,Z1134⟩,⟨(R u57 Z2093 57),Z6733,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u57 Z3011 57),Z7401,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨Z523,(R Z4782 u78 78),Z523,Z523⟩,⟨Z1336,(R (R (R Z5804 u60 60) u114 114) u124 124),Z1336,Z1336⟩,⟨Z2240,(R Z6875 u47 47),Z2240,Z2240⟩,⟨Z3412,(R Z7516 u40 40),Z3412,Z3412⟩⟩,⟨⟨Z740,Z4935,Z740,Z740⟩,⟨Z1569,Z6178,Z1569,Z1569⟩,⟨Z2613,(R (R Z7023 u40 40) u46 46),Z2613,Z2613⟩,⟨Z3596,(R (R Z7682 u46 46) u47 47),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3840,(R u4 Z153 4),(R u4 Z153 4)⟩,⟨(R u53 Z1030 53),(R (R Z5255 u60 60) u124 124),(R u53 Z1030 53),(R u53 Z1030 53)⟩,⟨(R u117 Z1907 117),(R Z6546 u40 40),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u53 Z2822 53),Z7197,(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R u4 Z335 4),(R (R Z4527 u103 103) u112 112),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R Z1177 u95 95),(R (R Z5548 u60 60) u124 124),(R Z1177 u95 95),(R Z1177 u95 95)⟩,⟨(R Z2157 u46 46),(R Z6760 u46 46),(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨Z3158,(R Z7425 u95 95),Z3158,Z3158⟩⟩,⟨⟨(R u4 Z563 4),(R (R Z4803 u78 78) u91 91),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1396,(R (R Z5866 u60 60) u124 124),Z1396,Z1396⟩,⟨(R Z2292 u124 124),Z6906,(R Z2292 u124 124),(R Z2292 u124 124)⟩,⟨Z3460,(R (R Z7561 u46 46) u47 47),Z3460,Z3460⟩⟩,⟨⟨(R (R Z806 u78 78) u112 112),(R (R Z5054 u60 60) u124 124),(R (R Z806 u78 78) u112 112),(R (R Z806 u78 78) u112 112)⟩,⟨(R u96 (R Z1653 u95 95) 96),Z6309,(R u96 (R Z1653 u95 95) 96),(R u96 (R Z1653 u95 95) 96)⟩,⟨Z2666,Z7068,Z2666,Z2666⟩,⟨Z3647,(R Z7724 u47 47),Z3647,Z3647⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3726,(R (R Z7773 u47 47) u95 95),(R u1 Z11 1)⟩,⟨(R Z913 u114 114),(R Z5100 u91 91),(R Z913 u114 114),(R Z913 u114 114)⟩,⟨Z1749,Z6382,Z1749,Z1749⟩,⟨(R u53 Z2729 53),Z7095,(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R u68 Z174 68),(R Z3986 u78 78),(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1093,(R (R (R Z5324 u60 60) u91 91) u124 124),Z1093,Z1093⟩,⟨Z1965,Z6622,Z1965,Z1965⟩,⟨(R u121 Z2930 121),(R Z7239 u95 95),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u77 (R u65 Z418 65) 77),(R (R (R Z4662 u60 60) u112 112) u124 124),(R u77 (R u65 Z418 65) 77),(R u77 (R u65 Z418 65) 77)⟩,⟨(R u57 Z1248 57),Z5686,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2184,(R Z6820 u95 95),Z2184,Z2184⟩,⟨(R u128 Z3245 128),(R (R Z7457 u46 46) u95 95),(R u128 Z3245 128),(R u128 Z3245 128)⟩⟩,⟨⟨(R (R u77 Z646 77) u78 78),(R (R Z4857 u78 78) u103 103),(R (R u77 Z646 77) u78 78),(R (R u77 Z646 77) u78 78)⟩,⟨(R Z1495 u95 95),Z6042,(R Z1495 u95 95),(R Z1495 u95 95)⟩,⟨(R (R Z2396 u78 78) u112 112),Z6961,(R (R Z2396 u78 78) u112 112),(R (R Z2396 u78 78) u112 112)⟩,⟨Z3531,(R (R Z7602 u47 47) u95 95),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3776,(R (R Z7820 u40 40) u47 47),(R u65 Z28 65)⟩,⟨Z966,(R (R (R Z5175 u60 60) u112 112) u124 124),Z966,Z966⟩,⟨(R Z1814 u103 103),Z6450,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u117 Z2749 117),(R Z7128 u95 95),(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨Z248,(R Z4146 u103 103),Z248,Z248⟩,⟨Z1120,(R (R (R Z5400 u60 60) u112 112) u124 124),Z1120,Z1120⟩,⟨(R (R Z2002 u40 40) u47 47),(R (R Z6689 u46 46) u47 47),(R (R Z2002 u40 40) u47 47),(R (R Z2002 u40 40) u47 47)⟩,⟨(R u57 Z2951 57),(R Z7272 u40 40),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R Z487 u78 78),(R (R (R Z4748 u60 60) u78 78) u124 124),(R Z487 u78 78),(R Z487 u78 78)⟩,⟨Z1317,(R (R (R Z5750 u60 60) u103 103) u124 124),Z1317,Z1317⟩,⟨Z2222,(R (R Z6852 u46 46) u95 95),Z2222,Z2222⟩,⟨Z3357,(R (R Z7483 u46 46) u47 47),Z3357,Z3357⟩⟩,⟨⟨Z711,(R (R (R Z4901 u60 60) u78 78) u124 124),Z711,Z711⟩,⟨Z1533,Z6114,Z1533,Z1533⟩,⟨(R (R (R Z2480 u40 40) u46 46) u64 64),(R Z6992 u95 95),(R (R (R Z2480 u40 40) u46 46) u64 64),(R (R (R Z2480 u40 40) u46 46) u64 64)⟩,⟨Z3577,(R Z7648 u46 46),Z3577,Z3577⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3823,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u68 Z1002 68),(R (R Z5205 u60 60) u124 124),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u68 Z1859 68),Z6502,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u117 Z2788 117),(R Z7161 u40 40),(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨Z301,Z4310,Z301,Z301⟩,⟨Z1146,(R (R (R (R Z5491 u60 60) u91 91) u112 112) u124 124),Z1146,Z1146⟩,⟨(R u121 Z2112 121),Z6737,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u57 Z3015 57),(R Z7408 u47 47),(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨Z541,(R Z4787 u78 78),Z541,Z541⟩,⟨Z1340,(R (R (R Z5820 u60 60) u112 112) u124 124),Z1340,Z1340⟩,⟨Z2247,Z6884,Z2247,Z2247⟩,⟨Z3418,(R Z7525 u40 40),Z3418,Z3418⟩⟩,⟨⟨Z749,(R Z4958 u91 91),Z749,Z749⟩,⟨Z1573,Z6194,Z1573,Z1573⟩,⟨Z2639,(R (R Z7031 u46 46) u47 47),Z2639,Z2639⟩,⟨Z3609,(R Z7691 u40 40),Z3609,Z3609⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3868,(R u4 Z157 4),(R u4 Z157 4)⟩,⟨(R u53 Z1043 53),(R (R Z5274 u60 60) u124 124),(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨Z1924,(R Z6554 u46 46),Z1924,Z1924⟩,⟨(R (R Z2857 u103 103) u120 120),Z7204,(R (R Z2857 u103 103) u120 120),(R (R Z2857 u103 103) u120 120)⟩⟩,⟨⟨(R u4 Z346 4),(R (R (R Z4544 u60 60) u103 103) u124 124),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R Z1181 u95 95),(R (R (R Z5569 u60 60) u112 112) u124 124),(R Z1181 u95 95),(R Z1181 u95 95)⟩,⟨Z2164,Z6782,Z2164,Z2164⟩,⟨(R (R Z3182 u46 46) u64 64),(R Z7431 u47 47),(R (R Z3182 u46 46) u64 64),(R (R Z3182 u46 46) u64 64)⟩⟩,⟨⟨(R u68 Z577 68),(R (R Z4808 u78 78) u91 91),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R Z1418 u60 60),Z5954,(R Z1418 u60 60),(R Z1418 u60 60)⟩,⟨(R (R Z2316 u46 46) u47 47),(R Z6913 u46 46),(R (R Z2316 u46 46) u47 47),(R (R Z2316 u46 46) u47 47)⟩,⟨Z3469,Z7568,Z3469,Z3469⟩⟩,⟨⟨(R u65 Z843 65),Z5059,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u65 Z1692 65),Z6322,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u56 Z2672 56),Z7072,(R u56 Z2672 56),(R u56 Z2672 56)⟩,⟨Z3672,(R Z7733 u95 95),Z3672,Z3672⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3735,(R (R (R Z7783 u40 40) u46 46) u95 95),(R u1 Z15 1)⟩,⟨Z917,Z5114,Z917,Z917⟩,⟨(R Z1763 u114 114),Z6402,(R Z1763 u114 114),(R Z1763 u114 114)⟩,⟨(R u53 Z2736 53),(R Z7103 u46 46),(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R u1 Z187 1),(R (R Z4028 u78 78) u114 114),(R u1 Z187 1),(R u1 Z187 1)⟩,⟨Z1101,(R Z5333 u112 112),Z1101,Z1101⟩,⟨Z1969,(R Z6642 u47 47),Z1969,Z1969⟩,⟨(R u121 Z2934 121),(R Z7245 u47 47),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4686 u114 114),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u121 Z1279 121),(R (R Z5699 u60 60) u124 124),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2188,(R Z6826 u47 47),Z2188,Z2188⟩,⟨Z3317,(R Z7462 u40 40),Z3317,Z3317⟩⟩,⟨⟨(R (R u77 Z650 77) u78 78),(R (R (R Z4865 u60 60) u78 78) u124 124),(R (R u77 Z650 77) u78 78),(R (R u77 Z650 77) u78 78)⟩,⟨Z1507,Z6061,Z1507,Z1507⟩,⟨Z2439,(R Z6968 u47 47),Z2439,Z2439⟩,⟨Z3539,(R Z7621 u40 40),Z3539,Z3539⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3786,(R (R Z7834 u40 40) u47 47),(R u65 Z32 65)⟩,⟨Z970,(R Z5182 u114 114),Z970,Z970⟩,⟨Z1818,Z6462,Z1818,Z1818⟩,⟨Z2753,Z7135,Z2753,Z2753⟩⟩,⟨⟨Z254,(R (R Z4180 u60 60) u124 124),Z254,Z254⟩,⟨Z1124,(R (R Z5409 u60 60) u124 124),Z1124,Z1124⟩,⟨(R (R Z2079 u103 103) u120 120),Z6716,(R (R Z2079 u103 103) u120 120),(R (R Z2079 u103 103) u120 120)⟩,⟨(R u57 Z2955 57),(R (R Z7280 u40 40) u47 47),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R Z492 u78 78),(R Z4754 u78 78),(R Z492 u78 78),(R Z492 u78 78)⟩,⟨Z1325,(R (R Z5765 u60 60) u124 124),Z1325,Z1325⟩,⟨Z2226,(R Z6860 u47 47),Z2226,Z2226⟩,⟨Z3375,Z7499,Z3375,Z3375⟩⟩,⟨⟨(R (R Z728 u13 13) u47 47),(R Z4906 u91 91),(R (R Z728 u13 13) u47 47),(R (R Z728 u13 13) u47 47)⟩,⟨(R u96 Z1541 96),Z6130,(R u96 Z1541 96),(R u96 Z1541 96)⟩,⟨(R u57 (R u53 Z2524 53) 57),Z6999,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,⟨Z3583,(R (R Z7656 u46 46) u95 95),Z3583,Z3583⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3829,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u68 Z1010 68),(R Z5210 u91 91),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u68 Z1864 68),(R Z6518 u46 46),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u56 (R u53 Z2807 53) 56),(R Z7168 u46 46),(R u56 (R u53 Z2807 53) 56),(R u56 (R u53 Z2807 53) 56)⟩⟩,⟨⟨Z310,(R (R Z4409 u60 60) u124 124),Z310,Z310⟩,⟨Z1154,(R (R (R Z5500 u60 60) u91 91) u124 124),Z1154,Z1154⟩,⟨(R u121 Z2121 121),Z6741,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u57 (R u53 Z3110 53) 57),Z7413,(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨Z546,(R (R Z4793 u78 78) u114 114),Z546,Z546⟩,⟨Z1351,(R (R Z5836 u60 60) u124 124),Z1351,Z1351⟩,⟨Z2264,(R Z6892 u95 95),Z2264,Z2264⟩,⟨Z3425,Z7529,Z3425,Z3425⟩⟩,⟨⟨Z765,(R (R Z4999 u60 60) u124 124),Z765,Z765⟩,⟨(R u96 Z1643 96),Z6214,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨Z2649,Z7042,Z2649,Z2649⟩,⟨Z3620,(R (R Z7699 u40 40) u95 95),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3876,(R u68 Z162 68),(R u68 Z162 68)⟩,⟨(R u117 Z1059 117),(R (R Z5292 u112 112) u114 114),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R Z1949 u46 46),Z6562,(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R (R u56 (R Z2883 u40 40) 56) u64 64),(R Z7212 u47 47),(R (R u56 (R Z2883 u40 40) 56) u64 64),(R (R u56 (R Z2883 u40 40) 56) u64 64)⟩⟩,⟨⟨(R u68 Z366 68),Z4582,(R u68 Z366 68),(R u68 Z366 68)⟩,⟨(R u56 Z1195 56),(R Z5575 u114 114),(R u56 Z1195 56),(R u56 Z1195 56)⟩,⟨Z2171,(R Z6790 u47 47),Z2171,Z2171⟩,⟨(R u128 Z3198 128),Z7436,(R u128 Z3198 128),(R u128 Z3198 128)⟩⟩,⟨⟨(R u68 Z586 68),(R Z4814 u78 78),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R u96 Z1432 96),Z5974,(R u96 Z1432 96),(R u96 Z1432 96)⟩,⟨(R (R Z2321 u13 13) u47 47),Z6933,(R (R Z2321 u13 13) u47 47),(R (R Z2321 u13 13) u47 47)⟩,⟨Z3488,Z7576,Z3488,Z3488⟩⟩,⟨⟨(R u65 Z854 65),(R Z5073 u91 91),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1706,(R Z6340 u47 47),Z1706,Z1706⟩,⟨(R Z2690 u60 60),(R Z7078 u46 46),(R Z2690 u60 60),(R Z2690 u60 60)⟩,⟨Z3680,(R Z7739 u95 95),Z3680,Z3680⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3741,(R (R Z7788 u47 47) u95 95),(R u65 Z20 65)⟩,⟨Z938,(R Z5146 u103 103),Z938,Z938⟩,⟨Z1782,Z6418,Z1782,Z1782⟩,⟨(R u117 Z2740 117),(R Z7114 u46 46),(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R u65 Z208 65),(R (R (R Z4039 u60 60) u78 78) u124 124),(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1108,(R (R Z5360 u60 60) u124 124),Z1108,Z1108⟩,⟨Z1973,(R (R Z6658 u40 40) u46 46),Z1973,Z1973⟩,⟨(R u121 Z2939 121),(R Z7253 u46 46),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z440,Z4702,Z440,Z440⟩,⟨Z1299,(R (R (R Z5714 u60 60) u103 103) u124 124),Z1299,Z1299⟩,⟨(R Z2212 u47 47),(R Z6836 u47 47),(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨Z3333,(R Z7470 u46 46),Z3333,Z3333⟩⟩,⟨⟨Z666,(R (R (R Z4880 u60 60) u78 78) u124 124),Z666,Z666⟩,⟨Z1517,(R Z6077 u40 40),Z1517,Z1517⟩,⟨(R (R Z2448 u103 103) u112 112),(R Z6973 u95 95),(R (R Z2448 u103 103) u112 112),(R (R Z2448 u103 103) u112 112)⟩,⟨Z3547,(R Z7634 u95 95),Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3794,(R (R Z7840 u40 40) u47 47),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u4 Z980 4),(R (R Z5191 u60 60) u124 124),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u4 Z1833 4),(R Z6471 u40 40),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u56 (R u53 Z2757 53) 56),(R Z7143 u95 95),(R u56 (R u53 Z2757 53) 56),(R u56 (R u53 Z2757 53) 56)⟩⟩,⟨⟨(R Z276 u78 78),(R (R Z4241 u60 60) u124 124),(R Z276 u78 78),(R Z276 u78 78)⟩,⟨Z1128,(R (R (R Z5428 u60 60) u91 91) u124 124),Z1128,Z1128⟩,⟨Z2083,(R Z6725 u40 40),Z2083,Z2083⟩,⟨(R u121 Z2982 121),(R Z7290 u47 47),(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨Z514,(R Z4766 u78 78),Z514,Z514⟩,⟨Z1330,(R (R Z5786 u60 60) u124 124),Z1330,Z1330⟩,⟨Z2236,(R (R Z6870 u40 40) u46 46),Z2236,Z2236⟩,⟨Z3384,Z7507,Z3384,Z3384⟩⟩,⟨⟨(R u77 Z733 77),(R Z4922 u91 91),(R u77 Z733 77),(R u77 Z733 77)⟩,⟨Z1565,Z6150,Z1565,Z1565⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z7007 u95 95),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3589,(R (R Z7674 u40 40) u46 46),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u4 Z143 4),Z3833,(R u4 Z143 4),(R u4 Z143 4)⟩,⟨(R u68 Z1016 68),(R Z5221 u91 91),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u53 Z1885 53),Z6537,(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u53 Z2818 53),Z7191,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R Z330 u103 103),(R (R Z4501 u60 60) u124 124),(R Z330 u103 103),(R Z330 u103 103)⟩,⟨Z1165,(R (R Z5529 u60 60) u124 124),Z1165,Z1165⟩,⟨(R u121 Z2128 121),Z6746,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u121 (R u117 Z3136 117) 121),(R Z7419 u46 46),(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨(R u4 Z555 4),(R Z4798 u78 78),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1364,(R (R (R Z5851 u60 60) u112 112) u124 124),Z1364,Z1364⟩,⟨Z2272,(R Z6898 u47 47),Z2272,Z2272⟩,⟨Z3451,(R Z7540 u40 40),Z3451,Z3451⟩⟩,⟨⟨(R Z779 u32 32),(R (R Z5033 u60 60) u124 124),(R Z779 u32 32),(R Z779 u32 32)⟩,⟨(R u96 Z1649 96),Z6294,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨Z2660,Z7048,Z2660,Z2660⟩,⟨Z3639,(R Z7706 u40 40),Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3880,(R u68 Z166 68),(R u68 Z166 68)⟩,⟨(R u117 Z1067 117),(R Z5302 u114 114),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1954,(R (R Z6586 u46 46) u95 95),Z1954,Z1954⟩,⟨(R u57 Z2918 57),(R Z7223 u46 46),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u68 Z373 68),(R (R Z4610 u60 60) u124 124),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨(R u96 Z1213 96),(R (R Z5585 u60 60) u124 124),(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨Z2176,Z6798,Z2176,Z2176⟩,⟨Z3211,(R Z7441 u47 47),Z3211,Z3211⟩⟩,⟨⟨(R u68 Z592 68),(R Z4825 u78 78),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1469,Z5990,Z1469,Z1469⟩,⟨(R u77 Z2330 77),Z6938,(R u77 Z2330 77),(R u77 Z2330 77)⟩,⟨Z3496,Z7586,Z3496,Z3496⟩⟩,⟨⟨Z882,Z5080,Z882,Z882⟩,⟨Z1729,Z6358,Z1729,Z1729⟩,⟨(R (R Z2716 u114 114) u124 124),Z7083,(R (R Z2716 u114 114) u124 124),(R (R Z2716 u114 114) u124 124)⟩,⟨Z3686,(R Z7754 u40 40),Z3686,Z3686⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3718,(R Z7764 u46 46),(R u1 Z8 1)⟩,⟨Z895,Z5087,Z895,Z895⟩,⟨Z1739,(R Z6377 u40 40),Z1739,Z1739⟩,⟨(R u53 Z2725 53),(R Z7089 u40 40),(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R u68 Z171 68),Z3885,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1087,(R (R Z5311 u60 60) u124 124),Z1087,Z1087⟩,⟨Z1962,Z6610,Z1962,Z1962⟩,⟨(R u57 Z2927 57),(R Z7232 u40 40),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨Z387,(R (R Z4639 u60 60) u124 124),Z387,Z387⟩,⟨Z1235,(R (R Z5669 u60 60) u124 124),Z1235,Z1235⟩,⟨Z2181,(R Z6809 u95 95),Z2181,Z2181⟩,⟨(R Z3237 u47 47),(R Z7450 u47 47),(R Z3237 u47 47),(R Z3237 u47 47)⟩⟩,⟨⟨(R u77 Z641 77),(R Z4848 u78 78),(R u77 Z641 77),(R u77 Z641 77)⟩,⟨(R u77 Z1479 77),(R Z6014 u46 46),(R u77 Z1479 77),(R u77 Z1479 77)⟩,⟨Z2380,Z6944,Z2380,Z2380⟩,⟨Z3505,Z7595,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3762,(R Z7806 u40 40),(R u65 Z25 65)⟩,⟨Z950,Z5170,Z950,Z950⟩,⟨Z1799,(R Z6434 u46 46),Z1799,Z1799⟩,⟨(R u117 Z2745 117),(R Z7124 u46 46),(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u77 (R u65 Z219 65) 77),Z4122,(R u77 (R u65 Z219 65) 77),(R u77 (R u65 Z219 65) 77)⟩,⟨Z1116,Z5381,Z1116,Z1116⟩,⟨(R (R Z1998 u40 40) u47 47),(R Z6674 u46 46),(R (R Z1998 u40 40) u47 47),(R (R Z1998 u40 40) u47 47)⟩,⟨(R u121 Z2944 121),(R (R Z7262 u47 47) u95 95),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z466,(R (R Z4728 u60 60) u124 124),Z466,Z466⟩,⟨Z1311,(R (R (R (R Z5735 u60 60) u103 103) u112 112) u124 124),Z1311,Z1311⟩,⟨Z2219,(R Z6845 u47 47),Z2219,Z2219⟩,⟨Z3352,(R Z7477 u40 40),Z3352,Z3352⟩⟩,⟨⟨(R (R Z677 u13 13) u46 46),(R (R (R (R Z4891 u60 60) u78 78) u114 114) u124 124),(R (R Z677 u13 13) u46 46),(R (R Z677 u13 13) u46 46)⟩,⟨(R u96 Z1527 96),Z6094,(R u96 Z1527 96),(R u96 Z1527 96)⟩,⟨(R (R (R (R Z2475 u40 40) u46 46) u47 47) u64 64),Z6980,(R (R (R (R Z2475 u40 40) u46 46) u47 47) u64 64),(R (R (R (R Z2475 u40 40) u46 46) u47 47) u64 64)⟩,⟨Z3572,Z7645,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3806,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u4 Z989 4),Z5199,(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u68 Z1853 68),Z6486,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u53 Z2762 53),Z7156,(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨Z289,Z4252,Z289,Z289⟩,⟨Z1135,(R Z5473 u91 91),Z1135,Z1135⟩,⟨(R u57 Z2095 57),Z6734,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u57 Z3012 57),(R Z7402 u95 95),(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨Z526,(R Z4783 u78 78),Z526,Z526⟩,⟨Z1337,(R (R Z5808 u60 60) u124 124),Z1337,Z1337⟩,⟨Z2241,(R (R Z6878 u46 46) u47 47),Z2241,Z2241⟩,⟨Z3413,(R Z7518 u46 46),Z3413,Z3413⟩⟩,⟨⟨(R u77 Z742 77),(R (R Z4949 u60 60) u124 124),(R u77 Z742 77),(R u77 Z742 77)⟩,⟨Z1570,Z6182,Z1570,Z1570⟩,⟨Z2623,(R (R Z7024 u40 40) u47 47),Z2623,Z2623⟩,⟨Z3601,(R Z7683 u46 46),Z3601,Z3601⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3854,(R u4 Z154 4),(R u4 Z154 4)⟩,⟨(R u53 Z1032 53),(R Z5263 u103 103),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u117 Z1914 117),Z6549,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u117 Z2843 117),(R Z7198 u46 46),(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u4 Z339 4),(R (R (R Z4541 u60 60) u103 103) u124 124),(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1178,(R (R Z5556 u60 60) u124 124),Z1178,Z1178⟩,⟨(R Z2159 u46 46),(R Z6761 u47 47),(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨(R (R Z3179 u46 46) u64 64),(R Z7428 u40 40),(R (R Z3179 u46 46) u64 64),(R (R Z3179 u46 46) u64 64)⟩⟩,⟨⟨(R u4 Z564 4),(R (R Z4804 u78 78) u91 91),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1397,(R (R Z5867 u60 60) u124 124),Z1397,Z1397⟩,⟨(R (R Z2293 u112 112) u124 124),Z6907,(R (R Z2293 u112 112) u124 124),(R (R Z2293 u112 112) u124 124)⟩,⟨Z3462,(R Z7562 u46 46),Z3462,Z3462⟩⟩,⟨⟨Z811,(R (R Z5055 u60 60) u124 124),Z811,Z811⟩,⟨Z1659,Z6310,Z1659,Z1659⟩,⟨(R u56 Z2667 56),Z7069,(R u56 Z2667 56),(R u56 Z2667 56)⟩,⟨Z3649,(R (R Z7727 u46 46) u47 47),Z3649,Z3649⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3729,(R (R Z7776 u40 40) u95 95),(R u1 Z12 1)⟩,⟨(R Z914 u114 114),(R Z5101 u91 91),(R Z914 u114 114),(R Z914 u114 114)⟩,⟨Z1760,(R Z6386 u46 46),Z1760,Z1760⟩,⟨(R u53 Z2731 53),Z7097,(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨Z175,(R Z3988 u78 78),Z175,Z175⟩,⟨Z1098,(R Z5329 u103 103),Z1098,Z1098⟩,⟨Z1966,(R Z6630 u40 40),Z1966,Z1966⟩,⟨(R u121 Z2931 121),(R Z7242 u40 40),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u65 Z421 65),(R (R (R Z4663 u60 60) u112 112) u124 124),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u121 Z1268 121),(R (R (R Z5690 u60 60) u112 112) u124 124),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2185,(R Z6823 u40 40),Z2185,Z2185⟩,⟨(R Z3263 u95 95),(R (R Z7458 u47 47) u95 95),(R Z3263 u95 95),(R Z3263 u95 95)⟩⟩,⟨⟨(R (R u77 Z647 77) u78 78),(R (R Z4858 u78 78) u103 103),(R (R u77 Z647 77) u78 78),(R (R u77 Z647 77) u78 78)⟩,⟨Z1500,Z6046,Z1500,Z1500⟩,⟨(R (R Z2397 u78 78) u112 112),Z6964,(R (R Z2397 u78 78) u112 112),(R (R Z2397 u78 78) u112 112)⟩,⟨Z3534,(R Z7618 u40 40),Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3778,(R Z7821 u40 40),(R u65 Z29 65)⟩,⟨(R Z967 u91 91),(R Z5176 u112 112),(R Z967 u91 91),(R Z967 u91 91)⟩,⟨Z1815,Z6453,Z1815,Z1815⟩,⟨(R u117 Z2750 117),(R Z7131 u40 40),(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨Z249,Z4150,Z249,Z249⟩,⟨Z1121,(R Z5401 u112 112),Z1121,Z1121⟩,⟨(R Z2003 u47 47),(R (R Z6690 u46 46) u47 47),(R Z2003 u47 47),(R Z2003 u47 47)⟩,⟨(R u57 Z2952 57),(R Z7274 u46 46),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R Z488 u78 78),(R Z4750 u78 78),(R Z488 u78 78),(R Z488 u78 78)⟩,⟨Z1319,(R (R (R Z5751 u60 60) u103 103) u124 124),Z1319,Z1319⟩,⟨Z2223,(R (R Z6853 u47 47) u95 95),Z2223,Z2223⟩,⟨Z3359,(R Z7484 u46 46),Z3359,Z3359⟩⟩,⟨⟨Z713,(R (R (R Z4902 u60 60) u78 78) u124 124),Z713,Z713⟩,⟨Z1535,Z6118,Z1535,Z1535⟩,⟨Z2507,(R Z6995 u40 40),Z2507,Z2507⟩,⟨Z3579,(R Z7649 u47 47),Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3826,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u68 Z1004 68),Z5206,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u68 Z1860 68),Z6506,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u117 Z2789 117),(R Z7163 u46 46),(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨Z302,(R (R (R Z4358 u60 60) u91 91) u124 124),Z302,Z302⟩,⟨Z1151,(R (R Z5493 u91 91) u112 112),Z1151,Z1151⟩,⟨(R u121 Z2115 121),Z6738,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u121 Z3036 121),Z7409,(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R Z543 u91 91),(R Z4789 u78 78),(R Z543 u91 91),(R Z543 u91 91)⟩,⟨Z1346,(R (R (R Z5825 u60 60) u114 114) u124 124),Z1346,Z1346⟩,⟨Z2249,Z6888,Z2249,Z2249⟩,⟨Z3420,Z7526,Z3420,Z3420⟩⟩,⟨⟨(R Z756 u95 95),(R (R (R Z4963 u60 60) u91 91) u124 124),(R Z756 u95 95),(R Z756 u95 95)⟩,⟨(R Z1574 u32 32),Z6202,(R Z1574 u32 32),(R Z1574 u32 32)⟩,⟨Z2645,(R Z7032 u46 46),Z2645,Z2645⟩,⟨Z3610,(R Z7693 u46 46),Z3610,Z3610⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3873,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨(R u117 Z1053 117),(R (R Z5282 u60 60) u124 124),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R (R Z1945 u40 40) u46 46),(R Z6557 u47 47),(R (R Z1945 u40 40) u46 46),(R (R Z1945 u40 40) u46 46)⟩,⟨(R (R u56 (R Z2880 u40 40) 56) u64 64),Z7205,(R (R u56 (R Z2880 u40 40) 56) u64 64),(R (R u56 (R Z2880 u40 40) 56) u64 64)⟩⟩,⟨⟨(R u4 Z351 4),(R (R Z4577 u60 60) u124 124),(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1182,(R Z5570 u112 112),Z1182,Z1182⟩,⟨Z2166,(R Z6784 u95 95),Z2166,Z2166⟩,⟨(R Z3183 u46 46),Z7432,(R Z3183 u46 46),(R Z3183 u46 46)⟩⟩,⟨⟨(R u68 Z580 68),(R (R (R (R Z4810 u60 60) u78 78) u91 91) u124 124),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R (R Z1419 u32 32) u60 60),Z5958,(R (R Z1419 u32 32) u60 60),(R (R Z1419 u32 32) u60 60)⟩,⟨(R (R (R Z2318 u13 13) u46 46) u47 47),(R Z6914 u47 47),(R (R (R Z2318 u13 13) u46 46) u47 47),(R (R (R Z2318 u13 13) u46 46) u47 47)⟩,⟨Z3470,(R Z7572 u40 40),Z3470,Z3470⟩⟩,⟨⟨(R u65 Z845 65),(R (R Z5070 u60 60) u124 124),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u65 Z1694 65),(R Z6326 u40 40),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u56 Z2673 56),(R Z7073 u95 95),(R u56 Z2673 56),(R u56 Z2673 56)⟩,⟨Z3674,(R (R Z7735 u40 40) u95 95),Z3674,Z3674⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3737,(R (R (R Z7784 u40 40) u47 47) u95 95),(R u1 Z16 1)⟩,⟨Z922,(R (R Z5135 u60 60) u124 124),Z922,Z922⟩,⟨(R Z1764 u114 114),Z6406,(R Z1764 u114 114),(R Z1764 u114 114)⟩,⟨(R u117 Z2737 117),Z7108,(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R u65 Z202 65),(R Z4032 u78 78),(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1103,(R (R Z5337 u60 60) u124 124),Z1103,Z1103⟩,⟨Z1970,Z6646,Z1970,Z1970⟩,⟨(R u121 Z2936 121),(R Z7248 u95 95),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4697 u60 60) u124 124),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u121 Z1280 121),(R (R Z5705 u60 60) u124 124),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2189,Z6829,Z2189,Z2189⟩,⟨Z3319,(R Z7464 u46 46),Z3319,Z3319⟩⟩,⟨⟨(R u77 Z651 77),(R (R Z4870 u78 78) u114 114),(R u77 Z651 77),(R u77 Z651 77)⟩,⟨Z1508,Z6062,Z1508,Z1508⟩,⟨Z2440,Z6969,Z2440,Z2440⟩,⟨Z3540,(R (R Z7627 u46 46) u47 47),Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3787,(R Z7835 u40 40),(R u65 Z33 65)⟩,⟨(R u4 Z973 4),(R (R Z5184 u60 60) u124 124),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u4 Z1822 4),Z6466,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u56 (R u53 Z2754 53) 56),(R (R Z7139 u40 40) u95 95),(R u56 (R u53 Z2754 53) 56),(R u56 (R u53 Z2754 53) 56)⟩⟩,⟨⟨Z264,Z4182,Z264,Z264⟩,⟨Z1125,(R (R Z5415 u60 60) u124 124),Z1125,Z1125⟩,⟨(R (R (R Z2080 u103 103) u112 112) u120 120),Z6718,(R (R (R Z2080 u103 103) u112 112) u120 120),(R (R (R Z2080 u103 103) u112 112) u120 120)⟩,⟨(R u57 Z2956 57),(R Z7281 u40 40),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨Z493,(R (R Z4761 u78 78) u112 112),Z493,Z493⟩,⟨Z1326,(R (R (R Z5771 u60 60) u112 112) u124 124),Z1326,Z1326⟩,⟨Z2228,(R Z6865 u46 46),Z2228,Z2228⟩,⟨Z3376,Z7501,Z3376,Z3376⟩⟩,⟨⟨(R (R Z729 u13 13) u47 47),(R (R Z4918 u60 60) u124 124),(R (R Z729 u13 13) u47 47),(R (R Z729 u13 13) u47 47)⟩,⟨Z1544,Z6138,Z1544,Z1544⟩,⟨(R u57 (R u53 Z2525 53) 57),(R (R Z7003 u40 40) u95 95),(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,⟨Z3585,(R (R Z7657 u47 47) u95 95),Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3830,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u68 Z1012 68),(R Z5214 u91 91),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z1871,(R Z6522 u47 47),Z1871,Z1871⟩,⟨(R u56 (R u53 Z2808 53) 56),Z7188,(R u56 (R u53 Z2808 53) 56),(R u56 (R u53 Z2808 53) 56)⟩⟩,⟨⟨Z321,(R (R Z4410 u60 60) u124 124),Z321,Z321⟩,⟨Z1155,(R Z5501 u91 91),Z1155,Z1155⟩,⟨(R u121 Z2123 121),(R Z6742 u40 40),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 (R u53 Z3116 53) 57),(R Z7414 u95 95),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R u4 Z548 4),(R Z4794 u78 78),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1358,(R (R (R (R Z5840 u60 60) u112 112) u114 114) u124 124),Z1358,Z1358⟩,⟨(R Z2266 u60 60),(R Z6895 u40 40),(R Z2266 u60 60),(R Z2266 u60 60)⟩,⟨Z3427,(R (R Z7533 u40 40) u95 95),Z3427,Z3427⟩⟩,⟨⟨Z767,(R (R (R Z5009 u60 60) u103 103) u124 124),Z767,Z767⟩,⟨(R u128 (R u96 Z1645 96) 128),(R Z6218 u46 46),(R u128 (R u96 Z1645 96) 128),(R u128 (R u96 Z1645 96) 128)⟩,⟨Z2657,Z7043,Z2657,Z2657⟩,⟨Z3632,(R (R Z7701 u46 46) u95 95),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3877,(R u68 Z163 68),(R u68 Z163 68)⟩,⟨(R u117 Z1062 117),(R Z5293 u112 112),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R (R Z1950 u40 40) u46 46),(R Z6570 u95 95),(R (R Z1950 u40 40) u46 46),(R (R Z1950 u40 40) u46 46)⟩,⟨(R u57 Z2914 57),Z7217,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u68 Z367 68),(R Z4596 u112 112),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨(R u56 Z1198 56),(R Z5576 u114 114),(R u56 Z1198 56),(R u56 Z1198 56)⟩,⟨Z2173,Z6791,Z2173,Z2173⟩,⟨(R u128 Z3199 128),(R Z7438 u40 40),(R u128 Z3199 128),(R u128 Z3199 128)⟩⟩,⟨⟨(R u68 Z587 68),(R (R Z4819 u78 78) u112 112),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R (R Z1444 u91 91) u124 124),Z5982,(R (R Z1444 u91 91) u124 124),(R (R Z1444 u91 91) u124 124)⟩,⟨Z2322,Z6934,Z2322,Z2322⟩,⟨Z3489,Z7578,Z3489,Z3489⟩⟩,⟨⟨Z859,Z5074,Z859,Z859⟩,⟨Z1712,Z6342,Z1712,Z1712⟩,⟨(R (R (R Z2713 u114 114) u120 120) u124 124),(R Z7079 u47 47),(R (R (R Z2713 u114 114) u120 120) u124 124),(R (R (R Z2713 u114 114) u120 120) u124 124)⟩,⟨Z3682,(R Z7742 u40 40),Z3682,Z3682⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3756,(R (R (R Z7791 u46 46) u47 47) u95 95),(R u65 Z21 65)⟩,⟨Z940,(R Z5147 u103 103),Z940,Z940⟩,⟨Z1787,Z6422,Z1787,Z1787⟩,⟨(R u117 Z2741 117),Z7116,(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R u77 (R u65 Z212 65) 77),(R (R (R Z4040 u60 60) u78 78) u124 124),(R u77 (R u65 Z212 65) 77),(R u77 (R u65 Z212 65) 77)⟩,⟨Z1110,(R Z5365 u103 103),Z1110,Z1110⟩,⟨Z1974,(R (R Z6660 u40 40) u46 46),Z1974,Z1974⟩,⟨(R u121 Z2940 121),(R Z7254 u47 47),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z459,Z4706,Z459,Z459⟩,⟨Z1300,(R (R (R Z5722 u60 60) u103 103) u124 124),Z1300,Z1300⟩,⟨(R Z2214 u47 47),(R Z6839 u95 95),(R Z2214 u47 47),(R Z2214 u47 47)⟩,⟨Z3335,Z7472,Z3335,Z3335⟩⟩,⟨⟨Z669,(R Z4882 u78 78),Z669,Z669⟩,⟨Z1518,(R Z6078 u40 40),Z1518,Z1518⟩,⟨(R (R Z2449 u103 103) u112 112),(R Z6976 u40 40),(R (R Z2449 u103 103) u112 112),(R (R Z2449 u103 103) u112 112)⟩,⟨Z3548,(R Z7637 u40 40),Z3548,Z3548⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3795,(R (R Z7843 u46 46) u47 47),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u4 Z982 4),Z5192,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u4 Z1834 4),Z6474,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u53 Z2758 53),(R Z7146 u40 40),(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨Z277,(R (R Z4242 u60 60) u124 124),Z277,Z277⟩,⟨Z1129,(R Z5429 u91 91),Z1129,Z1129⟩,⟨(R u57 Z2086 57),Z6726,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R (R Z2998 u114 114) u124 124),Z7398,(R (R Z2998 u114 114) u124 124),(R (R Z2998 u114 114) u124 124)⟩⟩,⟨⟨Z515,(R Z4767 u78 78),Z515,Z515⟩,⟨Z1331,(R (R Z5787 u60 60) u124 124),Z1331,Z1331⟩,⟨Z2237,(R (R Z6871 u40 40) u47 47),Z2237,Z2237⟩,⟨Z3385,(R Z7509 u47 47),Z3385,Z3385⟩⟩,⟨⟨(R u77 Z735 77),Z4925,(R u77 Z735 77),(R u77 Z735 77)⟩,⟨Z1566,(R Z6154 u46 46),Z1566,Z1566⟩,⟨Z2576,(R Z7010 u40 40),Z2576,Z2576⟩,⟨Z3591,(R (R Z7675 u40 40) u47 47),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3835,(R u4 Z144 4),(R u4 Z144 4)⟩,⟨Z1018,(R (R Z5232 u60 60) u124 124),Z1018,Z1018⟩,⟨(R u53 Z1887 53),Z6538,(R u53 Z1887 53),(R u53 Z1887 53)⟩,⟨(R u53 Z2819 53),(R Z7193 u95 95),(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R Z332 u103 103),(R (R Z4502 u60 60) u124 124),(R Z332 u103 103),(R Z332 u103 103)⟩,⟨Z1167,(R (R (R Z5539 u60 60) u103 103) u124 124),Z1167,Z1167⟩,⟨Z2131,Z6754,Z2131,Z2131⟩,⟨(R u121 (R u117 Z3142 117) 121),Z7421,(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨(R u4 Z557 4),(R (R Z4799 u78 78) u91 91),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1365,(R (R (R Z5854 u60 60) u114 114) u124 124),Z1365,Z1365⟩,⟨(R (R Z2289 u112 112) u124 124),Z6902,(R (R Z2289 u112 112) u124 124),(R (R Z2289 u112 112) u124 124)⟩,⟨Z3452,(R (R Z7553 u40 40) u46 46),Z3452,Z3452⟩⟩,⟨⟨(R Z784 u32 32),(R (R (R Z5039 u60 60) u112 112) u124 124),(R Z784 u32 32),(R Z784 u32 32)⟩,⟨(R u128 (R u96 Z1650 96) 128),Z6298,(R u128 (R u96 Z1650 96) 128),(R u128 (R u96 Z1650 96) 128)⟩,⟨Z2661,(R Z7049 u46 46),Z2661,Z2661⟩,⟨Z3641,(R (R Z7719 u40 40) u46 46),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3881,(R u68 Z167 68),(R u68 Z167 68)⟩,⟨(R u117 Z1069 117),(R (R Z5304 u60 60) u124 124),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z1955,(R (R Z6590 u47 47) u95 95),Z1955,Z1955⟩,⟨(R u57 Z2920 57),(R Z7224 u47 47),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u68 Z377 68),(R (R Z4611 u60 60) u124 124),(R u68 Z377 68),(R u68 Z377 68)⟩,⟨(R u96 Z1216 96),Z5586,(R u96 Z1216 96),(R u96 Z1216 96)⟩,⟨Z2177,(R Z6800 u40 40),Z2177,Z2177⟩,⟨(R (R Z3232 u47 47) u64 64),Z7442,(R (R Z3232 u47 47) u64 64),(R (R Z3232 u47 47) u64 64)⟩⟩,⟨⟨(R u77 Z637 77),(R (R Z4838 u78 78) u103 103),(R u77 Z637 77),(R u77 Z637 77)⟩,⟨(R Z1470 u13 13),Z5998,(R Z1470 u13 13),(R Z1470 u13 13)⟩,⟨(R u77 Z2334 77),(R Z6940 u40 40),(R u77 Z2334 77),(R u77 Z2334 77)⟩,⟨Z3498,(R Z7588 u95 95),Z3498,Z3498⟩⟩,⟨⟨Z885,(R Z5081 u112 112),Z885,Z885⟩,⟨Z1734,Z6361,Z1734,Z1734⟩,⟨(R (R Z2717 u120 120) u124 124),Z7084,(R (R Z2717 u120 120) u124 124),(R (R Z2717 u120 120) u124 124)⟩,⟨Z3708,(R (R Z7755 u40 40) u46 46),Z3708,Z3708⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36337 ok36337)
