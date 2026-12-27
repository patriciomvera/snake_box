import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H1_R1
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
private def s22659 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 837764095133827116) (lf 286725) (lf 286725)) (node (lf 15637881001) (lf 1022399588314824718) (lf 15637881001) (lf 15637881001)) (node (lf 12544308434414017740820) (lf 999877188910546958) (lf 12544308434414017740820) (lf 12544308434414017740820)) (lf 3416479)) (node (node (lf 5167521805) (lf 8322285614) (lf 5167521805) (lf 5167521805)) (node (lf 134702591025317) (lf 1022439172210409508) (lf 134702591025317) (lf 134702591025317)) (node (lf 1810650) (lf 693636810013884438) (lf 1810650) (lf 1810650)) (lf 3260753)) (node (node (lf 1677910037) (lf 8456699958) (lf 1677910037) (lf 1677910037)) (node (lf 1564849) (lf 5903597691702104670220) (lf 1564849) (lf 1564849)) (node (lf 66527500738633) (lf 828746997858500634) (lf 66527500738633) (lf 66527500738633)) (lf 3473791)) (node (node (lf 6375563279) (lf 125352379449428) (lf 6375563279) (lf 6375563279)) (node (lf 14698504387) (lf 990900779068473356) (lf 14698504387) (lf 14698504387)) (node (lf 2007267) (lf 8191147093527231856678) (lf 2007267) (lf 2007267)) (lf 9060483156))) (node (node (node (lf 7158066364012550996100) (lf 94566053838892) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 90673421238059478307651620) (lf 1022425976996937748) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 119311441649815) (lf 8191029990041315360788) (lf 119311441649815) (lf 119311441649815)) (lf 3162391)) (node (node (lf 2214731791) (lf 837768494790950964) (lf 2214731791) (lf 2214731791)) (node (lf 1515577) (lf 1044959919931719728) (lf 1515577) (lf 1515577)) (node (lf 14967062742) (lf 8191075027137100775446) (lf 14967062742) (lf 14967062742)) (lf 3440987)) (node (node (lf 14563877013) (lf 981886981670387770) (lf 14563877013) (lf 14563877013)) (node (lf 97926681115941660810297348) (lf 7010429357724455305228) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 811051) (lf 6789149504627947126816) (lf 811051) (lf 811051)) (lf 98964972404782)) (node (node (lf 12013854883) (lf 1026938370838528086) (lf 12013854883) (lf 12013854883)) (node (lf 130306960662733) (lf 6789077437138304417806) (lf 130306960662733) (lf 130306960662733)) (node (lf 8121131109) (lf 972874282441343024) (lf 8121131109) (lf 8121131109)) (lf 125353251864672))) (node (node (node (lf 1630343) (lf 102258474139694) (lf 1630343) (lf 1630343)) (node (lf 26941189316623) (lf 1022413882771505178) (lf 26941189316623) (lf 26941189316623)) (node (lf 66526963769431) (lf 8560009907512451268628) (lf 66526963769431) (lf 66526963769431)) (lf 3457327)) (node (node (lf 11879587985) (lf 98964100350004) (lf 11879587985) (lf 11879587985)) (node (lf 105015911276699) (lf 138003608223804) (lf 105015911276699) (lf 105015911276699)) (node (lf 1859747) (lf 990893083158052886) (lf 1859747) (lf 1859747)) (lf 3424615)) (node (node (lf 119859250946194) (lf 963882476215369804) (lf 119859250946194) (lf 119859250946194)) (node (lf 8486466154191170060422) (lf 6493974566855176880140) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 8389501005) (lf 120957016965152) (lf 8389501005) (lf 8389501005)) (lf 1035926877187244037)) (node (node (lf 8412526040113556504708) (lf 125352379449440) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 14966939847) (lf 7231817309306648477710) (lf 14966939847) (lf 14966939847)) (node (lf 8523800679) (lf 972881979022753852) (lf 8523800679) (lf 8523800679)) (lf 125352782102535))) (node (node (node (lf 1384601) (lf 112158508154926) (lf 1384601) (lf 1384601)) (node (lf 3959873587) (lf 1022424878290599968) (lf 3959873587) (lf 3959873587)) (node (lf 12765696388194831515674) (lf 882786895388966932) (lf 12765696388194831515674) (lf 12765696388194831515674)) (lf 3522875)) (node (node (lf 5704458261) (lf 6443139126) (lf 5704458261) (lf 5704458261)) (node (lf 8389107757) (lf 1022439174492110918) (lf 8389107757) (lf 8389107757)) (node (lf 1892455) (lf 8560289131788860375062) (lf 1892455) (lf 1892455)) (lf 3449251)) (node (node (lf 1279055281267048460) (lf 112158642733132) (lf 1279055281267048460) (lf 1279055281267048460)) (node (lf 14027399365) (lf 7674638245168773726220) (lf 14027399365) (lf 14027399365)) (node (lf 1941681) (lf 8191327234213792120864) (lf 1941681) (lf 1941681)) (lf 8926511158)) (node (node (lf 7046766631) (lf 1022398488668962828) (lf 7046766631) (lf 7046766631)) (node (lf 14027432137) (lf 8560009904213916385294) (lf 14027432137) (lf 14027432137)) (node (lf 1007707) (lf 8191327250706466537534) (lf 1007707) (lf 1007707)) (lf 94566053429292)))) (node (node (node (node (lf 1204357) (lf 918828890439909420) (lf 1204357) (lf 1204357)) (node (lf 3959808043) (lf 1022425976594284558) (lf 3959808043) (lf 3959808043)) (node (lf 52232775720983) (lf 8191210130727875624974) (lf 52232775720983) (lf 52232775720983)) (lf 3178761)) (node (node (lf 112711552868493) (lf 125352782102574) (lf 112711552868493) (lf 112711552868493)) (node (lf 9002839869819446395028) (lf 1022424878693253158) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1826911) (lf 7674539171474529533974) (lf 1826911) (lf 1826911)) (lf 3424597)) (node (node (lf 2214797333) (lf 963872580610719802) (lf 2214797333) (lf 2214797333)) (node (lf 1515681) (lf 639588116927201292) (lf 1515681) (lf 1515681)) (node (lf 13282196222757233557544) (lf 936833390257602586) (lf 13282196222757233557544) (lf 13282196222757233557544)) (lf 94566925910060)) (node (node (lf 6375858199) (lf 126452293746772) (lf 6375858199) (lf 6375858199)) (node (lf 42336231399437) (lf 1044956069225103372) (lf 42336231399437) (lf 42336231399437)) (node (lf 2023651) (lf 8560118003799113007142) (lf 2023651) (lf 2023651)) (lf 8456404997))) (node (node (node (lf 565253) (lf 1026915281362780204) (lf 565253) (lf 565253)) (node (lf 97318390292621) (lf 1130525562193559572) (lf 97318390292621) (lf 97318390292621)) (node (lf 135804653068487) (lf 693635710502256660) (lf 135804653068487) (lf 135804653068487)) (lf 3490077)) (node (node (lf 3288473613) (lf 918833288083767348) (lf 3288473613) (lf 3288473613)) (node (lf 11511025036863824265240) (lf 1022435875017654328) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 53332287299617) (lf 7010501420816051503126) (lf 53332287299617) (lf 53332287299617)) (lf 3318163)) (node (node (lf 1269787) (lf 102262635233338) (lf 1269787) (lf 1269787)) (node (lf 8412634141899923931268) (lf 5682272791614206427148) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1941707) (lf 792721499374354464) (lf 1941707) (lf 1941707)) (lf 8926167086)) (node (node (lf 55528894341157) (lf 117656200872022) (lf 55528894341157) (lf 55528894341157)) (node (lf 130306960629901) (lf 7305586271203111387150) (lf 130306960629901) (lf 130306960629901)) (node (lf 8389566549) (lf 990896383437815856) (lf 8389566549) (lf 8389566549)) (lf 8053850117))) (node (node (node (lf 1106053) (lf 8053506094) (lf 1106053) (lf 1106053)) (node (lf 91277957943849737030778894) (lf 1022425977399590938) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 103972048106303450790821912) (lf 7231862348601457147924) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (lf 3391797)) (node (node (lf 1812127763) (lf 98964368982068) (lf 1812127763) (lf 1812127763)) (node (lf 1126004372998078618) (lf 120959030550590) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 107598678076773038304280612) (lf 999881586957058070) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3359083)) (node (node (lf 2214813717) (lf 112158239785036) (lf 2214813717) (lf 2214813717)) (node (lf 5973286983) (lf 7674566187574735667212) (lf 5973286983) (lf 5973286983)) (node (lf 1941709) (lf 7969849211738563002400) (lf 1941709) (lf 1941709)) (lf 98965107179572)) (node (node (lf 88859811084653856798556166) (lf 126452159529056) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 114362766901390) (lf 990876589946519566) (lf 114362766901390) (lf 114362766901390)) (node (lf 7986667575) (lf 120959432949820) (lf 7986667575) (lf 7986667575)) (lf 126452763689062))) (node (node (node (lf 1006739467) (lf 125351037141038) (lf 1006739467) (lf 1006739467)) (node (lf 12148170899) (lf 124809335013408) (lf 12148170899) (lf 12148170899)) (node (lf 122610379350171) (lf 999880487445430292) (lf 122610379350171) (lf 122610379350171)) (lf 3195205)) (node (node (lf 810731505810817156) (lf 117654187327542) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 69823216705591) (lf 138003474939984) (lf 69823216705591) (lf 69823216705591)) (node (lf 135805324288199) (lf 7010483408616565243930) (lf 135805324288199) (lf 135805324288199)) (lf 3219847)) (node (node (lf 4228128795) (lf 1035945568885194836) (lf 4228128795) (lf 4228128795)) (node (lf 15638077641) (lf 7231952416195958210572) (lf 15638077641) (lf 15638077641)) (node (lf 15638077617) (lf 6789194542823244169252) (lf 15638077617) (lf 15638077617)) (lf 102263507845178)) (node (node (lf 3825606697) (lf 1022407284762116108) (lf 3825606697) (lf 3825606697)) (node (lf 6107603027) (lf 990883187016384526) (lf 6107603027) (lf 6107603027)) (node (lf 1711436586065756268) (lf 990910678431367236) (lf 1711436586065756268) (lf 1711436586065756268)) (lf 7527082324569524437036)))) (node (node (node (node (lf 1204359) (lf 94566053740588) (lf 1204359) (lf 1204359)) (node (lf 12550758563) (lf 1022399588717477908) (lf 12550758563) (lf 12550758563)) (node (lf 103367511432038939215151126) (lf 8191327224318187470862) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 3293449)) (node (node (lf 918828891447050372) (lf 8456732718) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 34638441930791) (lf 1022418282294476848) (lf 34638441930791) (lf 34638441930791)) (node (lf 69825498701911) (lf 6493974572352735019030) (lf 69825498701911) (lf 69825498701911)) (lf 3408215)) (node (node (lf 5972959257) (lf 102262635135034) (lf 5972959257) (lf 5972959257)) (node (lf 13356277955) (lf 8190993956846249820172) (lf 13356277955) (lf 13356277955)) (node (lf 909421) (lf 1044919782925107226) (lf 909421) (lf 909421)) (lf 94566926155820)) (node (node (lf 1318945) (lf 981902372954128470) (lf 1318945) (lf 1318945)) (node (lf 12249124496039062568972) (lf 6124985643284297842702) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 2056403) (lf 8191210143922015158310) (lf 2056403) (lf 2056403)) (lf 1026938371845161046))) (node (node (node (lf 1613957) (lf 94566456688684) (lf 1613957) (lf 1613957)) (node (lf 130303739076749) (lf 1022413882503069718) (lf 130303739076749) (lf 130303739076749)) (node (lf 8191327264458147414166) (lf 6493974571253223391252) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 3260709)) (node (node (lf 5436219409) (lf 98964368687156) (lf 5436219409) (lf 5436219409)) (node (lf 101716906541208) (lf 124807320944700) (lf 101716906541208) (lf 101716906541208)) (node (lf 1585320401054597152) (lf 990883187553255446) (lf 1585320401054597152) (lf 1585320401054597152)) (lf 3490145)) (node (node (lf 6107389979) (lf 1026922977675739194) (lf 6107389979) (lf 6107389979)) (node (lf 12027664485213765386246) (lf 990874390789013516) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 2056395) (lf 828750296393383968) (lf 2056395) (lf 2056395)) (lf 126450682675205)) (node (node (lf 125906229436579) (lf 119855089713242) (lf 125906229436579) (lf 125906229436579)) (node (lf 8707854109071898132620) (lf 8191029986742780477454) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 7852433461) (lf 1044956071641022512) (lf 7852433461) (lf 7852433461)) (lf 8926494816))) (node (node (node (lf 1646727) (lf 963872580610506798) (lf 1646727) (lf 1646727)) (node (lf 1369121227842846736) (lf 138003474497562) (lf 1369121227842846736) (lf 1369121227842846736)) (node (lf 14564376728) (lf 6789194534027151147028) (lf 14564376728) (lf 14564376728)) (lf 3178809)) (node (node (lf 14161191059) (lf 963872580610506806) (lf 14161191059) (lf 14161191059)) (node (lf 4094124085) (lf 1022425980218163268) (lf 4094124085) (lf 4094124085)) (node (lf 134705812644005) (lf 990896381692985366) (lf 134705812644005) (lf 134705812644005)) (lf 3359091)) (node (node (lf 4093861909) (lf 963882478899740748) (lf 4093861909) (lf 4093861909)) (node (lf 7047028805) (lf 8560009903114404757516) (lf 7047028805) (lf 7047028805)) (node (lf 15906480301) (lf 7969876233336327274528) (lf 15906480301) (lf 15906480301)) (lf 102263507337270)) (node (node (lf 1035920284480454790) (lf 8456732768) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 1712209) (lf 6789122473134578204686) (lf 1712209) (lf 1712209)) (node (lf 66527500640313) (lf 999913472794427452) (lf 66527500640313) (lf 66527500640313)) (lf 8926494840))) (node (node (node (lf 13624254603) (lf 117654187327534) (lf 13624254603) (lf 13624254603)) (node (lf 33538930286629) (lf 1044959918857977888) (lf 33538930286629) (lf 33538930286629)) (node (lf 122610245001371) (lf 990906277163565076) (lf 122610245001371) (lf 122610245001371)) (lf 3211591)) (node (node (lf 1237015) (lf 126450683084854) (lf 1237015) (lf 1237015)) (node (lf 4228309039) (lf 1022439175700070488) (lf 4228309039) (lf 4228309039)) (node (lf 1108013067185963174) (lf 990879889286758426) (lf 1108013067185963174) (lf 1108013067185963174)) (lf 3441021)) (node (node (lf 6375612439) (lf 119853210615892) (lf 6375612439) (lf 6375612439)) (node (lf 6107537483) (lf 972854491232043020) (lf 6107537483) (lf 6107537483)) (node (lf 958547) (lf 828752495416639524) (lf 958547) (lf 958547)) (lf 112159246516300)) (node (node (lf 11879653543) (lf 124803965485068) (lf 11879653543) (lf 11879653543)) (node (lf 14430134419) (lf 7674638246268285353998) (lf 14430134419) (lf 14430134419)) (node (lf 14020088513050675347516) (lf 999920077514719312) (lf 14020088513050675347516) (lf 14020088513050675347516)) (lf 810742499248603180)))) (node (node (node (node (lf 1597579) (lf 963864886579478572) (lf 1597579) (lf 1597579)) (node (lf 33538393350181) (lf 1022408384810631188) (lf 33538393350181) (lf 33538393350181)) (node (lf 122610110881991) (lf 6789077440436839301140) (lf 122610110881991) (lf 122610110881991)) (lf 3162383)) (node (node (lf 9961448974183116652550) (lf 98964100005940) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 30239992635415) (lf 1022425978875985968) (lf 30239992635415) (lf 30239992635415)) (node (lf 6376087639) (lf 7231844335302459260950) (lf 6376087639) (lf 6376087639)) (lf 3277145)) (node (node (lf 12416393367) (lf 963872581281824826) (lf 12416393367) (lf 12416393367)) (node (lf 55530505150531) (lf 6124985642184786214924) (lf 55530505150531) (lf 55530505150531)) (node (lf 909411) (lf 8191210137324945391642) (lf 909411) (lf 909411)) (lf 1035922479140667397)) (node (node (lf 11208532131) (lf 117655798022230) (lf 11208532131) (lf 11208532131)) (node (lf 121509793849541) (lf 5682272792713718054926) (lf 121509793849541) (lf 121509793849541)) (node (lf 1728691) (lf 855780690384879664) (lf 1728691) (lf 1728691)) (lf 117655797940229))) (node (node (node (lf 581639) (lf 98962489376814) (lf 581639) (lf 581639)) (node (lf 1062946280693907596) (lf 124809334931478) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 9076798001593970114710) (lf 7674566191972782178324) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3375405)) (node (node (lf 14026940559) (lf 981883681256456244) (lf 14026940559) (lf 14026940559)) (node (lf 94905178124558541550665754) (lf 14764761148) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 811043) (lf 8191147084731138834454) (lf 811043) (lf 811043)) (lf 3457381)) (node (node (lf 120409073868947) (lf 1035930177333149754) (lf 120409073868947) (lf 120409073868947)) (node (lf 14430036163) (lf 693631312455745548) (lf 14430036163) (lf 14430036163)) (node (lf 1941613) (lf 855771894291857440) (lf 1941613) (lf 1941613)) (lf 98964972421172)) (node (node (lf 125906229502117) (lf 1035947769519194202) (lf 125906229502117) (lf 125906229502117)) (node (lf 14966989003) (lf 6493947546356924235790) (lf 14966989003) (lf 14966989003)) (node (lf 8523817079) (lf 1044936275599523896) (lf 8523817079) (lf 8523817079)) (lf 1035953267547095140))) (node (node (node (lf 1646725) (lf 102262634922030) (lf 1646725) (lf 1646725)) (node (lf 1450129) (lf 1022413883174158368) (lf 1450129) (lf 1450129)) (node (lf 1794139) (lf 7010591491709087449108) (lf 1794139) (lf 1794139)) (lf 3391803)) (node (node (lf 12013756563) (lf 102262903357494) (lf 12013756563) (lf 12013756563)) (node (lf 8389107771) (lf 1022439174357893188) (lf 8389107771) (lf 8389107771)) (node (lf 9003074085041039229092) (lf 8191291199919214952470) (lf 9003074085041039229092) (lf 9003074085041039229092)) (lf 3252619)) (node (node (lf 4093911053) (lf 112158508318796) (lf 4093911053) (lf 4093911053)) (node (lf 13490512069) (lf 7010510422517748121612) (lf 13490512069) (lf 13490512069)) (node (lf 1941737) (lf 7969930276531855818784) (lf 1941737) (lf 1941737)) (lf 126450682740741)) (node (node (lf 1384489) (lf 125352782299236) (lf 1384489) (lf 1384489)) (node (lf 1513262256791027728) (lf 7674566188674247294990) (lf 1513262256791027728) (lf 1513262256791027728)) (node (lf 13872496543862660726840) (lf 122060555403324) (lf 13872496543862660726840) (lf 13872496543862660726840)) (lf 8926511228))) (node (node (node (lf 11476885643) (lf 119855089664046) (lf 11476885643) (lf 11476885643)) (node (lf 93091568025198314593337364) (lf 124805576097828) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 9224362949183415074970) (lf 999920073488187412) (lf 9224362949183415074970) (lf 9224362949183415074970)) (lf 3440973)) (node (node (lf 963853893275631750) (lf 125352379449398) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 1564858) (lf 127558584336488) (lf 1564858) (lf 1564858)) (node (lf 1908841) (lf 747682204565684250) (lf 1908841) (lf 1908841)) (lf 3359103)) (node (node (lf 1812127759) (lf 126450683084884) (lf 1812127759) (lf 1812127759)) (node (lf 13758980235) (lf 990896381021896716) (lf 13758980235) (lf 13758980235)) (node (lf 679987) (lf 120957285400612) (lf 679987) (lf 679987)) (lf 112159112544332)) (node (node (lf 12416524453) (lf 1022435872064864268) (lf 12416524453) (lf 12416524453)) (node (lf 48933972254741) (lf 8191183109130111352846) (lf 48933972254741) (lf 48933972254741)) (lf 14093884496544365527102) (lf 94564442882092))))) (node (node (node (node (node (lf 548899) (lf 837764097012875308) (lf 548899) (lf 548899)) (node (lf 1400875) (lf 1022405085873045518) (lf 1400875) (lf 1400875)) (node (lf 12544308436063486509076) (lf 7674701296663068655630) (lf 12544308436063486509076) (lf 12544308436063486509076)) (lf 3449251)) (node (node (lf 5167751181) (lf 8456503342) (lf 5167751181) (lf 5167751181)) (node (lf 828761849185206420) (lf 1044959919126413348) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 14832845004) (lf 7010456384819777716246) (lf 14832845004) (lf 14832845004)) (lf 3342673)) (node (node (lf 2214797335) (lf 8456732726) (lf 2214797335) (lf 2214797335)) (node (lf 1564833) (lf 6051171644292049518604) (lf 1564833) (lf 1564833)) (node (lf 66527500738601) (lf 7010591495007622332442) (lf 66527500738601) (lf 66527500738601)) (lf 3506559)) (node (node (lf 6375858203) (lf 125352647884884) (lf 6375858203) (lf 6375858203)) (node (lf 14698504331) (lf 990906276626694156) (lf 14698504331) (lf 14698504331)) (node (lf 2007251) (lf 8560081975002093977638) (lf 2007251) (lf 2007251)) (lf 126450682986501))) (node (node (node (lf 106501) (lf 94566322274348) (lf 106501) (lf 106501)) (node (lf 90673421184014633310388236) (lf 1022431474555158548) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 135804250415255) (lf 5903651739295679725588) (lf 135804250415255) (lf 135804250415255)) (lf 3211543)) (node (node (lf 3288473615) (lf 837768495059386420) (lf 3288473615) (lf 3288473615)) (node (lf 66524279136309) (lf 124806918275128) (lf 66524279136309) (lf 66524279136309)) (node (lf 53332690018385) (lf 8560009908611962896406) (lf 53332690018385) (lf 53332690018385)) (lf 3473755)) (node (node (lf 12416458905) (lf 981886981804605498) (lf 12416458905) (lf 12416458905)) (node (lf 97926681115943860034904068) (lf 990873291277369356) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 614443) (lf 747685503100567584) (lf 614443) (lf 614443)) (lf 8925921326)) (node (node (lf 8338730055520019054755) (lf 1026938371241181270) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 121510062301325) (lf 675618013457858574) (lf 121510062301325) (lf 121510062301325)) (node (lf 8121131093) (lf 120958090706992) (lf 8121131093) (lf 8121131093)) (lf 125353386082400))) (node (node (node (lf 335897) (lf 5637586990) (lf 335897) (lf 335897)) (node (lf 34637904994319) (lf 1022418280818081818) (lf 34637904994319) (lf 34637904994319)) (node (lf 66526963769429) (lf 6493992585651732906004) (lf 66526963769429) (lf 66526963769429)) (lf 3211569)) (node (node (lf 14027071633) (lf 98964368785460) (lf 14027071633) (lf 14027071633)) (node (lf 105015911211163) (lf 127558583386172) (lf 105015911211163) (lf 105015911211163)) (node (lf 1876069) (lf 8191183113528157863958) (lf 1876069) (lf 1876069)) (lf 3457383)) (node (node (lf 119859250946186) (lf 112156629172300) (lf 119859250946186) (lf 119859250946186)) (node (lf 1646665) (lf 6789122472035066576908) (lf 1646665) (lf 1646665)) (node (lf 8389500973) (lf 999887084515196960) (lf 8389500973) (lf 8389500973)) (lf 98964099989509)) (node (node (lf 8412526040113757855876) (lf 125352647884896) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 14966939791) (lf 7305604285601620901902) (lf 14966939791) (lf 14966939791)) (node (lf 8523800663) (lf 120959030247484) (lf 8523800663) (lf 8523800663)) (lf 125353386295396))) (node (node (node (lf 1646745) (lf 112158642372654) (lf 1646745) (lf 1646745)) (node (lf 3691405347) (lf 1022425977802244128) (lf 3691405347) (lf 3691405347)) (node (lf 104576584825607806998102042) (lf 936830091722719252) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (lf 3350935)) (node (node (lf 5704687637) (lf 125351037141046) (lf 5704687637) (lf 5704687637)) (node (lf 1564735) (lf 1044959921408114758) (lf 1564735) (lf 1564735)) (node (lf 57731273252903) (lf 6493974574551758274586) (lf 57731273252903) (lf 57731273252903)) (lf 3473785)) (node (node (lf 1279055281669701644) (lf 112158642765900) (lf 1279055281669701644) (lf 1279055281669701644)) (node (lf 14564270277) (lf 990888684440387596) (lf 14564270277) (lf 14564270277)) (node (lf 15906513073) (lf 999920074293493792) (lf 15906513073) (lf 15906513073)) (lf 1026922976333217797)) (node (node (lf 3288670245) (lf 1022399588180606988) (lf 3288670245) (lf 3288670245)) (node (lf 14027432081) (lf 6493992582353198022670) (lf 14027432081) (lf 14027432081)) (node (lf 1007675) (lf 999920076306759742) (lf 1007675) (lf 1007675)) (lf 94566321864748)))) (node (node (node (node (lf 1335429) (lf 963864884029325356) (lf 1335429) (lf 1335429)) (node (lf 11611234467) (lf 1022431474152505358) (lf 11611234467) (lf 11611234467)) (node (lf 48934106488855) (lf 990906276760911886) (lf 48934106488855) (lf 48934106488855)) (lf 3211529)) (node (node (lf 774698310208405636) (lf 126452159529006) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 1098977826827436180) (lf 1022425978204897318) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 53332690034775) (lf 7969687076654419230742) (lf 53332690034775) (lf 53332690034775)) (lf 3473749)) (node (node (lf 3825410069) (lf 102261024522298) (lf 3825410069) (lf 3825410069)) (node (lf 1450145) (lf 7010402336126691033100) (lf 1450145) (lf 1450145)) (node (lf 15638257893) (lf 972862187813437466) (lf 15638257893) (lf 15638257893)) (lf 837764097616855084)) (node (node (lf 6375858191) (lf 8322482260) (lf 6375858191) (lf 6375858191)) (node (lf 44535388872717) (lf 5534689832924518449166) (lf 44535388872717) (lf 44535388872717)) (node (lf 2023635) (lf 855775192826740774) (lf 2023635) (lf 2023635)) (lf 8926511188))) (node (node (node (lf 1155205) (lf 1026915281496997932) (lf 1155205) (lf 1155205)) (node (lf 95119232770189) (lf 1044959918052671508) (lf 95119232770189) (lf 95119232770189)) (node (lf 122609976533143) (lf 7674539170375017906196) (lf 122609976533143) (lf 122609976533143)) (lf 3359007)) (node (node (lf 5435957261) (lf 963869282075836468) (lf 5435957261) (lf 5435957261)) (node (lf 11511308765289616048152) (lf 124809335210040) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 1585320401457315920) (lf 8191093041535610290198) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3375457)) (node (node (lf 483355) (lf 102262903668794) (lf 483355) (lf 483355)) (node (lf 1026930679425286276) (lf 5903633720499123699724) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1941675) (lf 7674638256163890004000) (lf 1941675) (lf 1941675)) (lf 8926265390)) (node (node (lf 88253503491431971867082756) (lf 117656200904790) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 8707854109071898132676) (lf 7674521152677973508110) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 8389566517) (lf 8191210149419573297200) (lf 8389566517) (lf 8389566517)) (lf 8926462048))) (node (node (node (lf 1187975) (lf 8321941550) (lf 1187975) (lf 1187975)) (node (lf 1450033) (lf 1022431474957811738) (lf 1450033) (lf 1450033)) (node (lf 103972048137830297584074776) (lf 990882087907393556) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (lf 3424565)) (node (node (lf 10134659219) (lf 98964503199796) (lf 10134659219) (lf 10134659219)) (node (lf 1126004372998013082) (lf 138003474792510) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 107598678076771388835266596) (lf 1044917583901851670) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3457387)) (node (node (lf 2214813709) (lf 112158508220492) (lf 2214813709) (lf 2214813709)) (node (lf 7047028807) (lf 7969714092754625363980) (lf 7047028807) (lf 7047028807)) (node (lf 1941677) (lf 990896382364074016) (lf 1941677) (lf 1941677)) (lf 98964972994612)) (node (node (lf 88859811120682653817520134) (lf 126452293746784) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 122059750981774) (lf 8191048001141289992206) (lf 122059750981774) (lf 122059750981774)) (node (lf 16577781975) (lf 120959567183932) (lf 16577781975) (lf 16577781975)) (lf 126452293746693))) (node (node (node (lf 9597722763) (lf 8053751854) (lf 9597722763) (lf 9597722763)) (node (lf 12550824099) (lf 138003474546720) (lf 12550824099) (lf 12550824099)) (node (lf 121510733439131) (lf 1044916484390223892) (lf 121510733439131) (lf 121510733439131)) (lf 3260741)) (node (node (lf 83572884127876) (lf 117655797940278) (lf 83572884127876) (lf 83572884127876)) (node (lf 4228341807) (lf 1022439175163199568) (lf 4228341807) (lf 4228341807)) (node (lf 135805324288167) (lf 7231844337501482516506) (lf 135805324288167) (lf 135805324288167)) (lf 3375485)) (node (node (lf 6375612443) (lf 117655797940308) (lf 6375612443) (lf 6375612443)) (node (lf 15638143177) (lf 990893082486964236) (lf 15638143177) (lf 15638143177)) (node (lf 1712305) (lf 792723698397610020) (lf 1712305) (lf 1712305)) (lf 102263507877946)) (node (node (lf 7046832169) (lf 1022408384273760268) (lf 7046832169) (lf 7046832169)) (node (lf 6107619411) (lf 8191102044336818536462) (lf 6107619411) (lf 6107619411)) (node (lf 14020088513050675347516) (lf 8560262135479863541828) (lf 14020088513050675347516) (lf 14020088513050675347516)) (lf 7896017206044386557996)))) (node (node (node (node (lf 1335431) (lf 94566456393772) (lf 1335431) (lf 1335431)) (node (lf 12550758539) (lf 1022401787740766228) (lf 12550758539) (lf 12550758539)) (node (lf 103367511432038939215052822) (lf 999920073085534222) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (lf 3326217)) (node (node (lf 918828891648401540) (lf 837768490630168628) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 34638441930775) (lf 124806381404208) (lf 34638441930775) (lf 34638441930775)) (node (lf 6510338135) (lf 6789122477532624715798) (lf 6510338135) (lf 6510338135)) (lf 3424599)) (node (node (lf 5973155865) (lf 102262903570490) (lf 5973155865) (lf 5973155865)) (node (lf 14161600707) (lf 5682263784414951669772) (lf 14161600707) (lf 14161600707)) (node (lf 893027) (lf 7674701303260138422298) (lf 893027) (lf 893027)) (lf 94567060471852)) (node (node (lf 794657) (lf 981902374967394390) (lf 794657) (lf 794657)) (node (lf 12249124497688531337228) (lf 666610814203101198) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 2056371) (lf 828759092486406192) (lf 2056371) (lf 2056371)) (lf 1035945568885194757))) (node (node (node (lf 122887) (lf 94566456721452) (lf 122887) (lf 122887)) (node (lf 792728653582860428) (lf 1022424877619511318) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 9076798002144061571222) (lf 6789122476433113088020) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 3162407)) (node (node (lf 9731956877) (lf 963869282746941492) (lf 9731956877) (lf 9731956877)) (node (lf 1531963) (lf 124807723647036) (lf 1531963) (lf 1531963)) (node (lf 827491) (lf 8191102048734865047574) (lf 827491) (lf 827491)) (lf 3514795)) (node (node (lf 6107127827) (lf 1026922978078392378) (lf 6107127827) (lf 6107127827)) (node (lf 12027736542807803314182) (lf 8191029985643268849676) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 2056363) (lf 7969822190140798730272) (lf 2056363) (lf 2056363)) (lf 8926461998)) (node (node (lf 99517413531813) (lf 119855223930970) (lf 99517413531813) (lf 99517413531813)) (node (lf 8707854107422429315212) (lf 8559964868217642598414) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 16443547829) (lf 855785088431390776) (lf 16443547829) (lf 16443547829)) (lf 9060712544))) (node (node (node (lf 1187973) (lf 981886979388424238) (lf 1187973) (lf 1187973)) (node (lf 1369121227708629008) (lf 1130525562596212762) (lf 1369121227708629008) (lf 1369121227708629008)) (node (lf 119311374549144) (lf 792714902304587796) (lf 119311374549144) (lf 119311374549144)) (lf 3277113)) (node (node (lf 10403111059) (lf 102261024309302) (lf 10403111059) (lf 10403111059)) (node (lf 68723570860085) (lf 1022431477776384068) (lf 68723570860085) (lf 68723570860085)) (node (lf 128108474179749) (lf 8191210135125922136086) (lf 128108474179749) (lf 128108474179749)) (lf 3391859)) (node (node (lf 4093861901) (lf 981896877409255500) (lf 4093861901) (lf 4093861901)) (node (lf 5973352521) (lf 738667308729532428) (lf 5973352521) (lf 5973352521)) (node (lf 8523735143) (lf 7674737335355692335136) (lf 8523735143) (lf 8523735143)) (lf 112159112134710)) (node (node (lf 1035920284480454790) (lf 1035953267077333092) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 53331750395921) (lf 720654009731645454) (lf 53331750395921) (lf 53331750395921)) (node (lf 13872496543863466164312) (lf 1044949469739221052) (lf 13872496543863466164312) (lf 13872496543863466164312)) (lf 8322482183))) (node (node (node (lf 10403045515) (lf 117655797940270) (lf 10403045515) (lf 10403045515)) (node (lf 33538930286613) (lf 1022408385884373028) (lf 33538930286613) (lf 33538930286613)) (node (lf 9224371956933029675210) (lf 8191291198819703324692) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 3260743)) (node (node (lf 5838921751) (lf 8053850166) (lf 5838921751) (lf 5838921751)) (node (lf 69823216672815) (lf 1044959922616074328) (lf 69823216672815) (lf 69823216672815)) (node (lf 1044962122311188646) (lf 8191075029336124031002) (lf 1044962122311188646) (lf 1044962122311188646)) (lf 3473789)) (node (node (lf 4228128783) (lf 119854821228628) (lf 4228128783) (lf 4228128783)) (node (lf 1679563) (lf 120955674787852) (lf 1679563) (lf 1679563)) (node (lf 958515) (lf 7010591500505180471332) (lf 958515) (lf 958515)) (lf 1026932871938015239)) (node (node (lf 12416524455) (lf 1022424876948422668) (lf 12416524455) (lf 12416524455)) (node (lf 14698569923) (lf 990888684574605326) (lf 14698569923) (lf 14698569923)) (node (lf 14093884496544902529118) (lf 1044956073788506192) (lf 14093884496544902529118) (lf 14093884496544902529118)) (lf 810742499382820908)))) (node (node (node (node (lf 1335443) (lf 981879283209945132) (lf 1335443) (lf 1335443)) (node (lf 26941055082509) (lf 1022413882368851988) (lf 26941055082509) (lf 26941055082509)) (node (lf 135804653084887) (lf 675621311992741908) (lf 135804653084887) (lf 135804653084887)) (lf 3178773)) (node (node (lf 79174434898054) (lf 98964502659124) (lf 79174434898054) (lf 79174434898054)) (node (lf 34638307581975) (lf 1022431476434206768) (lf 34638307581975) (lf 34638307581975)) (node (lf 8523604059) (lf 7674566193072293806102) (lf 8523604059) (lf 8523604059)) (lf 3293529)) (node (node (lf 14563877015) (lf 963872582892437562) (lf 14563877015) (lf 14563877015)) (node (lf 55530505183301) (lf 6493920523659648335884) (lf 55530505183301) (lf 55530505183301)) (node (lf 909387) (lf 990910675612794906) (lf 909387) (lf 909387)) (lf 94566926450732)) (node (node (lf 11476967587) (lf 117656066457686) (lf 11476967587) (lf 11476967587)) (node (lf 121509793849485) (lf 5903633721598635327502) (lf 121509793849485) (lf 121509793849485)) (node (lf 9224480056518695862450) (lf 882802288551755824) (lf 9224480056518695862450) (lf 9224480056518695862450)) (lf 117656804851798))) (node (node (node (lf 1171591) (lf 98964099989550) (lf 1171591) (lf 1171591)) (node (lf 1062944631225090188) (lf 1022439171270885398) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 1777753) (lf 7969714097152671875092) (lf 1777753) (lf 1777753)) (lf 3440941)) (node (node (lf 10805715085) (lf 981883682867068980) (lf 10805715085) (lf 10805715085)) (node (lf 94905178124558541550600218) (lf 15235514428) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1876195) (lf 828744798835245078) (lf 1876195) (lf 1876195)) (lf 3506533)) (node (node (lf 120409073868939) (lf 102262903865402) (lf 120409073868939) (lf 120409073868939)) (node (lf 15503777987) (lf 7969687071156861091852) (lf 15503777987) (lf 15503777987)) (node (lf 8389501029) (lf 891800691847692320) (lf 8389501029) (lf 8389501029)) (lf 918833288956182580)) (node (node (lf 6641602578041397330052) (lf 119855089909850) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 14966988999) (lf 6789095451536813932558) (lf 14966988999) (lf 14966988999)) (node (lf 8121147495) (lf 990896383974686776) (lf 8121147495) (lf 8121147495)) (lf 125353252028516))) (node (node (node (lf 1253521) (lf 102262903357486) (lf 1253521) (lf 1253521)) (node (lf 1466419) (lf 1022418281220735008) (lf 1466419) (lf 1466419)) (node (lf 12765696389844703002698) (lf 7969822183543728963604) (lf 12765696389844703002698) (lf 12765696389844703002698)) (lf 3440955)) (node (node (lf 14161240211) (lf 102263037575222) (lf 14161240211) (lf 14161240211)) (node (lf 4094074925) (lf 1044959921273897028) (lf 4094074925) (lf 4094074925)) (node (lf 8707908163813707907236) (lf 990910675344359446) (lf 8707908163813707907236) (lf 8707908163813707907236)) (lf 3375481)) (node (node (lf 4093812749) (lf 112158642536524) (lf 4093812749) (lf 4093812749)) (node (lf 14027399367) (lf 990883186882166796) (lf 14027399367) (lf 14027399367)) (node (lf 15906709713) (lf 990906277968871456) (lf 15906709713) (lf 15906709713)) (lf 8926462006)) (node (node (lf 2751782949) (lf 126452293927014) (lf 2751782949) (lf 2751782949)) (node (lf 14027432137) (lf 7969714093854136991758) (lf 14027432137) (lf 14027432137)) (node (lf 13872496542763149099064) (lf 127558113624124) (lf 13872496542763149099064) (lf 13872496542763149099064)) (lf 8456732679))) (node (node (node (lf 13624369291) (lf 125351037239342) (lf 13624369291) (lf 13624369291)) (node (lf 101716973740197) (lf 1022424878559035428) (lf 101716973740197) (lf 101716973740197)) (node (lf 9224371956382669815962) (lf 5903651740395191353366) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 3457357)) (node (node (lf 117657945956486) (lf 125352782102582) (lf 117657945956486) (lf 117657945956486)) (node (lf 12819308721) (lf 1044959923018727518) (lf 12819308721) (lf 12819308721)) (node (lf 66527500755045) (lf 7010510430214329516058) (lf 66527500755045) (lf 66527500755045)) (lf 3383707)) (node (node (lf 4228079639) (lf 8053850196) (lf 4228079639) (lf 4228079639)) (node (lf 1663171) (lf 8191210129628363997196) (lf 1663171) (lf 1663171)) (node (lf 111830139851395718072385586) (lf 6789194543922755797030) (lf 111830139851395718072385586) (lf 111830139851395718072385586)) (lf 112159246762060)) (node (node (lf 15637749925) (lf 124809334849548) (lf 15637749925) (lf 15637749925)) (node (lf 12544308436063486623812) (lf 855761998687207438) (lf 12544308436063486623812) (lf 12544308436063486623812)) (lf 115457101795695841518534718) (lf 94566053494828))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 837764097147093036) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 3154485291) (lf 1022413881966198798) (lf 3154485291) (lf 3154485291)) (node (lf 1761367) (lf 7969849201842958352398) (lf 1761367) (lf 1761367)) (lf 3514795)) (node (node (lf 81000834017446539126980612) (lf 125352379449390) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1098979476296319140) (lf 1022413883576811558) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 14832845004) (lf 7231817313704694988822) (lf 14832845004) (lf 14832845004)) (lf 3375445)) (node (node (lf 3825410071) (lf 918836585008037946) (lf 3825410071) (lf 3825410071)) (node (lf 12416589985) (lf 6124958620587021942796) (lf 12416589985) (lf 12416589985)) (node (lf 13282128667113555558440) (lf 990893083426488346) (lf 13282128667113555558440) (lf 13282128667113555558440)) (lf 3539327)) (node (node (lf 4228046863) (lf 125352782102612) (lf 4228046863) (lf 4228046863)) (node (lf 1679437) (lf 990910674673270796) (lf 1679437) (lf 1679437)) (node (lf 2007219) (lf 828753594928267302) (lf 2007219) (lf 2007219)) (lf 8926462036))) (node (node (node (lf 172037) (lf 94566456492076) (lf 172037) (lf 172037)) (node (lf 90673421238059478307651596) (lf 1022435872601735188) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 122609976631495) (lf 6493947549655459119124) (lf 122609976631495) (lf 122609976631495)) (lf 3277079)) (node (node (lf 5435957263) (lf 837768495193604148) (lf 5435957263) (lf 5435957263)) (node (lf 66524279136297) (lf 882806688678707256) (lf 66524279136297) (lf 66524279136297)) (node (lf 53332690018337) (lf 6789140491931134230550) (lf 53332690018337) (lf 53332690018337)) (lf 3490139)) (node (node (lf 14563942553) (lf 1026922976333529146) (lf 14563942553) (lf 14563942553)) (node (lf 125907840311491) (lf 8191020978444014092300) (lf 125907840311491) (lf 125907840311491)) (node (lf 109412288176133264657432618) (lf 990883188224344096) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (lf 102263507337262)) (node (node (lf 1351717) (lf 1035945570495938646) (lf 1351717) (lf 1351717)) (node (lf 130306155323533) (lf 7010438366023221690382) (lf 130306155323533) (lf 130306155323533)) (node (lf 8121131061) (lf 999895880608219184) (lf 8121131061) (lf 8121131061)) (lf 126450683084805))) (node (node (node (lf 598057) (lf 117653515976750) (lf 598057) (lf 598057)) (node (lf 34637770711055) (lf 124804905009178) (lf 34637770711055) (lf 34637770711055)) (node (lf 66526963769417) (lf 738671706776043540) (lf 66526963769417) (lf 66526963769417)) (lf 3244337)) (node (node (lf 1204243) (lf 98964503003188) (lf 1204243) (lf 1204243)) (node (lf 102816351084699) (lf 1022424880303865918) (lf 102816351084699) (lf 102816351084699)) (node (lf 57731139018789) (lf 855766396733718550) (lf 57731139018789) (lf 57731139018789)) (lf 3178857)) (node (node (lf 981886983751221386) (lf 1026932871938080844) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 4899528773) (lf 720652910220017676) (lf 4899528773) (lf 4899528773)) (node (lf 7315497005) (lf 1044923081459990560) (lf 7315497005) (lf 7315497005)) (lf 98964972961844)) (node (node (lf 1368103) (lf 125352782102624) (lf 1368103) (lf 1368103)) (node (lf 14966907023) (lf 7674539167076483022862) (lf 14966907023) (lf 14966907023)) (node (lf 8523800631) (lf 999903577189630012) (lf 8523800631) (lf 8523800631)) (lf 126451891093509))) (node (node (node (lf 1646761) (lf 117653516222510) (lf 1646761) (lf 1646761)) (node (lf 12550840499) (lf 1022431475360464928) (lf 12550840499) (lf 12550840499)) (node (lf 122610379350227) (lf 972858889278554132) (lf 122610379350227) (lf 122610379350227)) (lf 3547567)) (node (node (lf 83418980840614172431630340) (lf 8322187318) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 34638576148527) (lf 1022435876628267088) (lf 34638576148527) (lf 34638576148527)) (node (lf 108203214782563847118798886) (lf 6789122479731647971354) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3506553)) (node (node (lf 2214813719) (lf 117654187327572) (lf 2214813719) (lf 2214813719)) (node (lf 15638012101) (lf 8191147079233580695564) (lf 15638012101) (lf 15638012101)) (node (lf 1908945) (lf 1044956070567280672) (lf 1908945) (lf 1908945)) (lf 1026922978548154426)) (node (node (lf 3825541157) (lf 1022401787203895308) (lf 3825541157) (lf 3825541157)) (node (lf 1728595) (lf 738668408241160206) (lf 1728595) (lf 1728595)) (node (lf 2056411) (lf 7969930296323065118788) (lf 2056411) (lf 2056411)) (lf 94566456082476)))) (node (node (node (node (lf 1597573) (lf 94564443127852) (lf 1597573) (lf 1597573)) (node (lf 12550774955) (lf 124809334865934) (lf 12550774955) (lf 12550774955)) (node (lf 52232641372183) (lf 8191291195521168441358) (lf 52232641372183) (lf 52232641372183)) (lf 3227913)) (node (node (lf 918813498284261508) (lf 8322482222) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 1098979476296204436) (lf 124809335062566) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 69825498701915) (lf 990876590483390486) (lf 69825498701915) (lf 69825498701915)) (lf 3490133)) (node (node (lf 5972893717) (lf 1026922976333430842) (lf 5972893717) (lf 5972893717)) (node (lf 104465954111648) (lf 7674485122781442850828) (lf 104465954111648) (lf 104465954111648)) (node (lf 15638241449) (lf 120956614311962) (lf 15638241449) (lf 15638241449)) (lf 918828890909671468)) (node (node (lf 10551960982613844508694) (lf 8456699988) (lf 10551960982613844508694) (lf 10551960982613844508694)) (node (lf 12249124497688531386436) (lf 5682263785514463297550) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 2023603) (lf 120957419618342) (lf 2023603) (lf 2023603)) (lf 8456404999))) (node (node (node (lf 1220741) (lf 1035922480751755308) (lf 1220741) (lf 1220741)) (node (lf 97318390243469) (lf 1022405086409916438) (lf 97318390243469) (lf 97318390243469)) (node (lf 135804653068439) (lf 990876590349172756) (lf 135804653068439) (lf 135804653068439)) (lf 3490079)) (node (node (lf 3288604689) (lf 98962489638964) (lf 3288604689) (lf 3288604689)) (node (lf 12416622761) (lf 1022439173552586808) (lf 12416622761) (lf 12416622761)) (node (lf 1585320401457315872) (lf 747680005542428694) (lf 1585320401457315872) (lf 1585320401457315872)) (lf 3408225)) (node (node (lf 745499) (lf 102263037886522) (lf 745499) (lf 745499)) (node (lf 1026932878448541828) (lf 675616913946230796) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 1859787) (lf 990888685782564896) (lf 1859787) (lf 1859787)) (lf 9060483118)) (node (node (lf 88255274414891845003001860) (lf 1026940568519573594) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 8117504253868195217548) (lf 7969669057857863204878) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 7852564565) (lf 990906279042613296) (lf 7852564565) (lf 7852564565)) (lf 8053850119))) (node (node (node (lf 1253511) (lf 8456159278) (lf 1253511) (lf 1253511)) (node (lf 11215841098488869093392) (lf 1022435873004388378) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 14564376776) (lf 6789149498030877360148) (lf 14564376776) (lf 14564376776)) (lf 3424567)) (node (node (lf 10403094675) (lf 98964503232564) (lf 10403094675) (lf 10403094675)) (node (lf 1126002723126591642) (lf 999903577525436478) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 130307766132901) (lf 7674701301061115166742) (lf 130307766132901) (lf 130307766132901)) (lf 3285391)) (node (node (lf 4093911067) (lf 112158642438220) (lf 4093911067) (lf 4093911067)) (node (lf 5436416069) (lf 990879888347234316) (lf 5436416069) (lf 5436416069)) (node (lf 15906676941) (lf 8191210140623480274976) (lf 15906676941) (lf 15906676941)) (lf 98964973010996)) (node (node (lf 88859811120685952419553286) (lf 8322482272) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 122059750949006) (lf 6125039686479826386958) (lf 122059750949006) (lf 122059750949006)) (node (lf 16577773782) (lf 972891874627551292) (lf 16577773782) (lf 16577773782)) (lf 126452763705446))) (node (node (node (lf 10403029131) (lf 8322187310) (lf 10403029131) (lf 10403029131)) (node (lf 12550824083) (lf 1022439171941974048) (lf 12550824083) (lf 12550824083)) (node (lf 121510733373595) (lf 990896381558767636) (lf 121510733373595) (lf 121510733373595)) (lf 3342661)) (node (node (lf 98966046916740) (lf 119853210615862) (lf 98966046916740) (lf 98966046916740)) (node (lf 69823216705583) (lf 1044959922079203408) (lf 69823216705583) (lf 69823216705583)) (node (lf 128108608413863) (lf 7674566195271317061658) (lf 128108608413863) (lf 128108608413863)) (lf 3391869)) (node (node (lf 2214780943) (lf 117656066375764) (lf 2214780943) (lf 2214780943)) (node (lf 8560262142083443769540) (lf 855760899175579660) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 129757943038128) (lf 7010555471708161441828) (lf 129757943038128) (lf 129757943038128)) (lf 102263507894330)) (node (node (lf 7046897705) (lf 1022413881831981068) (lf 7046897705) (lf 7046897705)) (node (lf 14698602707) (lf 792711603769704462) (lf 14698602707) (lf 14698602707)) (node (lf 1711436586065756220) (lf 990910679236673616) (lf 1711436586065756220) (lf 1711436586065756220)) (lf 810742497369554988)))) (node (node (node (node (lf 1204363) (lf 963864884700430380) (lf 1204363) (lf 1204363)) (node (lf 837764100167843978) (lf 1022405086275698708) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 103367511432038389123694614) (lf 8560289127390813863950) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (lf 3195149)) (node (node (lf 1171471) (lf 98961684086836) (lf 1171471) (lf 1171471)) (node (lf 31339772698647) (lf 138000520937520) (lf 31339772698647) (lf 31339772698647)) (node (lf 8523620447) (lf 720658407778156566) (lf 8523620447) (lf 8523620447)) (lf 3178841)) (node (node (lf 10268893333) (lf 102263037788218) (lf 10268893333) (lf 10268893333)) (node (lf 8338874188302428700867) (lf 5903624713299868942348) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 893003) (lf 7969849208440028119066) (lf 893003) (lf 893003)) (lf 1026915281966759980)) (node (node (lf 10805772432) (lf 1026938369496318038) (lf 10805772432) (lf 10805772432)) (node (lf 114912724082885) (lf 7010429358823966933006) (lf 114912724082885) (lf 114912724082885)) (node (lf 1859795) (lf 990893084902883376) (lf 1859795) (lf 1859795)) (lf 1035945570965700694))) (node (node (node (lf 188423) (lf 98959670804526) (lf 188423) (lf 188423)) (node (lf 1062946280693907620) (lf 1022425977131155478) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 9076770979996205891734) (lf 720657308266528788) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 3309863)) (node (node (lf 10805715087) (lf 963869284357554228) (lf 10805715087) (lf 10805715087)) (node (lf 33539064487963) (lf 124807857881148) (lf 33539064487963) (lf 33539064487963)) (node (lf 843875) (lf 792716001816215574) (lf 843875) (lf 843875)) (lf 3375461)) (node (node (lf 6107127819) (lf 1035930176930496570) (lf 6107127819) (lf 6107127819)) (node (lf 98531217821732469624815622) (lf 5903651734897633214476) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1663147) (lf 990893083829141536) (lf 1663147) (lf 1663147)) (lf 8926494766)) (node (node (lf 125905692598437) (lf 1026940569861783642) (lf 125905692598437) (lf 125905692598437)) (node (lf 8707854109071898083468) (lf 5903651735997144842254) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 16443539636) (lf 936849882932019256) (lf 16443539636) (lf 16443539636)) (lf 8926511200))) (node (node (node (lf 1253509) (lf 102261024309294) (lf 1253509) (lf 1253509)) (node (lf 11879686289) (lf 1022407286104293408) (lf 11879686289) (lf 11879686289)) (node (lf 119311374549144) (lf 7010555462912068419604) (lf 119311374549144) (lf 119311374549144)) (lf 3309881)) (node (node (lf 12013723795) (lf 1026922976333217846) (lf 12013723795) (lf 12013723795)) (node (lf 4094124077) (lf 1022435875822960708) (lf 4094124077) (lf 4094124077)) (node (lf 134705543946405) (lf 8191237156723686408214) (lf 134705543946405) (lf 134705543946405)) (lf 3424627)) (node (node (lf 2214764557) (lf 1026932871938179148) (lf 2214764557) (lf 2214764557)) (node (lf 7047094345) (lf 7010501415318493364236) (lf 7047094345) (lf 7047094345)) (node (lf 7449927727) (lf 7969885240535582031904) (lf 7449927727) (lf 7449927727)) (lf 8926167094)) (node (node (lf 126455112851590) (lf 125352648048740) (lf 126455112851590) (lf 126455112851590)) (node (lf 12396644407632368042000) (lf 7010483402019495477262) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 13872496543863466164280) (lf 120960775290940) (lf 13872496543863466164280) (lf 13872496543863466164280)) (lf 8926511224))) (node (node (node (lf 11476787339) (lf 117656066375726) (lf 11476787339) (lf 11476787339)) (node (lf 31339638464533) (lf 1022413883442593828) (lf 31339638464533) (lf 31339638464533)) (node (lf 9224371956933029675162) (lf 990910675210141716) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 3342663)) (node (node (lf 84023517546404981246148614) (lf 8322285622) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 8523341879) (lf 124809469722718) (lf 8523341879) (lf 8523341879)) (node (lf 9076843046387410583718) (lf 738675005310926874) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3506557)) (node (node (lf 6375612431) (lf 119855223881812) (lf 6375612431) (lf 6375612431)) (node (lf 13758980291) (lf 999876089398919180) (lf 13758980291) (lf 13758980291)) (node (lf 974931) (lf 990893084097576996) (lf 974931) (lf 974931)) (lf 1035940071326973957)) (node (node (lf 15637749927) (lf 1022425976460066828) (lf 15637749927) (lf 15637749927)) (node (lf 14698569875) (lf 8191147080333092323342) (lf 14698569875) (lf 14698569875)) (node (lf 14093884496544902529086) (lf 999920078051590232) (lf 14093884496544902529086) (lf 14093884496544902529086)) (lf 837764092583657516)))) (node (node (node (node (lf 1597587) (lf 1026915279752134700) (lf 1597587) (lf 1597587)) (node (lf 33538393350157) (lf 124804502355988) (lf 33538393350157) (lf 33538393350157)) (node (lf 122610110881943) (lf 7010438369321756573716) (lf 122610110881943) (lf 122610110881943)) (lf 3195157)) (node (node (lf 1187857) (lf 8043618184630142189620) (lf 1187857) (lf 1187857)) (node (lf 93696104730989123407855654) (lf 1022435874480783408) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 8523604055) (lf 7969714098252183502870) (lf 8523604055) (lf 8523604055)) (lf 3359067)) (node (node (lf 10805780629) (lf 963872583160873018) (lf 10805780629) (lf 10805780629)) (node (lf 55531042086981) (lf 6789068428839538032652) (lf 55531042086981) (lf 55531042086981)) (node (lf 909355) (lf 999920073890840602) (lf 909355) (lf 909355)) (lf 94566926483500)) (node (node (lf 12013838499) (lf 117656200675414) (lf 12013838499) (lf 12013838499)) (node (lf 121510062301381) (lf 6124994650483552600078) (lf 121510062301381) (lf 121510062301381)) (node (lf 2007157) (lf 891809487940714544) (lf 2007157) (lf 2007157)) (lf 119855827910746))) (node (node (node (lf 1237127) (lf 98964368425006) (lf 1237127) (lf 1237127)) (node (lf 1062946280693858444) (lf 1130525562327777302) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 53332287348821) (lf 990879888884105236) (lf 53332287348821) (lf 53332287348821)) (lf 3457325)) (node (node (lf 11879456909) (lf 1026919677798645812) (lf 11879456909) (lf 11879456909)) (node (lf 94905178115550791936065562) (lf 16846127164) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 1892579) (lf 7010591492808599076886) (lf 1892579) (lf 1892579)) (lf 3359079)) (node (node (lf 102264984453258) (lf 102263038083130) (lf 102264984453258) (lf 102264984453258)) (node (lf 127008023044291) (lf 990876589812301836) (lf 127008023044291) (lf 127008023044291)) (node (lf 7315693645) (lf 936836688792485920) (lf 7315693645) (lf 7315693645)) (lf 98964972666932)) (node (node (lf 8412490009117514285188) (lf 119855224127578) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 14027382927) (lf 693632411967373326) (lf 14027382927) (lf 14027382927)) (node (lf 8121147479) (lf 8191210153817619808312) (lf 8121147479) (lf 8121147479)) (lf 125353252061284))) (node (node (node (lf 1384593) (lf 102263037575214) (lf 1384593) (lf 1384593)) (node (lf 3691421747) (lf 124805307662368) (lf 3691421747) (lf 3691421747)) (node (lf 12765696389844703002650) (lf 990893083023835156) (lf 12765696389844703002650) (lf 12765696389844703002650)) (lf 3473723)) (node (node (lf 1220629) (lf 112156629106742) (lf 1220629) (lf 1220629)) (node (lf 68723570810925) (lf 1022435875957178438) (lf 68723570810925) (lf 68723570810925)) (node (lf 9003056068993060733092) (lf 8191327228716233981974) (lf 9003056068993060733092) (lf 9003056068993060733092)) (lf 3408249)) (node (node (lf 1279055281669750804) (lf 1035940072937799756) (lf 1279055281669750804) (lf 1279055281669750804)) (node (lf 14564270279) (lf 792710504258076684) (lf 14564270279) (lf 14564270279)) (node (lf 15906709681) (lf 8191291205416773091360) (lf 15906709681) (lf 15906709681)) (lf 8926494774)) (node (node (lf 3288670247) (lf 8456732792) (lf 3288670247) (lf 3288670247)) (node (lf 1712333) (lf 990879888481452046) (lf 1712333) (lf 1712333)) (node (lf 1024123) (lf 7969930293024530235454) (lf 1024123) (lf 1024123)) (lf 837764092583591980))) (node (node (node (lf 1155085) (lf 126450683084846) (lf 1155085) (lf 1155085)) (node (lf 99517816152213) (lf 1022435873675477028) (lf 99517816152213) (lf 99517816152213)) (node (lf 14832845004) (lf 6493947550754970746902) (lf 14832845004) (lf 14832845004)) (lf 3211601)) (node (node (lf 117657878806662) (lf 126451891093558) (lf 117657878806662) (lf 117657878806662)) (node (lf 12819308705) (lf 5460875833932270125068) (lf 12819308705) (lf 12819308705)) (node (lf 66527500755017) (lf 792718200839471130) (lf 66527500755017) (lf 66527500755017)) (lf 3408255)) (node (node (lf 6375563287) (lf 8322285652) (lf 6375563287) (lf 6375563287)) (node (lf 1794251) (lf 7969876222341210996748) (lf 1794251) (lf 1794251)) (node (lf 2023669) (lf 792724797909237798) (lf 2023669) (lf 2023669)) (lf 6443139077)) (node (node (lf 12416589993) (lf 1022439170599796748) (lf 12416589993) (lf 12416589993)) (node (lf 12544308436063486623764) (lf 936826793187835918) (lf 12544308436063486623764) (lf 12544308436063486623764)) (lf 3162371) (lf 94566321930284))))) (node (node (node (node (node (lf 1138821) (lf 918828888426643500) (lf 1138821) (lf 1138821)) (node (lf 3959791659) (lf 1022424877082640398) (lf 3959791659) (lf 3959791659)) (node (lf 52232775721031) (lf 990896381156114446) (lf 52232775721031) (lf 52232775721031)) (lf 3383707)) (node (node (lf 112711552835723) (lf 125352647884846) (lf 112711552835723) (lf 112711552835723)) (node (lf 1098979476296319124) (lf 1022418281623388198) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 1810636) (lf 7305604289999667413014) (lf 1810636) (lf 1810636)) (lf 3391829)) (node (node (lf 5972893719) (lf 918836587021303866) (lf 5972893719) (lf 5972893719)) (node (lf 1515697) (lf 6493893502061884063756) (lf 1515697) (lf 1515697)) (node (lf 13282196222757367775272) (lf 855768595756974106) (lf 13282196222757367775272) (lf 13282196222757367775272)) (lf 94566925844524)) (node (node (lf 6375530511) (lf 126452159529044) (lf 6375530511) (lf 6375530511)) (node (lf 44535388921925) (lf 999920072951316492) (lf 44535388921925) (lf 44535388921925)) (node (lf 2056439) (lf 990893084231794726) (lf 2056439) (lf 2056439)) (lf 8926494804))) (node (node (node (lf 303109) (lf 1026915281094344748) (lf 303109) (lf 303109)) (node (lf 90673421238057828838834188) (lf 124809334915092) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 122609976631447) (lf 6789095454835348815892) (lf 122609976631447) (lf 122609976631447)) (lf 3391773)) (node (node (lf 2214731789) (lf 918833286473154612) (lf 2214731789) (lf 2214731789)) (node (lf 66524279136281) (lf 1022424879901212728) (lf 66524279136281) (lf 66524279136281)) (node (lf 53332689952801) (lf 738672806287671318) (lf 53332689952801) (lf 53332689952801)) (lf 3539291)) (node (node (lf 14564139161) (lf 1035930175722487866) (lf 14564139161) (lf 14564139161)) (node (lf 918844288368394372) (lf 8559955859918876213260) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 1941731) (lf 8191102054232423186464) (lf 1941731) (lf 1941731)) (lf 112159112134702)) (node (node (lf 55528357404707) (lf 117656066654294) (lf 55528357404707) (lf 55528357404707)) (node (lf 121509793800333) (lf 7231799294908138962958) (lf 121509793800333) (lf 121509793800333)) (node (lf 8389566565) (lf 1044931877553012784) (lf 8389566565) (lf 8389566565)) (lf 126452897726560))) (node (node (node (lf 79791760605869320014184452) (lf 6442893358) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 91277957943850287122169894) (lf 1022424877887946778) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 103971162662587912732344344) (lf 7010501419716539875348) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (lf 3309873)) (node (node (lf 1543675923) (lf 1026919679140855860) (lf 1543675923) (lf 1543675923)) (node (lf 1126004372998078634) (lf 972881979761164350) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 107598678076773038304280644) (lf 120956345876502) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3309929)) (node (node (lf 981886983751221386) (lf 1035940071327039564) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 5436416071) (lf 7010483400919983849484) (lf 5436416071) (lf 5436416071)) (node (lf 1941733) (lf 7674701306558673305632) (lf 1941733) (lf 1941733)) (lf 98964099989511)) (node (node (lf 56628540203047) (lf 126451891093600) (lf 56628540203047) (lf 56628540203047)) (node (lf 122059750981830) (lf 7969687072256372719630) (lf 122059750981830) (lf 122059750981830)) (node (lf 7986798647) (lf 1044939574134423612) (lf 7986798647) (lf 7986798647)) (lf 126452159528965))) (node (node (node (lf 7379454317793767374980) (lf 6443139118) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 12148170915) (lf 1022435873407041568) (lf 12148170915) (lf 12148170915)) (node (lf 122610379350219) (lf 120956211658772) (lf 122610379350219) (lf 122610379350219)) (lf 3178821)) (node (node (lf 99516071190675) (lf 8456405046) (lf 99516071190675) (lf 99516071190675)) (node (lf 4228341815) (lf 124809335406672) (lf 4228341815) (lf 4228341815)) (node (lf 108203214782563297027211302) (lf 720660606801412122) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (lf 3187075)) (node (node (lf 2214813711) (lf 1026938369496236116) (lf 2214813711) (lf 2214813711)) (node (lf 14564335817) (lf 828739301277106188) (lf 14564335817) (lf 14564335817)) (node (lf 1908913) (lf 8560289137286418513952) (lf 1908913) (lf 1908913)) (lf 1026922976333217799)) (node (node (lf 7046766629) (lf 1022405085738827788) (lf 7046766629) (lf 7046766629)) (node (lf 5839167571) (lf 7010510423617259749390) (lf 5839167571) (lf 5839167571)) (node (lf 2056379) (lf 8560226106682844512324) (lf 2056379) (lf 2056379)) (lf 6862999537914772619308)))) (node (node (node (node (lf 1138823) (lf 1026915279752036396) (lf 1138823) (lf 1138823)) (node (lf 11611234443) (lf 138003474399246) (lf 11611234443) (lf 11611234443)) (node (lf 103367511432038939215151174) (lf 990910674807488526) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 3260681)) (node (node (lf 7527046280383705464964) (lf 8456699950) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 34638441930803) (lf 1044959919260631078) (lf 34638441930803) (lf 34638441930803)) (node (lf 6510338139) (lf 8191048005539336503318) (lf 6510338139) (lf 6510338139)) (lf 3359063)) (node (node (lf 3825475609) (lf 1035930175722389562) (lf 3825475609) (lf 3825475609)) (node (lf 4765294659) (lf 990869992742436876) (lf 4765294659) (lf 4765294659)) (node (lf 1049465172316979368) (lf 999883785980313626) (lf 1049465172316979368) (lf 1049465172316979368)) (lf 918828887084204039)) (node (node (lf 10551960982613844508686) (lf 8456732756) (lf 10551960982613844508686) (lf 10551960982613844508686)) (node (lf 12249124497688531386380) (lf 5903624714399380570126) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 2056419) (lf 990896382766727206) (lf 2056419) (lf 2056419)) (lf 117656804655190))) (node (node (node (lf 1351813) (lf 94566322470956) (lf 1351813) (lf 1351813)) (node (lf 130304007577741) (lf 1022408384944848918) (lf 130304007577741) (lf 130304007577741)) (node (lf 9076798002144061571270) (lf 8191048004439824875540) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 3195173)) (node (node (lf 5436088337) (lf 98964100251700) (lf 5436088337) (lf 5436088337)) (node (lf 12416622745) (lf 1044959920468590648) (lf 12416622745) (lf 12416622745)) (node (lf 1585320401457250336) (lf 7010510428015306260502) (lf 1585320401457250336) (lf 1585320401457250336)) (lf 3440993)) (node (node (lf 3959644171) (lf 8486529196882861523002) (lf 3959644171) (lf 3959644171)) (node (lf 1630279) (lf 7010438364923710062604) (lf 1630279) (lf 1630279)) (node (lf 1859755) (lf 8191147090228696973344) (lf 1859755) (lf 1859755)) (lf 125353251864622)) (node (node (lf 99517413499043) (lf 119854821277786) (lf 99517413499043) (lf 99517413499043)) (node (lf 8707800064226900869260) (lf 990874390923231246) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 7852564533) (lf 990910677089189936) (lf 7852564533) (lf 7852564533)) (lf 9060679776))) (node (node (node (lf 1384583) (lf 102260219002926) (lf 1384583) (lf 1384583)) (node (lf 11215841098488869093392) (lf 124809334964250) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 119311374549144) (lf 7010510426915794632724) (lf 119311374549144) (lf 119311374549144)) (lf 3473719)) (node (node (lf 12013707411) (lf 102260219002934) (lf 12013707411) (lf 12013707411)) (node (lf 9224227823600260169882) (lf 1022439173955239998) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 134705812644037) (lf 7969849206241004863510) (lf 134705812644037) (lf 134705812644037)) (lf 3482023)) (node (node (lf 1812111373) (lf 963882478497087564) (lf 1812111373) (lf 1812111373)) (node (lf 5973286981) (lf 8191075021639542636556) (lf 5973286981) (lf 5973286981)) (node (lf 15906676909) (lf 7674728328156437577760) (lf 15906676909) (lf 15906676909)) (lf 98964502642695)) (node (node (lf 92370185240710) (lf 8456700000) (lf 92370185240710) (lf 92370185240710)) (node (lf 122059348295822) (lf 6493974567954688507918) (lf 122059348295822) (lf 122059348295822)) (node (lf 66528305946681) (lf 120960238354492) (lf 66528305946681) (lf 66528305946681)) (lf 8322482181))) (node (node (node (lf 11476770955) (lf 8456405038) (lf 11476770955) (lf 11476770955)) (node (lf 1482805) (lf 1130525562998865952) (lf 1482805) (lf 1482805)) (node (lf 122610245066907) (lf 8191210134026410508308) (lf 122610245066907) (lf 122610245066907)) (lf 3162439)) (node (node (lf 98966248267908) (lf 125351037239350) (lf 98966248267908) (lf 98966248267908)) (node (lf 8523341883) (lf 124809335472216) (lf 8523341883) (lf 8523341883)) (node (lf 1108013067185963206) (lf 7969714100451206758426) (lf 1108013067185963206) (lf 1108013067185963206)) (lf 3416479)) (node (node (lf 4228128791) (lf 117656200593492) (lf 4228128791) (lf 4228128791)) (node (lf 1663051) (lf 936825693676208140) (lf 1663051) (lf 1663051)) (node (lf 974965) (lf 990888686051000356) (lf 974965) (lf 974965)) (lf 112159112200268)) (node (node (lf 11342766245) (lf 1022418279878557708) (lf 11342766245) (lf 11342766245)) (node (lf 14430134467) (lf 7010555459613533536270) (lf 14430134467) (lf 14430134467)) (node (lf 1711436586065690684) (lf 8560262142076933308496) (lf 1711436586065690684) (lf 1711436586065690684)) (lf 810742498980167724)))) (node (node (node (node (lf 1335435) (lf 963864886311043116) (lf 1335435) (lf 1335435)) (node (lf 1417261) (lf 1022407285298987028) (lf 1417261) (lf 1417261)) (node (lf 122610110882003) (lf 5903633724897170210836) (lf 122610110882003) (lf 122610110882003)) (lf 3244301)) (node (node (lf 3154255887) (lf 98962489393204) (lf 3154255887) (lf 3154255887)) (node (lf 34638307680295) (lf 1022424879364341808) (lf 34638307680295) (lf 34638307680295)) (node (lf 69825364451415) (lf 7010483406417541988374) (lf 69825364451415) (lf 69825364451415)) (lf 3211609)) (node (node (lf 10805780631) (lf 8043744288718243676218) (lf 10805780631) (lf 10805780631)) (node (lf 1613893) (lf 6051198665889813790732) (lf 1613893) (lf 1613893)) (node (lf 892971) (lf 990896381961420826) (lf 892971) (lf 892971)) (lf 1026915279751708679)) (node (node (lf 2617548835) (lf 1035945568885276758) (lf 2617548835) (lf 2617548835)) (node (lf 114912724082829) (lf 8191020979543525720078) (lf 114912724082829) (lf 114912724082829)) (node (lf 1859763) (lf 8560118009296671146032) (lf 1859763) (lf 1859763)) (lf 1035945571099918422))) (node (node (node (lf 319495) (lf 837768490630152238) (lf 319495) (lf 319495)) (node (lf 8707655931444491223180) (lf 1022435872735952918) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 9076798002144061472918) (lf 7010483405318030360596) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 3326247)) (node (node (lf 11879456911) (lf 963869284625989684) (lf 11879456911) (lf 11879456911)) (node (lf 94905178124558541550665770) (lf 118753900298300) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 811075) (lf 7010555464011580047382) (lf 811075) (lf 811075)) (lf 3424613)) (node (node (lf 6107389979) (lf 1035930177198932026) (lf 6107389979) (lf 6107389979)) (node (lf 12027736550504451858438) (lf 6789095450437302304780) (lf 12027736550504451858438) (lf 12027736550504451858438)) (node (lf 1126029664382959786) (lf 8191183119025716002848) (lf 1126029664382959786) (lf 1126029664382959786)) (lf 8926511150)) (node (node (lf 125906229469349) (lf 1026940570264436826) (lf 125906229469349) (lf 125906229469349)) (node (lf 14027415751) (lf 6125012664882062114830) (lf 14027415751) (lf 14027415751)) (node (lf 2023543) (lf 120958627577912) (lf 2023543) (lf 2023543)) (lf 9060728928))) (node (node (node (lf 1384581) (lf 1026922976333217838) (lf 1384581) (lf 1384581)) (node (lf 1450157) (lf 1022408385615937568) (lf 1450157) (lf 1450157)) (node (lf 14564262040) (lf 828743699323617300) (lf 14564262040) (lf 14564262040)) (lf 3359035)) (node (node (lf 14161207443) (lf 102262634922038) (lf 14161207443) (lf 14161207443)) (node (lf 68723570860077) (lf 124809335308356) (lf 68723570860077) (lf 68723570860077)) (node (lf 9003074085041039229124) (lf 8191246163922941165590) (lf 9003074085041039229124) (lf 9003074085041039229124)) (lf 3506547)) (node (node (lf 4093911061) (lf 112158239883340) (lf 4093911061) (lf 4093911061)) (node (lf 7047159881) (lf 747674507984289804) (lf 7047159881) (lf 7047159881)) (node (lf 8523735087) (lf 990900780410650656) (lf 8523735087) (lf 8523735087)) (lf 125353251864630)) (node (node (lf 126455045701766) (lf 125352782266468) (lf 126455045701766) (lf 126455045701766)) (node (lf 1513254010118275088) (lf 7231844330904412749838) (lf 1513254010118275088) (lf 1513254010118275088)) (node (lf 13872496543863466033208) (lf 999917870841004092) (lf 13872496543863466033208) (lf 13872496543863466033208)) (lf 8456732677))) (node (node (node (lf 13624270987) (lf 119853210615854) (lf 13624270987) (lf 13624270987)) (node (lf 33538661720085) (lf 1022418281489170468) (lf 33538661720085) (lf 33538661720085)) (node (lf 9224371956933029609626) (lf 8191327227616722354196) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 3375437)) (node (node (lf 83573018345606) (lf 8456503350) (lf 83573018345606) (lf 83573018345606)) (node (lf 8523341871) (lf 138003609256030) (lf 8523341871) (lf 8523341871)) (node (lf 1108012517094375590) (lf 6789149501329412243482) (lf 1108012517094375590) (lf 1108012517094375590)) (lf 3539325)) (node (node (lf 6375858209) (lf 125351037239380) (lf 6375858209) (lf 6375858209)) (node (lf 14698520779) (lf 1044912086343712780) (lf 14698520779) (lf 14698520779)) (node (lf 974899) (lf 855774093315112996) (lf 974899) (lf 974899)) (lf 112159112527948)) (node (node (lf 11879653541) (lf 1022431474018287628) (lf 11879653541) (lf 11879653541)) (node (lf 48933972369429) (lf 7010591488410552565774) (lf 48933972369429) (lf 48933972369429)) (node (lf 14093884496544902398014) (lf 1044956074325377112) (lf 14093884496544902398014) (lf 14093884496544902398014)) (lf 94563637575724)))) (node (node (node (node (lf 1597603) (lf 1035922479141093420) (lf 1597603) (lf 1597603)) (node (lf 33538124849165) (lf 1022424877485293588) (lf 33538124849165) (lf 33538124849165)) (node (lf 135804250415303) (lf 990874391325884436) (lf 135804250415303) (lf 135804250415303)) (lf 3277077)) (node (node (lf 1140973581) (lf 837768493180338228) (lf 1140973581) (lf 1140973581)) (node (lf 93696104730988573316399126) (lf 124809335144496) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 14967070935) (lf 990879889018322966) (lf 14967070935) (lf 14967070935)) (lf 3391835)) (node (node (lf 12416393365) (lf 981886979791339578) (lf 12416393365) (lf 12416393365)) (node (lf 97926090784102505085681668) (lf 666609714691473420) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 811083) (lf 738678303845810208) (lf 811083) (lf 811083)) (lf 94566926499884)) (node (node (lf 11476983971) (lf 8486529212276024311894) (lf 11476983971) (lf 11476983971)) (node (lf 114912724033677) (lf 6493929531958414721038) (lf 114912724033677) (lf 114912724033677)) (node (lf 8389599349) (lf 936845484885508144) (lf 8389599349) (lf 8389599349)) (lf 1035947767908483077))) (node (node (node (lf 1368199) (lf 98964502642734) (lf 1368199) (lf 1368199)) (node (lf 34637904994343) (lf 1022405086678351898) (lf 34637904994343) (lf 34637904994343)) (node (lf 66526426882133) (lf 8191075026037589147668) (lf 66526426882133) (lf 66526426882133)) (lf 3506477)) (node (node (lf 14026940557) (lf 1035926877187604532) (lf 14026940557) (lf 14026940557)) (node (lf 94905178124557991190806554) (lf 124809468690492) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 1859779) (lf 7969822184643240591382) (lf 1859779) (lf 1859779)) (lf 3408231)) (node (node (lf 119857170497674) (lf 102263038115898) (lf 119857170497674) (lf 119857170497674)) (node (lf 15503909063) (lf 8191048000041778364428) (lf 15503909063) (lf 15503909063)) (node (lf 7315693613) (lf 972865486348320800) (lf 7315693613) (lf 7315693613)) (lf 98965106982964)) (node (node (lf 8412526037914533249156) (lf 119855224160346) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 14966988943) (lf 7010456380421731205134) (lf 14966988943) (lf 14966988943)) (node (lf 8121147447) (lf 990910677626060856) (lf 8121147447) (lf 8121147447)) (lf 125353252077668))) (node (node (node (lf 1646737) (lf 112156629106734) (lf 1646737) (lf 1646737)) (node (lf 3959857203) (lf 137999447195680) (lf 3959857203) (lf 3959857203)) (node (lf 12765696389844702937114) (lf 855765297222090772) (lf 12765696389844702937114) (lf 12765696389844702937114)) (lf 3506491)) (node (node (lf 5704425491) (lf 112158642372662) (lf 5704425491) (lf 5704425491)) (node (lf 8389107765) (lf 124809335324742) (lf 8389107765) (lf 8389107765)) (node (lf 9003074083391570215076) (lf 999920073622405142) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3424633)) (node (node (lf 1279055281669750796) (lf 112158508515404) (lf 1279055281669750796) (lf 1279055281669750796)) (node (lf 15638012103) (lf 7010555458514021908492) (lf 15638012103) (lf 15638012103)) (node (lf 1941713) (lf 990910676015448096) (lf 1941713) (lf 1941713)) (lf 8321941511)) (node (node (lf 3825541159) (lf 1022395190134030348) (lf 3825541159) (lf 3825541159)) (node (lf 1712273) (lf 8191075022739054264334) (lf 1712273) (lf 1712273)) (node (lf 1040507) (lf 8191291221909447508030) (lf 1040507) (lf 1040507)) (lf 94564442816556))) (node (node (node (lf 3020038157) (lf 8053850158) (lf 3020038157) (lf 3020038157)) (node (lf 101716973625493) (lf 124809335046180) (lf 101716973625493) (lf 101716973625493)) (node (lf 14832845004) (lf 6789095455934860443670) (lf 14832845004) (lf 14832845004)) (lf 3244369)) (node (node (lf 1253401) (lf 8322482230) (lf 1253401) (lf 1253401)) (node (lf 1564857) (lf 5534662810227242549260) (lf 1564857) (lf 1564857)) (node (lf 66527500754985) (lf 7010555466210603302938) (lf 66527500754985) (lf 66527500754985)) (lf 3441023)) (node (node (lf 4228079631) (lf 8456503380) (lf 4228079631) (lf 4228079631)) (node (lf 1663115) (lf 8560172032700990390284) (lf 1663115) (lf 1663115)) (node (lf 2056437) (lf 990888686185218086) (lf 2056437) (lf 2056437)) (lf 6443139079)) (node (node (lf 15637815465) (lf 1044959917515800588) (lf 15637815465) (lf 15637815465)) (node (lf 102762974708232082422267924) (lf 120955809005582) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (lf 3195139) (lf 94566456148012))))))
set_option maxRecDepth 524288 in
private def p22659 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x11e429b83f507e6083c10580209077064c25747ef84da09ac1ba469d8bc60ba435846939c5a1a72332c6e10d25198633286608d871b3c36146f98bc60ba473446578bc6098417382b6831b23240c6854b0fdd0636465818d114220ec37586fb118d17d637c86570bbe17d42bb82b6918f195c465818d1c42228245dce310dd520ee2f185390bd217bc2d382d7118e153c3f7474987d6122c22d47478bc604dc247845e8e8b39fc29b469f8dde1ab2300c5c10aa617ca2fcc52d0b2a11e20c7c571159d063641d85f90c02063c34f88bb0276063423487450dda1d2446487470b4e231c2a6854f115202443f78e4781060b845b94749831e1a7c45d81390276063423484711cde1d244644dfd81e633423a4c7450e9239fc0c68e451c8e1fbc44cc2e11b851d1e2ef85390bd11a7e0c781290bbe3a6c44c85f99cde155c2ef8e9b0bf1181e1ee83c88bf31bf42fc418f9d3639bc2ab85df0bf21bf4300869f031e22ec3a38e80831f39bc2ab85df031a3a6c3a487451bf6119c46485f90df2181c375818f0a8614ec3f78e73118d37ee2f38dfb059a37f4135826d1d0d3a7630780469bf7179c29a8211042637ea32ac6a90ca93a06096845c9cf30fac20846cb89da143a292c6cb0a4939d61be853686f3179c2cc826b04da0de423d4e7187e6008223ac5e708ea16641674e658c021bb272fc5e106e2150473c4e578bc215c4567869d0be6181c2b78e5e9b7b1bec34e4acf8bc2117c22e851b1d012266300869f08ba1d1e1f488ae8e87177c2fc462b8bce084c09d82cc886f017c0318194831b18ac0c688c11192177474d87470e860c0418182ff1196226435886f90c0e1aac0c98d2f1cae34da0c6c18d119238a43f785431d36177444c88cb0d621be430386eb031f39c4457418d9d3623240c6818f0c56378c5678437090637141708e7b0fdd1ac62e285f68ae3177437c86fd0c0e1804375869f0ae10636464818f0c560632302c6050d6118ae41d82f1113106364608193027204ec0948e9b0bce1d243a287470e86378c6a6846b06160c246e28dab1b7a0b843f7820d058e163413580211132395c35586070c5606340798295116a3644732833d1ce9395e0f484af095a02c41a981130c5b011c72b82aa831f0b8c21b8129119217744608e9b119620ec2ab85f90df21c0c30386050d5618b40c9818e8ae3117c22e85150ae217a20c7c4af031e0f4404a83ca886f10dc4654e718b5217a221bce7105c623241b781290bba3a6c41d85570bf21bf4300869f08be10da738c8c91d36232c7388e9c9d3f034c09f4e9d8bba3a7434e869f0c0e180437586fd0bee17e42b785110bd13a761b781291bc6117c23688ba9d17034c07e44518a863a2c2f9444d889a018c2284e9b91961254460443786fa22ea218c4370b1610c274cc5570bbe171417985f49d2f071c6c7437f86fe0dec0104e958bbe17a4749ce6d1d23177c2e085530be9139e25a84e69d1f12ec746c3731cf53a2e73685ee83a312f426081d08d93181c36485248d4b18143524e898dde1a7a743c38306f13a1603d813906f30e04010437586f20dd40104e838be638ae715869e8d831b0437f4e818aea17ca73fc4bf0982008273ec6f30cf71b3c33d4e7b8aa2391273cc6fd0c021a7c37c86070dd617a42b8845a9cef177c2fa4e758342075a739c4bb0a9e3912738c83b1cdf0bcc44c4e6d9cb61be2735c2e10fdd1b0637086c09cd3098415b4e678412098415f4e658e9210bc21c8e63823603da730c5dd0bd117ce2ef85f29cbf1bac2f44e5d8d3a396e37d86ea8c831b3c3204e598c821b3c38041cf807e073a72bc6530c1f1b34307428d805e07bc0cc81be85070a0c2c2828c81a30fb423a40cf81a2033c2cd4e5584ca0b1a20bc4170836166a6a9cd531aaa0d1c6ac4d5386920d4c6a94e53833206f40dd8e518b660a1a727c1990379393614382830b6607ec2874e0f85ae383a725c03f04160742724c1f103de08d21e0c3c11c920d041dd8311075539261ac835b0755391e09e85e71c7d39162f3820d0a6d390e1b985369c8303340744e3f827a04fc16184710a6d38f61bb8536884b10a4212859a9c7701041af80669c73022c04685510469022e015808a8c5f1ba43174e3783de00fc0cc81d28cdf1b9c337460383520b6c3014e358bbe171417a85fa9c6716a42ef85c307ce17c671985f10dd6181c32b86d1056e14842bd4e338a26145c2bd82b70daa1b8432d4679819603b2301c31d0b5a020c25984cb0d6e180c31d86791c1a148c1c84e318df6195a717c5df04c2171415f8e130be938b637d86aa9c57180437e4df99bf211ea714c5e7041a0b2a32cc5df0cb2197c30086050dfa1a942f9851b08bd38362a28e0c9c1312cc2d7853f1c11389e132828a89af12ec26b4e2584960892711c5e506ee11e2710c5df05de04ac16a82070575387e09b82be9c3b37fc3554e1b864a008270cc5e507da127c1be84729c2f17941f6849f06fa11ea70ac5ab0a860b742f54e0f8bbe383c30386eb0bda15bc2b985f70572384e37e8e118dde1962707c5df0cae1be415c85770bed383604182269c17097c15b4e098352132a703c5df0d3a1a7c30386010dd61bf42f485110be538160c984ac9c07167c2a085ea9c0317841f4845a9bff1bec37c4dfd88f216641664dfb88f237e61f983f50041) (ReplayFast.packedGroup 6 0x8e2799c11b01f53cc605d83ae9e5f07cc0ea4f2d80ba01840ca4f2b838e362a794c123032a01741584745827604e416187449e4f017c1944f259cba117a791c301058d0ae609582b89e4309941434cdd87a212ba608ccdd02da304278fc11701ed3c760dc854f09bd3c6e02d84569e3316a47628e5d0e91145628a8e609e2f0f9c1fd4f158b8610f42fb8e1d09593c4e10682c69e2309942cd47c38f860f5a22dc5b90b3e116a787c53b0b4e3982786c20d1ca93c2e037808a9e1306bc11a4f0787d23bf2782c33f078d3be677f84ac88b7381c22d85150a363be277ec5a90bd2381c22d86fd1df93c0e703812d031d3c0622084ac9dff1ab43558e651bfe398428885f29dfb146c2f9468b863a14f42d683e707f61a2c34286b90d1e131c2078efb89f20cbc2774ef98be61bf477bce651cc13bd673685ea9de71a3437a4e679cce1bd2778c5eb11760ae2777c1f5039d3bb616f85ea9dd716a47624ee9863e198c0234ee78ba61acc36d4ee585420a12717c31d1c5d3b8e039809a9dc3399436e4edf81a63b7608c80f69db7168427d85d49db3033c0744ed78c16191c1284cf78a7a33da717ce2f0e913b560dc82849da71bf474487489da3150c2f54693832604b434945e99d1239942f44ecf81ea3b3631085fe9d97034c09e4ec986e21af2349c45d0d2612b2763c4c707f61a3435d4ec58a823982729c5411ca63b0e72e8e609d6722ec15d4ea58186065220cc41908a9399e30284aa9ca70fac71cc37108b538be1fd86890d41387e06980f69c17150c74a4e018b46110c2e94df98c16191c1294cf7863a131a59cc4410ba5228621f85d28e930dc470046fb8bce3aca377c5e5114111462ee84508be317742f84077807601da11bc4bb046d17a62ee85e88dd317946fc46e7805e394a370c02b1c710f0602083c08dbf178c70f46d785d238ba272c4b509c91b460ab8b388d9f178c67b46cd8a963a92363c54b1c151af62f087488d6f0b9473346b18bbe1ac215dc5e30575131e25984c6835b009c0d641ab804e06aa18fc029063d0c860148320810b008c04240f5806a03d2072c02501c902660198098839300dc0e441cb806e072a191c0290645073601b81cc866700e4199433580720cd2198c03906610cde01c83368bef177c2fb46278dde189a343c6ef0d0d184637d86108d671bec35e468f8df61a3a335c6cd0cd518c636686308d031b3434046738d9a19ca346c6b30d1918a635986288a4b1b3c29246a98dc21b7a325c6e10c951a2637086888cdb1b8435b46638cc619b2341c6630d0519d633186748cd31aa436346478d52191a31ac6a90c69001637480048c671ba433445fd8dce17f2309c6e70c6515ee36b857a8c231b442bd40478c26011a305c611008d182630580468bff182402340058bfe0012760c31d0a7a16b41c8807d0476069426542b78bc60ada15fc5e3057d0ae62f182b8857b178c15e45ef8bba17ba701c5dd1c0517ee2ef85fa88bf178422f44638bc2118a22dc5e108b511762f0845c88c3178423044c989661322265c4b30995180e2a286029cc700f47314eab87ba3aaa75fc1ef039d3a2e01e8e8a81a317940684e558bce3952727c1ef1c9d39060168e4083a700fc0e941d7807e075a1a0c0410681075601f81d4837b00bc0de44778bca11da167c5e7059d11ee2f2847a88e7179423944798bca11e2048c02b01210236015808c834713040d14315897e0c52076c02d01d903ae01680ea81d300b407444f7897a13da33cc02d0cf103e601e80f881fb00f407e40fb807a03ea04dc03b0135023e015808e812700ac04940f7807a03da077c02d01dd136625d84d889bb12ec26e44f5897a13d2279c4bd09e513c625e84f089df12f427741bb805e06ea0e1c02f038506fe01781be838300bc0e0432980620ca2193c031064d0cb6018832c865700c419542c78bce0b1a164c5e705910b2e2f382ca859b179c1664e158bba385226dc4bb09b5137e25d84de9d6b177475a45f98bca17e20e8c03f03a117f62fe800480ef026c03a80770a6d3af623481409d770d0425f83130b353ae629782130422166c1f8c3ef07e2008275bcd7d1b260a5465a44e58aa6139275ac5e10bc6248272cce5904913ace1bb847b058614da110c53f03520882758c495093626c211bc4c10a5e06fc11b4eaf8aae154c4454ead8292055459e4eab86e60f2a675cbd7193205e46754ea999e2327c0bc8bdc9d4f003c008813e8d6b37fc35a4ea3896a15542e38ea68ddb0bb4751469f8d3e1bb2753c1c709c93a9612b823c9d47155c72dc5dd1cb53a862d3853b0bd717742f54e0b84ae083411b463d8d9e18f2690c14f147d17b62ee85ec99ef08247054c4d99ee31340a48d209cb717ac2face5b0be93a6e59c8b45029e339a59cc14902aa2ce2740c5e304120b9415b46d983b62a3a35cc6cf0d71183636c860d008d0f661ec87c38f86011a737c6b70dc21bc2734c11900cd1886373862085330a64369c6ef0da615ea30ec6e90c39388646c8e2112051936370864c8dab1b8436a857a8c931bbc32446198dce186233ec2e51205185633e86e90c2938b61748e2185da212a567c0c300cd232e18b83fa8c1f011c30786988f87183436c867e8f7f1efc3e18066918f02e40334143824e019a0a0c143002a05022f4ce010b5214542f448a18bf2)) (q (ReplayFast.packedGroup 6 0xa32154c60b0caa0aa20d6c12101d5065e0ed81970359421e2a483b2962700a41a78e9c8da31b44589814d163d2ad655a8159029a2792842c52f09761304835808d00ba02f40df8234a1072bcc2528afaa10301cc73f507f949a12a4525506b8a5e41aa505c0a1141541ae11d8fbf04712bb614882a894e741ac56d834d15d91b6653986d9150541d613b8fa4956b29140a589f08c6f183431b4aa3805e00ac11d46538a5e165c25d84c10b0208e411a903520e90aae74e85d10ca60aaa521caa3029a290a524cab5029a29227dfc4bb09823efa83ec12108ad41ee0758286a0f3054c51f5063a0c628fa83bc0b10146282a83ac287037d41ce05d9071823a0652837c115019603aa44ac295112941b61d1808c94e7079c0f08a72a0d70d541a88ad2a0d341a40ab814d142541a650e81491489419e05380af13ed419652e89e702b628524b5c3a70659259e4b3896aa0c341844f88155143941860ab9060a06f003c025808c84ff09fc81b506382a22852724ce4903a541860ac89e0950b2a1455081dd151d2a160f581e11509417e0ab8ac2a0bb14b47f383caa0b701ac04d4aeb95d6299c53684a314c92bae82d8ae5094a2baa82dc4a9094e2bc282cca250952288a508ca210816284282bc11d01dd251e4a4894709f6251282ac0cd01d940de25d84c1206d414e55585d115dd414600a808ca09f1314530504d8cd61892825c039006a28d24b4c0ad1bf1259e25d84bd12d213ec4b350498b12165421a83bb0865411e5348ae709522bba822c52308c1410e25d84c103f606fa763c53d063a3b1a820c4bb097e0caa334c6690c15093e120824ea07f0e741b08328a07b0a545165035805a40d281dc11f01dd40e64fd8155144d40de0fc81be95c32b84578840b147540d6066806d1cfd3d2e2d98f4aa067125c2468918922f245c248891e8d970d7c365460f8c1e111a818c6730d311b2e0fa86caa05f0c44195502d86fa0f2a815c1f303a503e6065811501f140a60cc81ba9f7702f404543eb87d63eea813c1bf051a07ec278502584d60844163502389ee3bbc277502189be07ec26b4cf599ea2d4c0a78c44a03f04ec7a14f3181863cc280ec54907c602ec1d8501b8ad60c3270ec4430b7238742565019816a3b8a738c535042239c423943798b320de280bc5350422084c3744f0586e60f747824ee58a7613ec7725015830a2f4a809c11701f110be19f8f75085e10e427b8e6303ea404600d81cea01f046407d46b38d661baa806c05b01ed0de623d838306f110be19f85cb085d402e2378dfaa01301b41655007897a390a802c317098d400e33087051ced3cf679e80f31989192632486dca00339dc28e82b687ef192c35486d504f20fdc2eb4fff8ba20fea7fec6b90d453fee0fd81c29ff31a9437a85ee9fef08d411d825501193b9638086ff0d721aa426485d5034a3b927fac2651c4e0a1408f80ea9fe706e42a782349fe337fc73b483b8e06181441d4fef847a08e40d7820f0041387670e85f29e97153c7a54fed8b5239827f5c0cf0cfd3fa606b80d50b353f9e03580b301350ed61fc80c701c90eb61da852907593f961d4839b0a6d3f8e1358211059919fe08e80ea8c6f19fc1ea41c989c6072419b86750c6d3f8601180ab0bfd107e274841f06813f7e2d984de9fbb0fe4187831e99af00e401a8cd6849f182c323824e902f016c22a480b902e110c220880a902f204421e88169fb7049422a4fd981a6398a7ebc5290a6a08d21d2c2ad06190e5e1cb83a50a6d3f5608680c7081603d27e9c4d306553f4606c859a9f9f06740df4fcd89a206fa7e5c0cd01d53f2661b815b1a713f1e036808c9f8b01e409f41cb852a065c0e5409980d202627e1ce771f83384c15b4fbf83ee06fa7dec1f903793eee2de84410916103a6ebcdd71b9a129c69f4fb98a2239da7dbc6110db53ed673784c69f67028c0508d2a9f6302bc0528bce9f5f0d4c5764fad8c16142633485089b5f34b46d784a91b593eae77085ec9f5316342cc84329f4f082c29b4fa5832e06aa7d1c22d03793e862d38e949f3f00c401583ae8e871d0c70e84ae9f3b150c2f74f9b824203ba7ccc05f03293e5e13682cc9f2b10f407183e707f93e4e05d80929f23045c07d4f8f80da04fa7c6c073027d3e2e0bc8bd49f13192c13c4f8781c609e2768c2e11da110461f384109da316a47684f85887a12b27c1c53d1ec13e061b883909efb3a747be4f7f8b7217da7bec6990891185630a80849ef7034c07c4f798b723d6a7b5c6a70d4a19843818f6a9eef016c0754f758b960cfc2774f73835216bc2644f7185ea1ac27b7c25d0da93db617b85f69ed70bbc3a185f70a3a15dc15f4f6985ee3da277ec3e90b723bf2367c2d30d9d3da62ab87429ecf16a42f64f65818206527b1c3e908b93d8618e84ca9ebf10941e44f5d86fe14da76ac5b31da93d6e7308e6d0bed3ae675c82cc9eb3172c2cd4f578b66135a7aac4f91d453d4e03580209ea3150c7304eed8b563bb2208c0f3087e10427a7c11501ed3d3613282cc9e9706e426c4f498b8a1a8435286d50e06146471a4f4786aa1f0a2e3c4b50b8e1b527a2c265059115c62b885f69e87084c1654e058c0a38127a0c2df0b5617b279fc6a90bad3cf607e8e8b01aa0b2279dc6110dd53ce6032806108ad3cde2cf8ec49cf303cc73c4f358a6a) (q (ReplayFast.packedGroup 6 0x133c05583530b3618243178197218108f600a80110176023411e8da107f243146cd423d86d6432a0d5cd290292055467e8b5d01a6426c65a408f87f2429c1d38d9a8007314c047827b196a000c869407f813a02bc7e383a31b3d000e629808f04f632d40348d6b0006424c03f84571b4101fe0618d9f013a040401a8025008603141a98e9d0c3e039413a90a08007314c034808f04f632d41998b5d1b46040401a8d6b004a010c062801b024a048c6d08d93050609d4072861f0c6201fc0d58fa5000635f411e90bf1b3908f61a490d480ff010c03f80831d3a2c4c1a98d9b1b3e0e744538445115108ce119852b04790cce0808d6b0086031400a80110036185405d808b0246085c6c9827501ca187c3188fa5217909ee00880d319fa05240a78d2916ba045c30a408f80be0d0c1af836906d60d946ce8d9f1b42366c08680d7011e32d206bc36b1b420d946cd835f1b3a0c3c1b48d9f0686102c866866f068d023e0128043002a034c67e814f16ba3f9c0468bed070a0fc2034cc53004a010c00a801100d232d40698cfd011e09ec694811701ae0ccc0a78b5d1b46185405d8fe7011a0e8c1eb835f17da0e146cf8d9b1b3a0fc60528ee88667045c00e8fd31b360fe46d0836b08ad035e5498a95021a042c6d08d93215e108c06b427b80d232d40698cfd0292314a0e6d09916b9023e0348cb5068618946ce90cf1b360d3c6d0811b08421152034c3331b3a433c6cd8069069e36841a68d9f077636941af90c7024a030c8494069866636748678d9b06be314c0808035004a010c008801b003a023c20f81cd00b60274306861704f642d46948615018602d45ae8d9f17da01a410b81bb037a09a4728427b802a0044004801b15262a5406b83f104f60ac20e6c0091c76049485a8d28811f0ccc6ce90cf1b360d7c629801b1b420734261808f0376134426684c307f2040401a8025008600545498a950c360c8c31986090cce08ac721808c8ccf2d74055809f213d186e00a8385011a2d741c585651b3d13461fc8101006a00940218011013a011c331832309a2434a309c05b0561134602d861501862d741c58d9e811f073426884c318a60ccc6ce90cf1b360fe40808035004a010c00a800904de09a40dc83b5050e187c3358e9d064602741c28e3b011e048c5ae80a71a5107361998d9d219e366c1af8c53020200d407880250086031400d81bf04de09a41da861b0c3e18843098e9d0cce393427084ed1afa3adc07a81cd0812025c85d8da48ccf002404e8e3b024634a405780a1213d0cce629801d0c4a0ccc6d0904d0c3b102c080801b061e0fe486a83b504de06fc26183210c3a199a86ac40b0c36187633783308667189430e8c5306d6433c6cd833301e20044004801b013a019c09381cf1d6d0cce187836b020200d40128043003617fc337833308ad434e85b8d28866703c40938eb703a613841994625868a433c6cd461d98a6040430e8da1219e366c312844c8ce70efc5f64625861e031420280f50c4a19cc19850d18c4203d2867c01d1fa5187600d801d0c3a41367e98d9a8c3b3f54311861d020241341da84c304de06fa866c101006a010c00a836906ca367c6cd8fe115da2d72826c3f9061e3f5482683208087010c6c981d903be40446be50cb824a1852864c4d30a1d431e0b88d28a18335f427581d28087010c65a8309218143161d38da2a187005404550c19a5205bc17f8d98a17f13b40e950b5a16a0f1485550bd839e35f285dc3c517d942e62348480a16f055484d8b5ca16b05c46d250ad861e0cc2373c3650655114e1af834087af053c5ae80bb051b0e9c04640d7824e0dac229404383b2010c6c9811901ad0356008800906c22b3a022c0bb0119010e0658c5301a633f402181171fb9010e0f68da703b2006c0ef8d7d03a613b46ce801d03ca35ac5498a9509d63fa41468fd31b360c3c13784e10196314c0228043018a03546d083f901ca186c3378335080a03ea06ac01d03ca35ac0f68da703b2077c6be8fd31b360a8406580d50dce085c62980d319fa0dac1eb8fdd829234a206bc0d705610f5e008800900ce185405a80c316ba2fb41eb8d9e81af04647ee80d715262a548568d7d03b635ac13d85cb01f542b60ec9010a13b02ec0454fdd83b2006c7ee8da703c242b27eec26f0196314c022804303b2031400a8a93152a42747f485b31fba143a84ec0cb01a633f406a857d050e4274859c3091a51427608c816b213a10b46d24fdd80be0d7c1b4836b06ca36746cf8da11b360fe4072861f0cd63f74858c385071602345ae50af81ae006c7f4827b1f9942b60e98d7ca1572fb4854c16d02ce32d40698cfca14f0fe41938d9aa14b0c441ac8326a1471744850c3091b250d1e1a38330a13f367c1de8beca13b059407d8cb4a13705b484ccfe717d9425e03580b301193dee0b58171196a3dec67e46e180da1b8284ac0cd0359424e004801100cd0a0606780ea84f70a0413d859aa1230e9c1934ee980720c3c774508f84f606fa846c2010a1d40a603780710a6d107620e8f7a9fa70d947e941ef83de40a2042c30f09c60cca034c069071602127bdc11b1ef5422e059808a8c2b00ac05d806687af0d34052838b00d218541eb431f868a0c3c198831f0c6619c2844c59f0bd52bb61a1805f0cce3f741c2808c8cab077c576428d89a2) (ReplayFast.packedGroup 6 0x7bc27584d881af007406b50318bc20fa4369502f8362386a810c4df204206ea805c54906e63aac1e38d7d16260eba804c3730a923aac6be83b0a00701b40484fbd84ca400c0668e271f7a0a1a801c2651fea06f403081f920f5193e0e3829d048e19043274f0984163c227f0c2e711cd3f761bb85490e8920464a4808310213f4629d85a709913a1e2cc82691d0e11ea7e6c37d0e893ece1f9838108e53ec61bb8e7a9e4b0dc47928f0e9f4b22ec32b4fa38a963e6610682349ef73c5c7f14f5789f63a8a7a4c5eb1cda3dc278ec54b06fa391278bc017003604fa78ac09100de402277acef51ced3c4612f82d105713bb615185bf0ba93ba625e8f5c9d73179c75c47458bce1d1276dc3451dd139c61098e708ca7149c32941c98696072275fc4911e293aee2ef8f489d6f010475d48a98b8a22a274ec05b1f9518c61ab86309d1f16a478b4917a066245a728c5272109393e232900a882317242084e2f8b5a38ba11bc527046d0ade13082b68193041c064441f807a107a0edc1db20e939362dd8eda8ccf07ec3334e3b83f63f326d3c1f9211d3686293906a8133027c04c4d9f83ee3e8a6cec0a51f65366e0588fb089cb170427246b78bc61ada6bec06b21152fe608e8fca96270d648174aed86c64102567c5b31e392a560178e4e91530ba480186f8856f081c17482b6902f05b40b88bf88a1309a4284469b82aa315a34bd0a509dd19ce339880d0a8625f2339c97f12fa19cc48582d90d2e1a6c0fe85c511c11a6e17688668d2f0984470467392fa15044a186731d1e25da339c53b12f917ee22f8e2b0bf507f628885171f85050e0fe814281af0c9c06b832a8cd702fc049466786ca4322064c40b019203d2198c40709460cc481884468663101c19844f58b9613d2319c1bb1eae06f2318c1ed0c1b044c30646258a9615b2310c0eb01de005484981b30115187e05e81cc8c3b02dc771461b82ea2e8a30bc0bf07463f1a30ac07b00f214da11ec0bf04791426133802089a3007c0de419983323afa266c3730a9214da261c6e9089304e401044458a820dc41c6441f822e2b3a1f8c5e71e210f5e2a48eab076b02dc03b43ad8aea0fea1b6ceed04ba3cea1a3c05f102d032e06583aa864715f42c6828684f702ec0e6c06d011506ae10486d68197154404583ac80ff3a7434c844a800701fc65a80cb18a6034c67e81490005065e2e882751169039606d8fd081af153426c40d5845614da062c30f068d01fe03f80039a523cb40014085802a026a03fc00300ba059467e90a91dc62fb2034c3970119000e00180cd019633f465a806902ca34a2034c003023a01a484980cd19fa032c65a80b502f22fb2034c05f20e2000a021c11d1d49000e00a8c5300d2034c67e80d5010a368400183f91b360f5c6d1400381aa01fc03480d319fa000c6d380851b420d5c06b8c53004a010c0628015003609ec0a7805f16ba368c0228fe7051a0e145f68d9b00663a74304861f0c66073407240d580d2034c047ccfd1fba314a03fc06918a609ec047806300fe367403480d319fa000c6d380851b420d5c629801500360d846cd830f029e2d74576866f01aa0c8c19a40d5810a368403f8d9d013a101c6d283bf17da02840ca8d28811f06ac6cf407f80d2034c67e8c53029e09ec5ae8fe706b6065a034ccb5006a000c6d380851b420d5c06b8c53004a010c00d808f1b3a102c03f8d2901aa366c034809d0bfe19bc19b832389c642f206ac0851b42102c0018da706ae035c62983f9061e18746b584c5064218cc34b90a3089101a60018da7010a36841ab80d718a6010c00e80691b3e03541b081231b2617446d1839d214e0ca422484c30a121a6a11ec39f011901a600a819500d22d741468da280d3000c6d380851b4200d41ab80d70086031400d8fe10c4203d40e7806880ff369c6d08357002a05541f8807f16ba368c1b6805f0519023e65a8015011e017c1ad83591b3e366c85881ab010a368462983f9006a000c6d3835701ae0094021801b1d3a182430f8633076a0736191826f098613140df8d6a835702ac0d5408f996a00d40018da7010a36841ab80d718a6107c202807f039a34a203fc0250086005400e814902aa0fc467e8b5d1b46367c03f808f0952183a0e6ccb518a608f467e814f02f2073211eccb5060636640c2823c883f32d420f8da5078a2fb40bc8cfd1b4611a4250441f82e205f40c38d2919fa08f680c8bec832f367c0528bec810b065c69480851b3a42ac69483c51b4a05c465a84211ef502160cb8d29010a367c1b3823d196a046c84980b9215508f60cb8d29010a08f46cf43f182aa2d746d18333817e41b211ec171215219cc6d2408598a6065c694801d047a018c0428d9b02aa2d748488da2847b065c694823d21260d8c6cd80858072010c0018da70696035c6298025015e17fc337801b039e02146be423d80be314c11e827b196908f60cb8d29216e314a0cbc011001204940cb8cb5047a019c05a8bed030a0c0c6cc423d824a3e620d5c0a50399065e62980d319fa065c0a78b5c832f0494070c0bb0329035e629810b1b2604248594069822e048c75b400380d235ac629800301c2038c0d5823d16ba053c67e8da301a6036c06c8cb501ae065c6d0812508ad065e06b8035004a010c00d801d15262a541fc90a71b360e741958d9f0986)))) (q (q (ReplayFast.packedGroup 6 0x23a447b82d91df610fc2de8e330dd637fc71882b5225917268748ef7133a0b642e44ef784c216fc87485a31dee14642ab913307ce21c2874c5a3217623dc16c8efb0b721bac6ff8e311cee147488982baa177168c822c26105b23bec3758e3105713bde73b90450dfa145c77b504585b222a2492c8d30b46249446985bf125a41143758dff1cee155c42a4925924e24ac4968e911d2a1c0437e853b0a861b0c732892510023d0444f90bb10a941164958ed11e8243e440090e9113d3e0677b86dc9d6b028c6fc49978b4644d248bc19909e51b0622684b5158e10fc4cb45159d6a168c2408ac90d82245c1f485150b7e1b5432d86a11f0224ac899892c9f0304c477ed045057d245e24089b1123e0b646e146c18b4615dc89b851504c20974495889f1dfa24b448b86c1120a15047628f811d2a0c7449389250b9616cc2a386968a2b23d428a88d2a26f247c13088ec892f274424484971e0a266a85dd0bb1d4544d61f3843f158e1b52709ce13057d44ce2ee86d30daa1bf43788fb899470b9c13081371945402e1ee900a9f6f168c1f38fb6808b01b402250dd8d521a242d1840321ba174a875c6110d0a1b6c875513187ba42fc58983aa87ff10fc1f385a30d121aa489883fe9f870bb42ab82091f8544c686e88a09ed7185409e4e2b9c561172741c55709363a0a340c68107a9147e0ba8bfa88c7177c4d88eb107d204dc7b585f708c6147c37f42b5856a3702043ce19093e021c2434fb99f723982897ce610bda150c16f87eca25b39dc28e82baa25713ec272512585924494094846920aa0574634817718bd44a62a582389d8314a41b7853506ee3b044ad51278aa6139a892c2c920aa319a864c15d02ee180248bc91712591bb616b82070a861bb228ac2d9219113ae7448e650a2a13aa891c5431eb5396672c8e769df70b642f6440f8b7a10fc1f386650d52103c77d88a0a243168c1f3843f0b7a446e55b86d49cbb39747b1473f8e7e229c46188c506f2150488c4fff8de21a2437986b90b4623a488d88ef07ce3ffa877c6ff0d613d862d1887111023b147b090ee954714d41c08383154600827b0c5a3110221ec76285411ec21bc231fc68d0c7d447e048900300e211e288ec807104620942a08f78a237168c47a88e921de3b121b2d06d06c944662448f5a8c07256c4e286031189445e2438e18a22b41bc21a51138252385a7b0c2a1063a168c33686891ec233dc0d285d105060374201433f867e172c8114ed39da617da888d0d50de13ae62e58eb89acf19ec35c84b30a7a359c7604e839d061d2234bc50b0d2e135a864c5ed21921baa4c8c49d1321443e18e8f808d8312241b983dd1e0a0f1c4938855065e3a442a981c70d8144361ee856c922f245c77e510b8aae39da884c557110142fe1ee90bf21653fc67f886ea8d831b0427350bd9d2242f437e5031a0621bf277ec91f12563bf4496510789363c1a882c549006200ac87e510391863dbc47a408787ba021a804c3dd20114406285856ca16715241ee90b2a1ff301c668816d1a9543f61ee90fb86e60eba4aace611e1e15044aa50f992563c3c492508f87d23a24732908f08c214544ac50f782b62cd287ac33d20451a4e24786929f6f16f47db88a0a0db00c401784de86cb41b41b250f3816a01da465c5a30d121aa42ed85d709f215d446584d69c5f0fa471750b787ce42da878c377076143be37886a920993ffe67b831d1ffd43b60e284f0a1d7228486e83faa1d3142c7a550e78b221654266408786e615241e38eab1626021c1d750bf9afa0f22043c0870112026a7c0c6eb1b7a423c1f486f10d121bcc33d90bf1f01439685284d6a1c7397478750e18a5a166a2e4c2610b521722743c2671d0d11de1be84768b930f9c2e450df829e2d3286ec4f921b70c5c26b45f182f2304a2e4c5c90be143267188dbd07d204c486450d982920ff227bc03f008213da86ac5bf21a9435e1b8838ea1ab09741fb50d3804a00a420050cf8a7e131a2bdc3fb0d1a15ea866c01f064a4082865c129057922862d188a0a193118429182baa09b168c82650bd8b4642f2863c12908ed22862de88a0a18b36dc81d8c66a183196c230851f8a3e1b5285fc14f080142f625a85bb206142ee27c8f4aa16f10fc1fe4d6784061492651c5e30d421a9c36a86610a420afa1fbc5a307ed2f866b38be1030e328a1b2cfdf06ca136285ac019003a04f21b2c365064d42ce1b983b0828f00740a34e3d8a9238f27b7c5bf1edd42c685284da8a8b172c2784225810615141124c5598aa33fc0a78b5e9933319c5b981551a812f5e5eb818719312f6e64e818717b542be5e98c95030e350a855c15b1a8142a65ee8c9f030e358a853ccc30c363322661c17102da300240bc8171a6e324c0c38bd0902f205c66181751741428e84f815b2143305c61f8187171d427e5a78b01030e2caa84dc11f1f9542661068f4ca12705d45cf5091a02e0de4166502f8b6640ba842c5ad063a4214847c3e9211d2c9e0ab8159164d423e1b88460a11740a40464ff782ae056458e423b9fee01b411d50859ffa132a83dc0bd012541d65ff8d4102da331a817c54d09ae40bc26c506d83620082835cd2916ba052c67e44dd89b213741ac83110a9a0c9a826c5bd087e175a19ec041067a0082819c0bf039913ae1f4846088eb11d429a847683df) (q (ReplayFast.packedGroup 6 0x1cfa438c2d920011cfe16c812b0a763bc22f0c5bf087e126473c451984c2178409b8ca321823bf2231c2610b7e06d417185a308c62742289d1330a2614647f88e608a2b266c0da82e30e7e14544cd485f8a2a1cfe24e866521dd1cae48289190a8212747ad42b58b6643aa0dac1b5056a23d227aced1025a397215ac1b511ee16e415a910711d90ad62dc81b5056a168c27a889705be038c2f686f10dd61bd43448dff0c521c4c4748e331c2e23c409490c91d211c4e2d190b689eb3c3442387f90aae150c17082f71de9125e41c887d096a435222ec265051603347fa42c58a2a205214bc49b08b90a3e42f849b1da506d60da83e90bc211642df82b50b460b144e884810c4e3c34412902505c23b446e18ab90de21b5414782971b6e363415681ce88eb12cc79d8f0e858b06d41f485e108b216fc15a85a308ea0b1423e849709ea04a4714912f0de21bac3258dff204220e4360c2a304ba0b7c7c344f58b4617841f4845908fa125c2df908f0dfa408441c82a305be038c86244978b7e220417990211592440c37f42c58b7e06d423a84f5092e3c1c24484bb08b2120415a86c1058a38a480442c58bce0b1426646c19e0e1224789900889eb116424083e90bc216fc2d186c122220bcc8108ac90dfe1bf47b78e652269125e23a81b507d217842df85a311862204151825d05e6408485e86ff1392193435486d50a16125c14e904d159a07144cd84f1085213d2360c8c31102270c12e9021096640c234bc5e70999117675d845c88eb06d42df82b504ca0b24094843b87d2116417a91071d6238ac2fb436d86720c5214cc26d02720b2212dc123032907be2df86f10dd619946ff90210a2a21c20dac2b50b460db40da89b1136612040f7843b117107be786887710360bcc44c41b589760ad478e82b5036a0a6481286270a8e096c2438f1503de1a5c164847509121cfa34bc5a320aa1a5c4ca82f309ef2de40ad8c6c83df151c27b857d03de2b1a27bc50b0a8e408c39584f084b70ad480f90250bbe151c2df85a306ee1b04164858504b61664136906d219a11ec27b80210912442c3d9871305e6448a360c5bf0b4604e427b899520421bfc37e86650d523994459912f054641344cd44f78a8e142c27b857d03de41b486684f30082008227bc4f709e206640e784db00ae386a14cc44d056a3c3414c89d1133a220c412843f05c20bc46e04299856a16cc13282c902723fd40cc8e8b203e3c3425d85bf0b46177c4cb8487158e17344ca83f105e640841f286c119a2363c14c86fc958f151c28590e4932f151c2d9906d132e142c2798041205d06d62a38dfd036a189a395c19921611a5e2df85a3132a408437f86fd1cca44bc46182a304ba2b1a313c5a313a2231421dc2a304ba3d0407182df1f121bc20dac2b5203e1cac24381b50876002400881391bf506d62a3820d04ae08d411c81b5011a016c05d82b1061910ee15a90250a8e16fc2d186270b0a163434b899508764082395ce17056a16fc25d85a31e3a04e425d85e70c4e0b1471e4627a03e409439590210dfa3994313912f1186208c07182db22491cae39590f9132937f625d82b50bce3c3413285b3204a3d640eb8dfd13a2220c41289cb05c20bc47954dfd856a16cc13282c90272179c25d8f59203e3c342df85a3222e265e2d9906d132a408438086fd0d8639946fe8f510f66265c4e44dfd8e26207c4cbcf55205d265644087df10fa0bd4705436d8b7e0ad42d190ed1dda11344ca89d1138a26742ee84b30a760f9c21f8e6106da1bc446286a90daa3c34826828f104a0b846e04995932e177c2df85a322220bcc81089950dfe1bf4732913913360f9c88149978b7e0ad42d1826505923a2c87a8487132e1bac6ff90211ec2217a4cbc99712aa0bcc6fe899aa1eb0ad478682650592395429a852b223a44c2459c515116543b62df89b1136626b47decf0f0dd637fc81088769ddb0ad42d18eed13a21ed44e284b30a76398437986f10d8643544628f0d04ca220c812901f05923d5c09c8fbd139615f487a50d58bba0a8c16f90d49ddb445c2ef85bf0b4644b488882f320421c0437f86fd0d8619343548e652272270c4618f570546097477689c9053a13e42e590eca2733d0489acf0f11794446440887b1072265c25982a305be4442896c2b51e1a09941648e19223b11a4805499791023c3c43d473f8b0a41b412d82b51c5211342df85a30bbe1cfc151910b05e640843608996a21721c443e83e7096a43aa39fc83905e61cfa4cbd11d0dfe43544cb82dd13354086179910a8877408485283ed0b461bfc37e86a91cca44b41518eed119613e421d84d9086a06ec03080f6a25b230c76288a6a213095c7d150f98b9643d2875c43f0b4643aa7acc3ed1eb10ade16a82b68daf08242ab812b0dad384e174826108e611e424481291c2617da563c64b1f0d180e3018824932b11342598ac7087e2652872d0e509e53bde00d813c8a2b127420842b5856a3bdc28a50bb85ca220a77bc2e705de23da492cfe901f9145646982b505ea24b2068c3ed08f63bdc06842b5924a145415a85a321763a4e47a88f711e23a4c77d50bb856a42ec4e889c91d221bf4708812b0d6e220277bc377090d0ad62f182b511ea27442df82611c6611344cd89970dfe442473b4e33a22e172624f8f04856b168c874844d0b92) (ReplayFast.packedGroup 6 0x27642d9812b0326195c32d865f0d52232c30286291c020a9c15284b102be02ac7a3464983561f5c3ed83850886168c2df812b0326195c32d865f0d5218143148e010bae12c40af85030a020a9c05587c28a1b06ac159825705ce19247a58ff3051e1434285889105f2392c74b89da8c93021c28c44db8a16136a301c4fb0c05189e02f8f1a8a3314642d182b303de12040a082b910f20b940c9812b19e20c0c68b42b985b23bec3758e3104c20b9c15c44598b4616fc15184590c92175a309c2e5107d14662df85a307d21462301cee11c01178678786b31ead15ee2df82a305a63eac2eb451b8bae0a8c466451985ce1462275c2611d01125e188832887cb03cc4b642b7888225b20d5c1ab09d6189c17485bf07ca39dc34e90210df23abc24484910fc6221c43a82b71e0a21821f2c2e909d606ac37e8e11025615ea0d5c4eb0c4e0ba42df82610bc213ac31382e90b7e17940d58e770d3a4084757849106fa12f443a854b0a3506ae27586270b7e1bfc35486b70bc6098437f86030b4216fc25986d507ca184c1bb86fd1c2213ac31384fb04ae06ac094847b09121b6a0d5c5e505d209840d582bf1116080c24b46138dfe1aa438084eb0c4e16fc13085e3090e180c25985a10daa0f9437d86591c0221b4309894a8c07180c27586d68df7189c27c82610a96095c37e8e1105d20df431283df0db6122423d81291f8e0afc10182388db713e431283d110751b5e36b88868c0713ac31382e90b7e098430185e18dae178443c46038df21bfc35484eb0c4e16fc30186db1e9613e435bce010d6d1b6e27586270b7e098441e88b10aae3f0c0d5814d02521b6c70e46f989d6189c17485bf1cee1a748108eaf0922142c7ba88748cb3148c32c46db8922385c45b46c18ada0eac27c90048d7f1b7436d8e651bfe3ee235bc6d710d91a4611a8239035e0084551806d08f1184e259853d0c2519764c38f5710d9189e0da86268cb30dbc709462792fa13ae16c84ea8c27178c2ab82090a49180e37e8e1105d23c4228dcfa7067d0ade29e8207056e0b54041860311521974330851b0cf61c141c784a30d391786098848d0cb21782301c5a10b7e081c15b82d5010622a432e865b0a3619ec31e86a90722383426285d28bf7381438145e1857e147429185fa8af7098415f86b7040e1f8a22fc49b08bd13262d0853d099113ae2df859f03f911662d18261113107f613082e903fa17ac22c84ea8a272d9c698814b1a0112e6168883c88c70174309437589660c742bd41ab8aae06aa131c4b904c61842192c54d06ea0c9401044118822268a22dc64b08c50c9619283aa85770b6477d812b1d6506d60f788f511ee06d447683e90936116a0dac1ef11ee16e40da830111ea0b8c15d88470aae39dc37e8e651da23d0478787f9112e1bec47742bb83de23dc2dc88f5036a0b8c2d188d30bc2113447483e7087e0aec46e85411d8a3ffc2898e950de2151c12f88f10d12225c28583fb0b66436a15dc8e907ce234c2f2830311ea0b8c74982d91df612f469f86f10dd638f43448e310406436415d45e183de234c0f788f5036a0b8c87445158a8e0d962d9836489d707f477a44598dd6147471886f887ff0dcc89841ef83de06d422c89d107fe120417f862704ca13ac4e285b31daa3c84142882520de06641708cc71b1a0a546db44eb88b207bc1ff89b30b4604b427586910bc2267435f8f7b11063d5c19f89ca8877037414143ff83de06d422c89d1110610ec2f285bf05fe189c2a385b304ca3c841428ed501ba06644128ed105c21bcc37886c307fe43744ce82c51396071c75185d11b09118e2d186c088b307bc0da82e30b4624b482289d0887711640f7843b0a96152430182650c5627442a58549104a02442438e4712b511660f7843b138a27440f781b511061ed43db85a306063c3c37986f10d7219ec36186891eae272c25e8459104a0b84719844d133a0f9c21f8d3f21b23f3468544599d82391221dc1ef036a0b8c2d1892d138a1cfc4e842c5897a3d62147c1b9159e0e9c11941ef88760b1424385bf0b4607bc22c8959110214547418e19136107be2df81b505c61bac0f78dff20420a3c70c887688b3255476285ed1ea2201c16f820d04ae3fcc453443b88b20b1421d89b1090e386428a443b858a16fc0da82e30b4610ec3758dff1c621cac16284628e57247c89b887088c706d417185bf0b4610ec3758dff1cee147435884891c62121c70c872b04c20afc1be90c688773b142f682d912090b162df82c5025a10ea22cc4590b7e441c231892a858b06d448c82c5136214543d887b31fba385a162c997123216fc2d182c510ee26b481086fd1cca3d447a0881b0fbe22e237dc1b91f45125e25e8e3c858b0ddc4cb81b5123215242df849720421bfc37e86651cca1bec1ee82c51f3e12ec2cb852f0f463f3416642c58b463ec47a882c48df706d437d84bb0b2e14bc3d087a31fba0b323efc1b922111bee1f68549093e1bea24bc997123221ec25d84970b923ec40f78ed10fbd125e0da82e30b46265443e820d04ae3a447f984970dfd265e48c85bf132e22044d8851520421c043618f570b9227224cbc5bf1f7a14ec2f385490b7e06d417185a31e1e3d6c74a86eb03de12246ff80d120420b0c803887c92330be40da48b389123aaa44cc2a301c60b4413c473f84c2))) (q (ReplayFast.packedGroup 6 0x12340c74137871a1bac7188137106209842c083931d1a223c49e82d909d624021c9c38d0de619ec35c8137106209844c682470a76258418e843f0572069427c82570c4a1b341e8807d07250e36130898d048e057e29d8fec826f09844c682470a763fb41c689610a9204dc18b815f07ba0dcc2f1415f82be04dc37a86290c0a0e344b0844504c226342c1837708f612240c98cdd05c20c5c4b08549075e01f40b183f90959057e09b83170dea18a41c68961088a098409482e10326057c03e82bc826f1bcc35c824704c214ec2ce84c709f21bac6de838d12c215244c684450b0a13fc4de848f1ec60f7409481370a2e24f227fc59d131a1114378868909fe14944d4451785920c042b6438d931a091c18e8385088a09842ce838d1dd626f4378868909fe445c4d44445888a273a0fec2d703f913966d18bff04823632222c44510fe3a64479446190920ba442c44458dfa39942728260871b3c3c37886890de619ec1f4831d1e32111425183fa84c32774446826105e623fa130c59d048e1f3c3e9898b08c2145c4dd849b071a257c2a48261127622342c0837307ba3a3441785e307ba0dcc2a482470b6616742c0857f062e2c4c1e483b50ada13e47b486b5219d145e28b89a70a4b16cc0434517848e145c4af898b063a22342ce85c3093a3db437f868909fe273228bc2611276262c2d985811e3a402c24f89cd0a4a269a130c88d0bbe262c12384b30b3a145c4d385c307ce12747b686ff04c21b52292c1931d7d145e2d98461111a262c28b80871375145e095849b1ec61a9c35286610e061b7c2bb8f6c810f127c04344ff87ce10f41fd438d86e20fa429e831d0bbe12cc35b87491c5e1a8c35086b90cf6149434482b907220e342a9840103ce0d54055810d0d81118628b888d041224ec84c81290a96262c27f89bb07d2148c28e82030bbe091c2c0857f08c21a8c6b384cd12bd13fe27f8517905e081444644ff89fe24ec2c08f1c89ff082444644fd887a269a273c2ef1c1d1396787824685770cec81142478b66091c47c82470b66221412385b309ca24c410482e50da6167415d44e58b66091c4eb82470b66221427289b513021b4c2c08e990dfa39947688f1d104d139612385b313021b4c4eb85c5220d091e36982470b66261447188691d321bf473281ab121a16742c08ec5128a3a347a8880e848f139c12344b786fa11ea208c37708f5091e12386d30b6606d42218193096e12b435686ab0bd210444db44b78b0615f42448493085e268a208c68f11f638cc20844b585861d1411d81af1d090a9e2ab820905da0b642fa84b6848f1b7436985b3096a1c1425a86dd0da616cc2ce81b50886091c36286d30aaa16ec2d986fb11a9091e2aa85bb01be071c36287630ece13941798e990d7e13fc27e8e950e02175c28b85430c820a9c1248eb5048d12d625a84e789ce1b4a201c0250052100a25ac5b30d2626dc36e86d30b0223ec17889d3096a3c74415469387d217760da84430d25139e36d81b4896b071c2aa85bb096a17742a182051da21bcc37886410d861494332824909ce0dbc04a832f079e122424f84108e0b274c49785b90aae1bee1768e770dfa399425b46f9895a12ac08780af05511b760da85b311121b4c36dc4950daf064c35944e58b763b9c27246d38b661b4c4ec40879c32121c043900a8da716cc4ea8983036a221c2ab8193092a3872130c26111fd1b1647d80df12651b0633485068d6f1d247fe843e8d3b24dc48789271272125434e89350d6716a422185b91df11a760c989268d0b01cc765465989263e12324c073027918fe12b91288c23167c78145fd8a8215d42b78ec31c71178e24083aa828b005c00d81448b8f15f42bf84f1200e067e0f8819f039d16b67ba88d08b470474720457b84da0b3a290c37307ba0eaa28dc0912006084c166450d802a016c074433186920cc2282c5cd07e113767e88e6f1e1d135e29f837307ba42cc360807d1c4912de2d48efa8917055485544758bca38f222cc54722010b162f282c4887f16b47c143758b82449a15ec54921f90ae62d68cf6856b14fc7b9419d833a369a152c5a71dc9098e27c84fb09de276a0f7c3dd078d04be0cc84dc81bf168c15c80df07ce10fa06fc5a3035616fc13085e30c0607bc23a857b1df61bc437586890d521b542e38e3104c6434c1fe83fb0bae174c29084b7062e0d4415284f90a0a1b14097854709ae16cc3a780de825f1f0406fc2d901be0af409785fc83df180c0f785a3035616fc13085e3087e258c15a845906ea148425a88cd13b2276c2d985470a163d2c26c84d71066069418b82d51c1a18fc1fd443f8a1a06ac4d542b58356168c2df85e3087e09840f7896306ea27642a386d321d61b742d9851a83df14342d182610bc619240f7844d1df60b6489086f083df1924301850d035616fc1308459119a07bc22682b5096612d44ec89db0a163d2c41982d5156d0ad62a485a30bc61b543088fb70d421a1427c83fb062e122c4df85e506ee0f741d7865713b613ec15a89d88caf12f42b6902904ae3eea245c48b02623d8a324c6030a1a168c0d585bf04c2178c22689ab1df60b6488d86f08c07110c0da45198c063c3a286c5a3035607bc22184590a1a0ae4466450d8a32445c2d182b90a920e140f78443035616fc3ed87d70a1a20cc10382d50c92) (q (ReplayFast.packedGroup 6 0xfac84c4005810e063c473818f010e21bc09b8247031e021c4c7819f000a253406f8ea10de21aa42ce85bf0baa0a8429d86f30d72131c18b8fd1034a1bac71886c30b0a16042758f57122a262414183d701ba204c0b1862b026a3eec15e4163840a091c0c78087131e067c002894d01be3a84379863d0d7215242ce83e4826b16140c78087131e00144a68247033e167409b80df1d421bcc35c85811fa206941eb88130dea18a437886a90f1615f4315847512fe08440998193204625bc0b1833d0436000a06fc2d905c2245440982571f46069426e4005870a091c0c78087131e14ec0cf81370b3a25fc76286f30de21ae435484c701be0f4c1c3813312de445c0028974826716f459c40058a763b1437986b9098e0c6418d84c90dd636f437886a90f1a1e2424785fd0e8e3c942e985d5122a04a409981350226098484c86091026069c00240df826e091c2ce818f010e263c76286f30cf60e1429d858301be435c1c7897506de121c70c8473091210ba06fc19f070a037c243824b0ace15ac6f9424b9b5a15946d840df80fa04dc0cf82470b3a063c043898f1d8a1bcc35c84c9034a092c10d82331025021e0cf82470572098c12382b9010e063c09b80df12ba06d42dd85188573063c09b859d048e067c0438963036a0ae435c86e3088638042ba8ec6810f0f7404342bf83360852043c18f07fa04dc2098087062e180c0da838d0a6a15240cf859d075e3f9c0c982bf0ba61b9430288b309590afe2dd85bd13b617244d54087833e091c2ce80870a763ed47f64087826e180c0da8413071a067c0c782470b6616740438833219e1aec35c868d0dc60eb470040878406083449f889105d6064c09582bf0d5a196404389aa857f384434382bf0af20fea209c18f082626fc1fec19f026e091c2ce83fc88270fa42ee813687fb180c0da853b1fda1bcc37886b90d121aa47e88e010bb606942ba82a108760ff21c6c5810afe1332131c43f0571067e123819f0b3a04dc0c78263071a111406f8f0f0dd636f4209837109f23dd44b786bd12fd111627d895d1312104e29d910f1dd50e360cf824704c604dc27d818f071a25744dc89890c06111488b89a487d712d4786438d8afa13e4277832f071a04dc131819f01be063c4bf8f370dea181437886a90cca1e343c482470a06140427c826f0b3a3dd44b785bd0882124c2eb86f901e6104a1c6c19f01be04dc123831d0c0616cc2be84f909de2c4c2438de91eea1132111c5350755067e09b819f048e098c27d84f9031e088c4ba89b9071a3dd44c943d784ae3f5c73d4223848e098c09b84fb09f2063c2be8223131225fc277832f1e1e1bc433283eb1eea25ba111c137048e098c29d84fb09f2063c2ce860307d23fb437986f10c7a1a241fd8317098a15242c0857f07ba133415e856d040601f4114824b0b8e088c416419f848e04dc27d818f033e272c0c98137048e063c27d819f1312098c29d84f91396180c7f686f50c0a12b425883d1091215242c0857f07ae15b20cfc4f9033d10be4bf896f0882399c7874263826e063c2d9857d048e098c58984f909f6276c09b818f131e180c0da82470afe15f47ba89ab0b7a12142178962890b15241ee8657057910be249868a871b04dc123857d1e1e1bc434486a90e26228482680dd09f20a84141819909e1037e0c7894d026e0e3448380df11bd0e361c6818f12c50e360c7842f071a42644048953090a0b840968d0c885f063c1c687790ef6253409b82470b0a237c84885bf09120b3429581b50c063c3c37886f50d52181470084ab09f20f4428b438d831e10bc4a984f5129a04dc1c682e1036a121c0c983031a810e363bc877b071a2022217c129048e438c0c7894d0b0615f47b18489093210bc4a844f5831e13d427f89511e1a20241708f3d11bd13d62c1857d085e063c2448f0d1012253424f84f512a514460c98f0089ff063c43182f111bd103e17b82ef10b5063e0c78137081e12540da419f87ba067a26bc6f30de21b0c354912b05223932222c31d1dd63bcc747443f9cde3baa207c18f092a10fc2078970887f04dc0c7824711c2219c74c849d0e0225943618e331eae25e2207c49b031d100e48581ab11c10f9624084d684c3140c0f28fd0833f15242c0857d09e211d40cf856c831f04dc0c781b504c10e4e19c83c6871b152c25a433f85aa1ff2130c38d12fa063e2be81370b7209841c6886d1ed21bfc33287010d86091c472865d067e063c1c9844112da38cc78b43938bf63da219fc8e520460cfc19783e4831f04dc0c78261071a21b47b487010d86091c472865d1fc6064c1c943e592da0f942208412872721b47b487030c0a12b4220833f12d90e3609b85b9048e167429d8f5b05ee0bd44214261826e1b5c09b82611096064c2ab8e1c84c304dc22185fb1ee1063e09b85b9048e063c7b882f503561bfc37e86a91cca098442f815f1c02247427c84fb1eea1a72130c137031e3dc437e8e650356091c7878912831f091c0c786fd1cca3c3c472818f0e06181437e8e650dfe091c0af8137048e1aa42dc8e010a0614042ce84430bae1a2413784030ebe1be20c7c1370b7218042f985f70a220bbc09b857d11b2233c0c786f11fd9063e34e86a9081e380427c85ac826304c40c74137826e111424a8261026e091c78786eb1bfe3dc47b48848831f) (ReplayFast.packedGroup 6 0xd2c07a867106ce0d6c1b48ad515a22b6c20584e3066d0bee05880af152e0c1453040f595120944519810109c2009401b8623069618242c485970b1e12f42c080f515aa412475b8ad105f63f5207aca8904a228cc08084e1004a00dc311834b0c12049c07a840508a903d6063810101ea0bee14d8ac505f60bf454b434b94660d0c1c6836515b60d2c56883bb077a2b640c38a0686cb08041b2438d897612f4277425184a22b141c682fb152d0e361288ac5071a0bf605682fc871b2a240ee8251158a2a2401b8025097612f4278860906860e348468ada89e3042417ec2fd14c113be8468a7284a32a24128823f060e2a5a128ca890c860c1c54b81dd09de2b4c058825089df2a241838a9703ba00dc012856515b60e342788609015a13ba278c10909df0c2453044e183ba078454b856715b50aa601182a8885f41bc519438d868610bc1a5838d15a113762cb8581050e3efa26cc06b1f75132e05080ad14091326264816502ce2802258c4b114b5132651681791405131e01684c1097e01cc0668020896b12d446682d9114912d616f82d1127d12c681e8a5689570b6434e44858a5e165c791443b8876298a222c44506ae0d5457244459f5e2bca21fc4bb097e40fa21dca5709c629c2217c35106ae2b52210c4bd098240aa1a0c4bd097e127c1a0441594fa0fe450b441393e627e41fc89e087fb131453e43fb870e29c21c1c38315390fae30988a485a7240c44d82d311b50fa61f4883305b220121f4c2d505c224fa1e9c3d302aa052c50941ff83fe067a1f2ca59043229721ebc9e714b2086c52a43d39a4228521d6c36b033d07c60f881d0873f017c02e819e871f0e7c194438d897a12fc2108340870f413c52a438394360fe454b437994c227cc0a58a4686eb034c840433d867a021a1b2c369033d0cf60da897e86730d9c463432f85b61d2a18dc04100760dcc30342cf82de05a464642b9807a010421c42b58946351a153c08d0126152c814429f816a0a76231830c852f0bd417b884884c713dc6e1424982aa2db20f9c09b1dc63d0a0f7c1671811021e04389cc838b0d6c1a041a78bca438423d413787e60fd42948136833f12f425d850e810f21fc0438929139e0a9c4bd40979cb6025c2b98fc0812f39dc2b78e5a810f273c0438821034e21fc10288f3033e1ebc3d58557012e271c0e381c5000a0994166852f0a6a07bc38086410d8609241ba8095065e0f3c1e4848907ba27344ab8e5f135e385c7278504838b069c47988c104ba21fc04b89c7038e3f8c0eb85c50aae021c4108205033e07cc326829f03de1c04320824902f2071467c41f390fe155c37f81ee838b0b744e64097834e3f8c13182cf012e230413281c503e60a5c27941f3800a06640e781f305090a5e0d38265000a021c7f1826105fe0a12130c1fb037907160d388f3012e230413287ab0f5e001475c899901e6127443f855703de1bfc33285c50571025e43f855703de1c0435c86ff010e208413189c1096623cc2e285df04ba16bc15a86d509f2025c27885cb052e266204bc263138216bc04388210a7e069c43f855703de1c0435c81a909960ad41a888f304ba1bfc32684e10b8a3f8c0cf87ad0f5207140e78261053e0a740ec80970a0e041433442cf84c627040d38fe3033e021c41082c90b1a099481388c103520b6c6bb4263834e23cc2e2887f0aae1ebc3d581ef0dfe199413188c1000a099475c8999093a03cc0d38265059a14ac3d587af000a3ae44cc850b09b2066427982b9865e105414bc3e712f5098e43f855703de1bf47328087104238544e6426191e6171443f8557010e2084102819f038a3962125c26b04220b3a0f7c1a711e638d424e849b1332385c4d741a783de0b0c0d389af0f561ebc09c813b1cfe021c41085e70496020c26689568497021c0d389af027604e40f782610332098c14b82c30f561ebc125429790fe23cc8018b570572071c5b389c7052a2cb47198e8a84c7021c41082e1139909860f782c1034e26bc09c8087104209844ab90030106098c16d88c1000a0a5c142426391e60ae418d8f4f0cfe098a18dcb6716a60a0c58f827511810ae676e82fd04c50a5e17f81ee84c72d1459680f302e2266424f8b7484c307bc16181a7135e1eac3d781390276092e73f869683df092c0cf80871042273417081ef12ae400c0418b6c83df1ebc3d581a7135e04e409d902500420ddc24f833903dd092e47989cf034e26bc0cf89991d1612740798cd308d23342123c21b1951069e4e7849b033e069c37e8e8902523d8c4bd41a78d6223ca0cfc19f11e5021e04389cc834b03b482a8f96810f23cc0cf8087135e04b447989cf0b8a126c2b8419f85e221fa043c087138212ec78e4087939a069c4d787af0f5606940d389af11e6273c17a85c5033e255c29e8087118216bc10687af0f560b3488c8378834f23cc4e785c5033e255c43f8e8312f5067e3d787ab033e165c3f78e7a833f021c460897b0b5e08343d787ab059a04a44e788f304ba067c4d781a5827604e473f8f1c833f0fa414b418f80da0082043c7af0a961eac0c78087135e255c84c820d047606e44e08129034a14f4842897a831f273c4e68f0d05c63a3425e84bb138e270429d8fa082c7180c4e7843d135104de1c1837706c904d62538ddc825f142c277812f09e1037e1619016810f))))) (q (q (q (ReplayFast.packedGroup 6 0xce2021c04313ea02cc4f3812313be028c14641238166279c1de832c8087278c0218123032e061c4ef4197816640644f3412382fa2792021c0430166279c0cb89f7016227b40f889eb06ea27844f1807f062e165c2c08123024a13744f7841313d20a2413a8894832f27f40cb83bf13bd065e02189e30166279c05280a313ee27b41a583750ad227fc4f085970b02048c092904909ba27bc14489f9032e27a21bac0b313ce02740ca434b814a27dc05989e7080a102c4fc812506f10cb64fb80b1051b0c2c4f64043808627dc05889ed01660c2c4f340438166010c4f340b3814e0284146906713be02cc4f183bf02e227f2059c0a7051a02cc833856913fe02844ef81f113d60ef44fa84e3069600ec1ba832c869701fc25d84bd005e1ee426289e8865b029c14680a113be419c4f283bf02d627f2146c32d051a13fa196c56b01650a36035809d013502ce05680af0996146454d806b06662a7a04ac52d0aa501fe0598aed01660d2c146807f065a0a341ea81e1071e01fc04a8421143205544f543d5871e025482f8a2a865b0cb425d84c11b3e1084542438f851a01fc13f832d88421b62146c07f012a0cb4146811f1f9629340b2906f146d0a361968a25012a02cc1c78149149a0f5414689f887ab0cb404a815514490cb604a832d095202cc1c7843f097612fc1ea84450652017c0a4907f02aa3f1c4fb444581660e3c21f809509520e9c0aa89f687ab025419684a900fe02cc1c7843f097612fc82c896b023e15dc0a589f6865b02cc25d84bf07aa0e1419643d5871e02cc21f844500fe13bc283809502220a84059843f097612fc820832d00c60e9c8338517008e1a0c1ea89f7029605542bb4517804a009c011856713c1141e210851689df13bc059407f81660e3c25d84bf0aea15cc03f896b13fd01fe059838f0aea15cc04a8507087e111425d84bf065a2c4c1c283a713ea27e44fb89ef0072174425480af00fe41bc4f080250c6d01fe4fa803913f216242ca843513c6102c3cc807e8aeb14bc25d8527097a13040ec857503da079c0f08a77150e39240de457583b212f42608aaf03be074c54745738ae6025428380b3071e10fc2228575012a029c01180b30976052c589843f097612fc820832d00c60e142bb86370072412c8378a208aef288c7e58a4a8ae70254059838f087e15cc0aa90588aeb055404a4573812a02cc1c7843f2082018c7e5814b20fd15c60f581e303d22a0c13f8aae871f02541c789fb02b22aea2b3c9e904fe27ba29ec2570ad90e3e1c7853d012915565278149144d14f6513815715750e3e059838f0a5a14f41b290350aa701041e445258a4a293a29eca4f012a14960a68aba8a3302b405389ec8a2f00e401b8a8a8a1713d456f4507822214160878aa889ff02bc50544e192f213ec4bb41cb836a22b204ac0b303960254270825089b312ec2608f2d037d025626c81cb012a02cc506843f0a4e0c2c2b644d9869602ca0e5c0b3012a072c501434b897e12ec37341cb897e12ec37384d90a02299425d84bf039602ac4f3896b14d1072e1a581f109fe295c01b8a7114ca0d5452a81e7004e14143058635060e296c52b8a7103ce12ec589906f0876072c516450595da299c083906f145913fe50a84ff13ce140430e8d2089ff13fc84b434b8696136425d84c10a0213746cf83650a07279c83c8a5c8a03149c2b6434b84fe2854534834b074e425a27fc3a714d113de1a4860c89eb2bbc2058a3887cf0f9c20044f189e205440a789f089e327840a98a1c89df12ec58944e180c641021c7c4bb097e0d841c7440995c2101e2708407081228d2270cadd081a28da146c4bb097e01b41d38f270519063e01e80d3031d136621f8a68812b02cc04a83612081131e092819488970c0c163442f8a5a0f2204ac095016614b425d8b1307910d2e4f3815b14b90d0e0e98a8c866f16242ca803d008210d20d3c03b1ea502ce0598a1f0686298408e81a7066e14b41a543438166287c1a1842e871b0e8c243437986ce11521a5c195086e030c05a834107910d0e0598a1f02ca05b45238365140d0cde2408ad683a30e8c33541a795ae2b640e883370166287c2c485950b2e160424081a706ca281c1a1834a86cb00ec263434b812a2b640598a1f005a14b41e7835b038a412420f817514c10d0e0ba8f2d14c1071625e84bf03890cde0e880b3143e0bf61b3907c83a302cc50f852d03a2298408e82fb832a02d41e54251816a06520e8cad903a205ac52341db888e180c22541d18166287c016817102ea28cc503803d06e902ce17e82fb13e602ec0ed8251152e02cc553810b06062b14796819503a2045c0928a8914662b5411f82910caa031c42188470ca210f4868425186160bf20edc0b3154e09cc559418f898212fc015818e81eb01840de40b381660c2453082ff158a05dc0b98ad9077e281a059c0f50c5e00942108a89006e076c19b8a9703ba0c24530810904a209045038fe701660c241bc40b3866e2a5c2108a89004a00dc07a862f03b607741848a61021209441208a071dc602cc0aa89f284a3094476b4337860a0bf6530815715650bee0ad8ab283b72b4c25d84c1016202940558a97140e27cc6cf84d9156629ec10b81da84a30d0c1c640f588420094544803704a228cc08084e10696182407a82fb15a503d654482511466) (q (ReplayFast.packedGroup 6 0x84422441fd81a6403477141f7878614da0e3c0050511046608c80f701f610b47f441a9886e11520a3c023013e17fa091c66b011a08bc81440e380da11a409f40978242048a02cc2430482363a02bcbf317d208fc60340538032051a024c005050900c605180a9161d00be08381051b7d00ae17f8f128017001c01e8e68800f001c3b0800b00560b6402b400b8056002c02b8ea10dd638c4275805280570164003876c80170164015803100161d940178096805700ac01786cd0092015c005802f006206a40718fdf0e2a0b5c3ab84eb0cc21bdc3dd908900ad038e024805700160014071871506f21c24386871b05b213ac45d8e0281c706a402b82d70092071c27586610dee17ac2cf80e30f75071e2a387568093002c00280310e5e0de456787270e0e012402b82d70e463e9402b82d71c061cca0d4c057001600bc01885391fbe0a02071c02f0062002c04bc5471fbd01661ed800a80af001c3ec40558a6a0eba029c0070e6d002e00387d5005600bc3668007012e1c7c00387d905ba1cdc02a8053001600bc02b8059039e1d8415882a31ae236140d481c70f7e0e1c3e64097800e1d32024c209040e1c1a016c0e3088631d2006c2d103f9002613b827516cd001e003802d0012003402a802b00b21f44024821b0f0e115c3018b708093001c016804900aa00bc02b82b1049a35c2016c007001a00b401787d1012e1d2c0028e2706b5025e00380968013001c016802f00121d2c0028e270eba1dac0d587d08013001c004800d012f09bc19740098012003410280070092025c3de838703ee1f220fec25f1f8507de00387d10b721d2c2ab875d049a0bcc12e864e812f001c024874b0012003410285570bbe14fc0d4822103ee18ec3368e0906de00ac01780311ad62d4c2b5856107120ebc3bb4049801200341028557000e0f6c3ae88a90ed50036003802b005e1b3438e40098e6a001e1c78541044a0fdc00383d30e7a1e14394871105ba16e42ab8ef505e61d52003c3f7071e0e1400383db001207f4383400987ee0e3c1c2800707b615042ab80090e2a1d9410282d7012d00261ed827905c2169c3768ea10dd637fc74c8750800f01240048007001a14521fbc02b005e1b321e9c5ab0e790e3e11291050edd09e6015802f0d9a0e3c384409785da025a0fec72f0e4a1c8c2d381fc844b09e411243878a8e0f4a112c02b005e1c8c3ad85570b720fdc73b82ed0ea21b1c1ed87090e720b7470a86f30c7a44143a98723040a015c00581cf005a00ac1c38083044a08fc58c43f7805600c437e8e651dd60af43a943bd85da1b3a13cc5c50bbe0ef439981ab0e4a1ccc2d48055005600bc01880570d8e1c1c1ed82b10e42385416e82a30de209e479f43db805a00bc1eac0051c4d0f4e017803109b50ef61de8e990dfa3994775802b00620f4c15e873a87a716a47a8838e877b3a6437e8e1105e61b3c37e8e651c2a00ac01783bd0ed21b1c38d43bd88b61bfa1c7c005005a00ac017838f0356389c366870a871f00ac01786cd0e350e1e0718738870730fc63984a918ed07f62e281fc86f300bc018854d09bd09e632582a304ba0fdc13c83f915490dd628e822686b71dac0d5875c86b300d4767434b830205e4650433997be05f45cd432d99d23e2c64b431f987a437c6784305963e30d40a58c28851b043c62d42818a76150c38a424d8eba1d2c15187d083ef12cc3648639044107560ea854903aa335c2a381f7051a336401b8cb3050207542a38a9519560934599838b0e1e1dcc10d84c519721574670428d806e32cc14081d50a8e2a54655824d1666335c1ad85630ab6125c65c8ce119aa086c26287168503152c0ea424d83aa152c0198d7d176107de66a81f186b2125a0eac033176207c405c80b700ba00dc6598cd703aa13b42b641f1947a00cc5d88a3b00ed065e120824c82870d5476b41239f36001414040d780c2019407780eb000a035a040c48708221202021c0430246020433583a31afa050c0d340818102027426381f703e2048c04080430b2e12ec2608581209207145778adf09ea0a346cf8569050a2be482b819712cd0a3604081f703e2048c021809d034e149c29782350b2e1604146828709b10a3684b811d07b618820fbc043071a048a0f8c3090101069e54f80a31419048e091814386160202091c043013a416c83b8a05014a2a6a040c0430166048c02180810166185c5344081808602cc0a18081099228fa0a1c1430166010c00a833314d1050e05980430247027453280a520b6280a040c02b098212fc0d34043808602a40918143209207140f88a99146202a454e840b0166296404e9071015201fc18b8383010107c60a1812320920714021809f0166027403f8317097612f42b481f703e20c145168a0314ce29c421d8a630816267c1c38ee304fe0f4a0fbc1430ad2048c82481c5016607c40fb830b14b612f45338a710876174447e41f783e20c2c258419780fe12ec20a83f90c0628ac50884c51341050e0a180428247010c0918143815602cc53280a906162a6a091c143008602a404f8a05077a048c09283670b1216541df8439089d0206040831e82870c2c091c0430152027c0598a0314b20efc1de80b30ad207c421d8a7114c600ec5168367013a01fc18b85890b2a12ec25e8a6d087210344cf8795070e050c0fb84dd0242) (ReplayFast.packedGroup 6 0x5d45cc4515815a16a2196c32d0a2a2ed40c28c7a828f051c2d445ad82ca05bc0b88d188b3b04242d641478162167204cc1470c3202622e4c03700662e722dec0350b79171e2e38ca504ee32ea2e3c27304ea329a2e0c5c119fe061463e45c182fe05e465b45bd80662e6a2dac1ed05550a3627a828c8203042c08481011925145e28a851702e605bc5cc42e785ce2132284c509014e02bc5b04509968202ac695409f8a122f3c04f8b408b6716cc2da80ab014a2c022dacb49013e2f622d9c0a7015e028458645b19936061c6ae45af82da05c45fa45ad821e040c60c45a99b3a366c5f845a7979e32440c38d2e8a13029c0508b06878700ec1e183c50a1116760518bd88aff05b464441a1834238dc145457d9be612a46fb44db8436136a2bcc0a301522c022bbc17502da33822bac17502da30822b9c16d16650aae1ab82aa8a4308fc1218b90885710ac07e448f8a92148217dc2fb0ae629bc24782fb0ae629bc24a85e50bce248c4df82d914bd15ce2f2857309022bda2b9c5e50902129c574456985f20c3217dc2fb158215a408e83f714a6054451442fb8bca16442c3853109b215cc219812505f515ce08b856984a214c41e545678bca12822b1c5270a5a0eba2aecb4b02a633ba2adcb4f19e6054c6a14553800a09f42cd4541806e00cc5e641e583ca36540f18d7483cb07940f48d6e83c315040f081eb03ba36220f0c5411af607846cb454183be07b40f48d828a7f34940ef8d348a7709cc13b8d72884f109c0db4539860a056436845238b9610d228ecbd319ce05e464a451982a2054c58a43059d360c1228bcc8319d205b45df45158a2a05fc0b4817b17351456196816702ca2e921a5c339069605940b58bb0867314541a583388a2b2ed463d818719e50fbe1f78bed160e087c5f14509862a1122283c4bb0a9e14da27fc0cd1f1d13de0cd81ba89eb04340888113186513be7f4901283eb06640fa83488697059c1a541d39772338c0b68c7c834306840e944ed8ff203cc40a40f181e23aa40b2816d17911266095812d123d114626c8451133a12644d944eb82b6056461f445189362642124c2491f922d1a124c24902ae114226fcb7518d205546a144dd843e136e26284aa87df0fbc5f2821b1611136624a8493091e264a179c2f505ee20d2174c2e9125a42ec47b42e985d2215417988d285d30bb4174884685d70bac17b88da89af217417a88408997323c0b68bca899313141a88fac89870bdc41b44b39aee36cc13a8c5e8493092462f44ab905220744158827092a064c359880e891b099c0de445f819a04fa228cc3702b22c82200c15b16850fae17f804887cf15047fc8ec887230fac17482f3106d0d260248267039d01a605f822b205201a2064c03501920d2476641db820e0d2420581da86eb0b347f1859704da125a0a1c1eb02850dc60488093002a3dda113c02300522dfc5b485d116f9080e0118027005200946258b17074e31220b0cb8116b6138c5c4413180da04f206fc7c7004600a41b880df0eea150409884b30f3d04c606f87750a820dc4014807f0046009c09886f30dd619ec31e8e310722148c11387191e3a130c34e413181be1dd42a083710bdd037e1b8802300520094098879f0f0616a406f865b0cbe1a2431483e702c2444c3c940df82621e7c014807f0406150c38c87311e3a1a741b880de84071e0c2d4802900fe04c43cf847504060dc40118027004a17ac37986f10dd618f43448e31044e10041f387190af21e4c78e8e1721961a72098c1310e32150c1b88023004e17bc3d287cb0f8a1bcc24685b90c7a0dd42284131805201fc746869d0f4a1f2c3e2848d0b72167c703813086e312ac3cf8023005213243ba854106e20e4433b8dbd05c20b7c16c87190e821a7484c812908be1f2a264c02900fe0b8416c87191d1a1a72255c02900fe0b8438c8f1d0955130e06f873089670dc42f78e7d0721037e2758758800f001c06f44b1800e1a4224bc0071eb90c96003832488c3001c848445d800e40ba22dc0071d0d113e0038fcc883f001c20f4449800e1422222c007098510fe0038e708843001c7274415800e3ba2209c0070e8908de00382368823001c3f7440d800e1bba201c0071bf50dfe003837e87ff001c3744021800e0082033c00700cd0fde2f385e502810fc6003854b1fdd0fbe10e821916050f6e11c820f041a04f21e9c46105e60bb446b43cd8a76168478784d71d290a7e003859304da09ac1068f5c836f16542c585910b06249206bc0d700c2019407580ef003a06dc19540b7816e0a7a0d4c1250351065e0518196871f00e427b4389836a100a102c0790409025e2c88096870f045c0ca4379868a42b21b7c26500910db61f7836c86b70014790432f800a0fc2145c00505150a1e002828685bb00142da41d5806a075216bc0051c750a9600282a48513185471f428586e642fa140c54907fd09e6002845c84bf00a476d41c983c2072212ec22d0c3d08be2d88f94802700ec02083cd002612841be83c88027004c70c822e849b059c5d7401384ba09343b880071c321e74008800f00261cb412f90f90f4d097e2e08e830f010976020803b049f0dcc1e4424d807601041e4837d0f6e08be026804b007600f40ca8ea703263aa2112c529079108860ee824e841305cc0b78bb0840f3eec22c4205800e))) (q (ReplayFast.packedGroup 6 0x10f4439428590d6110443242078bca0a1416e83e31e3a0aa42a4820721e10aa614282dd1e3a132420181292006122c31a86a720de426c7e5826f04f200bc02d837103323b8c1a984a90b92349429f85b3169a327c69a829505510dc634881591abd0b761ee8285080604e42f282dd087e0df434142dd850a100c2108f1d07761a9c19782790aca245c2e642858bca1adc1f182dd0a9243c41b88206850340a47dd42078a920a041429029040e0f021b8c6bf0d6e0b742a490f107c63f9c1bb86c10c3e0dc2360c6b705ba152487883e31fce0ddc12b83708757055c63a43718a920eac85a867107921b9c22c83c085bb0b7435f862106e217ea16ec2dd2006122c84d80cd0bca3dac2b0856885bb1adc1f182570a9611c42f28625216a3dac066848b212e0f2422984e908b20b7407246b787ba1adc1be847708f20efc21380f08d6f0f7c7e385e50d6e122a35fc37d0a961032175c2f105d51af66af8cdb02da303a35dc2e10fcd1ae609e80cd09151ade066855f1ed51ad62cf8f78897312e442d46b19ca201b46d046a7a0aa400c24546a5993e355c2058d5e8d47086c68f416382c625bc220843d131919561be8478805f19540178c9e8d3f37546a084a51bb113266ea8d410952373a1f1c3e30d3e12942538dec87c7357c6b184a31ab50f861f183e100cd079e0f384c88d43082c010469f9be212a46fa4693819a3daa239c5e506fa11dc23980db1ed51a465c290031a351a3e6b181590cb207345c3468d97be0614650468b8a9614da0e4c241039119f6448867d127d01c66be80910cd601c41e545218d1630fc5a7814f19e50f4e29083d3047e090c58243d387a62c2a290c521029e1a3411f8243176d1a365df824119f514862908c4f04822e52345c68b185e052c592468b82aa052459f468784ea086c3f443b391ea0a8c46142238a9214d4109822307660f8c04545f199be17c468e46838abe14da33fc17f030a32322facc7f177605b467242cf86d60d9c2b6416f859e17d2056c0ad02de05b460340ad99a205cc5d740a7815a029c5b2436382420d8c22b467b80fe0d441a28ae28cef304c0b38d1c895b12b434f8f408ce315248864669802e3bda330d0a90cc2337c0b68c128b8306045ea45a98b8219a2265c087036a250a1a5c34b178605b4643434b82ce05945d4433986960ce426581710b5119b606884808c9f167c77a45bb81a63e3a14fc597053d169e85390ae851b3cbc327410982120a321a5c1290695065e0ee819686f702ec2d340978b16025a1b6c37b06d9088601b8220854b16ec15241438162050a334cbef173e05ec5dc4247848e2cba332c2f705de135a330c17102ea2eba32fc16b02ea2f221c4c08707120cf232ec52d0795196e149829119610f4e1208b5885cb0f4c32d893d05ca240232dc3d3111d028605780a1181919666ec8d1d029a358a310c6590c4230f40a68c2c8c4319640ab86208cb3319c6a081491a19195608781031981194655e814d14a1193e0cc81d704ce0122326c1310915192e16082f88c87187c24541c3891a070a320ce291e160b2a316c62d0c8205ac0b88c8c8c5b33c464f817d1ac5186e59a8b2b02fa2d3a2f5c0b91dc5169e828867e8af324ac16888c28aef15dc5f0429b8536169a04fc579013d16be2d790a3215d16be2d7815902ae15d457e45af9986186c26f429b8b5e424c65c427784ee0a6a27bc4f70a6d153e2a785ea8b9709ac010457f82ae31c213bc27718a209c46214579815a15e229cc14f02a22dca28ac5510471051e28a8146863f0c7c29c81670afd14e65e281651755016602c8c89178a061468940598a7201645d5453982fe05e4666445580a2013422a451999d6172c0b38165174d074e0e9851902ce05945cf4519979e05e4648431f99362f640bc8cec849b146418f40f18a7203c41268ea880b305ec601405780b2015c3168da88c8334740b28cde8a2f05bc0b98ba2859f0b3c28b462f993e06145ee460d9b4618263178d2c8bfb18242fe8b1b02b2314a304cd291682056c61845778aee18345d945fd82aa055c5ae40558a5601522fdc5fb0bfa2dcc0a58d0c8bfb05342fe459d8c12167231ecd1118d6053c5bb463b9b4a34a40b88cb48c73149c29683aa8c6f149c29683b2891b0a1c24682828c6b356c6e78159170518be0ac8b628c5b09146bf462388d2120a310c15119e11866224828684ef0a6c13b82731ad1184e14382830b2e0352306c1711829071e13381c68a7303c464645199d5a30b40a58b22860b14e4182851921ee308a304cb2716ee0554635460785a20b7c46c460580ee0cb22fec159167917ee6a08b4d02a633c22facc9f1a9605ec678405980b2015a2f7c10f0c5917ae00b81be8bd3149c29782388bc735945c481591bb5032e065808c8bb7318c0a48d088bb314a479a448b8bb2122c61e45d9993205640ab8b228917122c5a6459d9a8a31040ad8b5082031674080456f8bb215bc2ed429b9ad6364c13a8c52846332ec6d9829b1b09035611880d48a1314242f141018202305c0828c328a1302b428445e38a1202c40548b488bbf00940138023162d0f5e1fd83d70955177603f823313da2a4c55084dd14e910661ae84188baf0a4c14d8d868a2f345c0b28cd0865b145c19645b18b622f62111c52b0445172601a85c88b972f040b68c848b53) (q (ReplayFast.packedGroup 6 0xe4416945e1810e178416f83b28aab1aac33e82e51bfe167c2aa439185460e4225cc2df0971042e089810b18c9170e05180b117f913166eb84c50b851b0e82180d48d4f07a435346c18066090a33ec6ad0d5639946ff85ed0aab38842aa867d1d32216a121c2431dad1afe7558482876f0edc218467f96e619fc686460f9b6e31740a88d04877b021c0da877d0efe183a0cec19d061a118c3204357877a0d5c6f783511bc91aee2318641039a083437046a783ba313234dc6a719c5176e34d85da89eb13d46ac834f1a9d13d61a9834d1aa10ef61a986ba8213042427a86be85ab00d46564027804a009c62242d185aa0b441de41078222041a0a5cd3f0296342a0aac15519291afe699810b021e30ea35dc34d06aa37aa1abc34f06ae379a352c6a51a7d1a8e01a8033174518be6858b71029e31922edc5db1a7906761868463033a073214ecfc7053a400a29dcab514b910062008c3284ef1744172419d833a3c4a0aacc1b02aa2cb20a5c14b16e109d65a286a31a51002613b860919ea002413a862e84e314ec623827118b11ade6848c63029e2dba004c009043633d234ccc630d3234f2353c151186106760ce8f988d4b31940aa8b708d371a6c0a6815718551a6e676815118711a660aa8b6e8397072c043460f86a6183a344cb9302922ef2262c4a5094634f213ac275095613146304145a04a05122f0c087117a20e444b88bf0bc2230a340cd0f18d2053c5ba467f829e319a2f9c11d1db115366298b5d029e33f227bcffb03f6153427b45d3841a0dd22e1cdd10952350a276ce6b11910ef616c86ba801b3d0437886eb0d5238c41de85b90ba63804142800d09d90ef648d83bd10e506ae0d5885a892312e416f82d9106d08be2e184910aae17cc37e8e650dfe1a24006822f1e82244a32cc6810cb10b5616882d511450b4616d82d105be200a286c67f05c20b7c3f9409181221434049468f96ce1a6c69840719afa3aac03845c58b861712340c2df05c21faa33fc8cd05b620ca32cc8b705b6206214ec255053917162dc85c511d51556716867c85ab0b4416a87f08357212c0d5888c844b089420cc121083113ae2aa8a6889bf41a452e431b863640da135c4df09d62d3c0ab8b248347084413581a2813300cc04c4245848609146c041c5838a0f3a317c62f1b8d19566838c5f029e2db2317cd1102f6332a304cb6718ae053c68045b587a63152294c5e50a520ddc845447399ce05f464a413b88e604ec6a6457d840e33a40c48c7a8ac72f4c0c08ce689fb066c16b444380fe0c5c2b142b7856e110c27e42b7856e262a2b9c02500462c7a29fc1e903d636e2273c1f9037506ce0d984e680132c7c0048b5289db2444220890889cf2504221894e893b12746038cd102f2345a24ec67f179205ec5d744998932110c21e88b4893322ac22088ae80a70d6c029861888ef11dc24c8ccf02f2301224cc17b02fe2eb223bcbc71a2a06146454473827616d222dcc091a3205e4669443f8a9215b20f7c03700662faa0b4c43f02d207ba21fcd1902e62f2a09dc13b0b5a323c0bb8c82847714ac2b6420782fa060c64b41b3888210f44a4413b82d2059466940f58aea2e5a057c083015e11442508af4815f020c2fc807f062e02bc07a8639206618da07ac5f90b2e165425d84c1223e122c353909b1f9603d402440af80fe0c5c24785f90d6214bc293823b036618fc12b83c11f8e15b402f819e8107020c05782071d1610fc2458fe70cc102be0418659015e020c6b1845b20aa11cc22d80cd1bb204ec7d980211f9611dc02d868e88e7376427f847288ef06bc884447382b22e1a22dc57d1bb1102e106863e83b72d3c2b98b1082db3024669816d1a9902be04180af03b6081e23b845083b7020c6ec8207015e020c2bc8d1d0c5a126407c900f01fb116c14340af828204a40418207015e03f4043833d036a25f448584e7101903f6043833d036a12744b240af8a9611ca041c083015e3f9c2fd40af8106128432a83f501fa03c2041ce8b040e14fc31783c51afa0efc2768dd51a82331c6e78b731b960d4c057840b03b6205434c80830d0113b61e28d7d0c3a182435b82e1102a13b4352815916611ade411899b11ea08740798b308c5f3a2c103853f0c5e0fdc83a80ad05861adc17084ed193e055c0ac8c1f16621ae674e81cc8d6f266c47a80f3193e056459884cd2005136626c82df05c21fb2317c62f20ea193632682e105b22002326c82305aa24aa317c0d301f2193229fc62f09423c7429f462f9d161ae435b40ad815a18bc87f46b99e3a128235bc20705d20be487f45798af20b6416f889e8d3f167c7a446918ac20c32335c3070091136641182db1185041e08384d88b6702fc35c866a89b3044c6494103821e040c65f42078b661a4410386b709b203e434f8d1d02a231e2303c607181d1ae678583968d6f1a442d9862c8ca3194453545b599e605ec65045b3840e16d4348869f09fe16cc0ac84d91ac516d6245869107c616d41e04691840e1282303cc0b09522f721d5c3ab1abd16d61ee83e28b672e1c5c284a5169915f66b1815718f114fe7f380730d7110fe7e5805b1dc61982169c2d30c0e10fc1768834887f181c44943c1817e3f1a1b8c57d1ac90b9e17384d682c30bcc1c8889a81bf008c0b080de85bb044c2da42a9820a3272142c2850886) (ReplayFast.packedGroup 6 0xc29782cc81e708cc2ec8e73037d032600180310bce102c064830306160b2416585850b1a09b429585f321e63c7c00180311fc63cb40e781bb01e6385c1eb40f39e5210dc7ed8f9108ee06342d481e30462136432c850d088203cc17a82470fc1078e42488450882211a064c0310bf60324074ce170901032601883050cf2000c25080c9053203a402d810783e60cb2064c031060a3e6c0a5867905fe041c11b830105c6000c205824301921b1426c8659088203cc27682df11fd032601883051f36052c33c848920d607a40f181930a3a339c5a28c951a460f1405482950046032469d41e3810e173c1d985ed0dd637fc7bf81e311ed090e2fd8fe31dde19c424342378cfa144a082c10502263272117ce750941079627485cc83c70a8c462418d87a616a20b0c5f502c22f440bc8c9282c3059c0b28ba0829f4184832414380f611c409f4125a07229a2085c0570c4500c685c803080af179c16184cc806304941858143024a053c00183090b463cb420590250376177c80c816104c60794018850d039e015a018cdb71b462ffc172810b00621b020b0d019000640942058f2d0b4610740e781610a1a015e131805705e60b6c16f87e2829f000c0928143204a102c79684370b46064424483d1083e0efc13181610a1a13640e7829705e616e42d2826300ae12bc1798eff05b61f8a0a1c303024b415424540df8c3a02b206ac60d0bc607ac1aa809f01be050c6fc84e505b6087436382dd170902362ac8288804f157c144401787721a0a005c09b093e0d1a001c08d0006002c00b80270cf2157432d83010bca1584168853b076a0cb2013c00304aa002c2ae8017060219e407680150da9005e82a800b80060c2c04680030016005c2f2825720f6152416884df0501005e001808d0016095c30f400b860a11a424540038006005c304903b002e000c04685e5004e118c00580931e16188416884df1fc9002e01380030c420bfc00b838d0c4a3f9c06a84630402002c19640d580c60194158402d8d122f4a013c00305fe005c09880d3011a11a47f380ac802f000c81d83090d563af4182400d896a00b42484009868a0d3c56e40038ad210dc0468003001202ec0ca8fe7009a005c0138467001a3e4c78585e507920d04266405597f633140bc8d06801b023400180090ad202ec00b83871fce131c24f8625060613e41c48477056e0a140b184990b5608bc00640278bca17e42948479054e1524873840d1e15005e05d8195009a3cb42f2802703a20ccc2a58017002a01bc24b8235097606fa013c5e50bf20f741534009800615a421b8f2d0da6023402a82d1004e035405a8387098e18bc18181250136002400b81ba824b13c45224009813601d400c82930bca01dc23a85590a8e18f419485d10012063206ac2d10a9a1adc058829303d215cc06a84cf0066042c317835304860c0c32a40d597262c240a78bbc80ab000c2b48f2d011a17642a582330c7e066c0df80270c4a116402a848700261032013c56900060644369848907a23a9409282f90aca009c25a85790922155c3a1802d85da103c16f84c2804f0a4c32a862f04ee18f2001c02d026200442b4827b011a11c479685e50ca6035404684710ad200b413d81311e5a1b4c7f380e101fe152c05d838700da11a485a8437046a0c0c11b80cb0006124402b832b08b2392a001c2170176131c00186a3004e170c0f18df905cb373c1a98dd4846f15a401683dd008900b6334808d08d242d42b484371e5a1b4c01682d11b6e06ec11b82e5064e35e46338da316e637246e7838b0d0d0b962a490f0846f15a421b8f2d083e00b4046846905a20efc369830302c3098c5ff8185198d00b6046846908e215a479686d30bca152c11b901909720ec431283db046618fc27e801b01b2039480881bf06062b1c2e6826300ae0e241728161082e135c01682ef1fc112e62b4808d1e5a40642a5846903221b4c24483d107b60c0c80882630aaa058402b84b8811f023c34d814d02ae3092154c49f0105040e0838103055234ca36ac09b0659078e0f481e31ae113ce2b283bb09e513a611d84e9079114760c9851c8da7415c2b4468f88b21b9a307c0cd0261157606090708297052c2ae8159029a2cea304c0bb04b5023604684a08a9f3684119809b0a9e01da267c627098d0f5e240849c85a717641e4429385261822046c08d06120c0c1eb814120ae1204307867f05a6098a1ebc08d060602ec1c3814109023f9c24e424f956a0f5a0b7c2f9065902360a0848102de12040a086210cb603b4077806300b600540468551003a095c247867107ba41047e986e7099e093c11a8533019d05be12686790d1e05ba368c6710c4a120c04886208b0f0e6c1d18fe70791093e2c3858908523f9c12782a6879b211c440887d11060f3443d4291841a3c2a118c2910462331414a8d8a8d9f12ac3fc882510460f3440f46c98ba2021a363cd3502b22daa149c29302a6056c6134293963a054459b429184620a4c1488cac8d8b1b140ac814d16511b16595815318f5196e07780ed00b6430a2ebc5d70cb63302361cc5d1a6a055c6db46ab8612122a0d5c1ab11211a3e18185fa88031a3c7fb84008cfb1aac33e8b428d5705340ac8b3688031004698467d82a633922aac2e90aaa12ba02ac6cd0c7e199c02a43918bce1b0c7cc42d385ca)))) (q (q (ReplayFast.packedGroup 6 0x149c13f82350a0207442978527046a12ec03f83172172093a08fd035028503a62978527046a01fc18b84bb01d102c62b280cb0162047c04684bd097601fc01485970982000c024826103f6085c287865306be024c0a380391bf207a45218a5a828f2924531411f8aca047c02f81438886188a08fc52f00c609fc25d84bd211a0d7c29382350aca35f421740d58b2e12ec26080d50381018e031859706120a1c0014063a172018a06ac0d5050d046602f810b86ca1972084cabf00fe12ec57d89fd09ba2a02082c07f005229a42f78aaa81ef086410e89e881d7077c0ee8a9081d329541fd83e50955038e03f84bb13e229e426d8ac281bf02cc52c80a913cd035603f83170a4e13040fc8632816302cc53280b114b10026004807e811b02342828a66819f00e40198a08819701fc1a6834f15c903260518a0281272a4c520814d14b10236089811114b501be01b8035145d018e26f906920c5017e55a850280af0004001800500ae179c837811906b5015e000805700be033c000805700060014837811905060a1c13480f700b601bc049822d00c501be001800500020464837828704d210ac02b805f0b0e1882031c0010006001408c856880bf034c098405780ae41bc18240579d7a41bc245400b810e06d427040018002002c0018005019e3f9c064806304ca426416682c90a3601bc14883850b663eec04e8627011a0e9c065842505fe074c02f831f02c214640f4805700521f0a065c00321320994166806f1f7616cc29a8fe7094211940f2832e811b033c2d98fe70006001404681090195033e2f284810ca102fe05f83a3054d03260058fe7000205ba031c03500661a8c2de814d1731000600580cf0bce3f9c001826500da001424480d5019a13fc071814308de0cbc2db80c9080a105c212852304f23f2c84d825d1c6e018c030804d00b60a440458e55042e152c0dc84b105c6143c18a81e1047a051c0748daf06e2094c32280df03261af40008d57071e34d2074c087036a0cf44bc897d12ee0a942fb40df9b5e181c0c98d250392355a064c0d5019a050c0718fe7063603240ce80ae81ab179c7f3800304ca001406a861708d2128423f842507360f2206ac00307aa09741ad81f904ca0bfc0158e55204a3c5481981bd0446134c11d408d86360232067c00b00da000c75e813d216a3f9c30780110c320bfc056408d889a02ba041cb8f02b62c02017c1411f8a3952013c4e30f2d002e0058307005e17ec074802f004e002c34882590ace1812017d0b90016037c013c301001706340018005001617ec013830d074a047c243848101d615241bb85e5003a004406783e1075e03a42e6868f0ce1009e005818d0bf6000c00284870a9212041bb802f075e0d8c0a582e30912020c13e8027058a199c11d82cd05f1009e00585fb090e15242408377005e0ebc0c6848905c60d8c0a5802708160be2041c6cd01d2009e013816310160adc2e285f705c239b47ce402f801617ec1ee8486804f021c0da833d12fa19cc35a400b831a002c84d830c801706340668003000a042c1fb814305fe009c04686350026041413280490332002c0ce8083084a1514017400b80e63e3400582a8805f172401780d4833b10641e441058216063406683f7004e050424f80cd027a01cc00980af044a04120c6c48b21720c12085c10b1d79043e087818f20de13aa087d06f0249013e028804f033d04261f68e23223d04160488567045d03be01182dc819714d42998f5f09410246299852b0d25023e15f81c70429017e28c834f068a0d2c6aa4057821e0412018c4650901000e001803100ae12f429384bb0b2e14bc166808f0c3e0734819805f00ba143c2b6408f80ae14bc2cb8003058e0b34296852700621ac418083910ce1015e02b80030062023c32d8f9b0cf2179c106854b059a08bc2c68599086a010414f408f81960244018819d0752015c0018fe30bce0a04077808f01760c0c32040ef85fe139c35d408f812206740658031074e015c00185e707520a041d1848907363f9c7f1818d037e023c0a386710d4e176c1c28fe709ee03bc101808b0c4e04240c9854109ea1f0a0dfc1d71dde195a065c003041a0244018819d0736032a0cec487012103be2ac90288197179c34540918122015c01880030bce13341b98291203a016c07786208123015c018800301960c0404840cb9c523c52048c00300ae00c481b84030bce0a9c05f80bb0da218842ac85d3012103262f39033078208341cb4057800600c402b80bb05221a5c02240578062000c06490030c3e073423180570619032601880030bce08340648fe50c45032600185e700620834064854b04ae01b400980cb053a40940ce8f1301b20c92065c0030bce00c410680c90a9608bc7f391090332095c10b806d05820bfc0df841d01a619e4213842b1c3e10b40a1808d0b36016c065854509aa072c26483ab03c612a42bf41e38212051c0f141cb810e1b0c1e685e109c906fe17f80030bce00c410680c90a9608bc7f391090332095c10b8489037e3f1c02d8e410202072c20d8429028e06340c981e39aa6078a0e5c0310006179c8848257041a03240e541e3987a34945ee8d2d004a08820e5c54b0c4a0a2400d82d701c906fe7468002831b021c0da833d0ce623840e5897d05be1a7a064c397078100c606485970062) (q (ReplayFast.packedGroup 6 0x11f407840c98192398a08dc087036a25fc08d8971093604b44b888670aae19cc72b897c8237046c48580df12fa219c17b85570ce6203417080870b72193a08dc2b307110436133810c823306641a44111841e1a8201fc03f187e2e3c0c08c22807f00fc5cb8167185d00fe0ba816b171900ce09d803f006502c62a580b0821f0dfc1c98020821b06bc02440bfa16a007a046c249011a09aa004c009017d005e004801682170024879409180120242000c0090001015e0048056821300242a9410580120a0207fc0090b6503de004868281eb00242774069801201a2076c009024503ae00481f6812f002404b40e98012125a072c0090c29038e004847481bf002478e40d580121332067c009065d032e00480e4819300247f440c780123faa062c0091c8502ce004839680ef002403b40b18012391204ac0090a6d024e004859a803f006400f838107fd02360c48154808f011c124408385d60b9a03fc12d02562482037cbf717ce0a545d2406b893616e430840278a960834013406381ea428202fc05f17b605d40b88bac80bf30446b04047808e09aa016c1750059014613283d5050e07e417f802b1caa40942958632809f11cc0b5817119010136076905507ea12da019c13b006615f42d68c82808f05dc0c5808317a5010e2dc85d4807f05dc2be4039807200fc0c1817703162ed201fc03902d233cc0bf8bde807300e401f85c119d100fe0b58175177d00e60b48d4c806705ac10340278bce0dd2005c6430c41002600484cf004d0026005800900fe0c5c247400b80122bbc013807f005200e457c800b20ae41bc1378043147200d416e803e8017002457c807f15de009c51383f900c6002c4fd838b15ce15ac18490530bd22042005c00915f22bbc03f8a2707f2018c08684bd0976002c1a780270052011484b85f9149e283401980470ad60c2454f81a720a607ac4c5897302a20f9c7be4047804e3e4c293853c80730024013839f007241c45134039801200e44fd815b157500fe1848aaa80730024013837b008a289c527815100122aea013c039009a014422b80268073002453480b3007201fc18b844d0c4e3ce4202804700ce0d9c31c803e808f01fc00483ad15f20d4401484bd098203fc09081270236289c5558a39018e07b41ac8295068500fe004862714d2017c84a804e807301fc18b8009007218dc1c284bd097600fc005904714d22bbc0598111094a2bd41dd8adf008e0fe45139035009f00242924047801201fc12f856b03d62a7a01cc03f009e002425e84bb007e002c8238a6915de129457a83bb00fe16242ca8039087a0fe4301831d144e44544d0403980fe002425e84bb007e002c8238a6915de129457a83bb15be0c3c01c811101660d44014856b153e07ac02386750cc60c8403584051efa13ec19a406b807e002425e84bb0016411c5348aef094a2bd41dd8967021e142a027c009097a12ec005904714d22bbc2528af507762b7c01c8111016601fc1a880290b12165403181b30ad60fe43018435153e289c0f381eb0cf229fc137827f020900fe01f800915f100fe004807f062e00fc2b28638807f159400490470996032c25e84bb097e29a45778ae70166044401f845306be1b2c20281ff211a2a3407583bc807f002403f8087036a29a4577811115be00fc22386950cde031201fc087036a00244be807f097625dc18c8a6915de044456f8331071627ec2d0850b031e17e47298970804f0cdc0278041007e00f400484bd15f22a3456f850b004d018e25d84bd128d017e00484eb1f8e0492004c05f0012012e026804b0329017e004805f009e010401f803d0b12165425d84bd05721154204879b0f1e1e443cb84fb210610ea02fc009001e017c199809280bf002401d80948013018c18580630ad6017c031800915d6121418082570c9a0ba4558405f80be00242c48595089a41f41ae906f0871018e02f806b023a3a9402f806b00c6002429685950b2e12ec2608443090611ec79685a30bd206f4184804880d7018c06f805f001201fc01483170b1214b42ca852f0b2e163c25d8527097a13042c0806b047202c413f863303822a5403281d904de41f4046906f086601bc75b80c90cf6101c2ff866f023207141bc8365028d032603f802915f62ab41558af0816301ac07480630a5e149c11c84bb0bba038c07b84ab0012042402f84bd0ada0bf405886cf010d02c603f9083094a0ff2035c06300be002429685950aca110c241810b08f5017e035830b00d614bc25d852700be08e405880d50bba038c2cb80d5051614bc22582d08163017c2b28443090d017e293838d0ada01ac004852f0b2e149c18482872086017a035c14f00c700241c6905c80bf08d4038400980120c2c058800900d6165c25d84c1000603240248d9f00c6017a064c307001102c6001806b0012165c25d84c1023e017c6cf866a80d700242cb84bb0982000c0a78d9f0515018e1dd82fd0b12165423491150941002605880090612018c293807f062e14bc2cb84c104723cb4319806a80c7002483980628163018c00484bb061214bc2cb8527098241cc11c826100d70124001400980c6149c00482cf20f9002629380b1028615b41dd8009011a018c03581d1012742e402f406b80fe00a410b85e9066640d40358093019e15c46fc89690191050e05880630a5e) (ReplayFast.packedGroup 6 0x3c40ea8fe720de1482078c0f1024e0752078c1d501e207540fe8e1682630b0c06a412780e63a7a070c0e11792060c60340e18316060468b40a58be20294070411f823e33c45ee81811ac5047e32f8676822b04442834105852e071444740c9800a032207fcedf0af63b7204bd095012d03e60c38168805f050401780cd06b5004e1b58127002503ce027813b1a1d02fe30d80f302d602fa079cb3302ca2cfa06cc62101b2122a023c11d20e63d948944039807204c402340f19d1606dc25b40ef902e0b7402f40e787ee059a071c0dd01e1035e3fc87ff092a1ffc3fe81930fee1acc3fd40cf819e035c5af821916a9035e10f821d1ad9033e6bb8d9904362db2065c1111e1502ce00181931a85006e00d8015019600ea058c30b008102ae0588104814f016c70f40a582fa06045d740a3836e0ce2050c0a50142029c5ef80a31a5e029453780b2814f3f9c052c0a7169e02ac2b58d5c81433f9c0508d5d014a2f7a04bc097010101a626285db00d2055c0a88cef094633ca05fc171165102be67d8d8b02a62d62056cd1716f2054c6e1406987a20e0c25384a3187501962ac80948097179c03b4017802e0c0c014c3091e8a2fe41ad40178abe15942b58017019e099413785e7015e01941ad804900ee03e40cc85c9009612842418451073a0e8c05380288097019480d80cf002e02bc2af8069031a11b4025406984ca01940248199002e02b4279801080cb033c00b80af055e0ab40d3848680a30abc1568012802f099402882cd00d2033c2f38e1f002d01462b580510606083413280690a5608440288065017e017406b40bf841a09942958211017e0196032836906c218cc1f540d78bce083407f82c3017214d40348013055a0d6c2b2906f01ae385c2409087023d014603480e31e8a039c2b2909b00a20d8405f40e79d4a406a071c06900ba06541d240b1848a2fac11f8bf480d30abc03080cf04ca179c1ad8049022a047407380690162066c00bc0f7002e0eda058c55f0aca01842f3803d01d202c431990a508620efc24f8fc5023d01a62af85e700d215942b5840b01c606f43198179042604ca071c19b01c63dea067c36704ca0bf41438127051607e405fc3df0025024e06780bf012503865e481871919011681280f2808308340778135008201840704041826a02ec10686e1008a0c0c7868f131f9e010473940ef86060b2a014c57700be205c16e80ef0052058a077c57700be03bc0ed4135841a44a2031d0a10aea2e2c0b88062824b37342e88dd2817b3864057400b82360c2c02b8257024a002c2b582fb07c602f484a85fa824b0c2c02b8125026a11b430e856b079504d6092861d0616015c35f41258616015c0e98301007100fe092803f029204d20e9c259013601d424380e30901003e0078d49056a35320e8c0cd0c1e0f6a082cd911b56090460440a98b3202a205ec561020902ce05e80b2817314cc05c41cb8a6a13a20e4c599078501a603480fe838f071c16c833e838f1fd417088d8838304840e040ed8bae03b20e2c2f705e224020e0c2c904da3c7a0dac2710965056e0d981b502b62dec5858187165d03f600285e5018e03f20bdc14d1992343c0bd8dc4829b053468381891901059e06e8a51141e07040b38a6a8383283c181817f159503767f380dd028e17ea076cd8f0bae334414a8dba81bb037433f853902a62c8a06ecc2d167a037403e815b0cfd02ce07f80ed045202ca0dfc1fb09a613447e941b598de30740c38b9483673714662818717f506be0d781b302e205d45978fe7174906ce0b68fe716f506be6a68c97168e061c7f38bd482bf116c0af818102fa2e920afcbbf030e320a0a7c309050d04de7f38304826702541ca843e80d701ac099885a80d72154035849310a104ce42a8859026601ac28888508267215442c859f029e01ac42886af0d5a1aa473281331e1e3d4427c813710ad053e035885110b2215422088370926064c256885a80d7216c0358854826f3d2c3ee406b90ba216409b806b10a504de42c85b9026e1bfc37e86a91cca213c42c859f02be38047b38f5110ae13e43ee8f4b092104de719814f0d3904d60a88d4281b3032c09840678576044403340a98c560fcc09b80ad0269029e0538d2f01522d3a05cc52b00ef02e403b400180020362049c001012504460008110821f000408740bf800202fa013c001004d007e000801e81fb000407e40538002014a057c001015d069e00083e0833f000430c419d800208120c7c00107e104de000813681d30004074418d800211820bcc00108b905be000844e826b000422240ad80021082033c0010829012e000841280830004208403d80020dfa01dc00107fd008600080208027000403340078002001c071400f801e37842548dde801f129409a400180960004753800f008200ec1be83ce80231734067400f8bca0004234847100020044007803b007a02b409e8013058603da0b4c17117a9000601d803d00020ce206cc0d90b9604f20b1cbd702ea05c45d3408f86b6023a049c0050892024a0b0c551041602520a7c4950c0105360c1817d1989020e332808281d701d40754147816a41c20a1cd03197a05e45fb413b999205946a1403f867241bc01f412599e6343c0ab8159185e2cfc8378fe70671032606484231e65048e1a981130c1504860698f1e823f))) (q (ReplayFast.packedGroup 6 0x20c0ad402f8126136200bc3030023002c01d8011005e0c3476f80170053015c013401780523f9c00b80cd0491005e72a8213002e084402b80f1008100be01d802f016e3b8a017c01100760c3476f803080234094184803b004a09ec796803f1caa005c017836f047606740de84d306da004201fc03b024200a42d180032032056a01dcf4500c500c60018026805300a417180311e8a0b24136800b061a118c76e810680630b8c01480311fce3b8c2f5861d007601741868045018a150c01d82e308c6041472a859f047613e47c082a1015215bc02185bf0c06239a018c02905c600c476f803e806300ec0148077004a0b84062402986120c2c79680290062018e001801a806300ec0188f410dea18a416f82e3038240940c88129203200940ae80c5037609ec2e3818507dd00a61718028807700ec44882f112050136161809080770bdc17a884a805b427c0ed817102ea2bfa002c0050919009e0168026800b0014097401b80761204026801b20de09347f3811e8097157c02540518906039a026c03b00361204316403b80760df423d83ed036d00ee00d83390bca00ea020c53501720f1a016c02d017e2e940ba8c96805700ac184800d00ba020c08c805b01f602d40d48477018601641848143022603042d481e900aa1274015800d06a602ec0578487009a071c14a806f00822cba026c28f05a6154404e404181020262015c05b01f602d4061824b093a0b24165826d0a5614d4109802107920c447988486804f01340b640258bce009424480b100560c0409a8fe7004e037c2dd81310cc100ae058802b007f002c186402b9c520094244802b041a118c18380ff06123b8c09a802d00f90096005802b041a085c02081351fce44240cc81a50006021401f805117be30fc0508d2f1a4e009412081dd032e358c32386171aba018c76f8fd91a6e048c6b04063809a05b465082ff102e018c14a883480a3064c08d402ba132014409c820d04ca179c015810d0a9603a2028c265213200ac1ad84ff081500c6179889b05e220fa00ec00d0016152c7848031003a182414182870456164c13480e8803b00c4006800b0a963c2479681cf086e18fc299820f02160074061841f00a2067c85a804785f2020c02a85b503560b64035401d8a960034005863f0a661b340dc820f00623cb421b8f090c4a0c24287819f050e00742c6806680630034005854b1e5a10dc0a3811d20de011c83981d11d4a14cc366862503720c0c041850f02be02b401881cb021101de28b807e801b01dc181800300ee003480c808d00ee0c2c006866909223cb42bc84b5092a073c055408d80ee00340908077061200341858f2d0cd20fdc04185a31b8a06cc7f380b50a9e06ec06781b50fda12543f9407d80fa06ba03bc00300ed01fe80a8c9480ef0be400683f700ee0b4425a854b001603940e88ecb0af2064c24a8d4d04d63f9c3464077814a19243428fe7019a0232027c14107ee160c2c5846b01b10136104868c805b02fc0bb818b17350036026807f001a03cc33c8077009e031c7f3802c80ff122403b404f809a0c140268679001a013c03bc04d001a02cc08d404d8606000c00680771a1e37140bd817f0cf201346004077801a01dc0c0818b0606341a03bc003001a01fc08b807680ff003403f8251177901fe0068183060605345fd86791fce1952026cfe70d01003617c80a3009a01fc2bc8193001a33a2051c003003501fe095812d00fe0b7c44e404d8006013425b80d1026e028a063c04f0ac619e409b40a9802e002c15082ff0baa031c72a4011802e002c22c8011051a02a40d881a281af0f3c2f583c6818f13e411d40c5821e035a022cf0d008902fe0c480f8802708040094085810a07ba052c0bf014a30040b98dc4817f34e45e9818b1a8502f60928db4814b05dc28f406380c6169a04ecb1321f5018e40b827300c5020665782411749006e0408117032a02d4181801b01c2378c609817f1a3902061818080812f037424e408180360374052401f9b8631b40a88d16803719b4240818d0102160c2c8858b01ea121c1bb801b003e0c2c04b80bb017a05ec168830901f9025e3368481031a02042c185910b16031c07a848706ee006c00f85990616096c143809d0012025c05ec1110a29027604085990b0616442c580c704b60a1c33680f50902121c1bb801b003e02fc04e8551017902fe1d480cb018902f61bb801f086e0ebc1958115013b063404bc2d102f501de181817a80773f9c0798305006741bc0a3809d00660c0405e81471fce027401d8097020201da04bc4d90326024c2ad403b9fce1764243851502c200ea03bc0bd090e051c7f3809d05fe02f404b814b20de049c3268193017e156c0a984a319da0e8403b41279fce17640868515007701d401d84808203063424040bd828e3f9c2fd8073019a04fc84a80bc813b3a7477140359fce01cc2458401024e002c135830d0bfa07a409985730276026c2f5805d00b6027434c81310292102c161816f00ca387c2a3859d02aa04040e18355006a37e41ec84a704e9052600585688263120c0988140827711b42418399057904ce08d8fe70916002c1868073024e09ac17c835b0816024e24a850c80a7014c1918092824f000c2348052821f0bd417887e481e30084087833b06260042042c1d501e202d40428f1e81e3) (q (ReplayFast.packedGroup 5 0xc85a86691d7a0484005800d00120054036818f06060c2479680830061002600190b5001a04f4066803e800f000c006813d01b603341848052800b0014003800905fe0082004c0050006001c066864920de00a2003c057000a0024003800d00060fdc02782ff001d002600380271fce09240028082800f000c002868501a60be401c400580060fdc012801105fe015c161800520de3f6470f81fd06b6016c00381cd04d6100409d806501ee16740178057098a1b24352400580060044161864b00ae0bfc005802507ee002400290950206004c03980330096026c22f863b098a142402d837d02de03540438e4100ca035c2a381f1044e012429f8a9506ae00641ec80bc803300dc16a4013902e0a6c2d3802d013e017c0f4821d0046056412985bd0c8a191c31881230aee15942d8400580ae004417f8003004a0fdc1ad80350009002602b801105fe00947f3800906b60012004c6b90005001e001848b0cc201b4053808a800b169c26c809300e209aa001c0430006001484c801c8007001c00483050606002400d80630006004c00f8547003214c423380408027002400180631e9a001c009401f800e002418280631e5a0c2424640198006006401d80948033001c182800306120a1c2c980d48013000c0318f4d000e010c7c98009038e0fa417a8303003e006424040098006010c84e80151e3e35f40318f4d0606020c02a4005802e0032001c01b000600240218045000e0c24181835b000a004e33f801f07d20bd40e34005800e006c001804306120a1c2c6828306b60024022800b0902004c0308117000a068401583bf00ea07240df823a8057001c02340138606127c01581948013002c29a8533000e0094006801d0c420c1402b811b0012184c24380690c4a0224009404581763c2a003c01b000e015a020c0d50905001e020811d1d4a051c837830300b201140038480808b121c020404380ae006a020d06f01c60c0c04b4001802e003403980b5028e000412d82868063073c6e180ed038d0086006826f0236002c02b8193061a006c02683f7216a19a430780cd0c9241bc010802d0b7a027c03d8023035a0194018403b8bca0142018c0ef0aed001e00c8057000d003e029806d00e616ba003c0190bca0f4400382f9001a003c00d4007800e0042007c0830236003c31380c91dc6009a00cc303002e0034185803b0bca3e440188469005641c412d80d50a9219c40208019002e00740474041801a0a1c13485e5033e032c07581f5008d00c601d801b17f2005c85a8f91001a00c401fc309033d00c600d806d00e600c201dc49f002e0034267801b17f204847d4814e8063) (ReplayFast.packedGroup 1 0x1400b80050606000c85a83f70012001c00a807900f6000407b8003079640b40a2803c8013))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok22659 : (runProg 6 (evenMask 217) (s22659,get4 s22659 0) p22659).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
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
  have Z155 := (m.upC 3 0 [11, 19] (by decide))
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
  have Z176 := (m.upC 4 0 [5, 6, 0] (by decide))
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
  have Z242 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z243 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z289 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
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
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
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
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z607 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z614 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z648 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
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
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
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
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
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
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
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
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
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
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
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
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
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
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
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
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2414 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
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
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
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
  have Z2738 := (m.upC 52 1 [53, 48] (by decide))
  have Z2740 := (m.upC 52 1 [53, 36] (by decide))
  have Z2741 := (m.upC 52 1 [53, 20] (by decide))
  have Z2747 := (m.upC 52 1 [48, 36] (by decide))
  have Z2748 := (m.upC 52 1 [48, 20] (by decide))
  have Z2749 := (m.upC 52 1 [60, 36] (by decide))
  have Z2750 := (m.upC 52 1 [60, 20] (by decide))
  have Z2751 := (m.upC 52 1 [36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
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
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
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
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4143 := (m.poolC true [21, 37] [2] 0 0 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4164 := (m.poolC true [21, 47] [2] 0 1 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4167 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4169 := (m.poolC true [21, 50] [1] 0 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4226 := (m.poolC true [22, 47] [1] 1 0 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4233 := (m.poolC true [22, 50] [1] 0 0 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [2] 0 1 (by decide))
  have Z4293 := (m.poolC true [25, 50] [1] 0 0 (by decide))
  have Z4301 := (m.poolC true [25, 59] [1] 0 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 59] [2] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [1] 1 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4349 := (m.poolC true [26, 50] [1] 0 0 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 61] [2] 0 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4397 := (m.poolC true [28, 49] [1] 0 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [2] 0 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4491 := (m.poolC true [37, 49] [2] 0 0 (by decide))
  have Z4493 := (m.poolC true [37, 50] [1] 0 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4561 := (m.poolC true [41, 47] [1] 0 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [2] 0 1 (by decide))
  have Z4569 := (m.poolC true [41, 50] [1] 0 0 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4585 := (m.poolC true [41, 62] [1] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [2] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4601 := (m.poolC true [42, 50] [1] 0 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [1] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4609 := (m.poolC true [42, 59] [1] 0 0 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4629 := (m.poolC true [44, 50] [1] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4653 := (m.poolC true [47, 50] [1] 0 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4661 := (m.poolC true [47, 59] [1] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 59] [1] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [2] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [2] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4697 := (m.poolC true [50, 59] [1] 0 0 (by decide))
  have Z4701 := (m.poolC true [50, 61] [1] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4705 := (m.poolC true [50, 62] [1] 0 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4721 := (m.poolC true [59, 61] [1] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [2] 0 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4729 := (m.poolC true [61, 62] [1] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [2] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [22, 41, 49] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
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
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6088 := (m.poolC false [6, 45] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6280 := (m.poolC false [12, 45] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 29] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 45] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 29] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6501 := (m.poolC false [27, 33] [48] 0 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6522 := (m.poolC false [27, 46] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6556 := (m.poolC false [29, 45] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6560 := (m.poolC false [29, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6581 := (m.poolC false [30, 43] [48] 0 0 (by decide))
  have Z6585 := (m.poolC false [30, 45] [48] 0 0 (by decide))
  have Z6588 := (m.poolC false [30, 45] [60] 0 1 (by decide))
  have Z6589 := (m.poolC false [30, 46] [48] 0 0 (by decide))
  have Z6590 := (m.poolC false [30, 46] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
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
  have Z6714 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [5, 10, 29] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [6, 12, 27] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [6, 18, 30] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [6, 18, 46] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [6, 30, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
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
  have Z7204 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 29] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 29, 51] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 29] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 45] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  intro h14 h15 h46 h56 h64 h78 h79 h87 h91 h94 h96 h103 h106 h120 h124 h128
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u32 := (R u96 Z1606 96)
  have u39 := (R u103 Z1977 103)
  have u53 := Z2719
  have u117 := Z2720
  have u119 := (R u120 (R u117 (R u103 Z2835 103) 117) 120)
  have u57 := Z2912
  have u121 := Z2913
  have u127 := (R u128 (R u120 (R u96 Z3299 96) 120) 128)
  have u126 := (R u128 (R u120 (R u96 Z3305 96) 120) 128)
  have u112 := (R u128 (R u120 (R u96 Z3310 96) 120) 128)
  have good : Claims4 f s22659 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z5108 u112 112),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u68 Z1016 68),Z6034,(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R Z2161 u46 46),(R Z6998 u94 94),(R Z2161 u46 46),(R Z2161 u46 46)⟩,Z3331⟩,⟨⟨(R u14 Z243 14),(R (R (R Z5296 u87 87) u112 112) u126 126),(R u14 Z243 14),(R u14 Z243 14)⟩,⟨Z1329,Z6390,Z1329,Z1329⟩,⟨(R (R (R (R Z2397 u78 78) u106 106) u112 112) u126 126),(R Z7178 u94 94),(R (R (R (R Z2397 u78 78) u106 106) u112 112) u126 126),(R (R (R (R Z2397 u78 78) u106 106) u112 112) u126 126)⟩,Z3692⟩,⟨⟨(R u4 Z548 4),(R (R (R Z5507 u91 91) u124 124) u127 127),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R u128 (R u96 Z1641 96) 128),Z6716,(R u128 (R u96 Z1641 96) 128),(R u128 (R u96 Z1641 96) 128)⟩,⟨Z2680,(R Z7343 u94 94),Z2680,Z2680⟩,Z3884⟩,⟨⟨(R u15 Z720 15),(R (R Z5776 u106 106) u124 124),(R u15 Z720 15),(R u15 Z720 15)⟩,⟨(R u117 Z1914 117),(R Z6865 u46 46),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u121 Z2932 121),Z7575,(R u121 Z2932 121),(R u121 Z2932 121)⟩,(R (R Z4564 u106 106) u112 112)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z5175 u112 112) u124 124),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1098,Z6142,Z1098,Z1098⟩,⟨Z2224,Z7050,Z2224,Z2224⟩,Z3422⟩,⟨⟨(R u4 Z339 4),(R Z5337 u124 124),(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1394,Z6486,Z1394,Z1394⟩,⟨(R (R (R Z2450 u79 79) u112 112) u127 127),Z7199,(R (R (R Z2450 u79 79) u112 112) u127 127),(R (R (R Z2450 u79 79) u112 112) u127 127)⟩,Z3737⟩,⟨⟨(R u68 Z587 68),(R Z5564 u126 126),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1736,Z6739,Z1736,Z1736⟩,⟨(R u53 Z2732 53),Z7412,(R u53 Z2732 53),(R u53 Z2732 53)⟩,(R Z4190 u87 87)⟩,⟨⟨(R u65 Z851 65),(R Z5804 u124 124),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1964,Z6906,Z1964,Z1964⟩,⟨(R u57 Z2948 57),(R Z7647 u94 94),(R u57 Z2948 57),(R u57 Z2948 57)⟩,(R Z4650 u112 112)⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R (R Z5208 u87 87) u91 91),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1135,Z6246,Z1135,Z1135⟩,⟨Z2248,Z7080,Z2248,Z2248⟩,Z3540⟩,⟨⟨(R u68 Z377 68),(R (R Z5400 u112 112) u124 124),(R u68 Z377 68),(R u68 Z377 68)⟩,⟨Z1485,(R Z6560 u94 94),Z1485,Z1485⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z7244 u46 46),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3787⟩,⟨⟨(R (R Z648 u78 78) u79 79),(R Z5663 u106 106),(R (R Z648 u78 78) u79 79),(R (R Z648 u78 78) u79 79)⟩,⟨Z1815,Z6781,Z1815,Z1815⟩,⟨(R u53 Z2761 53),(R (R Z7449 u46 46) u94 94),(R u53 Z2761 53),(R u53 Z2761 53)⟩,Z4293⟩,⟨⟨Z915,(R (R Z5840 u112 112) u124 124),Z915,Z915⟩,⟨(R u103 Z2014 103),Z6924,(R u103 Z2014 103),(R u103 Z2014 103)⟩,⟨(R u57 Z3010 57),(R Z7736 u94 94),(R u57 Z3010 57),(R u57 Z3010 57)⟩,(R Z4691 u127 127)⟩⟩,⟨⟨⟨(R u68 Z171 68),(R (R Z5256 u87 87) u126 126),(R u68 Z171 68),(R u68 Z171 68)⟩,⟨(R u57 Z1248 57),Z6318,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R Z2320 u46 46),(R Z7129 u94 94),(R Z2320 u46 46),(R Z2320 u46 46)⟩,Z3596⟩,⟨⟨(R u14 Z453 14),(R (R (R Z5466 u91 91) u106 106) u112 112),(R u14 Z453 14),(R u14 Z453 14)⟩,⟨(R u14 Z1520 14),Z6642,(R u14 Z1520 14),(R u14 Z1520 14)⟩,⟨Z2613,Z7290,Z2613,Z2613⟩,Z3861⟩,⟨⟨(R (R u14 Z677 14) u46 46),(R (R Z5706 u124 124) u127 127),(R (R u14 Z677 14) u46 46),(R (R u14 Z677 14) u46 46)⟩,⟨(R u68 Z1857 68),Z6823,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u128 (R u120 Z2900 120) 128),Z7480,(R u128 (R u120 Z2900 120) 128),(R u128 (R u120 Z2900 120) 128)⟩,(R (R Z4366 u91 91) u127 127)⟩,⟨⟨(R u4 Z980 4),Z5958,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u120 Z2068 120),Z6944,(R u120 Z2068 120),(R u120 Z2068 120)⟩,⟨(R u57 (R u53 Z3122 53) 57),Z7788,(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩,(R (R Z5070 u87 87) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z5137 u127 127),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u53 Z1038 53),Z6074,(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z2196,Z7006,Z2196,Z2196⟩,Z3351⟩,⟨⟨Z270,(R (R Z5302 u87 87) u127 127),Z270,Z270⟩,⟨Z1338,Z6418,Z1338,Z1338⟩,⟨Z2401,Z7182,Z2401,Z2401⟩,Z3710⟩,⟨⟨(R u4 Z557 4),(R Z5542 u106 106),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R u128 (R u96 Z1651 96) 128),(R Z6721 u94 94),(R u128 (R u96 Z1651 96) 128),(R u128 (R u96 Z1651 96) 128)⟩,⟨(R Z2692 u56 56),(R Z7356 u94 94),(R Z2692 u56 56),(R Z2692 u56 56)⟩,(R Z4130 u91 91)⟩,⟨⟨(R u15 Z724 15),(R (R Z5782 u106 106) u127 127),(R u15 Z724 15),(R u15 Z724 15)⟩,⟨Z1931,(R Z6879 u46 46),Z1931,Z1931⟩,⟨(R u121 Z2936 121),Z7586,(R u121 Z2936 121),(R u121 Z2936 121)⟩,(R (R Z4585 u106 106) u127 127)⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R Z5181 u126 126),(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨Z1105,Z6160,Z1105,Z1105⟩,⟨Z2232,(R Z7058 u94 94),Z2232,Z2232⟩,Z3456⟩,⟨⟨(R u4 Z346 4),(R Z5360 u124 124),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R Z1415 u32 32),Z6514,(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨Z2472,Z7206,Z2472,Z2472⟩,Z3756⟩,⟨⟨Z599,(R (R Z5569 u112 112) u124 124),Z599,Z599⟩,⟨Z1761,Z6748,Z1761,Z1761⟩,⟨(R u117 Z2740 117),(R Z7424 u94 94),(R u117 Z2740 117),(R u117 Z2740 117)⟩,(R (R Z4214 u87 87) u106 106)⟩,⟨⟨Z882,(R (R Z5815 u124 124) u127 127),Z882,Z882⟩,⟨Z1970,Z6910,Z1970,Z1970⟩,⟨(R u57 Z2952 57),(R Z7656 u46 46),(R u57 Z2952 57),(R u57 Z2952 57)⟩,(R (R Z4661 u112 112) u124 124)⟩⟩,⟨⟨⟨(R u68 Z159 68),(R (R (R Z5219 u87 87) u91 91) u124 124),(R u68 Z159 68),(R u68 Z159 68)⟩,⟨Z1155,Z6266,Z1155,Z1155⟩,⟨Z2266,Z7087,Z2266,Z2266⟩,Z3564⟩,⟨⟨(R u1 Z398 1),(R (R Z5415 u124 124) u126 126),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R Z1496 u94 94),(R Z6585 u46 46),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨Z2582,(R Z7254 u94 94),Z2582,Z2582⟩,Z3801⟩,⟨⟨(R u14 Z653 14),(R (R Z5669 u106 106) u124 124),(R u14 Z653 14),(R u14 Z653 14)⟩,⟨(R u4 Z1827 4),Z6787,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u120 (R u117 Z2782 117) 120),Z7456,(R u120 (R u117 Z2782 117) 120),(R u120 (R u117 Z2782 117) 120)⟩,(R Z4304 u124 124)⟩,⟨⟨Z940,(R (R Z5845 u112 112) u126 126),Z940,Z940⟩,⟨(R (R u103 Z2026 103) u119 119),(R Z6928 u46 46),(R (R u103 Z2026 103) u119 119),(R (R u103 Z2026 103) u119 119)⟩,⟨(R u57 Z3015 57),(R (R Z7744 u46 46) u94 94),(R u57 Z3015 57),(R u57 Z3015 57)⟩,(R Z4702 u126 126)⟩⟩,⟨⟨⟨(R u1 Z176 1),(R (R Z5271 u87 87) u106 106),(R u1 Z176 1),(R u1 Z176 1)⟩,⟨(R u121 Z1271 121),(R Z6334 u46 46),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2325,(R Z7134 u94 94),Z2325,Z2325⟩,Z3633⟩,⟨⟨(R Z487 u78 78),(R (R Z5474 u91 91) u112 112),(R Z487 u78 78),(R Z487 u78 78)⟩,⟨Z1566,(R Z6660 u46 46),Z1566,Z1566⟩,⟨Z2647,Z7298,Z2647,Z2647⟩,Z3868⟩,⟨⟨(R u15 Z708 15),(R Z5756 u106 106),(R u15 Z708 15),(R u15 Z708 15)⟩,⟨(R u68 Z1863 68),Z6831,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u120 Z2904 120),Z7501,(R u120 Z2904 120),(R u120 Z2904 120)⟩,(R Z4410 u124 124)⟩,⟨⟨(R u4 Z987 4),Z5974,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u57 Z2089 57),(R Z6967 u46 46),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R (R Z3179 u46 46) u64 64),(R Z7808 u46 46),(R (R Z3179 u46 46) u64 64),(R (R Z3179 u46 46) u64 64)⟩,Z5076⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z5154 u106 106) u124 124),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u117 Z1067 117),Z6102,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z2212,Z7028,Z2212,Z2212⟩,Z3357⟩,⟨⟨(R Z279 u78 78),(R (R (R Z5312 u87 87) u126 126) u127 127),(R Z279 u78 78),(R Z279 u78 78)⟩,⟨Z1346,Z6450,Z1346,Z1346⟩,⟨Z2407,Z7190,Z2407,Z2407⟩,Z3718⟩,⟨⟨(R u4 Z564 4),(R (R Z5548 u106 106) u124 124),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R u65 Z1689 65),Z6728,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u53 Z2721 53),(R Z7360 u94 94),(R u53 Z2721 53),(R u53 Z2721 53)⟩,(R Z4150 u106 106)⟩,⟨⟨Z758,(R Z5789 u112 112),Z758,Z758⟩,⟨(R Z1949 u46 46),Z6888,(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u121 Z2940 121),Z7602,(R u121 Z2940 121),(R u121 Z2940 121)⟩,Z4600⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R (R Z5191 u124 124) u127 127),(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1121,Z6186,Z1121,Z1121⟩,⟨Z2237,Z7070,Z2237,Z2237⟩,Z3493⟩,⟨⟨(R u4 Z353 4),(R (R Z5380 u106 106) u126 126),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨(R (R Z1444 u91 91) u124 124),(R Z6534 u94 94),(R (R Z1444 u91 91) u124 124),(R (R Z1444 u91 91) u124 124)⟩,⟨(R (R Z2480 u46 46) u64 64),(R Z7223 u46 46),(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,Z3762⟩,⟨⟨(R u14 Z609 14),(R Z5574 u124 124),(R u14 Z609 14),(R u14 Z609 14)⟩,⟨(R Z1787 u39 39),(R Z6760 u46 46),(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u117 Z2749 117),(R Z7434 u94 94),(R u117 Z2749 117),(R u117 Z2749 117)⟩,(R Z4233 u87 87)⟩,⟨⟨Z899,(R (R Z5821 u112 112) u126 126),Z899,Z899⟩,⟨Z1974,Z6914,Z1974,Z1974⟩,⟨(R u57 Z2956 57),(R Z7683 u46 46),(R u57 Z2956 57),(R u57 Z2956 57)⟩,(R (R Z4666 u112 112) u126 126)⟩⟩,⟨⟨⟨(R u68 Z163 68),(R Z5226 u87 87),(R u68 Z163 68),(R u68 Z163 68)⟩,⟨(R (R Z1207 u32 32) u56 56),(R Z6280 u46 46),(R (R Z1207 u32 32) u56 56),(R (R Z1207 u32 32) u56 56)⟩,⟨(R (R (R Z2291 u106 106) u112 112) u124 124),Z7107,(R (R (R Z2291 u106 106) u112 112) u124 124),(R (R (R Z2291 u106 106) u112 112) u124 124)⟩,Z3581⟩,⟨⟨(R u65 Z422 65),(R Z5422 u91 91),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u14 Z1506 14),Z6602,(R u14 Z1506 14),(R u14 Z1506 14)⟩,⟨Z2601,(R Z7261 u46 46),Z2601,Z2601⟩,Z3833⟩,⟨⟨(R u14 Z658 14),(R Z5679 u127 127),(R u14 Z658 14),(R u14 Z658 14)⟩,⟨(R u4 Z1834 4),Z6791,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u117 Z2789 117),Z7463,(R u117 Z2789 117),(R u117 Z2789 117)⟩,(R Z4314 u91 91)⟩,⟨⟨(R Z966 u87 87),(R (R (R Z5852 u112 112) u126 126) u127 127),(R Z966 u87 87),(R Z966 u87 87)⟩,⟨Z2030,Z6935,Z2030,Z2030⟩,⟨Z3072,(R Z7756 u94 94),Z3072,Z3072⟩,(R (R Z4722 u124 124) u126 126)⟩⟩,⟨⟨⟨(R u65 Z208 65),(R (R Z5278 u87 87) u112 112),(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1299,Z6342,Z1299,Z1299⟩,⟨Z2336,(R Z7159 u46 46),Z2336,Z2336⟩,Z3644⟩,⟨⟨Z493,(R (R Z5489 u91 91) u112 112),Z493,Z493⟩,⟨(R u15 Z1570 15),Z6678,(R u15 Z1570 15),(R u15 Z1570 15)⟩,⟨(R Z2661 u119 119),(R Z7303 u46 46),(R Z2661 u119 119),(R Z2661 u119 119)⟩,Z3876⟩,⟨⟨(R u15 Z712 15),(R (R Z5761 u106 106) u112 112),(R u15 Z712 15),(R u15 Z712 15)⟩,⟨(R u53 Z1879 53),(R Z6843 u94 94),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u57 Z2917 57),(R Z7512 u94 94),(R u57 Z2917 57),(R u57 Z2917 57)⟩,(R Z4488 u112 112)⟩,⟨⟨(R u68 Z1002 68),(R Z5990 u94 94),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u121 Z2125 121),Z6976,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R Z3183 u46 46),(R Z7837 u46 46),(R Z3183 u46 46),(R Z3183 u46 46)⟩,(R Z5086 u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z5163 u126 126),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1087,Z6118,Z1087,Z1087⟩,⟨Z2220,Z7042,Z2220,Z2220⟩,Z3382⟩,⟨⟨(R Z304 u39 39),(R (R Z5324 u91 91) u124 124),(R Z304 u39 39),(R Z304 u39 39)⟩,⟨Z1355,Z6466,Z1355,Z1355⟩,⟨(R u15 Z2414 15),Z7194,(R u15 Z2414 15),(R u15 Z2414 15)⟩,Z3729⟩,⟨⟨(R u68 Z580 68),(R Z5552 u112 112),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1718,Z6735,Z1718,Z1718⟩,⟨(R u53 Z2726 53),Z7367,(R u53 Z2726 53),(R u53 Z2726 53)⟩,Z4169⟩,⟨⟨(R u65 Z840 65),(R (R Z5799 u112 112) u124 124),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1955,Z6901,Z1955,Z1955⟩,⟨(R u121 Z2944 121),(R Z7643 u94 94),(R u121 Z2944 121),(R u121 Z2944 121)⟩,(R Z4609 u124 124)⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R (R Z5201 u87 87) u112 112),(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨(R Z1126 u94 94),(R Z6218 u46 46),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z2241,Z7076,Z2241,Z2241⟩,Z3527⟩,⟨⟨(R u68 Z367 68),(R Z5390 u112 112),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1470,(R (R Z6553 u46 46) u94 94),Z1470,Z1470⟩,⟨(R u57 (R u53 Z2525 53) 57),Z7235,(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,Z3780⟩,⟨⟨Z644,(R Z5580 u127 127),Z644,Z644⟩,⟨(R u103 Z1802 103),(R Z6769 u94 94),(R u103 Z1802 103),(R u103 Z1802 103)⟩,⟨Z2753,(R Z7444 u94 94),Z2753,Z2753⟩,(R Z4254 u91 91)⟩,⟨⟨Z908,(R Z5831 u127 127),Z908,Z908⟩,⟨(R u103 Z2005 103),Z6920,(R u103 Z2005 103),(R u103 Z2005 103)⟩,⟨(R u57 Z3000 57),(R Z7695 u94 94),(R u57 Z3000 57),(R u57 Z3000 57)⟩,Z4674⟩⟩,⟨⟨⟨(R u68 Z167 68),(R (R Z5232 u87 87) u124 124),(R u68 Z167 68),(R u68 Z167 68)⟩,⟨(R u120 (R u96 Z1228 96) 120),Z6302,(R u120 (R u96 Z1228 96) 120),(R u120 (R u96 Z1228 96) 120)⟩,⟨Z2295,Z7119,Z2295,Z2295⟩,Z3591⟩,⟨⟨(R u65 Z430 65),(R (R Z5429 u91 91) u126 126),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u14 Z1510 14),Z6618,(R u14 Z1510 14),(R u14 Z1510 14)⟩,⟨Z2608,Z7280,Z2608,Z2608⟩,Z3854⟩,⟨⟨(R u14 Z666 14),(R (R Z5691 u112 112) u126 126),(R u14 Z666 14),(R u14 Z666 14)⟩,⟨(R u68 Z1848 68),Z6809,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u128 (R u120 Z2896 120) 128),Z7474,(R u128 (R u120 Z2896 120) 128),(R u128 (R u120 Z2896 120) 128)⟩,(R Z4349 u91 91)⟩,⟨⟨Z970,(R (R Z5862 u126 126) u127 127),Z970,Z970⟩,⟨(R (R Z2055 u39 39) u56 56),Z6940,(R (R Z2055 u39 39) u56 56),(R (R Z2055 u39 39) u56 56)⟩,⟨(R Z3077 u64 64),(R (R Z7763 u46 46) u94 94),(R Z3077 u64 64),(R Z3077 u64 64)⟩,(R (R Z4730 u126 126) u127 127)⟩⟩,⟨⟨⟨(R u65 Z218 65),(R (R Z5290 u87 87) u126 126),(R u65 Z218 65),(R u65 Z218 65)⟩,⟨Z1311,(R Z6362 u94 94),Z1311,Z1311⟩,⟨Z2346,(R Z7167 u46 46),Z2346,Z2346⟩,Z3674⟩,⟨⟨(R Z543 u91 91),(R (R Z5496 u91 91) u124 124),(R Z543 u91 91),(R Z543 u91 91)⟩,⟨(R (R (R (R Z1605 u79 79) u87 87) u91 91) u127 127),(R Z6694 u46 46),(R (R (R (R Z1605 u79 79) u87 87) u91 91) u127 127),(R (R (R (R Z1605 u79 79) u87 87) u91 91) u127 127)⟩,⟨Z2666,(R Z7322 u94 94),Z2666,Z2666⟩,Z3880⟩,⟨⟨(R u15 Z716 15),(R (R Z5769 u106 106) u112 112),(R u15 Z716 15),(R u15 Z716 15)⟩,⟨(R u117 Z1907 117),(R Z6852 u46 46),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u57 Z2928 57),(R (R Z7527 u46 46) u94 94),(R u57 Z2928 57),(R u57 Z2928 57)⟩,(R Z4510 u127 127)⟩,⟨⟨(R u68 Z1010 68),Z6010,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z2151,Z6989,Z2151,Z2151⟩,(R Z3235 u64 64),(R (R Z5095 u91 91) u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),(R Z5113 u126 126),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1023,Z6042,Z1023,Z1023⟩,⟨(R Z2162 u46 46),Z7003,(R Z2162 u46 46),(R Z2162 u46 46)⟩,Z3333⟩,⟨⟨(R u14 Z248 14),(R (R (R Z5297 u87 87) u112 112) u127 127),(R u14 Z248 14),(R u14 Z248 14)⟩,⟨(R Z1335 u94 94),Z6394,(R Z1335 u94 94),(R Z1335 u94 94)⟩,⟨(R (R (R Z2398 u78 78) u112 112) u126 126),Z7179,(R (R (R Z2398 u78 78) u112 112) u126 126),(R (R (R Z2398 u78 78) u112 112) u126 126)⟩,Z3696⟩,⟨⟨(R u4 Z551 4),(R (R (R Z5508 u91 91) u126 126) u127 127),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R u128 (R u96 Z1642 96) 128),Z6717,(R u128 (R u96 Z1642 96) 128),(R u128 (R u96 Z1642 96) 128)⟩,⟨Z2681,Z7344,Z2681,Z2681⟩,Z3885⟩,⟨⟨(R u15 Z721 15),(R (R Z5777 u106 106) u126 126),(R u15 Z721 15),(R u15 Z721 15)⟩,⟨(R u117 Z1917 117),(R Z6870 u46 46),(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u121 Z2933 121),Z7576,(R u121 Z2933 121),(R u121 Z2933 121)⟩,(R Z4569 u106 106)⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R (R Z5176 u112 112) u126 126),(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨Z1099,Z6146,Z1099,Z1099⟩,⟨Z2225,Z7053,Z2225,Z2225⟩,Z3424⟩,⟨⟨(R u4 Z340 4),(R Z5338 u126 126),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1398,(R Z6494 u94 94),Z1398,Z1398⟩,⟨Z2459,Z7200,Z2459,Z2459⟩,Z3738⟩,⟨⟨(R u68 Z589 68),(R Z5565 u127 127),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨Z1738,(R Z6744 u46 46),Z1738,Z1738⟩,⟨(R u53 Z2735 53),(R Z7413 u94 94),(R u53 Z2735 53),(R u53 Z2735 53)⟩,(R (R Z4194 u87 87) u91 91)⟩,⟨⟨Z859,(R Z5806 u127 127),Z859,Z859⟩,⟨Z1965,(R Z6907 u94 94),Z1965,Z1965⟩,⟨(R u57 Z2949 57),(R (R Z7648 u46 46) u94 94),(R u57 Z2949 57),(R u57 Z2949 57)⟩,(R Z4652 u112 112)⟩⟩,⟨⟨⟨(R u4 Z155 4),(R (R (R Z5212 u87 87) u91 91) u106 106),(R u4 Z155 4),(R u4 Z155 4)⟩,⟨Z1137,Z6250,Z1137,Z1137⟩,⟨Z2254,Z7083,Z2254,Z2254⟩,Z3546⟩,⟨⟨(R u68 Z378 68),(R (R Z5401 u112 112) u126 126),(R u68 Z378 68),(R u68 Z378 68)⟩,⟨Z1487,(R Z6562 u94 94),Z1487,Z1487⟩,⟨Z2560,Z7245,Z2560,Z2560⟩,Z3789⟩,⟨⟨(R (R Z649 u78 78) u79 79),(R (R Z5665 u106 106) u112 112),(R (R Z649 u78 78) u79 79),(R (R Z649 u78 78) u79 79)⟩,⟨Z1818,Z6782,Z1818,Z1818⟩,⟨(R u53 Z2762 53),(R Z7450 u94 94),(R u53 Z2762 53),(R u53 Z2762 53)⟩,(R Z4301 u124 124)⟩,⟨⟨Z916,(R (R Z5841 u112 112) u126 126),Z916,Z916⟩,⟨(R u103 Z2018 103),Z6925,(R u103 Z2018 103),(R u103 Z2018 103)⟩,⟨(R u57 Z3011 57),(R (R Z7737 u46 46) u94 94),(R u57 Z3011 57),(R u57 Z3011 57)⟩,(R Z4692 u127 127)⟩⟩,⟨⟨⟨(R u68 Z172 68),(R (R Z5257 u87 87) u127 127),(R u68 Z172 68),(R u68 Z172 68)⟩,⟨(R u57 Z1250 57),Z6322,(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2321,(R Z7131 u94 94),Z2321,Z2321⟩,Z3613⟩,⟨⟨(R u14 Z459 14),(R (R Z5467 u91 91) u106 106),(R u14 Z459 14),(R u14 Z459 14)⟩,⟨Z1553,Z6646,Z1553,Z1553⟩,⟨Z2623,Z7295,Z2623,Z2623⟩,Z3862⟩,⟨⟨(R (R u14 Z678 14) u46 46),(R (R Z5707 u126 126) u127 127),(R (R u14 Z678 14) u46 46),(R (R u14 Z678 14) u46 46)⟩,⟨(R u68 Z1859 68),(R Z6825 u46 46),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u120 Z2901 120),(R Z7483 u46 46),(R u120 Z2901 120),(R u120 Z2901 120)⟩,Z4397⟩,⟨⟨(R u4 Z982 4),Z5962,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u120 Z2072 120),Z6947,(R u120 Z2072 120),(R u120 Z2072 120)⟩,⟨(R u57 (R u53 Z3123 53) 57),(R Z7791 u46 46),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩,(R (R Z5071 u87 87) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z5148 u106 106),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u117 Z1056 117),Z6078,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z2198,(R Z7023 u46 46),Z2198,Z2198⟩,Z3352⟩,⟨⟨(R Z275 u78 78),(R (R Z5305 u87 87) u126 126),(R Z275 u78 78),(R Z275 u78 78)⟩,⟨(R Z1339 u94 94),Z6422,(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨Z2402,Z7183,Z2402,Z2402⟩,Z3712⟩,⟨⟨(R u4 Z560 4),(R (R Z5544 u106 106) u112 112),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R u128 (R u96 Z1652 96) 128),Z6722,(R u128 (R u96 Z1652 96) 128),(R u128 (R u96 Z1652 96) 128)⟩,⟨(R u120 Z2693 120),(R Z7357 u94 94),(R u120 Z2693 120),(R u120 Z2693 120)⟩,Z4134⟩,⟨⟨(R u15 Z725 15),(R (R (R Z5786 u106 106) u124 124) u126 126),(R u15 Z725 15),(R u15 Z725 15)⟩,⟨Z1937,Z6884,Z1937,Z1937⟩,⟨(R u121 Z2937 121),(R Z7588 u94 94),(R u121 Z2937 121),(R u121 Z2937 121)⟩,(R (R Z4586 u106 106) u127 127)⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R Z5182 u127 127),(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨Z1108,Z6162,Z1108,Z1108⟩,⟨Z2233,Z7062,Z2233,Z2233⟩,Z3460⟩,⟨⟨(R u4 Z347 4),(R Z5373 u106 106),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨(R Z1420 u32 32),(R Z6518 u46 46),(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨(R (R Z2475 u46 46) u64 64),Z7212,(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,Z3758⟩,⟨⟨(R u15 (R u14 Z602 14) 15),(R (R Z5570 u112 112) u126 126),(R u15 (R u14 Z602 14) 15),(R u15 (R u14 Z602 14) 15)⟩,⟨(R Z1762 u106 106),Z6749,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u117 Z2741 117),Z7428,(R u117 Z2741 117),(R u117 Z2741 117)⟩,(R (R Z4226 u87 87) u112 112)⟩,⟨⟨Z885,(R (R Z5816 u126 126) u127 127),Z885,Z885⟩,⟨Z1971,Z6911,Z1971,Z1971⟩,⟨(R u57 Z2953 57),Z7657,(R u57 Z2953 57),(R u57 Z2953 57)⟩,(R (R Z4662 u112 112) u124 124)⟩⟩,⟨⟨⟨(R u68 Z160 68),(R (R (R Z5220 u87 87) u91 91) u126 126),(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z1182,Z6270,Z1182,Z1182⟩,⟨Z2267,(R Z7091 u46 46),Z2267,Z2267⟩,Z3566⟩,⟨⟨(R u65 Z415 65),(R (R Z5416 u124 124) u127 127),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R Z1497 u94 94),(R Z6588 u46 46),(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨Z2585,(R Z7255 u94 94),Z2585,Z2585⟩,Z3806⟩,⟨⟨(R u14 Z654 14),(R (R Z5670 u106 106) u126 126),(R u14 Z654 14),(R u14 Z654 14)⟩,⟨(R u4 Z1828 4),Z6788,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u120 (R u117 Z2783 117) 120),(R Z7457 u46 46),(R u120 (R u117 Z2783 117) 120),(R u120 (R u117 Z2783 117) 120)⟩,(R Z4306 u126 126)⟩,⟨⟨Z941,(R (R Z5846 u112 112) u127 127),Z941,Z941⟩,⟨(R (R u103 Z2027 103) u119 119),Z6929,(R (R u103 Z2027 103) u119 119),(R (R u103 Z2027 103) u119 119)⟩,⟨(R u121 Z3039 121),(R (R Z7750 u46 46) u94 94),(R u121 Z3039 121),(R u121 Z3039 121)⟩,(R Z4705 u127 127)⟩⟩,⟨⟨⟨(R u65 Z202 65),(R (R (R Z5274 u87 87) u106 106) u124 124),(R u65 Z202 65),(R u65 Z202 65)⟩,⟨(R u121 Z1279 121),(R Z6336 u46 46),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2328,(R Z7135 u94 94),Z2328,Z2328⟩,Z3637⟩,⟨⟨(R (R Z488 u78 78) u106 106),(R (R Z5478 u91 91) u124 124),(R (R Z488 u78 78) u106 106),(R (R Z488 u78 78) u106 106)⟩,⟨(R u15 Z1567 15),Z6662,(R u15 Z1567 15),(R u15 Z1567 15)⟩,⟨Z2648,Z7299,Z2648,Z2648⟩,Z3873⟩,⟨⟨(R u15 Z709 15),(R (R Z5758 u106 106) u124 124),(R u15 Z709 15),(R u15 Z709 15)⟩,⟨(R u68 Z1864 68),(R Z6835 u46 46),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u128 (R u120 Z2905 120) 128),(R Z7502 u94 94),(R u128 (R u120 Z2905 120) 128),(R u128 (R u120 Z2905 120) 128)⟩,(R Z4414 u126 126)⟩,⟨⟨(R u4 Z989 4),Z5978,(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u57 Z2095 57),Z6968,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R Z3180 u64 64),Z7810,(R Z3180 u64 64),(R Z3180 u64 64)⟩,Z5079⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z5156 u106 106) u127 127),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u117 Z1069 117),Z6106,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z2214,(R Z7031 u46 46),Z2214,Z2214⟩,Z3359⟩,⟨⟨(R Z280 u78 78),(R Z5313 u91 91),(R Z280 u78 78),(R Z280 u78 78)⟩,⟨Z1347,(R Z6454 u94 94),Z1347,Z1347⟩,⟨(R u15 Z2408 15),Z7191,(R u15 Z2408 15),(R u15 Z2408 15)⟩,Z3719⟩,⟨⟨(R u4 Z566 4),(R (R Z5549 u106 106) u126 126),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R u65 Z1700 65),Z6732,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u53 Z2722 53),Z7364,(R u53 Z2722 53),(R u53 Z2722 53)⟩,(R Z4164 u112 112)⟩,⟨⟨(R u15 (R u14 Z762 14) 15),(R Z5795 u127 127),(R u15 (R u14 Z762 14) 15),(R u15 (R u14 Z762 14) 15)⟩,⟨(R Z1950 u46 46),(R Z6891 u94 94),(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨(R u121 Z2941 121),(R Z7633 u94 94),(R u121 Z2941 121),(R u121 Z2941 121)⟩,Z4601⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R (R Z5192 u126 126) u127 127),(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R Z1123 u94 94),Z6202,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z2238,Z7071,Z2238,Z2238⟩,Z3498⟩,⟨⟨(R u68 Z361 68),(R Z5383 u112 112),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1447,(R Z6538 u94 94),Z1447,Z1447⟩,⟨(R u57 (R u53 Z2512 53) 57),Z7224,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,Z3763⟩,⟨⟨(R u15 Z612 15),(R Z5576 u127 127),(R u15 Z612 15),(R u15 Z612 15)⟩,⟨(R Z1788 u39 39),Z6761,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u117 Z2750 117),Z7439,(R u117 Z2750 117),(R u117 Z2750 117)⟩,(R (R Z4242 u87 87) u124 124)⟩,⟨⟨Z901,(R (R Z5822 u112 112) u127 127),Z901,Z901⟩,⟨Z1975,Z6915,Z1975,Z1975⟩,⟨(R u121 Z2981 121),(R Z7688 u94 94),(R u121 Z2981 121),(R u121 Z2981 121)⟩,(R (R Z4668 u112 112) u126 126)⟩⟩,⟨⟨⟨(R u68 Z164 68),(R Z5227 u87 87),(R u68 Z164 68),(R u68 Z164 68)⟩,⟨(R (R Z1208 u32 32) u56 56),Z6284,(R (R Z1208 u32 32) u56 56),(R (R Z1208 u32 32) u56 56)⟩,⟨(R (R Z2292 u106 106) u124 124),(R Z7108 u94 94),(R (R Z2292 u106 106) u124 124),(R (R Z2292 u106 106) u124 124)⟩,Z3585⟩,⟨⟨(R u65 Z424 65),(R (R Z5424 u91 91) u112 112),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1507,Z6606,Z1507,Z1507⟩,⟨Z2602,Z7262,Z2602,Z2602⟩,Z3835⟩,⟨⟨(R u14 Z660 14),(R Z5686 u127 127),(R u14 Z660 14),(R u14 Z660 14)⟩,⟨(R u4 Z1836 4),(R Z6796 u94 94),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u53 Z2817 53),Z7468,(R u53 Z2817 53),(R u53 Z2817 53)⟩,(R Z4322 u91 91)⟩,⟨⟨(R Z967 u91 91),(R Z5856 u127 127),(R Z967 u91 91),(R Z967 u91 91)⟩,⟨Z2045,(R Z6936 u94 94),Z2045,Z2045⟩,⟨(R Z3073 u64 64),(R Z7757 u94 94),(R Z3073 u64 64),(R Z3073 u64 64)⟩,(R (R Z4723 u124 124) u126 126)⟩⟩,⟨⟨⟨(R u65 Z212 65),(R (R Z5282 u87 87) u124 124),(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1300,Z6350,Z1300,Z1300⟩,⟨Z2342,Z7160,Z2342,Z2342⟩,Z3647⟩,⟨⟨(R u15 Z512 15),(R (R (R Z5491 u91 91) u112 112) u124 124),(R u15 Z512 15),(R u15 Z512 15)⟩,⟨Z1571,Z6682,Z1571,Z1571⟩,⟨(R Z2662 u119 119),Z7304,(R Z2662 u119 119),(R Z2662 u119 119)⟩,Z3877⟩,⟨⟨(R u15 Z713 15),(R (R Z5765 u106 106) u124 124),(R u15 Z713 15),(R u15 Z713 15)⟩,⟨(R u117 (R u103 Z1900 103) 117),(R (R Z6844 u46 46) u94 94),(R u117 (R u103 Z1900 103) 117),(R u117 (R u103 Z1900 103) 117)⟩,⟨(R u57 Z2918 57),Z7513,(R u57 Z2918 57),(R u57 Z2918 57)⟩,Z4491⟩,⟨⟨(R u68 Z1004 68),Z5998,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u121 Z2126 121),(R Z6978 u46 46),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R Z3232 u64 64),(R Z7838 u46 46),(R Z3232 u64 64),(R Z3232 u64 64)⟩,(R Z5087 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z5165 u112 112),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1088,Z6122,Z1088,Z1088⟩,⟨Z2221,(R Z7043 u94 94),Z2221,Z2221⟩,Z3412⟩,⟨⟨(R (R Z328 u79 79) u87 87),(R (R Z5326 u91 91) u127 127),(R (R Z328 u79 79) u87 87),(R (R Z328 u79 79) u87 87)⟩,⟨Z1358,Z6470,Z1358,Z1358⟩,⟨(R u15 Z2417 15),Z7196,(R u15 Z2417 15),(R u15 Z2417 15)⟩,Z3730⟩,⟨⟨(R u68 Z581 68),(R Z5556 u124 124),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1724,Z6736,Z1724,Z1724⟩,⟨(R u53 Z2728 53),(R Z7388 u46 46),(R u53 Z2728 53),(R u53 Z2728 53)⟩,(R Z4178 u124 124)⟩,⟨⟨(R u65 Z843 65),(R (R Z5800 u112 112) u126 126),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1959,Z6902,Z1959,Z1959⟩,⟨(R u121 Z2945 121),(R Z7644 u94 94),(R u121 Z2945 121),(R u121 Z2945 121)⟩,(R Z4612 u124 124)⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R (R Z5205 u87 87) u124 124),(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R Z1127 u94 94),Z6222,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2242,Z7077,Z2242,Z2242⟩,Z3530⟩,⟨⟨(R u68 Z371 68),(R Z5394 u124 124),(R u68 Z371 68),(R u68 Z371 68)⟩,⟨Z1471,(R (R Z6554 u46 46) u94 94),Z1471,Z1471⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z7238 u94 94),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3782⟩,⟨⟨Z645,(R (R Z5584 u124 124) u126 126),Z645,Z645⟩,⟨(R u103 Z1803 103),Z6774,(R u103 Z1803 103),(R u103 Z1803 103)⟩,⟨(R u53 Z2758 53),(R Z7446 u94 94),(R u53 Z2758 53),(R u53 Z2758 53)⟩,Z4266⟩,⟨⟨Z911,(R (R Z5835 u124 124) u126 126),Z911,Z911⟩,⟨(R u103 Z2008 103),Z6921,(R u103 Z2008 103),(R u103 Z2008 103)⟩,⟨(R u57 Z3001 57),(R Z7701 u46 46),(R u57 Z3001 57),(R u57 Z3001 57)⟩,(R Z4682 u124 124)⟩⟩,⟨⟨⟨(R u68 Z168 68),(R (R Z5233 u87 87) u126 126),(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1235,Z6306,Z1235,Z1235⟩,⟨(R Z2316 u46 46),Z7123,(R Z2316 u46 46),(R Z2316 u46 46)⟩,Z3593⟩,⟨⟨(R u65 Z431 65),(R (R Z5430 u91 91) u127 127),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u14 Z1517 14),Z6622,(R u14 Z1517 14),(R u14 Z1517 14)⟩,⟨Z2609,(R Z7283 u46 46),Z2609,Z2609⟩,Z3858⟩,⟨⟨(R u14 Z669 14),(R (R Z5692 u112 112) u127 127),(R u14 Z669 14),(R u14 Z669 14)⟩,⟨(R u68 Z1851 68),(R Z6814 u46 46),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u120 Z2897 120),(R Z7475 u46 46),(R u120 Z2897 120),(R u120 Z2897 120)⟩,(R (R Z4358 u91 91) u124 124)⟩,⟨⟨(R u4 Z973 4),(R (R Z5868 u126 126) u127 127),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u103 Z2057 103),Z6941,(R u103 Z2057 103),(R u103 Z2057 103)⟩,⟨(R Z3078 u64 64),(R (R Z7764 u46 46) u94 94),(R Z3078 u64 64),(R Z3078 u64 64)⟩,(R (R Z4731 u126 126) u127 127)⟩⟩,⟨⟨⟨(R u65 Z219 65),(R (R Z5292 u87 87) u112 112),(R u65 Z219 65),(R u65 Z219 65)⟩,⟨Z1316,Z6370,Z1316,Z1316⟩,⟨Z2347,Z7173,Z2347,Z2347⟩,Z3675⟩,⟨⟨(R (R Z544 u79 79) u91 91),(R (R Z5498 u91 91) u127 127),(R (R Z544 u79 79) u91 91),(R (R Z544 u79 79) u91 91)⟩,⟨(R u96 Z1637 96),Z6702,(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨Z2668,Z7323,Z2668,Z2668⟩,Z3881⟩,⟨⟨(R u15 Z717 15),(R (R (R Z5771 u106 106) u112 112) u124 124),(R u15 Z717 15),(R u15 Z717 15)⟩,⟨(R u117 (R u103 Z1909 103) 117),Z6853,(R u117 (R u103 Z1909 103) 117),(R u117 (R u103 Z1909 103) 117)⟩,⟨(R u57 Z2929 57),Z7567,(R u57 Z2929 57),(R u57 Z2929 57)⟩,(R Z4512 u127 127)⟩,⟨⟨(R u68 Z1012 68),(R Z6014 u46 46),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R Z2157 u46 46),(R Z6992 u94 94),(R Z2157 u46 46),(R Z2157 u46 46)⟩,Z3237,(R (R Z5099 u91 91) u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R Z5114 u127 127),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u53 Z1027 53),Z6054,(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z2189,Z7004,Z2189,Z2189⟩,Z3337⟩,⟨⟨Z251,(R (R Z5300 u87 87) u124 124),Z251,Z251⟩,⟨(R Z1336 u94 94),Z6402,(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨(R (R (R Z2399 u78 78) u106 106) u126 126),Z7180,(R (R (R Z2399 u78 78) u106 106) u126 126),(R (R (R Z2399 u78 78) u106 106) u126 126)⟩,Z3707⟩,⟨⟨(R u4 Z554 4),(R Z5525 u112 112),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R u96 Z1649 96),Z6718,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R Z2689 u56 56),(R Z7349 u46 46),(R Z2689 u56 56),(R Z2689 u56 56)⟩,Z3886⟩,⟨⟨(R u15 Z722 15),(R (R Z5778 u106 106) u127 127),(R u15 Z722 15),(R u15 Z722 15)⟩,⟨Z1924,(R Z6874 u46 46),Z1924,Z1924⟩,⟨(R u121 Z2934 121),(R Z7578 u94 94),(R u121 Z2934 121),(R u121 Z2934 121)⟩,(R (R Z4578 u106 106) u124 124)⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R (R Z5177 u112 112) u127 127),(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨Z1100,Z6150,Z1100,Z1100⟩,⟨Z2226,Z7056,Z2226,Z2226⟩,Z3427⟩,⟨⟨(R u4 Z341 4),(R Z5339 u127 127),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1403,Z6501,Z1403,Z1403⟩,⟨Z2461,Z7204,Z2461,Z2461⟩,Z3739⟩,⟨⟨(R u68 Z590 68),(R Z5566 u112 112),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1744,Z6745,Z1744,Z1744⟩,⟨(R u53 Z2736 53),(R Z7419 u46 46),(R u53 Z2736 53),(R u53 Z2736 53)⟩,(R Z4198 u87 87)⟩,⟨⟨Z864,(R Z5810 u127 127),Z864,Z864⟩,⟨Z1966,Z6908,Z1966,Z1966⟩,⟨(R u57 Z2950 57),(R Z7649 u94 94),(R u57 Z2950 57),(R u57 Z2950 57)⟩,(R Z4653 u112 112)⟩⟩,⟨⟨⟨(R u4 Z157 4),(R (R Z5213 u87 87) u91 91),(R u4 Z157 4),(R u4 Z157 4)⟩,⟨Z1146,(R Z6254 u94 94),Z1146,Z1146⟩,⟨Z2259,(R Z7085 u94 94),Z2259,Z2259⟩,Z3547⟩,⟨⟨Z387,(R (R Z5402 u112 112) u127 127),Z387,Z387⟩,⟨Z1490,Z6570,Z1490,Z1490⟩,⟨Z2576,(R Z7248 u94 94),Z2576,Z2576⟩,Z3793⟩,⟨⟨(R Z650 u78 78),(R Z5666 u106 106),(R Z650 u78 78),(R Z650 u78 78)⟩,⟨(R u4 Z1822 4),(R Z6783 u94 94),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u53 Z2763 53),(R Z7451 u94 94),(R u53 Z2763 53),(R u53 Z2763 53)⟩,(R Z4302 u124 124)⟩,⟨⟨Z917,(R (R Z5842 u112 112) u127 127),Z917,Z917⟩,⟨(R u103 Z2021 103),Z6926,(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨(R u57 Z3012 57),(R Z7738 u94 94),(R u57 Z3012 57),(R u57 Z3012 57)⟩,(R Z4697 u124 124)⟩⟩,⟨⟨⟨(R u68 Z173 68),(R (R Z5268 u87 87) u106 106),(R u68 Z173 68),(R u68 Z173 68)⟩,⟨(R u121 Z1268 121),Z6326,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2322,(R Z7132 u94 94),Z2322,Z2322⟩,Z3620⟩,⟨⟨Z464,(R (R (R Z5471 u91 91) u106 106) u126 126),Z464,Z464⟩,⟨Z1564,Z6654,Z1564,Z1564⟩,⟨Z2635,Z7296,Z2635,Z2635⟩,Z3863⟩,⟨⟨(R u15 Z706 15),(R (R Z5754 u106 106) u112 112),(R u15 Z706 15),(R u15 Z706 15)⟩,⟨(R u68 Z1860 68),Z6826,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u128 (R u120 Z2902 120) 128),(R Z7484 u46 46),(R u128 (R u120 Z2902 120) 128),(R u128 (R u120 Z2902 120) 128)⟩,Z4398⟩,⟨⟨(R u4 Z984 4),Z5966,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z2083,(R Z6949 u94 94),Z2083,Z2083⟩,⟨(R u121 (R u117 Z3148 117) 121),Z7803,(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩,(R (R Z5072 u87 87) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z5150 u106 106) u112 112),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u117 Z1058 117),(R Z6086 u46 46),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z2207,Z7024,Z2207,Z2207⟩,Z3353⟩,⟨⟨(R Z276 u78 78),(R (R (R Z5310 u87 87) u124 124) u126 126),(R Z276 u78 78),(R Z276 u78 78)⟩,⟨(R Z1340 u94 94),(R Z6434 u46 46),(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨Z2404,(R Z7184 u46 46),Z2404,Z2404⟩,Z3713⟩,⟨⟨(R u4 Z561 4),(R Z5545 u106 106),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R u96 (R Z1653 u94 94) 96),Z6725,(R u96 (R Z1653 u94 94) 96),(R u96 (R Z1653 u94 94) 96)⟩,⟨(R u120 Z2705 120),(R (R Z7358 u46 46) u94 94),(R u120 Z2705 120),(R u120 Z2705 120)⟩,Z4142⟩,⟨⟨(R u15 Z728 15),(R (R (R Z5787 u106 106) u124 124) u127 127),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R Z1945 u46 46),Z6885,(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u121 Z2938 121),(R (R Z7593 u46 46) u94 94),(R u121 Z2938 121),(R u121 Z2938 121)⟩,(R (R Z4587 u106 106) u127 127)⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R Z5186 u127 127),(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨Z1114,Z6174,Z1114,Z1114⟩,⟨Z2234,(R Z7064 u46 46),Z2234,Z2234⟩,Z3465⟩,⟨⟨(R u4 Z351 4),(R (R Z5375 u106 106) u112 112),(R u4 Z351 4),(R u4 Z351 4)⟩,⟨(R u96 Z1431 96),Z6522,(R u96 Z1431 96),(R u96 Z1431 96)⟩,⟨(R (R Z2477 u46 46) u64 64),(R Z7217 u94 94),(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,Z3759⟩,⟨⟨(R u15 (R u14 Z603 14) 15),(R (R Z5571 u112 112) u127 127),(R u15 (R u14 Z603 14) 15),(R u15 (R u14 Z603 14) 15)⟩,⟨(R Z1763 u106 106),(R Z6754 u94 94),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u117 Z2747 117),(R Z7430 u46 46),(R u117 Z2747 117),(R u117 Z2747 117)⟩,(R (R Z4228 u87 87) u112 112)⟩,⟨⟨Z888,(R Z5817 u112 112),Z888,Z888⟩,⟨Z1972,Z6912,Z1972,Z1972⟩,⟨(R u57 Z2954 57),(R Z7674 u46 46),(R u57 Z2954 57),(R u57 Z2954 57)⟩,(R (R Z4663 u112 112) u124 124)⟩⟩,⟨⟨⟨(R u68 Z161 68),(R (R (R Z5221 u87 87) u91 91) u127 127),(R u68 Z161 68),(R u68 Z161 68)⟩,⟨(R Z1203 u32 32),Z6274,(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨(R (R (R Z2289 u106 106) u112 112) u124 124),Z7096,(R (R (R Z2289 u106 106) u112 112) u124 124),(R (R (R Z2289 u106 106) u112 112) u124 124)⟩,Z3575⟩,⟨⟨(R u65 Z418 65),(R (R Z5417 u126 126) u127 127),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R Z1498 u94 94),Z6589,(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨Z2599,Z7259,Z2599,Z2599⟩,Z3823⟩,⟨⟨(R u14 Z655 14),(R (R Z5671 u106 106) u127 127),(R u14 Z655 14),(R u14 Z655 14)⟩,⟨(R u4 Z1831 4),(R Z6789 u46 46),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u117 Z2785 117),Z7458,(R u117 Z2785 117),(R u117 Z2785 117)⟩,(R Z4310 u127 127)⟩,⟨⟨Z942,(R (R (R Z5850 u112 112) u124 124) u126 126),Z942,Z942⟩,⟨(R (R u103 Z2028 103) u119 119),Z6933,(R (R u103 Z2028 103) u119 119),(R (R u103 Z2028 103) u119 119)⟩,⟨(R (R (R Z3050 u91 91) u124 124) u127 127),(R Z7754 u94 94),(R (R (R Z3050 u91 91) u124 124) u127 127),(R (R (R Z3050 u91 91) u124 124) u127 127)⟩,(R Z4706 u127 127)⟩⟩,⟨⟨⟨(R u65 Z206 65),(R (R (R Z5275 u87 87) u106 106) u126 126),(R u65 Z206 65),(R u65 Z206 65)⟩,⟨(R u121 Z1280 121),Z6338,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2330,(R Z7141 u46 46),Z2330,Z2330⟩,Z3641⟩,⟨⟨(R (R Z491 u78 78) u106 106),(R (R Z5481 u91 91) u112 112),(R (R Z491 u78 78) u106 106),(R (R Z491 u78 78) u106 106)⟩,⟨Z1568,Z6666,Z1568,Z1568⟩,⟨Z2649,Z7301,Z2649,Z2649⟩,Z3874⟩,⟨⟨(R u15 Z710 15),(R (R Z5759 u106 106) u126 126),(R u15 Z710 15),(R u15 Z710 15)⟩,⟨Z1865,(R Z6839 u94 94),Z1865,Z1865⟩,⟨(R u120 (R Z2908 u119 119) 120),Z7503,(R u120 (R Z2908 u119 119) 120),(R u120 (R Z2908 u119 119) 120)⟩,(R Z4418 u127 127)⟩,⟨⟨(R u4 Z990 4),Z5982,(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u121 Z2121 121),(R Z6972 u94 94),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R (R Z3181 u46 46) u64 64),(R Z7833 u46 46),(R (R Z3181 u46 46) u64 64),(R (R Z3181 u46 46) u64 64)⟩,(R Z5081 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z5158 u112 112),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z1070 u87 87),Z6110,(R Z1070 u87 87),(R Z1070 u87 87)⟩,⟨Z2215,Z7034,Z2215,Z2215⟩,Z3373⟩,⟨⟨Z281,(R (R Z5317 u91 91) u106 106),Z281,Z281⟩,⟨Z1349,(R Z6456 u94 94),Z1349,Z1349⟩,⟨(R u15 Z2411 15),(R Z7192 u94 94),(R u15 Z2411 15),(R u15 Z2411 15)⟩,Z3725⟩,⟨⟨(R u68 Z574 68),(R (R Z5550 u106 106) u127 127),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1706,Z6733,Z1706,Z1706⟩,⟨(R u53 Z2724 53),Z7365,(R u53 Z2724 53),(R u53 Z2724 53)⟩,Z4166⟩,⟨⟨(R (R (R Z806 u78 78) u79 79) u112 112),(R Z5796 u112 112),(R (R (R Z806 u78 78) u79 79) u112 112),(R (R (R Z806 u78 78) u79 79) u112 112)⟩,⟨Z1951,Z6892,Z1951,Z1951⟩,⟨(R u121 Z2942 121),(R Z7639 u46 46),(R u121 Z2942 121),(R u121 Z2942 121)⟩,Z4602⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R (R Z5193 u87 87) u91 91),(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨(R Z1124 u94 94),Z6206,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z2239,(R Z7072 u94 94),Z2239,Z2239⟩,Z3505⟩,⟨⟨(R u68 Z365 68),(R Z5387 u124 124),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1453,(R Z6542 u94 94),Z1453,Z1453⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z7228 u94 94),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,Z3775⟩,⟨⟨(R u15 Z614 15),(R Z5578 u124 124),(R u15 Z614 15),(R u15 Z614 15)⟩,⟨Z1789,Z6764,Z1789,Z1789⟩,⟨(R u117 Z2751 117),(R Z7440 u46 46),(R u117 Z2751 117),(R u117 Z2751 117)⟩,(R (R Z4246 u87 87) u126 126)⟩,⟨⟨Z903,(R Z5825 u124 124),Z903,Z903⟩,⟨Z1976,Z6917,Z1976,Z1976⟩,⟨(R (R (R Z2998 u106 106) u124 124) u126 126),(R Z7691 u94 94),(R (R (R Z2998 u106 106) u124 124) u126 126),(R (R (R Z2998 u106 106) u124 124) u126 126)⟩,(R (R Z4670 u112 112) u127 127)⟩⟩,⟨⟨⟨(R u68 Z165 68),(R (R Z5228 u87 87) u112 112),(R u68 Z165 68),(R u68 Z165 68)⟩,⟨(R u96 Z1222 96),Z6294,(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨(R (R Z2293 u112 112) u124 124),Z7109,(R (R Z2293 u112 112) u124 124),(R (R Z2293 u112 112) u124 124)⟩,Z3586⟩,⟨⟨(R u65 Z427 65),(R Z5425 u91 91),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u14 Z1508 14),Z6610,(R u14 Z1508 14),(R u14 Z1508 14)⟩,⟨Z2606,Z7269,Z2606,Z2606⟩,Z3837⟩,⟨⟨(R u14 Z663 14),(R Z5687 u112 112),(R u14 Z663 14),(R u14 Z663 14)⟩,⟨(R u4 Z1837 4),Z6797,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u53 Z2819 53),Z7469,(R u53 Z2819 53),(R u53 Z2819 53)⟩,(R (R Z4330 u91 91) u106 106)⟩,⟨⟨(R (R Z968 u87 87) u91 91),(R (R Z5860 u124 124) u126 126),(R (R Z968 u87 87) u91 91),(R (R Z968 u87 87) u91 91)⟩,⟨(R Z2052 u39 39),Z6937,(R Z2052 u39 39),(R Z2052 u39 39)⟩,⟨(R Z3074 u64 64),(R (R Z7759 u46 46) u94 94),(R Z3074 u64 64),(R Z3074 u64 64)⟩,(R (R Z4726 u124 124) u127 127)⟩⟩,⟨⟨⟨(R u65 Z213 65),(R (R Z5283 u87 87) u126 126),(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1302,Z6354,Z1302,Z1302⟩,⟨Z2344,(R Z7163 u46 46),Z2344,Z2344⟩,Z3651⟩,⟨⟨Z517,(R (R (R Z5492 u91 91) u112 112) u126 126),Z517,Z517⟩,⟨(R u15 Z1572 15),(R Z6690 u46 46),(R u15 Z1572 15),(R u15 Z1572 15)⟩,⟨Z2663,(R Z7310 u94 94),Z2663,Z2663⟩,Z3878⟩,⟨⟨(R u15 Z714 15),(R (R Z5767 u106 106) u127 127),(R u15 Z714 15),(R u15 Z714 15)⟩,⟨(R u117 Z1903 117),(R Z6845 u94 94),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u57 Z2921 57),(R Z7518 u46 46),(R u57 Z2921 57),(R u57 Z2921 57)⟩,Z4493⟩,⟨⟨(R u68 Z1006 68),Z6002,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u121 Z2128 121),Z6979,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R Z3233 u64 64),(R Z7843 u46 46),(R Z3233 u64 64),(R Z3233 u64 64)⟩,(R Z5088 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z5172 u112 112),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1090,(R Z6130 u94 94),Z1090,Z1090⟩,⟨Z2222,Z7044,Z2222,Z2222⟩,Z3413⟩,⟨⟨Z334,Z5332,Z334,Z334⟩,⟨Z1363,Z6474,Z1363,Z1363⟩,⟨(R u15 Z2420 15),Z7197,(R u15 Z2420 15),(R u15 Z2420 15)⟩,Z3733⟩,⟨⟨(R u68 Z583 68),(R Z5557 u126 126),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨Z1729,Z6737,Z1729,Z1729⟩,⟨(R u53 Z2729 53),(R Z7392 u46 46),(R u53 Z2729 53),(R u53 Z2729 53)⟩,(R Z4182 u126 126)⟩,⟨⟨(R u65 Z845 65),(R (R Z5801 u112 112) u127 127),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1961,Z6904,Z1961,Z1961⟩,⟨Z2946,(R Z7645 u94 94),Z2946,Z2946⟩,(R Z4624 u112 112)⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R (R Z5206 u87 87) u126 126),(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R Z1128 u94 94),Z6224,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z2243,(R Z7078 u46 46),Z2243,Z2243⟩,Z3531⟩,⟨⟨(R u68 Z372 68),(R Z5397 u112 112),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1472,(R (R Z6556 u46 46) u94 94),Z1472,Z1472⟩,⟨(R u121 (R u117 Z2544 117) 121),Z7239,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3784⟩,⟨⟨(R (R Z646 u78 78) u79 79),(R (R Z5585 u124 124) u127 127),(R (R Z646 u78 78) u79 79),(R (R Z646 u78 78) u79 79)⟩,⟨Z1805,(R Z6775 u46 46),Z1805,Z1805⟩,⟨(R u53 Z2759 53),(R Z7447 u94 94),(R u53 Z2759 53),(R u53 Z2759 53)⟩,(R Z4274 u106 106)⟩,⟨⟨Z913,(R (R Z5836 u124 124) u127 127),Z913,Z913⟩,⟨(R u103 Z2010 103),(R Z6922 u94 94),(R u103 Z2010 103),(R u103 Z2010 103)⟩,⟨(R u57 Z3002 57),Z7702,(R u57 Z3002 57),(R u57 Z3002 57)⟩,(R Z4686 u126 126)⟩⟩,⟨⟨⟨(R u68 Z169 68),(R (R Z5234 u87 87) u127 127),(R u68 Z169 68),(R u68 Z169 68)⟩,⟨(R u57 Z1239 57),(R Z6310 u94 94),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R Z2318 u46 46),(R Z7124 u46 46),(R Z2318 u46 46),(R Z2318 u46 46)⟩,Z3594⟩,⟨⟨Z440,(R (R Z5447 u91 91) u112 112),Z440,Z440⟩,⟨Z1518,Z6634,Z1518,Z1518⟩,⟨Z2610,Z7284,Z2610,Z2610⟩,Z3859⟩,⟨⟨(R (R u14 Z675 14) u46 46),(R Z5701 u127 127),(R (R u14 Z675 14) u46 46),(R (R u14 Z675 14) u46 46)⟩,⟨(R u68 Z1853 68),(R Z6819 u94 94),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u120 Z2898 120),Z7476,(R u120 Z2898 120),(R u120 Z2898 120)⟩,(R (R Z4362 u91 91) u126 126)⟩,⟨⟨(R u4 Z976 4),(R (R (R Z5872 u124 124) u126 126) u127 127),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u120 (R u103 Z2059 103) 120),(R Z6942 u46 46),(R u120 (R u103 Z2059 103) 120),(R u120 (R u103 Z2059 103) 120)⟩,⟨(R u57 (R u53 Z3110 53) 57),Z7782,(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩,(R Z5059 u87 87)⟩⟩,⟨⟨⟨Z228,(R (R Z5293 u87 87) u112 112),Z228,Z228⟩,⟨Z1322,Z6382,Z1322,Z1322⟩,⟨(R (R (R Z2395 u106 106) u112 112) u126 126),Z7176,(R (R (R Z2395 u106 106) u112 112) u126 126),(R (R (R Z2395 u106 106) u112 112) u126 126)⟩,Z3690⟩,⟨⟨(R (R Z545 u79 79) u91 91),(R (R Z5500 u91 91) u124 124),(R (R Z545 u79 79) u91 91),(R (R Z545 u79 79) u91 91)⟩,⟨(R u96 Z1638 96),Z6713,(R u96 Z1638 96),(R u96 Z1638 96)⟩,⟨Z2674,(R Z7333 u94 94),Z2674,Z2674⟩,Z3882⟩,⟨⟨(R u15 Z718 15),(R (R (R Z5772 u106 106) u112 112) u126 126),(R u15 Z718 15),(R u15 Z718 15)⟩,⟨(R u117 (R u103 Z1911 103) 117),Z6858,(R u117 (R u103 Z1911 103) 117),(R u117 (R u103 Z1911 103) 117)⟩,⟨(R u121 Z2930 121),(R Z7568 u94 94),(R u121 Z2930 121),(R u121 Z2930 121)⟩,(R (R Z4561 u106 106) u112 112)⟩,⟨⟨(R u68 Z1013 68),Z6018,(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R Z2159 u46 46),(R Z6995 u94 94),(R Z2159 u46 46),(R Z2159 u46 46)⟩,Z3317,(R (R Z5100 u91 91) u126 126)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),(R Z5131 u112 112),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u53 Z1032 53),Z6070,(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z2194,(R Z7005 u46 46),Z2194,Z2194⟩,Z3341⟩,⟨⟨Z264,(R (R Z5301 u87 87) u126 126),Z264,Z264⟩,⟨(R Z1337 u94 94),Z6406,(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨(R (R (R (R Z2400 u78 78) u106 106) u112 112) u126 126),Z7181,(R (R (R (R Z2400 u78 78) u106 106) u112 112) u126 126),(R (R (R (R Z2400 u78 78) u106 106) u112 112) u126 126)⟩,Z3708⟩,⟨⟨(R u4 Z555 4),(R Z5531 u127 127),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R u128 (R u96 Z1650 96) 128),Z6719,(R u128 (R u96 Z1650 96) 128),(R u128 (R u96 Z1650 96) 128)⟩,⟨(R Z2691 u56 56),(R Z7353 u94 94),(R Z2691 u56 56),(R Z2691 u56 56)⟩,(R Z4122 u87 87)⟩,⟨⟨(R u15 Z723 15),(R (R Z5781 u106 106) u126 126),(R u15 Z723 15),(R u15 Z723 15)⟩,⟨Z1925,(R Z6878 u46 46),Z1925,Z1925⟩,⟨(R u121 Z2935 121),(R Z7584 u46 46),(R u121 Z2935 121),(R u121 Z2935 121)⟩,(R (R Z4582 u106 106) u126 126)⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R Z5180 u124 124),(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨Z1101,(R Z6154 u46 46),Z1101,Z1101⟩,⟨Z2228,Z7057,Z2228,Z2228⟩,Z3452⟩,⟨⟨(R u4 Z345 4),(R Z5356 u112 112),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨Z1404,Z6502,Z1404,Z1404⟩,⟨Z2463,(R Z7205 u94 94),Z2463,Z2463⟩,Z3741⟩,⟨⟨(R u68 Z592 68),(R Z5567 u112 112),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R Z1760 u106 106),Z6746,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u117 Z2738 117),Z7420,(R u117 Z2738 117),(R u117 Z2738 117)⟩,(R Z4206 u87 87)⟩,⟨⟨Z871,(R (R Z5814 u124 124) u126 126),Z871,Z871⟩,⟨Z1968,Z6909,Z1968,Z1968⟩,⟨(R u57 Z2951 57),(R Z7650 u94 94),(R u57 Z2951 57),(R u57 Z2951 57)⟩,(R Z4656 u112 112)⟩⟩,⟨⟨⟨(R u4 Z158 4),(R (R (R Z5215 u87 87) u91 91) u112 112),(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z1151,Z6262,Z1151,Z1151⟩,⟨Z2264,Z7086,Z2264,Z2264⟩,Z3550⟩,⟨⟨(R u1 Z389 1),(R Z5405 u124 124),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R Z1495 u94 94),Z6581,(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨Z2581,(R (R Z7253 u46 46) u94 94),Z2581,Z2581⟩,Z3799⟩,⟨⟨(R Z651 u79 79),(R Z5667 u106 106),(R Z651 u79 79),(R Z651 u79 79)⟩,⟨(R u4 Z1825 4),Z6784,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u120 (R u117 Z2780 117) 120),Z7455,(R u120 (R u117 Z2780 117) 120),(R u120 (R u117 Z2780 117) 120)⟩,(R Z4303 u124 124)⟩,⟨⟨Z935,(R (R Z5844 u112 112) u124 124),Z935,Z935⟩,⟨(R (R u103 Z2024 103) u119 119),Z6927,(R (R u103 Z2024 103) u119 119),(R (R u103 Z2024 103) u119 119)⟩,⟨(R u57 Z3014 57),(R Z7739 u94 94),(R u57 Z3014 57),(R u57 Z3014 57)⟩,(R Z4701 u126 126)⟩⟩,⟨⟨⟨(R u68 Z174 68),(R (R (R Z5270 u87 87) u106 106) u112 112),(R u68 Z174 68),(R u68 Z174 68)⟩,⟨(R u121 Z1270 121),Z6330,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2323,(R (R Z7133 u46 46) u94 94),Z2323,Z2323⟩,Z3632⟩,⟨⟨Z469,(R (R (R Z5472 u91 91) u106 106) u127 127),Z469,Z469⟩,⟨(R u15 Z1565 15),(R Z6658 u46 46),(R u15 Z1565 15),(R u15 Z1565 15)⟩,⟨Z2639,(R Z7297 u94 94),Z2639,Z2639⟩,Z3866⟩,⟨⟨(R u15 Z707 15),(R Z5755 u106 106),(R u15 Z707 15),(R u15 Z707 15)⟩,⟨(R u68 Z1862 68),(R Z6829 u94 94),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u128 (R u120 Z2903 120) 128),Z7486,(R u128 (R u120 Z2903 120) 128),(R u128 (R u120 Z2903 120) 128)⟩,Z4399⟩,⟨⟨(R u4 Z986 4),Z5970,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u57 Z2086 57),Z6962,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u121 (R u117 Z3149 117) 121),Z7806,(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩,Z5074⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z5151 u106 106),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u117 Z1059 117),(R Z6088 u46 46),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨Z2210,(R Z7027 u46 46),Z2210,Z2210⟩,Z3355⟩,⟨⟨Z277,(R (R (R Z5311 u87 87) u124 124) u127 127),Z277,Z277⟩,⟨Z1342,Z6442,Z1342,Z1342⟩,⟨(R u15 Z2405 15),Z7185,(R u15 Z2405 15),(R u15 Z2405 15)⟩,Z3716⟩,⟨⟨(R u4 Z563 4),(R Z5546 u106 106),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R u1 Z1663 1),(R Z6727 u46 46),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R Z2716 u124 124),(R Z7359 u94 94),(R Z2716 u124 124),(R Z2716 u124 124)⟩,Z4143⟩,⟨⟨(R u15 Z729 15),(R (R (R Z5788 u106 106) u126 126) u127 127),(R u15 Z729 15),(R u15 Z729 15)⟩,⟨(R Z1948 u46 46),Z6886,(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R u121 Z2939 121),(R Z7601 u46 46),(R u121 Z2939 121),(R u121 Z2939 121)⟩,(R Z4596 u112 112)⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R (R Z5190 u124 124) u126 126),(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨Z1118,Z6182,Z1118,Z1118⟩,⟨Z2236,Z7065,Z2236,Z2236⟩,Z3489⟩,⟨⟨(R u4 Z352 4),(R (R Z5379 u106 106) u124 124),(R u4 Z352 4),(R u4 Z352 4)⟩,⟨(R u96 Z1432 96),Z6526,(R u96 Z1432 96),(R u96 Z1432 96)⟩,⟨(R (R Z2478 u46 46) u64 64),Z7218,(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,Z3760⟩,⟨⟨(R u14 Z607 14),Z5572,(R u14 Z607 14),(R u14 Z607 14)⟩,⟨Z1765,Z6755,Z1765,Z1765⟩,⟨(R u117 Z2748 117),Z7431,(R u117 Z2748 117),(R u117 Z2748 117)⟩,(R Z4230 u87 87)⟩,⟨⟨Z895,(R (R Z5820 u112 112) u124 124),Z895,Z895⟩,⟨Z1973,(R Z6913 u46 46),Z1973,Z1973⟩,⟨(R u57 Z2955 57),(R Z7678 u46 46),(R u57 Z2955 57),(R u57 Z2955 57)⟩,(R (R Z4664 u112 112) u124 124)⟩⟩,⟨⟨⟨(R u68 Z162 68),(R (R Z5225 u87 87) u106 106),(R u68 Z162 68),(R u68 Z162 68)⟩,⟨(R Z1205 u56 56),(R Z6278 u46 46),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨(R (R Z2290 u106 106) u112 112),Z7098,(R (R Z2290 u106 106) u112 112),(R (R Z2290 u106 106) u112 112)⟩,Z3577⟩,⟨⟨(R u65 Z421 65),(R (R Z5421 u91 91) u106 106),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1499,Z6590,Z1499,Z1499⟩,⟨Z2600,Z7260,Z2600,Z2600⟩,Z3830⟩,⟨⟨(R u14 Z657 14),(R Z5677 u124 124),(R u14 Z657 14),(R u14 Z657 14)⟩,⟨(R u4 Z1833 4),Z6790,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u117 Z2786 117),Z7462,(R u117 Z2786 117),(R u117 Z2786 117)⟩,(R Z4311 u127 127)⟩,⟨⟨(R (R Z964 u87 87) u91 91),(R (R (R Z5851 u112 112) u124 124) u127 127),(R (R Z964 u87 87) u91 91),(R (R Z964 u87 87) u91 91)⟩,⟨(R (R u103 Z2029 103) u119 119),Z6934,(R (R u103 Z2029 103) u119 119),(R (R u103 Z2029 103) u119 119)⟩,⟨Z3068,(R (R Z7755 u46 46) u94 94),Z3068,Z3068⟩,(R (R Z4721 u124 124) u126 126)⟩⟩,⟨⟨⟨(R u65 Z207 65),(R (R (R Z5276 u87 87) u106 106) u127 127),(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1288,Z6340,Z1288,Z1288⟩,⟨Z2334,Z7142,Z2334,Z2334⟩,Z3642⟩,⟨⟨(R (R Z492 u78 78) u106 106),(R (R Z5488 u91 91) u112 112),(R (R Z492 u78 78) u106 106),(R (R Z492 u78 78) u106 106)⟩,⟨(R u15 Z1569 15),(R Z6674 u46 46),(R u15 Z1569 15),(R u15 Z1569 15)⟩,⟨(R Z2660 u119 119),Z7302,(R Z2660 u119 119),(R Z2660 u119 119)⟩,Z3875⟩,⟨⟨(R u15 Z711 15),(R (R Z5760 u106 106) u127 127),(R u15 Z711 15),(R u15 Z711 15)⟩,⟨Z1871,(R Z6842 u94 94),Z1871,Z1871⟩,⟨(R u57 Z2914 57),(R Z7508 u46 46),(R u57 Z2914 57),(R u57 Z2914 57)⟩,(R Z4474 u106 106)⟩,⟨⟨(R u68 Z999 68),Z5986,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u121 Z2123 121),Z6973,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R (R Z3182 u46 46) u64 64),Z7835,(R (R Z3182 u46 46) u64 64),(R (R Z3182 u46 46) u64 64)⟩,(R Z5085 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z5162 u124 124),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1076,Z6114,Z1076,Z1076⟩,⟨Z2216,Z7038,Z2216,Z2216⟩,Z3375⟩,⟨⟨(R u15 Z289 15),(R (R Z5320 u91 91) u112 112),(R u15 Z289 15),(R u15 Z289 15)⟩,⟨Z1352,Z6462,Z1352,Z1352⟩,⟨Z2413,Z7193,Z2413,Z2413⟩,Z3726⟩,⟨⟨(R u68 Z577 68),Z5551,(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1712,Z6734,Z1712,Z1712⟩,⟨(R u53 Z2725 53),(R Z7366 u46 46),(R u53 Z2725 53),(R u53 Z2725 53)⟩,Z4167⟩,⟨⟨(R u1 Z814 1),(R Z5797 u112 112),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1954,Z6898,Z1954,Z1954⟩,⟨(R u121 Z2943 121),Z7641,(R u121 Z2943 121),(R u121 Z2943 121)⟩,Z4604⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R Z5194 u87 87),(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1125,Z6214,Z1125,Z1125⟩,⟨Z2240,Z7073,Z2240,Z2240⟩,Z3506⟩,⟨⟨(R u68 Z366 68),(R Z5388 u126 126),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1469,(R Z6549 u94 94),Z1469,Z1469⟩,⟨(R u57 (R u53 Z2524 53) 57),Z7229,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,Z3778⟩,⟨⟨(R u15 Z615 15),(R Z5579 u126 126),(R u15 Z615 15),(R u15 Z615 15)⟩,⟨(R Z1790 u39 39),Z6768,(R Z1790 u39 39),(R Z1790 u39 39)⟩,⟨(R (R u117 Z2752 117) u119 119),Z7441,(R (R u117 Z2752 117) u119 119),(R (R u117 Z2752 117) u119 119)⟩,(R (R Z4250 u87 87) u127 127)⟩,⟨⟨Z905,(R Z5827 u127 127),Z905,Z905⟩,⟨(R u103 Z2004 103),Z6919,(R u103 Z2004 103),(R u103 Z2004 103)⟩,⟨Z2999,(R (R Z7693 u46 46) u94 94),Z2999,Z2999⟩,(R (R Z4672 u112 112) u127 127)⟩⟩,⟨⟨⟨(R u68 Z166 68),(R Z5229 u87 87),(R u68 Z166 68),(R u68 Z166 68)⟩,⟨(R u120 (R u96 Z1223 96) 120),Z6298,(R u120 (R u96 Z1223 96) 120),(R u120 (R u96 Z1223 96) 120)⟩,⟨(R (R (R Z2294 u106 106) u112 112) u124 124),(R Z7118 u94 94),(R (R (R Z2294 u106 106) u112 112) u124 124),(R (R (R Z2294 u106 106) u112 112) u124 124)⟩,Z3589⟩,⟨⟨(R u65 Z428 65),(R (R Z5428 u91 91) u124 124),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1509,(R Z6614 u46 46),Z1509,Z1509⟩,⟨Z2607,Z7275,Z2607,Z2607⟩,Z3840⟩,⟨⟨(R u14 Z664 14),(R (R Z5690 u112 112) u124 124),(R u14 Z664 14),(R u14 Z664 14)⟩,⟨(R u4 Z1838 4),(R Z6808 u94 94),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u53 Z2821 53),(R Z7470 u46 46),(R u53 Z2821 53),(R u53 Z2821 53)⟩,(R Z4346 u91 91)⟩,⟨⟨(R (R Z969 u87 87) u91 91),(R (R Z5861 u124 124) u127 127),(R (R Z969 u87 87) u91 91),(R (R Z969 u87 87) u91 91)⟩,⟨(R (R Z2053 u39 39) u56 56),Z6938,(R (R Z2053 u39 39) u56 56),(R (R Z2053 u39 39) u56 56)⟩,⟨(R Z3075 u64 64),(R Z7760 u94 94),(R Z3075 u64 64),(R Z3075 u64 64)⟩,(R (R Z4729 u126 126) u127 127)⟩⟩,⟨⟨⟨(R u65 Z214 65),(R (R Z5285 u87 87) u112 112),(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1305,Z6358,Z1305,Z1305⟩,⟨Z2345,Z7164,Z2345,Z2345⟩,Z3671⟩,⟨⟨(R (R Z540 u79 79) u91 91),(R (R (R Z5493 u91 91) u112 112) u127 127),(R (R Z540 u79 79) u91 91),(R (R Z540 u79 79) u91 91)⟩,⟨(R u15 Z1573 15),(R Z6692 u46 46),(R u15 Z1573 15),(R u15 Z1573 15)⟩,⟨(R Z2665 u119 119),Z7321,(R Z2665 u119 119),(R Z2665 u119 119)⟩,Z3879⟩,⟨⟨(R u15 Z715 15),(R (R Z5768 u106 106) u112 112),(R u15 Z715 15),(R u15 Z715 15)⟩,⟨(R u117 Z1905 117),(R Z6846 u94 94),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u57 Z2922 57),(R Z7522 u94 94),(R u57 Z2922 57),(R u57 Z2922 57)⟩,(R Z4506 u126 126)⟩,⟨⟨(R u68 Z1008 68),Z6006,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z2140,Z6983,Z2140,Z2140⟩,⟨(R Z3234 u64 64),(R Z7844 u46 46),(R Z3234 u64 64),(R Z3234 u64 64)⟩,(R (R Z5092 u91 91) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R Z5173 u112 112),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1093,Z6138,Z1093,Z1093⟩,⟨Z2223,(R Z7049 u46 46),Z2223,Z2223⟩,Z3417⟩,⟨⟨(R u4 Z335 4),(R Z5333 u112 112),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1367,(R Z6478 u46 46),Z1367,Z1367⟩,⟨(R u103 Z2438 103),(R Z7198 u46 46),(R u103 Z2438 103),(R u103 Z2438 103)⟩,Z3735⟩,⟨⟨(R u68 Z586 68),(R Z5559 u112 112),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1734,(R Z6738 u94 94),Z1734,Z1734⟩,⟨(R u53 Z2731 53),(R Z7401 u94 94),(R u53 Z2731 53),(R u53 Z2731 53)⟩,(R Z4186 u127 127)⟩,⟨⟨(R u65 Z849 65),Z5802,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1963,Z6905,Z1963,Z1963⟩,⟨(R u57 Z2947 57),(R Z7646 u94 94),(R u57 Z2947 57),(R u57 Z2947 57)⟩,Z4629⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R (R Z5207 u87 87) u127 127),(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1134,Z6234,Z1134,Z1134⟩,⟨Z2245,Z7079,Z2245,Z2245⟩,Z3533⟩,⟨⟨(R u68 Z373 68),(R Z5398 u112 112),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1473,(R Z6558 u94 94),Z1473,Z1473⟩,⟨(R u121 (R u117 Z2550 117) 121),Z7243,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3786⟩,⟨⟨(R (R Z647 u78 78) u79 79),(R (R Z5586 u126 126) u127 127),(R (R Z647 u78 78) u79 79),(R (R Z647 u78 78) u79 79)⟩,⟨(R u103 Z1808 103),Z6776,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u53 Z2760 53),(R Z7448 u94 94),(R u53 Z2760 53),(R u53 Z2760 53)⟩,(R Z4288 u112 112)⟩,⟨⟨Z914,(R (R Z5837 u126 126) u127 127),Z914,Z914⟩,⟨(R u103 Z2012 103),Z6923,(R u103 Z2012 103),(R u103 Z2012 103)⟩,⟨(R u57 Z3003 57),(R Z7723 u46 46),(R u57 Z3003 57),(R u57 Z3003 57)⟩,(R Z4690 u127 127)⟩⟩,⟨⟨⟨(R u68 Z170 68),(R (R Z5251 u87 87) u112 112),(R u68 Z170 68),(R u68 Z170 68)⟩,⟨(R u57 Z1242 57),(R Z6312 u94 94),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R Z2319 u46 46),(R Z7128 u94 94),(R Z2319 u46 46),(R Z2319 u46 46)⟩,Z3595⟩,⟨⟨(R u14 Z447 14),(R (R Z5453 u91 91) u127 127),(R u14 Z447 14),(R u14 Z447 14)⟩,⟨(R u14 Z1519 14),(R Z6638 u46 46),(R u14 Z1519 14),(R u14 Z1519 14)⟩,⟨Z2611,(R Z7287 u46 46),Z2611,Z2611⟩,Z3860⟩,⟨⟨(R (R u14 Z676 14) u46 46),(R (R Z5705 u124 124) u126 126),(R (R u14 Z676 14) u46 46),(R (R u14 Z676 14) u46 46)⟩,⟨(R u68 Z1854 68),Z6820,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u128 (R u120 Z2899 120) 128),(R Z7479 u46 46),(R u128 (R u120 Z2899 120) 128),(R u128 (R u120 Z2899 120) 128)⟩,(R (R Z4363 u91 91) u126 126)⟩,⟨⟨(R u4 Z978 4),Z5954,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u120 (R u103 Z2066 103) 120),Z6943,(R u120 (R u103 Z2066 103) 120),(R u120 (R u103 Z2066 103) 120)⟩,⟨(R u57 (R u53 Z3116 53) 57),Z7784,(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩,(R (R Z5066 u87 87) u112 112)⟩⟩,⟨⟨⟨(R u14 Z242 14),(R (R (R Z5295 u87 87) u112 112) u124 124),(R u14 Z242 14),(R u14 Z242 14)⟩,⟨Z1328,(R Z6386 u46 46),Z1328,Z1328⟩,⟨(R (R (R Z2396 u78 78) u106 106) u112 112),Z7177,(R (R (R Z2396 u78 78) u106 106) u112 112),(R (R (R Z2396 u78 78) u106 106) u112 112)⟩,Z3691⟩,⟨⟨Z546,(R (R (R Z5506 u91 91) u124 124) u126 126),Z546,Z546⟩,⟨(R u128 (R u96 Z1639 96) 128),Z6714,(R u128 (R u96 Z1639 96) 128),(R u128 (R u96 Z1639 96) 128)⟩,⟨Z2675,Z7334,Z2675,Z2675⟩,Z3883⟩,⟨⟨(R u15 Z719 15),(R (R (R Z5773 u106 106) u112 112) u127 127),(R u15 Z719 15),(R u15 Z719 15)⟩,⟨(R u117 (R u103 Z1913 103) 117),Z6861,(R u117 (R u103 Z1913 103) 117),(R u117 (R u103 Z1913 103) 117)⟩,⟨(R u121 Z2931 121),(R Z7574 u46 46),(R u121 Z2931 121),(R u121 Z2931 121)⟩,(R (R Z4563 u106 106) u112 112)⟩,⟨⟨(R u68 Z1015 68),Z6022,(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z2160,(R (R Z6997 u46 46) u94 94),Z2160,Z2160⟩,Z3319,(R (R Z5101 u91 91) u127 127)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p22659 ok22659)
