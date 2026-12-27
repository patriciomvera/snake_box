import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H3_R1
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
private def s22544 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 112162266251316) (lf 286725) (lf 286725)) (node (lf 3288719401) (lf 1022420481317765168) (lf 3288719401) (lf 3288719401)) (lf 1008921229322191048) (lf 138554908508340)) (node (node (lf 1207006482449645572) (lf 819290) (lf 1207006482449645572) (lf 1207006482449645572)) (node (lf 101716906541208) (lf 1153012773601722382) (lf 101716906541208) (lf 101716906541208)) (lf 135804653068439) (lf 17249059068)) (node (node (lf 6107127819) (lf 918829988206706734) (lf 6107127819) (lf 6107127819)) (node (lf 4094107697) (lf 7010591492808599076886) (lf 4094107697) (lf 4094107697)) (lf 141302345441489) (lf 3342661)) (node (node (lf 3959808043) (lf 927853680135880780) (lf 3959808043) (lf 3959808043)) (node (lf 13893214411) (lf 8191201142220318539824) (lf 13893214411) (lf 13893214411)) (lf 7584194637) (lf 3506557))) (node (node (node (lf 1597587) (lf 737334) (lf 1597587) (lf 1597587)) (node (lf 3691405347) (lf 936852083230507068) (lf 3691405347) (lf 3691405347)) (lf 1744981) (lf 974905)) (node (node (lf 927837190347636870) (lf 17046683760) (lf 927837190347636870) (lf 927837190347636870)) (node (lf 105015911211163) (lf 1153029266276384782) (lf 105015911211163) (lf 105015911211163)) (lf 123709622493385) (lf 3244301)) (node (node (lf 778255) (lf 918833286741590068) (lf 778255) (lf 778255)) (node (lf 55531042086981) (lf 1153043560464629782) (lf 55531042086981) (lf 55531042086981)) (lf 6912794663) (lf 3424599)) (node (node (lf 103915728511147) (lf 1135020364117262414) (lf 103915728511147) (lf 103915728511147)) (node (lf 130306155323589) (lf 990895284463042616) (lf 130306155323589) (lf 130306155323589)) (lf 8523735143) (lf 1106020))) (node (node (node (lf 1237127) (lf 139650460008506) (lf 1237127) (lf 1237127)) (node (lf 101716973740197) (lf 6936768482219049484300) (lf 101716973740197) (lf 101716973740197)) (lf 134704738771093) (lf 141304224719085)) (node (node (lf 10403111059) (lf 7527109346167288709164) (lf 10403111059) (lf 10403111059)) (node (lf 139100906021045) (lf 6936768486617095995412) (lf 139100906021045) (lf 139100906021045)) (lf 139103053717709) (lf 3359023)) (node (node (lf 88255274414891845003001860) (lf 102261292744758) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 98531217821732469624815622) (lf 1153040262198132762) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 827465) (lf 3457381)) (node (node (lf 8707709974640019669132) (lf 117655261184086) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 44535523106831) (lf 1153040264211398712) (lf 44535523106831) (lf 44535523106831)) (lf 974947) (lf 112157702848519))) (node (node (node (lf 1138699) (lf 13825343566) (lf 1138699) (lf 1138699)) (node (lf 9002857885867424645268) (lf 6493929531958414721038) (lf 9002857885867424645268) (lf 9002857885867424645268)) (lf 103367511432038939215151174) (lf 14093884496544365527102)) (node (node (lf 1237015) (lf 1035922479141044268) (lf 1237015) (lf 1237015)) (node (lf 8523341871) (lf 8191048005539336503318) (lf 8523341871) (lf 8523341871)) (lf 140202833862871) (lf 3391803)) (node (node (lf 3288670247) (lf 7896134307331279798330) (lf 3288670247) (lf 3288670247)) (node (lf 5973286981) (lf 1153018272770555942) (lf 5973286981) (lf 5973286981)) (lf 109412288176133264657432618) (lf 3506547)) (node (node (lf 97318524477583) (lf 1144040757645934694) (lf 97318524477583) (lf 97318524477583)) (node (lf 8781650092566125297862) (lf 1153030369411907652) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 1728691) (lf 116559775957036)))) (node (node (node (node (lf 548871) (lf 12080332852) (lf 548871) (lf 548871)) (node (lf 11216124826914795126824) (lf 140752723509296) (lf 11216124826914795126824) (lf 11216124826914795126824)) (lf 1008921229187940496) (lf 974935)) (node (node (lf 112711552868493) (lf 17046683738) (lf 112711552868493) (lf 112711552868493)) (node (lf 32439015923739) (lf 8191147080333092323342) (lf 32439015923739) (lf 32439015923739)) (lf 9076798002144061571222) (lf 3162371)) (node (node (lf 12483518610) (lf 963865985285799982) (lf 12483518610) (lf 12483518610)) (node (lf 1441185969646010416) (lf 990893083158052886) (lf 1441185969646010416) (lf 1441185969646010416)) (lf 1153045214564909264) (lf 3342663)) (node (node (lf 11611234467) (lf 963882477960216652) (lf 11611234467) (lf 11611234467)) (node (lf 13893197963) (lf 1153025970023153712) (lf 13893197963) (lf 13893197963)) (lf 7315693613) (lf 3408255))) (node (node (node (lf 172037) (lf 917558) (lf 172037) (lf 172037)) (node (lf 12148170899) (lf 140750105632828) (lf 12148170899) (lf 12148170899)) (lf 12544308436063486623812) (lf 1040507)) (node (node (lf 11879456909) (lf 6862972516317008347180) (lf 11879456909) (lf 11879456909)) (node (lf 9224218816401005428890) (lf 1153040261392826382) (lf 9224218816401005428890) (lf 9224218816401005428890)) (lf 1008925627905638552) (lf 3227925)) (node (node (lf 6375530511) (lf 954862084565925940) (lf 6375530511) (lf 6375530511)) (node (lf 97926681115943860034904068) (lf 7231916395095520575514) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (lf 1108016365720846534) (lf 3277145)) (node (node (lf 103915728511141) (lf 963886875201421396) (lf 103915728511141) (lf 103915728511141)) (node (lf 130306155323533) (lf 990896383974686776) (lf 130306155323533) (lf 130306155323533)) (lf 7449731119) (lf 917511))) (node (node (node (lf 598057) (lf 15034056780) (lf 598057) (lf 598057)) (node (lf 99517816152213) (lf 1153018271025725452) (lf 99517816152213) (lf 99517816152213)) (lf 8117540287063797563540) (lf 141304224522429)) (node (node (lf 14161240211) (lf 837764096207568940) (lf 14161240211) (lf 14161240211)) (node (lf 138551150198964) (lf 7674674278363839266836) (lf 138551150198964) (lf 138551150198964)) (lf 1826911) (lf 3309873)) (node (node (lf 774711505958748292) (lf 113255738097718) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 118211393151171) (lf 6789194542823244169252) (lf 118211393151171) (lf 118211393151171)) (lf 909421) (lf 3457387)) (node (node (lf 34637904994343) (lf 7517012058) (lf 34637904994343) (lf 34637904994343)) (node (lf 100949364644900102929465358) (lf 7674701321951836094524) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 679987) (lf 116555749425157))) (node (node (node (lf 9597722763) (lf 14227816532) (lf 9597722763) (lf 9597722763)) (node (lf 93696104730989123407757334) (lf 7674521152677973508110) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (lf 122610110882003) (lf 141304358953151)) (node (node (lf 963853893275631750) (lf 1035922479812231212) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 69823216705583) (lf 990882088041611286) (lf 69823216705583) (lf 69823216705583)) (lf 139653010940118) (lf 3522875)) (node (node (lf 3825606697) (lf 954865383100809274) (lf 3825606697) (lf 3825606697)) (node (lf 729161) (lf 6936804530807277813808) (lf 729161) (lf 729161)) (lf 1941675) (lf 3408249)) (node (node (lf 105015105904807) (lf 846754801915494414) (lf 105015105904807) (lf 105015105904807)) (node (lf 8781650092566125265038) (lf 990910679236673616) (lf 8781650092566125265038) (lf 8781650092566125265038)) (lf 958565) (lf 11543543852)))) (node (node (node (node (lf 1138821) (lf 12080513076) (lf 1138821) (lf 1138821)) (node (lf 97318457409704) (lf 120958627897400) (lf 97318457409704) (lf 97318457409704)) (lf 6107619411) (lf 8523800631)) (node (node (lf 918828891648401540) (lf 15435874404) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 94905178124557991190806554) (lf 1153022669206519822) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (lf 5973401685) (lf 3383707)) (node (node (lf 221207) (lf 1035923579323858990) (lf 221207) (lf 221207)) (node (lf 13624713411) (lf 1153024868766679062) (lf 13624713411) (lf 13624713411)) (lf 811075) (lf 3490127)) (node (node (lf 12550791339) (lf 112157703045196) (lf 12550791339) (lf 12550791339)) (node (lf 44535388872717) (lf 1153030368069730352) (lf 44535388872717) (lf 44535388872717)) (lf 16980484301) (lf 3539327))) (node (node (node (lf 1220741) (lf 113262180548666) (lf 1220741) (lf 1220741)) (node (lf 33538661834773) (lf 17181671523) (lf 33538661834773) (lf 33538661834773)) (lf 119311307530437) (lf 2089211)) (node (node (lf 1204243) (lf 783720900679024684) (lf 1204243) (lf 1204243)) (node (lf 4094124077) (lf 6493929535256949604372) (lf 4094124077) (lf 4094124077)) (lf 12765696389844703002698) (lf 3522847)) (node (node (lf 12013838499) (lf 98963563429940) (lf 12013838499) (lf 12013838499)) (node (lf 954873085387358340) (lf 8191183115727181119514) (lf 954873085387358340) (lf 954873085387358340)) (lf 9076870067985174806694) (lf 3391835)) (node (node (lf 130304007577741) (lf 116555749474388) (lf 130304007577741) (lf 130304007577741)) (node (lf 8707854109071898132676) (lf 990899682509619256) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 17114718415) (lf 94565516541957))) (node (node (node (lf 1646727) (lf 138552156323916) (lf 1646727) (lf 1646727)) (node (lf 134702591025317) (lf 1153043559793541132) (lf 134702591025317) (lf 134702591025317)) (lf 9003002018649834291348) (lf 9445872513900345131196)) (node (node (lf 1243039678052057092) (lf 8486421102795223040044) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 4228341815) (lf 140752253517844) (lf 4228341815) (lf 4228341815)) (lf 69825364451407) (lf 3424565)) (node (node (lf 56628540203047) (lf 117655261069366) (lf 56628540203047) (lf 56628540203047)) (node (lf 8486430125394151096454) (lf 7010591500505180471332) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 909411) (lf 3408241)) (node (node (lf 91276186993368266130636814) (lf 138546787516506) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 122609573945543) (lf 7969930291925018607676) (lf 122609573945543) (lf 122609573945543)) (lf 2007251) (lf 126450683035655))) (node (node (node (lf 10403045515) (lf 138552693194836) (lf 10403045515) (lf 10403045515)) (node (lf 3825655861) (lf 6493947546356924235790) (lf 3825655861) (lf 3825655861)) (lf 135804653084887) (lf 140204310257855)) (node (node (lf 12416393367) (lf 927837185984872494) (lf 12416393367) (lf 12416393367)) (node (lf 8523341879) (lf 6789194535126662774806) (lf 8523341879) (lf 8523341879)) (lf 123710025212113) (lf 3375425)) (node (node (lf 11879653543) (lf 102262098313274) (lf 11879653543) (lf 11879653543)) (node (lf 14027399365) (lf 8191183127821809025072) (lf 14027399365) (lf 14027399365)) (lf 1958059) (lf 3539321)) (node (node (lf 7010555477762724118670) (lf 846759199962005526) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 1513254010252525640) (lf 1153043564356943952) (lf 1513254010252525640) (lf 1513254010252525640)) (lf 8389566549) (lf 139649520484396)))) (node (node (node (node (lf 1204363) (lf 13690830902) (lf 1204363) (lf 1204363)) (node (lf 1466419) (lf 140749837393976) (lf 1466419) (lf 1466419)) (lf 14295916691) (lf 17114783975)) (node (node (lf 783705509597364358) (lf 15435956326) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 103916399648939) (lf 990896381156114446) (lf 103916399648939) (lf 103916399648939)) (lf 123709622509781) (lf 3260681)) (node (node (lf 188431) (lf 98962086740020) (lf 188431) (lf 188431)) (node (lf 14161633475) (lf 8191291199919214952470) (lf 14161633475) (lf 14161633475)) (lf 1859747) (lf 3424597)) (node (node (lf 1417261) (lf 9371900865823608832078) (lf 1417261) (lf 1417261)) (node (lf 121510062301387) (lf 999920075367235632) (lf 121510062301387) (lf 121510062301387)) (lf 1957999) (lf 13690830855))) (node (node (node (lf 188423) (lf 12483067962) (lf 188423) (lf 188423)) (node (lf 93091568025198314593337380) (lf 6493929530858903093260) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (lf 134705007239381) (lf 14020088513050675347516)) (node (node (lf 10134659219) (lf 927836086473244716) (lf 10134659219) (lf 10134659219)) (node (lf 8389107765) (lf 8191029990041315360788) (lf 8389107765) (lf 8389107765)) (lf 104576584825607806998102042) (lf 3162407)) (node (node (lf 55528894308389) (lf 1035926877858742324) (lf 55528894308389) (lf 55528894308389)) (node (lf 47834057990211) (lf 8191210137324945391642) (lf 47834057990211) (lf 47834057990211)) (lf 7584145481) (lf 3539291)) (node (node (lf 6936768500368374268044) (lf 1144030862041284692) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 8707854107422429315212) (lf 8191291218610912624696) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 13577312605488510795824) (lf 98963563118599))) (node (node (node (lf 1384601) (lf 13825163342) (lf 1384601) (lf 1384601)) (node (lf 9002857885867424759972) (lf 7674512145478718750734) (lf 9002857885867424759972) (lf 9002857885867424759972)) (lf 52232775720983) (lf 2089087)) (node (node (lf 810731505810817156) (lf 954857686519414828) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 4228309039) (lf 6936669408524805292054) (lf 4228309039) (lf 4228309039)) (lf 6376054863) (lf 3424567)) (node (node (lf 783718705347707014) (lf 138546787516470) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 5436416071) (lf 140752253648932) (lf 5436416071) (lf 5436416071)) (lf 811083) (lf 3359091)) (node (node (lf 91277957943849737030778894) (lf 15033303140) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 122609439694991) (lf 990906279982137406) (lf 122609439694991) (lf 122609439694991)) (lf 2023603) (lf 11543167020))) (node (node (node (lf 13624369291) (lf 126458199326806) (lf 13624369291) (lf 13624369291)) (node (lf 466985) (lf 8191048001141289992206) (lf 466985) (lf 466985)) (lf 135804250415255) (lf 9445881521099733975230)) (node (node (lf 14564139161) (lf 7600896323561772761134) (lf 14564139161) (lf 14564139161)) (node (lf 17047216302) (lf 7674638250666331865110) (lf 17047216302) (lf 17047216302)) (lf 141302345490641) (lf 3547567)) (node (node (lf 12416589993) (lf 1035930176393625658) (lf 12416589993) (lf 12416589993)) (node (lf 5302231115) (lf 7305757426680649449520) (lf 5302231115) (lf 5302231115)) (lf 1663147) (lf 3391869)) (node (node (lf 8781505959783715618958) (lf 846766896543399972) (lf 8781505959783715618958) (lf 8781505959783715618958)) (lf 123709085573321) (lf 7852433461) (lf 11677859886))))) (node (node (node (node (node (lf 90119) (lf 113261777895476) (lf 90119) (lf 90119)) (node (lf 7583703087) (lf 1130506872374657072) (lf 7583703087) (lf 7583703087)) (lf 941365585509941392) (lf 2023543)) (node (node (lf 9887797121270128132100) (lf 15435874394) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 12416516248) (lf 6936768483318561112078) (lf 12416516248) (lf 12416516248)) (lf 135804116066455) (lf 141304291885280)) (node (node (lf 6107389979) (lf 918829989012013102) (lf 6107389979) (lf 6107389979)) (node (lf 499769) (lf 7305739397988488773654) (lf 499769) (lf 499769)) (lf 1013431976714764496) (lf 3162439)) (node (node (lf 3154468875) (lf 927853680941187148) (lf 3154468875) (lf 3154468875)) (node (lf 13758980291) (lf 1153024870511509552) (lf 13758980291) (lf 13758980291)) (lf 7584194605) (lf 3539325))) (node (node (node (lf 1597603) (lf 1835062) (lf 1597603) (lf 1597603)) (node (lf 92484965266054652776169490) (lf 972880880249536572) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (lf 48933972369477) (lf 729145)) (node (node (lf 9731956877) (lf 139654889193596) (lf 9731956877) (lf 9731956877)) (node (lf 9224227824150620029098) (lf 1153030365788028942) (lf 9224227824150620029098) (lf 9224227824150620029098)) (lf 123709622493337) (lf 3260685)) (node (node (lf 778303) (lf 918833287546896436) (lf 778303) (lf 778303)) (node (lf 97926090784102505085681668) (lf 6789194537325686030362) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (lf 108203214782563297027211302) (lf 3473751)) (node (node (lf 97318390292621) (lf 1035941171509903438) (lf 97318390292621) (lf 97318390292621)) (node (lf 114912724033677) (lf 8191201146618365050936) (lf 114912724033677) (lf 114912724033677)) (lf 7449927727) (lf 15435874309))) (node (node (node (lf 1368199) (lf 116561923440716) (lf 1368199) (lf 1368199)) (node (lf 101716973740181) (lf 7231916387398939181068) (lf 101716973740181) (lf 101716973740181)) (lf 134705007206597) (lf 141304224719037)) (node (node (lf 12013723795) (lf 7600896322462261133356) (lf 12013723795) (lf 12013723795)) (node (lf 139100906021037) (lf 7231916391796985692180) (lf 139100906021037) (lf 139100906021037)) (lf 138553499295956) (lf 3408175)) (node (node (lf 99517413499043) (lf 1035930175722176566) (lf 99517413499043) (lf 99517413499043)) (node (lf 98531217821735768226848774) (lf 999920073890840602) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (lf 827433) (lf 3457383)) (node (node (lf 8707709976289488437388) (lf 1035945569556414550) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 52232238784527) (lf 999920075904106552) (lf 52232238784527) (lf 52232238784527)) (lf 974931) (lf 113255738097669))) (node (node (node (lf 1006739467) (lf 138552290541646) (lf 1006739467) (lf 1006739467)) (node (lf 31339772796951) (lf 6789077437138304417806) (lf 31339772796951) (lf 31339772796951)) (lf 103367511432038939215151126) (lf 115457101795695841518534718)) (node (node (lf 5838921751) (lf 94565516918828) (lf 5838921751) (lf 5838921751)) (node (lf 1040447) (lf 1153006177068728342) (lf 1040447) (lf 1040447)) (lf 140202833862863) (lf 3440955)) (node (node (lf 335911) (lf 927843784531230778) (lf 335911) (lf 335911)) (node (lf 598085) (lf 7010591501604692099110) (lf 598085) (lf 598085)) (lf 1958125) (lf 3539315)) (node (node (lf 105015240155279) (lf 1144052852273938544) (lf 105015240155279) (lf 105015240155279)) (node (lf 8191291231262545068174) (lf 999920076709412932) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 9224480056518695862450) (lf 117659287601196)))) (node (node (node (node (lf 548875) (lf 15033860148) (lf 548875) (lf 548875)) (node (lf 97318524526761) (lf 140754334122032) (lf 97318524526761) (lf 97318524526761)) (lf 1728595) (lf 974903)) (node (node (lf 774698310208405636) (lf 1835108) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 94905178124558541550665770) (lf 1153018271159943182) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (lf 9076798002144061472918) (lf 3416479)) (node (node (lf 12483518602) (lf 1035923578652672046) (lf 12483518602) (lf 12483518602)) (node (lf 1597507) (lf 8191183113528157863958) (lf 1597507) (lf 1597507)) (lf 1153045214430691536) (lf 3457357)) (node (node (lf 12550774955) (lf 1035940071327088716) (lf 12550774955) (lf 12550774955)) (node (lf 927853687049044106) (lf 7674728336952530599984) (lf 927853687049044106) (lf 927853687049044106)) (lf 8389501005) (lf 3441023))) (node (node (node (lf 303109) (lf 16912449590) (lf 303109) (lf 303109)) (node (lf 12550824099) (lf 140754334220348) (lf 12550824099) (lf 12550824099)) (lf 12544308436063486623764) (lf 1007707)) (node (node (lf 14026940557) (lf 7527055302971760164908) (lf 14026940557) (lf 14026940557)) (node (lf 9224227823600260169882) (lf 999920073085534222) (lf 9224227823600260169882) (lf 9224227823600260169882)) (lf 977398781112287384) (lf 3277077)) (node (node (lf 10551960982613441822734) (lf 963869282344288308) (lf 10551960982613441822734) (lf 10551960982613441822734)) (node (lf 117111747289283) (lf 8191147086930162090010) (lf 117111747289283) (lf 117111747289283)) (lf 1108016365720846502) (lf 3293529)) (node (node (lf 130304007577765) (lf 8486466160781729382484) (lf 130304007577765) (lf 130304007577765)) (node (lf 121509793800333) (lf 8191210153817619808312) (lf 121509793800333) (lf 121509793800333)) (lf 17114718439) (lf 1106032))) (node (node (node (lf 1188989886728814596) (lf 13691027532) (lf 1188989886728814596) (lf 1188989886728814596)) (node (lf 103916265447589) (lf 7674674273965792755724) (lf 103916265447589) (lf 103916265447589)) (lf 9003002018649834406036) (lf 139104664395965)) (node (node (lf 7748434236364146507923) (lf 7600977387255553949740) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 138551150198956) (lf 990893083023835156) (lf 138551150198956) (lf 138551150198956)) (lf 52232909938767) (lf 3309875)) (node (node (lf 810740302977712260) (lf 1135023662652096566) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 127007486173379) (lf 6936768495413189017636) (lf 127007486173379) (lf 127007486173379)) (lf 893027) (lf 3539307)) (node (node (lf 26941189316623) (lf 139646433263706) (lf 26941189316623) (lf 26941189316623)) (node (lf 100949364644899552838074382) (lf 1153025970828460092) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (lf 111830139851395718072385586) (lf 116555749425159))) (node (node (node (lf 10403029131) (lf 14227898452) (lf 10403029131) (lf 10403029131)) (node (lf 93696104730988573316399126) (lf 990874390923231246) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (lf 119311441748167) (lf 141304358887647)) (node (node (lf 117657945956486) (lf 1135001672419770412) (lf 117657945956486) (lf 117657945956486)) (node (lf 8523341883) (lf 6494001593950499291158) (lf 8523341883) (lf 8523341883)) (lf 139653010940110) (lf 3244349)) (node (node (lf 401449) (lf 963872581550260282) (lf 401449) (lf 401449)) (node (lf 13490512069) (lf 7010591507102250238000) (lf 13490512069) (lf 13490512069)) (lf 1958115) (lf 3424633)) (node (node (lf 105015105904783) (lf 140752723230734) (lf 105015105904783) (lf 105015105904783)) (node (lf 8781650092016033906830) (lf 1153040265822011472) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 958549) (lf 126455380754476)))) (node (node (node (node (lf 1204357) (lf 138550545711156) (lf 1204357) (lf 1204357)) (node (lf 97318457409680) (lf 120958628094008) (lf 97318457409680) (lf 97318457409680)) (lf 6107586579) (lf 7986798679)) (node (node (lf 5301985295) (lf 917604) (lf 5301985295) (lf 5301985295)) (node (lf 105016045559987) (lf 990895281644470286) (lf 105016045559987) (lf 105016045559987)) (lf 5973401673) (lf 3178761)) (node (node (lf 221199) (lf 1135002771931398190) (lf 221199) (lf 221199)) (node (lf 14161584323) (lf 990896381692985366) (lf 14161584323) (lf 14161584323)) (lf 811043) (lf 3211601)) (node (node (lf 11745452171) (lf 1135019264605716556) (lf 11745452171) (lf 11745452171)) (node (lf 12249124497688531386436) (lf 990906279042613296) (lf 12249124497688531386436) (lf 12249124497688531386436)) (lf 16980484269) (lf 11543085063))) (node (node (node (lf 1351813) (lf 116560715481146) (lf 1351813) (lf 1351813)) (node (lf 29140480991253) (lf 5460875833932270125068) (lf 29140480991253) (lf 29140480991253)) (lf 119311307530389) (lf 2056379)) (node (node (lf 1543675923) (lf 9297942734051098345516) (lf 1543675923) (lf 1543675923)) (node (lf 8389107771) (lf 6936651393026784149524) (lf 8389107771) (lf 8389107771)) (lf 12765696389844703002650) (lf 3178789)) (node (node (lf 12013854883) (lf 1144013269855060020) (lf 12013854883) (lf 12013854883)) (node (lf 954875284410613892) (lf 1153022670011826202) (lf 954875284410613892) (lf 954875284410613892)) (lf 7584145509) (lf 3440987)) (node (node (lf 103915460010125) (lf 1135023662652145748) (lf 103915460010125) (lf 103915460010125)) (node (lf 8117504253868195217548) (lf 1153029269094957112) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 17114718383) (lf 954862082686615559))) (node (node (node (lf 1253521) (lf 139651667968076) (lf 1253521) (lf 1253521)) (node (lf 134702591025301) (lf 5534689832924518449166) (lf 134702591025301) (lf 134702591025301)) (lf 1761367) (lf 9445872513900345000124)) (node (node (lf 10182981059645083369476) (lf 918828889500385324) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 4228341807) (lf 1153043560330412052) (lf 4228341807) (lf 4228341807)) (lf 6376087631) (lf 3522869)) (node (node (lf 88859811084653856798556166) (lf 126450683035702) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 8486466154191170060422) (lf 7674674287159932289060) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 1007727) (lf 3457393)) (node (node (lf 91277957943850287122169894) (lf 139646433362010) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 114912858267791) (lf 1153035866433257532) (lf 114912858267791) (lf 114912858267791)) (lf 2007219) (lf 15033204743))) (node (node (node (lf 11476787339) (lf 139652204838996) (lf 11476787339) (lf 11476787339)) (node (lf 3825655849) (lf 6789095451536813932558) (lf 3825655849) (lf 3825655849)) (lf 122610110881943) (lf 140203773386943)) (node (node (lf 14563877015) (lf 1035923578652377134) (lf 14563877015) (lf 14563877015)) (node (lf 140200551866543) (lf 6936768487716607623190) (lf 140200551866543) (lf 140200551866543)) (lf 141302345490653) (lf 3408193)) (node (node (lf 12416524455) (lf 1135009369000984634) (lf 12416524455) (lf 12416524455)) (node (lf 14564270277) (lf 1153022671488221232) (lf 14564270277) (lf 14564270277)) (lf 1859787) (lf 3187075)) (node (node (lf 8781505959783715651750) (lf 124809334931478) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 1513271052884099144) (lf 140752254074968) (lf 1513271052884099144) (lf 1513271052884099144)) (lf 8389566517) (lf 11677384750)))) (node (node (node (node (lf 1335435) (lf 13825065014) (lf 1335435) (lf 1335435)) (node (lf 3691421747) (lf 855787289937690684) (lf 3691421747) (lf 3691421747)) (lf 14430134467) (lf 17114783959)) (node (node (lf 927820697673220230) (lf 138553901154406) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 103916399648923) (lf 8191210130727875624974) (lf 103916399648923) (lf 103916399648923)) (lf 119311441764553) (lf 3293449)) (node (node (lf 516119) (lf 1035926877187260468) (lf 516119) (lf 516119)) (node (lf 8338874188302428700867) (lf 1153035863883120662) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 6778560549) (lf 3473749)) (node (node (lf 90673421238059478307651620) (lf 963883577471844430) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 114912724082829) (lf 140752253747248) (lf 114912724082829) (lf 114912724082829)) (lf 8523751535) (lf 14227767301))) (node (node (node (lf 319495) (lf 126456320278586) (lf 319495) (lf 319495)) (node (lf 93091568025198314593337364) (lf 7674521151578461880332) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (lf 121510599237781) (lf 1711436586065756220)) (node (node (lf 10403094675) (lf 963864884029079596) (lf 10403094675) (lf 10403094675)) (node (lf 8389107757) (lf 1153003977911222292) (lf 8389107757) (lf 8389107757)) (lf 123709890928845) (lf 3309863)) (node (node (lf 55528894341157) (lf 1135006070466281524) (lf 55528894341157) (lf 55528894341157)) (node (lf 56630687948871) (lf 1153025968546758682) (lf 56630687948871) (lf 56630687948871)) (lf 925797) (lf 3318163)) (node (node (lf 8707709976289488486564) (lf 117655261102166) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 8707854109071898083468) (lf 1153035866164822072) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 974965) (lf 102258474139655))) (node (node (node (lf 1646745) (lf 15034073166) (lf 1646745) (lf 1646745)) (node (lf 9002857885867424759956) (lf 8191020979543525720078) (lf 9002857885867424759956) (lf 9002857885867424759956)) (lf 48934106488855) (lf 14093884496544902529118)) (node (node (lf 954846693886673028) (lf 963864884297777196) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 516151) (lf 7010456384819777716246) (lf 516151) (lf 516151)) (lf 8523604055) (lf 3473719)) (node (node (lf 1035920284480454790) (lf 139646433361974) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 5973286983) (lf 6789194543922755797030) (lf 5973286983) (lf 5973286983)) (lf 811051) (lf 3391859)) (node (node (lf 105015240155307) (lf 126458870497382) (lf 105015240155307) (lf 105015240155307)) (node (lf 122609439662223) (lf 1153035866567475262) (lf 122609439662223) (lf 122609439662223)) (lf 2056403) (lf 102266124582956))) (node (node (node (lf 7453250302387237781643) (lf 14362214486) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 101716906541208) (lf 1153006176531857422) (lf 101716906541208) (lf 101716906541208)) (lf 122609976631447) (lf 9445881521099197104318)) (node (node (lf 972878684850667668) (lf 7896044228741662457902) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 516157) (lf 990888685111476246) (lf 516157) (lf 516157)) (lf 123709890961617) (lf 3195205)) (node (node (lf 3154485291) (lf 1135009369001164858) (lf 3154485291) (lf 3154485291)) (node (lf 6107537483) (lf 7674692308155511570480) (lf 6107537483) (lf 6107537483)) (lf 9224444023323630321834) (lf 3416479)) (node (node (lf 8781505959233624260750) (lf 846767996055027750) (lf 8781505959233624260750) (lf 8781505959233624260750)) (lf 123709085573265) (lf 16980549845) (lf 139649654702126))))) (node (node (node (node (node (lf 155655) (lf 116560312827956) (lf 155655) (lf 155655)) (node (lf 7583703085) (lf 120958091026480) (lf 7583703085) (lf 7583703085)) (lf 1008921229322190992) (lf 1040503)) (node (node (lf 1207006484530044932) (lf 917594) (lf 1207006484530044932) (lf 1207006484530044932)) (node (lf 101716906541208) (lf 7010555459613533536270) (lf 101716906541208) (lf 101716906541208)) (lf 9076798002144061571270) (lf 17249059040)) (node (node (lf 102264984453258) (lf 8486430111093989425198) (lf 102264984453258) (lf 102264984453258)) (node (lf 499761) (lf 7674674279463350894614) (lf 499761) (lf 499761)) (lf 1153045214564942040) (lf 3211591)) (node (node (lf 3959775267) (lf 963882476483821644) (lf 3959775267) (lf 3959775267)) (node (lf 13758980235) (lf 990896383437815856) (lf 13758980235) (lf 13758980235)) (lf 8389501029) (lf 3359103))) (node (node (node (lf 7158066364012550996100) (lf 819254) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 12550840499) (lf 120958896332860) (lf 12550840499) (lf 12550840499)) (lf 48933972369429) (lf 1693418338862694456)) (node (node (lf 11879456911) (lf 6641611587432091074604) (lf 11879456911) (lf 11879456911)) (node (lf 9224227824150620029082) (lf 990906276760911886) (lf 9224227824150620029082) (lf 9224227824150620029082)) (lf 1008925627905638600) (lf 3326221)) (node (node (lf 4228079639) (lf 927840486801653812) (lf 4228079639) (lf 4228079639)) (node (lf 97926681079912863791333380) (lf 6936768489915630878746) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 131407143297191) (lf 3490135)) (node (node (lf 103915460059301) (lf 1144027563506401358) (lf 103915460059301) (lf 103915460059301)) (node (lf 130306960662733) (lf 1153024871048380472) (lf 130306960662733) (lf 130306960662733)) (lf 8523735119) (lf 917509))) (node (node (node (lf 1630343) (lf 117661435084876) (lf 1630343) (lf 1630343)) (node (lf 103915996995749) (lf 7674638245168773726220) (lf 103915996995749) (lf 103915996995749)) (lf 121510330671253) (lf 141304224653533)) (node (node (lf 14161207443) (lf 7896044227642150830124) (lf 14161207443) (lf 14161207443)) (node (lf 139100905971885) (lf 7674638249566820237332) (lf 139100905971885) (lf 139100905971885)) (lf 138553499295948) (lf 3457327)) (node (node (lf 99517413531813) (lf 112156897542198) (lf 99517413531813) (lf 99517413531813)) (node (lf 98531217821735768159698950) (lf 140752253567002) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 925769) (lf 3359083)) (node (node (lf 1433647) (lf 1135024762163953750) (lf 1433647) (lf 1433647)) (node (lf 100949364644900102929465414) (lf 140752253812792) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (lf 974899) (lf 113255738097671))) (node (node (node (lf 1812045835) (lf 139651802185806) (lf 1812045835) (lf 1812045835)) (node (lf 93696104730989123407855654) (lf 6936651389728249266190) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (lf 103367511405016791359471638) (lf 141304358953199)) (node (node (lf 118207768879251) (lf 1144008871808548908) (lf 118207768879251) (lf 118207768879251)) (node (lf 4228341815) (lf 6493992586751244533782) (lf 4228341815) (lf 4228341815)) (lf 140202699579599) (lf 3473723)) (node (node (lf 3825541157) (lf 927843785336537146) (lf 3825541157) (lf 3825541157)) (node (lf 5973352521) (lf 990895283255083046) (lf 5973352521) (lf 5973352521)) (lf 1941731) (lf 3252619)) (node (node (lf 131404458762415) (lf 138001326563388) (lf 131404458762415) (lf 131404458762415)) (node (lf 8781587041621250719886) (lf 140752253911108) (lf 8781587041621250719886) (lf 8781587041621250719886)) (lf 2007157) (lf 11543461932)))) (node (node (node (node (lf 548899) (lf 12080414772) (lf 548899) (lf 548899)) (node (lf 97318524526737) (lf 846777891659677752) (lf 97318524526737) (lf 97318524526737)) (lf 5839167571) (lf 8523800679)) (node (node (lf 918813498284261508) (lf 15436873830) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 94905178124558541550665754) (lf 7010591488410552565774) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 9076798001593970114710) (lf 3514795)) (node (node (lf 102264984453258) (lf 95665028546606) (lf 102264984453258) (lf 102264984453258)) (node (lf 4765294659) (lf 1153022669743390742) (lf 4765294659) (lf 4765294659)) (lf 827491) (lf 3359055)) (node (node (lf 11611234443) (lf 112157702963276) (lf 11611234443) (lf 11611234443)) (node (lf 1679437) (lf 990899681972748336) (lf 1679437) (lf 1679437)) (lf 8389500973) (lf 3473791))) (node (node (node (lf 565253) (lf 17046683702) (lf 565253) (lf 565253)) (node (lf 12550824083) (lf 124809335406672) (lf 12550824083) (lf 12550824083)) (lf 12544308434414017740820) (lf 1007675)) (node (node (lf 14027202705) (lf 7895990184446622285868) (lf 14027202705) (lf 14027202705)) (node (lf 1548349) (lf 140752253468686) (lf 1548349) (lf 1548349)) (lf 1008925627905540248) (lf 3293461)) (node (node (lf 2617548835) (lf 963869283820683316) (lf 2617548835) (lf 2617548835)) (node (lf 7822338331541218279556) (lf 1153018271965249562) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 1071983720075411622) (lf 3342681)) (node (node (lf 103915728511117) (lf 963886876006727764) (lf 103915728511117) (lf 103915728511117)) (node (lf 130305886822541) (lf 1153025970560024632) (lf 130305886822541) (lf 130305886822541)) (lf 16040911055) (lf 16912449541))) (node (node (node (lf 1187975) (lf 126457528238156) (lf 1187975) (lf 1187975)) (node (lf 103916265447573) (lf 7674728317161321299980) (lf 103916265447573) (lf 103916265447573)) (lf 9002984002601856041108) (lf 139104127525053)) (node (node (lf 1220629) (lf 7896125292435443646508) (lf 1220629) (lf 1220629)) (node (lf 138551150149804) (lf 1153022669609173012) (lf 138551150149804) (lf 138551150149804)) (lf 69825364451415) (lf 3375413)) (node (node (lf 810742502202318980) (lf 117653784674358) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 127008023109831) (lf 1153018272636338212) (lf 127008023109831) (lf 127008023109831)) (lf 893003) (lf 3285391)) (node (node (lf 34637904994319) (lf 126451354222682) (lf 34637904994319) (lf 34637904994319)) (node (lf 122609573945547) (lf 1153029269363392572) (lf 122609573945547) (lf 122609573945547)) (lf 2023669) (lf 117653784674311))) (node (node (node (lf 11476770955) (lf 126458065109076) (lf 11476770955) (lf 11476770955)) (node (lf 1515577) (lf 8191029986742780477454) (lf 1515577) (lf 1515577)) (lf 119311441748119) (lf 141304358887615)) (node (node (lf 117657878806662) (lf 810743596478529582) (lf 117657878806662) (lf 117657878806662)) (node (lf 4228309039) (lf 7305658333195195957270) (lf 4228309039) (lf 4228309039)) (lf 139652943757518) (lf 3277117)) (node (node (lf 466985) (lf 8486466146488078221370) (lf 466985) (lf 466985)) (node (lf 14027399367) (lf 7674674293757002055728) (lf 14027399367) (lf 14027399367)) (lf 2056431) (lf 3449251)) (node (node (lf 105015105872015) (lf 140754333843470) (lf 105015105872015) (lf 105015105872015)) (node (lf 1712209) (lf 999920077514719312) (lf 1712209) (lf 1712209)) (lf 958517) (lf 11543642156)))) (node (node (node (node (lf 1138823) (lf 139650057355316) (lf 1138823) (lf 1138823)) (node (lf 97318457376912) (lf 1022439173552586808) (lf 97318457376912) (lf 97318457376912)) (lf 14430150867) (lf 7986798647)) (node (node (lf 113809185431691) (lf 16912449636) (lf 113809185431691) (lf 113809185431691)) (node (lf 105016045559979) (lf 8191201123528620867598) (lf 105016045559979) (lf 105016045559979)) (lf 5973385289) (lf 3211529)) (node (node (lf 516123) (lf 927840484519755828) (lf 516123) (lf 516123)) (node (lf 13624729795) (lf 8191210135125922136086) (lf 13624729795) (lf 13624729795)) (lf 1892579) (lf 3244369)) (node (node (lf 12550758563) (lf 1035940071998275660) (lf 12550758563) (lf 12550758563)) (node (lf 12249124497688531386380) (lf 1153035865627951152) (lf 12249124497688531386380) (lf 12249124497688531386380)) (lf 15906480301) (lf 442375))) (node (node (node (lf 1613957) (lf 117660227125306) (lf 1613957) (lf 1613957)) (node (lf 31339638464533) (lf 1152999579327774732) (lf 31339638464533) (lf 31339638464533)) (lf 121510330785989) (lf 2072701)) (node (node (lf 1812111379) (lf 810742498443296812) (lf 1812111379) (lf 1812111379)) (node (lf 33539064504365) (lf 7010438369321756573716) (lf 33539064504365) (lf 33539064504365)) (lf 12765696389844702937114) (lf 3195173)) (node (node (lf 8338730055520019054755) (lf 123157382823988) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 954875284611965060) (lf 1153024869035114522) (lf 954875284611965060) (lf 954875284611965060)) (lf 843877) (lf 3473755)) (node (node (lf 130304812884133) (lf 116555749556308) (lf 130304812884133) (lf 130304812884133)) (node (lf 8707800064226900869260) (lf 7969885253729721565240) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 16040714415) (lf 98962757812231))) (node (node (node (lf 1384593) (lf 116562057658446) (lf 1384593) (lf 1384593)) (node (lf 103915996881045) (lf 7010429358823966933006) (lf 103915996881045) (lf 103915996881045)) (lf 48934106587159) (lf 9445872513899808129212)) (node (node (lf 1243039680132456452) (lf 7896134299634698403884) (lf 1243039680132456452) (lf 1243039680132456452)) (node (lf 516155) (lf 6493947550754970746902) (lf 516155) (lf 516155)) (lf 8523604059) (lf 3359031)) (node (node (lf 127005338443943) (lf 7516930102) (lf 127005338443943) (lf 127005338443943)) (node (lf 8486466157489772093574) (lf 1153022670682914852) (lf 8486466157489772093574) (lf 8486466157489772093574)) (lf 909387) (lf 3482023)) (node (node (lf 91277957943850287122169870) (lf 1144052852273938522) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 122609573945487) (lf 140752253845564) (lf 122609573945487) (lf 122609573945487)) (lf 2023651) (lf 138546787418117))) (node (node (node (lf 13624270987) (lf 14362034262) (lf 13624270987) (lf 13624270987)) (node (lf 466999) (lf 7010456380421731205134) (lf 466999) (lf 466999)) (lf 135804250415303) (lf 9445881521099734106334)) (node (node (lf 12416393365) (lf 95665028251694) (lf 12416393365) (lf 12416393365)) (node (lf 12819316910) (lf 7010555464011580047382) (lf 12819316910) (lf 12819316910)) (lf 123710025179345) (lf 3473729)) (node (node (lf 11879653541) (lf 1035930175722520634) (lf 11879653541) (lf 11879653541)) (node (lf 14564335817) (lf 7010609521500759752752) (lf 14564335817) (lf 14564335817)) (lf 1859755) (lf 3219847)) (node (node (lf 8781442908838841073806) (lf 846761398985261082) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 1513271052884082760) (lf 1153043564893814872) (lf 1513271052884082760) (lf 1513271052884082760)) (lf 7852564565) (lf 11677761582)))) (node (node (node (node (lf 1597579) (lf 14227767350) (lf 1597579) (lf 1597579)) (node (lf 3959857203) (lf 882808887701962812) (lf 3959857203) (lf 3959857203)) (lf 14430134419) (lf 16577781975)) (node (node (lf 7600842263877932630150) (lf 139653412798566) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 103916399583387) (lf 1153025967741452302) (lf 103916399583387) (lf 103916399583387)) (lf 123709622509769) (lf 3326217)) (node (node (lf 778263) (lf 98963563135028) (lf 778263) (lf 778263)) (node (lf 1613893) (lf 999920073622405142) (lf 1613893) (lf 1613893)) (lf 107598678076771388835266596) (lf 3359063)) (node (node (lf 90673421238059478307651596) (lf 1035941170838716494) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 112713566560397) (lf 1153043562209460272) (lf 112713566560397) (lf 112713566560397)) (lf 7584211023) (lf 14227767303))) (node (node (node (lf 581639) (lf 12483166266) (lf 581639) (lf 581639)) (node (lf 93091568025196665124454420) (lf 1153003977374351372) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (lf 134704738771141) (lf 1711436586065690684)) (node (node (lf 12013707411) (lf 1035922479140749356) (lf 12013707411) (lf 12013707411)) (node (lf 11658900734477227950124) (lf 7674584206371291693076) (lf 11658900734477227950124) (lf 11658900734477227950124)) (lf 139103322218709) (lf 3326247)) (node (node (lf 88253503491431971867082756) (lf 9372080995515052818484) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 98530627489893313900199942) (lf 8191291202118238208026) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 7584129097) (lf 3514795)) (node (node (lf 8707655931444491223180) (lf 1135024762163773526) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 1695823) (lf 990910677626060856) (lf 1695823) (lf 1695823)) (lf 958547) (lf 116553870131207))) (node (node (node (lf 1646761) (lf 13825245262) (lf 1646761) (lf 1646761)) (node (lf 9002839869819446395028) (lf 1153002877996924942) (lf 9002839869819446395028) (lf 9002839869819446395028)) (lf 52232641470487) (lf 14093884496544902529086)) (node (node (lf 954862087049461892) (lf 963864885774172204) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 8523341879) (lf 7674539171474529533974) (lf 8523341879) (lf 8523341879)) (lf 8523604047) (lf 3522871)) (node (node (lf 1035923583082487942) (lf 918836585276473402) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 598087) (lf 6936768496512700645414) (lf 598087) (lf 598087)) (lf 1007659) (lf 3424627)) (node (node (lf 97318524510351) (lf 138546787516516) (lf 97318524510351) (lf 97318524510351)) (node (lf 131405532684431) (lf 990910678028714046) (lf 131405532684431) (lf 131405532684431)) (lf 1859795) (lf 112161729380396))) (node (node (node (lf 1155085) (lf 138552827412566) (lf 1155085) (lf 1155085)) (node (lf 12416614568) (lf 1153011674090078222) (lf 12416614568) (lf 12416614568)) (lf 118211661586583) (lf 9408965512754617893054)) (node (node (lf 1269787) (lf 837765194913890350) (lf 1269787) (lf 1269787)) (node (lf 516153) (lf 8191147084731138834454) (lf 516153) (lf 516153)) (lf 141302345474265) (lf 3227973)) (node (node (lf 3959791659) (lf 1144016568390123578) (lf 3959791659) (lf 3959791659)) (node (lf 6107553867) (lf 7969840213335401267248) (lf 6107553867) (lf 6107553867)) (lf 7584194661) (lf 3441021)) (node (node (lf 1450033) (lf 828759095103651888) (lf 1450033) (lf 1450033)) (lf 123709085556937) (lf 16980549813) (lf 12080037940))))) (node (node (node (node (node (lf 286727) (lf 117659824472116) (lf 286727) (lf 286727)) (node (lf 7583703081) (lf 124809335144496) (lf 7583703081) (lf 7583703081)) (lf 1008921229322158224) (lf 974951)) (node (node (lf 112711552835723) (lf 16912449626) (lf 112711552835723) (lf 112711552835723)) (node (lf 1531963) (lf 990888684574605326) (lf 1531963) (lf 1531963)) (lf 8191327264458147414166) (lf 17249042656)) (node (node (lf 10403070090) (lf 927837188266770478) (lf 10403070090) (lf 10403070090)) (node (lf 466993) (lf 7969822184643240591382) (lf 466993) (lf 466993)) (lf 1153045214564942032) (lf 3260743)) (node (node (lf 11745468587) (lf 963882477154910284) (lf 11745468587) (lf 11745468587)) (node (lf 13893198019) (lf 8191210149419573297200) (lf 13893198019) (lf 13893198019)) (lf 7315693645) (lf 3383707))) (node (node (node (lf 106501) (lf 15435874358) (lf 106501) (lf 106501)) (node (lf 12148170915) (lf 999902478013808700) (lf 12148170915) (lf 12148170915)) (lf 48933972254741) (lf 1024123)) (node (node (lf 14026940559) (lf 783720896786710572) (lf 14026940559) (lf 14026940559)) (node (lf 9224227824150619963546) (lf 1153035863346249742) (lf 9224227824150619963546) (lf 9224227824150619963546)) (lf 8265118743802991411352) (lf 3195157)) (node (node (lf 4228046863) (lf 954862083760619572) (lf 4228046863) (lf 4228046863)) (node (lf 97926681115941660810297348) (lf 7010555466210603302938) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 135805189808295) (lf 3211609)) (node (node (lf 103915460059277) (lf 963886874530332756) (lf 103915460059277) (lf 103915460059277)) (node (lf 121510062301325) (lf 7674701319752812838968) (lf 121510062301325) (lf 121510062301325)) (lf 8523735087) (lf 1089648))) (node (node (node (lf 598023) (lf 13690945612) (lf 598023) (lf 598023)) (node (lf 103915996995733) (lf 990888684440387596) (lf 103915996995733) (lf 103915996995733)) (lf 9003002018649834406084) (lf 141304224653501)) (node (node (lf 12013756563) (lf 8486340038001930223660) (lf 12013756563) (lf 12013756563)) (node (lf 103916332548268) (lf 1153018271562596372) (lf 103916332548268) (lf 103916332548268)) (lf 138553297895628) (lf 3522863)) (node (node (lf 6641602578041397330052) (lf 963883575726948406) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 127008023060679) (lf 1153043560733065242) (lf 127008023060679) (lf 127008023060679)) (lf 925737) (lf 3391851)) (node (node (lf 34637904994347) (lf 1144031961552912470) (lf 34637904994347) (lf 34637904994347)) (node (lf 100949364581849158054887438) (lf 1153043562746331192) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (lf 811059) (lf 116554944118791))) (node (node (node (lf 1812062219) (lf 117661971955796) (lf 1812062219) (lf 1812062219)) (node (lf 93696104730989123407855638) (lf 7010438366023221690382) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (lf 103367511432038389123694614) (lf 141304358953183)) (node (node (lf 83573018345606) (lf 94565517000748) (lf 83573018345606) (lf 83573018345606)) (node (lf 69823216705591) (lf 7674584207470803320854) (lf 69823216705591) (lf 69823216705591)) (lf 123160269340878) (lf 3506491)) (node (node (lf 335909) (lf 954865382295502906) (lf 335909) (lf 335909)) (node (lf 663625) (lf 990896382766727206) (lf 663625) (lf 663625)) (lf 1941707) (lf 3375481)) (node (node (lf 131403519221903) (lf 846753702403866636) (lf 131403519221903) (lf 131403519221903)) (node (lf 8781650092566125297806) (lf 1153043563551637572) (lf 8781650092566125297806) (lf 8781650092566125297806)) (lf 1024117) (lf 15033794604)))) (node (node (node (node (lf 77978150488493595035746308) (lf 126455917625396) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 797232803100295312) (lf 855785090914435128) (lf 797232803100295312) (lf 797232803100295312)) (lf 6107603027) (lf 8523800663)) (node (node (lf 918828891447050372) (lf 1835120) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 94905178124558541550600218) (lf 8191183109130111352846) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (lf 1777753) (lf 3547567)) (node (node (lf 102264984453258) (lf 1035923578652753966) (lf 102264984453258) (lf 102264984453258)) (node (lf 13356277955) (lf 8191201127926667378710) (lf 13356277955) (lf 13356277955)) (lf 843875) (lf 3457359)) (node (node (lf 11745452195) (lf 1035940071327170636) (lf 11745452195) (lf 11745452195)) (node (lf 44535388921869) (lf 1153029268558086192) (lf 44535388921869) (lf 44535388921869)) (lf 7315497005) (lf 3506559))) (node (node (node (lf 1155205) (lf 112162668904506) (lf 1155205) (lf 1155205)) (node (lf 1482805) (lf 140752723771472) (lf 1482805) (lf 1482805)) (lf 121510599237843) (lf 2072827)) (node (node (lf 936845489248256140) (lf 783720899202629676) (lf 936845489248256140) (lf 936845489248256140)) (node (lf 4094124085) (lf 1153043559927758862) (lf 4094124085) (lf 4094124085)) (lf 1008925627771322520) (lf 3326229)) (node (node (lf 11208532131) (lf 1035926877187555380) (lf 11208532131) (lf 11208532131)) (node (lf 918844288368394372) (lf 7010591495007622332442) (lf 918844288368394372) (lf 918844288368394372)) (lf 1108012517094375590) (lf 3359067)) (node (node (lf 130304812916909) (lf 1035944469373599828) (lf 130304812916909) (lf 130304812916909)) (node (lf 130306960629901) (lf 7674728341350577111096) (lf 130306960629901) (lf 130306960629901)) (lf 16040911023) (lf 16912449543))) (node (node (node (lf 1253511) (lf 13691125836) (lf 1253511) (lf 1253511)) (node (lf 101716973625493) (lf 999920072951316492) (lf 101716973625493) (lf 101716973625493)) (lf 9003002017000365523092) (lf 9445872513900345131228)) (node (node (lf 1243022085866012676) (lf 918828888023990316) (lf 1243022085866012676) (lf 1243022085866012676)) (node (lf 1564735) (lf 1153024868632461332) (lf 1564735) (lf 1564735)) (lf 6376087639) (lf 3391797)) (node (node (lf 1368103) (lf 1035945568885194806) (lf 1368103) (lf 1368103)) (node (lf 7896134315035445444742) (lf 6936804524210208047140) (lf 7896134315035445444742) (lf 7896134315035445444742)) (lf 892971) (lf 3375473)) (node (node (lf 34637770711055) (lf 1135033558256894042) (lf 34637770711055) (lf 34637770711055)) (node (lf 114912858300559) (lf 1153030368875036732) (lf 114912858300559) (lf 114912858300559)) (lf 2007267) (lf 117654455762951))) (node (node (node (lf 13624254603) (lf 14227996756) (lf 13624254603) (lf 13624254603)) (node (lf 3825655861) (lf 1153003977508569102) (lf 3825655861) (lf 3825655861)) (lf 122610110881991) (lf 141304358756543)) (node (node (lf 10268893333) (lf 810743597954924590) (lf 10268893333) (lf 10268893333)) (node (lf 69823216672815) (lf 1153012774138593302) (lf 69823216672815) (lf 69823216672815)) (lf 123710025212121) (lf 3350935)) (node (node (lf 11342766245) (lf 963872582355566650) (lf 11342766245) (lf 11342766245)) (node (lf 14564270279) (lf 990893084902883376) (lf 14564270279) (lf 14564270279)) (lf 1958091) (lf 3506553)) (node (node (lf 131404458745999) (lf 846758100450377748) (lf 131404458745999) (lf 131404458745999)) (node (lf 62127843434573) (lf 140752254009424) (lf 62127843434573) (lf 62127843434573)) (lf 8389566565) (lf 138550008840236)))) (node (node (node (node (lf 1204359) (lf 12482723894) (lf 1204359) (lf 1204359)) (node (lf 97318323159184) (lf 140749837197368) (lf 97318323159184) (lf 97318323159184)) (lf 14295916739) (lf 7986667575)) (node (node (lf 113811198697611) (lf 17046683748) (lf 113811198697611) (lf 113811198697611)) (node (lf 105016045559963) (lf 1153024868229808142) (lf 105016045559963) (lf 105016045559963)) (lf 1549287205854937160) (lf 3227913)) (node (node (lf 778267) (lf 954862082686631988) (lf 778267) (lf 778267)) (node (lf 14161600707) (lf 1153025968278323222) (lf 14161600707) (lf 14161600707)) (lf 1859779) (lf 3342673)) (node (node (lf 12550758539) (lf 954876378217087054) (lf 12550758539) (lf 12550758539)) (node (lf 114912724082885) (lf 1153040263674527792) (lf 114912724082885) (lf 114912724082885)) (lf 138554371571884) (lf 13690830853))) (node (node (node (lf 122887) (lf 12482986042) (lf 122887) (lf 122887)) (node (lf 33538661720085) (lf 6493920523659648335884) (lf 33538661720085) (lf 33538661720085)) (lf 121510599237829) (lf 1711436586065756268)) (node (node (lf 3422724115) (lf 837764092583657516) (lf 3422724115) (lf 3422724115)) (node (lf 4094074925) (lf 7674521155976508391444) (lf 4094074925) (lf 4094074925)) (lf 12765696388194831515674) (lf 3309861)) (node (node (lf 1351717) (lf 98963563511860) (lf 1351717) (lf 1351717)) (node (lf 1630279) (lf 990896381961420826) (lf 1630279) (lf 1630279)) (lf 925799) (lf 3490139)) (node (node (lf 130304812884109) (lf 1135023662652325972) (lf 130304812884109) (lf 130304812884109)) (node (lf 8707854109071898132620) (lf 8191246182614638837816) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 7583965233) (lf 98963563118597))) (node (node (node (lf 1646737) (lf 117661569302606) (lf 1646737) (lf 1646737)) (node (lf 6936804533563976614036) (lf 7231790287708884205582) (lf 6936804533563976614036) (lf 6936804533563976614036)) (lf 52232775721031) (lf 9335178535360133824700)) (node (node (lf 117110136283283) (lf 927836088755142700) (lf 117110136283283) (lf 117110136283283)) (node (lf 8523341883) (lf 6789095455934860443670) (lf 8523341883) (lf 8523341883)) (lf 69825364418639) (lf 3408183)) (node (node (lf 127005338427555) (lf 126450683117622) (lf 127005338427555) (lf 127005338427555)) (node (lf 4899528773) (lf 7674728330355460833316) (lf 4899528773) (lf 4899528773)) (lf 909355) (lf 3506545)) (node (node (lf 91277957943850287122137102) (lf 126458870415460) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 113813078204559) (lf 1153043563014766652) (lf 113813078204559) (lf 113813078204559)) (lf 2023635) (lf 98967589650476))) (node (node (node (lf 11476885643) (lf 14362116182) (lf 11476885643) (lf 11476885643)) (node (lf 466997) (lf 990876589946519566) (lf 466997) (lf 466997)) (lf 119311441649815) (lf 9445881521099734106302)) (node (node (lf 14563877013) (lf 7527109347266800336942) (lf 14563877013) (lf 14563877013)) (node (lf 17047216314) (lf 7231916392896497319958) (lf 17047216314) (lf 17047216314)) (lf 141302345490649) (lf 3522881)) (node (node (lf 12416524453) (lf 102262098395194) (lf 12416524453) (lf 12416524453)) (node (lf 1663051) (lf 7231970450385677025328) (lf 1663051) (lf 1663051)) (lf 2056363) (lf 3375485)) (node (node (lf 8781505959783715651726) (lf 124809334964250) (lf 8781505959783715651726) (lf 8781505959783715651726)) (lf 123709085573325) (lf 7852564533) (lf 126455514972206)))) (node (node (node (node (lf 1335443) (lf 14362001462) (lf 1335443) (lf 1335443)) (node (lf 3959873587) (lf 891816086956720188) (lf 3959873587) (lf 3959873587)) (lf 963886882651390098) (lf 139654554501334)) (node (node (lf 927837190414786694) (lf 16912449648) (lf 927837190414786694) (lf 927837190414786694)) (node (lf 105015911276699) (lf 7674728318260832927758) (lf 105015911276699) (lf 105015911276699)) (lf 123709622509721) (lf 3195149)) (node (node (lf 516111) (lf 1144013269854765108) (lf 516111) (lf 516111)) (node (lf 55531042021443) (lf 140752253534230) (lf 55531042021443) (lf 55531042021443)) (lf 1892455) (lf 3408215)) (node (node (lf 97318390292645) (lf 113257214591054) (lf 97318390292645) (lf 97318390292645)) (node (lf 121509793849485) (lf 7674692312553558081592) (lf 121509793849485) (lf 121509793849485)) (lf 7584210991) (lf 1089636))) (node (node (node (lf 1171591) (lf 138550948364346) (lf 1171591) (lf 1171591)) (node (lf 103916265447603) (lf 6493947545257412608012) (lf 103916265447603) (lf 103916265447603)) (lf 119311307415701) (lf 14020088513050675347516)) (node (node (lf 14161191059) (lf 94565516623916) (lf 14161191059) (lf 14161191059)) (node (lf 103916399665325) (lf 6789194534027151147028) (lf 103916399665325) (lf 103916399665325)) (lf 139103322218701) (lf 3375405)) (node (node (lf 88255274378863047984037892) (lf 918836583665713206) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 98531217785703672605851654) (lf 1153035864151556122) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 7584129065) (lf 3375461)) (node (node (lf 8707709976289488486540) (lf 1035945568885309526) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 52232238784583) (lf 8191327247407931654200) (lf 52232238784583) (lf 52232238784583)) (lf 958515) (lf 112157702848517))) (node (node (node (lf 7379454317793767374980) (lf 126457662455886) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 9002857884217955877012) (lf 5682272792713718054926) (lf 9002857884217955877012) (lf 9002857884217955877012)) (lf 52232641372183) (lf 14093884496544902398014)) (node (node (lf 954862087250813060) (lf 94564711612460) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 516143) (lf 990876590483390486) (lf 516143) (lf 516143)) (lf 123710025162959) (lf 3359035)) (node (node (lf 1384489) (lf 918836586081779770) (lf 1384489) (lf 1384489)) (node (lf 5436416069) (lf 990888686185218086) (lf 5436416069) (lf 5436416069)) (lf 614443) (lf 3473779)) (node (node (lf 105015240155303) (lf 1135033558256975974) (lf 105015240155303) (lf 105015240155303)) (node (lf 131406606491791) (lf 140752253861950) (lf 131406606491791) (lf 131406606491791)) (lf 1859763) (lf 113261241024556))) (node (node (node (lf 1206988890263601156) (lf 139652339056726) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 12416614552) (lf 990883187016384526) (lf 12416614552) (lf 12416614552)) (lf 122609976533143) (lf 141304359002337)) (node (node (lf 6107127827) (lf 8486340039101441851438) (lf 6107127827) (lf 6107127827)) (node (lf 516145) (lf 1153018271696814102) (lf 516145) (lf 516145)) (lf 141302345474257) (lf 3260741)) (node (node (lf 3154468899) (lf 927853679464792140) (lf 3154468899) (lf 3154468899)) (node (lf 6107521091) (lf 990895283926171696) (lf 6107521091) (lf 6107521091)) (lf 8389533805) (lf 3473789)) (node (node (lf 3288719405) (lf 846773493613166640) (lf 3288719405) (lf 3288719405)) (lf 123709085556881) (lf 16443416757) (lf 102266661453876))))))
set_option maxRecDepth 524288 in
private def p22544 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x194e3178652811f00bc047408d805e023209ac51902690c6e28b831a81bb00c406e40db8062036a06cc03101b1027601f809c814300fc05045318a2a14c2297c031183d03a602080e881db010407640eb808203aa04fc03f013d026601f8098813700fc04d4091805e0242073c04101cd037e01880de8a5b1454297452b8a2a14b2294c5150a550cbe28a8528828f00cc0a3414d806605320a5c033029500d601a832e865b00d41964333806a0cca198c03506610cd601a8334854718cc15142a58c660a92153c633054d0aa631982a88caf18bc32b46558c5e1952328c62f0ca1193e317864e879f00fc1e746898c4e25ca007c689001d244e04c807311d701d42bd48b391d6080c10288b291d7244c0ff88ea99c70d4c28b83170bc531862f180cb18c1338620d841d004931862ba857300f631825fccba5060e2e0a388c6290b4a0f243318bf90e210f3e05383cf19b9337e18a835099bb01d404d4cdb807e010c0fa49738c5618b44b94cd98b1204ec0cd4cd7860e2f1a65ac01d071232d266ac4150899334e07c827a99a30e041f346df802a005c08346918d221b7a667c5ef0b0a18e63138638999b1b643be4ccb86fa30125b1c15116c518ee313863a982306046084cc988221334259470f8eaa1c3a663c4cd0cb533163c186f70611330e10e8238998305f41588ca0997f086c1378264984330842e546c18f0e1b0265cc04b1972021265ec57103792ffe60e86f08e831d543a046978eca1a5c02543f387e62ffc0254cbb81e2017a3adc77b0eb6172a353c7750d4d32e634f8694996f03cc0734cb586a60faa659c2670f161b663b686d88ebb17dc394c76d0eba172a367c77b0d9d1a7e3ba869e8d6b012c09f86b50d291a6602586990e512ffe34b87650e29042e5ff83088213042c00c8108996330142f8854d0c6d114614786e90971112622485d108a11d1631885b30e891ba637486f90e7132be31886190b5619da656c62d05ce31da64cc6171931313e3178c4e9917322c33b47218eda1c82655c73d0e2132a6056805e994f1be437447438eaa1d0a628c62d05ce314232ec6290cba17141454ca5983a1dda651c7770e5f1e1c36f872f0566309a650c62d05a23142613c62d05aa040c64e828d0abe309a64fc05d042d327616a8c028e1b1e1c386460d8c1a168432d4c9b814a026a64cc0e304d5325e5fb8c9582f20a12649c3810761324634c804a991f10442314c8189323202646c63305e619ea348c6910d7d318e2cd8c62991717641514c898b36196a3a4c7490ac1321e30d86748ef3189c307865e8d171a2c3bc4c8587de16e262ac62b06f6162c62a4c83832215ea636c63303220bcc2d9867d0bb20aaa631c62b0f0a31b46314c7598ea1c82640c415091131fe319819105e616cc15185d90cf931b6397865b0d2216ec6364c7d8f0e1cba631c62b096a12cc2aa8c628cc318a43304c7b8b4a198263cc7790ef61bca63bc6110cbd1e1631387850f121a4434587770e6212d4259854d0b7a18da254c0c101d912962fd844a8917129402d84a88427105c20c80248423084c02a8210890f122c2eb848698eb1db43c54c7387120e1c0124c718c5218342d0865c8a47143c2914c6f8a2a16b41a6861d0a611d1e1c08c588e8b0bcc33b47378d221d142b046c38ac2074c3a3877b0d851a36346873698db1ddc31b4c6b8b163066268862918d618dc3bb86910e5e1e1460c4c6b89a20df42d286290b7616f432d8405096131a63bd873098cf0e141c18024880b10143984c658042041a18cc079063203240124c638b86196a630c5170a320092385c7550e15317e25f85910ca931763bc877b0ea12d460b6816716a1316e5fe874e98b3165461e4c57897a1a1262ac7890d161cc43c286910eee18dc2de84b098a7166c625c6290cb907de0c881f68d8f312c3c2468f8d1e1b1a13fc27f0ac1314610f828a8cb718a432d4c4f897a17ec3274c4d8e5e312e3c387768d8b1d543624c4982b216bc0ad46998e9a1a62623c30f06a10986019816f025e052a12bc2570ba60982622c04302e2077c0ac40bf817e02f42f14471844a0a8a234c46908e2178a292c5150a4a15ea621c12f02913106022831507020d3a61fc36b06da0ec261ec633031615ea61dc5ad18730e042bd4c2f830e30ba61bc04302e6017a61ac0bb01b130ce17a85b305ed30c61b683d1080d30be2d781f4985b145431886190bc5022e017808a8d6b1dd435a4c2b82de010c097815a8e071dcc381463f8c4e30a425a828d0e5e16fc34887770c7d30a631386df0dce1a4434687770e6e12cc25a85bd0a9a18fa613c5c9096d3096314861105e2198a611cc230c7e1ddc34886df0eb20a2c2ad85ca9847152c2a785cb051630863ae876d0dc5307e05c80dc983b1e1c36f44058d161e22200c40100ae1012607c50d0bee16246074c1b844a097a60cc6290b4a0df432d85c309611bde34786f6982f040c1484c158c7a153c1454c0d851a16fc6064c138f121b863bd86e0982308741454c0f82761472606c28f0a9e18e2605c6290e5e1cc4348868b0eee1e2431b85490cb509fe3bd874684fb09fc02c827c9813179c2c58638980f17b413b8624980b18ac20784b0980718ac081828e980307fc2d382e1061219745ffc6f117fb1e1c3c24bfb8bf6195a5fcc68d0f1d2fde0298059042d) (q (ReplayFast.packedGroup 6 0x365a358c40f09651a3e2d982f30cf90ce6190851c84e70df42d483ca825709d43124101896612d4207837d132d03fe07f84f30d0d03fe414888f09c2138c16d88290d1e12ec09580ff02021e943d4884f10f6218407186170822332439986d90e42119c6478d9b066e0d6c19c86190b5614c40a7826b04d208841398912825720a46c787330e721a3439086b10f0204ac1798caf0eb20ab446c84111b35236660489888d1f35ec6cf87330e421a3c43787f910c2366c2f8837d012618642d58d86825704ac3fc468f8d1a1e04399872105e61d64657860b0bce0ab46ca8639057e163446c8d9d11b904ae43d80e30256024c43045618d1e15826d9c6370d8e197a6d8c21f185136be1fb8dad8702351e2d68d469b5715642584da980d200926d3cd930965369625d884e9b47179c31b4d8d9b1a12d26d0c5a51849367607184638922118a6cdcd9b10f621846ce88989b3f12c41be88609b2b189c39987211b3e086c2f98d951131367e6cd8925125a24e46cec0e30676119a6cdc6150c2e270a6ccc0ef01cd365e2c688d29b2b143c30a87289b27040c41e4d918f0a197a6c7c4b509660dec20889889b1b0df41bd89829b171c643124d89812616a40ea4d878b521cd434686c50e1e1e041e58637066e153c298814f03b1361634e87769b071ba425a4d818bce33ca6bfc0e3191d35f62bc81be9af7104420789ac9af3038c30b8c8e9aef0df404985a9079135d610f828c985330a41464d7381e603aa369c6d30b9535c61c084e68eb316cc0c887589adf157c25c4d6d83fe0c226b5c415089535a602984089acf089412d4d65852e04224a8c9510c3619f26b1c4dd18f535862d988f49abf0b7c0ea4d5d8582195a147c2b102fa0a3a6adc5b50af50a8e0c582a29ab308942f14d5783220be26aac68d0f1e197a605c6051815354e3c4868b0c6d35462c285ef0c6d353e03980a09a9b062c2384d4b832a065c1094d4980da022a6a0c6051a8134fe2078d3e9a8f0d341f04c7b85c631ea6a2c6190b5619d2605c5e71815350e2c682bb0c71302e60584b10a9a155431b86c70cb534fe2f88763181612c43c48d3e9a830b8c32f4c7598ea118a69fc5550cb534f636386389a7716bc1974d39829e0cdc2984d37861e0d3a69ac11108c534ce31c8ca5994a0a3238dc32108520e4c385871a9a6318246878d2f866e0cba696c4bf19f934ae2d5861906de0cba694c7290e6612c2693c5ab0c320cba692c415088d348e0888b169a4300d42234d1f81ce00640504d1d98d212c268dc3230dde012a68cc76b07c9345e03880989a2b030407880e69a27107401083509a23092c13e4d0f8822124460284610e421cca686c1630d2d342e0c882a29a1333fc25a4d078aca178a682c0710141340e05f80d899af335c5ce4c7798ee1e1a680c78918d21e1a67fcc4d0c711d8e634868b0ec533f62c8864e8d331a6424b4cfb80e2321a67cc071013533de1fb838107c131262d98c4899eb16cc33d4cf38b1618da678c5e719df162c6648ced989a18da675c0a7013d33a6387873499cf16443284ce58b62312266fc5910982193a66ec46f095933262088cb986f612c265ac5b109c619d2658c11b14dd322e1be84b098ef10a43808732982f0304073441d890e121420e80e6982b16c433a4c11814a027a1f1c56f07c530365e3862317e9300618783529227003c349478786f630123bac0271971114631684508ee7189c611476d8c4e30523b5c03f12251d9600a8cb48ec7189c65847618c4e30323afc62918011d663188c8a8eab18b460b47538c5a30423a6c62919911cf6078827a8e3b18a463b428f8c5a0a3a067c029019d04fe015813e828300ac0a0413d805604f2192c02d06490c8e0168322864f00b41934083804e020a03fc02700fd02060138080810b009c04240d38052034a0a9c03b02a5035601480d4865300b419440d18052034219fc03d067d0d0601e8340867b00f419e4345807a0d121a1c03d0685197e314865e8d3b1e1c34e47078f0e1c7236ac7870da91bfe3a686fe8d471d3435146fd8e9a1c1a37cc7650df91aa63b286a88dbb1be436e46d38df21b4a358c6f90d611c9639e87248e931d543a4473b8eaa1d4a38cc76d0ed51b463b686d08e031db438c46ef8dde1c02396c6ef0e591c5e37787168e131bbc38442238e76088a364c73b0d911aee39d86ba8d6f1cec35b46fb8eea1bea007c773001d1ae63b986b88b971d8c2e5474b8ec2172a365c75f0b951a763ac85ca8ac31d2c2b042238d96088a025c69d00951a6e34d804a8d2b1a5402546938d26012a3bdc4d505d6040c14685c90c520a3c2af85c50aae198c398c7890ef61cc425c4c7b8c5231ea145c62d05150a463168290851b18b414646378c4e18da31ec6270c7930263138c088cc718a433144b58c5612d225cc62b097112c631584b0896718ac25944b78c5612da28ec50d0a3932de0228cde993700fc66e4c8d808232da643c03f1935317e2d98c8c989318c46434c47808631225fdc62f17f5310e0228c46895301042544c358c5e317a238c63308e1307e0b78c4292e700c461a4159808605620adc04302b50d4e022835286a301141a8434f808a0d3a1aac04506a919e631886788cef18c433b467b8c6219ea33ac6310ce919f6318867c82bb010c0ae414980660522155c6330555) (ReplayFast.packedGroup 6 0x113420a841f883203a21a3c05b000a17fc01e8aa313da27ac05c83471522090c7354347807a2a8c1b787ce808f03cc23b8e6e800b00f45518347000a1f4c5504005883e297401e8aa30f8e11dc554803b1502109c00287b304c229f411a8281152100162138453000a011c11780d31ce31abc3968496883f00f455187c708ee2aa420f852f04a639ca3e9c30f06610d1e01e8aa30f8e11dc23f803b15020d1c1b6836b18562a8453e851b0a121f4a3e3ce7115521f1c02d805d0c460a0c54847c79ce22aa4076841f004202e452e8e7706622a8421387c70c46146c548825114f939de01d8a811ceb0a04739c623152139c601e8aa301e639be1b784aa8f6b08d428d87b4883f00ec540803d154627b44f5841f01e611dc1b78e6d81d20084712852706a539ae24180e88f9f188c554441f80762a0401e8aa313da27ac73484830f9e149c712841f0bc5120e23e84830bc539a601d8a811cd204cc7358ddf152139ae18382fd1516311454e4e6982e205cc54583071521399e35380ce8f9f2aa401d8a81007a2a8c6008aa1185629f428d87c709221f3a732c17302b5398e05c80ef01d1337e2fd8cde9cc302a40454e5f84c214a272ec0f712e5362e20884b88e3b0b7438e82751b161e2a72dc611189539660bb814c9b73145430e84151b71395e09d86d29cab183c6d9c2e31b65394e62684b69ca318dc6268c8a9c9f007c0ac413f82ce04fa726c0f101d5392e1a6861d0909331e3078cc69c9313045fd4c3b8a2a30ea723c1031689391665387911895390e16e8c4a8fef1fdc29b87f89c83312c2ab828a9c7f1b4438c872904761094312419b840a066a661c27719850a262ad82890eb51fd63fa87f89c7b376c6254e3b89c6351271cc27d16e51b4e6f5821b0da538de10d869c9c6b166c16b87489c67040c0718ae29c6309d41688cc117ff2ffc1844e2f840a0c22716c17d051538ae33f8c4e8feb14ec3fa4c9387ee324a714c2251836096407a80da9b4715fc6d14c5b98b6196a713c2b30c7937362008409014e0faa670c01f00320394670413d846a04f2620c353069e31046e64e25818a030c2f14e2380d2028c045808d1be602641ddc3810b6a1ad21d9c3bb0ace0eca710c22b032a0aa2140c0f102e60a0235ec52102a60d0c38486bc8d93009c34946b3804e00e4059853d8d2a1a9c06843e98ad215e41db43e387c60fa229cc5ab0cf9082634d86c9041104fe01d802b025a14e40a986b90d661a4c29e813e9c3f02ac2034e1d80ba01642564e1b9c1a1022614c059185133462d88cd09c3317342eb844a9c2f158c2b783b68d6b16546c34539805614e429986b49c2b03e41414e1381823232489c35d0d2d17ce02e8214830715fc2f982b90c7105fe1b385b703a605fc0c189129c23159c2bc81ba9c1f164c2fe86569c1b0e6c1d4857a9c1710c421e85e2818f031c035829b0219382606385e29c0f04c40a5424984920362702c16f02b1380e1e983549c0311dc0744dff8176036a6fec0b501a137ee1e8847f069d1ade035808c8d5b1adc3564df9880e37de02984ac9beb10f41984df380d2028c04d465d97fa307432e47498c5a17043a486e50f1a19722e0c5c10b8e37c66258c13051537be0ba814a9bdb05dc0a44deb843609bc11c476f86ca0fca392c7250edd37a62668c0a9367104420689b29bcf15246254de58d3a1d9a3b9c21f0ee5378e07a825e9bc3016c02e82829bbb01546ee4ddf81e20a0a670cce109113776029828298030dac6004ddb8e321e2a6ecc2af056e1f6a6abc2a91aae0a926ebc2f1105125e60c58dd312f1375607b80de9ba7174c1544dd1845a0aa26e7c2b9102137362d6857a9b9701ac0834dc980e2041a6dfc5fd058208943288569055103fe07f8884993b0b6c64e4db785e606443a285d90555369e2f3863a9b3b10346ce43398b0e0ce2146c21d055e0a32614c053042903fe07f888f097a12fc6d38c290d1a36dc4504db183220aaa20fc317083d341e68386509b3f181432f4c2981fe223c25e84e109c630a26bdc0c9083e00740834c29985220a264ec0e30c2e3702614cd9f0e661c846bd886f10f625f630b8d9c8eb30bcc3ac49798b260b0c3284101843e038c30b828d0606099a07fc89f111e03fc08087390d1a329c3c089791b6225f464e85bf020630a26d8c2e31b7d32761598d95193925e644780ff02021ccc39086d909c2138c4bc88289b4b053c0eb497985b636c44b789650822038c30b8467066e0cec4bc86190b5614c40a7827504d103fe07f888f1b9210844508da505c63154635877910c2137c43d4dc9898e0e344508da51b8f0b8c3b18dbf0f121a343308555180936966d2886e9b8b03040744dc382262a726e0c26f0436099a6d8c2db020636c26dfc78f0f02198432f85490b7618da3b0c10305aa1d82614c2b305aa30a23b0c2b30ec136c61598db09b7b164c3284dbb8c0a36ca6dcc5ff0bc5171639c868d194e1e3c2e24db78f1e36d66c788289b4f367c6d384df1af5369e258837b109d364e2d6861d069a0cba6c7c2f10e39363610d87288203040426f8da7082235ec4b784bb0206363a080c1010976364c6c64d9f9b3e103c43745c585d6198432f85570b8a0a426cdc5f10c75365e2fe86509b2b153c31c4d87830e15ea080c101020625a4665896491b304ec11c47a98b16))) (q (ReplayFast.packedGroup 6 0x2c941b480490162005c29e803d006e045c5bc8a83170211fc73f401786d200a402480190042108400b805706d62de448983c10e2a0fc41c68332802f2dfc0608b2506d200a402480211d7e070c1c68a4100ca020435086a512261c5c5bc83f1077a045c1a7847f1701004e5608e8501822c9400a8b7d06d200a402480b10042311c520806519c20dc400986950a7a1a7c7338ebe8027005c0098021007a00dc5bc8a8307a6029c1a780e500bd338674280c5002a2df41b48ac1009202c400b801300422ddc213853d007a00dc3ce8b79150611341b683d3014e173402f8dfb19c20d3a623cac1002a2df41b48049016200640558c4716ee109c29e803d006e2de437f8a82988f02ac6234e8595e600545be8ac106d200e401480490162188c6488b690d563b440674e758e12012a623c019188d399e1c68080988f0e8c04640d381a62e0200ac015010b2de41b78021188e0d3c0428ec2988f11dc237824184822bca042c3db1702047457984771d5100560428b7b06ea311c57980f31d8a0052623c085095e2dea39ec0ab1ce912be00c811d1d822e04541827b87aa029c04d4085807a01241ae8ac10052324435589130d4202c4010827b00b6014c07c8b69095e2ddc29e80850842311a042cac10162007c01080cf045e08d45a58147033202145208ea716fd12be5608029007a0d7402486950df60064257427b958200a401e835d00921a5437d801904f600541b98b77095f0c347648325007a01241ae8ac10052324435580b1003e146c5a5814b045e033a13dc03d00920d74560802919221aac0588057095e1cf457980cf045e04745c084f704f62fe239ecac10162030459280cf045e045c5c0873d09ee2fe2257c03d00920d7456080b10a7a10842574c47871a0cb2396cecf0955011e23b8ecf008d1bfe1e9809a8387109c75f83ab16ed06e60dc856903850f061de83c11d95149e02480b10032109c29e803d006e045c5bc8a831d9a2e02120c11d1701034e7428ec2809301240b68b688093059c5a5801f02be052c0af801f02c62d740ad81671696005c0098019188e084c210804901622804501822f0452035c1208db91582149c0698b790d561abc37f872d1cce2df407c8eaf095a015c1b9837516ee2dec1868323071a3ad47634e679cce2bcc0248eb09da308bc13e4eb188b6125a623c27d1da62de47338af302be007c0108c4702ce058c5a58b5d049e056c560861d02923b445be8eb10b2a3b5476b4eb19cce2bcc00f81671696057c0b18b5d02b205240c38eb1037d3b5e1998b769dab116c21385471359311e0af816316ba056c623832e9da7399c579815f003e28045018ed304fa08a40b18b5d02b6149c2f180c902222c92769c27d0ba217345008a030482059c5a54ed182be3852767ceaf09593b361ed809a9ccf05b47668b688e0b399c3824ecd81e2057c1414ecb81362a0a764c38d07223b1e0468a409d8b029c761ca831d8304640898af301822c9275fc421084e0cb45bb4ebd861e0dac1964ebb8722020275cc06501013ade30d84e51d250cf61ac833c9d6b0e445bf843716ed3ace1b7834e9d5f3abc5c084f717053ac65008a030232388c5414eaf89323aa2756c06901460232754c117023a3aa2755c0b901d13aa65798e99164919ee2d8867a922700f448940158026005c02f40118022005402f4251817e036a120c2510482178a738ce251ce10c4618880349d4f0eac21b832c9d4b09040a54ea38b5a14a2750c0c9021901b6036806f0af53a7e2398e988a7b00a429e4e9d897a3a6e2fd86529d3303cc6e24e978146022a74ac3750a021022749c5b10cf939de1f1838107c2385c2da8e768ea70abc16987529d2313943474e8f85ae05f432e4ce589ca3392746c61105ba09bc0858c4a9c1f0b1470743dd87ae0f742bd41e783ba079c2bd4e8b816a08d40674e7181e611cc07440238046052a068ce7101a13a261ec8c9a9d0f007404e4e8587b60d3a741c3db19f13a060298057095539fe1b583db1a6d39f62fe814a837706ec0e080a9011939ee5fe865e9cf3028c73bc069013137be28c8dee9ceb0e9c0464de384fa378c14146a78d2a1a9c06a4e7383c60852026c015009a0232736c17905052a8e034809c945b0dbc551428580b60a12503ca2d0b6e281a4edc51513b50a1602e82849c0302ec06e49db9c02120e29b853b112103be077848293b327644eb853b13b5276629a853713b139ae60e86cc9cd30ec400c808c935726ac29a89a89c0314546fcc8990a6a224a554c55f096d2a8e28a851708de0d4a550c371006929f61ba8df893db03d406f49eb90de1f3e436853310d51f1e407853310191ed61b880ab074610223d9c15b03e50d1e35c86928503166c3028c4a800b00e4537834700762a041408a910f9e00ec54089eb13da00f455187b30a4e001471287c6800b00f4551803b15021ecc2938347000a27b44f585d3050209845488a7d0c462aa4705844115421ed452e47b3807a2a8c01d8a810f66056c00f87c715520d1c73a47c781e638023d9c03d1546017402c87b3155211dc1a9802101d11ece01d8a8102e639ca241c0b901b10d1e01e8aa3068e27ac4f680050bfe39a42414347868e03c407987cf15210d1e1a380050bfe00ec540803d154627b44f58e6c868f0d1c01e8aa306de0dac02d80050bfe) (q (ReplayFast.packedGroup 6 0x38fe2f58e3e827f182c09f8cbe865b0dcc1964ee5822e1e1a771c4e31d2536260c48d889dc3159c2bc81c097330e045cc447f840a11fa76fc103110d1b9e207810306f61b9c6014edd829e14a21c7c38f0b713b6e15887ee821f00740874ed982422a12231c60908c53b5e1fe8330932716042be89929dab0fdc1c083b6821f00840874ed38192043a6c6c60b1b193a9e7538e6a9da30c145324b0f898e2ea254ac30314cb2a54587812114c92a5608e811915292a3e5478b0b0242298a767c11104cd3b360c58225057e0aa2765c89f1d9314dc44d4d4d857e3532763c11116013b162798ba89d87039c0298d169d83103c269837d097132162ce8c849d7f134c3c34eb9824229825ccc3f707cd2bee5cc811d15f53ad65b8811d15e13ac613b88129d530a9c152857103221764108867d09e62e124efc22504222fdc2d9868f1bfe173475449dd93ba14d44ef4eaf9a4e226a754ce6d177e0972753c67f1d4b3a5c44f43ad873a0eb42bd4e978a7622526d8c2f31b611856287861502a2280a748c40f1d1f0dec25b4e8d80da0232591cb23022e2dc20ddc1bb00d60702742c0a901213a0e2b1856f076139fe1b98330861b0c341544e6b9142399e29d889698cb00746324e5b80961c5c1f84e498c1212443124e4580ba12aa68cc0ab008d2efe01981f303f62ef60ba874283e307cc0f885b519f12ed62b885750af23462583c0f301d1284e5098a110d39117e5df8b0708be2ed25d8c0c9020d2b2e5de8acb084e2ec248fc27704ea247a718c0ad042d227644e8537114108ae1158d3d055506762c1819c9c5b18ac207875a8e87029410b45238e86148a3bcc2e309b61de20b2c2dd02c9388617184d50cbd386e17184d50cc134766638411099a34743c44e0980d6023a489c4bf122537b61128e090176306c6f6825a9c130894714814900b205dc06d825a80f301e40834e058d8a1b6a6fdc19108e137de68280a100e60aa22b0c5a903fe05ec2b04df5899e2c826f1c4e1189136863088bfd183a312c2ab8ca09b3b378c12c4d89828604d22b0c37d0ac236226cccd3d1c410ad6157813b056a39ac3a94d978b360adc1028e8c9aef0adc3f04d59856618e43bb8c1d05ae184465085571a6d2c963bb85571649354e26a81030cc2197c2ab85550b86114269ec01b003e041a684c37b1a1134de69e8c4a9a1f13544d842b5843a0ad47164ce38156386a5aec57f16b91c76302871c99c318246874cc5808a338a5bbc61116ed0eae2bf83aa8abb0ac474740b981723662144c55d051117062a885c09987185c6ce4c77881e31da5bac21f16e905962cd8e5a827b059409e40ff899203fa520c0f31481311e1ea8cea86870b041a14c4382ee3a9260fc61b1d2125e616189788f5315fc3d4490589ba3682051c0a3120901a60348e96800b00dc00247d386d61f4a551c0a3154514e630c853897ff16447244b7d86d634da5bcc36b188500ce0198c1e96ef0b9c7228c5096eb05f4173828a85a70abc10182d2951f046408e8a8e83070ae41018cc503052d766a98e5a8a4f08a429346e78dce1a3425b47538bda330a169c2d317fe1d4a5a5c4d31aed2c9660e828a95e70b146cb4ac189a212d22a4c5490a9e37c2541c5af0a55290623c80e894071d6c36b826484a703d406f825304a12806055809093530dd425549138b22195a482c0691be616d404c452d8c3a14b2396c0a707aa33e2191c56707cd0a0e0bc8c290505002601686f90d2e00241914703814a345a35ec23501a91a9603c80770af51a7e03c838a8a4f089c0124521815a100a28dc12f1c0912be3198d5888ff0ac471843c1844e08a463943bf86f20e4a1d5c2051a860d6e62e85b883f3015c6fb41f183f215c40f843578b6216cc2d58904868711c42fe830d8ad2195a062c7910cc1005e00b83b0810b145c198404780d6022a00bc59501160eca009c013008e114c00b8af300b203aa024c69f1d71011e009808516fa011c0bb8342808f03145bb808516fa0c345bc8047002e2bcc05c8ac100520304592801300ba01240108b4b06ae3afc1c68b7f0756290475c86a10d521a5c745803b16d205cc5ae4357810a2df41868b79008e005c57980b9158202c406840c5818a0c345bc801715e611fc5c080c1077d03160428b7d002e2bcc05c8ac1084e0c741868b79018a004c02e802106ae070c2e6844d0c462da40bb8b4b0a3626a21abc08516fa004c0b983438c462da2042c30d0109011e00b8af30026016402e8369008e2df2186c01715e6004c02c805d00422804501830d06b60d5c5be8b771bea1cb423c8e24861b005c57980b9158200a4024803d00260d0c5ae816f169605cc5b480c1061a2c921a1c03d002e2bcc05c8ac10052004c02a804900323b04541809b077a148473a8342877f045c592430d99221aac74540d3813602641de81c50d79005e00b801300ba114c02c80d30e5a2df20e1c34f1d460d4a064c0c91c11034e00b845300260174010845b08b2034c5bc40e5861a0cf2032c3bf0679005e01c801300aa012400c8111164a02ec5608029095e2dec1b386930e06047408d8ec117022dd45418d1703da026c7418b5d077a2de429083428027004c05d80b9164a0444579401586de017a009ce8501822c9400a8b7d06d22b040098b7b002e2ddc29380530c460a0c5b440178182) (ReplayFast.packedGroup 6 0x103c724853707860d5c07e88cd18da23cc46a88a686af12dc259837d09920d5c1f888d1059e14e433e861b129d0fc645d88a7183e22e21e1c1c5040608441e1866f09e60b7c5c243c39d4e0e3434d82030afe17c431b877f0e76167c2dc853b0a6e1ddc63e86c5081e0fc464583c31152255a1f8c5451d4e17c42bf86370efa1ddc63e8701081e0fc438a86a90df2045c2588b7106fe09f4192822f08591a6e2cf85f10afe18dc3bb8c7d081e12dc259855f0fe500360ea81d31d4e230446286b50be2103c2bf86370eee1df43dd827904ee1c04463838d0c4e14ec2a286230c4210a421580b500961a6c377800d064910b62168223816a033a0bfc6190b5614a40a7859f0a7222a4167803702fe1a6c006c511001a088c34e48c7805200b421648c59d4e17c42bf86370efa1c6472487770d6a14dc63e8117199620c441d8d93106922a62d586190a7214a41678da48d6b17c42bf86370eee31f420784b70966157c1bb855506fa22a4207838d0be215fc31b877718fa12dc2aa837f06fa230c259853706ee132426786b4918717c42bf86370efa1c043bf873b11851ad629d86b48fe717c42bf863704061dfc36287f29183074c2ca81d51d4e17c42bf86370eee31f4207818b118203f47668537118a09dc318891b1876231c48a48c58be215fc31b877718fa1df438c8e49118a233626484e309c2332c4a348c581fa062c2ca85f10afe18dc3bb8c7d081e18c463688c511e630ec47888c789a6322a462c0fd1d9a24fa460c1d30b2a07541c68ea70be215fc31b877718fa1df4380877f0e76103c25b84b30abe0ddc2aa837f06fa132445485371182230e29d82030a8a188c46248c186ae230c4608c3c915317c42bf86370efa1c643bf86c5115123162dc871388520c9437d871307e1230e1ab8c3d0a2a23ca454c5371c92132429d86b504061fce0908d5e83ab074c75385f10afe18dc3c186f70eee31f43be8719081e18d413a853b1c9214dc0ea87f3119a23ec16588fd115223dc66588ff11860aec5d18ee91701230e46288c71b26230a47fc2050fb523f616c88d10fb522a645488ff11ab258c46848cd8be215fc31b87830dee1ddc63e84c909c6138466588cd11a923ee3f980fd0be215fc31b853704ea182c63687f501fa1e0c37b877d0db2080c16c88d106120ab40888ea90fd609a4334866d1db923e626484e309c2332c4b047f38fe6232e29d88388fe703f42f8840f1d9a240427985f1081e03f4766857f0c6e1ddc13a827d0b2a31f44a282d9022e12c45d58a1506ee19b461e41d58afe18dc3c186f70eee31f43bf86c5096e12cc2af83770aaa0df426481d50d6a1fcc47b88ca8fe713243fa82f30d1e14e430d89be8d6b0d5c31887f311961ad428a8974919723e447d8d9311fd1fce1ab87f318b223062ea868e83ab080c16c812103a91fce1ab8c590a2a243a0e9cea703a6230440c81d3118225044b585f10afe18dc3bb8c7d0f0e132407e8c6d04220dec2108635098e17c42bf86370eee189c3ec87f3040a05ec2cf8a050e6d23064a085f10afe18dc3bb8c7d0efa1c6413a860b1c92189429b848f11821e1c66588ca9183108431a84c70be215fc31b87830dee132447e894511ee23024a2c0fd18da1fd247ec77f0e76080c2cf88fd0b7125062f8857f0c6e1ddc63e840f1d2212dc1be88cb0a76251247ec3ed0a05074e2108635098e103c2f881d311fa24044b5881901fa17c42bf86370eee31f43c384c918da1fd429b893f8ffa209c13b8963030524062bf86370eee1df431382750c1609f45088a131b1a08643ff80fd03160aac3378117178523f607e85f10afe18dc3bb8c7d0efa1c6476688fd0a7625020e9c5f10afe18dc3bb8c7d0efa103c3138e91096e15640e989011031074e2f8857f0c6e1ddc63e840f0966132425b837d1d221df438c8981127e0afc63f81d2930309d429d8e490a6e261c4c08d93131d25b616788d092d717c42bf86370eee31f44b548f78b66132447b88d1059e14e433e861b12d923de46388c51b26134c46148c18be215fc31b87830dee38bc46088f705b22342717c5f10afe18dc3c186f70eee31f43bf873b0f0e132471788d1059e0b6429c88fe9c5f22a446388c50406167c6c985b907de230a468c2bb1c5d232e3c186f70efa1c6413a8e490a6e232c466c2bb040a0b6c18448cb919623346c988d092d73b9449f4963859e14e2480c53b1b1a248247ec2750a7639244ae896b0a6e1e1c4ba8d9309a6258a0e9c1d301fa3b34480853b11f9240607e8ecd0be215fc31b877718fa1dfc39d853b0406167c29b85b912ea25743c383ef12c6364c267896a83a717c42bf86370eee31f42078e91096e157c2aa81d30a7625720e9c77f1a9a0b3c334866d03a614ec48041d38d8a14ec10181d30a6e053c294898e9deb040c76046e982063a44374828c9de70fbc1df4ef18c5a087c660861718413bbe1688d749c9317ac72446078bd6181a086c06b02193bb66ba84251dd71b8c25b85590e513ba65fb8e6c9dcf103c4444d898d8a3b740e946078a1e181c716476f8ede0e4a3a9c2271b111b3e2d586190a510b4e2d88b98827f0b4c15782d11aea1b8c36886d9027e1d4a212c62d0e661ce43948ca70ab60a42144c2af043a09dc16a85eb0c16044413386d70dba1b843678771194208ec31284250511)))) (q (q (ReplayFast.packedGroup 6 0x18b42078103084a12e42acc55f0ab230843aa442585ca087c0818424941f1814644474d8e9a28162028cc6927f18ac32d878b127e1e224efc4db1a69275e17485a7030237c24dfc6770cf216c427349958ae206fa4c8cde70c6d263e5fe8c1d1c8126366768cca931314ec4eb49878c12124420687211a5e11824c1c33b19c1260609885e292eb186c2f1496d8aba1afa3afc2770c0a1d7a4b5c2450bc51cbe63c872e92030b8448049639c421354680496195ea04645424957855625462ec867c8d87143c2d181510d85171608184d50b8a12ca374c2d50dd1253e2488bf2928f2b445f9842717c92516202894092872eb43248ba892831344665493f8e5231a46d545cb8c52172a48dc5491ab123be20688ee810f17ac04349119cf61d9a477c8ef119b18b437088cc921f133469f49018b4e312a47fc59b0afe34da3afc2b70ebd23f62028c8a91f70b5c302862904ee0874157855b1c7e181e37186068b97156c2e58729194e181e3c58e408b8331c430387888ab7156c2e048f982422a5a47bc58d057634da47ac4d51a7d12362e8848c91e71224243841b06a1083e0b8820e91e318c42d98c8291df1da472445f380ae17ca473c427176523565e289ed15a11ad635a82aa91a30a742bd48cd8b8e1d6a043c40f010d1cbe15d872e918b0e041da445186fa040c16a84d308a1230e1b883349183040c74848bd8d4a041a45dc62d0c160b4410f8eec91731a9476948b7801a222e445888e91530b0c151488b8a76222a453c8e70a6a23a23f9c12b0ece182c71b47c18c5a087c3058de502551efe2c989db1b0d1eee5e8864917d11ee61b983348dcf05f415882d50dcd1e0e101859f0b711dce30d84848257182c0954463881a118a043c2b305a2021a397c2d91ad91c5e15c88148e2b31346a84713876e3b5c1dc46c58566189c168821f0c2e308a35ac18b0599171e2ad85c7051514c60818888896f0dfc5b7400d9d4e18d43408ea7001a12dc16a85308d37132c6654531856617c431d8357105112de00682d51d4e00342f882b30afe18e41ab87770e5e20821abc2b306ad10b602180450a610fd62bc81bc86af1ddc60e877d0db209d4305821f1d9e3bba043c60b0ee50036006808710790756100877d0c75021e0068ea7010e10b431a84b70efa0d5c16681d51a160864414827d07e9075631a8357059a12dc3c186f70efa07542168627042209f4354869b05fe2da21f8c2751c910d5e11284b70eee31f4216842107e206446d8822b01fa1ad427183568d6b08946d881910b6614e44ef868f03e61734615815b00b205cc6ff825c87e30fc4310c27510510fc625b87830dee1ddc63e877d0e32075472483f10c420b7c48646a984ee09d448e469b8612283c0e38201117e07fc47a46978c361384347462185be242475b89070b33134c665442d859e0bcc414827503aa10b425bc1d51b3510b63c186f707e30c243f681ff0ff1075615d87ec838f23bc0ff88b48113238c0ff890c810f00347538087011220a46a685f10c4e09d46e7863b0efa1e0c38c81c70dee39240ea83090a721a3c16c83f087eb182c13a862707ea0ae4506820087eb17c43138931081e0b6c5078728811302244144357910a3b0443041d589c221ea044c0891a9a17c431382750c1609f40ea85ab0b66373c31d877d0e3218940b5849506ae0fc647789110a1e08021abc27505b2283c5d484ff174e0fd438a82010f721edc34b42018c1610b20eacd4d04fa09d41e1877d038e075433e41c78e32392430d887a811335342f886270c6a10841c6858b0c6e1df43bb871918fa131c04483571c92071c1008d6112a10d5e13b891c838f31f4724820112a2166413e8955175228441bd81c70e6d080626484e10f0e26ea044c42104ea09f417f8b0e810f003417987f91052182c13a866d059e3a9c2f883c30efe1df43bb87830e1e1c6463e86f71c92189424a808706120ae41f883571322150c31040879d4e19b4179882904ea182c2f883c30efa1c6431284951c921b643bf870f0cd219bc1678201096e18840438811197e053c0a885291131021e0fe859503163b3415f81bf010e0224083809901823b421abc2b906ad18863df898d0f822624025871707ea2d2c4c18d93132a14d44c844b79d4e0f0c3bb8c7d068e2212216c21b1c7d0fc61f88ecd01fa3a4444243f1868e24c21abc8851022103c1ab43c39aa2224a1bfc2fd17090d5e76680fd13b612dc1bb8c58868f3b94748400d801a074a13cc2db0443350c63c88d083ab0b6c76241d38a7622020bfc26704d2088401d834702a5003675381d3071a0754006817f06ae09e42f8840f0afe18dc3be8701118e1ddc63e87bb116e0dfc6028117096d0dfe2aa837d0756151472d435782fe00340ea8ea70be215fc31b87830dee1ddc63e877d0e32392429b88f9128614e44b688b682ff00340ea81d3071a3a9c1ab817f06fe251433784f309ee188c17e8bdc86ff17c42bf86370eee31f43be8701081e12dc259855506fe0df4264853707860eac29d85450c461c4a1e1c8a7117a1864347417f84f209dc2f8840f0afe18dc3be8701118e0e343bb8c7d0efe1cec36286270a76080c2cf85450a6e188c31085b908560f0c60284b7099202d40bf89568787167c207837f06fa230a1abcea70be215fc31b87830dee1ddc63e877d0e32) (q (ReplayFast.packedGroup 6 0x6446ad492f8822132c645492b800239aa492c0b30a7923ce15988f2920f179c095876911e71b843458d9519411476175851c8457065411548ef85663b6a0a9c4df02a50ce62fa833891bf17c467947bf8c5e1efa466c57f132504c60988c4281a7058c06948bb8a6a0cbc4f047298b262fea2a5c40f161e18e42a5854d0e521ccc602469186e612aa1abc4e10c360d5a243c3ed076d11762fe8cfc86af19d461986788523016c148434d8bfa34b2145c69105150a46029840282c315fc6994087810e222a09fc1810515021e0b088bb04ea0b44000800d010e04fc2f5835708ba27420b0c2b300020034043813f052209d42f5860b069a11740b0886288bb108422e84c909c226f44d98e490e4a25f222ecd450a6e273a1a6c2b3027e227a144c5811909021e09f82d10bd6000404388df13a9021e09f8001010e228a0b0c40f175504fe445821f0c1609d416881610002003409f8289069a0a442f5845d10ea312424386e1051606043fa44879a8a09d430586d70ed2099c09580e1091e142430d848706da23ca22ec4e110e90a26158892b0d721f9209fc2750002058400689d308fe1174144813e9177103c16882750bd6182c10f88cd0dae099c08888ba85230a4444548e58566329431d47c18566228a148c16105220b442f587c111bf0acc1abc3570c751f06000800d0bd610844ea8ce51c7626f44e789b30922143c3e042918522222a371c7f10d72205222ec8e50d7224ca148c1610002003416882750c16087c14882ad069a22246728874869b17ac477429182c20004006829108fe0d342718c150b9a19442c9853b11bd0d3629d89ca8523274c4e48e3b0a6a27320b0c2d10bd6182c2078290800300042f5860b14220b9c1a6828111090006173834d195a0a04687890702c224941a68cad000212f45fd859309aa09d4173834d18e232b4140860b043e27344e488e30bd2330415886e30b961b646c9826708ba26ea483c2e7069a0a044474161924a0b9c305834d18961694140892f02c212f44cb416185ce0d34140860b189616944cb892500020b9c305834d18961694656828117f6267c2c984cd02c20ac4483492f869a0b9c3058c4b0b4a216a1a6c7890dc233041a685c18fd214ec3f6434d925e0d342f485eb10d50d36492859305ce087c4c8888b1336383c57984f30c161e2c36c827504ce038438c812b091e39243c48c69069a143429d8e2d11090d3644088770b8225042438891069a21724cdc99111f61dea4c8c92f126b21ac29d886e84730abc11c492f924a164c00086590bf62fec62b865092570abc40449259d4a06161598184923714ec44f48fd855e204a476c30f006923863b487670d162ff44c8426b807600e413548db8896113c25080348fcf17f432947d5891e14123dbc14f17d223723c8c7190c0d16d631785b48ef7204429d880c8e7f0dcc227472b983e134447e46bb87120f9a35cc59315e5000615682e7030a0004443851d8ef6304c6a9449584ea099a162c555097108065bc844c830b182c2f3891a800306141568001058a08043f382e704ea087c30586070db2099c32c828701c6044408e82f702121f8c26f8b3884030b9c13a82ad043e182c30386d904ce000416281850a3a05861408c4b0b4a235a000c0010bda0ab4173821f0c16181c36c8161092a09d413382010aae312c28ec7890dc204446ba420198a22ddc653859b0b421e441008cac892b00042f682ad05ce087c30586070db224943c486e11aea108e13a8ece840313244948939126a24c4266892d02a71054100400185ce19641438001045e09c413e82f712850006156860b05ce087c2e586070e321b644eb8161030a09d4095826704ca0da40b1803908aa108c16284970d321cac00081530f61108e173821f04ea0ab430586070db2099438c812b04ce172c22a803902c60da44eb8161092e1a6439580010f6e054e35d853702a5080624c8e4a830b0ab45ba8ca70f2232b4156860b05ce087c30386d904ea04741334161855a0b9c305821f050e17ac10082751b42172c39f86f10ece0c24095849508460b2c10f860b05ce181c36c8267007209940b0854913ae2fcc0cc851d0d26082435c859b0a6e2ddc0c281528a3b00ac28e87d4840317ac15682e70c16087c49582750b96275c3038201081e103436c8265029e23b4162888508fe14dc46d8d9311c124ae2f582ad05ce182c10f82750b96275c3038201081e103436c8265029e241c47682c511c622bc46d853717d22382476c8ed126224ac29b8be9125d241e13a82e7043e182c30386d904ca053c4eb847f02fa2ddc2d085a51346266c5f48906924b0a0462585a51249307e2d284d10cc52fce305891b843e0b9c48d4be98c3a16bc29449a98a0a26a4283419f833e06ac2bd4bdd89be36ba139c09304e52f462a48d368b6b16d43df4bc38d8e35425d9c60b0922133c6bf4291843e18ac08184251dd60a42061c0c301d92eae2128ef48eab133c3aa4b818ac62e025d1c57f0c6d2e0670b83b906e2101a5b7c22504be02ec714455b8a1a36146a8434986920c6a100c27105ce087c302862d0c0e156c1004b5d86f234bc1e2498386fa260a587c77d0eee1ca463e8daa95a3389407645238a461c8a554c6e10d1636541454a158b362d72509cc2b03e50a465548290942313543aac2e5043e) (ReplayFast.packedGroup 6 0xe449247378e6e0ee23aec50d0eb918f62bf863c91cb040c2f3858b1a11108e10f82db0566179c554842311c92a6e2f0844e91fb0acc47e4a978bf61a1a517c5cd0bae113a504c1670d670d8c3594a038be215fc4c647378702101a35fc50d0e6e1afc66c48ed8642303a363c2d70566312c3638d9a86d70dac47643d3814e0db41e98e8706a127de09e89ed8d5a3a2a4f1c0b704f927866ea80b704a1277621984410bc5269641c853b107900be01785190a2e26924d0c11113ed1a5605289a08093012434a49d1816203a205ac0b50a79273e40f8001106926f629a89c0937319bc275495b92b628ba4d3c6490989269601f8da8934703dc1ba84ac806300fc01849a183c6345a4cec0f11cd9262e0b8815a806300c428c851700e202ec0124985852e0b224bfc82d125621024bdc24d13d902161b9808492b716dc504495986ea101a4a4c4e10cf1156e2ad8788928b15fc60c46b58d6a0a92191c5630645246e2088de8920f251457943eb8b620e041f54051809e0144256442d8b56186421648f786fa3472467c36f06ea0f823e2c61105ba32fa244c0b909111f062ca8c928e0b192434341e783ce1daa00ac0450029155e2c9865683b3326470281d883af03c46e241d183ae155c0e846c3828600ca331c26f140518e613e8bac8b5b164c161818b1ba6195a2adcc69085515360898a9a85171b44303419b8b060a2c0cd45498afe18e226eca950cde2c4408c8a9688cb05ec0ff86c288c331f45fe84b5096615542e18662858b2ff463e8411099a0b14663442b86fa2b02214c0dd1c023742206c2ed16c50cfe6aa84b485d70bac26e8662863f17242e185bd05660b5c2a48bd1164a18e2129c7c11081083e05b825904a6097a019c0330a5102de11785e50a9a11942d68609081a1244107862b123635442ad877d0eee1c043908c7d0a8210a4215831f016e14d434d840d099e1184382833e8673003471d420f841e1f1446785ad0672222c0068e3b10b11f1644588cf0b5a083c19c85cd0f8a14d42a647c58f8a2672467c5ad08ca12442068609041e153429a84d9119e1c84230853b066e349c4e648cf8bca15344e8858517e51196232888a8bfb2dd46a2446588ca15346a8877718fa083c47b84e10b5a0ce42fe8b750a7635146728535134616644e64465841e23dc27085fd119e351423289dc91ef119443d48e19522046458648cf8b5a0ce40068baa91772564043897a8ac30b7c2b047d18566241a3e6c21f05660b444798d3308471b5c21147159dde108e16a860b043e108a2ffc411020612e22d6c4650bfe21ba232c53b0a99098e2bc83b0841f15342ff853b067226e44e98263134a16642a68715041d098e2a6853b0672173429a89e10b5a22ec19b8d93138e18242ff89b90922083c4e9840f0c4e17946a8855b0efa1c8438c84651c92098c4ad420f867217f42a6853b13c5078605281e1041d1f16271800d18291f0e383876702551dbe270800d0ce90ce65b284dd09b613542a685fd067226844de8d93139d0ce62a6858516ca135417189a709ba18142f2898b1786233c2aa859b067225243e187c512fe0c8446f877f11c2150c385876f02550ce65b284d509b613744d385e50c0a262c5e182e3119e16842cd85550a9a16144c2832111be1dfc3a0870b06720e4c01585410a861f446c987cd07e51f463e883f2919f312c3c4868b11be23dc4674bc39786262c5b284d50c0a15342f2853b1052238c17888f697872d9444584dd09b6135426485a10b36267c1c083f7139a351c4dd498b98462f0c2d0859b16ca137426a899f16ca136c26a89cd1b2626ea4c2c9851b26262a611cb6509aa153461180010a762552611c53b12e12f0e2a686051a9a0b3c5e149cf8a6a273a4d3c9a716ca17fc26e8854934f2d942a685ff134e364c29a84d5135d269e26a84db134d2f0e5e18c4a984310145794b6596ca246e2a685fd123527462a685fd0a7627425bfc00110552d96302854d0bca16146d94a9396fe2a4c0e58b64983f042435b818b037d301616e8c7110751d5667f8cca8a47185c3aa44678a46119a487c60f121d2fee16e8a14969734e42334b0f8b3619824c3cb4b1d7d1e0e3c18cf291eb133c6644891881e1614728472f8e5e350a2a6c5ff10d623d44488897111615340068d448a9b2204445889709c2132444885ab161e21dc2f285cd1a62261c2a68bf38efa18da5d5c5fd0d0d2dde3438d4496eb00343434891912214dc44948f59102181447a8b0e969733a45a54b0f8bfa2252579c5a509a2196a557c659001928660438820942316c41f049d58b36136c307865a93970dbc1a949b384060a222ddc58b0b8616ec6768cb88f0731743c1499b955e0464590499786f634724c9c205051126462658cee92fb1a2c6a8493d86fa169468e474b8c22390a1e5c70f07951c5e17188408d970b0c394468385fe2eb20eac81503aa1b2c15685eb04fa24ac42082c30d0637ac3f8813b112d1a0e10d85eb04ea182c366888b001a286450b8ee70d39075640a88890d961a0c156827d114618ac2f58275142e0752365c6cb0d0609f413a8ba50e2e0ae445147178d961c5c49e4683801a1a0a365c815111625f410d892b0c16003444485eb1082225c286840f0c561b2c3a587410d1a3a4407e8979067204ec3f8497d9116214c0068c349267))) (q (ReplayFast.packedGroup 6 0x178a040c6651c15012675b84ac8007002c01c800314722be41948af680170d9c6494009948e012401680091a361a8400588af01022912457cb63115e28fa024ca4300922ca2492c3ed06ce28dc4928a39124a2d8c57b45198a32178a525c303060e2dea504cb0515922ebc5a98a0914952af66938a9f862a0d3a54ecae7157a2cfc5ab407f846a01fa187c36b061e310254ac03d00762bb24c0cdef02ea26040a54043808605c402f4a85924a29a411a8b0894d324945744a4d952a2a3a51dca8d0236298a457c11114711e0e0888afe8df32984553811b0cde2a1229fc783153a046458b432987223aec5b186a10a7e1be419446a780521a9a359c8af0cde29c206acac517162db459f8af880ff035435586a3147601fc0318a9f14d205b43594a3b949a2cfc51d4abf807e31d251bcac5146e2afc58d8ac299270d8c5c54b3f82da336258dc16d19252ade5338cab023e046c52f4ab58426113c0658ca095172a2c08c8afe954f046408e8a8894b72a9c08c8b1a94a72ae4529811d14b529c65368a70931314dc4c44a55956a295452948af94ce29c239bc205040622ba36ec6dd0e71102639b84089157080c4554a59956e046452c48eb83fa0c145fc46c3967e044458d41f58bae10b436182128327064c47581f499c318c407486691c4907a60f482f4862f2df41a78317089d2ae6090811915712ad608c811f156933661b18924999307b428d4a5582362952663c5650ae60ed25adc16b02da058c5ad45db88f6176a660cb7f107d32fe07980148f3f183c3cf4cad9bb21ffc15887d699572b6c08c8a7494cf0454089811114cd29b60898111022e29b2649c35f16c527ae00088a093b3021c42a4823800220a2122c305060e2e7a09bc13719320004414819b8a76209209bc245105a04dc35c867f104504de1228829026e326464982190fb205f4158819a848b17641228c990ba6021c65685630b2600cc655865313d6276265dc84f196314ec42549eb897a27aa656c2450ba61944655cc99125619fc4454ca9925620b2652c2750215328619580248a6720ec299883883b3054426c833b03b1326611289a499270b5411282db102d300e271867a9727040c63e8c1d1ade300a4b5cb9318b116a61618c348967104426784b28abf02dc4b5449b8b5e1efa226c415093611321e5c0bb1b95076604985a91932076436d855f079532162e985e1088d15ae2b9856b07c90f760d081af07b9320e05b8d5c94e329c408c8ad498f3185c41645f58bea17e44064a778222046453b4c75814a017a447c59b0b4e22c21fdc3fb07f2017a42dc4cd09a2215a424c88f10920fbc42d42ef85de1fd2173c83705ce20825a0c111168131ce570811914f1319e02e8059094d0f3e0f583cf0af5318605b822505820c3262ec227029118ee2f382b30c75315e07184948037028404f801b00aa05624c3c3ef130d09464ed85e2841f083c05b805902ee094412d475b85b6086c315841101c61d6c36b8dc08e9302ec083438f8b3605f410282d7056215740ce87490e9e0e3a609c7771c4d1db602d8d688b4316843b6473f8e7e112a146c2d71896304c1464c2582f205dc0dc496d84b2089c0ac4555804e32422a8c5550aa234a2481c20503fe240a066c0cd08951a4e0148692928705d412c419d82fa166c102896d0339231e1bd8e5319e51db615982d718961e24370868b0c7616fc3b6462787de189a11ec02b005208f23cfc4db01c631d426d8c248e0309f44a1423d8e021b4446385c90479041605d8104802b1e7c00a43c18f3e0f02293c79f0a4d31463cf8d4a98931e7c63043198f3e0c6261bc79f18e52e4e3cf8c6684271e7c1094b8d8f3e30da012c79f0049017e3cf805e948f291c5c98391171925d6318897495a307e474a45db8bba175c2ed85d115a1310e73e8650987b1e7c1ba8ca88f07047c65846278b161e0a2a5c6270a9522de32c88b693c303dc4f048918bea22423b7c6590edd12563058494931b17c44c647558be21d525dac57717691d961f78764926718cc49942eb8b4a0baa19cc659067125262678d788dff029c37f407b871201ea20dc61b12910d2620d8348987702dc6b344af816e12ba12cc0b704b1097e05b825e84b702dc12d4601816e18023f9c5ed0fe530ce05b8dec81a70d740694b818ade2e024efc60f13bd2ed62b48bb48ac318ac2b04239843a08e25b7c0b716dd309e2f68d8c86ff0c1c1bf4c238b023bca067c0b3019d2d8e1c880090d420204001800b16c5306e58f8119155930560898a6a97e7044458f40a387ee33dc1f180a31c2d2f460608ec293ef06940da83de825b04b44fb43df87be0f642bd4bc3836a06941ee4bab85960b3414d825d816e0972239c4731ae52d9e07880e701d61204712475799561d5a4eec0f713ba2782024c02700912d7615c82bb0fad2a1e31982251b7129fe2ce870f07de2d723b2c3790b3a0f120e6c0710ec9072e0e681cb16cd07265438a7f03922a6235fc419020d09c610d82710d7d1a0e183868280f7064c04b807a96cb31f460e8c2680831e7c0208cba96c700b41c8835f1a352c96271834e95e7158c33b4ac18af20ed246cc4cf19e11e9e3278593058d1afe2fb88d88b13162435f479f8f4e14ec3cf4aa9816e306a4ebc21d13ad1d7610d875c82170b74102810b02c919860858660924b) (q (ReplayFast.packedGroup 6 0x10fc31881b1006237cc0dc8105017e19a461581b5005e027c6ee8002820b15942ba81be817f03dc05f824913b900c64b98071006204140c584710cd212ba0d8c4a10a0204cc00b80f71d56001c0d2c6b312e602ec6e581b9015e05141144133800e005c22085570d0e005c2198441034a14e461686cf026631120d2c4a10a02005c07b80a5002e03dc0038eab1cda293200bc017090634ac6938a97062d03a65ff8686802f069425085010946107c0d88df30906349c5be834f003a008418a80e9002e37745384017802e02320d8c1b1083f12842518007090618642d58d27062e0d3c05b80211cbe03a40dc8c950d9e05c455f8a4c873b28bc33e43559ae62ada12acddd1499093662c8108836312840d181b10352120a11fc5671af908a636f805e836f158c4ca41a58942120c6938c65069d04367078686813734ac0d44007800e01fe27b84e680370dbc1aa400b9c160eca003c0071c1e006c0d6800b01ee03bc4b98df300fd002e00d81a7035a001c33f81f90b26276c36585fb0c62002c336806d0af637cc046839d089e06dc040807f8cfe07e403f408181e63382005c67f0212002c040401b800e383c4ed85fb0c62006c334809b014303dc681409b803619b4003867f03f2383c2fd80a1021a1efc13e8c9b0136202a086c00700361b2c17a409b84ee2a3a03fc9590d65006e00d80070cfe07e4707807f01ee0364077801901362ada03fc0070cfe006c0fc85fb00fe028408681a5005e027c55b410d8b2606f40c38d4f156d028607984ad083e1cfa03fc0070cfe006c0fc8d73009216cc3df8c9b156d012661485f30959006e00d8006805f14e42d98a1280371b2c0844007800e1a1a005c1f901e612b40248373145e19f42b78e6901d1001e2518501000e1104219800b035a006c06b8247057e01fc050802f0451028631885e30cd22904040cdf3156d01fe06b810c803725cc0778df30d65002e003843308821404040824d01ae091c12a80a100fe002c2b285750379002e31885e30cd2290400d800a836b061c6a7407f800e020405084410866091c28084a101ae128c03f80e9134227ca03fcc2d0c62178c3348a4100fd028615f8108810310cc22084a301b225cc16480bd0d6a276c1944007800e028413e823f057e06b44ed84a10c6210f404081b4887b02dc28084a3089e37cc20c81b7045303a435941b780d63a82063ce0b0761028600381b313b6128425186310142097454d8229018e37cc0da80e90cda2ada050c4a1000e276c251863105920284218843d065206d43328e0b1be60a6c11680e9115d06d60d383ad0d4106a631886cf1a4e2a7c29240a1800e37cc0db81ad0a02128c05080eb0d6502865178a9b13b6140445c8a58803716dc18382ff174d001e00389db09421404318801b04fa0afc125823f07ea02847058669027a00d4010810f14822b9a09ec595076d028605b85010946113c20c810901d204b200dc007094639b2008c0b7062e349a003c13d14aa19a433689db094214042518631003606940da857b000e157c0a2841708620ecc1c58075015e0042003ca550cda006c0d2863113b606d42bd8501027a001c25182c905e603ac35980750141006e280813d14aa001c4ed84a3003602dc670812d94ce16dc57d401b827a295400384a303320b2417980eb0a021acc533801b146e16dc096413d94aa19b44ed84a10c6206bc0d0857b157a12840d48501094610840cc80a501d604f252aca550352140452c4a55800e295453482c904ba176433e8563197929a60c589570ac606f252ac539000e128428084a314d209741148a5494d314e400384a10a02128c16486b5045a2956074807f814a2ada003c4a10a02001c0da81af0b2a29644c2829704ba043c01a8a9a800f276c0038a9b145e01fc45cc631130a19b414b825d0abe1a94750407f800e140425084a30842066429c8a5903523a640528a8f00fe151c3534007887a10c44ed8631000e19b433483291171001e5be8d270942140425184210332371452c81a9014a2a3c52a82fd0a8a2d440034a5995620bfc25b4a57860e0bf45c348a5840a080c45243f58ace0fd2529c02504260c6a504ca09174e0bec5cf40038a022d6c2108ac9000514660a58e070a3128ce2808ad094130bf41818bc88d7b11bc0fc8c3089cb13dc56884e50801002e005811502222bd2005cb2702362b52001c00b00051ab65fb8adc814b029455f820b0132027c00e8075026b0d4c508400983c2321c09a8c3707c1000e001800881ab03541838a0880ff296403f8a9c8d4f0d9c0038ab914ae2d8c519413d8a8e15145478a53000f2a1409e80070d4d04f653486bd0d5a04f2573ca67147e2b962db8a4295bb07e464f84ac8d671acc564c5b714cd10261ba8408958b0f8c1b78a94958701c41f34ab1970a16dc5ec4aa586de337254dc5d31535101e552811902422c62024c3750156012420342638ad2098a533ca670222045c58c4a71951e0c1c5384a5f8242297a525ca4b173e0c145b64a958b620f9c1f1838706a5299e59e811d15b9291601c8a94915f28fc4574a4395aa045c57e4a3f8222046c08e8b3894732c2c08b8ad6946f044408e8b2b060e2cc2096cad515e22ac4572812d15d522be5338cab023e297a37cc6f9154e048457e46a193b606dc0d383110af50ca631886690526) (ReplayFast.packedGroup 6 0x105c01841f580061ab45198a58839f15942b983b0817f02fc12d410f96ba1fbc15b88128017276c00540bf98ba095a042c297059502060e78b5e8007000c24584f709fa02fc0878631010216c45cc87c1010a388a0e0c631176106f6693809b16fa098a040c00302e2000c24584f7017e02046f981a99ae629320c6c0f3156d043e00180bf1466063424584f71d02043a0c6c0030426122a087cead0b62092205fc0030cb202fc27e8501031a165476a83b307d20dcc0d4810e831b020400180bf1d02061c0e0867f0a0213f40de8659091e00344388843045208340c681f51d7a005452380f90b6e0912106c5e710ce083442a42298cfa176440e82a30fa220ca109c67f0cb2003442a886710e2210c2f3820d932221a20fac3e3142239cc11f41c18b6608540db408193b602020dec003036b13dc24541b387060cc20d6ca8f060e1be2040c003017e020427b865902120a5c29c810e830f01740c34081817e02040d684f70a0213f40d94081817e19fc0018601010106ce6b9812c830f01642554081820a0202087c00d0f9d041630c84828103000c05f84fd0a0202042b185710b6619b408281bd1a222962040c0bf09ee19f40878081017e13dc33e80030a0213f40c3812d031b01bc0824187817e13dc318850109fa06340c381b30af606bc09641b3830e159c04d8482831b13dc17a867c82e303e47228e14821f02fc27b867d01021a3c087413794ee2b7a087c003017e041427b810d8a0213f40964075959201d2082c5f3185212aa05fc0030915025617f8ba880eb290c08e8111165501be0ef81e30d9e2b12026c409076501160b6816b02ce2d22001c00309fa01140fc804d00ea1ada026c00309fa01d44ed8045000613f40fc808d00de06347568631098a19142bd866d06a9011600184fd00ea011400180951a5613f40268539095a03cc07c81f914661a1c32280bf1852078c52640bf8b561454318823f14961efc0868848814b13f403a4095800613f44c4407589821a1a026c003009a199c022842f087213f431880750d0e01244ed8645030e178c09b81c080eb000c27e866b0cce10bc21c863113023b8434387bf009101363338045000610bc21c84fd0c6204140dc85e30d0e387409b8518808b000c003c4fd0e09000e31880070b62011428084a109ee02542208433087e000c3e0804d1d5a2a541f385150c3230b400bc3c10141000e04a84330882011425084a30c6205c400185150c3230b403a80bf0142090c00b86ce800705c40038095008a128c27b8441094214043188a95000619a405280748007025400380450a02128427b84a302e22a540da8a1106a6008406c843f1d56353408780a5037230ac127800282e302540abc4330882035606a8482825f145c2b9813481ab18c428a8619185a091c0504095800e011427b863113b6025406a8e2305a5035604a8007008a13dc25085010b6201347568a9507c60f9c30c834b0712023405480d51c223a8c09782131cbe02dc46d40d5812a001c02285010b6213dc75683e70712023405481b309ee14042508a950a7216c41f383111536377412e8d730cfe13dc28089850d6502560228007012a165476a4095808a13dc25085010946001c0ab80d5036a284404a8619180228ba04ac4a3094206d4508803f0b6218c41b58a9b02e202dc12f8145089e331402f809503e905c61068abf02e21b3c052420d837209840e5c6cf090506d61eb8229047d03566b98007008a13dc250850101aa18640e58a2e81ab0114003815713b619fc25084a30c62120c693834b1d460f745e180d5059202dc46d85e104ba37745c640d58a023b8c4ed84f7084218c415f8297052609f470580d5146e2b920abc007008a13dc2508501094616c454a83e70c3210b40ab823f1dc205d402f8ea3041a146a0abc04509ee14042508007152a19fc6b985b107ce0e2429c842d0c32066475181b5016e0afc1e08c2d0426055c17a41b58c323a8c29c89db084218c44c282c90d1e0a4c28d827d1c162a3c533816d0d4d011631880070b6207e402289db0369092635d808c808b01140d0c0f7095a34ac4c440458342001c2d8863113b607e402283810b2a0eec46783b90af612b4195818d0312016402780251c9e1b3c600876b07d5011656881a1000e01142e685d70c3228bc39f81cb98020c44508410d8ed60f9a022c1a1000e3a4c34385fb0b26043456880450092077c0f18ea3158901162d8824907ea06f446781cb031a0624022424984c23a8c241422994220f8c7708175157d072e2d88dcd1421068600381a113b607e42d88631036b1a1c2fd85930cae01b40d38c39011906c60e581c88343001c333866f0c621a1c2fd86cb13b6383c0848e71014206841c0813d07aa2ada0d2c0f9050a12b20d0c0070d0e17ec318866713b639c436581090b26195c33781a503420f7c55b41a595a2001c34385fb0c62199c4ed8e710b26195c36581f90cde06941fa81bd0b6a06340c48bb5008b01141b58213089d069608489f7156d04ce516856a813f212452540758372041405f404380d61afa018c3b30716212403a8406802f05c4021820d12d9001e003801709ee1ca43434017800e005c22085570d0e04cc0038017088203dc75586310a02128401885150c3202fc0dc8df3034900c60998007002e110421980f71d56))))) (q (q (q (ReplayFast.packedGroup 6 0x1ce0ab803e809f000c037804f09de0132027c00300de00fc245843b009900fe001804f09de00fc273807300fd01ee2ea89be80eb01d459d811b15c501d608a8d2280e716c470e81f90c621ab473981af137e175403a403f809e13bc2458437085e07e403780030c62256c03d864d1ae6139c2d8807f007e0f7c74483db0ed601cc0c7831b03d600944df85d9019501fe0018d73008901ee02784ef098901d61ec81e680df0dd427a876d095901a66f98044809f000c6b98016809b2fbc2db8b9a808b011453d811915c50116089811114dd00be3c18b2c802f2fcc5a24015826e29dc60a4011836207240408b8480172d0c0888b1c800f002c21c842f086e331c2f14003800e03dc00a809f002a001c07b8dff002200540038e811cc6000c0c3821700e9004600a8e81009a001c00880030c62138c33384c318ce085c03f4015800e07d400380f7002210cc22080170942138c017866900f618c42ef80a1044a0bd4001806900de0054241402f8022005c27185390905005e0d08006801304cc1f2801713b9001e0048109000e140424580070a02002400885b10c62276c0178ad107022ffc2c888d0805f023c003c045000e13f424540078012042400180451d02001c0048187042e01340b8804f1a2e0bcc0178c7e809f00440038003008a3a040048187042e013474c8ac50a721864027829705e602dc69e87f502b22a4c5ae88b30df1013e2d8868f1a2e0f9c2b983890381011600481091a7a013c02282f31a2e01540ac81ca808b00240088007008a013c03886bf0b6213f463285390cfa272c2e68cf711b5013e00885b1000e0024001804502121b7c69e89db0cfe3a641f38ac5063214e430c8085095e09f452640458d0e04246328d3d03f23874022864918fe345c0ac83e3158a0dbc30c81c2808b07e42fd804f0cd2011203dc6310bc630b4097404f8b6218c44ed80c91a7a1b7c0838c3715850026004804f0a020292027cd7300060024740804f030e085c27e80070259013e0528009800e00442d880030c62002433f85fb03f201ec1ba8ad1095a0e045ff85910982013c07989db0af635241dc832b015e0b1c05e83eb139614e40f486ce817b276c3b58073031e149c55a40af8532065c0ca8ab480f735cc0018007001219fc3568074808b16c433e85d70a7217ec517873f18020f8473b83108013001c0088003008a023c108806900f601bc5fb821101d616c429c867d158a1a1c2e685d90bae00fc5de81dd09fa032c2278c01001101166b98007021a1a1a003c01109c6122c02286670022138c00186310212001c1e680af03f213940238bff0b2213041dc829b13b6382a057c01109c61a1a022c01109c60114052c04d0d0d0116003837500220f54271866f031a12b2003c4210022138c001868703f2029421b800709820244001801109c61ab470e866f017a06940a68045141235cc2db8924814b00442718e1d1c2a004427180030d5a19bc52c408f8a021a1a034c0690b620f9c6688389011d027e1ba8501094d01fe50389e0809b19fc245401b870216441db40119ae601340088e8119f2006a017c2cb17560644017401b800600447408187042e006c0b881ac809b000c008804d1d02061c10b8501003601d2026c011091500762b48ac0803706d4008c01100360f2c00e401b80fe007400d84a3002202946e28003008e01a412a401d80fe120c001801100d201346938eb3003a0084730809e814b006c27e89db0cfe01fc008804d000618c416582cd044a02940578085053a02fc1d6839c817f18c42b1856f0cca031a057c01b0cfe000c165807f002201a40268c6d1ae6084435940a5800601fc0088069009a38240478e850032027e58386b2803701fc008804d000607e40238069000635cc35686b280230044052801a809b140453e401b820a004403f801b000601340d480e8809b18c402685010cfe002c11282ca809b276c31881f91c3a2e044ac867d07660fa4005832b044e089434386ad009a056c17a859119b6064c2934011813e0044731801b01ae28cc0018631017e13dc33f80af0486165c4ed89dd1dd21994334820d117a0a92057c011013e02fc27b8e63003603dc2198a330906145430c8539095e0bd452681e30a720bd400acd270d9e05540f680af0029027e0088433003602dc06a40118426120c6958a330036000c00884fd095a1ab407c809e8427001c241801b002334ac008420d821201d205fce1d1466000c3568e15013d02f670a80be803709f405e80030cfe0b3400d80f701b225cc27b81f5003203bc5268c8700e902f600d8433088203dc06c80bd185a26220fac501134501365be8d268037006c00181f50bf619fc2608bff0b2207e435681a513b60b1c026895908620ca452c41f580361a1c27e81a98a0200c61d98b7d1a4e120a00dc27d003600c4001867f059a13dc0fa821103c606a20facd730062000c33f82cd09ee07d46568a33149616dc12041f5859a31fc3fa8d73040607860878240803709f4018867f00060b3427b8539003628cc2108a0903ea084463f8cad1ae6078467d8a4c83c3293451f874303c20d9c56c8ab302be291405a41f5806228cc27e8a5880633874669803100061ab4519809e8063269c4ed84e71466000c3188687034a0b1c2fd86471ae607d43368669052a0a4c194857b1c16) (q (ReplayFast.packedGroup 6 0x23140d283b484e70b743088cb30e9508fe4ed823e84c322ec4db4201882a08043b941c7914a071a11fc18b0b2606dc11f857a84bf09d448b404f809e3a6a12bc7bb17d5084e4d7808712a504fe2d586190425031617480c5027d073e20881ce84ab240c469424f83fe2372126c27704ea2462124cc210855091e0068998848b0e445f342439bb6301a120c2c7186908f626889410d1a1e3c63d42299c6a16e403e8377090d085e16885e7043e1f4436288f308aa1b5c24a421394fe1cd2066c40b019a08ea106c2c30aad006e260801a821b04345c441f983f204542a641f99672047c53c41f583ea28fc570812315b507d608a811116290176162876680470cd4199805d004507ae0558a011a9238320f4c91b139d079e2eb844683bb183c308881e83b702ac35b41bf837e20fa0ecc5e71b75073e2cd8a050971072e6bb88048393166c3a641c386060bec4888624838320f44f58828837f2dfc45141bd8c0a0b5c10e8791180d02561bf8095096d06d656b811914e506ce0d9811b02322a620d9cb13023e29aa0d8c1b10236044459b41b195be045458941af84ea09dc48a41ad89aa371a062cca7018906a66b28044834b0e1404e41a38afe318a0d0c1db03ca15ea097c12f163a0464555419390ca20c4000881a831f29b4639811d14bd026e04d899a831b03046e540a181420eca093cbdf163e049c556418989a609ca0b8c5f90479055e2c0838e82ab186c3b7414d870e0d220a4c59f1b1104f616c8464826f2bbc08c8a808267258408f811b14c104be08e812114d504b604782ff021b16dc5ed41058afe1d52074ced9170d036e16a871681af1f6c00087d881ab1734246403f8d0600fc5c440a186e602843dc40cb97da293c1c88be2817f02fc063c85b10b2135c43a40bf90fe22242658864817b080c10288ac815f316c2dc400b8016045c08e8ade814b029c68b40098012044408b8b208137048408e8a6e80f728bc24540078b2638aa001c003000e35142414073899e134c42b406b852e0212027c04f0bf60b22027c7a7059101362bf835b0a91012627d8400808f2a9c75c8afc803b0d8c1ae8be080132b8c08e8b46800f002400380f71bfe002400380bb1b92007428a8482803b002474f8003003a19c429f401d8012001c219801d095e042200ec0071cba0022003c009000618c4003801d0e5a37cc2718e23017e01ea018cd6501090076004800700d63a7c001801d09de1cf40fc86b7008e0e7c1d780490196068c01840498b6204cc12640318136262200ec003003a00c427a8009000e01ac730804c806300c400e84f509c616540de84828063000c0048007003a13d435b80a900990076003800913b600746b8803106ea387c2d8824d1a3100c60188673003a35c400189db1c3a07e4004824d009d00c600180091d3e14fa00ec00903f21adc003c009000e01c439680310c62012427784e7021234f424581f91c3a16c41ed84370132349c663801d05e6056c05781f280930024003872d0062000c024867100e6138c0848d05052e1d62039c631017a122a024c009000e000c02484e3021234f403940498012001c396803100060ecc1b98071091607e470e8d71095a337c04c80a501f2042469e875902922eaa003c0490012319427a803109de0ecc0848e9f0c6239fc0638671000d031e001853e8093000c0048031091635c4273810918ca03541ba84ad01f23a7c29f829705e6012406340d58b6218c41f289cb195e1864003c29f000d00c600480310211023e57f811b171100c601884e300123a7c06a829705e634143fa800304062a2c141808e81ab00c40048d3d09c63a7c001853f00e732bc67c8cfb1a0a01542d981910f6500c670e8e15091601cc21c842f0012000c31880d50ce20a5c01840d5800632bc4c440738012000c70e81f901aa0a5c179821500e503565e282fd17bd032e54585b714b5031e5fc8305151502f6003829f021101a617681d880630424262829f1a0d005621f86908013005400484e3000635cc0344015802a002427a84ef09c600c2050c3b30b2206cc1db406d91de1f6c15d883e8013002424540518be2152a01fc2fd16e5002600a84e70b6218c4050867100a200fc07b89a3087e110421d8aa50012073c71183b2807f01440fc801509ce0e042d88631007e0dd435e84ad01e602f41d387b50752276c54d806d0832032a05ec03f06ea12b4079801509ce0f5402880a10ce218c405e80af007e0dd427383d5095a03cc07c800315160c1c47040bd8b9e177c2ee8c48807f0284001803f017a02fe3188e231cf2078c4ad40bd9c3a07e400a84e7070216c41f28cbf00060112057c04907761ab201fce1d03f2005427383810006029410b803e80db338c0368d490312294a052c595027a10dc1da40a1800635cc03a40818b2a06fa027c2170099005602784ef09c600540018bd5168a0c1417d811317362f7c04f8aac809f013c245406f90a20fbc431404f809e10e4277806f002a000c2628dbd0d5a00fa027c06f002a000c02784e3094602046b98e6d00ea023c04fc1e31821023e470830309b902164758bf906062dca040c003007f35cc01f407f8ce62ada039c8eb1735013e00180151c3a2f545a2811106062c7c6ef8bc4807f1b0c2db802e802b00fc07b804f00e6122c27184ef1cc6036c00c8c870029) (ReplayFast.packedGroup 6 0x1c7c45082010afe1ddc4c68c7d10ca1ac426f80fd10fe12445a0846284f32e8c45042019b4622820c9c87310de246c2bf8867183221546d687ce827f103c45184c9113e283c3c587890e4231a44a086b110c6137c43e849113bd02ce13a827880df131c4ed80b3027e0c7422284350886064c270861b12ea08046408219059e03841758851110e227c415837b119a125436d870b072614dc0378e4b11350bae09684e10bce18dc3bf877d0e161b641758537092a0f34611881885e30acc1d742eb892a20a20f4c1e904a721d441a8ca30c7507a60f483dd106d07a620884cf19e220bc2f386c51031064e09f80b306d6349c765819310f6213c46c88848327179c5d1877718fa14dc1ef40b38166131a096c57f0b16213a059c13f086a02cc0f4825312fe33041ce812d0c0a179c6358cf303261ddc5fe831e84cb32243c4868b1b45094e26484df04a60f94443883f10c6181417542538992094c45141e9816625fc0f48851110e21f441f84cd08220b5c65c84051b3d0926198839e830b0cc41d3412d906e061441040b3816604b41bf41d985ba09d41bd8d8f067e1e2c3c486d918d232e42e48ece821b1354086412d88421324096845309be0bec30281d90f5e1eb4443886310562414178878b0e561b642de85c904ea1c7413283690491076626482fb0c0a0b8c32f81d90f12162c3d4868b1d9a369c15c880085f7222445183b3114104b61c183e30706077417d812d0f1232221d3c3a710f502ce059837e8347068c3c28db485f7221444f891b10f509260b18698825b1a2c6c083d6821b0ed444240b3827e043409689db0886319427980fd0c66111405980c91b9214fc60b805b80b600d2096c9db027e043407e8633088610d4222829f0bc602ce30184f30992108407f812d08a6137c240824904fa2eec5e08acd161a0d94059412d8706166c1c383b70769043609f83f513b6110c279810d01fe0a746a6863305f62d9c774812c85f7276c6a68435095e13cc319859705f6137c240853f080f33ec01f42fb93b613b425482fa821b03fc6a682871932342c3fa821105be04321facc65088a359461d8de10069080629c8eb704010fae4e984cf138d0f7610b8820862f172418b43b1823e2c021c7ce5510890c7e1de8e4b07ba205c2d083cc85cf135442341e985ce07a443a8837042e0e3a173c3d70b1607641738c0b063e0ec21c4c3e907ae0e242c582e303b10fa61c5838285d73b7c2ad82ea87cb036c0ec8d9f0b161e24423882f0dc21a2c3b0425384a6214c44488e510810f8e428888710fa10441bd84b10d1a1e3c6c7882a87af0f5c42343df90f2220c47a884c87bb061460243d9895214fa1ebc853123621121dcc53710f10ec641a891b108104fe09f889f027e131c2f38885109e0ec41dc8cf30efe1ddc3878c7d11ea21ec20a861b0ee6320419b80b919aa02dc4088893057214d45b28899107a392c34b886103121fe21dcc4c909c233c443d43b19142135448d8c6b1816315443d88610816183426f8e4b113104fe26383b1110e21441dc813f07ae21f420a861b190202e466a80b7102609dc29b889b1c96218c03789e309a62ee21ebc37b099e104425887350e661c3c36c872107ae218c3b28537066e3aba1ebc5b10a6e226c30c8539059e20ac1e0c60904ea038c5a58268827f214426484e309c2218c43e8537125e04fc44d43b9910e21441bd88a30b3613543028a0f070e1e2463484b50d020b8c28484df10c601bc08987108763074c1db8cb10bce2e8c3be86d907620ee420a861b1902038405c853719aa02dc1e084d3079a182c16d853b1b8220321e6c81b1c96209a1e5c2db09290f0605b85d30bce2e8c1bd877718fa1df436c84b5096203f408185c9134a1ad4167853b092a20921dcc5e717461ddc63e88f506f61df436c83b90bce2e8c3bb8c7d11ea1df436c8123023a045c46385c9092a207a1dcc4b50962170c2e4881f04ea0b6c76743b18992138c27083b0876f1a041d98508876b179c5fd88208763179c5d1877718fa1dfc387837b19e212d41d88856876713242f38ba30efe1ddc3878c7d17fa283c429837b19e212d443f84df10ca0ec62ce83ef02260f221d7cb6518250eb662684b2875313540d143a7899a0e7e62a8db4873b20bc0c28818871f2084266881e87170e2443f84cf11110e2626a84db10e90e1e4438851132e21f21c2c7450fe90e0e451885310fe222467785ef112d0dfe340850886eb003443841d583aa20b21adc8a310a6189c43243558e7626ca1a9c2d7102d0d3e31e877717fa283a1a5c1f5022e28fc56d41f98696048c0fc434b83f2045c0908a74869319645ba8833103a108c43843358b3616944304333801a21ca180ca65008e0c0454741cf899a073a062c5a701890a661ba8298837b0abc0de419d85620672198cc550b76322218dc31b127d0ca630b875a8637154c2a843178c26119a059c0b301a10c5643788930642213a188c895056620e2182c0b904b90bf6240847b095d0bee1ef853e85db047c08a8a7a85b32aec08c8a5c85a7052c0dc42cb8236045456b41b5836a044c0888a62858f34f40ad42c599be17ec69042a58c0a38f4312429b897e164476a4299882a0db41b884850b9a1132149c90b0406273212fc27704bd0926126891f049206ba0d2cb79034a0ed402b8cb6834b))) (q (ReplayFast.packedGroup 6 0x40649588be80d701ac0a9813d020220dc25e8a1910d1040625f84bd0202210c41780871031040625f84bd02f6072c37488c10dce1ccc39c86d9194e0b54081867f06ae075435c87fd0202201a0eac2d502061f6408087e2839719fc40b8357106a133c3c387330e42330a0bdc83305aa040c33f835710ce05ec26786b903a904f6035813d02a505ee4218805103a219c20884cf193a1b7465c413d83b219fc25e84bf00e601bc108813d110a2024410873703dd04f625f867f097a05ec03981d904221fd403781cb027a07fc400881903df09bc71c41d98cfe12fc3ac8db718be193463284e30d3e0e0a09ec4bf097a19fc039806f02f6072c09e82b70fea084413e827703fe0b7c2c78b6913fa2dac6b28561068e2c8c39984c909c6138439082fa827b19fc40887fd027a0e1430c87c6827b163c1bd862b027a203c19c89871005072e33f80730fae1fb43ee87d90bf2086c13781cb070a186429b87ea83970b6c207862b0c2a1fac19c89870fbd05ee33f807300de21bc4218869100a20741bd862b05b609bc0bd82f30e021d620bdc1cb0fc2081440287f50b3e05ec2c4886a83ab210c3f0837b1b060a3a0e4c6e70fe1054e03584bf097a054c08481d501b6072427981d9106e24ac41041d981b613540ec810307b9076641781e91065072603584bd097e04240e48847110a20dc43481570fca1ae447d880883930724437884f107a1ba437388110d721fb20e4c4d5161e1e2463481d9020607245a386b10856219c26f885483b320bc3c3883283ab12fc25e884110a6222443983330dd21b9c371415380d612fc25e8153066619240ec82e7109e210c42382e3161e103c30285eb0f120c6c634821903aa1ac20ecc24905c613540f7837b161e1e2463487870962170c0ec881c8493074c44241d581fa355a0a9c06b097e12f4039806f02a6075442787dd1002365c40c41d5897a12fc039806f03aa22143f288091b2e20820eac2e309aa07540f7c86f03d318144b141d58b362c3c3c48c690f0e20143f081cb037709dc102866082a701ac25e84bf00e601bc068c1d510e501ce161807280df0b046cc806e80e736642c9818b12f206ec621805502ea307a037cc331b7d01ae039806b00de034427f84f10012054c1ab8e4d01d6092414884bb181a13640f7415387ee339412481e9110e20fc76f815283df206c4ec883080e7034403784f109fe317c0358d4500120994039861b03de0ff4129827908fa0d441a4802104fa039c614827284f3186c6a2841d185203c4139ccd709a6217429a885e83df0a440f784c680e713c427f8e4d01d630a466b807304a509966a28c5f0012339472680eb1852335c12984cf077221ea129c8830a6e2212035c06b02110926129887c80d701bc27f84f101a2317c09684a9182e345420d8c2900d507be05c80eb01ce0a646894153899e2d1a068c15301a2221a0d1cd170135061667581ef0775054e0688885076a2222096c0a5013504360538cf881a30434451806f01a212ec1fb8871047a218a068c06f113e166c096845309e213fc1f684c710a22334210837b02a6218c2688a0f0f1a1e243858c6901a20efa0a9c89f02a63b22096c87d070e24f41fb886281a3322c5fa84b508260d8407e80d1001202e4569410d80de043425d83f707320e9419f833505d6371c26886050d8e0bbc418410d825a131c0c2810d0c0a0924132884e830b214c450818510ca227430e85e706b609e43fd877f0b5e134c53f418582a62272096c06f025a131c1fb80bf030a0cd41f188f70639061643988a114062192096c4bb07d204b41c58185109e0e3c40c81a30b360d3c08885bf060609ca177c63310aa218440d85f1142a0bbc29b819110be16bc059433f90e6219419f88a087c72154487885687bf0bdc59d43dd85ee2ce217ec9db05f90f5e4ed8d0283d7276c0f541a193b606821e7c9db1d190c3e4ed830e879b276c4b543bb93b60f3a107c9db041d0ede4ed8b668767276c499419f93b6067a1d7c9db12e90e9e4ed89dc873f276c4f0439d93b61a921c1c9db11e10dfe4ed83ba8693276c25740c993b60322198c9db1c490c7e4ed8e228403276c706419393b61daa09fc9db08d102ce4ed857a80df01bc25d80b3110e21a409f8659001a1424270887509922084661872507e104fe444813f0eee2ff41718d6318e21de442c888317ba21d209fcd51110102ce03784bb027e1964059887106ea142427188630b321ccc390865906ea1424270887d10e22ecc41540b380de12ec09f80b3069201bc25d813f01660c7c28484c909c208040c98ccb11221a343c083111b350c7e27183490a1102ce09f806f097602cc32c84bb063e13cc2f3800d06610cfe2bf84d313190cc642a886f09a615fc6d18e510efe102c208870f10ce1a5c3b987f5066e062218fc4bb0a121324270831f0ec61c7c17d898d0afe03fa18fc50909c22154433892f0d1a1e046a8886a8167276c2d884e30e8e142432c8b750bce20743f080b310dd0bee42b8cc31035064e2f8819284032154433883305aa0df420882b3020611442a7863e832720c442b8523103504fe037819306fe12ec09f8870832701bc100819305f60dfa18ec87b128a215a17dc40f0992302a0c9c4bb0326246c43384df05d7215460c858510d5080603784bb0666142443984c90ec6) (q (ReplayFast.packedGroup 6 0x23c158806d1071023e652819a80db14ec0368ca5104901b6036853b1116042c1a7808e82170adc156806d0a76066474e806f101901b629b8205033219643408147005e01b40be82dd04ea042c7748bad055a0aec17d81df03c6226c61d8be91cc62382036c19900da32941a98125105505f610286590d0200bc0cc82e302fa0bec1668c97077e2e92171c2cf10560aec092417d8332196434081471bf60ab441582e30249023e047883902ae05f4425408f840a023c4068d971049023e302859b19060ecc1a1859101fa0b3c4258c4b09061e3439d828910ba364c43b808f11010f8e33f8e6a87bb28f408c8a34879b21ec1e5c53b10ed0f2626785fe878306f46b980b91c310b9e17383bf84ea09dc3fe43bb85f22daa1d9cdbf069e31821c0c38107650ee62f585ed0bd2249a1d4c38700d50e9646e88e3132e234a1ccc36b1a750e26270833307110e3e16d80e3079617241e0405b9cc635cc07680eb0892008402d4389882a126430d84e109120c720a3c205028d069e0d38200870f006c6ea43858d720d3c7074383808e080c3fb42b592ba23ec49042af8f921f2c49489b5027225a211cc2910a15082670786b9069e1a1209cc5e90c0a0b5c157821d04ee0ad44eb898f04721bc409c83090a8208221b2c2b9193a3334604428b9a9a18e211cc21d05ae0abc145823886b703040124357893224d20c9c5710ad2029c0c9435181e60cfa1a7c4f3066713fc27e80c684530ccc114434b86660f321a3c33307f50cfe1998c3c86730ccc628431986660c62012c3330049017e199805e80f7268c03d425b874e096a057c59b015d05f62c8817c809b0acc2f382030099073e2c381ce86671eac29d87a086630b745d4431d9c3211241b58484861f19fc6a242e7947204740888b3083cf024c0f341ff83fe1fb2127c24f1211094610187f4845302dc293825083cf26cc3ab859d06f20fbc1e441cf881e0dec38d419d89c60fdc063417d8b36160c102817d0aba0ac40ce874f045105de5998117178d059e6e18b3a82c72bcc3274147842200ba067c2e708f235ca066c6050199023e1bd81ce80e717340f3403180763432017c31d1516023c0b1831d005e2a2c57f811d173a2e6c6e480bb158e02c40478d65170634f4084830f149200c4199872d172a0cc401c8c910a7a1aac21080cf045e0adc11b8775169a0e340bb814700e6131a0b1c16702c62d346648b60861f0c741878a8a80630c740178031011d0cce5058027063e2922198c36506b20d7c5cb8b91171e0f6c2378b7c863b0c745cd832380d6222a18ec47301e62e7408b8c1716590c3e505831e84e709cc22f4303803612f433f84e30a0907562c681d480a3185c02842fb856e2d7440942f18cfe106a177c5b30ced0bae270829885cf0cc464642df99ca138c001829980d61412121c4e11649070e2d48072837b0cc407641bb905e11fc40c40cd837a123c10e82af0c0e1b442f68277019a172a092c5e70c0a23fa063c06b0a05028e20884cf172501762bf82f0803712f42fd801b0c9e164c329849900ba000c442887b0fda224c30485e90a1a104431582ad014620f416088111cae20a2051c4111de220a202ece6b093212f42fd801b0ca6123c0ee82ad0716028c160805c814735043c58719180e1dea02ec0a300ba2212051c53b1102147441c401b897a126433f81dd00360e2c735848f1a821e2c38c8c070146224c2f481c281470ab43948bff0a7621dc44087e9101a212c15880a306f603f40e7401b893219fc25e801b01fa0e2c0ee848f018e1b2c63081bb10fe228444487f1102a081460382770ece1dc438386f7191e049418441bb84860a640dd8884853335043c587210e32301c403841113bd090e3eb82431a81031e07e81dd091e092402e826501b6314c3c587190206301c05187fe80bb228428e883c8037126425e84f70cfe0e2c00d81091685006e2478499097a140433f84f709421b2c02e85910036320c06388a110220cd417185ed019709dc15240c787160774733859b018e196c3c58719180e2024403837d039d0176365838b00ba31846328e09006a032c65d405d8716017444288890fca06ee40482e30b3606ea02ec1dd0532228443d805d102107760ee8c7910fd0a66733859b0cb61e2c38c829906f6073c6038806818f0cd443087df1006031c17181ba8533301c40040a398c2232a02ec05d180d006e317849907ee006c66f831f09ee12ec1fb838101460f9c1918c3f0ada15c41878e82851f12943e9427987420e5c059427388b611645db426f83de347c0fc42658a62210210cc4ef00d5061e035821904de000c0c38e1509de35cc414827504e50866035826f09de123c6b9825504ca0862139cbc7023a2c32137c06b09de12ec1378d7304e6317c004809b03461c0c6828ddd006219ea139c635071109be03584ef1ae609ba0f8c17303e109be08480088347068c00441f583ea0faa132c26510fe038c6fa888884cb2fec13285f110cd0866416881d0be22e8c004877701fa2ff41d4821884cb166c5fd85bd0f3d0956450887b10de243c4424253899e13644cf421993aa25320fac4d509b626ea0f7c1f502460d2a0ecc0b71b39014610d82b900a1075615d8754839726c44b8808712a905ee3058dc082a713543c3868d0f1e2c3a044c737011104f648188ab04a9) (ReplayFast.packedGroup 6 0x34e00080d901be008420c82c4817b07ac28540018fce0b0422e8e0f017a00040dd87dc80031f9c05b888b1c1e02f400082c101a6042406d83df02fa0994081806d0fb5034e05e82df111502f670780b70162222c3f382c10c5e20f444280bd0382378c4148109078238cc1e640bd910a1f9c70787ed058220f422e884f0dce21ba058c211015200ba056c84f0fba01b442940a98fea09440ff40a7817a093a04fc0e104e5019e32c80da80770f4c01d402788ea009a032c19905f5018e319823e80bf0864262404b8aee064a020c4fb00d500ee55181a4805b1384016401581ee005201bc0370073222c01c8b11023a2f5c2778bd4804f0dbc01389ca807300ec01c803d8532222a01dc03b00722f5c08b8e99166900ee4458453007600e40208bd30a1211dc24c8bcf007a0d6402f8acf0052019472d804b071a1c24031406580720104284849d01e62f5c0af88f9022e2afc59a802f1a2a05a45d2406381ca0cf45e6830b0659017e02080390a12126423c8a2b073d010601c829909f62f5201dc3bd00722f5c47c8123022e2f2c59a809f1a2a021201cc473006f0c8c5ea402d8c363202015c4150639003e01c802d143a2794287803714460dcc00780290f4627bc07b843f073e009e30e84aa801f28a400789f1023a289c5128037144613bc08d8a1b004e2884288850f0cde26e427483bd07b6114c50f8359068a1c240154027801e009c4f8402d805a00e4510402d8a221434016835f064a0e444f3838d001e27c475680268073003c4f88111023204744fa89e90e5a289a016c3630dde00b4015c00f13e200e40888119023627d44f48a1b0d2a27fc0b5804a804f04644f4400f807602e44f7800f143a0d8421381150df61bbc39386af092e37f422984a913e9003e02089f5017227bc01389ff001e1aac1118307045e09f4506400f801e288428886fd005635cc239845308ee289c0328a1e8083384c015400f801e00ee5118e1308e627d408b8a26801f0dc401389ff001e0104078803a8083017c60b80a713ea044c4f4403b860e2832007c15f00b201541b885130a22305c07380eb017227d400c80b108a627bc3118029141a2e344fd83690076010434989e900ce003a020c5130dfe034c50f4027804e010450680631cc627bc01b8a2306a23a640af817513ea05044fc4063804e00ac1a8815f02ea02b44fc404182f2010201bc48f0055009e013802b86462892013c99d141a28841b980f30a2614440b68367005627e40ba805f157e02a44f489e7006e009c364806302162744007402b82da00ac0858e991cc627d44f7814193da0502056c02b021501061b880ad00810506289850d046a050208ac5110a1a109c193410b88ee287c01e810b06ba39d2085c5110a1e114c23b8a1f06ba0d02026c115023e29ca024c10b00923a5c0268c6b076901360268e6682930d2417b407d83be08641a78bf0809b0134024810b00fa1fd40a48ec90b66132430c8a7f0db61c8c44584e102aa21f20a4c165021605242d985e70992042c27385371746186c4468a7f0efd052626483790b3a13846c0877f0eee1c3c63e83c5066e14dc693887911ea220a03ec04d0992079c085404d809a01245bb898880d301a407184d906760c5a026c1650216012403e85370b3a01340a4889b0bce0eac3f585e70c4e1fd434b82f3079635344138365101d052630c85ab0a721a3c16787f501260de42ce820313661d3c360870d03a234e41e3404d8b020e344d2804d0fea16cc0a486191a8a0e241e684d914fe1b6c391877f02aa0acc6044155871e20aa0a4c89b104e179c3e6404d8b3a0524026889a829318642d58539059e080c0c0862d06f216742c0828902921d44372827f0a1a0c442e3407d9116074c264810b009201f40aa86190b5629fc39a877f1d7e237c44341d38216012403e86590bfa0556024810b00fa17ac0aa88df0a6e1ddc4418c7d0d3622dc31388791bc61fd20aac0491d9101f643885e70a6e33cc436877f0c3216ac53f84c90a72189c3fa881d08460bcc4d24049809201f4445867f1d3a14ec43584830b560c3c0aa82190006253c43b407d8092042c0b2838d1116399c03e81df04320ccc5f884d103a501f673382070c5e0de42c089a500da023c3c6870b0e760e5429d828900fa1fa40fe823e840f081c2ab820980da0ac2103c0b70bf6081a024c0490c96190c05b853b02ca0e344068277178a2fbc6ee82850805081e29d886b028f23ec4064049828e0e344458049028e222c10c84bd0c92042c0b2820717e208242698868841314ec32482ad0476378c10487f506aa1bd211dc00304ae12441e642098c920ab41788de3059e1fd4101802f0612084413b86b91019081e25e810b02ca08645f882070a76225c29d823d1101081e43484d110e5078e03687e0828f222c000c2ad021616740a3828703c6196404780010f1a1e2c39d86d10512081c2a2879506a608243fe80b58c0a17b413b821d11f60a3405a823a86a701b406b42e38c9e164c3f441e387c6193c2c981e3056314ec3f441e388fe066a0a3c10b056226941f1864f0b260de40f18993028e1d44634853b112e378c6db8c5f110221dc07e84c91b150ac603681e38a7620e410687e883bf1004024c04900d505f63f2806d111105961f7810b8a762172047c59b1c360594410406d8a76)))) (q (q (ReplayFast.packedGroup 6 0x6ca012c04700220d3c33f8025009606bc3108eb10afe093408e898d04be00b400180c7021a04ba025c011004a18840058539069e16c475b8ee30006031c1fc8aaf039a031412f402580160044136834f009a3adc01280710096345c05285031d021084032404b844a0044136808b011900962d8853900960644012404b9a9a012a026c00b0a7201346828cfb19f206442d981f300aa0b1a026c00b0a7201340c885b3004b07ec0128d3d131501360058d4d002209b41a7804b84220252023c0110016012c60b8077095201640298cf90d2e138410a804d1a9a02a4023404d823a295a025c00b0cfe012c33384e10bb6030c1a486b4809702e4008800b069e19fc318804b12ae0aac15385b10ba6178411282ad019e112c3108eb1035e093408e810504bd012e636800b0c6215c433e85cd019e031c02581f8804b16cc0fb401180b6002c026802500ae0d3c5478089151e030429c80e700b230a40ae801081131a5c25440779d6e12a2026c02500ae002c02684e109ee015c0448077095203ea03bc0250016138402b8e6300ed022602b800b004a13846e2807680b7009402b800b009b013459781131519009602b800b069e009402d84e31822025202dc02500160d3c04480990a06016c24f8eb704dd02660258ceb0b62255a044c00b004a022475b8d048113015c012800b069e2f44038853901321c0c05280550a06057400188290112038c75a809d1616133c149409d81c6103458584cf12190226484840d1385009634b80890952002c04e85390d1e0224038869700ae00941a78aaf014e031c05f80c51356027c22f8b0b08ae2c0a062c7491c31029e63f82ad0d1e180c00585390d2e19fc2478003014e20a460387670daa32744de89c2814f24ec2f386250ed21a2c6678936813b015c34b808909c633e40298dc519f6002c1a7809d014e0bfc58040a782362ea204ecaf102362daa044c69700ae002c6d880c305963b1c5974057804a09f2023c0e90246047c544402b931607ea012c00b004a14e40158047044a015c0388089011b1d2412e40899a9a3ba46ee8d17032216cc0f98d3d0282056a02bc02b008e0894005834f0366345418240258056011c0058d4d016e0d3c33f86310cce1384064802508e2372402b81b280ef28ec08c83b080af02e40eb8baa804b199c1a480b70c62032427084e309f213240058d4d069e19fc0c88077053a06546a78211004a2aa41898e6304c6015a015c00b1a9a00ac2d586190065015e09988b3027a022467880a68057002c6a680470116084401584e309c2341425480a9026500ae6a6808d0ae219f430d84a90af2319402b802a811b35341088471049602a45b5812316e1022e0058d4d032216cc5df4047801608941558db11a9a02dc1a78631008e012c6a784e31d6e140c02dcd7303dd011e10881f9156e0edc02680a916d5002e334866d0cde19fc005829f052e0bcc31880471cf21c0c68b8bd1014a00f46ee80c70152096c0f04047852e0a841798631011a011c68a8e13182e30ec0638c29077e004c01e805a808f0a5c17986310056027413e808b016e0324023409d951e30ec1df408d853e0a5c15082f30c620e9c05c80bb018e004c0158047011600f454785f3185214841df807d068d011e69e834a805708440548046802708040ed400b85e60b3c33f86590fea002c1ba800d0bce207443782750e5e060c3f08ecd0ef5002e337834f0842004c032819d001602e401540658cfe123c1ab800310f620a444f88850bce04ac392894880270d3c337842105e619a4336867f0c62004c2478357000621ec1298829113e221430480e30bce1f0c6474013818e33ac0c780b9005611241d0832b04f20e5c14a818b032a065c19c80db01521704012834900ca004a02dc0a9021e2da2015c02b00b5022e179827d1bba0a0c15f8ecd0d6e04c203fc0df00a6037400c808d1c020ea404585ad070e18bc07780f90a1630d4264839b07ee269415681a7029a02743fa807f0ef6087406280d0829b126c09a40f9870e0ea428240bf86da380a04bc84700922212008c0110fe902460b9816f04b101f60bc8942804f18bc302865904da09f405b86b90002194467385630ace222c74e806b0432010424780f90f7201f41ab80b1015a17ac312876717fa02441f383e1029a025c013846b0451024619a80490cb62214268886080fb03e400086590082086435c8e6f1d020f8404880bf00fa02b20afc2ed02cd055620a83ae829702e46b5414180aa07c208ec1af09a6093203ec07d048a2942042c44900c7105c550403d823a018c340803d010904d62418df8807b047461280630d02385401e411d831604c40db811d0bb20aa430d84a90cd231fc0428ddd0345015e68b8d05014a015c09a4131836e04740c581b902620aa40a080b91a2a305c61d80591b320b4a0a0c1b70cea018c08e818b0d0e06e409882a918fe18cc0a0814b074e031c0528300829731fc61d8d990296397c02a8d17151e0e0c3544141836e19d4031811d03161a1c1a781b902620aa463f8ddd1a2e04ba098c29f045a0894703813100b2039c173411d92a20a8a018c3670061045e28685f70436198a08ac06b0a15042e0c38506820701b444940f1910a01b43f240e580da218206dc1a10421034e2fd80010c5e0f5c069837100e5036600083870a15) (q (ReplayFast.packedGroup 6 0x24d2026c04100aa011c02680570ef620cc435879b0f3a017202bc057006607a402a4057809a015402382b50ef620bc3cb879900b90136156804700820ee402a80330c560b0c49a840f009a1dec3ee884b0276143430286d3103101361618055009a011c020877b006624d41bd82c3055a01542c3832100ae1cd4399868d0e821c2c0b8878f181e0e4c047879306ce150c11e83f280af0104019893500aa13543c34055808e0344020c065007f011c01f85fb01a21814023803f0bf601543bd8033126a103c2f280410c56003c13b8a3111aa2f1401382c31cb22d64119869d06361d9c26487d5180d01564d28047007e17ec068805700aa1e6c3ce877b00bb14ec09c4055801e00cc0238041007e01542c98655055a17ec06885e50ef6087420782d70c0a172a02bc5fb10d6051c4d24055808e003c020803f0bf60904461805700aa2f9202bc05701a201744af88fb1245015602b832100ce034402a893680cf1fa4102802f192e2f1413a882480bb0174068405591f625da01fc00f007e011c02a8e010a5e34b407c80df05220f540224055808e00fc1dc800f0082193c2c98d2d07da00cc02a848f126a02b406881cf02060b8a02ec53b0569015e4218873055e015c29d896680af055c1584055801e34b401f88c30082003c4a38934807f003c6968041003600fc042844a807f006c00780410c9e164c3298d2d008e03e407780d300b20a4407a8e3107aa06a401f404d82061fa2023c00f000212f41a68385008e01540078001097a00cc023834d070a015c20785c5009a20f202ac84110a60154439403380660172032c00f097a006c2854033801e070c2c98c4f0d7200ca02ec0f1111100ce019888880b703dc11c405783c621ba019c033101101560e48888809b20cc4208837105e019c0a9403390d223ec41b400f801e0f8a016c07d03b1003e1a7800f1c1e09f4019827700aa155c2e88729005a1814314800b112621bc44288290382143420782dd031610a43f98117091e12440a78135159621ec147852c80670d3c0078e0f005a2042007c02d069e0154007800b00ae2324026888f00b622d405b8c8318c2244c2b188a700660e9202dc605001e00b4005834f00aa015c02688b112021e2c3c6870f05c2223c3f485e90196229c36c82e10c0a18a445f875d02f61f1422a814f11ba31bc29688d7066e0624471404d8fd222fc02688b505ba14d4474860500b61e2c6c78c4b0b4a238c46b84cd1b26237202dc21b05ba14d447485e90c0a18a436c87190eba12543e2812b08aa1eda026c8c9117e0b743f482750a6a23a42d781c50bd21ec43028c61006623740fa804d01c61c743c584930db2150c0bf4057801e00b40058100805b00b4005892b033500b61a780550016015c4d28e0f04fa155c2f285d30ba21734394859b0b5a22a4700853b104a09d4016848f05f2120c49a85af065e0a3c5654057801e0ac202ac055069e191c6418385001e035a02ac34f0016015c13e82f700aa1ffc40b82770661015602b80550c860ab41a7800b12561dec16b82810f161b442cd88fb019a151c2a287bd0169015e321800f069e08342e0400f80da015c00782ad058220a4302877b112609c43668bfd1c422212007c05700da06641a7800b001e320c6308563026a00cc1a188930bd220a417c81f50e3a0da42a18343059e367c3c586d9038a20a413a851f0c0a21ec3d2805a80672a1c30e803316dd016e071817e809b363c4828e2103ea364c4cf400f869e01b413e8dd7009a003c02e827700b5017649b8535127101362f485ed126d003e036827d0016003c026875f0fe901360cc8211123a071c13a83ba801f01b4007827d00ae0664302862f032216bc414804d0b9a174c2fd864100660aa405980fd06ee24d402e89311c421354207873080bb09d43028629056e086c5a78e3f02761e2c4e484d51b1d003e286800f056e24da026c06d00ae20a4489827d069e002c02e893500ca123c016871d0b4a07d46c9804d133d019613a806500b6248a032c27500ca18740fa8d9f0e3a1e342488741125a23b44e040658cae15a41cc84291595017603680571052244c1a7800b0036195c2b1862900ba0e6464284471a4a0c3420580fd03ea367c3c58789184e31a44918e8f1261017613a86050c3a01cc1b581f51b3e1e2c36c852b029e1f1413480e31259016e15b8ba080af01b402ac00b0381013626984d5048d012e340800b0d0d007e07580ed00b2007c0ac8528808f070c037402d85ba09d4152400d9c260a62005c67f001a0154005882905b6087c13a860b113e179c10b88f30dae099c43d80e10059002e02a800d00160d3c33f8631008e066c168805700b602dc02583c11dbe0f34026888680b701540cd82750cfe0d3c005827d11fa0b245d040578566179c2a48777183a1df436c8714809b038c0264055801620f400588ca801b1964006800b10661964006867f00aa20a44a5805d10d1015632c800d0cfe0dd4168821f0c1609d42f382b3042e1f4447986d70de61254135830902d60da434c811102c21f22029c2270ea6050c12c817303b10136267810915b619bc570404b829600b2023c4990005009610f82e5082215641e484110849004615982d50146104422887771b29002e1a7800b008e06c4023802500220efc3338631016e03246e4800b069e) (ReplayFast.packedGroup 6 0x440048003038a018c31982870016008400b822f016e0d240de80b10092066415f8ecd006e03246bd81070086018400c86ed0d46020c1ee4019808a0af200bc063001600440048003038a008413e801700322a440498040802f006c1678011077e060c3bd4009838a018c672888b09c20bac00b80091a0a026a00bc46d001a0d2413e83bf02ed002e0058cb4802300fc008804b1142222c034800b006e006c6b288290072013c012805f00e2018c2d58d45003e03fc00b404b9052221426a803f1b1e1e2434583c2807321bc02580390842095401f404b910a0144445800b0072108401f803310f61dec031804b099e0d244308d7b03aa3b342e04051807200fc43d84cf00a220a201cc06b00722282035c03f035a221201cc88b0016138414c8de3003600fc0228039007e00440588297057e1aa413e817680d3011401f4067978e05dc09086951521019634a803c80bf002c025405d808a00da015c82d005600ec16d85e704ea0afc2e082211141016e031800f0e89013e00584e109320a62011c023006d012e0318cb4808b011415d85c0808b011415c80330ef63b346a680fd059e013c025824909aa39aa025cd4d059e3b3407e805b11121814025405b9a9a0b3c76680fd0f0a016c3bb8d511b3e225a02dcd4d059e3b3407e8c7d08c21ac40338872809f0e2c0ee804b1112225c43f83ad1aa1012e32f8d910f1225f44404045857200cc3bd80b7056632644458633055a018c012800b196a37dc02781bd1836013c0058186805b15fc2be802c806700ac00889a500660104445800b009601141e684e11a8a016a022c37d00360b3c1e487330db2011410f8c56806700ac008888b00160b7c01f402b80ba00464d28033134a003c654805f0bce00ac44589a51bc60f3410b881b0022208202fc02b1116269402f800f12fe378c1e6821705be20a202fc9a500670acc16b812510462692015c88b0066269465489a50fea0acc01587771b4d013e31880b702aa186c036820f1c2a096a019c2f500c900ae0c082e90b4e1972012c2f30037002c03282ef0056173467a8219083618c401283c1003620a416d8b1701c600cc211896e8037002c03282ef0b9a33d410c841b004a18c41e0800300d6006c03a402580160194177802b19ea08642648caf083601a403580250006006c02785330a6e084a027ce470a65009602786031052017c2f381cb00de021c01289ac80df20ec4b2896f130625a2032c06f001632bc20d80690fea218444c887b00ca20a2038c861113221ec03287f480df002c20d800300de01a4010815f0952049a035c00b00d501be00580690042086433c806b82be00ac084402180d60082036c00b05d5018e445800b005619c414c80630c3635cc179812d0011018e015861b1116002c33882990006042c01f402b911601a400585d900c636c40368407045606442d98619005607da036c88b00c617646d881910b6601a430c8ddd19f208ac73281fa80c7222c30d800b0bb201a403183d902bd01a60058c0280c7018c68282aa80cf2a1c44e406582a2168c03440638322353a023c06d008d0006000810e80bf0004130405d800206fa02dc0011d95015e000805e80ab00044c2404f80021a22026c0010d0d012e0008886808f00043f74045800220aa020c00110c500fe000889e80770004451403380022712016c0011129009e282833f0a0d008e00082cc804333ac285401b8e5a142a00cc0011d61003e000804a800f00b40dc40019116008c0008219007d0006011800f0c5e0064000801b189e001c2b180bc8003003c0008505008a141a000c0190042003c00080230c5e132427084e3004e158c2c980bd091e00ca013c02100460064270800f0c5e009c1e785ab0269009e0558e810a15008600c800f0046000466f807f004224d4270877b0076142c00188851126009c43d403b89ea0e8c4a34021807e008a00cc00f0046006401085911a5a30d466f85cd18ca3594389856f0ced0086007800100460084020848f008a00ec2834041801e00040108e010046141408a84e31186011a010c00f0002008c00d8e9d0bf6013c1818115052e0a440b180d31c31006600780190042010400d85fb0896112403181148083008400c800f0046010446180450a0a138c023c94710de01244214045804613d401f40418042003c00080230a16141c247803b8992138427180338006025c437884f062a17d463b4021801e337c01080a10a1500860078d2d0536337c2c88019004600040108033007600fe1878134807713840754033801e01140078d2d0b9a1644011862f0066311c0c282ee8067003c69685cd19be1644011830f0cea26a42d9803b01a900861ff85cd004219d4282856f0b6603cc3898e87031d008613e84f509c203ec07683fd0042090c69381348033003c00080f901de03640198c3519be25ec06e801904f60efc0da40338046003c00080f909c603641c38033001e000407c80d901de037400c827b008900ce02d80d2804f14342fb83291051008e023803300aa008c02b877b001e30d42c8860511f6269416180b10702241c07287de8047015c023804d007e010402a8033001e01741df80370ef60ee4013860500450176023827c804f009c566403f807e011c00783a901b1008e50b8231046e38b45aa87690046239c31240578082))) (q (ReplayFast.packedGroup 4 0x9f41df800909922a3c0c6803d009a019a006c00504fa0efc00484c9000e0034548812916190026007888b000a09f41df8bc704322f12003c2970c660c7c0324005801e0afc00a800500063b343198013007a0c7c04d8009000d005600282bf000608940c584711d9a01f434a8013000f001c04d401383160afc238863300ae086417c837f09d5001e6ef80b91875001615f8225000e01f4002818b08e23b3402981d90356004c61480271115004e34a863303ca31941ce835b0135001e00282bf1d9a18cc01e831f031a026a002c4c9057e004401b8003031611c41128ecd045e18cc143819905f2014c00281fd04161a5462281e503b2067c18c8079029202ec060802d003239ac30182d9026e02bc3758029006100160c582bf08e2004400182f9044a3b34319801f000a0c7c0f6801b000e005c0a283db1c2a2a0c30f825a800b00442418ecd003e12a415f8011005e062c238800305f2089431985af185e02440028e151876096c2db801514b613d403d4005857e0044002802f006e062c766822f0c660a1c0cc888b022a004c04083dd002e00641fc83d10dda319401a816b003a155200fc2251d9a02dc319813f05fa306c00dc72d022a222a00bc081009232c2005c00f077e0a2a004c059182d000600080228007016c3fa800f1116) (q (ReplayFast.packedGroup 1 0x1e019800300760014023400180660004002c009024600140058007000a09f41df80090992003c0bb4007801213240038013001e0032009c00500aa) (ReplayFast.packedGroup 0 0x11000200cc00282088003003c00080330006001c007802b00b9))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok22544 : (runProg 6 (evenMask 217) (s22544,get4 s22544 0) p22544).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H3_R1.H3 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
  have Z157 := (m.upC 3 0 [19, 35] (by decide))
  have Z158 := (m.lowC 3 0 [2, 1, 7, 11, 19, 35] (by decide))
  have Z160 := (m.upC 3 1 [2, 7] (by decide))
  have Z161 := (m.upC 3 1 [2, 11] (by decide))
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
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z253 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z311 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z323 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z329 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z330 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z332 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z372 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z373 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z379 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z384 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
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
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z614 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z648 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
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
  have Z717 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z731 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1036 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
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
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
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
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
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
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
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
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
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
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1776 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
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
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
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
  have Z1977 := (m.sepC 38 (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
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
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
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
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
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
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2483 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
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
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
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
  have Z2734 := (m.upC 52 0 [60, 20] (by decide))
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
  have Z2750 := (m.upC 52 1 [60, 20] (by decide))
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
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2822 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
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
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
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
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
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
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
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
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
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
  have Z3979 := (m.poolC true [13, 21] [2] 0 0 (by decide))
  have Z3991 := (m.poolC true [13, 26] [2] 0 0 (by decide))
  have Z4001 := (m.poolC true [13, 37] [1] 0 0 (by decide))
  have Z4003 := (m.poolC true [13, 37] [2] 0 0 (by decide))
  have Z4009 := (m.poolC true [13, 41] [1] 0 0 (by decide))
  have Z4011 := (m.poolC true [13, 41] [2] 0 0 (by decide))
  have Z4026 := (m.poolC true [13, 49] [1] 1 0 (by decide))
  have Z4028 := (m.poolC true [13, 49] [2] 0 1 (by decide))
  have Z4029 := (m.poolC true [13, 50] [1] 0 0 (by decide))
  have Z4033 := (m.poolC true [13, 55] [1] 0 0 (by decide))
  have Z4034 := (m.poolC true [13, 55] [1] 1 0 (by decide))
  have Z4035 := (m.poolC true [13, 55] [2] 0 0 (by decide))
  have Z4036 := (m.poolC true [13, 55] [2] 0 1 (by decide))
  have Z4041 := (m.poolC true [13, 61] [1] 0 0 (by decide))
  have Z4043 := (m.poolC true [13, 61] [2] 0 0 (by decide))
  have Z4173 := (m.poolC true [21, 55] [1] 0 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4297 := (m.poolC true [25, 55] [1] 0 0 (by decide))
  have Z4299 := (m.poolC true [25, 55] [2] 0 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [2] 0 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [2] 0 0 (by decide))
  have Z4497 := (m.poolC true [37, 55] [1] 0 0 (by decide))
  have Z4499 := (m.poolC true [37, 55] [2] 0 0 (by decide))
  have Z4521 := (m.poolC true [38, 44] [1] 0 0 (by decide))
  have Z4523 := (m.poolC true [38, 44] [2] 0 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [2] 0 0 (by decide))
  have Z4573 := (m.poolC true [41, 55] [1] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 55] [2] 0 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [2] 0 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [2] 0 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [2] 0 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4685 := (m.poolC true [49, 61] [1] 0 0 (by decide))
  have Z4752 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [13, 38, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [13, 38, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [22, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [22, 28, 50] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [22, 37, 49] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [22, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [37, 38, 49] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [38, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [38, 50, 55] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5914 := (m.poolC false [29] [48, 60] 0 1 (by decide))
  have Z5989 := (m.poolC false [5, 29] [48] 0 0 (by decide))
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6361 := (m.poolC false [17, 29] [48] 0 0 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6449 := (m.poolC false [23, 27] [48] 0 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 29] [60] 0 1 (by decide))
  have Z6477 := (m.poolC false [23, 45] [48] 0 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6497 := (m.poolC false [27, 30] [48] 0 0 (by decide))
  have Z6517 := (m.poolC false [27, 45] [48] 0 0 (by decide))
  have Z6519 := (m.poolC false [27, 45] [60] 0 0 (by decide))
  have Z6522 := (m.poolC false [27, 46] [48] 1 0 (by decide))
  have Z6529 := (m.poolC false [27, 63] [48] 0 0 (by decide))
  have Z6531 := (m.poolC false [27, 63] [60] 0 0 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6537 := (m.poolC false [29, 33] [48] 0 0 (by decide))
  have Z6541 := (m.poolC false [29, 34] [48] 0 0 (by decide))
  have Z6545 := (m.poolC false [29, 39] [48] 0 0 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6557 := (m.poolC false [29, 46] [48] 0 0 (by decide))
  have Z6565 := (m.poolC false [29, 63] [48] 0 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6697 := (m.poolC false [45, 63] [48] 0 0 (by decide))
  have Z6713 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [6, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 45] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  intro h15 h16 h32 h46 h52 h60 h64 h78 h91 h96 h109 h114 h120 h124
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u79 := (R u15 Z705 15)
  have u80 := (R u16 Z758 16)
  have u14 := (R u32 (R u16 (R u15 Z761 15) 16) 32)
  have u12 := (R u32 (R u16 (R u15 Z764 15) 16) 32)
  have u8 := (R u32 (R u16 (R u15 Z766 15) 16) 32)
  have u48 := (R u32 (R u16 (R u15 Z768 15) 16) 32)
  have u116 := (R u52 Z2666 52)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s22544 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z4787 u14 14) u78 78),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u32 Z1187 32),Z6454,(R u32 Z1187 32),(R u32 Z1187 32)⟩,(R Z2077 u120 120),(R (R Z2998 u114 114) u124 124)⟩,⟨⟨(R (R Z250 u8 8) u14 14),(R (R (R (R Z4877 u14 14) u78 78) u109 109) u114 114),(R (R Z250 u8 8) u14 14),(R (R Z250 u8 8) u14 14)⟩,⟨(R (R Z1444 u91 91) u124 124),(R Z6970 u64 64),(R (R Z1444 u91 91) u124 124),(R (R Z1444 u91 91) u124 124)⟩,Z2234,(R (R (R Z3312 u96 96) u120 120) u124 124)⟩,⟨⟨(R u15 Z614 15),(R Z5252 u114 114),(R u15 Z614 15),(R u15 Z614 15)⟩,⟨(R u32 Z1617 32),Z7239,(R u32 Z1617 32),(R u32 Z1617 32)⟩,Z2497,Z3641⟩,⟨⟨(R u53 Z1038 53),(R Z5657 u114 114),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u117 Z1900 117),Z7649,(R u117 Z1900 117),(R u117 Z1900 117)⟩,(R u53 Z2756 53),Z3878⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R (R (R Z4805 u14 14) u78 78) u91 91) u109 109),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u57 Z1250 57),Z6545,(R u57 Z1250 57),(R u57 Z1250 57)⟩,Z2136,(R u60 (R u52 Z3061 52) 60)⟩,⟨⟨(R Z333 u79 79),(R (R (R Z4900 u14 14) u78 78) u120 120),(R Z333 u79 79),(R Z333 u79 79)⟩,⟨Z1487,(R Z7015 u64 64),Z1487,Z1487⟩,Z2279,Z3375⟩,⟨⟨(R u16 (R u15 Z714 15) 16),(R Z5357 u114 114),(R u16 (R u15 Z714 15) 16),(R u16 (R u15 Z714 15) 16)⟩,⟨Z1729,(R Z7291 u64 64),Z1729,Z1729⟩,(R u52 Z2623 52),Z3719⟩,⟨⟨Z1104,(R Z5730 u109 109),Z1104,Z1104⟩,⟨Z1962,(R Z7693 u46 46),Z1962,Z1962⟩,(R u53 Z2817 53),(R (R (R Z4028 u14 14) u78 78) u114 114)⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R (R Z4825 u14 14) u78 78),(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1316,Z6819,Z1316,Z1316⟩,Z2178,Z3195⟩,⟨⟨(R u65 Z424 65),Z5103,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1533,Z7108,Z1533,Z1533⟩,Z2391,Z3536⟩,⟨⟨Z888,(R (R Z5425 u91 91) u114 114),Z888,Z888⟩,⟨Z1789,(R Z7391 u64 64),Z1789,Z1789⟩,(R u60 (R u52 Z2680 52) 60),Z3780⟩,⟨⟨Z1127,(R (R Z5803 u114 114) u120 120),Z1127,Z1127⟩,⟨Z1984,(R Z7726 u64 64),Z1984,Z1984⟩,(R u57 Z2920 57),(R Z4499 u120 120)⟩⟩,⟨⟨⟨Z175,(R (R (R Z4855 u14 14) u78 78) u120 120),Z175,Z175⟩,⟨Z1340,Z6905,Z1340,Z1340⟩,Z2210,(R Z3235 u64 64)⟩,⟨⟨Z493,(R Z5167 u109 109),Z493,Z493⟩,⟨(R u32 Z1562 32),Z7185,(R u32 Z1562 32),(R u32 Z1562 32)⟩,Z2433,Z3591⟩,⟨⟨(R u4 Z976 4),Z5533,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u4 Z1833 4),(R Z7577 u64 64),(R u4 Z1833 4),(R u4 Z1833 4)⟩,(R u53 Z2736 53),Z3840⟩,⟨⟨Z1161,(R Z5865 u120 120),Z1161,Z1161⟩,⟨Z2024,(R Z7802 u64 64),Z2024,Z2024⟩,(R u121 Z2944 121),(R (R Z4758 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R (R (R Z4791 u14 14) u78 78) u109 109),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R Z1205 u8 8),(R Z6490 u64 64),(R Z1205 u8 8),(R Z1205 u8 8)⟩,(R Z2082 u120 120),(R u60 (R u57 Z3002 57) 60)⟩,⟨⟨Z270,(R (R (R Z4882 u14 14) u78 78) u109 109),Z270,Z270⟩,⟨Z1464,Z6979,Z1464,Z1464⟩,Z2238,Z3317⟩,⟨⟨(R (R (R Z648 u78 78) u79 79) u109 109),(R Z5281 u120 120),(R (R (R Z648 u78 78) u79 79) u109 109),(R (R (R Z648 u78 78) u79 79) u109 109)⟩,⟨(R (R u32 Z1628 32) u64 64),(R Z7244 u46 46),(R (R u32 Z1628 32) u64 64),(R (R u32 Z1628 32) u64 64)⟩,(R Z2505 u80 80),Z3651⟩,⟨⟨(R u117 Z1056 117),(R Z5676 u120 120),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u117 Z1913 117),(R Z7659 u64 64),(R u117 Z1913 117),(R u117 Z1913 117)⟩,(R u53 Z2760 53),Z3882⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R (R (R (R Z4809 u14 14) u78 78) u91 91) u120 120),(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u121 Z1271 121),(R Z6565 u64 64),(R u121 Z1271 121),(R u121 Z1271 121)⟩,(R Z2157 u46 46),(R u57 (R u53 Z3116 53) 57)⟩,⟨⟨(R u68 Z372 68),Z5059,(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1498,(R Z7030 u64 64),Z1498,Z1498⟩,(R Z2291 u124 124),Z3415⟩,⟨⟨(R u15 Z723 15),(R Z5378 u120 120),(R u15 Z723 15),(R u15 Z723 15)⟩,⟨Z1738,Z7335,Z1738,Z1738⟩,(R Z2660 u116 116),Z3729⟩,⟨⟨Z1113,(R Z5755 u114 114),Z1113,Z1113⟩,⟨Z1966,(R Z7701 u46 46),Z1966,Z1966⟩,(R u53 Z2822 53),(R (R (R Z4035 u14 14) u78 78) u120 120)⟩⟩,⟨⟨⟨(R u4 Z157 4),(R (R (R Z4842 u14 14) u48 48) u78 78),(R u4 Z157 4),(R u4 Z157 4)⟩,⟨Z1322,(R Z6828 u64 64),Z1322,Z1322⟩,Z2184,Z3200⟩,⟨⟨(R u65 Z431 65),(R Z5111 u120 120),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R (R Z1549 u78 78) u96 96),Z7122,(R (R Z1549 u78 78) u96 96),(R (R Z1549 u78 78) u96 96)⟩,Z2401,Z3550⟩,⟨⟨(R Z913 u114 114),(R (R Z5456 u91 91) u109 109),(R Z913 u114 114),(R Z913 u114 114)⟩,⟨Z1802,Z7501,Z1802,Z1802⟩,(R u53 Z2721 53),Z3806⟩,⟨⟨Z1134,(R (R (R Z5824 u109 109) u114 114) u120 120),Z1134,Z1134⟩,⟨Z2001,Z7735,Z2001,Z2001⟩,(R u57 Z2928 57),(R Z4573 u120 120)⟩⟩,⟨⟨⟨(R u65 Z202 65),(R (R (R Z4860 u14 14) u78 78) u109 109),(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1366,Z6911,Z1366,Z1366⟩,Z2216,Z3244⟩,⟨⟨(R Z543 u91 91),(R Z5183 u120 120),(R Z543 u91 91),(R Z543 u91 91)⟩,⟨Z1568,(R Z7211 u46 46),Z1568,Z1568⟩,(R (R Z2450 u79 79) u109 109),Z3596⟩,⟨⟨(R u4 Z987 4),(R Z5547 u120 120),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u52 (R u4 Z1838 4) 52),Z7633,(R u52 (R u4 Z1838 4) 52),(R u52 (R u4 Z1838 4) 52)⟩,(R u117 Z2741 117),Z3859⟩,⟨⟨Z1166,Z6061,Z1166,Z1166⟩,⟨Z2028,(R Z7833 u46 46),Z2028,Z2028⟩,(R u60 (R u57 Z2948 57) 60),(R (R (R Z4762 u14 14) u78 78) u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R (R Z4795 u14 14) u78 78) u120 120),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R (R Z1230 u96 96) u120 120),(R Z6517 u46 46),(R (R Z1230 u96 96) u120 120),(R (R Z1230 u96 96) u120 120)⟩,(R u57 Z2095 57),(R u57 Z3012 57)⟩,⟨⟨(R Z280 u78 78),(R (R (R Z4889 u14 14) u78 78) u114 114),(R Z280 u78 78),(R Z280 u78 78)⟩,⟨Z1473,(R Z6991 u64 64),Z1473,Z1473⟩,(R u60 Z2245 60),Z3341⟩,⟨⟨(R u16 (R u15 Z706 15) 16),(R Z5303 u120 120),(R u16 (R u15 Z706 15) 16),(R u16 (R u15 Z706 15) 16)⟩,⟨(R u65 Z1692 65),(R Z7256 u64 64),(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R u57 (R u53 Z2524 53) 57),Z3686⟩,⟨⟨(R u117 Z1064 117),(R (R Z5694 u114 114) u120 120),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1937,(R Z7672 u64 64),Z1937,Z1937⟩,(R u117 Z2787 117),Z3886⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R (R Z4815 u14 14) u78 78),(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨Z1294,(R (R Z6697 u46 46) u64 64),Z1294,Z1294⟩,Z2164,(R u121 (R u117 Z3142 117) 121)⟩,⟨⟨Z387,(R Z5069 u120 120),Z387,Z387⟩,⟨(R u32 Z1502 32),Z7041,(R u32 Z1502 32),(R u32 Z1502 32)⟩,(R Z2316 u46 46),Z3467⟩,⟨⟨(R u65 Z845 65),(R (R Z5393 u109 109) u120 120),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R Z1762 u114 114),Z7350,(R Z1762 u114 114),(R Z1762 u114 114)⟩,Z2665,Z3735⟩,⟨⟨Z1118,(R (R Z5764 u109 109) u120 120),Z1118,Z1118⟩,⟨Z1971,(R Z7708 u46 46),Z1971,Z1971⟩,(R u117 Z2846 117),(R Z4173 u120 120)⟩⟩,⟨⟨⟨(R u68 Z163 68),(R (R Z4847 u14 14) u78 78),(R u68 Z163 68),(R u68 Z163 68)⟩,⟨Z1329,(R Z6882 u64 64),Z1329,Z1329⟩,Z2188,Z3206⟩,⟨⟨(R (R Z462 u12 12) u14 14),Z5133,(R (R Z462 u12 12) u14 14),(R (R Z462 u12 12) u14 14)⟩,⟨(R u32 Z1554 32),(R (R Z7169 u46 46) u64 64),(R u32 Z1554 32),(R u32 Z1554 32)⟩,Z2415,Z3566⟩,⟨⟨Z935,(R (R Z5477 u91 91) u120 120),Z935,Z935⟩,⟨Z1814,Z7513,Z1814,Z1814⟩,(R u53 Z2726 53),Z3827⟩,⟨⟨Z1150,(R (R Z5833 u109 109) u120 120),Z1150,Z1150⟩,⟨Z2008,Z7754,Z2008,Z2008⟩,(R u121 Z2933 121),(R Z4631 u109 109)⟩⟩,⟨⟨⟨(R u65 Z212 65),(R (R Z4866 u14 14) u78 78),(R u65 Z212 65),(R u65 Z212 65)⟩,⟨(R u60 Z1398 60),Z6920,(R u60 Z1398 60),(R u60 Z1398 60)⟩,Z2221,Z3256⟩,⟨⟨(R u68 Z580 68),(R Z5211 u91 91),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R u15 Z1572 15),Z7227,(R u15 Z1572 15),(R u15 Z1572 15)⟩,Z2482,Z3614⟩,⟨⟨(R u68 Z1002 68),(R (R Z5562 u109 109) u120 120),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u68 Z1857 68),Z7640,(R u68 Z1857 68),(R u68 Z1857 68)⟩,(R u117 Z2745 117),Z3864⟩,⟨⟨Z1176,Z6193,Z1176,Z1176⟩,⟨(R (R Z2052 u8 8) u48 48),(R Z7841 u64 64),(R (R Z2052 u8 8) u48 48),(R (R Z2052 u8 8) u48 48)⟩,(R u57 Z2952 57),(R (R Z4767 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R (R Z4801 u14 14) u78 78) u91 91),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1235,(R Z6531 u64 64),Z1235,Z1235⟩,(R u121 Z2119 121),(R u121 Z3036 121)⟩,⟨⟨(R Z328 u79 79),(R (R (R Z4894 u14 14) u78 78) u120 120),(R Z328 u79 79),(R Z328 u79 79)⟩,⟨Z1478,(R Z7005 u46 46),Z1478,Z1478⟩,Z2269,Z3355⟩,⟨⟨(R u16 (R u15 Z710 15) 16),(R (R Z5319 u91 91) u109 109),(R u16 (R u15 Z710 15) 16),(R u16 (R u15 Z710 15) 16)⟩,⟨(R u65 Z1703 65),Z7280,(R u65 Z1703 65),(R u65 Z1703 65)⟩,(R u121 (R u117 Z2551 117) 121),Z3710⟩,⟨⟨Z1076,Z5716,Z1076,Z1076⟩,⟨Z1952,(R Z7682 u46 46),Z1952,Z1952⟩,Z2806,(R (R Z4003 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R (R (R Z4820 u14 14) u78 78) u114 114),(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1310,Z6752,Z1310,Z1310⟩,Z2174,(R Z3180 u64 64)⟩,⟨⟨(R u65 Z415 65),(R Z5091 u91 91),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u32 Z1513 32),Z7050,(R u32 Z1513 32),(R u32 Z1513 32)⟩,Z2321,Z3498⟩,⟨⟨Z879,(R Z5408 u120 120),Z879,Z879⟩,⟨Z1776,Z7367,Z1776,Z1776⟩,(R u52 Z2672 52),Z3741⟩,⟨⟨Z1123,(R Z5785 u120 120),Z1123,Z1123⟩,⟨Z1975,Z7720,Z1975,Z1975⟩,(R Z2883 u64 64),(R Z4299 u120 120)⟩⟩,⟨⟨⟨(R u68 Z171 68),(R (R (R Z4851 u14 14) u78 78) u109 109),(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1336,Z6895,Z1336,Z1336⟩,Z2196,Z3211⟩,⟨⟨(R Z487 u78 78),(R Z5153 u120 120),(R Z487 u78 78),(R Z487 u78 78)⟩,⟨(R u32 Z1558 32),Z7178,(R u32 Z1558 32),(R u32 Z1558 32)⟩,(R u15 Z2419 15),Z3575⟩,⟨⟨(R Z964 u91 91),(R (R Z5504 u91 91) u120 120),(R Z964 u91 91),(R Z964 u91 91)⟩,⟨(R u4 Z1825 4),(R (R Z7563 u46 46) u64 64),(R u4 Z1825 4),(R u4 Z1825 4)⟩,(R u53 Z2731 53),Z3833⟩,⟨⟨Z1155,(R (R (R Z5839 u48 48) u114 114) u120 120),Z1155,Z1155⟩,⟨Z2018,(R Z7783 u46 46),Z2018,Z2018⟩,(R u121 Z2938 121),(R (R (R Z4753 u14 14) u78 78) u91 91)⟩⟩,⟨⟨⟨(R u65 Z219 65),(R (R Z4871 u14 14) u78 78),(R u65 Z219 65),(R u65 Z219 65)⟩,⟨(R u60 (R u32 Z1412 32) 60),Z6929,(R u60 (R u32 Z1412 32) 60),(R u60 (R u32 Z1412 32) 60)⟩,Z2225,Z3260⟩,⟨⟨(R u68 Z592 68),Z5224,(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R (R (R Z1604 u79 79) u91 91) u96 96),Z7232,(R (R (R Z1604 u79 79) u91 91) u96 96),(R (R (R Z1604 u79 79) u91 91) u96 96)⟩,Z2488,Z3620⟩,⟨⟨(R u68 Z1013 68),(R Z5577 u120 120),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u53 Z1874 53),Z7645,(R u53 Z1874 53),(R u53 Z1874 53)⟩,(R u117 Z2751 117),Z3874⟩,⟨⟨Z1180,Z6361,Z1180,Z1180⟩,Z2061,(R u57 Z2956 57),(R (R (R Z4780 u14 14) u78 78) u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R (R Z4788 u14 14) u78 78),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u32 Z1191 32),Z6456,(R u32 Z1191 32),(R u32 Z1191 32)⟩,(R Z2079 u120 120),Z2999⟩,⟨⟨(R Z253 u14 14),(R (R (R Z4878 u14 14) u78 78) u109 109),(R Z253 u14 14),(R Z253 u14 14)⟩,⟨(R (R (R Z1445 u91 91) u96 96) u124 124),Z6972,(R (R (R Z1445 u91 91) u96 96) u124 124),(R (R (R Z1445 u91 91) u96 96) u124 124)⟩,Z2235,(R (R Z3313 u96 96) u124 124)⟩,⟨⟨(R u15 Z615 15),(R Z5254 u120 120),(R u15 Z615 15),(R u15 Z615 15)⟩,⟨(R u32 (R u16 Z1618 16) 32),Z7241,(R u32 (R u16 Z1618 16) 32),(R u32 (R u16 Z1618 16) 32)⟩,(R Z2502 u80 80),Z3642⟩,⟨⟨(R u53 Z1039 53),(R Z5659 u120 120),(R u53 Z1039 53),(R u53 Z1039 53)⟩,⟨(R u117 Z1903 117),(R Z7651 u64 64),(R u117 Z1903 117),(R u117 Z1903 117)⟩,(R u53 Z2757 53),Z3879⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R (R (R Z4806 u14 14) u48 48) u78 78) u91 91),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1256,Z6549,Z1256,Z1256⟩,Z2138,(R u60 (R u52 Z3072 52) 60)⟩,⟨⟨(R u68 Z361 68),(R (R Z4903 u14 14) u78 78),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1495,(R Z7021 u64 64),Z1495,Z1495⟩,Z2281,Z3376⟩,⟨⟨(R u16 (R u15 Z715 15) 16),(R Z5359 u120 120),(R u16 (R u15 Z715 15) 16),(R u16 (R u15 Z715 15) 16)⟩,⟨Z1734,Z7332,Z1734,Z1734⟩,Z2639,Z3721⟩,⟨⟨Z1105,(R Z5743 u120 120),Z1105,Z1105⟩,⟨Z1963,Z7694,Z1963,Z1963⟩,(R u53 Z2819 53),(R (R Z4029 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R (R Z4839 u14 14) u78 78),(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1317,Z6821,Z1317,Z1317⟩,Z2179,Z3197⟩,⟨⟨(R u65 Z427 65),Z5104,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1535,Z7110,Z1535,Z1535⟩,(R (R Z2397 u78 78) u109 109),Z3538⟩,⟨⟨Z895,(R Z5426 u91 91),Z895,Z895⟩,⟨Z1790,(R Z7392 u46 46),Z1790,Z1790⟩,(R u60 (R u52 Z2681 52) 60),Z3789⟩,⟨⟨Z1128,(R Z5807 u120 120),Z1128,Z1128⟩,⟨Z1986,(R Z7727 u46 46),Z1986,Z1986⟩,(R u57 Z2921 57),(R Z4521 u109 109)⟩⟩,⟨⟨⟨(R u1 Z176 1),(R (R Z4857 u14 14) u78 78),(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1344,Z6906,Z1344,Z1344⟩,Z2212,Z3237⟩,⟨⟨(R u15 Z512 15),(R (R Z5168 u109 109) u120 120),(R u15 Z512 15),(R u15 Z512 15)⟩,⟨(R u32 (R u15 Z1563 15) 32),(R Z7187 u64 64),(R u32 (R u15 Z1563 15) 32),(R u32 (R u15 Z1563 15) 32)⟩,Z2435,Z3593⟩,⟨⟨(R u52 (R u4 Z980 4) 52),(R Z5536 u114 114),(R u52 (R u4 Z980 4) 52),(R u52 (R u4 Z980 4) 52)⟩,⟨(R u52 (R u4 Z1834 4) 52),Z7579,(R u52 (R u4 Z1834 4) 52),(R u52 (R u4 Z1834 4) 52)⟩,(R u117 Z2737 117),Z3841⟩,⟨⟨Z1163,(R Z5871 u120 120),Z1163,Z1163⟩,⟨Z2025,(R Z7812 u46 46),Z2025,Z2025⟩,(R u121 Z2945 121),(R (R Z4759 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R (R Z4792 u14 14) u48 48) u78 78),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z1209,(R Z6492 u64 64),Z1209,Z1209⟩,Z2083,(R u60 (R u57 Z3003 57) 60)⟩,⟨⟨(R Z275 u78 78),(R (R (R (R Z4883 u14 14) u48 48) u78 78) u114 114),(R Z275 u78 78),(R Z275 u78 78)⟩,⟨Z1469,(R Z6981 u64 64),Z1469,Z1469⟩,Z2240,Z3331⟩,⟨⟨(R (R (R Z649 u78 78) u79 79) u109 109),(R Z5287 u109 109),(R (R (R Z649 u78 78) u79 79) u109 109),(R (R (R Z649 u78 78) u79 79) u109 109)⟩,⟨Z1659,Z7245,Z1659,Z1659⟩,(R Z2506 u80 80),Z3675⟩,⟨⟨(R u117 Z1058 117),(R Z5682 u109 109),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R Z1919 u109 109),Z7661,(R Z1919 u109 109),(R Z1919 u109 109)⟩,(R u53 Z2761 53),Z3883⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R (R (R Z4811 u14 14) u78 78) u91 91),(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u121 Z1279 121),(R Z6568 u64 64),(R u121 Z1279 121),(R u121 Z1279 121)⟩,(R Z2159 u46 46),(R u57 (R u53 Z3122 53) 57)⟩,⟨⟨(R u68 Z373 68),Z5061,(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1499,(R Z7031 u46 46),Z1499,Z1499⟩,(R Z2292 u124 124),Z3417⟩,⟨⟨(R u15 Z731 15),(R Z5382 u109 109),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1743,Z7340,Z1743,Z1743⟩,(R Z2661 u116 116),Z3730⟩,⟨⟨Z1115,Z5756,Z1115,Z1115⟩,⟨Z1968,Z7702,Z1968,Z1968⟩,(R u117 Z2843 117),(R (R (R Z4036 u14 14) u78 78) u120 120)⟩⟩,⟨⟨⟨(R (R (R u4 Z158 4) u8 8) u12 12),(R (R (R Z4843 u14 14) u78 78) u114 114),(R (R (R u4 Z158 4) u8 8) u12 12),(R (R (R u4 Z158 4) u8 8) u12 12)⟩,⟨Z1325,Z6833,Z1325,Z1325⟩,Z2185,Z3203⟩,⟨⟨Z436,Z5127,Z436,Z436⟩,⟨(R (R Z1550 u78 78) u96 96),(R Z7124 u46 46),(R (R Z1550 u78 78) u96 96),(R (R Z1550 u78 78) u96 96)⟩,Z2412,Z3560⟩,⟨⟨(R Z914 u114 114),(R Z5471 u91 91),(R Z914 u114 114),(R Z914 u114 114)⟩,⟨Z1803,Z7502,Z1803,Z1803⟩,(R u53 Z2722 53),Z3809⟩,⟨⟨Z1135,(R (R Z5827 u109 109) u114 114),Z1135,Z1135⟩,⟨Z2003,(R Z7740 u64 64),Z2003,Z2003⟩,(R u57 Z2929 57),(R Z4575 u120 120)⟩⟩,⟨⟨⟨(R u65 Z206 65),(R (R (R Z4862 u14 14) u78 78) u114 114),(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1367,(R Z6913 u46 46),Z1367,Z1367⟩,Z2217,Z3245⟩,⟨⟨(R (R Z544 u79 79) u91 91),(R Z5188 u120 120),(R (R Z544 u79 79) u91 91),(R (R Z544 u79 79) u91 91)⟩,⟨(R u15 Z1569 15),Z7215,(R u15 Z1569 15),(R u15 Z1569 15)⟩,(R (R Z2451 u79 79) u109 109),Z3601⟩,⟨⟨(R u52 (R u4 Z989 4) 52),(R Z5553 u114 114),(R u52 (R u4 Z989 4) 52),(R u52 (R u4 Z989 4) 52)⟩,⟨(R u68 Z1848 68),Z7634,(R u68 Z1848 68),(R u68 Z1848 68)⟩,(R u117 Z2742 117),Z3860⟩,⟨⟨Z1169,(R Z6098 u64 64),Z1169,Z1169⟩,⟨Z2029,(R Z7836 u64 64),Z2029,Z2029⟩,(R u60 (R u57 Z2949 57) 60),(R (R Z4763 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4797 u14 14) u78 78),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R Z1232 u96 96) u120 120),(R Z6519 u46 46),(R (R Z1232 u96 96) u120 120),(R (R Z1232 u96 96) u120 120)⟩,(R u57 Z2102 57),(R u57 Z3013 57)⟩,⟨⟨(R u15 Z301 15),(R (R (R (R Z4890 u14 14) u78 78) u114 114) u120 120),(R u15 Z301 15),(R u15 Z301 15)⟩,⟨Z1474,(R Z6997 u46 46),Z1474,Z1474⟩,(R u60 Z2250 60),Z3351⟩,⟨⟨(R u16 (R u15 Z707 15) 16),(R Z5308 u120 120),(R u16 (R u15 Z707 15) 16),(R u16 (R u15 Z707 15) 16)⟩,⟨(R u65 Z1694 65),(R Z7261 u46 46),(R u65 Z1694 65),(R u65 Z1694 65)⟩,(R u57 (R u53 Z2525 53) 57),Z3690⟩,⟨⟨(R u117 Z1065 117),(R Z5696 u114 114),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R Z1945 u46 46),(R Z7674 u46 46),(R Z1945 u46 46),(R Z1945 u46 46)⟩,(R u117 Z2788 117),(R (R Z3979 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R (R Z4816 u14 14) u78 78),(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨Z1296,Z6713,Z1296,Z1296⟩,Z2166,(R u121 (R u117 Z3149 117) 121)⟩,⟨⟨(R u1 Z389 1),Z5071,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u32 Z1504 32),Z7043,(R u32 Z1504 32),(R u32 Z1504 32)⟩,(R Z2318 u46 46),Z3488⟩,⟨⟨(R u65 Z851 65),(R Z5396 u109 109),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R Z1763 u114 114),(R Z7352 u64 64),(R Z1763 u114 114),(R Z1763 u114 114)⟩,(R u52 Z2667 52),Z3737⟩,⟨⟨Z1119,(R Z5766 u109 109),Z1119,Z1119⟩,⟨Z1972,(R Z7711 u64 64),Z1972,Z1972⟩,(R u117 Z2847 117),Z4275⟩⟩,⟨⟨⟨(R u68 Z168 68),(R (R Z4848 u14 14) u78 78),(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1330,Z6884,Z1330,Z1330⟩,Z2189,Z3207⟩,⟨⟨(R Z464 u12 12),(R Z5134 u120 120),(R Z464 u12 12),(R Z464 u12 12)⟩,⟨(R u32 Z1555 32),(R Z7171 u64 64),(R u32 Z1555 32),(R u32 Z1555 32)⟩,(R u15 Z2416 15),Z3570⟩,⟨⟨Z940,(R (R Z5483 u91 91) u109 109),Z940,Z940⟩,⟨Z1815,Z7516,Z1815,Z1815⟩,(R u53 Z2727 53),Z3829⟩,⟨⟨Z1151,(R (R Z5834 u109 109) u120 120),Z1151,Z1151⟩,⟨Z2010,(R Z7758 u64 64),Z2010,Z2010⟩,(R u121 Z2934 121),(R (R Z4651 u48 48) u114 114)⟩⟩,⟨⟨⟨(R u65 Z213 65),(R (R Z4867 u14 14) u78 78),(R u65 Z213 65),(R u65 Z213 65)⟩,⟨(R u32 Z1399 32),Z6921,(R u32 Z1399 32),(R u32 Z1399 32)⟩,Z2222,Z3257⟩,⟨⟨(R u68 Z581 68),(R Z5217 u91 91),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1594,Z7228,Z1594,Z1594⟩,Z2483,Z3615⟩,⟨⟨(R u68 Z1004 68),(R Z5564 u109 109),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u68 Z1859 68),(R Z7642 u64 64),(R u68 Z1859 68),(R u68 Z1859 68)⟩,(R u117 Z2747 117),Z3866⟩,⟨⟨Z1177,(R Z6218 u46 46),Z1177,Z1177⟩,⟨(R (R Z2055 u8 8) u48 48),(R (R Z7845 u46 46) u64 64),(R (R Z2055 u8 8) u48 48),(R (R Z2055 u8 8) u48 48)⟩,(R u57 Z2953 57),(R (R (R Z4769 u14 14) u78 78) u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R (R Z4802 u14 14) u78 78) u91 91),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u57 Z1239 57),Z6533,(R u57 Z1239 57),(R u57 Z1239 57)⟩,(R u121 Z2123 121),(R u121 Z3037 121)⟩,⟨⟨(R Z329 u79 79),(R (R Z4896 u14 14) u78 78),(R Z329 u79 79),(R Z329 u79 79)⟩,⟨Z1479,Z7006,Z1479,Z1479⟩,Z2270,Z3357⟩,⟨⟨(R u16 (R u15 Z711 15) 16),(R Z5322 u91 91),(R u16 (R u15 Z711 15) 16),(R u16 (R u15 Z711 15) 16)⟩,⟨Z1706,(R Z7282 u64 64),Z1706,Z1706⟩,(R u52 Z2576 52),Z3712⟩,⟨⟨Z1098,(R Z5721 u120 120),Z1098,Z1098⟩,⟨Z1954,(R (R Z7684 u46 46) u64 64),Z1954,Z1954⟩,(R u53 Z2808 53),(R (R Z4009 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R (R Z4821 u14 14) u78 78),(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1311,Z6758,Z1311,Z1311⟩,Z2175,(R (R Z3181 u46 46) u64 64)⟩,⟨⟨(R u65 Z418 65),(R Z5093 u91 91),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u32 Z1515 32),(R Z7052 u64 64),(R u32 Z1515 32),(R u32 Z1515 32)⟩,Z2385,Z3505⟩,⟨⟨Z882,(R Z5413 u120 120),Z882,Z882⟩,⟨Z1782,(R Z7369 u64 64),Z1782,Z1782⟩,(R u60 (R u52 Z2677 52) 60),Z3756⟩,⟨⟨Z1124,(R (R Z5792 u109 109) u120 120),Z1124,Z1124⟩,⟨Z1976,(R Z7722 u64 64),Z1976,Z1976⟩,(R u57 Z2914 57),(R Z4315 u91 91)⟩⟩,⟨⟨⟨(R u68 Z172 68),(R (R (R Z4852 u14 14) u48 48) u78 78),(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1337,Z6898,Z1337,Z1337⟩,Z2198,(R Z3232 u64 64)⟩,⟨⟨(R Z488 u78 78),(R Z5157 u109 109),(R Z488 u78 78),(R Z488 u78 78)⟩,⟨(R u32 (R u15 Z1559 15) 32),Z7179,(R u32 (R u15 Z1559 15) 32),(R u32 (R u15 Z1559 15) 32)⟩,(R u15 Z2420 15),Z3577⟩,⟨⟨(R Z967 u91 91),(R (R Z5505 u91 91) u120 120),(R Z967 u91 91),(R Z967 u91 91)⟩,⟨(R u4 Z1827 4),Z7567,(R u4 Z1827 4),(R u4 Z1827 4)⟩,(R u53 Z2732 53),Z3835⟩,⟨⟨Z1157,(R (R Z5843 u48 48) u120 120),Z1157,Z1157⟩,⟨Z2021,(R Z7786 u64 64),Z2021,Z2021⟩,(R u121 Z2940 121),(R (R Z4754 u14 14) u78 78)⟩⟩,⟨⟨⟨Z225,(R (R (R Z4872 u14 14) u78 78) u120 120),Z225,Z225⟩,⟨(R (R Z1441 u91 91) u96 96),(R Z6931 u64 64),(R (R Z1441 u91 91) u96 96),(R (R Z1441 u91 91) u96 96)⟩,Z2228,Z3261⟩,⟨⟨(R Z595 u80 80),Z5226,(R Z595 u80 80),(R Z595 u80 80)⟩,⟨(R u32 (R u16 Z1609 16) 32),(R Z7234 u46 46),(R u32 (R u16 Z1609 16) 32),(R u32 (R u16 Z1609 16) 32)⟩,Z2491,Z3633⟩,⟨⟨(R u53 Z1027 53),(R Z5582 u120 120),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R u53 Z1879 53),Z7646,(R u53 Z1879 53),(R u53 Z1879 53)⟩,(R u117 Z2752 117),Z3875⟩,⟨⟨Z1181,Z6409,Z1181,Z1181⟩,Z2065,(R u121 Z2978 121),(R (R Z4783 u14 14) u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R Z4789 u14 14) u78 78),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u32 Z1197 32),(R Z6477 u46 46),(R u32 Z1197 32),(R u32 Z1197 32)⟩,(R Z2080 u120 120),(R u60 (R u57 Z3000 57) 60)⟩,⟨⟨(R (R Z254 u8 8) u14 14),(R (R (R (R Z4879 u14 14) u78 78) u109 109) u120 120),(R (R Z254 u8 8) u14 14),(R (R Z254 u8 8) u14 14)⟩,⟨(R (R Z1446 u96 96) u124 124),Z6973,(R (R Z1446 u96 96) u124 124),(R (R Z1446 u96 96) u124 124)⟩,Z2236,(R (R (R Z3315 u96 96) u120 120) u124 124)⟩,⟨⟨(R (R Z646 u78 78) u79 79),Z5263,(R (R Z646 u78 78) u79 79),(R (R Z646 u78 78) u79 79)⟩,⟨(R u32 (R u16 Z1620 16) 32),Z7242,(R u32 (R u16 Z1620 16) 32),(R u32 (R u16 Z1620 16) 32)⟩,(R Z2503 u80 80),Z3644⟩,⟨⟨(R u53 Z1041 53),(R Z5672 u109 109),(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨(R u117 Z1907 117),(R Z7656 u46 46),(R u117 Z1907 117),(R u117 Z1907 117)⟩,(R u53 Z2758 53),Z3880⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R (R (R Z4807 u14 14) u78 78) u91 91) u114 114),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u121 Z1268 121),(R Z6553 u46 46),(R u121 Z1268 121),(R u121 Z1268 121)⟩,Z2140,(R (R u60 Z3075 60) u64 64)⟩,⟨⟨(R u68 Z366 68),Z5057,(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1496,(R Z7023 u46 46),Z1496,Z1496⟩,(R Z2289 u124 124),Z3380⟩,⟨⟨(R u15 Z717 15),(R Z5369 u120 120),(R u15 Z717 15),(R u15 Z717 15)⟩,⟨Z1735,Z7333,Z1735,Z1735⟩,Z2658,Z3722⟩,⟨⟨Z1107,(R Z5749 u120 120),Z1107,Z1107⟩,⟨Z1964,(R Z7696 u64 64),Z1964,Z1964⟩,(R u53 Z2820 53),(R (R (R Z4033 u14 14) u78 78) u120 120)⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R (R Z4840 u14 14) u78 78),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1319,Z6823,Z1319,Z1319⟩,Z2180,Z3198⟩,⟨⟨(R u65 Z428 65),Z5106,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1544,Z7112,Z1544,Z1544⟩,(R (R Z2398 u78 78) u109 109),Z3540⟩,⟨⟨Z901,(R (R Z5448 u91 91) u114 114),Z901,Z901⟩,⟨Z1791,(R (R Z7394 u46 46) u64 64),Z1791,Z1791⟩,(R u60 (R u52 Z2683 52) 60),Z3801⟩,⟨⟨Z1129,(R Z5812 u120 120),Z1129,Z1129⟩,⟨Z1998,(R (R Z7729 u46 46) u64 64),Z1998,Z1998⟩,(R u57 Z2922 57),(R Z4523 u109 109)⟩⟩,⟨⟨⟨(R u1 Z180 1),(R (R Z4858 u14 14) u78 78),(R u1 Z180 1),(R u1 Z180 1)⟩,⟨Z1363,Z6907,Z1363,Z1363⟩,Z2213,Z3242⟩,⟨⟨Z523,(R Z5171 u109 109),Z523,Z523⟩,⟨(R u15 Z1565 15),Z7203,(R u15 Z1565 15),(R u15 Z1565 15)⟩,Z2444,Z3594⟩,⟨⟨(R u4 Z984 4),(R Z5538 u120 120),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u4 Z1836 4),(R Z7593 u46 46),(R u4 Z1836 4),(R u4 Z1836 4)⟩,(R u117 Z2738 117),Z3854⟩,⟨⟨Z1164,Z5914,Z1164,Z1164⟩,⟨Z2026,(R (R Z7814 u46 46) u64 64),Z2026,Z2026⟩,Z2946,(R (R (R Z4760 u14 14) u78 78) u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R (R Z4793 u14 14) u78 78) u114 114),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1211,Z6493,Z1211,Z1211⟩,(R u57 Z2086 57),(R u57 Z3010 57)⟩,⟨⟨(R Z276 u78 78),(R (R (R Z4884 u14 14) u48 48) u78 78),(R Z276 u78 78),(R Z276 u78 78)⟩,⟨Z1470,Z6983,Z1470,Z1470⟩,Z2241,Z3337⟩,⟨⟨(R (R Z650 u78 78) u109 109),(R (R Z5288 u109 109) u120 120),(R (R Z650 u78 78) u109 109),(R (R Z650 u78 78) u109 109)⟩,⟨(R u1 Z1663 1),(R Z7247 u64 64),(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R u57 (R u53 Z2512 53) 57),Z3680⟩,⟨⟨(R u117 Z1059 117),(R (R Z5683 u109 109) u120 120),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨Z1924,(R Z7663 u46 46),Z1924,Z1924⟩,(R u53 Z2762 53),Z3884⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R (R (R Z4812 u14 14) u78 78) u91 91),(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u121 Z1280 121),(R Z6658 u46 46),(R u121 Z1280 121),(R u121 Z1280 121)⟩,(R Z2161 u46 46),(R u57 (R u53 Z3123 53) 57)⟩,⟨⟨(R u68 Z379 68),Z5064,(R u68 Z379 68),(R u68 Z379 68)⟩,⟨Z1500,(R (R Z7033 u46 46) u64 64),Z1500,Z1500⟩,(R Z2293 u124 124),Z3418⟩,⟨⟨(R u1 Z814 1),(R Z5386 u120 120),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1760,(R Z7342 u64 64),Z1760,Z1760⟩,(R Z2662 u116 116),Z3732⟩,⟨⟨Z1116,(R Z5757 u120 120),Z1116,Z1116⟩,⟨Z1969,(R Z7704 u64 64),Z1969,Z1969⟩,(R u117 Z2844 117),(R (R Z4041 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u68 Z160 68),(R (R Z4844 u14 14) u78 78),(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z1326,Z6857,Z1326,Z1326⟩,Z2186,Z3204⟩,⟨⟨Z440,Z5129,Z440,Z440⟩,⟨(R (R Z1552 u78 78) u96 96),(R Z7127 u64 64),(R (R Z1552 u78 78) u96 96),(R (R Z1552 u78 78) u96 96)⟩,Z2413,Z3563⟩,⟨⟨(R Z916 u114 114),(R (R Z5473 u91 91) u109 109),(R Z916 u114 114),(R Z916 u114 114)⟩,⟨Z1808,(R Z7511 u64 64),Z1808,Z1808⟩,(R u53 Z2724 53),Z3823⟩,⟨⟨Z1137,(R (R Z5828 u109 109) u120 120),Z1137,Z1137⟩,⟨Z2005,(R Z7747 u64 64),Z2005,Z2005⟩,(R u121 Z2930 121),(R Z4591 u109 109)⟩⟩,⟨⟨⟨(R u65 Z207 65),(R (R Z4863 u14 14) u78 78),(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1394,Z6914,Z1394,Z1394⟩,Z2219,Z3246⟩,⟨⟨(R (R Z545 u79 79) u91 91),(R Z5200 u109 109),(R (R Z545 u79 79) u91 91),(R (R Z545 u79 79) u91 91)⟩,⟨(R u15 Z1570 15),Z7220,(R u15 Z1570 15),(R u15 Z1570 15)⟩,(R (R Z2453 u79 79) u109 109),Z3602⟩,⟨⟨(R u52 (R u4 Z990 4) 52),Z5554,(R u52 (R u4 Z990 4) 52),(R u52 (R u4 Z990 4) 52)⟩,⟨(R u68 Z1851 68),Z7637,(R u68 Z1851 68),(R u68 Z1851 68)⟩,(R u117 Z2743 117),Z3861⟩,⟨⟨Z1172,(R Z6100 u64 64),Z1172,Z1172⟩,⟨Z2030,(R Z7837 u46 46),Z2030,Z2030⟩,(R u60 (R u57 Z2950 57) 60),(R (R (R Z4764 u14 14) u78 78) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4798 u14 14) u78 78),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R (R Z1233 u96 96) u120 120),Z6522,(R (R Z1233 u96 96) u120 120),(R (R Z1233 u96 96) u120 120)⟩,(R u121 Z2112 121),(R u57 Z3014 57)⟩,⟨⟨Z311,(R (R (R Z4892 u14 14) u78 78) u114 114),Z311,Z311⟩,⟨Z1475,Z6998,Z1475,Z1475⟩,(R u60 Z2256 60),Z3352⟩,⟨⟨(R u16 (R u15 Z708 15) 16),(R Z5316 u91 91),(R u16 (R u15 Z708 15) 16),(R u16 (R u15 Z708 15) 16)⟩,⟨(R u65 Z1698 65),Z7262,(R u65 Z1698 65),(R u65 Z1698 65)⟩,(R u121 (R u117 Z2544 117) 121),Z3691⟩,⟨⟨(R u117 Z1067 117),(R Z5698 u120 120),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R Z1948 u46 46),(R Z7677 u64 64),(R Z1948 u46 46),(R Z1948 u46 46)⟩,(R u117 Z2789 117),(R (R (R Z3991 u14 14) u78 78) u91 91)⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R (R Z4817 u14 14) u78 78),(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1302,(R Z6730 u64 64),Z1302,Z1302⟩,Z2167,Z3158⟩,⟨⟨(R u1 Z392 1),(R Z5084 u120 120),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1505,Z7044,Z1505,Z1505⟩,(R Z2319 u46 46),Z3489⟩,⟨⟨Z859,(R (R Z5399 u48 48) u120 120),Z859,Z859⟩,⟨(R Z1764 u114 114),(R Z7361 u64 64),(R Z1764 u114 114),(R Z1764 u114 114)⟩,(R u60 (R u52 Z2668 52) 60),Z3738⟩,⟨⟨Z1120,(R (R Z5775 u114 114) u120 120),Z1120,Z1120⟩,⟨Z1973,Z7713,Z1973,Z1973⟩,(R u117 Z2848 117),(R Z4291 u114 114)⟩⟩,⟨⟨⟨(R u68 Z169 68),(R (R Z4849 u14 14) u78 78),(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1331,Z6892,Z1331,Z1331⟩,Z2193,Z3208⟩,⟨⟨(R (R Z466 u12 12) u14 14),Z5139,(R (R Z466 u12 12) u14 14),(R (R Z466 u12 12) u14 14)⟩,⟨(R u32 (R u15 Z1556 15) 32),Z7176,(R u32 (R u15 Z1556 15) 32),(R u32 (R u15 Z1556 15) 32)⟩,(R u15 Z2417 15),Z3572⟩,⟨⟨Z950,(R (R (R Z5484 u91 91) u109 109) u120 120),Z950,Z950⟩,⟨Z1816,(R Z7521 u64 64),Z1816,Z1816⟩,(R u53 Z2728 53),Z3830⟩,⟨⟨Z1153,(R Z5837 u109 109),Z1153,Z1153⟩,⟨Z2012,(R (R Z7765 u46 46) u64 64),Z2012,Z2012⟩,(R u121 Z2936 121),(R Z4685 u114 114)⟩⟩,⟨⟨⟨(R u65 Z214 65),(R (R (R Z4868 u14 14) u78 78) u109 109),(R u65 Z214 65),(R u65 Z214 65)⟩,⟨(R u60 (R u32 Z1401 32) 60),Z6923,(R u60 (R u32 Z1401 32) 60),(R u60 (R u32 Z1401 32) 60)⟩,Z2223,Z3258⟩,⟨⟨(R u68 Z586 68),(R (R Z5218 u91 91) u120 120),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R (R (R Z1600 u79 79) u91 91) u96 96),Z7229,(R (R (R Z1600 u79 79) u91 91) u96 96),(R (R (R Z1600 u79 79) u91 91) u96 96)⟩,Z2485,Z3617⟩,⟨⟨(R u68 Z1008 68),(R Z5572 u114 114),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u68 Z1862 68),Z7643,(R u68 Z1862 68),(R u68 Z1862 68)⟩,(R u117 Z2748 117),Z3868⟩,⟨⟨Z1178,Z6253,Z1178,Z1178⟩,⟨(R (R Z2056 u8 8) u48 48),(R Z7847 u64 64),(R (R Z2056 u8 8) u48 48),(R (R Z2056 u8 8) u48 48)⟩,(R u57 Z2954 57),(R (R (R Z4778 u14 14) u78 78) u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R (R Z4803 u14 14) u78 78) u91 91),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u57 Z1242 57),Z6537,(R u57 Z1242 57),(R u57 Z1242 57)⟩,(R u121 Z2125 121),(R u121 Z3039 121)⟩,⟨⟨Z330,(R (R Z4897 u14 14) u78 78),Z330,Z330⟩,⟨Z1481,(R Z7008 u64 64),Z1481,Z1481⟩,Z2273,Z3359⟩,⟨⟨(R u16 (R u15 Z712 15) 16),(R (R Z5323 u91 91) u120 120),(R u16 (R u15 Z712 15) 16),(R u16 (R u15 Z712 15) 16)⟩,⟨Z1712,(R Z7287 u46 46),Z1712,Z1712⟩,Z2585,Z3716⟩,⟨⟨Z1100,(R Z5727 u109 109),Z1100,Z1100⟩,⟨Z1957,(R Z7686 u64 64),Z1957,Z1957⟩,(R u53 Z2809 53),(R (R Z4011 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R (R (R Z4822 u14 14) u78 78) u120 120),(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1313,(R Z6763 u64 64),Z1313,Z1313⟩,Z2176,(R (R Z3182 u46 46) u64 64)⟩,⟨⟨(R u65 Z421 65),(R Z5097 u91 91),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R Z1525 u14 14),Z7089,(R Z1525 u14 14),(R Z1525 u14 14)⟩,Z2386,Z3506⟩,⟨⟨Z885,Z5417,Z885,Z885⟩,⟨Z1787,Z7385,Z1787,Z1787⟩,(R u52 Z2678 52),Z3763⟩,⟨⟨Z1125,(R Z5794 u109 109),Z1125,Z1125⟩,⟨Z1977,(R Z7723 u46 46),Z1977,Z1977⟩,(R u57 Z2917 57),(R Z4331 u91 91)⟩⟩,⟨⟨⟨(R u68 Z173 68),(R (R (R Z4853 u14 14) u78 78) u114 114),(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1338,(R Z6900 u64 64),Z1338,Z1338⟩,Z2202,(R Z3233 u64 64)⟩,⟨⟨(R Z491 u78 78),(R Z5161 u120 120),(R Z491 u78 78),(R Z491 u78 78)⟩,⟨(R u32 Z1560 32),Z7182,(R u32 Z1560 32),(R u32 Z1560 32)⟩,(R u15 Z2421 15),Z3579⟩,⟨⟨(R Z968 u91 91),(R Z5526 u114 114),(R Z968 u91 91),(R Z968 u91 91)⟩,⟨(R u52 (R u4 Z1828 4) 52),Z7568,(R u52 (R u4 Z1828 4) 52),(R u52 (R u4 Z1828 4) 52)⟩,(R u53 Z2734 53),Z3837⟩,⟨⟨Z1158,(R (R Z5858 u114 114) u120 120),Z1158,Z1158⟩,⟨Z2022,(R Z7787 u46 46),Z2022,Z2022⟩,(R u121 Z2942 121),(R (R Z4756 u14 14) u78 78)⟩⟩,⟨⟨⟨Z228,(R (R Z4874 u14 14) u78 78),Z228,Z228⟩,⟨(R (R (R Z1442 u91 91) u96 96) u124 124),(R Z6958 u64 64),(R (R (R Z1442 u91 91) u96 96) u124 124),(R (R (R Z1442 u91 91) u96 96) u124 124)⟩,Z2230,Z3263⟩,⟨⟨Z599,(R Z5229 u114 114),Z599,Z599⟩,⟨(R u32 (R u16 Z1612 16) 32),Z7235,(R u32 (R u16 Z1612 16) 32),(R u32 (R u16 Z1612 16) 32)⟩,Z2492,Z3635⟩,⟨⟨(R u53 Z1032 53),(R Z5583 u120 120),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u53 Z1885 53),Z7647,(R u53 Z1885 53),(R u53 Z1885 53)⟩,(R u53 Z2754 53),Z3876⟩,⟨⟨Z1182,Z6449,Z1182,Z1182⟩,Z2067,(R u121 Z2979 121),(R (R (R Z4784 u14 14) u78 78) u91 91)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),(R (R Z4790 u14 14) u78 78),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u32 Z1200 32),(R Z6478 u46 46),(R u32 Z1200 32),(R u32 Z1200 32)⟩,(R Z2081 u120 120),(R u60 (R u57 Z3001 57) 60)⟩,⟨⟨Z264,(R (R (R Z4881 u14 14) u78 78) u109 109),Z264,Z264⟩,⟨Z1447,(R Z6978 u46 46),Z1447,Z1447⟩,Z2237,(R (R (R Z3316 u96 96) u120 120) u124 124)⟩,⟨⟨(R (R (R Z647 u78 78) u79 79) u109 109),(R Z5264 u120 120),(R (R (R Z647 u78 78) u79 79) u109 109),(R (R (R Z647 u78 78) u79 79) u109 109)⟩,⟨(R u32 (R u16 Z1623 16) 32),Z7243,(R u32 (R u16 Z1623 16) 32),(R u32 (R u16 Z1623 16) 32)⟩,(R Z2504 u80 80),Z3647⟩,⟨⟨(R u117 Z1053 117),(R Z5674 u114 114),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u117 Z1909 117),Z7657,(R u117 Z1909 117),(R u117 Z1909 117)⟩,(R u53 Z2759 53),Z3881⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R (R (R Z4808 u14 14) u78 78) u91 91),(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u121 Z1270 121),Z6557,(R u121 Z1270 121),(R u121 Z1270 121)⟩,Z2151,(R u57 (R u53 Z3110 53) 57)⟩,⟨⟨(R u68 Z367 68),(R Z5058 u91 91),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1497,(R Z7026 u64 64),Z1497,Z1497⟩,Z2290,Z3413⟩,⟨⟨(R u15 Z722 15),(R Z5376 u114 114),(R u15 Z722 15),(R u15 Z722 15)⟩,⟨Z1736,Z7334,Z1736,Z1736⟩,Z2659,Z3726⟩,⟨⟨Z1110,(R Z5753 u109 109),Z1110,Z1110⟩,⟨Z1965,Z7699,Z1965,Z1965⟩,(R u53 Z2821 53),(R (R (R Z4034 u14 14) u78 78) u120 120)⟩⟩,⟨⟨⟨(R u4 Z147 4),(R (R (R Z4841 u14 14) u78 78) u109 109),(R u4 Z147 4),(R u4 Z147 4)⟩,⟨Z1320,(R Z6825 u46 46),Z1320,Z1320⟩,Z2183,Z3199⟩,⟨⟨(R u65 Z430 65),Z5110,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R (R Z1547 u78 78) u96 96),(R Z7117 u64 64),(R (R Z1547 u78 78) u96 96),(R (R Z1547 u78 78) u96 96)⟩,(R (R Z2399 u78 78) u109 109),Z3543⟩,⟨⟨Z911,(R Z5455 u91 91),Z911,Z911⟩,⟨Z1799,(R Z7396 u64 64),Z1799,Z1799⟩,(R u60 (R u52 Z2684 52) 60),Z3803⟩,⟨⟨Z1131,(R Z5813 u120 120),Z1131,Z1131⟩,⟨Z2000,(R Z7731 u64 64),Z2000,Z2000⟩,(R u57 Z2927 57),(R Z4567 u114 114)⟩⟩,⟨⟨⟨(R u1 Z186 1),(R (R Z4859 u14 14) u78 78),(R u1 Z186 1),(R u1 Z186 1)⟩,⟨Z1364,Z6908,Z1364,Z1364⟩,Z2215,Z3243⟩,⟨⟨(R (R Z540 u79 79) u91 91),(R (R Z5179 u114 114) u120 120),(R (R Z540 u79 79) u91 91),(R (R Z540 u79 79) u91 91)⟩,⟨Z1566,Z7209,Z1566,Z1566⟩,(R (R Z2449 u79 79) u109 109),Z3595⟩,⟨⟨(R u52 (R u4 Z986 4) 52),(R Z5545 u114 114),(R u52 (R u4 Z986 4) 52),(R u52 (R u4 Z986 4) 52)⟩,⟨(R u52 (R u4 Z1837 4) 52),(R Z7601 u46 46),(R u52 (R u4 Z1837 4) 52),(R u52 (R u4 Z1837 4) 52)⟩,(R u117 Z2740 117),Z3858⟩,⟨⟨Z1165,Z5989,Z1165,Z1165⟩,⟨Z2027,(R Z7816 u64 64),Z2027,Z2027⟩,(R u60 (R u57 Z2947 57) 60),(R (R (R Z4761 u14 14) u48 48) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4794 u14 14) u78 78),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z1229 u96 96),Z6497,(R Z1229 u96 96),(R Z1229 u96 96)⟩,(R u57 Z2089 57),(R u57 Z3011 57)⟩,⟨⟨(R Z279 u78 78),(R (R (R (R Z4885 u14 14) u48 48) u78 78) u120 120),(R Z279 u78 78),(R Z279 u78 78)⟩,⟨Z1471,Z6989,Z1471,Z1471⟩,Z2242,Z3339⟩,⟨⟨(R (R Z651 u79 79) u109 109),(R Z5298 u114 114),(R (R Z651 u79 79) u109 109),(R (R Z651 u79 79) u109 109)⟩,⟨(R u65 Z1689 65),Z7254,(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R u57 (R u53 Z2518 53) 57),Z3684⟩,⟨⟨(R u117 Z1062 117),(R Z5693 u114 114),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z1928,(R Z7666 u64 64),Z1928,Z1928⟩,(R u53 Z2763 53),Z3885⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R (R Z4814 u14 14) u78 78),(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨Z1288,(R Z6670 u64 64),Z1288,Z1288⟩,Z2163,(R u121 (R u117 Z3136 117) 121)⟩,⟨⟨(R Z384 u80 80),(R Z5065 u109 109),(R Z384 u80 80),(R Z384 u80 80)⟩,⟨(R u32 Z1501 32),(R Z7035 u64 64),(R u32 Z1501 32),(R u32 Z1501 32)⟩,(R Z2294 u124 124),Z3420⟩,⟨⟨(R u65 Z840 65),(R Z5392 u109 109),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R Z1761 u114 114),Z7344,(R Z1761 u114 114),(R Z1761 u114 114)⟩,(R Z2663 u116 116),Z3733⟩,⟨⟨Z1117,(R Z5763 u109 109),Z1117,Z1117⟩,⟨Z1970,Z7706,Z1970,Z1970⟩,(R u117 Z2845 117),(R (R Z4043 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u68 Z161 68),(R (R (R Z4845 u14 14) u78 78) u120 120),(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z1328,(R Z6878 u46 46),Z1328,Z1328⟩,Z2187,Z3205⟩,⟨⟨(R (R Z461 u12 12) u14 14),(R Z5130 u109 109),(R (R Z461 u12 12) u14 14),(R (R Z461 u12 12) u14 14)⟩,⟨Z1553,(R Z7136 u64 64),Z1553,Z1553⟩,(R u15 Z2414 15),Z3564⟩,⟨⟨Z917,(R Z5476 u91 91),Z917,Z917⟩,⟨Z1813,Z7512,Z1813,Z1813⟩,(R u53 Z2725 53),Z3826⟩,⟨⟨Z1146,(R Z5830 u109 109),Z1146,Z1146⟩,⟨Z2007,(R Z7753 u64 64),Z2007,Z2007⟩,(R u121 Z2932 121),(R Z4599 u114 114)⟩⟩,⟨⟨⟨(R u65 Z208 65),(R (R (R Z4864 u14 14) u78 78) u120 120),(R u65 Z208 65),(R u65 Z208 65)⟩,⟨(R u32 Z1395 32),(R Z6916 u64 64),(R u32 Z1395 32),(R u32 Z1395 32)⟩,Z2220,Z3247⟩,⟨⟨(R u68 Z574 68),(R Z5204 u120 120),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1571,(R Z7226 u64 64),Z1571,Z1571⟩,Z2481,Z3613⟩,⟨⟨(R u68 Z999 68),(R Z5555 u120 120),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u68 Z1853 68),(R Z7639 u46 46),(R u68 Z1853 68),(R u68 Z1853 68)⟩,(R u117 Z2744 117),Z3863⟩,⟨⟨Z1175,Z6129,Z1175,Z1175⟩,⟨Z2033,(R (R Z7839 u46 46) u64 64),Z2033,Z2033⟩,(R u57 Z2951 57),(R (R Z4766 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R (R Z4799 u14 14) u78 78) u91 91),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R (R Z1234 u96 96) u120 120),(R Z6529 u64 64),(R (R Z1234 u96 96) u120 120),(R (R Z1234 u96 96) u120 120)⟩,(R u121 Z2117 121),(R u57 Z3015 57)⟩,⟨⟨Z323,(R (R (R Z4893 u14 14) u78 78) u114 114),Z323,Z323⟩,⟨Z1476,(R Z7000 u64 64),Z1476,Z1476⟩,(R (R Z2264 u12 12) u48 48),Z3353⟩,⟨⟨(R u16 (R u15 Z709 15) 16),(R Z5317 u91 91),(R u16 (R u15 Z709 15) 16),(R u16 (R u15 Z709 15) 16)⟩,⟨(R u65 Z1700 65),(R Z7264 u64 64),(R u65 Z1700 65),(R u65 Z1700 65)⟩,(R u121 (R u117 Z2550 117) 121),Z3696⟩,⟨⟨(R u117 Z1069 117),(R Z5713 u120 120),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z1951,(R Z7681 u64 64),Z1951,Z1951⟩,(R (R Z2805 u114 114) u120 120),(R (R Z4001 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R (R (R Z4818 u14 14) u78 78) u109 109),(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1305,Z6736,Z1305,Z1305⟩,Z2173,(R (R Z3179 u46 46) u64 64)⟩,⟨⟨(R u1 Z395 1),(R Z5088 u91 91),(R u1 Z395 1),(R u1 Z395 1)⟩,⟨(R u32 Z1511 32),Z7047,(R u32 Z1511 32),(R u32 Z1511 32)⟩,(R Z2320 u46 46),Z3495⟩,⟨⟨Z864,(R (R Z5404 u114 114) u120 120),Z864,Z864⟩,⟨Z1765,(R Z7366 u46 46),Z1765,Z1765⟩,(R u60 (R u52 Z2671 52) 60),Z3739⟩,⟨⟨Z1122,(R Z5784 u120 120),Z1122,Z1122⟩,⟨Z1974,Z7715,Z1974,Z1974⟩,(R u52 Z2878 52),(R Z4297 u120 120)⟩⟩,⟨⟨⟨(R u68 Z170 68),(R (R Z4850 u14 14) u78 78),(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1335,Z6893,Z1335,Z1335⟩,Z2194,Z3209⟩,⟨⟨Z476,(R Z5144 u120 120),Z476,Z476⟩,⟨(R u32 Z1557 32),Z7177,(R u32 Z1557 32),(R u32 Z1557 32)⟩,Z2418,Z3574⟩,⟨⟨Z956,(R (R Z5494 u91 91) u114 114),Z956,Z956⟩,⟨(R u4 Z1822 4),Z7540,(R u4 Z1822 4),(R u4 Z1822 4)⟩,(R u53 Z2729 53),Z3831⟩,⟨⟨Z1154,(R (R Z5838 u48 48) u114 114),Z1154,Z1154⟩,⟨Z2016,(R Z7767 u64 64),Z2016,Z2016⟩,(R u121 Z2937 121),(R (R Z4752 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z218 65),(R (R (R Z4870 u14 14) u78 78) u114 114),(R u65 Z218 65),(R u65 Z218 65)⟩,⟨(R u60 (R u32 Z1407 32) 60),(R Z6928 u46 46),(R u60 (R u32 Z1407 32) 60),(R u60 (R u32 Z1407 32) 60)⟩,Z2224,Z3259⟩,⟨⟨(R u68 Z587 68),Z5223,(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R (R (R Z1602 u79 79) u91 91) u96 96),Z7230,(R (R (R Z1602 u79 79) u91 91) u96 96),(R (R (R Z1602 u79 79) u91 91) u96 96)⟩,Z2486,Z3619⟩,⟨⟨(R u68 Z1010 68),(R (R Z5573 u114 114) u120 120),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z1871,Z7644,Z1871,Z1871⟩,(R u117 Z2750 117),Z3873⟩,⟨⟨Z1179,(R Z6278 u46 46),Z1179,Z1179⟩,Z2058,(R u57 Z2955 57),(R (R Z4779 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R (R Z4804 u14 14) u78 78) u91 91),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u57 Z1248 57),Z6541,(R u57 Z1248 57),(R u57 Z1248 57)⟩,(R Z2131 u109 109),(R (R Z3050 u91 91) u124 124)⟩,⟨⟨(R Z332 u79 79),(R (R (R Z4899 u14 14) u78 78) u120 120),(R Z332 u79 79),(R Z332 u79 79)⟩,⟨Z1485,Z7010,Z1485,Z1485⟩,Z2275,Z3373⟩,⟨⟨(R u16 (R u15 Z713 15) 16),(R Z5326 u91 91),(R u16 (R u15 Z713 15) 16),(R u16 (R u15 Z713 15) 16)⟩,⟨Z1720,(R (R Z7289 u46 46) u64 64),Z1720,Z1720⟩,Z2613,Z3718⟩,⟨⟨Z1103,(R (R Z5728 u109 109) u120 120),Z1103,Z1103⟩,⟨Z1959,Z7691,Z1959,Z1959⟩,(R u53 Z2810 53),(R (R (R Z4026 u14 14) u78 78) u114 114)⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R (R Z4824 u14 14) u78 78),(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1315,Z6767,Z1315,Z1315⟩,Z2177,(R Z3183 u46 46)⟩,⟨⟨(R u65 Z422 65),(R (R Z5098 u91 91) u120 120),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1531,Z7107,Z1531,Z1531⟩,Z2388,Z3527⟩,⟨⟨Z887,(R Z5419 u91 91),Z887,Z887⟩,⟨Z1788,(R Z7387 u64 64),Z1788,Z1788⟩,(R u52 Z2679 52),Z3775⟩,⟨⟨Z1126,(R Z5802 u114 114),Z1126,Z1126⟩,⟨Z1982,Z7724,Z1982,Z1982⟩,(R u57 Z2918 57),(R Z4497 u120 120)⟩⟩,⟨⟨⟨(R u68 Z174 68),(R (R Z4854 u14 14) u78 78),(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1339,Z6901,Z1339,Z1339⟩,Z2207,(R Z3234 u64 64)⟩,⟨⟨(R Z492 u78 78),(R (R Z5166 u109 109) u114 114),(R Z492 u78 78),(R Z492 u78 78)⟩,⟨(R u32 (R u15 Z1561 15) 32),(R Z7184 u46 46),(R u32 (R u15 Z1561 15) 32),(R u32 (R u15 Z1561 15) 32)⟩,Z2432,Z3589⟩,⟨⟨Z970,(R Z5528 u120 120),Z970,Z970⟩,⟨(R u4 Z1831 4),(R Z7574 u46 46),(R u4 Z1831 4),(R u4 Z1831 4)⟩,(R u53 Z2735 53),Z3839⟩,⟨⟨Z1160,(R Z5864 u120 120),Z1160,Z1160⟩,⟨Z2023,(R (R Z7793 u46 46) u64 64),Z2023,Z2023⟩,(R u121 Z2943 121),(R (R Z4757 u14 14) u78 78)⟩⟩,⟨⟨⟨(R (R Z249 u8 8) u14 14),(R (R Z4875 u14 14) u78 78),(R (R Z249 u8 8) u14 14),(R (R Z249 u8 8) u14 14)⟩,⟨(R (R (R Z1443 u91 91) u96 96) u124 124),(R Z6967 u46 46),(R (R (R Z1443 u91 91) u96 96) u124 124),(R (R (R Z1443 u91 91) u96 96) u124 124)⟩,Z2233,Z3293⟩,⟨⟨(R u15 Z612 15),Z5230,(R u15 Z612 15),(R u15 Z612 15)⟩,⟨(R u32 (R u16 Z1614 16) 32),(R Z7237 u64 64),(R u32 (R u16 Z1614 16) 32),(R u32 (R u16 Z1614 16) 32)⟩,Z2494,Z3637⟩,⟨⟨(R u53 Z1036 53),(R Z5655 u109 109),(R u53 Z1036 53),(R u53 Z1036 53)⟩,⟨(R u53 Z1888 53),(R Z7648 u46 46),(R u53 Z1888 53),(R u53 Z1888 53)⟩,(R u53 Z2755 53),Z3877⟩,⟨⟨(R u32 Z1184 32),Z6453,(R u32 Z1184 32),(R u32 Z1184 32)⟩,Z2071,(R u121 Z2982 121),(R (R Z4785 u14 14) u78 78)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p22544 ok22544)
