import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1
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
private def s28936 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 95666571755566) (lf 90117) (lf 90117)) (node (lf 88255274414891845003001860) (lf 1035926878798266420) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 47834058006599) (lf 124809469624400) (lf 47834058006599) (lf 47834058006599)) (node (lf 1958097) (lf 999906879482658838) (lf 1958097) (lf 1958097))) (node (node (lf 1253521) (lf 1089656) (lf 1253521) (lf 1253521)) (node (lf 26941055082509) (lf 14362001486) (lf 26941055082509) (lf 26941055082509)) (node (lf 8707800064226900869260) (lf 7969786150348663422988) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 1007707) (lf 122060555943968) (lf 1007707) (lf 1007707))) (node (node (lf 14027071633) (lf 774706005379743774) (lf 14027071633) (lf 14027071633)) (node (lf 12148170899) (lf 1022431474018287628) (lf 12148170899) (lf 12148170899)) (node (lf 66526963769431) (lf 999890386271125518) (lf 66526963769431) (lf 66526963769431)) (node (lf 3244337) (lf 999902483180912688) (lf 3244337) (lf 3244337))) (node (node (lf 14698143891) (lf 94566456688684) (lf 14698143891) (lf 14698143891)) (node (lf 33539064504349) (lf 1044959918857977888) (lf 33539064504349) (lf 33539064504349)) (node (lf 135805324288167) (lf 999895884231999508) (lf 135805324288167) (lf 135805324288167)) (node (lf 3375461) (lf 7969930296323065118788) (lf 3375461) (lf 3375461)))) (node (node (node (lf 1138823) (lf 442375) (lf 1138823) (lf 1138823)) (node (lf 88859811120682653817520134) (lf 117655797940278) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 5436416069) (lf 6493893502061884063756) (lf 5436416069) (lf 5436416069)) (node (lf 811059) (lf 7010510433512864399392) (lf 811059) (lf 811059))) (node (node (lf 1400971) (lf 94566456066076) (lf 1400971) (lf 1400971)) (node (lf 8707709976289488486564) (lf 786516) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 53331750395977) (lf 990896381021896716) (lf 53331750395977) (lf 53331750395977)) (node (lf 3227913) (lf 8560118002699601379364) (lf 3227913) (lf 3227913))) (node (node (lf 46732801187861) (lf 810734802801426462) (lf 46732801187861) (lf 46732801187861)) (node (lf 103916265447573) (lf 124809334865934) (lf 103916265447573) (lf 103916265447573)) (node (lf 190223699632202) (lf 990895281644470286) (lf 190223699632202) (lf 190223699632202)) (node (lf 3506491) (lf 999917876343930928) (lf 3506491) (lf 3506491))) (node (node (lf 1279055281669775380) (lf 95665967775790) (lf 1279055281669775380) (lf 1279055281669775380)) (node (lf 34638307647519) (lf 1022425978204897318) (lf 34638307647519) (lf 34638307647519)) (node (lf 66527500738601) (lf 8560145015501272629268) (lf 66527500738601) (lf 66527500738601)) (node (lf 3391859) (lf 1044956073788506192) (lf 3391859) (lf 3391859)))) (node (node (node (lf 1155205) (lf 9060728910) (lf 1155205) (lf 1155205)) (node (lf 3825541157) (lf 963872580610719802) (lf 3825541157) (lf 3825541157)) (node (lf 8560262142083443769540) (lf 999880490532110348) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 1859763) (lf 7969822190140798730272) (lf 1859763) (lf 1859763))) (node (node (lf 25840603766799) (lf 12482723868) (lf 25840603766799) (lf 25840603766799)) (node (lf 97318524477583) (lf 117656200872022) (lf 97318524477583) (lf 97318524477583)) (node (lf 48933972369429) (lf 7305577264003856629774) (lf 48933972369429) (lf 48933972369429)) (node (lf 3326229) (lf 999895885439959078) (lf 3326229) (lf 3326229))) (node (node (lf 84023517546408279848181766) (lf 10603888670) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 31339772698647) (lf 120956211978260) (lf 31339772698647) (lf 31339772698647)) (node (lf 14967029918) (lf 1044957168870948878) (lf 14967029918) (lf 14967029918)) (node (lf 3375437) (lf 999913478834225208) (lf 3375437) (lf 3375437))) (node (node (lf 12819095703) (lf 95665968119854) (lf 12819095703) (lf 12819095703)) (node (lf 12685090993) (lf 1022425979412856888) (lf 12685090993) (lf 12685090993)) (node (lf 109412288176133264657432618) (lf 7969714098252183502870) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (lf 3441023))) (node (node (node (lf 335877) (lf 786439) (lf 335877) (lf 335877)) (node (lf 1400875) (lf 963882476215369804) (lf 1400875) (lf 1400875)) (node (lf 114912724082885) (lf 999887087601975308) (lf 114912724082885) (lf 114912724082885)) (node (lf 8121147447) (lf 7674728328156437577760) (lf 8121147447) (lf 8121147447))) (node (node (lf 2214731791) (lf 1026938369496236060) (lf 2214731791) (lf 2214731791)) (node (lf 1369121227842846736) (lf 15301853284) (lf 1369121227842846736) (lf 1369121227842846736)) (node (lf 119311441649815) (lf 6789122473134578204686) (lf 119311441649815) (lf 119311441649815)) (node (lf 3178789) (lf 999913477626265638) (lf 3178789) (lf 3178789))) (node (node (lf 5972893717) (lf 810742499382820908) (lf 5972893717) (lf 5972893717)) (node (lf 12416622745) (lf 138003608682518) (lf 12416622745) (lf 12416622745)) (node (lf 107598678076771388835266596) (lf 6493992585651732906004) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3293529) (lf 999917877149237308) (lf 3293529) (lf 3293529))) (node (node (lf 10805829785) (lf 918833286473154612) (lf 10805829785) (lf 10805829785)) (node (lf 1613893) (lf 1022431477373730878) (lf 1613893) (lf 1613893)) (node (lf 1941733) (lf 6936804516513626652694) (lf 1941733) (lf 1941733)) (lf 9060728860)))) (node (node (node (node (lf 155655) (lf 11678031918) (lf 155655) (lf 155655)) (node (lf 99517413531813) (lf 102259816349750) (lf 99517413531813) (lf 99517413531813)) (node (lf 98531217821732469624815622) (lf 138003475005528) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 15906709681) (lf 999913476552523798) (lf 15906709681) (lf 15906709681))) (node (node (lf 1646745) (lf 9060728952) (lf 1646745) (lf 1646745)) (node (lf 90673421238057828838834188) (lf 983118) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 44535523139599) (lf 7231952416195958210572) (lf 44535523139599) (lf 44535523139599)) (node (lf 1720444884832141422) (lf 8560036937906308562980) (lf 1720444884832141422) (lf 1720444884832141422))) (node (node (lf 5570224147) (lf 783713200205316126) (lf 5570224147) (lf 5570224147)) (node (lf 1482805) (lf 124809469067276) (lf 1482805) (lf 1482805)) (node (lf 103971162662587912732344344) (lf 7674638246268285353998) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 3424565) (lf 999903582692556848) (lf 3424565) (lf 3424565))) (node (node (lf 14698373267) (lf 810743596075876398) (lf 14698373267) (lf 14698373267)) (node (lf 12685107381) (lf 1022420480512458788) (lf 12685107381) (lf 12685107381)) (node (lf 9076870068535266394310) (lf 990893083023835156) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3506533) (lf 122060556238916) (lf 3506533) (lf 3506533)))) (node (node (node (lf 1204363) (lf 12483338298) (lf 1204363) (lf 1204363)) (node (lf 127005338427555) (lf 8456503350) (lf 127005338427555) (lf 127005338427555)) (node (lf 7047094345) (lf 7969633027961332547596) (lf 7047094345) (lf 7047094345)) (node (lf 2056437) (lf 999890387479085088) (lf 2056437) (lf 2056437))) (node (node (lf 42334217805837) (lf 95665967710236) (lf 42334217805837) (lf 42334217805837)) (node (lf 8707709976289488437388) (lf 126451891093588) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 14027432081) (lf 8560172032700990390284) (lf 14027432081) (lf 14027432081)) (node (lf 3195149) (lf 999903581887250468) (lf 3195149) (lf 3195149))) (node (node (lf 83418980840616371656237060) (lf 10603642910) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 103915996881045) (lf 1022399588717477908) (lf 103915996881045) (lf 103915996881045)) (node (lf 14832853195) (lf 7305793436785970806798) (lf 14832853195) (lf 14832853195)) (node (lf 3309887) (lf 7010609525898806263864) (lf 3309887) (lf 3309887))) (node (node (lf 34636831121431) (lf 102266258800686) (lf 34636831121431) (lf 34636831121431)) (node (lf 11732412989545260630046) (lf 124809469280294) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 15638257865) (lf 999913476418306068) (lf 15638257865) (lf 15638257865)) (node (lf 3375481) (lf 127558248792168) (lf 3375481) (lf 3375481)))) (node (node (node (lf 1105927) (lf 8053751815) (lf 1105927) (lf 1105927)) (node (lf 7046897705) (lf 117660227125306) (lf 7046897705) (lf 7046897705)) (node (lf 6107553867) (lf 7010438364923710062604) (lf 6107553867) (lf 6107553867)) (node (lf 8121131109) (lf 7674692299359418548256) (lf 8121131109) (lf 8121131109))) (node (node (lf 81605370651179753903570950) (lf 1035940071326973980) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 105015105904783) (lf 126458467762266) (lf 105015105904783) (lf 105015105904783)) (node (lf 102762974708232082422267924) (lf 999880490666328078) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 3277079) (lf 990893084231794726) (lf 3277079) (lf 3277079))) (node (node (lf 711652314142883974) (lf 10603986974) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 93696104730989123407855638) (lf 1044959918052671508) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 193520556703776) (lf 7010438369321756573716) (lf 193520556703776) (lf 193520556703776)) (node (lf 3457359) (lf 1044956072177893432) (lf 3457359) (lf 3457359))) (node (node (lf 14966841503) (lf 1035923580263383086) (lf 14966841503) (lf 14966841503)) (node (lf 1548449) (lf 138003474743352) (lf 1548449) (lf 1548449)) (node (lf 1941675) (lf 6493992586751244533782) (lf 1941675) (lf 1941675)) (lf 8926117895))) (node (node (node (lf 335897) (lf 125352379449351) (lf 335897) (lf 335897)) (node (lf 11745468587) (lf 112158239785036) (lf 11745468587) (lf 11745468587)) (node (lf 112713566560397) (lf 7010501415318493364236) (lf 112713566560397) (lf 112713566560397)) (node (lf 7986798679) (lf 8560172043696106668064) (lf 7986798679) (lf 7986798679))) (node (node (lf 3288473613) (lf 126450683084828) (lf 3288473613) (lf 3288473613)) (node (lf 1450159) (lf 1022395190134030348) (lf 1450159) (lf 1450159)) (node (lf 122609976533143) (lf 7969714093854136991758) (lf 122609976533143) (lf 122609976533143)) (node (lf 3309861) (lf 1044957170481561638) (lf 3309861) (lf 3309861))) (node (node (lf 10268893333) (lf 112161729380396) (lf 10268893333) (lf 10268893333)) (node (lf 11585104751533025091634) (lf 1022413883174158368) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 134705543946405) (lf 990882087907393556) (lf 134705543946405) (lf 134705543946405)) (node (lf 3440987) (lf 990900782423916606) (lf 3440987) (lf 3440987))) (node (node (lf 11208532131) (lf 12080234548) (lf 11208532131) (lf 11208532131)) (node (lf 97926681079912863791333380) (lf 122058542178366) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15906676909) (lf 7969822184643240591382) (lf 15906676909) (lf 15906676909)) (lf 86870478929950)))) (node (node (node (node (lf 286731) (lf 12080701492) (lf 286731) (lf 286731)) (node (lf 8412490009117514285188) (lf 102263037575222) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 963880284776317062) (lf 15235530972) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 1908945) (lf 1044956069896192022) (lf 1908945) (lf 1908945))) (node (node (lf 1006739467) (lf 86867861291036) (lf 1006739467) (lf 1006739467)) (node (lf 103915460059277) (lf 1026938369496236116) (lf 103915460059277) (lf 103915460059277)) (node (lf 12322920481182758551566) (lf 7010609501709550452748) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 14093884496544902529086) (lf 7674638258362913259556) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 14161191059) (lf 783713202218582046) (lf 14161191059) (lf 14161191059)) (node (lf 33538661720085) (lf 1022407284896333838) (lf 33538661720085) (lf 33538661720085)) (node (lf 119311374549144) (lf 6936804512115580141582) (lf 119311374549144) (lf 119311374549144)) (node (lf 3211577) (lf 999906881227489328) (lf 3211577) (lf 3211577))) (node (node (lf 119859250970770) (lf 918829986595913774) (lf 119859250970770) (lf 119859250970770)) (node (lf 103916332548268) (lf 124809335046180) (lf 103916332548268) (lf 103916332548268)) (node (lf 9076870067985174806694) (lf 7969840197942238478356) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3457383) (lf 990910678565584966) (lf 3457383) (lf 3457383)))) (node (node (node (lf 1597587) (lf 13691297868) (lf 1597587) (lf 1597587)) (node (lf 1035923583082487942) (lf 15435874358) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 14564270279) (lf 6051198665889813790732) (lf 14564270279) (lf 14564270279)) (node (lf 2056439) (lf 7010555469509138186272) (lf 2056439) (lf 2056439))) (node (node (lf 112711552835723) (lf 112155286749212) (lf 112711552835723) (lf 112711552835723)) (node (lf 34637904994319) (lf 1032276) (lf 34637904994319) (lf 34637904994319)) (node (lf 6107603027) (lf 990910674673270796) (lf 6107603027) (lf 6107603027)) (node (lf 3162383) (lf 999913477492047908) (lf 3162383) (lf 3162383))) (node (node (lf 810731505810817156) (lf 102265185058846) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 9002857885867424759956) (lf 1022418280415428628) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 14832845004) (lf 8560181040999756775438) (lf 14832845004) (lf 14832845004)) (node (lf 3195205) (lf 7674701319752812838968) (lf 3195205) (lf 3195205))) (node (node (lf 10805829783) (lf 95663954706478) (lf 10805829783) (lf 10805829783)) (node (lf 105015911243935) (lf 1130506872374657072) (lf 105015911243935) (lf 105015911243935)) (node (lf 1049465172316979368) (lf 1044956069761974292) (lf 1049465172316979368) (lf 1049465172316979368)) (lf 3473785))) (node (node (node (lf 581639) (lf 1035945571099918422) (lf 581639) (lf 581639)) (node (lf 15637749927) (lf 102263037886522) (lf 15637749927) (lf 15637749927)) (node (lf 14698504387) (lf 6051252709085342334988) (lf 14698504387) (lf 14698504387)) (node (lf 7852564533) (lf 8560136014899087638560) (lf 7852564533) (lf 7852564533))) (node (node (lf 96217938911371) (lf 8053702684) (lf 96217938911371) (lf 96217938911371)) (node (lf 8781505959783715651750) (lf 125352782102624) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 48934106488855) (lf 6493929531958414721038) (lf 48934106488855) (lf 48934106488855)) (node (lf 3391773) (lf 990895283255083046) (lf 3391773) (lf 3391773))) (node (node (lf 963857191810515078) (lf 126454441230366) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 66524279136309) (lf 1022418280549646358) (lf 66524279136309) (lf 66524279136309)) (node (lf 1876195) (lf 6493974571253223391252) (lf 1876195) (lf 1876195)) (node (lf 3375445) (lf 999903583497863228) (lf 3375445) (lf 3375445))) (node (node (lf 18144022470681) (lf 837768490630168628) (lf 18144022470681) (lf 18144022470681)) (node (lf 1450145) (lf 1022425979681292348) (lf 1450145) (lf 1450145)) (node (lf 1859787) (lf 7231871356900223533078) (lf 1859787) (lf 1859787)) (lf 5234720773))) (node (node (node (lf 1187975) (lf 15301927012) (lf 1187975) (lf 1187975)) (node (lf 11745452195) (lf 13690994764) (lf 11745452195) (lf 11745452195)) (node (lf 121510062301325) (lf 7010510422517748121612) (lf 121510062301325) (lf 121510062301325)) (node (lf 16577773782) (lf 999907979665391648) (lf 16577773782) (lf 16577773782))) (node (node (lf 5436219409) (lf 15301640220) (lf 5436219409) (lf 5436219409)) (node (lf 1450153) (lf 1022407284762116108) (lf 1450153) (lf 1450153)) (node (lf 9076798002144061571222) (lf 999889286759481358) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 3309863) (lf 999900284157624368) (lf 3309863) (lf 3309863))) (node (node (lf 10805780629) (lf 119858310889516) (lf 10805780629) (lf 10805780629)) (node (lf 12819341499) (lf 1022424878290599968) (lf 12819341499) (lf 12819341499)) (node (lf 9003056068993060733092) (lf 990883187419037716) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3318163) (lf 999913479236878398) (lf 3318163) (lf 3318163))) (node (node (lf 12013854883) (lf 963869282746941492) (lf 12013854883) (lf 12013854883)) (node (lf 125907840311491) (lf 124809469526084) (lf 125907840311491) (lf 125907840311491)) (node (lf 7449927727) (lf 7010609507207108591638) (lf 7449927727) (lf 7449927727)) (lf 10603446279)))) (node (node (node (node (lf 77978150488493595035746308) (lf 5234933767) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 56628540153895) (lf 8456355894) (lf 56628540153895) (lf 56628540153895)) (node (lf 4899528773) (lf 127558584352872) (lf 4899528773) (lf 4899528773)) (node (lf 1071986469257216176) (lf 990882088712699936) (lf 1071986469257216176) (lf 1071986469257216176))) (node (node (lf 13624254603) (lf 810742494416699420) (lf 13624254603) (lf 13624254603)) (node (lf 103915460010125) (lf 117656200593492) (lf 103915460010125) (lf 103915460010125)) (node (lf 53331750412365) (lf 999902480764993548) (lf 53331750412365) (lf 53331750412365)) (node (lf 3514795) (lf 6936804524210208047140) (lf 3514795) (lf 3514795))) (node (node (lf 1466515) (lf 783713205037154334) (lf 1466515) (lf 1466515)) (node (lf 101716973740197) (lf 1022420479036063758) (lf 101716973740197) (lf 101716973740197)) (node (lf 14564262040) (lf 999900281875922958) (lf 14564262040) (lf 14564262040)) (node (lf 3359035) (lf 7969930285327948841008) (lf 3359035) (lf 3359035))) (node (node (lf 18143888187405) (lf 95663954509870) (lf 18143888187405) (lf 18143888187405)) (node (lf 69823216705591) (lf 1022413883576811558) (lf 69823216705591) (lf 69823216705591)) (node (lf 57731273498665) (lf 7231979442191768993812) (lf 57731273498665) (lf 57731273498665)) (node (lf 3457387) (lf 990910679236673616) (lf 3457387) (lf 3457387)))) (node (node (node (lf 106501) (lf 1089614) (lf 106501) (lf 106501)) (node (lf 3288670247) (lf 112162668904506) (lf 3288670247) (lf 3288670247)) (node (lf 15638012101) (lf 7010429357724455305228) (lf 15638012101) (lf 15638012101)) (node (lf 2056419) (lf 990888685782564896) (lf 2056419) (lf 2056419))) (node (node (lf 7527046280383705464964) (lf 8053506076) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 91277957943849737030778894) (lf 14362083414) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 14430134467) (lf 1044957168736731148) (lf 14430134467) (lf 14430134467)) (node (lf 3195157) (lf 6789194543922755797030) (lf 3195157) (lf 3195157))) (node (node (lf 47832447049751) (lf 10603839518) (lf 47832447049751) (lf 47832447049751)) (node (lf 34638441930803) (lf 1130511268542185492) (lf 34638441930803) (lf 34638441930803)) (node (lf 122610245099679) (lf 990910674807488526) (lf 122610245099679) (lf 122610245099679)) (node (lf 3162439) (lf 8560172056890246201400) (lf 3162439) (lf 3162439))) (node (node (lf 88521357582479) (lf 95663954755630) (lf 88521357582479) (lf 88521357582479)) (node (lf 12819308705) (lf 124809469362224) (lf 12819308705) (lf 12819308705)) (node (lf 909355) (lf 6789122477532624715798) (lf 909355) (lf 909355)) (lf 3416479))) (node (node (node (lf 1630343) (lf 14630821978) (lf 1630343) (lf 1630343)) (node (lf 12416589993) (lf 12483231802) (lf 12416589993) (lf 12416589993)) (node (lf 44535388872717) (lf 7305631306099873546252) (lf 44535388872717) (lf 44535388872717)) (node (lf 2023543) (lf 7969849211738563002400) (lf 2023543) (lf 2023543))) (node (node (lf 783713206245908614) (lf 126450682986524) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 8781505959233624260750) (lf 1032288) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 122610110881991) (lf 990874390923231246) (lf 122610110881991) (lf 122610110881991)) (node (lf 3178785) (lf 999903582021468198) (lf 3178785) (lf 3178785))) (node (node (lf 3825410071) (lf 95669054717996) (lf 3825410071) (lf 3825410071)) (node (lf 11511025036863824265240) (lf 1022431474689376278) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 1876069) (lf 7969714097152671875092) (lf 1876069) (lf 1876069)) (node (lf 3424599) (lf 990900782289698876) (lf 3424599) (lf 3424599))) (node (node (lf 53328528777233) (lf 98964502659124) (lf 53328528777233) (lf 53328528777233)) (node (lf 13356277955) (lf 124809335242812) (lf 13356277955) (lf 13356277955)) (node (lf 9224444023323630321834) (lf 999890386807996438) (lf 9224444023323630321834) (lf 9224444023323630321834)) (lf 8053293063))) (node (node (node (lf 1187973) (lf 15435874311) (lf 1187973) (lf 1187973)) (node (lf 12550758539) (lf 13691240524) (lf 12550758539) (lf 12550758539)) (node (lf 130305886822541) (lf 6789194529629104635916) (lf 130305886822541) (lf 130305886822541)) (node (lf 13872496543863466033208) (lf 8560226086891635212320) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 14026940559) (lf 8456699932) (lf 14026940559) (lf 14026940559)) (node (lf 3959857203) (lf 1022420478901846028) (lf 3959857203) (lf 3959857203)) (node (lf 1777753) (lf 7305658328797149446158) (lf 1777753) (lf 1777753)) (node (lf 3506477) (lf 7305757426680649449520) (lf 3506477) (lf 3506477))) (node (node (lf 14563942553) (lf 1026915281496997932) (lf 14563942553) (lf 14563942553)) (node (lf 12819325099) (lf 124809335013408) (lf 12819325099) (lf 12819325099)) (node (lf 108203214782563847118798918) (lf 7010555462912068419604) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3473761) (lf 1044956072580546622) (lf 3473761) (lf 3473761))) (node (node (lf 55528894308389) (lf 119858847760436) (lf 55528894308389) (lf 55528894308389)) (node (lf 1026930679425286276) (lf 124809469542470) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1958119) (lf 7674701301061115166742) (lf 1958119) (lf 1958119)) (lf 1026915279751708679))))) (node (node (node (node (node (lf 155653) (lf 837765197262700590) (lf 155653) (lf 155653)) (node (lf 99517413499043) (lf 12080578612) (lf 99517413499043) (lf 99517413499043)) (node (lf 56630687948871) (lf 1044959922079203408) (lf 56630687948871) (lf 56630687948871)) (node (lf 1958065) (lf 990900779739562006) (lf 1958065) (lf 1958065))) (node (node (lf 1384593) (lf 983047) (lf 1384593) (lf 1384593)) (node (lf 33538393350157) (lf 14630469710) (lf 33538393350157) (lf 33538393350157)) (node (lf 8707854109071898132620) (lf 990888684440387596) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 1007675) (lf 1044956070567280672) (lf 1007675) (lf 1007675))) (node (node (lf 7674638256168252850316) (lf 94568603549726) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 12550824099) (lf 1022435872064864268) (lf 12550824099) (lf 12550824099)) (node (lf 66526963769429) (lf 6789194530728616263694) (lf 66526963769429) (lf 66526963769429)) (node (lf 3260721) (lf 8560136023695180660784) (lf 3260721) (lf 3260721))) (node (node (lf 12550660235) (lf 11543756844) (lf 12550660235) (lf 12550660235)) (node (lf 33539064438813) (lf 1022408385884373028) (lf 33539064438813) (lf 33539064438813)) (node (lf 128108608413863) (lf 6936804515414115024916) (lf 128108608413863) (lf 128108608413863)) (node (lf 3391845) (lf 990906280384790596) (lf 3391845) (lf 3391845)))) (node (node (node (lf 1204359) (lf 1105974) (lf 1204359) (lf 1204359)) (node (lf 88859811120685952419553286) (lf 14362001462) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 5973286981) (lf 6936615359831718608908) (lf 5973286981) (lf 5973286981)) (node (lf 679987) (lf 7674593220167616217120) (lf 679987) (lf 679987))) (node (node (lf 1663115) (lf 95661135872028) (lf 1663115) (lf 1663115)) (node (lf 8707655931444491223180) (lf 8456503380) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 12396576851988690042896) (lf 999903580276637708) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 3260681) (lf 7010609514903689986084) (lf 3260681) (lf 3260681))) (node (node (lf 83417800140907063963435012) (lf 837756396002263070) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 101716973625493) (lf 138003474399246) (lf 101716973625493) (lf 101716973625493)) (node (lf 1558312547387064394) (lf 999902480899211278) (lf 1558312547387064394) (lf 1558312547387064394)) (node (lf 3522875) (lf 122060556075056) (lf 3522875) (lf 3522875))) (node (node (lf 1279055281669775372) (lf 837765193437495342) (lf 1279055281669775372) (lf 1279055281669775372)) (node (lf 69823216672815) (lf 1022431475763118118) (lf 69823216672815) (lf 69823216672815)) (node (lf 13282196222757233557544) (lf 990899680093700116) (lf 13282196222757233557544) (lf 13282196222757233557544)) (node (lf 3424627) (lf 1044957173300133968) (lf 3424627) (lf 3424627)))) (node (node (node (lf 1220741) (lf 6443139077) (lf 1220741) (lf 1220741)) (node (lf 7046766629) (lf 102261024522298) (lf 7046766629) (lf 7046766629)) (node (lf 1663051) (lf 8559955859918876213260) (lf 1663051) (lf 1663051)) (node (lf 1728691) (lf 990893083829141536) (lf 1728691) (lf 1728691))) (node (node (lf 43432789811215) (lf 102263037575196) (lf 43432789811215) (lf 43432789811215)) (node (lf 105015240155279) (lf 14362329174) (lf 105015240155279) (lf 105015240155279)) (node (lf 48933972254741) (lf 7674512145478718750734) (lf 48933972254741) (lf 48933972254741)) (node (lf 3162391) (lf 8560081975002093977638) (lf 3162391) (lf 3162391))) (node (node (lf 118207768879251) (lf 86869874999326) (lf 118207768879251) (lf 118207768879251)) (node (lf 30239992635415) (lf 124809334915092) (lf 30239992635415) (lf 30239992635415)) (node (lf 53332287299617) (lf 5903633724897170210836) (lf 53332287299617) (lf 53332287299617)) (node (lf 3440973) (lf 990910677626060856) (lf 3440973) (lf 3440973))) (node (node (lf 14966579351) (lf 125356003328046) (lf 14966579351) (lf 14966579351)) (node (lf 12685090977) (lf 1022431476971077688) (lf 12685090977) (lf 12685090977)) (node (lf 1958125) (lf 990879889018322966) (lf 1958125) (lf 1958125)) (lf 3473791))) (node (node (node (lf 204817) (lf 1106016) (lf 204817) (lf 204817)) (node (lf 3154485291) (lf 112156629172300) (lf 3154485291) (lf 3154485291)) (node (lf 121510062301387) (lf 8560009903114404757516) (lf 121510062301387) (lf 121510062301387)) (node (lf 8523800679) (lf 7969876233336327274528) (lf 8523800679) (lf 8523800679))) (node (node (lf 3288473615) (lf 1035945568885194780) (lf 3288473615) (lf 3288473615)) (node (lf 1369121227708629008) (lf 15436021862) (lf 1369121227708629008) (lf 1369121227708629008)) (node (lf 135804250415255) (lf 7010483402019495477262) (lf 135804250415255) (lf 135804250415255)) (node (lf 3195173) (lf 990910676418101286) (lf 3195173) (lf 3195173))) (node (node (lf 3825475609) (lf 11543167020) (lf 3825475609) (lf 3825475609)) (node (lf 101716906541208) (lf 1044959918186889238) (lf 101716906541208) (lf 101716906541208)) (node (lf 134705812644037) (lf 6936714443421567451156) (lf 134705812644037) (lf 134705812644037)) (node (lf 3342681) (lf 122060556173372) (lf 3342681) (lf 3342681))) (node (node (lf 10805829777) (lf 918833288083767348) (lf 10805829777) (lf 10805829777)) (node (lf 55531042054213) (lf 972881979761164350) (lf 55531042054213) (lf 55531042054213)) (node (lf 1941709) (lf 7010591492808599076886) (lf 1941709) (lf 1941709)) (lf 810734797835190279)))) (node (node (node (node (lf 286727) (lf 11678048302) (lf 286727) (lf 286727)) (node (lf 125905692598437) (lf 102261024309302) (lf 125905692598437) (lf 125905692598437)) (node (lf 98531217821735768226848774) (lf 122060287008856) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 1941713) (lf 990910675344359446) (lf 1941713) (lf 1941713))) (node (node (lf 1646761) (lf 1089662) (lf 1646761) (lf 1646761)) (node (lf 97318390292645) (lf 8456699982) (lf 97318390292645) (lf 97318390292645)) (node (lf 44535523106831) (lf 7969822179145682452492) (lf 44535523106831) (lf 44535523106831)) (node (lf 14093884496544902529086) (lf 6789194542823244169252) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 10134659219) (lf 6862972508620426952734) (lf 10134659219) (lf 10134659219)) (node (lf 33538930286629) (lf 1044959917515800588) (lf 33538930286629) (lf 33538930286629)) (node (lf 103972048106303450790821912) (lf 7969786151448175050766) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (node (lf 3424567) (lf 7674728336952530599984) (lf 3424567) (lf 3424567))) (node (node (lf 14698373259) (lf 98967723868206) (lf 14698373259) (lf 14698373259)) (node (lf 12685107373) (lf 1022421580024102948) (lf 12685107373) (lf 12685107373)) (node (lf 9076870068535266394278) (lf 999900282278576148) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3359079) (lf 7969930297422576746566) (lf 3359079) (lf 3359079)))) (node (node (node (lf 1335435) (lf 12483354682) (lf 1335435) (lf 1335435)) (node (lf 783718705347707014) (lf 1035953265466703926) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 7047159881) (lf 990869992742436876) (lf 7047159881) (lf 7047159881)) (node (lf 2007267) (lf 8560036935707285307424) (lf 2007267) (lf 2007267))) (node (node (lf 80999653353768227677749252) (lf 12080021532) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 1433647) (lf 15435874388) (lf 1433647) (lf 1433647)) (node (lf 114912656949392) (lf 990900779068473356) (lf 114912656949392) (lf 114912656949392)) (node (lf 3244301) (lf 8560145024297365651492) (lf 3244301) (lf 3244301))) (node (node (lf 99516071190675) (lf 86869874753566) (lf 99516071190675) (lf 99516071190675)) (node (lf 134702322458773) (lf 1022405086275698708) (lf 134702322458773) (lf 134702322458773)) (node (lf 14967070931) (lf 999906878945787918) (lf 14967070931) (lf 14967070931)) (node (lf 3350935) (lf 7969840217733447778360) (lf 3350935) (lf 3350935))) (node (node (lf 34636831121423) (lf 837765196658720814) (lf 34636831121423) (lf 34636831121423)) (node (lf 12819325103) (lf 1044959919260631078) (lf 12819325103) (lf 12819325103)) (node (lf 15638257833) (lf 990910675210141716) (lf 15638257833) (lf 15638257833)) (lf 3408249))) (node (node (node (lf 122887) (lf 1089620) (lf 122887) (lf 122887)) (node (lf 11342766245) (lf 963872583295090746) (lf 11342766245) (lf 11342766245)) (node (lf 13758980291) (lf 7969669056758351577100) (lf 13758980291) (lf 13758980291)) (node (lf 8121131093) (lf 7969840204539308245024) (lf 8121131093) (lf 8121131093))) (node (node (lf 81605370723237347941498886) (lf 112158239719452) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 105015105872015) (lf 14630715482) (lf 105015105872015) (lf 105015105872015)) (node (lf 12544308434414017740820) (lf 5903633721598635327502) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 3293463) (lf 8560118003799113007142) (lf 3293463) (lf 3293463))) (node (node (lf 7895918115861830975622) (lf 86869875097630) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 93696104730988573316399126) (lf 1022405086409916438) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 1585320401054597152) (lf 7969669061156398088212) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3490127) (lf 1044957171689521208) (lf 3490127) (lf 3490127))) (node (node (lf 122606218043535) (lf 11677925422) (lf 122606218043535) (lf 122606218043535)) (node (lf 12416589985) (lf 124809469427768) (lf 12416589985) (lf 12416589985)) (node (lf 1958115) (lf 6789140491931134230550) (lf 1958115) (lf 1958115)) (lf 1089543))) (node (node (node (lf 598041) (lf 15301640197) (lf 598041) (lf 598041)) (node (lf 11611234467) (lf 13690896460) (lf 11611234467) (lf 11611234467)) (node (lf 121509793849485) (lf 7231862344203410636812) (lf 121509793849485) (lf 121509793849485)) (node (lf 7986798647) (lf 7674737335355692335136) (lf 7986798647) (lf 7986798647))) (node (node (lf 5435957261) (lf 786460) (lf 5435957261) (lf 5435957261)) (node (lf 11879686313) (lf 1022398488668962828) (lf 11879686313) (lf 11879686313)) (node (lf 135804653068439) (lf 990879888481452046) (lf 135804653068439) (lf 135804653068439)) (node (lf 3162407) (lf 6936804530807277813808) (lf 3162407) (lf 3162407))) (node (node (lf 10805780631) (lf 11543363628) (lf 10805780631) (lf 10805780631)) (node (lf 11585104751533025091626) (lf 1022418281220735008) (lf 11585104751533025091626) (lf 11585104751533025091626)) (node (lf 9003074085041039229124) (lf 6494001592850987663380) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3473755) (lf 999907981678657598) (lf 3473755) (lf 3473755))) (node (node (lf 11476967587) (lf 98964502855732) (lf 11476967587) (lf 11476967587)) (node (lf 97926681115941660810297348) (lf 124809469476926) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 15906480301) (lf 990893083158052886) (lf 15906480301) (lf 15906480301)) (lf 86870478979102)))) (node (node (node (node (lf 548875) (lf 98964502642693) (lf 548875) (lf 548875)) (node (lf 8412526037914533249156) (lf 13690830902) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1035937878814244998) (lf 16846143708) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 1908913) (lf 1044957169407819798) (lf 1908913) (lf 1908913))) (node (node (lf 9597722763) (lf 86869471903772) (lf 9597722763) (lf 9597722763)) (node (lf 103915728511141) (lf 1035945568885194836) (lf 103915728511141) (lf 103915728511141)) (node (lf 12322920480632667160590) (lf 7674692288364302270476) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 3227907) (lf 990888686051000356) (lf 3227907) (lf 3227907))) (node (node (lf 1237139) (lf 783713203023888414) (lf 1237139) (lf 1237139)) (node (lf 93091568025198314593337380) (lf 1022408384407977998) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 14564376728) (lf 7010591488410552565774) (lf 14564376728) (lf 14564376728)) (node (lf 3227961) (lf 7674737344151785357360) (lf 3227961) (lf 3227961))) (node (node (lf 119859250970762) (lf 95662746550318) (lf 119859250970762) (lf 119859250970762)) (node (lf 1564735) (lf 138003474579492) (lf 1564735) (lf 1564735)) (node (lf 1908841) (lf 990895282047123476) (lf 1908841) (lf 1908841)) (node (lf 3309929) (lf 999917877820325958) (lf 3309929) (lf 3309929)))) (node (node (node (lf 1597603) (lf 13690830855) (lf 1597603) (lf 1597603)) (node (lf 1035923583015338118) (lf 983094) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 15638012103) (lf 6124985642184786214924) (lf 15638012103) (lf 15638012103)) (node (lf 2023651) (lf 7231916398394055458848) (lf 2023651) (lf 2023651))) (node (node (lf 112711552868493) (lf 5234933788) (lf 112711552868493) (lf 112711552868493)) (node (lf 34637770711055) (lf 119861129461846) (lf 34637770711055) (lf 34637770711055)) (node (lf 5704933395) (lf 999917873928011788) (lf 5704933395) (lf 5704933395)) (node (lf 3244303) (lf 990910676283883556) (lf 3244303) (lf 3244303))) (node (node (lf 98966046916740) (lf 837756400565698590) (lf 98966046916740) (lf 98966046916740)) (node (lf 9002839869819446395028) (lf 1022420479438716948) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1810650) (lf 7969930266636251168782) (lf 1810650) (lf 1810650)) (node (lf 3227973) (lf 990896383974686776) (lf 3227973) (lf 3227973))) (node (node (lf 10805829775) (lf 95665565319214) (lf 10805829775) (lf 10805829775)) (node (lf 105015844126878) (lf 1022431476434206768) (lf 105015844126878) (lf 105015844126878)) (node (lf 892971) (lf 6051252714582900473878) (lf 892971) (lf 892971)) (lf 3506553))) (node (node (node (lf 1171591) (lf 117655797940229) (lf 1171591) (lf 1171591)) (node (lf 11879653541) (lf 125356808634426) (lf 11879653541) (lf 11879653541)) (node (lf 14698504331) (lf 6493974566855176880140) (lf 14698504331) (lf 14698504331)) (node (lf 7852433461) (lf 7231979448788838760480) (lf 7852433461) (lf 7852433461))) (node (node (lf 6420178585566483398790) (lf 639004) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 8781442908838841073806) (lf 15435874400) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 12618104419557713788998) (lf 6789077437138304417806) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 3473693) (lf 999902482509824038) (lf 3473693) (lf 3473693))) (node (node (lf 1253401) (lf 10604183582) (lf 1253401) (lf 1253401)) (node (lf 66524279136297) (lf 1022420479572934678) (lf 66524279136297) (lf 66524279136297)) (node (lf 1892579) (lf 6789122476433113088020) (lf 1892579) (lf 1892579)) (node (lf 3391829) (lf 8560145037491505184828) (lf 3391829) (lf 3391829))) (node (node (lf 53328528793629) (lf 98961684086836) (lf 53328528793629) (lf 53328528793629)) (node (lf 855787295642878112) (lf 1022431477239513148) (lf 855787295642878112) (lf 855787295642878112)) (node (lf 1859755) (lf 7305658333195195957270) (lf 1859755) (lf 1859755)) (lf 117656804573212))) (node (node (node (lf 1253511) (lf 125353386295396) (lf 1253511) (lf 1253511)) (node (lf 12550791339) (lf 112158642536524) (lf 12550791339) (lf 12550791339)) (node (lf 130306155323533) (lf 7969741114352389636108) (lf 130306155323533) (lf 130306155323533)) (node (lf 66527500640313) (lf 7969930276531855818784) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 9731956877) (lf 125352782102556) (lf 9731956877) (lf 9731956877)) (node (lf 1450129) (lf 1022408384273760268) (lf 1450129) (lf 1450129)) (node (lf 9076770979996205891734) (lf 6494001589552452780046) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 3326247) (lf 8560118009296671146032) (lf 3326247) (lf 3326247))) (node (node (lf 12416393365) (lf 11543511084) (lf 12416393365) (lf 12416393365)) (node (lf 12685107379) (lf 1022425977802244128) (lf 12685107379) (lf 12685107379)) (node (lf 9003074083391570215076) (lf 999890386673778708) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3375457) (lf 990910678028714046) (lf 3375457) (lf 3375457))) (node (node (lf 12013887651) (lf 963869284357554228) (lf 12013887651) (lf 12013887651)) (node (lf 125907840344261) (lf 1022431477910601798) (lf 125907840344261) (lf 125907840344261)) (node (lf 8523735119) (lf 7969840199041750106134) (lf 8523735119) (lf 8523735119)) (lf 10604306462)))) (node (node (node (node (lf 1138821) (lf 8053506055) (lf 1138821) (lf 1138821)) (node (lf 56628540203047) (lf 6443139126) (lf 56628540203047) (lf 56628540203047)) (node (lf 5436416071) (lf 5460875833932270125068) (lf 5436416071) (lf 5436416071)) (node (lf 974965) (lf 999889287967440928) (lf 974965) (lf 974965))) (node (node (lf 1171595) (lf 1035922479140667420) (lf 1171595) (lf 1171595)) (node (lf 130304812884133) (lf 14630469716) (lf 130304812884133) (lf 130304812884133)) (node (lf 44535523155985) (lf 8560136003903971360780) (lf 44535523155985) (lf 44535523155985)) (node (lf 3383707) (lf 7010591500505180471332) (lf 3383707) (lf 3383707))) (node (node (lf 1728659) (lf 810734797969588254) (lf 1728659) (lf 1728659)) (node (lf 103915996995749) (lf 1022425976594284558) (lf 103915996995749) (lf 103915996995749)) (node (lf 1794139) (lf 7010609502809062080526) (lf 1794139) (lf 1794139)) (node (lf 3391803) (lf 990906279042613296) (lf 3391803) (lf 3391803))) (node (node (lf 33537319477269) (lf 1035923578652377134) (lf 33537319477269) (lf 33537319477269)) (node (lf 34638576082975) (lf 1022418281623388198) (lf 34638576082975) (lf 34638576082975)) (node (lf 66527500755017) (lf 7674701299961603538964) (lf 66527500755017) (lf 66527500755017)) (node (lf 3285391) (lf 999917878491414608) (lf 3285391) (lf 3285391)))) (node (node (node (lf 172037) (lf 638983) (lf 172037) (lf 172037)) (node (lf 3825541159) (lf 918836587021303866) (lf 3825541159) (lf 3825541159)) (node (lf 14564335817) (lf 7231790286609372577804) (lf 14564335817) (lf 14564335817)) (node (lf 2056403) (lf 999895885037305888) (lf 2056403) (lf 2056403))) (node (node (lf 918828891447050372) (lf 442396) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 97318524510375) (lf 1026938370838528086) (lf 97318524510375) (lf 97318524510375)) (node (lf 14430134419) (lf 5534689832924518449166) (lf 14430134419) (lf 14430134419)) (node (lf 3227925) (lf 6936768496512700645414) (lf 3227925) (lf 3227925))) (node (node (lf 84022336846697872777953286) (lf 963857187447930910) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 31339772796951) (lf 1022425976996937748) (lf 31339772796951) (lf 31339772796951)) (node (lf 14967062742) (lf 999917874062229518) (lf 14967062742) (lf 14967062742)) (node (lf 3211591) (lf 990900782021263416) (lf 3211591) (lf 3211591))) (node (node (lf 122606352326807) (lf 11677630510) (lf 122606352326807) (lf 122606352326807)) (node (lf 1564857) (lf 1044959919931719728) (lf 1564857) (lf 1564857)) (node (lf 811083) (lf 6936696430122569564182) (lf 811083) (lf 811083)) (lf 3359103))) (node (node (node (lf 57349) (lf 14630838362) (lf 57349) (lf 57349)) (node (lf 15637815465) (lf 102263038083130) (lf 15637815465) (lf 15637815465)) (node (lf 12249124497688531386436) (lf 7674566187574735667212) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 8523817079) (lf 990896382364074016) (lf 8523817079) (lf 8523817079))) (node (node (lf 783713206178758790) (lf 8053751836) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 1450033) (lf 1035953266674679908) (lf 1450033) (lf 1450033)) (node (lf 135804653084887) (lf 999881590177972238) (lf 135804653084887) (lf 135804653084887)) (node (lf 3211553) (lf 999906880556400678) (lf 3211553) (lf 3211553))) (node (node (lf 5972893719) (lf 783720901618548780) (lf 5972893719) (lf 5972893719)) (node (lf 11511308765289750265880) (lf 124809334931478) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 57731139018789) (lf 990879888884105236) (lf 57731139018789) (lf 57731139018789)) (node (lf 3211609) (lf 990906279847919676) (lf 3211609) (lf 3211609))) (node (node (lf 10625473221738958618640) (lf 837768493180338228) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 13624713411) (lf 138003474776124) (lf 13624713411) (lf 13624713411)) (node (lf 7315693645) (lf 6936768487716607623190) (lf 7315693645) (lf 7315693645)) (lf 9060679708))) (node (node (node (lf 1253509) (lf 15436144742) (lf 1253509) (lf 1253509)) (node (lf 6862972516324592599178) (lf 688206) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 130306960629901) (lf 6936768482219049484300) (lf 130306960629901) (lf 130306960629901)) (node (lf 13872496543862660726840) (lf 990910676015448096) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 10805715085) (lf 1032220) (lf 10805715085) (lf 10805715085)) (node (lf 3959873587) (lf 1022421578413490188) (lf 3959873587) (lf 3959873587)) (node (lf 53332287348821) (lf 7674593210272011567118) (lf 53332287348821) (lf 53332287348821)) (node (lf 3457327) (lf 7674692308155511570480) (lf 3457327) (lf 3457327))) (node (node (lf 14564139161) (lf 126455380754476) (lf 14564139161) (lf 14564139161)) (node (lf 9224227824150620029098) (lf 138003474546720) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 108203214782563847118798886) (lf 7674638249566820237332) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3490145) (lf 1044957172092174398) (lf 3490145) (lf 3490145))) (node (node (lf 55528894341157) (lf 12080382004) (lf 55528894341157) (lf 55528894341157)) (node (lf 1026932878448541828) (lf 1044959921408114758) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 1958063) (lf 990896381692985366) (lf 1958063) (lf 1958063)) (lf 11543814188))))) (node (node (node (node (node (lf 286725) (lf 95666572001326) (lf 286725) (lf 286725)) (node (lf 125905692565667) (lf 98964503199796) (lf 125905692565667) (lf 125905692565667)) (node (lf 98530627489893313900199942) (lf 120960775381080) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1941737) (lf 999907978994302998) (lf 1941737) (lf 1941737))) (node (node (lf 1646737) (lf 1106040) (lf 1646737) (lf 1646737)) (node (lf 33538124849165) (lf 786510) (lf 33538124849165) (lf 33538124849165)) (node (lf 8707854107422429315212) (lf 999895883695128588) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 2056411) (lf 1044957170078908448) (lf 2056411) (lf 2056411))) (node (node (lf 1204243) (lf 774706005782396958) (lf 1204243) (lf 1204243)) (node (lf 12550824083) (lf 124809334849548) (lf 12550824083) (lf 12550824083)) (node (lf 66526426865689) (lf 6936768483318561112078) (lf 66526426865689) (lf 66526426865689)) (node (lf 3309873) (lf 7674701315354766327856) (lf 3309873) (lf 3309873))) (node (node (lf 14698143883) (lf 810743594062610478) (lf 14698143883) (lf 14698143883)) (node (lf 33538661785629) (lf 1022413883442593828) (lf 33538661785629) (lf 33538661785629)) (node (lf 131407143297191) (lf 7010591491709087449108) (lf 131407143297191) (lf 131407143297191)) (node (lf 3424613) (lf 8560226106682844512324) (lf 3424613) (lf 3424613)))) (node (node (node (lf 1335431) (lf 9060728886) (lf 1335431) (lf 1335431)) (node (lf 96218610196643) (lf 14630469686) (lf 96218610196643) (lf 96218610196643)) (node (lf 7047028805) (lf 7010402336126691033100) (lf 7047028805) (lf 7047028805)) (node (lf 111830139851395718072385586) (lf 7969741125347505913888) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 1155085) (lf 95663954444316) (lf 1155085) (lf 1155085)) (node (lf 8707709976289488486540) (lf 125352379449428) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 12396644407632368042000) (lf 8560145011103226118156) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 3293449) (lf 990895283120865316) (lf 3293449) (lf 3293449))) (node (node (lf 83418980732527781374738436) (lf 918821190502891550) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 134702591025317) (lf 124809469083662) (lf 134702591025317) (lf 134702591025317)) (node (lf 14967087323) (lf 990896381156114446) (lf 14967087323) (lf 14967087323)) (node (lf 3195197) (lf 1044956071641022512) (lf 3195197) (lf 3195197))) (node (node (lf 1302559) (lf 837765194645454894) (lf 1302559) (lf 1302559)) (node (lf 69823216672799) (lf 1022435873809694758) (lf 69823216672799) (lf 69823216672799)) (node (lf 15638257893) (lf 999906879348441108) (lf 15638257893) (lf 15638257893)) (node (lf 3506547) (lf 122060556402776) (lf 3506547) (lf 3506547)))) (node (node (node (lf 1351813) (lf 6443139079) (lf 1351813) (lf 1351813)) (node (lf 3825606697) (lf 102262635135034) (lf 3825606697) (lf 3825606697)) (node (lf 5302231115) (lf 5903633720499123699724) (lf 5302231115) (lf 5302231115)) (node (lf 9224480056518695862450) (lf 999900283083882528) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 43433863667727) (lf 112155823800348) (lf 43433863667727) (lf 43433863667727)) (node (lf 105015105904807) (lf 14630518874) (lf 105015105904807) (lf 105015105904807)) (node (lf 12544308436063486623812) (lf 7969660050658608447502) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 3211543) (lf 6936804525309719674918) (lf 3211543) (lf 3211543))) (node (node (lf 118208171548823) (lf 963857189729648670) (lf 118208171548823) (lf 118208171548823)) (node (lf 34638307581975) (lf 138003474448404) (lf 34638307581975) (lf 34638307581975)) (node (lf 193520556769360) (lf 6124994653782087483412) (lf 193520556769360) (lf 193520556769360)) (node (lf 3457357) (lf 999917876880801848) (lf 3457357) (lf 3457357))) (node (node (lf 12819095695) (lf 1026916381008625710) (lf 12819095695) (lf 12819095695)) (node (lf 1548473) (lf 1022435875017654328) (lf 1548473) (lf 1548473)) (node (lf 1941731) (lf 999887088273063958) (lf 1941731) (lf 1941731)) (lf 3506559))) (node (node (node (lf 335889) (lf 8456503303) (lf 335889) (lf 335889)) (node (lf 3959791659) (lf 1026932871938080844) (lf 3959791659) (lf 3959791659)) (node (lf 114912724082829) (lf 6493992581253686394892) (lf 114912724082829) (lf 114912724082829)) (node (lf 8523800663) (lf 990899680899006496) (lf 8523800663) (lf 8523800663))) (node (node (lf 5435957263) (lf 14362001436) (lf 5435957263) (lf 5435957263)) (node (lf 11879702701) (lf 15436071014) (lf 11879702701) (lf 11879702701)) (node (lf 122609976631495) (lf 7305631307199385174030) (lf 122609976631495) (lf 122609976631495)) (node (lf 3227941) (lf 122060555993126) (lf 3227941) (lf 3227941))) (node (node (lf 5972959257) (lf 102266124582956) (lf 5972959257) (lf 5972959257)) (node (lf 1531963) (lf 1022407286104293408) (lf 1531963) (lf 1531963)) (node (lf 134705812644005) (lf 7010501419716539875348) (lf 134705812644005) (lf 134705812644005)) (node (lf 3359067) (lf 1044956072446328892) (lf 3359067) (lf 3359067))) (node (node (lf 88521290481808) (lf 112162266251316) (lf 88521290481808) (lf 88521290481808)) (node (lf 55531042086981) (lf 120959030550590) (lf 55531042086981) (lf 55531042086981)) (node (lf 1941677) (lf 7231952421693516349462) (lf 1941677) (lf 1941677)) (lf 810734803405406238)))) (node (node (node (node (lf 548871) (lf 95666572345390) (lf 548871) (lf 548871)) (node (lf 125906229502117) (lf 102262634922038) (lf 125906229502117) (lf 125906229502117)) (node (lf 127008023060679) (lf 124809469689944) (lf 127008023060679) (lf 127008023060679)) (node (lf 1941681) (lf 999917874599100438) (lf 1941681) (lf 1941681))) (node (node (lf 7379454317793767374980) (lf 1106046) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 103915460059301) (lf 1032270) (lf 103915460059301) (lf 103915460059301)) (node (lf 12322920481182758551622) (lf 990893082486964236) (lf 12322920481182758551622) (lf 12322920481182758551622)) (node (lf 1720444884832141374) (lf 6936768495413189017636) (lf 1720444884832141374) (lf 1720444884832141374))) (node (node (lf 1220755) (lf 7527055295275178770462) (lf 1220755) (lf 1220755)) (node (lf 33538930286613) (lf 1022399588314824718) (lf 33538930286613) (lf 33538930286613)) (node (lf 103972048137830297584074776) (lf 990888684574605326) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 3473719) (lf 7969876242132420296752) (lf 3473719) (lf 3473719))) (node (node (lf 102265185779850) (lf 810743598894448686) (lf 102265185779850) (lf 102265185779850)) (node (lf 103916399665325) (lf 1022431475628900388) (lf 103916399665325) (lf 103916399665325)) (node (lf 8781695141208057757862) (lf 7010609506107596963860) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3408231) (lf 990906280519008326) (lf 3408231) (lf 3408231)))) (node (node (node (lf 1597579) (lf 1026932871938015239) (lf 1597579) (lf 1597579)) (node (lf 8486285992611741450374) (lf 15301640246) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 13490512069) (lf 999877191997177868) (lf 13490512069) (lf 13490512069)) (node (lf 2007251) (lf 6789194540624220913696) (lf 2007251) (lf 2007251))) (node (node (lf 81000833945388945089052676) (lf 98964502642716) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 34637904994343) (lf 983124) (lf 34637904994343) (lf 34637904994343)) (node (lf 1728595) (lf 990906276626694156) (lf 1728595) (lf 1728595)) (node (lf 3260685) (lf 990899681167441956) (lf 3260685) (lf 3260685))) (node (node (lf 810731505810817156) (lf 837756397344473118) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 6936804533563976614036) (lf 1022407285298987028) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 14967070923) (lf 7969885230639977381902) (lf 14967070923) (lf 14967070923)) (node (lf 3547567) (lf 990895284463042616) (lf 3547567) (lf 3547567))) (node (node (lf 34636696838159) (lf 112161863598126) (lf 34636696838159) (lf 34636696838159)) (node (lf 12819325087) (lf 1022418282294476848) (lf 12819325087) (lf 12819325087)) (node (lf 15638241481) (lf 999917874464882708) (lf 15638241481) (lf 15638241481)) (lf 3424633))) (node (node (node (lf 188423) (lf 9060728916) (lf 188423) (lf 188423)) (node (lf 11879653543) (lf 119859250413626) (lf 11879653543) (lf 11879653543)) (node (lf 14698520779) (lf 990874390789013516) (lf 14698520779) (lf 14698520779)) (node (lf 8121131061) (lf 990895282852429856) (lf 8121131061) (lf 8121131061))) (node (node (lf 81605370723245044590043142) (lf 13690830876) (lf 81605370723245044590043142) (lf 81605370723245044590043142)) (node (lf 131403384938639) (lf 14630764634) (lf 131403384938639) (lf 131403384938639)) (node (lf 12544308436063486509076) (lf 6051207674188580175886) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 3326231) (lf 7010609516003201613862) (lf 3326231) (lf 3326231))) (node (node (lf 963853893275631750) (lf 125354929586206) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 1515577) (lf 1022407285433204758) (lf 1515577) (lf 1515577)) (node (lf 827491) (lf 990874391325884436) (lf 827491) (lf 827491)) (node (lf 3244369) (lf 7231979464182001549372) (lf 3244369) (lf 3244369))) (node (node (lf 8191210140627843072142) (lf 95665968316462) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 1515697) (lf 1044959920468590648) (lf 1515697) (lf 1515697)) (node (lf 1958091) (lf 999889287296352278) (lf 1958091) (lf 1958091)) (lf 8926511111))) (node (node (node (lf 598057) (lf 15301910628) (lf 598057) (lf 598057)) (node (lf 12550774955) (lf 963882478497087564) (lf 12550774955) (lf 12550774955)) (node (lf 121510062301381) (lf 999889286625263628) (lf 121510062301381) (lf 121510062301381)) (node (lf 7986667575) (lf 7969885240535582031904) (lf 7986667575) (lf 7986667575))) (node (node (lf 3288604689) (lf 8456503324) (lf 3288604689) (lf 3288604689)) (node (lf 11879686289) (lf 1022399588180606988) (lf 11879686289) (lf 11879686289)) (node (lf 9076798002144061571270) (lf 999887087736193038) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 3227943) (lf 7674674293757002055728) (lf 3227943) (lf 3227943))) (node (node (lf 12416393367) (lf 94566053740588) (lf 12416393367) (lf 12416393367)) (node (lf 11585104750433446281258) (lf 1022420480244023328) (lf 11585104750433446281258) (lf 11585104750433446281258)) (node (lf 9003074085041039229092) (lf 6789149498030877360148) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3490139) (lf 7969930293024530235454) (lf 3490139) (lf 3490139))) (node (node (lf 12013838499) (lf 98962489638964) (lf 12013838499) (lf 12013838499)) (node (lf 97926681115943860034904068) (lf 1044959920871243838) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 8523735143) (lf 999900282412793878) (lf 8523735143) (lf 8523735143)) (lf 86869471903751)))) (node (node (node (node (lf 286739) (lf 98964973010996) (lf 286739) (lf 286739)) (node (lf 8412526040113556504708) (lf 112158642372662) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 8486466154191170060422) (lf 127558584336488) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 15638077617) (lf 6493992592248802672672) (lf 15638077617) (lf 15638077617))) (node (node (lf 1155211) (lf 10603446300) (lf 1155211) (lf 1155211)) (node (lf 97318390243469) (lf 117655797940308) (lf 97318390243469) (lf 97318390243469)) (node (lf 1712209) (lf 7969840193544191967244) (lf 1712209) (lf 1712209)) (node (lf 3416479) (lf 999895885305741348) (lf 3416479) (lf 3416479))) (node (node (lf 12013723795) (lf 783713204634501150) (lf 12013723795) (lf 12013723795)) (node (lf 93091568025198314593337364) (lf 1022413881966198798) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 119311374549144) (lf 7305739393590442262542) (lf 119311374549144) (lf 119311374549144)) (node (lf 3277113) (lf 990900781484392496) (lf 3277113) (lf 3277113))) (node (node (lf 119859250872458) (lf 95663149203502) (lf 119859250872458) (lf 119859250872458)) (node (lf 34638576148527) (lf 124809469263908) (lf 34638576148527) (lf 34638576148527)) (node (lf 66527500755045) (lf 999902481301864468) (lf 66527500755045) (lf 66527500755045)) (node (lf 3359083) (lf 8560262136579375169606) (lf 3359083) (lf 3359083)))) (node (node (node (lf 7158066364012550996100) (lf 13691314252) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1384489) (lf 8456699958) (lf 1384489) (lf 1384489)) (node (lf 14027399365) (lf 6493920523659648335884) (lf 14027399365) (lf 14027399365)) (node (lf 2023635) (lf 7674638256163890004000) (lf 2023635) (lf 2023635))) (node (node (lf 774698310208405636) (lf 5637586972) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 91277957943850287122169894) (lf 1026938369496318038) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 6107619411) (lf 122060555780108) (lf 6107619411) (lf 6107619411)) (node (lf 3293455) (lf 122060555976740) (lf 3293455) (lf 3293455))) (node (node (lf 98966248267908) (lf 918821193455861790) (lf 98966248267908) (lf 98966248267908)) (node (lf 9002857884217955877012) (lf 1022421578950361108) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 14832845004) (lf 990906276760911886) (lf 14832845004) (lf 14832845004)) (node (lf 3260741) (lf 999903583229427768) (lf 3260741) (lf 3260741))) (node (node (lf 12819112095) (lf 11677581358) (lf 12819112095) (lf 12819112095)) (node (lf 1564861) (lf 124809335144496) (lf 1564861) (lf 1564861)) (node (lf 909411) (lf 6125039690877872898070) (lf 909411) (lf 909411)) (lf 3187075))) (node (node (node (lf 1237127) (lf 117656804851798) (lf 1237127) (lf 1237127)) (node (lf 12416524453) (lf 1026922978078392378) (lf 12416524453) (lf 12416524453)) (node (lf 1679437) (lf 6789122472035066576908) (lf 1679437) (lf 1679437)) (node (lf 16443547829) (lf 7305766425083811184672) (lf 16443547829) (lf 16443547829))) (node (node (lf 711647915559436422) (lf 8456355868) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 8781505959783715651726) (lf 983136) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 12618104419557713788950) (lf 6936651389728249266190) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 3522845) (lf 7674701309857208188966) (lf 3522845) (lf 3522845))) (node (node (lf 1677910037) (lf 86869875294238) (lf 1677910037) (lf 1677910037)) (node (lf 66524279136281) (lf 1022421579084578838) (lf 66524279136281) (lf 66524279136281)) (node (lf 1859779) (lf 7010483405318030360596) (lf 1859779) (lf 1859779)) (node (lf 3424597) (lf 990899682778054716) (lf 3424597) (lf 3424597))) (node (node (lf 53328528793617) (lf 98962489393204) (lf 53328528793617) (lf 53328528793617)) (node (lf 1597507) (lf 972880880249536572) (lf 1597507) (lf 1597507)) (node (lf 2056363) (lf 7674593214670058078230) (lf 2056363) (lf 2056363)) (lf 125353386082332))) (node (node (node (lf 1384583) (lf 15435874309) (lf 1384583) (lf 1384583)) (node (lf 11745452171) (lf 126457528238156) (lf 11745452171) (lf 11745452171)) (node (lf 130306960629957) (lf 990883186882166796) (lf 130306960629957) (lf 130306960629957)) (node (lf 13872496543863466164312) (lf 990906277968871456) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 10805715087) (lf 15435874332) (lf 10805715087) (lf 10805715087)) (node (lf 1466419) (lf 1022413881831981068) (lf 1466419) (lf 1466419)) (node (lf 9076798002144061472918) (lf 6789149494732342476814) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 3375405) (lf 7010609521500759752752) (lf 3375405) (lf 3375405))) (node (node (lf 14563877013) (lf 94566456492076) (lf 14563877013) (lf 14563877013)) (node (lf 12685107371) (lf 1022431475360464928) (lf 12685107371) (lf 12685107371)) (node (lf 1892455) (lf 6789194534027151147028) (lf 1892455) (lf 1892455)) (node (lf 3408225) (lf 999917877283455038) (lf 3408225) (lf 3408225))) (node (node (lf 8338730055520019054755) (lf 117659824472116) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 918844288368394372) (lf 1022435875957178438) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 8523735087) (lf 990895282181341206) (lf 8523735087) (lf 8523735087)) (lf 86870479323166)))) (node (node (node (node (lf 1204357) (lf 442373) (lf 1204357) (lf 1204357)) (node (lf 88858040197222780681601030) (lf 688182) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 5973286983) (lf 5903597691702104670220) (lf 5973286983) (lf 5973286983)) (node (lf 974947) (lf 6494001599448057430048) (lf 974947) (lf 974947))) (node (node (lf 11476787339) (lf 94566053412892) (lf 11476787339) (lf 11476787339)) (node (lf 130303739076749) (lf 125351037239380) (lf 130303739076749) (lf 130303739076749)) (node (lf 53331750412361) (lf 7231979437793722482700) (lf 53331750412361) (lf 53331750412361)) (node (lf 3178761) (lf 990893084097576996) (lf 3178761) (lf 3178761))) (node (node (lf 1220629) (lf 810734800788160542) (lf 1220629) (lf 1220629)) (node (lf 103915996995733) (lf 1022431474152505358) (lf 103915996995733) (lf 103915996995733)) (node (lf 1558312547387064394) (lf 7674692289463813898254) (lf 1558312547387064394) (lf 1558312547387064394)) (node (lf 3440955) (lf 999913478297354288) (lf 3440955) (lf 3440955))) (node (node (lf 33537319477261) (lf 95665565122606) (lf 33537319477261) (lf 33537319477261)) (node (lf 69823216705583) (lf 1022420480646676518) (lf 69823216705583) (lf 69823216705583)) (node (lf 66527500754985) (lf 990896381558767636) (lf 66527500754985) (lf 66527500754985)) (node (lf 3482023) (lf 8560262142076933308496) (lf 3482023) (lf 3482023)))) (node (node (node (lf 303109) (lf 1105998) (lf 303109) (lf 303109)) (node (lf 7046766631) (lf 12482887738) (lf 7046766631) (lf 7046766631)) (node (lf 15638077641) (lf 7674512144379207122956) (lf 15638077641) (lf 15638077641)) (node (lf 2056371) (lf 6936804522011184791584) (lf 2056371) (lf 2056371))) (node (node (lf 918828891648401540) (lf 8456159260) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 97318524510351) (lf 1035945570093285462) (lf 97318524510351) (lf 97318524510351)) (node (lf 14698569923) (lf 6051198666989325418510) (lf 14698569923) (lf 14698569923)) (node (lf 3277077) (lf 7674638259462424887334) (lf 3277077) (lf 3277077))) (node (node (lf 84023517438318590189256710) (lf 86867861733406) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 34638441930791) (lf 1022431474555158548) (lf 34638441930791) (lf 34638441930791)) (node (lf 122610177982622) (lf 122060555796494) (lf 122610177982622) (lf 122610177982622)) (node (lf 3293511) (lf 7969930289725995352120) (lf 3293511) (lf 3293511))) (node (node (lf 122606352326799) (lf 119858445107246) (lf 122606352326799) (lf 122606352326799)) (node (lf 1564849) (lf 1022420481854636088) (lf 1564849) (lf 1564849)) (node (lf 811051) (lf 7010483406417541988374) (lf 811051) (lf 811051)) (lf 3383707))) (node (node (node (lf 139271) (lf 786437) (lf 139271) (lf 139271)) (node (lf 15637881001) (lf 12483280954) (lf 15637881001) (lf 15637881001)) (node (lf 12249124497688531386380) (lf 7969714092754625363980) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 8121147495) (lf 999903581618815008) (lf 8121147495) (lf 8121147495))) (node (node (lf 1187857) (lf 688156) (lf 1187857) (lf 1187857)) (node (lf 11215841098488869093392) (lf 1035953267077333092) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 122610110881943) (lf 6125039686479826386958) (lf 122610110881943) (lf 122610110881943)) (node (lf 3244321) (lf 7969930279830390702118) (lf 3244321) (lf 3244321))) (node (node (lf 2214797333) (lf 7527082324569524437036) (lf 2214797333) (lf 2214797333)) (node (lf 11511308765289616048152) (lf 138003474464790) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 107598678076773038304280644) (lf 999887088138846228) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3227993) (lf 999913479102660668) (lf 3227993) (lf 3227993))) (node (node (lf 10625756950164884619280) (lf 102266661453876) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 13624729795) (lf 124809469460540) (lf 13624729795) (lf 13624729795)) (node (lf 7315693613) (lf 7010555464011580047382) (lf 7315693613) (lf 7315693613)) (lf 1089564))) (node (node (node (lf 1384581) (lf 126452897923174) (lf 1384581) (lf 1384581)) (node (lf 1417261) (lf 8456405070) (lf 1417261) (lf 1417261)) (node (lf 8707854109071898132676) (lf 7010555458514021908492) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 13872496542763149099064) (lf 999917875270189088) (lf 13872496542763149099064) (lf 13872496542763149099064))) (node (node (lf 11879456909) (lf 774706000950558750) (lf 11879456909) (lf 11879456909)) (node (lf 12550840499) (lf 1022424876948422668) (lf 12550840499) (lf 12550840499)) (node (lf 66526426882133) (lf 7969741115451901263886) (lf 66526426882133) (lf 66526426882133)) (node (lf 3178801) (lf 7969840213335401267248) (lf 3178801) (lf 3178801))) (node (node (lf 7969822190145161576596) (lf 1035922480751755308) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 1548349) (lf 124809469231136) (lf 1548349) (lf 1548349)) (node (lf 108203214782563297027211302) (lf 7969786154746709934100) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3514795) (lf 7969885260326791331908) (lf 3514795) (lf 3514795))) (node (node (lf 88253503491431971867082756) (lf 98964503003188) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 1026932878649892996) (lf 1022435876628267088) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 16040911023) (lf 999903580947726358) (lf 16040911023) (lf 16040911023)) (lf 11543085063))))) (node (node (node (node (node (lf 90119) (lf 95665565057029) (lf 90119) (lf 90119)) (node (lf 125906229436579) (lf 12080627764) (lf 125906229436579) (lf 125906229436579)) (node (lf 98531217785703672605851654) (lf 124809335472216) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 15906709713) (lf 990906277297782806) (lf 15906709713) (lf 15906709713))) (node (node (lf 1384601) (lf 8926511224) (lf 1384601) (lf 1384601)) (node (lf 90673421238059478307651620) (lf 15301640270) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 8707854109071898083468) (lf 6936804511016068513804) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 2056379) (lf 6494001601647080685604) (lf 2056379) (lf 2056379))) (node (node (lf 1543675923) (lf 6641611579735509680158) (lf 1543675923) (lf 1543675923)) (node (lf 837768498751226002) (lf 138003474382860) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 66526963769417) (lf 7010555459613533536270) (lf 66526963769417) (lf 66526963769417)) (node (lf 3391797) (lf 990896383437815856) (lf 3391797) (lf 3391797))) (node (node (lf 14698373279) (lf 6862999539014284247086) (lf 14698373279) (lf 14698373279)) (node (lf 1423171021246398492) (lf 1022418281489170468) (lf 1423171021246398492) (lf 1423171021246398492)) (node (lf 135805189808295) (lf 7969822183543728963604) (lf 135805189808295) (lf 135805189808295)) (node (lf 3457381) (lf 8560262135479863541828) (lf 3457381) (lf 3457381)))) (node (node (node (lf 1597575) (lf 102259816349703) (lf 1597575) (lf 1597575)) (node (lf 127005338443943) (lf 786486) (lf 127005338443943) (lf 127005338443943)) (node (lf 5973352521) (lf 7674485122781442850828) (lf 5973352521) (lf 5973352521)) (node (lf 2023669) (lf 990883188224344096) (lf 2023669) (lf 2023669))) (node (node (lf 24740957921293) (lf 11677319196) (lf 24740957921293) (lf 24740957921293)) (node (lf 8707709974640019669132) (lf 15301640276) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 14027432137) (lf 7969876222341210996748) (lf 14027432137) (lf 14027432137)) (node (lf 3326217) (lf 990896382632509476) (lf 3326217) (lf 3326217))) (node (node (lf 83418980840614172431630340) (lf 86867861487646) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 134702591025301) (lf 1044959917650018318) (lf 134702591025301) (lf 134702591025301)) (node (lf 14832853203) (lf 999903580410855438) (lf 14832853203) (lf 14832853203)) (node (lf 3162431) (lf 1044957171152650288) (lf 3162431) (lf 3162431))) (node (node (lf 18144022421519) (lf 837765196256067630) (lf 18144022421519) (lf 18144022421519)) (node (lf 69823216607263) (lf 124809335062566) (lf 69823216607263) (lf 69823216607263)) (node (lf 128108608659625) (lf 990906277163565076) (lf 128108608659625) (lf 128108608659625)) (node (lf 3252619) (lf 1044956074325377112) (lf 3252619) (lf 3252619)))) (node (node (node (lf 1613957) (lf 9060483156) (lf 1613957) (lf 1613957)) (node (lf 7046832169) (lf 12482936890) (lf 7046832169) (lf 7046832169)) (node (lf 6107537483) (lf 6789077436038792790028) (lf 6107537483) (lf 6107537483)) (node (lf 2007157) (lf 7010609512704666730528) (lf 2007157) (lf 2007157))) (node (node (lf 81604190059559036492267526) (lf 1026932871938015260) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 96218744414351) (lf 125358956118106) (lf 96218744414351) (lf 96218744414351)) (node (lf 12544308436063486623764) (lf 990873291411587086) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 3227927) (lf 7674674288259443916838) (lf 3227927) (lf 3227927))) (node (node (lf 118208171532435) (lf 119857371365406) (lf 118208171532435) (lf 118208171532435)) (node (lf 93696104730989123407855654) (lf 124809469132820) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 193520556769312) (lf 6789077440436839301140) (lf 193520556769312) (lf 193520556769312)) (node (lf 3490125) (lf 122060556140600) (lf 3490125) (lf 3490125))) (node (node (lf 14966579343) (lf 126455514972206) (lf 14966579343) (lf 14966579343)) (node (lf 1548465) (lf 124809335210040) (lf 1548465) (lf 1548465)) (node (lf 1941707) (lf 8560009908611962896406) (lf 1941707) (lf 1941707)) (lf 3539327))) (node (node (node (lf 598033) (lf 1035953267681312868) (lf 598033) (lf 598033)) (node (lf 3959808043) (lf 1035940071327039564) (lf 3959808043) (lf 3959808043)) (node (lf 121509793849541) (lf 6936714439023520940044) (lf 121509793849541) (lf 121509793849541)) (node (lf 8523800631) (lf 999906880153747488) (lf 8523800631) (lf 8523800631))) (node (node (lf 2214731789) (lf 14630469660) (lf 2214731789) (lf 2214731789)) (node (lf 11879702701) (lf 1032312) (lf 11879702701) (lf 11879702701)) (node (lf 135804653068487) (lf 7674566188674247294990) (lf 135804653068487) (lf 135804653068487)) (node (lf 3260709) (lf 1044956070969933862) (lf 3260709) (lf 3260709))) (node (node (lf 5973155865) (lf 837764097147093036) (lf 5973155865) (lf 5973155865)) (node (lf 94905178124558541550665770) (lf 1022408385615937568) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 128108474179749) (lf 7231862348601457147924) (lf 128108474179749) (lf 128108474179749)) (node (lf 3391835) (lf 990899682912272446) (lf 3391835) (lf 3391835))) (node (node (lf 2617548835) (lf 98962489589812) (lf 2617548835) (lf 2617548835)) (node (lf 97926090784102505085681668) (lf 138003474792510) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 15906676941) (lf 7674674279463350894614) (lf 15906676941) (lf 15906676941)) (lf 86870478733342)))) (node (node (node (node (lf 155659) (lf 12080685108) (lf 155659) (lf 155659)) (node (lf 6641602578041397330052) (lf 12482723894) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 127008023044291) (lf 1044959922616074328) (lf 127008023044291) (lf 127008023044291)) (node (lf 15906513073) (lf 122060555862038) (lf 15906513073) (lf 15906513073))) (node (node (lf 1138699) (lf 86865042718748) (lf 1138699) (lf 1138699)) (node (lf 95119232770189) (lf 117654187327572) (lf 95119232770189) (lf 95119232770189)) (node (lf 12322785372643846045710) (lf 999900281741705228) (lf 12322785372643846045710) (lf 12322785372643846045710)) (node (lf 1720444884832075838) (lf 7010555471708161441828) (lf 1720444884832075838) (lf 1720444884832075838))) (node (node (lf 12013707411) (lf 783713201815928862) (lf 12013707411) (lf 12013707411)) (node (lf 31339638464533) (lf 1022405085873045518) (lf 31339638464533) (lf 31339638464533)) (node (lf 14564376776) (lf 999895883829346318) (lf 14564376776) (lf 14564376776)) (node (lf 3178809) (lf 990899681972748336) (lf 3178809) (lf 3178809))) (node (node (lf 119857371824266) (lf 837765192095285294) (lf 119857371824266) (lf 119857371824266)) (node (lf 12685058221) (lf 1022435873675477028) (lf 12685058221) (lf 12685058221)) (node (lf 9076843046387410583718) (lf 7674692292762348781588) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3424615) (lf 8560226107782356140102) (lf 3424615) (lf 3424615)))) (node (node (node (lf 1335443) (lf 13690830853) (lf 1335443) (lf 1335443)) (node (lf 1035920284480454790) (lf 126451891093558) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 14027399367) (lf 5903624713299868942348) (lf 14027399367) (lf 14027399367)) (node (lf 2007219) (lf 6936768493214165762080) (lf 2007219) (lf 2007219))) (node (node (lf 81000834017453136398098436) (lf 102258474139676) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 26941189316623) (lf 8456699988) (lf 26941189316623) (lf 26941189316623)) (node (lf 5839167571) (lf 999913475881435148) (lf 5839167571) (lf 5839167571)) (node (lf 3293453) (lf 7969930278730879074340) (lf 3293453) (lf 3293453))) (node (node (lf 83572884127876) (lf 837756398552432670) (lf 83572884127876) (lf 83572884127876)) (node (lf 9002857885867424759972) (lf 1022408384810631188) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 9224371956933029675210) (lf 990900779202691086) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3178821) (lf 999902483717783608) (lf 3178821) (lf 3178821))) (node (node (lf 1288063580436160526) (lf 918829989951537198) (lf 1288063580436160526) (lf 1288063580436160526)) (node (lf 12819226783) (lf 1022420481317765168) (lf 12819226783) (lf 12819226783)) (node (lf 15638241449) (lf 122060555845652) (lf 15638241449) (lf 15638241449)) (lf 3449251))) (node (node (node (lf 319495) (lf 1026938371845161046) (lf 319495) (lf 319495)) (node (lf 12416524455) (lf 12483035194) (lf 12416524455) (lf 12416524455)) (node (lf 13758980235) (lf 999881590043754508) (lf 13758980235) (lf 13758980235)) (node (lf 7852564565) (lf 999902482107170848) (lf 7852564565) (lf 7852564565))) (node (node (lf 96217938927759) (lf 125351037091868) (lf 96217938927759) (lf 96217938927759)) (node (lf 7010555477762724118670) (lf 15301640288) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 1761367) (lf 6124994650483552600078) (lf 1761367) (lf 1761367)) (node (lf 3375389) (lf 7969840207837843128358) (lf 3375389) (lf 3375389))) (node (node (lf 963857191877664902) (lf 1026907584915603486) (lf 963857191877664902) (lf 963857191877664902)) (node (lf 31339772813353) (lf 1022408384944848918) (lf 31339772813353) (lf 31339772813353)) (node (lf 843875) (lf 999881590580625428) (lf 843875) (lf 843875)) (node (lf 3342673) (lf 990896384243122236) (lf 3342673) (lf 3342673))) (node (node (lf 1318945) (lf 11677974574) (lf 1318945) (lf 1318945)) (node (lf 1515681) (lf 1022421581634715708) (lf 1515681) (lf 1515681)) (node (lf 1958059) (lf 6936723451720333836310) (lf 1958059) (lf 1958059)) (lf 112159246352412))) (node (node (node (lf 79791760605869320014184452) (lf 15301640199) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 11611234443) (lf 119860458373196) (lf 11611234443) (lf 11611234443)) (node (lf 114912724033677) (lf 6494001588452941152268) (lf 114912724033677) (lf 114912724033677)) (node (lf 16577781975) (lf 990900780410650656) (lf 16577781975) (lf 16577781975))) (node (node (lf 5436088337) (lf 125352379449372) (lf 5436088337) (lf 5436088337)) (node (lf 1450157) (lf 1022405085738827788) (lf 1450157) (lf 1450157)) (node (lf 8191327264458147414166) (lf 7305649321597894688782) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 3260711) (lf 990893084902883376) (lf 3260711) (lf 3260711))) (node (node (lf 14563877015) (lf 11543412780) (lf 14563877015) (lf 14563877015)) (node (lf 11585104751532957909034) (lf 1022421579755667488) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 8707908163813707907236) (lf 7010510426915794632724) (lf 8707908163813707907236) (lf 8707908163813707907236)) (node (lf 3539291) (lf 990906279982137406) (lf 3539291) (lf 3539291))) (node (node (lf 11476983971) (lf 12080283700) (lf 11476983971) (lf 11476983971)) (node (lf 112713432342723) (lf 124809335308356) (lf 112713432342723) (lf 112713432342723)) (node (lf 7449927759) (lf 8560117995003019984918) (lf 7449927759) (lf 7449927759)) (lf 10603446277)))) (node (node (node (node (lf 548899) (lf 98965107228724) (lf 548899) (lf 548899)) (node (lf 1368103) (lf 639030) (lf 1368103) (lf 1368103)) (node (lf 1646665) (lf 138004280344680) (lf 1646665) (lf 1646665)) (node (lf 1712305) (lf 7010501426313609642016) (lf 1712305) (lf 1712305))) (node (node (lf 11476770955) (lf 86869874556956) (lf 11476770955) (lf 11476770955)) (node (lf 103915728511117) (lf 14362001492) (lf 103915728511117) (lf 103915728511117)) (node (lf 44535523156041) (lf 990895281510252556) (lf 44535523156041) (lf 44535523156041)) (node (lf 3449251) (lf 8560081973902582349860) (lf 3449251) (lf 3449251))) (node (node (lf 14161207443) (lf 95668115193886) (lf 14161207443) (lf 14161207443)) (node (lf 103916265447603) (lf 1022418280012775438) (lf 103916265447603) (lf 103916265447603)) (node (lf 119311374549144) (lf 990893082621181966) (lf 119311374549144) (lf 119311374549144)) (node (lf 3309881) (lf 999907980739133488) (lf 3309881) (lf 3309881))) (node (node (lf 981886983952547978) (lf 963865983540707374) (lf 981886983952547978) (lf 981886983952547978)) (node (lf 34638576148511) (lf 1044959919126413348) (lf 34638576148511) (lf 34638576148511)) (node (lf 57731273498697) (lf 8560136008302017871892) (lf 57731273498697) (lf 57731273498697)) (node (lf 3391851) (lf 122060556255302) (lf 3391851) (lf 3391851)))) (node (node (node (lf 1089541) (lf 638981) (lf 1089541) (lf 1089541)) (node (lf 2751782949) (lf 1032246) (lf 2751782949) (lf 2751782949)) (node (lf 14564270277) (lf 6789068428839538032652) (lf 14564270277) (lf 14564270277)) (node (lf 2023603) (lf 7969786161343779700768) (lf 2023603) (lf 2023603))) (node (node (lf 918813498284261508) (lf 6442893340) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 91277957943850287122137102) (lf 1035945568885276758) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 14698602707) (lf 1044956069225103372) (lf 14698602707) (lf 14698602707)) (node (lf 3178773) (lf 1044956070835716132) (lf 3178773) (lf 3178773))) (node (node (lf 1237015) (lf 112160789856286) (lf 1237015) (lf 1237015)) (node (lf 9002857885867424645268) (lf 1022424877485293588) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1810636) (lf 999913476015652878) (lf 1810636) (lf 1810636)) (node (lf 3342661) (lf 990899682509619256) (lf 3342661) (lf 3342661))) (node (node (lf 14966595743) (lf 95665967972398) (lf 14966595743) (lf 14966595743)) (node (lf 12819308721) (lf 138003474677808) (lf 12819308721) (lf 12819308721)) (node (lf 909387) (lf 6493974572352735019030) (lf 909387) (lf 909387)) (lf 3219847))) (node (node (node (lf 1368199) (lf 14362402902) (lf 1368199) (lf 1368199)) (node (lf 15637749925) (lf 126456320278586) (lf 15637749925) (lf 15637749925)) (node (lf 42336231399437) (lf 7010483400919983849484) (lf 42336231399437) (lf 42336231399437)) (node (lf 16443539636) (lf 7674701306558673305632) (lf 16443539636) (lf 16443539636))) (node (node (lf 783705509597364358) (lf 125351037141020) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 8781505959783715618958) (lf 8456700000) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 122610110882003) (lf 7305586271203111387150) (lf 122610110882003) (lf 122610110882003)) (node (lf 3490079) (lf 990896382766727206) (lf 3490079) (lf 3490079))) (node (node (lf 2214797335) (lf 10604232734) (lf 2214797335) (lf 2214797335)) (node (lf 66524279119897) (lf 1022425977131155478) (lf 66524279119897) (lf 66524279119897)) (node (lf 1859747) (lf 7674566191972782178324) (lf 1859747) (lf 1859747)) (node (lf 3490133) (lf 8560172059089269456956) (lf 3490133) (lf 3490133))) (node (node (lf 53328528777241) (lf 12080037940) (lf 53328528777241) (lf 53328528777241)) (node (lf 4765294659) (lf 1022435875286089788) (lf 4765294659) (lf 4765294659)) (node (lf 1663147) (lf 990883187553255446) (lf 1663147) (lf 1663147)) (lf 126452897726492))) (node (node (node (lf 1646727) (lf 15436128358) (lf 1646727) (lf 1646727)) (node (lf 12550758563) (lf 13691191372) (lf 12550758563) (lf 12550758563)) (node (lf 121509793800333) (lf 999890386136907788) (lf 121509793800333) (lf 121509793800333)) (node (lf 13872496543863466164280) (lf 999913477223612448) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 11879456911) (lf 983068) (lf 11879456911) (lf 11879456911)) (node (lf 3691421747) (lf 1022418279878557708) (lf 3691421747) (lf 3691421747)) (node (lf 9076798001593970114710) (lf 6936723447322287325198) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3440941) (lf 7231970450385677025328) (lf 3440941) (lf 3440941))) (node (node (lf 12416458905) (lf 125355869110316) (lf 12416458905) (lf 12416458905)) (node (lf 12819325107) (lf 1022435873407041568) (lf 12819325107) (lf 12819325107)) (node (lf 57731273252903) (lf 6936768486617095995412) (lf 57731273252903) (lf 57731273252903)) (node (lf 3440993) (lf 122060556189758) (lf 3440993) (lf 3440993))) (node (node (lf 1351717) (lf 963869284760207412) (lf 1351717) (lf 1351717)) (node (lf 8412634141899923931268) (lf 124809335324742) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7449731119) (lf 999902481436082198) (lf 7449731119) (lf 7449731119)) (lf 918828887084204039)))) (node (node (node (node (lf 1335429) (lf 1089590) (lf 1335429) (lf 1335429)) (node (lf 88859811084653856798556166) (lf 8456405046) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 7047028807) (lf 6124958620587021942796) (lf 7047028807) (lf 7047028807)) (node (lf 974931) (lf 6789149504627947126816) (lf 974931) (lf 974931))) (node (node (lf 13624270987) (lf 11543085084) (lf 13624270987) (lf 13624270987)) (node (lf 6936768500368374268044) (lf 126450683084884) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 53331750412305) (lf 7674701295563557027852) (lf 53331750412305) (lf 53331750412305)) (node (lf 3211529) (lf 999900283352317988) (lf 3211529) (lf 3211529))) (node (node (lf 46731190542357) (lf 98966650126366) (lf 46731190542357) (lf 46731190542357)) (node (lf 103916265447589) (lf 1022435872199081998) (lf 103916265447589) (lf 103916265447589)) (node (lf 190223699632210) (lf 7969840194643703595022) (lf 190223699632210) (lf 190223699632210)) (node (lf 3473723) (lf 990910677089189936) (lf 3473723) (lf 3473723))) (node (node (lf 33537050976269) (lf 11677384750) (lf 33537050976269) (lf 33537050976269)) (node (lf 69823216705567) (lf 1022421580158320678) (lf 69823216705567) (lf 69823216705567)) (node (lf 66527500738633) (lf 999903580813508628) (lf 66527500738633) (lf 66527500738633)) (node (lf 3359091) (lf 122060556337232) (lf 3359091) (lf 3359091)))) (node (node (node (lf 565253) (lf 8456355847) (lf 565253) (lf 565253)) (node (lf 3288670245) (lf 102263037739066) (lf 3288670245) (lf 3288670245)) (node (lf 15638143177) (lf 990873291277369356) (lf 15638143177) (lf 15638143177)) (node (lf 1859795) (lf 7010591498306157215776) (lf 1859795) (lf 1859795))) (node (node (lf 1171471) (lf 102259816349724) (lf 1171471) (lf 1171471)) (node (lf 105015240155303) (lf 14362280022) (lf 105015240155303) (lf 105015240155303)) (node (lf 14698569875) (lf 6493920524759159963662) (lf 14698569875) (lf 14698569875)) (node (lf 3293461) (lf 990888686185218086) (lf 3293461) (lf 3293461))) (node (node (lf 84023517546404981246148614) (lf 86869472346142) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 34638441930775) (lf 1022435872601735188) (lf 34638441930775) (lf 34638441930775)) (node (lf 14967062686) (lf 1044956069359321102) (lf 14967062686) (lf 14967062686)) (node (lf 3342663) (lf 990906279579484216) (lf 3342663) (lf 3342663))) (node (node (lf 10671546511) (lf 11677728814) (lf 10671546511) (lf 10671546511)) (node (lf 1564833) (lf 1022421581366280248) (lf 1564833) (lf 1564833)) (node (lf 614443) (lf 7231844335302459260950) (lf 614443) (lf 614443)) (lf 3408255))) (node (node (node (lf 204807) (lf 1089632) (lf 204807) (lf 204807)) (node (lf 8560118009301034123428) (lf 13690847308) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 12249124496039062568972) (lf 990879888347234316) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 8121147479) (lf 8560145022098342395936) (lf 8121147479) (lf 8121147479))) (node (node (lf 1140973581) (lf 8456405020) (lf 1140973581) (lf 1140973581)) (node (lf 11215841098488869093392) (lf 15301804132) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 135804250415303) (lf 6493974567954688507918) (lf 135804250415303) (lf 135804250415303)) (node (lf 3277089) (lf 990906278371524646) (lf 3277089) (lf 3277089))) (node (node (lf 3825410069) (lf 98967589650476) (lf 3825410069) (lf 3825410069)) (node (lf 12416622761) (lf 124809469149206) (lf 12416622761) (lf 12416622761)) (node (lf 107598678076773038304280612) (lf 8560009907512451268628) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3277145) (lf 990910677894496316) (lf 3277145) (lf 3277145))) (node (node (lf 10625756950164750401552) (lf 837768495193604148) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 8338874188302428700867) (lf 1044959920737026108) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 7315497005) (lf 999895884366217238) (lf 7315497005) (lf 7315497005)) (lf 1105948))) (node (node (node (lf 1646725) (lf 983045) (lf 1646725) (lf 1646725)) (node (lf 33538393350181) (lf 117654187327566) (lf 33538393350181) (lf 33538393350181)) (node (lf 8117504253868195217548) (lf 7674638245168773726220) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 1040507) (lf 8560262115688654241824) (lf 1040507) (lf 1040507))) (node (node (lf 14026940557) (lf 6862963501421172195358) (lf 14026940557) (lf 14026940557)) (node (lf 12148170915) (lf 1022425976460066828) (lf 12148170915) (lf 12148170915)) (node (lf 53332287348809) (lf 990883187016384526) (lf 53332287348809) (lf 53332287348809)) (node (lf 3211569) (lf 990895283926171696) (lf 3211569) (lf 3211569))) (node (node (lf 12550660243) (lf 11543707692) (lf 12550660243) (lf 12550660243)) (node (lf 33539064504365) (lf 138003608764448) (lf 33539064504365) (lf 33539064504365)) (node (lf 135805324288199) (lf 990888684977258516) (lf 135805324288199) (lf 135805324288199)) (node (lf 3539297) (lf 990900782826569796) (lf 3539297) (lf 3539297))) (node (node (lf 88255274378863047984037892) (lf 1026919679543509044) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1630279) (lf 124809335406672) (lf 1630279) (lf 1630279)) (node (lf 1958121) (lf 990899680227917846) (lf 1958121) (lf 1958121)) (lf 11543830572))))))
set_option maxRecDepth 524288 in
private def p28936 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x14c06b40db80a6036a2c8c5530b213f1e0218fc6829701540a5414d80aa05320a8c05502a1053e02a814e81b3014c06c40d380a6034a06ac05301a902e602080b8817b010405e4131808604c20a4c055029104d602181348adb15442b645718aa215c22c7c5530b1d16362a9858c8b17154c2c545898aa61622107c045041d084e0228212842b011410a43f7808e0fda1fac04707e90fee02383fa87f3011c1fc43fd808e0ff21bdc68706f515be2a8856e8ae715442b950b780a642da850c04521411e5602b8794a17f034c04e90bd813e176285dc525032142e62e9827904ee19147d6c4b9097600d23a5cebb1dd60d046ed457b8bda15ea348c67f0be612443488fad0e9542de07c90b2a16b0f7420950b3813e0352858c05300ae0b4a857c6810d062932806c5f5018a3f3c80682b8850f17740fd8286a15b1a0433f8acca157155c2e98213054542a6222849909213996732855b1c31429e6508d9d0332396a852c431086e0f7a851cdaf033232d2850c075004a084a7b5cd271ee2122c7b5509f9caa338c2458e56a13b0084011818ea137153c2f8866b043615ea84cc2ef0551425e177826d05453d4e224851c9e9b066470e4c69808601040228c689b4312d428f4d999b323d4a3a4c79d0e9136662ad8f4c994b368465281991cbd32766cc8e5303323272634cd651c2e0664634509585ce09a41514fcd9f9a1892849c2371755422e037908b015d42462fc858a8ecb1d943de87730a891e1e3ce87868af317b42bc46a18f4e1a84037506fa0de01ba847c4d909c20732361c7b50d850d0e1a187a18f721e84312508d8eb61ae63db86b8a1171aa434f50898dba077a35ac7050ee21ad2843c107027942160b78148a1070b841ad90818e261c0283fc3a3135141de5079077146d1c2e3d7870a8f471ebc3d186248e0f1ee4383507d8db21ac63da86b08ebb1d743d386dca0f70e5451b46a98f6e1aa2803c341200d41e61cc9077873a267a83ac101011941ce3a884c68d4701bc351875ea0e301bc252906f8d421e9c3a6506d80a60b62372c7a70dc9064e0bd808c8323064c0148190a0d70bcc178808ca0d30b9c833c5fb05a9419611f81fca0c7074c2a45061860a0c0c816505f8d060e643bd4fc59f8a1d923acc7af0eb1417639687228f231e743c850138d060e64809505b8d060bec1cb8366a0b31dd42a34fb18d063ec282bd0270bb140662a79018a0ab198c2f68688a0a703dc06a50518bbe02a422e504f9b3a066c72d504d88720232825c6df20931a8c03747138f4e1c4a38bc7710e2d1e662c185b08b831e642e050478bf60b42822c4bd0069410e13985d8a0831ef43b2468f8cfe1a3a81fc0850112079281ec3bf1eed40ee2f9868ea00b0314693477b8cce1a3234cc6990ef5144e037900506b9143e089815089eb143c044851289df13d431a84ee8d1717d433f866707461a2a81cc21b1dad40de33f86630bda1a2a2bec54f0af940d6128824b0ad91e562a9855704591a6e34d87950b8140ce2a8862f1f5e3f44128856c8edb1a643b650318f721d9a817c0a30312114401a502d889e112c01a502b8d121a5634a8766a05300c40c7478f8f1e1f02813c5550aae00d2812c6650d111d163ce8744a04709241218e9aa04317ac7f3501f8cfe1a2a80ec27305a9406e2a885e91fcd1e3e3d7878ea033100c2be50178d22403415a50158a4217043b5879d0f31404e17d8366a023099c17d836e8d1319fc344500f82ce401a37dc79d0df5403637d879d0f85402e11585fd045d402602b822b0bfa3f42803c35b00de401638a86a38f361a8a801c3d908250cde022824b03d2084a196c32d0c5e0cda05ac041052e02d2800c0e703b5043e088810f0c8939fe17e837a9cdb18dc32184ec89af135c26d86449cd739ac736841b1ce539e673c8e7f085239ca73cc42b084e39e2735c41d084e39aa7ffc5810ce13ff62a985850bb13fee0f48211041e19541984ff983d208427fbc331065a195412b85b09fe301647f84ff580ae09a4135822c9fe7395420f8e5e9fd7093412582a09cd33fac73484211cf13fc61ee84109fdf0b141bc8fed83de09ea7f5c429084a39827f4c42d085e11f27f3c68704da1762715c239048e38aa7f2c24506b13f8e0c6818f06f23f8629685d8825b04340b9812c9fbf1a147e980b71fbb09a42f58fdb889a1762272c4e709ca19127ecc059086602327ebc2991fa53f567e980b70bd60a827e9c04101691b8e3db86e29fa3092c7e843c387720f2c1e18ef49fa3015c0f4822e857f0afc02b824d04611ce63da87388d2f07ec1c286969f9f19fc33383a50d213f363d187af0e393f1e085813286d719fc1cf8fc706d51a5e1f2864f015215342b087850d2e1bdc3a182890b7e117a7e5c181030a00d238cc7bd0e313f2633f82fb0cce0dbc7e3cfb90d153f163de87728d2b1a543df445d8932111422e4fc38932152238dc67f0e361c8434a86990f7e1db434485b70a410a262ef82889f6b153432885dd1f693f0617e83349f7f126427d85448ad715442b5436b8cfe0e7c1c1826506d53ef63dd87729f770fc401a4fb98f7e3ede3dc871a851302a41444fb583f615827d9c4990a891e5e33f85f504c61a2c2e087bf0f721e5a7d8c2fb06d93ebe181822e8a3b1a04258851c8f771ef43dd4fad8d321f127d5c0a90345) (ReplayFast.packedGroup 6 0x2b27f9cff309e9466e04084aaa333395c2368e5a9fe7466c72984cf02de36f40ba8d55020e05ec71f806b00da105c7f98e57083610a472a8e5f07b2400c1fc85830ab2159c7108e170682079c187813f04021ba43654ff38c2246647f9519f80e601ec043826904ea083c180803481970244065519d8102145a8cdc4211cae10943088e5ea333136472e51978ac60fe28cac09301e6035230ec61d0c42464e80f8fb906cd464604b918f81fe02da8c6c2530425462e12a8210a313079c10082210ab215d42d8504d808e413259cc03b007e2ce28c3c4b709e1461635287a8a307038c0708e34a30303bc0728cdea2ff00ec01f803d1acd45f62138c028e631a7c2d1c7310b4545ee71c8f1f0a863c6a8bccfad09e115e633190370f1e15e28bbc6370c8613c28bac1e703f945ce14a8210a2e32d241888b96a2df0fe423e516d8d1e3ef42a4516b84361e9a8b4c1750269459e04281e4a2cb13ec09084af098d458e07d80bca2c303d406c515f8d721b128aec095031d456e07980bca2b317d480f51578a4a14ca8aac2432091449e2579126a2a7176c89b51518d5a1af222fc44708bd4536824914ca29f196c346514d8ebe142a8a5c2f706911ef62fa87bc8ca307ec328855ea2930e943bd514785ee1e8a8a2c3a70d19450e1d385f50d1d45061c590faa27f09a4152513d84d20b5289dc2690bb144e6258851ea26f0f942b05135841a0cd2866c655219944ce3378644a263179c897c6550ad544b62dd8522a257164c84d5129812600d288fc3ab223d3f3e2f98fcea24f04e427e84d4a24b05a40a45123841a15b2890c66f0b15447e13990eca23b1dc433c504ba096076a88dc08b010e146288cc0c50bee42a288bc5d70549445617d8368a22705bc0a7511181f61202887c24f04614436041808703c9415e0c5818906f2415a885c2fd066144261e382d0a20f38340d38d3a85370a6c2ec510582d60522881c20d0bd215ca880c6990a8d43fe0408518a1fb3ef42a350fb84da0dea87cc2fd0c8941be2148249094741bc25150f78be6112434490f58f7e40c429050f384da43b2878c0971fa543be10182a0a1db0e2473f50d5875643522dbc7bb0a4616dc34450eb80560c1a874c59307fe16223b6c76d0a3d439e0f6820ea1cb0f6420850e384a208aa870c3e70e5601ba39ac7350f51437e2f383f30ad543761a6832ea1170f9484550db822605b40a450d982f6146286bc2d505ae09c411750d584e60dea869c09b01b5434634f870505c1433e2ca900d8bb64032845d08b0a394336106832e9f8b074c7e250cb827e43263618692a18f026c06a50c5822606327d5c1d31f553f1628f8fc50a8d430e2ae84c50eae1e2285fc5030a8942ae08081e4a133136428b50978892148a175c2ed05d60232845c4c50eaa1da2843c1130291419632585030ce940ce34f870505c5405e27784ed09760522808c4b70a5d40361f2855c9ff7140433a4fe384ce0dba7efc0f701b13f5627e86748a3b111c28e4fc983923f8a6d0c03921151ef633f90168f73014c85f47b78aa242aa3dac0451ff51ebe0208fde8f5b01047ea47a7874240323d2c3991f9115ee2a7857a8f3f013484345798a9e15e23cec5e521311e6e2f290968f2719fc6d0478b807a41923c2c05720651e0e1ca90108ef719fc3bd455d8a9a1572091c03b024507fe01e81fe840300f410041fd807a07f21f4c03f07d10f9e01f83e687d700fc1f540ab807202aa056c039015902be01c80ae827f013409f413d809a04f20a0c04d028104ee026813a824f00ec09340c78096031a065c04b0195032602580c8819b012c066421f809e087a110c04f04410876027821c825300ec09443ed807e0fb2111c04f0445049601d8124880f0144203440980a21022202c0510809102e028840a8d1b19fc34646d18f721b423a9c7b90ea51df63dc87828d4b1ef435247358f7a1e2a399c79b0e691bbe3cd86ee8dcf1e6c37346ad8f361ab2381c79b0e0500663d380188e5b1e9c39946ed8f4e1bb2363c7a70d8d1aee3d386ba8dab1cb436a47578efa1d5a3a3c77d0e8d1b5e3be86d68b831e742e047718f5e1eb2384c7af0e111d563d787548e6f1ebc3c2472b8e561cda3b1c72b0ec51d3e395874e8e7f1cac39f47318ee21e4a394c7710e511c163b887048de31dc437846e98ee21ba2393c7b70e611c963db87248dd71ed439346a78f6a1baa312c7a50c491a963cf862480df1a9c037469f8d4a01ba34ec69f00dd1a4e34e806e80331a4c00c47c787ca176c327845f014a0a9c0fb85608e471c8c39687c7203d1d9e3df87b90ece148a81dc67f20750d9e341836686df1a0c1b743698d060da21b6c68306d9148634085208a3f1a0428f45238d02148a2afc54d0abd15862a685608d2f177c34b50b580b242d2859c053216542962aa90a4a10b0154842505380a6414a848c553212141a61349068a013092c804500b80ae402a05ac0fd016940d62a89034a0070164801450f80aa143a860c5f3204939fe3438e7e9ff3092c7fc4fef81423fba096c043025908ae02b822a845b015c116422f80ae08ba119c0570465105602c841488270164209441180b21042118c0570461084602282109f5f015c7d7452f8d0a14ba05dc041017502de02080b683eb155c0fa43df8aaa0f7a099c043026504be021812e81af)) (q (ReplayFast.packedGroup 6 0x4a28d4c04d02aa1a4c36191a9027d4bce21d92f189b21042977c47707e9438602883d721c14bb618c8212813309742d84097812e02642ec52eb89ba444a974c43b02de137428852e78ace0fda8dbc439236d48a61259228a55b00ec95652e58076058421392ac880f0f5c2bb8406a5c7071406c52e181e63f4a96fc04101f6023296ec7270e754b6e20b80850e5e473422a80b6a5b3134409e529184764a4296bc4330b0642d23aec75d0a1115962b28336a5ab05bc26e814aa5a71a7c38b8358a5a3013c20f85770d3e4b3e3788220a59b090419f8358a59700b406b52c982ea04ba100c23703ce08028afd15f024948be076922ea58f12ac962c5e30909439621690e4a58700fc2119048a58311b41fa52b98ba615442ab8b55016e020c07e8213054142862688b628efb1df43c650078ba64aac2a88b55214202c48134bed8136409a5aac5d325712bee5f68afb177e2e7c5aa82490072039c0b19006a57f2ccc5c38bbd06222cc295ec0e116394aee3dd868ca5730a9c8c682a4a56f055495ac10702754a4619e8358a1274a448498b96a56700540fe52b1862245d2957c16502ba2cfa956d0490d7a0492955c04500820a9a950c5d30c8215442ab862b054a0a8491d92a0a5534124339871506b946362a8855723194a9e0ba8518a54b04bc19852a381e2038c58e52a18662084a94fc5510aaa2a5294ec171234d4a6e0b4810b025d4a661a089d296674a64599830b16594a66186830f17114a5e5ce830d165d4a56043820902692f5e5e9854317ad4a4e23880b6a523090c11e8b82a51f039c0778b00a35f1a8434e86ab11931ae48d748c7919216544634a9588ee0fea548ca9115292cde01d803f166d4a0e9418af903322cca941c19b25054a360108071016d4a2e191926ea513300c2a18c0ea50f024c06b52859fd608ba941c19d15d54a069408bbb04722eaa940c247047a2e6293fcb7d24fb30042a18c0ca4f72cfc2a18b3ca4f305ec93bc4310a312ca659d84d11651299e0b8813494cb29a4533859514c949d60868132a4e704d4039923aa4e31ac4063526f8aa2155c920526d978e19cc603526b805202da5b8c55b16e149a60ab813ca4cf1ccc3644b5780a201345ab4a9381da40ca46cc0290261235e46c859511ad2a462a885531526165454852658c6618fc2a98555082613ca931c43f0b6149862a98557045d497e5bc925d97fe150c603525b8b7e148a92cc5510aae095c10950c38bb60f9486152578aa215541fc5255855e0b7a929c46d086a0fda928c341169548ee021923aa49f2e5c5a4830f179949363df8fb706d1492e5828199168549265bc8b05033245a45a1522f8d4248ba923c33705a1491607f84aaa48706140c09026a4830954109523f96d62d941878b2aa47b2fe460684d116bd48ee0868095204d448e32a91228f3310cc3cc46a38d46142291cc69f0e2e3f9291bc5e90ad546b60b791ac8f3309443cc48698ce6156c434523587b20fe2919c587045d48c636d86b9024548be36e81dca45b093c117522b821605a40a6522983d2083a913c0fd1fa5488e91182b1244b0acc75d5223a4460ab468281c71e01488e76981c719ed4886181827706f5487e2c890e30b1148762b982570ad5486e0c38148a433179c1f88572a42f17ac15351118202444290ac5e3094e0fbc24052138c2e0f4a908c5030cb647ac2a350458bae09dc822852ea23b44743e051eda3da1ea2907c44d0a5d48360e4853ea41700bc115413982723712904c20323e942263509088a40f1aac05552058d521bfa383c7070f55480e80f85b906cd130638487710f460c542608678a40319bc2c451ff8ce613128fec7870ed51d1e3a38788a3f7196c34451f985420a9c17680b6a1bb1f0c3e087870ee2157c33b81f721b947de31b832ea3eb0bf47e0832f02e604ba8f9c20d0bd20a828f8c7bb203d47be15482a5040609bc01a51ed8f761a228f5cfbd0d11448e2f49122932b0e644ca51e9805e00a40a19178822f0c3c0fe4115822e045432251e784e208a42fe82d0a3cb130c243c107024d11fe24385c708fd11ee23d846b0bb1478e091835923c31c5c35f51df82e204ba8eec3450aee0882379c577043e102c39f86f281a71b0c353813b043a069415580d2a3b700e40758692a3b315fc26f8414a3a7039c01c804d020e1a7435c91d2a3af17242eb8482a3ab05dc07a904ca3a7066409241f983f20faa8e8c6550ae51abe21986aea39f1cfc36651cd89860f5c1f34e0580a2013470242df8d3e1c1416f51cb8276005410e51c98b861734241513b8bd644ea8e3c1790a2d47160899084a387107c35051c18b8e175c15051bf86be0f4a239c46508e617628dec161020e134409f51bb823202541b98194a3730c041b151b78ace0fe28dac031082146ce0838124a36307b4109432b84ae00bc087832b1fe715941094e59849608aa72ace551cb23fcc20b85188d5f160c209406b80d6019c03681fd0dd21afc35791af8246003c055515180d6019c008801522a146b6270814ca357020c2d851a9899e14428d3c10d025d45460559151024939562118e53084e395c72d846d0856397c2118e53083a39541ec841723320fda8d2c095016d468e050818ea33316942094ff39fe639642118e53083a39541ec841707ea3fcc72c84231ca6109c8cc51a1a2a2) (ReplayFast.packedGroup 6 0xf5c96d869324ce1ce41098301064a3fdc2ba91cf08114b6e09b8023003a00bc06e808d02f605e4775874b1c5e0cfc11580e1261d499e21f802f0a3204dc0bd874b0b4a08ba922c4190eba3bda195cd7702aa00ec1958efd0eba3bdc27a83d7087e0134036810500460074267813f23721b1436485750e4e412406e808d02f238bc2d880e701de156463d8efb07d2115492251cf899e13d28dcc13f239e1022192c301087e00a4011801d005e4ce419285b11f5a44ca3aec031236d0cae017803106560d3e8db8ef6865746f436286b902aa499c8f285590612084a087c155009a01b4014843d08723bec77b91db25b631ea036c02f046a01b40898ddb021e3bac12082491d1a3c0c3ae8433087e10e477c8efd1dee0cac6bb91b906120d3c109855924cd0cae0878eeb04923c0c1208e8d04763aec11a802f175e2ec4195475d821e3bac1248f0304823a3411d8ebb046a00bc5d78bb10eba0cae97f832a8ebb043c775823b1d7608d4017875d045d499e26183d7237a499c1f5475d821e3bac1208e8d04923c0c11d8ebb005e08d43ae85811fe62ebc5d893458232046c32252fd82f24b7a3aec031021e3bac1208e8d04923c0c8db8ef71aee08ec75d81131bb60c2418083311fee189c31685831df246e477e84f5269a13da10cc28f08f602da088c5670b61043e0898ddb00622ebc5d8875d1df2043c1848301043204446bb92fd066a46dc77b91b91dfa4ce426b8f00a3730f5c03680692372479426185590d7a1ccc1f552fd822235dc10c810f06121d7477c81131bb600c432a93411dee46e477e817b064f10fc28c41118432043c1808235005e2ebc5d88111064e4bf432293439d764bfe2c0822ea3731344036806923ca130c35b86bd0d821ce43998763268a142210cc235005e3c0c1218e8d043208442f281131bb61d7477c810f061200bc8dc8f0304863a3411a823d1d7608ac80583231aee08bc3378219042213d477e8269054a0ee4717930b0226376c034810500622ebc5d892d90d8a3bfc35c847b23ca0fec77b43b9877244f496ec1b3232948c68ca913ca3430664464c1df11921b6a10cc02f0eba46e4313821907e717842b542199e06090c746810f041a0c8c6bb8309020a00a410c8085086a10dc1f98efb1dfa02e463d932b00d201942a181992462077a10cc02f0eba46e411a8f03047a3aec11782431d1a043c10682190cde15d41918d7706123be40898ddb00da01a40328105006214541fa8efd08aa0f3c71791a118f648ce23b8efea343134496e81990812048c00991a0843300bc3ae82351e0608f475d822f0aea043c08982431d1a0c8c6bb83091df2376c036806900ca04140188089010205ec0bb83f51dfa38bc22a84d1043231ec0cc81230d6e1af439c86ad25fe102210cc0291fa5043e11a802f00622ebc5d89233021e3c0c121823d1d1a3aec1078213267a08ac80585e904d20d8c15285d9011211a41fa410fa4661d7477c81131bb601b411a802f00621cec77e84d1021e15642d2822f1d7608dc74691b71dee0f5c9a18d7709860fac39787390d86102410c91bca68705cc1b1532f834a4c9499652dd8e7e1b3496c81a903f30eec77a410f8226376c11a802f00622ebc5d882131d1a08dc75d822f0aea16040878d7703f24d0a39dc17b06c507e61eb806d09a2102439d86b90e4e07e2919c75d1df2044c6ed806d046a00bc31391b906c605ec0b98efd1aee13447f98e8d046e3aec11785750cae15642b18ef707ae130c20492dd07d546e611a8f03047a3aec117900b0b11467e2c1822e8ebb4d2c8cf8d770eba4caa8cfc235005e2ebc5d88173021e0d8c97e92331d751d769a593491dfa08d40148023003a00bc0188baf17624d547d6932f0eba3aec117822b0b0619bc7818645048646e41808e8d041e084c99e919f0bd20fd415284691ff91d769a48efd26aa133c0898ddb00da01a40328031047a08dc7818e8d236e3bdc261875d0a86184477d475d8eba0772997c2350866103499753558226376c0348065046a00c49a881dd0db61ae48da8089085a0d8c77b830923c94d462a18efb085e10429a5d349046a4d2c1b1808926a246d29a9c22b1d754d46316862702264d34278534fa18e34129a6d1571dfd07760ef81dd03324c2c63d534b8c5a189c5d78bb106321954746823704863aec3cc8f02a69305ec2188515268f1364780534580da08d41eb840508120f9c2ba84990b6210f477d41f980da01a48f284c303f14d0e77b934188720fe299fc43308294cf6107923704254cee23b80b6a67305ec99bc43f0a294cd6011801d086a41d2999c0fb016d4c3e9878d04a66303ec7e9532f9e0608f4993532d81aa3412995c3cf1c5d4ca622a8459016e31ea993c22f1d754c960d393238226376a990c4c3263f0fd477b531d87b210b41fa531b88de12aa98cc673262f0f3c775531588361012989c159049204ec1ad92b58e2e1b2a8afc15522be4ad2988c1b1029d4c3e1658ef4a61b071c8ca530b834a069c8ca8d04a613044c0a65307812603cc05b5305a32a0ec4943530384ae3f62980c43b0a2d4bfe00980aca5fb08ec11b8eeb06463a3297dc0950f594be608692c8a38701448e152f7803a008c04652f583da0c1a00dc01b00420232975c10f025d0c6619283190c8947860e192ea91931aa44644129a3c2))) (q (q (ReplayFast.packedGroup 6 0x8c00e8179021e3bec21481131bb601340a18ef91e0206dc10092df011a31ec06e80f523b63414358848b012203240d683bf1de908060bc916682873c0421881792131047e22a83f4821f10ec8cc40c19aee057c775815d2655004e6bb8023002603040ae81611c5e0c9477e40c18026043c0608e8d1aee047c77e843f0a32008c1928e2f087e499c01d806d020a00bc0b7817b1bb63bac18781230d6e1af435f86b10d861a9c37387171fee4b3477c8ef50286080496d822b20920aac1658d05264a0334200879e8403041409186b70d8638bc985813a82873aec3a59188823f004c933810f1aee01b4082801d0062047c09286b70d7a1a9c3998143040211549198ef708464b0c8e683ed07ce3be42ac801708663f643cc85b11d7615d410f822105560cac71780e1250e3412195c16b02ee1d2a100cd77021e499c0098031023e49ac0a1c06d020a037407f92e51df5047e2618ef71dfe10e497740139aee043c9338c7b023e004c1958efd02c210f408281250c4e01b4018840502860804956841d0553104477c4201a5ee3bf40b080e701be38bc682816b04020aa477c443d80da041420b843d0e5e4ab20a1c4cf18f6047c08781051aee004c1958efd02c2049435b86c30c5a189c20292f70286376c09e813f09e6069401790c7233e34143a5932502ee38ba202c10502c2049435e926700da00c406e92e525863bec77b856309520fda195d26700da0414011801d006210fc8cb8ef70226376c0aa832b011a145c06e92ad08324d1c77c432b82aa01b40bc8ff71c5e3be420c91d2802735dc5d78bb1002605540b0815f1bb63bf477592f10229004e63d811f021e35dc0828023003a00c4092801301ba039c07580df1c5e3bec682843d2332023477e816b05523be40ee82008553376c35b86c3020a00a496c81a501a908060148023003a00c420880d5037a47a2009cc7b023e043c0828d7724ce0304746806d00624ab420b801308aa0804211931e840335dc0608e8d021e31ec08f801308aa499c082806d255a105c0188efd263e00c420c8421248a3be2009d267020a01b49568417024a1afc38b86bd0d5a00a4011801d00622ebc5d880ad002602446828113023604646ed864504023bf48ec8ef908363bec07c808d02f63bac18792cd1dea071406a4201820a01b49568417024a00ec01884051df207762bf8412823f499c08780c11d1a35dc01d806d020a008c018811f1dfa05842618ef71dfe10e41fa845508da3bec075842720921a7435086bd0d521d3409180ad061e02447758d0523aa38bc2a184a4823f043c0608e8d1aee3bfc21f811f1bb605bc28a411f82aa10fc01d810513c638bc073811f02460c3c86c8eea823f013421f806d00621af48248ff71df2106420d8ef725823bea087c0c11d1a35dc0ee811f02420aa41958c7b1dfe044c08d81191bb6043c1008efd13c705e428c4201821e013401d806d005e00c45d78bb109864c8477b846d07f23bec2ac856301d6109c322869d0dc608049a1432b8052008c07d80b7064a3bf426192331ded0c9621f92fc8553047c01d806d020a00a40188e2f033231ec77f811313c2376c026810f261607f477e92ef1dee0aa477d842120921b248e79268855303fc23891910f5907f6261932108ee3bda0eecd77007601b408280290656044c6ed815503fa38bc0cc8c7b1dfe4c2c1548efd064a3be44f081dd084e108c77d8ef708da463a0eec155009a00ec03681050062412436f86c924d2133c9a881dc93c3037407791a508e23bea192c04d083a134496c86c90d9a41243b181d90a110aa6717930b02aa013401d806d020a00a401892ef1dee3fdc77c8419055202dc04080dd20921b2428b84cf24d10aa620c845508e243840778efa83fb35dc19581131bb6030474681fd25ee0c940808efb01ba0554026803b00da041421390490d7a049c187931683fb35dc060832b0226376c9798c7b1dfe05540268e8d007601b4082802f02f205dc77e8eeb065a0c3c09386bd0dce0aa40fe9175002e3aec202919f1df1101620e8404855301b405380a920924b0c2138ef71df611b44f0850713c50a7e14f85c905514bce0aa8e8d00da04140148023005e4b7c07d8fd302ee1eb413e8eeb04d20c3c09386bd0dce45d49a9432ba646043e21f8efd02c210e477b84331df20f5c21e8efb082e0214082802909a2043c39c86c3262a4b64245832a8183030499152f189c64ce2933c02f00a2013c77c919f1d75145628a84dd1e011d7626183258a323bf2060c031064a3be43ae8ef70182108c2108efd248b3bec9798f00a33305e408092f681830c9477c80c11fef10cc18cc03125e23c02060c3251df23bf418c80c0869f02041b14319886600c48cc40c1864a3be43ae8ef7086635dc0aa804d026e00ec0368105005e084c184830123ca1adc35e86c30d4e412406e83191fee15d42c18ebb0e9604ec11181a501824d3a18cc02f042610cc0188baf176216c42bf831909761042192cd77006249141928efd01860d3a397c0eb1df5030e2688155009a00ec0368105005200bc1eb84c3080a479418482130ab20fac39787270e721b0c061869c880b1344026806d020a00a435b86bd0e721b0c82480c3880a4b6406e80c3065706949964325a48a0cac6bb8155009a00ec036802f175e2ec421f875d1dee) (ReplayFast.packedGroup 6 0x32c717804d0026021c041821f0d9200ec036811f20923bdc009808b006210a420d8f031df2104c2d3934081970134009808300da00a40188157023604640868d770076049477d80ef01964124364932f0f3d04960868d7702ae04140148137040249a436286b9024a088c10c8ef68447004c043808b0eb90866009808b00620ee41fa41fd83ce08720ddc473016d047e01f84212091004e0868012821f10c404640cb882e10a420d8f031df22ebc5d88421084e3bdc77e919723b21912064c2191e01004e08980128187014484440c183760792009c0131e06032477e842b018235dc03681050062376c02680c301963bdc26192ad021e133c2688f011df2104421782231df5043e09286c10ec61adc361842b058a1e7c284867303aa4cac77540cb8186376c02680131e06032477e842b018235dc01d806d020a043c0658e2f03fa049408f86b71df61b0c09b879e83fb10ac19281fd06550c96026803b00da10d477d80ef064907f677f842b007601b4018932103fa11542368c7b1df6039c2a191c30e9a1292195ceff0856013401d806d00623be4216931d03fa11b463d8efb01ce0c962a19088821f00c426784d11df210b420840cb8052032c63d80fb0649032e0878ef9085a030c6ed804d00263c0c0648efd085603046bb803b00da0414018832b1dd605dc97b80dd01ea1a749568d050d52032a195cef9085a10ac01d806d020a00c433982c526420fe42ac832b1df60ee62368efe865701340758730858b0494846850a821f030c6ed804d00263c0c0648efd085603046bb806d020a00a4018810f058a46f436286c30d72049477f933b18f6476c77d843508da4c82162cd7700263c0c06080c91dfa376c02680c3021e10ac01d806d005e0cac1628c7b077234141f38efb09160394205873f00dd0f9e01483188773376c1f38d7700263c0c06080c91dfa376c02680c3021e00a4017900b04560b2c77a833f1dd60ee47e942c5805e004c78180c31bb6032477e80c11aee0fb411582c501d6037c77d8d05266a0b2c0bb8ef5067e3baa162c04d021e10ac01d806d0052470c34986ab0d861e7c77f81a5058a4cb21f6cddb07cf3aec3a5834507850cae2ba8577264d0b1604880ad1e0211540a1c5250a61043e215803b00da0414018808501ba03ec07a91c3255a31ec68286ab01974c8404884550159030e6ed804d00263c0c0648efd085603046bb803b00da00bc0878ef909a2050c71780c31dee0b1406e80fb01ea04048e1869318f6341477d86b30e72122c065840b055615dc9a940c381923bf426880131e0610ac0608d7709860f5c0618e8d0ab60fac393875b2632142a162c0131e06032477e842b018235dc0368031058a3bec99a843502ee3bac3398eff08da4c841fb850b0ab2168c3b0431988de02da162c0131e06032477e80c11aee00a418c82c518f60c9699d8efe858b004c78180c91dfa05dc77586730112013421580c11aee00ec0368105005e00c45d78bb101d6476c8248eff0d861d7c09f850b06560cfc990900b04563bd42338475058a176218cc04d085601b40148eff267631ec8ed86c3043f1e7c0d281e482873c0c77e842b00520664100814318f63bfc22080852675043e6ed8029021e0214217842d1df63bdc9948f01043e088e07782191c5d087e0648efd1aee130c02680131e0610ac060803b00da00bc824869d0d7a1c9c8f283ed061215642ad82131d19047e077811e843303ac0728c7b1a0a06f48ca410f9bb601340098f0301923bf421580c11aee46d426781431c5e043c7804143807601b401480310332080463d8eff1df627840fe811f8a861a8a087d1b5099e376c02680131e06032477e842b018235dc01d806d020a008c00e810f027a1b2c36486cd0e2e41243b180dd011a05dc77586730a1604841ae410f9dfe06946ed8119217643541df8ef5035a458468240c981923be4218831881934c8c0148d77019238bc0878efb040210ec06080131e0601b40828023003a00bc5d78bb1026e047c06e80e725b603840468c7b027634140bd86cb0d8a3bac37886b902460c241878e8d041e0a3c94382ab04320b340a14219887611cc255411f819238bc0878efb026e00a46bb8201023d04de0d281368403066463d8eff03f303fc949413780524c9468280f901a9043e09b810e82873aec2bb8222826f06940098f031aee00ec060806d019238bc07791c30d6600bc78081c70392341477a848b019a0aac1159222823f014403680131e06107c0608d77007603248258e2e821f014403680131e06107c0608d770076032471780ef20921af48e186ab0062043c044808102f63bac09b8ef70286047c0fc41438332050a0fcc0c91c5e03bc0608d77020a00bc018812306120c3c746820f04fa02bc0a1cc7b25de3bfa09bcd77007601440098f03083e01b406080ef0d3a1c9c0148136821f35dc01d805100263c0c20f806d0182032471780ef0d3a1c9c014810f25ee10dc77b813787ae4ca41f4805100da004c781841f018235dc01d80ef20921af43498739020a00a40178baf176215642ad8e8d042608441848123033231ec77f919504323414245900b080e3aea087c08526463c040098f03083e04640648e2f01de35dc01d806d020a00bc77f90bb21aa08ac8d481371d761d2c1a281f8819303040098f0300da)) (q (ReplayFast.packedGroup 6 0x26c62f989b0a62b17ec82151738bf645ca987c4370a3112e627884ef0972104a985c18b0312409a8a3c9fb228e289a982c3750bb14c062d28618a5ff34946fd81a71cb54326864813ca54314c49505185a3c6487a3b2c65f230a3f5228ec4990eca147297ec047008a15ca845c4b121154bce0388034a5cb113424151ffa01a0f948ff52a5842e42428e8cfd525ca131289ac20d23a24a9489a52f18b26186205dc097017546ae8d58618a5df4c742b552ed8a1a19121f4c55b07d14b9e21486a0a5cb164c1f0856a8bef17dc2e052e180ae01642c852df8bae0a8a10ec21d0dde1b2296dc08b0459130633082f709814b660f4822c899700ec01f84caa527048494952d188a61144286803504060cba2aec5dd0ab91d1e2fc85a688bf1d1c22f4625898a1d5c31252cd8aea18623dac7b506594b0625b86449fab192c7ea51e58c964792938c64b24e14ae604a8194a56300a409752a587c204742654fd58cbe3f52950d34503291ca68ce8fca8d971ca43655293a4ea3622943c26923ab47548e989e1054149c62a7865d2379499e34187690ede1e8c82e85bd06dd130632584c0a48b27cc891843907e9065e0188196a26b195489a52358cc228da7edc5e31fb5451e3309146a4674c742b752238cde424290ecd93192e066472645df8bbe170290bc19f1c9937b66fb81a71a451d6e722875b1bd94856630819f1ab947e60b991a69f7719547dd447992a224a410d891688d311a423c85d89887066c0ce8c42a3ef025c05b4c378336067461b42a7a3f2025415351cd8b86173423e4fbb8bce15ac7dd856ca36b46d48e683f4a05300b481451e987b60fd28f2c65f09fa19e28f1c059081e00d28eec0ff0649465e8cb852ea3b7028c04a8482a3b33d0c6c484c31e6d47561529307059d474e15293072279473e02a80530399414e2a885d9089a114c228905307ea48a42b9505385a2414c16c51cda36a022c21c820f0ad946f634084b10f413eee1038fbaa36b15cc90e820ea3173c7c6bf84c31e1d1d9e81284b50ecd1c3617e870d021a3f048c583308e1b0bf48fa8211010e095495242b584360d1c15a86fb0e1946ce31391f6a1df09ac8774a1f943e0e5c4a1414b8216052a8d4c44d0bc6415a4b6c8db14d202a44b6519f88a600d28cec4bd08a214ba8ccc44d2041465e31f85d8a3233edc1b751898bca460e13682a0a303165484d51758bf609a417385e505a20cdc150517384d217942ec41af8bea03140d7901ea2cf00ac017818ea2bf00ac13591f8a2a3025405d43c385f20f0a89fc3510cc219da82bc68720ad438620c90e0a25f08f4968504584f24112893c5c5254144960af91e28de7107c37950b98d0e42e23aec6670eb91d2e32a874aa20702048d3435b82ce0d6a356c42b0d5943e60ab92cca00f17ac80350df8b8a4ae285ec10b224918762da861c8cdb19b4893508b8c9e422a3dbc5c50f6d1ed612587b486cf0bec1b3445b80aa116a846c1b703c941d611b92b0a06b10748e641178482045a088c25702211af612b86bc9fe7095c7f9501382f24c02804c0f32609400e12a92ec9ff3097439d4ff788724b9a7c9c44b24292d562e28b549e07094c8b94efb81ca460a77cc0f1230115ee331857a8f3f05543cf47838d061e0a77bc0e305c249c437e4ebb81264b8272cc42d2469360e0799286976310dc92b49f38caa440a4f1c42f216927860f490088ec310b4801475f808a3fe23aec3990e46404a1b3c26507320d9a3adc1a71a311436180850c8e9b06646c1474b841a440c23b92168e730b9c89f47338b5a437a290c5210e5f1a5480f4259818a17dc1d3901f0f861bec3a482b90b7e124a0c9c25903251c9e129820e826f0fd409b83f88de303fc05e411188720442373c1bf218d0d6e339835a8b1f19bc2c746d7841e44bc10846cd84ea0b3485e458184a216042d846c181f21afe0e390c68d7b159c10946ad84921a9e0b386a08b4f179430c40fd81fa0c92035d15100d5168e07f8471234915fe1d782ce8aeb170c2e782a08ac71c0c36f455981f2035a298c0a30142176218cc0ff0631145681a822e8a1b0bfc01a45098066084223ac1e91cb1119e0c4803488b705ac83a44418d0e43e221ec44508b5102e30f84c4880b10bc20942d7810a4672167c2d70b9e0b3a154c2a908f906be20281ae880f03d486344058dae1f12200c2e920cd0fb6313863706610f9e016803103190f0e1c0836887730f4430c432b81f60c9604a8fd2858b34ec7cd848b1f250aa62f58fd308fd088e2fc8588844317e430c421f8a72404210cc10722bd04fe0aa91b2824b41243af850c819717842b6406d8ce60c3c4f94013a64601b4009808b099e021c06585171df9032e03684cf0026022c01884d105510326048813e80db032c71780c900da3baa064c2191dfa056c0658e2f00260414064813d034a4432064c2191dfa056c06481250d9a1d8c36286b90026041410f8127061e3a3412b8f03085619cc285421f8026022c01884c326420ee477b4219a236004a100c087010607fe0d981e4827f037c056406d8786004c1278ebb04aa3a340f3825d1e06022c0368031068a04fc36586f1044247742ba84131df104fe08281ff027d032677d80c903ff055409241378bce15b2064c0c9024b04346bb411f851e176200bc01703fd03260658e2f0192) (ReplayFast.packedGroup 6 0x2b645f284ad0cc2061c4df93610f821d643b883fd06a2479455c44ada44217842a8868704e60ba498a90d523a61dac228862f23690d0e56c8be5223e0e2432a818923ea11d40c3850f1cfe173c0c585510cc2192c33f86970a6e1abc33889bf08820e8c9b084ad156e37ec76b83430f7d1abe2f085a524b51a5e2f0865525fa1a5c2d2858d00b23eea260c5e117ca13043578ad90e660df445288910bf2169433790910b1211d491948a586fa17842a88687089a22442fc93049123198432589bf07464d843e089fb06a20bdc452473397ca062c39988910bc209b417782a1054a082c05b808101f60d8c1e9473397ca11340c59221096e17840c4889104da450480d92ab0c5e18dc2fc85ff0e6615ac1f88761006a0154039851909e522464fd88eb12e604841c292388d5f2b645f283890caa0bf40c492210d0e154489982330316198434b8537137e0e8c76b821b15a51a5e32a92fd137e4d843e1879110c62b4c8958fba898317842a88687223e09cc17485fb05a20b5498a8451030e279c85990b707160214040861920a6146435786270a5a405a1b9cac506e6130456c86970cfe198432589bf07464d8455a87c1157212bc8a3469797ca0e2487992210e1a18b40c38e7f0bae13d434b8525137e0e8c7ba84fd15711a5e2a0852e89830dcc5f2911f05d21dac2608697071645d2260cbe505d21dac88f84c1078a14dc4fd88eb06a24a4a3b5c5e3089a4c2a260c67f17ca09cc2fd911f0cc21a1c86a927505ea19047ed853713f623ac0908ab916821daa1fec9f10cda24721b9cad917ca130429b889107120f141b989bf07463ebc7994373898222441e383c517ca061c25b82730bf60b4416a83730b8e42cc85b80850106020430c85190b6216042c1852d09d90dce5f282730bf60b5444883890cae14dc0c384b70d0e14bc985837324ea431c2e2808509ae0ff48ec8faf86a227ea448cbe50a6e061c33089e7112226c45f2818b244243cc73f85cf03121c3431386890f861e1c42f9185159e29c48678ad293cf062c910818704e6435417485fb21620b4416a81890c6e431c041807901023ebc90d9350898319fc3308be50bc611344f3837d07120f1c98589bf26c21f0456789fb0a9a0d44260530b8d0e09cc2fd90b105a24c542ab8553045e01f498549e7889a178c3308be50c964d8c9b289bf07464d843e187c10f221c2c3b88acf13f646041a882f7227e2b4c1a385930cde4a92448d27511d626fc1d18f4f1b3a04840cd8891035e279a9aec5f926b94d9634390d50c824c529b1cbe503164884330911f21e639fc2e781890e1a189c4df93610f861e4442f9185159e46045695361874645629afc2ef23114d763379184a3a313f432591d0a25b0b94896461d870218729abc2ff081e3f2a899c4b7226518761a8839905f6196c34192030c3a13029a9c361025d0d9e1c18366a5df099c3d2c5f50f494a1e172928691d30e6417d93530d192296384870b062a0d1c09088e9043622925f1c2650eb91a5e34b8974956b13d42a68be309fa2ad292dd2ef0b1947560a281e1262d42be017818c97cb2f945278a2707322b6281bc5fb24b52f9652790af144e2f9417d8ad915a6153c2f690370f861efc3c38fb726ba29c48678acf150a1e943c183690bc24d5c13089bf06fa25cc17491d4a6bb2b4c81b87bf1f6e17b417d85e30f4a1e0c1b4826104ca26fc1be897305d217ec168935b9fa20a825f2ca2715b2198451382fb26aa29c429b8be5150a17cc80f87c30f7e4d5c7db89730bca0bbc3c18369137e0df494353598d0a4d642ec53558bf2154c3428fdb04c21e942f98a8489ab0b3c12890d6867713f4257866121821f043ac877126aa0cec26a516b84c645aa0a6c16d02994d563259354a6b309843d2525b9fa20b42896c26923e52ade27a854f17c613f455b50afa15e192c2998be5225a2b142588a270cc21e8c38e8769149e496c1b7512d944e0bec52745b5a0be44b43e085b50f450cee19d91e4a6af1a0c13285df888a177a9aac4af09fa2f8c3d150cf8c96433a9a9cfb906dd474e2fd8fdd23a53f3629185bf0b763f341b753519f5a478c27983270b1140963c9869520494d3e2988194a25b1a0434487c1225a1efa3b2c64b095e1d92999c0952665474635287510f524742839c5f320e5464e1ce85f504ce464a926c531031941ce1cf924d203d1dae32584af09fa1a94839451f8d2a147a2fbc76b089217da9a6c5cf05494d2e1f883de8a0b192c28283570cf1467e8ce919f0a5d4d262f986888af716542bd5239a472149493a8d94a68f179415252798b2a19422bec5ed0af948e693a8d92a1d313c493c84f69fab091491c44d38cbe13f425787590ee2134c8748fd4a6870a7c2f48212a67318ac2a8875f065d224648e812111214cd63e0877aa65f176c6ee532d8bae114422992ab00691be63ab86f8a657021404083f50a324762476c31b0c891a5e5398ad111da1a5c4fe53298a7212dc0e084f0a64f4a6c2795325808a010c19a4ddd869a0f9432587370eaa44dc80681f70ce60cb408e84cc829705a40a54d079c6237740d38d06a3a70b9c8e95323843615f2896c7a3206244b24d8c5f513614c8634285fb1fb94c7e34a9096a4071c743e09202a4e340dc93887be8c3b16f430e531d8d2a44e298cd1bd0f7d4c5e0e6809b01ad)))) (q (q (q (ReplayFast.packedGroup 6 0x153432487a305de0e642ca85a10b3e17041a4882f14ea17e408443498b82279c18989bd08ba2ad2084c5930b4e125433087c10e160d2c3e28699202e15242a2834903ae074c0ec85010212432222ec2fb0732176c1b492ef13690da63e1874508ba12643e286990f7e3edc2a4819d06d1170618989bd156a1f0c45388cd0b8211144694ab5a5de270a4ded05f05f619841cc89e7137a0b943e087c50ee21a6455a85eb0bf6148454d8fdd8a062fa49789064956b0bec33083990f821c2c3e286990ee21f0c3c389e7062626f455a82e504d21f1c2f285fb054a0a8498381f705a6085c1a3901720ca3f7280bc5930ce62fa42d34ab58a422b1a4ded05f0f8e0b9413489bd0bd6279415282a11fa202cc05885fb156a0b4c1d780d4937b179418987c10ee21f0c3c3868505ca09a44f387c70cc20a840fb89bd20ca2a9c7eec86114d526f61728269054a0a842c989bc93cb1a142a985fd1fb926f698385fb0c320b4c07f8fd1016e154c04b43c3a5de14844de4313862627943e087710f861e444f386610786405c891859320ca26ec84d85a51555405e977898a93cb0e6433087098cda407a1e1c64d06a2279c1cc866105f61f043858771068e44fc33c82170b2614041e188e5114e086c91188f486271f1c1cc866105f644b438483130a4227e2384c7c7225a17a42a889e70732198418989e90be6407c3e28699264222ac94389e5075e1264831891e862717a413487c705ca0a840fb89e70732198417d83510c9a405c3848771062619e41c0850311b9405e3e09203203e0e042f988d29f9b17e49804ddd8bf216942b5846d0c312fa624a85448e971dc43a54be5894e02321a5c04f009a0d2a5a0c19b1a992b4e4b7836711b92b3e15082a504062ade04a8034956b09a42f2868510be474c2a98fd08b8315342ed85c093e32aac8c089ba93cf141455045c18d0617d413385c08e97140c6ee86788e37193489f43c38f7e3edc1cc83c28a431c6c29045ed8e9608341b5826f24320f342f649719cb60674650491da2e60eca452c5f32421125e341864b092d224698f876a8a430dbc2dc85bf0a41218e17d836f0f0609944ac46af8bf21aba430c6490bb6157a42fc2690bf60b9c168485d875e0b423e3c37d0732417c3df8fb722291dae2f9901e862b192c17d83148cdb17d433647598702262a340d30705a5162e33785fd0b150d3e041834e8cdb17cc4da46258bf21632206c5a90cde17e420685888c4325c41b388e68c3b15341f286248bdb1434866458f8bce40b42c780348bbf12dc342866f09224d5c27645bb84aa16d61b1859d810247522c7c3f108f914160998a2689370d448a544978962499c7e644938a5a415a099c13315b112462a9913286d708344f98477053d0d0e2fe9200826704cc1b583ad07560d0c330839310c2217453889bf1292163c2fa93610f861f043c386fb0e921e443858a85018a1114249849107fe125c24d8505159e17842da85bb15a6086c84d916b068e0adc2ce8355206516ee2fc866f0b4a16222dac75502660eac4df85f514e219fc32586230c420bd48a38389226a25cc13185de8a0b192c8c0900d15a6164c2fc920086d70d0c0998a4f06d60ebc336436b8c3a27ec52782fb14e223ac330813307260f9c4a485bb0f861efc54287870e8a3edc2f9844520e60dac1b7837d12e609842f292450f8e2b3a1a1c661026614142da83ab075a0d0a2dac505096219fc330864b149e0bec2da45058d0204cc2f683ad07561a1c330839310c221744df8949158a163c56785f526c21f0c3e086fb0e921e443b8875915a6086c84d85930b36167454280c522d61e9c15b89730b7e448c24889fb01e2141481947598aa217e433785a51fb62a148488261042e1e9a399c5530bf23f6a34bc20d26bd1a0609985ed07561984099886310be26fc56293610f861e448c08ad30bf246a22f6c133076a17b4527866da5de26fa2f6c66d02660ebc0c885fb0bc611345278acf26aa154456985ed26b119b633081330cda1a0218ac35102420e0418a4681872626c480f87bf1f6e26fc3c18a4e8cdb19b430eca4f0c3a23aa336cac513f617ec09983930c9619b422685e30cc21a343df8fb7149e2a149aa82fb0be62b4c1b793590b2a16cc32090dc8cdb1a142fd866102660e4c3158fdb04c21a343df8fb7149e164617d836e8b1f04cc1c9858f0b2116ee3468ad88b2325243368ab88b1f1d6499a451f8caa4742269c5f909a513068f18590826704cc51343fd85fa0cd408691f487df40c425885230b7646f21b9c4a707de11f2099cad902660dcc1fe851f0cc2192c260451f87fa0dcc09984b10d02198432589fb137e0d4417b83a326c249c43e08ad30e161dc43d185f90b4a0d1c8f28be9042e2ae42c584e70b1d13064fd89bf159e0bdc9b0854d26310ff6099851b0a662f94139837305d217ec16a83fd24ea071c4fd88eb024236ba1fec1330a3614cc29f8949074a3dda1b9c1330cc22f9488f84b1137e147c9b0434389620d0c28f868c86870e941d18912867705dc0f2413386e62b145f284c106862b641fe83c5078e04cc19d44ad867e3d1a19dc67f09ea26fc55c8a8507460cea099c5e10aa21a1c13985fb21620b5498a876b08a214dc256802f0266061c863854102a24cac707833f1eed12b60c390c700f240ba1fec4c10686) (ReplayFast.packedGroup 6 0x40521b3ceff1a420abc7684265933a0e644d341d195ce07444e58265074628ca132c265159607444e585f5155a2a24258844908be28ca132c26514b2061c544895315aa23dc4b481d303a206bc4e543499b323a8a132ca3303a24bbc4e541d195120744132903a83a31efc7db911f087a2ab40e88a5906922b2c315932112fe28cc1b388f686932a247a9876f20ba0d24519443d94ee099451988610bb62ab41f28ad50ef61f0c3a2843d1511099688f89b514b107460e8897f04ca158452c445f8a46199c39741d1871e16e44e582e70c5218ac8b985fb0bca2ab40e88acb096216fc2d9826110c2191c15082a503ee029422f8a7708ca169c2c9852323fa157a22fc3e508be17b22dcca330cce099c52c90f307262ab40e88acb0962224454441d18b7229641c485b914b207442b082ef12fd07462dc8a5903a225fc2b0c263223e272a0e8c5b914b218bc13088f7030e254c1bd83931466199c2d98aad110621fc440888510c2191c315862904fa17948c482a521de2a240fb9009205e3f3c8b98fe70f86272c23a85f90f0e06bc0628ae30ac2157c0e8821b07c616645498cf28b7316e42d98aad10c218ac314826704ca272c4bf932122e60b9c53b8a330cce0e644e191c103ee193c8f88780938709941c7897e937b13ec55f49b5873228ca4bdc5cf230925a63338a328bef17dc7a949198a4a3492478c5fb0ca123a62408536854f0de482b82a7040640ba452c03b007e1332437c5470a8a058c07792d290d7178c35248638bf60ba430c48618caa2b8432a8861138617d456f865b154e1414281886b10de0c243238863129a229434487c10f7e1f143b890310d32419433c85450492058c077842920921c541ac813314a6061c89c8ac6914b229454348638caa2b7c553850510c2270c2fa921103a623c2430c65515be2a9c5168133223e294a3c9c72f0f2520be5268a4714a6422c51c47c7813643123d1c09b03191e8617793468f0717cc3b3476b805600bc0ca47418bc628e215dc24d03de0aec11546ed8d8e1bb48e547218122031a38fc29701f91c760f3912e8e3312d484b46818bf609a4173868105491c2608392ac86e7112c1b947078bba49e237cc64126711a9634393148c9f193c89b43e9884a0fa2341c199242d19463428fda86b709241ad46498bc23f3230ec6650ed5124634284908bdb193c8a9457d8cc615f22dec64f201915ae2ee865083db07b4801454f8c92437228fc5930b2a162457244fd82ba4ab2257d31701ee073222ed0a31d010fbe1cb891886d70e5c1ca8918862b0dfc4c14289871e17b2099c133095e0fba099c36d0266192c084866105f61a0c1f788fb14f20dac18a861d0b7a153c5038ae115ca19542f085a5224615b42b5898303ee0f841c182890df213121b5c1090c96198434184fd05f604cc53c861d15c217843d091d10f56195422e413387de0db42f1836b0212198417d88fb062a281c09984f50a3e15342a78c0515c22b9432a85a51bba448c1e3898307062f5228fc5e30c961a0c3d186a50eca1da43bb87510b2613141f09139159a1a142268be90902164457285950a3e2b822c8c5530bf2186404b82ef244d0fbe1b5810915850db6281850486d71c2408481330a060c5450383ef0e120dac29b8133021219841b28a79151a0db44c18265070641443a087191f610db653c82ef071e0db4570820d248a470410f83e686db176c383436b8266140c38483ef0212198417d888b111a0dac4c1826507061c7c5708721030a06041b68fbb0b221c7238fc1090a061c241f7866105f61c7c390c95703a6416c88087208e3f22344458685030a0604921836d0e3a1dc43e3906486d70fbc084836505de0e3c38f8957072e1e0c891912d23e60dac2d785a5139e0ecc7fa903915c91e0e384813302120fbc177838f0e3e255c0e985030cc22b842a387770eea1dc47db90650f0616544e789e515c91c7e2f190ef02122234445844d0d0a087c1b581850302490c5709173139e1e0c38f879123024d7457247c78b26165457285f90cde16249118fdb03de478a39ac3e508791cce2d2856e8e13042447d47078c960f943a58743087a2a32310c08521fd10f624c843c8bbf2b744be912314010fbe08483ef1599125e21290d0862b192c3308351062a1c1c33c43ef821204cc28183ef14f2147454643ef8c96042433082fb0bc6125c1ca83ef139e1dd43d582e90bf63f722e0c395131916462c9877120c9148639a906488bb19e41a88a06878709ac115436987b20fda189c501152d042682f831302120e6433082fb0f7e3edc290862086270e6433083130e120c4c08483990f7e3edc4314313a0be1a1408489e70cc21f043df87711f6e0c4c1b483c304c2099456990650b2a17ec4bd85531fb50f0e33088e886271a1408486610bf60da418988e886d304244f3839905f60f0c2d98265113e25a41b4896a87871efc7db834987321642189c26104ca3f6c2a8897682130e6433082fb137a0f0c4de83990cc21c244de89e70cc21f043b8810920ca4bbc4dd4109862604243df8fb7137a1654342839905f64bbc1b789c704c21cca189c9bd06262ad2084c7c705de179417d83990f7e3edc3e18787137a0c4c55a810906924bbc4d6434b8a72177a1a4c86103ee0a84130836e82131a0c17d87c10cc2279c18989bd156a)) (q (ReplayFast.packedGroup 6 0x43a35dc0f50d2f0d3c1e946959946067c6cf46699e9e32840cf8d9c8cbf0914841465d9eaa364c2618f5e8c9f1d8427746478332324220ac42f0829188e332901e8b7b19a42de461f83a21a142e8845325d917de2a985510b6117be0e884750456093c19745ed84ae08422edc097016916f62f790188abf11441ef455d871a1a5a02fc38d00bd148634292c08a3f188c30f839d0e463f8a28dc36d15ae13ec56044d381360732153c1d1008a010c199405f83a20bf499282a680331aec00c805f0245131e33085950a42460212cca23026629220e8c25903a22ac2262c65f1ff5103e2fc921e881710cc20941f78bca1ce20e8c25903a2191c430840f03ee29e428285bd0f0e1ec428190650c3e430a0fbc1f704b20744282849506da103c2a287770ee248d4832436f83d609ea0fbc25909a6255c0e8836f07c20db4282851b0bae178c20788610c8e120447d81d303ee19d488087b283ef141447d81d306da187c2a387790eee1dd43c387550ee21b44263867d023a0d34205832d03ee0a3c2af85dd1305102e052837d03450dbe0e8836d0a0a146c269840f04b22184323836f130615743c487870eae1ec4205906486df255c130826d04d229744e788fb0736074c82c8fb70ea60dbc31184c48a3718ac12c851b0ca217e42fd8ae5139e2b6412c81d10cba103c43090650f621e448c08a368a370964269895703a22b34258850506da3f1447d44d383a20964430854d09a642b45668a37026629741d6911f21e643b44e7898304c217742fb8a8c89a7096451b825903a204cc0c38a5c899704cc50c42a7854e43ca259c5d708f9103e0e8825915620db4282862710c2164c2ca8ae50a362b34546851f0966103c56184d30eee151424a85ec881f096443081d10b2a2b9431384cb156214142c9836d0a362b34546851f0966424431585f90ca2103c0f7888b111a0284233851c8a3f096455881d110c2191c2ed83e50e6a1d0c3aa84c50c3e1d2c1c4851d94ba04cc51b451b84b22ac454684b10c4e42442fc86470c5e3d4c28e8769208212cc3aa87730bc6131c2a2811d092a18641e683c705de1ed2265c59515ca17e428f44078366101a259c25914f112361d28990887b29240848a228577290c0848a1a84b3132c53d884b04b2074432d88610c4e0aec9a487c30f222a842808a97143a042452383ad223e43b413c827713e205fc4bd42bb887a178c2658a7b09662a6c22485f303a2196c43086470c5e189c9a487c30f821d243b886750b26165455585f9212216241ff848d092a186450e83c7077a0aec084837b148d12ce265825909660742265c4cb0a36193c5414655949a0424512464f84b2061c51e864f03a1146e26581d10cb621842f9850506da1a243e087c50ee21a6483285930b2a146c21e8259030e07442a284950bda18a652b8109146117b62f1862b0c4e17e484886510576186228dc86103a2141432d85f30d121f043b890650b2a164c12c862710b22b242fc84d30b122acc5128109149a0eb4876827904ee05fc8f144cb8bda12c428d843d08aa074432d88610c8e18a42f1850506da14cc2db87510ee61ea426584c7098a42fc2a38be920ca0f841f180ef02ba11fc2c985950b42164443c84a28b6f41042db45ed8be6074432d902b1ea5111e7a98695269110f612c81d110c217b433f854d14d628742ed8109148e0eb488f818713762a6c2fa8447087912ce0c384b28bdb0744282836d10c217b4397865521162a0a32ac5ed03a20db432a8a6f0e820adc4174741a23e26b4509931d0d151cbe0e8865b0be61a243df87c520621a647a98fb314dd17b612c818703a214141b688610612191c2f6868d947a193e0848a168bdb196c2f986890f821f143aa87710d32229483286791f66167c2d088331472042443745bf888e1d9a15bc109142509660e882590a0a0ada2dcc3a70746223a2b0c7bb2691148e1c18962899b042445d44b3948e12260848a1c856f2a8412cc523223e074424482590cb626ec1d384b3056e06ba259c25914f50ade0e988dc84b3074424482590a46447c45d899f03a617d490842598a4612240e8865b0a0645243e0877110c241942ca87c50d32151c0e988f50c4e074432385030cb621848a487c10ee241942c987c50d3215142a381d3223e03bc3aa88a50cf20d542d0859f0f861bec3c383090966229c95280c50be60e9412c87a7056e01441318a928967229441d869d09461ae41f291ff099a12cc09145238912074432d88610c4e148c8a481090f821f143b886990ac2140c83285930b2a295c2fc90910b12085c51e83ff04b226a417485451f6612543a086188ac307442918109148d148e50e84890a461f1434c87c103a221843b8865b20ca16842cf86470a0619e43aa8309114a2084437452383a2196c3469349073e2822244c1d10cb612242b0852303a2196c34485f50b65122629181d10cb61224344868b0be6243c88f892c8b6724c488f89168913148c0e8865b10c21534323862b0c4e1f0c3e087bf0f8a1bec3b890310d32250428190650cf2164c2ca893112a2447c1c485f92122245c99782170bea0e8c49b89391ea6251c328919904c2240c15c85dd0f2e12242a245618f821f1434c877103a22184184864712821fbc3f8850320ca19e42cf85a110dd148e0e8845f821224a221ed0ed04c2) (ReplayFast.packedGroup 6 0x220c1d085d30c820e4c1bd838b0216269c2e585510aa6216419f8887101a205c4c6879714ea2d8c4bc87b305a9221e51b801d067a0cfc44183a10ba619041c98557021615441bd838b042a0d444438889139a26040fd8b4d17061ecc4bc8a4c90b3155c0858551042a269c2a98b87179a1e5c0fd885892b7172c2e985972211220e2ab810b0aa2190400e83930ba60dec1c58215146e269c490894f104b24140fd8b8706a22552153c5cb0ba6014c02b82d884cf172c2e985531fa24634168410b8aa6155c1338233146e00741c985d321da042c153833f067a2d3c37c89cf03972e6451b801d072a0e8415889331626072c5d446f985de25f2153c55304ce155c11989a71736174c00e839321da28dc51189ce8217154c13385570466269c4e48b9b104a1904153862b0666007451b834516a2042c813808f065e174c1c990ed143a0e5c1c78a2312b61be42c982bf046e0f1c5d688831dee3aec58b49c9934e007451b862b0c820ccc2a9855704ce08cc19f833d25362d3a37cc5d3003a0e4c87682670df2269c00e8a370aa6155c1198a750aa22e6c51189c88df318ac4d38641065e0e3c19985530aae099c11982a7146e00742e585c5067e0cf45a78b8300aa05a41e3825f0c321be457986f101fe2f9237cc9a7003a28dc53a8b9905022162133c01d0726269c2e585d30c82154c31586f921620b4416a8fd104cd1be600e8393134e0b941e386f892cf2f34927833f14311e364b3855114aa269c2ab82150f1a277a37cc5cb0ba6190431586f9065e25f41684a75979a0cf45d542bf970e2e5c19e85971705007651b82bf078e00724bcc5530aae09341174815935a015c40a47e18fc22daa40ac5cb0ba60ec483689ac901b0a9c40a426794de0cca00ec2bf04ce293400e8a0704ce174c2e590b1134e19042a9862b14de2034199487986a2296a00ec5d30b96099c85889a70aa600741d782d105aa3f445378878803b174c2e5826721620afc00e897914df010c2ab85550136043401a401d84ce0afc00e8a4c94d702048634a4d8b96174c4bcc3b505a900762e985cb04ce42c415f89a7003a25e40228bec92f321e41b887a2803b465418485cb0ba6154c2ab801d00520354041822f0f6e0b441b88390901b3f4440682d084cf099c4e74961938a07ec4ad480d876a0afa2cbc5530aae094411742bf84ce29344068bcf134e190431582bf16a6165c1988813838242f22cbc961140d0afe4b089a7177a19042a885530aae18ac026834102b22e74117823305960afc7e8823504a22c645d7832f17be038c40989ff0b2e43424b0c9a70aa6155c1848961173a08bc7e88087026a4afa4b0c9a7177a0c242a8855706822d4c4bc8961010e05a41098b3292f30c244d38bbd0aa2154c2ab855502162ccc92c821317be022c2bb841317a125860e08148901b20341338641139e4354456ca0711f60e0452e48a18c820c5486a895b114e0e144c6431594ba0c54503480d84ce269c320862b065e203445088fb115a0e0c4c148ad939e190486a897912cd21762e585d310b9228631589a70c820cbc10482ef224d20362a98fd10b96174c2a8855700ea014c406821105ca0b4a3f0d25116cd1e360fd8b8684cf099c2a98557055608cc526821b173e0ef41df83b516ce29745ce8b99075a1f843c68af305060674450478d973a269c5cd86410aa2155c315878d115a0cc410a896104fe2e0a456d23b00e20c923f0c5d3173a269c5cd85c5054a1e343f0819b165e42f491d8b4f00a61fd40d38b128fc3269c31588ad22161f8491d478d861249cc94b42fb8ba619041de83c706f5099e5268a6b04ce0bec84d91910f1929ae2a88a4d15ce16545704a4d8aa62b924d3c9c7134d27264e489c50b2a2732521c59514b5288e1ca8a1d94ae086c4d5451d8a3a2ac250ccfc716c527c64f88bf293cb27945b94a09941210ac2148bfc941345f46074a058aa2155492949f1980615dc5d149e596ce15dc5c049c78aa6155c91649c38aa6155420949b5971e130c596487d95fa2c0c2618aea904b209443e821b101920ce4198b80935b05fc0c190268b8317044ef49a78b96174c1e683bb05a2131e3c485510aa62b845728a3715ce273c2638ab09323260c4bcca5d070623ea12dc25b0bed21662a8855310b225e24bec5510aae1fc24bdcb6904fe2db24b4c5d30b8a0bbc1504947810a129c05b492d95de2da41408b6480f3155c2aa807925e5243e108831f0549229621f85f69123021404185f6911f2ed45c882811609220e5d68b8705022bda43fc241048a2e1243ccb8b177e0c3c59a486f848a03b4171486188de0fda42cc9810b2a25f2419cb7116c920be1878b8e90430e3c108440b8aa6155420542938aa2155c14987f184a608423dacb910ab62fba3d9c11317d91ec6186830f1d491e263c48ad48f4f23e45028121155d1e5e50289ff0b2a28023c4c50515451e0621d85188afb41543c7857c8eef386471c828118bd1dd62828ad48edf1f741c2880e8ed30db433c47679f3e34f42458f968eaf12dc907475180ee01cc28b474b8be647ea3a1c1a71cde122c73a47418916336239cc04526051cd662c8c45235a3172102c5e9040a457a397c05500b213da391d0270d0a074432284bd241200d2368c39f228a3ee47f141af874e06ba05ec0b7017a179404b410f80b2))) (q (q (ReplayFast.packedGroup 6 0x238c09281ff02ca0d343b187d90d5601bc3a78a05105e05cc252850a905f129459e46bf81ee1afa3ecd29f10191d8e430880d140a282405688e3024a07fc0b285510aaa00ec03786a10e9e1b740ef8a95101a28142528b0083bf07fc0cc81de8d5700ec01e803911c22baa092c9c71485048e06e89a7251e024c99d40c3901a4a7c43040ad901a21842a88555018602b40918a951615048e4068861018602b40ff8a1d140a28242a8855507f6396422a847715fe2c0c5808af700a219cc2a180ef02464a6c575803b20e1048e57f8051160618cc31f84f315da134442981248187174c2a885c50aa6155c11a80c3048e0924121823d175a2e1c5cd821105264a12061c2350aa6155c5e6823b045e2eaa056c12303fe28744068861140a282405686ab03fe039c01c880d0aa239640618bfa8d5707fc406819911422d22056c1ff101a02b4355819911422cc2355c80d10c22814056812303fe039c01c8a1d1412259c0618bc0815b048c0ff8a1d101a21845028a09015a07fc0738039101a154472c8a050aa2155492b83fb01121154285907100a22d5c94d8b3a8a17469c59e40ad824607fc0738039143a20344308a05141206644b380ad0ce61f6484440ad815a2fd2091c1ff143a20344308a051412154494488f324f6142c5e280ad1cb22fd2056c24903fe06640738039101a01448e186ab00721a7435c85510aae155492b83fb011611540568da1001e09f40918211105d142e0ff880d10c2281494488f324f6066493e80e7007218cc50e8a09008e18fc2a98543178619cc124852511c62fcc02891c30d3a01bc35586b90ec6142c27d89eb24ae2c7403b808b0f66498427989f11579142e09f850b16b2133c4bec1c30a792186406897d10c1253e12e904c91c7259c4064861901a15442aa85c510c2174424183fa91c32bc49458af690c307fc406886111c203bc5ff48e1929e305452a8551101a18fc4798e5903fe4abc430894f141249743198c0716862fdc01d8051098e13cc4ef85510aa6238c53788e094ab2034479894f10c229540ff4a6f8b3216540924a558b9617145a1819b17b21c7c30c4a4d81da039c57a4a4380a2013c5d04a2393be2fda50ec1651433058c5e24795846a1e5484949a781de4af24c0ca9f0b2a2a72490cc0f21422fea0ffc80d130224844d380f503fd08062a885570402084a490c94f130224844068b21140a0ee24a7c94f101928061a2836b16dd1ade5b78b6508062d9c0f38105012603cc59585d30c8218ac5a583450e3e034c5b6833506f61adc370831120ea048c1c189d093ff024477b48c7918e2c224fbc5cb0b8a18624f5c5510aaa0fec5ff845508ee0324580470982aa1c22353c41d0d4d277e60384d116b527262a8855507f50ee62e585c50771269e044925690c315442aa843510c124864908981182220342a98a050ec2269c4e2cc0109162fe24d3c80d1762154c3b0863f0c6613b44c6923d150126360b59310930324845be44c780aa044c263497d886a495a4b0c17903c9248640689611241259e21689c292c306dc81f925692b703ec0f2494f8aa215549a04921a2ae2de2479c80d1143043445048c782e206dc85548a1a4ae02240974887845e2e9a441c1b103c921e6319863f00aa0164279487380a644a242cc2b11ded20365f8880d0a4a2fba412c5510aa6231a40bd2b11fa520362998bee8ddf1bbc38a479780a629ba20ac5530aaa10523c6c43b254d1be62e585d30aa6155c930910d036a06cc16a8232898f155c2aa8041156d100e12682c10f290dae16192e2857f071486942a7a0ea09f407e4267837e03620e5c6410c560a4c198918c83730a6475d40b5812602d2085c2d912f20b52068c0e101da2c5200ec5530aae0afc26381b9003a03440e5822f0b2e01f440a836a81a3131c15580d102160df4450401d898e0afc51b801d0726269c2e585d3042e0d1419e82d9037e2d420dcc4c701a2042c51b801d0726269c2e585d306ca0c540dc8217067a0b441e38bbc83730afc08580d106ca269c00e8a37062a072c4bc85cb098e174c1c982d507220e4c1e98bbd03720cfc5a941cb898e00741c985cb0ba60a9c16840d1821628dc00e8393134e19042a985572282034411985c104ce26ac50e8b9b067e2d3c0e586f917060c2c153c3c71739099e00e8a3701a20e544e740d1803a0e4c15f810b0b96174c2a885c50aa6155c2aa8267054e0b9489e82d105460344117859700824c1c01a808b0826100c3c68ae088070afc0858a37003a269c2a98a0113d61e5c5e68bfb067e100c5b1814713ed1e5e08585510aa61e5a3c6c5cb003a0e4c2e982d10b2e042c13389a7003a28dc08589670b96171430c846f08e21ed21b5c01d0726042c1338a37134e15442a989df14ae29545218966857f154400e8a37057e20340858393134e1e34490893306d6099c412801d0726042c51b82bf0f1a24cc1b582670b96174c2e288168f1b007451b82bf02160e4c2e585d30b8a0e5c1d089ab04ce1e3440bc2e524620a8a3c6c01d02160afc51b839713be21e43c6480d94aa0e5c4a742bf821628dc00e8393134e172c2e986410aa2155c1bd838b042a220c1d082bf101a21cc4e289ff11e60f1c1e48ad105aa074c537923e857f155c0858551042a28dc00e8393134e164c4ad82bf12c22632406c01d146e) (ReplayFast.packedGroup 6 0xa1a024c05700a6175c2e682d8802f156c00b83e8801b00342f1800d1c0a1784024809f1c12013c6ec805d001a17843af8dcd00b6313c22c87f7105a0a042ad8ddf0c12384a04fc04f1bb2017400685e10ebe373402d8c4f1c0a10bc307860706d2377c7098e010502156c3fc405d8bca003202dc05b0096360c66d405b809e376402d8fd11b9a012c66d82c11bbe00342e38b6116be45cc2f1915b189e0a043fe405b809e37640258cdb0582377c00685c71c0a2d845af85831c2645cc2f185e10ebe456c6e68c4f05021fe42ad80499c0200662168368801b012c66d804f1bb238145b08b5f001a03dc07c8019058e0b342ec92d70c3100660258cdb001a03e407b8083009e376470282310b0a160c30c400d8096336c0278dd91c0a2d84024809e8013016c006800b0012001c02e8311033e0064903409f81ae00b4015809d013e3ff496d84128093012c66d804f1bb23814024805116c22d7c16382c105960b343668dfd0bb2035422192d707ba186424a842f13c610442c3822902ee20fc3e6848f22f21d2427c87790a8a21920bbce0502ee20643e4839923c605fc41341778096014424785f30e921f0c344874b0cce206a092c0f9085e4b2c2094123855e0b72036c42921a1019e805913d045501968b481d125d5005600a806700ca1bc42388ebb00da034a032c06501ba048c0bc81e500ce10ec0bb86330c7e14441e880d3019206f427b412382ee048c0338065002a19042a885570c56034420a8193180e2fdc4ef81df1e0618541978c1514ce049454841df80ca05dc0c98123002a037406985c50ba60a84320862b03be0cc410041df82e24a540f2926110ba360a0c9c3c900c905de00a85a300cd048e1e7806481a72ed40718b2080cf019c036c3d100c9019e032801525ba4a8c58a80e51765019600a80af00c6019406e85510aae01b45ba80e501e22c3c5b480670f2e3c0c1b586b680db005405785a316f1019e02085570aaa21ca00ac06d002a03a406f8b15015e2da406e81b3218d005603680df015e03740bb801512f20f2c5a58b0f14022d9a00ac17700da037c057801508060f2c587401582ee048c30a80d301a21054057806300ce0194034819307962ddc5b389e516e60f5c268840923721cf400a92ce832705dc05783cb169505de091861501a6034420a80af12f205dc1e88b6b0aa62ddc5c089e50ce628ba0bbc97907a21f82068c6330c7e0344279412580d215444da84c306da2d24594855b1575048e091806c81a701b4069812381d602bc5ba80e907a22eca069c06d01d2037c06e843b01a6048c58a80c902f218cc31f91c709ee06f40f2412387a2034e03680e9015e185c5b440d1885e4992036c06d15fe02bc57780c901a102d60b881e480db02d40578aef161201b457481bd01a62c040788af508062bcc0918aeb15da01a41f086410c5605dc0bc81cb15ee21f45788333061e4a62091c0af15de03740f240d3961201b43608ae880db2c2405a8aed015e2bbc07280e316022bd406981230c2a2c2c57586410c5602240bb817924ca072c57b8333160601b45784123815e2bbc06e908c81a7039458080af15de133c26890131605034658080f107a22bd205ac0b5160203c457a80af07a22bba05ac0af118e2bba057c0e701c202bc9478ae90d822c22057c0af01de03444d380b500a6100c5e98ba301a6155c2a88f03171a48ec1538b3c81a703bc0688557015e15447818b8d134e100c5d181e700a601040499027020a018c03280dd0dc2131c5ac80d302460d045f083b71785048e031806501ba0d1406940d1815e25e407080d10246032458d8069015e185459385570aa23c0c588855b162615dc1e68b1f164e15442a98b170ce62b6a091c0e101a2032458d8069015e185459385570aa23c0c588855b008203742a9843b02462c344bc8b130aee219c0c98b17068228aa091c0e101a24ba459240d1815e024c06e80d705ca03f2064c5530aaa1012061c21d027502be07680ef01a229345d9809303f22ed2056c235048e09241218125175901a64068bb1101a15442aa9341015a02bc0348c0f047a271c5d24069815e02b409180af018608f406480ad101a218450281ff03be2e8c2a1806883bf271c05641258ba615442e28557170a243c937406980d2019411a85510aae271c5978af3212649bc108830904fa4682061c0c9015e01a40328235015a20344308a0503fe15442ab92891692030c937821106120c7c13e8bdf033604944648b0a82e703dc1b54125815a02bc091c0c30aa2155c78189c72501032605780ad2516030e4e39092815f02b48fc80c911c62fd405781ff101a21845028bfd01de303c2a88555255e2cfc01d91c30dba0fec23b81df160502be40685511cb2203492b880d10c2281450480c901862c0c056834d0d560494091845503fe2ff407785510aae022404591a7255e49ec34e81990d5202bc13e8211171e0a141e28bd68247272440640c9901a218450281ff024607fc25280ad101a21845028a0911c604940b285510aaa05cc01d869d0d520fec4068861140a238c0ff854324fa011c319863f08aa11dc58081990192149458e80530f66071c279853c82e707fc2528543015a20344308a0524f605cc28544a5901a15442aa84a508aa0fea252c80d10c228140ff812310c220345028a09015a)) (q (ReplayFast.packedGroup 6 0xfca008c0e30e021bf437286b10f16004406345c18b820e641d18986878709a41e14675865e0bfc11541bb81fe0a3c04b81ba8a1703bc33c86750a1641ba347c76d0d1d01b6123806c818708e437686b3018e003c00880c28fd70e748ac477b89b214ea347c7c50d1e1f142f9877b142d1fa60f181e101191f9e01c803f195232243398ca68fcb00e401e803f007635a461884771acd1f866558c750aee32da3eec09301e60a3c7e947d9812a06322dec3a30b791f3e08681c703191f3611c8341061a44923d9c2310466022c0198412803f007c3d947cb803e20523e4c01f13591c8e00f87228c3f007c30f410f803e043a394c01f0e511ede00f8ace8f37007c8c244c1803e13021a5c01f0695163e00f858e8513007c1444493803e124a3c9c01f1f951e3e00f919e8ef3007c968476f803e478a3b3c01f1f75116e00f845a8a1b007c2864467803e119a3b1c01f20891d7600f92428e9f007c8f74741803e45e239ec01f1f591cde00f90568e67007c85c4721803e1eda175c01f05d51c6e00f90608e1b007c8354709803e40b237bc01f1fb100d600f8034811b007c04646f58d0e1a140c846f3803e17948f746e18bea1a022dec21b0b791b7611c824519e91876152826f04da0632132c26507460e7450645bd8b7a1e3c30e46cd828a0732365c1d31d011aee2f986650d123ef47df46b782b204ea07bc0f70d75048e0718122802f090c00b46a780a21a9a15dc50505751a0633287928a3f1794340416b82d6220a060c16b01810c7e2fa851e846f0bf418f4009850a00220fec23703f91aae06f872086e7178c1b9469d83a2442a220c1d108810cbe0e8832e866b074419a433183a20cc232bc1d10cad0036026800c8d3706cc8b0469183a23fca329c2ef071646222a7c1d10a9d18560e8870c8c1f14c47e443fd83a20ff2304c3a72009181e2e3932c8bcf1a148cb45a1807e43822b2c1d123e914f611e86f28a23091491744d183a21592222c29501f910463299164804f009c42087f500e6014c03b8889109a14641b6853d0b42104469c40278fe613442228511089a009c03b85e322dd144641e85e70a22168602c805300aa1d0470145118b42144441e807300e2014c0f287cf03a6104467545e78a7a20f22d0c511107a126429e45858472495229ec05300aa381c69a841180b21d0c02c805300aa14f424584111c0514f602c805300aa381c208c1ad077e1042222c5510a221344029853d03a220f43f9857505fa161441a8499088a447c40583a7018a34dc34885410cb214822c2c4d100e200842f392e50aba3f4a2bac82b10460424442453d910a20f429e87e50c9a1d2c3e087710cb615d433c83510fcd15d61b687ea8a7b14443a587c10ee21c2c32d84d100e6016402a8075102214f425b857509e619bc411836310f60e941a8871b05ee0d1c2bb8f3a8aeb193427c867906a2208a29ec07300b2014c03b854110ae145c28082c48a231dd4423450b82ca058c33c44d18a7e1342275c1ab0352336a268c4d100a601543f48d3d1c1e069c0d6903d1d01134602c80530ecd0cce0e8833282db05b41b68ad509f625120b6c93d1276140449f414f82da05240a784eb022912960af830f06b1123e0ba930e88e304ec36583a888af0254292818e88233da4692848b1edd101601d8039185d01960ba806488074ad40a043fb85620abc76b43dd9a1a33fc1568d2486d70b9489e82cf13c215d21b4c01f0c7a41848214357805a00c40ca431f83a20e3419742d981c603a461542cb82b605647a142b58bd609bc05882a2854f252c4938399125d0a1e01e9154843b0744180833483cf0eec8a041bd99c2387c1578e2c8243039424580cc80ff0cfc95b407d9842066465f407b99be0acc70e405d8bae1202023c1ab035a36da022c30f1c29007e00f888a808704842818daa808335e463e81991c6100de0e88fc0803f0b2c0de80430082007c03e82d9006e011c153880f008a1f7402e828103f621b410e884b045a048461982ad076a30e202ec04505961f741da83c918d20e8c40f4045808e00dc16c807b008201fc44080450502212c28c836d1929011602382a700f6011403e836300ba3a62023c2d9008601141be8881008e203c0e88fc103cd00de01b837d00860114143880f03a23f0440f882902122202143c03705b2011e184876e806f0b2c16c8263054e00dc436821d008e21da02dc2f92325011e440865b101e17d440f805d07460bdc15a4037854e203c16582d904c617d433f85dd03f60a1c02d86f70e6e3ed42b58425008e1f2c0218041006e01141e283b507920f1c4408e8b1d1e38546b08c650b420d5c1d380e70332412a023c443008201140238e8d18ce185c3068457090220c2153c2cb05b2098c2fa82a7103e1d7441442d985b20104022879d0ff50b663fd88810082011416c879b10510b6632d837d0596464c17c838f101d0b362948194859706f4404421d8bc20872153c043008a07441c48fc0843b01140238732840335746d485431b5907fe0268708837b220444581bd0f8207fa0dec771109622040de888b0cb6192c02e876883ff1d2c41c41f985aa402c16741bd837a222a0f3c8290212207a0efc04d219506f640f8109223e20a20c9cfb31f7a1d2a0bbce651d05027e0b18d8680bb207c40783511101016e2a6869b0dea) (ReplayFast.packedGroup 6 0x26d2502c5eb04d60a8a4f8ca0513e12cce187807e87f73c6c1fd80e31a692c4e07180c287f72ccc78d43dd87f60f745898f068f9b041c3e64b4b9cea369c0cc8cac967f370c0d68cea9677327c0cc8d9a962b3bfc58a8e38965f2cec5978c35033a35da59dce2f18a6067c6a84b35a33a40a2599ce071e7e3b7c69a8b3182b22c0a597c199033631ea02ec5c900b92ca61e2833283e33f440f88332964f36c40cc8cb695fb2c9c71c467d95fa19f256ecadd198d2c9e64181991afd2c762e285d108f92c6e2e285d109091fd619887f506592c6673a8f5b033a32b258ac19d1905042e2e9810a96270acc75f4b0f8a1a0cc2586cad706220c347454b038682030a57dcafb16dd271e02689c696030bfc1994aff9aae067c62d4afd9886326c0cc8d9695ef066c0ce8c3c95eb0e045074af383323212576cc4d033235321fdc3fb07b91a86350870105ba0aa615682b119b902c605880b30551144e0b1851295d717142e982a495d33a0c65b819d1ec92b8615480b695bf3a0c7b2819b1b6128262e391169343170c9a6468393421a0c6ad49a1a43a06740cd8c3e8d071a0c62f467d9ca2357c0cf8c62853728244d0428d851a0a6a33dc5eb0905186e33d861b0cf92b760cc8c2a95b74c240e64ad79d1a3bac1878d76853b378479483451d89047e14e811e95a7171c96f40459aa201147164ad180a2013c0258cf8959f00ec01f803918752a7e99e91b1153d2b0662b82851ca528065008ac0938f01444e349a19342350c0ac8d5283ff09140ff4a95848a2a524d5c9ab1a812b2611a823112192b1e0ab8163188e372c6f28def050a3782500c0ed14012b0650080f101d2316a55ec03b007a00e46184197805a065a496c833125a25da55bc069053e2bd45d78bbb050a2e12506ca0d1c752ad612a836294eb10c484c4a6f94de29d2555caab1e6237e41a08ed495572aac6f3833d1ba92aae19f83451d8d2a9e19f83451d912a8e19f83451c3d12ce2e484b294f7013453d4a87809a2a1a502c0ed14092a8619e8db493e327c45024a0982ba2822506ca0d1bbd27c607889f0953f155c3224a9d8482092474b4a9b84fe25da54ac23f1d412a1e028804f1ba529ee027804b199d29d674e82431e9129be12082491d6d28ae0268a2a94ab344c0d48cd2949b150c790470f8e1e13ca521c5c904e209a436b4a2b8096332a354c2490d51027e439809e9343057c0ae81551b710fbe1f789a0942b08241af832c9403280407380ef18fd280662980eb1c69037e5008cdf01be314a508ca11142a287607580e51839285662d80df19cd284607380ef01c2309a506c1a71a1d28260b181571a8d03ce02980f30119281677d8ef91a11280607380e11841212e0ac884a82530914094499582ba2652094c15f02520d724f8c0e319cd27ae20d8f94885b0164216808c93cb07c47e8833483b705740ed49df9f42150c7d349c9850225da4e3c04b19ad20ae140882a936b038c0748c1c935b10ac00690489357069c70949a7834e353a4d2c1a7189d26560b081551b81263e0ab81651a95261e07680e918a91aa621592a8800f1aa400380aa92f30704287415189d205424b3c3d90069252e21884e1128b05bc28b493f8a66304a1e5c3cb065e3c0c14a802b266124ee60989278d0a14ca492c5c50ba2120248dc04f00963372487c90f1dde08fc74e490f84820914749490d921a243c12382391d95243e4868eb9047a3bca486c23b049209147614907861a0c4474d48f383b641f406348ed821a4d3a471c16f021d238612492e68e1f070c27646e3849a08aa09dc241067e43e438787110d861b8c959813a80ff055419f807f256a0d6246fc18300691236246892507462432246c3a70919224e32d906525761ea2347c89301522402258c4b10d1d232633784f2918f43d48fd434786a2086c1a348a18cb643da445d221075a459a061c2af018502f607f80bc9113222417e88c0911322ec1cc88f90266237a2afc1950abe00d23fec7fd0e95220e3849020910309a42f4c5510bd217621b4c64106d121f60e888ec90ef04348ae487382c205940b38d5290db00ec8d745098ace14247fb486788ee4692432c0ff086a4c6a430c47504a219d2285c5450a16151a0fac25103e921767538f33061e36720f8c1f1045d214e1ca88bc909b339c71182af1c69212e0af81631a85211e758830f1e8121061ca839d142920fe20584f290730e744ca483580ae0944046451182c61442418d3450c8a43ac0ca482f833e06746ae476d81f2071406c83ab0321191e3238c571c8e067c6aa46478c8e066c3b6482d8746229a414cc991b2a066472742a7854e0e7c4144285850a20ae2ad8976905328a41cb8a50904f209c4c283a71235209e1d183a5120d207e01f803d007231aa40dc81b14a228a41ca89c09037206c4d283a31415206e1ce8399133120664068a11074e248a40ac9ab12160e944c7480f87de26ac1d2890a87df0e641f7480d873a0e541cd892a868f199c1a348099cbe156c729401b80364bdc0ca47318ab6109439847fd8f8a1a647e1405b8702016a3fdcea31e520c3c6c647f98a52063a323c6471b191fde1a887688feb0bfc108461f88a2187a3c5c3e100d117c62f893228ed3192c3b4476d9aaa067461c467986a2198433c46ed833e3152359c4d909e90fce3af8fd10b4a))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3e947a38daf1f120c3426181288d532304455837f113d19b68fc86828b733a040cd8dae85eb229c2dc82f48c970e0451e4581946e2bd42c0839d1309160657a89d08a9b03fc8d2441f883e3e2a297c9df1d0510d66458c4b068231ca070c43501da038468544359c6e038c67443ef87de2052200c8270b8227621ccc0390fc221d218fc1670d510be60ac8dc082db3a0c7928f491dce34fc70881a71605047608e818702da1aea17ac897074222f20b6c11d0312061c34282f50ec6244428790b7174a05b217ac11d030e1502132c2730756100208ec52f089a10d42f1847d25ca2fe45f886850a56476c986811d05d217ec89d8b750f5e150430c8793010a07242c983f1059e195c2c0864505ea133418f851d14a6300433f854d073229243b28a58823b10d429785e325ca2fc48ed844d08fa0f845fc82f901fa15040e483d3069a0474600831f1322099432585030cd90c7e4b78383148d0be621a852f0bc64b945f880b30a82072417c831e8993066c6d5431f85de0f4c1a689ee85f30bbc1e985e321de46fc1b0879306e6023208ecbf111ee23ec45388c111ba196c28187eb073a0c7c32587c118021d540e483bb09920f9c17c811d161d1aee2a08bf08a5f10d45f886850a5a14bc174917322a21aec34191f907a607242a041f386de09ec0f9832e8a5f10d45f88541039214745fd8a39142e30042818838897f195c9a242f991f6229c46088951156196c17c86d0886b239421a84a70952178c2268685233a14bc3008611122218b425f8531006a09ac0f58325026e4b1221ac4a90a8207240c2921323f2303c2fd87af0869303e90984a923f2303c1928434981f484c1a682ef181e27be28e8bfb13de19b42818312981f484c1b091bf17e9239639891a70d0a182c3008531231e1a0c35d416d82da3e9235dc8fb11ca234c46e86bb119910d634184cc885f10d421783de980b176404b836e977b39ec70581a71a71147628e8ae694a725dc1c18a528cef193433b49ff848e27fa51cca4914b214045de439987060e644b142b794720adc53b44cd9182133447b4c0385a60eca600cf731ede150c72d4bfd8212295a33bc65b23da19da5fdca5913964bbc519466d8cda196c88e86888eb3229c3ac89a888bf117c4a94b558cf228da557d0df012a2d5254cc5030325146e28d8a990a0213ec5574b7584e223c2165cb750596370a5fccf5f1c9a150c7ad4bf197e23a025fac4a9094e0232398c0892335094e12986d68487090c3984bf384d600d25f8cf9f0a863e925f0c10d2499279e740819d064a32d24aac60108e5250e0e490f29263279c56a492b99da06b46e249118c022f82485c955126624ac0998942921324444848133121514f6157853c88bf117c4984a5d939e41ec52e4bef864a11723a5d0fd0e952fb6254810295e72bcc6c04aed95da370a56ecd371e3a3d047708b031c111ef632d87bc94e72b74675456398ea35c40cc8e2683b736bc7918f471d02076c2b1886e899b133447d497594e602a44ba4a5b8cde103a51dc247047e08e474449af935e0ab41588c1e935f296c6124841935e210451d4baf9a9e33245d78d8a92bb0c3c140895c97d318048e64be59f5e289a259c5e30bae09e4259848509523f4a5f1c4830c0217625f0c60b0bb1006600c86490ec12f5e20f84251efd2f5621f843b0c312f4e2fc85ab0b112f464b98ad90cda293c5f18a26979b2f340d481a71a492f366fd81ab19b12f1620d84211efd2f0607680e719092b365668e3901d2317a566c0ed01ce320a32acacb0caa2b32112c2cf0bf608a411290d6883301a4212841917f52efe2e585510b8a155c14985ed0c31285e5de8109142e064c5094bbd9472064c51e49ef8c9a192c4f74bbb949e26fc9778a269767472430c4bb18f7640ea5d7cb031ae52eae15889fe805700ac85745fd8bfa4a825d4c44f01ad2e967408e0f034e34f25d1cad50a0a298a45fc8d511a222fc08488b296e3090c124890d066e3a2a5acc11322b924f656a8505127927366f68e4e8f9f443c5b8409f82ba027a166c0a30599129604d87ce8483090425241238472048a04ec09d1399121e0aa8486953b03ec5ac410b8b96042a50ec245153928561c78a14931f05744c740ef81de2872284c2570a11112e225934a803f014c00f4585809e1612036c0f100d91e6e337879a85130744144477983a21de2260c66f09810d2e0e8834a808f341c0238cd10352337a5d0d023047e3aaa5cfc3a7073e20525cec1cd239e044c01a4b9b80a2012c69746b5a4ee13da15dcad505761e2216ec6b505b92e6626d84e303992e3e19f833d1bad296e1578c70946b03840768d0c939b0b1c7f6439584ca273452d83951469273613289cc97170a647eb80830421170e2e185c905a12e165c280ef01da3c725c2ce3b01e239da5c1c0ef01c234da5c0c0ed01c2343a5bac16302ae37aa5b9c27f050631425b8c47504660bfc1974307a5ea0c1c0f982a096df03f43414b679b2636241858d6896c705746c44b4d969a47725b0c02b03de1eb25afc10d03292d6693591de85d70bac9134b27949e0e044fd49b5964e3a0a4d5c9ab1d09037e4da80de961b2c3490a8e4e961b20a40ce819b134e306a56bcb0d15ad2d4e181803496a3066c6d34b3b9676395a5a6c5eb05221762586cb0d1aea0c2c6b049b581da) (ReplayFast.packedGroup 6 0x12c68a45b7884e1a8a285d2210ed5131632e8367131112d632186b509e1043e27b911b021d11269128d04887b11945a642e79c62338c7108e2b24a90b762fd826905ce27ea063c2dd018d10466d58e7b033232c21b4cf5d0a86393a02dc05b13ea016c4f4836913ba21ac5034369940e43043df90310e32061c4fc405b80b62b0c55f843d15022b0c55f85f3030e2acc22488c6832717cc4f3405b85021d4c1b4868d21821f043aa87710822064c556864d0a0213142c985e3050243043e0875508221f1434c8545092a218c02d89ba891312245234193a1821f0c3a48745096a14040c982b6896b17cc332868914ee0ebc82890a912fe02fc834436985021d4c1b490c10f7e40c438c84b50c9a43043e087710a0219e43df90310e32061c51244b5830e2b2a1b4c2810cca2a2441d88370c9a14041b48455030e2a0c25a85b70a150da652f836912d6454405481870a7614d465a436989ea0da23a9cae7050228843d5875308222ac2510c2810a0219345aa4a178836128a285c7730f52142a3e5c19f1ec11dd63e589a88d131dd452c405b8cca17d434487c10eaa016c2088a4692bf285c4af89dc942f0e141c0896494170ac457e49fb8bd61db415249ef834a0ef40e281c1076a0eec6908df51e5a27b677f89151da1279e4c9868893bf3624721819919191d36643874d1c7927661b890a6932719944c949cb940e0e144c149b793d20e144b549b39f8e04d404093168d2f49d434142ed85da1a5a4d8cd0f09163c5a4c9c65b0cce288212ccabf04b22a5a4b9d07914b9257e1c0838312bd21ae4eb8109140512262448aac8f97267c08489ca85470a8c1c844cb9516132c53e4783936e26cc08489928d1b1a3454447759406016c4e544c98eea27b2221c5eb023e12021d8c75d26410a061408ad886d31794136818705de0e2c4ef82a48503276414082bb223e27ba024c7cb02fe0ec4435922100921c22140cab90576061c14083690f9621ac2218ac50f062a121b4c2bb030e279a140c3690576061c1d6853512e6132413985fb04ca0ba41688ebb0a7648a47918cb505023ad2264c2bb030e2ae44d884c915890da615d8187075a13d413685e522820bbc1c582a513be0da44f7c9e715710da62fd90b106d1279e4d890251589277e29a928d2666052a4ecc1870575114e2298451009200d24e8c3ad21e527262fc8670937b118c488451782ea2f5428b49ad8ce221f24d3cb7d168e066458449a595e638ea417ccaf1b52066473b4829905220bc630819b188125f65dd8ad8925f3cd44978dfc92f331e40cc8d7492df348c7978df71e022454769492f86823b62492cd271e6a3c246fe8ed9122b038c598490985620acc760434986923bd2479c6d120cd230650e88c11d4208fc77945cd8d0a171c2e6844d23ed23ae4c789951ab123960f586909183091c5b8489780d20f8449245039c86356c1878e1886270c4c28189bc86270c4c55646b78d6e225a45bca450a02290244bca610a0629b23c5c5eb22761e2c24041978d3a065c587488992122452440c88104d2491a1a4c3491d46272464845af8b5e16b404647f183d61fc2437c5c70b9a186241cd0e51fe24b1240cc5e317651fae0ad816102ce351a3f0c3a110311ebe027804b1a011db649d847a8db726842d346d18b92173c30c46b78a0213ec53445e780a2012c6724565867e1ada237c9a71991052e055814b0a7630420a5c0ab0ba617442e285cb0bce15542ab87930a8102ae36886db01563d8c3b6927508de1db40868f63030e062c8ce814b006a15948fc91a71c1e1ebc0f48f4701023b944f38341116d11be237826d21e60eb443b87a08f5f080c329476d9ec616e4475476384da1e82378cc61134a30b2370cd271bfa069c72e46d9812a2d7a237c46f223e1b6236fc8eb12e60e0c52746db8a821b440c3853a8db32b1455c8ad9144e26fc1d186e08da302ac15d46bb979a2cfc97f45bf964e23aa264c5bf14e112b630683d2854f0a9c528892f074a282a237c97311d60e144fd41ff82b607fa076c0ff01da1bc20ffc1671b7103860708e3719d239046e08b311c49076e0b181571bd104fe15882ad19f904a64448330823b12b469c40eda1e211ca073ce0b068a3b8a055c11d015625f45f880ed0a1e06fc0d2897d12f23ddc65a80e724561a0a073cbf11d023e9469e816501ce024447982b10c2e3c8a076c113012a47742a6819504da119434389108157047407684c917e204a47b18cb5007202ac7bb8e0f1d023e94308861702ae06a40ce80e720023ea479186df048e26b2055ccb517e204341dd83bd1e460a0c09f83ad032a023c055819d1d0102ae56680ab1d023d1c902886e827f1bd40c791a301462442094c10d012a21dc8ee8195075a43cc93a40ed823a13247b180ed0d0632d47078e811f4a36bc0ab81291eee06a480086d90db61b0c35c879f09f604fa094ccb51d02039c5f883bb077a1db47918ba50506076a076c4c917e23d8c08e854d08de04a42dc8f7701da2fc2094cbf11ec60eec1de876d0b723c8c0948e0f1d023e946d78f471702140c28381fe8993047429d44ad9a6a150c6754219899239ea076c6111b5e3e240068e811f4a383c21184c3035203b410c83cd095913f66788dcd034e386a076cf231d023e947d48daf1f12383c07684c3048e041c27e41299e46)) (q (ReplayFast.packedGroup 6 0x13e427783ff0dee16ac059839506c619dc41844398d0e01148c14363872a0d8c2c042b5802206cc0d883cf036e0f240d2896f0b4600440f18325077e06cc8348867039e0ad427c8241082f061c29943c3867a37621d8cbe515a90ad61e7890d0da20efc0d981e3064a41a453381b70792073c02d89e7056a061c8a086370cb90e067668ef5055e346a1b4c2cf10be3aea1b1c3510b810bae0b3815f1b210ad64af85bf0c9609f43d789dd04820ad4175903301c603c469b42eb82ce05846c542b59e3a3c9c7608ef11e12127c339833d201d09ae07180f11a39097e4f48ef4848316fc456864b0a8e1d2c3b983951761075e21584231ead04fe1b48f608243438c23a8b60808b496408f403d966e1f9459c811e802349d40088536802f01641ec8792802300442998529030a060402d8539096e1a140d284550bc600f42ff86110902225c21c8651002e1e2c13586bd0f3a0ed41e28931239e0ad43c98a5b089616742d8930f010608d404f80d7024100f62f1805b0a6614e422a80110a52069400b803d08da186443186db0bf20ed41e28761126216749878ac9013e13bc0df8120807b178c02d8539090220a425484a70c0206140c08539030e12dc34283b5078a473c3ae83b112220a342ce826b011a157c4fc825e802f016c29985390022061c1c888288023004423b8536800300ec01e80011ac2359442c8cbc802314dc2d18533030a060402d8539030e12dc34281a50bc6004400b911b06c618841e98325072607040e283af008a164c2ff8327087e17dc328807304d60f0c2af879b027d01164f8829b0b2208c44b7899503362ebc6c040178a66168c008805b0a7206140c081870d0a0aec93f80170b2617fc328804505ba09ac3cd90e303ae0eec12e85b483af016c0d283d3072607040e284ef027f25bc1ff80b3915a15e452b838110d501160d28ebb064a257c042807101020d3c17581c11fde25ba00bc5e300b61b442c888631b06005c13e82a108ea01141dd85ba808b27c44f381a507a6027c56481c114f626544ee8add1526293200bc1a5064a257c042808300e202041a782eb046207044b740118bc6016c29c8455014a061c0d2837d076a0f141c891cf04fa0a64059829107621d743f28651126217e42ff93171b0616742b788c113e2004427c911b12961464118841715a2005c0eb90330d3e1c5c0228a5f1d7a3c147488eed067a0902022c9b10945005e0d186d50efe151a008c9f11182027c4f380110f6627f4819869f00de1ba4395801714a629347898a5f206a3c6200bce851c66005c70a401193ce027c4f8804514a2297c4238f6d1e323abc6998f3d027e0b8c187801094bf330c6bd8d9b05cf012c2f3404593ce027c4f8891b008a0b9a505c4ef141613c2529cf0d0a863c2a210c5430842106c7be498f8d0e4c12475c01500d20b8c819870108421c4c5558b3d178609045c6482f8bc621bc24047a9931e23aa30dc3950c3620bc3d449a98ee620be3dd868ba0ee25cc52e868b1351179e15890d0824320bc0908a4d0a8634ec6598bab1ee904862f380df080a39ac34984a30d62427c6768e711c760ac40904847908e3d043d7831f1f4529462a18f75149a150c09f87af21a127a66ed8ad71aee01fc77547198e3219cc3a646a19afa0664640464b8c9627a2175c2eb07a501168bf89f1013e259c48d86a10d3e011471687170b820d62350c91b0d4113166c98f2d0f621312517c3dd0eb119760da81b10cba13c2313c6270c5a13c2422cf991b4e130c7c146638cc628ba421cf071a4a3ccc6fd89151dad031e85381a5173a29cc04782b1018d197632184bb0cb916de56a8505108621142db4a479b563d0c7598b331c15039e213841b1f21030e04f89f107f629142a1917b180204747058ee301ce030a522c2cf07ba26fa520c3ad07a605ec5124a3f968237d251ccceb1c4e370c72189151c71289655a8a04940f370c2818e431ab601fc72d436382f6446c1b149959b8a38ec7228e29122a33b2475c99511d6056c6a14741875a473c0e684d31d760e2c8a0888b0c6e1d024f3c87313ce3e742128f80940b0f141a7832504da4bea4fec051009619346968cef1a5221a469845698ad2195a4fcc76f04651c0e38182e092cf259c73984231cc1259e21384211cc521ce21389f8813f027c43989fc8bd71d845038481010a42d215acad30bd60ad450289670901288601d803d1ac5282e337841283ff05940ff44cb899628fa4e9c05d09020dec38d86370c861cba418c3950b820db44e946f98ed61be4119866f1061281e5d4848093b702544ed49fd9c8227ee0af81631ab126ee61489bb19d127e621084291f0d27d608b8cee93db11d44f0901c93cf108c2158f848f7f1efc77e49dd807600fc6d247198e32392a4edc76b0e82051c0ca45fd8aa617f24eac04d009633524ddc199198926261e9834f03da0c92483cad513fa275408489da918f2a846dc483b95ee2bfa376c6ed1aa520de339839483db07b48a047c580ea01cc1b147bf9e5637cc68f89151d9d1eae4838d65061636123aacd1b1be224547664753856233da0f6c1ed23051c666c8819919291ad669089ed1be91a8e2dc8f628d332b5428289b88d131a0c4ec8a73078e282a33cd15105da4692159ced11e9e0acc69046659c8a0664647465d812a0dec0ca464d80a2) (ReplayFast.packedGroup 6 0x16c03c821f030e06940af9275024208141df83c9036628244af80c2840b00440af805b00f214e40fbd27508b9057e008805b00f2087c2e885390eae45442e693070a9a4ccc13e8081069e04d40fb83b5053241a40c38539034a057c487800104822fc48478b9b04090906483881b10b908167408f231f3e3e5c20d8a9283ef016c0088079043e17442e685390eae1534437928d0e52020c04291510302171c0c38307040a16c40a3c6570921043e5538b8f1bd5030e087866881673624721819b1e5901e603c8011034a49d4059812101860eb40a383c9036619a40878daf033e32d20a3c01100f249d4059845c82430f141e78682818702cc008807924ea069406183bf079206cc334810f12be07dc1b18f46821f3cb477f8d21192e031e1228baa81870d5c3b5801124ea06944ef868315fa2b341da8391048a429c13e80c705c606fc04d870115da065436381050ac902ce02d801100f249d405983ad021e030c1e28a25148205143a0410f875a07840f183c903620cac8a0826d0c6e190c087865c818702541e9838b1d7647747e982650c422fc456a8a4509921e2428289ed10ba26e41d18a1a8167025403c805b0ed60d5c95c8147097602cc1e783bb21d22e74337922d06d2360a059c0790022030c0e781e3077e0f240d98463016613e409040b380f2030c0d981e3077e118c02d92b90976051c01180110c4e02cc37c84a28187016c95c814700460aec1ab876b012a004403c9275034a030c1da839105220a645ce85e5121e090488d82871b064c1c3b585fb06d24984117843d0cde17f43248656850f2d145e48b5d17ce2ccc5c94241816602f45f840c3802201e493a83d30726030c7b188ad096219520afc15f02c62d8a0afce4302be356a090c2411ec5030e02d84cf077e16e41da83af034a3cb46c98df513de1e7c23a86c50f621ae42434079836e071c0e18011034a030c09083c524ea0a6c03c89df13b22bf4128c24506ca1a245768a731dee0cfc007847080f349d4061812107160dd41e281c704ca060c0bf8687036e07240e18011034a47748a88fd300f2020404180850bc611544f8829b050e243c50380010a3208f411885f90b22160c23489c708720ad48ec918b108a2f14128811d0a210ad615a85a1068a34ba21ccda31e6e3d9c7568b331bfd0d167b48f8d178a179a15acf0f0b423c52143d2290c4208f20bbc77702ee25da12fcbab1a2d094602585e71802144211eca39148a0fec0b6d17b023a150c7058ee3122a3d0a090c18302fe1a1c0db81c90386004402d888b07a604b43e2834f0d060c948d28a41140a09b405e858f2481030e0db81c9038e070c00881a502420f141c89069018605b44ef90a715da0cfc83b416d8ed604d40868087032a08ac047825f10863b247778d1704722162061c05b038e0724090839120d20f143b581b7038600440d286d925720a64148829b020a243c5038001146a030c308823d0ef6296c119825f10863b240b68deb1d3a3cec1a2871c847b184412880bc818741a451a829b046a097c0618a7b10860fec7778d1709f2179c214861a846b438c3a3823282430d5c3b581b70392071c0e1805b0022133c0d283d3025a1f141a78683064a118c04a91a52572179439e810500ce29ec09084950c021844432894708ca0ad456f9121007a28fc51a815724d2104c36486c317ae08f434982350e75093e7fc873b04aa10e2033c24f00cd08f606888c90e1e2f5c11986310d260a1c0dd8a3b047a3a1a090c683069e118c2f2812109470f7424fc775139d02f630080d108e602f2231d06921e2419a21cc5e525990ad615a844b1e9d097e4218b8f20ed09465ae8c0917ce305c5e4833f0ce64c4a0d0c74d186e0682110c65b0cce198a0ebcd471ada0d146c241a38cca362a0d0c6ed1c7902ce343863113b501762f1846d04421d82008c537002206c400881e103c601742f1805b036e02cc2ff8251106a1bdc5ea84ee8167004402e83cf03c202cc0d98a67036e178c02b83c9077e073c02d84cf034a10e424a860108da118c5fa8acf046a092c3ce849f26ca0aac4af825f13aa068436a877f0576152c0eb87eb21a203a40718c22834306840d180e905c21c0437e86c70d621e7c3558cd4893f1e7402d849f030e222c0bf81830f3608ca24fc5e30ade257c22583488873178c30c882f0bf210e2225c81b1352152202ec011077e128c22580b30022017429a81b100b614e40c383c9079e078c0f081cf034a06cc4b7895f04821e7427c873909dd017600881b100220f24059844b0c22016c2ff84a900ba18141df83cf03c206940db81b30872274c24f44a98cde103497085ab0fd101763ce87a102220172251c1b3059d112e2258536893f257c4b7444b80220f3c0d881b3036e0f240d2844b12dd11ae1568752889702cc02d801103c2488c0db81b1087220bc2538495039e14cc0c385bf115a192c28c85f30972152432c91ea88734c3c32742b58b7e22b432582b50be6196c1ca916c856b16fc456864b0a9215843b940b380220f241df81e30366469419280950b46178c83480b30243048436885a70f5a3fac2fc92d8816700440d983bf03c60c9483491a508d6178c0d881b7014a0f241e781e1039e069415a85ff087202cc0d186cf0f761a2c79487551de902ce2c981cf00b622b432582410be6))) (q (q (ReplayFast.packedGroup 6 0x4832030d157049e0f44128824f00c2002c15b80c3080e0992061c01100160f3c533910d0ec648841078abd0d36030c334890f051a3cb477f8d21022e0bac16c82e681871a6c008800b079e48843b1910d14ce478406142b78022002c030824f04a20f3c9108763221a40fc533845b0d820994061c0c3051b272c11580110cd20f74413826b870a2562128c3bf049f018434b422d962a2ba4123842901be0e64036903306ce0e141418345063e32c2060c5ff0c0a183a033c6010c16183a030c3c9002214fc93a800b06e2455c853837507161a1c2968189078e0f1448880c115fa28044ef828d169626d4214806700c2027c1168011082219cc2a18d5b18be1e9c24383a7074a197a116cad50ce61042033c9df048a429c005801104ca29cc033804b05624b5434c809f0822179c2a1840482db3de47b986731e65018629289b515fa277c1228b4b051a28040058371214e062c296838b0d0e0d9400891e10536018406d82ab10c617ec2e182e108921c0437e8abd11c21bac3f187ed06a20ea2030c29b02da074c202829b0852277c576804d067e01b47ea82ad00c105b6576804d0352101462f806d074e25d2060c5ff0c0a263a033d0a713be0a6c35d825080c3158c9148502802738fc1a08e20801749d400583d10016117400982050a4a1a0a009c3c70017004400580c108ca004a000c0610001004e060800b069e0c941dd83c500220254015845d0a4a14b4342801315c20f84034919522e6019c1278a2f1e9e2fe41534013869e0c9400887d900561b040338463145e004c7a7846b093d04b65fa854c8183002c008812d2176048205ec8c90a81010e31089608017004402187d90046002c19585e501f6258406093330056117429585250a5a0f9c81f910d0d0a0f24893919522e602f408f85f908d212a411683dd0c021d640b68f591eb6122c69040bd88ba14b4342800b00860cac00887d90046443493a83c9224e45cc8ca895b02a6179407d80c1012a14941f3903f05420efc05e8ae104d61d641ee83f90c923fd2135c27d002203ec4b0801313aa288413584bb2066045e7ad84271ebd02f6005801108ba44340218095065603ec4b087d924ea0f2429686850046449c8b983bf232a179429283190c221504210866f046228bc2624043802200ac22e852507ce002c81f910d24ea010c05e895f1e5a083c08b828d07ea3a946c98eff192e3d547ad845912b90a362f192e4828f0adc53c41178022002c05e903f221a116c021845d0a4a257c3609275077e030e3348d21018606b46fa404388ba149429680110016443493a86850bca1c848b9869b022e120c1e486db0c3a0a7c3d088e5005e04649a2920b04260efc35786710cd20f7415d83950802222426b881500860e7c50f41178016117429686850022443439091730a4a073c93a8495017a0efc2258668817b0f24005c45d0a4a14b4008854124ea1a1405e8afd0d06277c1da8391048a429c13e814721a6045c06f86110c0226d441b841109ba446c26d84d924920a6c2c4828d04622af41ca84010872002c2cd83510fc2266a08bc6830722051c498801121a609f457e89df048a15045008b4b022e4784274809f0822109c2a18b9b080a40ca0a3c5e50bf6217c2249094822f0a6c341839104fa2bf44ef824514020b8c38086e51696004433d90a721a624c40a38abd022e40cc250848d1081051e1c88011028e169c92c828c828f278413440bd88ba149429680110a8249d43429195012a1f64089829b028e1844300854d10ca47744a3827d017a0ed414c843d227a45fc00a8bb5138610643ca800a817b47742a686010c22182c3ec811300461a141e984a308420a3c0dd80bd2236449a210c9690ade12fa0a3c0110fb2044c0179195028e0ed41c89069046a09a635d8438828f00441e98147064a257c3108bf90575051e3ec8119028e108413441478c92051a210c5e50d0a11f41f08069123901162ff804480170b8c81987010dca0144025800b0c9a27d466042f98842259a08bc04d0096002c65d8ccd022e334a0ffc429084e27aa0edc1ff03b60be472044bb848a08fc74c44b987ba01e448944b1821a1f62134c3b30bca147c134935a8953104c2a084f309470ecc3199320890f1a3c49a447191fe241447e8109120111a67f4841288cb03ec19d445d80220642224c881245110e61ee88888837222448583a3073a248a1b1c46b08910d6e3508e36856b367c0cc8e5c85671dac167922d0cde17f214ec1c906f50a4613690f0850f0a4414e8df106823b32120cd8f19260664724416d8f06268a077c1991965016e2839032802303bc00883bd07a20f1c17482ef00b626cc5b7405b80220f1c30983d105de03f40b6867d079a0ef432380ef05d2183430b805b0a66061c294895f072a1c642578145261e23a20b6c011077a03bc1e882e9136503be143824102da016c29c80110c1a184c30b8603099e06941e883c7079a0bc417482ef15d21a0c35f81c3026a04348b48153056a48843938a6f163203bc214822b14f60c1c7a78bf905660a444cc430792e20d145c78307103a41221a2ce43033a3232183c6c90e2a2e3c1ad81411c150ad64af819517b62f642984291853a0cfc19e8dce850f016c29c853284830044102c2ef01f905b61de801082bf413c7a7407987f605b451c40118022) (ReplayFast.packedGroup 6 0xe242528329063a0c8404b80bb078e04143428195011e455c0734105a2ae178c08681050db206540518be2820b002c0e885390a5619444e486448177002c0a180b103920694007810d07121294194831d0642025c0a883c701761a140ca808f01cf243c5f38b2310b22eda05dc1c920ce050c0e181a5021a002c0e880bb0ed6065405189110a76139426b8a5b046608f205dc1c9028645440e181a500160744184852d0a7214ac48882810c8a19c42fc802f0c0a4be48bd811d18020ac410c40b18dea002c0e8800f063a0e240c8852b0c8a42f4086824f005642ec2528321012e150424884db076a0f1c48890670466045a007d157078e025c0a8800f1d760ed483383c501620694005838903860c948ee808301761dac11583dd0d32188403c40bb8016025c0588151001e45441e28ebb064a47742f186850a5a14e4295865108fa17e44d680e681630f1c1e2800b071242ec00583b5012e05440078ebb20ce0e2419291dd0fb2020c089920b0161003e8ab800f00160e2485d809700160e241da83c5078e277c05d81910a5a1bd41f3800b03a20c244888a01004e02f404d850d06661504248903721a502f657e90a720ce29cc158880f05f102ee42591e1013d025e04b8151020a440c8784097a2ae17242e785d502a2041407680bb21e23aec2ed8097017a17242eb847d0da20f1407381eb0ace2e2a073c1c3053607244f881a500160ccc00082ff237614e400b828105ae271c8bd811d1802243c2f38a4701ce10747c64105878e0414005838903de04da12fc42b08463ce20f7c5cf0baa172429288ec826f05440058389017a04141da85cf0baa172400581d10a4a14c40e392a100c21dac13d82cf0a7619bc1598fd106650416005810506520c7419080bd071205441e3813682db05d453a93370b1904de2ea85c90b9e04349a785390386071c0e48531034a175c005830901be0e640f792e5094e121441c8611138e04dc13d82ab234e054c0b68eef19063c9478f8039063d05b61c280df121e0b8438086fd0e261ac41ba825f06ba0cfc0b6438581be0be412f413783a200cc09b41ef8baa17242e7810d269e14e41cc800b03a214ac32282810386071c0e48531034a0e1436881ef1ffe0b3a0f7c27b03de01e21ccc5cf0b92145a1c2c731234d086606f821904be058c12282e10e021bf438986b106ba05b419f8375989a1aac66c421981be086412fcf33121e097c646421982c60be2082c0bd001f06940e481c703860f1c00783c513bd003e53990a715fa0ac410c8245001e216205ec151020a43c404185cf0baa172475d85db012e002c1c481d1005606340c8852b04f6044c9a286210b9e0ed416790d70b0e02f21b8c5cf0baa17245f0436786de2c0413d410580160e2485d810485f3091417082eba1020d62146c46d0a6d058e0b1828c85b31c0c38a42a788063f92082c5d70b9e17542e4800b071205440e885310056063413d81050602044c086934505560ba457e83b5214e0f144ef83330536091410c86c1013a120c3688b4b140214242f685a5054e2b3c33884e509ae0be454390d084332bf412290a701be1aec17087010d8e15945764151871e002a030c63d02324d3a017c6851fc1002e030802f0aa617142a885cb001603f410c400b805e174c320800b02a20dec2e28011155e0ef48c19007031214fa0a8c151005e172c2a885c50aa6018400582fb04330c948ee8085235505461c5800a81670e1448f402fa2ae002c030802f06560e2c07d82910022256c0399333221a025434386530a7e06241df82eb2442163c10940b18c42045a017c06100161a1c008919504ca0b64017915101fa0c948ee85e3010602041a78135210e0f4c1bc80c3241a14b40c4865108fa03042fc86210ec22b7c118893117f2086414d80b300f219cc1b38385140500be008802f008b149429f402f80161a1c030826d05d6179417782d9012a0044013802f0cf248844c490fb0232163a017c00b0d0e018413682eb00224654132865308ea0bbc13e82d9077600bc8f081131f8e05440228bf9043202c42a18b508163027c4f880b0808b0ec4059402f8776002c343806104da0bac0088541232a0994329847505de09f402291a5010204d414d802f09b6139c1ba836793e224c40e980b19cd602c2017c3bb00c201148d28081026a0a6c005868700224654132865308ea29ec1bb82ef04da0bac4f8854104fa0b64017853f0bf217fc5648adf06ce0e641b880b307f61ad4214819b1afe368c01f90328733002c343865305de0044136854100c20bac1bb8045005e14fc1b3919504ca17fc1dd91a5010204d414d847504fa24c40e9837193e239a4058cd5b1c4e33ac71c803b0b0900be2f285a70c1e00bc3489344808b0eec00583770d0e018413682eb002215048ca82650ca611d4177827d241a14b402280b106ce136c1b8837580f200444a44371921a29ec4f89275053624c40e9917b1cf240cc01d8d5a86cf15a429042eb92aa153216cc00b00c200448ca826506ea0dc438f838b078a454419291dd0106020429f90870a4a19442fc86210462045a15bc99d132e14044cc428d82b2059c6e04251a5062bbc5b6819f1655093e051852d031d045e35d84b880c3045c03086410ba6002c1bd9157079249d4107d24b16f1045e061800b06e20efc34b40c38a4a)) (q (ReplayFast.packedGroup 6 0x1a401f8c19172a2f2c60681c30ce6090a035c00900d5013e3cb8c02801348ec003c00707a2002400385d30aa2171402782a50156045c55b812702a2190408b83350ba602ec4af83bf06f502ae027806b8c2205b2027c5cb0b8a168c30c800701f600242e98641079e0cc492c92fa80130f24003c04f00120944003864100d6072c19892bf115501ae1e68006809f001c07e82ef000d00261e3800780d200fc2e985510b8a013c05580b1054a094408f8117025a2adc093815112ee002421280ad0ab62bc459682e302ba1bfc0038a92801305440348b9716922c2c8b8823f0012057443683e300d502ee2a889770aa6226444e889b0b2a45c2058c04f0b9617142d186188157172c02791570ba602ac1da813704960b4405880bb02171d7429940b1809e172c8ab85c50c32168c4d340ab8b8a172c02786190b460f140a780b10a65013e308816d0c22455c319863f0aa2154c02782570b6210fc219927f09da0a04055404f809e22442e992fa809f18440b68891064a042c1e283b504fa013a05dc2f517d5013e05d861122ae01a401f84c70536165c02788eb1771042e2a88557021504b62e985c5054201a41f085510259045e32085510aae045c10a414f8ba619042e2814e822f045c19841c380d215440258b1f162e21a4588417797ba01a42a88c1916120a145ca416d912e14da0afc5d30b8a0a8403483e10aa22f645da8c1517221ed454d415b80d200fc5bc8513178d054613f828315e1053e19982a2826f01a41f086330c7e18e42a885570c56208454f4133847608e45d6412d96ca20cc4bd8976824f01a42a88af9171220ac5ef411f815e2da40748aee822f01a41f085c50aae095436b40bb817621fc11f8b86817b02f450c8b7682170a642f6410584ae0cba081c6330c7e20fa068c29d2139030e83b897320fd02ae31f8633098e13c493f923d232a02ac53f40c18986049a05ec16702ca2daa05dc87f175902c62ab85550316119a055c9c51649013e027804d169d01e608f8c04800b00140e18005001e002c0e880790d0e42f40a7869c80f3003c00280790113044c3ec4079a17642f4341404581ca02c2013cad50a0a2602002c027001e002c04a80ab05fa00140e4817f053a250c910915105224774038861522ae163a002c02701561a1c986800b05fa025400781d1008a043443b8457049e14ac2a084cf09ae139446483fd234e47e42228fd10112021c039808105223f4c13e85e5041a1edc2d883df121a0c644f8893122f614bc171870100f202ec0e98bbd000a39bc3538e42817745ec03c811d03a6370c7138e6f0e8614f2022c045001e002c01b84450d3a095417e83bb03ce39fc910915123ba084425985670da102ae01380bb22ae003c05580bd018102ae8d386d925f201cc29c80aa8183071c0e4800f001607441e991bf23f20d840af80c1025a022c29c92b901864d145a28b7b03362f6a061c00f0576057c060808b0016136c337917b023a27941588369093d030602b836907ba0e5440288010266200a05ec2ef16dd02ee0138095001e002c0e890bb032206341f391950962008c180821d161e0954045849113ca0eec05d829516dd02ee1b48268811713d40a5406782b640ca017c57710a1009e8ab8027079a003c00581d1004e0bbc174808b00ce030458c86bf142202f408684ad0c06184c0178ae9065e10a423a80bb1262030c5fc82cb099e29ec1a286bb04920c1a061c14b00b201cc312867125d502ee00581d100ca135c05d402f8a620bfc17e827b005d030630b802681170ef4013406d86da22da013c0bd001e009c8fc83d280cf2dec5ed819d160d009e05e810d001e002c0e880c303921bd41dd806701822c64013806d05fa447c197847521a6022c05584e5244629ec165822c8117135c2a0406d801e030c58a80bd021a072437a80c115d2091c0338b1908521b4436d8819004e28041dd83e70056063404d81030a820ecc15585fb05a6218c17085e10e0a1d7c036822f01a210340a9817507ee0aec40f811d00961a7a036cb1515d20aac3af8b190116089c20983f7138e207c0368ac702ed0346046840d045d02f600791570d05003e1e4800e803f131c94d820e803b01dc03a85f6801f007c0e183c7001e18cc00581050c820f141c785cb0c7e171400e8bbf0c320ccc20584f317aa4a9a00ec00f076a002c082801f07120f141c780d10c2213e4064841916ae125400e85cb0ba6154c2ab837d23ba071c16a8bd1046615143b987bb0d16453c57d401f801e0f14005810b003e190414990bd0665007e082810b09ba003c1da83c500160e2418485d3098e42ec00f80df2536027c05e89de8217003c08283c500160e3c320810b177e0ccc1e386330b9618fc2e28619081613cc0ba83268217003c005810507120e3c03483e10ba2034421d90bb23ba042c17992c68217003c1da861100160e241c7806907c217442a8855706fa42ec8ee86c1258e042c0418211125a2f440e9888f08e10416007800b0a8214ec1e2838f0c8204145df83330aae15543c9818100e604ba082c00f0aaa002c2a0853b071e01a41f085d10aae1e4c29291dd00ee01c4963400f8792003a073d0231742287477940bb82da19c2017c02f269d02c62458a1680fb01f466f4097809e012c48d8cfb0a8633f2007c0b103920694007810d0016) (ReplayFast.packedGroup 6 0x202c43d821b104500be113802e84b719ac2f840ff82322d4c0c640b981fe02e212ac1d10a1a034a06dc0db0c1109467338d2b034e380205ec0bd1355093e5cf802e816b03d405a41c3838605b208ac11509c6444a0b3c42702ce1a7a126c011114d092614f89a114122202121c11303624412093d307024e3aea11ec5431e8908ee4af86a8822b04548424235849a08d2101c2ff040508d623a8674845f09bc5f9407b855201ea10ac70b042908b611688a910a6230a116c82d115e0e74451402f87de20340178932844f2e7c20d4219827642dc834420384060cba10ac6610935083e04d855880c3313c0cc8d4e800f001c03041ef800e0dc20efc0071379001600380048397001c16e41c3800e263a0ddc007088506a6003876c82ef001c5ba4175800e23c2076c00701d905c6003891080f3001c03c416d800e49320b5c00717c50596003888282bf001c43e415d800e4d3a0adc00703750196003806482af001c3524151800e14c20a7c0070ca104ee0039172826f001c8cc4133800e1102096c007268904560038114824f001c89d411f800e11ea08bc00708e5042e00387b88207001c27240f7800e135a06ac0070bb1034e003864481a320b445c40c987760cc2059c0b3120502f6339875a81770e2434e40b18356378a057d22111bd02b652c838312fd02ae3be8706813318a4572407788de357203ac31f00e7441c73e406f81ee0352035cb29043900de1c482fd006e0cc412a83bb03ce43b491085c90dad01a60cd8e7680ab0ad4651404f8dc608d200ac2f7002900260ab8008805f06943f0402782ce27ea00fc38b0ec5007614587f080370bf4391401587460d1a004c1a90275001e00e8007001205e428c832708760ee2003c007180e0024034803f07c2174432085510b8a006c58d9111003e305401391df14ce04ac94d8817061200545ad838f009a0c7c1e5815f25162f1a013c007182a01a41f08b1b163a115460380090ba217142a985551686130c0b0846917ee185c03592dd01a5007e03483e1000e013a00dc007180e0024034803f005e305400d8a6725360c2400a8b5b009a0c7c013401b800e30540348c070846002401f8b430986058400d801f160a11645ff81010c2e0f3c5da80ad24da03a442488db12da453457584cf001e10540b5923c805f001c603800900d222440178b0500aa2d0c05a929b0f920aec081806f0d6d0156003802f160a01a402a806f88b218445ff4055800e301c03484c3005e2c1444880090c6618fc53188c50d6e067c5ec800f02d613c2017c069000e301c2118009007e458c9838a9d04fa0bbc59080d316862ed4025816120660914013c3cf178d007e99980098012007603980770a320072004c00716f202bc00f806907c213d4310911b099e00bc037808d08762c742a98551000e446c4528c15004e2ffc0348055001220941f28499119d01be0348007114a3054212803f0aa6155c0a9817502f605bc5a18bc716b6041c12481df0682221a02ac00900d2154403788ca80131884004402f800e007c88d88a5182a2de4057806907c2154c2aa802f08aa2c745fa84a702a605ec2098bc717ee09242d0402f803e0154003911b114a3054310802f00134be40044055800e007c88d88a5182a154c2a88069084a18841f086330c7e18e43158aa9154a1ed42cc8a9f061221240038b79015e236c02a8008805f15442a988d6803f01a41f08007003e2c6c22a85530aa200bc013925f16f2301c057816501922fdc03584c324762d0a035c00700d2168430b82471769007e017801f00d501be1f288ee803f001c2a98551005e009c92f8c07019201a4319863f003e13ec261836d07ca2d0c9938aba803f01a400385530aa200bc013925f16f2301c0648bf707ae01440b280af084a00fc30b8bb5048e01bc39f872b07d6007c267914d0b2a102200fc02f000e154c2a8802724be301c0648a911446140400f88da80d7001c2a98551004e497c5bc8c0701922fdc0288165015e01a4212803f0c6618fc00d86b70c2e130c1b684f3176a2d0c12182471f8e2e441848055a516056a017c02f000e3052017c00700d20f84017804f8c222c72017c611000e497c5d185530aa215545bc8c0717fe02bc0b2802f267e10cc3cc84cf04b602645d381330b6d00be003806915aa141422c8b050c6618fc0178a8f098e13ca017c00700d2116458284c71445007643c801d00b2015c02a80070aa630545d38bf7144600ba00dc5510aa62992004c007234a083a003c00700e601dc28c8007009e002400d404f803a016402a86330c7e15442a9872f0ea248f442a884f10a2165460c4009800e01cc038807500ee174c320800f0a4a0344004401b90f2007402c80550aa2154c3e987db0faa1f5c2ca89208013149400d400780120f440048617009e001c004915724fe0bec1de82e905de1b7c40d8bce809f0f1c0044007800e455c319863f09ea4a9c218929b09ed0026003804f02e2002408590aa801327dc003804f001201a41f085d10b8a224405a875d0a6a1844240404f800e01ac94585570b8a00242e980ab054a154410a83d30ebe02c429985d30b961d7402740b18aa2155c30a406b8012174c2e280ab054a01ac8ab8176815701ac00380ab065204dc04381348157001c2e285cb00d6455c30c878d078a02f4004811f0f2e)))) (q (q (q (ReplayFast.packedGroup 6 0x19bc5e940ed81aa00441e783c903c213341b5817f030e04c429a83c081ab06dc1e783c90362078494e83310c6e12d205cc33f02b20a9a041c27f09d901ee2ff860501a9019e85b80f902ae036201bc037079e4a7434e4037806e0f84343814b00ce484c03d853506f2077a03dc06724260f8401b814b0c161804294827a80cf0f8401b814b06c20d7c17d8536808f0d841af808c806f0bf401b8e7f02560f84343911f075a421c30086110c160eec0b8832f08ea488c4f184ef056a483201bc61706f204ac04182fb01da0744843827302160bf4134866f04ee17bc13682790b920f84855816b0c22011c01b876109de050c00286bb1129011e05c81d1021a0c8c01a856d008e22540028b35051a245c033834900f6385c5608e5e80f70674651406780f60d8c0ce89af1909011e06f8a7b008e28ec35d828d0286207c4e689ab00e610ac370837505ea074c0b98b7300cd05ae8559212810703b4095808303ca46fa076c26d075a09e413b827f0bae02bc217817f01da040425586110305056e4848d01055a343a076c5cf0d0e09b41d680ed04f209dc13f85d7015e10bc17e8187034a09cc2f7812b044e46fc17d808d0c2214d407c83dd114e2c540028ae91a7a27fc65a412b86c2021c17e869d065e04ac398860b0c021a1c0ad86110c2e007c1f282110dae0a84146827902d50f960f5814f11150f8617e878d066205ec3c0410584ba04121ebcf2f033a323a1bbc13307ce09521b5c01111550466198869d0fea04642f0816c862304a445543038f623a741888f2c849b0a14181808712b60eb40c390fb0a660932181c28501f609b497d9333012a0efc91090f321f646c43178305047a406c01a83f10bfe4cf2126c2fd06060c1407d826d06ee4ccc96e92fb12b605941b589e104990f061e08f62849b0f7412643c19b5e0c347a340e183b603843df819d086a32046258c29162631ca1dbcf4b1e4e384c77489151a810a16136934682e736ec6228dbf1b8e0a146d941698bc6120205ec4890a3902ce910802a803b24c41e8800505de00741e38b6f0c2e4be45f8401d840a00741e8800507ad007649383d1000a0ba4179801d04ce05cc2578fde803b0f4405e800505d20bbc00e893d02d20edc1e080b30dbe206c7a84169817a0f4400e893d002200141e3810d01660ef417482ef07a212b430183e081670eb40b4401d87a24be408680bd000a0ba417783c7079a0ef430186130c1a185c09f815101660f8417e8e7f065e00741f1c2a10a6d05a61e882ef01fa07340b48227015e061c7c9853487c305440f982cd01a9070e0a887f9038502f61e8800505d206947ef83e1217a4be403982ef01fa0f8c18480bd03a628ac6308039079a184c30b875b1356284418f40bd87a201cc56a83d1079a184c05e43e3a4ea0f861e882ef000a03f41e883d7878e20a2012c0251cb90f2e881832487870434258861c8773309462481a718ad0ec676c8f09055e349a1cfc4bd07bd030e0618a5c867b0cf445d424f939623ea092c125073d05b637a816c816700440594161834a093a060c16101810c7620e831c8217175408543a9837e1f1a1a4c29f06910b9e07182e6873f360c2f5403d807a2b3a0f6c38b03d9056e0ad80ec870b258c507837f13ad0cf62918a0e8133026457141d783ae0cf46b783411a910cf619f833d1a89043e0878384873b1eac3fd43998d2a3d421cac6310c7613c21c2ced7021e37ec1a08f3283fb0cf494886ef03f90dee370919519450dd61ba83a5074227021bac999074e28a21b8c3cf066107268e289cc826f30040e48bf080bf04dc02f40af82fe02ba00dc18b00350da688d926282d705ac230881886970eb400890f30c29060e0c182a10c290d1e65987cb1b590d1609687d880a7014c7224321978238ec0748c60863b109c2158f8e8217173c2e480f902150b961d5911f05ca0dac8ca824881ff13d45f84015802a03fa12ac01504a908be00a822e815f0054057408b802a022a18cc0150fd10c1e00a85ae832f00540cb414b802a052a17dc01517e90bde00a8b0e82cb00540b242dd802a253a16bc0150de5006e00a801a85ab005430f42d3802a1ca202fc01500bd0b2e00a834a857700542c74289802a0a2215ac01509250ace00a8606855300543c942a5802a1e3a151c0150ef10a8600a8766852700542864291802a1d3a145c015209909fe00a873c84f7005439b4269802a1cca11ec0150e35089e00a870c835300543844035802a00d2046c015011903be1bc814e80e306a408b8bf0802701c4551801280e3231c6de405980aa068c19f83c280af293478e4053847a3d02012cf750a863dc2011c6710265008673e80ef1b59005613d87df004a00544e88010802b09ec012882300a60994405888d003e20f494687f31f9e008443d80151109008601180210bf204dc0c740158f821c2c3e1879123020054438855d1021009644287ff0fbe01c40108fd300a609ec132880b00b2009444685f504d200441d681870712216c41183a300ae089c52d868110ad015e131805718e23b3414187bc84d32234029827b04ca202c3f983a7110a196c2fa87ff00b2015c012827f0c4a09a452d840f0b2621c442b86370bba188c3e187870ad620441c4854e84ff208c3f987ff101621ec8b5883c84f715d4446426980b2015c2d28624844f) (ReplayFast.packedGroup 6 0x3f944ad80fb10ce1c440bc8d2b0d72030469d4065801206a4022840700ca02967a88df7035a348a032c2430013133400581a903be17ec86980a5001213340228065115a192c304875883bf133400580a5001206a437a84cd008a019411d85e5003a05441e190c50b7e074c72e8829232a24aa032c04500ca1e8c8ca810d105106ae4d081ab053d0296052800b099902961de80090352133402280a5096202248ca89cd141a01dc11d803b03360eec13e8ba514561d6c13f829b0b46091448389f11cee192c24e9032814b077c00481a9014a13320efc3bd001213344148009035200ac0228fc7026a2734043823b26860f0a0d5c5e9042502963d183bb021a065a049c1910dea18b431a852703bd002693a81a90126434c0d483b5003a0e442f2800900561bd484a85fb10be08642d384d1066e192428a4093814a133400583b500120e440d4804520d2024c03b81d30332293c4df839b07710296266800b076a00741c885e503520f9c0228113075205b411790670c0247140b0802512f9024e4958054801306a41c88299232a022425880a504fa01141e283b5012609dc022837b00ee13f4187892b0356002466d41a9802213320bdc10912c9046619081a305f22692072cf5107920152022c11906ca255c494866712a606a43e0877112821fdc48f85b3128224a40bd893703521f043b887c30f22254c2f1801d12ae199c0728045129a46044a885f90c32164c832893c808b03941c4895712520e8c2fa82ab128205ec49b81a90f821dc43e187910df6254c00e86670fde15743248903127a0db43b489510f9e11e41319065069a0d4c1aa825b0572164c05d80452262123c76e41a992ae199c9a4893882f725044ab893d12a62a6449c415b80ce1922090c01107120bf4876801d01ca1b4408280a102fe48840c3834b0a6616b415d831922a20f4c8fc8120829324c42998bf082870094158812981c633b208bc5e1022d01460d2805081171a1c045401b871a006a08cc45f12ad03f61c5823281cb0e2401b40db84ba05ea068c451073d02ce0a487ae80a30aac06d404580a20112045c38b05c901967278d2303563d4200ec617077a00741e883c7016614dc045893100ca0bbc17480d117e23ddc257859d079a184c306929b044e0c44116843702b6488412940d18c2e0ef400e83d1078e02cc29b808b05de24c403282e905e20f3430980fd1802046494d9275046a034408780e511690466094821481fb14dc49886b309ba136c1118231021e22d445c80e5917a22c454c88b28167185c00e83bd078e019405980e501fa05141138373015e133207ec06501ca178c1e382e905e60ef41e89317040a120c8eb80fd047a0a7207ec06501660f441de82e905e60bbc07293170a72178c1e3801d08fe120c22783db032a1dac086822911561c9c1e6815a81cb02cc03283bd003a0ba417782f105e60f442999157089a03f40b484af030e051413388bf045a10b47b540b3878e019400e83d1099a105c04540658c2e24c400e82e9077a0f44032829522ae0194498801d05d20ef41e882f5180101961e3801d112a0ba41de83d109ea050c26e80650a660392032c4db077a007417482ef05e21a1403283cd0166180c08c82f50e4e09ea0a1c01d077a0f1c44a82ef05d20bc417983d112764be47ef814301660f34301811911561c9c13f815b022605bc47185330a6e00d40d48268852f0cfc7064229879a0bda10ac931045214e40c38214845324c42998bf91802093c41688ba842b04fc0128215062a08a483f8384852b0bd40124215842a25fa13fc9cd0eb60c3403b4215842a280a13dc39d065a22aa0cbd19501361a0c0cb882884f30fb41bb4197801614940cb414984f2003413d814901021b9a13dc1130019020e7e881e90cde1dbc0414279837e003213bc1a521761aea134d30f073d08fe25b8685238a2e640b78519214a0372119c3d1049905666a7819f1bed05560ac81551b150846108896282670c4c498405f8266272402f4229862a04241c240d181a223e210ac37f14b104560e8811483ff264c0d741a783fe069c18e8f9c842302a450940d381a648dc873857083cb313c0d68c2c82f710fc0bd808c83bb10cc0ee41df868a1a0a0d3c4290856107a0c1cbf90a4a04fa0b9c245047e3a7a0b5c7d91051056e1818b6680eb01d43ad41438c0618340a841318f82069c10a412b8092443208bc56d0ae616b48f4410b85b20d72076c22f21e1024e0498db919c206b471f40eb8b160d0c114876e81cb3f7c35d40e39a6e150c69d40dd830a095205bc363070102c60ad83b0812729540d380b080c7018c0498ced01c6185c71d409381ca360c07580e5012603745bf80b701d603945bf85d7024d03ae07285fb1b0503961908c6101d6185c73b40b7822e02da031c0631cee2e1407280eb18c2042c15582c1058638a472e812b052a0a5c70d8e4f01da391418581fc8257039473b80eb1d763182085ce7701d631846c180e5970639dc0728cec81db0f345c2405780ae38ea06ace3b033a3212024c1b701aa00441e480ed02160124266410b83c607841e881b107920efc1e780d50022229c1b581a5021604ac116815b259602ba095ced91ea23cd46fe89251e121f3406b88d91b3d042e23a810b1ea23cd41858ea8821708b4057922102fe00b4119822b13f2)) (q (ReplayFast.packedGroup 6 0x218c30c85f904621b4400883bb076a07043fa829b14f609f49a3847713ba2b2424a89f1016640cc71d8d8103363c02059c49d020d009e0218495050213d4013801d00ad009e24a80430502042c16d80cf01e213d40c3805100220c242f180bd0c3217e43e780c3004a0eec0298ac9004e127c28e82590d1a02642de849d0166207496940bd892a010c140810b05b6033c0c3844d0d0a164c03d8261018602f428e8893146629643d2849e819f0144008844d075e0f4c1b085e303962b6c43180cf1d760b740b4410b89ea0a040c3805100220c240218495078e0ed41e28057004a014c07885e3004e042c155886300ce0be42c98339026602f428e82590cfe302c3b2410b808613d414083b5030e125407ec0c30049009e0b1929b004d010e07e818700860a040e78107021604cc2a3410b8ee61eec0c9851c820f1a3426540fd877e010c2a083c9253a011402f83e700120f4406080e5879e0bda060c02b008a0144050809501fa0302021c5250092011402f800900860f2494e824322ee0dc2021c049008503060b08398817f313c1a08c7681170144127806503fe26da02fc3bf001700740d2800b00be0e241e990db011601bc01b408ba23e434a037c00500a1017e0d280bf013601bc1e281a500a2003c05f800b0d0e4654060808b01ca017c08340e580a2003c1be86050bfe070c08680e4820f3dec79a8051020e45a402a4107804a2b543398f74817f002c00d81a5011602fc1be8051001e00dc84390bd01020c9407240bf801606941e990db017d002e1e7801b0656042c02883c90116299c005839881830e240458107214e014205fc0c1006d022e04580450726014400890f30241022e04580be82174a7405d410794d604d207ec045012a026c08580fc8183002c02840ab878a20a2045c051020e02ac091808b0182447c08380ab023a14cc0fb411d824614fc055c12301560112083c123008a0474055c0ab020d048e88f801100a104761c9827307a2459c1e490d5060a063c04d810ba21a07e2083cae7074a28ca060d11f00a2004475d8b59223e0044022853f018103f60d28051006e42f441440bf81fa02fa055c01b0156041c139911f00a2260c0ba8a7913962b647d586d30e8a41445464107815602fe4e783a1146d02ae1c983a7074a267c00e801b034a0144139911f04ca411c0ba9195245208444eb8963015602fc51681fb001631b205fc5e102b502ae00d8963223e275c139801d208e085c51880ab145a17843c2815721aa002c1e485290d96289a028c8fb0216011408e8050815702ac2bd40519262014447d88f70cb6234c2f9901f0f861d2409184cd04e609940ba80bf21522332028c931020e1334091818b11f6042c02288d3114e434c062891900a1041e47d88f70cb6042c02288d30be6407c3e1874902461334083889f0756229c45d911922d6233447a85f901dd048e47b88fb11ce2284469411d874a22ea085c4cd11f622ec333818711ce234c22388dc820f006c266410386f207ba003c009000e057408683308203095c0fa40fd874e0e944cf40fb8b5616a404640f78c6e46cc8fc833481a7053c39840af9e9a31ba033c2450215017602e882e80bf182c033403781821b8200fc0570a4a45ea00dc01d0036007c008827d0112022c1268285232a194c23a9275001602cc0088045006e33b46ae80631c7638a401d82af0472048c74087050b4639dc02f90db238a39140b38e7c80bf03043708dc507761d6c13f8341130900de02281d31261007e044801d049a007c00d88ab11760d4447b401f803622ac498801f008a0224136808b05ea229c00e865308ea1e848ca803700be0d9413e8d0319c2344436e81d505c61bfc392838680bf031445988d511a20d448a18131037900de00f808b0ca611d400d834f0776022413687a1232a00742f2808b114e450491080b103da02548d28305002a455c1f88be902c9007e044801b04da1a1c1d680fd003a02bc0bf914124420bb41e9862f0c6e190c2f286530f4207b410591a507e2034c2ff81648037007c0c4801b0c6a062c4e8804504da0e3473f83bd223e0bf40e883090d0e09f40f383bf0d3a08dc10182a3217a11d401a85e500be00dc3d0807b232a243453d89f101f61494002810301ee229c49881a703b604748bd9033018a1f4207dc04513564b2403a84ef007e0f64128401f93a20e3417e81e70d3a21dc00f4089871e0222060c4eb125502261c58008809f011c0f181e10bca0074004838f142a0cc418c86430602013c50486db052210cc14583de809f00241c78047003a1794877804f0362030c6c181a5036e2492023c009071e0224023846506620c043ec4047811200241c7903f0f4209bc0608101008e0f9c17b40c18bca00241c7801d13421e843ce820d04de0224886903f21de169c1e783bf005e16c417b839900621e6c2a04089801200741c785e507850196135898a801300241df800907921334005800907a206a437a806504760224060869b25ba0922044c00903520f9c01581910dea26340898089045e0acc09581aa81830194266864b00ca00241e88a67099a06a402280c10732349c07d80c508c61d62060c065099a00241e783d114ce06a402280c11bbe336c0ac82b103ca1d6407d8462818301140d681551992343c68c819f061a041c19f8d3d03ca) (ReplayFast.packedGroup 6 0x156415580371e123bc474a81fd1d8100de00690d1006a097c7a2403580ce0be44978507052d00660028013039a0eec002801d006a006406a8f00806b0434002801d1262065405180a1006a4be4299814a806b4be41ca84ef00f605c45f8805d0a690066086803525f2001400981cd072624c40089329059645dc27791b3003240444f181368033007400981a5000a07341d780110f9e03840ed81850d0a037c49883090a520134564803706de05c4029805d003202bc33983b6806f007400981a501c229ec0ed8005039a0ebc06f893100220c2413e85e505220f6401b80b9093d013603d8105086604440f989f30b6100d600981850d0a00140e683af003a037c49880110612069497c81db029614a401a861100f6218402981f301c2091413e82e30e021c4c1ac835d0a3604240364035803a001497c814b0a52076c00981850d0a07341d780df1262004418481a5006a05c414681f304fa1e7423a8a7b01c2243401b8abf017213fc40382de806f1f9c02d4035803a001497c814b126204fc36d833d132201ac05681090a6e01b402e82c48027002c0098037076a0eec01a40378016004c08687a3217a0114002803680270014005801300ca002437a804d01260eec042404d876a004e009804500ca00dc8ca80aa8027002c0c8804500ca00dc8ca800907ce026c14981d106120a6c0d18333003a24c40e98e3b048a01cc155804d00c60be41cb83a5002604e452584911fa1013600e80451c7600dc8ca840506f639546de80e9009a025a039c065008a00dc8ca800b005e0152032c00b238a0ea486280a30142019400586f5003a419c4988171005e0092032c3b50016044c0b5400b808a006c00583b5000a019485e908701020c944144065808a002c059800507760ed400e80c500ca4be415f875b141a273437880df00e609141418039033a0b8c51587010e0a1ab40b389ab0c2239da032c005008a002c1dd83b50166006c05d819700c90316002804500160eec1da80b3003646541e580bb00c901de08f915080cb273403b8065033633b406289b6814f00440538008808f002450a85d50bae04ec1378089008e0c641e783bf009e0cc417b8643085d036e0a38211015205ec4c140b582e6434202fc3bb05ed0056022805f0012026c07a80b5002a0cec19840cf9076090205cc0e1121a076c05c83d7037902e606f80af94f60d7438a92c31db6380478889151a5501d61158f4f021e0cf201ac00906120114498801d000a074c1e981030dea0f9c01584b1021a1e8c85e80350de228ac06f80a300724b2403d8074814f017c022407580ea26aa020c14502a6180430886170022074418481a5099e24c40e684d307a6167404491dd008207c416380eb0cde053c096853317ce2edc5e480b916b9010615580110612069422a890d05a209c402080a713be14cc2368181055203448988a4307aa0ffc06740a780220c240d2805912c60be405381d9188a02e462b4041921a0aac008830915fa01042368a4301b202bc6b081fd1ad502be0088309034a02bc03f81fd1b9103664bc8e2c819f033c4c382e10e021b1c39680d90f3e075c0a040d99bde37941f48dca819f01644b18a2d05f2029c0ec873518a202e440440bd803a24340a2815300220c243668a7b01be0ed41d7867d165e07cc0d0827d20660b8c380871306ba0d642cf859b17fa177a04bc01d012e434471683c5165d025e96990d11c620cfc6db408b89c61384068802280df010c29b406b80a201ac4b540438006010c037406b870628f2011c6850a4e0372001c00300461254021806a810b01140288279012a026c586406b889a011405983e70012149c34285e302ea17ec43181ef04ea05b48628015010a00dc8ca8169236e01aa042c3bb076a09e2011c0850006010c01180450766143c8698036804702140018043092a006c293804500a224c427a800b03a603bc1da85f9027e008c0454085800601140218051092a021404b801b1262002c0e9801d01de0eec1da82bf0bfe17e405e80cf0d3a42f497c910309de0c9402e40cf80a2093c03289b7044206ba05ec0450392060a04bc0450d0a125400483b302c2011449880250c42045406c8036810b000c02280b307ce149c0218495012e431c1d480850c42282a059c3ab0015025e29380450d0a178c132817510c600241f381ef04ea09540ee90c509de00dc31080db076a0bda001c04300a2113434284950022061c013818503020074001807b0bfe025c1d78177055202cc26a81cd047e0b2a059c13b037e027409384c102d21d841f8836909dd025e34280270302113424a80030bfe01ec0c280510022061c02180b30bfe1a14226807b012e24c2059d2f92236188406d836701120a24101879b24c5025e0c280510022061c2268685059603f41dd83b5265207cc07b8111037500fe0c2844d037e035c6c1862102d20b2c32740038bc624c4013801d0086125430c88630bf202cc00181bf024a13ba001c49500ae03c42f186190bf2218c0288011099e061c18481a501fa0eec1da932903822b24029863703b613bc24f83310ec2017443987cf22060c9413e82e305d60b8c38086c7012e40cc01f800310ea04f410d8dd0816712542f18863004e06040c2805100220a8400e8931030e010c22692f92236188406b80b3047e4c5a059c4950bc6))) (q (q (ReplayFast.packedGroup 6 0x1c04d8195021a003407c853317dd0036007800500020522003c003078a00043b58357001e00144988013034a00740038b9d011e003402b80530286091477b8128801b003c00280010ed6004c1ab8007173a0284051893f02e1001e1da80028003000c1da800f000a001c0098181000602240068001039a027400a860101a604ba00ac00d001e004c0028001039a001c00183c50012003c0018089013a005400981810d0a0ccc107817103d2114a00ac6850c6e190c16a817080030024001929b002a006418b80008033000c5948008802b003c0098015001a00240028007030a0604001808903a20fcc041846d0e624c22000c00d001e184494d8013037e007400c82250bf60aac001808923ba037c0048005000e24c40d283090c6e0c6c0008025003e4c2404381f10b12005c010831313750086014800f013e00740258021004d00a61238a948043012c00780050026069417088590e02024401081a30d5a32e2013cca501ce125c64e401f8012003c0028013000e085c1658e6d07fe007a012c0df01b20d6c793831f009601f200fc0990afa147200cc0150a524a6c0068009001e00140038013030a06043428003011200641b3817080330534165910e802b4a6c0078013037e000c044800d23ba001400e90a714e60b4c79182b1044a127a006c00f0012004c00289310006022400e830900ae00941e2800d037e27c40a1929b00a6091417086fd0d620694100809f0076019c00a801901c60b9c066849d0a0e3e6a00cc053048a2fc46309151008611dc673896705cd00560cc80c719d90036498801d001e0024002805700060f140298245004a004c0d280890612073475d800d040201fc62781991b8900360078003011200144988bf1000e027400681750a6d00360078013030a0062003c00f002624c40018089000e0ea40e2800d002a03f200cc0190102035a00cc00f002606040974015801e000c04480070752004c0e2820f001b0074823800d003d001e00183b5003a003c009857f0162127a001c003000e469404091a7001e001435180030a6d001e00780051052001c00780131026071400c4007803a003c1e98009004e04349a94003801e00242f18007000a004c49d80030a160d5c00a85cf014205745ce810d043a1f74414401580060d5c003850b001e002400e8005126246fc1e983611276004c2f18015012a2e746c180f30bf62f540384015801e007400383d300060052013c00510510056299866c8007003c004801d000e00148df83d306c20bec009844d23f2000c0ba80151b0600fc3418027019d00560078013000a24c400481cd15b608fc07e4003803a003c00383d3001200148fc8931237e0d8417d86d1064e2fc40c18201000601a2003c00f000a178c0078009003a004c0d281c1038a0ebc01480150b9e175c00381810056006497c812f23f201e40ed8087010203dc33a80ed230e467401385a313e22b72015c5e3001e004c0e28029002a173c00380a10bae0ebc0e08009003a0eec196833105ee07cc14784750c6e467450a8bed1f26000c04680cf02fa184423684f5212200f405e400780520eec0034029801e004c0e281c1001218f43428029019100560078013038a070400a80291052003c00981c1038a00a41ab8009012a017a014c00f0db2006200ac00f00260ebc0e2800912620074226814f0bf21f3c00a92f902e22fc402b80031dc2127c15780e3109900560078013038207141d78009029e17e43e7844d030a069400e8171077627c417b829b233a000c56e400f803a00ac37a81910792003c00a929d006a03040508175076500561df93330792002400e802b07ce1bd4007803500520b5c00a8931008a090c0e7802d014900ae1e4929d007200ac004804909ea06d40d981e103c60694121801d079e0cb40238031059e0a1c017403188ea092c17d8030808f0cac0db8281067a2644056810900da0d1a01cc1b3005600240da81e120d24a7450a82fb079e013a015c009003a4ccc01c85e501121e749a389a104121754023802b0646001a01cd333009213d414081b7009a0cf44c880ad021200e45248501196501360db933300720f2464c4039828e036c054897e806317ec47980fb09a900b60a38991015a1ff4035402b805a06041e49333003a002401582d6805b003c01683c9079e002494e87f4805f1efc05b82b68057003c29b919c801f003c0db83e7005642ec121801d001200c401480950142026c16b83bf079e44340fc802f00e900c60db83e70012063408680e4805b0f24121801d0bc21a140048031005a00a40c28095013605441488045207e17ec2fc8413076600bc05286011ed601aa018c009007200c41f3919d03c6078418383e280731a1400481d1006a0aa40f181e1040e0c1c06540358012063408d810d079e09e2008c0110176004c0e283a9053600d201bc01100260604199864305fe14dc152403580220014184801d055600d441483c502310046008800b001100d6002882900aa0f140d1833f00c2371200fc7a900260044184801d05563aec41483c500b20462006c27303de026c0868195038e09c416982bd013a0b242ea82ab23f200241e9832903b6026c0868195001224c475d83090642003401b801f00a600d417c80b5007202fa01bc10d059a0024184861102e20a3404e881f121a) (ReplayFast.packedGroup 3 0x24002801d002a21bc00c92f90a4e000c1da800d0d0a022400f82a90042137c847801702be3aec4178036804303442ce930e803f003c0008007002624c40048005003a0054437801900de4be400183b5001a00cc17f802306662e640dc80c31675006610f80fe802b000c1da80070002002400780050026007421f801505a63ddc06182ff0d0a0744138904723ce05dc03d81011fa2045c2d84015800210fc00183b5001a003c0098007030a1a140048005011214a497c807b06ce00540b78945261e022a00ac1cd1d760042006c3c50005001e0018001001e0014044853325f218845f74001801e001400180890002)) (q (ReplayFast.packedGroup 2 0x4c0028001000e003421d801105a60bfc1e292f9066607ac30080d30a310046007800125f2003421d8003002613e4002911b09ea436428c8537076a0102006c00109ea003c0008007002624c4002801d002a21bc00c92f90da2000c1da800d0d0a022400b85fb11e601dc0084017801e000400380131262) (ReplayFast.packedGroup 1 0x510002006c000800300160eb40904003a53a000405383cf01750006001800f0012))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28936 : (runProg 6 (evenMask 217) (s28936,get4 s28936 0) p28936).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1.H3 := by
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
  have Z143 := (m.upC 3 0 [2, 1] (by decide))
  have Z144 := (m.upC 3 0 [2, 7] (by decide))
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
  have Z150 := (m.upC 3 0 [1, 19] (by decide))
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
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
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
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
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
  have Z378 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z384 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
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
  have Z440 := (m.sepC 9 (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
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
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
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
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z711 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z732 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z734 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z735 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z738 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z743 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z744 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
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
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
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
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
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
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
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
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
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
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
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
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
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
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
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
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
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
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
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
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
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
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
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
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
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
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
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
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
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
  have Z2740 := (m.upC 52 1 [53, 36] (by decide))
  have Z2741 := (m.upC 52 1 [53, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 48] (by decide))
  have Z2744 := (m.upC 52 1 [54, 36] (by decide))
  have Z2745 := (m.upC 52 1 [54, 20] (by decide))
  have Z2747 := (m.upC 52 1 [48, 36] (by decide))
  have Z2748 := (m.upC 52 1 [48, 20] (by decide))
  have Z2750 := (m.upC 52 1 [60, 20] (by decide))
  have Z2751 := (m.upC 52 1 [36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2822 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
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
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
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
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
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
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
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
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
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
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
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
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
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
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3931 := (m.poolC true [38] [1, 2] 1 0 (by decide))
  have Z3967 := (m.poolC true [61] [1, 2] 1 0 (by decide))
  have Z3971 := (m.poolC true [62] [1, 2] 1 0 (by decide))
  have Z4004 := (m.poolC true [13, 37] [2] 0 1 (by decide))
  have Z4005 := (m.poolC true [13, 38] [1] 0 0 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4028 := (m.poolC true [13, 49] [2] 0 1 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4039 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4040 := (m.poolC true [13, 59] [2] 0 1 (by decide))
  have Z4042 := (m.poolC true [13, 61] [1] 1 0 (by decide))
  have Z4044 := (m.poolC true [13, 61] [2] 0 1 (by decide))
  have Z4048 := (m.poolC true [13, 62] [2] 0 1 (by decide))
  have Z4059 := (m.poolC true [14, 25] [2] 0 0 (by decide))
  have Z4060 := (m.poolC true [14, 25] [2] 0 1 (by decide))
  have Z4064 := (m.poolC true [14, 26] [2] 0 1 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4084 := (m.poolC true [14, 41] [2] 0 1 (by decide))
  have Z4111 := (m.poolC true [14, 59] [2] 0 0 (by decide))
  have Z4113 := (m.poolC true [14, 61] [1] 0 0 (by decide))
  have Z4115 := (m.poolC true [14, 61] [2] 0 0 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4143 := (m.poolC true [21, 37] [2] 0 0 (by decide))
  have Z4167 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4183 := (m.poolC true [21, 61] [2] 0 0 (by decide))
  have Z4184 := (m.poolC true [21, 61] [2] 0 1 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4200 := (m.poolC true [22, 28] [2] 0 1 (by decide))
  have Z4216 := (m.poolC true [22, 41] [2] 0 1 (by decide))
  have Z4241 := (m.poolC true [22, 59] [1] 0 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4327 := (m.poolC true [26, 38] [2] 0 0 (by decide))
  have Z4359 := (m.poolC true [26, 59] [2] 0 0 (by decide))
  have Z4361 := (m.poolC true [26, 61] [1] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 61] [2] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4379 := (m.poolC true [28, 38] [2] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4491 := (m.poolC true [37, 49] [2] 0 0 (by decide))
  have Z4505 := (m.poolC true [37, 61] [1] 0 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4507 := (m.poolC true [37, 61] [2] 0 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4545 := (m.poolC true [38, 61] [1] 0 0 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4547 := (m.poolC true [38, 61] [2] 0 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4551 := (m.poolC true [38, 62] [2] 0 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4561 := (m.poolC true [41, 47] [1] 0 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [2] 0 1 (by decide))
  have Z4579 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4609 := (m.poolC true [42, 59] [1] 0 0 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4665 := (m.poolC true [47, 61] [1] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 61] [2] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4671 := (m.poolC true [47, 62] [2] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4685 := (m.poolC true [49, 61] [1] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 61] [2] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4701 := (m.poolC true [50, 61] [1] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 61] [2] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4721 := (m.poolC true [59, 61] [1] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [2] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4736 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [13, 38, 49] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [22, 26, 50] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 61] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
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
  have Z6016 := (m.poolC false [5, 45] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6088 := (m.poolC false [6, 45] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6140 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6153 := (m.poolC false [9, 45] [48] 0 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6220 := (m.poolC false [10, 45] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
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
  have Z6336 := (m.poolC false [15, 45] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 45] [60] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 29] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 45] [60] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 45] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [27, 46] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6556 := (m.poolC false [29, 45] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6581 := (m.poolC false [30, 43] [48] 0 0 (by decide))
  have Z6585 := (m.poolC false [30, 45] [48] 0 0 (by decide))
  have Z6588 := (m.poolC false [30, 45] [60] 0 1 (by decide))
  have Z6589 := (m.poolC false [30, 46] [48] 0 0 (by decide))
  have Z6590 := (m.poolC false [30, 46] [48] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6673 := (m.poolC false [43, 45] [48] 0 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [60] 0 1 (by decide))
  have Z6677 := (m.poolC false [43, 46] [48] 0 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6692 := (m.poolC false [45, 46] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6696 := (m.poolC false [45, 51] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6713 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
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
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [6, 18, 46] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [6, 27, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [6, 29, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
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
  have Z7095 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 45, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 45] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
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
  have Z7592 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 29, 46] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 45, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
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
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 45] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 45, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  intro h46 h47 h56 h62 h64 h77 h78 h91 h96 h103 h106 h120 h124 h128
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u77 := posOk (f:=f) (i:=77) ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mpr h77)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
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
  have u57 := Z2912
  have u121 := Z2913
  have u127 := (R u128 (R u120 (R u96 Z3299 96) 120) 128)
  have u126 := (R u128 (R u120 (R u96 Z3305 96) 120) 128)
  have u112 := (R u128 (R u120 (R u96 Z3310 96) 120) 128)
  have good : Claims4 f s28936 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4196 u91 91),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z888,(R Z5411 u127 127),Z888,Z888⟩,⟨Z1770,(R Z6662 u47 47),Z1770,Z1770⟩,⟨(R u128 (R u120 Z2893 120) 128),(R Z7269 u47 47),(R u128 (R u120 Z2893 120) 128),(R u128 (R u120 Z2893 120) 128)⟩⟩,⟨⟨(R u68 Z168 68),(R (R (R Z4722 u62 62) u124 124) u126 126),(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1088,(R (R (R Z5723 u62 62) u103 103) u126 126),Z1088,Z1088⟩,⟨Z1973,Z6824,Z1973,Z1973⟩,⟨(R u57 (R u53 Z3122 53) 57),(R (R Z7483 u46 46) u47 47),(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨(R u68 Z378 68),(R Z4918 u124 124),(R u68 Z378 68),(R u68 Z378 68)⟩,⟨(R u121 Z1271 121),Z6006,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2248,(R Z6968 u47 47),Z2248,Z2248⟩,⟨Z3547,(R Z7649 u47 47),Z3547,Z3547⟩⟩,⟨⟨(R u77 Z638 77),(R (R Z5191 u124 124) u127 127),(R u77 Z638 77),(R u77 Z638 77)⟩,⟨Z1506,Z6342,Z1506,Z1506⟩,⟨Z2648,(R Z7115 u47 47),Z2648,Z2648⟩,⟨Z3775,Z7803,Z3775,Z3775⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),(R (R (R Z4363 u62 62) u91 91) u126 126),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z941,(R (R Z5478 u91 91) u124 124),Z941,Z941⟩,⟨(R u4 Z1831 4),Z6719,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u57 Z2927 57),Z7414,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u77 (R u65 Z218 65) 77),(R (R Z4767 u78 78) u127 127),(R u77 (R u65 Z218 65) 77),(R u77 (R u65 Z218 65) 77)⟩,⟨Z1124,(R (R (R (R Z5772 u62 62) u106 106) u112 112) u126 126),Z1124,Z1124⟩,⟨Z2041,(R Z6852 u46 46),Z2041,Z2041⟩,⟨Z3353,Z7520,Z3353,Z3353⟩⟩,⟨⟨Z459,(R Z4951 u127 127),Z459,Z459⟩,⟨Z1326,(R Z6086 u46 46),Z1326,Z1326⟩,⟨(R (R (R Z2319 u13 13) u46 46) u47 47),(R Z6997 u46 46),(R (R (R Z2319 u13 13) u46 46) u47 47),(R (R (R Z2319 u13 13) u46 46) u47 47)⟩,⟨Z3595,(R Z7679 u47 47),Z3595,Z3595⟩⟩,⟨⟨(R (R Z675 u13 13) u46 46),(R (R Z5221 u91 91) u127 127),(R (R Z675 u13 13) u46 46),(R (R Z675 u13 13) u46 46)⟩,⟨Z1570,Z6422,Z1570,Z1570⟩,⟨Z2681,Z7143,Z2681,Z2681⟩,⟨Z3835,(R Z7838 u46 46),Z3835,Z3835⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R (R Z4552 u103 103) u127 127),(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u4 Z984 4),(R Z5542 u106 106),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1865,(R Z6745 u47 47),Z1865,Z1865⟩,⟨(R u121 Z2943 121),Z7439,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z289,(R (R (R Z4824 u62 62) u78 78) u126 126),Z289,Z289⟩,⟨Z1161,(R (R Z5815 u124 124) u127 127),Z1161,Z1161⟩,⟨Z2140,Z6894,Z2140,Z2140⟩,⟨Z3420,(R Z7575 u47 47),Z3420,Z3420⟩⟩,⟨⟨Z518,(R (R (R Z5019 u62 62) u106 106) u126 126),Z518,Z518⟩,⟨Z1349,(R Z6153 u46 46),Z1349,Z1349⟩,⟨(R (R (R Z2452 u103 103) u112 112) u127 127),(R Z7034 u47 47),(R (R (R Z2452 u103 103) u112 112) u127 127),(R (R (R Z2452 u103 103) u112 112) u127 127)⟩,⟨Z3671,(R Z7720 u47 47),Z3671,Z3671⟩⟩,⟨⟨(R u77 Z743 77),(R (R Z5297 u112 112) u127 127),(R u77 Z743 77),(R u77 Z743 77)⟩,⟨(R u96 Z1643 96),Z6506,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u53 Z2736 53),Z7197,(R u53 Z2736 53),(R u53 Z2736 53)⟩,Z3883⟩⟩,⟨⟨⟨(R u4 Z150 4),(R (R (R Z4667 u62 62) u112 112) u126 126),(R u4 Z150 4),(R u4 Z150 4)⟩,⟨Z1023,(R Z5663 u106 106),Z1023,Z1023⟩,⟨Z1951,(R Z6790 u47 47),Z1951,Z1951⟩,⟨(R u57 Z3003 57),Z7462,(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨(R u4 Z339 4),(R Z4870 u78 78),(R u4 Z339 4),(R u4 Z339 4)⟩,⟨(R (R Z1207 u32 32) u56 56),(R (R (R Z5862 u62 62) u126 126) u127 127),(R (R Z1207 u32 32) u56 56),(R (R Z1207 u32 32) u56 56)⟩,⟨Z2224,Z6935,Z2224,Z2224⟩,⟨Z3488,(R Z7620 u47 47),Z3488,Z3488⟩⟩,⟨⟨(R u4 Z561 4),(R Z5087 u127 127),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R u96 Z1432 96),(R Z6224 u47 47),(R u96 Z1432 96),(R u96 Z1432 96)⟩,⟨Z2585,Z7083,Z2585,Z2585⟩,⟨Z3730,(R Z7760 u47 47),Z3730,Z3730⟩⟩,⟨⟨(R u96 Z790 96),(R Z5356 u112 112),(R u96 Z790 96),(R u96 Z790 96)⟩,⟨Z1712,Z6578,Z1712,Z1712⟩,⟨(R u120 (R u117 Z2780 117) 120),Z7238,(R u120 (R u117 Z2780 117) 120),(R u120 (R u117 Z2780 117) 120)⟩,(R (R Z4048 u78 78) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R (R Z4246 u62 62) u126 126),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z901,(R (R Z5420 u91 91) u103 103),Z901,Z901⟩,⟨Z1789,(R Z6676 u46 46),Z1789,Z1789⟩,⟨(R u120 Z2898 120),(R Z7280 u47 47),(R u120 Z2898 120),(R u120 Z2898 120)⟩⟩,⟨⟨(R u68 Z172 68),(R (R Z4728 u124 124) u127 127),(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1101,(R (R (R (R Z5750 u62 62) u103 103) u124 124) u126 126),Z1101,Z1101⟩,⟨Z1981,Z6831,Z1981,Z1981⟩,⟨(R (R Z3232 u47 47) u64 64),Z7499,(R (R Z3232 u47 47) u64 64),(R (R Z3232 u47 47) u64 64)⟩⟩,⟨⟨(R u1 Z402 1),(R Z4922 u91 91),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨Z1288,(R Z6018 u47 47),Z1288,Z1288⟩,⟨Z2264,Z6976,Z2264,Z2264⟩,⟨Z3566,(R Z7657 u47 47),Z3566,Z3566⟩⟩,⟨⟨(R u77 Z644 77),(R Z5198 u106 106),(R u77 Z644 77),(R u77 Z644 77)⟩,⟨(R u96 Z1527 96),Z6362,(R u96 Z1527 96),(R u96 Z1527 96)⟩,⟨Z2660,(R Z7124 u46 46),Z2660,Z2660⟩,⟨Z3782,(R (R Z7812 u46 46) u47 47),Z3782,Z3782⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z4414 u62 62) u126 126),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z956,(R (R (R Z5493 u91 91) u112 112) u127 127),Z956,Z956⟩,⟨(R u4 Z1837 4),Z6726,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u121 Z2931 121),(R Z7420 u47 47),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z248,(R (R Z4783 u78 78) u127 127),Z248,Z248⟩,⟨Z1128,(R (R Z5780 u106 106) u124 124),Z1128,Z1128⟩,⟨(R u120 Z2072 120),Z6861,(R u120 Z2072 120),(R u120 Z2072 120)⟩,⟨Z3373,(R Z7536 u47 47),Z3373,Z3373⟩⟩,⟨⟨Z466,(R (R (R Z4964 u62 62) u91 91) u126 126),Z466,Z466⟩,⟨Z1331,Z6102,Z1331,Z1331⟩,⟨(R u77 Z2330 77),Z7009,(R u77 Z2330 77),(R u77 Z2330 77)⟩,⟨Z3611,Z7688,Z3611,Z3611⟩⟩,⟨⟨Z711,(R (R Z5233 u62 62) u126 126),Z711,Z711⟩,⟨(R Z1574 u32 32),(R Z6438 u47 47),(R Z1574 u32 32),(R Z1574 u32 32)⟩,⟨(R u120 Z2698 120),(R Z7160 u47 47),(R u120 Z2698 120),(R u120 Z2698 120)⟩,⟨Z3858,(R (R Z7849 u46 46) u47 47),Z3858,Z3858⟩⟩⟩,⟨⟨⟨Z88,(R (R Z4579 u106 106) u124 124),Z88,Z88⟩,⟨(R u4 Z990 4),(R (R Z5557 u62 62) u126 126),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u53 Z1885 53),Z6755,(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u57 Z2948 57),Z7447,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z303,(R Z4844 u78 78),Z303,Z303⟩,⟨Z1169,(R (R Z5830 u62 62) u126 126),Z1169,Z1169⟩,⟨Z2160,(R Z6898 u47 47),Z2160,Z2160⟩,⟨Z3427,(R Z7584 u46 46),Z3427,Z3427⟩⟩,⟨⟨(R Z540 u91 91),(R (R (R Z5040 u62 62) u112 112) u126 126),(R Z540 u91 91),(R Z540 u91 91)⟩,⟨Z1364,Z6162,Z1364,Z1364⟩,⟨(R (R (R Z2478 u46 46) u47 47) u64 64),Z7044,(R (R (R Z2478 u46 46) u47 47) u64 64),(R (R (R Z2478 u46 46) u47 47) u64 64)⟩,⟨Z3684,(R Z7728 u46 46),Z3684,Z3684⟩⟩,⟨⟨(R u77 Z747 77),(R Z5306 u127 127),(R u77 Z747 77),(R u77 Z747 77)⟩,⟨(R u128 (R u96 Z1648 96) 128),(R Z6520 u46 46),(R u128 (R u96 Z1648 96) 128),(R u128 (R u96 Z1648 96) 128)⟩,⟨(R u117 Z2741 117),Z7203,(R u117 Z2741 117),(R u117 Z2741 117)⟩,(R Z3931 u103 103)⟩⟩,⟨⟨⟨(R u4 Z155 4),(R Z4683 u124 124),(R u4 Z155 4),(R u4 Z155 4)⟩,⟨(R u117 Z1053 117),(R (R Z5669 u106 106) u124 124),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z1957,Z6797,Z1957,Z1957⟩,⟨(R u57 Z3013 57),Z7466,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u4 Z346 4),(R (R Z4884 u78 78) u112 112),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R u120 (R u96 Z1217 96) 120),Z5954,(R u120 (R u96 Z1217 96) 120),(R u120 (R u96 Z1217 96) 120)⟩,⟨Z2233,Z6941,Z2233,Z2233⟩,⟨Z3495,(R Z7630 u47 47),Z3495,Z3495⟩⟩,⟨⟨(R u68 Z574 68),(R (R Z5136 u62 62) u126 126),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R Z1470 u13 13),Z6302,(R Z1470 u13 13),(R Z1470 u13 13)⟩,⟨Z2606,(R Z7091 u46 46),Z2606,Z2606⟩,⟨Z3737,(R Z7778 u46 46),Z3737,Z3737⟩⟩,⟨⟨(R u65 Z840 65),(R (R (R Z5371 u62 62) u103 103) u126 126),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1735,(R Z6589 u47 47),Z1735,Z1735⟩,⟨(R u117 Z2786 117),Z7243,(R u117 Z2786 117),(R u117 Z2786 117)⟩,(R Z4080 u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R Z4308 u62 62) u126 126),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z913,(R (R Z5430 u91 91) u127 127),Z913,Z913⟩,⟨(R Z1813 u103 103),(R (R Z6690 u46 46) u47 47),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u128 (R u120 Z2902 120) 128),(R Z7288 u46 46),(R u128 (R u120 Z2902 120) 128),(R u128 (R u120 Z2902 120) 128)⟩⟩,⟨⟨(R u1 Z176 1),(R (R Z4744 u78 78) u112 112),(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1110,(R Z5755 u106 106),Z1110,Z1110⟩,⟨(R Z2001 u47 47),Z6839,(R Z2001 u47 47),(R Z2001 u47 47)⟩,⟨(R Z3237 u47 47),Z7506,(R Z3237 u47 47),(R Z3237 u47 47)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4927 u106 106),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1305,Z6046,Z1305,Z1305⟩,⟨(R (R Z2290 u106 106) u112 112),Z6982,(R (R Z2290 u106 106) u112 112),(R (R Z2290 u106 106) u112 112)⟩,⟨Z3582,(R Z7664 u47 47),Z3582,Z3582⟩⟩,⟨⟨(R (R u77 Z648 77) u78 78),(R Z5210 u91 91),(R (R u77 Z648 77) u78 78),(R (R u77 Z648 77) u78 78)⟩,⟨(R (R Z1551 u78 78) u126 126),(R Z6386 u46 46),(R (R Z1551 u78 78) u126 126),(R (R Z1551 u78 78) u126 126)⟩,⟨Z2665,Z7132,Z2665,Z2665⟩,⟨Z3789,(R Z7823 u46 46),Z3789,Z3789⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4506 u62 62) u126 126),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z968 u91 91),(R (R (R Z5501 u62 62) u91 91) u126 126),(R Z968 u91 91),(R Z968 u91 91)⟩,⟨(R u68 Z1853 68),Z6734,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u121 Z2935 121),Z7425,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨Z264,(R (R Z4801 u78 78) u91 91),Z264,Z264⟩,⟨Z1137,(R (R (R (R Z5788 u62 62) u106 106) u126 126) u127 127),Z1137,Z1137⟩,⟨(R u57 Z2089 57),(R Z6874 u46 46),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3382,(R Z7554 u47 47),Z3382,Z3382⟩⟩,⟨⟨(R Z490 u106 106),(R (R Z4977 u62 62) u126 126),(R Z490 u106 106),(R Z490 u106 106)⟩,⟨Z1337,Z6126,Z1337,Z1337⟩,⟨(R (R (R Z2396 u78 78) u106 106) u112 112),Z7020,(R (R (R Z2396 u78 78) u106 106) u112 112),(R (R (R Z2396 u78 78) u106 106) u112 112)⟩,⟨Z3633,Z7699,Z3633,Z3633⟩⟩,⟨⟨(R u77 Z732 77),(R (R Z5261 u103 103) u112 112),(R u77 Z732 77),(R u77 Z732 77)⟩,⟨Z1593,Z6456,Z1593,Z1593⟩,⟨(R Z2716 u124 124),(R Z7168 u46 46),(R Z2716 u124 124),(R Z2716 u124 124)⟩,Z3862⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z4604,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u68 Z1006 68),(R (R Z5571 u112 112) u127 127),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u117 Z1914 117),Z6779,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u57 Z2955 57),Z7451,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z321,(R (R (R Z4856 u78 78) u103 103) u124 124),Z321,Z321⟩,⟨Z1177,(R (R Z5842 u112 112) u127 127),Z1177,Z1177⟩,⟨Z2198,Z6905,Z2198,Z2198⟩,⟨Z3452,(R Z7593 u46 46),Z3452,Z3452⟩⟩,⟨⟨(R Z545 u91 91),(R (R Z5049 u62 62) u126 126),(R Z545 u91 91),(R Z545 u91 91)⟩,⟨Z1398,Z6190,Z1398,Z1398⟩,⟨(R u121 (R u117 Z2538 117) 121),Z7070,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3707,(R Z7738 u47 47),Z3707,Z3707⟩⟩,⟨⟨Z759,(R Z5313 u91 91),Z759,Z759⟩,⟨(R u128 (R u96 Z1652 96) 128),Z6542,(R u128 (R u96 Z1652 96) 128),(R u128 (R u96 Z1652 96) 128)⟩,⟨(R u117 Z2747 117),Z7219,(R u117 Z2747 117),(R u117 Z2747 117)⟩,(R (R Z4005 u78 78) u103 103)⟩⟩,⟨⟨⟨(R u68 Z160 68),(R (R Z4688 u62 62) u126 126),(R u68 Z160 68),(R u68 Z160 68)⟩,⟨(R u117 Z1062 117),(R (R (R Z5691 u62 62) u112 112) u126 126),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z1965,Z6809,Z1965,Z1965⟩,⟨(R (R (R Z3050 u91 91) u124 124) u127 127),(R Z7471 u47 47),(R (R (R Z3050 u91 91) u124 124) u127 127),(R (R (R Z3050 u91 91) u124 124) u127 127)⟩⟩,⟨⟨(R u4 Z353 4),(R (R (R Z4892 u62 62) u78 78) u126 126),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨(R u120 (R u96 Z1226 96) 120),Z5974,(R u120 (R u96 Z1226 96) 120),(R u120 (R u96 Z1226 96) 120)⟩,⟨Z2238,(R Z6956 u47 47),Z2238,Z2238⟩,⟨Z3505,(R Z7640 u47 47),Z3505,Z3505⟩⟩,⟨⟨(R u68 Z583 68),(R (R Z5170 u62 62) u126 126),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨(R u77 Z1476 77),Z6318,(R u77 Z1476 77),(R u77 Z1476 77)⟩,⟨Z2610,(R Z7103 u46 46),Z2610,Z2610⟩,⟨Z3756,(R Z7784 u47 47),Z3756,Z3756⟩⟩,⟨⟨(R u65 Z851 65),(R Z5383 u112 112),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1744,(R Z6618 u47 47),Z1744,Z1744⟩,⟨(R u53 Z2819 53),Z7248,(R u53 Z2819 53),(R u53 Z2819 53)⟩,(R (R Z4115 u62 62) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4327 u91 91) u103 103),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z926,(R (R (R Z5463 u91 91) u103 103) u127 127),Z926,Z926⟩,⟨(R u4 Z1822 4),(R Z6702 u47 47),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u120 Z2908 120),(R Z7407 u46 46),(R u120 Z2908 120),(R u120 Z2908 120)⟩⟩,⟨⟨(R u65 Z208 65),(R Z4752 u78 78),(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1119,(R (R Z5760 u106 106) u127 127),Z1119,Z1119⟩,⟨Z2032,(R Z6845 u47 47),Z2032,Z2032⟩,⟨Z3337,Z7512,Z3337,Z3337⟩⟩,⟨⟨(R u77 (R u65 Z430 65) 77),(R Z4936 u127 127),(R u77 (R u65 Z430 65) 77),(R u77 (R u65 Z430 65) 77)⟩,⟨Z1316,Z6062,Z1316,Z1316⟩,⟨(R (R (R Z2294 u106 106) u112 112) u124 124),(R Z6989 u47 47),(R (R (R Z2294 u106 106) u112 112) u124 124),(R (R (R Z2294 u106 106) u112 112) u124 124)⟩,⟨Z3589,Z7673,Z3589,Z3589⟩⟩,⟨⟨Z663,(R (R Z5215 u91 91) u112 112),Z663,Z663⟩,⟨Z1566,Z6402,Z1566,Z1566⟩,⟨Z2670,Z7137,Z2670,Z2670⟩,⟨Z3806,(R Z7833 u46 46),Z3806,Z3806⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R (R (R Z4546 u62 62) u103 103) u126 126),(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u4 Z976 4),(R (R Z5530 u62 62) u126 126),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u68 Z1860 68),Z6739,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u121 Z2939 121),(R Z7430 u46 46),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z277,(R (R (R Z4810 u78 78) u91 91) u124 124),Z277,Z277⟩,⟨Z1155,(R (R (R Z5800 u62 62) u112 112) u126 126),Z1155,Z1155⟩,⟨(R u121 Z2123 121),(R Z6881 u47 47),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z3413,Z7567,Z3413,Z3413⟩⟩,⟨⟨Z512,(R (R (R Z5010 u62 62) u103 103) u126 126),Z512,Z512⟩,⟨Z1342,Z6140,Z1342,Z1342⟩,⟨Z2440,(R Z7027 u46 46),Z2440,Z2440⟩,⟨Z3642,Z7710,Z3642,Z3642⟩⟩,⟨⟨Z736,(R (R Z5270 u106 106) u112 112),Z736,Z736⟩,⟨(R u96 Z1638 96),(R Z6482 u47 47),(R u96 Z1638 96),(R u96 Z1638 96)⟩,⟨(R u53 Z2729 53),Z7191,(R u53 Z2729 53),(R u53 Z2729 53)⟩,Z3875⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R (R Z4642 u62 62) u126 126),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u68 Z1013 68),(R (R (R Z5584 u62 62) u124 124) u126 126),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z1937,Z6786,Z1937,Z1937⟩,⟨Z2999,Z7456,Z2999,Z2999⟩⟩,⟨⟨(R Z332 u103 103),(R (R Z4863 u78 78) u106 106),(R Z332 u103 103),(R Z332 u103 103)⟩,⟨Z1181,(R (R (R (R Z5852 u62 62) u112 112) u126 126) u127 127),Z1181,Z1181⟩,⟨Z2220,(R Z6913 u46 46),Z2220,Z2220⟩,⟨Z3469,(R Z7602 u47 47),Z3469,Z3469⟩⟩,⟨⟨(R u4 Z554 4),(R (R Z5071 u62 62) u126 126),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R Z1415 u32 32),Z6210,(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨Z2560,Z7077,Z2560,Z2560⟩,⟨Z3719,(R Z7750 u46 46),Z3719,Z3719⟩⟩,⟨⟨Z773,(R (R Z5326 u91 91) u127 127),Z773,Z773⟩,⟨(R u65 Z1689 65),(R Z6554 u46 46),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u117 Z2752 117),(R Z7224 u47 47),(R u117 Z2752 117),(R u117 Z2752 117)⟩,(R (R Z4039 u78 78) u124 124)⟩⟩,⟨⟨⟨(R u68 Z164 68),(R (R Z4703 u62 62) u126 126),(R u68 Z164 68),(R u68 Z164 68)⟩,⟨(R u117 Z1069 117),(R (R (R Z5707 u62 62) u126 126) u127 127),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z1969,Z6818,Z1969,Z1969⟩,⟨(R Z3075 u64 64),Z7477,(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R u68 Z367 68),(R (R (R Z4902 u78 78) u124 124) u127 127),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨(R u57 Z1242 57),Z5990,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2242,Z6964,Z2242,Z2242⟩,⟨Z3533,Z7645,Z3533,Z3533⟩⟩,⟨⟨(R u68 Z590 68),(R Z5182 u127 127),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R u77 Z1487 77),(R Z6334 u46 46),(R u77 Z1487 77),(R u77 Z1487 77)⟩,⟨Z2634,Z7109,Z2634,Z2634⟩,⟨Z3761,(R Z7792 u46 46),Z3761,Z3761⟩⟩,⟨⟨Z879,(R (R Z5395 u62 62) u126 126),Z879,Z879⟩,⟨(R Z1762 u106 106),(R Z6642 u47 47),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u120 (R u117 Z2833 117) 120),Z7259,(R u120 (R u117 Z2833 117) 120),(R u120 (R u117 Z2833 117) 120)⟩,Z4167⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4200,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z895,(R (R (R Z5415 u62 62) u124 124) u126 126),Z895,Z895⟩,⟨Z1782,Z6666,Z1782,Z1782⟩,⟨(R u128 (R u120 Z2894 120) 128),(R Z7274 u46 46),(R u128 (R u120 Z2894 120) 128),(R u128 (R u120 Z2894 120) 128)⟩⟩,⟨⟨(R u68 Z169 68),(R (R (R Z4723 u62 62) u124 124) u126 126),(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1090,(R (R (R Z5730 u62 62) u103 103) u126 126),Z1090,Z1090⟩,⟨Z1974,(R Z6825 u46 46),Z1974,Z1974⟩,⟨(R u57 (R u53 Z3123 53) 57),(R Z7484 u46 46),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨Z384,(R (R Z4919 u62 62) u126 126),Z384,Z384⟩,⟨(R u121 Z1279 121),Z6010,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2254,Z6971,Z2254,Z2254⟩,⟨Z3548,Z7650,Z3548,Z3548⟩⟩,⟨⟨(R u77 Z639 77),(R (R (R Z5192 u62 62) u126 126) u127 127),(R u77 Z639 77),(R u77 Z639 77)⟩,⟨Z1508,Z6350,Z1508,Z1508⟩,⟨Z2649,Z7118,Z2649,Z2649⟩,⟨Z3776,(R Z7804 u46 46),Z3776,Z3776⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R (R (R Z4364 u62 62) u91 91) u126 126),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z942,(R (R (R Z5479 u62 62) u91 91) u126 126),Z942,Z942⟩,⟨(R u4 Z1833 4),Z6721,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u57 Z2928 57),Z7417,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u77 (R u65 Z219 65) 77),(R (R Z4769 u78 78) u91 91),(R u77 (R u65 Z219 65) 77),(R u77 (R u65 Z219 65) 77)⟩,⟨Z1125,(R (R (R Z5773 u106 106) u112 112) u127 127),Z1125,Z1125⟩,⟨(R Z2053 u56 56),(R Z6853 u47 47),(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨Z3355,Z7522,Z3355,Z3355⟩⟩,⟨⟨Z461,(R Z4952 u91 91),Z461,Z461⟩,⟨Z1328,(R Z6088 u46 46),Z1328,Z1328⟩,⟨(R (R Z2320 u13 13) u46 46),(R Z6998 u47 47),(R (R Z2320 u13 13) u46 46),(R (R Z2320 u13 13) u46 46)⟩,⟨Z3596,(R (R Z7682 u46 46) u47 47),Z3596,Z3596⟩⟩,⟨⟨(R (R Z676 u13 13) u46 46),(R Z5224 u103 103),(R (R Z676 u13 13) u46 46),(R (R Z676 u13 13) u46 46)⟩,⟨Z1571,Z6426,Z1571,Z1571⟩,⟨(R Z2692 u56 56),(R Z7148 u46 46),(R Z2692 u56 56),(R Z2692 u56 56)⟩,⟨Z3837,(R Z7840 u47 47),Z3837,Z3837⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R (R Z4561 u106 106) u112 112),(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u4 Z986 4),(R (R Z5544 u106 106) u112 112),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z1871,Z6746,Z1871,Z1871⟩,⟨(R u121 Z2944 121),(R Z7440 u46 46),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z290,(R (R Z4825 u78 78) u127 127),Z290,Z290⟩,⟨Z1163,(R (R (R Z5816 u62 62) u126 126) u127 127),Z1163,Z1163⟩,⟨Z2151,Z6895,Z2151,Z2151⟩,⟨Z3422,Z7576,Z3422,Z3422⟩⟩,⟨⟨Z523,(R (R Z5020 u106 106) u127 127),Z523,Z523⟩,⟨Z1355,(R Z6154 u46 46),Z1355,Z1355⟩,⟨Z2472,Z7038,Z2472,Z2472⟩,⟨Z3674,(R Z7723 u46 46),Z3674,Z3674⟩⟩,⟨⟨(R u77 Z744 77),(R (R Z5301 u62 62) u126 126),(R u77 Z744 77),(R u77 Z744 77)⟩,⟨(R u96 Z1644 96),Z6510,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u117 Z2737 117),(R Z7198 u46 46),(R u117 Z2737 117),(R u117 Z2737 117)⟩,Z3884⟩⟩,⟨⟨⟨(R u4 Z152 4),(R (R (R Z4668 u62 62) u112 112) u126 126),(R u4 Z152 4),(R u4 Z152 4)⟩,⟨(R u53 Z1027 53),(R (R Z5665 u106 106) u112 112),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z1952,Z6791,Z1952,Z1952⟩,⟨(R u57 Z3010 57),Z7463,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u4 Z340 4),(R Z4871 u78 78),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R (R Z1208 u32 32) u56 56),(R (R (R Z5866 u62 62) u124 124) u126 126),(R (R Z1208 u32 32) u56 56),(R (R Z1208 u32 32) u56 56)⟩,⟨Z2225,Z6937,Z2225,Z2225⟩,⟨Z3489,(R Z7623 u46 46),Z3489,Z3489⟩⟩,⟨⟨(R u4 Z563 4),(R (R (R Z5100 u62 62) u91 91) u126 126),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R (R Z1444 u91 91) u124 124),Z6226,(R (R Z1444 u91 91) u124 124),(R (R Z1444 u91 91) u124 124)⟩,⟨Z2600,Z7085,Z2600,Z2600⟩,⟨Z3732,(R (R Z7763 u46 46) u47 47),Z3732,Z3732⟩⟩,⟨⟨(R u96 Z792 96),(R Z5360 u124 124),(R u96 Z792 96),(R u96 Z792 96)⟩,⟨Z1726,Z6581,Z1726,Z1726⟩,⟨(R u120 (R u117 Z2782 117) 120),Z7239,(R u120 (R u117 Z2782 117) 120),(R u120 (R u117 Z2782 117) 120)⟩,Z4059⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R (R Z4248 u62 62) u126 126),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z903,(R (R Z5424 u91 91) u112 112),Z903,Z903⟩,⟨Z1790,(R Z6677 u47 47),Z1790,Z1790⟩,⟨(R u128 (R u120 Z2899 120) 128),(R Z7283 u46 46),(R u128 (R u120 Z2899 120) 128),(R u128 (R u120 Z2899 120) 128)⟩⟩,⟨⟨(R u68 Z173 68),(R (R (R Z4730 u62 62) u126 126) u127 127),(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1103,(R (R (R Z5751 u103 103) u124 124) u127 127),Z1103,Z1103⟩,⟨Z1984,Z6834,Z1984,Z1984⟩,⟨(R Z3233 u64 64),Z7501,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u65 Z415 65),Z4923,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1299,Z6022,Z1299,Z1299⟩,⟨Z2266,Z6977,Z2266,Z2266⟩,⟨Z3575,Z7661,Z3575,Z3575⟩⟩,⟨⟨(R u77 Z645 77),(R (R Z5206 u62 62) u126 126),(R u77 Z645 77),(R u77 Z645 77)⟩,⟨(R u96 Z1528 96),Z6366,(R u96 Z1528 96),(R u96 Z1528 96)⟩,⟨Z2661,(R Z7125 u47 47),Z2661,Z2661⟩,⟨Z3784,Z7818,Z3784,Z3784⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z4416 u62 62) u126 126),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z964 u91 91),(R Z5494 u91 91),(R Z964 u91 91),(R Z964 u91 91)⟩,⟨(R u4 Z1838 4),(R Z6727 u46 46),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u121 Z2932 121),Z7421,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z249,(R (R (R Z4797 u62 62) u78 78) u126 126),Z249,Z249⟩,⟨Z1129,(R (R (R Z5781 u62 62) u106 106) u126 126),Z1129,Z1129⟩,⟨(R (R Z2078 u103 103) u112 112),(R Z6865 u46 46),(R (R Z2078 u103 103) u112 112),(R (R Z2078 u103 103) u112 112)⟩,⟨Z3375,Z7537,Z3375,Z3375⟩⟩,⟨⟨Z469,(R (R Z4965 u91 91) u127 127),Z469,Z469⟩,⟨Z1334,Z6110,Z1334,Z1334⟩,⟨(R u77 Z2334 77),(R Z7013 u47 47),(R u77 Z2334 77),(R u77 Z2334 77)⟩,⟨Z3613,Z7692,Z3613,Z3613⟩⟩,⟨⟨Z713,(R Z5234 u127 127),Z713,Z713⟩,⟨(R u96 Z1581 96),Z6442,(R u96 Z1581 96),(R u96 Z1581 96)⟩,⟨(R u120 Z2699 120),(R Z7163 u46 46),(R u120 Z2699 120),(R u120 Z2699 120)⟩,Z3859⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R (R (R Z4582 u62 62) u106 106) u126 126),(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u68 Z999 68),(R Z5558 u127 127),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u117 Z1903 117),Z6759,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u57 Z2949 57),Z7448,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨Z304,(R (R Z4846 u78 78) u124 124),Z304,Z304⟩,⟨Z1172,(R (R (R Z5835 u62 62) u124 124) u126 126),Z1172,Z1172⟩,⟨(R Z2161 u46 46),Z6902,(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨Z3428,Z7586,Z3428,Z3428⟩⟩,⟨⟨Z541,(R (R Z5041 u112 112) u127 127),Z541,Z541⟩,⟨Z1367,Z6174,Z1367,Z1367⟩,⟨(R (R Z2480 u46 46) u64 64),Z7048,(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,⟨Z3686,(R Z7730 u47 47),Z3686,Z3686⟩⟩,⟨⟨Z749,(R (R (R Z5310 u62 62) u124 124) u126 126),Z749,Z749⟩,⟨(R u96 Z1649 96),(R Z6522 u47 47),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u117 Z2742 117),Z7204,(R u117 Z2742 117),(R u117 Z2742 117)⟩,(R (R Z3967 u62 62) u126 126)⟩⟩,⟨⟨⟨(R u4 Z156 4),(R (R Z4685 u62 62) u126 126),(R u4 Z156 4),(R u4 Z156 4)⟩,⟨(R u117 Z1056 117),(R (R (R Z5670 u62 62) u106 106) u126 126),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1959,Z6798,Z1959,Z1959⟩,⟨(R u57 Z3014 57),Z7468,(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R u4 Z347 4),(R (R (R (R Z4887 u62 62) u78 78) u112 112) u126 126),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨(R u96 Z1219 96),Z5958,(R u96 Z1219 96),(R u96 Z1219 96)⟩,⟨Z2234,(R Z6942 u46 46),Z2234,Z2234⟩,⟨Z3498,Z7633,Z3498,Z3498⟩⟩,⟨⟨(R u68 Z577 68),(R (R (R Z5146 u62 62) u103 103) u126 126),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R Z1471 u13 13),Z6306,(R Z1471 u13 13),(R Z1471 u13 13)⟩,⟨Z2607,Z7095,Z2607,Z2607⟩,⟨Z3738,(R Z7779 u47 47),Z3738,Z3738⟩⟩,⟨⟨(R u65 Z843 65),(R (R Z5372 u103 103) u127 127),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1736,(R Z6590 u47 47),Z1736,Z1736⟩,⟨(R u117 Z2789 117),(R Z7244 u46 46),(R u117 Z2789 117),(R u117 Z2789 117)⟩,(R Z4084 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4309 u127 127),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z914,(R (R (R Z5452 u62 62) u91 91) u126 126),Z914,Z914⟩,⟨(R Z1814 u103 103),(R (R Z6692 u46 46) u47 47),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u128 (R u120 Z2903 120) 128),(R Z7290 u47 47),(R u128 (R u120 Z2903 120) 128),(R u128 (R u120 Z2903 120) 128)⟩⟩,⟨⟨(R u65 Z202 65),(R (R Z4748 u78 78) u124 124),(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1113,(R Z5756 u106 106),Z1113,Z1113⟩,⟨(R Z2003 u47 47),Z6842,(R Z2003 u47 47),(R Z2003 u47 47)⟩,⟨Z3321,(R Z7508 u46 46),Z3321,Z3321⟩⟩,⟨⟨(R u77 (R u65 Z424 65) 77),(R Z4930 u112 112),(R u77 (R u65 Z424 65) 77),(R u77 (R u65 Z424 65) 77)⟩,⟨Z1310,Z6050,Z1310,Z1310⟩,⟨(R (R (R Z2291 u106 106) u112 112) u124 124),Z6983,(R (R (R Z2291 u106 106) u112 112) u124 124),(R (R (R Z2291 u106 106) u112 112) u124 124)⟩,⟨Z3583,Z7667,Z3583,Z3583⟩⟩,⟨⟨(R (R u77 Z649 77) u78 78),(R (R Z5211 u91 91) u103 103),(R (R u77 Z649 77) u78 78),(R (R u77 Z649 77) u78 78)⟩,⟨Z1553,(R Z6388 u46 46),Z1553,Z1553⟩,⟨Z2666,(R Z7133 u46 46),Z2666,Z2666⟩,⟨Z3799,(R Z7824 u47 47),Z3799,Z3799⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z4507 u62 62) u126 126),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z969 u91 91),(R (R (R (R Z5506 u62 62) u91 91) u124 124) u126 126),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨(R u68 Z1854 68),Z6735,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u121 Z2936 121),Z7426,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z270,(R (R (R Z4802 u78 78) u91 91) u103 103),Z270,Z270⟩,⟨Z1146,(R (R Z5794 u62 62) u126 126),Z1146,Z1146⟩,⟨(R u57 Z2093 57),(R Z6875 u47 47),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨Z3385,(R Z7557 u46 46),Z3385,Z3385⟩⟩,⟨⟨(R (R Z491 u78 78) u106 106),(R Z4978 u127 127),(R (R Z491 u78 78) u106 106),(R (R Z491 u78 78) u106 106)⟩,⟨Z1338,Z6130,Z1338,Z1338⟩,⟨(R (R (R (R Z2397 u78 78) u106 106) u112 112) u126 126),Z7022,(R (R (R (R Z2397 u78 78) u106 106) u112 112) u126 126),(R (R (R (R Z2397 u78 78) u106 106) u112 112) u126 126)⟩,⟨Z3635,(R Z7701 u46 46),Z3635,Z3635⟩⟩,⟨⟨(R u77 Z733 77),(R (R Z5265 u103 103) u124 124),(R u77 Z733 77),(R u77 Z733 77)⟩,⟨(R (R Z1605 u91 91) u127 127),Z6470,(R (R Z1605 u91 91) u127 127),(R (R Z1605 u91 91) u127 127)⟩,⟨(R u53 Z2725 53),Z7188,(R u53 Z2725 53),(R u53 Z2725 53)⟩,Z3863⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R Z4609 u124 124),(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u68 Z1008 68),(R (R Z5575 u62 62) u126 126),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u117 Z1917 117),Z6781,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u57 Z2956 57),Z7453,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨Z328,(R (R (R (R Z4857 u62 62) u78 78) u103 103) u126 126),Z328,Z328⟩,⟨Z1178,(R (R (R Z5845 u62 62) u112 112) u126 126),Z1178,Z1178⟩,⟨(R Z2210 u47 47),Z6906,(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨Z3455,(R Z7594 u47 47),Z3455,Z3455⟩⟩,⟨⟨Z546,(R (R (R Z5054 u62 62) u124 124) u126 126),Z546,Z546⟩,⟨Z1403,Z6194,Z1403,Z1403⟩,⟨(R u121 (R u117 Z2544 117) 121),Z7071,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3708,Z7739,Z3708,Z3708⟩⟩,⟨⟨Z762,(R (R Z5317 u91 91) u106 106),Z762,Z762⟩,⟨(R u96 Z1653 96),Z6546,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u117 Z2748 117),Z7220,(R u117 Z2748 117),(R u117 Z2748 117)⟩,(R Z4016 u78 78)⟩⟩,⟨⟨⟨(R u68 Z161 68),(R Z4692 u127 127),(R u68 Z161 68),(R u68 Z161 68)⟩,⟨(R u117 Z1064 117),(R (R Z5692 u112 112) u127 127),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1966,Z6813,Z1966,Z1966⟩,⟨Z3072,Z7474,Z3072,Z3072⟩⟩,⟨⟨(R u68 Z361 68),(R (R Z4893 u78 78) u127 127),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R u120 (R u96 Z1228 96) 120),Z5978,(R u120 (R u96 Z1228 96) 120),(R u120 (R u96 Z1228 96) 120)⟩,⟨Z2239,Z6959,Z2239,Z2239⟩,⟨Z3506,Z7641,Z3506,Z3506⟩⟩,⟨⟨(R u68 Z586 68),(R (R (R Z5176 u62 62) u112 112) u126 126),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R u77 Z1479 77),Z6322,(R u77 Z1479 77),(R u77 Z1479 77)⟩,⟨Z2611,(R Z7104 u47 47),Z2611,Z2611⟩,⟨Z3758,(R Z7787 u46 46),Z3758,Z3758⟩⟩,⟨⟨(R u65 Z854 65),(R Z5387 u124 124),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1750,Z6630,Z1750,Z1750⟩,⟨(R u53 Z2820 53),Z7252,(R u53 Z2820 53),(R u53 Z2820 53)⟩,(R (R Z4116 u62 62) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4359 u91 91) u124 124),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z935,(R (R (R Z5466 u91 91) u106 106) u112 112),Z935,Z935⟩,⟨(R u4 Z1825 4),Z6713,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u57 Z2914 57),(R Z7408 u47 47),(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u77 (R u65 Z212 65) 77),(R Z4763 u78 78),(R u77 (R u65 Z212 65) 77),(R u77 (R u65 Z212 65) 77)⟩,⟨Z1120,(R (R (R Z5766 u62 62) u106 106) u126 126),Z1120,Z1120⟩,⟨Z2034,Z6846,Z2034,Z2034⟩,⟨Z3341,Z7513,Z3341,Z3341⟩⟩,⟨⟨(R u77 (R u65 Z431 65) 77),(R Z4937 u91 91),(R u77 (R u65 Z431 65) 77),(R u77 (R u65 Z431 65) 77)⟩,⟨Z1319,Z6074,Z1319,Z1319⟩,⟨Z2295,Z6992,Z2295,Z2295⟩,⟨Z3591,(R Z7674 u46 46),Z3591,Z3591⟩⟩,⟨⟨Z664,(R Z5217 u91 91),Z664,Z664⟩,⟨Z1567,Z6406,Z1567,Z1567⟩,⟨Z2674,Z7139,Z2674,Z2674⟩,⟨Z3823,(R Z7834 u47 47),Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R (R (R Z4547 u62 62) u103 103) u126 126),(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u4 Z978 4),(R Z5531 u127 127),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u68 Z1862 68),Z6740,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u121 Z2940 121),(R Z7431 u47 47),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R Z279 u78 78),(R (R (R (R Z4811 u62 62) u78 78) u91 91) u126 126),(R Z279 u78 78),(R Z279 u78 78)⟩,⟨Z1156,(R Z5804 u124 124),Z1156,Z1156⟩,⟨(R u121 Z2125 121),Z6884,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z3415,Z7568,Z3415,Z3415⟩⟩,⟨⟨Z514,(R Z5012 u106 106),Z514,Z514⟩,⟨Z1344,Z6142,Z1344,Z1344⟩,⟨(R (R (R Z2448 u103 103) u112 112) u127 127),(R Z7028 u47 47),(R (R (R Z2448 u103 103) u112 112) u127 127),(R (R (R Z2448 u103 103) u112 112) u127 127)⟩,⟨Z3644,(R Z7714 u46 46),Z3644,Z3644⟩⟩,⟨⟨Z738,(R (R (R Z5275 u62 62) u106 106) u126 126),Z738,Z738⟩,⟨(R u128 (R u96 Z1639 96) 128),Z6486,(R u128 (R u96 Z1639 96) 128),(R u128 (R u96 Z1639 96) 128)⟩,⟨(R u53 Z2731 53),Z7192,(R u53 Z2731 53),(R u53 Z2731 53)⟩,Z3880⟩⟩,⟨⟨⟨(R u4 Z143 4),(R (R Z4644 u62 62) u126 126),(R u4 Z143 4),(R u4 Z143 4)⟩,⟨(R u68 Z1015 68),(R (R Z5585 u124 124) u127 127),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R Z1945 u46 46),Z6787,(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u57 Z3000 57),(R Z7457 u46 46),(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R Z333 u103 103),(R (R (R Z4865 u78 78) u106 106) u124 124),(R Z333 u103 103),(R Z333 u103 103)⟩,⟨Z1182,(R Z5854 u124 124),Z1182,Z1182⟩,⟨Z2221,(R Z6914 u47 47),Z2221,Z2221⟩,⟨Z3470,(R Z7609 u47 47),Z3470,Z3470⟩⟩,⟨⟨(R u4 Z555 4),(R Z5072 u127 127),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R Z1419 u32 32),(R Z6218 u46 46),(R Z1419 u32 32),(R Z1419 u32 32)⟩,⟨Z2576,(R Z7078 u46 46),Z2576,Z2576⟩,⟨Z3726,(R Z7755 u46 46),Z3726,Z3726⟩⟩,⟨⟨(R Z779 u32 32),(R Z5333 u112 112),(R Z779 u32 32),(R Z779 u32 32)⟩,⟨(R u65 Z1692 65),(R Z6556 u46 46),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u53 Z2759 53),Z7228,(R u53 Z2759 53),(R u53 Z2759 53)⟩,(R (R Z4040 u78 78) u124 124)⟩⟩,⟨⟨⟨(R u68 Z165 68),(R (R Z4704 u62 62) u126 126),(R u68 Z165 68),(R u68 Z165 68)⟩,⟨Z1070,(R (R (R (R Z5715 u62 62) u103 103) u106 106) u126 126),Z1070,Z1070⟩,⟨Z1970,Z6819,Z1970,Z1970⟩,⟨(R Z3077 u64 64),(R Z7479 u46 46),(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩,⟨⟨(R u68 Z371 68),(R (R (R (R Z4903 u62 62) u78 78) u126 126) u127 127),(R u68 Z371 68),(R u68 Z371 68)⟩,⟨(R u57 Z1248 57),Z5994,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2243,Z6965,Z2243,Z2243⟩,⟨Z3540,Z7646,Z3540,Z3540⟩⟩,⟨⟨(R u68 Z592 68),(R (R Z5185 u62 62) u126 126),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1495,(R Z6336 u46 46),Z1495,Z1495⟩,⟨Z2635,Z7112,Z2635,Z2635⟩,⟨Z3762,(R Z7794 u47 47),Z3762,Z3762⟩⟩,⟨⟨Z882,(R (R (R Z5401 u62 62) u112 112) u126 126),Z882,Z882⟩,⟨(R Z1763 u106 106),Z6646,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u120 (R u117 Z2836 117) 120),(R Z7261 u46 46),(R u120 (R u117 Z2836 117) 120),(R u120 (R u117 Z2836 117) 120)⟩,(R (R Z4182 u62 62) u126 126)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4216 u106 106),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z897,(R (R Z5416 u124 124) u127 127),Z897,Z897⟩,⟨Z1787,(R Z6673 u46 46),Z1787,Z1787⟩,⟨(R u128 (R u120 Z2896 120) 128),(R Z7275 u47 47),(R u128 (R u120 Z2896 120) 128),(R u128 (R u120 Z2896 120) 128)⟩⟩,⟨⟨(R u68 Z170 68),(R (R (R Z4724 u62 62) u124 124) u126 126),(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1093,(R (R (R (R Z5736 u62 62) u103 103) u112 112) u126 126),Z1093,Z1093⟩,⟨Z1975,(R Z6826 u47 47),Z1975,Z1975⟩,⟨(R u121 (R u117 Z3148 117) 121),(R Z7486 u47 47),(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨Z387,(R Z4920 u127 127),Z387,Z387⟩,⟨(R u121 Z1280 121),(R Z6014 u46 46),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2258,Z6972,Z2258,Z2258⟩,⟨Z3550,Z7654,Z3550,Z3550⟩⟩,⟨⟨(R u77 Z640 77),(R Z5193 u91 91),(R u77 Z640 77),(R u77 Z640 77)⟩,⟨Z1517,Z6354,Z1517,Z1517⟩,⟨Z2658,Z7119,Z2658,Z2658⟩,⟨Z3778,Z7806,Z3778,Z3778⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R Z4368 u91 91) u127 127),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z944,(R (R (R Z5486 u62 62) u91 91) u126 126),Z944,Z944⟩,⟨(R u4 Z1834 4),Z6722,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u57 Z2929 57),Z7418,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z228,(R (R Z4777 u78 78) u112 112),Z228,Z228⟩,⟨Z1126,(R (R Z5776 u106 106) u124 124),Z1126,Z1126⟩,⟨(R Z2056 u56 56),Z6854,(R Z2056 u56 56),(R Z2056 u56 56)⟩,⟨Z3357,(R Z7527 u46 46),Z3357,Z3357⟩⟩,⟨⟨Z462,(R Z4954 u91 91),Z462,Z462⟩,⟨Z1329,(R Z6090 u47 47),Z1329,Z1329⟩,⟨(R u77 Z2325 77),(R Z7005 u46 46),(R u77 Z2325 77),(R u77 Z2325 77)⟩,⟨Z3599,(R Z7683 u46 46),Z3599,Z3599⟩⟩,⟨⟨Z705,(R Z5228 u112 112),Z705,Z705⟩,⟨Z1572,Z6430,Z1572,Z1572⟩,⟨(R u120 Z2693 120),(R Z7149 u47 47),(R u120 Z2693 120),(R u120 Z2693 120)⟩,⟨Z3840,(R (R Z7843 u46 46) u47 47),Z3840,Z3840⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R (R Z4563 u106 106) u112 112),(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u4 Z987 4),(R (R Z5548 u106 106) u124 124),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u53 Z1874 53),Z6749,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u121 Z2945 121),(R Z7441 u47 47),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z301,(R (R Z4839 u78 78) u106 106),Z301,Z301⟩,⟨Z1166,(R (R (R Z5821 u62 62) u112 112) u126 126),Z1166,Z1166⟩,⟨(R Z2157 u46 46),Z6896,(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨Z3424,Z7578,Z3424,Z3424⟩⟩,⟨⟨Z526,(R Z5026 u124 124),Z526,Z526⟩,⟨Z1358,(R Z6156 u46 46),Z1358,Z1358⟩,⟨(R (R (R Z2475 u46 46) u47 47) u64 64),Z7040,(R (R (R Z2475 u46 46) u47 47) u64 64),(R (R (R Z2475 u46 46) u47 47) u64 64)⟩,⟨Z3675,(R Z7724 u47 47),Z3675,Z3675⟩⟩,⟨⟨(R u77 Z745 77),(R Z5302 u127 127),(R u77 Z745 77),(R u77 Z745 77)⟩,⟨(R u128 (R u96 Z1645 96) 128),Z6514,(R u128 (R u96 Z1645 96) 128),(R u128 (R u96 Z1645 96) 128)⟩,⟨(R u117 Z2738 117),(R Z7199 u47 47),(R u117 Z2738 117),(R u117 Z2738 117)⟩,Z3885⟩⟩,⟨⟨⟨(R u4 Z153 4),(R (R Z4671 u112 112) u127 127),(R u4 Z153 4),(R u4 Z153 4)⟩,⟨(R u53 Z1032 53),(R Z5666 u106 106),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z1954,Z6794,Z1954,Z1954⟩,⟨(R u57 Z3011 57),(R Z7464 u46 46),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u4 Z341 4),(R (R (R Z4874 u62 62) u78 78) u126 126),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨(R u96 Z1210 96),(R (R (R Z5868 u62 62) u126 126) u127 127),(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨Z2226,Z6939,Z2226,Z2226⟩,⟨Z3491,(R (R Z7627 u46 46) u47 47),Z3491,Z3491⟩⟩,⟨⟨(R u4 Z564 4),(R (R Z5113 u62 62) u126 126),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1447,Z6294,Z1447,Z1447⟩,⟨Z2601,Z7086,Z2601,Z2601⟩,⟨Z3733,(R Z7764 u46 46),Z3733,Z3733⟩⟩,⟨⟨(R (R Z806 u78 78) u112 112),(R (R Z5361 u62 62) u126 126),(R (R Z806 u78 78) u112 112),(R (R Z806 u78 78) u112 112)⟩,⟨Z1729,(R Z6585 u46 46),Z1729,Z1729⟩,⟨(R u120 (R u117 Z2783 117) 120),Z7240,(R u120 (R u117 Z2783 117) 120),(R u120 (R u117 Z2783 117) 120)⟩,Z4060⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R Z4252 u127 127),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z908,(R (R Z5428 u91 91) u124 124),Z908,Z908⟩,⟨Z1799,(R Z6678 u47 47),Z1799,Z1799⟩,⟨(R u128 (R u120 Z2900 120) 128),(R Z7284 u47 47),(R u128 (R u120 Z2900 120) 128),(R u128 (R u120 Z2900 120) 128)⟩⟩,⟨⟨(R u68 Z174 68),(R (R (R Z4732 u62 62) u126 126) u127 127),(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1107,(R (R (R (R Z5752 u62 62) u103 103) u126 126) u127 127),Z1107,Z1107⟩,⟨(R Z1998 u47 47),(R Z6835 u46 46),(R Z1998 u47 47),(R Z1998 u47 47)⟩,⟨(R (R Z3234 u47 47) u64 64),Z7502,(R (R Z3234 u47 47) u64 64),(R (R Z3234 u47 47) u64 64)⟩⟩,⟨⟨(R u77 (R u65 Z418 65) 77),Z4925,(R u77 (R u65 Z418 65) 77),(R u77 (R u65 Z418 65) 77)⟩,⟨Z1300,Z6034,Z1300,Z1300⟩,⟨Z2267,(R Z6978 u46 46),Z2267,Z2267⟩,⟨Z3577,Z7662,Z3577,Z3577⟩⟩,⟨⟨(R (R u77 Z646 77) u78 78),(R Z5207 u127 127),(R (R u77 Z646 77) u78 78),(R (R u77 Z646 77) u78 78)⟩,⟨Z1531,Z6378,Z1531,Z1531⟩,⟨Z2662,Z7128,Z2662,Z2662⟩,⟨Z3786,(R Z7819 u46 46),Z3786,Z3786⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4491,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z966,(R (R (R Z5497 u62 62) u91 91) u126 126),Z966,Z966⟩,⟨(R u68 Z1848 68),(R Z6728 u47 47),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u121 Z2933 121),Z7423,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z250,(R (R Z4798 u78 78) u127 127),Z250,Z250⟩,⟨Z1134,(R (R (R (R Z5786 u62 62) u106 106) u124 124) u126 126),Z1134,Z1134⟩,⟨Z2083,(R Z6870 u46 46),Z2083,Z2083⟩,⟨Z3376,(R Z7542 u46 46),Z3376,Z3376⟩⟩,⟨⟨(R Z487 u78 78),(R Z4968 u103 103),(R Z487 u78 78),(R Z487 u78 78)⟩,⟨Z1335,Z6114,Z1335,Z1335⟩,⟨(R u77 Z2336 77),Z7017,(R u77 Z2336 77),(R u77 Z2336 77)⟩,⟨Z3620,(R Z7693 u46 46),Z3620,Z3620⟩⟩,⟨⟨Z722,(R (R Z5256 u62 62) u126 126),Z722,Z722⟩,⟨(R u96 Z1582 96),Z6450,(R u96 Z1582 96),(R u96 Z1582 96)⟩,⟨(R u120 Z2704 120),(R Z7164 u47 47),(R u120 Z2704 120),(R u120 Z2704 120)⟩,Z3860⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R (R Z4588 u106 106) u127 127),(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u68 Z1002 68),(R (R Z5564 u62 62) u126 126),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u117 Z1905 117),(R Z6760 u46 46),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u57 Z2950 57),(R Z7449 u46 46),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z306,(R (R (R Z4847 u62 62) u78 78) u126 126),Z306,Z306⟩,⟨Z1174,(R (R (R Z5837 u62 62) u126 126) u127 127),Z1174,Z1174⟩,⟨(R Z2162 u46 46),Z6903,(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨Z3430,Z7588,Z3430,Z3430⟩⟩,⟨⟨(R Z543 u91 91),(R (R Z5045 u62 62) u126 126),(R Z543 u91 91),(R Z543 u91 91)⟩,⟨Z1394,Z6178,Z1394,Z1394⟩,⟨(R u57 (R u53 Z2512 53) 57),(R Z7049 u46 46),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3691,Z7733,Z3691,Z3691⟩⟩,⟨⟨Z756,(R (R Z5311 u124 124) u127 127),Z756,Z756⟩,⟨(R u128 (R u96 Z1650 96) 128),Z6526,(R u128 (R u96 Z1650 96) 128),(R u128 (R u96 Z1650 96) 128)⟩,⟨(R u117 Z2744 117),(R Z7212 u47 47),(R u117 Z2744 117),(R u117 Z2744 117)⟩,(R Z3971 u127 127)⟩⟩,⟨⟨⟨(R u4 Z157 4),(R (R Z4686 u62 62) u126 126),(R u4 Z157 4),(R u4 Z157 4)⟩,⟨(R u117 Z1058 117),(R Z5677 u124 124),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1961,(R Z6803 u47 47),Z1961,Z1961⟩,⟨(R u57 Z3015 57),Z7469,(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R u4 Z351 4),(R (R (R Z4888 u78 78) u112 112) u127 127),(R u4 Z351 4),(R u4 Z351 4)⟩,⟨(R u96 Z1222 96),Z5962,(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨Z2236,(R Z6943 u47 47),Z2236,Z2236⟩,⟨Z3501,Z7637,Z3501,Z3501⟩⟩,⟨⟨(R u68 Z580 68),(R (R Z5154 u106 106) u124 124),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R Z1472 u13 13),Z6310,(R Z1472 u13 13),(R Z1472 u13 13)⟩,⟨Z2608,Z7096,Z2608,Z2608⟩,⟨Z3739,Z7782,Z3739,Z3739⟩⟩,⟨⟨(R u65 Z845 65),(R (R Z5375 u106 106) u112 112),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1738,Z6594,Z1738,Z1738⟩,⟨(R u53 Z2817 53),(R Z7245 u47 47),(R u53 Z2817 53),(R u53 Z2817 53)⟩,(R Z4111 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4310 u127 127),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z915,(R (R Z5453 u91 91) u127 127),Z915,Z915⟩,⟨Z1815,(R Z6694 u46 46),Z1815,Z1815⟩,⟨(R u120 Z2904 120),Z7399,(R u120 Z2904 120),(R u120 Z2904 120)⟩⟩,⟨⟨(R u77 (R u65 Z206 65) 77),(R (R (R Z4749 u62 62) u78 78) u126 126),(R u77 (R u65 Z206 65) 77),(R u77 (R u65 Z206 65) 77)⟩,⟨Z1114,(R (R Z5758 u106 106) u124 124),Z1114,Z1114⟩,⟨Z2030,Z6843,Z2030,Z2030⟩,⟨Z3331,(R Z7509 u47 47),Z3331,Z3331⟩⟩,⟨⟨(R u65 Z427 65),(R Z4934 u124 124),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1311,Z6054,Z1311,Z1311⟩,⟨(R (R Z2292 u106 106) u124 124),Z6985,(R (R Z2292 u106 106) u124 124),(R (R Z2292 u106 106) u124 124)⟩,⟨Z3585,(R Z7669 u46 46),Z3585,Z3585⟩⟩,⟨⟨(R (R u77 Z650 77) u78 78),(R (R Z5212 u91 91) u106 106),(R (R u77 Z650 77) u78 78),(R (R u77 Z650 77) u78 78)⟩,⟨Z1564,(R Z6390 u47 47),Z1564,Z1564⟩,⟨Z2668,(R Z7134 u47 47),Z2668,Z2668⟩,⟨Z3801,Z7825,Z3801,Z3801⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4508 u62 62) u126 126),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z970,(R (R (R Z5507 u91 91) u124 124) u127 127),Z970,Z970⟩,⟨(R u68 Z1857 68),Z6736,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u121 Z2937 121),Z7428,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R Z275 u78 78),(R (R (R Z4803 u78 78) u91 91) u106 106),(R Z275 u78 78),(R Z275 u78 78)⟩,⟨Z1151,(R Z5796 u112 112),Z1151,Z1151⟩,⟨(R u57 Z2095 57),(R (R Z6878 u46 46) u47 47),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3388,(R (R Z7561 u46 46) u47 47),Z3388,Z3388⟩⟩,⟨⟨(R (R Z492 u78 78) u106 106),(R Z4999 u124 124),(R (R Z492 u78 78) u106 106),(R (R Z492 u78 78) u106 106)⟩,⟨Z1339,Z6134,Z1339,Z1339⟩,⟨(R (R (R Z2398 u78 78) u112 112) u126 126),(R Z7023 u46 46),(R (R (R Z2398 u78 78) u112 112) u126 126),(R (R (R Z2398 u78 78) u112 112) u126 126)⟩,⟨Z3637,(R Z7702 u47 47),Z3637,Z3637⟩⟩,⟨⟨(R u77 Z734 77),(R (R (R Z5266 u62 62) u103 103) u126 126),(R u77 Z734 77),(R u77 Z734 77)⟩,⟨(R u128 (R u96 Z1636 96) 128),(R Z6478 u46 46),(R u128 (R u96 Z1636 96) 128),(R u128 (R u96 Z1636 96) 128)⟩,⟨(R u53 Z2726 53),Z7189,(R u53 Z2726 53),(R u53 Z2726 53)⟩,Z3866⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R Z4612 u124 124),(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u68 Z1010 68),(R Z5576 u127 127),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z1924,Z6782,Z1924,Z1924⟩,⟨(R u121 Z2981 121),Z7454,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R Z329 u103 103),(R (R (R Z4858 u78 78) u103 103) u127 127),(R Z329 u103 103),(R Z329 u103 103)⟩,⟨Z1179,(R (R (R (R Z5850 u62 62) u112 112) u124 124) u126 126),Z1179,Z1179⟩,⟨(R Z2212 u47 47),Z6907,(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨Z3458,Z7599,Z3458,Z3458⟩⟩,⟨⟨(R u4 Z548 4),(R (R Z5055 u124 124) u127 127),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1404,Z6198,Z1404,Z1404⟩,⟨(R u121 (R u117 Z2550 117) 121),Z7073,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3710,(R Z7744 u46 46),Z3710,Z3710⟩⟩,⟨⟨Z767,(R (R Z5320 u91 91) u112 112),Z767,Z767⟩,⟨Z1659,Z6549,Z1659,Z1659⟩,⟨(R u117 Z2750 117),Z7221,(R u117 Z2750 117),(R u117 Z2750 117)⟩,(R Z4028 u78 78)⟩⟩,⟨⟨⟨(R u68 Z162 68),(R (R Z4701 u62 62) u126 126),(R u68 Z162 68),(R u68 Z162 68)⟩,⟨(R u117 Z1065 117),(R (R Z5700 u62 62) u126 126),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z1967,(R Z6814 u46 46),Z1967,Z1967⟩,⟨(R Z3073 u64 64),(R Z7475 u46 46),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R u68 Z365 68),(R (R (R Z4896 u62 62) u78 78) u126 126),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1235,Z5982,Z1235,Z1235⟩,⟨Z2240,Z6960,Z2240,Z2240⟩,⟨Z3527,Z7643,Z3527,Z3527⟩⟩,⟨⟨(R u68 Z587 68),(R (R Z5177 u112 112) u127 127),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R u77 Z1481 77),Z6326,(R u77 Z1481 77),(R u77 Z1481 77)⟩,⟨Z2613,Z7107,Z2613,Z2613⟩,⟨Z3759,(R Z7788 u47 47),Z3759,Z3759⟩⟩,⟨⟨Z859,(R (R Z5388 u62 62) u126 126),Z859,Z859⟩,⟨(R Z1760 u106 106),Z6634,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u53 Z2821 53),(R Z7253 u46 46),(R u53 Z2821 53),(R u53 Z2821 53)⟩,(R Z4120 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R (R Z4361 u62 62) u91 91) u126 126),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z938,(R (R (R (R Z5471 u62 62) u91 91) u106 106) u126 126),Z938,Z938⟩,⟨(R u4 Z1827 4),Z6716,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u57 Z2920 57),Z7411,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u65 Z213 65),(R (R Z4765 u78 78) u124 124),(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1121,(R (R Z5768 u106 106) u112 112),Z1121,Z1121⟩,⟨Z2035,Z6848,Z2035,Z2035⟩,⟨Z3351,(R Z7518 u46 46),Z3351,Z3351⟩⟩,⟨⟨Z440,(R Z4945 u112 112),Z440,Z440⟩,⟨Z1320,Z6078,Z1320,Z1320⟩,⟨(R (R Z2316 u46 46) u47 47),Z6995,(R (R Z2316 u46 46) u47 47),(R (R Z2316 u46 46) u47 47)⟩,⟨Z3593,(R Z7675 u47 47),Z3593,Z3593⟩⟩,⟨⟨Z666,(R (R Z5219 u91 91) u124 124),Z666,Z666⟩,⟨Z1568,Z6410,Z1568,Z1568⟩,⟨Z2675,(R Z7141 u46 46),Z2675,Z2675⟩,⟨Z3830,Z7835,Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R (R (R Z4548 u62 62) u103 103) u126 126),(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u4 Z980 4),(R (R (R Z5540 u62 62) u103 103) u126 126),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u68 Z1863 68),Z6742,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u121 Z2941 121),Z7434,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R Z280 u78 78),(R (R (R Z4812 u78 78) u91 91) u127 127),(R Z280 u78 78),(R Z280 u78 78)⟩,⟨Z1158,(R Z5808 u124 124),Z1158,Z1158⟩,⟨(R u121 Z2126 121),Z6887,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3417,Z7572,Z3417,Z3417⟩⟩,⟨⟨Z515,(R (R Z5014 u106 106) u112 112),Z515,Z515⟩,⟨Z1346,Z6146,Z1346,Z1346⟩,⟨(R (R Z2449 u103 103) u112 112),(R (R Z7031 u46 46) u47 47),(R (R Z2449 u103 103) u112 112),(R (R Z2449 u103 103) u112 112)⟩,⟨Z3649,Z7718,Z3649,Z3649⟩⟩,⟨⟨Z740,(R (R Z5290 u62 62) u126 126),Z740,Z740⟩,⟨(R u128 (R u96 Z1641 96) 128),Z6494,(R u128 (R u96 Z1641 96) 128),(R u128 (R u96 Z1641 96) 128)⟩,⟨(R u53 Z2732 53),Z7193,(R u53 Z2732 53),(R u53 Z2732 53)⟩,Z3881⟩⟩,⟨⟨⟨(R u4 Z144 4),(R (R (R Z4665 u62 62) u112 112) u126 126),(R u4 Z144 4),(R u4 Z144 4)⟩,⟨(R u68 Z1016 68),(R (R (R Z5586 u62 62) u126 126) u127 127),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R Z1948 u46 46),Z6788,(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R u57 Z3001 57),(R Z7458 u47 47),(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨Z334,(R (R (R (R Z4866 u62 62) u78 78) u106 106) u126 126),Z334,Z334⟩,⟨(R Z1203 u32 32),(R Z5856 u127 127),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨Z2222,Z6933,Z2222,Z2222⟩,⟨Z3471,Z7618,Z3471,Z3471⟩⟩,⟨⟨(R u4 Z557 4),Z5076,(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R Z1420 u32 32),(R Z6220 u46 46),(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨Z2581,(R Z7079 u47 47),Z2581,Z2581⟩,⟨Z3727,(R Z7756 u47 47),Z3727,Z3727⟩⟩,⟨⟨(R Z783 u32 32),(R (R Z5338 u62 62) u126 126),(R Z783 u32 32),(R Z783 u32 32)⟩,⟨(R u65 Z1698 65),(R Z6558 u47 47),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u53 Z2760 53),Z7229,(R u53 Z2760 53),(R u53 Z2760 53)⟩,(R (R (R Z4042 u62 62) u78 78) u126 126)⟩⟩,⟨⟨⟨(R u68 Z166 68),(R Z4708 u127 127),(R u68 Z166 68),(R u68 Z166 68)⟩,⟨Z1076,(R (R (R Z5716 u103 103) u106 106) u127 127),Z1076,Z1076⟩,⟨Z1971,Z6820,Z1971,Z1971⟩,⟨(R Z3078 u64 64),(R Z7480 u47 47),(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩,⟨⟨(R u68 Z372 68),(R Z4906 u91 91),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R u121 Z1268 121),Z5998,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2245,Z6966,Z2245,Z2245⟩,⟨Z3545,Z7647,Z3545,Z3545⟩⟩,⟨⟨Z595,(R Z5186 u127 127),Z595,Z595⟩,⟨Z1500,(R Z6338 u47 47),Z1500,Z1500⟩,⟨Z2639,Z7113,Z2639,Z2639⟩,⟨Z3763,Z7798,Z3763,Z3763⟩⟩,⟨⟨Z885,(R (R Z5402 u112 112) u127 127),Z885,Z885⟩,⟨(R Z1764 u106 106),Z6654,(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨(R u117 Z2845 117),(R Z7262 u47 47),(R u117 Z2845 117),(R u117 Z2845 117)⟩,(R (R Z4183 u62 62) u126 126)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z4241 u124 124),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z899,(R (R (R Z5417 u62 62) u126 126) u127 127),Z899,Z899⟩,⟨Z1788,(R Z6674 u46 46),Z1788,Z1788⟩,⟨(R u120 Z2897 120),(R Z7279 u46 46),(R u120 Z2897 120),(R u120 Z2897 120)⟩⟩,⟨⟨(R u68 Z171 68),(R (R Z4726 u124 124) u127 127),(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1098,(R (R (R Z5741 u62 62) u103 103) u126 126),Z1098,Z1098⟩,⟨Z1976,Z6829,Z1976,Z1976⟩,⟨(R u121 (R u117 Z3149 117) 121),Z7489,(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨(R u1 Z389 1),Z4921,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R Z1282 u91 91),(R Z6016 u46 46),(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨Z2259,Z6973,Z2259,Z2259⟩,⟨Z3564,(R Z7656 u46 46),Z3564,Z3564⟩⟩,⟨⟨(R u77 Z641 77),Z5194,(R u77 Z641 77),(R u77 Z641 77)⟩,⟨(R (R Z1524 u32 32) u62 62),Z6358,(R (R Z1524 u32 32) u62 62),(R (R Z1524 u32 32) u62 62)⟩,⟨Z2659,Z7123,Z2659,Z2659⟩,⟨Z3780,Z7810,Z3780,Z3780⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4379 u103 103),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z950,(R (R (R (R Z5492 u62 62) u91 91) u112 112) u126 126),Z950,Z950⟩,⟨(R u4 Z1836 4),Z6725,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u121 Z2930 121),(R Z7419 u46 46),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z242,(R (R (R Z4782 u62 62) u78 78) u126 126),Z242,Z242⟩,⟨Z1127,(R (R (R Z5777 u62 62) u106 106) u126 126),Z1127,Z1127⟩,⟨(R u120 Z2068 120),Z6858,(R u120 Z2068 120),(R u120 Z2068 120)⟩,⟨Z3359,(R Z7535 u46 46),Z3359,Z3359⟩⟩,⟨⟨Z464,(R (R Z4959 u91 91) u112 112),Z464,Z464⟩,⟨Z1330,Z6094,Z1330,Z1330⟩,⟨(R u77 Z2328 77),(R Z7006 u47 47),(R u77 Z2328 77),(R u77 Z2328 77)⟩,⟨Z3606,(R Z7685 u47 47),Z3606,Z3606⟩⟩,⟨⟨Z710,(R Z5232 u124 124),Z710,Z710⟩,⟨Z1573,(R Z6434 u46 46),Z1573,Z1573⟩,⟨Z2696,(R Z7159 u46 46),Z2696,Z2696⟩,⟨Z3854,(R Z7844 u46 46),Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R (R Z4564 u106 106) u112 112),(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u4 Z989 4),(R (R (R Z5549 u62 62) u106 106) u126 126),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u53 Z1879 53),Z6753,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨Z2946,Z7444,Z2946,Z2946⟩⟩,⟨⟨Z302,(R Z4843 u78 78),Z302,Z302⟩,⟨Z1167,(R (R Z5826 u62 62) u126 126),Z1167,Z1167⟩,⟨(R Z2159 u46 46),(R Z6897 u46 46),(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨Z3425,Z7582,Z3425,Z3425⟩⟩,⟨⟨Z532,(R (R Z5034 u62 62) u126 126),Z532,Z532⟩,⟨Z1363,(R Z6158 u47 47),Z1363,Z1363⟩,⟨(R (R (R Z2477 u46 46) u47 47) u64 64),Z7042,(R (R (R Z2477 u46 46) u47 47) u64 64),(R (R (R Z2477 u46 46) u47 47) u64 64)⟩,⟨Z3677,(R (R Z7727 u46 46) u47 47),Z3677,Z3677⟩⟩,⟨⟨(R u77 Z746 77),(R (R Z5305 u62 62) u126 126),(R u77 Z746 77),(R u77 Z746 77)⟩,⟨(R u128 (R u96 Z1647 96) 128),(R Z6518 u46 46),(R u128 (R u96 Z1647 96) 128),(R u128 (R u96 Z1647 96) 128)⟩,⟨(R u117 Z2740 117),Z7200,(R u117 Z2740 117),(R u117 Z2740 117)⟩,Z3886⟩⟩,⟨⟨⟨(R u4 Z154 4),Z4676,(R u4 Z154 4),(R u4 Z154 4)⟩,⟨(R u53 Z1038 53),(R Z5667 u106 106),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z1955,Z6796,Z1955,Z1955⟩,⟨(R u57 Z3012 57),(R Z7465 u47 47),(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R u4 Z345 4),(R (R (R Z4881 u62 62) u78 78) u126 126),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨(R u120 Z1212 120),(R (R (R (R Z5872 u62 62) u124 124) u126 126) u127 127),(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨Z2232,Z6940,Z2232,Z2232⟩,⟨Z3493,(R Z7628 u46 46),Z3493,Z3493⟩⟩,⟨⟨(R u4 Z566 4),(R Z5114 u127 127),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1469,Z6298,Z1469,Z1469⟩,⟨Z2602,Z7087,Z2602,Z2602⟩,⟨Z3735,(R Z7772 u46 46),Z3735,Z3735⟩⟩,⟨⟨(R u1 Z814 1),(R (R Z5366 u103 103) u112 112),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1734,(R Z6588 u46 46),Z1734,Z1734⟩,⟨(R u117 Z2785 117),Z7242,(R u117 Z2785 117),(R u117 Z2785 117)⟩,(R Z4064 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z4306 u62 62) u126 126),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z911,(R (R (R Z5429 u62 62) u91 91) u126 126),Z911,Z911⟩,⟨Z1805,Z6682,Z1805,Z1805⟩,⟨(R u120 Z2901 120),(R (R Z7287 u46 46) u47 47),(R u120 Z2901 120),(R u120 Z2901 120)⟩⟩,⟨⟨Z175,(R (R Z4736 u78 78) u91 91),Z175,Z175⟩,⟨Z1108,(R (R Z5754 u106 106) u112 112),Z1108,Z1108⟩,⟨(R Z1999 u47 47),(R Z6836 u47 47),(R Z1999 u47 47),(R Z1999 u47 47)⟩,⟨(R (R Z3235 u47 47) u64 64),Z7503,(R (R Z3235 u47 47) u64 64),(R (R Z3235 u47 47) u64 64)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4926 u103 103),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1302,Z6042,Z1302,Z1302⟩,⟨(R (R (R Z2289 u106 106) u112 112) u124 124),(R Z6979 u47 47),(R (R (R Z2289 u106 106) u112 112) u124 124),(R (R (R Z2289 u106 106) u112 112) u124 124)⟩,⟨Z3581,(R Z7663 u46 46),Z3581,Z3581⟩⟩,⟨⟨(R (R u77 Z647 77) u78 78),(R Z5208 u91 91),(R (R u77 Z647 77) u78 78),(R (R u77 Z647 77) u78 78)⟩,⟨(R u96 Z1537 96),Z6382,(R u96 Z1537 96),(R u96 Z1537 96)⟩,⟨Z2663,Z7131,Z2663,Z2663⟩,⟨Z3787,Z7821,Z3787,Z3787⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4505 u62 62) u126 126),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z967 u91 91),(R (R Z5500 u91 91) u124 124),(R Z967 u91 91),(R Z967 u91 91)⟩,⟨(R u68 Z1851 68),Z6733,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u121 Z2934 121),Z7424,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z254,(R (R Z4799 u78 78) u91 91),Z254,Z254⟩,⟨Z1135,(R (R (R Z5787 u106 106) u124 124) u127 127),Z1135,Z1135⟩,⟨(R u57 Z2086 57),(R Z6871 u47 47),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3378,Z7552,Z3378,Z3378⟩⟩,⟨⟨(R (R Z488 u78 78) u106 106),(R Z4972 u112 112),(R (R Z488 u78 78) u106 106),(R (R Z488 u78 78) u106 106)⟩,⟨Z1336,Z6118,Z1336,Z1336⟩,⟨Z2342,(R Z7018 u46 46),Z2342,Z2342⟩,⟨Z3632,(R Z7694 u47 47),Z3632,Z3632⟩⟩,⟨⟨(R (R Z729 u13 13) u47 47),(R Z5257 u127 127),(R (R Z729 u13 13) u47 47),(R (R Z729 u13 13) u47 47)⟩,⟨(R u96 Z1587 96),Z6454,(R u96 Z1587 96),(R u96 Z1587 96)⟩,⟨(R u120 Z2705 120),(R (R Z7167 u46 46) u47 47),(R u120 Z2705 120),(R u120 Z2705 120)⟩,Z3861⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z4600,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u68 Z1004 68),(R (R (R Z5570 u62 62) u112 112) u126 126),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u117 Z1907 117),(R Z6761 u47 47),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u57 Z2954 57),(R Z7450 u47 47),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨Z315,(R (R Z4853 u78 78) u103 103),Z315,Z315⟩,⟨Z1176,(R (R (R Z5841 u62 62) u112 112) u126 126),Z1176,Z1176⟩,⟨Z2189,Z6904,Z2189,Z2189⟩,⟨Z3451,Z7592,Z3451,Z3451⟩⟩,⟨⟨(R Z544 u91 91),(R Z5046 u127 127),(R Z544 u91 91),(R Z544 u91 91)⟩,⟨Z1396,Z6182,Z1396,Z1396⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z7050 u47 47),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3696,(R Z7737 u46 46),Z3696,Z3696⟩⟩,⟨⟨Z758,(R (R (R Z5312 u62 62) u126 126) u127 127),Z758,Z758⟩,⟨(R u128 (R u96 Z1651 96) 128),Z6534,(R u128 (R u96 Z1651 96) 128),(R u128 (R u96 Z1651 96) 128)⟩,⟨(R u117 Z2745 117),Z7217,(R u117 Z2745 117),(R u117 Z2745 117)⟩,(R Z4004 u78 78)⟩⟩,⟨⟨⟨(R u4 Z158 4),(R (R Z4687 u62 62) u126 126),(R u4 Z158 4),(R u4 Z158 4)⟩,⟨(R u117 Z1059 117),(R (R Z5685 u62 62) u126 126),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨Z1963,Z6806,Z1963,Z1963⟩,⟨(R u121 Z3039 121),(R Z7470 u46 46),(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R u4 Z352 4),(R (R Z4891 u78 78) u124 124),(R u4 Z352 4),(R u4 Z352 4)⟩,⟨(R u120 (R u96 Z1223 96) 120),Z5970,(R u120 (R u96 Z1223 96) 120),(R u120 (R u96 Z1223 96) 120)⟩,⟨Z2237,Z6952,Z2237,Z2237⟩,⟨Z3503,(R Z7639 u46 46),Z3503,Z3503⟩⟩,⟨⟨(R u68 Z581 68),(R (R (R Z5155 u62 62) u106 106) u126 126),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R Z1473 u13 13),Z6314,(R Z1473 u13 13),(R Z1473 u13 13)⟩,⟨Z2609,Z7098,Z2609,Z2609⟩,⟨Z3741,(R Z7783 u46 46),Z3741,Z3741⟩⟩,⟨⟨(R u65 Z849 65),(R (R (R Z5380 u62 62) u106 106) u126 126),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1739,(R Z6614 u46 46),Z1739,Z1739⟩,⟨(R u53 Z2818 53),Z7246,(R u53 Z2818 53),(R u53 Z2818 53)⟩,(R (R Z4113 u62 62) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4312 u127 127),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z917,(R (R (R (R Z5462 u62 62) u91 91) u103 103) u126 126),Z917,Z917⟩,⟨Z1818,(R Z6696 u46 46),Z1818,Z1818⟩,⟨(R u128 (R u120 Z2905 120) 128),Z7402,(R u128 (R u120 Z2905 120) 128),(R u128 (R u120 Z2905 120) 128)⟩⟩,⟨⟨(R u65 Z207 65),(R (R Z4750 u78 78) u127 127),(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1116,(R (R (R Z5759 u62 62) u106 106) u126 126),Z1116,Z1116⟩,⟨Z2031,(R Z6844 u46 46),Z2031,Z2031⟩,⟨Z3333,Z7510,Z3333,Z3333⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4935 u62 62) u126 126),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1315,Z6058,Z1315,Z1315⟩,⟨(R (R Z2293 u112 112) u124 124),(R Z6988 u46 46),(R (R Z2293 u112 112) u124 124),(R (R Z2293 u112 112) u124 124)⟩,⟨Z3586,(R Z7670 u47 47),Z3586,Z3586⟩⟩,⟨⟨(R u77 Z651 77),(R Z5213 u91 91),(R u77 Z651 77),(R u77 Z651 77)⟩,⟨Z1565,Z6394,Z1565,Z1565⟩,⟨Z2669,Z7135,Z2669,Z2669⟩,⟨Z3803,(R (R Z7827 u46 46) u47 47),Z3803,Z3803⟩⟩⟩,⟨⟨⟨Z35,(R (R (R Z4545 u62 62) u103 103) u126 126),Z35,Z35⟩,⟨(R u4 Z973 4),(R (R (R (R Z5508 u62 62) u91 91) u126 126) u127 127),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u68 Z1859 68),Z6737,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u121 Z2938 121),Z7429,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R Z276 u78 78),(R (R (R Z4806 u78 78) u91 91) u112 112),(R Z276 u78 78),(R Z276 u78 78)⟩,⟨Z1154,(R Z5797 u112 112),Z1154,Z1154⟩,⟨(R u121 Z2121 121),(R Z6879 u46 46),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨Z3412,(R Z7562 u46 46),Z3412,Z3412⟩⟩,⟨⟨Z493,(R (R Z5000 u62 62) u126 126),Z493,Z493⟩,⟨Z1340,Z6138,Z1340,Z1340⟩,⟨(R (R (R (R Z2400 u78 78) u106 106) u112 112) u126 126),(R Z7024 u47 47),(R (R (R (R Z2400 u78 78) u106 106) u112 112) u126 126),(R (R (R (R Z2400 u78 78) u106 106) u112 112) u126 126)⟩,⟨Z3641,(R Z7708 u46 46),Z3641,Z3641⟩⟩,⟨⟨(R u77 Z735 77),(R (R Z5267 u103 103) u127 127),(R u77 Z735 77),(R u77 Z735 77)⟩,⟨(R u96 Z1637 96),(R Z6480 u46 46),(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨(R u53 Z2728 53),Z7190,(R u53 Z2728 53),(R u53 Z2728 53)⟩,Z3868⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R (R Z4616 u62 62) u126 126),(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u68 Z1012 68),(R (R Z5579 u62 62) u126 126),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z1931,Z6784,Z1931,Z1931⟩,⟨(R (R (R Z2998 u106 106) u124 124) u126 126),Z7455,(R (R (R Z2998 u106 106) u124 124) u126 126),(R (R (R Z2998 u106 106) u124 124) u126 126)⟩⟩,⟨⟨(R Z330 u103 103),(R (R Z4862 u78 78) u106 106),(R Z330 u103 103),(R Z330 u103 103)⟩,⟨Z1180,(R (R (R Z5851 u112 112) u124 124) u127 127),Z1180,Z1180⟩,⟨Z2216,Z6910,Z2216,Z2216⟩,⟨Z3465,(R Z7601 u46 46),Z3465,Z3465⟩⟩,⟨⟨(R u4 Z551 4),(R (R (R Z5056 u62 62) u126 126) u127 127),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1410,Z6206,Z1410,Z1410⟩,⟨(R u121 (R u117 Z2551 117) 121),Z7076,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3713,Z7746,Z3713,Z3713⟩⟩,⟨⟨Z771,(R (R (R Z5325 u62 62) u91 91) u126 126),Z771,Z771⟩,⟨(R u1 Z1663 1),Z6550,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u117 Z2751 117),(R Z7223 u46 46),(R u117 Z2751 117),(R u117 Z2751 117)⟩,(R Z4032 u78 78)⟩⟩,⟨⟨⟨(R u68 Z163 68),(R (R Z4702 u62 62) u126 126),(R u68 Z163 68),(R u68 Z163 68)⟩,⟨(R u117 Z1067 117),(R (R (R Z5705 u62 62) u124 124) u126 126),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1968,(R Z6815 u47 47),Z1968,Z1968⟩,⟨(R Z3074 u64 64),(R Z7476 u47 47),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨(R u68 Z366 68),(R (R (R (R Z4901 u62 62) u78 78) u124 124) u126 126),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨(R u57 Z1239 57),Z5986,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2241,Z6961,Z2241,Z2241⟩,⟨Z3530,Z7644,Z3530,Z3530⟩⟩,⟨⟨(R u68 Z589 68),(R (R Z5181 u62 62) u126 126),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R u77 Z1485 77),Z6330,(R u77 Z1485 77),(R u77 Z1485 77)⟩,⟨Z2623,Z7108,Z2623,Z2623⟩,⟨Z3760,(R (R Z7791 u46 46) u47 47),Z3760,Z3760⟩⟩,⟨⟨Z864,(R Z5389 u127 127),Z864,Z864⟩,⟨Z1761,(R Z6638 u46 46),Z1761,Z1761⟩,⟨(R u53 Z2822 53),(R Z7254 u47 47),(R u53 Z2822 53),(R u53 Z2822 53)⟩,Z4143⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R (R Z4362 u62 62) u91 91) u126 126),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z940,(R (R (R Z5472 u91 91) u106 106) u127 127),Z940,Z940⟩,⟨(R u4 Z1828 4),Z6718,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u57 Z2921 57),Z7412,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u65 Z214 65),(R (R (R Z4766 u62 62) u78 78) u126 126),(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1123,(R (R Z5769 u106 106) u112 112),Z1123,Z1123⟩,⟨Z2039,Z6850,Z2039,Z2039⟩,⟨Z3352,(R Z7519 u47 47),Z3352,Z3352⟩⟩,⟨⟨Z453,(R (R Z4950 u62 62) u126 126),Z453,Z453⟩,⟨Z1325,Z6082,Z1325,Z1325⟩,⟨(R (R (R Z2318 u13 13) u46 46) u47 47),Z6996,(R (R (R Z2318 u13 13) u46 46) u47 47),(R (R (R Z2318 u13 13) u46 46) u47 47)⟩,⟨Z3594,(R Z7678 u46 46),Z3594,Z3594⟩⟩,⟨⟨Z669,(R (R (R Z5220 u62 62) u91 91) u126 126),Z669,Z669⟩,⟨Z1569,Z6414,Z1569,Z1569⟩,⟨Z2680,(R Z7142 u47 47),Z2680,Z2680⟩,⟨Z3833,(R (R Z7837 u46 46) u47 47),Z3833,Z3833⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R (R Z4551 u103 103) u127 127),(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u4 Z982 4),(R (R Z5541 u103 103) u127 127),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u68 Z1864 68),(R Z6744 u46 46),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u121 Z2942 121),Z7435,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z281,(R (R Z4815 u78 78) u103 103),Z281,Z281⟩,⟨Z1160,(R (R (R Z5814 u62 62) u124 124) u126 126),Z1160,Z1160⟩,⟨(R u121 Z2128 121),Z6889,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3418,(R Z7574 u46 46),Z3418,Z3418⟩⟩,⟨⟨Z517,(R (R Z5018 u106 106) u124 124),Z517,Z517⟩,⟨Z1347,Z6150,Z1347,Z1347⟩,⟨(R (R (R Z2451 u103 103) u112 112) u127 127),(R Z7032 u46 46),(R (R (R Z2451 u103 103) u112 112) u127 127),(R (R (R Z2451 u103 103) u112 112) u127 127)⟩,⟨Z3651,(R Z7719 u46 46),Z3651,Z3651⟩⟩,⟨⟨(R u77 Z742 77),(R (R (R Z5296 u62 62) u112 112) u126 126),(R u77 Z742 77),(R u77 Z742 77)⟩,⟨(R u128 (R u96 Z1642 96) 128),Z6498,(R u128 (R u96 Z1642 96) 128),(R u128 (R u96 Z1642 96) 128)⟩,⟨(R u53 Z2735 53),Z7194,(R u53 Z2735 53),(R u53 Z2735 53)⟩,Z3882⟩⟩,⟨⟨⟨(R u4 Z145 4),(R (R (R Z4666 u62 62) u112 112) u126 126),(R u4 Z145 4),(R u4 Z145 4)⟩,⟨Z1018,(R (R (R Z5661 u62 62) u103 103) u126 126),Z1018,Z1018⟩,⟨(R Z1949 u46 46),(R Z6789 u46 46),(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u57 Z3002 57),Z7459,(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R u4 Z335 4),(R (R (R Z4867 u78 78) u106 106) u127 127),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R Z1205 u56 56),(R (R (R Z5860 u62 62) u124 124) u126 126),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨Z2223,Z6934,Z2223,Z2223⟩,⟨Z3472,(R Z7619 u46 46),Z3472,Z3472⟩⟩,⟨⟨(R u4 Z560 4),(R (R Z5086 u62 62) u126 126),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R u96 Z1431 96),(R Z6222 u47 47),(R u96 Z1431 96),(R u96 Z1431 96)⟩,⟨Z2582,Z7080,Z2582,Z2582⟩,⟨Z3729,(R Z7759 u46 46),Z3729,Z3729⟩⟩,⟨⟨(R Z784 u32 32),(R Z5339 u127 127),(R Z784 u32 32),(R Z784 u32 32)⟩,⟨Z1706,Z6562,Z1706,Z1706⟩,⟨(R u53 Z2763 53),(R Z7235 u47 47),(R u53 Z2763 53),(R u53 Z2763 53)⟩,(R (R (R Z4044 u62 62) u78 78) u126 126)⟩⟩,⟨⟨⟨(R u68 Z167 68),(R (R (R Z4721 u62 62) u124 124) u126 126),(R u68 Z167 68),(R u68 Z167 68)⟩,⟨Z1087,(R (R Z5718 u103 103) u112 112),Z1087,Z1087⟩,⟨Z1972,Z6823,Z1972,Z1972⟩,⟨(R u57 (R u53 Z3116 53) 57),Z7481,(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R u68 Z373 68),Z4907,(R u68 Z373 68),(R u68 Z373 68)⟩,⟨(R u121 Z1270 121),Z6002,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2247,(R Z6967 u46 46),Z2247,Z2247⟩,⟨Z3546,(R Z7648 u46 46),Z3546,Z3546⟩⟩,⟨⟨(R u77 Z637 77),(R (R (R Z5190 u62 62) u124 124) u126 126),(R u77 Z637 77),(R u77 Z637 77)⟩,⟨Z1505,(R Z6340 u47 47),Z1505,Z1505⟩,⟨Z2647,(R Z7114 u46 46),Z2647,Z2647⟩,⟨Z3764,(R Z7799 u46 46),Z3764,Z3764⟩⟩,⟨⟨Z887,(R Z5407 u127 127),Z887,Z887⟩,⟨Z1765,(R Z6658 u46 46),Z1765,Z1765⟩,⟨(R u128 (R u120 Z2890 120) 128),(R Z7268 u46 46),(R u128 (R u120 Z2890 120) 128),(R u128 (R u120 Z2890 120) 128)⟩,(R (R Z4184 u62 62) u126 126)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28936 ok28936)
