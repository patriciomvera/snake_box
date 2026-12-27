import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1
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
private def s26164 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 1089590) (lf 90119) (lf 90119)) (node (lf 96218744414351) (lf 12483231802) (lf 96218744414351) (lf 96218744414351)) (node (lf 16443416773) (lf 1022435875017654328) (lf 16443416773) (lf 16443416773)) (node (lf 17114783959) (lf 936856480001851424) (lf 17114783959) (lf 17114783959))) (node (node (lf 1646745) (lf 17046741118) (lf 1646745) (lf 1646745)) (node (lf 1515577) (lf 138553095848026) (lf 1515577) (lf 1515577)) (node (lf 193520556703776) (lf 14898429964) (lf 193520556703776) (lf 193520556703776)) (node (lf 3326221) (lf 999903582692556848) (lf 3326221) (lf 3326221))) (node (node (lf 2214797335) (lf 1135033558995271782) (lf 2214797335) (lf 2214797335)) (node (lf 116561655931012) (lf 8855473099850629562452) (lf 116561655931012) (lf 116561655931012)) (node (lf 109412288176133264657432618) (lf 1153029266276384782) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (node (lf 3359055) (lf 1044957173837004888) (lf 3359055) (lf 3359055))) (node (node (lf 3825606697) (lf 9298239972726016966702) (lf 3825606697) (lf 3825606697)) (node (lf 114912858267791) (lf 127558583386132) (lf 114912858267791) (lf 114912858267791)) (node (lf 141303419347121) (lf 747680005542428694) (lf 141303419347121) (lf 141303419347121)) (lf 3187075))) (node (node (node (lf 1335431) (lf 8926462006) (lf 1335431) (lf 1335431)) (node (lf 11216124826914660876304) (lf 981886981401952314) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 122609976533143) (lf 17180680252) (lf 122609976533143) (lf 122609976533143)) (node (lf 2072701) (lf 1153012775078117412) (lf 2072701) (lf 2072701))) (node (node (lf 1171471) (lf 113258623926350) (lf 1171471) (lf 1171471)) (node (lf 11585104751532957909034) (lf 139653412798566) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 108203214782563847118798918) (lf 140751447654412) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3260709) (lf 1153025970560024632) (lf 3260709) (lf 3260709))) (node (node (lf 1794235) (lf 116559775957036) (lf 1794235) (lf 1794235)) (node (lf 1646665) (lf 8053882976) (lf 1646665) (lf 1646665)) (node (lf 8389533805) (lf 90162369658900) (lf 8389533805) (lf 8389533805)) (lf 3277145)) (node (node (lf 3959808043) (lf 1035926877187440692) (lf 3959808043) (lf 3959808043)) (node (lf 62127843434573) (lf 124805710135328) (lf 62127843434573) (lf 62127843434573)) (node (lf 974947) (lf 122055857504278) (lf 974947) (lf 974947)) (lf 9060139013))) (node (node (node (lf 1105927) (lf 102263507648570) (lf 1105927) (lf 1105927)) (node (lf 3557187603) (lf 116562057658446) (lf 3557187603) (lf 3557187603)) (node (lf 103972048137830297584074776) (lf 1022435876628267088) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 141304358887647) (lf 6789194543922755797030) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 3288473613) (lf 117654455762951) (lf 3288473613) (lf 3288473613)) (node (lf 4228341807) (lf 119853479051340) (lf 4228341807) (lf 4228341807)) (node (lf 66528037642343) (lf 7969669057857863204878) (lf 66528037642343) (lf 66528037642343)) (node (lf 3473719) (lf 122059749982268) (lf 3473719) (lf 3473719))) (node (node (lf 8338730055520019054755) (lf 8855364991469339918380) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 14564270277) (lf 124805575901196) (lf 14564270277) (lf 14564270277)) (node (lf 7584211023) (lf 936845484885409812) (lf 7584211023) (lf 7584211023)) (lf 3391845)) (node (node (lf 33538393350157) (lf 14630469686) (lf 33538393350157) (lf 33538393350157)) (node (lf 1080978823360086160) (lf 1022418281489170468) (lf 1080978823360086160) (lf 1080978823360086160)) (node (lf 2056371) (lf 1044957169407819798) (lf 2056371) (lf 2056371)) (lf 1080958476085460999))) (node (node (node (lf 335897) (lf 1106020) (lf 335897) (lf 335897)) (node (lf 134702591025317) (lf 14228062292) (lf 134702591025317) (lf 134702591025317)) (node (lf 14698569931) (lf 792711602964119564) (lf 14698569931) (lf 14698569931)) (node (lf 3162371) (lf 1153030367398641702) (lf 3162371) (lf 3162371))) (node (node (lf 1466515) (lf 126452763508832) (lf 1466515) (lf 1466515)) (node (lf 13356277955) (lf 9298113889528636407886) (lf 13356277955) (lf 13356277955)) (node (lf 131957033582760) (lf 7674638246268285353998) (lf 131957033582760) (lf 131957033582760)) (node (lf 3350935) (lf 8560226106682844512324) (lf 3350935) (lf 3350935))) (node (node (lf 88859811120682653817520134) (lf 116559910174766) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 42336231399437) (lf 1022424877082640398) (lf 42336231399437) (lf 42336231399437)) (node (lf 17114718383) (lf 140751447654420) (lf 17114718383) (lf 17114718383)) (lf 3408241)) (node (node (lf 34637904994343) (lf 1135026961187029046) (lf 34637904994343) (lf 34637904994343)) (node (lf 8043744303020015894674) (lf 96763667513392) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 16980549845) (lf 140749299908640) (lf 16980549845) (lf 16980549845)) (lf 1080959577141149742)))) (node (node (node (node (lf 155659) (lf 113258623778870) (lf 155659) (lf 155659)) (node (lf 131404458745999) (lf 102261024456762) (lf 131404458745999) (lf 131404458745999)) (node (lf 12618104419557713788998) (lf 104460248924220) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 13872496543863466164312) (lf 122059078811680) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 1006739467) (lf 6711508999) (lf 1006739467) (lf 1006739467)) (node (lf 11511025036863824265240) (lf 16107044960) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 843875) (lf 972867685371379724) (lf 843875) (lf 843875)) (node (lf 3195157) (lf 999913478297354288) (lf 3195157) (lf 3195157))) (node (node (lf 3825410069) (lf 138547391594616) (lf 3825410069) (lf 3825410069)) (node (lf 98531217785703672605851654) (lf 1135023662652391508) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1941675) (lf 1153035863346249742) (lf 1941675) (lf 1941675)) (lf 3490127)) (node (node (lf 11879653543) (lf 12080218164) (lf 11879653543) (lf 11879653543)) (node (lf 122609439694991) (lf 1022418280549646358) (lf 122609439694991) (lf 122609439694991)) (node (lf 132506789224625) (lf 1153012774138593302) (lf 132506789224625) (lf 132506789224625)) (lf 3416479))) (node (node (node (lf 1597579) (lf 139647037456438) (lf 1597579) (lf 1597579)) (node (lf 132503030849681) (lf 102262635266106) (lf 132503030849681) (lf 132503030849681)) (node (lf 9076798002144061571222) (lf 972881979761164350) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 1711436586065690684) (lf 7231952429390097743908) (lf 1711436586065690684) (lf 1711436586065690684))) (node (node (lf 113811198713999) (lf 113258624122958) (lf 113811198713999) (lf 113811198713999)) (node (lf 33539064504365) (lf 16912449656) (lf 33539064504365) (lf 33539064504365)) (node (lf 131407143297191) (lf 675618010907705358) (lf 131407143297191) (lf 131407143297191)) (node (lf 3457325) (lf 8560226100085774745656) (lf 3457325) (lf 3457325))) (node (node (lf 2214780943) (lf 11543543852) (lf 2214780943) (lf 2214780943)) (node (lf 7047028807) (lf 1135033558256894052) (lf 7047028807) (lf 7047028807)) (node (lf 7315693645) (lf 104457765650452) (lf 7315693645) (lf 7315693645)) (lf 3391835)) (node (node (lf 11611234467) (lf 954862083760619572) (lf 11611234467) (lf 11611234467)) (node (lf 62128917192781) (lf 15234203680) (lf 62128917192781) (lf 62128917192781)) (node (lf 811059) (lf 999903580947726358) (lf 811059) (lf 811059)) (lf 11543830572))) (node (node (node (lf 581639) (lf 1105996) (lf 581639) (lf 581639)) (node (lf 12148170899) (lf 13825245262) (lf 12148170899) (lf 12148170899)) (node (lf 977398781112287384) (lf 140752723771472) (lf 977398781112287384) (lf 977398781112287384)) (node (lf 9445881521099734106334) (lf 1153018272770555942) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 5436219409) (lf 1135024762163740679) (lf 5436219409) (lf 5436219409)) (node (lf 69823216672815) (lf 138546787385420) (lf 69823216672815) (lf 69823216672815)) (node (lf 66527500754985) (lf 828740400520101902) (lf 66527500754985) (lf 66527500754985)) (node (lf 3227961) (lf 17181687868) (lf 3227961) (lf 3227961))) (node (node (lf 88255274414891845003001860) (lf 1080958476085887020) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 15638143177) (lf 6644269068) (lf 15638143177) (lf 15638143177)) (node (lf 7449927727) (lf 972878680487821332) (lf 7449927727) (lf 7449927727)) (lf 3359079)) (node (node (lf 97318390292645) (lf 16107044918) (lf 97318390292645) (lf 97318390292645)) (node (lf 6107603027) (lf 1022435873675477028) (lf 6107603027) (lf 6107603027)) (node (lf 9224480056518695862450) (lf 90163980304416) (lf 9224480056518695862450) (lf 9224480056518695862450)) (lf 11678048302))) (node (node (node (lf 1187975) (lf 15436144742) (lf 1187975) (lf 1187975)) (node (lf 1098979476296319140) (lf 14362083414) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 16913219796) (lf 2147647500) (lf 16913219796) (lf 16913219796)) (node (lf 3514795) (lf 1153040263003439142) (lf 3514795) (lf 3514795))) (node (node (lf 10182981059645284720644) (lf 138547391594592) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 14161633475) (lf 1035941172046774350) (lf 14161633475) (lf 14161633475)) (node (lf 131957033337000) (lf 999900281875922958) (lf 131957033337000) (lf 131957033337000)) (node (lf 3227973) (lf 1153049061109858372) (lf 3227973) (lf 3227973))) (node (node (lf 8486285992611741450374) (lf 11677761582) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 12249124497688531386380) (lf 140754333843470) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 13577312605488510992464) (lf 17181687828) (lf 13577312605488510992464) (lf 13577312605488510992464)) (lf 3359091)) (node (node (lf 25841409253391) (lf 1135033558256894006) (lf 25841409253391) (lf 25841409253391)) (node (lf 46734814781461) (lf 1044959919931719728) (lf 46734814781461) (lf 46734814781461)) (node (lf 2023543) (lf 122058139172896) (lf 2023543) (lf 2023543)) (lf 12080021511)))) (node (node (node (node (lf 548883) (lf 119855693643830) (lf 548883) (lf 548883)) (node (lf 8781505959783715651726) (lf 8855364999165921312826) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 122610110882003) (lf 114355853721660) (lf 122610110882003) (lf 122610110882003)) (node (lf 1024123) (lf 1044949469739221024) (lf 1024123) (lf 1024123))) (node (node (lf 11476787339) (lf 131948912148487) (lf 11476787339) (lf 11476787339)) (node (lf 101716906541208) (lf 15435874404) (lf 101716906541208) (lf 101716906541208)) (node (lf 1859779) (lf 972874282441244684) (lf 1859779) (lf 1859779)) (node (lf 3326229) (lf 1044957171152650288) (lf 3326229) (lf 3326229))) (node (node (lf 5973155865) (lf 98967589650476) (lf 5973155865) (lf 5973155865)) (node (lf 118211393151171) (lf 119854821277786) (lf 118211393151171) (lf 118211393151171)) (node (lf 1859787) (lf 140752387686414) (lf 1859787) (lf 1859787)) (lf 3473749)) (node (node (lf 12416524453) (lf 119858847760436) (lf 12416524453) (lf 12416524453)) (node (lf 8781650092566125297862) (lf 1022431474689376278) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 8892402629997261095088) (lf 1153018271696814102) (lf 8892402629997261095088) (lf 8892402629997261095088)) (lf 3539325))) (node (node (node (lf 7158066364012550996100) (lf 102263507484730) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1080961229026328744) (lf 14630469708) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 1777753) (lf 124809469526084) (lf 1777753) (lf 1777753)) (node (lf 1720444884832141422) (lf 1153022670682914852) (lf 1720444884832141422) (lf 1720444884832141422))) (node (node (lf 927837190414786694) (lf 116557158842452) (lf 927837190414786694) (lf 927837190414786694)) (node (lf 1423171021246464044) (lf 1080977167783411788) (lf 1423171021246464044) (lf 1423171021246464044)) (node (lf 8781695141208057757862) (lf 1044913185855012878) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3260721) (lf 1153040264211398712) (lf 3260721) (lf 3260721))) (node (node (lf 157234323701774) (lf 138550008840236) (lf 157234323701774) (lf 157234323701774)) (node (lf 5973352521) (lf 1135033558257041510) (lf 5973352521) (lf 5973352521)) (node (lf 7315497005) (lf 17180131348) (lf 7315497005) (lf 7315497005)) (lf 3539291)) (node (node (lf 11745452171) (lf 12482723894) (lf 11745452171) (lf 11745452171)) (node (lf 101553901283135817486237712) (lf 124808529051680) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 2007267) (lf 999907978994302998) (lf 2007267) (lf 2007267)) (lf 954857687928700972))) (node (node (node (lf 1630343) (lf 14227767303) (lf 1630343) (lf 1630343)) (node (lf 31339638579221) (lf 138552290541646) (lf 31339638579221) (lf 31339638579221)) (node (lf 1558312547387064394) (lf 1044959922616074328) (lf 1558312547387064394) (lf 1558312547387064394)) (node (lf 9408965512754617893054) (lf 8560118003799113007142) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 1204243) (lf 119855827943514) (lf 1204243) (lf 1204243)) (node (lf 12819316910) (lf 1080990361923141708) (lf 12819316910) (lf 12819316910)) (node (lf 66527500738633) (lf 1044913185855111182) (lf 66527500738633) (lf 66527500738633)) (node (lf 3391803) (lf 999917877283455038) (lf 3391803) (lf 3391803))) (node (node (lf 6641602578041397330052) (lf 810743597149618222) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 6107553867) (lf 124808529051660) (lf 6107553867) (lf 6107553867)) (node (lf 16175194343) (lf 127550328635412) (lf 16175194343) (lf 16175194343)) (lf 3211625)) (node (node (lf 1062946280693907620) (lf 8053686326) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 14430150867) (lf 91266109374502) (lf 14430150867) (lf 14430150867)) (node (lf 8121131093) (lf 1044926379994693664) (lf 8121131093) (lf 8121131093)) (lf 954858787440328750))) (node (node (node (lf 1187973) (lf 1089656) (lf 1187973) (lf 1187973)) (node (lf 31339772796951) (lf 14362280022) (lf 31339772796951) (lf 31339772796951)) (node (lf 140202699579599) (lf 17180033036) (lf 140202699579599) (lf 140202699579599)) (node (lf 3227913) (lf 999900284157624368) (lf 3227913) (lf 3227913))) (node (node (lf 84023517546404981246148614) (lf 131950455947364) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 55531042086981) (lf 9298122900026426048596) (lf 55531042086981) (lf 55531042086981)) (node (lf 892971) (lf 122055320633358) (lf 892971) (lf 892971)) (node (lf 3211591) (lf 1153040265150922822) (lf 3211591) (lf 3211591))) (node (node (lf 1384489) (lf 138550143057966) (lf 1384489) (lf 1384489)) (node (lf 44535523106831) (lf 124805710135316) (lf 44535523106831) (lf 44535523106831)) (node (lf 141303419363561) (lf 828744798566613014) (lf 141303419363561) (lf 141303419363561)) (lf 3506547)) (node (node (lf 105015240155307) (lf 113262180548666) (lf 105015240155307) (lf 105015240155307)) (node (lf 12544308436063486623764) (lf 124806918275128) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 8121147447) (lf 118753161871392) (lf 8121147447) (lf 8121147447)) (lf 954862085975212084)))) (node (node (node (node (lf 1335429) (lf 8926298166) (lf 1335429) (lf 1335429)) (node (lf 62125695688749) (lf 963872582892437562) (lf 62125695688749) (lf 62125695688749)) (node (lf 135804250415255) (lf 14898978876) (lf 135804250415255) (lf 135804250415255)) (node (lf 2072827) (lf 127558247841824) (lf 2072827) (lf 2072827))) (node (node (lf 42334217707533) (lf 138547391594572) (lf 42334217707533) (lf 42334217707533)) (node (lf 94905178124558541550665770) (lf 17046683748) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 107598678076773038304280612) (lf 140749836845068) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3211553) (lf 936849882932019256) (lf 3211553) (lf 3211553))) (node (node (lf 1532051) (lf 11543167020) (lf 1532051) (lf 1532051)) (node (lf 7896134315035445444742) (lf 9298194960918998990938) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1663147) (lf 972859988789870612) (lf 1663147) (lf 1663147)) (lf 3424599)) (node (node (lf 15637881001) (lf 131953475846196) (lf 15637881001) (lf 15637881001)) (node (lf 8781650092566125265038) (lf 138003608682518) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 974965) (lf 8560117995003019984918) (lf 974965) (lf 974965)) (lf 3441023))) (node (node (node (lf 303109) (lf 954865384644313146) (lf 303109) (lf 303109)) (node (lf 1080961228892078224) (lf 16107044940) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 66526963769429) (lf 1022435875957178438) (lf 66526963769429) (lf 66526963769429)) (node (lf 14093884496544902529086) (lf 1153030367264423972) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 2214731791) (lf 1144030862645379156) (lf 2214731791) (lf 2214731791)) (node (lf 1564735) (lf 116554675683404) (lf 1564735) (lf 1564735)) (node (lf 62129454243941) (lf 6789077437138304417806) (lf 62129454243941) (lf 62129454243941)) (node (lf 3522869) (lf 122058541875260) (lf 3522869) (lf 3522869))) (node (node (lf 11208532131) (lf 94564443062316) (lf 11208532131) (lf 11208532131)) (node (lf 14027399367) (lf 124807724097604) (lf 14027399367) (lf 14027399367)) (node (lf 138554573168812) (lf 140748494503956) (lf 138554573168812) (lf 138554573168812)) (lf 3440993)) (node (node (lf 26941055131661) (lf 622646) (lf 26941055131661) (lf 26941055131661)) (node (lf 131955422773448) (lf 17181728800) (lf 131955422773448) (lf 131955422773448)) (node (lf 2023651) (lf 1153035863883120662) (lf 2023651) (lf 2023651)) (lf 94566926286892))) (node (node (node (lf 335879) (lf 14630838362) (lf 335879) (lf 335879)) (node (lf 33538661720085) (lf 14227865684) (lf 33538661720085) (lf 33538661720085)) (node (lf 14967070931) (lf 140753059471464) (lf 14967070931) (lf 14967070931)) (node (lf 17249059068) (lf 140748628918310) (lf 17249059068) (lf 17249059068))) (node (node (lf 10109185075051545919507) (lf 1135026961791287386) (lf 10109185075051545919507) (lf 10109185075051545919507)) (node (lf 17047216302) (lf 1144046255204073548) (lf 17047216302) (lf 17047216302)) (node (lf 108807456308923179341512744) (lf 7010510423617259749390) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3522875) (lf 8560181070686570725444) (lf 3522875) (lf 3522875))) (node (node (lf 810742502202318980) (lf 95665565122606) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 14698504387) (lf 17181728780) (lf 14698504387) (lf 14698504387)) (node (lf 17114718439) (lf 140750642249748) (lf 17114718439) (lf 17114718439)) (lf 3457387)) (node (node (lf 1433647) (lf 1135023662652096566) (lf 1433647) (lf 1433647)) (node (lf 14698602707) (lf 1022431475763118118) (lf 14698602707) (lf 14698602707)) (node (lf 8389566517) (lf 882802288551657504) (lf 8389566517) (lf 8389566517)) (lf 95666572099630))) (node (node (node (lf 1253521) (lf 16912523388) (lf 1253521) (lf 1253521)) (node (lf 34638307581975) (lf 14630551642) (lf 34638307581975) (lf 34638307581975)) (node (lf 139652943790286) (lf 96760244731916) (lf 139652943790286) (lf 139652943790286)) (node (lf 3195149) (lf 972874282441343024) (lf 3195149) (lf 3195149))) (node (node (lf 117657945956486) (lf 138547525812324) (lf 117657945956486) (lf 117657945956486)) (node (lf 97926681115943860034904068) (lf 1135023662652194900) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 909355) (lf 7969849201842958352398) (lf 909355) (lf 909355)) (node (lf 3391821) (lf 8560262142076933308496) (lf 3391821) (lf 3391821))) (node (node (lf 7046766631) (lf 9298140893534214635566) (lf 7046766631) (lf 7046766631)) (node (lf 114912858300615) (lf 124807723646996) (lf 114912858300615) (lf 114912858300615)) (node (lf 141303419347177) (lf 1044917583901622294) (lf 141303419347177) (lf 141303419347177)) (lf 3424633)) (node (node (lf 105015240155279) (lf 12483035194) (lf 105015240155279) (lf 105015240155279)) (node (lf 119311307530437) (lf 1022425979412856888) (lf 119311307530437) (lf 119311307530437)) (node (lf 7986798679) (lf 936853181466918944) (lf 7986798679) (lf 7986798679)) (lf 98962757812231))))) (node (node (node (node (node (lf 155655) (lf 1105974) (lf 155655) (lf 155655)) (node (lf 105015105904783) (lf 138550948364346) (lf 105015105904783) (lf 105015105904783)) (node (lf 1098997070630109380) (lf 122058139525176) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 16577781975) (lf 122058944577568) (lf 16577781975) (lf 16577781975))) (node (node (lf 1646761) (lf 17046683655) (lf 1646761) (lf 1646761)) (node (lf 66524279136309) (lf 139652607492186) (lf 66524279136309) (lf 66524279136309)) (node (lf 1585320401054597152) (lf 127550328406028) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3162383) (lf 1153025970023153712) (lf 3162383) (lf 3162383))) (node (node (lf 3825410071) (lf 1135039056419192944) (lf 3825410071) (lf 3825410071)) (node (lf 1630279) (lf 1035944470581657684) (lf 1630279) (lf 1630279)) (node (lf 1958125) (lf 1153030365788028942) (lf 1958125) (lf 1958125)) (node (lf 3408207) (lf 140752388292696) (lf 3408207) (lf 3408207))) (node (node (lf 7046832169) (lf 12080037940) (lf 7046832169) (lf 7046832169)) (node (lf 122609573945487) (lf 17181728788) (lf 122609573945487) (lf 122609573945487)) (node (lf 132507057660081) (lf 7010510428015306260502) (lf 132507057660081) (lf 132507057660081)) (lf 3219847))) (node (node (node (lf 1597575) (lf 8053506055) (lf 1597575) (lf 1597575)) (node (lf 97318524526761) (lf 9298140900131284402234) (lf 97318524526761) (lf 97318524526761)) (node (lf 135804653068439) (lf 17181728828) (lf 135804653068439) (lf 135804653068439)) (node (lf 1711436586065756268) (lf 7969786163542802956324) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 5301739535) (lf 1035941173053407310) (lf 5301739535) (lf 5301739535)) (node (lf 12819325107) (lf 16107110512) (lf 12819325107) (lf 12819325107)) (node (lf 108203214782563847118798886) (lf 140751984590860) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3309861) (lf 999907981276004408) (lf 3309861) (lf 3309861))) (node (node (lf 14698373267) (lf 117659287601196) (lf 14698373267) (lf 14698373267)) (node (lf 4899528773) (lf 126451891093600) (lf 4899528773) (lf 4899528773)) (node (lf 7584194637) (lf 96760244731924) (lf 7584194637) (lf 7584194637)) (lf 3293529)) (node (node (lf 3959775267) (lf 98964100186164) (lf 3959775267) (lf 3959775267)) (node (lf 44535523155985) (lf 124806381305888) (lf 44535523155985) (lf 44535523155985)) (node (lf 974931) (lf 140747555176470) (lf 974931) (lf 974931)) (lf 810742494416699399))) (node (node (node (lf 122887) (lf 102263507681338) (lf 122887) (lf 122887)) (node (lf 3959873587) (lf 117661569302606) (lf 3959873587) (lf 3959873587)) (node (lf 119311374647496) (lf 124809469624400) (lf 119311374647496) (lf 119311374647496)) (node (lf 141304358887615) (lf 792724797909237798) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 5435957261) (lf 117656804687958) (lf 5435957261) (lf 5435957261)) (node (lf 69823216705583) (lf 1135026961187029068) (lf 69823216705583) (lf 69823216705583)) (node (lf 62129454243913) (lf 999881590177972238) (lf 62129454243913) (lf 62129454243913)) (node (lf 3506487) (lf 140751447654460) (lf 3506487) (lf 3506487))) (node (node (lf 1351717) (lf 8855392013067104190508) (lf 1351717) (lf 1351717)) (node (lf 15638012101) (lf 124805710135308) (lf 15638012101) (lf 15638012101)) (node (lf 7584210991) (lf 1044931877552914452) (lf 7584210991) (lf 7584210991)) (lf 3424613)) (node (node (lf 33538124849165) (lf 786486) (lf 33538124849165) (lf 33538124849165)) (node (lf 131955422724240) (lf 90166597746724) (lf 131955422724240) (lf 131955422724240)) (node (lf 1859795) (lf 140752387751958) (lf 1859795) (lf 1859795)) (lf 1135001673023848492))) (node (node (node (lf 598041) (lf 15435874309) (lf 598041) (lf 598041)) (node (lf 101167217918116) (lf 138552693194836) (lf 101167217918116) (lf 101167217918116)) (node (lf 1794261) (lf 936826793187459084) (lf 1794261) (lf 1794261)) (node (lf 3227907) (lf 999913477626265638) (lf 3227907) (lf 3227907))) (node (node (lf 1728659) (lf 126452897726560) (lf 1728659) (lf 1728659)) (node (lf 13624713411) (lf 9298140911126400680014) (lf 13624713411) (lf 13624713411)) (node (lf 1080992019110232232) (lf 999895883829346318) (lf 1080992019110232232) (lf 1080992019110232232)) (node (lf 3547567) (lf 1153035866970128452) (lf 3547567) (lf 3547567))) (node (node (lf 88859811120685952419553286) (lf 117659421818926) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 44535388872717) (lf 1022431474152505358) (lf 44535388872717) (lf 44535388872717)) (node (lf 16040714415) (lf 122060286918676) (lf 16040714415) (lf 16040714415)) (lf 3441009)) (node (node (lf 26941189316623) (lf 138546787385398) (lf 26941189316623) (lf 26941189316623)) (node (lf 1744981) (lf 124806381404208) (lf 1744981) (lf 1744981)) (node (lf 16980549813) (lf 101159096746016) (lf 16980549813) (lf 16980549813)) (lf 95666572296238)))) (node (node (node (node (lf 286731) (lf 116557292929078) (lf 286731) (lf 286731)) (node (lf 7010555477762724118670) (lf 1080966172667117626) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 12618104419557713788950) (lf 107758783856700) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 13872496543863466164280) (lf 1044943972181000224) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 2885787659) (lf 9060515916) (lf 2885787659) (lf 2885787659)) (node (lf 11511308765289616048152) (lf 983136) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 811075) (lf 140748494503948) (lf 811075) (lf 811075)) (node (lf 3227925) (lf 1153035865627951152) (lf 3227925) (lf 3227925))) (node (node (lf 5972893717) (lf 138547525812344) (lf 5972893717) (lf 5972893717)) (node (lf 98531217821732469624815622) (lf 9298140915524447191126) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1958115) (lf 999917874062229518) (lf 1958115) (lf 1958115)) (lf 3244369)) (node (node (lf 12416524455) (lf 113261777895476) (lf 12416524455) (lf 12416524455)) (node (lf 122609439662223) (lf 82470016352278) (lf 122609439662223) (lf 122609439662223)) (node (lf 141303419117745) (lf 792716001816215574) (lf 141303419117745) (lf 141303419117745)) (lf 3441021))) (node (node (node (lf 1335443) (lf 12483338298) (lf 1335443) (lf 1335443)) (node (lf 132503030833321) (lf 13825065036) (lf 132503030833321) (lf 132503030833321)) (node (lf 9076770979996205891734) (lf 1022425980218163268) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 14020088513050675347516) (lf 7674674287159932289060) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 783705509597364358) (lf 1135020364721520718) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 68723570860085) (lf 17046683768) (lf 68723570860085) (lf 68723570860085)) (node (lf 135805189808295) (lf 78069352267790) (lf 135805189808295) (lf 135805189808295)) (node (lf 3457327) (lf 1153035866164822072) (lf 3457327) (lf 3457327))) (node (node (lf 4228128791) (lf 126455380754476) (lf 4228128791) (lf 4228128791)) (node (lf 5436416069) (lf 131949449314404) (lf 5436416069) (lf 5436416069)) (node (lf 7315693613) (lf 118753161642004) (lf 7315693613) (lf 7315693613)) (lf 3440987)) (node (node (lf 12550774955) (lf 963869282746941492) (lf 12550774955) (lf 12550774955)) (node (lf 53331750395921) (lf 124807320944672) (lf 53331750395921) (lf 53331750395921)) (node (lf 679987) (lf 1153025968278323222) (lf 679987) (lf 679987)) (lf 94566926090284))) (node (node (node (lf 1171591) (lf 13825531982) (lf 1171591) (lf 1171591)) (node (lf 12550824099) (lf 126457662455886) (lf 12550824099) (lf 12550824099)) (node (lf 119311374549144) (lf 140751448006736) (lf 119311374549144) (lf 119311374549144)) (node (lf 9445881521099734106302) (lf 828753594928267302) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 11879456911) (lf 1135024762902249558) (lf 11879456911) (lf 11879456911)) (node (lf 8523341879) (lf 126450683117644) (lf 8523341879) (lf 8523341879)) (node (lf 66528037642341) (lf 936826793187606542) (lf 66528037642341) (lf 66528037642341)) (node (lf 3277113) (lf 140753058463804) (lf 3277113) (lf 3277113))) (node (node (lf 99517145063587) (lf 8855473077860397006892) (lf 99517145063587) (lf 99517145063587)) (node (lf 1663051) (lf 15234203660) (lf 1663051) (lf 1663051)) (node (lf 8523735119) (lf 1044936275599491092) (lf 8523735119) (lf 8523735119)) (lf 3424615)) (node (node (lf 130304007577765) (lf 983094) (lf 130304007577765) (lf 130304007577765)) (node (lf 5704933395) (lf 1044959919126413348) (lf 5704933395) (lf 5704933395)) (node (lf 2007157) (lf 122056796831776) (lf 2007157) (lf 2007157)) (lf 95666437718062))) (node (node (node (lf 1253511) (lf 16107217008) (lf 1253511) (lf 1253511)) (node (lf 134152566751396) (lf 14362116182) (lf 134152566751396) (lf 134152566751396)) (node (lf 122610245099727) (lf 96760244633612) (lf 122610245099727) (lf 122610245099727)) (node (lf 3383707) (lf 140752387883046) (lf 3383707) (lf 3383707))) (node (node (lf 1237015) (lf 138547525812320) (lf 1237015) (lf 1237015)) (node (lf 8338874188302428700867) (lf 9298194954321929224270) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 909421) (lf 8560117990604973473806) (lf 909421) (lf 909421)) (node (lf 3260741) (lf 8560226107782356140102) (lf 3260741) (lf 3260741))) (node (node (lf 1035920284480454790) (lf 126455514972206) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 12249124496039062568972) (lf 124804636262420) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 13577312605488510992432) (lf 140753058463764) (lf 13577312605488510992432) (lf 13577312605488510992432)) (lf 3391859)) (node (node (lf 34637770711055) (lf 1135039055815114806) (lf 34637770711055) (lf 34637770711055)) (node (lf 48933972254741) (lf 140752723509296) (lf 48933972254741) (lf 48933972254741)) (node (lf 8523817079) (lf 1044936275599491104) (lf 8523817079) (lf 8523817079)) (lf 12080701492)))) (node (node (node (node (lf 77978150488493595035746308) (lf 119855827861558) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 8781505959783715618958) (lf 927843785873408058) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 122610110881991) (lf 124808529051708) (lf 122610110881991) (lf 122610110881991)) (node (lf 1040507) (lf 140751447654432) (lf 1040507) (lf 1040507))) (node (node (lf 13624270987) (lf 131950455947340) (lf 13624270987) (lf 13624270987)) (node (lf 12416516248) (lf 16107044964) (lf 12416516248) (lf 12416516248)) (node (lf 1859747) (lf 122057602236428) (lf 1859747) (lf 1859747)) (node (lf 3162391) (lf 140752387964976) (lf 3162391) (lf 3162391))) (node (node (lf 12416393367) (lf 810742496027377708) (lf 12416393367) (lf 12416393367)) (node (lf 127007486173379) (lf 1135026961187078234) (lf 127007486173379) (lf 127007486173379)) (node (lf 1859755) (lf 1153049057485979662) (lf 1859755) (lf 1859755)) (lf 3490133)) (node (node (lf 15637749925) (lf 12080382004) (lf 15637749925) (lf 15637749925)) (node (lf 8191291231262545068174) (lf 972859989528608790) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 9445818464107209818288) (lf 828744798835245078) (lf 9445818464107209818288) (lf 9445818464107209818288)) (lf 3359103))) (node (node (node (lf 1089541) (lf 102263641702458) (lf 1089541) (lf 1089541)) (node (lf 8855234388183685070992) (lf 786508) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 53332287348821) (lf 1044959921273897028) (lf 53332287348821) (lf 53332287348821)) (node (lf 14093884496544902529086) (lf 936838887815741476) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 927837190347636870) (lf 116554944118791) (lf 927837190347636870) (lf 927837190347636870)) (node (lf 1423205656064114740) (lf 113257751363660) (lf 1423205656064114740) (lf 1423205656064114740)) (node (lf 9076843046387410583718) (lf 140747017977870) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3309873) (lf 1044957171689521208) (lf 3309873) (lf 3309873))) (node (node (lf 6509830161) (lf 139649520484396) (lf 6509830161) (lf 6509830161)) (node (lf 7047094345) (lf 1144052852273938552) (lf 7047094345) (lf 7047094345)) (node (lf 16980517101) (lf 828752495148040212) (lf 16980517101) (lf 16980517101)) (lf 3318163)) (node (node (lf 12550758563) (lf 927843783054671926) (lf 12550758563) (lf 12550758563)) (node (lf 101553901350691461298454544) (lf 124809065988128) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 2007251) (lf 1153030366324899862) (lf 2007251) (lf 2007251)) (lf 963864887183458348))) (node (node (node (lf 57349) (lf 14228185172) (lf 57349) (lf 57349)) (node (lf 33538930286629) (lf 139651802185806) (lf 33538930286629) (lf 33538930286629)) (node (lf 190223699632210) (lf 140751984681048) (lf 190223699632210) (lf 190223699632210)) (node (lf 141304359002353) (lf 1153022670817132582) (lf 141304359002353) (lf 141304359002353))) (node (node (lf 1543675923) (lf 1035947770123173978) (lf 1543675923) (lf 1543675923)) (node (lf 139650796044462) (lf 126451891093580) (lf 139650796044462) (lf 139650796044462)) (node (lf 66527500738601) (lf 140747018076174) (lf 66527500738601) (lf 66527500738601)) (node (lf 3440955) (lf 1153040264614051902) (lf 3440955) (lf 3440955))) (node (node (lf 774711505958748292) (lf 11677384750) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 13893198019) (lf 124809065988108) (lf 13893198019) (lf 13893198019)) (node (lf 17114734831) (lf 17180360724) (lf 17114734831) (lf 17114734831)) (lf 3309929)) (node (node (lf 129754184655018) (lf 954876376337989686) (lf 129754184655018) (lf 129754184655018)) (node (lf 14698586323) (lf 124805710315558) (lf 14698586323) (lf 14698586323)) (node (lf 8121131061) (lf 140748628738080) (lf 8121131061) (lf 8121131061)) (lf 963865986829303854))) (node (node (node (lf 1253509) (lf 983047) (lf 1253509) (lf 1253509)) (node (lf 34638441930791) (lf 138552827412566) (lf 34638441930791) (lf 34638441930791)) (node (lf 1144036915530088654) (lf 855766396733407244) (lf 1144036915530088654) (lf 1144036915530088654)) (node (lf 3260681) (lf 8560118009296671146032) (lf 3260681) (lf 3260681))) (node (node (lf 83573018345606) (lf 8926462052) (lf 83573018345606) (lf 83573018345606)) (node (lf 97926090784102505085681668) (lf 8855419056655101018196) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 909411) (lf 1044913185855340558) (lf 909411) (lf 909411)) (node (lf 3293511) (lf 140752388145222) (lf 3293511) (lf 3293511))) (node (node (lf 2751782949) (lf 139649654702126) (lf 2751782949) (lf 2751782949)) (node (lf 12322920481182758551622) (lf 124806918242324) (lf 12322920481182758551622) (lf 12322920481182758551622)) (node (lf 132507192074449) (lf 855766396733489174) (lf 132507192074449) (lf 132507192074449)) (lf 3252619)) (node (node (lf 97318524510351) (lf 116560715481146) (lf 97318524510351) (lf 97318524510351)) (node (lf 12544308434414017740820) (lf 855785090914435128) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 8523800679) (lf 14898659360) (lf 8523800679) (lf 8523800679)) (lf 981883683739484212)))) (node (node (node (node (lf 1597573) (lf 9060515894) (lf 1597573) (lf 1597573)) (node (lf 11215841098488869093392) (lf 9298122885732774887482) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 122609976631495) (lf 15235530812) (lf 122609976631495) (lf 122609976631495)) (node (lf 2089211) (lf 17181687840) (lf 2089211) (lf 2089211))) (node (node (lf 9887652990688889487364) (lf 138547525812300) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 11585104751533025091634) (lf 131956831289446) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 107598678076771388835266596) (lf 118753161871372) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3244321) (lf 122058139205688) (lf 3244321) (lf 3244321))) (node (node (lf 1794195) (lf 102266124582956) (lf 1794195) (lf 1794195)) (node (lf 8486430125394151096454) (lf 1135026961187274842) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 9224444023323630321834) (lf 122055857192980) (lf 9224444023323630321834) (lf 9224444023323630321834)) (lf 3490135)) (node (node (lf 1400875) (lf 12080578612) (lf 1400875) (lf 1400875)) (node (lf 8781650092016033906830) (lf 1044959918186889238) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 958563) (lf 1153022669743390742) (lf 958563) (lf 958563)) (lf 3473791))) (node (node (node (lf 565253) (lf 963872583764852794) (lf 565253) (lf 565253)) (node (lf 1466419) (lf 983116) (lf 1466419) (lf 1466419)) (node (lf 66526426865737) (lf 124809469542470) (lf 66526426865737) (lf 66526426865737)) (node (lf 141304358953199) (lf 1153035864822644772) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 3288473615) (lf 981902375571374166) (lf 3288473615) (lf 3288473615)) (node (lf 34638576148527) (lf 1080981565829988428) (lf 34638576148527) (lf 34638576148527)) (node (lf 66527500755045) (lf 7010438366023221690382) (lf 66527500755045) (lf 66527500755045)) (node (lf 3359031) (lf 140750239547452) (lf 3359031) (lf 3359031))) (node (node (lf 12013838499) (lf 1080958476085723180) (lf 12013838499) (lf 12013838499)) (node (lf 14564270279) (lf 124804099325964) (lf 14564270279) (lf 14564270279)) (node (lf 1957999) (lf 1044926379994693652) (lf 1957999) (lf 1957999)) (lf 3490145)) (node (node (lf 33538124898341) (lf 13825065014) (lf 33538124898341) (lf 33538124898341)) (node (lf 114912791167120) (lf 17181925408) (lf 114912791167120) (lf 114912791167120)) (node (lf 2023635) (lf 999917874599100438) (lf 2023635) (lf 2023635)) (lf 94564711235591))) (node (node (node (lf 204817) (lf 1089632) (lf 204817) (lf 204817)) (node (lf 93091568025198314593337380) (lf 14227898452) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 1827035) (lf 140754334580840) (lf 1827035) (lf 1827035)) (node (lf 141304291885296) (lf 999903582021468198) (lf 141304291885296) (lf 141304291885296))) (node (node (lf 1237139) (lf 1135026961925505114) (lf 1237139) (lf 1237139)) (node (lf 139650796044462) (lf 138546787582028) (lf 139650796044462) (lf 139650796044462)) (node (lf 108807751456828358694338600) (lf 999890386271125518) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3244349) (lf 1153030369411907652) (lf 3244349) (lf 3244349))) (node (node (lf 1368103) (lf 102266258800686) (lf 1368103) (lf 1368103)) (node (lf 14698504331) (lf 17181925388) (lf 14698504331) (lf 14698504331)) (node (lf 16040911055) (lf 140750776483860) (lf 16040911055) (lf 16040911055)) (lf 3506539)) (node (node (lf 26941189349415) (lf 117655797940278) (lf 26941189349415) (lf 26941189349415)) (node (lf 14430134467) (lf 1022435873809694758) (lf 14430134467) (lf 14430134467)) (node (lf 7852564565) (lf 936845484885409824) (lf 7852564565) (lf 7852564565)) (lf 95666437914670))) (node (node (node (lf 1384593) (lf 16912449543) (lf 1384593) (lf 1384593)) (node (lf 93696104730989123407855654) (lf 126458467762266) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 53332287299617) (lf 101158828113932) (lf 53332287299617) (lf 53332287299617)) (node (lf 3244301) (lf 122057602334768) (lf 3244301) (lf 3244301))) (node (node (lf 117657878806662) (lf 139647037456484) (lf 117657878806662) (lf 117657878806662)) (node (lf 109964384813188) (lf 1035944469373681748) (lf 109964384813188) (lf 109964384813188)) (node (lf 811083) (lf 999903580410855438) (lf 811083) (lf 811083)) (node (lf 3440973) (lf 1153040265822011472) (lf 3440973) (lf 3440973))) (node (node (lf 3288670245) (lf 1135002771931267118) (lf 3288670245) (lf 3288670245)) (node (lf 122609573945547) (lf 124807857881108) (lf 122609573945547) (lf 122609573945547)) (node (lf 132507057856721) (lf 140747554947094) (lf 132507057856721) (lf 132507057856721)) (lf 3449251)) (node (node (lf 131404458762415) (lf 12483067962) (lf 131404458762415) (lf 131404458762415)) (node (lf 14564368581) (lf 936849884207251512) (lf 14564368581) (lf 14564368581)) (node (lf 7986798647) (lf 122058541875232) (lf 7986798647) (lf 7986798647)) (lf 98964099989511))))) (node (node (node (node (node (lf 286727) (lf 8926101558) (lf 286727) (lf 286727)) (node (lf 105015105872015) (lf 139650460008506) (lf 105015105872015) (lf 105015105872015)) (node (lf 1761367) (lf 1044959920468590648) (lf 1761367) (lf 1761367)) (node (lf 66528305946681) (lf 1044942872669356064) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 7379454317793767374980) (lf 17046757502) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 66524279136297) (lf 819296) (lf 66524279136297) (lf 66524279136297)) (node (lf 1859683) (lf 17180131340) (lf 1859683) (lf 1859683)) (node (lf 3522835) (lf 1153029268558086192) (lf 3522835) (lf 3522835))) (node (node (lf 5972893719) (lf 1135039056553410672) (lf 5972893719) (lf 5972893719)) (node (lf 56630687948871) (lf 1080980466855444564) (lf 56630687948871) (lf 56630687948871)) (node (lf 1941731) (lf 7969930266636251168782) (lf 1941731) (lf 1941731)) (node (lf 3440975) (lf 1153049062452035672) (lf 3440975) (lf 3440975))) (node (node (lf 7046897705) (lf 98962757828660) (lf 7046897705) (lf 7046897705)) (node (lf 131405666967695) (lf 17181925396) (lf 131405666967695) (lf 131405666967695)) (node (lf 141303419314385) (lf 7305658333195195957270) (lf 141303419314385) (lf 141303419314385)) (lf 3375485))) (node (node (node (lf 1204363) (lf 138547391594550) (lf 1204363) (lf 1204363)) (node (lf 97318524526737) (lf 1080966172667281466) (lf 97318524526737) (lf 97318524526737)) (node (lf 9076798002144061571270) (lf 1022424880303865918) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 14020088513050675347516) (lf 8560081973902582349860) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 5301985295) (lf 1080977169192976462) (lf 5301985295) (lf 5301985295)) (node (lf 12819325099) (lf 138554572243056) (lf 12819325099) (lf 12819325099)) (node (lf 108203214782563297027211302) (lf 17181687820) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3162407) (lf 1153030368606601272) (lf 3162407) (lf 3162407))) (node (node (lf 14698373259) (lf 119858310889516) (lf 14698373259) (lf 14698373259)) (node (lf 5436416071) (lf 1135033558256894048) (lf 5436416071) (lf 5436416071)) (node (lf 7584194605) (lf 101158828113940) (lf 7584194605) (lf 7584194605)) (lf 3342681)) (node (node (lf 3959775243) (lf 1135006070465986612) (lf 3959775243) (lf 3959775243)) (node (lf 62128917192783) (lf 124806918242336) (lf 62128917192783) (lf 62128917192783)) (node (lf 974899) (lf 7674701301061115166742) (lf 974899) (lf 974899)) (lf 94566925910060))) (node (node (node (lf 188423) (lf 1144016568994218042) (lf 188423) (lf 188423)) (node (lf 12550840499) (lf 119860592590926) (lf 12550840499) (lf 12550840499)) (node (lf 977398781112287384) (lf 1044959922079203408) (lf 977398781112287384) (lf 977398781112287384)) (node (lf 141304358756543) (lf 999895885439959078) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 3288604689) (lf 1035945571099918422) (lf 3288604689) (lf 3288604689)) (node (lf 8523341883) (lf 6711672908) (lf 8523341883) (lf 8523341883)) (node (lf 62129454243881) (lf 1153003977508569102) (lf 62129454243881) (lf 62129454243881)) (node (lf 3522871) (lf 122060286918716) (lf 3522871) (lf 3522871))) (node (node (lf 55528894341157) (lf 954857687056285740) (lf 55528894341157) (lf 55528894341157)) (node (lf 14564335817) (lf 124806381305868) (lf 14564335817) (lf 14564335817)) (node (lf 8523735143) (lf 140749299908628) (lf 8523735143) (lf 8523735143)) (lf 3457381)) (node (node (lf 90673421238059478307651620) (lf 819254) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 1728595) (lf 124805576097828) (lf 1728595) (lf 1728595)) (node (lf 1859763) (lf 1153049058022850582) (lf 1859763) (lf 1859763)) (lf 837765197128482862))) (node (node (node (lf 598057) (lf 15436128358) (lf 598057) (lf 598057)) (node (lf 1098979476296319140) (lf 139652204838996) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 2072795) (lf 122055320256524) (lf 2072795) (lf 2072795)) (node (lf 3260675) (lf 8560226090190170095654) (lf 3260675) (lf 3260675))) (node (node (lf 10182836929063844724740) (lf 131950321729632) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 13624729795) (lf 113257751511118) (lf 13624729795) (lf 13624729795)) (node (lf 128108541313192) (lf 1153018271159943182) (lf 128108541313192) (lf 128108541313192)) (node (lf 3178821) (lf 8560262135479863541828) (lf 3178821) (lf 3178821))) (node (node (lf 127005338427555) (lf 119858445107246) (lf 127005338427555) (lf 127005338427555)) (node (lf 59928551661581) (lf 1044959917650018318) (lf 59928551661581) (lf 59928551661581)) (node (lf 1974385) (lf 1044953867785797652) (lf 1974385) (lf 1974385)) (lf 3457393)) (node (node (lf 61026184060967) (lf 131948912345142) (lf 61026184060967) (lf 61026184060967)) (node (lf 48933972369477) (lf 1022424879364341808) (lf 48933972369477) (lf 48933972369477)) (node (lf 16443416757) (lf 855785088431357984) (lf 16443416757) (lf 16443416757)) (lf 98964972421172)))) (node (node (node (node (lf 548875) (lf 117656670355510) (lf 548875) (lf 548875)) (node (lf 8781505959783715651750) (lf 7822347331036307374138) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 103367511405016791359471638) (lf 124807723647036) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 13872496543863466033208) (lf 140750776483872) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 5033271307) (lf 126452897726540) (lf 5033271307) (lf 5033271307)) (node (lf 12416614568) (lf 16912449632) (lf 12416614568) (lf 12416614568)) (node (lf 811043) (lf 1044926379994693644) (lf 811043) (lf 811043)) (node (lf 3277077) (lf 999917876343930928) (lf 3277077) (lf 3277077))) (node (node (lf 3825475609) (lf 139647037456504) (lf 3825475609) (lf 3825475609)) (node (lf 98531217821735768159698950) (lf 117654455844950) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1958091) (lf 1153040261392826382) (lf 1958091) (lf 1958091)) (lf 3375445)) (node (node (lf 15637749927) (lf 116560312827956) (lf 15637749927) (lf 15637749927)) (node (lf 131405532684431) (lf 1022424877619511318) (lf 131405532684431) (lf 131405532684431)) (node (lf 9445818464107210014928) (lf 7010555464011580047382) (lf 9445818464107210014928) (lf 9445818464107210014928)) (lf 3473789))) (node (node (node (lf 1597587) (lf 12482723847) (lf 1597587) (lf 1597587)) (node (lf 132503030833297) (lf 14227767372) (lf 132503030833297) (lf 132503030833297)) (node (lf 9076798002144061472918) (lf 1022431477776384068) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 1153060609606975724) (lf 7969822192339821985828) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 927820697673220230) (lf 1135020364117164039) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 68723570860077) (lf 139654889193596) (lf 68723570860077) (lf 68723570860077)) (node (lf 9076870068535266394310) (lf 855761998686879758) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3211569) (lf 999917876880801848) (lf 3211569) (lf 3211569))) (node (node (lf 4228128783) (lf 131952938975276) (lf 4228128783) (lf 4228128783)) (node (lf 5973286981) (lf 1144046255204073572) (lf 5973286981) (lf 5973286981)) (node (lf 8389501005) (lf 14898429972) (lf 8389501005) (lf 8389501005)) (lf 3473755)) (node (node (lf 11611234443) (lf 981883681256456244) (lf 11611234443) (lf 11611234443)) (node (lf 62127843418129) (lf 124807723647008) (lf 62127843418129) (lf 62127843418129)) (node (lf 111830139851395718072385586) (lf 999906879482658838) (lf 111830139851395718072385586) (lf 111830139851395718072385586)) (lf 94563100622855))) (node (node (node (lf 1237127) (lf 14227767301) (lf 1237127) (lf 1237127)) (node (lf 837768498751226002) (lf 131955220676686) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 119311240331416) (lf 140754334384208) (lf 119311240331416) (lf 119311240331416)) (node (lf 9445881521099733975230) (lf 7010591501604692099110) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 14026940559) (lf 119855827910746) (lf 14026940559) (lf 14026940559)) (node (lf 8523341871) (lf 131948912345164) (lf 8523341871) (lf 8523341871)) (node (lf 62129454227529) (lf 972855590743441422) (lf 62129454227529) (lf 62129454227529)) (node (lf 3309881) (lf 999913479236878398) (lf 3309881) (lf 3309881))) (node (node (lf 99517413499043) (lf 1035922480349102124) (lf 99517413499043) (lf 99517413499043)) (node (lf 5302231115) (lf 124807723646988) (lf 5302231115) (lf 5302231115)) (node (lf 8523735087) (lf 140749836845076) (lf 8523735087) (lf 8523735087)) (lf 3457383)) (node (node (lf 96768634470564) (lf 16912449590) (lf 96768634470564) (lf 96768634470564)) (node (lf 6107619411) (lf 140752723410980) (lf 6107619411) (lf 6107619411)) (node (lf 8389599349) (lf 828753594659684384) (lf 8389599349) (lf 8389599349)) (lf 95666571935790))) (node (node (node (lf 1384583) (lf 16107044871) (lf 1384583) (lf 1384583)) (node (lf 134152768102564) (lf 126458199326806) (lf 134152768102564) (lf 134152768102564)) (node (lf 140202699612375) (lf 101158828015628) (lf 140202699612375) (lf 140202699612375)) (node (lf 3178761) (lf 1153049059096592422) (lf 3178761) (lf 3178761))) (node (node (lf 3691175955) (lf 126452897726564) (lf 3691175955) (lf 3691175955)) (node (lf 1613893) (lf 8043744303011894837332) (lf 1613893) (lf 1613893)) (node (lf 893027) (lf 1153022669206519822) (lf 893027) (lf 893027)) (node (lf 3342661) (lf 1153035867104346182) (lf 3342661) (lf 3342661))) (node (node (lf 1035923583082487942) (lf 131953073193006) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 1695823) (lf 15233974292) (lf 1695823) (lf 1695823)) (node (lf 111225344864161882050265136) (lf 747680004065984534) (lf 111225344864161882050265136) (lf 111225344864161882050265136)) (lf 3424627)) (node (node (lf 91277957943850287122137102) (lf 138546787582006) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 64327135043605) (lf 140754334122032) (lf 64327135043605) (lf 64327135043605)) (node (lf 8121147495) (lf 140749836845088) (lf 8121147495) (lf 8121147495)) (lf 98964972601396)))) (node (node (node (node (lf 1138821) (lf 8926265398) (lf 1138821) (lf 1138821)) (node (lf 8781505959233624260750) (lf 7896161328929044070458) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 122610110881943) (lf 118753900298300) (lf 122610110881943) (lf 122610110881943)) (node (lf 1007707) (lf 122060286918688) (lf 1007707) (lf 1007707))) (node (node (lf 1400971) (lf 8926462028) (lf 1400971) (lf 1400971)) (node (lf 101716906541208) (lf 983140) (lf 101716906541208) (lf 101716906541208)) (node (lf 57731139018789) (lf 140749299908620) (lf 57731139018789) (lf 57731139018789)) (node (lf 3326231) (lf 1153049059767681072) (lf 3326231) (lf 3326231))) (node (node (lf 14563877015) (lf 7822230229749414133804) (lf 14563877015) (lf 14563877015)) (node (lf 127008023044291) (lf 119854821310554) (lf 127008023044291) (lf 127008023044291)) (node (lf 2056395) (lf 82465519747092) (lf 2056395) (lf 2056395)) (lf 3359063)) (node (node (lf 12416589993) (lf 12080414772) (lf 12416589993) (lf 12416589993)) (node (lf 8781587041621250719886) (lf 1022435872735952918) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 9445818464106941382832) (lf 7010591492808599076886) (lf 9445818464106941382832) (lf 9445818464106941382832)) (lf 3383707))) (node (node (node (lf 106501) (lf 927843786745823290) (lf 106501) (lf 106501)) (node (lf 1080961229026328720) (lf 819276) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 66526426882133) (lf 140752723673156) (lf 66526426882133) (lf 66526426882133)) (node (lf 1720444884832141374) (lf 972867685371576356) (lf 1720444884832141374) (lf 1720444884832141374))) (node (node (lf 1187857) (lf 1035944471588290644) (lf 1187857) (lf 1187857)) (node (lf 11658900734477227950124) (lf 1135020364117164108) (lf 11658900734477227950124) (lf 11658900734477227950124)) (node (lf 9076870067985174806694) (lf 675618011578810382) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3424565) (lf 140752388030520) (lf 3424565) (lf 3424565))) (node (node (lf 1297089471455625232) (lf 927836086473424940) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 7047159881) (lf 15234719776) (lf 7047159881) (lf 7047159881)) (node (lf 16175177901) (lf 936838887815544852) (lf 16175177901) (lf 16175177901)) (lf 3375457)) (node (node (lf 12550758539) (lf 963872580610506806) (lf 12550758539) (lf 12550758539)) (node (lf 132505178595529) (lf 15235530784) (lf 132505178595529) (lf 132505178595529)) (node (lf 2007219) (lf 7969930271034297679894) (lf 2007219) (lf 2007219)) (lf 981879285692973100))) (node (node (node (lf 139271) (lf 14362402902) (lf 139271) (lf 139271)) (node (lf 33538930286613) (lf 117661971955796) (lf 33538930286613) (lf 33538930286613)) (node (lf 190223699632202) (lf 140752723837016) (lf 190223699632202) (lf 190223699632202)) (node (lf 141304291885296) (lf 855775192826740774) (lf 141304291885296) (lf 141304291885296))) (node (node (lf 3422724115) (lf 119855693889626) (lf 3422724115) (lf 3422724115)) (node (lf 17047216314) (lf 1135033558256894028) (lf 17047216314) (lf 17047216314)) (node (lf 66528037642313) (lf 999889286759481358) (lf 66528037642313) (lf 66528037642313)) (node (lf 3473723) (lf 140752388079678) (lf 3473723) (lf 3473723))) (node (node (lf 810740302977712260) (lf 927837185984872494) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 14698537163) (lf 15235530764) (lf 14698537163) (lf 14698537163)) (node (lf 16175194319) (lf 1044939574134423572) (lf 16175194319) (lf 16175194319)) (lf 3359083)) (node (node (lf 129753983303844) (lf 963886874261880886) (lf 129753983303844) (lf 129753983303844)) (node (lf 14295916739) (lf 1022424878693253158) (lf 14295916739) (lf 14295916739)) (node (lf 8389566565) (lf 828759092217905184) (lf 8389566565) (lf 8389566565)) (lf 981880382318559239))) (node (node (node (lf 1384581) (lf 1106040) (lf 1384581) (lf 1384581)) (node (lf 34638441930775) (lf 139652339056726) (lf 34638441930775) (lf 34638441930775)) (node (lf 122610177982670) (lf 936831191234035724) (lf 122610177982670) (lf 122610177982670)) (node (lf 3293449) (lf 1153022671488221232) (lf 3293449) (lf 3293449))) (node (node (lf 963853893275631750) (lf 8053882887) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 97926681079912863791333380) (lf 116554944217172) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1007727) (lf 140747018305550) (lf 1007727) (lf 1007727)) (node (lf 3342663) (lf 1153049061244076102) (lf 3342663) (lf 3342663))) (node (node (lf 3288670247) (lf 1135002771931103278) (lf 3288670247) (lf 3288670247)) (node (lf 12322920481182758551566) (lf 6644269076) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 141303419363537) (lf 936831191234117654) (lf 141303419363537) (lf 141303419363537)) (lf 3375481)) (node (node (lf 105015240155303) (lf 117660227125306) (lf 105015240155303) (lf 105015240155303)) (node (lf 12544308436063486509076) (lf 882806688678707256) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 8523800663) (lf 127550328635424) (lf 8523800663) (lf 8523800663)) (lf 98964972765236)))) (node (node (node (node (lf 1138823) (lf 126452763508790) (lf 1138823) (lf 1138823)) (node (lf 91882494582086001678942224) (lf 981886980059775034) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 122609976631447) (lf 127550328954940) (lf 122609976631447) (lf 122609976631447)) (node (lf 2056411) (lf 140753058463776) (lf 2056411) (lf 2056411))) (node (node (lf 9887797105876965343236) (lf 139647037456460) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 11585104751533025091626) (lf 15436021862) (lf 11585104751533025091626) (lf 11585104751533025091626)) (node (lf 1892455) (lf 17180360716) (lf 1892455) (lf 1892455)) (node (lf 3277089) (lf 140749836877880) (lf 3277089) (lf 3277089))) (node (node (lf 1532043) (lf 11543347244) (lf 1532043) (lf 1532043)) (node (lf 8486466154191170060422) (lf 126450683117664) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1941613) (lf 1044917583901540372) (lf 1941613) (lf 1941613)) (lf 3211609)) (node (node (lf 3154485291) (lf 138550545711156) (lf 3154485291) (lf 3154485291)) (node (lf 1712209) (lf 140752723296278) (lf 1712209) (lf 1712209)) (node (lf 958547) (lf 855766396733718550) (lf 958547) (lf 958547)) (lf 3506559))) (node (node (node (lf 1351813) (lf 981886982274367546) (lf 1351813) (lf 1351813)) (node (lf 3691421747) (lf 16912449612) (lf 3691421747) (lf 3691421747)) (node (lf 103971162662587912732344344) (lf 1044959921408114758) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 141304358953183) (lf 140752387866660) (lf 141304358953183) (lf 141304358953183))) (node (node (lf 5435957263) (lf 117656670437462) (lf 5435957263) (lf 5435957263)) (node (lf 4228341815) (lf 117655797940300) (lf 4228341815) (lf 4228341815)) (node (lf 57731273498697) (lf 7305586271203111387150) (lf 57731273498697) (lf 57731273498697)) (node (lf 3408183) (lf 140750642249788) (lf 3408183) (lf 3408183))) (node (node (lf 11476983971) (lf 94566053675052) (lf 11476983971) (lf 11476983971)) (node (lf 15638012103) (lf 15233875980) (lf 15638012103) (lf 15638012103)) (node (lf 7584211047) (lf 828759092217905172) (lf 7584211047) (lf 7584211047)) (lf 3514795)) (node (node (lf 33538393350181) (lf 14227767350) (lf 33538393350181) (lf 33538393350181)) (node (lf 1080978823360086160) (lf 1022408385884373028) (lf 1080978823360086160) (lf 1080978823360086160)) (node (lf 2023603) (lf 8560262110191096102934) (lf 2023603) (lf 2023603)) (lf 1035922481221517356))) (node (node (node (lf 335889) (lf 1106016) (lf 335889) (lf 335889)) (node (lf 93091568025198314593337364) (lf 126458065109076) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1794251) (lf 78066667864076) (lf 1794251) (lf 1794251)) (node (lf 17249059056) (lf 1153025969352065062) (lf 17249059056) (lf 17249059056))) (node (node (lf 12013723795) (lf 1144034161180262490) (lf 12013723795) (lf 12013723795)) (node (lf 4765294659) (lf 8043735292514105196622) (lf 4765294659) (lf 4765294659)) (node (lf 108807751488355205487591464) (lf 1153012773601722382) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (node (lf 3277117) (lf 7969930296323065118788) (lf 3277117) (lf 3277117))) (node (node (lf 56628540203047) (lf 11677564974) (lf 56628540203047) (lf 56628540203047)) (node (lf 981897982089117834) (lf 124804099473422) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 16040911023) (lf 122059749982228) (lf 16040911023) (lf 16040911023)) (lf 3285391)) (node (node (lf 34637904994347) (lf 1135024762163740726) (lf 34637904994347) (lf 34637904994347)) (node (lf 14430134419) (lf 1044959919260631078) (lf 14430134419) (lf 14430134419)) (node (lf 7852564533) (lf 122057602236448) (lf 7852564533) (lf 7852564533)) (lf 95666572132398))) (node (node (node (lf 1646737) (lf 16912539772) (lf 1646737) (lf 1646737)) (node (lf 93696104730989123407855638) (lf 131956025983066) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 193520556769360) (lf 114354578259980) (lf 193520556769360) (lf 193520556769360)) (node (lf 3260685) (lf 140749300006960) (lf 3260685) (lf 3260685))) (node (node (lf 1253401) (lf 1080990363466727526) (lf 1253401) (lf 1253401)) (node (lf 954873085387358340) (lf 1080980466318475348) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 811051) (lf 1153025967741452302) (lf 811051) (lf 811051)) (node (lf 3457357) (lf 140752388227152) (lf 3457357) (lf 3457357))) (node (node (lf 3825541157) (lf 8855473078959908634670) (lf 3825541157) (lf 3825541157)) (node (lf 114912858300559) (lf 124808529051668) (lf 114912858300559) (lf 114912858300559)) (node (lf 132507057856689) (lf 6789140491931134230550) (lf 132507057856689) (lf 132507057856689)) (lf 3473785)) (node (node (lf 131403519221903) (lf 126456320278586) (lf 131403519221903) (lf 131403519221903)) (node (lf 16443449557) (lf 1022431476971077688) (lf 16443449557) (lf 16443449557)) (node (lf 7986667575) (lf 140750239547424) (lf 7986667575) (lf 7986667575)) (lf 1135006071070359604))))) (node (node (node (node (node (lf 548871) (lf 9060319286) (lf 548871) (lf 548871)) (node (lf 131403384938639) (lf 927843783054819386) (lf 131403384938639) (lf 131403384938639)) (node (lf 48934106488855) (lf 140752723574840) (lf 48934106488855) (lf 48934106488855)) (node (lf 66527500640313) (lf 140750642249760) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 1138699) (lf 9060483148) (lf 1138699) (lf 1138699)) (node (lf 66524279136281) (lf 15435874400) (lf 66524279136281) (lf 66524279136281)) (node (lf 827491) (lf 828752495148040204) (lf 827491) (lf 827491)) (node (lf 3178773) (lf 1153030368069730352) (lf 3178773) (lf 3178773))) (node (node (lf 2214797333) (lf 1144046255204073479) (lf 2214797333) (lf 2214797333)) (node (lf 98530627489893313900199942) (lf 9372026969911710318676) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1941707) (lf 999913476015652878) (lf 1941707) (lf 1941707)) (node (lf 3457359) (lf 140753059430504) (lf 3457359) (lf 3457359))) (node (node (lf 11342766245) (lf 102266661453876) (lf 11342766245) (lf 11342766245)) (node (lf 113813078204559) (lf 124804636344342) (lf 113813078204559) (lf 113813078204559)) (node (lf 141303419314353) (lf 999890386807996438) (lf 141303419314353) (lf 141303419314353)) (lf 3391869))) (node (node (node (lf 1335435) (lf 138547525812278) (lf 1335435) (lf 1335435)) (node (lf 132503030849709) (lf 1135009369001033786) (lf 132503030849709) (lf 132503030849709)) (node (lf 8191327264458147414166) (lf 936853182742134846) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 1711436586065756220) (lf 1153018272636338212) (lf 1711436586065756220) (lf 1711436586065756220))) (node (node (lf 81605370723237347941498886) (lf 1080977169327194190) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 1126004372998078634) (lf 139654083887216) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 128108608413863) (lf 140753058463756) (lf 128108608413863) (lf 128108608413863)) (node (lf 3309863) (lf 999913478834225208) (lf 3309863) (lf 3309863))) (node (node (lf 119859250872458) (lf 11543511084) (lf 119859250872458) (lf 119859250872458)) (node (lf 5973286983) (lf 126451891093604) (lf 5973286983) (lf 5973286983)) (node (lf 8389501029) (lf 4026794004) (lf 8389501029) (lf 8389501029)) (lf 3359067)) (node (node (lf 11745468587) (lf 954862083492184116) (lf 11745468587) (lf 11745468587)) (node (lf 62127843418185) (lf 6644269088) (lf 62127843418185) (lf 62127843418185)) (node (lf 811091) (lf 7969849206241004863510) (lf 811091) (lf 811091)) (lf 11543814188))) (node (node (node (lf 319495) (lf 1089612) (lf 319495) (lf 319495)) (node (lf 12148170915) (lf 13825212494) (lf 12148170915) (lf 12148170915)) (node (lf 119311374647448) (lf 140751447810128) (lf 119311374647448) (lf 119311374647448)) (node (lf 140204310257855) (lf 8560081975002093977638) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 5436088337) (lf 117656804851798) (lf 5436088337) (lf 5436088337)) (node (lf 4228309039) (lf 8053850188) (lf 4228309039) (lf 4228309039)) (node (lf 66527500755017) (lf 792711602964267022) (lf 66527500755017) (lf 66527500755017)) (node (lf 3178809) (lf 140751984590908) (lf 3178809) (lf 3178809))) (node (node (lf 88253503491431971867082756) (lf 8855419034664868462636) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 15638077641) (lf 124806918242316) (lf 15638077641) (lf 15638077641)) (node (lf 7449927759) (lf 936849882931986452) (lf 7449927759) (lf 7449927759)) (lf 3506533)) (node (node (lf 90673421238057828838834188) (lf 15435874358) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 5839167571) (lf 1022424878559035428) (lf 5839167571) (lf 5839167571)) (node (lf 1728691) (lf 828752495148040224) (lf 1728691) (lf 1728691)) (lf 11678031918))) (node (node (node (lf 79791760605869320014184452) (lf 15435874311) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 134152768102578) (lf 119861129461846) (lf 134152768102578) (lf 134152768102578)) (node (lf 2072789) (lf 140747017928716) (lf 2072789) (lf 2072789)) (node (lf 3416479) (lf 1153035864956862502) (lf 3416479) (lf 3416479))) (node (node (lf 10182981044251920580612) (lf 131950455947360) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 14161600707) (lf 1035941170838798414) (lf 14161600707) (lf 14161600707)) (node (lf 1080992019110232232) (lf 7010591488410552565774) (lf 1080992019110232232) (lf 1080992019110232232)) (node (lf 3195205) (lf 140752388128836) (lf 3195205) (lf 3195205))) (node (node (lf 783718705347707014) (lf 11677728814) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 12249124497688531386436) (lf 140752723230734) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 62129454063665) (lf 140751984590868) (lf 62129454063665) (lf 62129454063665)) (lf 3482023)) (node (node (lf 34637904994319) (lf 8053882934) (lf 34637904994319) (lf 34637904994319)) (node (lf 48933972369429) (lf 1022431476434206768) (lf 48933972369429) (lf 48933972369429)) (node (lf 138554908508340) (lf 972878680487821344) (lf 138554908508340) (lf 138554908508340)) (lf 12080685108)))) (node (node (node (node (lf 286739) (lf 117656804573238) (lf 286739) (lf 286739)) (node (lf 8781442908838841073806) (lf 927843784262795322) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 12618104419007622332438) (lf 108858295500860) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 113643491687329514818043960) (lf 122059749982240) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 1171595) (lf 131950321729612) (lf 1171595) (lf 1171595)) (node (lf 12416614552) (lf 17046683744) (lf 12416614552) (lf 12416614552)) (node (lf 1892579) (lf 936845484885409804) (lf 1892579) (lf 1892579)) (node (lf 3293461) (lf 1153040263674527792) (lf 3293461) (lf 3293461))) (node (node (lf 5972959257) (lf 95669054717996) (lf 5972959257) (lf 5972959257)) (node (lf 127008023060679) (lf 1135024762164019286) (lf 127008023060679) (lf 127008023060679)) (node (lf 1958059) (lf 1044957168870948878) (lf 1958059) (lf 1958059)) (lf 3424597)) (node (node (lf 11879653541) (lf 117659824472116) (lf 11879653541) (lf 11879653541)) (node (lf 131406606491791) (lf 1022425977131155478) (lf 131406606491791) (lf 131406606491791)) (node (lf 9445818464107210014896) (lf 999895884366217238) (lf 9445818464107210014896) (lf 9445818464107210014896)) (lf 3506557))) (node (node (node (lf 1597603) (lf 12483354682) (lf 1597603) (lf 1597603)) (node (lf 797232803100295312) (lf 14362001484) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 9076798001593970114710) (lf 1022435875822960708) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2089087) (lf 999900283352317988) (lf 2089087) (lf 2089087))) (node (node (lf 7600842263877932630150) (lf 963886877550231636) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 68723570810925) (lf 113256409186380) (lf 68723570810925) (lf 68723570810925)) (node (lf 9076870068535266394278) (lf 122055320305678) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3244337) (lf 8560262128882793775160) (lf 3244337) (lf 3244337))) (node (node (lf 4228046863) (lf 11543707692) (lf 4228046863) (lf 4228046863)) (node (lf 7047028805) (lf 138546787582052) (lf 7047028805) (lf 7047028805)) (node (lf 8389500973) (lf 127550328406036) (lf 8389500973) (lf 8389500973)) (lf 3490139)) (node (node (lf 12550791339) (lf 1135006070466150452) (lf 12550791339) (lf 12550791339)) (node (lf 62128917192777) (lf 124807857881120) (lf 62128917192777) (lf 62128917192777)) (node (lf 2023669) (lf 1153029266813255702) (lf 2023669) (lf 2023669)) (lf 927836090164428844))) (node (node (node (lf 1368199) (lf 14228168788) (lf 1368199) (lf 1368199)) (node (lf 1482805) (lf 13825409102) (lf 1482805) (lf 1482805)) (node (lf 1794139) (lf 124809469689944) (lf 1794139) (lf 1794139)) (node (lf 9445881521099197104318) (lf 7231952430489609371686) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 14027202705) (lf 119855693725786) (lf 14027202705) (lf 14027202705)) (node (lf 140200551866543) (lf 8053882956) (lf 140200551866543) (lf 140200551866543)) (node (lf 62129454227497) (lf 122055320403982) (lf 62129454227497) (lf 62129454227497)) (node (lf 3359035) (lf 1153035866567475262) (lf 3359035) (lf 3359035))) (node (node (lf 99517413531813) (lf 98967723868206) (lf 99517413531813) (lf 99517413531813)) (node (lf 6107537483) (lf 124807857881100) (lf 6107537483) (lf 6107537483)) (node (lf 7449731119) (lf 114354578489364) (lf 7449731119) (lf 7449731119)) (lf 3539303)) (node (node (lf 1062946280693907620) (lf 17046683702) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 6107586579) (lf 1022418281623388198) (lf 6107586579) (lf 6107586579)) (node (lf 8121131109) (lf 855775192826560544) (lf 8121131109) (lf 8121131109)) (lf 927837189810274350))) (node (node (node (lf 1646727) (lf 16107233392) (lf 1646727) (lf 1646727)) (node (lf 34638441930803) (lf 131955757547606) (lf 34638441930803) (lf 34638441930803)) (node (lf 140202699612367) (lf 127550328307724) (lf 140202699612367) (lf 140202699612367)) (node (lf 3211529) (lf 7231952435987167510576) (lf 3211529) (lf 3211529))) (node (node (lf 5838921751) (lf 131948912345095) (lf 5838921751) (lf 5838921751)) (node (lf 55531042054213) (lf 963886874932985940) (lf 55531042054213) (lf 55531042054213)) (node (lf 893003) (lf 855761998687207438) (lf 893003) (lf 893003)) (node (lf 3162439) (lf 999917877820325958) (lf 3162439) (lf 3162439))) (node (node (lf 1035923583015338118) (lf 11677925422) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 44535523139599) (lf 124805575901204) (lf 44535523139599) (lf 44535523139599)) (node (lf 13577312605488510795824) (lf 792716001010778134) (lf 13577312605488510795824) (lf 13577312605488510795824)) (lf 3473779)) (node (node (lf 91277957943849737030778894) (lf 12482871354) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 12544308436063486623812) (lf 101161714024504) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 8121147479) (lf 104457765879840) (lf 8121147479) (lf 8121147479)) (lf 927840488210939956)))) (node (node (node (node (lf 1204357) (lf 9060483126) (lf 1204357) (lf 1204357)) (node (lf 1450033) (lf 954865383637680186) (lf 1450033) (lf 1450033)) (node (lf 119311441649815) (lf 124809065988156) (lf 119311441649815) (lf 119311441649815)) (node (lf 1007675) (lf 140751984590880) (lf 1007675) (lf 1007675))) (node (node (lf 1663115) (lf 9060679756) (lf 1663115) (lf 1663115)) (node (lf 1531963) (lf 16912449636) (lf 1531963) (lf 1531963)) (node (lf 107598678076773038304280644) (lf 882806686598234124) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3490079) (lf 855785088431390776) (lf 3490079) (lf 3490079))) (node (node (lf 14564139161) (lf 8043591158634331406380) (lf 14564139161) (lf 14564139161)) (node (lf 127008023109831) (lf 1135026961187111002) (lf 127008023109831) (lf 127008023109831)) (node (lf 2056363) (lf 855766396733407252) (lf 2056363) (lf 2056363)) (lf 3408215)) (node (node (lf 15637815465) (lf 126455917625396) (lf 15637815465) (lf 15637815465)) (node (lf 8781650092566125297806) (lf 124809469149206) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 9445818463007429755056) (lf 999900282412793878) (lf 9445818463007429755056) (lf 9445818463007429755056)) (lf 3408255))) (node (node (node (lf 172037) (lf 954865384510095418) (lf 172037) (lf 172037)) (node (lf 1080961229026295952) (lf 15435874380) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 66526963769431) (lf 1022431477910601798) (lf 66526963769431) (lf 66526963769431)) (node (lf 1720444884832075838) (lf 140748494700580) (lf 1720444884832075838) (lf 1720444884832075838))) (node (node (lf 1140973581) (lf 116556286296071) (lf 1140973581) (lf 1140973581)) (node (lf 1423205656064065580) (lf 981901273039798348) (lf 1423205656064065580) (lf 1423205656064065580)) (node (lf 1908841) (lf 6493929531958414721038) (lf 1908841) (lf 1908841)) (node (lf 3473717) (lf 1153049060304551992) (lf 3473717) (lf 3473717))) (node (node (lf 2617548835) (lf 981879282807177260) (lf 2617548835) (lf 2617548835)) (node (lf 13490512069) (lf 16845135932) (lf 13490512069) (lf 13490512069)) (node (lf 16980484269) (lf 972867685371379732) (lf 16980484269) (lf 16980484269)) (lf 3408225)) (node (node (lf 1417261) (lf 981886979388424246) (lf 1417261) (lf 1417261)) (node (lf 132505178595473) (lf 127558583386144) (lf 132505178595473) (lf 132505178595473)) (node (lf 2056439) (lf 999913476552523798) (lf 2056439) (lf 2056439)) (lf 94566926254124))) (node (node (node (lf 204807) (lf 14630821978) (lf 204807) (lf 204807)) (node (lf 31339638464533) (lf 119860995244116) (lf 31339638464533) (lf 31339638464533)) (node (lf 1558312547387064394) (lf 127558584352872) (lf 1558312547387064394) (lf 1558312547387064394)) (node (lf 141304291885296) (lf 1044926379994873894) (lf 141304291885296) (lf 141304291885296))) (node (node (lf 5570207763) (lf 119855828107354) (lf 5570207763) (lf 5570207763)) (node (lf 139650796044462) (lf 131949449314380) (lf 139650796044462) (lf 139650796044462)) (node (lf 66528037642281) (lf 1153011674090078222) (lf 66528037642281) (lf 66528037642281)) (node (lf 3506491) (lf 1153049060707205182) (lf 3506491) (lf 3506491))) (node (node (lf 810742502000967812) (lf 1035923578652377134) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 13893197963) (lf 127558583386124) (lf 13893197963) (lf 13893197963)) (node (lf 16175194287) (lf 140750239547412) (lf 16175194287) (lf 16175194287)) (lf 3391851)) (node (node (lf 129754184655012) (lf 116556286296118) (lf 129754184655012) (lf 129754184655012)) (node (lf 14295916691) (lf 1022425978204897318) (lf 14295916691) (lf 14295916691)) (node (lf 8389566549) (lf 855780690384781344) (lf 8389566549) (lf 8389566549)) (lf 981880385338818606))) (node (node (node (lf 1646725) (lf 16912449541) (lf 1646725) (lf 1646725)) (node (lf 31339772698647) (lf 14630518874) (lf 31339772698647) (lf 31339772698647)) (node (lf 139652943790294) (lf 122055857192972) (lf 139652943790294) (lf 139652943790294)) (node (lf 3326217) (lf 855780690384879664) (lf 3326217) (lf 3326217))) (node (node (lf 963853893275631750) (lf 9060679780) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 97926681115941660810297348) (lf 1035944469373648980) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 909387) (lf 7674701296663068655630) (lf 909387) (lf 909387)) (node (lf 3375437) (lf 999917878491414608) (lf 3375437) (lf 3375437))) (node (node (lf 3825541159) (lf 9298122879135705120814) (lf 3825541159) (lf 3825541159)) (node (lf 12322920480632667160590) (lf 15234203668) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 132507191877809) (lf 972859988789952534) (lf 132507191877809) (lf 132507191877809)) (lf 3408249)) (node (node (lf 97318524477583) (lf 119859250413626) (lf 97318524477583) (lf 97318524477583)) (node (lf 14564368595) (lf 1022424879901212728) (lf 14564368595) (lf 14564368595)) (node (lf 8523800631) (lf 17180360736) (lf 8523800631) (lf 8523800631)) (lf 98964972798004)))) (node (node (node (node (lf 1204359) (lf 126452897726518) (lf 1204359) (lf 1204359)) (node (lf 11216124826914795094032) (lf 8855419042361449857082) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 135804653068487) (lf 127558583386172) (lf 135804653068487) (lf 135804653068487)) (node (lf 2056379) (lf 6789149506826970382372) (lf 2056379) (lf 2056379))) (node (node (lf 9887797121270329483268) (lf 963883578881130574) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 11585104750433446281258) (lf 138553901154406) (lf 11585104750433446281258) (lf 11585104750433446281258)) (node (lf 57731273252903) (lf 140750642249740) (lf 57731273252903) (lf 57731273252903)) (node (lf 3195173) (lf 7969849224932702535736) (lf 3195173) (lf 3195173))) (node (node (lf 1794187) (lf 113261241024556) (lf 1794187) (lf 1794187)) (node (lf 8486466157489772093574) (lf 131948912345184) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 7584194661) (lf 140747554865172) (lf 7584194661) (lf 7584194661)) (lf 3227993)) (node (node (lf 3959791659) (lf 139650057355316) (lf 3959791659) (lf 3959791659)) (node (lf 53331750412365) (lf 124805575901216) (lf 53331750412365) (lf 53331750412365)) (node (lf 958515) (lf 936831191234347030) (lf 958515) (lf 958515)) (lf 3539327))) (node (node (node (lf 1613957) (lf 981886982408585274) (lf 1613957) (lf 1613957)) (node (lf 3959857203) (lf 17046683724) (lf 3959857203) (lf 3959857203)) (node (lf 103972048106303450790821912) (lf 140750776721478) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (node (lf 141304358953151) (lf 1153049058962374692) (lf 141304358953151) (lf 141304358953151))) (node (node (lf 2214731789) (lf 117656804655190) (lf 2214731789) (lf 2214731789)) (node (lf 69823216705591) (lf 1135024762163740748) (lf 69823216705591) (lf 69823216705591)) (node (lf 57731273498665) (lf 7674521152677973508110) (lf 57731273498665) (lf 57731273498665)) (node (lf 3424567) (lf 140750776483900) (lf 3424567) (lf 3424567))) (node (node (lf 12013854883) (lf 927836087681400876) (lf 12013854883) (lf 12013854883)) (node (lf 14027399365) (lf 15233974284) (lf 14027399365) (lf 14027399365)) (node (lf 8523751535) (lf 882802288551657492) (lf 8523751535) (lf 8523751535)) (lf 3375461)) (node (node (lf 26941055082509) (lf 14362001462) (lf 26941055082509) (lf 26941055082509)) (node (lf 131955422773392) (lf 1022413883442593828) (lf 131955422773392) (lf 131955422773392)) (node (lf 2056403) (lf 1153040261929697302) (lf 2056403) (lf 2056403)) (lf 1080958477495304236))) (node (node (node (lf 598033) (lf 1089636) (lf 598033) (lf 598033)) (node (lf 101716973740197) (lf 131955623329876) (lf 101716973740197) (lf 101716973740197)) (node (lf 14967070923) (lf 78067473170444) (lf 14967070923) (lf 14967070923)) (node (lf 17249042672) (lf 1153029267886997542) (lf 17249042672) (lf 17249042672))) (node (node (lf 14161207443) (lf 9060515936) (lf 14161207443) (lf 14161207443)) (node (lf 5033746499) (lf 954876377143345230) (lf 5033746499) (lf 5033746499)) (node (lf 131957033582792) (lf 7010555459613533536270) (lf 131957033582792) (lf 131957033582792)) (node (lf 3309885) (lf 999913479639531588) (lf 3309885) (lf 3309885))) (node (node (lf 88858040197222780681601030) (lf 113261375242286) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 44535388921869) (lf 78071969841166) (lf 44535388921869) (lf 44535388921869)) (node (lf 17114718415) (lf 1044949469739221012) (lf 17114718415) (lf 17114718415)) (lf 3375473)) (node (node (lf 26941189349391) (lf 119854821228598) (lf 26941189349391) (lf 26941189349391)) (node (lf 14698569923) (lf 140752723427366) (lf 14698569923) (lf 14698569923)) (node (lf 7852433461) (lf 1044931877552914464) (lf 7852433461) (lf 7852433461)) (lf 1080959577006932014))) (node (node (node (lf 1384601) (lf 17046683653) (lf 1384601) (lf 1384601)) (node (lf 93696104730988573316399126) (lf 14630715482) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 193520556769312) (lf 118753161641996) (lf 193520556769312) (lf 193520556769312)) (node (lf 3293453) (lf 7969849220534656024624) (lf 3293453) (lf 3293453))) (node (node (lf 1677910037) (lf 126452897874022) (lf 1677910037) (lf 1677910037)) (node (lf 116561454579844) (lf 116556286427220) (lf 116561454579844) (lf 116561454579844)) (node (lf 614443) (lf 999906878945787918) (lf 614443) (lf 614443)) (node (lf 3490125) (lf 1153049061915164752) (lf 3490125) (lf 3490125))) (node (node (lf 7046766629) (lf 9298194936729743179822) (lf 7046766629) (lf 7046766629)) (node (lf 122609573945543) (lf 124809065988116) (lf 122609573945543) (lf 122609573945543)) (node (lf 141303419347153) (lf 999889287296352278) (lf 141303419347153) (lf 141303419347153)) (lf 3506553)) (node (node (lf 105015105904807) (lf 131953878499386) (lf 105015105904807) (lf 105015105904807)) (node (lf 134704738771141) (lf 972878681226281016) (lf 134704738771141) (lf 134704738771141)) (node (lf 17114783975) (lf 891820483057057824) (lf 17114783975) (lf 17114783975)) (lf 102263507337270))))))
set_option maxRecDepth 524288 in
private def p26164 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x18e47b081ee838b14ac0a281c4a043124c289815503a1407e1a6839f06e9397e72f8ee8a03b0f44201501b80da00840aa5019891215242fd9018a02f17540d08fcd8586405a3c3cfcd0f0d40660ae84a2a02f15342d2c6110b4940562ea85270c4b184431250138356074235bc6b70d531d9c354501186a23c32726c15d1c99189e30886269e3f068478f4f63879a114a2d2c6251ec61692383c7670e0d403e22d81269cbf397c24f8edaa01b185c0d082bb0531402e01e8f368e8b096c3a287670d6d402601e8227034e0742803c50f0b253cd679a85ac9fe305cc5ee4e4f80ce3fc404f4e1f807a00fc70f8e51092a393a802c551095d400e201843108f9400623188d88e4f1c9c3ca873508f93ffe7b483669ffb1d9c3a24ffb859626c27fcc545094119c63b9867100cd0ece1d9870b8e16019a7f3c0671fce051a7fbc7430ef61e2a7fac1f502d11a4e3c086928ed71e243b585ac92373fd448d82ab12213fd615682af130d19ce33980669fe71c74344c7830d113fc633c866e8e3f1c7c3b98fef8d3604d27f6c11501e53fae36486ae8d7f1dec35f4fe98bba1db63bd876d0b591a0e3c0868291a3234450146798f0619e2468c2bf1399233e46888cf01093f9e34f866e860300fc18046738ce6039c3ae868c9eb3019c7ac87208e1719c43b9870a9fcb045c0424fe38a5e24a214ec19f055a0a727f0c2270aae08427efcf0d0bae13bc3114f938c3615847c94fdd8c2a090c15084530db31b6437187309fb7186c2ff85590c953f1e30b82bf0e753cbe79787269f7717f47e34f7b9f76192a38cc77b0e311d5628085691ef61d527ecc541074214043ab83728e131cf43844f6d8dc61b623c9c6c10e9b1d9c3a646cf8c2e0afc7b646338c2e090c15e82988b4b1e4c36786130c66169414c4fd79e661e12228c3cd08a13f5630b84549fa7033c1e1808304713f4630f862d0b6a0a9a7e7cf830a351be637c8fcd8f121cda380c7950e013f2e2f985450c613f2606580ac9f8f03bc13f4f858e523e127e2c19505293f0e7ac80669f831a6c364c7730d911d5e3ab87890e051b3639986cc9f7f0f342054fbd8c3e0b3c3274fbb8b7a0a9a7dcc53f0c611d663ac85009f6f154c3244fb581de370a7d9c6010c91199e33387869f630e842b74f778c2a0d3c2968f769f5f06bc28d466b8c2a1ca43358f849f5b187c0d782cf0ac20a9c2de86508cd71c9c318866b0b321e143114fab8f2a1c9a7c2c61508aa114c27b8f848c6f184c31b4fa98a6615542c64fa78a9618da7d2c5530c9d1cee2fb86348e5318443c987970cd6199c3c287291f4919a6334873a9eb7019c7ad828a9f4b115422984ef0b3a188a7d1c0db01f51d7e29f8638888f10cc205444388860204223423587aa0f5c0184231846a01ec118442d8e4e19ac3af856e884f10b42dd84269f43153430985f7059218ca7cfc5550a353e761ab835300613e6e30986231ee23e6630985f30a8a18ca252c48909493e5e247855b062e180c25a4f958ca6192a7c9c2cf0c953e46247849302d13e3e33587550a013e3628087850f2a1d52397c6690e5d3c9e29683bf8c260efc31187850cd61c9c3c98f26877f0d442a586130b32167431883bf08a13e2e3c487289f1318c41dfc3bf0e513e1e2e482e9812e0ba407180308e971d2c3cc4f858b4618c27c1c491092600c2767c3a51d9d3e062fa86308dfb1d9c37e4f7f8f0e1e243b04f7d9e161d7a7bdc7950ebd103e077840e9ef30d3c3098f778f2e199c39487930cd61e14311859d08a13dd630986329ee706bc1084f719ec61e4a3a5c77b0e950a3e14785009edf140439687670eb13db6121829883bf13c427f856f03be0dd2318c6130c613dae22883691ed31c9c3ca86f69ecf045c14a4f658e4e3d8e3ca87848d571d9c3554f618d561d9c3cd40f5816602c4012807901e93d7e0b3855d02d53d7602781670aba3cea7adc6cb1eb31d743394f5785c20c6a136c03d030e04e40aa426384c616d41364f558d121e0c34c4f53848a0a9a7a8c5bd0b8e10926efcf511baa06146ef4f518302060c6f54f4f894e0cf420f4f4d891e12a428d4e118272054a705cf4b0a3618740934e058312061c0e74e019c0238141958e109bff37fc70583231c0937fe194832f1bfd3806199832f1c013d2e30f81ab0a35107e027841e9e930b442b082d49e8f0604144441f82d600bc18e441b883e106c2e44f459c3a3d0e2b38e129e8334c43228d2c9e7f123c30d85ff0b913cf61a3858509cd1a7e3c1869e9e77061c027813902d53ce6027818902d91bbe3c086ee8c57184436786d70cd619a43c2872f08a611542ce84ef0c553cde0d581d48c73184c2fb82cb0c713cd63b6877b0da53cce3ca86ce9e633c9423e4f2f8f2a1cd21dfc6670f2d0ee61dc807d077d3c7624385dd0a563c72796c24504d53cae0a181d49e5310cc23e4f278c26152c1a886310b461142792cf0b0e693c8e2ec852f055e1892790c7970da31e243684f1f847e0a6278ec14509353c6e1cf847c9e33184c39387290cd6199c3c287970c4613ac3184f1583423c542294f178506183278ac5ab05413c4e309854d033a18cc2808797051f1e243ab428d851e01fc1464f118b9a14b43124f0f849605aa786c61507921142785c7950f253c261a6830506e5138603c807f0471137e26f808309c1) (q (ReplayFast.packedGroup 6 0x49409182a51f9d190e321863f1f0e3d2a875cf6508a943a62f28266a1cf1cbc3c7905aa1cb01e41e150e3848a099a870cdbb0252342a86fc079089943762eb905b1eca3c2286dc19f047e0a7a86cc3c707dd435e0d582a6a1ab09142e450d3835e0b62385c70f0e661db41f882510c190ec638583b0a1a31cbc3ce8634a19f17ac2e690bea19b1e5c865c6670c45432629385d50c45431e0d58f52a18b06cc0da82348ee70f243b950c3862e0e42860c5ff0ab2192285fcf1908ae13bc27b8623216f3dc431845df8bbe1db23b9c5d70ee63c6422b8797216d42f639b87350cce3c2c85dc62309d618c285ccf0b08ae42de27b86308e230bc429485db078e0fbc388870d1ffa1bac24b8409216b12dc18184aca1671cbc22950b19ee21892857c55d095942b6389878ea15308fc15590a8a1570b8418c5049a0b60e7c824878ea15318947eb829aa14f1c6c2d650a581e610aa706ce131c1a0dc466950a3831a059a850cf8b08ad427e2eb905aa13b0bcc3708066a1371dec1ca50998e2a1dd284bc4b70c11425670b8e0d080e35ea849c6670e2d424639785aca05b0bc4816508f811e02aa846c6670eed422e06d9089822603ca843c117089942162e784bb0c15420e399872aa103173421c87730eee183283fc7190e5541f6359866ea0f706bc153506fa0de115283cc23f053541de04780b2a0eb19bc359821ea0e712ec7bdc5291ef540b68168f08a0e31e5c7c58f08a0df3d94312506d8a5e18923b9cf8b0cce1dca835c2f108660f1c2ed83eea0d303c43498664a0cf023c05650658ac23eca831c5610c9d4186797847ea0bf125c82ec3ef0e8f1c4c3a3505b8a5a188a3b3c39f0ecd41662e690578a5a411c82acf650c45414e06680b0a0a31c1c396504f8abe3eca826c43908f9412e209844aa09319a423e5047879a41161a78456a087334c0958cc4a0830d4422b502d87de3fe6387872a9feb036c0794fdf8ba210e43044fdd869e11527ecc66f0d6608827cac427084a0f740794f7b85e2125a7bcc4370c113dae0d082a09ec7065c2734f618abe192278fc0cb01610e4e28683929cd339a424f8ef09e2b0b8418e4f0d886a1822784c34f1e19393e02490428f2b00d47274789869a3f620efc54f03bd1e0e30a8f6a8f030b0478a477b809641023bcc2bd1fb91dce3088fde8ee30b1c7b0476f8c363dea3b4c5211ef11d9e2a38f088ecb1224816475d8c2e3c7a3adc4891ff11d660278ff48e93184c7b1429d8c2e0a72228c61508a103d602680f48e83186c7ca473b8c261cea24bc487092d039601b80e4894312242504149807205220a3c039028d0bd601d82f485e700ec17942f780760bda04dc0350135027601a809c813f00d404f40f1808a03c2053c043014d0586023816082bf011c0af40e9806e03a217cc03b05f1058e023816281cf00dc073430980920c22185c04906150c1e0248306861b012418646358c2618d2251c48909451cf63c487408ceb1e5433a47158f2a1d22375c7950e291aee3ca86ba80271d7400946e98eba1baa350c75d0d4119f63ae867c8d631d7435846638ee6198a371c7730dd11a2e3b9868a81b31b8c06c46c58dc61b1235cc6e30d711c6e39e871a8e271cf438946ff8e7a1bfa34bc73d0d2d1d4e3b387588e871d9c3b247338ef61de235ac77b0d691c3e3bd870e8ddb1dec3a146e18dc21bb2392c6e10e491bd637086f48dcf1ccc3a946df8e661b7a359c7330d651a9e39986a68d471ccc35146a58f061b9a330c7810cc11a163c086a48b5b1dc42d646778ede16b233ac7690b5914063ad850081b31a1406c40678cee019a337c67500cd19b633780668ccb19b403340138cca004a331c66300253e9e3098fa68533185c14c42a18c2e0a8214dc61705350a7e30b829e8c47184431146298c2218a2788c6111e21115630a845488a7185422944578c2a115a24cc4870931126e243849aa04f0144813502980a240a2812c04b20493fb60268fec9f93012c7e45005891e40127f0c1a71fc13e9630d8fa49f6f186c7db4fbd8ac23ef27d9c61b1f653d760c38f5c9ebf013c7af4f5780a23d5a7d1c04d1f453d4e30f8f529c23061c7084f4f831a3d3a79ec1991e79059e027816682d3013c0b4416b809e05aa0b7c04f02dd0c76028831c8637014418d431980a20c6218fc051063d193630d864c8c97186c325464f8c36193a324c61b0c91194630d865082db013c0b64153807a054a787c04f1e1d0506249814085d7124417540af809602ba059c04b016512d624784b481ef013407b40fb809a03ea07cc04d01f102c602580b08157012c05540ad809602b2079c04d01e512ce24784b28963123c25844af891e12ba256c48f0959054601e815082b300f40ac4155807a05520abc03d02ad0bee01f82fa85ff00fc17f42fd807e0bf2153c61f054d3c8e3088f228c5b1864316502b809640aa811c6112045406e01e901aa01314d48044f91809e3e423abc7570a01322e0e081bd191519863308012a0870c941d950418156024481fc0930a3540f603380e50d1219ba81dce6d0ace399a81cc4371b7d40de5528971043224c281ac513036a06cc2e4903387b60f7401850319bee3b0c23d8ec6a05f0dec1dd502d8a8a128a815c0cd06fa4092814c379204f0b9418d5025812602b2811c6150c2e288a7b0c54d014a) (ReplayFast.packedGroup 6 0x1fe2460c04719ba01246818b6916ce230408a84170676490e07b802d01be12ac18e524181be03ca460c8c1247f0124681923d8842344291dc6990d120392460c04719ba012468188c109562d9c5b488f581be03ea460cd0d008e33740248d031e2a340479d8f4f19ae344c24a88b3118210d447a441f810201fc20f5239831605aa4a8c5d90baa2542125c24b03660a9a91bc4b5214612b28f0c5cf23c148d62c185770a3544368868798a46717dc7ba51d9a3b21dd28fcc65323f148c6247860322a148be2999002a2a30f448a8522d8eea1832915c5f5079a42fa914d0b10c61165e1e692268b2b165c2818594a44f188c7b29040a44b3cbc82652238bde10dc910c623211a182290fc3510a4243ac311521d862e4534906842f096a3fb40c6802b02cd486e2368650a4331d8c2b4521786720c7a90ac11301f1484e38a8784a4231e343a18568a41f0f64212520d862e180c2124fef8ce23fba905c34d06e548262658608a40f194c3165205a3be1262901c0c10436026c33c86aca403477c30444a18c12426425043e78d6a1ccc3b6825d07ce18328ffc60b0ec71ccc3b151fd8c0612b28fdc367073a16328fcc5531f6547de30383ee8cef1d4c33b51f5a2f63dd28f9cffd0e5947c61a18300a3df08f433a51ed86860bea8f5c72f0f1e18a28f4c53f0a460ea42b451e7833e0a628f2c19905251cf639e8760a3c7132c24c91df0c1547862658496a3bf1cf43bb51dd8a7e1da431851db8492099a8eccf0b0c61475e2ec82ab0c493df67be8630a06b187c81a51d59efa15a23a7c5d70c451b163a786c504fd474e1dc83c3019a0e6a06fc0df01ba17228e4d1c90cc9469608a91a4a3a30a248e7c6cd0d1d473619182dd01ce46e417951cb8226062c14851c98d0a057c0ec80aaa38f00d406186648d2b02fc01a804501a619ca2b9c57b0ae6146a032c06500c2017438f843c87331bd434a439387260e628e2c049008a36c2359c5590ca1087633786b30439470e23d8f028d030bcc3708680a383139c8dfc07f089545f6041917ca37b033c1e14f0580f2112a734ce691e09457e03f915ea37705e43ca51b98dc21a428dbc3290ce146d60418236a36705f401c804502063f0a8d8c19922950fe61fc83ff0b9146be07085c8a35b034c07351ab89ca180c225413b827605528d4c18702cd018e031805f00ca051c351868f0cfe469e072800901354686031805f0016003c8d051a5882e03da8d1c67b0135468604d916101cd467e1bf84210631029e04480a6a33b017c03281c10435466e7ba91999e420a628cbc18f02a946560c8815287670cc423d80c70765464e30f86191237246c4ce89310552280a8c8c3d908512c86590843315fd463e49782ad1401463633a8774a31702ec05c8ddaa313031c05e8cc6a30f0cc4622518589d6188a8c1c1130525460684686268e9717cc7cc874b0eb545fe03c8292a2fb02041494f15866e3c528bdc7330f3145e609b8146a2ef2e0412c8bcaa2eb17dc8934ab188b62ac28b9cf25090145c62968a38a2df0f1c1f8516d88ca29f28b5c39f1e5145a60d78f5295632ac453e5167878e44828b2c5d720d9458e2949134a2c319f4346515f80f208da8adcfc322b545762f586349f9f0b3c7e7515b8e4210fa8abc23d04f92846077827c941728441cf8a0aa2ab0b144ff4ab1a2aa455c397879d1562453c5535157a2ae45128acc5370c59455e7848a38a2ab2a945588aa714723ddc8a751538bd6449a8a8c5e50b91453e89889c8a29b156c30183170959452e1a484e8a29305142ee8498a2630b2c39d512d847a1db288ac2cd0c6943c616690f0a1ef0aac3ae50f18a9a18da55dc5d70c4d2ac655891151575400e2f1862c95772ac44e48aa5157627fc15e824321ee0aac4cc872d0e623eac37e8f6d0e6a0a8427884ff200611c48985003949a113c23a8a8921e20f442f28a39073e0d9c1769002a1e3113c2344abba1e244b48a48a4d08e22aea8a4d011228944b6878911593923eac39a8a8915464524526847114de445451c50f18c5e44b455250efa1de43c43165149a28a41348a3c39f147145162338a5ea2870b047b55141834e074a89fc1a70a3544f605f809ea277051412d51398792114a89bc561059e194289ac2f1093544b6553865f22592ac655d845508e22ac281ac245206a3d4a897c3510a9e0dda896c9c9151244bc2388601149a3e4c1a88a39225a1c0c7c5866708ae44ce2ce905aa2632a24897ca6f14724454551512d9512293451c910312d944ae1a78fd4a2533e7428d51278c463dc431a50ed8c9a193c2de90eca187156c861512589f6115a891c52f0c4525f62a6897ca24303bc88fc43508153e1678c8f84a23b180c25747938f2609ea88dc4890bf61db288cc7290c69445e2f28402a22b17c407783cd086e444e889904695771154229834f079a2aea889d07f08152ac61a8834f1561444615e8243054213fc7ea510f833e0ab4319510d8e661832885c6db0d160392884c6750f09441e041807f089944160ae8e5ca10317c48405103814a153c80f5101a14e102a87fc0ef0bfa111e1e38446a1fb173482d4fbf81de3efa87dc51903a543e607785fd1f7d0a6e121829aa1ef18ac14d50f5822a03e2879c18b02d943c628185090edd43be2d785b50c9643b628782a69f9f15840d7876e9f0f))) (q (q (ReplayFast.packedGroup 6 0x49be7e18721088146be0db815686330c64937831c81c7038c8d752b3811202dc04e52b185ba0c1a957c33907020c62956c6f500cd4aa606692a8a55715941dc52a9870202b20ebc6cd051507360e6850903ad4a9e1a4844c873303c41cc830aa54b04d48d38698a47711ec91d8134a547129c0b552a186720dfc18c529f822e0a4a94ec34908954a6e170833705f94a66061836301394a5e3008471209d0c1e1928306a39b0d8c8e652958d3204d2327c55f0c9d4a4e1a2844aa36f01248db5291802e007c042528b802a0074042426184c2097c2e451a78cf2469a8e7d1cf01d14a1603c807d08960f44226528385c60bea93cc04905ba427293ac19909c949be2ad84aea4db105487a5249806e04d434c869b0d1219c400180e6a3770d0c17e4673806e19ca885c03702160cc4339437d86fa0e1428d504f8abe19427fdc471226d3fce238904e870f0e1c1c6851a982f07cc0fe851a97e301e404083ba97a7129c2734b9b867a129c8134b77868613a2353c115082a03da337c66f0d9a0a220b0c6a702c12d960738ff308792d8e1c490249657036c7f64b1f8716419a58ac57b07792c0e01d832d1f852bf62038b9a95f7023c7c14ad7a2ee307a568cacd140a0af44e74acd858a3fea33fd27917822fc412c8b7286cb02e45b142f58ace2ec215bc2f5056e14dc2d8846708ca18b45b6849105fe2eb4289848f036e074c59f8217251a2edc25f8bb10b1646f45688365068a492457e84c115f512fe1b180c3013d0ade17a85370a2606dc310867f0dbe07540e99197049e0ada216c2550212039215bc2b717510bd629b85b108ce1194289862d0c424a2c0ea818f232e093c247928d09220bfc2e285b1036e099c21682f50cba12fc5668b4d15a2123c56b4acd89220bfc2478acd16f22b4456bca9515262b4e2608a90959b2b3408380bf0136002488544bf8b72142c5ab8c33017e2b3404f809b06c602246228b65019e0ee411b838303f2194217ac48f251a124c0db858b044e3fc40b482f516ae30cc62280bf06c62b4a17ad26724da031c25f82f517aa49bc5bc42f5818e12fc1b182f4897f2cf45a18107097d0bd606382f5167a2b4e04f8acda50619fa17ac48f020e0bd45a184bf808e05e494242f5813e19ec34586e301ca000c008879505ea134c25f8ad2885b123c946849105fe124c0db8c1f16ee30345a5832f020e02fc216858b044e304c0b4836323762f4a216c49105fe303410b848f15a20d942168acb163a2bec1b184391826305c1a291bc885b124417f8c0d15a2130458f8acd15fa10e41b18c171826045c1a2844c86cb2b442478b03164e2c545678b2b07d214f41a7845706c60d942164ad1891e2b4458182f115ae2c0625c8ad295a3132c25d8ad105e22c027f8d27518660cac6224bbd977a3fc45e5528f84b245e2946c58709bd4a2e29b92898a26074a943c10f020e2dfa942c6710db60ada941c6df056d4a06702816aa4ff1a34073527d807a0752885d10b056d49ee7e186070d960a2a8cbc493232d49e693c8b7704a62dba93cc25504ae2f1293bc26b05192ef60bf8179177949d6199832f18593f9e09b8fe6a4e71a2c36d5269a4d219b2938c0bf018e2d428ddc047237549b69338b7d185a2d445ec8107065e02fc936526f820e49b6023817924d719c4336867b234f1a248d352698d1203a2933c03700762de2932cc4508f631423b1c7630ad548f62b3923ca47f0cec91f4c4f976a310e621847b189d498e5bf847b16f92dae5bd840716d549863a986d5053d497e03d807905292c16040808305292c0e2478b0515fe12e4581525d89722a7292dc98d132a0bc44c45259891e066427280810529230624988c0963f12ec2608b1ea4af12545d64b8f809201145c75255818a3f62929c5b90b86123c248842b08520dfc18d52518c8a1972927c4ff08ad4936249924b8326055282fc52905e2417a924cbad07d62eca923c3cd08a5491624883fb05f94086038807b019e4082921c6e70cdd48fe247849108260c7291ec1e30439315662a8c4908f62ee27acc33f05f53d3e136820c98771a1433248c18322055245bc5dd092a096a459cc3b189e101c5cb48738ca63eda3fdc11f023600c23fcc53f0bd63dd220fc045083e3312255cf590879107e20f804719ba472c67680491a0621cc2538d1304da335c25587fb1a1912ae0238cdd16ce2da40248d0310e612ac3fc80df23491fe60248d03008e337443984a71a2612ac20f88b316d22d9c2da91cb04da33b466b87fb1a1a0fe468087f9196521ce0248d03008e3374439816b005646946868f3b19ae107c8e58ced0ff6344c19e84e490e7011c66e8f3b19ae0124681808300fe21cc6868417063a00b407b4873808e33740c58ced031a344c20f87fb8c0e1fec12b8cb2883f48fc0238cdd0092340c43988b70226045420f8ced1a1a129c3038d12916f22dc45985e5008e33740248d0316d22d9c92148b78092340c19d8337010222cc2f2840307a20f5c07b48b38092340c91e804719ba01246818f4f1a26491468688b30102020c19b8d0119660fac45b8607052633b2459d2451a1a0124681804719ba3d3c68980fb118200b4659924705fa34041f588b71166181c24a8ced04c2335a923c04719ba472c6768607116e0fac17e8d00a48b01246818115067611223fcc257092a) (ReplayFast.packedGroup 6 0x18c43cc93830f2d4d262e883c726c93e262a68f88a22b44543cb8f8b1e1228ca58ecb0d26922c729d7c76d275b1cac22b4ff987e23fe422b53ab9e661cfa9d4c46514ed4d361a8934c8c9b192c326855f08e94e9e28781d2a74b1e5c3339398a74714d40e853a18a9618c23b2c4bb0ec94e7e29a81d29f9b0ab40cf852f1f994dbe2e88a77148e249c297936ea73b132c58e539b8bde10d41e387190e66102485a8f0ca733416c5194cf98582029467c5165855a4592278c2ab09e14e5e7b29138a72b1e6439d519b8a6a466a9c9c1a725e94e467638ecb0c0e3a729c7c5291bad4e3630085c8a7174ddc7a48fb2a5df067c97750718c9a41c43285389807a09aa90dc5612269413e237904ea26b180490d50718aa6197a6ebc2810ba21bb489a814304c53636838863499bf375c6c6812919bd4e1e2de86509f133e2478451fb8a520bc41a785530a663c243968ffd0dfa3dec25b91faa70b1cbc78453838eda3e2c8925381a1a21d22997c54d1ee91d767cc932f0f2d13c6278875c9f5f155c7d7537f9d8e3af41f58d52a5cf155c973537d868211329bdc189045d4de630d85611f5d4dde300846d0c9946d603e91b4a6eb34340948dbea6e711bc7b0537187ce1e2a9b7d05520213ece2368fb2a6db1b6489c4301867e0c029b5d309246d41868309138a44b0e949129010a6d30b3c83d51ef8be247ba9b3c55909594d962f7918d1e1944fe29b82b7227d4d8e1a08300a6bb10e42e8933909964d747fe85a30efa1822393c39f0e4e3c229b0c2cf22d14d7e3008424a6bb1744178905d26713cbe7978f08a05b0f24816535b960a421a3b1c5430ec54d661e3911ea3ef3dec17891f6a6af056c80253558aae0b629a9cf6521914d4696285c8942317f4508534f869a1d4a9a6c54f0ea50f9630483e523c14d2e027805109694d262608f0ca68f020c0b45341a6821e2c31353418be24d029a2c52d26870d3c1b45341847a0f9a251c53d098217b4251520f8c02483a1d6c3ad017e15bc27b8368a67f00dc01d83f28bf312242fc474787423c1224dc74709354cf61f787130b594cee24485470ea53c362e88f0ca6171744985532f8ba24cba99ac5412669158e2b183550a354ce617891e09e1b17bc78653378a3e132c2b45335874215a2999c5410996147c17883a123c21cf639e8568a663138498845f98bf21db23b1c51f09961d8c8ff532f891217b497e52f1848e4bc2996c5590bfe12ba995c6170e561cc43b68f6d09fa0a821f3c5d107cd4bc60d492f0a65300f40e6532782b612ba88fc5ef223d4c960168126a647038c093532182ca4c7a896c5f122594c7e3019004a63b01fc03c822ea63714c43a95319832a08ba98bc2e306b936866d0812919e14c566f492dba5b6365a7d8c5411f614c060ae9300a2ff01ec8bf4b3189962cc28f1c51f23c54c4e28f84cb23c21cf42b55311832a0a4a987c5db0a3e132c1e482f1069e125c8f98456a61b150c2b5530b8bde10d4306530980a20c540184f6f9ede115a84dc50f0a26146484d5307832e08e2982c0cf04713f261068fc904294c0e7f6842ea60317b429e84c10946426430552ff97fe1ddc97ec61507921daa97dc0cb047142867c083cd21421e5a97cc5350b254bde90a8266a5eb155c11385350b1e073c25b81430249275e2f585f713ad049629385d50931048e092812307b23e0c86a50eb869e43ac86452f3a4ee0992173c02f05ce4b7a978c14d02814bbe3128fd70c654bb629987410b5e18b2930c61724c14bae0cc84e88f2705743c992e989764062973c1a70a6a146a8ffc5dd09964b72837c34f20dd475e8ff856a9fa314dc0d58fd0a16342c47ba50f7a3ae3f5c87b51e7847e0aa48f352dd850617c43055249820e49227c3c61f1f0d145628a92dca19b14848665279864649e28d5c34123550ece08783b2a24317f489047898a461e223c1c34f0f051e0630b8780a1b3175c86c469582021a528e0c3492381459e2fe9166a05b176c81652df8ab24b7a919c53f24654b2608492c8a51f05cc9474b15868e2c52972c10701cd42162f69084a5a7064c96952e3868e0bea970c19316ed4a8e0c692a29ff718047fd517982e645e2810c5052041478628f91e0a33f0ce48cf40a7816e029a8c5c0bd2315462606491888ecb17cc3b2475b8be61d6a3acc1890eb11d062a98740883f010c20f524586824912359c5ff0d6542ae19b90aaa0530ce48144f5d82723d727abc3371ead384601e8e10a5bf17fc91b52dd81c6025c09352db825233a2866d0cd24654b1612492c496cb042c5b2519b844e4502278cf6d0f22189a1bbc4eb09e2466a0f7c0a50a9e0b347ba879b0d561c1c0f784ff06ed3f960ca8fe4a5b3157425852d7868e16240cb84e8a5ab1dac35e827a863f0ce41bf831ea5a70d0c272503f810601f42b18555046d06c60d88207207d4b46066838320cd4b3e08886708dc700ec3718671000e0bca966c0cb211d4b2e2878519073546868d08062a593095c07452c7812e025428d52c5848e00c2961c02f02a546a609c91a8a58303341dd52bf824600c286ac61f21a94af612382491f394aee08e81191f054ae660b80cb0ef53c161a68366842701f4782420b8426143c1054f8f891214f47c7479f8f3e18da95bc78d1ffa126a777cd0b1dee0dc477752b58aa212b28d6c0ff2359)) (q (ReplayFast.packedGroup 6 0x2be42f88aad1532149c864878d0f161bf439983e51fbe12ec5508e9f14a628fc9eec2f11e094f6e25d907323be3f7a9e8c4bb27b5437e03e90de9e0b0e7c78252198a7a130490c53b388ca1aea9c1c73708f940367eb900ca48315041d285688d774f3c2e886bb07ca10e48c089910be228c453c852d20b64ecc3c546bba7a249041f28439279e174435d46d1869a1d5a35dc5530c02186c2f88243052e2a0432987410a660ae480182d113220a0c30687770eea1b4435d91e704f624940ad8227227e069c9c18592a7b742347ef53d9a192484c97453b58be213049da9099a1323f7a920d3cf14fa4f3c9ec8a789ea3186c30085c9085e3d4408a9240a7b30f9421c85f10dfe28c29ebc6170ba229f421c918d14f1486690c8fdea7ab26644a7821912214f4e141894ea30317c414182ab230218329e8caf915064f3e1e485d1279b17c479ac2bd1e694f2e0c19202a01b090c80653c98c46416c2908ad8a74b2a648878a3ea31b121c8c69208a66f2a642658aa68533068414c4fb18a463ec27e3c541074a4cda367c6030d9d2be657c8fc6a7333fdc3114af9a73217442ce8af90f2e3e2c232846727954e669cc8af9279a17c43cc873307ca4e9421c846527914f3657c87970da23e2c23284672222295a9e5ca57208a28b29e4ca7914624e3c3065399a7324f243cc87330be24f2c52b89910506183421c8a76a797119457c53c988ce2be29dcd0c914692be657c85cd057e17c49dc932714694f1e33390c8a78b0b8417d4c298da23e2c6144af995f24e663cb86d11f16444257cca812732118c1f28af8a78710dc5785399952e2a04231862f0cb20afc14b82d52732173c3cc87330be2298c21c860d271e28f29ccc28d273226729e0c55507294efe2ce9044a77b0ea4291856ea637152c98d520b873e482a9ddd0bd08f94ece39993b2a2531554894534f8a5a4d3a9dcc52d224d4e962f885d127494ece21c8dd70c194b762e992dca753185c0cf85250ea54e96121861707924ee2789c34f1e253c5e21b8f16a413173c9044aaf874a0ea455753958b9e14a424c53938a6e400a9c1d02b041d42c621b847c8d9f0c5c217437784860afc1bb86250d9e42c29b7c6030aba12ba99ec1c90396146a258c5510961443e24382f126791b4e18183728b5b270c1f2ca8507ca29dc2d68a69086a40b451945ad87ca29dc2d686d3221e17447f98a4714664ccc8fd8a88a2af0a0c8ab530f835608ba887ca330da616b43298a8907ca29dc9878a848b5b0f9453b8a8f0be216b415c8d8d14651b4e1f283e308d10f9609083e514ee0f244fc85f10b5a0ae42e88f3487cb11944fc85f10b5a0ae42e883e5274a29da1f2c5ad05a24e0c546936f13f2090c2f885d1271629a41e386d307ca2a22369ca850486185c243876d0cea1b4c39f910f2726249a9c1ca8d0cbe27e412185ad05721d7449385350ba20b440d38227039e28cc0a1905b0f1a3ff48b18a84a6df0b542d650b186ee42c2367c78509f23ccc36753578f1a3ff497a445f88be3e1a8fec55d23f94c9e7b890c89f77090c1504f358486185479a4b1d81ba03ea586c2ad25dd1bfe2e882f10dfd2b168b3871927290f962f883e50b5a0ae42e88ac5161a416c1e3843501de1e2c35f87190e663eec2068f0d163a056c18184b70bfe12ca1f2c5210c22174431191090f1a1e2c7fe873307c94bfe2ac85ff264d4b5635a825aa49f15449cd520f8a42188a884c487221243228f0c31105d544963019356a23f0d342b490b506e544563c587850eda3eac89250ef891213049a450cba1961dda866c34707753ea629f90cc9d3f0f6423593b69cff11b49074c29a49e0a821f2c5d109960f923aec19f055a45947eb82988dff132c90091e08b5b4dbc2d6844f275116b64e18c29151e0b2c6148a8f0eba29dc1e4861527664dbc4e185f10ba23a7c7e88a33124e2a141a78531090e0bc497e85ad0cea1e5c39786ff0e7e1fe480883671ef62a24523839d096e3ea2614c75d276643bc9b7475d94ee0f2430a89c30be217441f18e7f151e44543ae844314d210d4614873b0f321c64399876d223e09c4985511594ee39fc5f9ca8f0596270a3aeca771cfe2a3c9d989c30be23a7c73f865d151e0f2430a93b326de270c2f8885d10b617443ae8a870c064e0c4c9828d05062fcc96a92fd02b61ddc80284b725b93a7e11d907b222a259a73fd3b326de0f8c32993bb088629a421a92ff13863a7c73f52ff94d210d41f18443138617c42e8823b048a264c146828325fe4c2a74fd369058e259a73fc9c31cfe091474f4e7f95124da486b8967124e08c410c8e7ea7774ecc9b789c310ba216c30092972706264c1468283047a270c2f885d1148e2a241e4861520221cac51983b90eda0e845fd531b869a4c6a74fc993051a0a0c74f53b99f8e1e643b684f326c941ce2e89072a76f180c18b920d165610ba9d9c5d1138617c44fc93b314ee11949b753b582ba128a9d9c2bd274b090c30b83c91e6b4ecc22b84ff09f63cd4150536f951a270c9b78a8f0ba24e94898539985063a82890c71722414dbe9b78a69151a0f1c4e191210e2e199c2e89398a6df2a3430889c30be21744300929720e2291c2368a7707924044395872f0f1e4ecc4fc936f0c46431c276912d13254ece15e824326554ec62f58fb8a707178c81a53658c2a) (ReplayFast.packedGroup 6 0x4d24784902d0e5a1cac7fe86fd0ea61c3c7bd836b06ce15141f9817f0666030c08584dc962316cc2d7930308492ba62198b0e95cb17dc4e54ac78a3e0bc41a78f0907523ffa369c9cb0da60b2c36987010b963ea455147878a7e18da37bc3c708661bda3a3c3a50e9e1e1c79447018bc62aa237bc617048603bc2fe91008da7178c55486d30bca2982369c6d30bc6197a369caa3155627ec2f185e50b5e1b4c23490c90f1e19a43c686fd1ffa149c9b983b90dee2acc1d28efd1e5211b455e46f785e20ea47bd93dd1dc612dc25c929b09b22ba2369caa326a627ec2938aab0b5e2c44563937305e22b943a3854107420d3437d86f70dda1c047bd84b709722c8c36984d8a6a727ec9a98f0914754f7e3c690c8a46f0c4c91b49fb93f62a521bbc5f706ed1e067d58f330f0127ee2f289fb14b54f5e0c2843908fa0ccc9e453b3867a064c274537b8a421d3a4fdc9fb26f64f5c3c293b2a7af3eac090913914f148762ad921ca25f4044052872d0e0e44ba9e7c03700760fd29e6d3970e9d4f2623f847d021a031c3375399a11a427a4fdd39913f54ece84f8a34a74b0a144fe5399850a2712909c5ed0a42130491044a38a42128c9098622a6f7178c54b536794fe132c53c535794be296c2658a60a48717944f94b2f898212e459744dda48613729a4cf0923e6458a9a0c55f07214c8e19d831ca0ab14b42d1859920aa4112990c5d9243d4bd69639322a2c345848d652ef811e049a976cd110252370a96ac5f51f7144862f58630936b115415c90d0936726d44d950cb8b2216542998658936b45344da4fe782e63f9a7f2c341007e012c0658fe4a1233a3c6a283eb1d09403630a9047079a42423a8c751155a28fc2338a65151e10e42328a83205a2a623a8c133140a1d440908a828ea328fc3a8834d1e2317346ebd0e708a9355e79182af028a4b543c547518b9a28fc82d878b0e66294c0998a050be2355c25b8dd70ea218349908f1114e9375e2e6905b0f161ccc2968a531bae0a04306900d264229d2806ca530b9a416c3c587330a5a375c14084b71e23453455090851531375e25b87330f26299454c84bb1bae2a84985914d14e9355e2e68a3f20b61e2c3998133140a17c496e860b133e0a043c98a651fbe2a3a3c9c5e521c513c61e6904085a704947fb90c882672be478891210b9a25cc1698133126614bc156900d0c490b4e15d8af90b9a13c44cf41339e222be44b982bb050a44842e68621052e0b4c54c92ed0a4e1e4c1408263028604cc9cc812482672a6425d813315411e4e8908af9050a2a6429392ed1e2225cc15d85cd0c420a5c16982430be21e4c55090cb026715445328a990bca220c25b84d309a24bbc97a931101fa044c54786591aae37f46d5813323914bd61318267235216f480252ef8a6a19642c751c981a619ca788caf92242173431091c90cb24bd478889330a5e4bba788c1a7147e2a649ab8f10a5eb0ab44998a99034e149c9cc92f4a66f0d3c3a951c995f24484310865725da0a343a891c91d394c8621b8a8ea5db448457c8aa70a42173454c933725da0a04131814309321bb43c593c8a5db14842e685f12197432c30551c98556267a7d7c61f1f5d158e30e8562a2c7176c8b1513f8c3244fa7bdc5db1ef545262959148a31b194c9765181808e4722321c61f0c851c2e2e9870aa2432be4556846722411d162959149028a1d12890c28515f22992877c52b097645248ef90849727041c3394b0d8a524f72439c5af10e51d46141899e8df30d141dd44d98bfe4d9a1f2c72b0e621db47b684fd053d0c3e2978b0c850b136414283c7061e0f944c744d989b20a142d385d10c2e0a0c155934087cb0a141e3830f09b217442f883e5087228bc82d878b0e6618349c78a6a89db04f40b744d9861e0a141e383c914e61194533440d83ea4dea142c5d1081a1d748c085f10c2e090c8848621061e0f8c22186f9091213b462986230cbe1e2c2b2870f0e660fc41f7860d0c120cbc143828509b21d4434480e501a2034c07d8b928df3174420685f10c2e090c884876d0f16416c51a43ad818a0eb2206c40d0df2121c54b46f9861e103453985d10be2090c30b876b224110363ae86f9081a0c3c1f185330ca6400c221828d0ba23ac42328283279a2642206c75d061e0f8c1218617231a0f942219321154a197c8778c53081a2a7a990c4650be2090c9e793d6881b1be42ff85d10be2090c30b876b26921c5c25b9367060603bc206518d8eba0c3c2e885f10486185c537918d14d51d7621c85ac8df32be418786f9078e29d237cc30f0ba22be42f882430c2e29d421a93a48d770124022840c88530af4150430f8d764f7c9d98553052e44d416886bb27be4ecc12185f10df20f949f28553226a0ae43ae830f0f1643249f3430f88da0f641f185530c024d2c89a82b907ca17c435f87331fbe12dc990931f26ce056c187831504fe03ac214844d00e61fea9f2c553226a0a5c1688553226a0ae43ae93e527a24f9e8cd8928a7a34f4486453e5a33624aa9f0c075007a01cc1498262a7671aec9ef829727164ecc32f46f98d764f7c14b86f927c24e2a37cd3e50d764f7c23686010be221cc1f28931147a14c454b843927b62a7c74f8a51073e4f7437c847ca7cb1aec9ef829727164f842a993e3a26a466c16853e188ca197a9efd3b30d76)))) (q (q (ReplayFast.packedGroup 6 0x154c1689134941b17c425d909925d125d650689750da603d43ae876103da178c2e58a9f024217c45409011225e1cac1818733212e1362506c6d301ea1d742a3876103b207b44fd85e32196048456a902d16312756702816c92ff132c25d8a9a8a8f27540908a670a8e25fa4eac0f513661b4a4e9cced1b3604a46f6495592aa27224d9c9b313e9255614289fe8ec303d436989550ec226ce14289be8ec325543b089b313f603d486c8a669367255409089f492ab27ec3b080f50da616b4591878d0dfa47dc29381ed0b5e26cc2368955226e274c14289fd1d3e27c49ee89ee93a727ec07a86d30b5a2c8c3c686fd23ee149c2278957938e0f2c9ee89b892ab27ec07a86d30b5a2c8c3c686fd23ee149c4e989571d3e25549ee8fc093a703d436982850242256a4d9c761136627ec07a90d901ea1b4c4e0828513ed26ce0f6936113f603d486c89648ec3178c3b089708bcb17944ee476183da03d436985e326c21c065018285139917961428a1a8b57159432f454793f6436407a4497808e3f9a14ec6170a8d06a617784d1092d03d64d989fb01ea43243c28f331f563efc0f685e513e63f5422984ff06a216ac1e682a114aa0ae494b8a4081eb17944de86d30e0206a47df81ed0bc617942d7829d14ae0b44838846d08863f5c4b082bb1482295421b80ef19f203d46d3429d9f7e17944f985e50ec2297c4d985cb061e466c49041a98bca29643b081ed0bc617942d781a924862bca0d4cfd70bca295c4d989fb03da17942d7904f05720a7449085b306aa07b42f2811b023e26cc4fd86d321921e2c399855f0b9616c429a8e0b0352213c42987fb18760c4452e8a5509763de23b0c7610e0226cc36989fb099615942938fbf03da178c2f285cb2446432450a878d26721d0c9208a0c8ec31c044d986d313f6132c2b2852703da178c2f285cb0ec2488c86487851f563ccc4e99339222227524e9c9b30da61c044fd84cb0a4e1d84864878d0e8649043c28f331f56179488889d28ec31c044d986d313f6132c29385e50b962bb48a18add24821d84333905b156d450e38081ed13661b4c4fd84cb0aca149c2f185e50b9616bc8bd878d0e8649048a1517ba0b628b2576c70113661b4c4fd84cb0b962bb48bd8f7895db178c0f68565267217949958aeca6a70a7c2d58452a673197c7f9532b8aca07b42f185af2487197c9b951438cbe4dcc520501fa78e1d827ebcfbf24851b563a993de853b0ab414e8fd72029151e1a88e7f0daa1cb42a3914286230d5418846d1890e14a4368901e8a8f16ac22b44a18bde0c142a384a09f7f04842f28a570bc6179453185af03da4d8436989fb0bca093c2e585b3109a21444b08a5921921e147d5932714823efc52a8471243a26f49ec8a5c9f7f43243c786690f161ccc38c85270bde488c21b84d109a63efc9e4860ca64f0d4422a4f798bde3de2981c2ad126547de2f693d0a3e33dec7fe877d08723f7c2d1905e915b22b47bd517ba78e1dda0f6c6d303da45be3a889cea2030a144dc4fc18bca28b47e086d313720a144f750f18bc628f27e0c5e3147a27ec7e090b921b34e5c86450cb8b6616bc238921ca17304845184fc18bca28b23adc4bb0eb530ee2ad85e50b6616bc18982eb23e212b2521ca43158628aa3b2c78d0f161d34399876504e64212562c2cb13812b0e21a898093c3288c57c89e093030bc484f90ad21b125fe2f18a7292eb178c52844a189761282464d339115b3fdc84f47d595f227f23b8c55507211c062f28a588d574c9c9d8412582fa04921facfab217107d678d8ac283db1b4c0f685ad03e90f2e4e089bf1d3e26ea1d8c10d026a3f0414442879eee44c20f6c1ed03eb26cc36985eb13f6172c2939127059617944de41ed83da1c042f189cd0da610e42f589fb049e172c2da852716461dcc89390bd0f160ae4166870f0e66048483d93cf1fbe18343ea93d683df17ac9d8917b241107b638086d30b9617ac21c91310f321ccc30689fb1fbe12ec3cb86671646178c0f6938f15a907b62d785e30c5e1b4c2e584390bd627ec89887990e6648243cb866716463f7c25b84bb0f3a19a423e839d08fe07d4063870f279e183414384d309a21a5c3cd86ab1ffa0b2c562824f07623c6c4ba82cb014a07b413b813083db02942a582cb03de1dc40f68049033a49521d8d3cf115a19b41d8868905e247dc1fa83cb01c922b6464914d115907d60ec81af12fe2a7c55290cb1ea607d425747018da627ec2f1870122622be43cb866713022c8c50149818bca1b4c3808af913e51c064fd87010f2e199c8648981136717942f18a6282c730ec0b149818e021e7433487970cce1e644fd8b23136525fe4c0897f0aae2a6a4c0c5510aba26024d9c6d313f61ccc2f58fdf09a613442e584390c1a1c3c2f1824f279e21ec9e447018da617ac2f185e50b5e3f2c3188635274213ac29d82c513e6280c380878b0e9d1c064fe873327363f7c25b89b28da71794530870113f6149c369874f0f0a3c2c89889ca9647149c3a746f7886645ba369caab13962a2c38085e514c22c8c87882970da6154c4fd84870b961bdc1878a7127c624ba591cb2314fd43c65008b231fff048453f4e7f83424d32591c5e514c21c0486e8a3a8cef4cac22b431186220bac9b18e7e89bb1e6c87843f3869e19da1b5c34f079214a41788613090e) (q (ReplayFast.packedGroup 6 0x1b2434c8689021200dc07280e905160a2400180d301ae03542f885d10ce22e343b5843b22d61ddc30441a98d361b2434c869f0d12042401b817d04ae4b24072828b0512000c00780d701aa17c42e88671028e052433a852b0e7e06a279ec12d097330c49688b60876730d47c18bad020e0ecc01b848f1e7a30cc5f28183018a44242898505091e2d340e993c7097224aa867c08901353e0e5a683b3219e19e49e78f8316c202249d5809a9f074ecc86786890096023c5d6810701ca03440698f83171a4f5e03980f2a767093c4608bc704b230329d5c1b7032a033c11c858b18694426023923917a90ece8848be524722f5401b8047219e45e40ba8bad020e30b49d581e316c2012c0ec93b30d12124c248908f011e41dc03e807100f200c41b680d107664b9461793d187c611329d5cc2d27664eac83a53c7892606dc0df9195178d44265d693c716c204b4612910921162e329e3d23917aa433c34f917927a22f1c5a693c718194f460258195219e124c01e88c102a6093c0db8b4d234e03fc57d8b8ca78f070c94753ab86424f1a867d239219d45e69e48c2ca19f2f549d58b8d01fe45e401b8047219e19b45a693cf817e2eb29e4c0c71759433e247849106424f1c8678c33065230ac18d837f18614f1e24793c6a7574eac9d28be4a7574eac5ea817517aa011c01b848f279219b4190916b24ea30ca9e4c10b165630ba9e3d2751fe14ece24785650ace137c61953ab818a2eb29d2c113262145e60ba817917ca45e46195109a2122d84995c0cb24cf07e4847510982522eb27f3c04702f219b20afc2810d0a057c13b8b8d1fce0c848b5922d18653f9e61a8bad05021a140af8273184a2de45e382570b8a16c4134810924ce05dc023848f129e26544cb81f916c202e47e18fe70d9606dc1459109097630ca8b5c32126560ca4363d16b18551a162e285b104ce465a0afcb79021205dc5e3813704ae057c34286c7051140f6069903ca2f3123c9468c349fb30c849168ff0897b070c8bc44b9925212e425e8fd8a743217c8a487a6a72f12ec25c8aa2a71f012c0278214a213161c8845307891e124c0c4816aa21344249835389891e124c0c6816aa70702249014c45988a30da999d333175d4d4619b82faa30f461c19a83331881461e8c38c509eb312447ac4c45988a127c5ec53339742127c5db52b78a4e175495b90c8a6570cbc19a8c2ea473123c2499238a4df101c93752e9832a4c12888d111176d495e8b78aaaa49f083c16c49cf940a0aec4e75243a2924eac8f35233869248b28f8c5db23e1433e0cc90cea45b065c55a46b789261ada5d4cba3037a2ea2609cb4b181a0d8c6095213967e2e8c0df8b9ea403074c0a951998dda1e2c791517b85da100a8b5c48f0922105c18e514388b611e2897c4310805444692b8b9e876303141d84b4f986e30ac1b18b4ea21f08fc155825aa213123c03e807b09c52fae2b38bea8d6f063c0a942f5976e0bd45d141c5847e17740cf8145038a1adc12d4afb81b62bea878c34909c54366247807b076e138a868c23d04f5433e1a38ab4a1971424287858ea06b03d49c49034a13316b452c5097869e0d44515505f8b5a2a2a7fbc965043224927ebc5eb0ba21d741fa922c9f831d743064fbf879a433a7c6c52d0b9a1304908905a9eeb17349094e4d8c020f642174af386aa2bca705c06b00de112c226860107a210ba702d3831bdf3e2c33391332089369e2a5912099f315642ff934a99df1554283837b0b1930ee2f693da885f0134028842e9647101c6e1484f909e214c042495985960b344ac46c58bb6443a252c6c509492bce2af839a95db0ce418e4add81ea1874288835b26a1177e1e485de95ab032c11b4ab7890e149c7c69014956b123c2724a43a13e3fdc8b145a58b4a290c2cf919894873dd42cc85a4857f0afc9194501890e14a41a6850084cb03d48d4816703160992506c19302a527ee6778def025236724abcda3025233d2388cf9304611b4e7d58f0b08aa114c27b85a31ee91aee1638e4c8bc7434422a45478aca1972257c0f52711128670884b5276612ba0f6d3a5138d03d625086d301ea151c21a85ef03da27ec2d787110abe1aec36980f50a8e10d41e389fb0bc6172c4ab90f120be12ec54f4957886a17bc29389810c461e2c3998609097628da388c6d301ea151c21a84050bde27ec2f185cb0e22290c5758ab50976480483947118da603d42a384350bde07b44fd85af0ab21aee3888fc089431b4c07a854713f6172c12784a10d7616b2250c4a112ad25d6666812f1aed12862a386d301ea16b42e589fb086a0db42f185af0942493c39c916b1f81255e4fd86d301ea178c55293331f81015e345866300ae0392250ca9f0942294235dc3c70bde10d43088527164644243c6878b0f1e3ff438787190e6619a40d493cf0d76102c786930b09a609c49e44761850a27c22a3c54703da28344fd86d301ea25d42d68957050a2c8c3c686fd0a4e1d840ec8ab721963f0409093dd13e12ade4fd86d301ea25d42d68957050a47dc09089fc941b283436989fb01ea16b44ba8b230f1a1bf48fb85270a8e1d840ec81ed1f824f7452290cb14f5255e50689fb0da603d42d6897516461e3437e91f70a4e255a506c9fb01ea43644bac9750bc627324bac9fb0da603d43b085ad141a178c4ba87009537) (ReplayFast.packedGroup 6 0x2840058f591882031c628928716fe00dc8db869a80230d940058f59230e02842478c4316a6004478a929b08420f8c5ca869524c5004606a86af06ca2d4c0058f59230e1a7461c80a100163d6462080c709220bfc17d83e301024a1c931866d00ce1a5433c86f50ce62e54004801101f20274202839f060d0d960058f59014249c4050836508f603540058f59230e17e434e810f092212ac01b866d00ce1a2437a82ff07c619c45a88c3725ca1a5407480111722093c18591cb188912ae050836500163d64931436581aa002c7ac91870bf21a74050810f09220bfc17d83e306ca1abc25584050d8e48545b546c78d3a043c1f186af0cda1a24074824f16090d960058f590142123c06380c506ca2f9c21d8c45150d1a6e34d813501411abe01b803516791a7691c86ae8ce310140058f59186e101c90a8b908bf319c4005443f81a203da06ac43f01aa2d5c21f80d5168e002c21f80d501423d645a98607151611ec5a8443f8a261414247849302e210fc0c2817f02f22f045e7928102a510fe0b8848f092630140bb816b17b9035621f80a1017e1a740058f59230e03542fc83e324922e022fcc0a1017e00d4005929b0bf230f206ac00b1eb2035421f80a1017e00d434e91870ce22fe42fcc0491fdd035621f80d50bf22dfa06ac43f01421a740058f59230e19c406a85f98c0e2a2a06ac0d5187110fe050869d00163d648c3848f18864994931843f1802061406a8c391e2a4a6c21083e30d2a2e5206ac185014202fc01a800b092601248db866d0cf61a2406a83e325ca03a49648009049e2f248d7809a887f02840058f5924ca498c62180bf006a1a748c3803f08f62ff4303818508b61b1c61b80490cda019c34487250bf2142c28891ad087e2e44202804d15f60e5423a46c78142002c2478f15253610841f1869517211abe024804717ad1a7e82f8a588d3b043c0868c0086cb031c1b244e395ee12ec57a42f5951616b44d341a998a22bf461e41378b16197a050c00b01422d7424891ed1eb22edc5d8833316da2cfc06182f5026e04240858ba51fca2eca09bc1a9173e10ec5d08137176e05fc01c803f08762e84065804b011e2bec5c39181090b09e49338baa85eb2ec459f80c316da2edc19981a9173e05fc025803f0a16144c28282f50b22484c0e887c115f62e1c24884e3097106a65db81a9174a3d649228bb30c0e1a14285850505ea164455141a9976e3d645d88493032223040a9824f16da49145d9810b006e06dc19985130a0a2cfc0e980c3234e3f9c0d48ba08143002c24280a08d2705d40e081e3240519d629582ad202d1216247836d1eae2ebc1b884848143002c0508baf0ce312449a840a18016028424245f98922138e1f182fe897303fc8e440d7891e035a24bc327259d12167ac8bb081af16247b140a18016028406ac49105fd0286005839d0a220c0c28580a1072a1104247849309220bec04180d501ae2b9a06ac49100160e7428883030a1602841ca82fb01062db423383e3248a11045db8bb3166a02f4021848f0926035457580d782d64cca06ac10b006e0c942ea90c9256e1e2c0bf910b00ce004406b80d50dea0c242fc8306888312448f643b3855a18921afc64508f1087662c8beb1891079613b880e8017002c5bc41db8b72170c02680510855057e2388658828f161426f40f1891e12445764063887a1d74220400b80160ecc5fb818102fa2f943428bc680172d340318b8d01a601140058c2d07662fdc08480371672142c2828493018603c4072824f04ae09545e3868504da49340ab8be517aa30cc7f88591036e0adc13b85670f2a279410e89eb06be07940ed8ab681e3034c0228c2d07662fdc0848037091e1244343868d0d263f0c1908ff1064a30ac18e840501e209dc9c48bd480c7002c61683b317ee042401b806302be1a349e4848516c2010c336869f092e2f1c12b80e5001e051c5a681c31819125e0058c2d2792018c1d9848516c217142d8826707661a145f2804317ee042401b849304da49340ab8bd5186606dc91e4485809a12145e3803d15f512160af868d090a2f940058c2d2792018c1d98bf7021200dc12b80e50006003c336869f169a06fc0a34485809a0ecc5fb81090d0a2f1c12b80e501a24f5c57d415f801645e40af443b831206a60fb8f9082bf00dc0058c2d00c60ecc5fb81091f86011c5ea83b317ee057c1368bc704ae1fa20afc5c5091e16c479d826880c70c8419883250d8e30ba005cbad001602e425c400b87662fdc031800b04aa3032031c48f02e206140c08c3317ca16241a384e280170ecc5fb810903523cf46128135006e123c2498491087619ec3578485178e002c3ac8bd502be07649668b61025230c45c6926d233e30bc6158327186a125c2c581b70461002e1d985c50b6209a45e38bf702122f943388b4d006e06fc04d91a70f46002c031866c8ce3144c28281d0890b0ecc249868517ca12140ab826d036e40845ea821b03b2078c8478b60890b0ecc2e285b104cd10ee1d98bf702121b24345828b01ca03a421c80d3185e2cac5c641a987662fdc59c84850d361a7435881a9178e19c4127843a8ce30ecc5fb868517ca06040848037091e124c248924d02ae09b40aa8c33036e2f5404191b7043630ac0f1831b07022d8221dc3b317ee121459c81a9178e1a145f281810d36))) (q (q (ReplayFast.packedGroup 6 0xd8c77f41ef802a1b2442f805b08c61ed44088af9107a006c3f9819ba292477c96e401b848a12ba00ac85f0a521b242e7805b0bd6121c30980150036113c1a786f30e8e10c43b2835d114207bc2a58da71e4e23943cd879911d2155c29987530e6618640cd86090a3612ec24788e08ecb01cc03b885f0d921bcc3a3844b07a210c429485cf00b617ac03a87650c121df43bb87751ffa199c785849920b623a42f087ad11c2123c8a6860309d220548048af90f6e21040a290d50fe91eb67e5805a8ecb12dc25d914d11c11d1e2e7805b007e1d1c45087ad20b63efc3c288bd1e160f4420185af0f5e23847cc876510291ebe0398017062e42923d6c05b007e0d3c2f588e90bc2100c1e285c708ae1cbc3ce86350572205457c907b10811d1e01f834f0a963c9c85088e90f7622f2379c34f0d92016c3a386f30f5a10c421b87c10f5e369a3e0c03f1156227c3ddc5e120391eb6379805b0d921d1c3d1846711551e8e78d8f251b4d1bce3a3805b10be1b242f58073007e01dc3d187ad057218d43cd87990f2e3ff43998f8b208a0f143e084b709761eec20186f308951eee2f088788f5b1eb43dd8acd00b51eee3d1805b10be1b243a385eb0c6a1e6c3cc87971ffa1ccc7c59045208e0f143e084b709761eec43247c18b9e00fc8a486090862100c07a85e10ff91eee02d914d10762be440647ad8f5a0d3c3d7c7971f1611523d6c7a300b6217c36485cf0bd601cc01f80771f96219483d85b50b8e091420184310896453425b86090efa3ff48a487e68f47016c42f86c90f461d1c3d6900908ce1f0a3d6c7590f7d1e8e294853f09960ea48ea93b08eb304f44814747a1d6217a392c8a520121eba379d14d10c91b2642f805b08ce242486487851e1644c441045a38b463ee2363c3a924211abe1d48efe8d3b121c7f44211879a429c87c405b80b60844440469b886e17bc30646958a4218a2108c017002a118c10881268ce33f5427f93528bf314b4837457d9b8e09646f1421180e600fc03b8211226e16bc2dd86010896100a108c2cf007e41ec2da82110957171c20142118b7a3e4c16781af0ac201cc038801500ea01dc2258471082602b47e482111e1e13642c384e8895314843a344a78a5e18441a7934503723e3a242c10d1a91110629093cc887718048c8405b90e2016c1cc882b050a20021dec5ed09823f7a02dc05b073301dc039807500e2213a02dc881059e45a40d782a71f5a3f3c2de81210732417c40088570fce016c4384399873204f443c439990f21584038801900ea01dc329823909d208441068b1f095a05aa1c6c5cd24450e1e40887f30506235219bc80911520a0c3f7431b904a1ff41418908840f069c11c4201a7323c320d8c2f11e3905b62908f9a827b069c29b927c8123013c02585190a1a085202ad1c5027a05b46db80471b0e080402a80911c2235fc63b83630f5a22240df84951b1e15f46e0416d808e361c1008055012238446bf8c77238a0ce42c1857b278a363c6e08dad037e12543dd40918086330c8e28091040231dc0238d87238a38440d88d7f1b820c6c4778891092a05b49e28dac840331dc02a80471b0e471429a81b11b82080419c816d1b6e0c6c448420180aa14d40218cc3238a4f146d682011b6e03341cc4201a38a011c6c380550a6a06c46e08c7706360d8c44841b1831a0cf45e9416d86720cdc6db83631b5904f66d680af866e4f12048cdb7019a0ef202ac0431986011c6c391c517322e5c02a807d019603346db80910402081410380a91b52146c5cd90271b821644359831b13920b2c48340918086330c02a80cd1b6e31dc0658d8f00f6011c6c391c502ce05b48d4813d0952129c6bf81d11b8216440df831b0f8101560218cc3008e361c8e28b99172e06c40488387027a02bc0b3405380a6001c00280030002015412c805723450c6e21d85671b1d02be8e280471b0e02bc2538dc11732010c66181b101220e341c08db70312363c2c8856710d902be8e280471b0e06c45cc8043198602445cb84ed070d02460578029004e02440498f4d268e0c6a0d8c0431986011c6c391c517322e5c10081b1070e02b221dc565008e361c0218cc303ee062456a43bd86720e661c083bc8437078c10d43658ace0ccc83a416192e603c6162895a80bf11c4906405da29a27f202dc2832101003e183836501822e8c1b280b7060e02d40079307170e2d742428ba0801f0d9405b8307001e10ec5ae400f8bf2035c255844101e20c1c02d805f00ba002c3388bb317424ccc5d782dd080e0c2c1cc86f3001e0582338c307170d11062dc85c3088210aa255c4ab0bf30d940618307176112ae1a28365018202dc18380b516ba2e8c25583830782162c5dc44ab860e2ed2220c33924a50d9659f8307817e02e49388b3b25a22d5206bc34701ad0bce00682f285ff05c40c1817f060d051e24781468023031409a400b8016491400840d5864a3f0a050c3291f850186074868925290046005844101aa00440308c5102f248e45ed406180220bfc0bc80d500163d64050836517b211ec0304365a4720352183c5130a0a124c9008bbe80c3018402e8171092648e45b88b43177a23040a9824f036e4a9217fc01100c201740b880d500163d64050849324ca2e0417f88c102a6093c0db92a516ad0bfe91c8bbc80230d942fc8c390022) (ReplayFast.packedGroup 6 0x15ae195803b018e043433644d3806a02dc33244d1a05248d225cc0bf018e3282257c61f048a48c21f3c32b06663b621ccc037006a31a21c3c5ef086e482219bc5410e861c1c1d0911e852b1ccc35f85f105064b7413d84b725fd08ce1a6854106e507be1d490471f561cd485841c7847a0a0c19b41678216031c91d407581ea092413540738eba417c2198a1880e30ea41d08a0e80b700ec1b1832b213900569f08014807b344c76b81eb1cd900662ec920e802b00543e3803d0032086410b805a80330064435403d8fce006400a886b0f8e2004438876310bd006e096812f1add00663f3801b110201d4039829500e2217c4388019096e0e1c41581670b0e15e4119803d2025059e00c84b7038e200480a908d25b9006642f8399002a006403a81ef02ce21920f7c0150f8e006403a849d02d207ba1ccc0150f8e006403a85ff02d221940f7c801050607ba1c3c527002a1f1c87b801505821f1a038c07110f1059e0b3900484671e9c8cc93a083df057470f41dd886e3ac2038d3e10fce01c4039803d00ea093c0f781dd1c6e095c14a8e9c83bb093c038807300ea07720f7c24f00e201cc03a8d5303bb0a540e3c1dd038d01de73e8c950386389a038c1ef002a01c401e80750ca64f8411b81cd00ea01dc27480150f8e217c3f387a710e221ac265823286c3153c05286d0866f177489d4233802a01c401e8075036e08640a282331c4907be00d8880827b2c347b49010807f14cc2a9858e803721c401f879b0e8600540388075003608dc19b854d10d6217c28f84cb0ad6086402dd3290f4d00fe01f83368037006c43c885f00b601cc038807500ee21c49f087e7052a0514233813d109d077601e825304aa34e20e3c03d1c6209646a6405b803621e4299805b095e1e9a02dc3370586006c43c93e100e601c403a80770fce217c438823f090e173c2f5932f0f2e119c42792fd00b5026612d87f8807f3e84400401b802a00fc00d87851e161f2c7d08804803700fc00d920f0b9a225201fc03f0f1a43f400b88f2807f01c403b801b0aca0f0c42d83a90c4218bc32a8ca1007e3b8c1b0803d1c76311c29f80990a42184c00a87430ea615a42b7849511e61f6c0ee87f881330ea429080150f361e5c3a186670ade005c10b93290fb608643dc401b80362a8c2e685eb002a1f7c2a68847216e416a00dc337070e1e9c00d80990fee3c8c3c28f0b1f42206204cc099055e1f9a04cc19d0a9a211c0f78613202a2adc3c6834f1ffa071c1b08f1d01321fc20e3d0150f1a1aa4423819d0a5a071c0a287e6803700543e38387108e006c296854d07ce1ee4421819d055a0e621f3c1ef070e211c00d83e70f4e1754243852d1f9a1ffc23185f705923c4c41e43e7802a1f443d888b10cea20da1c3d3e1108e14b41f38337070e43dc3f344afa4fa06ac4154387870e20aa1f3c01507ce0b0c3e343e78a6a00541f3900b0f890f9e164880087330b0c2d241ef83de20021c3c535201507be00a81ef0f8d0cde00a87c683df07bc7d0431b847a1a7212ecfb904b73dc490742419a5a357423d8d6283df3dc484f884683a314fc2b5405b88ca215a019c0450971005e2ea905a802b005c00a803303a2016c43881ef04821ffc0cf91650f1a20147fe84870c262b0c45690732636203425b881d229a2022120c1ef002a0744019801b0fca0514521880483df016c4388af903de00cc438805b0bd60054243861303a21f9c79182af050608f49b8401583a2016c01988710b9a17ac00a861300e600fc03a82410f161ccc12d8291116220643fb8283055e183435a8283047a0f9c12e83eb17e9096e4388015003622c440c8285108509069f0803303a23c8c3f341d18f4e40244358017006621c442f88c9108d00ce0198846827b01cc01e8077089a1d7469b8e3504aa38b2019c87910be21c400b82f100ea01cc149807100662004142813d036e08e40e882830fce07be00d882a83a300f401f8e29192e06fc737413d80b60bc401e813d0a7e4c4c3d38217034e14dc0e8413d827a1efa019d0090f4e005c03a8073052600f413182f100ea01cc14987e7007a00fc0a28e290506200200bc399002b0054364885f00b6201457c883100361fb423388990a4e08f414185cf1aae188c3d5878b20121ccc8ff888e802b119c42f86c903de12ec25b831b002a005c02d801b0faa207200bc0f500e600fc03b914d0896100c2e384ae802b00540f7885f0d920c6c19b90fd0f0a3c2c0199009002e026623187f28067132c8a7805a802f1b2442d885f03de005402d85eb21fa1e2c35a84bb096e173c00b914d0f7a20740a282af050608f412d401780ea01cc14890fd0f161ccc26984d10b9e005c07b80990066118c1c340998f4a3c5c3d94033828a43f43c587330b9e00cc01e8d57190e34cc3068d7d047a090404c80ff086e1bce0229068866f0054800431b90be1b240f784cb10b6016c038807707761c94379831b066e40243ac47258d92216c00a805b01ea1c9487e87851e16369c404801b15f220d2392c03f11b222ac1e9912f0f450c6e02d8073007a01d437983370f8622ac0a2839f05220c6c71543378996016c87e878d0f161e147fe86b51e16369c39282af1e3a202419b823d116d1bce3f787fd1b4e3dc487e41ef83de016c317807100ea01dc80484e90786197401f8ca71dd2)) (q (ReplayFast.packedGroup 6 0x34bc0ec88ef040a04ac6aa48f3a1d2098c7ae85bd1e7606043d98793049e0f8c479810911c203a434786cd051612b42b2846708c623d432f90c11b8a240e21080fa91eb17c4099916f140627dc8ee89ee91e73d742de8f3b095a171c68e91a5015e445a477c1811aa231bc65881c1270523a62b288e588ce197a470c10923a203a246cc33b082e235608a844a903f09dc40f48d18c8a1962464c8c911a2060c0ba8e5091a3232472081791ce523260bb81850302391a460ce5302ea39d2340c32b01121a02158c255056116968dc85a48f8f10743e348bd881203ca45bc43721f122c61e48fd68e770f2439d48ad95460ea41d28ab290630a0c0ae88309157122426087d49153132c92148a5858e256a450d1610135227e65983711ab51f7e0be81811c4d01de03b8c8b0fbd22661cf847d0e721cdc3998f8b277e183244ac4f326c92246297819d0c220d442a788910ea61cb43c690410b3a448a448c5a70b36489a251c15d0945223e19f83c291130f3479a48818ca64e4a43cc33f237921c60c28037021246da436c10b021e0444692486b8a22142c1ca4865806e49aa126d2c323d905ae013824c827f04fc0b5485f873e250241ec3a91079216e23d8d6090af032c042484f9bda3ac423d8eaa849b00941264847a6da0a7a421c19f1f7521068e18efc907b0e8449f483b83861254494407180e2282c512407180e228241d28a06906f06fc64d48358a12140c9c748318bee09ea415c3fb26c52096101902b0a35208e277859d08ad20861d4917286ef17641558376903b091c0a947fd87b21f423cec1811fdd0d661ac87fc8e9317447e046f18eba4182375cf2f209914ee14185f10c1913c6178905d22c5114630a8f6e8813020487243f58326066413442df8a5a47ac82341f583ea495a12dc25b25a907d60fa82df07a20f142318a7f152a175485f922b20aa2af2184d34b11fd0b7e2338a3d08c6119c1e282df0e5e411454042df87a2119c3ce8a730bea18d43188fcb0a76119c54f82b90b76171c233934b11a21fbc15341f588c6119c37583c50b8e0f4440e83f70b760f8c1fa87990f2e1e7438c87331f1619a4410843703ea0b7c3a483091ef212ec58b41f589e207d216fc5eb104210dc23e840908160c0c19282df15c62c642ad84ad096e1824184c5cf162d0b7e22882df06121bc432c8689235a359a410cb13208a2b221fac5eb07ea3e0431a854d057225ec83d8a2715f2278a1fac5eb0c6218d42a682b907ea25e483d89e087eb17ac31884f70c6a10dc1fa84570e6a1cac23f87190256102a40ecb0b157e4114397879d06d6448415c854d12ee41ec50d8af913b91bae23183d1103a299c23186eb0b9a1e5c33390c920b62b02375c5cd0bd60f1441086eb0c621e148c2482188c629da375c6eb0b9a17ac21b840b217a18d4095847e903b17342f583c5217d015e2a2853f12f9001e0ca81910399001629985530ca61632001c007000a000c0008057234510b6069842c8d5700d40608fc2871b259c265851f0aca20744b8865f1042257c1c686ab12e50e367f9838d12c5208680f8fc6903b259c265846712c247c44ae44f389ee13cc9d74681a5320d8c3404819947208644ae473ba1660daa387d38506d504960c2812486cb060c1b244eb831e09a21c0c33907024b021b5c36b0f3a13ac4eb863489d7119c3ce915d0f1e18d431b873b0b3213ac31189ec86d70f243ce86350b3218dc27b84570e561c3c99f84f90e761e1c8ae89d110460dac4f3481587220d1c8e948118b9e4814307480f84324c32406c615266d202671f8e39093e3882402c0350076327a400c9ef055626223ffd28f04b21a84346805a802b005495d47fd802a2b723fdc01522511fe600a936a88bf005422f47f7802a4c22091c01502451fd600a92bc8fe7005496247f1802a1fea3f7c01521891fb600a90328c87005432147e7802a3e1a174c01505d11f9600a8f9c846b005411a4031802a00c2042c01501091f7e64e81bf1c6d1f6e2a99354812f025c1ae47d5a5ba1d8c3ba47d18c364e323e5c1af1f92023c10a47c78b8616ec2df85b311e905a62b0855902d11f16821812f025a35ea02bc03700ad0c461ec83108f5f176c3d743ad8a460eb206ac04901a9177e30a85de843702ec10d44978092125a3e1c24520691e9e30a8e7e871f145c3d342cd812a0e3a119c3a1046503c616680f0838b0aa40e247c18bb2443a1d9c52f0765128e2e684a280b703fc02d47bf81ea3cb2029c1c300a510ee236843a807f194c01f47bd80fa43623ddc3db23c11ee62378af28f6f03d487147b581ea43523d9c0f523b509ae07a826a84cf03d413345e781ea179a02ac04500a91ec62368e4c8f5f194c8fd47ad8bda48623d5c61522291e9e284909a8f4b03d497b47678c0648723a2c611269d17762ee87448ecb18549a647638ba647ba3acc5d322591d1e2e791e28a2b144428a46e3807649e202dc0d301c900361b186e30cf60274000800d00b51c9607a826c81ab031c06a44ff9c363b540968d1089fb13fc27e86150792177c9d646d18c064d2a364c12d025e35d21d1c17520fa086a051c34d0746028c1ba46a99b620dc46db469d80a2012c7078ccf06e2382233acf0923e63dea32ad04720a21d9a1c7c01503664afa1c4c38f0712146a134c0f504d1169616e832305ed) (ReplayFast.packedGroup 6 0x1a34374867d192a3a54742833306c60bcc94c400d801a43a413182471419003611c83fb08ce00441f18909001a279c08385ab192a3a547458e7512ee3a124f3cd411a8631ac69e89791a7d00364848ddb1bb238046ea8d231bbe003463c49e586663f9a11cc56513ca25048bf823893cb2504874881d903a098a17cc10701d21a343748c9f19420cac4be82f893c324fc07449dd8ac24bd22b5cc991942327c65381850ad5269e7008e1d1bda32147038e13030a0036084800c92fb0ea4030493f8d0e1a34341867d127e029a4bcc10d12ef0614197800c92e725cc77f83291dd925ce19983251de925060c7819504c524fe1d092b29213242405f80c7191d242663c80c31bb51b0e3618cc7016e31e2483c907127e2422479c8f3199524fe06180bd18bd242663e80b71995241e05f80c70172318a47acde119ca04a46c848f38d9237e2477c12919c523869458126917b34240948db8915b462c8c48ce0914313049ce482d915a132c55743b1876243a2361c0bf01723182008c6c3002215940cc829301024baa40cc81912391e2610c896e8d033b9c7798d111dfa329416e86808d87098c2b280110326452c36186cd8b8e43a2361c5650022445c9708262895b4b1c11a43a3820e12b2145c109239e0a2a05dc3a90742291a043c0bb1995004604388e91e8a0e8c1f180110ace35840838ca1030603141278ec307f607047718003065e2192008c24f194e35ac7a2810701d21a3433e80c500223bfc1d486c31d9500467a286cd0ace00446b046cd9e8a00446b546af827e3cec13543b1832209aa1d1c087049e0f8c1d888e91e8a0e8c2b381831ac23bec19a86cc87473d146538d6b0746004434690310cfa0704357913c8d9b041c074868d006e03140198fc31b3e31d40e080028d87070404f4679809e1b0a32dc0e900b6042c6df43a381d2016c0858dbc8733010c65e409d8176030462f40878aca0ee42048467010e093c1f18399068a0fec1e180b5019a027432f908b1ad2386c01b81070f6603a40c1868d083e3f0c1978ebd193e36bc3668d00813b0d141ce824f0aca0dfc93683a3013a34c46ff882d030600cc6bd409d813a00dc08380e90d1a1ecc0c1841f1f8602841978eda813b02740948d1e8747196c238844a873315941dc824f07c623a41d183b110ce445c44780b5019a1e241cc8d310cf23862433c5bb1ec207d23c4c0c50f1200dc08380e90d1a1b2c0c1841f1f860cd46518ec71b7e1b3468647898d5632ca1d8d08b010d0e8e47485650772093c1f1838306fe1e241d183991a6220b41d88678905b35e46fa8cd1190602ec36647b39b8a04a468943a3818a0f8c1d18037020e03a4346867d0f66329c7658d130382433a3d9c183083e02847e183351de11e2606d88bc8cf3060c33c8ccd196a0cd401946798306010c33c833518fe37c46bb86cd8382022445046cb9a1e04a46e046c38fe600c409c826a8d5704a468d4697825231da33cc4ad01d21a347e186ab0176317a256c10b01fe35da10dc4ad043632a2259c101021e3462256c129025a345a1d8c0bb19a50e8e68f8129196506fe43484c110e9025624a81bf1251021e043809508c61e4c12783e30f6623a46f68d4d19323a7408381c101d21a3433e83a28143012405042db924e08644b34011820e03a47aa801080c3041c0304095818a030463d4087810e02542b2846705b6197c7a142db88c6119c1f182db0212093c074868f0d9a021c04a81830f26159420483b90b56238414588f50c0e3fcc9498e1685b7021c23385650cbe34c213fc2052351075e19a927a813b35846b492d11965021e08680c5012a060c12783e3013a021c07480330d1e13540eb40878f66060c3c9827f08c604a40938087011e32cc0948caf1956317432281c12406076416d427f8f661e4c2318127011e04a410dc12b195904c62568f5d0965027687485bd04761ecc08680c5012a060c2b38793049e0f8c2b2809d006e03a4470868d0d1e1a24366828b0982181c2f884d51fce3f0c021821b07620ae413f86c30d2e04c21d8c043105a219c09982bd0ab212b465d83811b49086e0798fed010201e423183c3024e023c68240018cf2000404d409d812a159c2b2809d11ca347a04ec7b308ce03cc204865f1ac102563c9824f07c615943d980951bd6352c062810701d21a2434c8135013a36640948eb319d6023c807409d9fda03cc757840908f63aa204ac7b30f26027404a8181049e0f8c231821b11c246b413b868d1ba2395c646867d018a07041d1c09b010e049a10dc103008a06042b28d3b1a5e35441d18c6f04ee03140e080351e8e19bc3658321075e1ac46af821b0786033465843a3830234ec69782770761025604e818121d216f43d98793042e093c1f185650746042447080e90d1e1b34145846708c623d43c48f49024e0b440478095041d1e262b2865f0c96157c1dc903b04e63b5a1d1c7b30f2634ec68e8d2f1aa2011c062810d01e63fb4040807908c635941e1812718de357c047803503820cc41d18cb0813b060487485bd04c61ecc3c9824f07c615947ae8f3b235212b40ec846708c623cc08188ef11c246b434786cd0516197c47a864b040a060408183e3235a1a3433e86b10d0e1a0c022846708c6408c1818127010e329c06086ab114202748ce81b9183a33cc3c480a691df))))) (q (q (q (ReplayFast.packedGroup 6 0x5ae22d847482630b9c1f040e181c20034098409d818a0272043c16b010d238613c82771d4123666d58d8904e6366a267ceff1d9635ac75b8255099d22f649382af132522b60fc8f1e914b01bc035844a90f321e46a248a1868a102422548799ad6159c6b048678ac244fa42bc8bd1c2508762b2848f21e20872416c5d5209102ee05d8a2b074a28ca40ecf451bc120564c3898d13060a144cd480588b611a23e2c81d04cd1c063808a628f7b1fcc133478991d2110a0f6c1ed14b91ba62f785ed14d91b8e00586cd8cfe496a222c06f00d61112111c04504451b261aa84688d5f020c8df468780162dec5b9810d0dc5065e0cb82f2895b045c2564683a47e21aa0c4c10d1eb504fe0c4813e8d03141428981d48cb7141494445c18a0e43ea2dbc503274d16ae26584c1159515f62ec899a8ad70e344b445398f1224ba274d29111c1135e157891c89a70af445244cf899e2a2c1d489a2899f133c4d283a9135d133e2678f751341133e1d48a8b135a41644d544cd93060abc48c44c39b263a5c13c8e4a8973257c10c891e895b2c142254253806208d4175406180c2348469282531a4d0e2625683891a9e095c71944ad871209541298d3487cf2cbc5988b28871338ac6a382591d310be61f383888493092417c8eeb06463b821ccc12b025233da111c049073107de0fb8ad31529032e265894c8127032c1798223015602c40148093063b0c749a043e7818a24221c4c9090192030463e434380524c9219dc2a30b91072e1c9833b03950c8600581cd168a2f8c5f4883b177d0c6619d904a85f30c941f34249899a13542618b2683fb09d413c8dcc83ef132c92e41f3997e1b246d241cb8abe0e5c1c98353063903a602280e882d70314456416984e635b2043c8ad0192021a098c16b024d029e2698683014d03a602480471b0901862be825504ae3722008cce7025632e2001c00d01d223a42b280f50262000c008824f07c63a3c6a28e8b1bc2031c030413187720334447838310ce100a085c0651fdd03a60b488e90aca04c41dc836d0812000c0068011049e0f8c0e581f5222e3a3c6f08d4519ca223c64a810b01d201ec3438683014e04b40ec8e8305ae460c3c941cb9fe603e20b4c8e90006004447a41318022000c006824f07c623a44568e8f1bc23a2c6a2806188f60182061c47b1d1901663e28cfd1bfa04a46d540038262065400684630aca23a402c804b01964bec11b81f703f24bc48b4808f046a445c43c8565032a032c11b81fd03ee2ddc05792d905da002c97d92f10096023c11a81f3036e03d412783e30186097c0e580030b6e4cf4171809725061f941c4832101b635a477e8dc31cd63c1c26784d6800717245dd8b5b170a316c4b984b90006041c17c40c3811e01d409340598262003407a856500b221e41dc92e9237a100c037903f0b7e171c256826a80b304c40ca856502d201648da84e880b305a406188e902620034231846701ea093c1f1856503b209241a184030b76170c0fa8f9304d601644ee424997762d6c5c2810716d22784626416991d204c40ca800d08c603d41f185650a72092420185bf0b76170c1ea83d103ea15ac1188237236a053403484ad02d2157c18c84750d0115ae7c985610a2a4cf499842f985f20a2a124c5650492457c9888130849304c40ca9183026214e4474800d08c60f8c12781d904920bb400581950aca4cc4149808105f64a0c014802d267a07ec8b481268a73030c1354249970a2d6c5b48c4d127e196a061c131001a118c2e38249048a030c88b43438686065427440c3832a0a4c04080c2895b170c0e5814d0959030e17d8029024d02de06180b71a110e9e2af92f4851700dc9344131801a03d42b2813110f21b3420141318aca003412783e311d2250487482630b8e445c970828b09720e9c20f81311ace35346388d6b090a00d40eb43a78b8a170402580cb25f6023c11b81cb0fe60b8c60b413187c6093c006856511d243a42e3911704c64b841458107006e12e420f81311df63aac77f81d7830a075a098c8e9001a107c1f1824f0aca43a42de85c7222e098c970828b020e03a4346867d006e12e44a083a71f8602bc09886af05f239b40bb8eb68517385c6988ded1c3a0614303828a874f0cc41d38d0d2566328a242c86d0909135e0bc8032899f030c0638c84897f159441688a1151501660e58538801b1594006834508120f0c03d8293001a15941a283c3019a02d4034807b237a0ee420483fb0022093c1f188e500b21ef447a84e7253a236420a8bed0c06156c8a887f51029016674a8de11cea3a146a2841f030a041c01d832f24d100361f180110aca00348d884670cbe01646a2824f1bc2041c0748689006e12fc2678e951d16279472444cf822e062c14944bf9bc2031c74542f989ae133c2628b26829f32848678d0880b3250494f800d801a1594131814f2296016204fc4bf013602246804059801a0fec0db8467049e0f8c2d5880500b23b8c7558e131dfe3584650810d09720614197800324d5016637484b900b235346388d6b12f2356202cc4b9020e03a4346867d00b225f404f4059820e03a434484b90ad6326465382f900b2132c14546e9990a34c406189a685e7012c42b4239816a241c0258084801b003408b91e50aca119c32f823907f6004412783e31d1635146f0810701d2) (q (ReplayFast.packedGroup 6 0xf0a271ca8b0b5a138a585c533240d290e4308875097621a246fca8b11be12ec47145938a1614142c790cd0b252356285850511a926b6037806d1569236646c8ba502062e1a46cc101021a2e222a2cb0d24ae123c5ce8c0717be09dc4e589c7139a27142e6854513591d863b08a4e84eb236413a8b0a8513060410f8feb0511235620a88d49183290c4604b2f82aa073246ac95711a92cb62aa851b06f6164a594c37b12ed06b66f282771b9d0096013801d004a06b43fd48e19cba23846d545e787fa179a593c4e50b292c662a9855508f12af62d78abc961f17ac8fa860c814305e40504b0d90da495a585c2791ca52bf657e898896130b244b044c39552267414189cc84e709cc2618d9d04ee39522f0c5330bc12c1e284900684e7130c13a82731b012b965458b071325293601b803518d921b62f58ae48857171c21544b387a210aa161c2c31d89041625981048a7314e455143a392a64f4c4b74105874629340828d14890b12145848ef9065e3b72242c33116150426242886d1bce04240868d2a96170cac1998ee496130cb419a8ee082d305a46b84ad995b224ca410c2b710412c1e14189c29603280414189b0944f055c33f40bb944e02ec5444afd94760a0c4dc4afb91de293a410c1ab0a6e16dc2e0851a8f3f208496a453b886e14ea161cec108f637ca14cc2c30f3e0a6257ac29514d92bce1e687aa95e3174c29d4aed8bd6173412e4aeb8e161e62574cff714f91da63b490551f7116ae28f85aa95cf012c028839a95bb2634530828313792b6648c82c9121d2b5610c896095a72c1c56c902d16592b3e2448acb8a922032561c99113820a0c53f49db8bee276a4d9ca55136629c2560c9c114ae0a1453f496d8ad625b255fc21912c515ae2b5896e8bcb2c3c2f28af0957b16ec2014ab9a20228b2304c5cd0c11276e2f589da8e031c045544451869e1142172c2e5012d0a5611e829487cb0f9422b4ab78bb217e219bc523066d0f9630b83e4956740547f18624955f06bc98742db8aae089c97c41eb85b62a22053c043014d079e0f381eb1c892a1e3f282528bc317843164a8599de4f02349c0890d25293625983a31a55290e0bb81811c91289e05d9147149928962d885c322f6002a130ca2508722ba20e5c1cb04c205624bfc1f7152625fc5514a25a7862c221c4c5c50d6e09aa030c06108f60e22447c58b111d285650b84371429273e4e78a6286871edc1a187bc92eb069c7a748418302480a2c1c8411c3515de81585830aee4ae2286c5070a1a16420ebc1d712e900a69548029255d286676a812b1b851aae3558cae935302fc05c8c648d2f320434b8c64929333ec6d481291bf524e69418a18907b24e441e8948906f26a471a88371cf1286e66a8d7f0252372a50cc0af0735282e2eb8a0a811b02340458752935326a464881c31c4526a60e081bd1911075e095812d1981044608881d68c6f175c2ea85d91351015e02b8636941717ac21c93ba86730cfc19c82ea919314bc4644a098b9a454a503c509041d27ae2f591d90c15279e2e7860a93cb10cc81649dd93ba295421c8a708f4710e43d149e19322411c4c449dd886e10cc53049cf92420ab44f949ad8a4e48a24d5ca3321d62a124bbc57512ed269e29a8f9e934b268455149a395462724141899892fb495c4fb89c115f229fa162c2c512f926864aa8a5e92fb479c790915c912b0f2444a47118cbe1c424bcc1171f8925de2bf851a92d336cc6e2849f1b11255e1a483450b2125366db812b1d990e6e2aa839a9283031405f8c92927f002c1978323187924262f585d322620a0c88648ef93760a0c4c5479f9eda1e7a411c04b00a20e4a314c3c91ff1189e31488230c4d2326293892883f707c40fd851a914317842264879951616b455c481d8dde0c2a407c3fb26f91fe69768e1a81c307dc07047bb9b4237ca267d0f3099d121608384848f67149440744b3820e12ca126c19304991e261a987ba8c870a8c321436581920d9239ec53d1f191b0e30187f8824703d409141619ba636240948cdc8037337c00d8cb70256331a078c16101e2273a341cd691d6a095c71e41418a3205043f245ab8e7a1262071c5ab01c515be28185090419159e0908476899f46a40b7824704d112fe15182d484933df42b741cb8f8a0562074c0cd211d038e5808ace81271b2c70c400da1ea03a43c4800d21821594071864f1142072c0fc8231236a457c04940e38f12003407482492182159445091c101c5092645690631e3d03a62b288a121ea133c17c8789001a43042b2844304261abc8e083fb103a21e4833908f011e193c2af8fbd040a4a7c46480e92646118c1a140e987c60e44074845d097e09245c944cfa1ea1e2400690c10aca47043c48566897f034409342e785ce398204ec09d0d8512b66ee88ef1b1d0876083810d1a9905ae4ab8df681c724fc3d984bf10ad03863d98e1c801b110c233800d0c8e110c35789090aca22843c4861b02d611bc070932b25de08741fe80e281c305ac2378443001a191c48485651142186c34183f707fa03842e4400d8aca1e247ed91c1088600344508431095a116c0fb84ce927f387425f8e12924f36440958e829213110c452821324da1e2430d83f707fa00547e7908f00b22396323833a8acf20743d988f50ace215a1f0c0b9017e319a173c2771b65) (ReplayFast.packedGroup 6 0x49b474940b5816a031c05683831d1502de0838d44800314d4000409f816e053c05b809e85df0ff41fb82ee8f971f2c75646a98d52330a42dc85b1acd219623d8eac908f215c23d937485630ac4939842c906321cc585482d93c2263a412c5330a09207615c873a8f0314cc32990028ceb227445c88dd0cea23ea3bcc86110b2214c33a88488c0b36dc75382771cc5102e66e8277198909f613e860508151676077865a89df090c0d087790b3a1e047b587850dae188c39784ef1fa9037e06f8fec8ffb03bc81c44dd8a6e06ac07a8f532726123c0a68f3686eb0dd438384dc8ff7148c99a47f188ce42621c3ca3b145e119c43c846514621f443bf838714691c6e51d8a2f137211945188467145a17442fa861310f222c444a826f04e20dac38d84468fd3067c11f82a9108d1d5624384cb0ea91f4639792468cf319e44b047cb880e3a8a3dac5cd24411e964fb89f520b227ba3bdc9f7055a24923b0d30314091b3683f90f88d6f06ac9cf46ad85562642355c1ed153910a629a84288d0f2c244de46859382259480c8a7a8b93172453d46818a5e14b449b467f958227da33cc95b12a60a144b74665862e430c7ca83930a0e01e4217465b8be2455a02ec4b70982017231cc63913dd190e2918531125918e655c8a3a8bfb0f449af45c9938205744b245c581de27322e1d08f0ff1082682982090ac5009606690668003000401245b980022ca22b9c0010ae516c60008b2c839700040e54577800215da2ccc00112ed164e00089a683f700040fd43a780020e9a2b1c0011049151600087fc89a30004268451b80021f42289c00125e914460008f508a1700043fd450580023eba27ac00126f113ce000856289e3000497344e380021ed21bec00106f9124e0009234892300048a840df8002037a1fcc00107f1123e0008642885f00043bd441b8002106a214c0011e951096000851a871300042e4433d8a7e4ec431c89ec86771d844dd432f85ba0c2a190c599241d0c1e284850f0b190c16000861b0c7e0cea17fc12d1b290bd66738cd904ee32ea177c0010c362392164caa9139a04cc50142b78cf24bc214cc6ab1a59088698a80930c0e08468708e1483b70b2c4e641d3957e248a0decf7f266906a62a6829883272a141c94053847a014a0becb1d0f49057e067888e828f090c21440d78bfa0842065c5570f95025601d936480a70b24418403b89ea13ca00ac5db09e1003e24a88ec801720743324001800201ac037800b001e119c226400b8002002c035806900de003c22580150076057c1dd403b8002003c0358015135a014449f804b0a161414435803b0b224c440be403b80d601bc226843111d2239c4788905114e20b44494015809a012c5dc8b9d02522d9a007c00103b626b4028804d091e215452181a8801726b4028804d0b72170c247842f114a22cc46388c3118a12ec62b4001801e0004029800b056e1adc1c4803b0cfe005435b85b080770adc1c486b7091e15144bc8a25189e138c56b82f48017003c0008053002a002c01d8685026e1a0201dc001032a164c248400b80a60254029800b00762ee45c18c5916b20c1c083832f1696465c35b824f036e469c7f3923917bd02563428b4a80a7002c17685b90a1614442e1848f2466035c9168a25189e0cf454585ad15ee21e42128391169e2bbc1828ade8003002c01d85130a0a124c0e98b3b028e064c1908095037a24a4029832f05fe032c24a856516822dbc11081070d5a000492a4053837a002c5e58b8116ae45dc0bd8053020e219417791a08b63002c4ca925b169a119c48d4493801e002c28985c50a0a124c00a81d3141a09ac32d85c50926144c28281d3141a09ac2d8465b88ce2d5436645b19236306a007c00f0d0e16c42c58137056e3f4a2d8c5b1001e1a1434380d7169516c600786870cb6151628285b10a891b8e23284788d0f003c34382b70d6e17143f4826908ce1b8a3f4c5b10d0e003c15b86b70b8a49da343c65b001e002c1768fd90d0e05f2340c00b05da1714134868112362d346098a3482fb002c17685c5091e1a14133867f0fd2264c4cd899d132e26548fb911109760b4c1838b45180a05f45c04687891e48cc9468c550b8a1a14133867f144a0bd232dc00f032a20142c9d29f1449151615b8b3f0c59032e2478929272e032c4a541938a2614140e7800b05da2d0a007c00f056e289c00585c50926119c883815304d64d6c366400f801e196c0a3c5c509262d4c0ab400f8a0a003c00a85130b8a09ac0e787f0801f289c91f800b0076144c2e28505091e0d2426f8ab524ea235403d81710d5e441c1fa8193031a003c46c8b8f080a0f8c0e7867f002a15140a38b470cca0a2c3778b6d16fa2dec3438b51073e4ac22a2c59312363fcc2a24a27944a002c2e2849316b60adc59c8267144d2ce62e28b5b056e2ce4135828c96ab0adc5aa4b5b944a20125aac5c509262834135925896a72ce41334b51801600ec1838fee969b002c5e28495183d05f60be828a96971a040058c2318b22d6441d8bcc944f289c92d47f18642246c04a41bd837a07045a04491892612443f88468968f002c191832b186d2d16083810d16e52d0e5cf9111175224a259fc1950b164c1204ac00b16962f1404a8c1e967b04842344b3b860e2e8c0608b3e9673124c8ca4b3583c60582598c06f00d2))) (q (q (ReplayFast.packedGroup 6 0x8c17e806b0096016c028804f0082013400780bd06e2227c6d98e611db638e407f80d3065605cc33983eb089a3bc2007c0f1004601bc17e901b1dc6003c71d40f18096016c035805100da01bc2a886d10522112406581bb1df5003e0288eed0096016c027806d00de139477f841d001d008600e804b00b60ae4027804d10963e9c3cd87990f2e1ccc0788875004204941b88db91cce09dc413412580a2013c02682e7104d00862f586671ffa152c309801d0096016c15c8051009e0134036806f0042049425b84e50c12154436881bb06e20cc461f8e6105ce05dc40d87a10a4e058a0ddc051009e01347768db91cce101c0f241258a96184c028804f009a25cc258886311da121c293812502c636e440f8e6682c7012c02d8051009e010402680bd06e20dbc6d98e6105ce0a3c08181e902c500862e6874d0c260074025805b00a2013c036806f093a13941c782f5083a3bb41b781bb00422aca0ddc01d0096016c16d80a50fb90086028804f004201b4464815312524cec0dd8808883b0dc424f8e6685eb0bd43a5438f89761d6c17ac3711dfd03c615c8fa70f321ccc2a5887500a2013c2f580f10b9a27ac25b84b1148503c6028804f11f2279c84284b709622402065ceab06e23a9200fd0c9119d007607886210cb2107422d841d01e20e3c322806b0c42197c027801f003a012c026806d024e032c14987c91006212c05282c705e90e3e078841d08e20e3c42a44239516221c82c88cc871f21d42e6885920ae212210ac01f003a403a078c87510fa107421184a5042a194c035806f08ce11341c78051009610ac078809127821194239442b842a194c035806f08ce11341c78051009e11942398555085617a425a86e8885710ac0998845107220fc6c68832885720a440588131b1a201a10ac65300d601bc233844d071e01b421582930a72085407882670b450856027804b0aae085229cc65300a2012c28c93c10dc50e3e0348051085a10ac153907b071e1b8a215c051009a16f421544a58846119c32982b9094a14e42d1c69f10a610e42d185eb0c6a1e64399880315e21faa2d1c751105114e6035806d097f091425ec29304cd1296211865305a910b6232847688471974233846519f225fc3bc41c3809601340e1441d809601441c9884b083a108c252804b097a341c028804b0d3a11ec21644bd8096014402686a902521a72252c0510096013446687b1117e1aa4077881688471074028804b084610b67058eee884710742118051009a10c421388548847217467c80510096382c777843711fe195444b441d8cb2119c02580510726212c34f8051009a01ac037844d084e012c7778853086621521c8c4791f2e11da0c6c5ff273502a68a683491f2e0634301855b26960e443678115010a10741c980a90ecd10761c886cf022a4534301855b26960d247cb818d010a0edc8a54391a29a0f4495383dd0b7e3e5c301855b269601e420e83910726141c3f28165085d10761e885b3229a3a7c20485850af618b423444198fe22a2a039c0731429102e4e589b9137a4d744e243f9886e3c0a1fbc7d10f1d0e662a4839887c303d43f98388873317ec0ae84a48707263c4df828314e10dd6357929e86470c8c231870086470c8c155837506ff118c4f9437586460aac50083230556200487e875d0f161ccc57889b0868f152c05283748647097c4c884631029097e4c3899d1336173440090e722550966396879b0b46115a0ffce0319fe04a46d641f3821a03143ce41c391e60e640f94189a2561b64421417f952a265414189c482f31b64895417193ee0b1449241018a7202d206fc6190a66142a050c0df083243d202dccf500b6334a04fc5a501cd016e02d809f2036335a04fc04f19ba01346628c6703861ffc659405b87c2093c0268cc51966016c346867d0d1200dc080817119da0144681804f19ba008c20f80a11a2605e466b825f02fe19b48f6804f19ba05d405a802100da054c0db8c6725ae027a0bfc0511a0601ac011806d16d20c8c1938d011a1a46ec8d583f882f3093c0268cc51966016c34686a1009e337425e8c6682e3013c026840b1005059e0bb82770de502d605a8de082b304e4951414f839a16dc4ba40b786fe42aa05acc95029e364447a8e931a8a249c73e81ff03124b447458171011e02d402280b702ce3a542ca81791fde3f0c346805b04b2389c0c8824f15620ea43ca81b702b1059e0a78d9111ea3a4c6a280d31cfa07fc9688e8b02fe0f8c1a18e8f2122059c12782591c4e46ec017924a8687045c953417f83fe053c47a8d911d264b44745808f016a02dc06991ad0d121a6409a847b1d1e045c18c880f1d0e4734742417982fe05e4713827f1c9107fe73a814f11ea06246c88e9325a23a2c0b8808f016a012c02280b708b635141a18e7d085a1a348d98fc31c4e23040c2813924963a520c4c0371a8905c6198832506563a3c7438e850716104c855414f9d260fdc0a78e8f1f46108474383270092108c20e80db016e2fb46a28037070611ec74592d119ca04b474190891cea39f412a81111d2a0d1c0c4817111821f7c09c87251fea3d7c8d4838900f207fc25f902f084a11c458a4189806e0a2c21c81888707053c7478fa308423a1c6a2803707ee0c9c02480b707063fba1fbc0bf19290e0e0a78fa3080a3a3c82f8064829f) (ReplayFast.packedGroup 6 0x7461d48638827707dc73240578ab217fc29b805101ea11940e186190a25014610581ab0a6e07541058057051a119c34f8119052e05542b281b70c42186409d936921ae2084995818f236a457c8de80f3089a08e40828051058601a434b829904aa0022028c56524a20144027884f056240c209dc20b0c3204ec0c7882081c744e422a834f1459015e105846702aa159411b8619104206ac29b81d5042e495c29f869f0cba09b47e882350572015c3cd8743277a038c51a851f03a108de0aa85650cba055410592570a7e119423385370c323f4434f82b91042085c0fd834b0f0e1e6c3cb87431f164ef422a8a30846b11940aa856508ce1a7c32e839122b202d48da915f237a22842c1420b88ce082c530846702aa1a7c105846514ae28b44f983a90a460d3c30a85650a6e296c9ab8237046a25b211bc1a722561cb47fe8f2b272908d62a181a10ea9082e2338155041618e434f935d08ca29e40aa84670d3e08ae1d486ea841728ec2328a7f08ce1a7c0aa8ac7152905fe1dc8eaa82ab055420c4009856a1b6c36e868b0cfa026c004808901ca32ba034c0691bd10556105919b02fe18bc16c820b0a6e186411b81ab046a092c41081d50456055211bc17f08ce1194317886d0c7219fc0998f890cf105fe10584670a6e495c329918d0aa622042328831051a466c16884291e6e1adc08e814304560554017835d1fe60dec2218051109e40c40bf8add04aa2b0c9a48988846b06ac7a982d9044e1ada110c303241628b2099c9bd13e604cc53042158e3628fa105d16d228a2a8c4aa8aa3228a082c32e81c3139217c44d18a390e92420c784420ba28a082c3ae84670c324e4c7e88ad3059e2084146915f236a268c8de844d109d082e317865d103a3f42103c73315e107f611880b481530c5c05440c1928237740608c8083d3143c28480cd085d079624385270da9003e00783e08387003c26e40df801e037a0dfc00f150d050600781408377003c3de41ad801e094a0bbc00f059905ce007835882d3003c2854167801e117a091c00f0245058e00787f4824b003c3e14103801e1fba078c00f0fd9030e007848e817b003c3f34091801e0ba2042c00f046900c6007803080df003c042406d80da07f40d6406d82d235ca035c0c31d1101a64328ea680b73b4423d8ecc809f013c6df405190b63d02027cd7b08f636e2026c5530849012e29f824880833c0c5918ef2803f3cc4318400f801e116c0078041003e18bc0278391003e2164434873b0be6214c88c846710f90106020801e801f007c025800f00830b2c401400f809a007c028800f084e21540208858801f10c400f800f073a217423e87350da62162025c00f00d201bc22e83bb15ce2cc2020c5f5270100f61b683c0803f007c4424023857613ba00fc01f00d601a40078051009601b403784e90f720eea00fc01f00d601b425f803d0ca621f401e800f0b0a186c034806f008206ac1dd85b900450106007806900a2012c03783bb0f7221643f5884900822ada011ce0b0045010615787a8804701b40358293009601341108874803f003c034806f110a0eec67c805100963fcc3dc803d003e11a422285332006406c011869f118a230c4578a2f1876231a011c06f19f201b4272802305f61a7c02088d3111a22d44f288ec808301440278e691cbe01044048437092a2c8200fccf9001e014402587b91fe60e74035806d00de119c22584e50122007c47188df0081007e0378cf900da1394048806b08960144027801f11a6235c21b8e68803f024400f805b086e225c87588f68123232c46188bb21d628ba00fc06b00d201b40378091017a11f439b8f8b0cce03c4823801f11b503c644d90c9111502f621188ea8123232c45f88bb1c0a28ba02dc8eb119610dc485403d9662003a00ec10302cd003e01e8885003a003c437885d004601bc430851f00b621f42ea809110b2212417d83a91dc6118c17888528123013c1df922b04ba212c42a85f31f2e21a202dc86110ba119c429884926ba21d201ec00f003a00f4025804d042a1fe2020c051009e013477a8e69080e25a201ec041012200f402d80f1017a1f6476787ce81e3016c020803d19f2012c07888e3024a228c05283a519ed049667c88e3104611bc23888d3118a22340f788fe81e30104401803d009e441202dc0410122200c01e8cf9009e23f488287e080830b3c3e4806900da0b3c11b804f0096013402d8b35016900f64378041057233e4036806f09ce013c02581bf0079010615c804101221f8405e87cf0fb20e940e140bd904611bc23887d70fa61f643e681ef0fc50246048883509e9010602087c9058220ba020c2b90c3601a4027804b00da082c04888350ac2081c212400f803a003c025804d00b100860ce8ace801f003c00e884b00960144706805b009a215c09483711b65003e007801d00d60144025804d00de208c9e0834b06aa008402084710896215484a884708450106486889d1e222372010c04b00a24f041aa8193096e01b4037887d08ce19d467c84e4801f00740258051001e4f041a583550042010448585eb136a236a020c2b9009601449e083550aaa0104025805127820d5415c915d10923ddc42c404191ae225c7bb8fcb0c6a17a41844021809601449e08355032612dc2338778801f0084425801d0a66400c233901b00de)) (q (ReplayFast.packedGroup 6 0x1241938d53006e422c64e801320be042a009cec7064e01246fb810f206200e481892d1002500e674e8d53006e3b1c96b8ecb272206148ad83e306024dfa01ac0bf1939004e67a8e9d016a05ac76480391cb2078c06d86a71d8e00d467a841f030237dc08680c51fea240c04080791d7e0c9c0099075014e40c42b2803c8073036c3538ec71bee02d40448035030203144818ebf092e19ec04d81b71c2201da016c5650811004e024832703e5002e0058039174d002e07b8c2100162e2c5d38c1908b604ac604802d1822122c244864506be11dc1b6838b080a303c192830d0dea004a016cba7001600b45c5403980162e2c0948b5f25a23062016c12916bd004e0058b8b008a09bc094812b16be30249958be1018a019c0ba818302f62f4460e8bc302720814851400b974e004c0168b750016302c137832d07d60a44352871d087a10147d1402d96ea002c6058489005a305419683eb0522306437286e10dde1a4497280d11f46240c202832f181d00b65ba802d1822002c605826f090e04541a28fed21ea105c0688c0f27a2027a016c47b0027095c60a400b96ea00dc0098be100163044064826f21162cac7d18ba717de3054202847b03020cc401c87230e421a8c37380d51f86052414e8c0f008e2f0c60e815917a1002e59b800b182a0cfc7f680a1005a0ffc17e400b80262f841378ba701ee2dd47fa811317de002c60782e1233e3062005c181018a0124193800b1f861e74202868d086603ec06892e48017122c2448327001503de01b8b7480c70b8497140138026057c610403984de018a009c0131f4610145d38c11182a11ec19880c7182a2e9c137871f00c5004e5d393a517de3044137848d091604541a08039183a065c5af8043169200d4044818f01ee03445ba801307c611220c7c415183100e608a80c704de12342458185066600e45e1818f05e62d7c5a48043006a471c0448277087e198201cc185007209dc87a4257a4da30620a4c48d090e095c0a4429d8912121c3038185066a136a148c48b090e0fac17b4277882e303c024826f04ee0ca49564277891612242028417181e0ca4185426f974e041c5ba425d81ea028210dc21b1a51094e07f8037008a0c9c93742498342480a11cc78d0f360c847dc41bd8a4606f484f42378a7a475a11ac2c106a20a742d3859b0b4216a433b422780a224ca112c227034e4e8a009c01324fd08862338071844201c407a8b0b14ca088452b82250e5e0dac15c91690d0d08960718a5680e301c452f422180e2297c1128a65046a209452c822514ae275c4c68a61137a0b2c8988909046e0dac3cc843113ba11e452087090d7e152c8ab80eb0442109a11bc34b06a60d5c08c8031136a092a11ac22515ba2964532898d14c22c344b089bd0d0e174c2a6932f047a2c3c4f5879913ba12dc35f805304f6449452e422580e2295c30a805114b2297c3298b0b1f9e172c516898d14c2258449089bd14b617c40ce823d090e403452a8ff306c22902038c05114b601c452c420d8aca08c405a81cf95aa2482038c1cf14ae15944908a65041a3ff43a18a6126ae01c43d99361071908363be89210aca29849ab85cf1ef229541068a411ff611c4118856b0152086426f8e90841b29842e7856526ae147c30a83a50a820d443aa85ab033a05141c693611319073e52c892114ae14fc28f8487039e1e6c37e8743145a0ea41a7880d277a06e41b441cf8ebe26f2038c92122922632019c0710066194c4fc846513ee119c4ff8a01045627ca038ca0313f2073c4fb89b1140243f43c587330b9a01c4300861b08c627cc21c904915e227c44c3831100e5073e500813da1fa047e3c28fab1fb901c603889f480e70f6408f800e80e3280420287a521fa1e2c38c89b122ce0dfa019c0331406119403889f713620d3c1e6840508ce115c34f80730d9900ce5008621041a04f403881cf041643044fe80710bde14b4202843721fa1ed43c784c7099219a47d1847d1e06370c1d584431ad20f8c01941cf88de073c507420d827a01c40fb820b88c61a7a0fbc5cd086e412209eca01140604f482c8070827b01c420287a5144501c64fa8ff3271607dc1058a0308ce48bc34f8071027a27cc21c86eb136e287c50e85f10dfd082e4fa8ff3271607dc50184670d3e04f410589f2827b28845098a17027a28a2105c3e30416437c37c828d13ee26c419d8987202217c41cf8283047a1cac5fd85de84170a3421c8eb111de1c9c56141f7940227d49c58ff321fa1e147d589f7264e27c20eac5d90b9a266c0018aa2839f173421b904913e102a62ac861b0c0611c418b80a91f2a102433241c38ba217dc309889504de22c20aac523027f0ea43d6413b8ab648da02bc5db09360fba028c0510a6e05542b280570cba400a02bc0510a6e015c0e7813f08ce1a7c0aa8601070e0ea422190030c7618fc2de856509be04ec0d3820d044a099c8be83c303ed04ee02881cf0b7a099c29b805108ce1a7c0e781c302aa1594205805709be18041c383a9027e45fc8be83c30275073e02b80510a6e075409fc4cf1e76069c0e7813f04d507de4bf89dd1df1075602884650386075407a851483ab0144233869f038605542b2805710ce102c26f81f70772075409dc13b12da057435541f780a203d423281c30a6e18641d341d588ce014434f81c302aa) (ReplayFast.packedGroup 6 0x64c03b880506a647b42dd911680ef187c07a8245083612cc09184790d920e5200dc2450036099a02cc24504ce05ec94f4029848a099c2b3801ba1164cac3fc400780b2002400d8189048a187c009817d0ff2099c2bb8029000e329405a80410382248a03ac5c514e5016600d80590acd002602c801b001210b432c400980121eda033c61f2056033428280b08013016432c86210312006c2bf858b049e187c14b921522fe45f41dd8009016206bc1be4009818204143dd8697095a070400440598242016403b863f1ea606d428c824b218e18f412293690bfe16ec07a8b0b00360624033807525963c5488b846880eb2fc4041803100ea12f2041c339077601ec0694077848a01642a980f516160624133917d010610a4941807681070164122826722fe09ac9b485ff0b76006c98c80830c8e0c7c7a9824b0a3206d486592d305d60464018408380b20914133917d22fe4da40748189077603d4585893900ed016600d861f01ea09141c4805907aa062404181031ea605f42a9802f26d203a40488fb7013a124c04980b4813b0dec04b409381ea0e241ea8fb725420f1410b80930af615cc2d880968127085c2a980f516160e742c792b50a3a09ac0a18093147624bc54a896f153a29fc0ce84870a921142049c09d0b9e024c24c873f1f561c542298684813b2a5c5358a7920b228d2049c5cf09762a7c53d892b146e1e0c0e085f8812303d41c483d507c6093c2c585850c8a166404b8379044602740828299012612b41088183066a0a2a02cc61f01ea09141c48059010711641ef8fb702ee15fc230804c80b303d458584688037091407a801b161615140b58468805f091407a842901220534979401b805e006c7a9861f00b213c416c405981ca00bc00d858b273d00be00d80590312187c01783b70106166422e847905ca3fd4213402f805e020e04180e58a0e0624122801b00b23fd47a987db0c3e037c9189029084e0dec0b3847881bf48bc59e40838c3e006c24982451ea601640c487db05b23fd4212814902760604072826a805f187c00d824500b2166432c802f076a01bc0c080750282052c06f402f88ba0eec04b8083005e034e0a9826a8037044c0d782d900b23fd40d78067036606d407881ab0a32034c090811900620ce403783b708f2006c4a486970f76070456c40d3836a06cc1228075006201ec04183b101a501d603a819104cd04e60f38cdb03c2338a089c245019e05ec55740d387760c043c44059827206bc0698067030e1edc0898058830f434c09cc139030d062e84587b68273091403f81890c3e09ac07281390aae01e4040826702260524107849309a240bc2134149a5a2023c95484268273155c7cb936f004a162410740e58272466c0a940d397e209143db826b022615fc2c2858b0aea03f40c4824f052e453432c8f3b0c42119c0908071031606bc1528067003603940a4821b13f6034c6c18cbb0d2631ca072c0e50293075c3ae814881cb086c4fd80e50d1e1b7c159418b8c3e3d4c1be924e831309141338117048a099c13581910525061e16c8f528303062c0c3826882f706542754045808a00dc81e416b87a2146a0afc3a9216105663c58799217505264ac8aaa8277140c50341359cee362c13c8e4280ef2af423440078356001c087939f00ee195c146929f052610242c1869f00062a22087c1490b6e043c3008fa30c7e3eb409a917f0b8504d63db8149035618047d185ff1f5a4e7c2e08135211e04ec03d802f165d05262db81ab273e01dc32f86488277423c83b80e900fa0c7209ac4df12fe024a087d38721ad043694f8262809b186c026405b80b637ea07bc15d146d039e22c84e281bb2a645418a65205a28fa06bcfd50db20a7a06ac19f055a18ac338829f0e5e167c3c783b281a318ac3c28fab0ce1032648d8012818f16040fd40b18162155421740bf9cb63a040f18cfa816f0d3430b81a12206153c3ab40738c3a01ca053c1d314dd027e15e8188811300bc09d40778c3e2082033c51703d1018e30a80d68093185444a4047823a00c201ec27511c100e62da84aa806b03cc07c83dd01ba146a00ec3850ac607a41be4013806a01247648013003a4b448184013803a3b1c01c8ebf1aa600f402380131b4637dc0b5812b1d764cac05a80670eba094a01cc03d003a00e4023c01d1d8e004c6d18d5301a62d94198832d066a0c9c7618ebd1d96018c75f403d803a3b1c0098da31aa6034c07f8045080a3b242038ebf00ee039c346803d22162c0c0238ec2807b00f46fb4077803a3b1c21a8a8a807b007476380131b46101c75f8ec902d604ac1c58ebb007a41da033c17502f6396413f8e36803b3b2403b801d00ce3b0c0098da31aa6034c07f80371bee05ac9669077016a0e2c0738ebf0d1a03540ba817b1cb246a471b4077803a019c761801302d6004c6d18d531bee031c0ec80d301fe0114073868d0d1204ac35886991d7604d40fc8205016a39640ba8b93075e087a00ec0131b4637dc0958ebb02d64cac05a8ec900ce3b0c06383e31aa6034c07f8037008a110c86f84050826423c75f81d9040a0c941b28e591d9600741a18e9c80cf3b249688049802605aa01ec8ad040a00f405a4047816e3af2009c0131d9100d601a8df6807b05d472c403987c64a6c9bf40139f4637dc01a8405082a10847638ebf021e)))) (q (q (ReplayFast.packedGroup 6 0x18c06b899b0e1e1d740e1902d1309018e06b80dd0076030c03187af1329037682f80d7075200ec375899a81af035c1f1863881af00ec4c48057145e0f8c06b8a3f008a28ea06bc24501ea21e4028860116164d8428d81250462206408e87bf01e21edc0a5929f0526102405a864500b1015e20c84650076015c4c88467131a10cc4c4902d1329015e233840508ca03d402b80d7161608544ee90471f561cd423f812901ba411c39587190bea1c3c095844682531194038813281af119c02b840513ba035c0948405070e28e2094d02d152a07bc54940d794c2297c0f78a2c819f28b44f9809f1379015e2328a571462015c53e846514fe4d7453c405780a211944928a310a62295c1e3843301ea2c2c5418a7f0c2617d453c906b0d8a0bc402b87130476050c3bf826905021d22010c5310041007600e8208818700ec4cc40a980a22442014c83d005224d41d2893a80c700ec4cf405d8cb21804838404981ea030c863403f80a2012201dc051000a24bc233846514c228ec53f8f090e5a3ff40d88a94805f01442338920800b1064017800500760174028847108da119c127803f0aca02ec2e980d70dd64894515405d88ca018c017803b0c0200142b2824f00a2119c146814502924a5c0548ffb0cfe017456e8e7109c207e47fa92da815300bc01d80050c020144233814502924a5c127828d0aca174c1688231015201c4097875d0a4a033c7388e7b04aa04a2067cac3019e29ea0a4c24f051a15940a4913700e208c40a68ac31ce10536146922515f639c20a2c03b005e001423380510c0205140a4913700e23fdc91284b88293174c33f80d7244a0cea0a2c03b005e00142338051252e0ae40a28ffb0cfe017449089f31152296a02ec615079201743f4828512310176127828d160201744d88c030fa9051601d80050aca00bc0e78ff701520f2430a812f0432254c455896a825f246449593b5121d018e1278063025e1194561412f80c60a0c23386f11379018e017803b000a093c031846d08e2119c01f80510ba6035c3ae922508fe1ce43998af11375035e038892113e62904292823f0552067c2a0835124c2169c2d083e480c70014233824f00c6497c6f440638aca093c03180d7075237a47078b050785035e516875d1c29018e9ad8de8807700ec00285d308ce27740318a5508ca299c06b860d0eee3e2c784838681af17c44df4063800a119c2f789dd0076174c306877f0cd2057c1c3403b88ce0a0c2058004802300446b88cc9025e3792002c467000a093c232803e800b00bc22780050eba277452f807123f211c402889f31482248411f819f05520d4406b4005889e014401d800500e224844f9823f033e0aa414f86d70e5e44ac5164005849e0a3401783c90ca618542e981450eea018c22b872b029240b44e285d3050617c43ac860f18062ffc25b844321be001423886f8829326e42f8831b1469018e27d9097069e3fcc4dc8063145d051630a8fab208a115c4dc84fb0ec504a61e486150ba618a41f884fb069e1c343b189b88077093c52f8051051a0f2430a85d31392268c11e85f1007613f45588a391806190c1f940cf8bda04a2017c02f22dd01262328924805f1194024805102e200bc23389f3058a2482024c04908ca119c52b875d12122702024c44f044200be2f585d311621d740248251005e13dc314403f829229fc01f8a8314f2051424380cf13ee0a3456189c121de29ec0a68153096e066a0a9ca6714f22a0c2f5874714fa15448a6911d04da11e4717414d847a17ac53b86130ba610dc57887770ed60f1c110403f94f205140db8a7f158627042f8874714fa053425d803f0bfe29ea0a6c653028a14ac408875d0bc2295a067c149029a2b0c0a9403f94f229fc25b9367097629f453d803f0e82001480280cf0819054e53c82a9047e07142ee8217096e4d9c01f8a7c829b0a5c4be414980a224920a0c051124504e61188ae9016904a626082368247000c14641138c0612843df4103a6de47f40b287f681ff0b044d840e58b9e174c4ca4063847a018a06fca191c35034e19d8a40819b341c23d8d0a814f029c05a40c1847e174c3b640bf9d36191474b409d848e0534135409580062642049c3a3027202fa048c7cb1b2d020e574903705be029a008c01102520bfa03bc1cf14bd01ae6db894d02524cac683405980d63772022c5d10bd60124458823b0502099a017c5d30bd6184c1e4912115d6169c2d4809480530ea442f40278ae215e4212401b804e01dc01780070036037c122826b00fe01640408595164e093486084af0051009e003802f00ee020400d8b0701be009c545824504d601fc02c8f530b2a116c3ed8b271c2209342579117157a0f1425a830314ee114c3958719138629a42f8840e804f001c017807700f2020400d818b048a09ac03f80590b2a093c2c1845b164e38440a9824d0722009c17c93690156211c0224077800e006c122859507ea12f202cc0070b6e4be2022c0b510ae05847038d311af605d419580ff008900be00d8245000e165413383f5253d006e122826702f6001c07a801b0aa64da4149917d263a14d4017858d1e7e139200dc24504ce05ec00d90c722d24c7414940298052160c34f81f5222d00a622d847680370914133922f000e03d430f932b211600a402c801b0836116c23c8b19072a) (q (ReplayFast.packedGroup 6 0x274a110d18f00e1087e054813f029208d40ba40ff89a603fc4a9421b80f23fd210acff5165610242c1420f832202d20e1c1c30d3d08262f58613078e4d6498582710ed500e6167803920f5048e0918eaa83ff24ac4cb82af02bd07ee39887910c4d07e6116939e83d311c41cb408587aa0f5c15b808483c7048408941d386f20b920bcc189123a2494875892882a3078c4c8412b806627ba066c6c720b5024e0bc82a081233ffc0488071002a085c2b28a3b039a050c54a826d05a61da425b897f265a2aaa048c0710006048453f80911eca038a048d0c9241e175c57f40158aca005202dc8bd018500d606b863714be258402b8a408057074c0ca8ae923d6491a004c009151600ac2e6869f03f6118c53b9057146500ae0618009801200ac0fd803500b501b60f4817680b7180402d8f030c8e3b4c7d18dbf0256385a02dc6010c7a18fc7688fa3007b36ec0958e14806b10dc4e5402b8c0216f4015821321ae43d4323863f059e170a015c601001207ec0bb837508861e4c09089191382491c397878f1e46260a004c1fb0c0200f4004843108860dd487a8793024203bc6cb8ac321f241fc9234009807a07ec30085bd0012435c31f8fa31f69002601e81fb001218fc7da863f03f618042d7803501f648543db807f005605441fc8683133500263008fa300b6024401e864f032204842ff86010b7616f42d782a70a3213b400487711e2a0172004c24b032200242c280e9051a0e6c03682731e2a055c0ff8a1b0d9620ec34b40918b7a41ea02dc5bd20f600f40fc805b012217fc146917d1ea643b4284850f0322002493a8590812317fc048824b02dd02462de9077007a04840fd85ff0c020244874811280b741dc01e81f90bfe08c498e8f391f4a4c4409b806d00b604b40664091851a024c0349217012107e63008fa2802b064400a403d836618f4323803d03f617a42de90d720f6118c10d81f902721a0410a8623086e006c10741f9807a191c31e81b3043616f486b81fb20ae08240fc891c8413191c0d985bd08c6435c104421b8b9a17640ea801b1335085609c8681042a173453f42158c46006c3c5873315861834107c99b047a17645798a7e807b18047d18215041e18f432381fb0bfe16f401e8f3b04d207840778d9a842b083c31e86470b7a0a348639369003607ba107c07103f610dc0fd860101de3e8c6dd844306ea1e4c0f08d96841324bc038852f0bfe2a7424481fb14fe08244b7819d1476411c565872c841316f49b441fd858e26fa0fdc6010b7a07ec9b4896283f718040fe81fb03b2029c1048601137e17fc536815d03b216f431e863f054e13b41638e5a8413248c00982af0036263a0fec1fb0c0229c42ff8a6d137e16f40d581fd12c605742518a6f0a6a435c323863f13aa39aa0fec5bd059e435a0fdc601005d029e0c880a683f322dc849912283eb064c00941f3899a05da0f7c19503f9045e1a4811700dd07a64a989bb1382224448c405d8806044a002c00500b9020e002808280eb001403a41e7800a0c8a0f1c00504bd078600284c283b700140ed41d7800a0cf20e7c0050bcd071600285e48387001413041c1800a246a0dac0050e2104de00281368367001440241b1800a0f9a0cdc00511a1065e0029338832b001481b4193800a19620c8c0050cbd063e0028a968317001443b4189800a24c20c3c00514790606002887a82f700144f44177800a27320bac00512e105c60028ada82d700145894167800a2c6a0b2c00513c5058600289ae82bf001454f4153800a2c920a6c00513d9052e0028b32829300145014145800a2b220a0c00512f504fe0028a50826700145564131800a2a92097c00515c504a6002899c822700142344101800a2c5a06ec00513b1035e0028a62819f001457040c988b60b0a061c005151902a60028a8080e30014554400b8d3e20541558abb0f161c6400590ff086627444c089c4801720541558abb0f160f1c30884330bde002c38540638b9a0fdc9074057a41e1e343a187070a420e9491381df0b4e1d92028c005139d01160028761155900fe00280c880770014164402f800a29ca014c34d068d00561188100800b00ec017801500a200fc014893d12760014329922f122500fe01d8045005e00540288063125900a6017801500a2119c34f803f00521e04497805108ca00143ae80c3122d00a601d801500a211944a38aa300521baa01fc03b005e00540288945128600143c08914807700ec01f8015015100fe00a805100062484001803f0d3e00540288057045624ba02bc01500a22472022c01500ae0502017c03f00e20054028803b125e2444022802e807f005401f402f802a00ba038c227002b0054232846714ae01c4067406388e247e200ac063002a0f8c232867e802b015c031905f01ae11945338a3114fe1d7400a860314f630ec53c401588ca28c427183c514f200540a187be81af119401d8990814f08c405340c38e4e262a031c0d70a620f8c82f806301ba030c09481130d560f8c3c0813f134904a603180c30f02037482f80d70a621efc0a19349152a2a4c09f8a908187035c03180c324ad037606b905f00c6030c06e925707c61e04089822b1341044e4e5809f140103761f19257048a4da407a8f3f1616156402884650232044c09840c38c5e1c3c56882b922d201144ac40638076) (ReplayFast.packedGroup 6 0x48408c8043009e01940d5811901f6187c0fc805701333eb4058931480cb187c0cd8475049604c2027c1ab023203ec02b804d001207e40788b6313a5010e02981ab051a002c0488057009a048400481f90232187c02180f11fe62d8c08983e319da10146f689d30172087407980a108422fc46a68eb11d4a3aac065884f006e01947274043880a026402981ab051a002c0488057024207e430f8101000a3eb40588ce90226010c1f183d1060a07741fe84011bd204244d48a4d009e02d47568069090a042a080c01900a606ac146800b0122015c026834b00c607e408c8b630336092c08e810f0d8605bc22a872f0f1e416c4dc895d0d7628da04cc12101520244029800b0032048404c85f1138102660908a311382264482d823d0f161afc09c8965058e0a542e4827a80a7495c09080990bd6014c00c8f85158a28c42968a0880a7495c04c8091001604a40bb823d0bd6076c8ae87990d7e1ccc32d827b25ba01d40ad84b7025a057c029813902e902660388121003228ec08f8a7e8123005492b80910032148429f809902020484165866b13bd04067d489ca8133024400c809902422b1429f80910a4219aa048c091002a04ca048c18702420244080816b069e05ac2f581650596178a080c1210122075c3cd87970e863e2c8f48fdd09960402048c0150296059c0b88a8b0a7e0d3c850825914e21d0c8f493bd096e085c04885b70276053c0d882052239023e0478126839b079c3dd413ba2820734136813a81a3034434a41e98bae4dec85686f683c310442214159950627dc1bb89c08017002c0f0801915fa416c3c28fab1fba05620bfc0630c3604940f4813482b3118c561400b82b2002c15c8add03c2078c40a81e716022aec3c28f3320f1056656e8ac303c2437457e400b82b2002c236800526ed002e0ac8ae503c200641c189dd001600248278afb20922bf2005cadd03c220540058b0082b3056492b81e113960b2c00c91750a5a2bf20accadd02b2417c92b8afb0f462bf20accb0d041a187492b8add03c200641aa85ad03262bb40ac8a0b0e660e747ef84b703de05fc01fc121007d083692b8add03c22b0c5868772802b159400a40bb8aca085200dc01b017507e60fc80ba800f001c05d4027804e02ea026c04d0175019e03380ba816302c405d41ef860e02ea063c0c7017507ae11280ba83d310a405d41dd8d6e02ea0eac2db0175000600080ba832f16c405d41958a1a02ea0c8c599017505fe2c980ba82fb255c05d41698aca065a09cd19b017504d654d80ba826305a405d412da63e02ea092c4f10175043e7f080ba81e33edc05d40e78aca0642070c229017502d62c380ba814f161405d40898b0202ea041c57f017501ae2bc80ba80c7154c05d40578a6a02ea027c58b017500ae2c880ba803317342be4015809e048400a895d12ca05d40158019236a457c05d91bd12ce0ea46f78e0502321cdc21880f3090201ac322932b108d0066090804f002a015c00c820e80af02ec00a8113021e000c02b847100bf25940ba895d12c6254482b405780c602ea00cc0bb15d220640f5819512a6243c1d48e0520aa4374218896100064f5400c85d9055e08f4990878d0f0a1eac041895f0dfa129c1e2805f12d500ae090802b218e005405d80570abe1584031c95f02ea253c990896480af00240c8864a805700ac027c1911f9d00ae00a80bb121e05d4292802b055e253c090800312ca4f344b0402b81760054487852512a608c4125800900ae194402780e7048a0494132817d005604d202bc0130abe190483b812c809f253c0ba895d156e04844b240478232092c08e803102420024044804708e900560c88014806b05dc9bd89bc802b005401a81d9009e048423a404f9f4641dc3fc4015802a02ec01a800d03b200249b9864d05720a3402b80b522be46d407c91bd009e2b94111404f851a02ec427804f158607841c1811303aa03bc82b806313a1015e146800d03b2024402b80c303c2077401740578b9a483c02b878b14d2270c4c986bf0b3901de14681e100ea366a02bc5cd241e1e2c3c28fab00ee015c4164077937e018c4e040578e661734251853b15e9005601a81d90012138c02b80e101760054053813103de02d429085cd03d612e42cb84a902720f4c03b40e18176015c00484e3006a00340ec8f610f8e00540538131016a08640f587fd1231015e12280350176076404e8fa304ca1edc8be917f25d6423c99680e0806b048405d81d9001200d400184e3023a03c404e8139041a11040f7403583b23fcc146803515ca291c052907719d900d61468ff3017600d45228ac302fd00d67f980bb03b2015c01a8441036b04fc912807080af0a347f980bb00ae04fc0f0817f874a05fa02bc0bb0a42075431180570f16293c4dd8afb13160b1c14a9301149505460f3815082573fec09541998abe07a208bc199022d04c600481b4817702ec0988a9321d628e208fc11f20b5011e12592df062a046402340a187fa028205dca7d08c6297c098823b048e04c42eb80bb154e45544e485f722e2449a05dc23714de11b40cb80bb0772064477e42478262048411dca7d21ba28e211bca890262175c51c905b0f161c6487f89c8825b37cc678812d1d71049e2318126846b0f34889422d93ba1a7a115cfdd248e28ba113c7bb262a095414c4223a656))) (q (q (ReplayFast.packedGroup 6 0x1c2011c027004600142918031043d00de1a6834f025d00c6073938a804f008c1689296804705a4013846d2556012400280330046039c091803c804f039c8324023800a008c02e846d02d24aac0198617027e030c0bb85410486118c06b802703ce3b02013c17707b211b430080f500e6144418a82e1060635740af8edf24160fb41f4911b0e09008e0b48023000a148c10f80490572001429181d9006606040c5813f015205dc1a685411faa027c121872d0e62024c37e87070e86068c0d2934306ce08cc051809b10820b7433d856d0cc621c407683cf01b1008e30080050a464a5c02492ab029204fc0618023069a05d42b0921b01523f5401b872d066e057a011c2c1184e02da002c187004e26e400289ef1312008c2ec8521057a42a2013c0230006001431c4023806228fc00289ef003a28c4013895d004626e2013c031147e0074518800513de186c06a891d024a0d2c7ea872f0f1e4ee2002c031052e011c51f90b926c20014013878507ee3eac517812b264e28aa023ca332172257402380071239011e02382c71371011e02391230b9a28ea023c7851f561e2c38c86bf006228fc00489b9147617c445b8a2f008e2bf44c490d1052a03da023c61f048a124407140318062061c4dc913102421ca45184027808e061c013906d1239011e2ec8988806326e44f78af91475009e4c484d7030d004600580110382019c1258009002a018c328801d004e0a34023816f00da07fc35d894f02ea0abc487402780ce4a5c00881c10496005403180090ca20074146804702de07cc0ff86bb00bd004600881c1023a0464033824b0062002400a80630c96016c00e919320f606bc14685b50b8e044c0ab8403015e0b8c27a8191004e02242b790af1ee63c3c0bc807b106e01ac0568061086e4a5c4c740118382047408c80670496005403180090c96194400e86a7051a002c008804f00d2044c415806f015a2c7c0df406f83820054005801d00f2038418c81ad02f207cc1a58195096e01ac07285f10c161ddc7c5866708aa448c054406b93360abc0384069815602cc94b821280cf070402d800923260a8c15282cf051a002c035838900ce066c0348b2b250a423c98a4069802a00740344067a3260704151800900d60e24005828d059e005402d80630c921f1c0378067109d01be17781e080d7070400a801d00d60ff4089406b8382005403180092326016c146800b00d61924167884f01d2274c7fa8fa3010201e423883ba80d70a9400a801d0336073c034c069009e064498a811303a617f47d1406781d2274a032c45b00ba048430e819303ea079c12e82d501bd017600e801508c6074434f405994b20ea45164055826629d451f820115550146550875f138d0136000808480830cdc020814480870f342f78243111203bc15e8c290d7a1c5c13e4041874a1504383874306e642d4920403d808200f4021804d0d3e00f491280d6809b1a7c02181b5019d010e29085cd243e4f345204041807a295c14289c0807b01c453f8521002a010406893cd0079010600a8a00807b00ac0018a60806f14f42448523069e0ea47ee872d0dfa1d0c40693a926864ef42b481a1034a1314901402b8556054200ec45b00563e8c01b802b08c61a7c00e89dd007a3b4201bc463003a00ac02680630242186c0208649020a117434f82d103b2031c02882030322009c0218241045a00dc02a8ef706ca3c02028c22d04210106231801d00560134090863f0d3e26cc2c187f907020102026cfa30057007421d821b0056048409a402b8056007421d80db07b24d7c0798081009a0d6c1aa8103204d013600e843b01b6018c89a80f300fe3eb47d9908b0c360ae409287c50016079c05f402b80c644d400e843b08c6422c7d981090d3e01ac05a80a700b201a4120812108ba013403280c9120e095409a863902fe0764019822100a20a14144401d88c6017434f844321be007408b92a701fa045405380b500d60f642368063226a1804231802b009a02f40328199010e12b40e69315044e098c09a80d302fe38440ec863905120e7c30240658406423a015c35502e6409409081cc803b117430d846308861804236801d07b2441c026812100ae072c032401d8a12018c23184430a3244d4152910721be019c0be802b00de421c08a83d908da018c89a86010c3600740e6826302fe072a033c463088611b40319135054a441c86f81f1045e0724032c10d1ece079c0058e9a80bb118c0318fb30885014e00c8622809f020c0334049827e0e840c3404388b60162003c005000e005402b809d0092006a003c1e3000a06ac7a98003000e064c0ea82d8800b010c00c81ab0122015c029804d024200141a58a3b1bae29fa021c071000b014c0d5828d00160024048806300ae01340fc81190c3e010c00280f10ede3f3c5b18ced009e3fcc0cb80fb0445013e09f80a502e900160d5828d0016024402b804d024207e4027800516c6066c23890d7023a16d42e39317002249b402e4005809e06ac0488057009a048408c800500ca0a8c172809716220f6c28d40658c3e06ac04881f900ae3eb4058804f000a0ae4146800b262a03ac5958065026e0772032c069072605940a0816106060c5c11e839902a5013e0d5828d0016024402b812103f2046430f80fb00ca0262021c05303560a34005809100ae) (ReplayFast.packedGroup 6 0x6401586250f0a3eac89590a91321002600f80150002003c004800705a21acc94b8a6d14e2258c53593d9137d002600a8009252e0b4400a8009252e0ae4007801707a24edc300801f000a14b4001801d09c60064029801100161e2c35f85f914fe27044b28a7b132217c40134009803e00142968001000600745338a7112c6248c87e80d5033a1e343c5878513ea2b3c7d5800914da41144df81fd078a0a54271898e801f007c0028003003a00540008471001d007e002802300060074054834f002a00040178471002e0f449db815f003e05d494b82b90c020084360872d00523f540a4402980e217b42718129001605dc013c15d21a100860108acf031206840038148803f0054000802f00060074054812b02ee001404f8030802b005c00280150c020f4400f813f004e001c2718189025214c401482ed1e0a1bec3768f1d031d00a6002801f000600740138007031214c40548615006e04fc014802d02ea067488187031f160a3c2d39040805b007c00a8601002e0f4401384e30252001409f839f00e200e4218847d0e72081c0bb4029802a180400b83d1004e138c00f813f00e2000c00e80a9000a153c0ba803902ee002c21885f11131009e002801f027e000c00e80a90292009c7ee87310e5e3db401684f9005100b6001802d033e00c609c8188805b000c00e80a90c2a14040c74029828e05da013c01f000a000c00e821f004714a40c7401f800600740028023148a0d3401389f7005225942a781a1003e29e2014c003003a008c01389f7000a29142968a7f21fa1e3437e8f0505da1e14799878b0d6a173400b801507a2412421891170056264486d892503d6050c00587c0804f00142968003003a008c5228a7f21fa1e3437e8f0505da1c1c2e68017220641244b284310071008e0028017002a0f443008023149e292487e878b0d6a009c00384e3123e00444c581c71375009e0028023149e43f43c28fab225627c2011c005027a001400b801507a2180454a85d50046280400384e3002217e2011c023152a121c00280030a5a1e9c4b780d5027224ba011c0050e5a1e3487e8a4f2266410200ac003003a0014000802f001f299c53890fd0f0a3eac1154001800a000c0008071003a29fc823872f0f1e432454a400180020054001801d14f100062e78015086e17bc001801d0152149c00290fd03ee1ed43c58785148a12dc25d87331e6629ec34d85ff09b20a04189800b0006007405487b713ee008c0008925033e18cc4e04001802e000c30d8001009a003a011c7b70006007430d877b000206ea00ac015086e17bc2028075046a001200fc61103c9005e001801d0225005682c8004801b3b9c65283631df9000e0028023002a00cc0068005002e007c0018023002a00ac34a87851f5644aa00bc023001a005c00f80950bb2000c00a89f70d5a00144e0905b0f0a3ccc15e829a8047003492b80270046005c002876914ae02544928f230f0a3c2c3af89c0804f009c00b8a83004629940038003001a2814015899f0bb2148431287851f563ccc3388a04804f001c00b800d004e00b400687690009009e0068023002e0014001876914ad008e1f1801f8226005e090801f08c6008c532800d151e4dec3c786690f161ccc3c687430dfa175c00283a9140a005c529888310fe151c290861115561eb43ae87511542120c74f83ad14ea110c02a83c703d217bc34d8c53030a135406081070cdd008e00b8463000a003402e8023148211bc0738a6121821cf40f64023802e118c069800d0a421d3c3c7866900ba039c34f8ff31e5226ca00bc01f08c600141b692ab002e005492b4017802e00340de85210e9e1e343a18fb103061bf41d0834d06d2009c01180331409009e1d08026802f1504006852114b2299400a8017019a175452d401793e6003400b878d0e8600a47d84017802e296a014c18307420d3400685210dfa0da4011802781ce311a011c34d0a82148430893a90e8a0234124401f800a0034290862f0a7e151c00f836d069a0e849558c4704721bf43a1874500520da47d887fb011606e49e5401f801a14fc23180050a42008c52c8851109a0164520802714aa3e0412d85f50f3e1e6c3cc859f0bb2012c00f80c50e861afc8f489bd02220b2c50840278c5e151c090846b05aa02ec06f40238c5e001400685d7213e1e1478580230242009c74f8ad102da0142013c9bb057e27c2011c005001a427c3c28f0b0a7e4b544ed8630801b008c317800c804701c409980c327621e6c3a1802323d20012011c027080a01c425b84c10046057a013c02f006204cc96a87971f1600142318026806300d4018802e806b035c03880c3026617ac9d887990e663f7c1de84b702be453409f87a3000900c6099807101ae10d420285d101ce4b5422187990f2e314c38c87330cce082401a4023805e453409f85410c06039c03880050092148c1a692ab188e312c01181331b4e1e6c383874300821d4c0ef855d02e9008e00a8022801b0054006402d82b22642006c00d0265009e017904701510036061802700ba008c0068005006200b495580f90abe11bc23181c5038636ec077814d01ba0554858817b031a1ce2018c027004601740068031007a118c0e1403d9f4636d2018c05d001a00c40738efa8063070c00180e701d601da013c0a9004600bc0bb81490086)) (q (ReplayFast.packedGroup 4 0x10dc7ee83cb138d0066003800b000a14b450485cd0bd642f478c8019086211f40328fdd15890066003800b000a14b450485cd059617ac78c858308b63f744e0400b803202a4038800b0bd600141a781db0bc5003e0078ed480330074094801b00310076127801d036e00fa00ec1890006015c127800b0242079c0a4823f035205d40d384f30011006e001801a800300040224019800200ea00bc00122dd005600081928023000416b400d80022aaa005c0010265002600480010016064c00684ff02420b52006c0010016064c00381210236419c012807d00f2160c047844c80170004006819308f2001c012800a801b00040c984791c364bb40038005022600345f88ff4801b160c1fd800c801f000416a400b800a160c415800c801300048a140078002082c53b8a8f0186001c545872922b9001e5f980018002030c0008003003a26ac53b40018002000c00e8015003e002400580071ff64d84008892314ce29c44c781fb0d7226fc0e38a6a80170054002801f0002000c00e803300164a5c5338a7122563d9487e400b8012001401980150006007c00080170c36002c007912b01aa1cbc3c790fd14e224bc300849102c60492007c0170006007430d8a6714fe270430084910b9a0c3c0b181251249002e15c80050066007c2968003003a) (ReplayFast.packedGroup 2 0x2a00240018007000a0d5430e800b024a118c0d9801300022b34007400b800e004407f8ed508b60012003c121000b001c0058a7f000a003414389ca800f005c00585eb00120db42e68007000a14b482d8f19217a28243c282cb1e163f2c00c839d08fa))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26164 : (runProg 6 (evenMask 217) (s26164,get4 s26164 0) p26164).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z146 := (m.upC 3 0 [2, 19] (by decide))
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
  have Z182 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z213 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z214 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z218 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z219 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z244 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z290 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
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
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z379 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z505 := (m.upC 10 0 [8, 14, 26] (by decide))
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
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z633 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z634 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z688 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z711 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z731 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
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
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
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
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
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
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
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
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1523 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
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
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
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
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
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
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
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
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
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
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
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
  have Z2740 := (m.upC 52 1 [53, 36] (by decide))
  have Z2741 := (m.upC 52 1 [53, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 48] (by decide))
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
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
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
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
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
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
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
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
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
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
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
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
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
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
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
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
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
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3914 := (m.poolC true [26] [1, 2] 0 1 (by decide))
  have Z4127 := (m.poolC true [21, 25] [2] 0 0 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4138 := (m.poolC true [21, 31] [1] 1 0 (by decide))
  have Z4140 := (m.poolC true [21, 31] [2] 0 1 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4143 := (m.poolC true [21, 37] [2] 0 0 (by decide))
  have Z4146 := (m.poolC true [21, 38] [1] 1 0 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4167 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4175 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4202 := (m.poolC true [22, 31] [1] 1 0 (by decide))
  have Z4204 := (m.poolC true [22, 31] [2] 0 1 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4208 := (m.poolC true [22, 37] [2] 0 1 (by decide))
  have Z4212 := (m.poolC true [22, 38] [2] 0 1 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4223 := (m.poolC true [22, 44] [2] 0 0 (by decide))
  have Z4224 := (m.poolC true [22, 44] [2] 0 1 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4232 := (m.poolC true [22, 49] [2] 0 1 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4240 := (m.poolC true [22, 55] [2] 0 1 (by decide))
  have Z4244 := (m.poolC true [22, 59] [2] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [1] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [2] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [2] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [1] 1 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [2] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 37] [2] 0 1 (by decide))
  have Z4326 := (m.poolC true [26, 38] [1] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [2] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [2] 0 1 (by decide))
  have Z4338 := (m.poolC true [26, 44] [1] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [2] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [1] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [2] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [2] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 59] [2] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4370 := (m.poolC true [28, 31] [1] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [2] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [2] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 37] [2] 0 1 (by decide))
  have Z4378 := (m.poolC true [28, 38] [1] 1 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [2] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
  have Z4394 := (m.poolC true [28, 47] [1] 1 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 37] [1] 1 0 (by decide))
  have Z4424 := (m.poolC true [31, 37] [2] 0 1 (by decide))
  have Z4428 := (m.poolC true [31, 38] [2] 0 1 (by decide))
  have Z4429 := (m.poolC true [31, 41] [1] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [1] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [2] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [2] 0 1 (by decide))
  have Z4436 := (m.poolC true [31, 42] [2] 0 1 (by decide))
  have Z4438 := (m.poolC true [31, 44] [1] 1 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [2] 0 1 (by decide))
  have Z4442 := (m.poolC true [31, 47] [1] 1 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [2] 0 1 (by decide))
  have Z4446 := (m.poolC true [31, 49] [1] 1 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [2] 0 1 (by decide))
  have Z4449 := (m.poolC true [31, 50] [1] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [1] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [2] 0 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [2] 0 1 (by decide))
  have Z4454 := (m.poolC true [31, 55] [1] 1 0 (by decide))
  have Z4455 := (m.poolC true [31, 55] [2] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 55] [2] 0 1 (by decide))
  have Z4458 := (m.poolC true [31, 59] [1] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 59] [2] 0 0 (by decide))
  have Z4460 := (m.poolC true [31, 59] [2] 0 1 (by decide))
  have Z4461 := (m.poolC true [31, 61] [1] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 61] [1] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 61] [2] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 61] [2] 0 1 (by decide))
  have Z4465 := (m.poolC true [31, 62] [1] 0 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [1] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [2] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [2] 0 1 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4491 := (m.poolC true [37, 49] [2] 0 0 (by decide))
  have Z4492 := (m.poolC true [37, 49] [2] 0 1 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4499 := (m.poolC true [37, 55] [2] 0 0 (by decide))
  have Z4500 := (m.poolC true [37, 55] [2] 0 1 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4504 := (m.poolC true [37, 59] [2] 0 1 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4518 := (m.poolC true [38, 42] [1] 1 0 (by decide))
  have Z4526 := (m.poolC true [38, 47] [1] 1 0 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4547 := (m.poolC true [38, 61] [2] 0 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [2] 0 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [2] 0 1 (by decide))
  have Z4579 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [1] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4599 := (m.poolC true [42, 49] [2] 0 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4615 := (m.poolC true [42, 61] [2] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4640 := (m.poolC true [44, 59] [2] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [1] 1 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [2] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 59] [2] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [2] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4719 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z5060 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [22, 25, 49] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [22, 26, 50] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [22, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [22, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 38, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 38, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [37, 38, 49] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [38, 49, 50] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [38, 50, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5895 := (m.poolC false [15] [48, 60] 1 0 (by decide))
  have Z5914 := (m.poolC false [29] [48, 60] 0 1 (by decide))
  have Z5923 := (m.poolC false [33] [48, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5989 := (m.poolC false [5, 29] [48] 0 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6028 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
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
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6213 := (m.poolC false [10, 43] [48] 0 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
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
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6361 := (m.poolC false [17, 29] [48] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6497 := (m.poolC false [27, 30] [48] 0 0 (by decide))
  have Z6501 := (m.poolC false [27, 33] [48] 0 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6509 := (m.poolC false [27, 39] [48] 0 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6513 := (m.poolC false [27, 43] [48] 0 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6521 := (m.poolC false [27, 46] [48] 0 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6537 := (m.poolC false [29, 33] [48] 0 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6541 := (m.poolC false [29, 34] [48] 0 0 (by decide))
  have Z6545 := (m.poolC false [29, 39] [48] 0 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6557 := (m.poolC false [29, 46] [48] 0 0 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6561 := (m.poolC false [29, 51] [48] 0 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6565 := (m.poolC false [29, 63] [48] 0 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6577 := (m.poolC false [30, 39] [48] 0 0 (by decide))
  have Z6581 := (m.poolC false [30, 43] [48] 0 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6649 := (m.poolC false [34, 63] [48] 0 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6669 := (m.poolC false [39, 63] [48] 0 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6671 := (m.poolC false [39, 63] [60] 0 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6685 := (m.poolC false [43, 63] [48] 0 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [6, 18, 30] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [6, 18, 46] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [6, 30, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h15 h32 h47 h64 h77 h78 h91 h96 h102 h110 h112 h114 h124
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u77 := posOk (f:=f) (i:=77) ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mpr h77)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u13 := (R u77 Z599 77)
  have u14 := (R u78 Z652 78)
  have u80 := (R u110 (R u78 (R u77 Z682 77) 78) 110)
  have u74 := (R u110 (R u78 (R u77 Z685 77) 78) 110)
  have u70 := (R u110 (R u78 (R u77 Z687 77) 78) 110)
  have u94 := (R u110 (R u78 (R u77 Z688 77) 78) 110)
  have u79 := (R u15 Z705 15)
  have u46 := (R u110 Z2348 110)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s26164 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),(R (R (R Z4318 u32 32) u91 91) u96 96),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1167,(R (R (R Z5518 u32 32) u96 96) u124 124),Z1167,Z1167⟩,⟨(R u110 Z2179 110),Z6514,(R u110 Z2179 110),(R u110 Z2179 110)⟩,⟨(R u121 Z3037 121),(R Z7462 u80 80),(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R u68 Z172 68),(R (R Z4466 u32 32) u96 96),(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1394,(R (R Z5630 u32 32) u96 96),Z1394,Z1394⟩,⟨(R (R (R Z2478 u46 46) u47 47) u64 64),(R (R (R Z6790 u47 47) u70 70) u80 80),(R (R (R Z2478 u46 46) u47 47) u64 64),(R (R (R Z2478 u46 46) u47 47) u64 64)⟩,⟨Z3380,(R Z7657 u47 47),Z3380,Z3380⟩⟩,⟨⟨(R u4 Z551 4),Z4704,(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R (R Z1764 u102 102) u114 114),Z5779,(R (R Z1764 u102 102) u114 114),(R (R Z1764 u102 102) u114 114)⟩,⟨(R u53 Z2736 53),(R Z7015 u64 64),(R u53 Z2736 53),(R u53 Z2736 53)⟩,⟨Z3680,(R Z7846 u47 47),Z3680,Z3680⟩⟩,⟨⟨(R u4 Z987 4),Z5308,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z2010,(R Z6162 u74 74),Z2010,Z2010⟩,⟨Z2900,(R Z7217 u94 94),Z2900,Z2900⟩,Z3866⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R Z4358 u91 91) u124 124),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z1208 u32 32),(R Z5563 u124 124),(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨Z2233,(R (R Z6565 u64 64) u94 94),Z2233,Z2233⟩,⟨Z3158,(R Z7500 u64 64),Z3158,Z3158⟩⟩,⟨⟨Z281,(R Z4526 u112 112),Z281,Z281⟩,⟨(R Z1473 u13 13),(R (R Z5646 u32 32) u96 96),(R Z1473 u13 13),(R Z1473 u13 13)⟩,⟨Z2634,(R (R Z6873 u64 64) u70 70),Z2634,Z2634⟩,⟨Z3493,(R Z7704 u64 64),Z3493,Z3493⟩⟩,⟨⟨(R u78 (R u77 Z635 77) 78),(R (R Z5117 u32 32) u96 96),(R u78 (R u77 Z635 77) 78),(R u78 (R u77 Z635 77) 78)⟩,⟨Z1818,(R (R (R Z5840 u112 112) u114 114) u124 124),Z1818,Z1818⟩,⟨(R u53 Z2755 53),(R (R Z7068 u74 74) u80 80),(R u53 Z2755 53),(R u53 Z2755 53)⟩,Z3729⟩,⟨⟨(R u53 Z1038 53),(R Z5358 u102 102),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z2033,(R Z6298 u80 80),Z2033,Z2033⟩,⟨(R u57 Z2920 57),(R (R Z7254 u47 47) u94 94),(R u57 Z2920 57),(R u57 Z2920 57)⟩,(R Z3914 u91 91)⟩⟩,⟨⟨⟨Z88,(R Z4394 u112 112),Z88,Z88⟩,⟨(R u57 Z1245 57),(R (R Z5598 u32 32) u96 96),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2267,Z6654,Z2267,Z2267⟩,⟨Z3245,Z7567,Z3245,Z3245⟩⟩,⟨⟨(R u4 Z346 4),(R Z4599 u114 114),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R u15 Z1567 15),(R (R Z5681 u102 102) u114 114),(R u15 Z1567 15),(R u15 Z1567 15)⟩,⟨Z2671,Z6912,Z2671,Z2671⟩,⟨Z3577,(R (R Z7756 u47 47) u94 94),Z3577,Z3577⟩⟩,⟨⟨Z859,Z5144,Z859,Z859⟩,⟨(R u68 Z1859 68),(R Z5974 u70 70),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u53 Z2809 53),(R Z7112 u74 74),(R u53 Z2809 53),(R u53 Z2809 53)⟩,Z3776⟩,⟨⟨Z1090,(R (R (R Z5435 u32 32) u91 91) u96 96),Z1090,Z1090⟩,⟨(R Z2081 u112 112),Z6358,(R Z2081 u112 112),(R Z2081 u112 112)⟩,⟨(R u121 Z2941 121),(R Z7290 u47 47),(R u121 Z2941 121),(R u121 Z2941 121)⟩,Z4175⟩⟩,⟨⟨⟨(R u4 Z155 4),(R (R (R Z4448 u32 32) u96 96) u114 114),(R u4 Z155 4),(R u4 Z155 4)⟩,⟨Z1329,(R (R (R Z5614 u32 32) u96 96) u124 124),Z1329,Z1329⟩,⟨(R u77 Z2339 77),(R Z6719 u70 70),(R u77 Z2339 77),(R u77 Z2339 77)⟩,⟨Z3317,(R Z7617 u64 64),Z3317,Z3317⟩⟩,⟨⟨(R u77 (R u65 Z430 65) 77),(R Z4654 u112 112),(R u77 (R u65 Z430 65) 77),(R u77 (R u65 Z430 65) 77)⟩,⟨(R u65 Z1689 65),Z5715,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R (R Z2714 u114 114) u124 124),Z6976,(R (R Z2714 u114 114) u124 124),(R (R Z2714 u114 114) u124 124)⟩,⟨Z3613,Z7806,Z3613,Z3613⟩⟩,⟨⟨Z941,(R (R Z5237 u32 32) u96 96),Z941,Z941⟩,⟨Z1931,Z6070,Z1931,Z1931⟩,⟨(R u117 Z2847 117),(R (R Z7162 u64 64) u74 74),(R u117 Z2847 117),(R u117 Z2847 117)⟩,Z3827⟩,⟨⟨Z1134,(R Z5486 u91 91),Z1134,Z1134⟩,⟨Z2131,(R Z6453 u94 94),Z2131,Z2131⟩,⟨(R u121 Z2978 121),(R (R Z7433 u64 64) u80 80),(R u121 Z2978 121),(R u121 Z2978 121)⟩,Z4240⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4326 u91 91),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1175,(R (R Z5525 u102 102) u112 112),Z1175,Z1175⟩,⟨(R Z2210 u47 47),(R Z6533 u94 94),(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨(R Z3073 u64 64),(R (R Z7471 u47 47) u80 80),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R u1 Z176 1),(R (R Z4491 u102 102) u114 114),(R u1 Z176 1),(R u1 Z176 1)⟩,⟨(R Z1415 u32 32),(R (R (R Z5634 u32 32) u96 96) u112 112),(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z6801 u70 70),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3413,(R Z7675 u47 47),Z3413,Z3413⟩⟩,⟨⟨(R u4 Z560 4),(R Z4722 u124 124),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1788,(R Z5786 u124 124),Z1788,Z1788⟩,⟨(R u117 Z2741 117),(R Z7026 u64 64),(R u117 Z2741 117),(R u117 Z2741 117)⟩,Z3686⟩,⟨⟨(R u68 Z1002 68),(R (R (R Z5340 u32 32) u96 96) u102 102),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z2018,Z6190,Z2018,Z2018⟩,⟨Z2904,(R Z7226 u64 64),Z2904,Z2904⟩,Z3875⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4368 u91 91),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1218,(R (R Z5574 u114 114) u124 124),Z1218,Z1218⟩,⟨Z2238,Z6581,Z2238,Z2238⟩,⟨(R (R Z3182 u46 46) u64 64),Z7514,(R (R Z3182 u46 46) u64 64),(R (R Z3182 u46 46) u64 64)⟩⟩,⟨⟨Z317,(R Z4542 u124 124),Z317,Z317⟩,⟨Z1505,(R (R (R Z5650 u32 32) u96 96) u124 124),Z1505,Z1505⟩,⟨Z2658,(R Z6884 u74 74),Z2658,Z2658⟩,⟨Z3531,Z7721,Z3531,Z3531⟩⟩,⟨⟨(R u15 Z710 15),(R (R (R Z5121 u32 32) u96 96) u114 114),(R u15 Z710 15),(R u15 Z710 15)⟩,⟨(R u4 Z1828 4),(R Z5855 u114 114),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u53 Z2759 53),(R (R Z7073 u74 74) u80 80),(R u53 Z2759 53),(R u53 Z2759 53)⟩,Z3735⟩,⟨⟨(R u117 Z1056 117),(R Z5376 u114 114),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z2044,(R (R Z6310 u80 80) u94 94),Z2044,Z2044⟩,⟨(R u57 Z2927 57),(R Z7262 u47 47),(R u57 Z2927 57),(R u57 Z2927 57)⟩,(R (R Z4140 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R (R (R Z4424 u32 32) u96 96) u102 102),(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u121 Z1271 121),(R (R (R Z5602 u32 32) u96 96) u114 114),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R Z2292 u124 124),(R Z6670 u64 64),(R Z2292 u124 124),(R Z2292 u124 124)⟩,⟨Z3258,(R Z7577 u64 64),Z3258,Z3258⟩⟩,⟨⟨(R u4 Z353 4),Z4615,(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1571,(R (R Z5691 u102 102) u112 112),Z1571,Z1571⟩,⟨Z2675,(R Z6935 u80 80),Z2675,Z2675⟩,⟨Z3583,(R (R (R Z7767 u47 47) u64 64) u94 94),Z3583,Z3583⟩⟩,⟨⟨Z888,(R Z5174 u112 112),Z888,Z888⟩,⟨(R u68 Z1864 68),(R (R Z5989 u70 70) u94 94),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u53 Z2819 53),(R Z7123 u74 74),(R u53 Z2819 53),(R u53 Z2819 53)⟩,Z3784⟩,⟨⟨Z1103,(R (R (R Z5439 u32 32) u91 91) u96 96),Z1103,Z1103⟩,⟨(R u57 Z2089 57),Z6382,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u121 Z2945 121),(R (R Z7401 u80 80) u94 94),(R u121 Z2945 121),(R u121 Z2945 121)⟩,(R (R Z4204 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u68 Z160 68),(R (R Z4452 u32 32) u96 96),(R u68 Z160 68),(R u68 Z160 68)⟩,⟨(R Z1338 u74 74),(R (R (R Z5618 u32 32) u96 96) u112 112),(R Z1338 u74 74),(R Z1338 u74 74)⟩,⟨(R (R u110 (R Z2395 u102 102) 110) u112 112),(R (R (R Z6733 u70 70) u74 74) u80 80),(R (R u110 (R Z2395 u102 102) 110) u112 112),(R (R u110 (R Z2395 u102 102) 110) u112 112)⟩,⟨Z3337,(R Z7626 u64 64),Z3337,Z3337⟩⟩,⟨⟨(R Z466 u14 14),(R Z4666 u112 112),(R Z466 u14 14),(R Z466 u14 14)⟩,⟨(R u65 Z1703 65),(R Z5744 u124 124),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R (R Z2718 u114 114) u124 124),(R Z6989 u47 47),(R (R Z2718 u114 114) u124 124),(R (R Z2718 u114 114) u124 124)⟩,⟨Z3635,(R Z7817 u64 64),Z3635,Z3635⟩⟩,⟨⟨Z966,(R (R (R Z5241 u32 32) u96 96) u114 114),Z966,Z966⟩,⟨(R Z1948 u46 46),(R Z6100 u64 64),(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R Z2880 u64 64),(R (R (R Z7171 u47 47) u64 64) u74 74),(R Z2880 u64 64),(R Z2880 u64 64)⟩,Z3833⟩,⟨⟨Z1141,(R Z5501 u91 91),Z1141,Z1141⟩,⟨Z2145,Z6486,Z2145,Z2145⟩,⟨Z2999,(R (R Z7441 u47 47) u80 80),Z2999,Z2999⟩,(R (R Z4263 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4338 u91 91),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1179,Z5538,Z1179,Z1179⟩,⟨Z2216,(R Z6545 u94 94),Z2216,Z2216⟩,⟨(R u57 (R u53 Z3110 53) 57),(R Z7477 u80 80),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R u65 Z213 65),(R Z4499 u102 102),(R u65 Z213 65),(R u65 Z213 65)⟩,⟨(R (R Z1444 u91 91) u124 124),(R (R (R Z5638 u32 32) u96 96) u114 114),(R (R Z1444 u91 91) u124 124),(R (R Z1444 u91 91) u124 124)⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z6824 u70 70),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3420,(R Z7685 u47 47),Z3420,Z3420⟩⟩,⟨⟨(R u4 Z566 4),(R (R Z5075 u32 32) u96 96),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1802,(R (R Z5820 u112 112) u124 124),Z1802,Z1802⟩,⟨(R u117 Z2747 117),(R (R Z7035 u47 47) u64 64),(R u117 Z2747 117),(R u117 Z2747 117)⟩,Z3712⟩,⟨⟨(R u68 Z1010 68),(R (R Z5344 u32 32) u96 96),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z2024,Z6210,Z2024,Z2024⟩,⟨Z2908,(R Z7237 u64 64),Z2908,Z2908⟩,Z3879⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4374 u102 102),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z1230 u96 96),(R (R (R Z5590 u32 32) u96 96) u102 102),(R Z1230 u96 96),(R Z1230 u96 96)⟩,⟨Z2242,(R Z6618 u47 47),Z2242,Z2242⟩,⟨(R (R Z3232 u47 47) u64 64),(R Z7521 u64 64),(R (R Z3232 u47 47) u64 64),(R (R Z3232 u47 47) u64 64)⟩⟩,⟨⟨(R Z332 u79 79),(R Z4566 u114 114),(R Z332 u79 79),(R Z332 u79 79)⟩,⟨(R (R Z1521 u14 14) u32 32),(R Z5659 u102 102),(R (R Z1521 u14 14) u32 32),(R (R Z1521 u14 14) u32 32)⟩,⟨Z2662,(R Z6899 u74 74),Z2662,Z2662⟩,⟨Z3548,(R Z7726 u64 64),Z3548,Z3548⟩⟩,⟨⟨(R (R u15 (R Z731 u13 13) 15) u47 47),(R (R Z5125 u32 32) u96 96),(R (R u15 (R Z731 u13 13) 15) u47 47),(R (R u15 (R Z731 u13 13) 15) u47 47)⟩,⟨(R u4 Z1836 4),(R Z5866 u124 124),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u53 Z2763 53),(R (R (R Z7081 u64 64) u74 74) u80 80),(R u53 Z2763 53),(R u53 Z2763 53)⟩,Z3741⟩,⟨⟨(R u117 Z1065 117),(R (R (R Z5418 u32 32) u91 91) u96 96),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z2053,(R Z6326 u80 80),Z2053,Z2053⟩,⟨(R u121 Z2932 121),(R Z7275 u47 47),(R u121 Z2932 121),(R u121 Z2932 121)⟩,Z4150⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R (R Z4431 u32 32) u96 96),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1291,(R (R Z5606 u32 32) u96 96),Z1291,Z1291⟩,⟨(R (R Z2316 u46 46) u47 47),Z6682,(R (R Z2316 u46 46) u47 47),(R (R Z2316 u46 46) u47 47)⟩,⟨Z3263,Z7586,Z3263,Z3263⟩⟩,⟨⟨Z387,(R Z4628 u114 114),Z387,Z387⟩,⟨(R (R (R Z1600 u79 79) u91 91) u96 96),(R Z5698 u102 102),(R (R (R Z1600 u79 79) u91 91) u96 96),(R (R (R Z1600 u79 79) u91 91) u96 96)⟩,⟨Z2680,(R Z6944 u80 80),Z2680,Z2680⟩,⟨Z3591,(R Z7788 u47 47),Z3591,Z3591⟩⟩,⟨⟨Z911,(R Z5202 u114 114),Z911,Z911⟩,⟨(R u53 Z1885 53),(R Z6006 u70 70),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u117 Z2833 117),(R (R Z7135 u74 74) u94 94),(R u117 Z2833 117),(R u117 Z2833 117)⟩,Z3794⟩,⟨⟨(R Z1125 u70 70),(R (R (R Z5451 u91 91) u102 102) u124 124),(R Z1125 u70 70),(R Z1125 u70 70)⟩,⟨(R u121 Z2112 121),(R Z6409 u94 94),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u57 Z2949 57),(R Z7421 u80 80),(R u57 Z2949 57),(R u57 Z2949 57)⟩,Z4214⟩⟩,⟨⟨⟨(R u68 Z164 68),(R (R (R Z4458 u32 32) u96 96) u124 124),(R u68 Z164 68),(R u68 Z164 68)⟩,⟨Z1344,(R (R (R Z5622 u32 32) u96 96) u124 124),Z1344,Z1344⟩,⟨Z2444,(R (R (R Z6747 u64 64) u70 70) u74 74),Z2444,Z2444⟩,⟨Z3353,(R Z7640 u47 47),Z3353,Z3353⟩⟩,⟨⟨Z517,(R Z4680 u114 114),Z517,Z517⟩,⟨Z1729,Z5759,Z1729,Z1729⟩,⟨(R u53 Z2725 53),(R (R Z6998 u47 47) u94 94),(R u53 Z2725 53),(R u53 Z2725 53)⟩,⟨Z3644,(R Z7826 u64 64),Z3644,Z3644⟩⟩,⟨⟨Z970,(R (R Z5245 u32 32) u96 96),Z970,Z970⟩,⟨Z1984,(R Z6118 u74 74),Z1984,Z1984⟩,⟨Z2890,(R Z7191 u80 80),Z2890,Z2890⟩,Z3840⟩,⟨⟨Z1157,(R (R Z5510 u32 32) u96 96),Z1157,Z1157⟩,⟨(R Z2159 u46 46),(R Z6494 u94 94),(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨(R u57 Z3003 57),(R (R Z7448 u80 80) u94 94),(R u57 Z3003 57),(R u57 Z3003 57)⟩,Z4274⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4346 u91 91) u114 114),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1186,(R Z5556 u124 124),Z1186,Z1186⟩,⟨Z2225,(R (R Z6557 u47 47) u94 94),Z2225,Z2225⟩,⟨(R u121 (R u117 Z3136 117) 121),(R (R Z7486 u47 47) u80 80),(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨Z244,(R Z4506 u102 102),Z244,Z244⟩,⟨Z1469,(R (R (R Z5642 u32 32) u96 96) u114 114),Z1469,Z1469⟩,⟨Z2582,(R (R Z6838 u64 64) u70 70),Z2582,Z2582⟩,⟨Z3470,(R Z7691 u94 94),Z3470,Z3470⟩⟩,⟨⟨(R u78 (R u77 Z631 77) 78),(R (R (R Z5089 u32 32) u91 91) u96 96),(R u78 (R u77 Z631 77) 78),(R u78 (R u77 Z631 77) 78)⟩,⟨Z1813,Z5830,Z1813,Z1813⟩,⟨(R u117 Z2751 117),(R Z7048 u74 74),(R u117 Z2751 117),(R u117 Z2751 117)⟩,Z3719⟩,⟨⟨(R u68 Z1016 68),(R (R Z5348 u32 32) u96 96),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z2028,(R Z6224 u47 47),Z2028,Z2028⟩,⟨(R u57 Z2914 57),Z7246,(R u57 Z2914 57),(R u57 Z2914 57)⟩,Z3883⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z4384,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R Z1234 u96 96),(R (R (R Z5594 u32 32) u96 96) u102 102),(R Z1234 u96 96),(R Z1234 u96 96)⟩,⟨Z2254,Z6634,Z2254,Z2254⟩,⟨(R Z3237 u47 47),(R Z7551 u64 64),(R Z3237 u47 47),(R Z3237 u47 47)⟩⟩,⟨⟨(R u4 Z339 4),Z4588,(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1553,(R (R Z5665 u102 102) u112 112),Z1553,Z1553⟩,⟨Z2667,Z6906,Z2667,Z2667⟩,⟨Z3570,(R (R Z7738 u47 47) u94 94),Z3570,Z3570⟩⟩,⟨⟨(R u65 Z840 65),(R (R Z5131 u102 102) u112 112),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u68 Z1851 68),Z5923,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R (R Z2805 u102 102) u114 114),(R (R Z7094 u64 64) u74 74),(R (R Z2805 u102 102) u114 114),(R (R Z2805 u102 102) u114 114)⟩,Z3760⟩,⟨⟨Z1079,(R (R (R (R Z5431 u32 32) u91 91) u96 96) u102 102),Z1079,Z1079⟩,⟨(R (R Z2077 u102 102) u112 112),(R (R Z6346 u64 64) u80 80),(R (R Z2077 u102 102) u112 112),(R (R Z2077 u102 102) u112 112)⟩,⟨(R u121 Z2936 121),(R Z7282 u64 64),(R u121 Z2936 121),(R u121 Z2936 121)⟩,(R Z4166 u114 114)⟩⟩,⟨⟨⟨(R u4 Z146 4),(R (R Z4440 u32 32) u96 96),(R u4 Z146 4),(R u4 Z146 4)⟩,⟨Z1305,(R (R (R Z5610 u32 32) u96 96) u112 112),Z1305,Z1305⟩,⟨(R u110 Z2322 110),(R Z6710 u64 64),(R u110 Z2322 110),(R u110 Z2322 110)⟩,⟨(R (R (R Z3313 u96 96) u112 112) u124 124),(R (R Z7596 u64 64) u94 94),(R (R (R Z3313 u96 96) u112 112) u124 124),(R (R (R Z3313 u96 96) u112 112) u124 124)⟩⟩,⟨⟨(R Z410 u13 13),Z4642,(R Z410 u13 13),(R Z410 u13 13)⟩,⟨(R (R (R Z1604 u79 79) u91 91) u96 96),(R Z5704 u102 102),(R (R (R Z1604 u79 79) u91 91) u96 96),(R (R (R Z1604 u79 79) u91 91) u96 96)⟩,⟨Z2689,Z6962,Z2689,Z2689⟩,⟨Z3596,Z7801,Z3596,Z3596⟩⟩,⟨⟨(R Z916 u114 114),(R (R Z5219 u91 91) u124 124),(R Z916 u114 114),(R Z916 u114 114)⟩,⟨(R u117 Z1914 117),(R (R Z6026 u64 64) u70 70),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u117 Z2843 117),(R (R Z7151 u64 64) u74 74),(R u117 Z2843 117),(R u117 Z2843 117)⟩,Z3806⟩,⟨⟨Z1129,(R Z5471 u91 91),Z1129,Z1129⟩,⟨(R u121 Z2121 121),Z6426,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u57 Z2953 57),(R Z7426 u80 80),(R u57 Z2953 57),(R u57 Z2953 57)⟩,(R Z4228 u112 112)⟩⟩,⟨⟨⟨(R u68 Z168 68),(R (R Z4462 u32 32) u96 96),(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1358,(R (R (R Z5626 u32 32) u96 96) u114 114),Z1358,Z1358⟩,⟨(R (R Z2451 u79 79) u112 112),(R (R Z6781 u70 70) u80 80),(R (R Z2451 u79 79) u112 112),(R (R Z2451 u79 79) u112 112)⟩,⟨Z3373,(R Z7647 u94 94),Z3373,Z3373⟩⟩,⟨⟨(R (R Z544 u79 79) u91 91),(R Z4688 u114 114),(R (R Z544 u79 79) u91 91),(R (R Z544 u79 79) u91 91)⟩,⟨Z1738,(R Z5772 u112 112),Z1738,Z1738⟩,⟨(R u53 Z2729 53),Z7004,(R u53 Z2729 53),(R u53 Z2729 53)⟩,⟨Z3672,Z7835,Z3672,Z3672⟩⟩,⟨⟨(R u4 Z980 4),Z5290,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z2004,(R Z6138 u74 74),Z2004,Z2004⟩,⟨Z2896,(R Z7200 u80 80),Z2896,Z2896⟩,Z3860⟩,⟨⟨Z1163,(R (R (R Z5514 u32 32) u96 96) u112 112),Z1163,Z1163⟩,⟨Z2164,Z6506,Z2164,Z2164⟩,⟨(R u57 Z3013 57),(R Z7455 u80 80),(R u57 Z3013 57),(R u57 Z3013 57)⟩,(R Z4291 u114 114)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R (R Z4320 u32 32) u91 91) u96 96),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1169,(R (R Z5519 u32 32) u96 96),Z1169,Z1169⟩,⟨(R Z2186 u74 74),(R Z6521 u47 47),(R Z2186 u74 74),(R Z2186 u74 74)⟩,⟨(R u121 Z3039 121),(R (R Z7465 u47 47) u80 80),(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R u68 Z173 68),(R (R Z4467 u32 32) u96 96),(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1398,(R (R Z5631 u32 32) u96 96),Z1398,Z1398⟩,⟨(R (R Z2480 u46 46) u64 64),(R (R Z6791 u70 70) u80 80),(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,⟨Z3382,(R Z7659 u64 64),Z3382,Z3382⟩⟩,⟨⟨(R u4 Z554 4),Z4714,(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1765,(R Z5780 u124 124),Z1765,Z1765⟩,⟨(R u117 Z2737 117),(R Z7021 u64 64),(R u117 Z2737 117),(R u117 Z2737 117)⟩,⟨Z3682,(R (R Z7847 u47 47) u64 64),Z3682,Z3682⟩⟩,⟨⟨(R u4 Z989 4),(R (R (R Z5314 u32 32) u91 91) u96 96),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z2012,(R (R Z6166 u64 64) u74 74),Z2012,Z2012⟩,⟨Z2901,Z7218,Z2901,Z2901⟩,Z3868⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R Z4359 u91 91) u124 124),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1209,Z5564,Z1209,Z1209⟩,⟨Z2234,(R (R Z6566 u64 64) u94 94),Z2234,Z2234⟩,⟨(R (R Z3179 u46 46) u64 64),Z7507,(R (R Z3179 u46 46) u64 64),(R (R Z3179 u46 46) u64 64)⟩⟩,⟨⟨(R u15 Z290 15),Z4536,(R u15 Z290 15),(R u15 Z290 15)⟩,⟨(R u77 Z1485 77),(R (R (R Z5647 u32 32) u96 96) u124 124),(R u77 Z1485 77),(R u77 Z1485 77)⟩,⟨Z2635,(R (R Z6877 u64 64) u70 70),Z2635,Z2635⟩,⟨Z3495,(R Z7715 u47 47),Z3495,Z3495⟩⟩,⟨⟨(R u77 Z644 77),(R (R Z5118 u32 32) u96 96),(R u77 Z644 77),(R u77 Z644 77)⟩,⟨(R u4 Z1822 4),(R (R Z5844 u112 112) u124 124),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u53 Z2756 53),(R (R Z7070 u74 74) u80 80),(R u53 Z2756 53),(R u53 Z2756 53)⟩,Z3730⟩,⟨⟨(R u53 Z1041 53),(R (R Z5360 u102 102) u124 124),(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨Z2034,(R Z6302 u80 80),Z2034,Z2034⟩,⟨(R u57 Z2921 57),(R (R Z7256 u64 64) u94 94),(R u57 Z2921 57),(R u57 Z2921 57)⟩,Z4127⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R Z4398 u114 114),(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u57 Z1248 57),(R (R Z5599 u32 32) u96 96),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R (R Z2289 u112 112) u124 124),(R Z6662 u47 47),(R (R Z2289 u112 112) u124 124),(R (R Z2289 u112 112) u124 124)⟩,⟨Z3246,(R Z7568 u94 94),Z3246,Z3246⟩⟩,⟨⟨(R u4 Z347 4),(R Z4600 u114 114),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1568,(R Z5685 u102 102),Z1568,Z1568⟩,⟨Z2672,(R Z6914 u47 47),Z2672,Z2672⟩,⟨Z3578,(R (R Z7758 u64 64) u94 94),Z3578,Z3578⟩⟩,⟨⟨Z864,Z5153,Z864,Z864⟩,⟨(R u68 Z1860 68),(R Z5978 u70 70),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u53 Z2810 53),(R Z7116 u74 74),(R u53 Z2810 53),(R u53 Z2810 53)⟩,Z3778⟩,⟨⟨Z1093,(R (R (R (R Z5436 u32 32) u91 91) u96 96) u112 112),Z1093,Z1093⟩,⟨(R (R Z2082 u102 102) u112 112),(R Z6361 u94 94),(R (R Z2082 u102 102) u112 112),(R (R Z2082 u102 102) u112 112)⟩,⟨(R u121 Z2942 121),(R (R Z7291 u47 47) u64 64),(R u121 Z2942 121),(R u121 Z2942 121)⟩,Z4182⟩⟩,⟨⟨⟨(R u4 Z156 4),(R (R Z4449 u32 32) u96 96),(R u4 Z156 4),(R u4 Z156 4)⟩,⟨(R (R Z1335 u74 74) u94 94),(R (R Z5615 u32 32) u96 96),(R (R Z1335 u74 74) u94 94),(R (R Z1335 u74 74) u94 94)⟩,⟨(R u110 (R u78 Z2381 78) 110),(R Z6725 u70 70),(R u110 (R u78 Z2381 78) 110),(R u110 (R u78 Z2381 78) 110)⟩,⟨Z3321,(R Z7620 u47 47),Z3321,Z3321⟩⟩,⟨⟨(R u77 (R u65 Z431 65) 77),(R Z4656 u112 112),(R u77 (R u65 Z431 65) 77),(R u77 (R u65 Z431 65) 77)⟩,⟨(R u65 Z1692 65),Z5730,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R Z2715 u114 114),(R Z6979 u47 47),(R Z2715 u114 114),(R Z2715 u114 114)⟩,⟨Z3620,(R Z7807 u64 64),Z3620,Z3620⟩⟩,⟨⟨Z942,(R (R Z5238 u32 32) u96 96),Z942,Z942⟩,⟨Z1937,Z6078,Z1937,Z1937⟩,⟨(R u117 Z2848 117),(R (R Z7164 u47 47) u74 74),(R u117 Z2848 117),(R u117 Z2848 117)⟩,Z3828⟩,⟨⟨Z1135,(R (R Z5492 u91 91) u112 112),Z1135,Z1135⟩,⟨Z2136,(R Z6454 u94 94),Z2136,Z2136⟩,⟨(R u121 Z2979 121),(R (R Z7434 u80 80) u94 94),(R u121 Z2979 121),(R u121 Z2979 121)⟩,(R Z4244 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4332 u91 91),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z1176,(R Z5528 u102 102),Z1176,Z1176⟩,⟨(R Z2212 u47 47),(R Z6537 u94 94),(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨(R Z3074 u64 64),(R Z7472 u80 80),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨(R u1 Z181 1),(R (R Z4492 u102 102) u114 114),(R u1 Z181 1),(R u1 Z181 1)⟩,⟨(R Z1420 u32 32),(R (R (R (R Z5635 u32 32) u96 96) u112 112) u124 124),(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨(R u57 (R u53 Z2524 53) 57),(R (R Z6805 u64 64) u70 70),(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,⟨Z3415,(R Z7677 u64 64),Z3415,Z3415⟩⟩,⟨⟨(R u4 Z561 4),(R Z4724 u124 124),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1789,Z5794,Z1789,Z1789⟩,⟨(R u117 Z2742 117),(R Z7028 u47 47),(R u117 Z2742 117),(R u117 Z2742 117)⟩,Z3691⟩,⟨⟨(R u68 Z1004 68),(R (R Z5341 u32 32) u96 96),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z2021,(R Z6193 u94 94),Z2021,Z2021⟩,⟨Z2905,(R Z7228 u94 94),Z2905,Z2905⟩,Z3876⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4370 u32 32) u96 96),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1221,(R (R (R Z5587 u32 32) u96 96) u102 102),Z1221,Z1221⟩,⟨Z2239,Z6602,Z2239,Z2239⟩,⟨(R Z3183 u46 46),Z7516,(R Z3183 u46 46),(R Z3183 u46 46)⟩⟩,⟨⟨(R Z328 u79 79),Z4546,(R Z328 u79 79),(R Z328 u79 79)⟩,⟨Z1507,(R (R (R Z5651 u32 32) u96 96) u124 124),Z1507,Z1507⟩,⟨Z2659,(R (R Z6891 u74 74) u94 94),Z2659,Z2659⟩,⟨Z3540,(R Z7722 u64 64),Z3540,Z3540⟩⟩,⟨⟨(R u15 Z711 15),(R (R Z5122 u32 32) u96 96),(R u15 Z711 15),(R u15 Z711 15)⟩,⟨(R u4 Z1831 4),(R (R Z5857 u114 114) u124 124),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u53 Z2760 53),(R (R Z7077 u74 74) u80 80),(R u53 Z2760 53),(R u53 Z2760 53)⟩,Z3737⟩,⟨⟨(R u117 Z1058 117),(R Z5383 u112 112),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z2045,(R Z6314 u80 80),Z2045,Z2045⟩,⟨(R u57 Z2928 57),(R Z7264 u64 64),(R u57 Z2928 57),(R u57 Z2928 57)⟩,(R Z4142 u102 102)⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R (R Z4428 u32 32) u96 96),(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u121 Z1279 121),(R (R Z5603 u32 32) u96 96),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R (R Z2293 u112 112) u124 124),(R Z6671 u64 64),(R (R Z2293 u112 112) u124 124),(R (R Z2293 u112 112) u124 124)⟩,⟨Z3259,(R Z7578 u94 94),Z3259,Z3259⟩⟩,⟨⟨(R u68 Z366 68),Z4616,(R u68 Z366 68),(R u68 Z366 68)⟩,⟨(R u15 Z1572 15),(R (R Z5693 u102 102) u114 114),(R u15 Z1572 15),(R u15 Z1572 15)⟩,⟨Z2677,(R Z6940 u80 80),Z2677,Z2677⟩,⟨Z3585,(R (R Z7768 u64 64) u94 94),Z3585,Z3585⟩⟩,⟨⟨Z892,Z5183,Z892,Z892⟩,⟨Z1871,(R (R Z5990 u70 70) u94 94),Z1871,Z1871⟩,⟨(R u53 Z2820 53),(R Z7126 u74 74),(R u53 Z2820 53),(R u53 Z2820 53)⟩,Z3787⟩,⟨⟨Z1115,(R (R (R (R Z5440 u32 32) u91 91) u96 96) u124 124),Z1115,Z1115⟩,⟨(R u57 Z2093 57),Z6394,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨Z2946,(R (R Z7408 u47 47) u80 80),Z2946,Z2946⟩,(R Z4206 u102 102)⟩⟩,⟨⟨⟨(R u68 Z161 68),(R (R Z4454 u32 32) u96 96),(R u68 Z161 68),(R u68 Z161 68)⟩,⟨(R (R Z1339 u74 74) u94 94),(R (R (R Z5619 u32 32) u96 96) u114 114),(R (R Z1339 u74 74) u94 94),(R (R Z1339 u74 74) u94 94)⟩,⟨Z2438,(R (R Z6736 u70 70) u74 74),Z2438,Z2438⟩,⟨Z3341,(R (R Z7631 u47 47) u64 64),Z3341,Z3341⟩⟩,⟨⟨Z493,(R Z4668 u112 112),Z493,Z493⟩,⟨Z1706,Z5745,Z1706,Z1706⟩,⟨(R u53 Z2721 53),Z6990,(R u53 Z2721 53),(R u53 Z2721 53)⟩,⟨Z3637,Z7821,Z3637,Z3637⟩⟩,⟨⟨(R Z967 u91 91),(R (R Z5242 u32 32) u96 96),(R Z967 u91 91),(R Z967 u91 91)⟩,⟨(R Z1949 u46 46),(R Z6102 u74 74),(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R Z2881 u64 64),(R (R Z7172 u64 64) u74 74),(R Z2881 u64 64),(R Z2881 u64 64)⟩,Z3835⟩,⟨⟨Z1146,(R Z5504 u91 91),Z1146,Z1146⟩,⟨Z2151,(R Z6490 u64 64),Z2151,Z2151⟩,⟨(R u57 Z3000 57),(R Z7442 u80 80),(R u57 Z3000 57),(R u57 Z3000 57)⟩,(R (R Z4264 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4340 u91 91),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1180,(R Z5539 u124 124),Z1180,Z1180⟩,⟨Z2220,(R Z6546 u94 94),Z2220,Z2220⟩,⟨(R u57 (R u53 Z3116 53) 57),(R (R Z7478 u64 64) u80 80),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R u65 Z214 65),(R Z4500 u102 102),(R u65 Z214 65),(R u65 Z214 65)⟩,⟨(R (R (R Z1445 u91 91) u96 96) u124 124),(R (R (R Z5639 u32 32) u96 96) u114 114),(R (R (R Z1445 u91 91) u96 96) u124 124),(R (R (R Z1445 u91 91) u96 96) u124 124)⟩,⟨(R u121 (R u117 Z2551 117) 121),(R (R Z6826 u47 47) u70 70),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3422,(R (R Z7686 u47 47) u64 64),Z3422,Z3422⟩⟩,⟨⟨(R u68 Z580 68),(R Z5076 u102 102),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1803,(R Z5821 u112 112),Z1803,Z1803⟩,⟨(R u117 Z2748 117),(R Z7036 u64 64),(R u117 Z2748 117),(R u117 Z2748 117)⟩,Z3713⟩,⟨⟨(R u68 Z1012 68),(R (R (R Z5345 u32 32) u96 96) u112 112),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z2025,Z6213,Z2025,Z2025⟩,⟨Z2909,(R Z7238 u94 94),Z2909,Z2909⟩,Z3880⟩⟩,⟨⟨⟨Z35,(R Z4376 u102 102),Z35,Z35⟩,⟨Z1231,(R (R (R (R Z5591 u32 32) u96 96) u102 102) u112 112),Z1231,Z1231⟩,⟨Z2243,Z6622,Z2243,Z2243⟩,⟨(R Z3233 u64 64),(R Z7525 u94 94),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R Z333 u79 79),(R Z4567 u114 114),(R Z333 u79 79),(R Z333 u79 79)⟩,⟨(R (R Z1523 u14 14) u32 32),(R (R Z5660 u102 102) u124 124),(R (R Z1523 u14 14) u32 32),(R (R Z1523 u14 14) u32 32)⟩,⟨Z2663,(R (R Z6900 u64 64) u74 74),Z2663,Z2663⟩,⟨Z3550,(R Z7730 u47 47),Z3550,Z3550⟩⟩,⟨⟨(R u15 Z767 15),(R (R Z5126 u32 32) u96 96),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u4 Z1837 4),(R Z5872 u124 124),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u117 Z2781 117),(R Z7084 u74 74),(R u117 Z2781 117),(R u117 Z2781 117)⟩,Z3756⟩,⟨⟨(R u117 Z1067 117),(R Z5420 u91 91),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z2055,(R Z6330 u80 80),Z2055,Z2055⟩,⟨(R u121 Z2933 121),(R Z7277 u64 64),(R u121 Z2933 121),(R u121 Z2933 121)⟩,Z4154⟩⟩,⟨⟨⟨(R u4 Z143 4),(R (R Z4432 u32 32) u96 96),(R u4 Z143 4),(R u4 Z143 4)⟩,⟨Z1299,(R (R Z5607 u32 32) u96 96),Z1299,Z1299⟩,⟨(R (R (R Z2318 u13 13) u46 46) u47 47),(R Z6685 u64 64),(R (R (R Z2318 u13 13) u46 46) u47 47),(R (R (R Z2318 u13 13) u46 46) u47 47)⟩,⟨Z3292,(R Z7587 u64 64),Z3292,Z3292⟩⟩,⟨⟨(R u1 Z389 1),Z4632,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R (R Z1601 u91 91) u96 96),(R (R Z5699 u102 102) u124 124),(R (R Z1601 u91 91) u96 96),(R (R Z1601 u91 91) u96 96)⟩,⟨Z2681,(R (R Z6945 u64 64) u80 80),Z2681,Z2681⟩,⟨Z3593,(R Z7790 u64 64),Z3593,Z3593⟩⟩,⟨⟨(R Z913 u114 114),(R (R (R Z5209 u32 32) u91 91) u96 96),(R Z913 u114 114),(R Z913 u114 114)⟩,⟨(R u117 Z1909 117),(R Z6010 u70 70),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u117 Z2834 117),(R (R (R Z7136 u64 64) u74 74) u94 94),(R u117 Z2834 117),(R u117 Z2834 117)⟩,Z3799⟩,⟨⟨(R (R Z1126 u70 70) u94 94),(R Z5454 u91 91),(R (R Z1126 u70 70) u94 94),(R (R Z1126 u70 70) u94 94)⟩,⟨(R u121 Z2115 121),(R Z6410 u94 94),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u57 Z2950 57),(R (R Z7422 u64 64) u80 80),(R u57 Z2950 57),(R u57 Z2950 57)⟩,Z4220⟩⟩,⟨⟨⟨(R u68 Z165 68),(R (R (R Z4459 u32 32) u96 96) u124 124),(R u68 Z165 68),(R u68 Z165 68)⟩,⟨Z1346,(R (R Z5623 u32 32) u96 96),Z1346,Z1346⟩,⟨(R Z2448 u112 112),(R Z6755 u70 70),(R Z2448 u112 112),(R Z2448 u112 112)⟩,⟨Z3355,Z7641,Z3355,Z3355⟩⟩,⟨⟨(R (R Z540 u79 79) u91 91),(R (R Z4682 u114 114) u124 124),(R (R Z540 u79 79) u91 91),(R (R Z540 u79 79) u91 91)⟩,⟨Z1734,Z5764,Z1734,Z1734⟩,⟨(R u53 Z2726 53),(R Z6999 u94 94),(R u53 Z2726 53),(R u53 Z2726 53)⟩,⟨Z3649,(R (R Z7831 u47 47) u64 64),Z3649,Z3649⟩⟩,⟨⟨(R u4 Z973 4),(R (R Z5246 u32 32) u96 96),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R Z1998 u47 47),(R Z6126 u74 74),(R Z1998 u47 47),(R Z1998 u47 47)⟩,⟨Z2891,(R Z7193 u80 80),Z2891,Z2891⟩,Z3854⟩,⟨⟨Z1158,(R (R Z5511 u32 32) u96 96),Z1158,Z1158⟩,⟨(R Z2161 u46 46),Z6497,(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R u57 Z3010 57),(R (R (R Z7450 u47 47) u80 80) u94 94),(R u57 Z3010 57),(R u57 Z3010 57)⟩,Z4282⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4348 u91 91) u114 114),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z1203 u32 32),Z5557,(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨Z2226,(R (R Z6558 u47 47) u94 94),Z2226,Z2226⟩,⟨(R u121 (R u117 Z3142 117) 121),(R (R (R Z7487 u47 47) u64 64) u80 80),(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨(R Z249 u14 14),(R Z4508 u102 102),(R Z249 u14 14),(R Z249 u14 14)⟩,⟨(R Z1470 u13 13),(R (R Z5643 u32 32) u96 96),(R Z1470 u13 13),(R Z1470 u13 13)⟩,⟨Z2585,(R (R Z6843 u70 70) u94 94),Z2585,Z2585⟩,⟨Z3471,(R (R Z7694 u47 47) u94 94),Z3471,Z3471⟩⟩,⟨⟨(R u78 (R u77 Z632 77) 78),(R (R Z5102 u32 32) u96 96),(R u78 (R u77 Z632 77) 78),(R u78 (R u77 Z632 77) 78)⟩,⟨Z1814,(R Z5835 u124 124),Z1814,Z1814⟩,⟨(R u117 Z2752 117),(R (R Z7050 u47 47) u74 74),(R u117 Z2752 117),(R u117 Z2752 117)⟩,Z3722⟩,⟨⟨Z1023,(R (R (R Z5349 u32 32) u96 96) u124 124),Z1023,Z1023⟩,⟨Z2029,Z6226,Z2029,Z2029⟩,⟨(R u57 Z2916 57),(R Z7247 u64 64),(R u57 Z2916 57),(R u57 Z2916 57)⟩,Z3884⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z4386,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨Z1235,(R (R (R (R Z5595 u32 32) u96 96) u102 102) u124 124),Z1235,Z1235⟩,⟨Z2256,(R Z6642 u47 47),Z2256,Z2256⟩,⟨Z3242,(R Z7556 u64 64),Z3242,Z3242⟩⟩,⟨⟨(R u4 Z340 4),Z4592,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1564,(R Z5676 u102 102),Z1564,Z1564⟩,⟨Z2668,Z6908,Z2668,Z2668⟩,⟨Z3572,(R (R Z7740 u64 64) u94 94),Z3572,Z3572⟩⟩,⟨⟨(R u65 Z845 65),(R Z5134 u102 102),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u68 Z1853 68),(R Z5954 u70 70),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨Z2806,(R Z7105 u74 74),Z2806,Z2806⟩,Z3762⟩,⟨⟨Z1081,(R (R (R Z5432 u32 32) u91 91) u96 96),Z1081,Z1081⟩,⟨(R (R Z2078 u102 102) u112 112),(R (R Z6348 u64 64) u80 80),(R (R Z2078 u102 102) u112 112),(R (R Z2078 u102 102) u112 112)⟩,⟨(R u121 Z2937 121),(R Z7284 u47 47),(R u121 Z2937 121),(R u121 Z2937 121)⟩,(R Z4167 u114 114)⟩⟩,⟨⟨⟨(R u4 Z152 4),(R (R (R Z4442 u32 32) u96 96) u112 112),(R u4 Z152 4),(R u4 Z152 4)⟩,⟨Z1310,(R (R (R Z5611 u32 32) u96 96) u114 114),Z1310,Z1310⟩,⟨(R u110 (R u77 Z2325 77) 110),(R Z6712 u64 64),(R u110 (R u77 Z2325 77) 110),(R u110 (R u77 Z2325 77) 110)⟩,⟨(R (R Z3314 u96 96) u112 112),(R Z7602 u47 47),(R (R Z3314 u96 96) u112 112),(R (R Z3314 u96 96) u112 112)⟩⟩,⟨⟨(R u77 (R u65 Z424 65) 77),Z4644,(R u77 (R u65 Z424 65) 77),(R u77 (R u65 Z424 65) 77)⟩,⟨(R (R Z1605 u79 79) u91 91),(R (R Z5705 u102 102) u124 124),(R (R Z1605 u79 79) u91 91),(R (R Z1605 u79 79) u91 91)⟩,⟨Z2690,(R Z6968 u47 47),Z2690,Z2690⟩,⟨Z3601,(R Z7802 u64 64),Z3601,Z3601⟩⟩,⟨⟨Z917,(R (R Z5222 u32 32) u96 96),Z917,Z917⟩,⟨(R u117 Z1917 117),(R (R Z6028 u64 64) u70 70),(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u117 Z2844 117),(R (R Z7157 u64 64) u74 74),(R u117 Z2844 117),(R u117 Z2844 117)⟩,Z3808⟩,⟨⟨Z1130,(R (R Z5478 u91 91) u124 124),Z1130,Z1130⟩,⟨(R u121 Z2123 121),Z6430,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 Z2954 57),(R Z7428 u80 80),(R u57 Z2954 57),(R u57 Z2954 57)⟩,(R Z4230 u114 114)⟩⟩,⟨⟨⟨(R u68 Z169 68),(R (R Z4463 u32 32) u96 96),(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1363,(R (R Z5627 u32 32) u96 96),Z1363,Z1363⟩,⟨Z2472,(R (R Z6782 u70 70) u80 80),Z2472,Z2472⟩,⟨Z3375,(R (R Z7649 u47 47) u94 94),Z3375,Z3375⟩⟩,⟨⟨(R (R Z545 u79 79) u91 91),(R Z4692 u114 114),(R (R Z545 u79 79) u91 91),(R (R Z545 u79 79) u91 91)⟩,⟨(R (R Z1761 u102 102) u114 114),(R Z5774 u114 114),(R (R Z1761 u102 102) u114 114),(R (R Z1761 u102 102) u114 114)⟩,⟨(R u53 Z2731 53),(R Z7006 u47 47),(R u53 Z2731 53),(R u53 Z2731 53)⟩,⟨Z3674,(R Z7836 u64 64),Z3674,Z3674⟩⟩,⟨⟨(R u4 Z982 4),(R Z5296 u112 112),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z2005,(R Z6142 u74 74),Z2005,Z2005⟩,⟨Z2897,(R (R Z7201 u64 64) u80 80),Z2897,Z2897⟩,Z3861⟩,⟨⟨Z1164,(R (R (R Z5515 u32 32) u96 96) u114 114),Z1164,Z1164⟩,⟨(R u110 Z2173 110),Z6509,(R u110 Z2173 110),(R u110 Z2173 110)⟩,⟨(R u57 Z3014 57),(R (R Z7458 u47 47) u80 80),(R u57 Z3014 57),(R u57 Z3014 57)⟩,(R Z4303 u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),(R (R Z4322 u91 91) u102 102),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z1172,(R (R Z5520 u32 32) u96 96),Z1172,Z1172⟩,⟨Z2189,Z6526,Z2189,Z2189⟩,⟨Z3068,(R Z7466 u80 80),Z3068,Z3068⟩⟩,⟨⟨(R u68 Z174 68),(R (R Z4468 u32 32) u96 96),(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1403,(R (R (R (R Z5632 u32 32) u96 96) u112 112) u114 114),Z1403,Z1403⟩,⟨Z2507,(R (R (R Z6792 u64 64) u70 70) u80 80),Z2507,Z2507⟩,⟨Z3410,(R Z7666 u64 64),Z3410,Z3410⟩⟩,⟨⟨(R u4 Z555 4),Z4716,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1782,(R Z5783 u124 124),Z1782,Z1782⟩,⟨(R u117 Z2738 117),Z7022,(R u117 Z2738 117),(R u117 Z2738 117)⟩,⟨Z3683,(R Z7848 u64 64),Z3683,Z3683⟩⟩,⟨⟨(R u4 Z990 4),(R (R Z5321 u91 91) u114 114),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z2013,(R (R Z6168 u64 64) u74 74),Z2013,Z2013⟩,⟨Z2902,Z7220,Z2902,Z2902⟩,Z3873⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4362 u91 91),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1211,(R Z5568 u112 112),Z1211,Z1211⟩,⟨Z2236,Z6570,Z2236,Z2236⟩,⟨(R Z3180 u64 64),Z7510,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R u15 Z301 15),Z4538,(R u15 Z301 15),(R u15 Z301 15)⟩,⟨(R u77 Z1487 77),(R (R Z5648 u32 32) u96 96),(R u77 Z1487 77),(R u77 Z1487 77)⟩,⟨Z2639,(R (R (R Z6882 u47 47) u64 64) u70 70),Z2639,Z2639⟩,⟨Z3498,(R Z7717 u64 64),Z3498,Z3498⟩⟩,⟨⟨(R u77 Z645 77),(R (R Z5119 u32 32) u96 96),(R u77 Z645 77),(R u77 Z645 77)⟩,⟨(R u4 Z1825 4),(R Z5845 u112 112),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u53 Z2757 53),(R (R Z7071 u74 74) u80 80),(R u53 Z2757 53),(R u53 Z2757 53)⟩,Z3732⟩,⟨⟨(R u53 Z1043 53),(R Z5361 u102 102),(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨Z2038,(R Z6306 u80 80),Z2038,Z2038⟩,⟨(R u57 Z2922 57),Z7259,(R u57 Z2922 57),(R u57 Z2922 57)⟩,(R Z4130 u91 91)⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z4420,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u121 Z1268 121),(R (R Z5600 u32 32) u96 96),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R Z2290 u112 112),Z6666,(R Z2290 u112 112),(R Z2290 u112 112)⟩,⟨Z3247,(R Z7575 u47 47),Z3247,Z3247⟩⟩,⟨⟨(R u4 Z351 4),Z4604,(R u4 Z351 4),(R u4 Z351 4)⟩,⟨(R u15 Z1569 15),(R (R (R Z5687 u102 102) u112 112) u114 114),(R u15 Z1569 15),(R u15 Z1569 15)⟩,⟨Z2673,(R Z6916 u64 64),Z2673,Z2673⟩,⟨Z3579,(R (R Z7760 u47 47) u94 94),Z3579,Z3579⟩⟩,⟨⟨Z882,(R Z5154 u124 124),Z882,Z882⟩,⟨(R u68 Z1862 68),(R Z5982 u70 70),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u53 Z2817 53),(R (R Z7117 u64 64) u74 74),(R u53 Z2817 53),(R u53 Z2817 53)⟩,Z3780⟩,⟨⟨Z1098,(R (R (R (R Z5437 u32 32) u91 91) u96 96) u114 114),Z1098,Z1098⟩,⟨Z2083,(R Z6362 u94 94),Z2083,Z2083⟩,⟨(R u121 Z2943 121),(R Z7292 u64 64),(R u121 Z2943 121),(R u121 Z2943 121)⟩,Z4198⟩⟩,⟨⟨⟨(R u4 Z157 4),(R (R Z4450 u32 32) u96 96),(R u4 Z157 4),(R u4 Z157 4)⟩,⟨(R Z1336 u94 94),(R (R Z5616 u32 32) u96 96),(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨(R u110 (R u78 Z2384 78) 110),(R (R Z6728 u47 47) u70 70),(R u110 (R u78 Z2384 78) 110),(R u110 (R u78 Z2384 78) 110)⟩,⟨Z3323,Z7621,Z3323,Z3323⟩⟩,⟨⟨(R Z461 u14 14),(R Z4658 u112 112),(R Z461 u14 14),(R Z461 u14 14)⟩,⟨(R u65 Z1698 65),(R (R Z5735 u112 112) u124 124),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R (R Z2716 u114 114) u124 124),(R Z6981 u64 64),(R (R Z2716 u114 114) u124 124),(R (R Z2716 u114 114) u124 124)⟩,⟨Z3632,Z7810,Z3632,Z3632⟩⟩,⟨⟨Z956,(R (R Z5239 u32 32) u96 96),Z956,Z956⟩,⟨Z1943,Z6094,Z1943,Z1943⟩,⟨Z2859,(R Z7165 u74 74),Z2859,Z2859⟩,Z3829⟩,⟨⟨Z1136,(R (R Z5495 u91 91) u114 114),Z1136,Z1136⟩,⟨Z2138,Z6462,Z2138,Z2138⟩,⟨(R u121 Z2982 121),(R Z7435 u80 80),(R u121 Z2982 121),(R u121 Z2982 121)⟩,(R Z4254 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4334 u91 91),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z1177,Z5532,Z1177,Z1177⟩,⟨Z2213,(R Z6538 u94 94),Z2213,Z2213⟩,⟨(R Z3075 u64 64),(R (R Z7473 u64 64) u80 80),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R u1 Z182 1),(R Z4496 u102 102),(R u1 Z182 1),(R u1 Z182 1)⟩,⟨(R (R (R Z1442 u91 91) u96 96) u124 124),(R (R (R Z5636 u32 32) u96 96) u112 112),(R (R (R Z1442 u91 91) u96 96) u124 124),(R (R (R Z1442 u91 91) u96 96) u124 124)⟩,⟨(R u57 (R u53 Z2525 53) 57),(R Z6816 u70 70),(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,⟨Z3417,(R Z7679 u47 47),Z3417,Z3417⟩⟩,⟨⟨(R u4 Z563 4),(R Z4728 u124 124),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1791,(R (R Z5796 u112 112) u114 114),Z1791,Z1791⟩,⟨(R u117 Z2744 117),(R Z7030 u64 64),(R u117 Z2744 117),(R u117 Z2744 117)⟩,Z3707⟩,⟨⟨(R u68 Z1006 68),(R (R Z5342 u32 32) u96 96),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z2022,Z6202,Z2022,Z2022⟩,⟨Z2906,Z7229,Z2906,Z2906⟩,Z3877⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4371 u32 32) u96 96),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1224,(R (R (R Z5588 u32 32) u96 96) u102 102),Z1224,Z1224⟩,⟨Z2240,Z6606,Z2240,Z2240⟩,⟨(R Z3206 u94 94),Z7517,(R Z3206 u94 94),(R Z3206 u94 94)⟩⟩,⟨⟨(R Z329 u79 79),Z4547,(R Z329 u79 79),(R Z329 u79 79)⟩,⟨Z1509,(R (R Z5652 u32 32) u96 96),Z1509,Z1509⟩,⟨Z2660,(R Z6892 u74 74),Z2660,Z2660⟩,⟨Z3546,(R Z7724 u47 47),Z3546,Z3546⟩⟩,⟨⟨(R u15 Z713 15),(R (R Z5123 u32 32) u96 96),(R u15 Z713 15),(R u15 Z713 15)⟩,⟨(R u4 Z1833 4),(R Z5859 u114 114),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u53 Z2761 53),(R (R (R Z7079 u47 47) u74 74) u80 80),(R u53 Z2761 53),(R u53 Z2761 53)⟩,Z3738⟩,⟨⟨(R u117 Z1059 117),(R Z5390 u112 112),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨Z2046,(R Z6318 u80 80),Z2046,Z2046⟩,⟨(R u57 Z2929 57),(R Z7269 u47 47),(R u57 Z2929 57),(R u57 Z2929 57)⟩,(R Z4143 u102 102)⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R (R Z4429 u32 32) u96 96),(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R Z1282 u91 91),(R (R Z5604 u32 32) u96 96),(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨(R (R Z2294 u112 112) u124 124),(R Z6672 u64 64),(R (R Z2294 u112 112) u124 124),(R (R Z2294 u112 112) u124 124)⟩,⟨Z3260,Z7579,Z3260,Z3260⟩⟩,⟨⟨(R u68 Z367 68),(R Z4624 u112 112),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨(R u15 Z1573 15),(R (R Z5694 u102 102) u114 114),(R u15 Z1573 15),(R u15 Z1573 15)⟩,⟨Z2678,(R Z6941 u80 80),Z2678,Z2678⟩,⟨Z3586,(R Z7784 u47 47),Z3586,Z3586⟩⟩,⟨⟨Z895,(R Z5184 u124 124),Z895,Z895⟩,⟨(R u53 Z1874 53),(R Z5998 u70 70),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u53 Z2821 53),(R (R Z7127 u64 64) u74 74),(R u53 Z2821 53),(R u53 Z2821 53)⟩,Z3789⟩,⟨⟨(R (R Z1123 u70 70) u94 94),(R (R (R Z5441 u32 32) u91 91) u96 96),(R (R Z1123 u70 70) u94 94),(R (R Z1123 u70 70) u94 94)⟩,⟨(R u57 Z2095 57),(R Z6398 u64 64),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u57 Z2947 57),(R Z7412 u80 80),(R u57 Z2947 57),(R u57 Z2947 57)⟩,(R Z4208 u102 102)⟩⟩,⟨⟨⟨(R u68 Z162 68),(R (R Z4455 u32 32) u96 96),(R u68 Z162 68),(R u68 Z162 68)⟩,⟨(R (R Z1340 u74 74) u94 94),(R (R Z5620 u32 32) u96 96),(R (R Z1340 u74 74) u94 94),(R (R Z1340 u74 74) u94 94)⟩,⟨Z2439,(R (R Z6737 u70 70) u74 74),Z2439,Z2439⟩,⟨Z3351,(R Z7632 u64 64),Z3351,Z3351⟩⟩,⟨⟨(R u15 Z505 15),(R Z4676 u114 114),(R u15 Z505 15),(R u15 Z505 15)⟩,⟨Z1712,Z5753,Z1712,Z1712⟩,⟨(R u53 Z2722 53),(R Z6991 u64 64),(R u53 Z2722 53),(R u53 Z2722 53)⟩,⟨Z3641,(R Z7822 u64 64),Z3641,Z3641⟩⟩,⟨⟨(R Z968 u91 91),(R (R Z5243 u32 32) u96 96),(R Z968 u91 91),(R Z968 u91 91)⟩,⟨Z1977,(R (R Z6110 u74 74) u80 80),Z1977,Z1977⟩,⟨Z2882,(R Z7189 u80 80),Z2882,Z2882⟩,Z3837⟩,⟨⟨Z1154,(R (R Z5506 u91 91) u124 124),Z1154,Z1154⟩,⟨Z2156,(R Z6492 u64 64),Z2156,Z2156⟩,⟨(R u57 Z3001 57),(R (R Z7443 u64 64) u80 80),(R u57 Z3001 57),(R u57 Z3001 57)⟩,(R Z4266 u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4342 u91 91) u112 112),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1181,Z5542,Z1181,Z1181⟩,⟨Z2222,(R Z6549 u94 94),Z2222,Z2222⟩,⟨(R u57 (R u53 Z3122 53) 57),(R (R Z7480 u47 47) u80 80),(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨(R u77 (R u65 Z218 65) 77),(R (R Z4502 u102 102) u124 124),(R u77 (R u65 Z218 65) 77),(R u77 (R u65 Z218 65) 77)⟩,⟨(R (R Z1446 u96 96) u124 124),(R (R (R (R Z5640 u32 32) u96 96) u114 114) u124 124),(R (R Z1446 u96 96) u124 124),(R (R Z1446 u96 96) u124 124)⟩,⟨Z2576,(R (R Z6828 u64 64) u70 70),Z2576,Z2576⟩,⟨Z3430,(R Z7687 u64 64),Z3430,Z3430⟩⟩,⟨⟨(R u68 Z581 68),Z5078,(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1805,(R (R Z5825 u114 114) u124 124),Z1805,Z1805⟩,⟨(R u117 Z2749 117),(R (R Z7038 u74 74) u80 80),(R u117 Z2749 117),(R u117 Z2749 117)⟩,Z3716⟩,⟨⟨(R u68 Z1013 68),(R (R (R Z5346 u32 32) u96 96) u114 114),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z2026,Z6214,Z2026,Z2026⟩,⟨Z2910,Z7239,Z2910,Z2910⟩,Z3881⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z4378,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R Z1232 u96 96),(R (R (R (R Z5592 u32 32) u96 96) u102 102) u114 114),(R Z1232 u96 96),(R Z1232 u96 96)⟩,⟨Z2245,(R Z6626 u64 64),Z2245,Z2245⟩,⟨(R (R Z3234 u47 47) u64 64),(R Z7526 u94 94),(R (R Z3234 u47 47) u64 64),(R (R Z3234 u47 47) u64 64)⟩⟩,⟨⟨Z334,Z4572,Z334,Z334⟩,⟨(R Z1525 u14 14),(R Z5661 u102 102),(R Z1525 u14 14),(R Z1525 u14 14)⟩,⟨Z2665,(R Z6902 u80 80),Z2665,Z2665⟩,⟨Z3566,(R (R Z7731 u47 47) u64 64),Z3566,Z3566⟩⟩,⟨⟨(R (R Z784 u14 14) u32 32),(R Z5127 u102 102),(R (R Z784 u14 14) u32 32),(R (R Z784 u14 14) u32 32)⟩,⟨(R u4 Z1838 4),(R Z5895 u80 80),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u117 Z2783 117),(R Z7089 u74 74),(R u117 Z2783 117),(R u117 Z2783 117)⟩,Z3758⟩,⟨⟨(R u117 Z1069 117),(R Z5422 u91 91),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z2062,(R (R Z6338 u47 47) u80 80),Z2062,Z2062⟩,⟨(R u121 Z2934 121),Z7278,(R u121 Z2934 121),(R u121 Z2934 121)⟩,Z4158⟩⟩,⟨⟨⟨(R u4 Z144 4),(R (R Z4436 u32 32) u96 96),(R u4 Z144 4),(R u4 Z144 4)⟩,⟨Z1300,(R (R Z5608 u32 32) u96 96),Z1300,Z1300⟩,⟨(R (R (R Z2319 u13 13) u46 46) u47 47),(R Z6686 u64 64),(R (R (R Z2319 u13 13) u46 46) u47 47),(R (R (R Z2319 u13 13) u46 46) u47 47)⟩,⟨(R (R Z3311 u112 112) u124 124),(R Z7588 u94 94),(R (R Z3311 u112 112) u124 124),(R (R Z3311 u112 112) u124 124)⟩⟩,⟨⟨(R u1 Z395 1),(R Z4638 u124 124),(R u1 Z395 1),(R u1 Z395 1)⟩,⟨(R (R (R Z1602 u79 79) u91 91) u96 96),(R Z5700 u102 102),(R (R (R Z1602 u79 79) u91 91) u96 96),(R (R (R Z1602 u79 79) u91 91) u96 96)⟩,⟨Z2683,(R Z6956 u47 47),Z2683,Z2683⟩,⟨Z3594,(R (R Z7795 u47 47) u64 64),Z3594,Z3594⟩⟩,⟨⟨(R Z914 u114 114),(R Z5211 u91 91),(R Z914 u114 114),(R Z914 u114 114)⟩,⟨(R u117 Z1911 117),(R (R Z6018 u47 47) u70 70),(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u117 Z2835 117),(R Z7143 u74 74),(R u117 Z2835 117),(R u117 Z2835 117)⟩,Z3801⟩,⟨⟨(R (R Z1127 u70 70) u94 94),(R Z5464 u91 91),(R (R Z1127 u70 70) u94 94),(R (R Z1127 u70 70) u94 94)⟩,⟨(R u121 Z2117 121),Z6418,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u57 Z2951 57),(R Z7423 u80 80),(R u57 Z2951 57),(R u57 Z2951 57)⟩,Z4223⟩⟩,⟨⟨⟨(R u68 Z166 68),(R (R (R Z4460 u32 32) u96 96) u124 124),(R u68 Z166 68),(R u68 Z166 68)⟩,⟨Z1347,(R (R Z5624 u32 32) u96 96),Z1347,Z1347⟩,⟨(R (R Z2449 u79 79) u112 112),(R Z6758 u70 70),(R (R Z2449 u79 79) u112 112),(R (R Z2449 u79 79) u112 112)⟩,⟨Z3357,(R Z7642 u64 64),Z3357,Z3357⟩⟩,⟨⟨(R Z541 u79 79),(R (R Z4683 u114 114) u124 124),(R Z541 u79 79),(R Z541 u79 79)⟩,⟨Z1735,(R (R Z5768 u112 112) u114 114),Z1735,Z1735⟩,⟨(R u53 Z2727 53),(R (R Z7000 u64 64) u94 94),(R u53 Z2727 53),(R u53 Z2727 53)⟩,⟨Z3651,(R Z7832 u64 64),Z3651,Z3651⟩⟩,⟨⟨(R u4 Z976 4),(R Z5256 u102 102),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R Z2001 u47 47),(R (R Z6129 u74 74) u94 94),(R Z2001 u47 47),(R Z2001 u47 47)⟩,⟨Z2893,(R Z7196 u80 80),Z2893,Z2893⟩,Z3858⟩,⟨⟨Z1160,(R (R Z5512 u32 32) u96 96),Z1160,Z1160⟩,⟨(R Z2162 u46 46),Z6501,(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨(R u57 Z3011 57),(R (R Z7451 u80 80) u94 94),(R u57 Z3011 57),(R u57 Z3011 57)⟩,(R Z4286 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4350 u91 91),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1205,(R Z5560 u114 114),Z1205,Z1205⟩,⟨Z2228,(R Z6561 u94 94),Z2228,Z2228⟩,⟨(R u121 (R u117 Z3148 117) 121),(R (R Z7488 u64 64) u80 80),(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨(R Z250 u14 14),(R Z4512 u102 102),(R Z250 u14 14),(R Z250 u14 14)⟩,⟨(R Z1471 u13 13),(R (R (R Z5644 u32 32) u96 96) u124 124),(R Z1471 u13 13),(R Z1471 u13 13)⟩,⟨Z2613,(R (R (R Z6847 u64 64) u70 70) u94 94),Z2613,Z2613⟩,⟨Z3472,(R (R Z7696 u64 64) u94 94),Z3472,Z3472⟩⟩,⟨⟨(R u78 (R u77 Z633 77) 78),(R (R (R Z5115 u32 32) u96 96) u102 102),(R u78 (R u77 Z633 77) 78),(R u78 (R u77 Z633 77) 78)⟩,⟨Z1815,(R (R Z5838 u112 112) u114 114),Z1815,Z1815⟩,⟨Z2753,(R Z7051 u74 74),Z2753,Z2753⟩,Z3726⟩,⟨⟨(R u53 Z1027 53),(R (R Z5350 u32 32) u96 96),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z2030,(R Z6230 u64 64),Z2030,Z2030⟩,⟨(R u57 Z2917 57),(R Z7248 u94 94),(R u57 Z2917 57),(R u57 Z2917 57)⟩,Z3885⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z4390,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u57 Z1239 57),(R (R (R Z5596 u32 32) u96 96) u102 102),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2264,Z6646,Z2264,Z2264⟩,⟨Z3243,(R (R Z7565 u47 47) u64 64),Z3243,Z3243⟩⟩,⟨⟨(R u4 Z341 4),(R Z4594 u112 112),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨(R u15 Z1565 15),(R (R Z5677 u102 102) u124 124),(R u15 Z1565 15),(R u15 Z1565 15)⟩,⟨Z2669,Z6910,Z2669,Z2669⟩,⟨Z3574,(R (R Z7747 u64 64) u94 94),Z3574,Z3574⟩⟩,⟨⟨(R u65 Z849 65),(R (R Z5135 u102 102) u124 124),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u68 Z1854 68),(R (R Z5958 u70 70) u74 74),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u53 Z2807 53),(R Z7107 u74 74),(R u53 Z2807 53),(R u53 Z2807 53)⟩,Z3763⟩,⟨⟨Z1087,(R (R (R Z5433 u32 32) u91 91) u96 96),Z1087,Z1087⟩,⟨(R Z2079 u102 102),Z6350,(R Z2079 u102 102),(R Z2079 u102 102)⟩,⟨(R u121 Z2938 121),Z7285,(R u121 Z2938 121),(R u121 Z2938 121)⟩,Z4170⟩⟩,⟨⟨⟨(R u4 Z153 4),(R (R (R Z4444 u32 32) u96 96) u112 112),(R u4 Z153 4),(R u4 Z153 4)⟩,⟨Z1311,(R (R Z5612 u32 32) u96 96),Z1311,Z1311⟩,⟨(R u110 (R u77 Z2330 77) 110),(R (R Z6713 u70 70) u74 74),(R u110 (R u77 Z2330 77) 110),(R u110 (R u77 Z2330 77) 110)⟩,⟨(R (R (R Z3315 u96 96) u112 112) u124 124),(R Z7604 u64 64),(R (R (R Z3315 u96 96) u112 112) u124 124),(R (R (R Z3315 u96 96) u112 112) u124 124)⟩⟩,⟨⟨(R u65 Z427 65),Z4648,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u1 Z1663 1),Z5709,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2691,(R Z6970 u64 64),Z2691,Z2691⟩,⟨Z3602,Z7803,Z3602,Z3602⟩⟩,⟨⟨Z935,(R (R (R Z5235 u32 32) u96 96) u102 102),Z935,Z935⟩,⟨(R Z1919 u102 102),(R Z6042 u80 80),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u117 Z2845 117),(R (R Z7160 u47 47) u74 74),(R u117 Z2845 117),(R u117 Z2845 117)⟩,Z3823⟩,⟨⟨Z1131,(R Z5479 u91 91),Z1131,Z1131⟩,⟨(R u121 Z2125 121),Z6442,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u57 Z2955 57),(R (R Z7431 u47 47) u80 80),(R u57 Z2955 57),(R u57 Z2955 57)⟩,(R Z4232 u114 114)⟩⟩,⟨⟨⟨(R u68 Z170 68),(R (R Z4464 u32 32) u96 96),(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1364,(R (R Z5628 u32 32) u96 96),Z1364,Z1364⟩,⟨(R (R (R Z2475 u46 46) u47 47) u64 64),(R (R Z6787 u70 70) u80 80),(R (R (R Z2475 u46 46) u47 47) u64 64),(R (R (R Z2475 u46 46) u47 47) u64 64)⟩,⟨Z3376,(R (R Z7651 u64 64) u94 94),Z3376,Z3376⟩⟩,⟨⟨Z546,Z4696,Z546,Z546⟩,⟨(R Z1762 u114 114),(R Z5775 u114 114),(R Z1762 u114 114),(R Z1762 u114 114)⟩,⟨(R u53 Z2732 53),(R Z7008 u64 64),(R u53 Z2732 53),(R u53 Z2732 53)⟩,⟨Z3675,(R (R Z7841 u47 47) u64 64),Z3675,Z3675⟩⟩,⟨⟨(R u4 Z984 4),Z5303,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z2007,(R Z6146 u74 74),Z2007,Z2007⟩,⟨Z2898,Z7204,Z2898,Z2898⟩,Z3862⟩,⟨⟨Z1165,(R (R Z5516 u32 32) u96 96),Z1165,Z1165⟩,⟨(R u110 Z2174 110),Z6510,(R u110 Z2174 110),(R u110 Z2174 110)⟩,⟨(R u57 Z3015 57),(R (R Z7460 u64 64) u80 80),(R u57 Z3015 57),(R u57 Z3015 57)⟩,Z4306⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),(R (R Z4324 u91 91) u102 102),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z1174,(R Z5521 u102 102),Z1174,Z1174⟩,⟨Z2198,(R Z6530 u64 64),Z2198,Z2198⟩,⟨Z3072,(R (R Z7467 u64 64) u80 80),Z3072,Z3072⟩⟩,⟨⟨Z175,(R (R Z4488 u102 102) u112 112),Z175,Z175⟩,⟨Z1404,(R (R (R Z5633 u32 32) u96 96) u112 112),Z1404,Z1404⟩,⟨(R u57 (R u53 Z2512 53) 57),(R Z6795 u70 70),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3412,(R Z7672 u64 64),Z3412,Z3412⟩⟩,⟨⟨(R u4 Z557 4),Z4719,(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1787,Z5785,Z1787,Z1787⟩,⟨(R u117 Z2740 117),(R Z7024 u47 47),(R u117 Z2740 117),(R u117 Z2740 117)⟩,⟨Z3684,(R (R Z7852 u47 47) u64 64),Z3684,Z3684⟩⟩,⟨⟨(R u68 Z999 68),(R (R Z5327 u32 32) u96 96),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z2016,(R Z6174 u80 80),Z2016,Z2016⟩,⟨Z2903,(R Z7224 u47 47),Z2903,Z2903⟩,Z3874⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4364 u91 91),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1212,(R Z5570 u112 112),Z1212,Z1212⟩,⟨Z2237,Z6577,Z2237,Z2237⟩,⟨(R (R Z3181 u46 46) u64 64),(R Z7511 u64 64),(R (R Z3181 u46 46) u64 64),(R (R Z3181 u46 46) u64 64)⟩⟩,⟨⟨Z304,Z4540,Z304,Z304⟩,⟨(R Z1495 u94 94),(R (R Z5649 u32 32) u96 96),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨Z2649,(R (R Z6883 u64 64) u70 70),Z2649,Z2649⟩,⟨Z3505,(R Z7720 u47 47),Z3505,Z3505⟩⟩,⟨⟨(R (R u77 Z651 77) u79 79),(R (R (R Z5120 u32 32) u96 96) u112 112),(R (R u77 Z651 77) u79 79),(R (R u77 Z651 77) u79 79)⟩,⟨(R u4 Z1827 4),(R (R Z5854 u114 114) u124 124),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u53 Z2758 53),(R (R (R Z7072 u74 74) u80 80) u94 94),(R u53 Z2758 53),(R u53 Z2758 53)⟩,Z3733⟩,⟨⟨(R u117 Z1053 117),(R Z5375 u112 112),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z2042,(R (R Z6309 u80 80) u94 94),Z2042,Z2042⟩,⟨(R u57 Z2926 57),Z7260,(R u57 Z2926 57),(R u57 Z2926 57)⟩,(R (R Z4138 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R (R (R Z4422 u32 32) u96 96) u102 102),(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u121 Z1270 121),(R (R (R Z5601 u32 32) u96 96) u112 112),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R (R Z2291 u112 112) u124 124),(R Z6669 u64 64),(R (R Z2291 u112 112) u124 124),(R (R Z2291 u112 112) u124 124)⟩,⟨Z3256,Z7576,Z3256,Z3256⟩⟩,⟨⟨(R u4 Z352 4),(R Z4612 u124 124),(R u4 Z352 4),(R u4 Z352 4)⟩,⟨(R u15 Z1570 15),(R (R (R Z5690 u102 102) u112 112) u124 124),(R u15 Z1570 15),(R u15 Z1570 15)⟩,⟨Z2674,(R Z6934 u80 80),Z2674,Z2674⟩,⟨Z3581,(R (R Z7762 u64 64) u94 94),Z3581,Z3581⟩⟩,⟨⟨Z885,Z5168,Z885,Z885⟩,⟨(R u68 Z1863 68),(R Z5986 u70 70),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u53 Z2818 53),(R Z7122 u74 74),(R u53 Z2818 53),(R u53 Z2818 53)⟩,Z3782⟩,⟨⟨Z1101,(R (R (R Z5438 u32 32) u91 91) u96 96),Z1101,Z1101⟩,⟨(R u57 Z2086 57),Z6370,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u121 Z2944 121),(R Z7400 u80 80),(R u121 Z2944 121),(R u121 Z2944 121)⟩,(R (R Z4202 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u4 Z158 4),(R (R Z4451 u32 32) u96 96),(R u4 Z158 4),(R u4 Z158 4)⟩,⟨(R (R Z1337 u74 74) u94 94),(R (R Z5617 u32 32) u96 96),(R (R Z1337 u74 74) u94 94),(R (R Z1337 u74 74) u94 94)⟩,⟨(R u110 (R u78 Z2393 78) 110),(R (R Z6730 u64 64) u70 70),(R u110 (R u78 Z2393 78) 110),(R u110 (R u78 Z2393 78) 110)⟩,⟨Z3331,(R Z7622 u64 64),Z3331,Z3331⟩⟩,⟨⟨(R Z462 u14 14),(R Z4660 u112 112),(R Z462 u14 14),(R Z462 u14 14)⟩,⟨(R u65 Z1700 65),(R Z5738 u114 114),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R Z2717 u124 124),Z6983,(R Z2717 u124 124),(R Z2717 u124 124)⟩,⟨Z3633,(R (R Z7816 u47 47) u64 64),Z3633,Z3633⟩⟩,⟨⟨(R Z964 u91 91),(R (R (R Z5240 u32 32) u96 96) u112 112),(R Z964 u91 91),(R Z964 u91 91)⟩,⟨(R Z1945 u46 46),(R Z6098 u64 64),(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨Z2878,(R (R Z7166 u64 64) u74 74),Z2878,Z2878⟩,Z3830⟩,⟨⟨Z1137,(R (R (R Z5496 u91 91) u114 114) u124 124),Z1137,Z1137⟩,⟨Z2140,Z6470,Z2140,Z2140⟩,⟨(R (R Z2998 u114 114) u124 124),(R Z7439 u80 80),(R (R Z2998 u114 114) u124 124),(R (R Z2998 u114 114) u124 124)⟩,(R (R Z4262 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4336 u91 91),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1178,(R Z5535 u112 112),Z1178,Z1178⟩,⟨(R Z2215 u47 47),(R Z6541 u94 94),(R Z2215 u47 47),(R Z2215 u47 47)⟩,⟨Z3076,(R (R Z7476 u47 47) u80 80),Z3076,Z3076⟩⟩,⟨⟨(R u77 (R u65 Z212 65) 77),(R Z4498 u102 102),(R u77 (R u65 Z212 65) 77),(R u77 (R u65 Z212 65) 77)⟩,⟨(R (R (R Z1443 u91 91) u96 96) u124 124),(R (R (R Z5637 u32 32) u96 96) u112 112),(R (R (R Z1443 u91 91) u96 96) u124 124),(R (R (R Z1443 u91 91) u96 96) u124 124)⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z6823 u70 70),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3418,(R Z7681 u64 64),Z3418,Z3418⟩⟩,⟨⟨(R u4 Z564 4),(R (R Z5060 u32 32) u96 96),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1799,(R Z5814 u124 124),Z1799,Z1799⟩,⟨(R u117 Z2745 117),(R Z7034 u47 47),(R u117 Z2745 117),(R u117 Z2745 117)⟩,Z3710⟩,⟨⟨(R u68 Z1008 68),(R (R Z5343 u32 32) u96 96),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z2023,Z6206,Z2023,Z2023⟩,⟨Z2907,(R Z7235 u47 47),Z2907,Z2907⟩,Z3878⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z4372 u32 32) u96 96),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z1229 u96 96),(R (R (R Z5589 u32 32) u96 96) u102 102),(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨Z2241,Z6610,Z2241,Z2241⟩,⟨Z3211,(R Z7519 u47 47),Z3211,Z3211⟩⟩,⟨⟨Z330,Z4556,Z330,Z330⟩,⟨Z1518,(R (R Z5657 u102 102) u114 114),Z1518,Z1518⟩,⟨Z2661,(R (R Z6898 u47 47) u74 74),Z2661,Z2661⟩,⟨Z3547,Z7725,Z3547,Z3547⟩⟩,⟨⟨(R u15 Z722 15),(R (R (R Z5124 u32 32) u96 96) u124 124),(R u15 Z722 15),(R u15 Z722 15)⟩,⟨(R u4 Z1834 4),(R (R Z5860 u114 114) u124 124),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u53 Z2762 53),(R (R Z7080 u74 74) u80 80),(R u53 Z2762 53),(R u53 Z2762 53)⟩,Z3739⟩,⟨⟨(R u117 Z1064 117),(R Z5401 u112 112),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z2047,(R Z6322 u80 80),Z2047,Z2047⟩,⟨(R u121 Z2930 121),(R Z7271 u64 64),(R u121 Z2930 121),(R u121 Z2930 121)⟩,Z4146⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R (R Z4430 u32 32) u96 96),(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1288,(R (R (R Z5605 u32 32) u96 96) u124 124),Z1288,Z1288⟩,⟨Z2295,(R Z6678 u47 47),Z2295,Z2295⟩,⟨Z3261,Z7580,Z3261,Z3261⟩⟩,⟨⟨(R u68 Z379 68),(R Z4626 u114 114),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨Z1594,(R (R (R Z5695 u102 102) u114 114) u124 124),Z1594,Z1594⟩,⟨Z2679,(R (R Z6943 u47 47) u80 80),Z2679,Z2679⟩,⟨Z3589,(R Z7786 u64 64),Z3589,Z3589⟩⟩,⟨⟨Z901,(R (R Z5195 u32 32) u96 96),Z901,Z901⟩,⟨(R u53 Z1879 53),(R Z6002 u70 70),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u53 Z2822 53),(R (R Z7131 u74 74) u94 94),(R u53 Z2822 53),(R u53 Z2822 53)⟩,Z3792⟩,⟨⟨(R Z1124 u94 94),(R (R (R Z5442 u32 32) u91 91) u96 96),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R u57 Z2102 57),Z6406,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u57 Z2948 57),(R Z7414 u80 80),(R u57 Z2948 57),(R u57 Z2948 57)⟩,Z4212⟩⟩,⟨⟨⟨(R u68 Z163 68),(R (R Z4456 u32 32) u96 96),(R u68 Z163 68),(R u68 Z163 68)⟩,⟨Z1342,(R (R Z5621 u32 32) u96 96),Z1342,Z1342⟩,⟨Z2441,(R (R Z6746 u70 70) u74 74),Z2441,Z2441⟩,⟨Z3352,Z7635,Z3352,Z3352⟩⟩,⟨⟨(R u15 Z512 15),(R Z4679 u114 114),(R u15 Z512 15),(R u15 Z512 15)⟩,⟨Z1726,(R Z5754 u112 112),Z1726,Z1726⟩,⟨(R u53 Z2724 53),(R Z6992 u94 94),(R u53 Z2724 53),(R u53 Z2724 53)⟩,⟨Z3642,(R Z7824 u47 47),Z3642,Z3642⟩⟩,⟨⟨(R Z969 u91 91),(R (R (R Z5244 u32 32) u96 96) u124 124),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨Z1981,(R Z6114 u74 74),Z1981,Z1981⟩,⟨(R Z2883 u64 64),(R Z7190 u80 80),(R Z2883 u64 64),(R Z2883 u64 64)⟩,Z3839⟩,⟨⟨Z1155,(R (R (R Z5509 u32 32) u96 96) u102 102),Z1155,Z1155⟩,⟨(R Z2157 u46 46),(R Z6493 u94 94),(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨(R u57 Z3002 57),(R (R Z7444 u80 80) u94 94),(R u57 Z3002 57),(R u57 Z3002 57)⟩,Z4270⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4344 u91 91) u112 112),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1182,(R Z5548 u124 124),Z1182,Z1182⟩,⟨Z2224,(R Z6550 u94 94),Z2224,Z2224⟩,⟨(R u57 (R u53 Z3123 53) 57),(R (R Z7482 u64 64) u80 80),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R u77 (R u65 Z219 65) 77),(R (R Z4504 u102 102) u124 124),(R u77 (R u65 Z219 65) 77),(R u77 (R u65 Z219 65) 77)⟩,⟨Z1447,(R (R (R Z5641 u32 32) u96 96) u114 114),Z1447,Z1447⟩,⟨Z2581,(R Z6831 u70 70),Z2581,Z2581⟩,⟨Z3465,(R Z7688 u94 94),Z3465,Z3465⟩⟩,⟨⟨(R u68 Z592 68),Z5080,(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1808,(R Z5826 u114 114),Z1808,Z1808⟩,⟨(R u117 Z2750 117),(R Z7044 u74 74),(R u117 Z2750 117),(R u117 Z2750 117)⟩,Z3718⟩,⟨⟨(R u68 Z1015 68),(R (R Z5347 u32 32) u96 96),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z2027,(R Z6222 u47 47),Z2027,Z2027⟩,⟨Z2911,(R Z7245 u47 47),Z2911,Z2911⟩,Z3882⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z4382,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R Z1233 u96 96),(R (R (R Z5593 u32 32) u96 96) u102 102),(R Z1233 u96 96),(R Z1233 u96 96)⟩,⟨Z2248,Z6630,Z2248,Z2248⟩,⟨(R (R Z3235 u47 47) u64 64),(R (R Z7530 u64 64) u94 94),(R (R Z3235 u47 47) u64 64),(R (R Z3235 u47 47) u64 64)⟩⟩,⟨⟨(R u4 Z335 4),(R Z4579 u124 124),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R (R Z1526 u14 14) u32 32),(R Z5664 u102 102),(R (R Z1526 u14 14) u32 32),(R (R Z1526 u14 14) u32 32)⟩,⟨Z2666,Z6905,Z2666,Z2666⟩,⟨Z3568,(R Z7732 u64 64),Z3568,Z3568⟩⟩,⟨⟨(R u1 Z814 1),(R Z5130 u102 102),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u68 Z1848 68),(R Z5914 u94 94),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u117 Z2788 117),(R Z7090 u74 74),(R u117 Z2788 117),(R u117 Z2788 117)⟩,Z3759⟩,⟨⟨Z1076,(R Z5423 u91 91),Z1076,Z1076⟩,⟨Z2066,(R Z6342 u80 80),Z2066,Z2066⟩,⟨(R u121 Z2935 121),(R Z7280 u47 47),(R u121 Z2935 121),(R u121 Z2935 121)⟩,(R Z4162 u112 112)⟩⟩,⟨⟨⟨(R u4 Z145 4),(R (R Z4438 u32 32) u96 96),(R u4 Z145 4),(R u4 Z145 4)⟩,⟨Z1302,(R (R Z5609 u32 32) u96 96),Z1302,Z1302⟩,⟨(R (R Z2320 u13 13) u46 46),(R Z6702 u47 47),(R (R Z2320 u13 13) u46 46),(R (R Z2320 u13 13) u46 46)⟩,⟨(R (R Z3312 u96 96) u124 124),(R Z7595 u94 94),(R (R Z3312 u96 96) u124 124),(R (R Z3312 u96 96) u124 124)⟩⟩,⟨⟨(R u1 Z396 1),(R Z4640 u124 124),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R (R Z1603 u79 79) u96 96),(R (R Z5702 u102 102) u124 124),(R (R Z1603 u79 79) u96 96),(R (R Z1603 u79 79) u96 96)⟩,⟨Z2684,(R Z6958 u64 64),Z2684,Z2684⟩,⟨Z3595,(R Z7796 u64 64),Z3595,Z3595⟩⟩,⟨⟨(R Z915 u114 114),(R Z5217 u91 91),(R Z915 u114 114),(R Z915 u114 114)⟩,⟨(R u117 Z1913 117),(R Z6022 u70 70),(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u117 Z2836 117),(R (R Z7144 u64 64) u74 74),(R u117 Z2836 117),(R u117 Z2836 117)⟩,Z3803⟩,⟨⟨(R (R Z1128 u70 70) u94 94),(R (R Z5470 u91 91) u124 124),(R (R Z1128 u70 70) u94 94),(R (R Z1128 u70 70) u94 94)⟩,⟨(R u121 Z2119 121),Z6422,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u57 Z2952 57),(R Z7425 u80 80),(R u57 Z2952 57),(R u57 Z2952 57)⟩,Z4224⟩⟩,⟨⟨⟨(R u68 Z167 68),(R (R Z4461 u32 32) u96 96),(R u68 Z167 68),(R u68 Z167 68)⟩,⟨Z1349,(R (R (R Z5625 u32 32) u96 96) u112 112),Z1349,Z1349⟩,⟨(R (R Z2450 u79 79) u112 112),(R (R Z6761 u47 47) u70 70),(R (R Z2450 u79 79) u112 112),(R (R Z2450 u79 79) u112 112)⟩,⟨Z3359,(R Z7643 u94 94),Z3359,Z3359⟩⟩,⟨⟨(R Z543 u91 91),(R (R Z4684 u114 114) u124 124),(R Z543 u91 91),(R Z543 u91 91)⟩,⟨Z1736,(R Z5769 u112 112),Z1736,Z1736⟩,⟨(R u53 Z2728 53),Z7003,(R u53 Z2728 53),(R u53 Z2728 53)⟩,⟨Z3671,(R Z7834 u47 47),Z3671,Z3671⟩⟩,⟨⟨(R u4 Z978 4),Z5283,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R Z2003 u47 47),(R (R Z6130 u74 74) u94 94),(R Z2003 u47 47),(R Z2003 u47 47)⟩,⟨Z2895,(R Z7197 u80 80),Z2895,Z2895⟩,Z3859⟩,⟨⟨Z1161,(R (R Z5513 u32 32) u96 96),Z1161,Z1161⟩,⟨(R u110 Z2163 110),Z6502,(R u110 Z2163 110),(R u110 Z2163 110)⟩,⟨(R u57 Z3012 57),(R (R (R Z7452 u64 64) u80 80) u94 94),(R u57 Z3012 57),(R u57 Z3012 57)⟩,(R Z4290 u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4352 u91 91),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z1207 u32 32),Z5562,(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨Z2232,(R Z6562 u94 94),Z2232,Z2232⟩,⟨(R u121 (R u117 Z3149 117) 121),Z7490,(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨(R Z254 u14 14),Z4518,(R Z254 u14 14),(R Z254 u14 14)⟩,⟨(R Z1472 u13 13),(R (R Z5645 u32 32) u96 96),(R Z1472 u13 13),(R Z1472 u13 13)⟩,⟨Z2623,(R (R Z6862 u64 64) u70 70),Z2623,Z2623⟩,⟨Z3489,Z7700,Z3489,Z3489⟩⟩,⟨⟨(R u78 (R u77 Z634 77) 78),(R (R Z5116 u32 32) u96 96),(R u78 (R u77 Z634 77) 78),(R u78 (R u77 Z634 77) 78)⟩,⟨Z1816,(R (R Z5839 u112 112) u114 114),Z1816,Z1816⟩,⟨(R u53 Z2754 53),(R (R Z7052 u64 64) u74 74),(R u53 Z2754 53),(R u53 Z2754 53)⟩,Z3727⟩,⟨⟨(R u53 Z1032 53),(R (R Z5351 u32 32) u96 96),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z2032,(R Z6294 u80 80),Z2032,Z2032⟩,⟨(R u57 Z2918 57),(R Z7251 u94 94),(R u57 Z2918 57),(R u57 Z2918 57)⟩,Z3886⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z4392,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u57 Z1242 57),(R (R (R Z5597 u32 32) u96 96) u102 102),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2266,(R Z6649 u64 64),Z2266,Z2266⟩,⟨Z3244,(R Z7566 u64 64),Z3244,Z3244⟩⟩,⟨⟨(R u4 Z345 4),(R Z4596 u112 112),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨Z1566,(R Z5678 u102 102),Z1566,Z1566⟩,⟨Z2670,Z6911,Z2670,Z2670⟩,⟨Z3575,(R (R Z7753 u64 64) u94 94),Z3575,Z3575⟩⟩,⟨⟨(R u65 Z851 65),(R Z5141 u112 112),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u68 Z1857 68),(R (R Z5970 u70 70) u80 80),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u53 Z2808 53),(R Z7110 u74 74),(R u53 Z2808 53),(R u53 Z2808 53)⟩,Z3775⟩,⟨⟨Z1088,(R (R (R Z5434 u32 32) u91 91) u96 96),Z1088,Z1088⟩,⟨(R (R Z2080 u102 102) u112 112),Z6354,(R (R Z2080 u102 102) u112 112),(R (R Z2080 u102 102) u112 112)⟩,⟨(R u121 Z2940 121),(R Z7286 u64 64),(R u121 Z2940 121),(R u121 Z2940 121)⟩,Z4174⟩⟩,⟨⟨⟨(R u4 Z154 4),(R (R (R Z4446 u32 32) u96 96) u114 114),(R u4 Z154 4),(R u4 Z154 4)⟩,⟨Z1316,(R (R Z5613 u32 32) u96 96),Z1316,Z1316⟩,⟨(R u77 Z2336 77),(R (R Z6716 u70 70) u80 80),(R u77 Z2336 77),(R u77 Z2336 77)⟩,⟨(R (R (R Z3316 u96 96) u112 112) u124 124),(R Z7611 u64 64),(R (R (R Z3316 u96 96) u112 112) u124 124),(R (R (R Z3316 u96 96) u112 112) u124 124)⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4652 u112 112) u114 114),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u1 Z1672 1),(R Z5710 u112 112),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R (R Z2713 u114 114) u124 124),Z6973,(R (R Z2713 u114 114) u124 124),(R (R Z2713 u114 114) u124 124)⟩,⟨Z3603,(R Z7805 u47 47),Z3603,Z3603⟩⟩,⟨⟨Z938,(R (R Z5236 u32 32) u96 96),Z938,Z938⟩,⟨Z1928,(R Z6061 u94 94),Z1928,Z1928⟩,⟨(R u117 Z2846 117),(R Z7161 u74 74),(R u117 Z2846 117),(R u117 Z2846 117)⟩,Z3826⟩,⟨⟨Z1132,(R (R Z5485 u91 91) u124 124),Z1132,Z1132⟩,⟨(R u121 Z2126 121),(R Z6446 u64 64),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u57 Z2956 57),(R Z7432 u80 80),(R u57 Z2956 57),(R u57 Z2956 57)⟩,Z4238⟩⟩,⟨⟨⟨(R u68 Z171 68),(R (R Z4465 u32 32) u96 96),(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1367,(R (R (R Z5629 u32 32) u96 96) u124 124),Z1367,Z1367⟩,⟨(R (R (R Z2477 u46 46) u47 47) u64 64),(R (R Z6788 u70 70) u80 80),(R (R (R Z2477 u46 46) u47 47) u64 64),(R (R (R Z2477 u46 46) u47 47) u64 64)⟩,⟨Z3378,Z7655,Z3378,Z3378⟩⟩,⟨⟨(R u4 Z548 4),(R Z4700 u124 124),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R (R Z1763 u102 102) u114 114),(R (R Z5776 u114 114) u124 124),(R (R Z1763 u102 102) u114 114),(R (R Z1763 u102 102) u114 114)⟩,⟨(R u53 Z2735 53),(R Z7013 u47 47),(R u53 Z2735 53),(R u53 Z2735 53)⟩,⟨Z3677,(R Z7842 u64 64),Z3677,Z3677⟩⟩,⟨⟨(R u4 Z986 4),Z5305,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z2008,(R Z6150 u74 74),Z2008,Z2008⟩,⟨Z2899,(R Z7212 u47 47),Z2899,Z2899⟩,Z3863⟩,⟨⟨Z1166,(R (R Z5517 u32 32) u96 96),Z1166,Z1166⟩,⟨Z2176,Z6513,Z2176,Z2176⟩,⟨(R u121 Z3036 121),(R Z7461 u80 80),(R u121 Z3036 121),(R u121 Z3036 121)⟩,(R Z4314 u91 91)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26164 ok26164)
