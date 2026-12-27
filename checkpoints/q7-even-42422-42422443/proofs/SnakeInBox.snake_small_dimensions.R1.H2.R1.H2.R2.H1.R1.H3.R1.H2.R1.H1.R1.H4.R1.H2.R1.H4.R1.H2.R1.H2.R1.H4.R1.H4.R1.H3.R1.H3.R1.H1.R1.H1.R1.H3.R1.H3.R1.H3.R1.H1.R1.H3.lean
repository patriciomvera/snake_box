import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1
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
private def s18816 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 1135009369000722460) (lf 90117) (lf 90117)) (node (lf 12416524453) (lf 138546787516506) (lf 12416524453) (lf 12416524453)) (lf 8781650092566125297806) (lf 3457327)) (node (node (lf 13624254603) (lf 86869875015710) (lf 13624254603) (lf 13624254603)) (node (lf 3691421747) (lf 140748226936846) (lf 3691421747) (lf 3691421747)) (lf 8389402709) (lf 3539315)) (node (node (lf 47830836387863) (lf 95663954772014) (lf 47830836387863) (lf 47830836387863)) (node (lf 1564735) (lf 140748227035162) (lf 1564735) (lf 1564735)) (lf 893003) (lf 1026919680013271092)) (node (node (lf 105014166282395) (lf 102261024538682) (lf 105014166282395) (lf 105014166282395)) (node (lf 5436416069) (lf 1153024869840420902) (lf 5436416069) (lf 5436416069)) (lf 15638143161) (lf 918821190502694940))) (node (node (node (lf 1597579) (lf 116554273030172) (lf 1597579) (lf 1597579)) (node (lf 26941055131685) (lf 1153002877862707212) (lf 26941055131685) (lf 26941055131685)) (lf 6107603027) (lf 3522881)) (node (node (lf 43432789811215) (lf 98963563118636) (lf 43432789811215) (lf 43432789811215)) (node (lf 101167217803412) (lf 8191048004439824875540) (lf 101167217803412) (lf 101167217803412)) (lf 53332690001951) (lf 3539327)) (node (node (lf 5973155865) (lf 954862083492184116) (lf 5973155865) (lf 5973155865)) (node (lf 69823216672799) (lf 972868789715271718) (lf 69823216672799) (lf 69823216672799)) (lf 7584194661) (lf 102263641997370)) (node (node (lf 8191210140077751713934) (lf 112156226535500) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 1663051) (lf 7305766433879904206896) (lf 1663051) (lf 1663051)) (lf 14093884496544365527102) (lf 125351036813340))) (node (node (node (lf 319495) (lf 125351037239324) (lf 319495) (lf 319495)) (node (lf 105015240155307) (lf 6936714439023520940044) (lf 105015240155307) (lf 105015240155307)) (lf 52232641372183) (lf 3178833)) (node (node (lf 3288473613) (lf 116554675683372) (lf 3288473613) (lf 3288473613)) (node (lf 1531963) (lf 1153024868632461332) (lf 1531963) (lf 1531963)) (lf 1826974) (lf 6845333509)) (node (node (lf 50029859659795) (lf 102261024309302) (lf 50029859659795) (lf 50029859659795)) (node (lf 13356277955) (lf 999902482107449404) (lf 13356277955) (lf 13356277955)) (lf 8523735143) (lf 116557158940756)) (node (node (lf 88255274414891845003001860) (lf 113258154082382) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 130306155323589) (lf 1153025970560024632) (lf 130306155323589) (lf 130306155323589)) (lf 3260685) (lf 98959670804508))) (node (node (node (lf 1384581) (lf 837756396002263070) (lf 1384581) (lf 1384581)) (node (lf 8781505959233624260750) (lf 1153029266142167052) (lf 8781505959233624260750) (lf 8781505959233624260750)) (lf 14564368585) (lf 3514795)) (node (node (lf 1812127763) (lf 8456634412) (lf 1812127763) (lf 1812127763)) (node (lf 4094124061) (lf 1153018271696814102) (lf 4094124061) (lf 4094124061)) (lf 130307766132901) (lf 102263641554988)) (node (node (lf 4093878299) (lf 125351037239350) (lf 4093878299) (lf 4093878299)) (node (lf 8412670172896167501956) (lf 140751985180760) (lf 8412670172896167501956) (lf 8412670172896167501956)) (lf 13651140117477859147826) (lf 125353251864672)) (node (node (lf 1384489) (lf 6443188310) (lf 1384489) (lf 1384489)) (node (lf 122609573945547) (lf 1153035866970128452) (lf 122609573945547) (lf 122609573945547)) (lf 3293463) (lf 5771804700)))) (node (node (node (node (lf 286731) (lf 112155958018076) (lf 286731) (lf 286731)) (node (lf 15637881001) (lf 125352782102624) (lf 15637881001) (lf 15637881001)) (lf 53331750412365) (lf 3473719)) (node (node (lf 11476885643) (lf 86869875048478) (lf 11476885643) (lf 11476885643)) (node (lf 31339638579221) (lf 7674638246268285353998) (lf 31339638579221) (lf 31339638579221)) (lf 8389402653) (lf 3219847)) (node (node (lf 84023517438318590189256710) (lf 95665968070702) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 8523341883) (lf 7010591495007622332442) (lf 8523341883) (lf 8523341883)) (lf 909355) (lf 116557158711350)) (node (node (lf 122606352326807) (lf 102262098313274) (lf 122606352326807) (lf 122606352326807)) (node (lf 7047094345) (lf 8191327237512327004198) (lf 7047094345) (lf 7047094345)) (lf 1007707) (lf 1134993975837704220))) (node (node (node (lf 7158066364012550996100) (lf 116556688949276) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 90673421184014633310388236) (lf 738678309214519308) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (lf 5973385285) (lf 3227973)) (node (node (lf 81605370723245044522893318) (lf 138546787041324) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 31339772698647) (lf 828750302298963988) (lf 31339772698647) (lf 31339772698647)) (lf 52232909938767) (lf 98959536390149)) (node (node (lf 14563877015) (lf 98962489688116) (lf 14563877015) (lf 14563877015)) (node (lf 12819316894) (lf 846773497706807344) (lf 12819316894) (lf 12819316894)) (lf 8389501029) (lf 112159246516300)) (node (node (lf 10805821584) (lf 112157702963276) (lf 10805821584) (lf 10805821584)) (node (lf 13758980291) (lf 1153025970023153712) (lf 13758980291) (lf 13758980291)) (lf 3416479) (lf 8456077340))) (node (node (node (lf 1368199) (lf 8456503324) (lf 1368199) (lf 1368199)) (node (lf 131403519221927) (lf 7010555458514021908492) (lf 131403519221927) (lf 131403519221927)) (lf 12617996333166656798742) (lf 3178841)) (node (node (lf 10805715087) (lf 8456421420) (lf 10805715087) (lf 10805715087)) (node (lf 94905178124557991190806554) (lf 1153025968144105492) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (lf 6510338129) (lf 138547525812252)) (node (node (lf 102815008776339) (lf 112156629106742) (lf 102815008776339) (lf 102815008776339)) (node (lf 1613893) (lf 999903581619077182) (lf 1613893) (lf 1613893)) (lf 8523735087) (lf 8926396502)) (node (node (lf 8412526037914533249156) (lf 113257214640206) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 936861435992506508) (lf 1153043562746331192) (lf 936861435992506508) (lf 936861435992506508)) (lf 3244303) (lf 98961818288156))) (node (node (node (lf 1646737) (lf 86868264140830) (lf 1646737) (lf 1646737)) (node (lf 62125695688749) (lf 1153043559793541132) (lf 62125695688749) (lf 62125695688749)) (lf 104576584825607806998102042) (lf 3309929)) (node (node (lf 1220629) (lf 95663551856686) (lf 1220629) (lf 1220629)) (node (lf 4094074925) (lf 1153025968278323222) (lf 4094074925) (lf 4094074925)) (lf 127558718357668) (lf 8926216236)) (node (node (lf 1302559) (lf 125351842578486) (lf 1302559) (lf 1302559)) (node (lf 98531217785703672605851654) (lf 6789149506826970382372) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 7852564565) (lf 138547525812320)) (node (node (lf 7046766631) (lf 7516979286) (lf 7046766631) (lf 7046766631)) (node (lf 114912858267791) (lf 1153043563685855302) (lf 114912858267791) (lf 114912858267791)) (lf 3277083) (lf 6845546524)))) (node (node (node (node (lf 1138821) (lf 1135019264605519900) (lf 1138821) (lf 1138821)) (node (lf 3959791659) (lf 138546787516512) (lf 3959791659) (lf 3959791659)) (lf 101553310987325458780586000) (lf 3359035)) (node (node (lf 42334217805837) (lf 86869875097630) (lf 42334217805837) (lf 42334217805837)) (node (lf 93091568025196665124454420) (lf 1153025967741452302) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (lf 8389238813) (lf 3441021)) (node (node (lf 83573018345606) (lf 1135002771931398190) (lf 83573018345606) (lf 83573018345606)) (node (lf 4228243487) (lf 8191210137324945391642) (lf 4228243487) (lf 4228243487)) (lf 1958125) (lf 8926265398)) (node (node (lf 122606218076303) (lf 102261427273786) (lf 122606218076303) (lf 122606218076303)) (node (lf 14564270279) (lf 1153022671488221232) (lf 14564270279) (lf 14564270279)) (lf 141304224653501) (lf 3624239132))) (node (node (node (lf 565253) (lf 6845808668) (lf 565253) (lf 565253)) (node (lf 26941189349415) (lf 846764700271607820) (lf 26941189349415) (lf 26941189349415)) (lf 119311307415701) (lf 3162439)) (node (node (lf 6420178585566483398790) (lf 1135009369000722476) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 3825655861) (lf 140748226986004) (lf 3825655861) (lf 3825655861)) (lf 52232909873183) (lf 9060139036)) (node (node (lf 12416458905) (lf 1026919677798645812) (lf 12416458905) (lf 12416458905)) (node (lf 4094107697) (lf 999895885037682736) (lf 4094107697) (lf 4094107697)) (lf 16980484325) (lf 113258758062158)) (node (node (lf 2617548835) (lf 112157031923788) (lf 2617548835) (lf 2617548835)) (node (lf 1679437) (lf 8191291214212866113584) (lf 1679437) (lf 1679437)) (lf 3178761) (lf 918829986595848220))) (node (node (node (lf 598057) (lf 8456552476) (lf 598057) (lf 598057)) (node (lf 105015105904783) (lf 8191183108030599725068) (lf 105015105904783) (lf 105015105904783)) (lf 53332287348809) (lf 3359067)) (node (node (lf 11879456909) (lf 7516930092) (lf 11879456909) (lf 11879456909)) (node (lf 104466222637226) (lf 828750302433181718) (lf 104466222637226) (lf 104466222637226)) (lf 827491) (lf 86870479028254)) (node (node (lf 102265185853586) (lf 6040502326) (lf 102265185853586) (lf 102265185853586)) (node (lf 117111747289283) (lf 1044943975939375174) (lf 117111747289283) (lf 117111747289283)) (lf 13577312605488510992432) (lf 125353251864666)) (node (node (lf 88858040197222780681601030) (lf 113258154295374) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 1062963875027648652) (lf 1153035866433257532) (lf 1062963875027648652) (lf 1062963875027648652)) (lf 3195157) (lf 98962892029980))) (node (node (node (lf 7379454317793767374980) (lf 837756400565698590) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 7583703085) (lf 1153003977508569102) (lf 7583703085) (lf 7583703085)) (lf 6510305309) (lf 3375473)) (node (node (lf 83418980840614172431630340) (lf 837765194645454894) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 8389107757) (lf 1153043560464629782) (lf 8389107757) (lf 8389107757)) (lf 1908841) (lf 9060614188)) (node (node (lf 34636696870927) (lf 918836585008037946) (lf 34636696870927) (lf 34636696870927)) (node (lf 109964519030918) (lf 7231952429390097743908) (lf 109964519030918) (lf 109964519030918)) (lf 2105561) (lf 1135032459349426276)) (node (node (lf 3825606697) (lf 138546921832534) (lf 3825606697) (lf 3825606697)) (lf 122609439695047) (lf 3309861) (lf 918836583665713180)))) (node (node (node (node (lf 1335431) (lf 113257214492700) (lf 1335431) (lf 1335431)) (node (lf 12550791339) (lf 720654015100207116) (lf 12550791339) (lf 12550791339)) (lf 941365585509941392) (lf 3522875)) (node (node (lf 918813498284261508) (lf 95665028186156) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 103915996881045) (lf 8191327224318187470862) (lf 103915996881045) (lf 103915996881045)) (lf 69825498701915) (lf 3408255)) (node (node (lf 3825410071) (lf 918833286070501428) (lf 3825410071) (lf 3825410071)) (node (lf 69823216705591) (lf 828752502127525924) (lf 69823216705591) (lf 69823216705591)) (lf 1958059) (lf 954865384510095418)) (node (node (lf 7010483411371519295630) (lf 927853679464792140) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 15638012101) (lf 7969840213335401267248) (lf 15638012101) (lf 15638012101)) (lf 16980476092) (lf 116553870049308))) (node (node (node (lf 1613957) (lf 6443188252) (lf 1613957) (lf 1613957)) (node (lf 34637770711055) (lf 972865489838211084) (lf 34637770711055) (lf 34637770711055)) (lf 14295793812) (lf 3342663)) (node (node (lf 1187857) (lf 112157702848556) (lf 1187857) (lf 1187857)) (node (lf 11511025036863824265240) (lf 7010555462912068419604) (lf 11511025036863824265240) (lf 11511025036863824265240)) (lf 69825364353055) (lf 116557158711324)) (node (node (lf 32437673631771) (lf 98964503003188) (lf 32437673631771) (lf 32437673631771)) (node (lf 175926021652528) (lf 972878685319921720) (lf 175926021652528) (lf 175926021652528)) (lf 7584211047) (lf 113258758275150)) (node (node (lf 11476983971) (lf 112158642667596) (lf 11476983971) (lf 11476983971)) (node (lf 5436448781) (lf 1153043562209460272) (lf 5436448781) (lf 5436448781)) (lf 3293449) (lf 1026916379263352860))) (node (node (node (lf 1384583) (lf 837756396002181150) (lf 1384583) (lf 1384583)) (node (lf 8781505959783715651750) (lf 7969849200743446724620) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 103971162662587912732344344) (lf 3244383)) (node (node (lf 14027202705) (lf 7516979244) (lf 14027202705) (lf 14027202705)) (node (lf 104466155389082) (lf 140748227002390) (lf 104466155389082) (lf 104466155389082)) (lf 107598678076773038304280644) (lf 95666571690028)) (node (node (lf 33537051025429) (lf 6443188278) (lf 33537051025429) (lf 33537051025429)) (node (lf 7822338331541218279556) (lf 1044949473497514064) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 958547) (lf 9060614234)) (node (node (lf 783718705347707014) (lf 116556688998484) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 52232238784527) (lf 8191291221909447508030) (lf 52232238784527) (lf 52232238784527)) (lf 3162391) (lf 102258474139676))) (node (node (node (lf 1812062219) (lf 954849988461625374) (lf 1812062219) (lf 1812062219)) (node (lf 97318457376912) (lf 855771899660582926) (lf 97318457376912) (lf 97318457376912)) (lf 8389353549) (lf 3506545)) (node (node (lf 954846693886673028) (lf 918829989012013102) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 139100906021045) (lf 846764701211131930) (lf 139100906021045) (lf 139100906021045)) (lf 15638241481) (lf 95666572230702)) (node (node (lf 52231030431767) (lf 927843785336537146) (lf 52231030431767) (lf 52231030431767)) (node (lf 4899528773) (lf 6936768496512700645414) (lf 4899528773) (lf 4899528773)) (lf 1777849) (lf 86864371630108)) (node (node (lf 11879653543) (lf 8456503386) (lf 11879653543) (lf 11879653543)) (lf 131406606491791) (lf 3326247) (lf 102261024309276))))) (node (node (node (node (node (lf 90119) (lf 102263037575196) (lf 90119) (lf 90119)) (node (lf 15637749925) (lf 8456634458) (lf 15637749925) (lf 15637749925)) (lf 8781650092566125265038) (lf 3424565)) (node (node (lf 10403045515) (lf 86867861782558) (lf 10403045515) (lf 10403045515)) (node (lf 3959857203) (lf 1153012773601722382) (lf 3959857203) (lf 3959857203)) (lf 6510256157) (lf 3252619)) (node (node (lf 47830836371475) (lf 95663954804782) (lf 47830836371475) (lf 47830836371475)) (node (lf 4228341815) (lf 6936768489915630878746) (lf 4228341815) (lf 4228341815)) (lf 892971) (lf 98964972896308)) (node (node (lf 122606352326811) (lf 102263037804602) (lf 122606352326811) (lf 122606352326811)) (node (lf 5973286981) (lf 7969849215037097885734) (lf 5973286981) (lf 5973286981)) (lf 140753059381432) (lf 86867458637852))) (node (node (node (lf 1335443) (lf 116554675683356) (lf 1335443) (lf 1335443)) (node (lf 26941055082509) (lf 720660612170072076) (lf 26941055082509) (lf 26941055082509)) (lf 6107619411) (lf 3547567)) (node (node (lf 81604190059559036492267526) (lf 6040240172) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 103366241058964) (lf 1153006176934510612) (lf 103366241058964) (lf 103366241058964)) (lf 69825498701903) (lf 2953019397)) (node (node (lf 10268893333) (lf 98962087002164) (lf 10268893333) (lf 10268893333)) (node (lf 69823216607263) (lf 999890387479543846) (lf 69823216607263) (lf 69823216607263)) (lf 8389533805) (lf 1135009369605242938)) (node (node (lf 88521290481808) (lf 112156629188684) (lf 88521290481808) (lf 88521290481808)) (node (lf 6107537483) (lf 7674701315354766327856) (lf 6107537483) (lf 6107537483)) (lf 14093884496544365527102) (lf 6845464604))) (node (node (node (lf 581639) (lf 6845890588) (lf 581639) (lf 581639)) (node (lf 97318524510351) (lf 7231862344203410636812) (lf 97318524510351) (lf 97318524510351)) (lf 12617996333166656897094) (lf 3244369)) (node (node (lf 5435957261) (lf 1135023662652096556) (lf 5435957261) (lf 5435957261)) (node (lf 94905178124558541550665770) (lf 7674701299961603538964) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (lf 14966964382) (lf 8926314524)) (node (node (lf 50031738740763) (lf 1135009369000722486) (lf 50031738740763) (lf 50031738740763)) (node (lf 13624713411) (lf 140750106132540) (lf 13624713411) (lf 13624713411)) (lf 7449927759) (lf 1135023663256404052)) (node (node (lf 125906229436579) (lf 113256140849230) (lf 125906229436579) (lf 125906229436579)) (node (lf 114912724033677) (lf 8560172056890246201400) (lf 114912724033677) (lf 114912724033677)) (lf 3326221) (lf 918833285130780700))) (node (node (node (lf 1646725) (lf 918821190502891550) (lf 1646725) (lf 1646725)) (node (lf 1450033) (lf 8191291194421656813580) (lf 1450033) (lf 1450033)) (lf 14564368537) (lf 3391845)) (node (node (lf 10134659219) (lf 138546921832492) (lf 10134659219) (lf 10134659219)) (node (lf 8389107771) (lf 1153022669743390742) (lf 8389107771) (lf 8389107771)) (lf 128108474179749) (lf 112159112134700)) (node (node (lf 1946329101) (lf 7516979254) (lf 1946329101) (lf 1946329101)) (node (lf 1630279) (lf 1044957170078908510) (lf 1630279) (lf 1630279)) (lf 8389566565) (lf 6845890565)) (node (node (lf 2751782949) (lf 7516930134) (lf 2751782949) (lf 2751782949)) (node (lf 114912858300559) (lf 8191291226307494019142) (lf 114912858300559) (lf 114912858300559)) (lf 3326231) (lf 6040240156)))) (node (node (node (node (lf 548875) (lf 112156226453532) (lf 548875) (lf 548875)) (node (lf 1400875) (lf 7517028448) (lf 1400875) (lf 1400875)) (lf 62127843434573) (lf 3211577)) (node (node (lf 13624369291) (lf 86868264484894) (lf 13624369291) (lf 13624369291)) (node (lf 31339638464533) (lf 1153018271159943182) (lf 31339638464533) (lf 31339638464533)) (lf 8389304397) (lf 3375485)) (node (node (lf 84023517546404981246148614) (lf 95665028595758) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 4228309039) (lf 1153024869035114522) (lf 4228309039) (lf 4228309039)) (lf 811051) (lf 8926183478)) (node (node (lf 105014166282383) (lf 1135009369000984634) (lf 105014166282383) (lf 105014166282383)) (node (lf 7047159881) (lf 1153043561538371622) (lf 7047159881) (lf 7047159881)) (lf 1007675) (lf 86869874556956))) (node (node (node (lf 106501) (lf 6040502300) (lf 106501) (lf 106501)) (node (lf 90673421238059478307651596) (lf 747685508469276684) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (lf 5973385237) (lf 3260741)) (node (node (lf 113810124972175) (lf 102260621656108) (lf 113810124972175) (lf 113810124972175)) (node (lf 34638307581975) (lf 846764700808478740) (lf 34638307581975) (lf 34638307581975)) (lf 69825364451415) (lf 98964972404764)) (node (node (lf 10805780629) (lf 98963563429940) (lf 10805780629) (lf 10805780629)) (node (lf 12819218590) (lf 855780696961564720) (lf 12819218590) (lf 12819218590)) (lf 7315693613) (lf 1026932874152804428)) (node (node (lf 88521290481808) (lf 1135019264605634636) (lf 88521290481808) (lf 88521290481808)) (node (lf 13758980235) (lf 7674728336952530599984) (lf 13758980235) (lf 13758980235)) (lf 3514795) (lf 810743593928343580))) (node (node (node (lf 1630343) (lf 125351842578460) (lf 1630343) (lf 1630343)) (node (lf 105015240155279) (lf 7231916387398939181068) (lf 105015240155279) (lf 105015240155279)) (lf 12617996332616565440534) (lf 3211609)) (node (node (lf 11879456911) (lf 6443188268) (lf 11879456911) (lf 11879456911)) (node (lf 105016045559963) (lf 720660612841160726) (lf 105016045559963) (lf 105016045559963)) (lf 53332690018385) (lf 9060728860)) (node (node (lf 102815008776331) (lf 113255738097718) (lf 102815008776331) (lf 102815008776331)) (node (lf 97926090784102505085681668) (lf 140750240350270) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (lf 16040714415) (lf 9060728918)) (node (node (lf 1026919682161262724) (lf 1135020364117311566) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 8707800064226900869260) (lf 1153025970828460092) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 3260687) (lf 98962086723612))) (node (node (node (lf 1384601) (lf 86869874753566) (lf 1384601) (lf 1384601)) (node (lf 7583703087) (lf 720657313769357326) (lf 7583703087) (lf 7583703087)) (lf 6510305365) (lf 3342697)) (node (node (lf 46732801187861) (lf 95663954509870) (lf 46732801187861) (lf 46732801187861)) (node (lf 4094074909) (lf 8191246163922941165590) (lf 4094074909) (lf 4094074909)) (lf 129757741613220) (lf 6040158215)) (node (node (lf 17044242358287) (lf 138546921832502) (lf 17044242358287) (lf 17044242358287)) (node (lf 98531217821732469624815622) (lf 6936768495413189017636) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 7852564533) (lf 8926511200)) (node (node (lf 3288670245) (lf 138546787385430) (lf 3288670245) (lf 3288670245)) (node (lf 131406606508239) (lf 8191327260602071187536) (lf 131406606508239) (lf 131406606508239)) (lf 3490079) (lf 7516635164)))) (node (node (node (node (lf 1204357) (lf 112158642372636) (lf 1204357) (lf 1204357)) (node (lf 3959808043) (lf 8456634464) (lf 3959808043) (lf 3959808043)) (lf 101553901283135817486237712) (lf 3391803)) (node (node (lf 81000833945388945089052676) (lf 918829986595848236) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 103916265447589) (lf 1153030365788028942) (lf 103916265447589) (lf 103916265447589)) (lf 1826911) (lf 3473789)) (node (node (lf 86871620378758) (lf 95665968250926) (lf 86871620378758) (lf 86871620378758)) (node (lf 8523341871) (lf 8191291202118238208026) (lf 8523341871) (lf 8523341871)) (lf 1941707) (lf 125353251864630)) (node (node (lf 122608365592731) (lf 102262098362426) (lf 122608365592731) (lf 122608365592731)) (node (lf 15638012103) (lf 7231970450385677025328) (lf 15638012103) (lf 15638012103)) (lf 17181941996) (lf 102258474057756))) (node (node (node (lf 1155205) (lf 7516897308) (lf 1155205) (lf 1155205)) (node (lf 34637904994343) (lf 855771899526365196) (lf 34637904994343) (lf 34637904994343)) (lf 14497259716) (lf 3211591)) (node (node (lf 7600770206283894702214) (lf 112155958018092) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 31339772813353) (lf 6493992585651732906004) (lf 31339772813353) (lf 31339772813353)) (lf 69825364451359) (lf 102263641554972)) (node (node (lf 14563942553) (lf 98962892390452) (lf 14563942553) (lf 14563942553)) (node (lf 1441185969646010416) (lf 140749300826160) (lf 1441185969646010416) (lf 1441185969646010416)) (lf 15906676941) (lf 113258758094926)) (node (node (lf 2885984291) (lf 112157703012428) (lf 2885984291) (lf 2885984291)) (node (lf 44535388921869) (lf 1153035865627951152) (lf 44535388921869) (lf 44535388921869)) (lf 3211529) (lf 927837185984806940))) (node (node (node (lf 79791760605869320014184452) (lf 138546787516444) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 131404458746023) (lf 1153022669072302092) (lf 131404458746023) (lf 131404458746023)) (lf 53332287348761) (lf 3391835)) (node (node (lf 14026940557) (lf 138546787336236) (lf 14026940557) (lf 14026940557)) (node (lf 104466222637210) (lf 855771900197453846) (lf 104466222637210) (lf 104466222637210)) (lf 843875) (lf 86870479208478)) (node (node (lf 102265185853578) (lf 6443155510) (lf 102265185853578) (lf 102265185853578)) (node (lf 125907840311491) (lf 140750777221190) (lf 125907840311491) (lf 125907840311491)) (lf 13577312605488510795824) (lf 125353386082394)) (node (node (lf 88859811084653856798556166) (lf 116554675732564) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1695823) (lf 1153040264479834172) (lf 1695823) (lf 1695823)) (lf 3227925) (lf 98963563118620))) (node (node (node (lf 1138699) (lf 927828390697353246) (lf 1138699) (lf 1138699)) (node (lf 7583703081) (lf 720660612304289806) (lf 7583703081) (lf 7583703081)) (lf 6107603021) (lf 3408241)) (node (node (lf 117110136283283) (lf 837765196658720814) (lf 117110136283283) (lf 117110136283283)) (node (lf 8389107741) (lf 738678310154043418) (lf 8389107741) (lf 8389107741)) (lf 62129454243941) (lf 138547391594540)) (node (node (lf 52228882915343) (lf 918836586081779770) (lf 52228882915343) (lf 52228882915343)) (node (lf 113263121064070) (lf 1153024869706203172) (lf 113263121064070) (lf 113263121064070)) (lf 2105529) (lf 138547391594608)) (node (node (lf 7046832169) (lf 125351037239386) (lf 7046832169) (lf 7046832169)) (lf 122609439694991) (lf 3227943) (lf 927843783054671900)))) (node (node (node (node (lf 1597575) (lf 1135020364117164060) (lf 1597575) (lf 1597575)) (node (lf 11745452171) (lf 1152999579327774732) (lf 11745452171) (lf 11745452171)) (lf 114912791199888) (lf 3350935)) (node (node (lf 112159649513604) (lf 1135002771930857516) (lf 112159649513604) (lf 112159649513604)) (node (lf 846777897163456660) (lf 1153043559927758862) (lf 846777897163456660) (lf 846777897163456660)) (lf 53332690034719) (lf 3441023)) (node (node (lf 5972893719) (lf 918833286473154612) (lf 5972893719) (lf 5972893719)) (node (lf 69823216705583) (lf 999889287967916068) (lf 69823216705583) (lf 69823216705583)) (lf 1663147) (lf 102263507599418)) (node (node (lf 8191075032088930599054) (lf 927853679867445324) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 14564335817) (lf 8191201142220318539824) (lf 14564335817) (lf 14564335817)) (lf 1720444884832075870) (lf 5771722780))) (node (node (node (lf 1105927) (lf 7516930076) (lf 1105927) (lf 1105927)) (node (lf 91277957943850287122169894) (lf 999887087602483212) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (lf 52232775721031) (lf 3440975)) (node (node (lf 1140973581) (lf 113255738097708) (lf 1140973581) (lf 1140973581)) (node (lf 12416622761) (lf 1153018271562596372) (lf 12416622761) (lf 12416622761)) (lf 105784551419033653416149022) (lf 9060433948)) (node (node (lf 50029859676187) (lf 1026919678603984948) (lf 50029859676187) (lf 50029859676187)) (node (lf 175925887434800) (lf 999900283084193848) (lf 175925887434800) (lf 175925887434800)) (lf 8523751535) (lf 113258758389838)) (node (node (lf 1351717) (lf 113255738163278) (lf 1351717) (lf 1351717)) (node (lf 5167947789) (lf 1153049059767681072) (lf 5167947789) (lf 5167947789)) (lf 3326217) (lf 95665028186140))) (node (node (node (lf 1646727) (lf 86867458752542) (lf 1646727) (lf 1646727)) (node (lf 8781442908838841073806) (lf 8191210129628363997196) (lf 8781442908838841073806) (lf 8781442908838841073806)) (lf 12691760790363645214744) (lf 3318163)) (node (node (lf 1204243) (lf 138546787385388) (lf 1204243) (lf 1204243)) (node (lf 1548349) (lf 1153012774138593302) (lf 1548349) (lf 1548349)) (lf 107598678076773038304280612) (lf 98964972404780)) (node (node (lf 1946378261) (lf 7516930102) (lf 1946378261) (lf 1946378261)) (node (lf 8412634141899923931268) (lf 140751448309840) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 958515) (lf 138547525812314)) (node (node (lf 92370185240710) (lf 116555749523540) (lf 92370185240710) (lf 92370185240710)) (node (lf 52232104501263) (lf 8560262132181328658494) (lf 52232104501263) (lf 52232104501263)) (lf 3211543) (lf 112155286749212))) (node (node (node (lf 9597722763) (lf 954849988864278558) (lf 9597722763) (lf 9597722763)) (node (lf 11879694480) (lf 936836692953399310) (lf 11879694480) (lf 11879694480)) (lf 6107537437) (lf 3539313)) (node (node (lf 954862087049461892) (lf 954858784554647598) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 12685099188) (lf 855771900465889306) (lf 12685099188) (lf 12685099188)) (lf 15638241449) (lf 954862085975212084)) (node (node (lf 10551960982613777399830) (lf 954865381624414266) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 5436416071) (lf 7010555472807673069606) (lf 5436416071) (lf 5436416071)) (lf 17248887001) (lf 810734797835190300)) (node (node (lf 12416524455) (lf 125351842578522) (lf 12416524455) (lf 12416524455)) (lf 8781650092566125297862) (lf 3375405) (lf 1026922976333217820))))) (node (node (node (node (node (lf 548871) (lf 927853678659469340) (lf 548871) (lf 548871)) (node (lf 12416589993) (lf 138546921832538) (lf 12416589993) (lf 12416589993)) (lf 8781650092016033906830) (lf 3522869)) (node (node (lf 11476787339) (lf 86868935524382) (lf 11476787339) (lf 11476787339)) (node (lf 3959873587) (lf 6936768483318561112078) (lf 3959873587) (lf 3959873587)) (lf 8389402701) (lf 3449251)) (node (node (lf 47832447049751) (lf 95665028546606) (lf 47832447049751) (lf 47832447049751)) (node (lf 4228341807) (lf 7010555466210603302938) (lf 4228341807) (lf 4228341807)) (lf 909411) (lf 1135006071070359604)) (node (node (lf 88521357582479) (lf 102261024571450) (lf 88521357582479) (lf 88521357582479)) (node (lf 7047028805) (lf 1153025969352065062) (lf 7047028805) (lf 7047028805)) (lf 1024123) (lf 86867861291036))) (node (node (node (lf 1597587) (lf 116555749425180) (lf 1597587) (lf 1597587)) (node (lf 90671650296583557193433100) (lf 8191048000041778364428) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (lf 1744981) (lf 3178821)) (node (node (lf 81605370651179753903570950) (lf 6442893356) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 34638441930791) (lf 738678309751390228) (lf 34638441930791) (lf 34638441930791)) (lf 53332689936415) (lf 8925839388)) (node (node (lf 10805780631) (lf 98962489655348) (lf 10805780631) (lf 10805780631)) (node (lf 105015911243935) (lf 140748629737510) (lf 105015911243935) (lf 105015911243935)) (lf 7584194637) (lf 927853682484691020)) (node (node (lf 88521290481808) (lf 112157702930508) (lf 88521290481808) (lf 88521290481808)) (node (lf 6107553867) (lf 7969849220534656024624) (lf 6107553867) (lf 6107553867)) (lf 2105596) (lf 7516553244))) (node (node (node (lf 1171591) (lf 7516979228) (lf 1171591) (lf 1171591)) (node (lf 105015240155303) (lf 8191093036038052151308) (lf 105015240155303) (lf 105015240155303)) (lf 12617996333166656897046) (lf 3424599)) (node (node (lf 5436219409) (lf 6040502316) (lf 5436219409) (lf 5436219409)) (node (lf 94905178124558541550665754) (lf 7969849205141493235732) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 14966964382) (lf 7516422149)) (node (node (lf 85231410240267290920763402) (lf 102263037575222) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 13624729795) (lf 936853186835775550) (lf 13624729795) (lf 13624729795)) (lf 7449927727) (lf 8926216278)) (node (node (lf 810740302977712260) (lf 113257214591054) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 130306155323533) (lf 8191291218610912624696) (lf 130306155323533) (lf 130306155323533)) (lf 3162383) (lf 927840484519739420))) (node (node (node (lf 1253521) (lf 86867861487646) (lf 1253521) (lf 1253521)) (node (lf 26941189365801) (lf 1153035863212032012) (lf 26941189365801) (lf 26941189365801)) (lf 119311240331416) (lf 3457381)) (node (node (lf 10403094675) (lf 810743596478529582) (lf 10403094675) (lf 10403094675)) (node (lf 33539064438813) (lf 1153024868766679062) (lf 33539064438813) (lf 33539064438813)) (lf 129757943210180) (lf 116557158711340)) (node (node (lf 4093878293) (lf 138546787385398) (lf 4093878293) (lf 4093878293)) (node (lf 56630687948871) (lf 140752387833950) (lf 56630687948871) (lf 56630687948871)) (lf 8389566549) (lf 8926314592)) (node (node (lf 3288670247) (lf 138546787336278) (lf 3288670247) (lf 3288670247)) (node (lf 122609573945543) (lf 1153035867104346182) (lf 122609573945543) (lf 122609573945543)) (lf 3162395) (lf 6442893340)))) (node (node (node (node (lf 286739) (lf 112156629106716) (lf 286739) (lf 286739)) (node (lf 3154485291) (lf 138546787434592) (lf 3154485291) (lf 3154485291)) (lf 62128917192783) (lf 3277113)) (node (node (lf 7453250302387237781643) (lf 86868935573534) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 93091568025198314593337380) (lf 1153024868229808142) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (lf 5704884253) (lf 3391869)) (node (node (lf 84023517546408279848181766) (lf 1135002771931267118) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 4228309023) (lf 7674701303260138422298) (lf 4228309023) (lf 4228309023)) (lf 614443) (lf 8926216246)) (node (node (lf 122606352326799) (lf 102263037837370) (lf 122606352326799) (lf 122606352326799)) (node (lf 13490512069) (lf 6936804530807277813808) (lf 13490512069) (lf 13490512069)) (lf 2072701) (lf 95660598984732))) (node (node (node (lf 172037) (lf 6443155484) (lf 172037) (lf 172037)) (node (lf 90673421238059478307602444) (lf 792721504743063564) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (lf 48933972254741) (lf 3293509)) (node (node (lf 113811198697611) (lf 102261024309292) (lf 113811198697611) (lf 113811198697611)) (node (lf 11437260579666835947558) (lf 855771900063236116) (lf 11437260579666835947558) (lf 11437260579666835947558)) (lf 52232909938719) (lf 98965106622492)) (node (node (lf 12416393365) (lf 1135006070466101300) (lf 12416393365) (lf 12416393365)) (node (lf 4228358201) (lf 936845490254381104) (lf 4228358201) (lf 4228358201)) (lf 8389500973) (lf 112159112429644)) (node (node (lf 10805772432) (lf 112158642487372) (lf 10805772432) (lf 10805772432)) (node (lf 13893198019) (lf 1153029268558086192) (lf 13893198019) (lf 13893198019)) (lf 3547567) (lf 95661135872028))) (node (node (node (lf 335889) (lf 125352782102556) (lf 335889) (lf 335889)) (node (lf 131404458762415) (lf 7674638245168773726220) (lf 131404458762415) (lf 131404458762415)) (lf 1777753) (lf 3277145)) (node (node (lf 14026940559) (lf 125351037190188) (lf 14026940559) (lf 14026940559)) (node (lf 103916399583387) (lf 747685509140365334) (lf 103916399583387) (lf 103916399583387)) (lf 6510288977) (lf 86870478651422)) (node (node (lf 837756402512576650) (lf 113256140750902) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 97926681079912863791333380) (lf 999906880153960516) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 62129454063665) (lf 8926265434)) (node (node (lf 1026919682362613892) (lf 113258154164302) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 1062963875027697804) (lf 1153029269363392572) (lf 1062963875027697804) (lf 1062963875027697804)) (lf 3326223) (lf 98962489376796))) (node (node (node (lf 1646745) (lf 837756398552432670) (lf 1646745) (lf 1646745)) (node (lf 3288703017) (lf 720658413281001486) (lf 3288703017) (lf 3288703017)) (lf 6510305357) (lf 3457387)) (node (node (lf 83417800140907063963435012) (lf 95665028251694) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 8389107765) (lf 8191291199919214952470) (lf 8389107765) (lf 8389107765)) (lf 57731273252903) (lf 125353251864620)) (node (node (lf 34636696870935) (lf 7600977394952135344186) (lf 34636696870935) (lf 34636696870935)) (node (lf 927851487757353094) (lf 7231916400593078714404) (lf 927851487757353094) (lf 927851487757353094)) (lf 7852433461) (lf 9060728928)) (node (node (lf 3825541157) (lf 8456503382) (lf 3825541157) (lf 3825541157)) (node (lf 122609573945487) (lf 1153043564356943952) (lf 122609573945487) (lf 122609573945487)) (lf 3195173) (lf 138546787041308)))) (node (node (node (node (lf 1138823) (lf 113255469662236) (lf 1138823) (lf 1138823)) (node (lf 3959775267) (lf 138546921832544) (lf 3959775267) (lf 3959775267)) (lf 114912858316945) (lf 3440955)) (node (node (lf 81000834017446539126980612) (lf 95663551791148) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 103916265447573) (lf 8191291195521168441358) (lf 103916265447573) (lf 103916265447573)) (lf 53332690034775) (lf 3359103)) (node (node (lf 1253401) (lf 98962086740020) (lf 1253401) (lf 1253401)) (node (lf 8523341855) (lf 8191327230915257237530) (lf 8523341855) (lf 8523341855)) (lf 1941675) (lf 8926396470)) (node (node (lf 122606218043535) (lf 1135009369001033786) (lf 122606218043535) (lf 122606218043535)) (node (lf 14027399365) (lf 7305757426680649449520) (lf 14027399365) (lf 14027399365)) (lf 140754468831420) (lf 112155286667292))) (node (node (node (lf 1220741) (lf 138546787303452) (lf 1220741) (lf 1220741)) (node (lf 26941189316623) (lf 891800696545394700) (lf 26941189316623) (lf 26941189316623)) (lf 118761551593620) (lf 3227975)) (node (node (lf 7600842263877932630150) (lf 112156226453548) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 3825655849) (lf 6789140490831622602772) (lf 3825655849) (lf 3825655849)) (lf 69825364418639) (lf 112159246352412)) (node (node (lf 14564139161) (lf 98963563479092) (lf 14564139161) (lf 14564139161)) (node (lf 175926021685304) (lf 846777895753318456) (lf 175926021685304) (lf 175926021685304)) (lf 16980484301) (lf 113258758144078)) (node (node (lf 11208532131) (lf 1135019264605683788) (lf 11208532131) (lf 11208532131)) (node (lf 5436448837) (lf 8191327243009885143088) (lf 5436448837) (lf 5436448837)) (lf 3227913) (lf 95663551791132))) (node (node (node (lf 1187975) (lf 8456634396) (lf 1187975) (lf 1187975)) (node (lf 131404458745999) (lf 1153024868095590412) (lf 131404458745999) (lf 131404458745999)) (lf 53332287332425) (lf 3473755)) (node (node (lf 11879587985) (lf 8456454188) (lf 11879587985) (lf 11879587985)) (node (lf 855787295844155546) (lf 972865490509299734) (lf 855787295844155546) (lf 855787295844155546)) (lf 1876069) (lf 86870345105438)) (node (node (lf 102264984453258) (lf 7516897334) (lf 102264984453258) (lf 102264984453258)) (node (lf 125907840344261) (lf 972891879459455056) (lf 125907840344261) (lf 125907840344261)) (lf 13577312605488242360368) (lf 6845841413)) (node (node (lf 88859811120685952419553286) (lf 116555749474388) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 52232238784583) (lf 1153043563014766652) (lf 52232238784583) (lf 52232238784583)) (lf 3277077) (lf 1135006070465789980))) (node (node (node (lf 1006739467) (lf 927828391100006430) (lf 1006739467) (lf 1006739467)) (node (lf 7583703057) (lf 747685508603494414) (lf 7583703057) (lf 7583703057)) (lf 8389353557) (lf 3457393)) (node (node (lf 117110136316053) (lf 918829987535618094) (lf 117110136316053) (lf 117110136316053)) (node (lf 33538661785629) (lf 792721505682587674) (lf 33538661785629) (lf 33538661785629)) (lf 57731273498665) (lf 95666571755566)) (node (node (lf 34636696838159) (lf 918836587021303866) (lf 34636696838159) (lf 34636696838159)) (node (lf 113263053914246) (lf 1153025969217847332) (lf 113263053914246) (lf 113263053914246)) (lf 1908953) (lf 9060728944)) (node (node (lf 7046897705) (lf 7516979290) (lf 7046897705) (lf 7046897705)) (lf 131406606491847) (lf 3260711) (lf 102260353220636)))) (node (node (node (node (lf 1204363) (lf 113258154016796) (lf 1204363) (lf 1204363)) (node (lf 12550758563) (lf 720657313635139596) (lf 12550758563) (lf 12550758563)) (lf 114912791167120) (lf 3375425)) (node (node (lf 112159850864772) (lf 95665967710252) (lf 112159850864772) (lf 112159850864772)) (node (lf 103366442524836) (lf 720658413683654676) (lf 103366442524836) (lf 103366442524836)) (lf 53332690001999) (lf 3473791)) (node (node (lf 3825410069) (lf 918833287546896436) (lf 3825410069) (lf 3825410069)) (node (lf 69823216705567) (lf 828753601639153702) (lf 69823216705567) (lf 69823216705567)) (lf 130857723052202) (lf 102263507648570)) (node (node (lf 8191210140627843104918) (lf 927853681880711244) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 15638077641) (lf 8560136023695180660784) (lf 15638077641) (lf 15638077641)) (lf 1720444884832075838) (lf 6040158236))) (node (node (node (lf 122887) (lf 138546787336220) (lf 122887) (lf 122887)) (node (lf 91277957943850287122169870) (lf 1044923083876270092) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (lf 52232775720983) (lf 3457359)) (node (node (lf 3288473615) (lf 113256140750892) (lf 3288473615) (lf 3288473615)) (node (lf 12416622745) (lf 8560117993903508357140) (lf 12416622745) (lf 12416622745)) (lf 1827022) (lf 9060483100)) (node (node (lf 32437539397651) (lf 102260353220662) (lf 32437539397651) (lf 32437539397651)) (node (lf 1597507) (lf 140749837697080) (lf 1597507) (lf 1597507)) (lf 7584211023) (lf 116557158760532)) (node (node (lf 55528894341157) (lf 113256140816462) (lf 55528894341157) (lf 55528894341157)) (node (lf 114912724082885) (lf 1153024871048380472) (lf 114912724082885) (lf 114912724082885)) (lf 3195149) (lf 1135002771930857500))) (node (node (node (lf 1187973) (lf 86867861405726) (lf 1187973) (lf 1187973)) (node (lf 8781505959783715651726) (lf 1153025967607234572) (lf 8781505959783715651726) (lf 8781505959783715651726)) (lf 12691792317210438467608) (lf 3375457)) (node (node (lf 1543675923) (lf 8456503340) (lf 1543675923) (lf 1543675923)) (node (lf 4094124085) (lf 6936768487716607623190) (lf 4094124085) (lf 4094124085)) (lf 107598678076771388835266596) (lf 8925921324)) (node (node (lf 33537051025421) (lf 138546787336246) (lf 33537051025421) (lf 33537051025421)) (node (lf 8412670170696942895236) (lf 999917875270238296) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 811059) (lf 8926511194)) (node (node (lf 95668787273862) (lf 1135023662652194900) (lf 95668787273862) (lf 95668787273862)) (node (lf 100949364644900102929465414) (lf 1153043563148984382) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (lf 3227927) (lf 113254932594716))) (node (node (node (lf 10403029131) (lf 86867459096606) (lf 10403029131) (lf 10403029131)) (node (lf 97318457376912) (lf 972865489972428814) (lf 97318457376912) (lf 97318457376912)) (lf 8389353501) (lf 3391859)) (node (node (lf 954862087250813060) (lf 954858784957300782) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 16912982202) (lf 972865490777735194) (lf 16912982202) (lf 16912982202)) (lf 128108407095464) (lf 98964972716084)) (node (node (lf 88521357615255) (lf 954865382027067450) (lf 88521357615255) (lf 88521357615255)) (node (lf 5973286983) (lf 1153018272770555942) (lf 5973286983) (lf 5973286983)) (lf 17248886969) (lf 86865042718748)) (node (node (lf 15637749927) (lf 125352782102618) (lf 15637749927) (lf 15637749927)) (lf 8191291231262545068174) (lf 3391789) (lf 102261426962460))))) (node (node (node (node (node (lf 155659) (lf 954875276826345500) (lf 155659) (lf 155659)) (node (lf 15637815465) (lf 1135032458745249888) (lf 15637815465) (lf 15637815465)) (lf 1712209) (lf 3424567)) (node (node (lf 13624270987) (lf 1134993975838195742) (lf 13624270987) (lf 13624270987)) (node (lf 1482805) (lf 7010555459613533536270) (lf 1482805) (lf 1482805)) (lf 6510190621) (lf 3187075)) (node (node (lf 84022336846697872777953286) (lf 1135002771931217966) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 4228341791) (lf 1153018271965249562) (lf 4228341791) (lf 4228341791)) (lf 909387) (lf 112159112134710)) (node (node (lf 105014166282391) (lf 102261427224634) (lf 105014166282391) (lf 105014166282391)) (node (lf 5973352521) (lf 8191291208715307974694) (lf 5973352521) (lf 5973352521)) (lf 1040507) (lf 86868935032860))) (node (node (node (lf 1597603) (lf 1135023662652096540) (lf 1597603) (lf 1597603)) (node (lf 90673421238059478307651620) (lf 1153006176397639692) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 46734814781461) (lf 3195205)) (node (node (lf 81605370723245044590043142) (lf 7516635180) (lf 81605370723245044590043142) (lf 81605370723245044590043142)) (node (lf 34638441930775) (lf 792721505279934484) (lf 34638441930775) (lf 34638441930775)) (lf 69825498701855) (lf 9060057116)) (node (node (lf 12416393367) (lf 98964502921268) (lf 12416393367) (lf 12416393367)) (node (lf 12819316910) (lf 828759099197292592) (lf 12819316910) (lf 12819316910)) (lf 7584194605) (lf 112159246467148)) (node (node (lf 10805821592) (lf 112156629221452) (lf 10805821592) (lf 10805821592)) (node (lf 13893214411) (lf 8191210149419573297200) (lf 13893214411) (lf 13893214411)) (lf 3195139) (lf 138546786959388))) (node (node (node (lf 1237127) (lf 138546787385372) (lf 1237127) (lf 1237127)) (node (lf 97318524477583) (lf 6936768482219049484300) (lf 97318524477583) (lf 97318524477583)) (lf 12617969311018801217558) (lf 3490135)) (node (node (lf 9731956877) (lf 6443155500) (lf 9731956877) (lf 9731956877)) (node (lf 94905178124558541550600218) (lf 8191210134026410508308) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (lf 6510338137) (lf 9060614172)) (node (node (lf 85232590831888008332066826) (lf 112156226453558) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 111063963566275) (lf 972881983854805054) (lf 111063963566275) (lf 111063963566275)) (lf 8523735119) (lf 8926265430)) (node (node (lf 1026913085091496068) (lf 113258154115150) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 1062963875027697860) (lf 8191327247407931654200) (lf 1062963875027697860) (lf 1062963875027697860)) (lf 3211535) (lf 954862082686615580))) (node (node (node (lf 1384593) (lf 1026907583170396190) (lf 1384593) (lf 1384593)) (node (lf 3288719405) (lf 8191327223218675843084) (lf 3288719405) (lf 3288719405)) (lf 6376087579) (lf 3424615)) (node (node (lf 10403111059) (lf 837765192095285294) (lf 10403111059) (lf 10403111059)) (node (lf 68723570860061) (lf 7969849206241004863510) (lf 68723570860061) (lf 68723570860061)) (lf 129757943210148) (lf 6040158213)) (node (node (lf 4093878285) (lf 8456503350) (lf 4093878285) (lf 4093878285)) (node (lf 98530627489893313900199942) (lf 140753058922600) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 8389566517) (lf 8926396512)) (node (node (lf 3825541159) (lf 8456454230) (lf 3825541159) (lf 3825541159)) (node (lf 131405666967751) (lf 8191327255104513048646) (lf 131405666967751) (lf 131405666967751)) (lf 3244315) (lf 125351036895260)))) (node (node (node (node (lf 77978150488493595035746308) (lf 112157702848540) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 3020251171) (lf 8456552544) (lf 3020251171) (lf 3020251171)) (lf 62128917192781) (lf 3309881)) (node (node (lf 1155085) (lf 1134993975838244894) (lf 1155085) (lf 1155085)) (node (lf 93091568025198314593337364) (lf 7969849201842958352398) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (lf 8389304349) (lf 3416479)) (node (node (lf 711652314142883974) (lf 95665968119854) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 8523341879) (lf 7969849208440028119066) (lf 8523341879) (lf 8523341879)) (lf 109412288176133264657432618) (lf 9060433974)) (node (node (lf 122608365609119) (lf 1026922976333529146) (lf 122608365609119) (lf 122608365609119)) (node (lf 14027399367) (lf 7010591507102250238000) (lf 14027399367) (lf 14027399367)) (lf 14020088513050675347516) (lf 98959536521244))) (node (node (node (lf 303109) (lf 125351037157404) (lf 303109) (lf 303109)) (node (lf 1433647) (lf 828750301762093068) (lf 1433647) (lf 1433647)) (lf 5704818709) (lf 3342661)) (node (node (lf 113811198828687) (lf 102262098051116) (lf 113811198828687) (lf 113811198828687)) (node (lf 1515577) (lf 999887088139354132) (lf 1515577) (lf 1515577)) (lf 69825364451407) (lf 3624108039)) (node (node (lf 14563877013) (lf 98964502954036) (lf 14563877013) (lf 14563877013)) (node (lf 4228325425) (lf 972874287273410608) (lf 4228325425) (lf 4228325425)) (lf 7315497005) (lf 112159112544332)) (node (node (lf 1335331) (lf 1026932871938179148) (lf 1335331) (lf 1335331)) (node (lf 13893197963) (lf 1153030368069730352) (lf 13893197963) (lf 13893197963)) (lf 3383707) (lf 837765192095219740))) (node (node (node (lf 598033) (lf 7517028380) (lf 598033) (lf 598033)) (node (lf 131403519221903) (lf 1153018271025725452) (lf 131403519221903) (lf 131403519221903)) (lf 53332287348821) (lf 3342681)) (node (node (lf 10805715085) (lf 6845841452) (lf 10805715085) (lf 10805715085)) (node (lf 105015911211163) (lf 792721505414152214) (lf 105015911211163) (lf 105015911211163)) (lf 1585320401457315920) (lf 927828393717252126)) (node (node (lf 86871821664394) (lf 116554675683382) (lf 86871821664394) (lf 86871821664394)) (node (lf 97926681115941660810297348) (lf 999907979665588294) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 13577312605488510992464) (lf 9060483162)) (node (node (lf 56628540203047) (lf 113258154213454) (lf 56628540203047) (lf 56628540203047)) (node (lf 1062962225558880396) (lf 1153030368875036732) (lf 1062962225558880396) (lf 1062962225558880396)) (lf 3178773) (lf 1026919677798285340))) (node (node (node (lf 1646761) (lf 837756399626174494) (lf 1646761) (lf 1646761)) (node (lf 3288702993) (lf 8191029986742780477454) (lf 3288702993) (lf 3288702993)) (lf 8389402715) (lf 3285391)) (node (node (lf 83418980732527781374738436) (lf 95665967775790) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 4094009373) (lf 8191327228716233981974) (lf 4094009373) (lf 4094009373)) (lf 13208364209916567371846) (lf 8926396460)) (node (node (lf 52228882915351) (lf 918836584605384762) (lf 52228882915351) (lf 52228882915351)) (node (lf 927851487757353094) (lf 1153018272636338212) (lf 927851487757353094) (lf 927851487757353094)) (lf 2105577) (lf 125353251962980)) (node (node (lf 7046766629) (lf 8456634454) (lf 7046766629) (lf 7046766629)) (node (lf 131405666967695) (lf 1153049062854688862) (lf 131405666967695) (lf 131405666967695)) (lf 3260709) (lf 8456159260)))) (node (node (node (node (lf 1204359) (lf 113256140750876) (lf 1204359) (lf 1204359)) (node (lf 11745452195) (lf 855780692867924016) (lf 11745452195) (lf 11745452195)) (lf 114912791199944) (lf 3506491)) (node (node (lf 79174300680324) (lf 95663954444332) (lf 79174300680324) (lf 79174300680324)) (node (lf 101716973625493) (lf 1153035863346249742) (lf 101716973625493) (lf 101716973625493)) (lf 53332690034767) (lf 3383707)) (node (node (lf 1677910037) (lf 98963563135028) (lf 1677910037) (lf 1677910037)) (node (lf 34638576148527) (lf 792723705108496420) (lf 34638576148527) (lf 34638576148527)) (lf 1958091) (lf 138547391594550)) (node (node (lf 122608365592719) (lf 102263037886522) (lf 122608365592719) (lf 122608365592719)) (node (lf 14564270277) (lf 7674692308155511570480) (lf 14564270277) (lf 14564270277)) (lf 17181941948) (lf 113254932512796))) (node (node (node (lf 1351813) (lf 8456421404) (lf 1351813) (lf 1351813)) (node (lf 34637904994319) (lf 936836692819181580) (lf 34637904994319) (lf 34637904994319)) (lf 14497259668) (lf 3260743)) (node (node (lf 7600842271574581174406) (lf 112156629106732) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 3825655833) (lf 6936768486617095995412) (lf 3825655833) (lf 3825655833)) (lf 69825364418591) (lf 113258757996572)) (node (node (lf 1269787) (lf 1135006070466150452) (lf 1269787) (lf 1269787)) (node (lf 175926021685296) (lf 855785095008075832) (lf 175926021685296) (lf 175926021685296)) (lf 138554371768524) (lf 113258624057422)) (node (node (lf 11476967587) (lf 112158642536524) (lf 11476967587) (lf 11476967587)) (node (lf 44535388872717) (lf 1153040263674527792) (lf 44535388872717) (lf 44535388872717)) (lf 3260681) (lf 95663954444316))) (node (node (node (lf 1253511) (lf 138546921832476) (lf 1253511) (lf 1253511)) (node (lf 7010555477762724118670) (lf 7674701295563557027852) (lf 7010555477762724118670) (lf 7010555477762724118670)) (lf 53332287332377) (lf 3490139)) (node (node (lf 14027071633) (lf 125351037239340) (lf 14027071633) (lf 14027071633)) (node (lf 103366643761306) (lf 999887088273571862) (lf 103366643761306) (lf 103366643761306)) (lf 57731139018789) (lf 86870479323166)) (node (node (lf 15944730714125) (lf 8456421430) (lf 15944730714125) (lf 15944730714125)) (node (lf 125908377247941) (lf 999913477223727184) (lf 125908377247941) (lf 125908377247941)) (lf 13577312604388730732592) (lf 8926396506)) (node (node (lf 96218610196643) (lf 1135023662652145748) (lf 96218610196643) (lf 96218610196643)) (node (lf 44535523106831) (lf 1153049060572987452) (lf 44535523106831) (lf 44535523106831)) (lf 3326229) (lf 98964502642716))) (node (node (node (lf 1812045835) (lf 927828393113272350) (lf 1812045835) (lf 1812045835)) (node (lf 11879694504) (lf 792721504877281294) (lf 11879694504) (lf 11879694504)) (lf 6107602973) (lf 3482023)) (node (node (lf 810731505810817156) (lf 918829987938271278) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 68723570810925) (lf 828750302701617178) (lf 68723570810925) (lf 68723570810925)) (lf 13282128667113555558440) (lf 95666572017710)) (node (node (lf 52228882882575) (lf 927843784262795322) (lf 52228882882575) (lf 52228882882575)) (node (lf 1646665) (lf 1153043561404153892) (lf 1646665) (lf 1646665)) (lf 1908921) (lf 138547391611004)) (node (node (lf 11342766245) (lf 138546787385434) (lf 11342766245) (lf 11342766245)) (lf 122609439662223) (lf 3309863) (lf 102260621656092)))) (node (node (node (node (lf 1335435) (lf 116554004594716) (lf 1335435) (lf 1335435)) (node (lf 12550758539) (lf 8191020978444014092300) (lf 12550758539) (lf 12550758539)) (lf 114912656949392) (lf 3473729)) (node (node (lf 1171471) (lf 98962489376812) (lf 1171471) (lf 1171471)) (node (lf 103366442524820) (lf 720660612706942996) (lf 103366442524820) (lf 103366442524820)) (lf 69825498701911) (lf 3506559)) (node (node (lf 5972893717) (lf 927840485325258804) (lf 5972893717) (lf 5972893717)) (node (lf 69823216672815) (lf 855775199403425830) (lf 69823216672815) (lf 69823216672815)) (lf 1941613) (lf 1026922978548154426)) (node (node (lf 8191210140627843072142) (lf 954875277229064268) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 15638143177) (lf 1153024870511509552) (lf 15638143177) (lf 15638143177)) (lf 1720444884831944766) (lf 6442811420))) (node (node (node (lf 188423) (lf 8456454172) (lf 188423) (lf 188423)) (node (lf 97318524510375) (lf 140748226920460) (lf 97318524510375) (lf 97318524510375)) (lf 48934106488855) (lf 3490127)) (node (node (lf 5435957263) (lf 116554273030188) (lf 5435957263) (lf 5435957263)) (node (lf 101716906541208) (lf 1153022669609173012) (lf 101716906541208) (lf 101716906541208)) (lf 14966964382) (lf 125353251864604)) (node (node (lf 50031738724379) (lf 102260621656118) (lf 50031738724379) (lf 50031738724379)) (node (lf 4765294659) (lf 972880884343177276) (lf 4765294659) (lf 4765294659)) (lf 7584210991) (lf 116557158809684)) (node (node (lf 88253503491431971867082756) (lf 113257214558286) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 114912724082829) (lf 7969849224932702535736) (lf 114912724082829) (lf 114912724082829)) (lf 3244301) (lf 95665967710236))) (node (node (node (lf 1253509) (lf 810734802801426462) (lf 1253509) (lf 1253509)) (node (lf 8781505959783715618958) (lf 8191237151226128269324) (lf 8781505959783715618958) (lf 8781505959783715618958)) (lf 12691792317210304249880) (lf 3490145)) (node (node (lf 1812111379) (lf 138546787516460) (lf 1812111379) (lf 1812111379)) (node (lf 4094124077) (lf 7010555464011580047382) (lf 4094124077) (lf 4094124077)) (lf 130307766132933) (lf 102263507337260)) (node (node (lf 1946378253) (lf 8456454198) (lf 1946378253) (lf 1946378253)) (node (lf 8412670172895966150788) (lf 1044953871544025176) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 679987) (lf 9060728922)) (node (node (lf 95668720124038) (lf 116556689047636) (lf 95668720124038) (lf 95668720124038)) (node (lf 114912858300615) (lf 8191291225207982391364) (lf 114912858300615) (lf 114912858300615)) (lf 3277079) (lf 116553870131228))) (node (node (node (lf 11476770955) (lf 86867861749790) (lf 11476770955) (lf 11476770955)) (node (lf 11879645328) (lf 999887087736700942) (lf 11879645328) (lf 11879645328)) (lf 6510256205) (lf 3424627)) (node (node (lf 1237015) (lf 95663552118830) (lf 1237015) (lf 1237015)) (node (lf 16912982196) (lf 999887088542007322) (lf 16912982196) (lf 16912982196)) (lf 909421) (lf 98964972765236)) (node (node (lf 88521357615247) (lf 102260621885498) (lf 88521357615247) (lf 88521357615247)) (node (lf 7047028807) (lf 1153022670817132582) (lf 7047028807) (lf 7047028807)) (lf 17248755897) (lf 837756396002066460)) (node (node (lf 11879653541) (lf 7517028442) (lf 11879653541) (lf 11879653541)) (lf 8781587041621250719886) (lf 3457325) (lf 102262098051100))))))
set_option maxRecDepth 524288 in
private def p18816 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x145c1fe467586820dc2042c045010919be2c38bf88b4715242d1466b807e2702334c20518c5198e29f8c2483af085c0eb4661825a302a32dc0d104fd0b1e2c582c689b3134426c40ed805a03b20e0c02f038106fe01781be869b00c41a6434b80620d2a1a7c031069d02560158094812700ac049410b807e042a084c03f0211043601f810c820f00fc08340f1805a03c2051c03d0145029601e80a4815300f405440a7807a029a0e9c04103a5074602081d083ab01040ea40ef805a03ba1b4c04306d10dae021836a86cf010c1b3459f8b0e167a2fec68f0bf918de34786628c5719bc31545f58cde17d22f7c66f0bdd170633785c08b9719bc2e546358cde18da314c6830c5117ce34185f28bbb1a0c2ee45d38d06174a311c6830c69181631186048c8f198432345eb8cc217aa287c6770a1d18be33b86748c071a14301461b8c3618ba327c61b0cd518e630d864e8c4f186c31c45f78cb619a22f8c65b0bed16ee32d85f0801f1a2400745b98d12189a2b0c6810ac1014e2dd80528b6716e402945b18b66014a2d3c5b100a5003e2d3800e8ca712cc18e8143058a157c2c382c70a1a14242d086990d1e194c23442c38b160b0a164c58b05910b162c582c488d3162423444db89a2136a1a2c04b068930de06880969853152c6144c1b8a8e30da1f8c04b07e12fce0fb8bf2982b00d460a4c1783fa306a488c035182d184e03e809683b301240ec41db8092076a0efc04903bd0dc6025837086eb012c1ba436d80960db21b9c04b06e5077602481dc838f00dc0e3409b8066026a07dc03501f503e601a80f881ef00d407b40b5808a02d2088c0470221044e0238112816f011405b40b1808a02c2059c045016502660198098813b00cc04e410f808e043a07ec03501f9071601b81c4839b00dc0e641c9806e07220e5c03703950d6e01c835a86b300e41ac435f80720d7a1aec03906b90d8601c83608b0b1614309436f808a0dba46fc5851909021e4b1846f12b502160588085010e147244dc8df04d609c444d48df9222099c46f43df96f22e341548adc86df03341f18c88868b0f7c1a2836e9913021c0594c878a5606f41134c858b12161c5024c83952208d45c24c81826606b2519ca3302c62ab263fc015002e053a34ac5850d2914a62b185290b1f16142c74ac99592058c52e45ff8cee17fa63ecb7315820a2c5de4c7b806a00dc1514c2197ee0cd234ac58f18421a5231ec6770c7931e6255859a98ef084416f8c5298eb0a0415882ac8c2b18542b04c6f98de014a639c6110c39199633b86648b6b1a0c2da805298b7316c02946878c92176634385d898c704c4631467d8d1e19f42b04c71887e1cc22e8c6890ba1117e1c1845e98df16f42d949c181ba04224dec9bd092a125c24c89c0937b26f44e684a913d926f625584af137931b64e184b513c131ae4f3849d138d26ee24f84a3137531a650a8c6793ee12ac4f546078d0a181a33fc6850cfe15822e2c6870b8916f634485bc98cb04cc631c0d500e11d4e06b80708ea31d4c3a8807098c3035c0d645b780a616dc3264c5b98b616d262fc0d518bb04c40d64c5b8d06190a199c0cd00e1054e5fb8332826b04d4038415182a600740a84c59823204842224c57868210ca62ac0d50355191634286448c7f198431f46198c461862611c58b0632308a11ec26704791a5634a8c2e98a7162c1818c2298a3036420f8c4f80de09fa626c183034d312e2938c2c89df0d942774c4985e2311e1338336988b0e9c1e345e58d0e1792346c5b700a5183e32d860e8cdb108c222450f8cda143a2d4c5a90d19310e05784008d2f0d5c1e346518d2e19422d0c5870b413106034865f80da06922d5c5ab0cbd09ee29d859a84ef09ec033827683af075c130459d8a92161c18f859c987f161c2a0859c8caf16ac32b4c3d8d1e194a1d4c3ab075200a220dc41b0ca530ee012814e987309c42a846678cce1a6a61bc4b50b3530d6346868f0ce530ce5fa8670986314ec617c5870b3930b61388552985714c42734c29815e0864192825c984f308434a45a38b0e08342d146678d0a199a612c20d04d208ea60fc0d104f9168e18982670b46307c11d4c23850a0b0a2cdc5870b35308634b868a8c0319dc3004c1f8c0219dc34e45b78cde16da60ec0d50359306e1c98c1097e706d40e343f187e22fca608c0491821306602481fb00e1305e07280f6982b039409680f6982701a403380551823076c0138370981f0e3c1f2841c981b012c1c9807096cf2d9c2a68b5a9817039414b80f6812f00cc04b45ed8d1217b2603c1f7180d302609881aa980f01240da81da8003002c001800100a60d9c2d886318d0e18c2602c39d00e1185633f86850c2927fe0328464909f213c4ff4c038a961012308c6970c21106e2d48698882f105c034841a909f11c442741a984ce06a226ec4d10ad614ac26e424b833a092c0cd4bfd8bba1a0c2e446218d420cdc2d6c5ad0c4119765fa865c82f704140bd435386a600a25fdc35709d5184e2b3852d05ee163a2d7c58717fa16bc3458bfb0c2616a434c859e97f70b142ad8bfa98031a645ffc68f0c252ff62c386950b3d13760de84dc97f70b1c281858e8c831714343864097f3099c2a48313066616745fbc61d17eb1a5c34a41a985de0cda0d3c1a700ca06a25f9c34506e92fc6032806b04fd) (ReplayFast.packedGroup 6 0xe341ac4419878610626d7c39708c936b606183b7012536ae03b80929b530dec1b34209841201c26d3c1331b4b03240d54d7b8c1e17826b9c1171af635ca6d1c513080925e60be89789b4301d405d80a49b3f0e441b64d9d81ce044236bc44106cd1b5636b86d500e1341e0218d069b37004c00b80708023004400a807086870d0c1ad4c8f80860cfc6474d99852a3052040c07f010214726cbc4e306b50d761cc835c9a9f08e405141f783ee353a6cac3d70149364e0b58235014536460b58cd4818f00b40634d8f805a047c1c380c686d30cfc276836899f7039467d409580ea0edc04a4d8d8066033c0384d8b87c60fbc28e4d898736107a674c30919d1361e18782b102a630ba6c2c243049e14726c1c37700d2189420183b10131360621f8108845b037c14580ec844b0894281822c9aff009c0e44d7d87ee0db24ffc06913fd27061fb89c09af733140774d79871a0fdc6484c0581b2301205ac24703b2007c05a4d7780f2028a6bac1171ae7037408340c78d1a175407740b1818e01ec0584d1780da345a091c12301c603e26b8c12b035935be00a8055013135b62ef81089ad7039407d4d6981761a326b3c62b0bbd1ab605584008d571aac35680708ff71ff427987fa9acb1a645ff82c492830c244a04c6d937a31b24a0c30f1281358e09d89849ac3019c0d64d5f81b210726aec30318ee31ce63983369ab712ac24c8980982325fc24f898494e300fc6088a708b6f16dc22c4d598a22145412e4d5588b618d43264c1180822a0c0218a931aaa076c0118c110221355e09481109aab010c549806f00d60dc401281109aa718ac3264c1180da01ac6084d5181c6048c0884d4f836a07126a6c21d05a1352e275820309c934e609789109a67011c02281a0986b035464047bd884611a22f4c5cb0bd11eae23486570d3e306a277c7ab0f75134e26984ee8f7318bc61c47b18a5a30d461c47ab8f561efa082c10515ad049e09381128f571edc29d8d390b361a7431787ab0f62103c292855304e21e323d5c53b1a72166c34e85ff0c5e34cc3de87ab0f6714d42cc47ab85b60be43c687ab04e2149c61c855309e2101c206840f0f661ec429a83a70f7208b404783cc9a9318643508c2e9a8f0c3c6174d4589e614e461c4d43985e14241614ce184e2089a61cc52718711ee60dd81bd09ce1ee2302cce1050218120e6c2030399350629d830919cd18f61b28c1b096a1a7431e83dc9a7f0c2410882c29a7b13c43474d3b861e1eb269cc4990f6934de2788c2f04e234dc34e4683853210d2339c3150c6f1884617412d85460a7409680f889f718dc33944f982661a0a1e3c533078e0f3c27280d309f613e40384d378c5e154269acc330b3534ce244846f0f6934c61ab84389417213c50548c39a6234cc45f846f118534ce235848111a534c646088cb08ea236a697c417083e03342024d2d82be05ac2e34d2b80f6031c04b45cd8c4e1732694c42d07a3037407843c987a2144c1e44d27843a0b5a689c379067e03bc689834a83a713b40e94d258056030c2d344df89be0f041ad4d238a2a146c1e64d218046007c0aa4403885a0cfc1a543fd87fa100a68fc313060a0c2c4a245c38696186c2e14d1d81b2107a68dc0d308390036083800d03a134661c983729a2f01a40d645178a22145c1e64d1589962eca689c61b0bad344606b841d00da06b2687c6110c3a0cd25f7c54d17dd343603780670839342e5b284c916b534260678c809a0f0dfc2da43c58a46159c176858e877f0efc1e2851c9a0b07b4017803f02321a32681c11f01ba10fc0854d0181a60f0c04e435d89c60d7267fc0dd01dd33f60fb81d899f710c407c4cf980ce13f267bc0e501f133d606f815701dd33ce1f2836c99e30fa420e45c780ea029404985bd0b8d33be03284188bcf03840a381090bba179a676c07b018e02ca675c61d19d32fd46174ce78b161574287869d185d15762ae8ce5985e30041614ce38402071a670c281051b0ac41464cdf88f211f44064cdd89c60d8266dc327015e0ca266cc8ad05e2265266bc0bd1659335603c80a499a702fc53b4cd180ca025a667c42b01dd19d61c6867498b70b5c62d82d2999b0bac17788a09997033c04e4cc9824a044a05bc0c9016d331e0768cc58ba2176a661c07d029d3306041814e997f031c04e4a7982d629e22cac2f90b2a145416b428f8ada0ac414080eb051d22be17082ef115d32f61948afa99731a3465c4cbb8a92242a65cc64d08b525e6073810e92e725e4204897289b706f42b584da996f0c842cf4cb58a1a0b22191c323196715242d04cb18246043a657c389082532b62da85c899570a141624ca98252044a302c6050ac1329e27884e6994b01a40d54ca380ca107a650c2f90b31327e16f8211058d32762a5851c99370b2c1944c5b84320caa209cc5b082532664ad896308e21faa64bc07f012d14b629682f10b1d3256600859e9927069c5a54c9186820db2647c34b0c36014a5a9cb6116a610fc56c43558a660d542724c8d8cfa1a62645c21904c13226093810e990b2fc410282be842f097412f821703b5318e09680f6984b0864168400f801e171a605c10b17f317642d346978a661a5a4e0c08301651a3e299835709c91a2606680b68d0b14d42c9468381ae0692340c5310b2519de0ff81cc8c7718ec322844287fb)) (q (ReplayFast.packedGroup 6 0x33541e9836c81330ee4696400580d235c40004003800204ac0718add01b6005c00980230536035c3a98b9900e22e4c08d8377073a0e3c5ce8b95087e0cfc0d281691b02177c31a8b78800315dc06d801d002e004c55b802d01422e741f4800117320e2c1ae80e716060654594812500062e5c06b875300e22e4c1c7842d172a010c64780c70762055c6da4003956e00045cc842b06ba039c5818ab702b60d745948125032a02845ce800117320e2c1f48ab70aee036c00e80170026031c0778043007a000c00285d5172a2a142e0862b019201c41c68b931b5a02641a5419580022e6455b842b01720d7400b80130bae07240368195172a0d740738b0301422e740008b9907160fa455b801d00460e545c9833f08be291c6c186310c862de65bc836a8c8700045cc835d032a2e5405c843b17362ca4312c1890349117e05c80bb19ea2ca454285cf030a02cc31883d307da0d9c21d8b9a839318945cb419580022e6455b842b06ba039c58183e9156e036c22f80ef19ea07245238d2b071e065222fc0b906ba005c009845f17260e342ebc071024a2ca222fcb290bae18e4012835d171a2e6c05c800117320fa40928d9b071e2e5c265845e86bb02845ce800117320e2c1f48ab70aee036c0128add007e0d743218b93085a031c681843d087e2e6c5ca8b8d971a0e3c5cb80c3017e2ca45238a851a0f0fdc0c68cec9a070e2c681464386ba2b740508b9d00022e641c583e9156e190c683464d8d1a193422e4643807e00b42bb80db004a10f421f8b9b172a0e341b68b8d07a60f942da80c7172e190c2278db307621042683c35d01422e740008b9907d22adc1c580db0856340e6dd80ee8c4f176c2e88cce80a7189c0294b7989da2de2652c131057d31be0b481a48c4b030c3124c0d82d2069a5c6c36d07ca35f40cacb97017e2a12000cb2907d202845ce8ab7005a15dc00b801302660a6c5cb8389032a2b7401f861b172a00045cd8b8d181a36340388a47017203246928a850b8a0f5c6c88c4d160530360998ca4971b05a40c1818d16062a1405f807907ae341c2e480a48003186c5ca819515ba00fc0508b9d05362e5c1c4813307d22adc016857708820f54000839717260cfc1b386310b4e3494312c0bf148e34ac542400187aa110401f8577002e004c6c68071148e02e40648d2500022a142e281771b29186e012857c832b00940ca8b950afb0e441b8419581ce2c0c0508b9d05362e5c1c4813307d22adc016857701b6005c0098025008606545c98397039236340388a47017201dc6838359818e16fc212809307620d620cac04301ce2c0c1c4802d0aee0654523815700ee030c6378dac832b039c5818133005a15dc00e80cf032a06946958169150a02fc68385c919a90fa655b811f023a2e642bc8b8c85370e6c312419587a60f541eb8b9b150a065405940a187d22adc0508d03002e0a6a050c3e9002e02845cc829b981a371a050c0a106ba11342be8ab716d62e3414d828b086e1f1a1f4cab71b8a291c689835d156e036c00b8013004a03bc30d80b9009e030c05d8b29172e2a141ce862500e22e6409283e915ba175c31c8dc08c37291c689835d01b62adc6df8577004a031c1bb861b0762359c2268383172610dc1ac4d67956e0d745238d130c3636fc06d8577018e0ddc5cc83b91acd186e6df80db01de17542e08093001601dc03a8b03150a039c56e8db701b615dc063837701de00b40128d8f0c362e5c1f4cb9507d20db2689cab70aea340e2158b98981b0e7c6e1435d96522adc1ae8163148d186e1be861a86bb00746de41c9802e039c58181571652291c0928d8c81432adc0508add01ce2c0c1ae815b03910d76012842506ba36e45c941c9956e028456e8dc51b7e2ca40928d030aee036c00e8017002607240638b93017201c4606839d172a2e5c68980c3076236d26e2c11f1b6d36fe011804116f136e62168db78aea2e62681c02506ee340c1efc371172902860508b95072607245c983df07060e045cc8d67972e2ca4312c13301ae366a1efc02307be160414f81c487bf008c5cc81c5156e02845ca81c91726045c01f802d0aee004c1438d29053e175434680b9181a04c459441c98046138c6db81c881432adc0128d0307be2e640508b93086e0d72050c43f022e00fc016857701b60074011833f085a186c6948287039213541a786250b7218c42ec80a10b61186e21f803f0aee036c00e85cf0baa18c42ec868d01430d9c6c080b907a602840b48db887bf340c30d80ff0046076c2c083de9a070df41bc8b991b7e2e4a30dcab7022e00fc01685771a062e641cf8dbf17260cfc6e280530c36359c26a834f084a11940998dc78af62d0a6b3c0231ace07226e2c017002602e403881331651359e55b8d031ace2e626dfc02309c607246b3c581053d340e08b80db0046009468185db0ba2359c5c9835d09c610940e4828701e1359e68185db0ba2045c6b38d2909aa0a1c0e445778aee36fc5c64d67885a0cfc6818d67069d370e0998d8c9b8310fc22d4dbb8bae18e422d457783c2008c2bb8dba8afb15f45cf4dab82ae36aa04cc099148d1d4e00b8013072a1d4a04cc3b1019e02626dfc1e10046079c5bc4dbd819e025a6ddcb9d03d22de26dcc0b3150936de2bb829e9b6b02645234b7983b62de26d9c425085a0d645c94db18682) (ReplayFast.packedGroup 6 0x14ec13882ef0ce5386e2b1852c84130e741044e19893e09ea4c8c3131acd1ff63fe89909a5f0e546974df3815e152c06b80d51be5351e135820d1b29261e5fa8d468ffb1ff4238898687f70fec1ff80af098100362ee85f30019385e03a80a29c2b2edc55d842d1759384e2ea80f09c23026c04e807d1b6a332c00e806501ee238210fc09b00fa087c16b4e0f803a019407b4e0d84323272341c3df06ae1a0a705c4f118550d261a480e908710c761d1850e829f0c740a74dbf85de36fa1a6c385069937161718dc49ab702f46ad4e09955e058c51d4e07880e0f32702c47f1011111e021803f088d37562988dd4980702bc601454f8a7a10342a74cab85c232aa701c34106b532d65ff8c3d1969380620785250aa537fe29d854e996b32d42344653827222120a7c6531802053a30bc6190d42185c32b842309561684283c50708d1096e28d825a995704fc6554dfd842214ec67f4da9827e220a247c48f1089014e0298da89bf7084467f441b883631e26fcc53b18f137de045815499cb0c6c2a4821319c937d6057854b1be7310c6f8c51b04b9067e057819e9bdf12ac43f40b583f202d2059c0c9016516be18485ae9bdb33a42fd4dcd84e237326f5cbf50bf537a62e580a291e30c4c4784d439a86236c179879e9bcf12dc4f04de3912e23646e6c2671215358617982e1132933666f18cd89a870bc41778846938730046e6450b8b0e142a478c549185d19be29d8d608ac30ba4337450b8a0a158433f86190d36350a282c50b0a0921d618988f0896321d425884b90966270a258c9f9096227326f0cde1126e0ba446d48759122220c25788749bcb2f4c5e6842d15810c16182890e9bc70b8c16f88da9bc30bcc17687cc9bbf2f54546817715c937761d383ca912f09c413588968a57037408b852a9bb70b8416f879e9bb304cc0d54dd784d614fc2a94dd5807200dc2754dd3861a0cd26dfc20d04ce36fa1a6c4d7069937464af830b1211373e2a5840085ab086419282d483a307442fac5f50bbd331e46882671209198e0e7866281db037c076452b998e041a26cc52b0cca17fc26c822b0692023c1e444d98a5613626e6c30319550b1e28682c69b97007407c4dc98302068a639c2df193e09c46394d5d84e235726e3c271066d343e6878caa87670ecc2a94dc585c20b7c3d34dc1874e0f326dfc0910a5e08aa6ddc3a508d136e60478d949b6f101c3178552957b10bc55e4db581a202724eec9dd05ad30ee0108c3a9b670c94612491395ea057451648e1954e056c57a489d92262274470463185d218c2130c0d30c2509665f9825904c213ee0ff80ca89b714842798d4509f6136a489c27104ce244a627c069189d365e06c827e913b09ac44e4d958a4e08aa273c3c9079a00e41d444e58b12108433e40cb819609fa1a9c53309ca139c0e1835299c713ac6a581c49887152c6214609861e30c2156c219064a0b6203ec07d01350a8e15680e50546338c14f42ad825a071c035820101f20a7a11dc2ad047618043044d9381560ff26c7cbf50c2230bc2848c529b07008c6934d818a760ba41388d869afb0ba41338d7b841a321a6b9c2eb05d21e620a7c4b30b3d008e00f8023029d359e2a4826b0c421682520c09105ea29026b0c5230d29323e1bc8c8e87d304641f4434f86fa0d3a5cac38b1729026605f80989ab701e46c94d2d831e069a608cd5b182132c605d8d2c8c7b038c658455d8a8e18f2282c5050ab933f61428cfc97d7046c5f5422d823a08b2001c0bf00050da61c283689a53046c6c04095817e025205ac0cb0169171e05d85c688070df420141e9823634a20e9c1e903a532de2538cb699bf11bc66f4b0381a2333a26fc39d09bd0e4e1c98b02950b0be45424cfb825e33ea1ccc3991b2d354e0fe81da938306444e044d38a86134a679c38f19e535260ff81c699af02fc66b4cd3818a334a335c1170cd5198601a86609a4b081432d47af89de1eba689c12b19ed29c601e8a7099230e346484345871e0d125f9c03717e5340e2a580af04c133fe18c8d49184533f61088319058533762bb89d2826b081409a4ccf83fe09fa1a7c11b067e10fc1a7845b9aa6116a602c0d301392fee1c783e506e52fae21f80e102152f9e01f811b0b692e7628984009737152c1ff4b99873233725cbc0df023e056c6674b9583ea2e4e09085b4971b0344309429b8b7a0a6a009c12f002603e256ec57715b92de606b8c8096d7081c602408b8116022428e4b0387ce0db256ec83d1042120441c425f836a33f212bc25f0a32095a55bc5310b312a1616889dd8a2a166232ec27b0cba133a413c0cf0c251d4e52d8163158d15de2bb846b08e211bc41346d79072274c24789f68c872a645f583d717cd18c60de8b6a8c57051c2f285ce8c3703746b945778aee211c2ebc475104515de23e847713b912ee1c0833f07aa1b5a22fc11719fd0fa615c8d7b020d0a6e03a829a8003000459443df8a662fea000c00106bb01ac6b0429b8176024a0e4c4c908ce12ea0cac1b103a1028601883810d1900060008b288027005c009812f073601c2002c39100e1000e03c8d948003000400b80250256000c5cb80051b36363452380a106f60f7a050c0e51606038c56e80c9150a02e40508b9507ae0262050c0e51606038c56e816b005600fc2bb80250c362e6408d85a70b8a))) (q (q (ReplayFast.packedGroup 6 0x2d5a1fcc76d0ebe11c436543f387f20fcc28e46798c7e19e2367c0cd0839151e2a384a308460e9422184cd07b91b0e1e98e410962125c44442098066082235fc81110710bb617682f10f1d002e2e58635014a002c1b346b983d608cc0ca46a58056030c2d94457886204bc6d740538086115c22780528d0f00cc5f88b6a8c2b02bc2a5832519151816293820d04d2089a2b4c021004a05521a5cb4b065e2cf210dc383069502b608d8108811b086c056808c8a17103c20589768a0b047c21e817708ba1a1c33544eb9aae00941b8422d82ae08b2245c2a71ae90f2e28d83ca884f09a46bd4421954e058c516406382ae2c1a030c3b91755017613383130c4223c201ac69d0c5e37fa019c05d006a00cc39780610ad21594367806308421c7c391877318d60abc0a94421806a018c39786cf061e37ec6c7853b0ce21afc3b7406385b631ea030c72f00ba00d463582af18f60b6c03086e502a6018c3b94153861e09c40a9860880c700d463d82db0dca1c8c397830f08421414031442180661c6c235871c80c71cbc01982111bf6185429d84210ead018603082f10e5e1c34187866f0ead018623a803280bf00fc326405d8066017437984750dd1017601a87230dbe1b7437482850066375437685690e5e0c3c210850b05c21a9201cc1530b4100de29d8550806b122c26a803300c2018c27e80350d86120c3b24035806e1b6c01b848b0066017c01a803900c20afc37786dd09e60ac455e8bc2806f13ac174848b037a0174019856909a21cbc2c3805f006a00dc01c8061057e1c541588605156a109c5b8405d8066017401a803700720184138827f16da10bc55944eb80661bf423586fe891700cc39780370072122c3808dd509d21c1438184f10db6159429d87b089171ae43768033006e00e46ea84eb0a661b8c24586f28d731cbc35c86fb1baa1dcc6c087168df7017c031806100ba1d44019846b0ec11afe397803700723754274877309e20a3235cc03700721614349862f0d7e13ac29986b88d7f1cbc3b78d810e251ae62c680330e5e00dc01c853709d2122c278872d051b14ec61c403380be01740308063051a1ae437d86bf1baa1d44019872b08da1d8237dc0370e261b3c1ef870708f21c3235fc6b9051a1bec3b987090ec2122435f471184c630a2384c03707be1cb423c87568df71c24379805f00ba018403186fb0ec211bc3a847098e5e1c24304872f0d4216b4187870b85e2371a384c5270a7600dc01c877109d20c3c69b46fb806e0f7c37184790dd10a3639f828c8dcb1c44386846d0e0e00cc2378716851b1cbc38487190e121c2c34d86990c062ffc372828d1c361d0a146cc770df606f4140856b05d20a32385c72f0e161a2c5fa87450a761d042cd47458e5e1a2c5fa87490ece127c65947418e821d1c24c87448e83127c255874c8e171a2c5fa872f0e161c5429d8c790e191c6630487408df71bec63d86fb05f21c623aec03f181500ce02e80330072018c725472f8eba0174019803900c638b4397876b0eee392e29a83c91c07380c1e7476b88de1daa716c75d08da1daa57dc17302d62b5a53cca7f02de29b239fc035007210e239ecafb14f22b4a082c4a102091ae639f86b908e21cf2701c3a70839357616f8d5c8e470be463d471f8e3e375439146cf8e26375438b44b9874e38b2257c4af096612e439944af8d9e12bc368438d871a380a678c0cd19e135a60a482ac99e30e3c6784add805600f46b446d788de1fda2bbcadd0aee1b5a724c47d13e5391e14282c89c8b0cfc1b341d183a2041a5fecbfd1ae9390e06b841c9c830f4c25184b08bcf119c22085e697270df45c94e3d819e376266fc057035931b62388e3c937726ec6364979824a25e22f4c18309f1051e2f48146936b04242f1863908b91bd615586f49023337c4da88109b97372c04b49b588e211ec4da481199be211c23688109c7f20f4242880a9357121c24489aa9c7b2784415848913c936960958c6091db06146d241a381ae068a2f7c30f11d906fe15c85ef037d239e18788e6987f188461f4871861a0c0c4384e3b8912259a71cca0909e6284a71bc2051b2d38d60c982d69813062c6044e338022025a0fec1fd03b1273e1bd80c6834704940d145398a7214f44e74cf980d233e2711c39b0839368e580815f147d2dde6d18ab086670e6c1994a6996ee2ee41118a6895bb388c2bb8add0906275a6d1c163147d2e762888b9c97cb14446d14a97952e0f6c5f24be997da2fa41eb8a9a9c5b310c7168c029c632d8c2768b4e9acf0bac6b347398e72127c25589f48e7327a424c89e2847b083411e46518626194239bc7390e6e00a2717c3b907b2171a65ac11b0bcd00160258004859312ac2118617196a0b2434c85090b41373e1d38dce9c5b0e3c1b84e2b896e1682163c3090956108c170813f08d2185c163458f8a46163a714c6570d3e0c242cf41c78406071a10ec21d05b131260408c368ca315246758c488a0f2fd432884230956141c63c4ca78b22329c2a84e279ad60b5a635c037006a0a82356c4150d5908864de8c6a836707ac11081b3037d129625289c69ba716b46e94e2585b614a2711c48915b9388606280c304551ee629d87b90d3932ce187859e98470c4c6594323894e0c8a2f7c5ef0c1918562c382850c2a308a70fc53b0b41387606a827e8ce7) (ReplayFast.packedGroup 6 0x28de2c98332944b2d9c5994a1f874e1a5a50ccb2902ce28b24eec4f30f45270e1d38535079922c608c8006879714541e5486982c2059c51147d585c20bcc17788b085db0bb43d382e90fa90d461d48351068d204616582fc86670ccc4088e3f1071001e15480068dff04bc67b43338dfe0cca3c1c7810f0611b43c247898f061e14237878890cf21a42798866938303940aa49bd937a05940b38a1c937b28c40b18aaa900b1ccc39a840d10090dce1c8837290d72cc41978b488197081c06548618dfa2184184886a8a7314ec29c4347868e00a2094c1291b390c461888b2a823b0474063458f8ace163a485c90b153a046455449bb9a1a365a4dac2a705562c7239ec401075b0ff41d6837082e31cf40b88a7302ea2b2a4d8cd8504ed155e1528acc87870f0c2ab49ab83d607c458c43c3818a0f0a3a4c749135d25b601f896c92ef01240fc80708e4b103c206872492e71c145a5496d807a29b2051c3810145242e08e811715a117062ea85c11b5523e602480708bcf05bc2f348f194ee02ec51648d791ae030c05f8a1891af28dc05d8a7a919b2c04540816b15b1155e66b8cd3151115560ff8205054114ae153852a89ff155c27f8554912b09c413588949193380c20f489384d6224a44ccb4306622cf21e1c0bd14f50e661e18398911302f40608a189103037408546d984e209ac36c4743893e125441f47418e861d0222fc66b198a117a252c245064d126e24d84a490fb2634181895e8b9b0e0419f80a28b6b0f5c00185cd075d169e06185a70b6a17142df8da10812024a020c041007a29d211ac963063e242a0b8c73d02e205b45364007846a001a0bbc17715f629e20bbca73159605dc57f4875846e0aac00340b7831602da371c37b07aa1b8a439c87307720ed4530487397c20eec532487195160f5c5d7486f97d20f641ea8a9280c7018c527486d901e11b441d4859893220aa1a8c351005120660b38a3e8f43056c5584777893232cc33e8698841304c406b82088ee703946614033808a00ca0dbc1b703890746070838703a10226041808904b910661ca84188ee30e7420e44e389c62fca232c13308c91dbe71482c68edb316419a43fb8a960fea10bc54b042d1dae3ed881306321fc23b3c13f10dd1d163ab87448ecb12f41108bd88e8b1d144654763905a12ac41c4747920212ac48142138e8e22ac44a821311451d8623d88028eaf1d5c24c849f11891d5e46a8495119106760cc819d015e12f239fc983092a26320a1c1430f0a36a443641438286358c3fc41438272050c41c44ad86361cfc44889ed095a27e20e6c4e303991d5650f8a51051629123a8c751143e056c512475182be058c550474d9a6606840ce80c900e1084e1098cfe8e9313cc4d84217815e085a33bc67714811d1e29d854911311d1625588c6880b144c2888045009610123a1c7430932127c4914743925212ac4924741927224bc24a89268e7f1cfc6f388828e7f12cc6f74735881e102440c4733908a203420588168a17142c4b989928a17142c4b8840d12d9128642c88ab02761e4a18dc31b094e128424d89e686370c6c444849511010c6e24f849910f900c6018802f0056290a182c31b060a265a18dc87506360c644754221937a0882397ce410932129c43940118022366c0aa436f80de01ac2324221937608844fc425184a20dbc28e472d85f22772395c2eb1b0d1ca62538e1e8e471c8c46647279386182216ec28305ba0b0a391c7a108e2235a15fc065057d1c7e0a482d2876714ec108827106120b7c674871719ce19c41d9471d80da328a297c52f18591afe24f849913c90a4e14981c48b8700fc5f5837d17f1124606489c0866720444d383b10d7e124419941d1823626d20d4c30f184232ca051cdad076e170a006c27104ce23e2004cbf70351001e0f2800d0b92028c003800903a11c6e0c4863c8c7f063c62a45478e32191c31f83650a8d1c6624c869f0b3d1c5e108853b04e237b46ca47158cea0ffa18ec58906391c4e015802f04e20892333c201057d134e26986671835096e12d8b9a8d831d5436084710ec50516070816d028918ee07281910299077e0ee81df00de009c1b6454386ca150c25483a5084618ec1ee433390221bfc4fb403380660cca002c03300090d4e0198352826b00cc09a470d80662daa1e3c033078d1c260198c648cd300cc33443a980660ea2383c033183100a6019802880e300cc03840618e0e0eec0304707949a0ed4525467d89a215ac140867c8e0b2a040ba8ad88c830464083441187b213240bb84110c823682381c3131acd14161c385048e03010c5c946ff88e226aa37ec30f10e11bee0648c088c4b049431246ad874e1ab21d7c3791c8902361d7808c89d70e44275419583c60652379c0bb1c2d0b961728dc68ddf149c67046ed861e363a374c031191d1b961818caa8dc705dc08b80dd0882002c6b6450589961412176c2f305d91ade2d28b6483571adc0d586e30e4e121c35d46e38d6e06ac23684710d691ade0d5874f0e5211ec35e41ab83560e9c022804b0c860f3402a8015012d190e288851307fd12be17c8ab687f310fc32141ab89860fe425786b70e6a06ac36e46df95d60f5c57641ab80ae01540d546b7895e015c02a81ab0d6e1b7439946b7895e1b7423886b68dbb012c0228b5714fe0f5c5a746db899a)) (q (ReplayFast.packedGroup 6 0x144428b8a36946b27d423d89b294632114515c47d13e9286e2638b3092eb07c405e811c911f01dc03c8a1a8d830df44ba41fb805607ec3604641854e1902441c88f08fa220a50cc739142526e63a3890e8baf211c2eb8838935f161463349a593ee27ac4ca8965027e391a4c5c847105a1fe43f2884510722104211828504f613442b18c8c92ff2c0450a43619462057c57c435f86c20d7c0378d7e92eb0e2c5a843bf81a60efc602438d871a2cbc53e8b3915aa22c459043bf992e0efa39fcc110e7d1eae21183a50f5506de0fb81b71a0507ee51581fb14791cd6402873485c70b8c5a44825965a13345974035806a387a205c40b13711d265a384cd1689185e5ac84cd16bd0e3659780bd14f90b8e2638b4683f713b451a41bd83f629b2014c2e300521ecc0de8ac3109106f61718029071a166428a82d700520b8c3d98599071a2adc28f880b026e01f4412853b04e206f4542861712ea0c0429d842318f212ac5558699187a11a41d187488c2f09c441c8a190ce609dc1928882837b06f430b8975905a19de23d89a28c2f12ac30b41bd93e624a44d38839037a19dc50c48258f6627d44d9847b1089202e575879e8c2f108c2838c790bf61a6461e84690a1a0e8c4d7891b05d2321a1c6c7b3071a2b0c1c68aeb0c2e057c3e582ef027e1c5c4fa4617871a2bac30b87cb930a11ec4b846178612327c30c86a10c2e0ecc52f8e1e8c2f27a430b89f4883714ec20d84688ec309c4030447f908a1f34219cd810fc90e363fc8849108a20341d9879e80530b8c3b080290b32145429a838d0dae262c35f88250e3a10cc3968cf70ae60a7a219cc051c4e26f44ba880a871b166429a851509821f54713838d086626f403e8a74886725d43e38828871b2cfc4cf87cb10160ba423f879480532adc2cc87b30a22144c219838d0b32145401482d6904b262c5ae87430fbf0bbc3ab4029829605242cc87b3097a064c0c88a851a9a00a462b84370c861c7448844338b32144c28887b3156e13041c6c6bf08660e3469747c78f321f7c3e38d81104925d62278e04901735cc3e347d58e5a064c542476185c61ecc3ea880b131a1d844ba480b901611b423887f0901726244bf896f115614ec70c840f186614ba3eac2e30f661f544058471116711b4409480b935a121c41f47d586121f54405846d1166269416f853b0c6f09c431b480b93c626841d988c48fab0c2424f859f0d321a8461e8bff0b5a1f5423682c70f2a31dc3ed47d586121f54243883b07661e723eac9a9116a0b9440542bd8816284a15dc2bd05751b6e3ea8a728d7f1afc36d498b96322d02036c06d19dd20f60f9868c8fef2d842668b5a8db71b6c5ae46d78fee2d9235fc4c709922d52171cb0d1a862c34171848908de0bc43ce42e385c620f417788d285c70b8c35f85a516ca13042388853058236cc3d7826b04ee2cca35fc6bf159e27c2171c2e315f62c5c4c584710dad2c662638b3e962f37145864acf892a2b3a3fbc4c716c10b8e57d846f09121fdc1718b0c96032c044fc4b0d8b4a2d0a57dc5a515f52c0623e884895f733645a14aed9822265a563cb11158e055c52d4007952a2ec45e28b87000e2bb23e5c7c308da1f2a36bc6d710012806244847114011cd639a880e95d7232c23d88b6958726dc23d89f893a311c424389a8937326e420489d08ccb14a472444dd8a66338a1a4c69b0c061a7433281bd09ba0d241484a83862a2d22540c4891041295e187893e85770aec0384877890621da4cec4711255123e24789da91030ac40d4487788e22752247c47713e91206240848e881721dc205840d13390906120824d0a3921de207840a8467320c119823715051cbe2ee866a80c7018c55d46c3961a295c0ab8ac286f303346c4436b867e0de41b5400b8cd6002c2ef452587da2a02073c0e7198512c636184b10e5e21da1d9c525076518ee041863a851f0bac14743d1822e0f42149c117110108061008292837f07b40df440b939a102c4db40a78b92029a24dc4b10e5e126a571c12f1b9523d647a88f708f6240a47ac48708e223d256dcba915c20a9c5c84a81819a388a4cfc471090e120c4cf434b86962cca51fca810b8e28fa2e0c0c30b812b3e35f8a04959b2fb45f78bb89597152c6f88b9a957b0dc41a08438956b2f745e4832f17712ace52886ac9563348c52047578e8a1d5c46e49ab93562c5c0f68b2690d721ac59d4aab986230cc01b4a5f936e269c25589a2877734ac42c43b58776297c1da8a6287770ee41dd8bde8a9b2d8c598854d16ad241e2448471120d216657f815f14751d8e6ab819a8e871d8c4248743106d1d8e3b1874310b129d65558a7502c22a7a555ca7515552aa657f815b155d287650e8a2302c62a7a50ec15f02b628724a3c471090e251a550cd350aa52a7629085270e4527764ee87228e2b0e9c28b871507912a5e06b8e2286e70dcc437c86f152e2fa253cca79156123c605f80c51515222644488f095270e5c1c6834307fd2a2651f83b916b529e60b28b4294ef2cf456c82a9164929d60b2815b15f129ce6e2879305e22002536c1b903b129961d38b9a94c3020404b47a18f422c020acc15702b22952528c0d7019e145a526c2a905562e3a525c2ab05522f02522cae915b60a94571481990322d0a44cc8991665290e57a8a7702d62b3a520c2d905f9) (q (ReplayFast.packedGroup 6 0x9ec34c85a9097a0ccc1d383731082350c2944013802610e401c4061850a19fa01cc97f002702ac03d84bd00720dbc4ff814900c209fc07f853500262874470848f112e04be2a58a6080270dbc4ff8457025e004c6e58ddc81ff27fc04e84e4815700e44ff814900c216943d08ae31b4500e605583fb01560ed4172807b0292124c07f8301064a0b2403d8493089a168434e869b0bfe191440585171b9a00e42a1866d08f623dc4a482a90b45150e4d18dbf12011116481892912b209ac39540ff855a0184226880b0592145c33b8c790d3a1a6c30086450cda11ec07f88f703320c4c04f823c85cb02ac1da8444858f0b9446382c71195111651a807b0926202c22283011c3e1a842d682e50f9511160a48061101628d403d8493089a111407f8199197e13962b88da2888b14ec22289a307662602222c59b0d361a643228bff0cda11144c2855f1a7d02ae6a185a500f612f423084630292124c030844d13162d0c27283330a8627ac50889f70a7631e434d86450cda03fc0558301064a24344b2826b00720aa42d188da8157169425e8199033a0bfc44d82770156243415d8ab08a870e9c249854306020c9416485a106e60eb22a1ca4104320f1e23e83c689cb01842d282fd16850eb634c847d0b520eb2182c31f0ace19ba164c53b197508d611a86990b5228ac144c58f08fa24a211ac27b046a16820a4c305109220b403d81930926211429d82c90292052c25e88390a8627fc1b788230dfe11d4423827f0b3611cc6148699101a1edc542868504d60c4c3e6857f171e2ae450b856d051213922a1c8390846212429d86bd026e124c22684630b36141c34d86990d16191461e844308d20d8c1d083a3101a0dcc1da83511082211c7128d4c85930c143fc8849105a04dc184883905920a143f24305860a150c2cac9df08ee27e22a1c07b097a0c1437f836f13fe064c03085950c2609fc5198c290a8610822cac07b060a1bfc4ff819300c2184c4a08a328a87225c11a4521861235942d04517934e232c4818c231bd636fa1e3c9030ca2232a182c305078e0ed451a45018ede27d21e3c305078e10e61da8ac2878f0c141e383fb85b61ecc53943c7860a01ec25e8493078e27841fd898108722e3413b861503f2365c23d89c3134510e6614899112010fee29d83090b421a842d682e5118d0f1e03d8493097a0c141e3853b026e0184226859b0d3a1a6c34c862f0c8a30f421c82630a2e108c23484430a020e841b18553080e0fec13b4517832626144658a85125212a66c089588873064c21c847b095230a454288971a7210841da8e1089530ed44b8443989262614614899112050f1e29d859b0d321a8461e85ad058e0c2417288ca860b2a4c4bf8d430a7601ec24981370b361a642d4869d0c5e118c25e83050322262c19983a706e6199450389950a420f1c1318b8d0aa6101c38a43c79852264448643ad8a5227ca1b9c357078d0c164bf853b05820c142cd8699187a358416385af13ed0c164f0847d13d50b5e25489c880f7018416b807b105a1d0c41c8305089a2124422853b18f21a6c322866d01fe092c13b430580f61d0c03083730d6d01ee03d89ff05ae0dbc13f407b80f60ed4182846105ae347413b8c43015e0eb2182c46100f60b5c0308221060a21646da83b58ae21a12182c2211abe04dc5c68e0919f60f241da89a3134e26dc3d5899a833f11f43a7407b80c20b5c2d2819f1b4630dc00e807b0ec5067e03082d7060a169421c8333171a145c5bb8d3904ee09fc71b8129033e07fc408829c8a2f0e9c62182768873018406c80d116ca10e428b86ac8873297c5bb8cfb10e50c162d2830488030b2c4354373909220b409b844d108a14ec3a188390b36108c34d86990c8a30f4221846906c60e841d283a3102e203460187b30f6e0b6c4c8430584422d9216bc57100c22d94599875704e22862030c579060a150c6408b79064a06040c7818b06e6364c5ce8ab300c215ec51b406196f2320403380691a1230d4099857106e20eb433a8025004e100428c82d705b601841998acd14da16544d9893511b2071407b843880c328644dc8a5f04d601821b9c3050316063c61a854316f234241108325030e05a42b88bb915e22a6c5e4837309d62e2c60b825f10de29a445e4373959a0dcc4e44543986a15d41828327190201a45bc818f031622c42b88543075a310a2a1c44d0442150c5668a34908711ec4ac4543907220b440b87330a86210a458c327190227fc5bc818f0316373c11085710d0a1a3c5668a9311bd0c165bc830489d702f44584305860a32045488d931be6019c0348c35026615c42758979156a28644dc826b15632b6c5d4831312cd13ae275874c952728ac5084a918ae20c1461a822115691d564ca847d130910e60488754860b06240c68183087230d46408067017212f42b8830494e70bbc405430582d20b4c10b81dd060a2ea45748a91178222c45c24a3d9c72283a21ccb790871262e3a7876908fa1af246fc8df1316212247ac9f9027e265a21ccc351a1223d451e8c8113fe12f40c68439159528f60c68c350ae2115c1e48d59146d23d66848a3d08ae0f2416d849314da23d45618991146928f62b88a3c94db212442289910f6d10e633a8438947b12f46848183031a32044ff8a3d14da0ccc3408a93087129b64e18ab0947b) (ReplayFast.packedGroup 6 0x142c18482bc86c321a41b040fd9472057c57e40fb81f603f400e8cd085cf1ecc173447f90ee123a23dc53500f91116153875c887300b40178aa488172b5c5988b3b164613ac53f44098aae2b42048c30901210af620582bc876b0e1c2db43739a9a348218fc38f08390afe4e88a348513019c15f4283935210244e24235850608d41828012850708d40098373046a004c63682eb093e2204244847112b908d611a801284c7015466f41cf8a8a073a11ac2630872098c11a8471140508d6238823505d6098c484826b1ba20cdc30f88d50a4e09ac29f85ff0c5e18146be85510376382c4fe423584c60dbc1758263050611c41e389c711aa103429e82710a4e154c33d85ad046a0cea131c289063e0a244ce82890e82098c2388e190d3a18bc29d88e5132209ac16d8e010f662462131ce190d3a18bc144828308e20c9429d8915061e0ed461482631c0224641e3c53505190ed63a084bd123e2d242068d1117b10a2617583b5078e1ce414443c7876a0bac141853b078e1264110847b0a76111223dc95111fe1c446c3444584d6361c4a843c7876a0bac440847112a10ed6175849f11020ed4238895a876b0bac24f8881128e386434e862f093e1c0c29d82eb110211c414188e90a6a228c1388527051a154c206894a851322044aa4283876a0a0c493898313ce0bac09f83c685070ed4141847113c50a0e1da831f076a0bac1418c1108890a0e175853b076a0a0c1448499027e1482234c71d18c10f1e1e38956888b220449e443988e224ba20dc48708e225ba1fdc47113190f36238848313b10f1e18182b11a1d0ed617d83b505f61ecc1b7849f05d6121c23889d112de22d429d87170506057c29043b58f66121c2388918875b121c23889a0869315ac1a443a189ae13da1b9c48908e224b21b7c48708e226b218fc47112450c16244847114090bd6211841a85130a244f142e78136383c04e42e595ea057c51642c995ee057c51742c7862617ba162c00d11710a3e588815f14b508ee50e82cb1465073e0e7830b05020ac411d4289918a248c6c0895084d30c4c62342358562257a055cd410aa6023c1d08e0681230c4c473407b8d0a252201cc5330121004e03d803900262124422853b01560be46d987b70e86166c34e879f0c0218bc29382690aa60c4c11e809f080e0be43d98ca10faa2e7439940ab8026212423f879e80f7004c3fc8849108a1d0c055879e8073004c4238849108a14ec3a1883904f611d423c869d0d32208c406862f0b521e7c6a18c390a5200e2009c07b046a0a2429a8ca1002601ec14788dd142609c449c896705020ac4156890f041a0c2c29f823b039e283a147c013046a0a2446e8a1304e227e409b89390a6a11dc4ef828f074e283c26d8a0906ae287c13083ce851f2374509852713da27e42118221139a0e9429e84690caa18bc2a884f10d1e28f2144c01312fd08d60098ac2836f0ac42b0409186ae338a009c07b002606dc04889f508f6087c4d9409180f6004c0db8091043f14d4650409180f606dc00982f91b66378c13b821f10160bbc523809114be264447b41b7846a06dc1448934851b0e9c706428991b20bd439c888112c506de0db8289124211dc49442898a760b1c63c869b0c060a246c08477129d0a26460828f114906de29d81b70e82227c494859b0d3a18bc146847b09e2246c34789311a8a24ca0dbc1b700f6004c14487b305b60ab429d8de30e56111445288eb18f2149c10683130d3a2aac2ff84f1190e1a3c4b041b7802614ec09b81b70e82227c494859b05de149c13884230a0e1a6423d85fb0ce230f448d855308d214d4203850d074236e41e641b7802606dc3d98288836f04dc03d80130a7606dc1448535058a166c34c8c3d058e108c23483a1074a383445e8d8112990b1e25488ca8513202c6c08843129106de16d853b1bc6111439584ab132223aa009c577152601ec0db80130a76350c1448325184a0ccc162859b0d3a18bc34183ad140e236c6a28a0c858b0c9410c8493044230a41d38d03188607e46cb42899a860f1c4868c69132106de0db823593d224944638d8112a506de6f0807b046a2a4c199853b064a161c1448965126e31a44fb859b08461a6433e8c3d140e0d5c1ef868f09c213746a5821d036e04dc6dd89ca851314ec29182c50b36309c14442c58a76124c11087410e8a26bc1d38c290d26310c1318db6846b37842c38333152608d44b28937121a27dc46d859d063e09a421185270d322aac33e84f10d1e281a11ac2c9046a12ac3a08747060a25620a4cbd315ca10f45ea407b829201ec4be84771309052603d859500f60c240a4848e80f70b14009807b132e2bb44c9853b0b361a7431787cb0f6622b417d828d0d06263c27987fc858b0b145098967060623d463988dc858b250416289e912a627846188c010dc90b160a48a190a01052661886990d4230f42d682c680f725fc3aa807b0602269451582e700f60c0429d852318621a5434c855b17fe0b1409f8148850b101c27f407b9ac21694142899712ce0c0c03d42858b4a35844a0807a829325646fd88ca81ff10ac560407b85fa2f2a01ccd3d1081004e0098039109201ec24988450f3e02ac07f87f8815709c429d859b0d4216b405540ff8faa11fa055c3091bb60cda01cc0130bae004c03d8463108e212435e8493108a))))) (q (q (q (ReplayFast.packedGroup 6 0x3840018b7d04ae08e4155800b0b9217742f986411aea06545c88abb16de0a5c11a8676801705a40318ae1000a2ee40c68183160e063c5d4800b00062df40078bb7151608e403c8d77015202e447883d31c462eca007ca8b0472046c21f8107175e177c2e58d7711e22fec5d940038016018c57080051772060c58380e1031e2ea40c68a8b007e01ac0b480490066003c01381af043a06e40da825d042e2dbc1ba802f175e10fc5db8133152e000c0388bb314a20af2007c06b03b5000e03c839b072e2ecc5d68003067e003a019c06b03b9002e0028bb903062c1c0c68a8b00f2018c57080e1031e2ea40b4800b176e02b42ef85cb00662ecc47880031a9e35dc0528baf16fa08bc1e981de806700145dc816903062c1c00581d1176d002e0318ae1000a2ee40c1818f17520634545806b02d204cc084800b01ae0432005c169000a2ee40c1818d02122c1c0c7806315c201ac5d9800b0096370c5278033175a0edc1d683cb0d0a0b6452086db173d00ce35b84570b921cbc55d400b800a2ee40c68bb311e2018c5708183151605a45d784d707aa0dec0058457157500160318ae100d601b45db813302322c1c04c8a8b008a0324019800500e22ecc5d7839708822eb425d86230cb2072204cc06d176e04cc0318ae100d602642208baf000a035c0f14099813e04640368bb702d20264084c39b072e0e4426b409980c62b8408c8b0700da2edc03581091b862de45278bb307b20262084c11900c62b8458380e102d2012c02a8baf07b607bc2ef810918ba2e420f7c5cb0c6a368400183af149e2ecc6808bac823304640f1cbb3023f1324009411983022ea40bf8a8b00da2edc099806315c201ac06b839b021b23e40388b7d04ae08e437a406d80c62b840b4843d023e2c1c0bf8181151604340958131157619ac28285db0bbe2ecc2de85cb00da189c527406d95762ea4570816900ea02ec6d086f30aa60f4c1178b7d00da0ec404985610469043668b8263023e2c1c0318ae1087a046c01f806b023204340d68d8d1a26369405c8a4f084a2ecc01583b4823f018c570843d02d2047c5d981d180c62b8407080ad0bb617446d28b971575047e21e84cb03a10436028818100c62b8421e811b02d2046408f8adb021a178c31c8da51a2a117208fc1190cc22dbc0f781e317762df402482091766132c009411983022ea40bf8a8b00c62b8421e806b157603742828bb301ae047c03888f916fa095c11c86f680d701ac03381ad166504260318ae1023205a43208109175211040c78bb8839305a40e483d5975e21c41ea818d17710d9e1f686ce823f2aec1bb839b072a0e3c5db8bad1c2a2ebc08f833f07b610ec1b386330ba203bc216817d850e08d2031c6c3151604940d381ad1aa205f40c48bb902d2033c06b8a4f00c638bc5d946c3824a23b20a3c14701491ade6bc8c91151623c41e98d908d5b03940bf8cc08d2b119c0af80771969189e606812515c2019434a8627087e14f45d746278c4e056c3098b068d2b2b845dc84c7087a004c43f428b81ba34141458e12895323c425444b18dbe29ba24dc49b09611a2605d8a7e8d0710ac22c410781c20aac083455382ea0aac5fe8d4e8967154c33542eb93be0bac009887a85d7208c17589da854712bc151872c85d7274c25982eb11fa264417788c085d71a0c411823510f6277c490894f05620bac4ed86091ba61a82341c68312fa230466e82f913be36cc4ed887b0ce6208a341c9df129e276c304869917fe208c37289d28ccb149c13885ff0c5e199233fc271116e1e5423888b48cfb0b7c6e3467b8a760c2431b43ad93460eb440443238e522fdc6e34009862a002419146778f6a1eec3df87b709321ebc1848e1f0d322ffc3d68c770f190a0e141840f081a2662048cd1f0121199637781bb194d17be0b483c18bde2aa2048c0910cc905ce5578a6b02e62a7a1dec3c1077a1472313c11b01ba189c335430390060c0c3f7466591de0c0c47946558612295a328c609127d0b1644a8cc6801b003444982c48c0b1e543e18d810fb504ee09d87668bf7082c28e45ef8c7a05da12ac68904aa09422ebcc5b1b060a8a2e1c3131a7505ee186817a813702746da8067013516de18487d8813732fc04d8257003e076a2b2c5650cdd16d6194817085eb12ac17a43a183de0e82208c4a715050ee61dc84108b5f0b7c38b45a7807a169a029c37b00a516262c487768b47046c2e144118186104209ac0d9073604d22cac235034d163e24f84a30e6110b621680f084b7152c12d456d80b6015420f447b88f61662283c6c3099a141a2b0c25f0541157e52e8b7504462ea2273cd2109cd155e5c6834a8aa733141e8455187da105a272ca45054e13922a2ca650979150e4898b2882bb057459a453f8232048456a453d81ae303a291cb3705522c7a290cb8514962ba228bcbd3099a2f42285c3eb1c85141e5878a5902ae2b12280c88308e2122444344ff817a21d2272c2ab16fd137671a82d082cf2afc0b18a5282cb13940b381651441058626e816102ca2a8a272ca5502c62b0226ecb0b02b62b02222c1190889135e26b8bb289b72b9c5478bbf170613ac5d2423384662ea45be82391515135e5d78a8b175a16d4583436f86de2b0a0aeca2f02ba2bda0f5c1eb03e207945b443b589960ed2254c3d919a9123e3768670857b) (ReplayFast.packedGroup 6 0x2aac34e82b5056e17fc300862f1a8e08f46eb80a900ea0e242d341b7841a14ec16d8d810fc602a424c8c230d3a17fc33284270fcd06ae29d878f1b0e1e4201cc72d046a20ec11a87a50fa60b6c3f5830f05020ac40db87bb064a35a410e81ab03962c24233859f0692212c01c880f08da02a20e5c57f18c610da0d5c6851782026c1008c850abd0426396823505aa04241638ab70f76349c3d985990a3e09dc0e581ab122e229c4b482670c6106ae2a485870b3a1a7434d86a10c0e16b40d588d1114222e439182b118ea0e8c268850f04620ce20d5c59d0d3a152410681b7125624ec48e84d10639042616a872d046a19dc39682350a761ecc054826b0c0a38042368671130e1f8a07cc10901f21f1c000847105d5042617583cd105103e600082f90b3214d408480f8825b04b4256410988da04220cfc2ef1b8d0436138810c83370eec1e04199824a011a09ac739140612544f7412d846a1d0a07cc2eb133e201a000c8bf13aa276429d800112f60c2416f863680130c1c33e4001904204d447d80f913aa09ac00488bf04ee08341778527000204b40dd82270bfe187c177826913b103e641080f90013276409a88fb046a21e445f800905d50536162810c826b2764410813510f208d46d982f90aed04d641089d50ce622fa07cc2f913ae2a0417540cd9662030451d40858a321454066808481571e243bc878b01561dec3be8d810f0d02ae3c187790a6a1e1c3c58ca10efe02ac1d9878081ef09ac086400f801e04d2038c00f0411016e00784e680b3003c15d4029801e00a202bc00f068d015600783508097003c3434049801e0d4a023c00f1b190116007870c8077003c384401b801e19a200cc00f0751005e0078070802b133453d4011802226d4291401188122b4a007c00f002a0114025803b00220ff43a583d5008a012c01d801107fa1cc413186dc802b0114025803b00220ff4023873b001e0114025803b00220ff400d8019002a005c39b804907aa15c4022804b007600441fe8054809303e4022804b007600441fe800f07960f545f686850e49011e008803b0096011443780570eea003c1e58049008d015e00781e300b2015c1e54059896a011e00783cb0ae2011a02ac26307b1011e008803b00960114023840d052e12c2024c045009600ec00883fd001e0f543a5849d0e7500461318055002201241934055898200440c9805b03c600ec02580451b4615146b7401180920044260404980b20154024827900b60b7400140498982012430a84bc80b7078c260823500b600ec0258045097a169417c84dd0a32146c1ff405b80aa0164131827f00b60b7419380911655016e02a805904fe00ec0258049008a096c25e405788e21d6201dc00f0076078c07b83ca807700ec02b8055029a06b4008c05700aa0114023805900b600440cc414d83c600ec07c8a85046903e60f180f9076a1da207cc19f03c503de23886d08077015c02a805900b600ec07b8011059603e42d281e300aa184c40c40f980aa016402d841d007603e40c9805703c600442028ca1046903e663f803a81ef00ec02b80551b9100ee131805703c600ec02a805900b616947198da28077078c02b80550092005c00a8045008e016402d80f70356066c20e856d074e0fac29a80130a3a082c2cc809704fe287416d829505320b941e780f903d6115c1ab837509fa109402381e300aa005404b82c90a7e011444482e5074e003c025804900760bd4629838d03f61b0430c847119721a843ac8e190ebd03de0a68057002e03dc17d8216829b05340f7421794ea078a0f7c045008e066c0d5c00f0da6078c02a801500b2025c366827f04e20b920a6c1e300aa005402c814d046a0c9413e809705ba150c17c8216829b0c04007805700aa016402d86d5001e1b4c29d8493080e387c34e862f18961b32007c16918fe0534160805700aa05a40d281ef008a011c02d88cd0b4a0f6c52181ab001e10741f0853505e90f6e02a805904fd05361ed8169002e00540228047029a16d20f7c1ef07b7015c02a8c6e83df05a4022804703dd067e244819e87b3012c0238b4f15ae2d7436e8c7087ab163c1e5c01300d50ed6238875a86eb078c238870e86b714ec55042f585ba383439082710dc10b7636c86f104ce1be214bc3f917c5078e14b81e30d921b1c02a80150036016402d8599156e14d4353809704fe1ad41ad841f0ec10a5e35386b1052e1acc63b86190d421ac436586090d8d0a5e0f186c900ae015402c805b05f21b2c35886a70d56360436342178b4a000a0f7cc7f02ed078e35e846f0d75077e13387a483bb09ac33b41d194362cba0e4c46f1461065616e8c53057105ce207852e829f03946fb40ab8a76149c138821119d20b7c2d786710155046618a8944811b0204046410d84ee000a084c47305d502a60098109107201ac4228849021a0b6c0a787f90e5a02a2086c8491072043462d8142821320e409b884510920424086c82d05ea0e8c3d9880c8213054417c80a98f9a10cc3cf40a597e2044a04fc3bb0bdd026617c8c5a80db05dc31e817280d721744458891111a1e14177827110ca0c3c61f4063861219f2019c0130f0900be0ba84fe801f015402d841f0355002e1c381210b65000e5998003034d00161fa8d1880072ccc0b4806315c200145dc8183031a063c5838a8b1752)) (q (ReplayFast.packedGroup 6 0x3240678003151a29540b5802b01462f4c08d838701da0f4c1eb8bcf19222f3401385db0bbe16f42e58add012a09946bb402781b62c2c06f80b91686035400180c9151a033c52a802b01462f4c1c380ed07a601a41eb8bcf06da009c0128ae502d6019c07080ad022235dc6ad822f03b22e02088cb4301be033c52a80db161602e406a800301922a3401580a317a60e1c07683d307ae2f3c6488bcd076e01a41b6833d004a2b940b585c90c52086c22783ca81db0094572816b01c236442e485dd17ce34a40f981e5179e038e5eb8c171701028e06d8b0b1686037c06480cf111e29545468069080e0094572846508ae10945e688731962057c1e983d701462f3c19e8d9e81bf35c45a140db968631345a1812b004a2f5426480db01be052443f81a50192377a06fcb4301b61dcc52a8bd51a2600945728431179a0e041dc86ad1519036e08f8bd4818336945e8409382de1a52012c025168501160ac8b0a804b33244bc8b0b008a2f4c0128bd502d2061454680791aa22c2c56080df02c22e5c233862a808b04940888ca912f22c2c0228a5500ee038c560815901b600945ea8169030a061c38f8a8d017602640f7849d092a051a022c0cf024a06b2012cb43031232a45a18189004a011452a80c303462f42012c02514aa01161008b42804b049c5de8bd30242085c1078b0b168604940c48045179e0304087871b004a036c5608cf317a2024c0e783b7179a07ec08480c6812700ac5de8bd3024210946f281fb1af204246d88a8d0b620ec414d4045842e2c2c03b802b024e2ef45e98121041e2d0c0c4804306fa0114380868d0b6616fc2ea85f701260ec410e84250c7a2b046f2822d01da2dcc1438b9906be07dc5eb84d5170213b427b421d824e2ef45e9812106fa00ac02180450d1a175410b8b0b1686062467a863d1581011610b8b0b00ee083c0938bbd168604940c481f103ea18f40848b9f17ae07b40228bd0842f25e45a1412796860624093420f9686062431e8ac116160564100c0cf0c4907b65e68de50b9904265de81ed04022dca060c38703c633cc5e840b5979a0d3c01f8bd7179a10fc08d837f1aaa03045cf837f00560dac1d784ed09ea0f4c5c08cb9016a02ec54640c186fe00ac0608108841b0cbc0014201977a079c0fa8b8109c62f5a0fdc04314e235e45e7410782d2062c0bf8bcb16160aac08385f50d71071e27081c683c70df41c18bcf06822f320e7c5c119e9072e1ce8415002d07065c48a9915de2ed42758bc6837314cc1ab8d4b0d1e0e9c1e78c4501a6025c1ce8e33003e118c67180f5086900ee0ff803a82f70e6c232417386820e4c26f8d5303720d1428e415383f200ea086c55504fd02a6186896681331e7c42280091091023e18d84c110b1018e3a481930d7d00de2c681fb08da00ce3ce883f0013002434c8208801300240198201001216a4296855905e217f43898529078a00dc03180330a4e09c429d869d0d361a8431786450b5a312c357808f0676316425587e2811f023c0fa833a811f0e2419d82b90c16183430785ed0d1a1a947108225041e0702019c2f104e200ca031c00905e209c43f08033861e089c19b4009801202ac0098033106a054c0e586770fc218041898663106100ce04c810d0066018c4004033801200cc2938271093e0d6c2078e190d3a17fc0b9840d0152101c0bd8535074e149c16d89c3011e08ac6a3820b193a19da0bdc0090066149c138849f06b6103c3d9817380c61fc2086c0090066386434e86010bfe149c138849f06b6103c206853b02e619dc0868313041a08f42d285c7045608a416d82e903761ecc3e18573053905ce00480330a4e09c424f835b081e1034055817b015e185461481f917e2196c60e81730b4a28fa0b9c3c702e618120bdc0090066149c138849f06b61034402881b0a6a32843e28d810fb902a603187f28133085c30e4009862a089c18a8009013220d4178803709e219bc0548563103e20bc34781ce8133026418a853b1c561a645ff81e318ee1a7c2f584b7001205a4400821d05b6316c09b817a843b08740fd41e3801202643f640a985e2159204cc3150e15002600483151b8e0b6c55b400980120874054400982d209c4004867704ee0cac0f1400985be0ba4118858d062a05a401b853b0ff6026461781370d3e17ac0fd84a7001205ec3f484f30fcd08c601b87cf09e61f42113c53b19d5087618a8322806f149c13880370ce2085e5fa82098c1208063f08df90fc507ee054884683df20dc0db883283d720d4416846f1055073e0e783ac83c702ac0d38310839f11e441541b78fea06dc34c87e117fe31dc3cd41cb8d3a06de30487e082a71e6c3a181530fc209ec35085ad00c636043fa87c902e70be46d941538f3606dc0b983ad02a61a842d680ab0fc20c840e587b282e7054c34e862f0a7605ca0e5c2db1b8d06de05584a70b4a069c0d5c4c116c9002641b853b0156129c2cd86a10b5a1a7431788310f36312c0048d45081e10343fa882f075a2054298828c82a702ac253827a821307cc65c4015802a29f203ac03900ea1cb411a407580ea1ecc05488b3107d01d617c823510aa0ab403a82f9046a13bc0ee820d0fae1fbc0e7885080eb0be411a87a8807303e408482ad00721cb411a816909de0b6c0ee81ab0a4e14ec189810d036e1aa43e0860902a6) (ReplayFast.packedGroup 6 0x19fa028c17f034d013e2c58060808b0b7c33d403d847626f201dc08b011900be1c283a0805714d402d4027807a25d2012c4e50a41006e1f78251010a362a00bc13b0ca62622007c4a1027e04e442d40059686001400b8a8d017e02ec5e88a55001e0efc68b850a801f001400b804f001e2f4c0128ae5004e2b0406e811717aa05246ef80ad0bc618e42638682802f34ac002800f17a600945728a5501862f4400b8bd50292069c0bf80931615005e0c683ed18821b3a002c01b177a00ac0078bd3000a113c00b8bd109962f545a18045151a009457280271582037462f8003005e05a40c1818f015a2c2c5e585df00f208dc6f4402f834e2d0a00dc027001e00146f2802b17a6113c00b8bd109962f541c38b43004a2b9456080dd005a0abc0848445005d00165a1802515ca009c56080dd022e006c0078bd3004a2b9401d843f179e00ac00b8bd109962f541c380271582045c016803f0baa1a340288bbd0516079c0f881f516e62e045cf8bd7036a07f400281c707e208fc28e4051804a2b9401f8027158200b408b800f17a6005c5e883870baa1a3401d843f179e2d0c62f800303e60794071403b801e2f4c015801717a2132c5ea8b43008a2a340128ae5004e2b0406e803b0b9e176402880ac8077009457280271582045c06e8b43003703bc07882870b29005e015800f17a6014c5a180170a7a2f3a00bc01b001e2f4c0128ae5004e2b0408b803f06fa10fc01d805f1686035c00b8bcd082e0ec422d84028037003c5e98027158210ac012800f17a62b9402c8bcf087e0f4c0138ac100362d0c06b8117007e017c00b8bcd1aaa0eba02fc02d19710166015800f17a60f94029401b808a00ac0078bd3004e2b040128ae508a20df422a801b179e117c1f28dde808b003c5e9802b008a014e2638bd4802f0e5400b4045801e2f4c0228377070e0d9c5e8404580b22f3c02f8bd11686063462680c9161601cc1e98d2b14aa01c4022802b001e2f4c0138ac1004a2b9400b80dd022e00b401f815700ee031c04a833d00a501ce064800f17a600945728027158202cc676802100e629540ac81ed00e2025400bc1e1021204c400b409581ba045c016803f17ce0d62038c0c90cbd017e0078bd3004a2b9401383ed16860634676836714aa0e541ce8de50169016602c838f06cd0166015800f0a2d0116007802515ca009c5608117179a37941db81ce8057003c5e9802515ca02640158149087e2f3c02c8b43004e2b04683849100890166015800f004a05245a18a8d15ca0f2c028c175005f34b45e5402b8132003c5e9802515ca009c56080dd022e006c015802f03c200ec22c864b0ba203c41438ca5168500ee0078bd3004e03fa017c0990036003c5e9802515ca009c5608117005a017a015c0990036003c5e9802515ca009c5608117005a00fc3268bbd001e2f4c0128ae5004e2b0408b8109179a379422c86490c9617642e88293056607a200dc00f17a6009457280271582037408b8051070e0e0c1c5837d03c62f445e68bd7179e29e40388bbd0036042c2f0860f005631f415c402b8732059200dc02515ca0aa40b98b80801f009457280271582037408b802f00b22c2c0508b43001e03bc71e8158801f003c5e8803b17aa00945728059161605bc050806b168602540138ac10b9e17542ec866b0882127c5e78391003600ac42f40a1804a2b9401d8bd500b22c2c0b7802f001e2f440138ac101ba045c5a18095046a03bc22f861b0b9e175422085c50bb22f3c1c8801b177a19041548bcb1702062c0a984a9151902560128ae500762f5402c8b0b02de00bc0078bd1004e2b0414383d1096617542208bcf0722006c14f405980762f54017800f17a2009c560802515ca01640b48b4302fe06045468bcb017e1b8c5e78391014208d414383d10b9e17542ec848b012902860138ac1004a2b940078bd100b200bc01d8bd5168605fc54680bf0dc62f3c1c88181179605a406e811701de186c2ea82a7012b006c5de40599686369c01d8bd5001e2f440128ddf099201aa01dc03b189a2d0a01dcb43161600ec017800f17a2009c5608133012a0164684815880b32c2c0128ae5004e2b0406e811701de186c2e785c50bca02ac0c6818f151a2f2c03c8059062e051204ac02515ca009c56080dd022e00fc0b4816b02da2a345e580b1016e18fc37d8a5502b20fdc0018bbd01862f3c0f889ce80b302fc6bb403b845e2d0c01d802f004a2b940138ac101ba045c02c8a8d034e05a40c18b0b1aee17242e980ef02fa03c202cc18d1b4d00ee5a1800f17a202e405f8dd9031a2a32017c027158200bc1cb80a2805f10942328b428037009457280271582045c016803f003616040018bd7018a0e2441e402b850e009457280271582045c016803f177a31f401d8003018a07c434680a107122f340e68bd6801f2d0c27c809501822c2c0128ae5004e2b0408b800f1796062c0c78a8d17aa01e42f3802b179d003e0b4839b01ae04cc00b802515ca009c560811701aa003c38380590cce000c5c08b73005e041c54640d5804a2b940138ac1177a14ac63e81ff041903060138160814710bc5e64095804e028c2cb809481472de453c4095812a17a45a1409597aa00945728095179e11040f54095804e2d0c015c39b157a05ea013cb4301822d0c0128ae501b62c2c06f80b901aa))) (q (q (ReplayFast.packedGroup 6 0x1865d380ef097a13341e98b2b1746345c0c1818d0312142c1df8b05150e2b7c6588a4880731a14013846d0131006e04c806108da006c23580428037018404c846b014a0264030846d0012203c29a859905b6127c2cf801b0d322ffc03a80ed059600e2076c50d001203b43ff4075814a026403087190cae11b4004880f0a6a166416d801b093e167c34c8bff0f7a04dc03a87ff042203b662987ea8087013c3ca403f8d460024362402f808600fc225401b814a026424f859f0d4216b4030871908da191c2d5802f089a1144227801a804f02d4407401b834e13045b280ab01321afc01482db0b22326c19b833515fe050400d8a7f004e01b200dc01b04a900be04c849f034e13045b2802f0156108c3368443088e11ac5ae84cf0202040c1bd857f0af62cec5b181f5023a1ba455784571699018603080a5907e03b40528327013212543d4867704ce04dc13b80ef08d601d2077c1a709822cc2052c7a910aa0294260832501dd02963d4885504e2026424a80f1064a069c05587ef1662029408240f18f5203be4018d5d0fdd03b604c846b08da125440987b301da200c1658075034e130457f40ed813211b440987b305b61ea464f86110c3a371c42a40eb88d603e2071c28308e202ca070c12b0246344c3a6403589e600d206fc81d10a20d9441b40c19066030441b40dd8dfa2184183811881b7003417c85710051035632a887c819b0c6464a8cfc818f0c3c3ee40c581b2012c6678c2a818300243cd40b98e4e228a05ac81300121e5201ec4250182109401e800d05f21cb45428571194202d415182cf0a6a344c67b802309ba2fc438e8db301721afc6f1403d846a069c212803d046a35ac07d80c3811e0f2c096809f8982027a01ec235034e1094241847f08ee123403588cb13f2269c13883150a6a2a9c01e8aad04ee093462440b585f21cb4257847b0bae02d44de40c181f203042418477091a03ac4d3821f1251030604c846b00e502ee0b481a7058205441838143197902e60c9857103a2004a050c6db014101365b2817915b100be061802f1a5602ea017c02f1646030c0638a7f017a2cc40fc80c5183d00be0638a7f017a2cc413b80db1676035411780c714fe02f459880c3009a02e4066854b049a10645a48b4d054a07542fc864f018603045b1802f16062c6a06dc0c714fe02f45988d250185035606080b91c6203341f3831e819b0efc06140c79a56030e51d8689018e030c5ab83e313760332063c0cd04ee28ec0618b570d1203341178247049e090c6c28b2318a228ec34480c316ae33c45a780cd01822d8c1d883bd0a662d3419f80c707362d74214821b0c5a17c40e981af0362352458d40c794761a240618b5719e22d3c19f80c1019a2d8c6af83d306d218cc2dc834d09f62c6a060c0c11662033405e8d2b14fd030602580c0818b09241df40c181762d5c0618d2b147502ee5ab80bf14fd02de0d38235016b2a140c0872c809f013c3cc40b38e6a026203cc07903961a5a058c54b0075015e079843100ad02b669588cc81470c3c3f540a185fa001204dc303061e16da04ac6770b860c2c3f740938c7a1e8200bc00f04e2005a046c15f02b62882045cb1302be298a044c00302ce0cbc5644085969213245a2407b80f6271424a89be80f7127424b89e280f31a3c1ab85330d2e0f3c1ce8d1a809f1ea4039804f09320262027c099009e1e9c03bc46f00e5013e3d2853b0a6a1ecc16d80770e46013c2ad856b0b36017c34e8699194218bc5ff879301320c2467282c30cee082c03c8797074e327203cca9d13ba153a027c0770e4613443d2853500e60264104869b00f232843c981b70846013a03cc05f0f361c8c03984230b121e42027c04f0f2101de3d1868f09e206e43cb84d30f3501ce019883a80c320ec004879c80bf1f4c3eb80090f1d016e2358098806f090413b400d801a016c01b868513a10036006859705f2017a02dc00d0b2e0be402d805f80260ca202dc037001a164c2cb82f90d0a017c194805b0fee342c0c98da31b6a15d4512405b8652105c6028cdb1b46064c5f286d70ad215f201bc0990b2e0b6c17c80370fd621543ff87a51bf6150442740378b2e1a1417c82db006e1f6c3ca88131bfa1fc2029c27700e2000a006c685001a2fc46288db5183a2a240068bf100e630742cb86851b6a368c09b82db05f2014c03d89b3136e1c9c4b84053801a2fc460e85970d0a36d4628807305f2016c3fb8053169632a438286fd10c500360398685000601846f184870019018603985930a2a14442cb82f90d0a026c12e805300c2004c0d340619b462ddc04489c080a701cc2c985150a22165c17c868500a601846d18b7706f218ec68540738b261454288859705f21a1404c805300c201dc001807300e2342c1bc825c80ef1a142cb82f90b26144428a809900a60184340827718a236d412c8b4b0ed621cc22b8579054101ce342859705f2164c28885150132014c030800300e2026c12e852516962a243b540718cee07740ef40618fee1b5c628855104ba02445a5405b8d0a014c030805b0fed01862cb86850b26144c02982f900c22d2c68580910136368c5bb8b5b0dfe064415e8461173615a41b840618d0a016e628805a80a71a14029805f86ba387402dc00300b30afc243867e80a71a14436835d1c3a1a14019800308da) (ReplayFast.packedGroup 6 0x6c0058017834e11c400940158036002c0d38013002a0fec00e8a031aba235200ac01b0016069c009847112bd003600581a700261cfc3ab81351aba01144ab849512bd002e0058d2102a2004400a800d006e00c46958b8d0c26019c2b881db0d7e005c0c982568063006c00581510062005401b80391c12064c519847101a900e6008800d092600fa01bc031002a006c005856902a2098401b80350072382425c82208073005400d800b04c211c401881510326035451940378062005400d800b02a209dc210889d058a12647048193012228ca018c015001600c40a78535006b006c15f8471090e106c1b78045116900c600580e502aa020c008800d002a05440b48d210ae200c401a84bd0d7d00d628885991b3234344dd84bd044235440ed840a806300440068571002a006c2a58277002e00d401781d0802f005400581510122018a00ac00b00260542005c00b002a006c1b085990a6a36d200ac0150036004c1e584ad013d005600a800b0022006c50e80d1021900560058011189e09dc00d800d0b2215c42b78d51002a1afc1258d5f01b204bc047401580220a64615800d0b220a5413b822f189e006c26084bd02d206740cb83d3016200dc1228c3707c20e9c1a18041059200c407e88d7002a185c5ca80a68017006c005800305ca15c400b81d1104a0efc01ac3eb0979005e005801b11c203a41728d2b00260f2c260806c8017006c00580170096262200bc00b002e27d401d80bb00d5005e00d800b115e0074007c03d11a1002e00582710072003c00e88d500360b8405c400f803609c400b8038801709c4005801b0072003c00b801b01a630141df840704e204fc162854b1a361dc445d88d5119e0d542518309153a00d4391400f84e2006c007803902d2002c695805504e2006c09f86eb0dce0b1409e82e104ea09ac13988d50612016446287451c321a842d6833500ae29ec32e8d770242114465640579c321a6c32285350a76004414384cd081a22ec2a583a714ca14741b1820b089233fc1f440558036005e23880168073232c01c88ac80170044006800b002e015400d8471115901560058017003609c4025c4711325005e45582711311002e00d82e1143a005c008803b0096234446a827504e6015414c82950ae2002c02b8af28017006c16488d10a761bac3738011050e03f40058cff1145002e0908503042a06cc0df848f0015015e0af8a28801704842f685bb0b62002c1c58dfe80ab0d8400d404b80360b84138803d9406256c39c80cc807700740094039803604fc17088d911ba1c9c452401d88e2006a00bc01b002e0044511801d0072088c5798299143900e600d808f00d602ec456401d8036005c57c801d003615cc198815c803b206400d4011803a004400d8235034e030a017c4710589007600e801b046a130200ec01b046a05440d3801d122230545f8812d16622cec19884011681007600d82350022069c2568e088023006c11a81a71a5600bc0088023187601f41308b8d0c261dcc07383b1078601a4033896d038a10e42b9856f121626ac09684c106e229fc5ab8b630a9a2d3c1eb8cae8023006c11a84c1005e00442bf8039003634ac11a81a70512025c00e8c63191205dc03586bf1a0200f421a80f88023006c11a84c1003608d4008803b00ca044c69581a702ee01ac00d802f00220efc11a81a7007f15c435f403b813a025c29a80808023004400d8d2b046a00ec01f82530a96130c24d801b046a069c0cd8aa90c7a102a01fc01b046a0caa01dc51905b200e2008c01b1a5608d40d3827717e2313c5818db5186e03444bb865b0a6a00741d58205040e043c0588037185605c4008849b098632644338b628073006c11a81a705f605441738a74805f006c11a84c1003608d40d384ad16c9006e00d80c0804f18bc14284d88037009c3a1801b0602026401781a7098202ac07784110f5209c442a402f8036026c00d8095004e30a43a1801b013200ec019853900720e94206802f0f52037c625867907b900be2ae802e8073031c40e402f941600243d14027804e006c180809904ee2fc404d803b043200cc2b88c2505b20be4488843701d5009e13b801b004e00bc6288535051a026a017c277004e006c3a1802f098202bc01c86430b2500ee051885480731d0c013802f0982313c5f88277013618546098976805f2fc460e8b64804f1d0c25e89bb17da1a14059401b80e6026400d846d004d006e04c84950072167c35085ad0f660b6c19b8039013200ec22787b305b6108c38c84950b3e00fc027800908a2114c35085ad0d322ffc323802f003601c4137826d0b66183c29a8099066a012c25e8b49099a345c721876480970e9c2a5828d0a3a1ffc1058194807700e404c84950b3e1a842d684230e32191c01785ab0762110c02d804f00121ecc01f82db0eda00ec137826d099e0dec2098547141500ee310859e807300e404c801b10aa1ea41388055007611ac414403b807615c45d2403b8a6a026413b8bf1183a00ec04284bd0a9631246e0403b84ee1ecc42a85351b2e26ec062804b01b201bc1d3854b051a213453088c910a226c401d82fb0cea13cc0eb855500ae2f6a02ac7a910aa09c429a83b10132125400d844d089e20a43d9806104ee2fc460e82e30e9212f41f583ed07ca365c146803b086e075c17d80f300a9)) (q (ReplayFast.packedGroup 6 0x3400a8b77003a124c00f82af05b6122423881a90095007e00180570026003400a8b77003a064c2ab401d84c2342a00ac181186a15e46848088801b000c02e400b801601a401c400b8912001400983cb0152326c0184003800a3664005800d00ae160c2788d51059600542448471000614ec025802b007a0c3c0224017800e0c546494015800a3664005800d00ae160c6a882cb00260f2c0d3897301960d2a001c02d006a00bc1388025000607e460b8e1d16a5003602a80048017001469c82990dfe1184038812908ae015c00580071936005c4b9804d0aea0b346958367098a13a41e4802107e5002e02b8013091211c402a80690096053401e830f008d001600a80050af200a2002c0150016001402b8d51001a2cf402c889905c20cb40288b4b094a29da006c00d0016354400a82351b660a7412f805714ee004c02c801e801b002c02b8d51002a2b6459e800d14ee0a9c5a5832b048a226200bc0dd06522d2a00ac015001604ac0d680c9034e05a460e8057003608cc12b8022802b069c0b480150036001400b82d11b6606f200ac595180e0a72005c00b06ba005400e818106e605fc0c18005002e36cc01180570fbe0764027401d803a0b4c00b8004803b00540b4801a802b069c005c05714f1002600080370016015c00a803308f202d400487a908ea20a401380191099002e02b805300160074156814b1ad200dc2788057002a00cc23c80b50092002442684f310a100260048042806f01ac01b401d80ae00fa006c007003a010401a83150076129c70f86a10b5a067c006401d800e01640328315003a069c6498c9b00bd0076004801c80cb38ec3f7405f82d2024c0568da280bb10dc02d404f97162f7411c8a9a8037013c02b801b0045013e0038325001501163dc85a0807f069c039402784e201d429486930ac6009c28487b08063015c649400580ae0012011c67700ca240c23e8030803f11c4025401b845e03da007cb8d0035000600081c9007d0006027895b14060c3c501800f1312000444288d10026017409a8057008e2412000c9f5003e013c000401f92b61a2c5fa8cb7140500060118001007e14a424289fb003e26a2011c481007d007e3478019037201bc1ef8203038a007c0228357086a0e7c02f8dbd00ce08d401184bf1551019e036803e80bf071401f83c91c8601b411a80231439013e03a803e808b0064212803f008a333402782f700bd011601f8067008a2342033c019007e019c495847d00bd019e1ef81bb01d200fc2b385850d22180c1488281010d006669883df03861a3c10180f301ea006403c4047864a0ab45a5818317b900fe0238067007d016603a8004809b01345a5401d80b201dc00e8479116e109423e804e808b11f4022407788de007600e88ca808711d4021407585e60bc4022400b80ae002a022c79d008a11d423c8042807b126424f803c800f001c055401d891201b200ac015003a0012039c4ad035501c66b880710862035c06783c900c101c64ff8d7080df01ec4fa82d713d101b603b809880d700240224007800e1402034c0070609019e0038a0080cb001c4834063800e2902030c0070665016e003857680b3001c4614057800e169202ac00705f9014600389428097001c4ae4047800e2842022c0070f4d010600387ec807f001c429403d800e279201dc00712c900e60038a14806f001c42b4035800e25aa018c007121900be00389f0805b001c471402b800e234a010c0070a6d007600382ec8037001c61b807f1481005e00386da802b001c17f4011811a2a8c0b18a26801b229400388a909121e42005c0a1000f002c00880db000d002e00380b70035001e005835d1a2e0054003812512f2011c6a8801c800f001c006800b06ba3874048801700a2008412b4017802a001c00b800b06ba345c0d381a10e9a34ac095801c8043002c1ae8d2103b50056003800d002e002c00a835d1c3a069c6fa8090800f005c00580151a2e069c0c58007064e152c39e40078042002c003801b06ba345c09580470442069c0c080170026005434285710116133458a815f14cd008600581a7006a004a003c00b06ba345c0d38181003a011c08a80cf18ba36f400f82210316061c00b801502d238740ed802117622a5405e80068043002c1ae8e1d034e05a400b8187031608840c0801d1a12033c62e8dbd003e076c0e0800b034e1334009401d8442005c3a8801a801b005c005801b034e004c00a835d1a2e0034110876501c60074010802b104e1d4a015c1a103322b1a010c0150036002c1ae8d17034e004409580e101e6011c015828e803b006c0d38d2b019205fc6b88ac6801b005c005801b034e004c00a835d1c3a37d4006802f174d005e00581a70026005425e80171a12007200bc01700160d7468b812b008e069c25e8013002a00764e18034802f002c00d81a70312063c25e818d189a004c00a816906ba387468b8017199636f406785350042007c0588c5d06e2076c04884db005e2c1456f8ab916f62a1c5d08ba3171e00b40f38a4d017e168a00bc00b0036069c0c78c4d00260054283800b01aa005c00d40158016006c0d38013002a0074238895b1146011449f401d802a006c0058d171c86003423483a70a6a007406a803105c2167c066869904262ffc2a585fb18a500c600d8989115619445fb819e803b) (q (ReplayFast.packedGroup 2 0x1400582950006015c038812b0b06018402d801919f206b2001c005000e05a411a800b052a015c0018da30036003c1a5400b80ae002c00180108017001c0b48003000a002c067801b192e018a005c00300ae1e82003c057000e000c0d3805e8007001400580570006326c00b40038016015c00180050026) (ReplayFast.packedGroup 0 0x240008007046a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok18816 : (runProg 6 (evenMask 217) (s18816,get4 s18816 0) p18816).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1.H3 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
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
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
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
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z290 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z307 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z323 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z327 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z329 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z330 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z332 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z346 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z347 := (m.upC 7 0 [5, 3, 39] (by decide))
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
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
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
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z648 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z662 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z671 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z672 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z717 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z718 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z724 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z732 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z734 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z735 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z737 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z738 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z741 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z752 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z753 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z757 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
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
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1173 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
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
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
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
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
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
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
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
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2366 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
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
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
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
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2726 := (m.upC 52 0 [54, 48] (by decide))
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
  have Z2732 := (m.upC 52 0 [48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [36, 20] (by decide))
  have Z2736 := (m.lowC 52 0 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2737 := (m.upC 52 1 [53, 54] (by decide))
  have Z2740 := (m.upC 52 1 [53, 36] (by decide))
  have Z2741 := (m.upC 52 1 [53, 20] (by decide))
  have Z2744 := (m.upC 52 1 [54, 36] (by decide))
  have Z2745 := (m.upC 52 1 [54, 20] (by decide))
  have Z2751 := (m.upC 52 1 [36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3977 := (m.poolC true [13, 21] [1] 0 0 (by decide))
  have Z3978 := (m.poolC true [13, 21] [1] 1 0 (by decide))
  have Z3980 := (m.poolC true [13, 21] [2] 0 1 (by decide))
  have Z3985 := (m.poolC true [13, 25] [1] 0 0 (by decide))
  have Z3986 := (m.poolC true [13, 25] [1] 1 0 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z3991 := (m.poolC true [13, 26] [2] 0 0 (by decide))
  have Z3992 := (m.poolC true [13, 26] [2] 0 1 (by decide))
  have Z3996 := (m.poolC true [13, 28] [2] 0 1 (by decide))
  have Z4004 := (m.poolC true [13, 37] [2] 0 1 (by decide))
  have Z4008 := (m.poolC true [13, 38] [2] 0 1 (by decide))
  have Z4010 := (m.poolC true [13, 41] [1] 1 0 (by decide))
  have Z4020 := (m.poolC true [13, 44] [2] 0 1 (by decide))
  have Z4024 := (m.poolC true [13, 47] [2] 0 1 (by decide))
  have Z4026 := (m.poolC true [13, 49] [1] 1 0 (by decide))
  have Z4029 := (m.poolC true [13, 50] [1] 0 0 (by decide))
  have Z4030 := (m.poolC true [13, 50] [1] 1 0 (by decide))
  have Z4033 := (m.poolC true [13, 55] [1] 0 0 (by decide))
  have Z4036 := (m.poolC true [13, 55] [2] 0 1 (by decide))
  have Z4044 := (m.poolC true [13, 61] [2] 0 1 (by decide))
  have Z4048 := (m.poolC true [13, 62] [2] 0 1 (by decide))
  have Z4052 := (m.poolC true [14, 21] [2] 0 1 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4108 := (m.poolC true [14, 55] [2] 0 1 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4124 := (m.poolC true [21, 22] [2] 0 1 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4136 := (m.poolC true [21, 28] [2] 0 1 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4157 := (m.poolC true [21, 44] [1] 0 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4159 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4176 := (m.poolC true [21, 55] [2] 0 1 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4240 := (m.poolC true [22, 55] [2] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [1] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [1] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [2] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [1] 1 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [1] 1 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4484 := (m.poolC true [37, 44] [2] 0 1 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4558 := (m.poolC true [41, 44] [1] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [1] 1 0 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [1] 1 0 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4629 := (m.poolC true [44, 50] [1] 0 0 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4653 := (m.poolC true [47, 50] [1] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [1] 1 0 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4733 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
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
  have Z4768 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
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
  have Z4817 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [14, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [14, 26, 50] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [14, 44, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [14, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z6457 := (m.poolC false [23, 30] [48] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [6, 30, 43] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h16 h32 h46 h64 h78 h86 h91 h96 h109 h112 h120 h123 h124
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u110 := (R u46 Z2348 46)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u123 (R u121 Z2930 121) 123)
  have u125 := (R u123 (R u121 Z2935 121) 123)
  have u113 := (R u123 (R u121 Z2936 121) 123)
  have u105 := (R u123 (R u121 Z2937 121) 123)
  have u89 := (R u123 (R u121 Z2938 121) 123)
  have u59 := (R u123 Z2999 123)
  have u127 := (R u124 (R u123 (R u121 Z3026 121) 123) 124)
  have u115 := (R u124 (R u123 (R u121 Z3027 121) 123) 124)
  have u107 := (R u124 (R u123 (R u121 Z3028 121) 123) 124)
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s18816 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4824 u78 78),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u68 Z1010 68),(R (R Z5833 u109 109) u120 120),(R u68 Z1010 68),(R u68 Z1010 68)⟩,Z2027,Z3540⟩,⟨⟨(R u65 Z208 65),(R (R Z5028 u107 107) u127 127),(R u65 Z208 65),(R u65 Z208 65)⟩,⟨(R u57 Z1239 57),(R (R Z6945 u16 16) u64 64),(R u57 Z1239 57),(R u57 Z1239 57)⟩,(R u46 Z2360 46),Z3841⟩,⟨⟨Z500,(R (R Z5278 u107 107) u112 112),Z500,Z500⟩,⟨Z1553,(R (R Z7306 u16 16) u64 64),Z1553,Z1553⟩,(R u53 Z2724 53),Z4290⟩,⟨⟨Z734,(R (R Z5552 u107 107) u112 112),Z734,Z734⟩,⟨(R u4 Z1831 4),(R Z7596 u64 64),(R u4 Z1831 4),(R u4 Z1831 4)⟩,(R u124 Z3098 124),(R Z4739 u78 78)⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z4860 u78 78) u109 109),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1077,(R Z6747 u64 64),Z1077,Z1077⟩,(R u57 Z2089 57),Z3619⟩,⟨⟨Z290,(R (R Z5084 u86 86) u120 120),Z290,Z290⟩,⟨(R (R Z1338 u89 89) u122 122),Z7065,(R (R Z1338 u89 89) u122 122),(R (R Z1338 u89 89) u122 122)⟩,Z2408,Z3886⟩,⟨⟨(R u4 Z566 4),(R Z5375 u112 112),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1572,(R Z7418 u16 16),Z1572,Z1572⟩,(R u53 Z2754 53),(R Z4408 u120 120)⟩,⟨⟨Z757,(R (R Z5672 u107 107) u109 109),Z757,Z757⟩,⟨Z1871,Z7653,Z1871,Z1871⟩,(R Z3235 u64 64),(R (R Z4762 u78 78) u86 86)⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R (R Z4883 u78 78) u112 112),(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1157,Z6796,Z1157,Z1157⟩,Z2207,Z3689⟩,⟨⟨(R u4 Z346 4),(R (R Z5150 u86 86) u112 112),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1447,(R Z7136 u64 64),Z1447,Z1447⟩,(R (R (R (R Z2450 u107 107) u109 109) u112 112) u127 127),(R (R Z4029 u78 78) u115 115)⟩,⟨⟨Z612,(R (R Z5424 u91 91) u112 112),Z612,Z612⟩,⟨(R u65 Z1689 65),(R Z7450 u16 16),(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R u53 Z2817 53),(R Z4574 u120 120)⟩,⟨⟨Z888,(R (R Z5724 u107 107) u127 127),Z888,Z888⟩,⟨Z1962,(R Z7704 u64 64),Z1962,Z1962⟩,Z3376,(R (R Z4784 u78 78) u91 91)⟩⟩,⟨⟨⟨(R u68 Z166 68),(R Z4952 u91 91),(R u68 Z166 68),(R u68 Z166 68)⟩,⟨Z1181,(R Z6862 u64 64),Z1181,Z1181⟩,(R u124 Z2282 124),Z3763⟩,⟨⟨(R u1 Z398 1),(R (R (R Z5189 u86 86) u120 120) u127 127),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u32 Z1503 32),(R Z7237 u64 64),(R u32 Z1503 32),(R u32 Z1503 32)⟩,Z2599,(R Z4136 u86 86)⟩,⟨⟨(R u46 Z662 46),(R (R Z5488 u91 91) u112 112),(R u46 Z662 46),(R u46 Z662 46)⟩,⟨Z1764,(R (R Z7482 u16 16) u64 64),Z1764,Z1764⟩,(R (R u57 Z2929 57) u59 59),(R Z4650 u112 112)⟩,⟨⟨Z970,(R (R (R Z5789 u107 107) u109 109) u112 112),Z970,Z970⟩,⟨Z2005,(R Z7807 u64 64),Z2005,Z2005⟩,Z3428,(R (R (R Z4804 u78 78) u91 91) u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R Z4840 u78 78) u107 107),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u68 Z1016 68),(R (R Z5842 u112 112) u127 127),(R u68 Z1016 68),(R u68 Z1016 68)⟩,Z2032,Z3577⟩,⟨⟨(R u65 Z218 65),(R (R Z5035 u109 109) u127 127),(R u65 Z218 65),(R u65 Z218 65)⟩,⟨Z1291,Z6976,Z1291,Z1291⟩,(R u46 Z2364 46),Z3868⟩,⟨⟨Z515,(R (R Z5291 u109 109) u127 127),Z515,Z515⟩,⟨(R u32 Z1557 32),Z7344,(R u32 Z1557 32),(R u32 Z1557 32)⟩,(R u53 Z2729 53),(R Z4330 u91 91)⟩,⟨⟨Z738,(R (R Z5562 u109 109) u120 120),Z738,Z738⟩,⟨(R u4 Z1837 4),Z7624,(R u4 Z1837 4),(R u4 Z1837 4)⟩,(R u57 (R u53 Z3122 53) 57),(R Z4749 u78 78)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4867 u78 78) u127 127),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1099,(R Z6779 u16 16),Z1099,Z1099⟩,(R u46 Z2147 46),Z3635⟩,⟨⟨Z307,(R (R Z5100 u86 86) u91 91),Z307,Z307⟩,⟨Z1349,(R Z7071 u16 16),Z1349,Z1349⟩,Z2412,(R Z3985 u78 78)⟩,⟨⟨(R u68 Z581 68),(R (R Z5390 u109 109) u112 112),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R (R (R Z1602 u91 91) u96 96) u127 127),(R Z7424 u16 16),(R (R (R Z1602 u91 91) u96 96) u127 127),(R (R (R Z1602 u91 91) u96 96) u127 127)⟩,(R u53 Z2758 53),(R Z4488 u112 112)⟩,⟨⟨(R (R (R Z808 u78 78) u96 96) u112 112),(R (R Z5683 u109 109) u120 120),(R (R (R Z808 u78 78) u96 96) u112 112),(R (R (R Z808 u78 78) u96 96) u112 112)⟩,⟨(R u117 Z1903 117),(R Z7659 u64 64),(R u117 Z1903 117),(R u117 Z1903 117)⟩,Z3331,(R (R (R Z4767 u78 78) u86 86) u127 127)⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R (R (R Z4888 u78 78) u112 112) u127 127),(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1162,Z6820,Z1162,Z1162⟩,(R Z2214 u59 59),Z3725⟩,⟨⟨(R u68 Z365 68),(R (R (R Z5164 u86 86) u107 107) u127 127),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1473,(R Z7144 u64 64),Z1473,Z1473⟩,(R u46 Z2456 46),(R Z4044 u78 78)⟩,⟨⟨Z637,(R (R Z5447 u91 91) u112 112),Z637,Z637⟩,⟨Z1712,(R Z7458 u16 16),Z1712,Z1712⟩,(R u53 Z2821 53),(R (R Z4606 u107 107) u120 120)⟩,⟨⟨Z914,(R (R Z5734 u112 112) u120 120),Z914,Z914⟩,⟨(R Z1972 u110 110),(R Z7731 u64 64),(R Z1972 u110 110),(R Z1972 u110 110)⟩,Z3385,(R (R Z4790 u78 78) u107 107)⟩⟩,⟨⟨⟨(R u68 Z170 68),(R (R Z4961 u91 91) u115 115),(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1186,(R Z6882 u64 64),Z1186,Z1186⟩,Z2321,Z3799⟩,⟨⟨Z440,(R (R Z5214 u91 91) u109 109),Z440,Z440⟩,⟨(R u32 Z1511 32),(R Z7264 u64 64),(R u32 Z1511 32),(R u32 Z1511 32)⟩,(R (R Z2610 u113 113) u122 122),(R (R Z4158 u86 86) u109 109)⟩,⟨⟨Z705,(R (R Z5495 u91 91) u120 120),Z705,Z705⟩,⟨Z1788,Z7490,Z1788,Z1788⟩,(R u57 Z2954 57),(R Z4668 u112 112)⟩,⟨⟨(R u4 Z980 4),(R (R (R Z5798 u107 107) u112 112) u120 120),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z2010,(R Z7831 u64 64),Z2010,Z2010⟩,Z3446,(R (R (R Z4808 u78 78) u91 91) u115 115)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4847 u78 78),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u53 Z1032 53),(R (R Z5848 u112 112) u120 120),(R u53 Z1032 53),(R u53 Z1032 53)⟩,Z2052,Z3589⟩,⟨⟨Z248,(R (R Z5041 u112 112) u127 127),Z248,Z248⟩,⟨Z1313,(R Z7008 u64 64),Z1313,Z1313⟩,(R u46 Z2368 46),Z3876⟩,⟨⟨(R (R Z543 u91 91) u107 107),(R Z5308 u120 120),(R (R Z543 u91 91) u107 107),(R (R Z543 u91 91) u107 107)⟩,⟨(R u32 Z1561 32),Z7367,(R u32 Z1561 32),(R u32 Z1561 32)⟩,(R u117 Z2737 117),(R (R Z4342 u91 91) u112 112)⟩,⟨⟨Z746,(R (R Z5567 u112 112) u115 115),Z746,Z746⟩,⟨(R u68 Z1853 68),(R Z7642 u64 64),(R u68 Z1853 68),(R u68 Z1853 68)⟩,Z3199,(R (R (R Z4753 u78 78) u86 86) u91 91)⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R (R (R Z4871 u78 78) u107 107) u115 115),(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨Z1130,(R Z6783 u16 16),Z1130,Z1130⟩,Z2177,Z3642⟩,⟨⟨Z328,(R Z5113 u86 86),Z328,Z328⟩,⟨(R u32 Z1395 32),(R (R Z7081 u16 16) u64 64),(R u32 Z1395 32),(R u32 Z1395 32)⟩,Z2416,(R (R Z3992 u78 78) u91 91)⟩,⟨⟨(R u68 Z589 68),(R Z5397 u112 112),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R u32 Z1617 32),(R Z7431 u16 16),(R u32 Z1617 32),(R u32 Z1617 32)⟩,(R u117 Z2784 117),(R Z4520 u107 107)⟩,⟨⟨(R u1 Z814 1),(R (R Z5688 u112 112) u115 115),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1924,Z7675,Z1924,Z1924⟩,Z3351,(R Z4772 u78 78)⟩⟩,⟨⟨⟨(R u4 Z157 4),(R (R (R Z4897 u78 78) u115 115) u127 127),(R u4 Z157 4),(R u4 Z157 4)⟩,⟨Z1169,Z6836,Z1169,Z1169⟩,Z2247,Z3733⟩,⟨⟨(R u68 Z372 68),(R (R (R Z5168 u86 86) u109 109) u120 120),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R (R Z1495 u89 89) u125 125),(R Z7191 u16 16),(R (R Z1495 u89 89) u125 125),(R (R Z1495 u89 89) u125 125)⟩,(R u57 (R u53 Z2512 53) 57),(R Z4092 u109 109)⟩,⟨⟨(R (R Z648 u78 78) u109 109),(R (R (R Z5473 u91 91) u107 107) u109 109),(R (R Z648 u78 78) u109 109),(R (R Z648 u78 78) u109 109)⟩,⟨Z1743,(R Z7472 u16 16),Z1743,Z1743⟩,(R Z2881 u64 64),(R Z4626 u109 109)⟩,⟨⟨Z938,(R (R Z5749 u120 120) u127 127),Z938,Z938⟩,⟨(R Z1976 u110 110),(R Z7758 u64 64),(R Z1976 u110 110),(R Z1976 u110 110)⟩,Z3413,(R (R Z4794 u78 78) u115 115)⟩⟩,⟨⟨⟨(R u68 Z174 68),(R Z4978 u127 127),(R u68 Z174 68),(R u68 Z174 68)⟩,⟨(R u32 Z1197 32),(R Z6916 u64 64),(R u32 Z1197 32),(R u32 Z1197 32)⟩,(R u46 Z2352 46),Z3826⟩,⟨⟨Z464,(R Z5228 u112 112),Z464,Z464⟩,⟨(R u32 Z1515 32),(R Z7291 u64 64),(R u32 Z1515 32),(R u32 Z1515 32)⟩,Z2666,(R (R Z4176 u86 86) u120 120)⟩,⟨⟨Z719,(R Z5525 u112 112),Z719,Z719⟩,⟨(R (R Z1815 u107 107) u115 115),Z7514,(R (R Z1815 u107 107) u115 115),(R (R Z1815 u107 107) u115 115)⟩,(R u124 (R u123 Z3084 123) 124),Z4686⟩,⟨⟨(R u4 Z987 4),(R (R Z5816 u107 107) u127 127),(R u4 Z987 4),(R u4 Z987 4)⟩,Z2014,Z3495,(R Z4814 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z4855 u78 78) u120 120),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u117 Z1064 117),(R Z6716 u16 16),(R u117 Z1064 117),(R u117 Z1064 117)⟩,(R Z2078 u112 112),Z3596⟩,⟨⟨(R Z277 u86 86),(R (R Z5069 u86 86) u120 120),(R Z277 u86 86),(R Z277 u86 86)⟩,⟨Z1331,Z7028,Z1331,Z1331⟩,Z2404,Z3882⟩,⟨⟨(R u4 Z554 4),(R Z5355 u109 109),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1566,(R Z7400 u16 16),Z1566,Z1566⟩,(R u117 Z2745 117),Z4382⟩,⟨⟨Z752,(R Z5655 u109 109),Z752,Z752⟩,⟨(R u68 Z1860 68),Z7647,(R u68 Z1860 68),(R u68 Z1860 68)⟩,(R (R (R Z3209 u110 110) u122 122) u125 125),(R (R Z4758 u78 78) u86 86)⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R (R (R Z4876 u78 78) u109 109) u112 112),(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1146,(R Z6788 u16 16),Z1146,Z1146⟩,(R (R (R Z2187 u105 105) u110 110) u122 122),Z3651⟩,⟨⟨Z334,(R (R Z5134 u86 86) u120 120),Z334,Z334⟩,⟨(R Z1418 u60 60),Z7109,(R Z1418 u60 60),(R Z1418 u60 60)⟩,Z2421,(R Z4010 u78 78)⟩,⟨⟨Z602,(R (R Z5402 u112 112) u127 127),Z602,Z602⟩,⟨(R (R u32 (R Z1631 u16 16) 32) u64 64),(R Z7439 u16 16),(R (R u32 (R Z1631 u16 16) 32) u64 64),(R (R u32 (R Z1631 u16 16) 32) u64 64)⟩,(R u53 Z2807 53),(R Z4540 u120 120)⟩,⟨⟨(R u65 Z849 65),(R (R Z5704 u120 120) u127 127),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u46 Z1939 46),(R Z7686 u64 64),(R u46 Z1939 46),(R u46 Z1939 46)⟩,Z3357,(R Z4778 u78 78)⟩⟩,⟨⟨⟨(R u68 Z162 68),(R Z4907 u86 86),(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z1177,Z6851,Z1177,Z1177⟩,Z2264,Z3753⟩,⟨⟨(R u68 Z379 68),(R (R (R Z5174 u86 86) u112 112) u120 120),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨(R (R Z1499 u89 89) u125 125),(R (R Z7201 u16 16) u64 64),(R (R Z1499 u89 89) u125 125),(R (R Z1499 u89 89) u125 125)⟩,Z2581,(R Z4124 u86 86)⟩,⟨⟨Z658,(R (R (R Z5481 u91 91) u109 109) u112 112),Z658,Z658⟩,⟨Z1760,(R Z7477 u16 16),Z1760,Z1760⟩,(R u57 Z2917 57),(R (R Z4636 u109 109) u120 120)⟩,⟨⟨(R Z966 u115 115),(R (R Z5767 u109 109) u127 127),(R Z966 u115 115),(R Z966 u115 115)⟩,⟨Z1986,Z7784,Z1986,Z1986⟩,Z3422,(R (R Z4799 u78 78) u91 91)⟩⟩,⟨⟨⟨(R u1 Z186 1),(R Z5013 u109 109),(R u1 Z186 1),(R u1 Z186 1)⟩,⟨(R (R Z1231 u86 86) u120 120),(R Z6937 u16 16),(R (R Z1231 u86 86) u120 120),(R (R Z1231 u86 86) u120 120)⟩,(R u46 Z2356 46),Z3831⟩,⟨⟨(R Z488 u78 78),(R Z5254 u120 120),(R Z488 u78 78),(R Z488 u78 78)⟩,⟨Z1533,(R Z7297 u16 16),Z1533,Z1533⟩,(R u124 Z2706 124),(R Z4240 u120 120)⟩,⟨⟨Z724,(R Z5538 u120 120),Z724,Z724⟩,⟨(R u4 Z1822 4),Z7568,(R u4 Z1822 4),(R u4 Z1822 4)⟩,(R u124 (R u123 Z3088 123) 124),(R (R Z4733 u78 78) u86 86)⟩,⟨⟨(R u68 Z1002 68),(R (R (R Z5822 u109 109) u112 112) u127 127),(R u68 Z1002 68),(R u68 Z1002 68)⟩,Z2023,Z3506,(R (R Z4819 u78 78) u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R (R Z4825 u78 78) u127 127),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u68 Z1012 68),(R (R (R Z5834 u109 109) u120 120) u127 127),(R u68 Z1012 68),(R u68 Z1012 68)⟩,Z2028,Z3566⟩,⟨⟨(R u65 Z212 65),(R (R Z5029 u109 109) u112 112),(R u65 Z212 65),(R u65 Z212 65)⟩,⟨(R u57 Z1242 57),(R Z6970 u64 64),(R u57 Z1242 57),(R u57 Z1242 57)⟩,(R u46 Z2361 46),Z3854⟩,⟨⟨Z506,(R (R Z5285 u109 109) u112 112),Z506,Z506⟩,⟨(R u32 Z1554 32),Z7333,(R u32 Z1554 32),(R u32 Z1554 32)⟩,(R u53 Z2725 53),(R Z4298 u120 120)⟩,⟨⟨Z735,(R (R Z5558 u107 107) u127 127),Z735,Z735⟩,⟨(R u4 Z1833 4),Z7600,(R u4 Z1833 4),(R u4 Z1833 4)⟩,(R u124 (R Z3104 u122 122) 124),(R (R Z4743 u78 78) u109 109)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4861 u78 78) u112 112),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1088,(R Z6764 u16 16),Z1088,Z1088⟩,(R u57 Z2095 57),Z3620⟩,⟨⟨Z302,(R (R (R Z5094 u86 86) u91 91) u109 109),Z302,Z302⟩,⟨(R (R Z1339 u89 89) u122 122),(R Z7067 u64 64),(R (R Z1339 u89 89) u122 122),(R (R Z1339 u89 89) u122 122)⟩,Z2409,(R (R Z3977 u78 78) u86 86)⟩,⟨⟨(R u68 Z574 68),(R (R Z5382 u107 107) u109 109),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1573,(R Z7420 u16 16),Z1573,Z1573⟩,(R u53 Z2755 53),Z4414⟩,⟨⟨(R (R Z805 u78 78) u96 96),(R (R Z5673 u107 107) u112 112),(R (R Z805 u78 78) u96 96),(R (R Z805 u78 78) u96 96)⟩,⟨(R u53 Z1879 53),Z7654,(R u53 Z1879 53),(R u53 Z1879 53)⟩,(R Z3237 u59 59),(R (R (R Z4763 u78 78) u86 86) u115 115)⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R (R (R Z4884 u78 78) u112 112) u115 115),(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1158,Z6798,Z1158,Z1158⟩,(R Z2210 u59 59),Z3691⟩,⟨⟨(R u4 Z347 4),(R Z5155 u86 86),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1469,Z7139,Z1469,Z1469⟩,(R (R (R Z2451 u109 109) u112 112) u127 127),(R (R Z4030 u78 78) u115 115)⟩,⟨⟨Z615,(R Z5429 u91 91),Z615,Z615⟩,⟨(R u65 Z1692 65),(R (R Z7452 u16 16) u64 64),(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R u53 Z2818 53),Z4582⟩,⟨⟨Z899,(R (R Z5725 u109 109) u112 112),Z899,Z899⟩,⟨Z1963,Z7710,Z1963,Z1963⟩,Z3380,(R Z4787 u78 78)⟩⟩,⟨⟨⟨(R u68 Z167 68),(R Z4954 u91 91),(R u68 Z167 68),(R u68 Z167 68)⟩,⟨Z1182,Z6871,Z1182,Z1182⟩,(R u124 Z2284 124),Z3776⟩,⟨⟨(R u65 Z415 65),(R (R Z5192 u86 86) u127 127),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u32 Z1504 32),(R Z7247 u64 64),(R u32 Z1504 32),(R u32 Z1504 32)⟩,Z2602,(R Z4142 u86 86)⟩,⟨⟨(R u46 Z670 46),(R (R (R Z5490 u91 91) u112 112) u120 120),(R u46 Z670 46),(R u46 Z670 46)⟩,⟨Z1765,(R Z7486 u16 16),Z1765,Z1765⟩,(R u57 Z2951 57),(R (R Z4653 u112 112) u115 115)⟩,⟨⟨(R u4 Z973 4),(R (R (R Z5792 u107 107) u109 109) u120 120),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z2007,Z7820,Z2007,Z2007⟩,Z3430,(R (R (R Z4805 u78 78) u91 91) u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R Z4841 u78 78) u109 109),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z1023,(R (R (R Z5843 u112 112) u115 115) u120 120),Z1023,Z1023⟩,Z2033,Z3582⟩,⟨⟨(R u65 Z219 65),(R (R Z5037 u112 112) u115 115),(R u65 Z219 65),(R u65 Z219 65)⟩,⟨Z1302,(R Z6981 u64 64),Z1302,Z1302⟩,(R u46 Z2365 46),Z3873⟩,⟨⟨Z517,(R (R Z5294 u112 112) u120 120),Z517,Z517⟩,⟨(R u32 Z1558 32),(R Z7361 u64 64),(R u32 Z1558 32),(R u32 Z1558 32)⟩,(R u53 Z2732 53),(R (R Z4334 u91 91) u107 107)⟩,⟨⟨Z739,(R Z5564 u109 109),Z739,Z739⟩,⟨(R u4 Z1838 4),(R Z7631 u64 64),(R u4 Z1838 4),(R u4 Z1838 4)⟩,(R u57 (R u53 Z3123 53) 57),(R (R Z4750 u78 78) u127 127)⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R (R (R Z4868 u78 78) u107 107) u109 109),(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨Z1100,(R Z6780 u16 16),Z1100,Z1100⟩,(R u46 Z2149 46),Z3637⟩,⟨⟨Z316,(R (R Z5107 u86 86) u109 109),Z316,Z316⟩,⟨Z1358,(R Z7072 u16 16),Z1358,Z1358⟩,Z2413,(R Z3986 u78 78)⟩,⟨⟨(R u68 Z583 68),(R (R Z5393 u109 109) u120 120),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨(R (R (R Z1604 u91 91) u96 96) u127 127),(R Z7425 u16 16),(R (R (R Z1604 u91 91) u96 96) u127 127),(R (R (R Z1604 u91 91) u96 96) u127 127)⟩,(R u53 Z2760 53),Z4490⟩,⟨⟨(R (R Z809 u96 96) u112 112),(R Z5685 u109 109),(R (R Z809 u96 96) u112 112),(R (R Z809 u96 96) u112 112)⟩,⟨(R u117 Z1907 117),Z7661,(R u117 Z1907 117),(R u117 Z1907 117)⟩,Z3337,(R Z4768 u78 78)⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R (R Z4890 u78 78) u120 120),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1163,Z6821,Z1163,Z1163⟩,(R Z2215 u59 59),Z3726⟩,⟨⟨(R u68 Z366 68),(R (R (R Z5165 u86 86) u109 109) u112 112),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1476,(R Z7173 u16 16),Z1476,Z1476⟩,Z2459,(R (R Z4048 u78 78) u127 127)⟩,⟨⟨Z639,(R (R Z5456 u91 91) u109 109),Z639,Z639⟩,⟨Z1734,(R (R Z7460 u16 16) u64 64),Z1734,Z1734⟩,(R u117 Z2848 117),(R (R Z4620 u107 107) u127 127)⟩,⟨⟨(R Z915 u86 86),(R Z5736 u112 112),(R Z915 u86 86),(R Z915 u86 86)⟩,⟨Z1973,(R Z7740 u64 64),Z1973,Z1973⟩,Z3386,(R (R Z4791 u78 78) u109 109)⟩⟩,⟨⟨⟨(R u68 Z171 68),(R (R Z4965 u91 91) u127 127),(R u68 Z171 68),(R u68 Z171 68)⟩,⟨(R u32 Z1191 32),(R Z6886 u16 16),(R u32 Z1191 32),(R u32 Z1191 32)⟩,(R u46 Z2349 46),Z3800⟩,⟨⟨Z459,(R (R Z5215 u91 91) u112 112),Z459,Z459⟩,⟨(R u32 Z1512 32),Z7275,(R u32 Z1512 32),(R u32 Z1512 32)⟩,(R (R Z2611 u113 113) u122 122),(R (R Z4159 u86 86) u109 109)⟩,⟨⟨Z716,(R (R Z5508 u91 91) u127 127),Z716,Z716⟩,⟨Z1789,Z7502,Z1789,Z1789⟩,(R u57 Z2955 57),(R (R Z4670 u112 112) u127 127)⟩,⟨⟨(R u4 Z982 4),(R (R Z5800 u107 107) u112 112),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z2011,Z7834,Z2011,Z2011⟩,Z3465,(R (R (R Z4809 u78 78) u91 91) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4848 u78 78) u127 127),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u53 Z1038 53),(R (R (R Z5849 u112 112) u120 120) u127 127),(R u53 Z1038 53),(R u53 Z1038 53)⟩,Z2053,Z3591⟩,⟨⟨Z250,(R Z5061 u86 86),Z250,Z250⟩,⟨Z1325,(R Z7021 u64 64),Z1325,Z1325⟩,Z2401,Z3877⟩,⟨⟨(R (R Z544 u91 91) u107 107),(R (R Z5309 u120 120) u127 127),(R (R Z544 u91 91) u107 107),(R (R Z544 u91 91) u107 107)⟩,⟨(R u32 Z1562 32),Z7385,(R u32 Z1562 32),(R u32 Z1562 32)⟩,(R u117 Z2740 117),(R Z4346 u91 91)⟩,⟨⟨Z747,(R (R Z5568 u112 112) u120 120),Z747,Z747⟩,⟨(R u68 Z1854 68),Z7644,(R u68 Z1854 68),(R u68 Z1854 68)⟩,(R (R (R Z3205 u110 110) u122 122) u125 125),(R (R Z4754 u78 78) u86 86)⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R (R (R Z4872 u78 78) u107 107) u120 120),(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨Z1134,(R Z6784 u16 16),Z1134,Z1134⟩,(R (R (R Z2183 u105 105) u110 110) u122 122),Z3644⟩,⟨⟨Z329,(R (R Z5129 u86 86) u107 107),Z329,Z329⟩,⟨Z1396,Z7083,Z1396,Z1396⟩,Z2417,(R Z3996 u78 78)⟩,⟨⟨(R u68 Z590 68),(R (R Z5398 u112 112) u115 115),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R (R u32 Z1628 32) u64 64),(R (R Z7433 u16 16) u64 64),(R (R u32 Z1628 32) u64 64),(R (R u32 Z1628 32) u64 64)⟩,(R u117 Z2785 117),(R Z4524 u109 109)⟩,⟨⟨(R u1 Z817 1),(R (R Z5689 u112 112) u120 120),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1928,(R Z7677 u64 64),Z1928,Z1928⟩,Z3352,(R Z4773 u78 78)⟩⟩,⟨⟨⟨(R u4 Z158 4),(R (R Z4899 u78 78) u120 120),(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z1173,(R Z6838 u64 64),Z1173,Z1173⟩,Z2249,Z3735⟩,⟨⟨(R u68 Z373 68),(R (R Z5170 u86 86) u109 109),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨(R (R Z1496 u89 89) u125 125),(R Z7193 u16 16),(R (R Z1496 u89 89) u125 125),(R (R Z1496 u89 89) u125 125)⟩,(R u57 (R u53 Z2518 53) 57),(R Z4108 u120 120)⟩,⟨⟨(R (R Z649 u78 78) u109 109),(R (R (R Z5474 u91 91) u107 107) u112 112),(R (R Z649 u78 78) u109 109),(R (R Z649 u78 78) u109 109)⟩,⟨Z1744,(R (R Z7473 u16 16) u64 64),Z1744,Z1744⟩,(R Z2883 u64 64),(R Z4628 u109 109)⟩,⟨⟨Z940,(R (R Z5761 u109 109) u112 112),Z940,Z940⟩,⟨Z1977,(R Z7762 u64 64),Z1977,Z1977⟩,Z3415,(R (R Z4795 u78 78) u120 120)⟩⟩,⟨⟨⟨Z175,(R Z5004 u109 109),Z175,Z175⟩,⟨(R u32 Z1200 32),(R Z6917 u16 16),(R u32 Z1200 32),(R u32 Z1200 32)⟩,(R u46 Z2353 46),Z3827⟩,⟨⟨Z476,(R Z5234 u127 127),Z476,Z476⟩,⟨(R u32 Z1516 32),(R Z7293 u16 16),(R u32 Z1516 32),(R u32 Z1516 32)⟩,Z2667,(R Z4182 u86 86)⟩,⟨⟨Z720,(R Z5528 u120 120),Z720,Z720⟩,⟨(R (R Z1816 u107 107) u115 115),(R Z7530 u64 64),(R (R Z1816 u107 107) u115 115),(R (R Z1816 u107 107) u115 115)⟩,(R u124 (R u123 Z3085 123) 124),(R Z4714 u120 120)⟩,⟨⟨(R u4 Z989 4),(R (R Z5817 u109 109) u112 112),(R u4 Z989 4),(R u4 Z989 4)⟩,Z2018,Z3501,(R Z4815 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4857 u78 78),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u117 Z1065 117),(R Z6730 u64 64),(R u117 Z1065 117),(R u117 Z1065 117)⟩,(R (R Z2080 u112 112) u120 120),Z3613⟩,⟨⟨(R (R Z279 u78 78) u86 86),(R Z5071 u86 86),(R (R Z279 u78 78) u86 86),(R (R Z279 u78 78) u86 86)⟩,⟨(R Z1335 u89 89),(R Z7035 u64 64),(R Z1335 u89 89),(R Z1335 u89 89)⟩,Z2405,Z3883⟩,⟨⟨(R u4 Z555 4),(R Z5356 u112 112),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1568,(R Z7408 u16 16),Z1568,Z1568⟩,(R u117 Z2751 117),(R Z4390 u109 109)⟩,⟨⟨Z753,(R Z5656 u112 112),Z753,Z753⟩,⟨(R u68 Z1862 68),Z7649,(R u68 Z1862 68),(R u68 Z1862 68)⟩,(R (R Z3232 u59 59) u64 64),(R (R (R Z4759 u78 78) u86 86) u107 107)⟩⟩,⟨⟨⟨Z88,(R (R (R Z4879 u78 78) u109 109) u120 120),Z88,Z88⟩,⟨Z1151,(R Z6790 u16 16),Z1151,Z1151⟩,Z2194,Z3683⟩,⟨⟨(R u4 Z335 4),(R (R Z5140 u86 86) u109 109),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R u124 Z1435 124),(R Z7117 u64 64),(R u124 Z1435 124),(R u124 Z1435 124)⟩,Z2423,(R (R Z4020 u78 78) u109 109)⟩,⟨⟨Z603,(R Z5404 u120 120),Z603,Z603⟩,⟨(R (R u32 (R Z1632 u16 16) 32) u64 64),(R Z7441 u16 16),(R (R u32 (R Z1632 u16 16) 32) u64 64),(R (R u32 (R Z1632 u16 16) 32) u64 64)⟩,(R u53 Z2808 53),(R Z4552 u127 127)⟩,⟨⟨Z864,(R (R Z5717 u107 107) u109 109),Z864,Z864⟩,⟨(R u46 Z1942 46),(R Z7687 u64 64),(R u46 Z1942 46),(R u46 Z1942 46)⟩,Z3359,(R (R Z4780 u78 78) u120 120)⟩⟩,⟨⟨⟨(R u68 Z163 68),(R (R Z4913 u86 86) u109 109),(R u68 Z163 68),(R u68 Z163 68)⟩,⟨Z1178,Z6853,Z1178,Z1178⟩,(R Z2266 u60 60),Z3756⟩,⟨⟨Z387,(R (R Z5176 u86 86) u112 112),Z387,Z387⟩,⟨Z1500,(R Z7226 u64 64),Z1500,Z1500⟩,Z2582,(R Z4126 u86 86)⟩,⟨⟨(R u46 Z659 46),(R (R (R Z5484 u91 91) u109 109) u120 120),(R u46 Z659 46),(R u46 Z659 46)⟩,⟨Z1761,(R (R Z7478 u16 16) u64 64),Z1761,Z1761⟩,(R u57 Z2918 57),(R Z4644 u109 109)⟩,⟨⟨(R (R Z967 u91 91) u115 115),(R (R Z5770 u112 112) u120 120),(R (R Z967 u91 91) u115 115),(R (R Z967 u91 91) u115 115)⟩,⟨Z1995,Z7789,Z1995,Z1995⟩,Z3424,(R (R Z4801 u78 78) u91 91)⟩⟩,⟨⟨⟨(R u65 Z202 65),(R Z5014 u112 112),(R u65 Z202 65),(R u65 Z202 65)⟩,⟨(R (R (R Z1232 u86 86) u96 96) u120 120),(R Z6940 u16 16),(R (R (R Z1232 u86 86) u96 96) u120 120),(R (R (R Z1232 u86 86) u96 96) u120 120)⟩,(R u46 Z2357 46),Z3832⟩,⟨⟨(R Z491 u78 78),(R Z5269 u109 109),(R Z491 u78 78),(R Z491 u78 78)⟩,⟨(R (R (R Z1547 u78 78) u86 86) u96 96),(R Z7298 u16 16),(R (R (R Z1547 u78 78) u86 86) u96 96),(R (R (R Z1547 u78 78) u86 86) u96 96)⟩,(R u124 Z2707 124),Z4274⟩,⟨⟨(R Z728 u16 16),(R Z5543 u109 109),(R Z728 u16 16),(R Z728 u16 16)⟩,⟨(R u4 Z1825 4),Z7569,(R u4 Z1825 4),(R u4 Z1825 4)⟩,(R u124 Z3095 124),(R Z4735 u78 78)⟩,⟨⟨(R u68 Z1004 68),(R (R Z5824 u109 109) u120 120),(R u68 Z1004 68),(R u68 Z1004 68)⟩,Z2024,Z3527,(R Z4820 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),(R Z4838 u78 78),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u68 Z1013 68),(R (R Z5837 u109 109) u127 127),(R u68 Z1013 68),(R u68 Z1013 68)⟩,Z2029,Z3570⟩,⟨⟨(R u65 Z213 65),(R (R Z5032 u109 109) u120 120),(R u65 Z213 65),(R u65 Z213 65)⟩,⟨(R u57 Z1248 57),Z6972,(R u57 Z1248 57),(R u57 Z1248 57)⟩,(R u46 Z2362 46),Z3861⟩,⟨⟨Z512,(R (R Z5288 u109 109) u120 120),Z512,Z512⟩,⟨(R u32 Z1555 32),Z7334,(R u32 Z1555 32),(R u32 Z1555 32)⟩,(R u53 Z2726 53),Z4306⟩,⟨⟨Z736,(R (R Z5559 u109 109) u112 112),Z736,Z736⟩,⟨(R u4 Z1834 4),(R Z7604 u64 64),(R u4 Z1834 4),(R u4 Z1834 4)⟩,(R u57 (R u53 Z3110 53) 57),(R (R Z4744 u78 78) u112 112)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4864 u78 78) u120 120),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1097,Z6776,Z1097,Z1097⟩,Z2136,Z3632⟩,⟨⟨Z303,(R (R (R Z5095 u86 86) u91 91) u112 112),Z303,Z303⟩,⟨Z1346,(R Z7068 u16 16),Z1346,Z1346⟩,Z2410,(R (R Z3978 u78 78) u86 86)⟩,⟨⟨(R u68 Z577 68),(R (R Z5383 u107 107) u112 112),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1593,(R (R Z7422 u16 16) u64 64),Z1593,Z1593⟩,(R u53 Z2756 53),Z4472⟩,⟨⟨(R (R Z806 u78 78) u112 112),(R (R Z5676 u107 107) u120 120),(R (R Z806 u78 78) u112 112),(R (R Z806 u78 78) u112 112)⟩,⟨(R u53 Z1885 53),Z7655,(R u53 Z1885 53),(R u53 Z1885 53)⟩,(R (R (R (R Z3314 u96 96) u112 112) u120 120) u127 127),(R (R (R Z4764 u78 78) u86 86) u120 120)⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R (R (R Z4885 u78 78) u112 112) u120 120),(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1160,Z6803,Z1160,Z1160⟩,(R Z2212 u59 59),Z3719⟩,⟨⟨(R u4 Z353 4),(R (R (R Z5157 u86 86) u107 107) u109 109),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1470,Z7140,Z1470,Z1470⟩,(R (R (R Z2452 u107 107) u112 112) u127 127),(R (R Z4033 u78 78) u120 120)⟩,⟨⟨Z620,(R (R Z5430 u91 91) u127 127),Z620,Z620⟩,⟨(R u65 Z1698 65),(R Z7455 u16 16),(R u65 Z1698 65),(R u65 Z1698 65)⟩,(R u53 Z2819 53),(R (R Z4590 u107 107) u109 109)⟩,⟨⟨(R Z911 u86 86),(R (R Z5728 u109 109) u120 120),(R Z911 u86 86),(R Z911 u86 86)⟩,⟨Z1966,Z7720,Z1966,Z1966⟩,Z3382,(R Z4788 u78 78)⟩⟩,⟨⟨⟨(R u68 Z168 68),(R (R Z4959 u91 91) u112 112),(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1183,(R Z6873 u64 64),Z1183,Z1183⟩,(R (R Z2290 u107 107) u112 112),Z3780⟩,⟨⟨(R u65 Z418 65),(R Z5200 u109 109),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1508,(R Z7256 u64 64),Z1508,Z1508⟩,(R (R Z2607 u113 113) u122 122),(R Z4150 u86 86)⟩,⟨⟨(R u46 Z671 46),(R (R Z5492 u91 91) u112 112),(R u46 Z671 46),(R u46 Z671 46)⟩,⟨Z1782,(R (R Z7487 u16 16) u64 64),Z1782,Z1782⟩,(R u57 Z2952 57),(R (R Z4654 u112 112) u115 115)⟩,⟨⟨(R u4 Z976 4),(R (R Z5794 u107 107) u109 109),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z2008,(R Z7822 u64 64),Z2008,Z2008⟩,Z3441,(R (R (R Z4806 u78 78) u91 91) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4842 u78 78) u112 112),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u53 Z1027 53),(R (R Z5845 u112 112) u115 115),(R u53 Z1027 53),(R u53 Z1027 53)⟩,Z2038,Z3585⟩,⟨⟨Z225,(R (R Z5038 u112 112) u120 120),Z225,Z225⟩,⟨Z1310,(R Z7000 u64 64),Z1310,Z1310⟩,(R u46 Z2366 46),Z3874⟩,⟨⟨Z518,(R Z5296 u112 112),Z518,Z518⟩,⟨(R u32 Z1559 32),Z7364,(R u32 Z1559 32),(R u32 Z1559 32)⟩,(R u53 Z2735 53),(R (R Z4338 u91 91) u109 109)⟩,⟨⟨Z740,(R (R Z5565 u109 109) u127 127),Z740,Z740⟩,⟨(R u68 Z1848 68),Z7633,(R u68 Z1848 68),(R u68 Z1848 68)⟩,Z3158,(R (R Z4751 u78 78) u86 86)⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R (R (R Z4869 u78 78) u107 107) u112 112),(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨Z1102,(R Z6781 u16 16),Z1102,Z1102⟩,Z2151,Z3639⟩,⟨⟨Z323,(R (R Z5108 u86 86) u112 112),Z323,Z323⟩,⟨(R Z1363 u59 59),(R Z7073 u16 16),(R Z1363 u59 59),(R Z1363 u59 59)⟩,Z2414,(R Z3988 u78 78)⟩,⟨⟨(R u68 Z586 68),(R Z5395 u109 109),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R u32 Z1607 32),(R Z7428 u16 16),(R u32 Z1607 32),(R u32 Z1607 32)⟩,(R u53 Z2762 53),(R Z4498 u120 120)⟩,⟨⟨(R (R (R Z810 u78 78) u96 96) u112 112),(R (R Z5686 u109 109) u127 127),(R (R (R Z810 u78 78) u96 96) u112 112),(R (R (R Z810 u78 78) u96 96) u112 112)⟩,⟨(R u117 Z1909 117),(R Z7666 u64 64),(R u117 Z1909 117),(R u117 Z1909 117)⟩,Z3339,(R (R Z4769 u78 78) u91 91)⟩⟩,⟨⟨⟨(R u4 Z153 4),(R (R Z4893 u78 78) u127 127),(R u4 Z153 4),(R u4 Z153 4)⟩,⟨Z1164,Z6823,Z1164,Z1164⟩,Z2242,Z3729⟩,⟨⟨(R u68 Z367 68),(R (R Z5166 u86 86) u109 109),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1481,(R Z7189 u16 16),Z1481,Z1481⟩,(R u46 Z2465 46),(R Z4052 u86 86)⟩,⟨⟨(R Z646 u78 78),(R (R Z5457 u91 91) u112 112),(R Z646 u78 78),(R Z646 u78 78)⟩,⟨Z1735,(R Z7465 u16 16),Z1735,Z1735⟩,Z2878,(R (R Z4622 u109 109) u112 112)⟩,⟨⟨(R Z916 u86 86),(R (R Z5737 u112 112) u127 127),(R Z916 u86 86),(R Z916 u86 86)⟩,⟨(R Z1974 u110 110),(R Z7747 u64 64),(R Z1974 u110 110),(R Z1974 u110 110)⟩,Z3390,(R (R Z4792 u78 78) u112 112)⟩⟩,⟨⟨⟨(R u68 Z172 68),(R Z4972 u112 112),(R u68 Z172 68),(R u68 Z172 68)⟩,⟨(R u32 Z1193 32),(R Z6902 u16 16),(R u32 Z1193 32),(R u32 Z1193 32)⟩,(R u46 Z2350 46),Z3806⟩,⟨⟨Z461,(R (R Z5218 u91 91) u120 120),Z461,Z461⟩,⟨(R u32 Z1513 32),Z7280,(R u32 Z1513 32),(R u32 Z1513 32)⟩,Z2623,(R Z4166 u86 86)⟩,⟨⟨Z717,Z5521,Z717,Z717⟩,⟨(R Z1813 u107 107),Z7504,(R Z1813 u107 107),(R Z1813 u107 107)⟩,(R u57 Z2956 57),(R (R Z4672 u112 112) u127 127)⟩,⟨⟨(R u4 Z984 4),(R (R (R Z5801 u107 107) u112 112) u127 127),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z2012,(R Z7841 u64 64),Z2012,Z2012⟩,Z3489,(R (R Z4811 u78 78) u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4850 u78 78) u107 107),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u53 Z1041 53),(R (R Z5852 u112 112) u127 127),(R u53 Z1041 53),(R u53 Z1041 53)⟩,Z2060,Z3593⟩,⟨⟨Z251,(R (R Z5065 u86 86) u109 109),Z251,Z251⟩,⟨Z1326,Z7024,Z1326,Z1326⟩,Z2402,Z3880⟩,⟨⟨Z546,(R (R Z5319 u91 91) u109 109),Z546,Z546⟩,⟨(R u32 Z1563 32),Z7389,(R u32 Z1563 32),(R u32 Z1563 32)⟩,(R u117 Z2741 117),(R (R Z4354 u91 91) u120 120)⟩,⟨⟨Z749,(R Z5570 u112 112),Z749,Z749⟩,⟨(R u68 Z1857 68),Z7645,(R u68 Z1857 68),(R u68 Z1857 68)⟩,(R (R Z3206 u122 122) u125 125),(R (R Z4756 u78 78) u86 86)⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R (R Z4874 u78 78) u107 107),(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨Z1135,(R Z6786 u16 16),Z1135,Z1135⟩,(R (R Z2184 u105 105) u110 110),Z3645⟩,⟨⟨Z330,(R (R Z5130 u86 86) u109 109),Z330,Z330⟩,⟨(R u32 Z1399 32),Z7084,(R u32 Z1399 32),(R u32 Z1399 32)⟩,Z2418,(R Z4004 u78 78)⟩,⟨⟨(R u68 Z592 68),(R (R Z5399 u112 112) u120 120),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R (R u32 (R Z1629 u16 16) 32) u64 64),(R Z7434 u16 16),(R (R u32 (R Z1629 u16 16) 32) u64 64),(R (R u32 (R Z1629 u16 16) 32) u64 64)⟩,(R u117 Z2787 117),(R Z4528 u112 112)⟩,⟨⟨(R u65 Z840 65),(R Z5691 u112 112),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u46 Z1935 46),Z7679,(R u46 Z1935 46),(R u46 Z1935 46)⟩,Z3353,(R (R Z4776 u78 78) u109 109)⟩⟩,⟨⟨⟨(R u68 Z160 68),(R (R (R Z4900 u78 78) u120 120) u127 127),(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z1175,(R Z6847 u64 64),Z1175,Z1175⟩,Z2253,Z3738⟩,⟨⟨(R u68 Z377 68),(R (R (R Z5171 u86 86) u109 109) u127 127),(R u68 Z377 68),(R u68 Z377 68)⟩,⟨(R Z1497 u125 125),(R Z7197 u16 16),(R Z1497 u125 125),(R Z1497 u125 125)⟩,Z2560,(R Z4118 u127 127)⟩,⟨⟨(R (R Z650 u78 78) u109 109),(R (R (R Z5477 u91 91) u107 107) u120 120),(R (R Z650 u78 78) u109 109),(R (R Z650 u78 78) u109 109)⟩,⟨Z1750,(R Z7474 u16 16),Z1750,Z1750⟩,(R Z2884 u64 64),(R (R Z4629 u109 109) u115 115)⟩,⟨⟨Z942,(R (R Z5764 u109 109) u120 120),Z942,Z942⟩,⟨Z1982,(R Z7767 u64 64),Z1982,Z1982⟩,Z3417,(R Z4797 u78 78)⟩⟩,⟨⟨⟨(R u1 Z176 1),(R Z5005 u112 112),(R u1 Z176 1),(R u1 Z176 1)⟩,⟨(R u32 Z1202 32),(R Z6933 u16 16),(R u32 Z1202 32),(R u32 Z1202 32)⟩,(R u46 Z2354 46),Z3829⟩,⟨⟨Z482,(R Z5250 u109 109),Z482,Z482⟩,⟨Z1517,(R Z7295 u16 16),Z1517,Z1517⟩,Z2670,(R Z4196 u91 91)⟩,⟨⟨Z722,(R Z5531 u127 127),Z722,Z722⟩,⟨(R (R Z1817 u107 107) u115 115),(R Z7538 u64 64),(R (R Z1817 u107 107) u115 115),(R (R Z1817 u107 107) u115 115)⟩,(R u124 (R u123 Z3086 123) 124),(R (R Z4720 u120 120) u127 127)⟩,⟨⟨(R u4 Z990 4),(R (R (R Z5819 u109 109) u112 112) u120 120),(R u4 Z990 4),(R u4 Z990 4)⟩,Z2020,Z3503,(R (R Z4817 u78 78) u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z4858 u78 78) u127 127),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u117 Z1067 117),(R Z6733 u16 16),(R u117 Z1067 117),(R u117 Z1067 117)⟩,(R (R Z2081 u112 112) u120 120),Z3614⟩,⟨⟨(R (R Z280 u78 78) u86 86),(R (R Z5072 u86 86) u127 127),(R (R Z280 u78 78) u86 86),(R (R Z280 u78 78) u86 86)⟩,⟨(R (R Z1336 u89 89) u122 122),(R Z7038 u16 16),(R (R Z1336 u89 89) u122 122),(R (R Z1336 u89 89) u122 122)⟩,Z2406,Z3884⟩,⟨⟨(R u4 Z560 4),(R Z5359 u120 120),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1569,(R Z7412 u16 16),Z1569,Z1569⟩,(R (R u117 (R Z2752 u113 113) 117) u125 125),(R Z4394 u112 112)⟩,⟨⟨Z754,(R Z5662 u127 127),Z754,Z754⟩,⟨(R u68 Z1863 68),Z7650,(R u68 Z1863 68),(R u68 Z1863 68)⟩,(R (R Z3233 u59 59) u64 64),(R (R (R Z4760 u78 78) u86 86) u109 109)⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R (R Z4881 u78 78) u109 109),(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1153,(R Z6791 u16 16),Z1153,Z1153⟩,Z2196,Z3684⟩,⟨⟨(R u4 Z340 4),(R (R Z5141 u86 86) u112 112),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R u124 Z1436 124),Z7126,(R u124 Z1436 124),(R u124 Z1436 124)⟩,(R (R (R (R Z2448 u107 107) u109 109) u112 112) u127 127),(R (R Z4024 u78 78) u112 112)⟩,⟨⟨Z605,(R (R Z5422 u91 91) u107 107),Z605,Z605⟩,⟨Z1659,(R (R Z7443 u16 16) u64 64),Z1659,Z1659⟩,(R u53 Z2809 53),(R Z4558 u109 109)⟩,⟨⟨Z882,(R (R Z5718 u107 107) u112 112),Z882,Z882⟩,⟨Z1951,(R Z7696 u64 64),Z1951,Z1951⟩,Z3373,(R Z4782 u78 78)⟩⟩,⟨⟨⟨(R u68 Z164 68),(R (R Z4914 u86 86) u112 112),(R u68 Z164 68),(R u68 Z164 68)⟩,⟨Z1179,(R Z6855 u64 64),Z1179,Z1179⟩,(R Z2267 u60 60),Z3758⟩,⟨⟨(R u1 Z389 1),(R (R (R Z5177 u86 86) u112 112) u127 127),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u32 Z1501 32),Z7228,(R u32 Z1501 32),(R u32 Z1501 32)⟩,Z2585,(R (R Z4130 u86 86) u91 91)⟩,⟨⟨Z660,(R (R Z5486 u91 91) u109 109),Z660,Z660⟩,⟨Z1762,(R Z7480 u16 16),Z1762,Z1762⟩,(R u57 Z2927 57),(R (R Z4646 u109 109) u127 127)⟩,⟨⟨(R (R Z968 u91 91) u115 115),(R Z5772 u112 112),(R (R Z968 u91 91) u115 115),(R (R Z968 u91 91) u115 115)⟩,⟨Z1998,(R Z7795 u64 64),Z1998,Z1998⟩,Z3425,(R (R Z4802 u78 78) u91 91)⟩⟩,⟨⟨⟨(R u65 Z206 65),(R (R Z5021 u107 107) u109 109),(R u65 Z206 65),(R u65 Z206 65)⟩,⟨(R (R Z1233 u96 96) u120 120),(R Z6941 u16 16),(R (R Z1233 u96 96) u120 120),(R (R Z1233 u96 96) u120 120)⟩,(R u46 Z2358 46),Z3835⟩,⟨⟨(R Z492 u78 78),(R Z5270 u112 112),(R Z492 u78 78),(R Z492 u78 78)⟩,⟨(R (R (R Z1550 u78 78) u86 86) u96 96),(R Z7302 u16 16),(R (R (R Z1550 u78 78) u86 86) u96 96),(R (R (R Z1550 u78 78) u86 86) u96 96)⟩,(R (R Z2715 u115 115) u120 120),(R Z4282 u109 109)⟩,⟨⟨Z732,(R Z5544 u112 112),Z732,Z732⟩,⟨(R u4 Z1827 4),(R Z7577 u64 64),(R u4 Z1827 4),(R u4 Z1827 4)⟩,(R u124 Z3096 124),(R (R Z4736 u78 78) u91 91)⟩,⟨⟨(R u68 Z1006 68),(R (R Z5827 u109 109) u127 127),(R u68 Z1006 68),(R u68 Z1006 68)⟩,Z2025,Z3528,(R (R Z4821 u78 78) u115 115)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R Z4839 u78 78),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u68 Z1015 68),(R Z5841 u112 112),(R u68 Z1015 68),(R u68 Z1015 68)⟩,Z2030,Z3575⟩,⟨⟨(R u65 Z214 65),(R Z5034 u109 109),(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1288,Z6973,Z1288,Z1288⟩,(R u46 Z2363 46),Z3866⟩,⟨⟨Z514,(R Z5290 u109 109),Z514,Z514⟩,⟨(R u32 Z1556 32),(R Z7342 u64 64),(R u32 Z1556 32),(R u32 Z1556 32)⟩,(R u53 Z2728 53),(R Z4322 u91 91)⟩,⟨⟨Z737,(R (R Z5561 u109 109) u115 115),Z737,Z737⟩,⟨(R u4 Z1836 4),Z7620,(R u4 Z1836 4),(R u4 Z1836 4)⟩,(R u57 (R u53 Z3116 53) 57),(R (R Z4747 u78 78) u120 120)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4866 u78 78),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1098,(R Z6778 u64 64),Z1098,Z1098⟩,Z2145,Z3633⟩,⟨⟨Z306,(R (R (R Z5098 u86 86) u91 91) u120 120),Z306,Z306⟩,⟨Z1347,(R Z7070 u16 16),Z1347,Z1347⟩,Z2411,(R (R Z3980 u78 78) u86 86)⟩,⟨⟨(R u68 Z580 68),(R (R Z5389 u107 107) u127 127),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R (R (R Z1601 u91 91) u96 96) u127 127),(R Z7423 u16 16),(R (R (R Z1601 u91 91) u96 96) u127 127),(R (R (R Z1601 u91 91) u96 96) u127 127)⟩,(R u53 Z2757 53),(R Z4484 u109 109)⟩,⟨⟨(R (R (R Z807 u78 78) u96 96) u112 112),(R (R Z5680 u109 109) u112 112),(R (R (R Z807 u78 78) u96 96) u112 112),(R (R (R Z807 u78 78) u96 96) u112 112)⟩,⟨(R u117 Z1900 117),Z7657,(R u117 Z1900 117),(R u117 Z1900 117)⟩,Z3319,(R (R Z4766 u78 78) u86 86)⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R (R Z4887 u78 78) u112 112),(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1161,Z6819,Z1161,Z1161⟩,(R Z2213 u59 59),Z3722⟩,⟨⟨(R u68 Z361 68),(R (R (R Z5158 u86 86) u107 107) u112 112),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1471,Z7142,Z1471,Z1471⟩,(R u46 Z2455 46),(R (R Z4036 u78 78) u120 120)⟩,⟨⟨Z621,(R (R Z5446 u91 91) u109 109),Z621,Z621⟩,⟨(R (R Z1706 u105 105) u113 113),(R Z7456 u16 16),(R (R Z1706 u105 105) u113 113),(R (R Z1706 u105 105) u113 113)⟩,(R u53 Z2820 53),(R (R Z4594 u107 107) u112 112)⟩,⟨⟨(R Z913 u86 86),(R (R Z5731 u109 109) u127 127),(R Z913 u86 86),(R Z913 u86 86)⟩,⟨(R Z1971 u110 110),Z7724,(R Z1971 u110 110),(R Z1971 u110 110)⟩,Z3384,(R Z4789 u78 78)⟩⟩,⟨⟨⟨(R u68 Z169 68),(R Z4960 u91 91),(R u68 Z169 68),(R u68 Z169 68)⟩,⟨(R u32 Z1184 32),Z6875,(R u32 Z1184 32),(R u32 Z1184 32)⟩,(R u46 Z2299 46),Z3787⟩,⟨⟨(R u65 Z424 65),(R Z5208 u91 91),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1510,Z7260,Z1510,Z1510⟩,(R (R Z2608 u113 113) u122 122),(R (R Z4157 u86 86) u109 109)⟩,⟨⟨(R u46 Z672 46),(R (R (R Z5493 u91 91) u112 112) u127 127),(R u46 Z672 46),(R u46 Z672 46)⟩,⟨Z1787,(R (R Z7488 u16 16) u64 64),Z1787,Z1787⟩,(R u57 Z2953 57),(R (R Z4658 u112 112) u120 120)⟩,⟨⟨(R u4 Z978 4),(R (R (R Z5795 u107 107) u109 109) u127 127),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z2009,Z7824,Z2009,Z2009⟩,Z3445,(R (R Z4807 u78 78) u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4845 u78 78) u120 120),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u53 Z1030 53),(R (R (R Z5846 u112 112) u115 115) u127 127),(R u53 Z1030 53),(R u53 Z1030 53)⟩,Z2044,Z3586⟩,⟨⟨Z228,(R Z5040 u112 112),Z228,Z228⟩,⟨Z1311,Z7004,Z1311,Z1311⟩,(R u46 Z2367 46),Z3875⟩,⟨⟨(R Z540 u91 91),(R (R Z5297 u112 112) u127 127),(R Z540 u91 91),(R Z540 u91 91)⟩,⟨(R u32 Z1560 32),Z7365,(R u32 Z1560 32),(R u32 Z1560 32)⟩,(R u53 Z2736 53),(R (R Z4340 u91 91) u109 109)⟩,⟨⟨Z741,(R Z5566 u112 112),Z741,Z741⟩,⟨(R u68 Z1851 68),Z7634,(R u68 Z1851 68),(R u68 Z1851 68)⟩,(R Z3180 u64 64),(R (R Z4752 u78 78) u86 86)⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R (R Z4870 u78 78) u107 107),(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨Z1129,(R Z6782 u16 16),Z1129,Z1129⟩,(R u46 Z2154 46),Z3641⟩,⟨⟨Z327,(R (R Z5111 u86 86) u120 120),Z327,Z327⟩,⟨Z1394,(R Z7079 u16 16),Z1394,Z1394⟩,Z2415,(R (R Z3991 u78 78) u91 91)⟩,⟨⟨(R u68 Z587 68),(R (R Z5396 u109 109) u127 127),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R u32 Z1611 32),(R Z7429 u16 16),(R u32 Z1611 32),(R u32 Z1611 32)⟩,(R u53 Z2763 53),(R Z4510 u127 127)⟩,⟨⟨Z811,(R Z5687 u112 112),Z811,Z811⟩,⟨(R u117 Z1913 117),(R Z7672 u64 64),(R u117 Z1913 117),(R u117 Z1913 117)⟩,Z3341,(R Z4770 u78 78)⟩⟩,⟨⟨⟨(R u4 Z154 4),(R (R (R Z4894 u78 78) u115 115) u120 120),(R u4 Z154 4),(R u4 Z154 4)⟩,⟨Z1165,(R Z6828 u64 64),Z1165,Z1165⟩,Z2243,Z3732⟩,⟨⟨(R u68 Z371 68),(R (R (R Z5167 u86 86) u109 109) u115 115),(R u68 Z371 68),(R u68 Z371 68)⟩,⟨Z1487,(R Z7190 u16 16),Z1487,Z1487⟩,(R (R Z2479 u16 16) u64 64),Z4080⟩,⟨⟨(R (R Z647 u78 78) u109 109),(R (R Z5466 u91 91) u112 112),(R (R Z647 u78 78) u109 109),(R (R Z647 u78 78) u109 109)⟩,⟨Z1736,(R Z7471 u16 16),Z1736,Z1736⟩,(R Z2880 u64 64),(R (R Z4624 u109 109) u112 112)⟩,⟨⟨Z935,(R (R Z5746 u115 115) u127 127),Z935,Z935⟩,⟨(R Z1975 u110 110),(R Z7753 u64 64),(R Z1975 u110 110),(R Z1975 u110 110)⟩,Z3412,(R Z4793 u78 78)⟩⟩,⟨⟨⟨(R u68 Z173 68),(R Z4975 u120 120),(R u68 Z173 68),(R u68 Z173 68)⟩,⟨(R u32 Z1196 32),Z6914,(R u32 Z1196 32),(R u32 Z1196 32)⟩,(R u46 Z2351 46),Z3823⟩,⟨⟨Z462,(R (R Z5221 u91 91) u127 127),Z462,Z462⟩,⟨(R u32 Z1514 32),Z7284,(R u32 Z1514 32),(R u32 Z1514 32)⟩,(R Z2634 u59 59),(R (R Z4174 u86 86) u120 120)⟩,⟨⟨Z718,(R Z5524 u109 109),Z718,Z718⟩,⟨(R Z1814 u115 115),(R Z7511 u64 64),(R Z1814 u115 115),(R Z1814 u115 115)⟩,(R u124 (R u123 Z3083 123) 124),(R Z4678 u120 120)⟩,⟨⟨(R u4 Z986 4),(R (R (R Z5813 u107 107) u120 120) u127 127),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z2013,(R Z7852 u64 64),Z2013,Z2013⟩,Z3493,(R (R (R Z4812 u78 78) u91 91) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4852 u78 78) u112 112),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u117 Z1062 117),Z6457,(R u117 Z1062 117),(R u117 Z1062 117)⟩,(R (R Z2077 u112 112) u120 120),Z3595⟩,⟨⟨(R (R Z275 u78 78) u86 86),(R (R Z5066 u86 86) u112 112),(R (R Z275 u78 78) u86 86),(R (R Z275 u78 78) u86 86)⟩,⟨Z1328,(R Z7026 u64 64),Z1328,Z1328⟩,Z2403,Z3881⟩,⟨⟨(R u4 Z548 4),(R (R Z5323 u91 91) u120 120),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1564,(R Z7399 u16 16),Z1564,Z1564⟩,(R u117 Z2744 117),(R Z4362 u91 91)⟩,⟨⟨Z751,(R (R Z5571 u112 112) u127 127),Z751,Z751⟩,⟨(R u68 Z1859 68),Z7646,(R u68 Z1859 68),(R u68 Z1859 68)⟩,(R (R (R Z3207 u110 110) u122 122) u125 125),(R (R Z4757 u78 78) u86 86)⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R (R (R Z4875 u78 78) u107 107) u127 127),(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨Z1137,(R Z6787 u16 16),Z1137,Z1137⟩,(R (R (R Z2185 u105 105) u110 110) u122 122),Z3647⟩,⟨⟨Z332,(R (R Z5131 u86 86) u112 112),Z332,Z332⟩,⟨(R u32 Z1400 32),Z7108,(R u32 Z1400 32),(R u32 Z1400 32)⟩,Z2420,(R Z4008 u78 78)⟩,⟨⟨Z599,(R Z5401 u112 112),Z599,Z599⟩,⟨(R (R u32 (R Z1630 u16 16) 32) u64 64),(R Z7435 u16 16),(R (R u32 (R Z1630 u16 16) 32) u64 64),(R (R u32 (R Z1630 u16 16) 32) u64 64)⟩,(R (R Z2805 u86 86) u120 120),(R Z4538 u120 120)⟩,⟨⟨(R u65 Z843 65),(R (R Z5692 u112 112) u127 127),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1937,(R Z7681 u64 64),Z1937,Z1937⟩,Z3355,(R (R Z4777 u78 78) u112 112)⟩⟩,⟨⟨⟨(R u68 Z161 68),(R (R Z4903 u78 78) u127 127),(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z1176,Z6850,Z1176,Z1176⟩,Z2255,Z3739⟩,⟨⟨(R u68 Z378 68),(R (R Z5172 u86 86) u112 112),(R u68 Z378 68),(R u68 Z378 68)⟩,⟨(R (R Z1498 u89 89) u125 125),(R Z7199 u16 16),(R (R Z1498 u89 89) u125 125),(R (R Z1498 u89 89) u125 125)⟩,Z2576,(R Z4120 u127 127)⟩,⟨⟨Z657,(R (R (R Z5480 u91 91) u107 107) u127 127),Z657,Z657⟩,⟨Z1755,(R Z7476 u16 16),Z1755,Z1755⟩,(R Z2885 u64 64),(R (R Z4634 u109 109) u120 120)⟩,⟨⟨Z944,(R Z5766 u109 109),Z944,Z944⟩,⟨Z1984,(R Z7768 u64 64),Z1984,Z1984⟩,Z3420,(R (R Z4798 u78 78) u127 127)⟩⟩,⟨⟨⟨(R u1 Z180 1),(R Z5011 u127 127),(R u1 Z180 1),(R u1 Z180 1)⟩,⟨(R (R (R Z1230 u86 86) u96 96) u120 120),(R Z6934 u16 16),(R (R (R Z1230 u86 86) u96 96) u120 120),(R (R (R Z1230 u86 86) u96 96) u120 120)⟩,(R u46 Z2355 46),Z3830⟩,⟨⟨(R Z487 u78 78),(R Z5251 u112 112),(R Z487 u78 78),(R Z487 u78 78)⟩,⟨Z1518,(R Z7296 u16 16),Z1518,Z1518⟩,(R Z2690 u60 60),(R Z4220 u107 107)⟩,⟨⟨Z723,(R Z5535 u112 112),Z723,Z723⟩,⟨Z1818,(R Z7565 u64 64),Z1818,Z1818⟩,(R u124 (R u123 Z3087 123) 124),(R Z4730 u127 127)⟩,⟨⟨(R u68 Z999 68),(R (R Z5821 u109 109) u112 112),(R u68 Z999 68),(R u68 Z999 68)⟩,Z2021,Z3505,(R (R Z4818 u78 78) u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R Z4859 u78 78) u107 107),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u117 Z1069 117),Z6745,(R u117 Z1069 117),(R u117 Z1069 117)⟩,(R (R Z2082 u112 112) u120 120),Z3617⟩,⟨⟨Z281,(R (R Z5081 u86 86) u112 112),Z281,Z281⟩,⟨(R (R Z1337 u89 89) u122 122),(R Z7053 u16 16),(R (R Z1337 u89 89) u122 122),(R (R Z1337 u89 89) u122 122)⟩,Z2407,Z3885⟩,⟨⟨(R u4 Z561 4),(R Z5365 u109 109),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1571,(R Z7414 u16 16),Z1571,Z1571⟩,Z2753,Z4398⟩,⟨⟨Z756,(R Z5664 u109 109),Z756,Z756⟩,⟨(R u68 Z1864 68),(R Z7651 u64 64),(R u68 Z1864 68),(R u68 Z1864 68)⟩,(R (R Z3234 u59 59) u64 64),(R (R (R Z4761 u78 78) u86 86) u112 112)⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R (R (R Z4882 u78 78) u109 109) u127 127),(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1156,(R (R Z6792 u16 16) u64 64),Z1156,Z1156⟩,Z2198,Z3686⟩,⟨⟨(R u4 Z341 4),(R (R Z5149 u86 86) u109 109),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨(R (R Z1441 u91 91) u96 96),(R Z7127 u64 64),(R (R Z1441 u91 91) u96 96),(R (R Z1441 u91 91) u96 96)⟩,(R (R (R Z2449 u107 107) u109 109) u112 112),(R Z4026 u78 78)⟩,⟨⟨Z609,(R (R Z5423 u91 91) u109 109),Z609,Z609⟩,⟨(R u1 Z1663 1),(R Z7448 u16 16),(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R u53 Z2810 53),(R Z4562 u112 112)⟩,⟨⟨Z885,(R (R Z5721 u107 107) u120 120),Z885,Z885⟩,⟨Z1954,Z7700,Z1954,Z1954⟩,Z3375,(R (R Z4783 u78 78) u127 127)⟩⟩,⟨⟨⟨(R u68 Z165 68),(R Z4951 u127 127),(R u68 Z165 68),(R u68 Z165 68)⟩,⟨Z1180,Z6860,Z1180,Z1180⟩,(R Z2268 u60 60),Z3762⟩,⟨⟨(R u1 Z392 1),(R (R Z5188 u86 86) u120 120),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u32 Z1502 32),Z7229,(R u32 Z1502 32),(R u32 Z1502 32)⟩,Z2598,(R Z4134 u86 86)⟩,⟨⟨(R u46 Z661 46),(R (R (R Z5487 u91 91) u109 109) u127 127),(R u46 Z661 46),(R u46 Z661 46)⟩,⟨Z1763,(R Z7481 u16 16),Z1763,Z1763⟩,(R u57 Z2928 57),(R (R Z4648 u109 109) u127 127)⟩,⟨⟨(R (R Z969 u91 91) u115 115),(R (R Z5773 u112 112) u127 127),(R (R Z969 u91 91) u115 115),(R (R Z969 u91 91) u115 115)⟩,⟨Z2004,Z7805,Z2004,Z2004⟩,Z3427,(R (R Z4803 u78 78) u91 91)⟩⟩,⟨⟨⟨(R u65 Z207 65),(R (R Z5022 u107 107) u112 112),(R u65 Z207 65),(R u65 Z207 65)⟩,⟨(R (R (R Z1234 u86 86) u96 96) u120 120),(R Z6943 u16 16),(R (R (R Z1234 u86 86) u96 96) u120 120),(R (R (R Z1234 u86 86) u96 96) u120 120)⟩,(R u46 Z2359 46),Z3837⟩,⟨⟨Z493,(R (R Z5277 u107 107) u109 109),Z493,Z493⟩,⟨(R (R (R Z1552 u78 78) u86 86) u96 96),(R Z7304 u16 16),(R (R (R Z1552 u78 78) u86 86) u96 96),(R (R (R Z1552 u78 78) u86 86) u96 96)⟩,(R u53 Z2721 53),(R Z4286 u112 112)⟩,⟨⟨Z733,(R (R Z5551 u107 107) u109 109),Z733,Z733⟩,⟨(R u4 Z1828 4),(R Z7587 u64 64),(R u4 Z1828 4),(R u4 Z1828 4)⟩,(R u124 Z3097 124),(R Z4737 u78 78)⟩,⟨⟨(R u68 Z1008 68),(R (R (R Z5828 u109 109) u115 115) u120 120),(R u68 Z1008 68),(R u68 Z1008 68)⟩,Z2026,Z3531,(R (R Z4822 u78 78) u120 120)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p18816 ok18816)
