import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1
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
private def s37902 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3178801) (lf 122055857520662) (lf 90117)) (node (lf 55528894341157) (lf 138547391594608) (lf 55528894341157) (lf 55528894341157)) (node (lf 11953940559313576148996) (lf 837768492777685044) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 15101272273) (lf 846773493613166640) (lf 15101272273) (lf 15101272273))) (node (node (lf 1646725) (lf 3424613) (lf 1044926383753330726) (lf 1646725)) (node (lf 26941055082509) (lf 1135019264605519900) (lf 26941055082509) (lf 26941055082509)) (node (lf 12248998395249496195084) (lf 139650460008506) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 2056431) (lf 999877191997177868) (lf 2056431) (lf 2056431))) (node (node (lf 5436219409) (lf 1105948) (lf 936838887815757860) (lf 5436219409)) (node (lf 1466419) (lf 8265069173412979130398) (lf 1466419) (lf 1466419)) (node (lf 101553310987325458780586000) (lf 15033172058) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 2023669) (lf 6936651389728249266190) (lf 2023669) (lf 2023669))) (node (node (lf 12416458905) (lf 963872583899070522) (lf 122058944577598) (lf 12416458905)) (node (lf 94905178124558541550665770) (lf 94565516918828) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 135804653068439) (lf 1022408384810631188) (lf 135804653068439) (lf 135804653068439)) (node (lf 2089185) (lf 936836693356052500) (lf 2089185) (lf 2089185)))) (node (node (node (lf 1335429) (lf 3506491) (lf 936836693758705690) (lf 1335429)) (node (lf 11745435815) (lf 1008893184392282140) (lf 11745435815) (lf 11745435815)) (node (lf 127007486189767) (lf 963869283820683316) (lf 127007486189767) (lf 127007486189767)) (node (lf 107598678076771388835266596) (lf 124806918291512) (lf 107598678076771388835266596) (lf 107598678076771388835266596))) (node (node (lf 10403045515) (lf 3408241) (lf 122058140024888) (lf 10403045515)) (node (lf 103915460010125) (lf 126450683035676) (lf 103915460010125) (lf 103915460010125)) (node (lf 121509793800333) (lf 123158993305676) (lf 121509793800333) (lf 121509793800333)) (node (lf 7315693613) (lf 990876589812301836) (lf 7315693613) (lf 7315693613))) (node (node (lf 10134659219) (lf 86870344990750) (lf 828759092620623920) (lf 10134659219)) (node (lf 31339638464533) (lf 10604019742) (lf 31339638464533) (lf 31339638464533)) (node (lf 6107619411) (lf 16912449636) (lf 6107619411) (lf 6107619411)) (node (lf 8389566565) (lf 999889286759481358) (lf 8389566565) (lf 8389566565))) (node (node (lf 102265185853578) (lf 112157702848519) (lf 999913479773749318) (lf 102265185853578)) (node (lf 33539064504349) (lf 7600869301964008489006) (lf 33539064504349) (lf 33539064504349)) (node (lf 123709622509721) (lf 124809469149206) (lf 123709622509721) (lf 123709622509721)) (node (lf 3227913) (lf 792714902438805524) (lf 3227913) (lf 3227913)))) (node (node (node (lf 303109) (lf 3260743) (lf 999900282681229338) (lf 303109)) (node (lf 7046832169) (lf 927837185984806940) (lf 7046832169) (lf 7046832169)) (node (lf 5436416069) (lf 12080513076) (lf 5436416069) (lf 5436416069)) (node (lf 1908841) (lf 124809065988158) (lf 1908841) (lf 1908841))) (node (node (lf 112711552868493) (lf 3441021) (lf 972885282389688388) (lf 112711552868493)) (node (lf 34637770743823) (lf 17046683676) (lf 34637770743823) (lf 34637770743823)) (node (lf 12322920481182758551566) (lf 113256409284686) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 8523735119) (lf 747674508118507532) (lf 8523735119) (lf 8523735119))) (node (node (lf 12147925139) (lf 94564711235591) (lf 8560226095687728234544) (lf 12147925139)) (node (lf 6936804533563976614036) (lf 7600869300864496861228) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 14832836757) (lf 1022407284762116108) (lf 14832836757) (lf 14832836757)) (node (lf 1024123) (lf 8560136005003482988558) (lf 1024123) (lf 1024123))) (node (node (lf 88521357615247) (lf 14362001415) (lf 88521357615247) (lf 88521357615247)) (node (lf 16980091053) (lf 7896134300734210031662) (lf 16980091053) (lf 16980091053)) (node (lf 140202833862863) (lf 138000521756720) (lf 140202833862863) (lf 140202833862863)) (node (lf 3195157) (lf 936830091722735636) (lf 3195157) (lf 3195157)))) (node (node (node (lf 204807) (lf 3227993) (lf 122060555894810) (lf 204807)) (node (lf 3959791659) (lf 12080021532) (lf 3959791659) (lf 3959791659)) (node (lf 8560262142083443769540) (lf 9298122885732774887482) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 909421) (lf 124809335406672) (lf 909421) (lf 909421))) (node (node (lf 113811198713999) (lf 94566925828124) (lf 6936768495413189017636) (lf 113811198713999)) (node (lf 1071953480082866318) (lf 98966650126366) (lf 1071953480082866318) (lf 1071953480082866318)) (node (lf 8781650092566125297862) (lf 14362034262) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 111225344864161882050265136) (lf 120955674804236) (lf 111225344864161882050265136) (lf 111225344864161882050265136))) (node (node (lf 14429708439) (lf 11677319173) (lf 1044956072177893432) (lf 14429708439)) (node (lf 1107986675349635222) (lf 918828889500385324) (lf 1107986675349635222) (lf 1107986675349635222)) (node (lf 47834326425623) (lf 1022413881966198798) (lf 47834326425623) (lf 47834326425623)) (node (lf 16980484317) (lf 720658413683654676) (lf 16980484317) (lf 16980484317))) (node (node (lf 10805829777) (lf 15033171973) (lf 10805829777) (lf 10805829777)) (node (lf 1548449) (lf 1144009971320176686) (lf 1548449) (lf 1548449)) (node (lf 193520556769360) (lf 1022418281489170468) (lf 193520556769360) (lf 193520556769360)) (node (lf 3195173) (lf 846764700942696470) (lf 3195173) (lf 3195173))))) (node (node (node (node (lf 155655) (lf 3309873) (lf 990906277297782806) (lf 155655)) (node (lf 99517413499043) (lf 139647037456496) (lf 99517413499043) (lf 99517413499043)) (node (lf 13758931139) (lf 9297996781644673400884) (lf 13758931139) (lf 13758931139)) (node (lf 8302034753247350751392) (lf 1022424879364341808) (lf 8302034753247350751392) (lf 8302034753247350751392))) (node (node (lf 1384601) (lf 3408231) (lf 882802294725836848) (lf 1384601)) (node (lf 90673421238059478307651596) (lf 1008919572671741980) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 114912724082885) (lf 927853680941187148) (lf 114912724082885) (lf 114912724082885)) (node (lf 1859755) (lf 6936642381429482881036) (lf 1859755) (lf 1859755))) (node (node (lf 14026940559) (lf 783713205506916382) (lf 999913477492047908) (lf 14026940559)) (node (lf 1482931) (lf 963857187716382750) (lf 1482931) (lf 1482931)) (node (lf 123709085573325) (lf 138546787516506) (lf 123709085573325) (lf 123709085573325)) (node (lf 2007219) (lf 693632412101591054) (lf 2007219) (lf 2007219))) (node (node (lf 1269787) (lf 102263641899066) (lf 122059749982270) (lf 1269787)) (node (lf 94905178124557991190806554) (lf 123156845821996) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 9076770979996205891734) (lf 1022424877485293588) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 3195139) (lf 1044923084413141012) (lf 3195139) (lf 3195139)))) (node (node (node (lf 1335431) (lf 3277119) (lf 1044923084815794202) (lf 1335431)) (node (lf 15503515811) (lf 10603446300) (lf 15503515811) (lf 15503515811)) (node (lf 127008023044291) (lf 1008905279020679220) (lf 127008023044291) (lf 127008023044291)) (node (lf 108203214782563847118798886) (lf 1022424880169648188) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 13624369291) (lf 3506545) (lf 972880884343177276) (lf 13624369291)) (node (lf 6936768500368374268044) (lf 139646433181724) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 8117504253868195217548) (lf 13691125836) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 16980484301) (lf 828750301762093068) (lf 16980484301) (lf 16980484301))) (node (node (lf 10403111059) (lf 10604290078) (lf 846773491130138672) (lf 10403111059)) (node (lf 93091568025196665124454420) (lf 1134993975838375966) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 1728707) (lf 138553901154406) (lf 1728707) (lf 1728707)) (node (lf 16980549813) (lf 999890386271125518) (lf 16980549813) (lf 16980549813))) (node (node (lf 33537051025429) (lf 1144026464464650316) (lf 999917878491414608) (lf 33537051025429)) (node (lf 68723570860061) (lf 8486313017503677579310) (lf 68723570860061) (lf 68723570860061)) (node (lf 1558312547387064394) (lf 1022424877887946778) (lf 1558312547387064394) (lf 1558312547387064394)) (node (lf 3178765) (lf 6936804515414115024916) (lf 3178765) (lf 3178765)))) (node (node (node (lf 1351813) (lf 3457357) (lf 990895282449776666) (lf 1351813)) (node (lf 12416524455) (lf 95664222879772) (lf 12416524455) (lf 12416524455)) (node (lf 7047094345) (lf 9372080995515052818484) (lf 7047094345) (lf 7047094345)) (node (lf 62129454243913) (lf 127550328954942) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 918828891447050372) (lf 3359103) (lf 120959567921222) (lf 918828891447050372)) (node (lf 91277957943850287122169870) (lf 7895981169550786134046) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 122609573945543) (lf 123159127523406) (lf 122609573945543) (lf 122609573945543)) (node (lf 16040911055) (lf 990888684440387596) (lf 16040911055) (lf 16040911055))) (node (node (lf 10256524826167014998022) (lf 11543085061) (lf 7674692312553558081592) (lf 10256524826167014998022)) (node (lf 9002857884217955877012) (lf 98967589650476) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 16443482309) (lf 1022420478901846028) (lf 16443482309) (lf 16443482309)) (node (lf 2072827) (lf 972855590743687182) (lf 2072827) (lf 2072827))) (node (node (lf 122606352326799) (lf 9060515930) (lf 122606352326799) (lf 122606352326799)) (node (lf 69823216705583) (lf 9298086850338686091310) (lf 69823216705583) (lf 69823216705583)) (node (lf 122609976598687) (lf 16845635646) (lf 122609976598687) (lf 122609976598687)) (node (lf 3326229) (lf 999913476418306068) (lf 3326229) (lf 3326229)))) (node (node (node (lf 598033) (lf 3359067) (lf 792723705108496420) (lf 598033)) (node (lf 11745468587) (lf 963872580610506780) (lf 11745468587) (lf 11745468587)) (node (lf 6107553867) (lf 12482986042) (lf 6107553867) (lf 6107553867)) (node (lf 909387) (lf 124809335472216) (lf 909387) (lf 909387))) (node (node (lf 113811198828687) (lf 98959536390151) (lf 999895885305741348) (lf 113811198828687)) (node (lf 62125695688749) (lf 837756398820868126) (lf 62125695688749) (lf 62125695688749)) (node (lf 8781650092566125265038) (lf 117655261184086) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 974965) (lf 999913475881435148) (lf 974965) (lf 974965))) (node (node (lf 3825410071) (lf 1144009971790233646) (lf 1044938474622795836) (lf 3825410071)) (node (lf 1405154423310975000) (lf 7896134299634698403884) (lf 1405154423310975000) (lf 1405154423310975000)) (node (lf 122610110882003) (lf 1022425976594284558) (lf 122610110882003) (lf 122610110882003)) (node (lf 2089087) (lf 720660612706942996) (lf 2089087) (lf 2089087))) (node (node (lf 1008894837821472912) (lf 1135030260460388448) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 1450145) (lf 1135002771931299886) (lf 1450145) (lf 1450145)) (node (lf 123710025179345) (lf 936838889090973732) (lf 123710025179345) (lf 123710025179345)) (node (lf 3211559) (lf 972865490509299734) (lf 3211559) (lf 3211559))))) (node (node (node (node (lf 286731) (lf 3211577) (lf 1044957169407819798) (lf 286731)) (node (lf 810740302977712260) (lf 17046741118) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 56630687948871) (lf 918833287546896436) (lf 56630687948871) (lf 56630687948871)) (node (lf 811075) (lf 936845487771353136) (lf 811075) (lf 811075))) (node (node (lf 1138699) (lf 3211625) (lf 122057603153968) (lf 1138699)) (node (lf 103915460059301) (lf 13825064988) (lf 103915460059301) (lf 103915460059301)) (node (lf 121509793849485) (lf 963882476483821644) (lf 121509793849485) (lf 121509793849485)) (node (lf 9224444023323630321834) (lf 8559955859918876213260) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 11879587985) (lf 918821194462494750) (lf 6936768496512700645414) (lf 11879587985)) (node (lf 1532083) (lf 86868130218014) (lf 1532083) (lf 1532083)) (node (lf 123709085556937) (lf 15033204832) (lf 123709085556937) (lf 123709085556937)) (node (lf 2023603) (lf 87970460188686) (lf 2023603) (lf 2023603))) (node (node (lf 50031738740763) (lf 12482723845) (lf 127558113624126) (lf 50031738740763)) (node (lf 102816351084699) (lf 1144008871808630828) (lf 102816351084699) (lf 102816351084699)) (node (lf 53332287348809) (lf 124809334915092) (lf 53332287348809) (lf 53332287348809)) (node (lf 3326211) (lf 738671706910261268) (lf 3326211) (lf 3326211)))) (node (node (node (lf 1597579) (lf 3178821) (lf 990883187821690906) (lf 1597579)) (node (lf 2751782949) (lf 837764092583575580) (lf 2751782949) (lf 2751782949)) (node (lf 8486466154191170060422) (lf 1135006070466101300) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 135805324288199) (lf 124809335242812) (lf 135805324288199) (lf 135805324288199))) (node (node (lf 24740957921293) (lf 3424627) (lf 107762877497406) (lf 24740957921293)) (node (lf 8707709974640019669132) (lf 7517011996) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 8707854109071898083468) (lf 9372081008709192351820) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 1957999) (lf 936836692819181580) (lf 1957999) (lf 1957999))) (node (node (lf 14161240211) (lf 1134993975837704199) (lf 7969840213335401267248) (lf 14161240211)) (node (lf 103915996995733) (lf 9372080983420424912926) (lf 103915996995733) (lf 103915996995733)) (node (lf 14832836819) (lf 17046683760) (lf 14832836819) (lf 14832836819)) (node (lf 8523800663) (lf 999895883829346318) (lf 8523800663) (lf 8523800663))) (node (node (lf 1302559) (lf 13825531982) (lf 1044957173300133968) (lf 1302559)) (node (lf 68723570745373) (lf 9371756733043346669614) (lf 68723570745373) (lf 68723570745373)) (node (lf 12765696388194831515674) (lf 124809334964250) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 3326221) (lf 8560117993903508357140) (lf 3326221) (lf 3326221)))) (node (node (node (lf 188423) (lf 3440975) (lf 122056125956122) (lf 188423)) (node (lf 15637749925) (lf 837768490630152220) (lf 15637749925) (lf 15637749925)) (node (lf 14564270279) (lf 9371864826031473524794) (lf 14564270279) (lf 14564270279)) (node (lf 13282128667113555558440) (lf 1022435875822960708) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 43433863553039) (lf 3473791) (lf 1044949473497514064) (lf 43433863553039)) (node (lf 97318524477583) (lf 9371720695450234617886) (lf 97318524477583) (lf 97318524477583)) (node (lf 131405666967695) (lf 9371981930616901648462) (lf 131405666967695) (lf 131405666967695)) (node (lf 16040714415) (lf 999900281741705228) (lf 16040714415) (lf 16040714415))) (node (node (lf 10256777031044682629126) (lf 1144008871808172039) (lf 891813885987242040) (lf 10256777031044682629126)) (node (lf 12416508055) (lf 7600896322462261133356) (lf 12416508055) (lf 12416508055)) (node (lf 1098999269854691524) (lf 1022431474018287628) (lf 1098999269854691524) (lf 1098999269854691524)) (node (lf 68727329366077) (lf 990900779202691086) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 122606218043535) (lf 737285) (lf 122606218043535) (lf 122606218043535)) (node (lf 1432213954964701230) (lf 117659421818926) (lf 1432213954964701230) (lf 1432213954964701230)) (node (lf 1008928926440472734) (lf 138002669240400) (lf 1008928926440472734) (lf 1008928926440472734)) (node (lf 3277079) (lf 1044956069761974292) (lf 3277079) (lf 3277079)))) (node (node (node (lf 79791760605869320014184452) (lf 3490139) (lf 936838893184614436) (lf 79791760605869320014184452)) (node (lf 11745452195) (lf 1135009369000722460) (lf 11745452195) (lf 11745452195)) (node (lf 13758980235) (lf 9298167921729048674362) (lf 13758980235) (lf 13758980235)) (node (lf 614443) (lf 15235530972) (lf 614443) (lf 614443))) (node (node (lf 7600842271574581174406) (lf 113258623778844) (lf 7674674287159932289060) (lf 7600842271574581174406)) (node (lf 11216124826914795094032) (lf 7600977379558972555294) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 62127843434573) (lf 14362214486) (lf 62127843434573) (lf 62127843434573)) (node (lf 1007735) (lf 720657313769357326) (lf 1007735) (lf 1007735))) (node (node (lf 5973155865) (lf 12080685108) (lf 990906279847919676) (lf 5973155865)) (node (lf 1405154423310975000) (lf 9298086849239174463532) (lf 1405154423310975000) (lf 1405154423310975000)) (node (lf 122610110881943) (lf 138003474399246) (lf 122610110881943) (lf 122610110881943)) (node (lf 1720444884832075838) (lf 999883789603913748) (lf 1720444884832075838) (lf 1720444884832075838))) (node (node (lf 11476967587) (lf 1089636) (lf 11476967587) (lf 11476967587)) (node (lf 13356277955) (lf 11677859886) (lf 13356277955) (lf 13356277955)) (node (lf 123710025113761) (lf 1044959919126413348) (lf 123710025113761) (lf 123710025113761)) (node (lf 3375405) (lf 999889287296352278) (lf 3375405) (lf 3375405))))) (node (node (node (node (lf 548899) (lf 3359035) (lf 846764701211131930) (lf 548899)) (node (lf 10846892702916925472774) (lf 1144052852877934716) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 98531217821735768226848774) (lf 927840486801653812) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 59930430971973) (lf 124809469362224) (lf 59930430971973) (lf 59930430971973))) (node (node (lf 9597722763) (lf 3457387) (lf 882806692772347960) (lf 9597722763)) (node (lf 97318390243469) (lf 117655261069340) (lf 97318390243469) (lf 97318390243469)) (node (lf 130306960662733) (lf 112157702963276) (lf 130306960662733) (lf 130306960662733)) (node (lf 7584194637) (lf 720660612170072076) (lf 7584194637) (lf 7584194637))) (node (node (lf 1204243) (lf 86870479028254) (lf 8560118003799113007142) (lf 1204243)) (node (lf 12550824083) (lf 1144001175227154462) (lf 12550824083) (lf 12550824083)) (node (lf 1008921229322190992) (lf 139653010145376) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 1859763) (lf 120957017636878) (lf 1859763) (lf 1859763))) (node (node (lf 102815008776331) (lf 1135009369739460666) (lf 999913479639531588) (lf 102815008776331)) (node (lf 9224218816401005428890) (lf 1144008871808729132) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 1549291054346862616) (lf 124805308399638) (lf 1549291054346862616) (lf 1549291054346862616)) (node (lf 3514795) (lf 8560027921910960783380) (lf 3514795) (lf 3514795)))) (node (node (node (lf 7158066364012550996100) (lf 3342661) (lf 990888685379911706) (lf 7158066364012550996100)) (node (lf 3288670245) (lf 11543085084) (lf 3288670245) (lf 3288670245)) (node (lf 4899528773) (lf 98963563511860) (lf 4899528773) (lf 4899528773)) (node (lf 135805189808295) (lf 1044959920737026108) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 81000834017446539126980612) (lf 3219847) (lf 14765260862) (lf 81000834017446539126980612)) (node (lf 26941189349391) (lf 917532) (lf 26941189349391) (lf 26941189349391)) (node (lf 44535523106831) (lf 963883577471844430) (lf 44535523106831) (lf 44535523106831)) (node (lf 7584210991) (lf 1044923083876270092) (lf 7584210991) (lf 7584210991))) (node (node (lf 83417800140907063963435012) (lf 810742499852582956) (lf 122057602351152) (lf 83417800140907063963435012)) (node (lf 101716973625493) (lf 9297942734051098345516) (lf 101716973625493) (lf 101716973625493)) (node (lf 14832787605) (lf 1022398488668962828) (lf 14832787605) (lf 14832787605)) (node (lf 2089207) (lf 999900281875922958) (lf 2089207) (lf 2089207))) (node (node (lf 34636696838159) (lf 117656670568534) (lf 34636696838159) (lf 34636696838159)) (node (lf 139100906021045) (lf 102266258800686) (lf 139100906021045) (lf 139100906021045)) (node (lf 138553499295948) (lf 1044959918455324698) (lf 138553499295948) (lf 138553499295948)) (node (lf 3260687) (lf 7969840197942238478356) (lf 3260687) (lf 3260687)))) (node (node (node (lf 1237127) (lf 3260753) (lf 999913476820959258) (lf 1237127)) (node (lf 8560118009301034123428) (lf 1008905279020367900) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 15638012101) (lf 9371873833230728282170) (lf 15638012101) (lf 15638012101)) (node (lf 128108541313192) (lf 124809335324742) (lf 128108541313192) (lf 128108541313192))) (node (node (lf 81605370723237347941498886) (lf 9060614149) (lf 127558248300648) (lf 81605370723237347941498886)) (node (lf 131403384938639) (lf 95668115193886) (lf 131403384938639) (lf 131403384938639)) (node (lf 131406606491847) (lf 138552290541646) (lf 131406606491847) (lf 131406606491847)) (node (lf 62129722695729) (lf 990895281510252556) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 14429659287) (lf 95666437914670) (lf 990906279579484216) (lf 14429659287)) (node (lf 16577257623) (lf 102266124582956) (lf 16577257623) (lf 16577257623)) (node (lf 1098999269451923604) (lf 124809469067276) (lf 1098999269451923604) (lf 1098999269451923604)) (node (lf 1711436586065690684) (lf 8560226076996030562318) (lf 1711436586065690684) (lf 1711436586065690684))) (node (node (lf 999887088878043278) (lf 138547391594586) (lf 999887088878043278) (lf 999887088878043278)) (node (lf 12685090977) (lf 95664223240238) (lf 12685090977) (lf 12685090977)) (node (lf 1843297) (lf 15235530912) (lf 1843297) (lf 1843297)) (node (lf 3195163) (lf 999883789738131478) (lf 3195163) (lf 3195163)))) (node (node (node (lf 1646727) (lf 3408225) (lf 828753601639153702) (lf 1646727)) (node (lf 12550758539) (lf 1008918473160097820) (lf 12550758539) (lf 12550758539)) (node (lf 1679437) (lf 12483166266) (lf 1679437) (lf 1679437)) (node (lf 2056429) (lf 720654015100207116) (lf 2056429) (lf 2056429))) (node (node (lf 3288473615) (lf 8926396444) (lf 7674692301558441803812) (lf 3288473615)) (node (lf 11879702673) (lf 112160789856286) (lf 11879702673) (lf 11879702673)) (node (lf 62127843434513) (lf 139652339056726) (lf 62127843434513) (lf 62127843434513)) (node (lf 811091) (lf 7674512145478718750734) (lf 811091) (lf 811091))) (node (node (lf 14563877015) (lf 1144013270325116980) (lf 8560262131081817030716) (lf 14563877015)) (node (lf 12416622761) (lf 117659287601196) (lf 12416622761) (lf 12416622761)) (node (lf 122609976631495) (lf 1022401787740766228) (lf 122609976631495) (lf 122609976631495)) (node (lf 17114718431) (lf 828750302298963988) (lf 17114718431) (lf 17114718431))) (node (node (lf 12013887651) (lf 126451354222599) (lf 12013887651) (lf 12013887651)) (node (lf 14161600707) (lf 139649654702126) (lf 14161600707) (lf 14161600707)) (node (lf 123709890961569) (lf 1022424878693253158) (lf 123709890961569) (lf 123709890961569)) (node (lf 3359023) (lf 999900282412793878) (lf 3359023) (lf 3359023)))))) (node (node (node (node (node (lf 155653) (lf 3211569) (lf 999906879482658838) (lf 155653)) (node (lf 88253503491431971867082756) (lf 138547525812336) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 11953940561512800755716) (lf 8264979113515059462196) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 123709622460577) (lf 1022420481317765168) (lf 123709622460577) (lf 123709622460577))) (node (node (lf 1253521) (lf 3457381) (lf 828759099197292592) (lf 1253521)) (node (lf 33538393350157) (lf 1144026463994478620) (lf 33538393350157) (lf 33538393350157)) (node (lf 12249124497688531386380) (lf 9372080998813587701818) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 1958091) (lf 720657313635139596) (lf 1958091) (lf 1958091))) (node (node (lf 9731956877) (lf 138547391594524) (lf 1044925280483262500) (lf 9731956877)) (node (lf 3959857203) (lf 113260301500446) (lf 3959857203) (lf 3959857203)) (node (lf 101553901283135817486237712) (lf 819290) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 2056437) (lf 999881590177972238) (lf 2056437) (lf 2056437))) (node (node (lf 14563942553) (lf 102263507599418) (lf 122059078811710) (lf 14563942553)) (node (lf 94905178124558541550665754) (lf 11543461932) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 9076798002144061571270) (lf 1022418280415428628) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 2072801) (lf 972865490375082004) (lf 2072801) (lf 2072801)))) (node (node (node (lf 1597573) (lf 3522875) (lf 972865490777735194) (lf 1597573)) (node (lf 15503532199) (lf 86868129726492) (lf 15503532199) (lf 15503532199)) (node (lf 127008023060679) (lf 117659824472116) (lf 127008023060679) (lf 127008023060679)) (node (lf 1892455) (lf 1022424879901212728) (lf 1892455) (lf 1892455))) (node (node (lf 11476787339) (lf 3441009) (lf 1044936279357980728) (lf 11476787339)) (node (lf 130304812884133) (lf 7516930076) (lf 130304812884133) (lf 130304812884133)) (node (lf 130305886822541) (lf 112157703045196) (lf 130305886822541) (lf 130305886822541)) (node (lf 8389501005) (lf 999883789067042828) (lf 8389501005) (lf 8389501005))) (node (node (lf 10403094675) (lf 86868935032839) (lf 990893084902883376) (lf 10403094675)) (node (lf 33538661720085) (lf 1144001175227236382) (lf 33538661720085) (lf 33538661720085)) (node (lf 6107586627) (lf 17046683748) (lf 6107586627) (lf 6107586627)) (node (lf 8389566517) (lf 6936723447322287325198) (lf 8389566517) (lf 8389566517))) (node (node (lf 102264984453258) (lf 13690830853) (lf 990910678565584966) (lf 102264984453258)) (node (lf 68723570860085) (lf 7896017207143898185774) (lf 68723570860085) (lf 68723570860085)) (node (lf 15101272265) (lf 138003608682518) (lf 15101272265) (lf 15101272265)) (node (lf 3260681) (lf 7674638249566820237332) (lf 3260681) (lf 3260681)))) (node (node (node (lf 565253) (lf 3293511) (lf 846761396502233114) (lf 565253)) (node (lf 7046897705) (lf 963865983540641820) (lf 7046897705) (lf 7046897705)) (node (lf 5973286981) (lf 1135006070466281524) (lf 5973286981) (lf 5973286981)) (node (lf 62129454243941) (lf 16846127166) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 774698310208405636) (lf 3473789) (lf 120959433703492) (lf 774698310208405636)) (node (lf 34637770711055) (lf 1144052852273938460) (lf 34637770711055) (lf 34637770711055)) (node (lf 12322920480632667160590) (lf 13825163342) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 8523735087) (lf 990883186882166796) (lf 8523735087) (lf 8523735087))) (node (node (lf 12147957909) (lf 1035922479140667399) (lf 122060556075056) (lf 12147957909)) (node (lf 9002857885867424759972) (lf 7896017206044386557996) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 16443449541) (lf 1022408384273760268) (lf 16443449541) (lf 16443449541)) (node (lf 1040507) (lf 882783596854099982) (lf 1040507) (lf 1040507))) (node (node (lf 122606352326811) (lf 14362402902) (lf 122606352326811) (lf 122606352326811)) (node (lf 139100905971885) (lf 927837186790375470) (lf 139100905971885) (lf 139100905971885)) (node (lf 123710025097375) (lf 124806919094328) (lf 123710025097375) (lf 123710025097375)) (node (lf 3227925) (lf 122055723302932) (lf 3227925) (lf 3227925)))) (node (node (node (lf 335879) (lf 3277145) (lf 1044956070164627482) (lf 335879)) (node (lf 3020251147) (lf 1135006070465789980) (lf 3020251147) (lf 3020251147)) (node (lf 1663051) (lf 9371909862027747311674) (lf 1663051) (lf 1663051)) (node (lf 893027) (lf 122059750137936) (lf 893027) (lf 893027))) (node (node (lf 96217938911371) (lf 95666437472284) (lf 792723698531827748) (lf 96217938911371)) (node (lf 1071953480082833550) (lf 9297969747952281223198) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 8191291231262545068174) (lf 1135024762163773526) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 13577312605488510795824) (lf 122055186432012) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 7895918115861830975622) (lf 11678031918) (lf 936852081955291196) (lf 7895918115861830975622)) (node (lf 135252279607446) (lf 112161729380396) (lf 135252279607446) (lf 135252279607446)) (node (lf 12618104419557713788998) (lf 1022418280012775438) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 16980484285) (lf 7674521155976508391444) (lf 16980484285) (lf 16980484285))) (node (node (lf 15100813471) (lf 15033475168) (lf 15100813471) (lf 15100813471)) (node (lf 12416589985) (lf 123156980039726) (lf 12416589985) (lf 12416589985)) (node (lf 123710025212121) (lf 1022420480512458788) (lf 123710025212121) (lf 123710025212121)) (node (lf 3227941) (lf 87970997059606) (lf 3227941) (lf 3227941))))) (node (node (node (node (lf 286727) (lf 3375413) (lf 999913476552523798) (lf 286727)) (node (lf 99517413531813) (lf 16912449541) (lf 99517413531813) (lf 99517413531813)) (node (lf 13758963909) (lf 9371783757939645825076) (lf 13758963909) (lf 13758963909)) (node (lf 1859683) (lf 1022425978875985968) (lf 1859683) (lf 1859683))) (node (node (lf 1646745) (lf 3424615) (lf 891809493980594224) (lf 1646745)) (node (lf 90673421238057828838834188) (lf 113256409186332) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 121510062301387) (lf 113263388508236) (lf 121510062301387) (lf 121510062301387)) (node (lf 2056395) (lf 7231790286609372577804) (lf 2056395) (lf 2056395))) (node (node (lf 10805715085) (lf 783713205641134110) (lf 8560226089090658467876) (lf 10805715085)) (node (lf 12550840499) (lf 117658348077086) (lf 12550840499) (lf 12550840499)) (node (lf 114912858316945) (lf 16912449626) (lf 114912858316945) (lf 114912858316945)) (node (lf 2056439) (lf 999883789201260558) (lf 2056439) (lf 2056439))) (node (node (lf 32437673631771) (lf 102263507779642) (lf 1044949469739221054) (lf 32437673631771)) (node (lf 103916399648939) (lf 9298167914032467279916) (lf 103916399648939) (lf 103916399648939)) (node (lf 9076798002144061472918) (lf 1022425976996937748) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 3219847) (lf 6493992585651732906004) (lf 3219847) (lf 3219847)))) (node (node (node (lf 1597575) (lf 3309887) (lf 6936714446720102334490) (lf 1597575)) (node (lf 15503581351) (lf 1134993975837704220) (lf 15503581351) (lf 15503581351)) (node (lf 127008023109831) (lf 98962758123572) (lf 127008023109831) (lf 127008023109831)) (node (lf 108202919607636519910162470) (lf 1022425979681292348) (lf 108202919607636519910162470) (lf 108202919607636519910162470))) (node (node (lf 7453250302387237781643) (lf 3539313) (lf 120958896832572) (lf 7453250302387237781643)) (node (lf 8707709976289488486564) (lf 123152819290140) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 8707800064226900869260) (lf 1144026463994773580) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 16980484269) (lf 846764700271607820) (lf 16980484269) (lf 16980484269))) (node (node (lf 12013723795) (lf 10603446279) (lf 7231970450385677025328) (lf 12013723795)) (node (lf 101716973740197) (lf 1144001175227334686) (lf 101716973740197) (lf 101716973740197)) (node (lf 1728659) (lf 139653412798566) (lf 1728659) (lf 1728659)) (node (lf 2007221) (lf 6789194530728616263694) (lf 2007221) (lf 2007221))) (node (node (lf 33537051025421) (lf 963883579015348302) (lf 8560262142076933308496) (lf 33537051025421)) (node (lf 33538661785629) (lf 810743597954924590) (lf 33538661785629) (lf 33538661785629)) (node (lf 1558312547387064346) (lf 1022425977399590938) (lf 1558312547387064346) (lf 1558312547387064346)) (node (lf 3195149) (lf 828743699457835028) (lf 3195149) (lf 3195149)))) (node (node (node (lf 1613957) (lf 3490125) (lf 999902481704517658) (lf 1613957)) (node (lf 15637749927) (lf 1035923578652311580) (lf 15637749927) (lf 15637749927)) (node (lf 7047159881) (lf 7896125300132025040954) (lf 7047159881) (lf 7047159881)) (node (lf 62129454243881) (lf 127558583386174) (lf 62129454243881) (lf 62129454243881))) (node (node (lf 918828891648401540) (lf 3383707) (lf 1044943975939375174) (lf 918828891648401540)) (node (lf 91277957943850287122137102) (lf 774706004842872862) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 114912858267791) (lf 113257214672974) (lf 114912858267791) (lf 114912858267791)) (node (lf 16040911023) (lf 999895883695128588) (lf 16040911023) (lf 16040911023))) (node (node (lf 84023517438318590189256710) (lf 11543814188) (lf 990895284463042616) (lf 84023517438318590189256710)) (node (lf 9002857885867424645268) (lf 9297969755648862617644) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 14832672917) (lf 124803965501452) (lf 14832672917) (lf 14832672917)) (node (lf 2089211) (lf 122055320649742) (lf 2089211) (lf 2089211))) (node (node (lf 87421577519247) (lf 126452897726554) (lf 87421577519247) (lf 87421577519247)) (node (lf 69823216705567) (lf 9371873826633658515502) (lf 69823216705567) (lf 69823216705567)) (node (lf 140202699579551) (lf 124807724400708) (lf 140202699579551) (lf 140202699579551)) (node (lf 3162391) (lf 8560226080294565445652) (lf 3162391) (lf 3162391)))) (node (node (node (lf 335897) (lf 3391835) (lf 828752502127525924) (lf 335897)) (node (lf 11611234467) (lf 1008908577555300380) (lf 11611234467) (lf 11611234467)) (node (lf 6107521091) (lf 1135009369000984634) (lf 6107521091) (lf 6107521091)) (node (lf 909355) (lf 124809469689944) (lf 909355) (lf 909355))) (node (node (lf 6420178585566483398790) (lf 98965106622492) (lf 8560081973902582349860) (lf 6420178585566483398790)) (node (lf 62125695688745) (lf 837756399626174494) (lf 62125695688745) (lf 62125695688745)) (node (lf 8781650092016033906830) (lf 14362116182) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 958563) (lf 999917873928011788) (lf 958563) (lf 958563))) (node (node (lf 5972893719) (lf 918833288956182580) (lf 7674728343549600366652) (lf 5972893719)) (node (lf 171527639564328) (lf 927836087278747692) (lf 171527639564328) (lf 171527639564328)) (node (lf 119311441748119) (lf 936826794463068174) (lf 119311441748119) (lf 119311441748119)) (node (lf 1720444884832141422) (lf 6789095454835348815892) (lf 1720444884832141422) (lf 1720444884832141422))) (node (node (lf 2617548835) (lf 126452897726564) (lf 2617548835) (lf 2617548835)) (node (lf 103366442483872) (lf 1035923579323858990) (lf 103366442483872) (lf 103366442483872)) (node (lf 15101321433) (lf 936838890701586468) (lf 15101321433) (lf 15101321433)) (node (lf 3227943) (lf 120957017702422) (lf 3227943) (lf 3227943))))) (node (node (node (node (lf 548875) (lf 3227961) (lf 738678310154043418) (lf 548875)) (node (lf 810742502000967812) (lf 17046683655) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 98530627489893313900199942) (lf 112162266251316) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1892579) (lf 1022435874480783408) (lf 1892579) (lf 1892579))) (node (node (lf 1006739467) (lf 3309929) (lf 1044931881311469616) (lf 1006739467)) (node (lf 95119232770189) (lf 1135020364117164060) (lf 95119232770189) (lf 95119232770189)) (node (lf 121510062301381) (lf 117661435084876) (lf 121510062301381) (lf 121510062301381)) (node (lf 1941613) (lf 720658413146783756) (lf 1941613) (lf 1941613))) (node (node (lf 14027071633) (lf 927828393717252126) (lf 999895885439959078) (lf 14027071633)) (node (lf 1466531) (lf 86868935524382) (lf 1466531) (lf 1466531)) (node (lf 1008921229322191048) (lf 126458870415456) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 2056419) (lf 891800696679612430) (lf 2056419) (lf 2056419))) (node (node (lf 85231410240267290920763402) (lf 12483338298) (lf 127558247841854) (lf 85231410240267290920763402)) (node (lf 1126003273486450858) (lf 126455380754476) (lf 1126003273486450858) (lf 1126003273486450858)) (node (lf 53332287348761) (lf 124809469132820) (lf 53332287348761) (lf 53332287348761)) (node (lf 3416479) (lf 7231862348601457147924) (lf 3416479) (lf 3416479)))) (node (node (node (lf 1335443) (lf 3195205) (lf 999890387076431898) (lf 1335443)) (node (lf 3288670247) (lf 927836086473162780) (lf 3288670247) (lf 3288670247)) (node (lf 8486466157489772093574) (lf 1008905280094470196) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 135805324288167) (lf 138003474776124) (lf 135805324288167) (lf 135805324288167))) (node (node (lf 42334217805837) (lf 3252619) (lf 108862389141566) (lf 42334217805837)) (node (lf 8707709976289488437388) (lf 819228) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1695823) (lf 963883575995449422) (lf 1695823) (lf 1695823)) (node (lf 7584211047) (lf 972865489838211084) (lf 7584211047) (lf 7584211047))) (node (node (lf 7748434236364146507923) (lf 1134993976576671774) (lf 990895283926171696) (lf 7748434236364146507923)) (node (lf 99517816152213) (lf 6641611587432091074604) (lf 99517816152213) (lf 99517816152213)) (node (lf 14564352197) (lf 1144052852273938544) (lf 14564352197) (lf 14564352197)) (node (lf 7986798679) (lf 8560081961807954444302) (lf 7986798679) (lf 7986798679))) (node (node (lf 17044242358287) (lf 1135020364721520718) (lf 122060556402776) (lf 17044242358287)) (node (lf 12685107381) (lf 837765194242801710) (lf 12685107381) (lf 12685107381)) (node (lf 15101305037) (lf 138003474497562) (lf 15101305037) (lf 15101305037)) (node (lf 3162383) (lf 846758097967349780) (lf 3162383) (lf 3162383)))) (node (node (node (lf 319495) (lf 3457359) (lf 990899680496353306) (lf 319495)) (node (lf 12416589993) (lf 918833285130780700) (lf 12416589993) (lf 12416589993)) (node (lf 15638012103) (lf 7896134307331279798330) (lf 15638012103) (lf 15638012103)) (node (lf 13282160193960214593576) (lf 124809335308356) (lf 13282160193960214593576) (lf 13282160193960214593576))) (node (node (lf 43433863667727) (lf 3506559) (lf 120960775880792) (lf 43433863667727)) (node (lf 131403519221927) (lf 6862972508620426952734) (lf 131403519221927) (lf 131403519221927)) (node (lf 122609439695047) (lf 13825343566) (lf 122609439695047) (lf 122609439695047)) (node (lf 1144045712428351662) (lf 846753699920838668) (lf 1144045712428351662) (lf 1144045712428351662))) (node (node (lf 118207768879251) (lf 963865986695086126) (lf 122058139222072) (lf 118207768879251)) (node (lf 16577405095) (lf 837764094731173932) (lf 16577405095) (lf 16577405095)) (node (lf 990910679371776148) (lf 1022435872064864268) (lf 990910679371776148) (lf 990910679371776148)) (node (lf 1711436586065756268) (lf 999907978457432078) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 720663361889681550) (lf 1089626) (lf 720663361889681550) (lf 720663361889681550)) (node (lf 1432213954964701214) (lf 9298122879135705120814) (lf 1432213954964701214) (lf 1432213954964701214)) (node (lf 1144037465621446814) (lf 124809066578008) (lf 1144037465621446814) (lf 1144037465621446814)) (node (lf 3293463) (lf 1044957169273602068) (lf 3293463) (lf 3293463)))) (node (node (node (lf 1187975) (lf 3539291) (lf 120957286219812) (lf 1187975)) (node (lf 12550791339) (lf 1144016568389681180) (lf 12550791339) (lf 12550791339)) (node (lf 13893198019) (lf 12483067962) (lf 13893198019) (lf 13893198019)) (node (lf 109412288176133264657432618) (lf 16846143708) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 7600842271574514024582) (lf 113258757996572) (lf 990893084097576996) (lf 7600842271574514024582)) (node (lf 11216124826914660876304) (lf 7896125284738862252062) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 62127843434569) (lf 1135024762163953750) (lf 62127843434569) (lf 62127843434569)) (node (lf 974947) (lf 6124985643284297842702) (lf 974947) (lf 974947))) (node (node (lf 10268893333) (lf 12080021511) (lf 999913479102660668) (lf 10268893333)) (node (lf 1515701) (lf 9371873825534146887724) (lf 1515701) (lf 1515701)) (node (lf 135804250415303) (lf 124809469083662) (lf 135804250415303) (lf 135804250415303)) (node (lf 14093884496544902529086) (lf 8559982885914686996500) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 12013838499) (lf 138547391594596) (lf 12013838499) (lf 12013838499)) (node (lf 13624713411) (lf 1135002771931398190) (lf 13624713411) (lf 13624713411)) (node (lf 15101321377) (lf 1022413883576811558) (lf 15101321377) (lf 15101321377)) (node (lf 3440941) (lf 999890386807996438) (lf 3440941) (lf 3440941))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3391803) (lf 87971265495066) (lf 77978150488493595035746308)) (node (lf 88859811084653856798556166) (lf 918821190502694940) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 118210990497987) (lf 113261777895476) (lf 118210990497987) (lf 118210990497987)) (node (lf 57731139018789) (lf 1044959919931719728) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 10403029131) (lf 3539307) (lf 936849888300892216) (lf 10403029131)) (node (lf 130304007577765) (lf 14362001436) (lf 130304007577765) (lf 130304007577765)) (node (lf 121510062301325) (lf 13690945612) (lf 121510062301325) (lf 121510062301325)) (node (lf 7584194605) (lf 6789095450437302304780) (lf 7584194605) (lf 7584194605))) (node (node (lf 1543675923) (lf 86870479110174) (lf 122056931262502) (lf 1543675923)) (node (lf 1482805) (lf 123155906297886) (lf 1482805) (lf 1482805)) (node (lf 1008921229322158224) (lf 15435874404) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 1728691) (lf 122056529264654) (lf 1728691) (lf 1728691))) (node (node (lf 837756402512576650) (lf 1144016568860000314) (lf 8560226106682844512324) (lf 837756402512576650)) (node (lf 1126002723126591642) (lf 138550008840236) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 15101272279) (lf 1022425977131155478) (lf 15101272279) (lf 15101272279)) (node (lf 3383707) (lf 747678906165018644) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1089541) (lf 3162439) (lf 999895884634652698) (lf 1089541)) (node (lf 3825541157) (lf 1135001672419213340) (lf 3825541157) (lf 3825541157)) (node (lf 5436416071) (lf 12080414772) (lf 5436416071) (lf 5436416071)) (node (lf 9076870068535266394310) (lf 124807723647038) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 95117487743115) (lf 3375485) (lf 14899478590) (lf 95117487743115)) (node (lf 34637904994343) (lf 138546787516444) (lf 34637904994343) (lf 34637904994343)) (node (lf 43435743043599) (lf 117661569302606) (lf 43435743043599) (lf 43435743043599)) (node (lf 8523735143) (lf 6936714439023520940044) (lf 8523735143) (lf 8523735143))) (node (node (lf 10182728842672787832836) (lf 963864887183458348) (lf 1044931877553029168) (lf 10182728842672787832836)) (node (lf 134702591025317) (lf 9371729710346070769708) (lf 134702591025317) (lf 134702591025317)) (node (lf 14161584277) (lf 1022399588180606988) (lf 14161584277) (lf 14161584277)) (node (lf 16577781975) (lf 7231970431693979353102) (lf 16577781975) (lf 16577781975))) (node (node (lf 1288046537603203086) (lf 117655261069319) (lf 1288046537603203086) (lf 1288046537603203086)) (node (lf 139100906021037) (lf 9371783754641110941742) (lf 139100906021037) (lf 139100906021037)) (node (lf 123710025162959) (lf 124805576917028) (lf 123710025162959) (lf 123710025162959)) (node (lf 3293455) (lf 990895282047123476) (lf 3293455) (lf 3293455)))) (node (node (node (lf 1368199) (lf 3342673) (lf 8560226083593100328986) (lf 1368199)) (node (lf 1400875) (lf 98962757812252) (lf 1400875) (lf 1400875)) (node (lf 14564335817) (lf 963872580879171642) (lf 14564335817) (lf 14564335817)) (node (lf 128108541313192) (lf 124809469542470) (lf 128108541313192) (lf 128108541313192))) (node (node (lf 81605370723245044590043142) (lf 8926396423) (lf 7674593222366639472676) (lf 81605370723245044590043142)) (node (lf 792729753094504590) (lf 9297942726354516951070) (lf 792729753094504590) (lf 792729753094504590)) (node (lf 122609439662223) (lf 139651802185806) (lf 122609439662223) (lf 122609439662223)) (node (lf 62129454063665) (lf 999902480764993548) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 10671546515) (lf 1035923580733145134) (lf 8560226100085774745656) (lf 10671546515)) (node (lf 101167016493206) (lf 9297996777246626889772) (lf 101167016493206) (lf 101167016493206)) (node (lf 1098999269854576788) (lf 1044959917515800588) (lf 1098999269854576788) (lf 1098999269854576788)) (node (lf 14020088513050675347516) (lf 999917874062229518) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 999887088878010510) (lf 138547525812314) (lf 999887088878010510) (lf 999887088878010510)) (node (lf 1548473) (lf 95665028546606) (lf 1548473) (lf 1548473)) (node (lf 193520556769360) (lf 16846143648) (lf 193520556769360) (lf 193520556769360)) (node (lf 3490077) (lf 738678309885607958) (lf 3490077) (lf 3490077)))) (node (node (node (lf 1187973) (lf 3490145) (lf 936839992696242214) (lf 1187973)) (node (lf 6862972516324592599178) (lf 1035940071326973980) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 42336231399437) (lf 1135009369001164858) (lf 42336231399437) (lf 42336231399437)) (node (lf 1941707) (lf 6124958620587021942796) (lf 1941707) (lf 1941707))) (node (node (lf 5435957263) (lf 229381) (lf 990895283120865316) (lf 5435957263)) (node (lf 11879686313) (lf 9298077834343338311710) (lf 11879686313) (lf 11879686313)) (node (lf 62128917192781) (lf 9372081014206750490710) (lf 62128917192781) (lf 62128917192781)) (node (lf 811059) (lf 999880490666328078) (lf 811059) (lf 811059))) (node (node (lf 10805780629) (lf 918836587491065914) (lf 122060556173372) (lf 10805780629)) (node (lf 1531963) (lf 9298122878036193493036) (lf 1531963) (lf 1531963)) (node (lf 122609976631447) (lf 124805308383252) (lf 122609976631447) (lf 122609976631447)) (node (lf 1148555360443678942) (lf 846764700808478740) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 1351717) (lf 15436128358) (lf 1351717) (lf 1351717)) (node (lf 8338874188302428700867) (lf 9372080992216517935150) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 15101305041) (lf 1022425978204897318) (lf 15101305041) (lf 15101305041)) (node (lf 3408175) (lf 990895282181341206) (lf 3408175) (lf 3408175)))))) (node (node (node (node (node (lf 548869) (lf 3244337) (lf 990900779739562006) (lf 548869)) (node (lf 88255274414891845003001860) (lf 139646903238768) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 112713432342723) (lf 837768494254080052) (lf 112713432342723) (lf 112713432342723)) (node (lf 15101272225) (lf 1130506872374657072) (lf 15101272225) (lf 15101272225))) (node (node (lf 1384593) (lf 3539301) (lf 846773497706807344) (lf 1384593)) (node (lf 33538124849165) (lf 963883575726948380) (lf 33538124849165) (lf 33538124849165)) (node (lf 12249124496039062568972) (lf 7896134317226884448332) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 1958059) (lf 6051198665889813790732) (lf 1958059) (lf 1958059))) (node (node (lf 10805715087) (lf 139646903238684) (lf 7674728330355460833316) (lf 10805715087)) (node (lf 3557187619) (lf 9298086841542593069086) (lf 3557187619) (lf 3557187619)) (node (lf 101553901350691461298454544) (lf 15435874394) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 2007267) (lf 720660612304289806) (lf 2007267) (lf 2007267))) (node (node (lf 14564139161) (lf 102263641817146) (lf 1044943972181000254) (lf 14564139161)) (node (lf 94905178124558541550600218) (lf 1135001672419590188) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 8191327264458147414166) (lf 1022420479438716948) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 17047716064) (lf 120957017686036) (lf 17047716064) (lf 17047716064)))) (node (node (node (lf 1138823) (lf 3162431) (lf 120957017735194) (lf 1138823)) (node (lf 11745419427) (lf 1035914782559158300) (lf 11745419427) (lf 11745419427)) (node (lf 118211393151171) (lf 9298122882434240004148) (lf 118211393151171) (lf 118211393151171)) (node (lf 57731273252903) (lf 124809335210040) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 13624270987) (lf 3457393) (lf 103364830937148) (lf 13624270987)) (node (lf 130303739076749) (lf 737308) (lf 130303739076749) (lf 130303739076749)) (node (lf 130306960629901) (lf 13691027532) (lf 130306960629901) (lf 130306960629901)) (node (lf 8389500973) (lf 8559982881516640485388) (lf 8389500973) (lf 8389500973))) (node (node (lf 12013707411) (lf 86870479208478) (lf 999900284157624368) (lf 12013707411)) (node (lf 64324987297813) (lf 126454441230366) (lf 64324987297813) (lf 64324987297813)) (node (lf 6107586579) (lf 1144052852273938532) (lf 6107586579) (lf 6107586579)) (node (lf 7852564533) (lf 7305658328797149446158) (lf 7852564533) (lf 7852564533))) (node (node (lf 837756402512576650) (lf 13691297868) (lf 999917877820325958) (lf 837756402512576650)) (node (lf 33539064438813) (lf 810743596478529582) (lf 33539064438813) (lf 33539064438813)) (node (lf 15101272217) (lf 124805308432410) (lf 15101272217) (lf 15101272217)) (node (lf 3293449) (lf 990888684977258516) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1155205) (lf 3342663) (lf 7674692296060883664922) (lf 1155205)) (node (lf 11342766245) (lf 95663551791132) (lf 11342766245) (lf 11342766245)) (node (lf 7047028805) (lf 138550545711156) (lf 7047028805) (lf 7047028805)) (node (lf 57731273498697) (lf 14898978878) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 918813498284261508) (lf 3506557) (lf 1044942876427747396) (lf 918813498284261508)) (node (lf 91277957943850287122169894) (lf 6641602572536254922782) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 122609573945547) (lf 1135020364117262414) (lf 122609573945547) (lf 122609573945547)) (node (lf 7449731119) (lf 6936768482219049484300) (lf 7449731119) (lf 7449731119))) (node (node (lf 810731505810817156) (lf 94566926385196) (lf 1044957171152650288) (lf 810731505810817156)) (node (lf 9002857885867424759956) (lf 810742496966901804) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 14564237461) (lf 1022413881831981068) (lf 14564237461) (lf 14564237461)) (node (lf 1007707) (lf 891790796243058702) (lf 1007707) (lf 1007707))) (node (node (lf 88521357582479) (lf 1135024762902249558) (lf 88521357582479) (lf 88521357582479)) (node (lf 1135011022429913260) (lf 927837188266770478) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 140202833862815) (lf 124807187529788) (lf 140202833862815) (lf 140202833862815)) (node (lf 3277077) (lf 7674728321559367811092) (lf 3277077) (lf 3277077)))) (node (node (node (lf 204817) (lf 3293529) (lf 1044957169676255258) (lf 204817)) (node (lf 3959808043) (lf 1144013269854748700) (lf 3959808043) (lf 3959808043)) (node (lf 5302231115) (lf 1008908577555562554) (lf 5302231115) (lf 5302231115)) (node (lf 893003) (lf 124809469624400) (lf 893003) (lf 893003))) (node (node (lf 113810124955787) (lf 95666571690012) (lf 7674638258362913259556) (lf 113810124955787)) (node (lf 1071952929991475342) (lf 7896044219945569435678) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 8781587041621250719886) (lf 1144031961552732246) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 13577312605488242360368) (lf 990900779068473356) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 1253401) (lf 1135002772535476270) (lf 120958896029756) (lf 1253401)) (node (lf 135251876954262) (lf 9298077842039919706156) (lf 135251876954262) (lf 135251876954262)) (node (lf 12618104419557713690646) (lf 1022420479036063758) (lf 12618104419557713690646) (lf 12618104419557713690646)) (node (lf 16980353213) (lf 990874391325884436) (lf 16980353213) (lf 16980353213))) (node (node (lf 15100813465) (lf 15033171975) (lf 15100813465) (lf 15100813465)) (node (lf 1515697) (lf 9298167915131978907694) (lf 1515697) (lf 1515697)) (node (lf 15101321437) (lf 124805576114212) (lf 15101321437) (lf 15101321437)) (node (lf 3260709) (lf 882793497961725974) (lf 3260709) (lf 3260709))))) (node (node (node (node (lf 548871) (lf 3424565) (lf 999917874599100438) (lf 548871)) (node (lf 6641602578041397330052) (lf 16912523388) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 918844288368394372) (lf 7600977391653600460852) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 827491) (lf 936845486160740400) (lf 827491) (lf 827491))) (node (node (lf 1646761) (lf 3457383) (lf 936845490254381104) (lf 1646761)) (node (lf 97318390292645) (lf 1035941170838618140) (lf 97318390292645) (lf 97318390292645)) (node (lf 114912724082829) (lf 9298086866831360507980) (lf 114912724082829) (lf 114912724082829)) (node (lf 2056363) (lf 990873291277369356) (lf 2056363) (lf 2056363))) (node (node (lf 11879456909) (lf 837756401035460638) (lf 1044956070835716132) (lf 11879456909)) (node (lf 12148170915) (lf 9298122870339612098590) (lf 12148170915) (lf 12148170915)) (node (lf 123709085573321) (lf 17046683738) (lf 123709085573321) (lf 123709085573321)) (node (lf 2023651) (lf 747685508603494414) (lf 2023651) (lf 2023651))) (node (node (lf 50029859676187) (lf 102262098051079) (lf 122060286918718) (lf 50029859676187)) (node (lf 103916399648923) (lf 94565517000748) (lf 103916399648923) (lf 103916399648923)) (node (lf 9076798001593970114710) (lf 936830092997951508) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3227907) (lf 6789140490831622602772) (lf 3227907) (lf 3227907)))) (node (node (node (lf 1204363) (lf 3350935) (lf 999889287564787738) (lf 1204363)) (node (lf 8486285992611741450374) (lf 1144001175226662940) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 7896134315035445444742) (lf 98963563429940) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 108203214782563297027211302) (lf 936852083230507068) (lf 108203214782563297027211302) (lf 108203214782563297027211302))) (node (node (lf 1155085) (lf 3359091) (lf 122058408460348) (lf 1155085)) (node (lf 8707655931444491223180) (lf 15033171996) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 8707854109071898132620) (lf 138552156323916) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 15906480301) (lf 87970325970956) (lf 15906480301) (lf 15906480301))) (node (node (lf 14161207443) (lf 10604306462) (lf 7305757426680649449520) (lf 14161207443)) (node (lf 101716973740181) (lf 138549069316126) (lf 101716973740181) (lf 101716973740181)) (node (lf 14430134467) (lf 9372081023002843512934) (lf 14430134467) (lf 14430134467)) (node (lf 2023543) (lf 6936768483318561112078) (lf 2023543) (lf 2023543))) (node (node (lf 33537050976269) (lf 113257214492679) (lf 122060556337232) (lf 33537050976269)) (node (lf 68723570810925) (lf 98967723868206) (lf 68723570810925) (lf 68723570810925)) (node (lf 1558312547386998810) (lf 1022431474957811738) (lf 1558312547386998810) (lf 1558312547386998810)) (node (lf 3244301) (lf 7674674278363839266836) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1105927) (lf 3359055) (lf 8560136011600552755226) (lf 1105927)) (node (lf 11879653541) (lf 95665028186140) (lf 11879653541) (lf 11879653541)) (node (lf 13490512069) (lf 918836586081779770) (lf 13490512069) (lf 13490512069)) (node (lf 62129454227529) (lf 1022425980218163268) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 1171471) (lf 3408255) (lf 120960239009872) (lf 1171471)) (node (lf 91277957943849737030778894) (lf 94568603549726) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 131406606508239) (lf 13825245262) (lf 131406606508239) (lf 131406606508239)) (node (lf 17114718415) (lf 6936804511016068513804) (lf 17114718415) (lf 17114718415))) (node (node (lf 10256777027746147745798) (lf 1135001673023848492) (lf 999902483717783608) (lf 10256777027746147745798)) (node (lf 12416606375) (lf 9371756731943835041836) (lf 12416606375) (lf 12416606375)) (node (lf 16443482261) (lf 1022424876948422668) (lf 16443482261) (lf 16443482261)) (node (lf 2056379) (lf 1044913185855356942) (lf 2056379) (lf 2056379))) (node (node (lf 122606218076311) (lf 8926396506) (lf 122606218076311) (lf 122606218076311)) (node (lf 69823216607263) (lf 963865983809404974) (lf 69823216607263) (lf 69823216607263)) (node (lf 140202699514015) (lf 124807858618438) (lf 140202699514015) (lf 140202699514015)) (node (lf 3211543) (lf 999917874464882708) (lf 3211543) (lf 3211543)))) (node (node (node (lf 598041) (lf 3440987) (lf 846766900637040676) (lf 598041)) (node (lf 12550774955) (lf 102262098051100) (lf 12550774955) (lf 12550774955)) (node (lf 13893214411) (lf 1144016568389943354) (lf 13893214411) (lf 13893214411)) (node (lf 811083) (lf 1044959922616074328) (lf 811083) (lf 811083))) (node (node (lf 7600770206283894702214) (lf 102263507337244) (lf 6936804524210208047140) (lf 7600770206283894702214)) (node (lf 11215841098488869093392) (lf 102265185058846) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 1712209) (lf 126458199326806) (lf 1712209) (lf 1712209)) (node (lf 958547) (lf 122060555780108) (lf 958547) (lf 958547))) (node (node (lf 3825410069) (lf 98964972716084) (lf 8560172059089269456956) (lf 3825410069)) (node (lf 1405154423310975000) (lf 927836088755142700) (lf 1405154423310975000) (lf 1405154423310975000)) (node (lf 122610110881991) (lf 1022431474152505358) (lf 122610110881991) (lf 122610110881991)) (node (lf 14093884496544902529086) (lf 7674539170375017906196) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 3422855203) (lf 7517011975) (lf 3422855203) (lf 3422855203)) (node (lf 1597507) (lf 126455514972206) (lf 1597507) (lf 1597507)) (node (lf 123710025179297) (lf 1022435873675477028) (lf 123710025179297) (lf 123710025179297)) (node (lf 3260711) (lf 122056529330198) (lf 3260711) (lf 3260711))))) (node (node (node (node (lf 286739) (lf 3277113) (lf 792721505682587674) (lf 286739)) (node (lf 810742502202318980) (lf 1144052852273938437) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 98531217785703672605851654) (lf 927840485325258804) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1859779) (lf 124809335144496) (lf 1859779) (lf 1859779))) (node (node (lf 1812045835) (lf 3359083) (lf 846777895753318456) (lf 1812045835)) (node (lf 103915460059277) (lf 1144027563506122780) (lf 103915460059277) (lf 103915460059277)) (node (lf 130306155323589) (lf 9298122895628379537484) (lf 130306155323589) (lf 130306155323589)) (node (lf 7584194661) (lf 990874390789013516) (lf 7584194661) (lf 7584194661))) (node (node (lf 14027202705) (lf 963857190736281630) (lf 8560081975002093977638) (lf 14027202705)) (node (lf 1466515) (lf 10603937822) (lf 1466515) (lf 1466515)) (node (lf 8265082710607389065360) (lf 15033303136) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 2056371) (lf 936836692953399310) (lf 2056371) (lf 2056371))) (node (node (lf 85232590831888008332066826) (lf 12483354682) (lf 999907982081310788) (lf 85232590831888008332066826)) (node (lf 1126003273486450842) (lf 11543642156) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 12691792317210438467608) (lf 1044959918052671508) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 3449251) (lf 7674584206371291693076) (lf 3449251) (lf 3449251)))) (node (node (node (lf 1597587) (lf 3227973) (lf 6936768489915630878746) (lf 1597587)) (node (lf 3825541159) (lf 94564040146972) (lf 3825541159) (lf 3825541159)) (node (lf 8486466157489704943750) (lf 123157382692916) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 128108608413863) (lf 124809469460540) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 80999653353768227677749252) (lf 3449251) (lf 114359947362366) (lf 80999653353768227677749252)) (node (lf 1433647) (lf 126451354222620) (lf 1433647) (lf 1433647)) (node (lf 44535523139655) (lf 963883576666538062) (lf 44535523139655) (lf 44535523139655)) (node (lf 8523751535) (lf 120957017620492) (lf 8523751535) (lf 8523751535))) (node (node (lf 1220629) (lf 1144001175697211422) (lf 999902483180912688) (lf 1220629)) (node (lf 103916265447589) (lf 783720899202629676) (lf 103916265447589) (lf 103916265447589)) (node (lf 14564352149) (lf 139654889193596) (lf 14564352149) (lf 14564352149)) (node (lf 17114783975) (lf 828740400922951694) (lf 17114783975) (lf 17114783975))) (node (node (lf 34636696870935) (lf 1144027563976278094) (lf 127558248792168) (lf 34636696870935)) (node (lf 12685107373) (lf 837765194913890350) (lf 12685107373) (lf 12685107373)) (node (lf 16980386013) (lf 124809469181978) (lf 16980386013) (lf 16980386013)) (node (lf 3211535) (lf 7231970434992514236436) (lf 3211535) (lf 3211535)))) (node (node (node (lf 581639) (lf 3178833) (lf 990900780007997466) (lf 581639)) (node (lf 15637815465) (lf 927840484519739420) (lf 15637815465) (lf 15637815465)) (node (lf 14027399365) (lf 113262180548666) (lf 14027399365) (lf 14027399365)) (node (lf 15638249672) (lf 124809469526084) (lf 15638249672) (lf 15638249672))) (node (node (lf 81604190059559036492267526) (lf 3539327) (lf 14899970208) (lf 81604190059559036492267526)) (node (lf 131403519221903) (lf 8264925058224903012382) (lf 131403519221903) (lf 131403519221903)) (node (lf 113813078204559) (lf 1135020364117442638) (lf 113813078204559) (lf 113813078204559)) (node (lf 62129856716849) (lf 7674692288364302270476) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 10671562903) (lf 95666437832750) (lf 1044936275599540280) (lf 10671562903)) (node (lf 16577405079) (lf 8264979109117012951084) (lf 16577405079) (lf 16577405079)) (node (lf 1098999269854691476) (lf 124809334849548) (lf 1098999269854691476) (lf 1098999269854691476)) (node (lf 14020088513050675347516) (lf 990906276760911886) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 8191075032088930599054) (lf 737287) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 11732696719070832476190) (lf 9371909855430677545006) (lf 11732696719070832476190) (lf 11732696719070832476190)) (node (lf 1144037465621381278) (lf 15235514528) (lf 1144037465621381278) (lf 1144037465621381278)) (node (lf 3326231) (lf 720660612841160726) (lf 3326231) (lf 3326231)))) (node (node (node (lf 1253511) (lf 3318163) (lf 122056797847588) (lf 1253511)) (node (lf 11745452171) (lf 927853678659469340) (lf 11745452171) (lf 11745452171)) (node (lf 13893197963) (lf 1144016568390025274) (lf 13893197963) (lf 13893197963)) (node (lf 1958125) (lf 127558584336488) (lf 1958125) (lf 1958125))) (node (node (lf 1187857) (lf 117656670355484) (lf 8560118002699601379364) (lf 1187857)) (node (lf 11879702701) (lf 8265060166213724373022) (lf 11879702701) (lf 11879702701)) (node (lf 62128917192783) (lf 1144031961552912470) (lf 62128917192783) (lf 62128917192783)) (node (lf 974931) (lf 6493920524759159963662) (lf 974931) (lf 974931))) (node (node (lf 10805780631) (lf 12080701492) (lf 8560226102284798001212) (lf 10805780631)) (node (lf 1515689) (lf 963864884297777196) (lf 1515689) (lf 1515689)) (node (lf 119311441649815) (lf 1044959917650018318) (lf 119311441649815) (lf 119311441649815)) (node (lf 17114783983) (lf 738678309751390228) (lf 17114783983) (lf 17114783983))) (node (node (lf 11476983971) (lf 139646903238756) (lf 11476983971) (lf 11476983971)) (node (lf 14161584323) (lf 1144009971320356910) (lf 14161584323) (lf 14161584323)) (node (lf 123709890961617) (lf 1022418281623388198) (lf 123709890961617) (lf 123709890961617)) (node (lf 3457325) (lf 6936768487716607623190) (lf 3457325) (lf 3457325))))) (node (node (node (node (lf 1138821) (lf 3440955) (lf 882793498230161434) (lf 1138821)) (node (lf 10847144904496058220550) (lf 963857187447488540) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 127007083520195) (lf 9298086853637220974644) (lf 127007083520195) (lf 127007083520195)) (node (lf 107598678076773038304280644) (lf 1044931878828441648) (lf 107598678076773038304280644) (lf 107598678076773038304280644))) (node (node (lf 11476770955) (lf 3285391) (lf 972878685319921720) (lf 11476770955)) (node (lf 103915728511117) (lf 1135024762163740700) (lf 103915728511117) (lf 103915728511117)) (node (lf 130306155323533) (lf 1135019264605634636) (lf 130306155323533) (lf 130306155323533)) (node (lf 8389501029) (lf 6936669403027247153164) (lf 8389501029) (lf 8389501029))) (node (node (lf 1812111379) (lf 1035914784774340638) (lf 999907980068044838) (lf 1812111379)) (node (lf 33538930286629) (lf 9298167906335885885470) (lf 33538930286629) (lf 33538930286629)) (node (lf 1008921229187940496) (lf 917604) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 9224480056518695862450) (lf 1044923084010487822) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 86871821664394) (lf 963882479369502796) (lf 8560262135479863541828) (lf 86871821664394)) (node (lf 1548349) (lf 139649520484396) (lf 1548349) (lf 1548349)) (node (lf 14564384969) (lf 124809334931478) (lf 14564384969) (lf 14564384969)) (node (lf 3178761) (lf 6789194534027151147028) (lf 3178761) (lf 3178761)))) (node (node (node (lf 106501) (lf 3211591) (lf 6936804518712649908250) (lf 106501)) (node (lf 7046766629) (lf 1144008871808172060) (lf 7046766629) (lf 7046766629)) (node (lf 5973286983) (lf 1144013269855141940) (lf 5973286983) (lf 5973286983)) (node (lf 9076870068535266394278) (lf 108858295500862) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 112709673787531) (lf 3391869) (lf 127554087092286) (lf 112709673787531)) (node (lf 26941189316623) (lf 139646433361948) (lf 26941189316623) (lf 26941189316623)) (node (lf 12322920481182758551622) (lf 9298122896727891165262) (lf 12322920481182758551622) (lf 12322920481182758551622)) (node (lf 7449927759) (lf 7231862344203410636812) (lf 7449927759) (lf 7449927759))) (node (node (lf 10182836929063844724740) (lf 94566926204972) (lf 7969876242132420296752) (lf 10182836929063844724740)) (node (lf 103915996881045) (lf 6862999537914772619308) (lf 103915996881045) (lf 103915996881045)) (node (lf 14832836805) (lf 1022401787203895308) (lf 14832836805) (lf 14832836805)) (node (lf 2023655) (lf 7674692289463813898254) (lf 2023655) (lf 2023655))) (node (node (lf 1288063580369010710) (lf 14362001413) (lf 1288063580369010710) (lf 1288063580369010710)) (node (lf 12685058221) (lf 918829987535618094) (lf 12685058221) (lf 12685058221)) (node (lf 140202833862871) (lf 124805711134758) (lf 140202833862871) (lf 140202833862871)) (node (lf 3326223) (lf 999902481301864468) (lf 3326223) (lf 3326223)))) (node (node (node (lf 1630343) (lf 3424599) (lf 990910675612794906) (lf 1630343)) (node (lf 3154485291) (lf 1035926877187244060) (lf 3154485291) (lf 3154485291)) (node (lf 15638077641) (lf 963872582355566650) (lf 15638077641) (lf 15638077641)) (node (lf 128108541313192) (lf 1044959921408114758) (lf 128108541313192) (lf 128108541313192))) (node (node (lf 96217938927759) (lf 139646903238663) (lf 8560036937906308562980) (lf 96217938927759)) (node (lf 1071953480082866342) (lf 6862999530218191224862) (lf 1071953480082866342) (lf 1071953480082866342)) (node (lf 131405532684431) (lf 9372081009808703979598) (lf 131405532684431) (lf 131405532684431)) (node (lf 13577312605488510992464) (lf 8560136003903971360780) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 118208171532435) (lf 95666438012974) (lf 990910677626060856) (lf 118208171532435)) (node (lf 135252279705766) (lf 9371783753541599313964) (lf 135252279705766) (lf 135252279705766)) (node (lf 1761367) (lf 1022398488803180558) (lf 1761367) (lf 1761367)) (node (lf 16980549853) (lf 122060555796494) (lf 16980549853) (lf 16980549853))) (node (node (lf 999886538786652302) (lf 139646903238746) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 12685025441) (lf 11677679662) (lf 12685025441) (lf 12685025441)) (node (lf 23623114840) (lf 127558583844968) (lf 23623114840) (lf 23623114840)) (node (lf 3359007) (lf 792721505414152214) (lf 3359007) (lf 3359007)))) (node (node (node (lf 1253509) (lf 3514795) (lf 120957420437542) (lf 1253509)) (node (lf 1417261) (lf 112157702848540) (lf 1417261) (lf 1417261)) (node (lf 44535388872717) (lf 1144016568390123578) (lf 44535388872717) (lf 44535388872717)) (node (lf 1941675) (lf 639588117061419020) (lf 1941675) (lf 1941675))) (node (node (lf 3288473613) (lf 1089564) (lf 999902482375606308) (lf 3288473613)) (node (lf 11879686289) (lf 9371864810638310735902) (lf 11879686289) (lf 11879686289)) (node (lf 62128917192777) (lf 123152013983834) (lf 62128917192777) (lf 62128917192777)) (node (lf 679987) (lf 720658413281001486) (lf 679987) (lf 679987))) (node (node (lf 12416393365) (lf 927843786745823290) (lf 1044957171957956668) (lf 12416393365)) (node (lf 34638710399027) (lf 9371909854331165917228) (lf 34638710399027) (lf 34638710399027)) (node (lf 135804653068487) (lf 137999447916564) (lf 135804653068487) (lf 135804653068487)) (node (lf 17114833121) (lf 87970862841876) (lf 17114833121) (lf 17114833121))) (node (node (lf 29140078370853) (lf 1089648) (lf 29140078370853) (lf 29140078370853)) (node (lf 1613893) (lf 7600896326860307644468) (lf 1613893) (lf 1613893)) (node (lf 123709890896033) (lf 1022431475763118118) (lf 123709890896033) (lf 123709890896033)) (node (lf 3440943) (lf 999902481436082198) (lf 3440943) (lf 3440943)))))) (node (node (node (node (node (lf 90119) (lf 3260721) (lf 999907978994302998) (lf 90119)) (node (lf 88255274414894044227608580) (lf 139646433361927) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 13490495683) (lf 102266661453876) (lf 13490495683) (lf 13490495683)) (node (lf 15101206689) (lf 124806381420592) (lf 15101206689) (lf 15101206689))) (node (node (lf 1646737) (lf 3359079) (lf 96767761170480) (lf 1646737)) (node (lf 90673421238059478307651620) (lf 113255738097692) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 12249124497688531337228) (lf 927853679464792140) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 1859787) (lf 6789068428839538032652) (lf 1859787) (lf 1859787))) (node (node (lf 11879456911) (lf 774706006386376734) (lf 990906278237306916) (lf 11879456911)) (node (lf 3557187603) (lf 9371873817837565493278) (lf 3557187603) (lf 3557187603)) (node (lf 114912858317001) (lf 917594) (lf 114912858317001) (lf 114912858317001)) (node (lf 2007251) (lf 6125012664882062114830) (lf 2007251) (lf 2007251))) (node (node (lf 7969822190145161576596) (lf 102263507681338) (lf 120960238354494) (lf 7969822190145161576596)) (node (lf 94905178115550791936065562) (lf 1144008871808548908) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 9076798002144061571222) (lf 124804502372372) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 3187075) (lf 122056529313812) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1204359) (lf 3244351) (lf 122056529362970) (lf 1204359)) (node (lf 127005338427555) (lf 86868935032860) (lf 127005338427555) (lf 127005338427555)) (node (lf 127007486173379) (lf 9371909858729212428340) (lf 127007486173379) (lf 127007486173379)) (node (lf 108203214782563847118798918) (lf 1044959920468590648) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 11476885643) (lf 3482023) (lf 936852087324147772) (lf 11476885643)) (node (lf 130304812884109) (lf 138546787336220) (lf 130304812884109) (lf 130304812884109)) (node (lf 8707854109071898132676) (lf 126457528238156) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 7315497005) (lf 792721504743063564) (lf 7315497005) (lf 7315497005))) (node (node (lf 14161191059) (lf 10603446277) (lf 8560118009296671146032) (lf 14161191059)) (node (lf 93091568025198314593337380) (lf 10604118046) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 1761491) (lf 15435956326) (lf 1761491) (lf 1761491)) (node (lf 2072821) (lf 7674593210272011567118) (lf 2072821) (lf 2072821))) (node (node (lf 15944730714125) (lf 13690830855) (lf 122060556255302) (lf 15944730714125)) (node (lf 68723570860077) (lf 810743597149618222) (lf 68723570860077) (lf 68723570860077)) (node (lf 1008925627905540248) (lf 1022420479841370138) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 3326217) (lf 999895884231999508) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1220741) (lf 3375437) (lf 7969840201240773361690) (lf 1220741)) (node (lf 11879653543) (lf 1008901980485435420) (lf 11879653543) (lf 11879653543)) (node (lf 5973352521) (lf 139650057355316) (lf 5973352521) (lf 5973352521)) (node (lf 57731273498665) (lf 16846143550) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 7527046280383705464964) (lf 3539325) (lf 936857584882286662) (lf 7527046280383705464964)) (node (lf 91277957880799342247591950) (lf 6862963501421172195358) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 114912858300559) (lf 1144027563506221134) (lf 114912858300559) (lf 114912858300559)) (node (lf 17114718439) (lf 7674638245168773726220) (lf 17114718439) (lf 17114718439))) (node (node (lf 1237015) (lf 94565516541959) (lf 846777889176649784) (lf 1237015)) (node (lf 9002839869819446395028) (lf 810742498443296812) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 16443449493) (lf 1022418279878557708) (lf 16443449493) (lf 16443449493)) (node (lf 1007675) (lf 936826793187852302) (lf 1007675) (lf 1007675))) (node (node (lf 122606352326807) (lf 8926298202) (lf 122606352326807) (lf 122606352326807)) (node (lf 34638576082975) (lf 113261375242286) (lf 34638576082975) (lf 34638576082975)) (node (lf 140202699579599) (lf 15235022910) (lf 140202699579599) (lf 140202699579599)) (node (lf 3293461) (lf 990906277163565076) (lf 3293461) (lf 3293461)))) (node (node (node (lf 335889) (lf 3342681) (lf 747687708834709540) (lf 335889)) (node (lf 3959775243) (lf 918836583665713180) (lf 3959775243) (lf 3959775243)) (node (lf 6107537483) (lf 102262098313274) (lf 6107537483) (lf 6107537483)) (node (lf 892971) (lf 1044959922079203408) (lf 892971) (lf 892971))) (node (node (lf 113811198697611) (lf 98964972404764) (lf 990888686051000356) (lf 113811198697611)) (node (lf 1450033) (lf 8264979101420431556638) (lf 1450033) (lf 1450033)) (node (lf 8781650092566125297806) (lf 123159664394326) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 13577312604388730732592) (lf 990906276626694156) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 1677910037) (lf 1135002772669693998) (lf 122058407657532) (lf 1677910037)) (node (lf 1515577) (lf 9371864818334892130348) (lf 1515577) (lf 1515577)) (node (lf 12618104419007622332438) (lf 1022424877082640398) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 9335178535360133824700) (lf 999881590580625428) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 15100813457) (lf 15033491552) (lf 15100813457) (lf 15100813457)) (node (lf 1515681) (lf 11677761582) (lf 1515681) (lf 1515681)) (node (lf 123710025212065) (lf 1022424878559035428) (lf 123710025212065) (lf 123710025212065)) (node (lf 3162407) (lf 936836693490270230) (lf 3162407) (lf 3162407))))) (node (node (node (node (lf 155659) (lf 3178809) (lf 122060555862038) (lf 155659)) (node (lf 774711505958748292) (lf 17046683653) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 1630279) (lf 8265060178308352278580) (lf 1630279) (lf 1630279)) (node (lf 843875) (lf 1022431476434206768) (lf 843875) (lf 843875))) (node (node (lf 7379454317793767374980) (lf 3178857) (lf 120958091526192) (lf 7379454317793767374980)) (node (lf 97318390292621) (lf 113257214492700) (lf 97318390292621) (lf 97318390292621)) (node (lf 112713566560397) (lf 9371873843126332932172) (lf 112713566560397) (lf 112713566560397)) (node (lf 1663147) (lf 999880490532110348) (lf 1663147) (lf 1663147))) (node (node (lf 14026940557) (lf 837756401169678366) (lf 6789194543922755797030) (lf 14026940557)) (node (lf 12148170899) (lf 1008893184392773662) (lf 12148170899) (lf 12148170899)) (node (lf 123709085573265) (lf 1144052852273938522) (lf 123709085573265) (lf 123709085573265)) (node (lf 2023635) (lf 792721504877281294) (lf 2023635) (lf 2023635))) (node (node (lf 50031738724379) (lf 102263641997370) (lf 14899970110) (lf 50031738724379)) (node (lf 103916399583387) (lf 11543543852) (lf 103916399583387) (lf 103916399583387)) (node (lf 1777753) (lf 1022431474555158548) (lf 1777753) (lf 1777753)) (node (lf 3285391) (lf 6936714443421567451156) (lf 3285391) (lf 3285391)))) (node (node (node (lf 1335435) (lf 3547567) (lf 747682204699901978) (lf 1335435)) (node (lf 1384489) (lf 810742494416699420) (lf 1384489) (lf 1384489)) (node (lf 8486430125394151096454) (lf 12080332852) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 131407277777063) (lf 1022431477239513148) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 24740957888523) (lf 3391859) (lf 1044938478381236284) (lf 24740957888523)) (node (lf 8707709976289488486540) (lf 1135030259721961500) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 8707854107422429315212) (lf 139651667968076) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 138554371571884) (lf 882793497290637324) (lf 138554371571884) (lf 138554371571884))) (node (node (lf 12013756563) (lf 1134993976442454046) (lf 7674692308155511570480) (lf 12013756563)) (node (lf 103915996995749) (lf 139648580960286) (lf 103915996995749) (lf 103915996995749)) (node (lf 14430134419) (lf 16912449648) (lf 14430134419) (lf 14430134419)) (node (lf 8523800679) (lf 7674638246268285353998) (lf 8523800679) (lf 8523800679))) (node (node (lf 1279055281468424212) (lf 13825515598) (lf 1044956073788506192) (lf 1279055281468424212)) (node (lf 68723570810909) (lf 9297969756748374245422) (lf 68723570810909) (lf 68723570810909)) (node (lf 12765696388194831515674) (lf 1022435873004388378) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 3260685) (lf 990893083023835156) (lf 3260685) (lf 3260685)))) (node (node (node (lf 122887) (lf 3408207) (lf 120956614328346) (lf 122887)) (node (lf 12416524453) (lf 11677319196) (lf 12416524453) (lf 12416524453)) (node (lf 14027399367) (lf 112162668904506) (lf 14027399367) (lf 14027399367)) (node (lf 62129454227497) (lf 1022431477776384068) (lf 62129454227497) (lf 62129454227497))) (node (node (lf 43432789811215) (lf 3441023) (lf 122059750637648) (lf 43432789811215)) (node (lf 97318524510351) (lf 9297933719155262193694) (lf 97318524510351) (lf 97318524510351)) (node (lf 122609573945487) (lf 126457662455886) (lf 122609573945487) (lf 122609573945487)) (node (lf 17114718383) (lf 990893082486964236) (lf 17114718383) (lf 17114718383))) (node (node (lf 10256777031044749778950) (lf 1144008872278605868) (lf 8560136028093227171896) (lf 10256777031044749778950)) (node (lf 12416606359) (lf 7527109346167288709164) (lf 12416606359) (lf 12416606359)) (node (lf 16443285653) (lf 1022425976460066828) (lf 16443285653) (lf 16443285653)) (node (lf 2072701) (lf 999906878945787918) (lf 2072701) (lf 2072701))) (node (node (lf 122606218076303) (lf 9060614234) (lf 122606218076303) (lf 122606218076303)) (node (lf 1432179320012783646) (lf 963865985285799982) (lf 1432179320012783646) (lf 1432179320012783646)) (node (lf 1144037465621446862) (lf 124808529707088) (lf 1144037465621446862) (lf 1144037465621446862)) (node (lf 3227927) (lf 122060555845652) (lf 3227927) (lf 3227927)))) (node (node (node (lf 598057) (lf 3473755) (lf 90170691403812) (lf 598057)) (node (lf 11611234443) (lf 12482723868) (lf 11611234443) (lf 11611234443)) (node (lf 13758980291) (lf 123157785346106) (lf 13758980291) (lf 13758980291)) (node (lf 811051) (lf 14899970147) (lf 811051) (lf 811051))) (node (node (lf 7600842263877932630150) (lf 112159112134684) (lf 828752495550857252) (lf 7600842263877932630150)) (node (lf 91882494582086001678942224) (lf 9297996769550045495326) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 53331750412365) (lf 9298194958719975735382) (lf 53331750412365) (lf 53331750412365)) (node (lf 958515) (lf 1044956069225103372) (lf 958515) (lf 958515))) (node (node (lf 5972893717) (lf 12080021509) (lf 8560181066288524214332) (lf 5972893717)) (node (lf 171527639466008) (lf 113261241024556) (lf 171527639466008) (lf 171527639466008)) (node (lf 135804653084887) (lf 124809334865934) (lf 135804653084887) (lf 135804653084887)) (node (lf 1720444884832141374) (lf 990876590349172756) (lf 1720444884832141374) (lf 1720444884832141374))) (node (node (lf 11208532131) (lf 819205) (lf 11208532131) (lf 11208532131)) (node (lf 4765294659) (lf 9298194936729743179822) (lf 4765294659) (lf 4765294659)) (node (lf 15101321425) (lf 124809469263908) (lf 15101321425) (lf 15101321425)) (node (lf 3309863) (lf 1044923084547358742) (lf 3309863) (lf 3309863))))) (node (node (node (node (lf 548883) (lf 3309881) (lf 828750302701617178) (lf 548883)) (node (lf 1368103) (lf 1144052852743716988) (lf 1368103) (lf 1368103)) (node (lf 98531217821732469624815622) (lf 8265069185507607035956) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1859747) (lf 138003474677808) (lf 1859747) (lf 1859747))) (node (node (lf 1812062219) (lf 3391851) (lf 101165807681592) (lf 1812062219)) (node (lf 103915728511141) (lf 117653784674332) (lf 103915728511141) (lf 103915728511141)) (node (lf 114912724033677) (lf 9371909871923351961676) (lf 114912724033677) (lf 114912724033677)) (node (lf 8389533805) (lf 999881590043754508) (lf 8389533805) (lf 8389533805))) (node (node (lf 7674638256168252850316) (lf 86867458637831) (lf 7674674288259443916838) (lf 7674638256168252850316)) (node (lf 12550824099) (lf 1134993975838195742) (lf 12550824099) (lf 12550824099)) (node (lf 941365585509941392) (lf 138553498501216) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 1859795) (lf 972865489972428814) (lf 1859795) (lf 1859795))) (node (node (lf 102815008776339) (lf 1135009369605242938) (lf 7969930296323065118788) (lf 102815008776339)) (node (lf 1126003273486385306) (lf 1135001672419770412) (lf 1126003273486385306) (lf 1126003273486385306)) (node (lf 1549287205854838808) (lf 1022401787874983958) (lf 1549287205854838808) (lf 1549287205854838808)) (node (lf 3482023) (lf 990882087907393556) (lf 3482023) (lf 3482023)))) (node (node (node (lf 1597603) (lf 3260741) (lf 7674638252865355120666) (lf 1597603)) (node (lf 7046766631) (lf 94565516541980) (lf 7046766631) (lf 7046766631)) (node (lf 1646665) (lf 9298167918430513791028) (lf 1646665) (lf 1646665)) (node (lf 131407143297191) (lf 138003608993852) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 81000833945388945089052676) (lf 3187075) (lf 118757993939006) (lf 81000833945388945089052676)) (node (lf 26941189349415) (lf 15435874332) (lf 26941189349415) (lf 26941189349415)) (node (lf 44535523139599) (lf 8486466157483194499150) (lf 44535523139599) (lf 44535523139599)) (node (lf 7584211023) (lf 122056529248268) (lf 7584211023) (lf 7584211023))) (node (node (lf 29139004497941) (lf 1144001175831429150) (lf 8560136023695180660784) (lf 29139004497941)) (node (lf 103916265447573) (lf 95669054717996) (lf 103916265447573) (lf 103916265447573)) (node (lf 14832787653) (lf 1022395190134030348) (lf 14832787653) (lf 14832787653)) (node (lf 17114783959) (lf 7674674275065304383502) (lf 17114783959) (lf 17114783959))) (node (node (lf 34636696870927) (lf 117656804606038) (lf 34636696870927) (lf 34636696870927)) (node (lf 16980091067) (lf 837765195719196718) (lf 16980091067) (lf 16980091067)) (node (lf 16980353229) (lf 138003608715290) (lf 16980353229) (lf 16980353229)) (node (lf 3244303) (lf 7674692292762348781588) (lf 3244303) (lf 3244303)))) (node (node (node (lf 1171591) (lf 3244369) (lf 990906277566218266) (lf 1171591)) (node (lf 15637881001) (lf 98962086723612) (lf 15637881001) (lf 15637881001)) (node (lf 14564270277) (lf 9298086856935755857978) (lf 14564270277) (lf 14564270277)) (node (lf 15638249640) (lf 1044959921273897028) (lf 15638249640) (lf 15638249640))) (node (node (lf 81605370651179753903570950) (lf 86870478536709) (lf 127558114082920) (lf 81605370651179753903570950)) (node (lf 96218744414351) (lf 783713204097630238) (lf 96218744414351) (lf 96218744414351)) (node (lf 122609439694991) (lf 1144027563506401358) (lf 122609439694991) (lf 122609439694991)) (node (lf 62129722695761) (lf 7969840193544191967244) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 118208171548823) (lf 95666572050478) (lf 7674728341350577111096) (lf 118208171548823)) (node (lf 12013854871) (lf 837764096207568940) (lf 12013854871) (lf 12013854871)) (node (lf 1098997070428668052) (lf 138003474382860) (lf 1098997070428668052) (lf 1098997070428668052)) (node (lf 1711436586065756220) (lf 999913476015652878) (lf 1711436586065756220) (lf 1711436586065756220))) (node (node (lf 999887088878043286) (lf 1106010) (lf 999887088878043286) (lf 999887088878043286)) (node (lf 1432213954964602910) (lf 1008901980485795886) (lf 1432213954964602910) (lf 1432213954964602910)) (node (lf 1144036915261587614) (lf 16846127264) (lf 1144036915261587614) (lf 1144036915261587614)) (node (lf 3162395) (lf 990876590483390486) (lf 3162395) (lf 3162395)))) (node (node (node (lf 1384583) (lf 3375457) (lf 1044925284241702948) (lf 1384583)) (node (lf 12550758563) (lf 112156226453532) (lf 12550758563) (lf 12550758563)) (node (lf 927853687049044106) (lf 126456320278586) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 1941731) (lf 127558584352872) (lf 1941731) (lf 1941731))) (node (node (lf 1140973581) (lf 8926216220) (lf 846766894060372004) (lf 1140973581)) (node (lf 11879702697) (lf 918821192918990878) (lf 11879702697) (lf 11879702697)) (node (lf 53331750412305) (lf 138552827412566) (lf 53331750412305) (lf 53331750412305)) (node (lf 974899) (lf 666610814337318926) (lf 974899) (lf 974899))) (node (node (lf 12416393367) (lf 1135006071070359604) (lf 990910677894496316) (lf 12416393367)) (node (lf 1515673) (lf 963864885774172204) (lf 1515673) (lf 1515673)) (node (lf 135804250415255) (lf 1022399588717477908) (lf 135804250415255) (lf 135804250415255)) (node (lf 17114783967) (lf 792721505279934484) (lf 17114783967) (lf 17114783967))) (node (node (lf 12013854883) (lf 139647037456484) (lf 12013854883) (lf 12013854883)) (node (lf 13624729795) (lf 138550143057966) (lf 13624729795) (lf 13624729795)) (node (lf 15101305049) (lf 124805710331942) (lf 15101305049) (lf 15101305049)) (node (lf 3522861) (lf 999895884366217238) (lf 3522861) (lf 3522861))))) (node (node (node (node (lf 1204357) (lf 3473723) (lf 891800697484918810) (lf 1204357)) (node (lf 10847144907794660253702) (lf 86867458637852) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 118211393167559) (lf 9371873829932193398836) (lf 118211393167559) (lf 118211393167559)) (node (lf 107598678076773038304280612) (lf 1022420481854636088) (lf 107598678076773038304280612) (lf 107598678076773038304280612))) (node (node (lf 13624254603) (lf 3375473) (lf 120958628397112) (lf 13624254603)) (node (lf 130304007577741) (lf 123151745499164) (lf 130304007577741) (lf 130304007577741)) (node (lf 130306960629957) (lf 1144026463994593356) (lf 130306960629957) (lf 130306960629957)) (node (lf 7315693645) (lf 7674539165976971395084) (lf 7315693645) (lf 7315693645))) (node (node (lf 1812127763) (lf 86868935032837) (lf 6936804530807277813808) (lf 1812127763)) (node (lf 33538930286613) (lf 86868935606302) (lf 33538930286613) (lf 33538930286613)) (node (lf 1728595) (lf 139646433362020) (lf 1728595) (lf 1728595)) (node (lf 2007157) (lf 7674584203072756809742) (lf 2007157) (lf 2007157))) (node (node (lf 102265185853586) (lf 112159112249420) (lf 122060556238916) (lf 102265185853586)) (node (lf 33539064504365) (lf 9372080991117006307372) (lf 33539064504365) (lf 33539064504365)) (node (lf 14564384921) (lf 138003474464790) (lf 14564384921) (lf 14564384921)) (node (lf 3211529) (lf 6936768486617095995412) (lf 3211529) (lf 3211529)))) (node (node (node (lf 172037) (lf 3227975) (lf 990893083426488346) (lf 172037)) (node (lf 3825606697) (lf 918829986595848220) (lf 3825606697) (lf 3825606697)) (node (lf 7047028807) (lf 126455917625396) (lf 7047028807) (lf 7047028807)) (node (lf 9076870067985174806694) (lf 114355853721662) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 112711552835723) (lf 3416479) (lf 936856485370658884) (lf 112711552835723)) (node (lf 34637904994319) (lf 16912449564) (lf 34637904994319) (lf 34637904994319)) (node (lf 100949364581849158054887438) (lf 9371909873022863589454) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 7449927727) (lf 999889286625263628) (lf 7449927727) (lf 7449927727))) (node (node (lf 10182836931263069331460) (lf 94566926286892) (lf 999913478297354288) (lf 10182836931263069331460)) (node (lf 134702322458773) (lf 7527082324569524437036) (lf 134702322458773) (lf 134702322458773)) (node (lf 16443482329) (lf 124805308317708) (lf 16443482329) (lf 16443482329)) (node (lf 2023639) (lf 999902480899211278) (lf 2023639) (lf 2023639))) (node (node (lf 88521357615255) (lf 14362386518) (lf 88521357615255) (lf 88521357615255)) (node (lf 16980091061) (lf 918829989012013102) (lf 16980091061) (lf 16980091061)) (node (lf 123710025162911) (lf 124806382223408) (lf 123710025162911) (lf 123710025162911)) (node (lf 3178773) (lf 8560136008302017871892) (lf 3178773) (lf 3178773)))) (node (node (node (lf 139271) (lf 3178841) (lf 999917874867535898) (lf 139271)) (node (lf 3020251171) (lf 98963563118620) (lf 3020251171) (lf 3020251171)) (node (lf 15638143177) (lf 117660227125306) (lf 15638143177) (lf 15638143177)) (node (lf 15638003880) (lf 1022435876628267088) (lf 15638003880) (lf 15638003880))) (node (node (lf 113810124972175) (lf 86870344319004) (lf 6789194542823244169252) (lf 113810124972175)) (node (lf 8781442908838841073806) (lf 810734801861902366) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 131406606491791) (lf 117655261102166) (lf 131406606491791) (lf 131406606491791)) (node (lf 13577312605488510992432) (lf 936825693676224524) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 14429642899) (lf 95665028186119) (lf 122060556140600) (lf 14429642899)) (node (lf 135252279705750) (lf 918828888023990316) (lf 135252279705750) (lf 135252279705750)) (node (lf 48934106488855) (lf 124805308334094) (lf 48934106488855) (lf 48934106488855)) (node (lf 16980549821) (lf 1044956069359321102) (lf 16980549821) (lf 16980549821))) (node (node (lf 10805829785) (lf 123154228707424) (lf 10805829785) (lf 10805829785)) (node (lf 1548465) (lf 1135002771931217966) (lf 1548465) (lf 1548465)) (node (lf 23623114832) (lf 138004279853160) (lf 23623114832) (lf 23623114832)) (node (lf 3178789) (lf 828750302433181718) (lf 3178789) (lf 3178789)))) (node (node (node (lf 1384581) (lf 3375461) (lf 122056932065318) (lf 1384581)) (node (lf 33538393350181) (lf 13690830876) (lf 33538393350181) (lf 33538393350181)) (node (lf 12249124497688531386436) (lf 138550948364346) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 1958115) (lf 7674485122781442850828) (lf 1958115) (lf 1958115))) (node (node (lf 5435957261) (lf 229383) (lf 8560136017098110894116) (lf 5435957261)) (node (lf 797232803100295312) (lf 927828390697353246) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 62128917192721) (lf 123152819290202) (lf 62128917192721) (lf 62128917192721)) (node (lf 111830139851395718072385586) (lf 6124994650483552600078) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 14563877013) (lf 963872583764852794) (lf 936856480001851454) (lf 14563877013)) (node (lf 34638710399003) (lf 1008900880974168108) (lf 34638710399003) (lf 34638710399003)) (node (lf 122609976533143) (lf 1022407285298987028) (lf 122609976533143) (lf 122609976533143)) (node (lf 2089213) (lf 882793497827508244) (lf 2089213) (lf 2089213))) (node (node (lf 55528357437477) (lf 1106032) (lf 55528357437477) (lf 55528357437477)) (node (lf 11953832472922519257092) (lf 7896044232040197341236) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 15101304993) (lf 1044959919260631078) (lf 15101304993) (lf 15101304993)) (node (lf 3457327) (lf 8560136009401529499670) (lf 3457327) (lf 3457327)))))))
set_option maxRecDepth 524288 in
private def p37902 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1b8c3ac839d1c790bae0ac9151185e1d140fb81ef0d62085c6209271073a1e1c33882eb0ee620ec8fe42eb82b2454410b81ef03ee30bc3a2926d18361b2493887870cca0e7461f82eb0f2622f41e48c07076e4612938cc411c7a1ac47a29273180e0f243b94e3d8d0a19d417382e91c79454639791508f0f0e7461786b10f0e47f68fe8c068f0f05648a886b1185e49c45a4815903ee183c12e92768ee71dcc3c382c4a4ef1d1435886850d020edc1cd8c4503121a942d692758ce621bc4538898a3fb47f453052738d0a1a041c95271a4e229828fec74504ca0f240c791fd0ee549c61ce876b119223343cd8793117621ac9378c450776301c0c791fea4df1d142d486ed0ead49b62598769056a056411486d2a30b1d646225151845230fa724c6670ce21b8c15c84c09c7b0aac5a4476b8e861daa0acc1590d9630fc3678c470e5e1d0c3078c410d62085c3b5888f919e1e54445878f8c5218be3218c3a85971d0c16542eb8e5e1d0c35882ea8c2316a424188691196211a175c8cd0ed50b2e4458795119e1daa0acc975045a05643638c470d92306c620873d0c6e18bc3118bad042e0b2c342868105d60f24603831106be0f6c1c942eb8e861ac47a2878f0d621d0c4b982c505d649c42b28771119a1e4c44b86730c1a18447248e3d087e194420b9219111d39163428681062239127a2c6850d02099412e8c0716920c441da839285971b1c62387310e861b2460d8c410d62085c16583010622301c13283c90f461dcc06680d311922334570879b0f2621dc40d83890312074c0f18c350fff13d42ef42cb8d8e311c39886c91836310439e86b10d0a1a041af87ff15c2034c1e687a30596301c722c83b07251ffe3638c470e621d0c3648c1b18821ac49368773119a1e4c40d886b112e49bc60382650f46033493885650ce61bec1c4818907ce074a2b2c469185d05663638c470e861b2460d8c410c6e18bc3118bad0d62085c4b9896f028e0d441ab815918461cc47a280d101a62b849368773119a233c46887930f2a1e5c40d886b112e21743ff926f180e099416282e705d639149388673097646148a88565089605c493552718d2a30ea722c6fb1c8a0e040e3839d07d549be3648c1b0d8e311c3a186850d020e6c0c48c2f0a4211a42d8526d8e861a1434083c9180e0e6c1c98189073a0edc1da8c2f188a2d2429086a51e9b16ac3ac8f4990d23d1e46588ba9e8b1ac434286810f46301c1cd839310760b2c1e68ae1039a072c1ef8f3085971d0c3b9878705953cd645387fe90770ba41da8b488f471d0c13283c9059a1dcc3c3c7ff114e23420acc74318362eb435886850d0225d44b8897312de05640b08ae101a60f343c380f301420e6c6038265059a1e3e3ff879711a21dc23c3c55d1e8a3cd47a68f4b087e090c2b88f4902e20db440788150f0e1e3c41d87a3082e01c41f780f509f23d0c04784551e8d49ae1b7807124d32054933c89d0f45499618a871d025a0d7a931c3f1085d0d2e024824503de08421a0c3410e120d2a061c045053a030a930c127024a1c7292fc30b0725497639f8162a4b70c241af5259808e0c2418a8144a3771cf48dd52578e221c6c2c152558ad215bc38e5253a4a6420c1219092a4a708fc12090a2a4a3112c22390d0a49f011c0be808ea49b184c31b8690a49707bc10752498e560d12923c05d07ee11b4216524580b609a4135822ca48718542065241848e0914155523ba476431422090d0a47f134c1fb842ca47b07d413d523b8892111485f52398e9a09b434852378d9211b43485067a0ce42041189076a0cf08dc11e9066a46b090411e9068a467016c124808ea463048c0a2522f847e0da2916c12302fa051290fc2390022000413f8203243e0bb22bcc57d0af21c72915c44f0992146a914c05d08a6023a913c6130e961cd438e5225a442031435682aaa447117432e5221808a030a90fc803243b22e43f0521b87c60f648945219916e20ea90bc741103220843cd8799117621c42d585ad0dda19943ad5215870e1bf42d746638cc61d6c45d879b103222b41c0866f0dfd198e33186670dfe0e0445888b51039484e36884eaa423232c40c520f83be05540ed520d919621da28cc7931199144e28980870a31482e0b081dca41313bc2328482a40f109401c52058e9a09b41da8396a4071d0c40d88210f261e6446688710ed619a42d651d58d4e4752900c6ab07820aba8ffc74307921b0c132877123fb476c1c251cf8c1a1c9435091cea3f715041a251f982c2161a8fbc30b069147d606681d2a3e70e541cb87090cfa1d9a8f8c7cf11661eda8f7c73f0e3947b63a186c108d21dac37a85a8a38b06348e251eb83220e228f4c3110e39479e8df8876a3cb082c04751e38e461a941d68754a3c31d348efc311072547763a1876f0ee21ba43308754a3af1d0c0c591d70f3622ec3ab86e90dde1dbc1c191db919a476645f881aa3af1d0c40c88c907061bdc3b751d581660a2a8e9c3030701474618882730725473e1008620a39b13bc2ed51cb88b219728e4c74310d221ac3cd8793117623343a986610ed5471e0c882650b561bf41c448558f6622dc42a51c588ce16b28e1c3110729470645f8896a37f232c46451bd8e4e1d9a8ddc6130d9608ac31f51b987ee10d28dbc7390ef5195e23284110979195632a808d0cad) (ReplayFast.packedGroup 6 0xed40ac81ef12e20914106851984da478225bc47108de00e21b5c51910d50b2e01a819c82b3085c165815904b609b41398b49175a0dac62282e90d361ad43a683b706220e540c48c2f08d2440c3cd889f0dc613d43c18c3486d71a6c3a184b711921e6c45d82cd06d61d5225bc2e90d361ad43a1876b0dd21bcc1b58755117622f43cd87930ff2225445082c70ce612dc371415985961ad43a187951692056460984f10d321194617860b0f36227c45d86e305ce1f8462287fd0ed61ba43a947e187761aac155460ba20606249024159985e0b2c234879516921ab435a87430e9a056410b897512e2182c348847108de1f8446488cd0f361e4c45d886b11123cac0fb831900713cae3a6913b073122261ce83bb24de31123f0c74d12ea25c43b59151076a00e418c83928f2b0b2c35a87430e9a056410b897512e222246098c2f1e56182c348847108de1e543b5877122a21cbc01c8c3f063208ac1cd8bad032e0f345704795859630bc234869b0d6a1d0c4668793112e4514339879504ba1cbc3f051458c1a30ea3cac2cb1112304c6178f2b0e9a056410b860b0d2211bc238846918761ad44668793112e1a6c3a1867304ba2eb44678795111621ac3a6821712ea25c43148c3f044e00e418c839b227706242d646298c8618a2305c6b50c16184c61d8c3f0e5e190c8fe5121a4e2233a795c74d1e56304c3548c4508d21a6c35a87430312440c3cd88bb06d63d12881c74310d223242d890e38dea1daa7d0c6150c2e00e27a2c6a923093cce3a68f2b86220e6a3f0c7e1187d3bd6398876a91131a6c3a191e1073a0edc6228a610eb22126378883b91861fee45388488de31a6c27884650166120a165cc1b059630fc30981590ff6096c347826d04e609dc13c8b4910762224378872d0e6218ec2158c228de30c641368b490d361ad43a1874d042e1bc45708197072a0e741db86e11889222618c8bad05d21a6c35a874d042e190431988890dbe0f3444f8ae10f36065c0ad87f9072a0d7c16383d923e920ee5d682e90d36184c35a8159042e25d44b88039084e1cf431d864111121b7c1e6889f15c21e6c3fc88c9058e033427585c90ed61cc461147fba3c220ec0ac874d0c263bd435a8743073a0edc1da8c4516921d6445d88bd0f361e4c3fc88a10dbe19043fd86130e9a05644ba8971062208a4115873d07362eb431d83cd084e2b840cb819900711fee35a82170ff520ee8f0883b0fc13bd634986990d2211b46094e458dbe38f645e88bf114138768df889e91131a6c17586df0ff2232c44f48878d5a48e240dc4670e861ff2408c18d14c11ff6466879310d623243cd88bb0ea61bb42d447fb85d61f861158bac8f1f1ad43c5c7430ed91bc635a874304b609b41398b49175a0ba41e687728dc31d6425ac8bb0f3612d2324c0e90c5709cc17042cb8e5e1ad4165872f0c1e1ad410b878e89770ba437144b591921daa0f6c73f02c20d7a0acc2170d021a143588159096a31143a081ed188e1b84166862b0976301c1118311187e0e4c307839d0eb622ec3cd88870c5218be3178c40897712ec0f68c4702b20f2493c462b896a18ac62244bb896a311425d862b8d3a30ea2b2cf47119112ee33a8159048a12d462282cd03da311c3708741048e1ac4342876d11921e6c45d8755073a0aac5a4836b87622982166c721187507b625a8c4502b209141258249048e08bc0448085042e07b462086970d8e30fc3678bad0d9a306c35886850d0225d44b8897312de3d141668ae101e2034c1e38c07062249cc722839b073a0ed41638f2b1e6648c45a48a610ff219243fe8ef4859b1b3c5d68f450d8e30fc3078c410d2e1b3460d87410d6218bc16688890f26225c2b28672859b1ce430786290c561ccc2078c2302c2172c103c35f040b1c6c2c641ed8d8e30fc3078c410d2e1b3c5d686cd18361d04358896f1e8a3874603820505d238f41ce8207059a18bc8aa910306d620443c587e1040607b41c0881b103e1e4c3cb8889113218ac25d8672840f1a5c3a086f0840b1d0489d912121c60b14321836b0ff620443c9878b10361f841038205074e07b41c04e1d9e8a1ac4342868112e225cc4b7831124e639141cd839d076a44ec89082c51692298491886490ff23e843fec79b02da1fc493580b105111bc63fc87fb0f361e4c45d881b0eaa1bbc1c044b582b21a1433a926d02b2387425a8c470dc31cbc1118c3e896b38743788c3b0d42183435882170d9a1b3c3638c1b18822eb461f825d05d218bc3998c23228a1fe43fd87fd0f361e4c3ca889f112e222c3708673096a18aa8a2c15918821b1c61f862f0d9e2eb43668c1b0496091c3588217058e034c57085cb228938760ac824b18761a8430682470d62085c93b8c470d9a1b3c3638c1b18822eb461f825d05d218bc70e8629110e2224445879b0f261e5444f88970ffa1b8433984b7058d49e61108baca4ef1d0c0ac86b1042e08845d6825d24ee301c1e4877305d2310293bc311076e49ca938c8b5111549b65a483c12481223e13282c485d7097417482c482b3085c0ac82eb175a089c367888f188d47f61658628911f310461f872f0c1e1ac4447876aa38347043394787882218b2175c2eb188e1b1c61f860f185e1b3460d846918821d140ac81ef0d623d143c0877f186a311427a86970ce622543cd889f1176)) (q (ReplayFast.packedGroup 6 0x21a43a3928708d2306c94585cd0b8e2b846118191258714842d5528b8cf219d48db42cd8e8e1a4c16652878e8e19e433a879b15c244ec61185cb0e6e1dea89dc5210b511e6e3a381910b59056633e8c2f2516306c234867b0f3631143a081590d2644ec94385aca27719ec33e879b188a1d0461786930cf206241cb839d0eb222ec46588690b52148461185cb22754a2e61781590b9a2b84408867d185e05642e38c230a4219ec3cd8c450e821a4c2d5928790d2232c45d82cd859a1d4a3cdc39b188e1e6c3be8c348f372984617839b188e05643cd92870e9a1de43b286910e320e4a943cc2f250e1e6e3a2839b188e056434986a90d56304c6208b4908ce13ec05984830c22211c290879b184621a42e585ad031a2b82943c39b188e05643a687790d2231043098c3b187e19543218e74a2ab22fc43c484d91761e4e465884c8f0f183c3c3439ba50e4554945886b0f2623341cd8bad04e605644ba92c7258630fc36582e505ba041c0e780a101d94a1e945886b0f2623341cd8bad258e30fc94392ab18814a1e3989286a58f1cbc35d876aa58b041c076528ba5164b0e1cd8bad258309cc79946278822189a945c1892516311461790e392e6438a94bc709062e15442048038a5170e6c5d6920984e60e4244bc6a7016648221cdca61112e0e6c57086c3185e06341db83b5188a4a5c5a4527388da129a8e2c459011d225e617839b15c24a2c36187430ee223343c9889724e6311244bd1c525161b0c3a18771119a1e4c44b8c2f0e9a46f434986a90d56304c5a48c3b08ce09743068672a38b4a2c36187430ee223343c9886b185e0e6c57092c1188a16dc60991c514c14b0694586c30e861dc44668793185e0e6c5709273902249ca3ebc8b70fad4a569338070902722cc409528b879a2b841cdc6c3073609b45a492c118461cc48aa8c2f0622056494591c30312073494a8364a5830c448aa927e87370c44361874d23c20e6c1db83b5031231145308b49252e30ba95fc897117e213a432c865102f21d440b52a38b364a8a95ec6350cb54ae635a9150a56f49bc3b552ab8d6a1daa949c8990ce505660ac8c2ea3fb1e4c45e487b89e21b8a0acca6110f631149558c47252606240c68ae1257249bc3a2815923864adc8fe88bb0f3621a48f68c1b0bfe07640748bad0d861dac39883db18464aee18881eca5730ec49028b48a56f21ec9498a61031a2b849558c4703120ed495b526f8e8a2324466879b0f2622ec435926f0cca1d6295bcc4516921a941ef83e1111231048a181d918360ba40748baca56b06248e147fd8e8a119c35187fca5671e6c45d8754a5631d341398396a55f09cc34852ad896e1a42955c78102b14aa63c08c46a54f25cc462887121c54a9607484e6a2a31d144b9915121c54a8e2938586a5431c2438d8554a5371d3413986cf07261c443bd52938e8a056443d8c4512e61e046238c4121c61a5c35a915190d21dac3cd86e922a14a464658868a1c71d142d685ab0cd2438a939c74510d622f4949487b8f060566950929b02b22b846178745186a21ec939877f188e310435a877111921e6c43b85df09f64a42950c3b710f54a7e3a18770a53b021c04581e8a53705645709273231d4a1e61191f3885646ea8efc6c10ee142863a691f292e71d0446488cd0f361e4c45d886b252521ee62291df0e8205645708c3512e625bc93983e107be0f6c94390a12122231494d87998f3221ea939c74d23a22eb41e68c47062249cc8db51d18e9a47428efca610e9a42ec1f0916707622d2413691dea53708fc2ef85dd0202111c94cc17124d301c49348370a52716b42d586650dda1d4a7a6c129033905660ac868f08c63d340c48197185e1d142d688690f3622ec949839118894a4e3a2868f0d061d344ba8971250e0e4c3888317250212dc93e8c471826440c60d5287873a0ed49434f4d8d1e3cca0acc1590f2f09e40cc8f3282b305647998159186a30bc3a2874d12ea25c40c481971f424a6462387970d224a0434987110e6e0e4c611839d0ec614847a68c448f2f1d1435886cd0d9e1b1c60d8c41175a30fc23484f50c1e16b4434886b10de1e6c3c98797113e213c44c8e490ce61a5c94952998ed20e443c2528d8e4e15521c8c3b723c10566342826d04e62d245d6928d0722056294bc7450d4a0ec43ac86e111761bd43cd88690b5505663a691b7188e1b0c6178189252a31040ac82e906ba0f941f39090a52b1d14396873f184614843b5836b0b554a4e3bf8c44a52316dc609528da51a308c8e1838b03da05841ec81d6a51b30bc947928d188d4a3e3429282a51b1cc494691c38e9a470a946c273175a1b0c1368b4925171d141ce83b7188a1b8635286e0a51314a42958038a50f2d243528758a50b05840eb52838e9a46da940c74d0ef549fe39f816106c9162e0b085858b161c3c2c2527d88ea11cc01c527b8e861cbc35d876ca4f3095432d462d8c1e18b293bc6130d9210ac39d863ea4db11b444351fd8eb21a8c2d98c12a3eb02cc53051858c26185c11648958f362254339475b8eb619cc45d88cb112945560ac8c4090e31e64438515191761d4a8a2c74d073544ee4088ae0a2071a8c4444f2b8d4a22263a187950ea61f8645d879b10d223248f6479588d21b043a186e90dda1dac1b585a88c1722fc435415982b207bc4b88245041a) (q (ReplayFast.packedGroup 6 0x47ae3cf880905e5475e428885d0ac5474e08380f0a38f097443a44e38d06138a89dc3f10861392618c92969197015498c45b18e8e16c2464c465119122e63628e488ee71d0c3b946118e8a184245bc3c7238d198e3a08662916b015c98b48b3862a4bca370c7410dc12236233888c8ab74b4c2ad48ad808a4892313c7330c4d1e8e36187a2914f0ea48eb48a58e8e47aa32bc6bd0cad227639f91f891371d1c8e9489380a24b52440c25325a121f63a192c290b31d1489d42eb8d720baa1c2c74707091876306861c827300fc09c42038082080a1ffc04307fd10060218400817300f405c40b5807a02d205bc03d016d0536028814c829701440a5415180a205420a7c051029d05260288148827b00fc09e40d5809e035206cc04f01b1035e02780d681b7013c06d421b80a6086a10ec053043908660298218827f00fc09f44038086100a10fc053043d04ee01f813a882b015420a441780aa105a209c0550825106602a84188edf1d0c3b746ff91961bfa3eec8cb0fb920de44e88368fdb22743f647e5913a1f923d7c89d0f5d201e44e88068f7322743dc4841913a216241fc89d10811e36459878c906b22cc41a47eb91661faa3e7c8b30f9d1f0e45987c2905f22cc41f47f7905e1fda425c87d10951f6e43e87da90eb229c9494867914e2292406c8b5101920e645a8880905b20b441c485b905a219a422c82d10b520ce4168844905721d4449482590ea20aa404c87510111fbe43a87ee8f1322e43c447e7917220ca3ecc8b90fb11e9e45b88248f4b22dc3f346ff915a1bfa339c89b0ce501c63d380708f3f1e94038479d8f3e01c23c8c79d00e1006e3c8801a8f1b1e3400d47898f12006a45fc8d50f1518a6359860f0c5121ae1e5819107061bf43a183850ce21bdc335878b119a22fc43585aea3bf1d0c8ef43818e8e0e021c4c74707110e0e3a38382870f1d1c1c347538e821d4a3acc7410eb116b63a285ac8b531d142d445ab8e8a16aa2d7c7450b5d187e306861e8c431834310530780ba4c1a982c05726094b1602b92c4a4bb016492e40c3821a030a8dec7492379498e02e92628c931b44324531b8d823bd292fc74d24bd48fe02e923ea4970914925522d808e48b2918c047246108b602d822c88630174218443580ba10d2217c05d085d10b602e842c8867017421951b980ba46e23bdc74b0ef546de3a591b6841f012410740c9808a0322062c04501890fee30a83fa828b011c0a240ef80ae03ba079c05701e518fe309863e82c701640b140f180ae03c2075c05701d503b602b80ec818f011406340cb808a032a31ec6130c7918ee309863a841b0124106421580920852108c0490421084e0248212881b012c20643938e9a0e4a1cac74d07290e5e3a6839687331d341cc51e38e82478a3b3c7490ecd4c2602b9308a5ff1d0497f4029809200a28c2c05b2309490e0259242a633040421d92e0a62f03ac0519315814a1a42989ce931ec2069c7ea53118e3a04cc985530f8d1209e413b871d261b14b42978038a6171a2434380ab1f414c2608484c726094c1e1fb842ea60b029407653038d4208041435301862249fa97fc7450e86343a97ec05d0b094bee30b868904220ab297cc46509de13028fcc5bf23f14bde861861b20e54bd62938556a5e74b4c0198129045a0d92014c077005208428c1cf4b231212e48c152f19e0a39e40d38ef0a5df40947f581b31e3145560128027033920663a088188bc3178445ed15511793d1e3a08f46a5db05b493552eb8e421a743aac7410ea91fd645387f4a597069c6d252b3a02a3ddc0d38ea68eaf1d043ab51d384ca474a7a3c7551e8e4b2a429c8a710a53aae75581a720314076023804500963dfc75781a72039206695988188fe7220445a87f28ff3232c3fc52d9a5b201c2974c68505594b9e023804b0aae163c2ed488b911622d442852e586220d72441c8a711054b8e02780d7079a03623d0c8b30f4201c2970c50513ef27dc03852bf80e24afc10152df910222d446052dd8ada15d40ed485f90be1f2e45b87caa5b70e6c43752d183024b42457c8bf115e1bfa4d5c4b90abe26aa3e0c8b90f814b663d5879ea5af202443a87baa5ab046c0a552d380b2016c1b248b1916a22c437f4861916621823d9c8b70f651eae45c87aaa5a3044404752cf80b2016c1b04939874e0e8c49c52cd8226023a4e4c9c9138e023a95fd21d0f3d16662cc926780e2499c43149f78f4222cc42b47e391661f8a4fac9f513ee023a90ac109011d06860c2808e833f0684016819e8b630e1441185b08ab70d941ae812902ee058a2a9c5530e0e156a906c3f907e215427a2c319062e12da411c823105e21ca434c5df241a21a242ec8b510b9232635b84f10ce64afc25e4899822a023a446c747031e485240dc82f10451dc617a82dc8d270bd4170439b914e22320accc4102b2311c35a839b180e1d0c33e86750d261dac3b892c70e5a1cc41e483cb187e308c5d68ae10456058416e83e506c51a4e0ac8c470736301c3a186931192232c45d881b18261ab43548f4516920e9c622481b91a2229c44c8159188e1ad4617839b180e1d0c3498467103631143558c3b169218341308672a597232440c876d8e861db437b838082b3056461752c9a42222ea943c6df05ce0b72166c3a914c105660ac8c070efe311416688bb1196) (ReplayFast.packedGroup 6 0x46c09d544586121c72a21c1f304210cce1998144867f09440199261067e0842a20c139001e02d2a1fc6310cb50d3e1aa834f0e3950f61ab871ca87704740d3813aa87313242bf842ca86f026c0625435814e06723efc21d0f4a1f7aa19c7cb029950c604980d7016e50be3d587b4a85b04e49f4814aa8570c5401c542981260362a13d4090f6d509604c810301d90d8638c870d06c11db643a881f11a21db2a11c78b2843476c1c05207a61a501c2c1815d240d507e12682109c8b39143a9541da4fa4f9aa0dc24f041d50663db87cf0295471602591c4802f4a5403887d11066053400b8412a82f026491054158e564a242ab54138e8a1d0c68654118dee0e02a07c0f92119503604b80d6a81703ec787513d888e110489e54098f9e0522415c73d0c7d194e3cf882b0ca5501e9868586a80b1c44a01c71b0b0d44ee226913aa80307ac10153ff8532083a9fecd95064637c29fdd29f23cf479c2ef53f987624fde3528758a7eb1d3418891eea7e709b41cb53f1810e07a29f7c10b01954fb608280f0a7d71b24114863ea7d31f043e653e78d921a429f2c09b03394f8e050819ca7c3040c0654f1183663c429efc31106bd06be0d78d06a7bb0edc8e153db84e645129ecc46709094f5694a88630b2d4f161158364a77b1a8c3ac53b18252058a164c25d0591332e395871c835f06bc66593d50b6e4ec46988c7907964f3c9de86f50dfa480c9e253cf90e621c440d88d3279d4f562da93d48ee71b0c3b953d58362174c1db87490eba4f529ebc6c90e7610ac31d53d586221cfc969839313fa4c3a9e9c45f0cbd4f4610087250c3d229646691d91149332e0d78ccaa79f0f2c94f876f0cd61bdc1c44ce9879a33a29e5c37327730c2492453a18746226a674c6c3253d332e2f287849563184c32c41bd876a4df20d7c1af03792a66189822c835f06bc63c81911996171c55893bd0dda1bf429093a115312ac643888c5156221c4462887310361bbc55c83a919d12ac63a987570d3a0ea45584ccb98f2064468e93bd0b5a1bb46654d1d90e2231455c8d1d07524baa674c3870cce1d62665c6fd08d24e845474c21878e0994439881b11492f1613482ae8fbb09a417047db84d21a421b3c191070d06be0d781bd8efe34ba0ddc3e706bd06be39c8311279a4f2c45d9291118220343bc874f03620d9c1ce83e107660ed41ed83df06be0d740d781bb037a063455c41bd8b5614845bb8c21069633a410090128377051c45d92910fba230c3fa81b1031204a40ce85ab0b5a028429086710c562ddc5e78c21037a06ec15f930319d106be188873906be051c1ae81b10e9e1d2c9e688c1101a22ec9488367076a0ecc1ce92d30b8e149c2bf815f035e3ccc344868f04ee09e4139871d0a920fec01c808100fe4d5c11641af918a1f6c45d92910fba230c3fa81b1031206742d680a10ce211a43158a8f16da2f1460c81af037a06ec15f93b90642420a1b3c3110e721d2c1ca839303121a2413682790b5616b40ce851f0dfa148423481290e3a0d7c39583671996171c54c8b7719d24f3c6104ccb951e2db46658c19279f2e5c1008326a79b1c8468e53cb8eae1d4c1ce839304da2e329dac6a327692e3634e86a51719304660884ef18314f261c6871ca78f1c8c99353a18752063c90b838727421d5a9b7c6c926dd19b633685a8a78b16b43388467071231329e1c09900714f06367877aa77f1a943a953bda76216aa5f5c6c317d54d36391934ca777485c43553b98d4a0ec414353b78d464cc28e4c7232392438a9dac6a516c14ece1ef82e09a3f1a7468f53b18322063453653af92e61dba9d6c6710b59471e36291c6a75709e41cb53a98c8218f2644c46908ce32229d3c27326d94e961d793a38e461d5a164c0d30d8a0b229d0c8bb0ce24a442d6539f81a61b1497c539d8d1e0aba9cdc46901a61b142604c43a736310c1d08c7aa7370ebc1d48c04a73311b42e85397810a02240f44b97a72e0ebc1d58b96a72f310c1d88b46a72b11342065393881a154a9c8c5270aa94e3e7a485aca71b10242a8538b884e00e29c4c0830a394e1e1858344a70b0a8c348538384c24e061818386a6ff1b4434848a78796229a9bec26d072527de185871c8a0727dc281537b8d3a1c843a95379814603ca9bbc26d26d94dd613b827925114dce04e9220a6e30824155536f885613829b6c3b324bd4dae8e485a90cca19a425a8752a6d346fc2d486690ed54d9e320840f0c754d962b28754a6c71b2c31d536183e608329afc6af0d214d761f8842ca6b71d549648382a6b31b1c39a845108be18ea9abc6c70e6a18fc31d824b0cbd4d562938550a6a723143a95351825249729a7c60b0b514d361d78754a6970ffc4168070a69322d427248af915e23329a3c27305c94d1605080eaa687095c32e53418ac62174436533f90121e7a99ec17d02894cee1398392a6734cc42d65337814203ca99ad26102894cce3cf880905e14cc67a48754a65f0534996c7cb0f214cae05080eca653142423684e0a64f1a8c3a953259e921d5a32bc4ef0cad4c7e132931ea6471a8c96a93219e921d4a98fc3a90eaa4b241c2531d821203c298cc85310dd4c5e08981e8a5e715b42d352d58a424b4623385a88eb71d0413283a90eb54b0e11f926aa52f093410a529388d216a2912c2fd05f6023a8fcc4670b59)))) (q (q (ReplayFast.packedGroup 6 0x559e08080f91ad9490e22b958a86e31854355870507821d9c1b8958b011a55dc92186890e32185c2a5834504220ac4ab3958cab1f1aac38283c129c556361f48dc2ab1716dc2065585868a0842ab3c71907821aac38287672aee0dc492182990a960d0c6bf83e92b09490e34487190c2e1c1415782ab0942152c9218345011a08421b8d5770d561c141e0870d0cfe1c5c34487190c26185c1b883e9055e0aac08594d50aae03140bd802d013205143ee820b29b9558e38c870d06b90dc61e095770c261aac38286551bba372c6e18dd32ace01241218443008605c438687170e32185ca6a85572ac6082c1b88dbf2b130bd4a6e43718d120b9c157957b063605041b88fa1102a02646af804f01f24a52ac3c1cd033d561630986552b073774317c6130c5d35feac18d85063a35faac1c31f0642378aab3cdc51b861c643828dbb06860c74ab355818bf651baabfc49b01894afe0f592bea8831f04a20557d9b8a34fc6bd8dcf1b9606b423e8a7eaaf7009403980c4aaf30ce4ab055778d561a241e083e5055655d61b99560aae70264077485790ae1402177c6db05dd55c6ab88e1b046637faab8c241046e37ca473c45111cd55be43a881f070d55b615e8d74aad7398436d8e14aad306fc1af485f8296217c2ca462f8c5e30faab3c61b187554760b9951caacb1ecc06a55638c2e0d2c10880892a3a0d82ab0c6172a59202e908880aaabf129caaec02d0189556e265842eaab3186c6e55557906e1f426cdc05500a2366aaaac02d0289554e38687170c2618542c48587099210baaa8c0df09cd553e30b8251042155360c788eb8a4216aa473c6130c2a15b421842ef857a0bba472c8e711d6023a471c8e311ca023aaa5c4932a931154206554782ea0d7a967c70d0e324b3aa93c0472a4d5516386871906bd550e6f88d950642389aaa0c6132a7f2acc55c8643156d54f62e685cb2a77116ca9cd4710a3520b6038882d080554de3098a5f14ba190c52d553588aa043c24b851caa67184c03c80770cb154c60e2835ea8df043ca37533fa67e0bb2a97c34b05b954b61278210aa57370c6dd83211af554a672d8e6b0abe3682465c4b91195549e091809b1f41549623485acaa47045428d55218d9a17348db551988a65462933d2670b2921961b788650b2d1e7e3cf8817245d547e33a867d05c1218e41f8862aa3b04840a2551b8766470aa8cc24b2579545e41b8862a87b4974a1e551583de0832a89c10d24415446188873d06bd543e108834b04a218f2815c31704ee0e4a7c7d02b1d76069c7c7550d8d5a0ac2a85c17f2461542676d90fd050244d2a83c10b095954160829344aa07016402b81dcaa03149c9fa54ff8c261cec66554fd8aae12842aa4ccb8a4e332aa7dc73126d714849b553b7a76e4b52a7cd3650ed553de29094f0a9eb20b400d46278c1e189aa79cf490b5d53c63a994ef9e924a4a940c6cd0b9a4a02a76c4f50d2e1d4c46287990bbd53ae438869726a553a636691b6a9cf230c43386dca9cb10ac39d8582a9c716dc3b354e181360e5a91bc613246d47a63a691e8a9bf09b41da91e0a9bb08b41ae458b8b92162aa6dc30929b31cfc1af54d781fa0bb405a87ab100553562db91bca9a71e2c3358380a9a322543f854cf88224c6c468885309795336293889ca9974a4c43894c9918a1d62a63c74b0e725112425c84b1151531635a869909f61b72a61c2610701530632082e70dbd52fe39e871ca97b1ce41ae54bb85560ac417e80c4a4e7142493954b988120feaa5bc711068552d634b87589767043c9104b358fee22aa524cb350d2e29245228ba717652ed615982af041209bc01c4ba787521d62524cb350d2e1ad48a887530e422ed40c78a48966b1a5c59a87530e421c8c5d354b38c86187259ac6970eb21a5c35a839d29660ec41858395037a06248a88b34a9670e7418586970d6a29141ca818922a152c634b8752a95f1c8c1d18754a95b38743b554ab8d2e1c8c3a954a99c3a1b72a53c5130a3a04242754153806600b40a99406a94b0b0c10c54a38642080a9f3c431085a491c9f354a1825a04ac38e549f8132040c91080c5284a03aca4ec46d0da2518aa4dc8330f7952660b981450e56497492c871c905f03ec05b87ad105e12e42095497844e525636582dca91352243c85493823604f2258c6750d0612aa254c4b10cf612a2a48c4a509221a42a47c13906d2205c3e347c988720fbc09d87c907fd5236312821aa917189410e54898f961e940a4821903620ad40755487807a03fc3c854858c6215cc21854838cfa1a3c256548188be1972a3fc06f00d612e40dc8413029e51f641987d489d30fbc1ff44e389c613a2a3dc05500a2401aa3cc6c70ef50bbe3cf880905dd1ec61ff882d0f6151de32e94758112169aa39c1150a3951c604185a6a8df126c28e546d821e146aa35c48d0a3951a60a480150431519e380870f0aa9519633a86830959518e35687da8f9320b43e454618306169aa2fc08d010a146a722c6971c89517621f87a0840b1cfc0b0820524fd516e39e86cb045618f2a2cc67b0d1e0aaaa2bc6ab093b1ca43b3448d891a1274348436384760104028816925290d6e1b1871106b551560b7811b0abe0532a29c5330a861c72a28c6010a39513e097809b071a068aa26c6010b4d512e097871ca8931b2439e863ca88f) (q (ReplayFast.packedGroup 6 0x11e4b14412d9f3e00fc035802d004e380c70283551fea04a481a8633210a05d409691c5034e3b1489995cb0216574c062849b2c2e114c7968479225e44ac896962981f6578a8e2cf9f06aa3fd4096943f210a05d4319806b023200b4013801f238a564489580f5011e48a422e912d225e1f2407f84792c1104b67018e0502de05b4898911f025a589e2bb961ea87f00d402a8053225a44440af84530c6a10c28e2c3551fea42140ba86331f3e01ac08c80271c063814a1f91c5225a03d402a9590abdb57b4762561b9e5a586c89a46339c063814319962686ab380c70283552c4f50fc89656238306044caf4560783064212ae4c0832b96044c762847d225d50560168027003e00cca0a543f88a600b4013801f00664a24108830f0e5650fc38e547f81fe44ba037c167007e00cc1f7806f019f157c028806b023200b43df87c524321f2c94a84132b8a03d425980cf107f06c4b074633887a10e4898863322550d5601982111f3e0d5441f9130a8fb0534a3e8416907f0c3c22f8e050e560d14b0f94ff0cb518ce22f80331c063814108830f28a61cf432d435582ce046401994550f9a1f04108831b027901be0379492867f059c028806b005a117422c912f2256521cae48ec480df0c6c108406b86aa3fd4b03911f048644dc19f8453225a117c898855f08b244ac1f7845d225e021c037806b023200b40a691290fa251fc41f8f2d082612cc07691350392421219fd607223e090c89b823b21c208d4888822f1c063814b11833f0c66196aaabc3ef28aa555c20056258306572ab11d6072c460c3c92456238066581c88f823b21c208bc10854bf806608b418a94beac430c5438e5517aa2e1652b03d60721c208c411e9111226e5464896960721c208c48888353047a44dc18a83551fea01bc035822f023200b4013801f0066380c702962108be587c2ae930d029a1c743e88543107e44ac1f784170c46196ab10d12d2c0e4384118911106a608f489b831506aa3fd4037806b023200b4013801f0066380c70291310abe05343e687d10faa1f9c41f885b2512165438e962122561524899562180de08bc1f78413082e0ffc31184ef0cb61174897560786aa3fd40358119006a581c39e83530e7e444411b91372c3e44c4b10912d0abe05343e687c12c460c6c19c813d1f3d588e1178033042158862298430ac3f061422f95efabde169ab03c22f0066380c702852b2c0d58761f39084ac37136c0765617834e3b14085961389420312b06d6171d890d561178e031c0a583488f835106aa584ab06d60d046a08ec888834b21c15866013801f08aa4b32b0bc4792c2b042c062560d824258340959248ac1b58341178e031c0a0d4439e9613a22204b411890e0ac23042c910560dac1a44dc11b824322220d4488f560d863604847cf806f00d608bc08c802d2c1a196ab07c0ed1e595836043845308ba1164896912f225604f43e2883709d2582e23c847d2c130314762412d825a00ccb03c32b0421581607f847d016d580e39b85c72b1958061f3911eabff10ec20955fd88fa57ee899853d225557e640b87d2abef06fc9d855f581ee035aaf9d4a102c557c6228842cabdf17ac89a55eda93e3cb249bc0990206031249ac937126a023aaf5c45b0c06169aa2ec05528b957a600f8027011d0cee00e8025011d0cae19d832b0e39576e0e695daa8831eaca2055e7a94256daaf2c3f30819578e02a83ef269557861958210abbf1b2431e55dd8262068a04fc09d013e1a42aedc5712ba154561229514abb312e406b55d783665032ac8c03f2b21575601f816f088e5642ae9c1c5293d10561f78625082957460bc93b0ab9f040c91055cd8a4e1632ae5c0450216023a263c4c709a21a42a28c45b28a120f621c83ef08260ffc3f3883cab1b1b343bd545789c611b427094650da256321e1c3c328ad0b5626a84dd0d210b3e16782d50d21572621b8087106213a423c80c4ab8f07349d855c58abe052aae1c11d064204e2ae0c281017156fe01b842704594af6044808b257956f62298635260d56ee22c865eab73179c0f455b782f215c40b155b580a649a2ad9c81706d156c63f7821cab5f15ec0968162a60b135c98255ad806203baad5c4db085956a626d932a800b20fc94a80050825569e05182cf01dd569622684db26b9568e168822d005e03baad0c04308864a52acfc09701a9567634486171bc20314042810d04220aaa70fc0a11f413786344959c9aff35fc6f08e1f0646360aacec2b1283e0abaacdc6db1b9d566638b870507fa155aacbc16702360522acac643194d564e1919400ab234a543e2813aab1f040cac6c09901d556161c981a2aafb012402282b0aaef1a2438c86170e0a0abc15595272b09490e04a80b4a3f7184c32a43718c2647ec92192792aee1aac38283c106e21d9c92186890e3215041a2941f056204341f48ddd0b6e5632a0fc617283d490e355870507821d9c1b885f723f6150438c9577068a1a2430b82af0556553c10880850112169ca6a9437248607b40f452438e321c141a28dc31b8a37746d28d7b03520c7ca9b51fb8c2a1aac38283c10ece0dc492195770d121c6430b808d2b1e55f415591fb042155f622d845f011a021c30b83e91bba56349ff85412af956366e28dc30d121c6438282b1068636eca1b8541063a36946bd81a92a6d) (ReplayFast.packedGroup 6 0x20fc89a406f803205ec0908ff5004e007c2b981132c3244c4047912b02d610dc22e844f226e44b42af83ef019e20c403740cf803204847fa8119286501be00c80330802186c8708141042100660358119005a009c00f8f9f007e006489b84e9019e44c4225806f025240d4159908502ea04ec89781132c32023c895844f225a0154af1959108f2069cb04413ba10a0acc0378129206a006489b80cf2262112c2748f9f007e01ac08c802d0066380c702813b06aa069c0438ec522665854ae9961308f23cb4895804f252a1e743e287e7227a04f209dc06f210a05d41598019226e033c898844b09d23e7c0358119005a009c00f9591027601540278007001a1f148968f2d0f5e20dc082808f089a44acb02960d07fd0ace07a806f004e007c159808f02ea4212159c06f0566022c03780f5226a42142f89245838e07a2159ce031c0a44bc07f80fb210a3b14ae98f2c80df006489b80cf2262112c2748f9f00d6046401a8ff500a201bcac882b30aba157c89a912d0b2f4914227912f01fe03ec8428ec51e5a136c0e49424856704eca1987be80df3fd40288019226e033c898844b09d23e7c01f806b0232165c896855f210a01bc89582b301ea4cba037c0cf2262006489b844b1f3e01bc870861b2aad0ace96c912f08aa0acc89952d9805a4b649f8cec52c2644ca96cc019226e033c8988051089613a403581192866521a2cbcff5005a165c043844f089a44bc895960b226a4b6441f9084a5b3033c8988f9f00a2006489b844b09d200fc0358033252a1e743e287e7292644f6201831b0c360844870485b836207a241fce031c0a03fc07d8ec51e5a0724a4f45978b2e42123eac73f280d165e41f855d1fea006489b80cf2262112c2748119227a052c3ea885b0b2d44f67fa8f9f1c0638140d8913d206a069c0d995eca27b06c47fa812f033e4cec89481b92a0a3cb241fcff5006a4b6441f91352b5644f479652d9806a014400c9137019e44c422584e91f3e00fc03587d1252a44d4922c42d099256ac89780fb1e5920fe7fa84e9107d033e0679084a38b043cabf421f8c4a087a41fc1190291033e2748019226e3e7c01f806b004e007c0c18573225e11240678ff500a218c489691350bda196c41f95cb011e3b1407a8105290e3cb43d984b90126035c89ec1b9225120fe0c193f08cb706c40e181c9206a3cb407d8097097251743db80d68c6344d422881830ada17b42d340cf8306033c89684510aea169c2f69134819f006489b8573225e11240c184e91f3e01ac08c8027003e0154067912b08ae0d5404780f52b21033e02a8129206a112401f806b019e3b140d3809501fe4b64b0240cf825240d40c1803f00d600b47018e050216033c89985f903d2574c0d88f2d01f651743db940c8ae7116cb1144e99f3e05b4b0e911e819f12cc25c91351e5a074407640199f3e009c318801902de033a00cc631004e0064067d131067e421200cc631019e3e7c035811902761efc3e287a5106e15cc23c883f2256110c27483ff225a006422995190cb64444311821c8ae73e7c06785730c625574035811901ea043caea912e907f1284899482f892e1032318cf9f019e15cc7628631105e44c40b7865f00d6046421b845d28fe5642417c57300d60464013801f08be150c895882f1fea059cb03808f2bde03d4ac88439225a15b489a482f88be15cc0358119004e007c0bc808f01ea20bcac88439225a15d4af7482f825240d404a801f08be009c0bc808f00da05b4842911f2c465724082961f225e3cb42ae8575225a0fbc41746319f3e380c702863102ce05bc0b68ff52262447cb1394a08c633b140678f9f0232009c00f8035027618c407a80ff01ee42148978f2d08ba588c047913102ea471489684cb107e44f28e2cff50f7e1f2ca2a513d805a009c00f8035099610b407681c902a518c606781191f3e15cc035802d004e007c01980351c063814ac88437227a10f489692892c42380c70287110c6210c42bc9134a27b3e7c0678573023201acac891312bf610dc220912f2c46421241fc631085d15ce028943f1fe90cfe22f9624819f033c842412da52a1f440a440cf9f3e0cfc1aa8ff502ce04b4870803f00d6380c702883f206a04c4097913d1d8a44cc06795e901ea044c89791c5226217e42d3853f2bfa14f438e912b0ae61104af1912ca38b044c89780f502ce014401f806b0232111c94a87c5027a0c84b0040cf9f3e04b419f83551fea44f4762913302ce0144870803f00d604640418183030244c488f8321027a1f143f291c50406500400c9111019e546489640cf887a033a8e2c06b01624a54ad08447225644bc159c4930bfa1472154c2a90cfa0aca89ec16721c201ac08c802d004e572c085922103060604456827d2262447c190813d0f7e1f143e587e528024444922863528aa44b241fc3551fea059c035802d004e069c76291332b96042c91080c50936585c0c1818104fa11e4897912b223e44f419094930f8a1f9441b820300320ffa1aac027025240d40d390851d8a05d4ae5433f810e10dc229845d08be1164896912f226244ac0b7833f1fea0d54842433f88be44c40b784592256114c89683ef08ba44bc21b8087023200b42af833f24321f2caff8633ab8a12cc25c883e86ab00fc035802d1c0638140949035034e3b14ae980c51e5a))) (q (ReplayFast.packedGroup 6 0x46a629391a8a27b110c89e560d847656caaf1c4392bc555de33b9576a91f05b4a47530f8e9a4c3a464c699119118462338610916f1d1c45b5471889651c20a5c237029552fe8c294beab3b19dcace415380fa054aa4cc1212931533e36094cea903095ca40547788be51da97dc67725f505360b5814c827f05b409f51a580b24692ae1c16d2b85033e07d80ceab8303f4ae04415888a1052ae2c16b2b8956e60e195b8ab2708c4ac955a3820e568aa18c0f72861523611b948ca94708eca5142538e6a094a98ec4cf263952ce22994b28e530ee439455eb830657aa2cbc4710b2d50560a09414abc3093caf055bb84a256eaa00c2312801378633b8de0ab53073cad446278d7a189aa42c45f290950e62279438a7d71cf49f5542981ee50a29ffc24d27fd503e07d940ea8170404a0553b58d2e4ed25c6c6971719224e0b38892ac1703e41789565aaca2002abfc1032afd573e04c95ceab4f041cad35573820655cab04c73528f1535635494d4a6bb11349ae5263889a498a925c0492495581e36880e905c94976187925cac03063c2d655ff84d20b72afec823070d57ee1b5878a84a7172ca3c41a184a60682af7c45d2bdb095432f55d9888e04043c855d3821e032aae4c53b0a9e1c720a6c55f023e0532abfc099284a1b44075532b8396218c368934490c7072c995435590c6165200bc0550abe001600b800500060d5298ec1d126395576028816b0f414c5608380ef2b4e4c52aabc5c90b09545e13a82d9262952ce31a842ea94b0424267948b839e4caaa3fc6d109c951c6121945582e21e82a25c043106a1e8400683fea88f0434319543f820e4d1242ac8550a0150ce342868f09d504fe190813ea84f043c24d9436a7e34d5c32a53958cea1a14155402b8056103296cc0a9014e1a42966c1130a3949761868038a437133c0848514a433144c2db8784a353519c2a993950b1146960ba92cca27b545c1ff49f78e9a27da23fc46508fd38f671e86e2a263113c217512f8f661f2c06b800f02910b8e043947085b70b8c34282daa25b183c35988948e53497c39491118cfa1d9a7fac26905ea547c1574f2d91aa4a7a702c6cf04e60fa417044038806129a701c73f0b1120fe46188830c4120c634a94b28fcf0dcc92d47af8e120d7a32dc10b0c67026c91046318d2e52ba2cbc0bf0ae709bc05544e99eb646a425c91a488071ab491084a886db059ca2342b3a4ba56bc38e406b8afe058a00cd13500d63fd400c90852266071c2f39396843f0c84611406d86420db2035c01901120234036855d00d605ac10f406b80da0064046855d011201ac10fd5ef2261087618a813282a310b4aef843080df04c4a25406b80da15740288019011a01ac08c80350abe44b489a842d0b2e1324897844700de40d40918f9f007e4a543e881490032022404281b109d24212093c093024d01be03691350abe44b401a8019011a157421695ab1e5a12cc2cb81190366509ca06406da10a01b4037911e80db01b4898816b023205343e9881700da44c40b5806b06dd01b6842806d0c060064044808503d244d4af585c928bd052e161821e824f03dc05b406fa43600641249111049e43840f58257226e01b4046806b006a01bc3e987ef043a522ca528623225a556c796406f823205340a88167036a3e7c091903480db44bc037816b2262059c7cf8169223e42140368127024640d408c8151036a486a093c01904ae44dc12790e1010a00b43e687e70a8a44ac30d960b080501be0288019010a01ac08c802d006a15cc7cf8123024a049c81a806f0c660acc318814b0fa21f2c09d948727e244aa318c019010a00b40d881b32c1d0ace31980350ae63e7c092812700de048c81a8051003202140358119005a380c70284b30c6244ac159814b0fa21f2c3dc9295000a521caeb8041225a3b1491080c51e5a438426e84d509460a4e1498690856712cc091903500a20064042806b023200b4159912d000a0d52318c63300a201ac08c813b06a915ce01f8051003201ac08c86310c6615cc94a87cd08921f0489b825104ae196a319c0fb1e5a03fc76290850c66072489a465ba23e4384190813c8c67380c702949e8c631f442b9c119029913a6adc913286ab1f440a6413b8086110494a401980324212096c451011d033e04b95d880df10dc224843b226e44b47018e050882111c895813b2261006600c8127024a009c01a8e031c0a05ec037912f019e57a4ae58ec5025a11242208447087644dc8959131225a04ee2a194850e3904b6091903502423fd40828f2d0366025401e80f500a201ac096912d2bb21edc89987a102d61504898412d824640d40908ff5036600f4028806b023200d4318913102d61e443d987cb281a052c259855d0859033e067913108a244b422b912b0086117c89b808700de44bc00c817b02423fd41f3911f02d218140f4806b0cb644d2067c437010e01bc897801902423fd40288123206a01ac08c802d006a05ac067912d089a44ac02182b30276157489a8597025904ee02181211fea05ac028806b0232052c3e8813b25290ace0d881b32c35033e00c806f225e0acc89581211fea157c0b58437010e0144035802d019e521c762840b01890ace0908ff50abe05ac21b8087023200b41f782b324321f2c31984128567010c0908ff502d6014403587910277) (q (ReplayFast.packedGroup 6 0x58ea0a9c07502a55cae2dd972a8c5b1cbc31656ad8d125ab29e8c6a127a157860f995e0a913014ca4455b5808256d2bb0c2f52e61212e425975caebf021432f575d88ce120abadc6ab2379543e0f9950eaeb35b3c08381daad7b0e841d28b4c91631cd4b5e466f90da21cc458881b0cde0e1aba9c08b2ea55d5e354849caeab03a4909449d877e1272ba9c0830a2d5d4643c85daae9f1adc27a86dcae9b1acc36e437986f2493aa16c11b28595d2e132838090f71a6443d57258e765c92ba4d2df0ea55d1e1f8840cae8b1f0c1b644bb89ea12eaba1c4f50dc55d0627d86990dc52d9634c8b64ae7f06141f5485f82d6217a27cc4f90979050e39585510aaa102c0a1569f8d465a7ab9ec683095d5cee3a382610d3621d2b9cc4fb0bbd303627d8c0c8fb71d243ed573788ae15620a1c143011d58fe134963eae6b0ff42ac5733ae662d1c1d08a36ae670e7c1d28a5eae6309a4155572f81d20bd48edc6d10fb916c643591db0b615cb60f19636ae57149c2cd94e4ae531be42d75727831e5962b92c42b0b1930663608c18851b0a3414d869085930ba416457238d1a0b820abc08302ad5c861d5971f84ba0ba4b3347db8da21f6a587c18f161d5c6e33a971a8d271b3c349571d839e4f8ab8dd465095e115428d571981060bfab8bc42507f55c5602c805703a55c4e0258045095d055e0ab81df2d9d5c46019819aae1f1724074970ea6cf119436e9367097919b646088bb11624a44336570f8da24f5c21592132866138c23682e108ba51cab86c74704c259962329664ae171b0cb84c87d06d70dac77a57078d6a3bd296cd2d9034559ae1d282610d3659aa981c57106bd1fce34a82e927a21fcc98156a78e7a5a9ab82c09b2c29508e986858890170c0c1308201070e202c194484187921b0c13294228a032104280570381d21b44b80d2a52dff1a3c17056fd86120dcc1ae56fb84ea0b92b7cc6c508ca2252b4ec4692d395bde07481daadeb1a1415756f3844a0d72b78c2f50559534e45d91bf2422534ab77c6c10ed518b635d862caddb4744815822cadd71ce41d987e726da470cb1c8129039a50d2b74c3032dcf09941c3479f847e1e7ab72c2690d9e0bd417082dd284a0884112821105515b8e13482f52c815b8634a8874a2530f1c89455a3848e568ab6fc3c72c1d5b7608280ecadb7091c17f4c178e0a492c1a14c0f982e303aa15c1f30e3930ce189942a982f30cc2788c16ac5b1cdc38e432f865e1c720b9c1732c595b6606496332daf09e479956d5a28a1c443bd56d383224f3c2d556d1848a08b2b67c1db03ae028407756cd88d2471ab65c09301ee02e2b64c74b0d9e4abab63c38f0d215b1623684aaad87172c8db56c18b9a5632b44d2d92d115afe0d68e98ad7b1b1c31d47db8d560dc43ed56bb8e6e1b3c2e5877aad73041445a56b78c824f5ab5ac1610b96076ab59c60f0d7a11a443a56b182be14bc09956af8e7a0d72b56c70d06223ccc0cc92d3032e3e82987c73f261d5aaeae784e4ad53027c064566bacd60e1ab29c5c32ca55a9e364863aad4b06440c58aa8ad471b6c8c94193823a064ab50c1a71d69594e2849652ad3f119443a569d8d8a21d2b4dc05b00ba18fab4cc68f05591fb610c87ed0fa15a5e046822cad2b07bc116528f86224a3ab41c60f2d0511fe278847ead27183c35e8874ad2316fc942568f8136068ab46d45b2c6246eab45cb350dc55a2603781a2ad0f022c044865e904b20943e95685831e2c62b41c73311610b1679a8867058a1b7c9d4c21727515a0636387350c7959fe12d8874acfb1704ac6567b8cf61a3c158565d88da5972b3cc049008a0aa2b3bd6090ca959d636791b6ace7062c0c88aa6ace31424b37c46d095959b603781a4acd71bec43a5669ab9e0762b33c0b30d4e0a22b32c6a710e9598e0d690aa87e70fcc23b56618352405ab2fc4690b5d21ee35b887aacbb1424273528fa51e4512b2dc48f09461a42b2cc4670b5d595e04f80c4acab1eccaec54bba976026c158487f8776146237fc6ff10fd594e23692a4aca30434065564f8cea1a0c2535111a2220e62b26c6b90dbd0b2e01882caac9701c44228500ac9301742148038ac8f092411652838d9e4a0a93ad2750b5d59160878632a6931a14344868f2691590e0bc8162ac8308aca4a53c58e7a4f12b1fc2af126e1f72b1ec05900ae076a962c2dd258a0b92b1dc3172c3a4512b1cd1e10d0a46dab1bc5c301d20762952c6d1254919ce233867310ea206c437888ca69f3bd4290934f119958d643885acac67026c064563184ae114c32f54b78e0252da9b8c26b26e158be0bb8162a9831b2c16e94c10c7958b60908162ac571a74390861ea71f119c9c7937aac530634871556f8e8e55bab13c2570cbd4a1e12e9302a3ab1a7c306820104ba0eac44a87f123a919a6365945b0456190494345b183224a7c3b7866b0cd21bd42d85623a376516cb10c4530859587e8f1856519d15876017803303394ce6233933887131d0c3618265079221d440f886f07121bf42d754d185d20974a688288ac3702cc1d58ebaa9c3032404e94e0ac330eb412e82e923c6585e98196138fee231a9b2d3650f15583ea5792c92741530e181839f298521960b88864a8d7043ca35541d8c265072002c0510009481e2e492069c931c6c7244017887a005a90cc5fb2431) (ReplayFast.packedGroup 6 0x580c66949e18a42597a40ec6990d720ba4b4596669017113c21847878e621e2a326c2e705b504de09b8d0086fb1ccc3c343018d8e08a441541379a2a4824637837d1a2e0c041e08b8904c20e74556818f077e30d41818387103a203440f87f5110627944f0869b1a221c9410093d110160c9cbdc82430c9a04dc935430186fa345ca6a8ca1155a119c9048c6f031e0c0258dc18f2701279e174887a93c71834b70486b8b8e59d240cc18f2add1d6e40c83868cc71be437586f30df6198a180d63506010df61be886b155a34449048c6f0c1a1a74390952113c63324673875b2d762f8a435caad241231bc1d4830110e22c6c688869d0e421d5445d921110d65f6468c49e3860221c4beb448784ca5eb2240c4870cca120237bcf470dee1bbca1046f78f161ba47a3437d8e9e1e12180d20918de0c0468b97a91a2a0c0468b869729910c066808aad241231bc37b8c3507421dfc68c837d07962c6c1e48be31a2a1ad418088d3115220844f389e3031e3bd41c38ce704b6199c10286691992344c39796ee8def1dfc68c920918de0df41e58b1b1a2a1ad446983092f310df63bf8d1911a659fa180d20918de0c041be86f71a325fa49048c6f2f520c06bf686ef118a0c043aa8d1686030c043bf8d1886035fac9048c6f060630d41808d1511a60f2c35a8b1b2f335e6477a8ce6afdb345434a8d10afd71bdc68c88c51a2a1bbcbf397e98efe345abf3c6970ea91bde37b8d1511a61e3abf2c3a70d4a098441088c5031e1d543778386a5031bbc3aa477184d21dc2904d2812412470abf1c251041d5f7e18b827722894826a6f8b8924125f7c5f183df07c234541749086afbf4a0496057dd813e030ab85c3110e560dcc1d98342a5034a0468054ffaa3a0d7a940d70b1a320624a6f8b890e9a1dfc68b8aad2fbe0e341d98c352fba478c46188bb25224a04380870f2fc54a063bf8d1729be2e2435287452fb22c6ca7f92810b5e11a466457e38e721c72befc77f1a2e5bacbef57e18e4e5402befcd1120564824a6f8b89186a084c1d6820121ed5f7661a920929be2e2430b82131a2208046f2570ba41259fc466860b0312438c2d68d1708ce3284b66c3b729a959fe8ef929f0ede4b1c66486c30e62344c5f191f319cd1e1e35e8786a413482461a830b1a024e9c5f1979b03124db439589e713c65bac9878d192e16339a904d67f16365b3468c8aad2412345ca6f8b891a02478c45d92912c515b36b3f92091a2e537c5c48aad23c62c6c45d92912fb23402b3fcd0129be2e249048d170d4a1d048f188c311764a44b3f8d192a4253fc9498cc8acff537c5c491e311764a4446186a50e825b3466486c108d254942d481890df259fc79956cda9be2e248f188c307361c8cb6694fb19cd5b360b0873f2602149c2e4858d042e5c94207862d1a2553fe2908ce70df25aecb018be32d9a3322904c3b70efe34643a1920917c61b0c1e68b1b29fe30d4a6a94df2fb953fe188877f1a325e64a7f57dd9a0232842338b89155a475468857db8d464d323b8c6cf0ee15f660c685ad0b5611a42908cc92c06339abebd76d2a423322bd9c09b007153fe6738d010e9a0c2ca7f85212fae21c446993a72f662f8abebc3b929aa4b4465054ff8e5e1cc468994ff19cd5f56316888b09855f4e0eb80a103b55f463958049008e0d1aaa8c50b2aa118f6925863f2f4218f2be7c3092f315f3639591b70cfe531a9d4c6b90d2e1d4c4618f3505d20bac9d48e44a8033c5c0dc8fe88fbf07ac3ef9400af97014c95f436783220d9cbe4c6fd0b555f1eb3d84aa8eb71b14234875aa38f18348e357c5810a03aabe1c1f104f55f061d9819eaf7f0ecc1cc57bd8d1e129abddc5df117a4deabdcc28b01fa0a1abdbc5df2f6b040407f8288ab670524ad987d2a6d34a449b451c78d42471abd9c6c30ed55ec60c790e2af5f1cc454d57ad878e0e12bd5c3c9253d5ea61d48aaca7d710acb92936f27d6057c93e5411a53e1dbc3359410a6cb0994b4e476d8e861b04232876ca6b70ea40c593650dee4d6abcec643164918a6bce8628af4f1ad494f57a58c86189aba6c6432e995e8e34e94f0a7171b2411484e709c203949c548b7a522484445b57a188a6094432f579f84e65902bcec2bb1c891096212858caf370ecc1ca579986e607b2afdd5fb10f92b6e56d82e9159d5e5e35b86b917955e563218d20af271b34270579188a210c2bc7c4cd0d214c8635186f50dd24c84968535392e6438c9d7929f10e21ba43309352af1b04a4bc5c0a103495e2635380b30c215c0627a86970bb622f43a9415582aa0ddc1af488181d24a94909850d0861107e23486c1269d08160b0873f0b921b44074920b03b65c04102822504425e24a03858b0b0e029c20f871b05c222041af57898306023c228845b09c508162e4820524fe581c212827518655c0607486d102260444b8054cd8b365332bc3c53d09615e161ce94d4af0700bc01981a2a57f08c495f54698f9e1faca34578181260352bbfc29d288d5df614b9514aef7115c0258057020e0682bbcc3bb2eb55dde23386a70166120c22093d8aeeb05ec9185773805a5dc60418144aedf0434254537f84e64dfabb6c52125254b7eb1592df26f55dae0c791f8aed3063ca9257678aa614a4206576582365642bb1c46710e916c61e585b0982f1c6460b563b84ee))))) (q (q (q (ReplayFast.packedGroup 6 0x2864641952725b7392c1bf8db8a5770c84a474cd183a256da61ecc3d0e9e198c3098655254a1e1473692a50bee39d261ec74f0c26163c96d92bb187a19543c28ac10c2a3344043840d0b6639d2668ccd1263e3652668c7170e0a04d466885b30aa933469768db9286e356c0d68cd0a5db06a4668ce3907b2377261eccd125760ff42c792db0e9e198c38b86130c2e185438286550f0a4c7c2aa8c3d0b664bb4108531f8a9639d261ec6972a8630f43909301ae921872668d2bb0b1e1d3c38b87190c2e1854382878519a20d1c1a28555077a16cc10792ed811a1032668d2bb0a964b6c30986551ce91ace35986b719a14aee96d874f25761e1296dd2a50cc54aee30986550b1e1c5c38285510bca39da95ac103011d4a9e1259184a54b184c69186431a554a7e386871905a20d72940c12126150a5e30b829724f70934107526b8cfe1a24aa281c505c14856ab58e74a4133774acd8dbe86c3492c1b052038e2e1c148f7c4570aa9387e0948e1ea3bf041417051c79aea392c1618dfea34f55b46ff50fb863e0c8487d512188b6146a3f9c25d0fe5345e41387cf2b2e3fba4d9c79706224aec4d983db072926ce47296ad2602345c114873f06224b4c98693f502c24aec0cb89b32c9200e42a183fb0d1e0f6c8f04d318b12103c4ec4d1d88b6485268bd2bb260209241ed96ec93e71a5c44449d9a58e448431649b5a0e6423c1408eb493671cfc1149649284525e601b8229085d239647291d107b64aea472c96329be252cbe792bb260209248c2807d00f602044bc88e52fc225de48183ab12ed23961d683b111c925e698092bb13b226cc0108249045a094c50b97cf12f2478c46188830d4a277412e807d00f602044fa8f47040258acb5b89b493b34aec9808249230a5f824d9d2bb00424c04124822d1a2e06240b0873f1a3a1c1c4ec95190b1a17244d949d983124f5c4d9c6c313661a9469849b38e8626cc4ec89f308d254948e3886e9a6345444e94d1da6024aec12491852a01345e95d831102c24f6c1ca83d900f600744b98d069a2b149c9464d0781de074a678cc3323dd222e32b888b0c4d334e8d68f5d0972469a664c6cd08da13aa654c4ef19435d4463cc60b23fa4b443769326988301e403a85a697e30f6c1ad4be388ca533a5cac6c70e6a5a6a5c4c45108b61382593d2a510165d5255cc3af2fcd27fe02c805d0b1927f639f83130e39279616788b492e717240eb412d80ba04b2467c68f0cfa5c4a42cc46d092e0fc4272480d88da1024b8b46a18d561d9a331cd070cc61dfc697880d18f21a8443888c5157232849d283b118824ddc5ca480d9a3a1a8633186a118f22ae44068189031a2c9c664928e901b279433146a18cc62ae40c7976919a6580c4758cf08cc72ae4698866318f22164bd88d2f1572198c63c818f1a6220342d586a10dea480a42ccab90cc631e40c78d3110e621c440d88d3258e2e2469383c90e7a2fc411596e32dfa2e54620973327051a861ce83c1077e2e549c18c408cc7198c6988b89119a182c8fe8d150d4234bc40686631a622e2446691fd1a2a4ad2350c6631a622e2455c8d1712e60ec40c492051729198e6988ab913fe27f43318bf1079a1b0c59394df172a1a8469786a50762454444492b70312334c396872f0e622f8c79997df1a4e33c413c842b261a17242c646a186222fc436189ff13fa0e449ee81892e1233c4393930e8cc734c433186a123a120362d6846729aa32a2350c3b71a2a4a9c6974663a74e31043318ab90bb206240c692b1240a2c9c1ce83b7172a34bc352888924de1c8c9638cd329f6349cb878cf0865311a442c92db06f90c9e467880d11a21fd444186a104c20c0c1cf872504024f4414383272f720ca4310844504824bb27a3c74529961be4b4e4d179a622e242b28ca09993172c2e68cf12eda334a331cab90cc62c9c09b8d071a2e31e40c88cc90f0634bc1d493ba9a2f345c62086631a330ecc9e591c323c2048ca1a4d1795723cac6978d1718f233243318b271a0e58a44388d189e571e0c09b4d198cc62c9c66488c511a633a45f88d1523a1345e6648663164e341c1d185b09a2b0e741db83b3076a34bc6208b950d4a1c8c3aa4d1388da14242724cc9999204da331c1370cc62ae2688c3a704c20f24680c6c30ded198e3318cc98f0234c2331cd071a0231e40c78d13172a332465484670f0634bc1d486a30cc62fc4b97910319a5198e1e48663071133266888d13172a341c6808c79031e0ea466483c917e2594cb718cd31a4e1b0439792b69993340463c8cc910e621c440d88c5070a0e0c33392809993341c6808c792a4a334cb978bf104ca33241c24d139a0e340463c818f0f0634bc35297e510e254946698d131952594c5f883c9279a4c7a689d7e510e25daa680cd070f0234c46808cd31a22537c7958b949a03170c3c08d310622341c68081e327ba5e6cb4881d71a5e31046788be30e464daa688c7831a5d34060c487811a6234045f886c31a0e5334b848cf09a031e046988d0713fe27f48e892c103120edc9d394df1a5e31045ca91e311764a4443e952519e208146694ce7875a53e2664d2c919434f343ab4c6f8c16549261ac0eb268a4eaa5f1cd310e6205846784b89a53e1dbc93d91df0d861cc46938cd317e247cc6784aad91764a44b2c49e58b5616b4290846919e2) (ReplayFast.packedGroup 6 0x1c1422c93828a07184c00492631b9a374c6fc8d7b0c2a34fc0d68dc51baa38a420684791b9e111c6bd816f01f600fc2818d7b007e184c93c86592686092c1288dbd1b7654ac9b597ca8a07373c25c80fb009e37742238613199e333432186470a0538a62058e238bca38263b285b89bf300242a58de71bf237524d5cdcf1ba6033433f868700b201746d48d9909ca26ac6e64df982f648c40e18d19033d379e2a58e709b9705ec0e19316840706fc0f440b5a85e02d2004c203001136a6386871700b201742c44d8980ae4f0a6b3c2bf2c15296e0bf845b0b4d002672a80091b12359c6e5817b0226296a6b3ce4f0c26198c32a8e571b961b6cb454d4d82423e82668c4a7126e139261ec12119a1296e9228a4d8e1a1c640dd483f8936574a40bc70507c21d9a40ac7170e0a1542405c0cb06e216e23f2c0572ab119160fd883e85df184c30a880a818704140f4406d86e65472004cdcb001217fc7294009aca65a14386871900124e5c09c835c801338ec0048d4d00da594c70496851c4605b4386871903620d741af922f05de07144078da91ace1ecc07c82bf2b3d0026b4280c30012594c0d38da91b96080cab182ef8e1a1c6409c9569272d04e633f8689230a477c09c42039ca617fc6e541398e1a1c64aa38c3c81875a147118135047e08ec70482971bcd0026b4280092a8901b6b428e230c2e0c6c190831f1bce38a4150821280135a14711816d01862054004806d1bcd00a630b8615008a5eca004c0291c9e191401f88172d0a388c0b680091ace013c3ce87ab01861f1402c81350cfe1a2430b861500920a5c7048203063604e408c800f023a00e46d4809b1a9a02d413e97e32496395c6fc82df0db60af45264203ad0a04d414b8e09009e388c0b6803f0c2e0d2caa782131bf2395c13e82ee801300a4727864501861f1440b80592d0a388c0b6803f0c2e1f9470480091bce012470f8da9023a04e418d831f0696553c1098e291bf2395c13e82a12cb235343d58a5a8013030c3e287e51c1200a47278645102e0164b428e2302da00fc19095c3027236a400480151c3e1e74022921d1a9a0a0410147e5ad0a388c09a82971bce570c6d481cb253e50fa322c1012ca63822061c0291c9e1f94322810101f6030c7048d671bf2393612388e985a24612322c03f0052393c40b96851c4605b494a80531bf20024b428e230c8a0d2c6f3832111d1205e21b84470876479472846458636523a014c6451b520474b428e2300520c6c40b4a5d82f215c42d34817a446523a014c6451b520474b428e2302da00a409c87c7102e488c1b44a5b812a03f405a40298c8a36a4b428e23244605b409a803f0e1a1c5c38c87130c26185c30a870506420c7c6f38e2900920a5c108954f0052084c1a582a11c12023472b827d1bf2353407e805324861eb43d0945d29923934aad93108c8b5a147118dcb0c8a0c7c1f08e288c8b5a1409a87190e0a58d46a686451bce0d1c52d8e291bc20a145174a5bad0a04d438c87050c8a0d1cb1a8dcb07ba379c6a686890cee38241568281145d19166e596351a9a5a44b428e23244605b401f86130c2e5a94aa782130696395c13e8df92882014c3ce8a5d0c8a296ab52cdcb2d0a1c3438c95692d0a1c6409a87052f820d12b48c0fd2d170fa47045635826a1c5c3829634a447184c11782432446395ab1ad4270ab1564eaae87b68187393c30b810101f603fc7048d671a9a030c9ff96351c52379c13e9592ad0b0f9c6e5567f83964d12b2fc70d0e320d92b2cc053046e1e72b29c3e91b95532621b94c9087e47968f28e4c852f1c643828297068a507ab1ac0992a25030e04c80c2ac57389c6f8831d1c71566e33f868905c24a9aac4c6430cc555de33f86892adf015c02d82e4aadb19fc34487190e0a305c1a1942105b955ae6cc81b31abd556602386170c2a028409180389a3f1a5c68f554bad4a5a1451652818e32185c38297d106860d149ff928094e729cc1d783a1190529ce56183a314e5550e2dd951d2545533ea678dccaa031854aa554cf9b7a18946ee483f8d3a1c8441f937aa99311142258e509b7336e46ee5423832e06647d04ab184aa2ac2a10c61724f54f366df827f1b894eee309825723954e0ea7e840ca7033524714847d1c5d4dae69f8dbf050236ea98fc24b04594b6e9e888391182478a965d2cb1af54a961239184a4d7492c1ae40bb80921c643828345024202ea8f2c6130c2a15d42184e4ba30a0d7205dcfa10cee18545da80bb23c936e6aac8dba8417198c9528db923f6082c18d870d0e320d7c1ae834b2a3a550a105d1fb041530f693581e88417082c61e83dd1bb930f630b8c3d06e2082c1df82131be22d34331867f0d12386c17482811762356cae782e0987b082c61e86630cfe1a2462483bd173e0f7c70d82e917f60b74170924b2b9e37c41408d5a841736e461e870d0e32184c30b87051c9631241a1931f0416562461e868923c2320c71c8db9259e55dc96d531f9b724bb638c870d25d9392e71c868923c236e4386871906e2392c976cc1706b9392e1b88c0b2d7a29926dccc3d0cc6184c1b995610caa4a946f88db918920dc45a683db1c7209fc1f28e1a9b730f6c30986550cc64a941b995611be230f434491e11c724ff497683e5245a392c70d8db904fe0dfc5ae52ed9c721a2433b83710562)) (q (ReplayFast.packedGroup 6 0x3504020813f146634e46c2c5451aa535e60a181e88273185422c840d0cfe1a1c34484e51aa212844798143148204e4ae54cb588b22ac24dbc459156226dc15a92a71be60afc6fb49b7857a0b0c4db4a33887a51524dbc4590c2649e470345ed8c2618546e784552a0220bc2068d3f08f200f404980f7016e1eb43d487b301b20ad42f692a71b7a0af493c8dbe8bdb1f0c0278ddd087e052c6e985451af60db46cc85ed1b8605b430ec2430f4117b61a88dbd0586371a0a5c43f0fd6013c38b87050b1e51c42aa8dc32af236ec11e955d1b320d446e3814b1b7907fe2078005019a19fc34384ed09ca07fc0048dd50c2a2a2c2f6864108b2562c72b8a928bdb184c5468a8b131237720ffc687081e19fc06684ed09ca03ec002800903fe042c30e81431ce232d454285ed136e1e040f449b78286071c2e289b708ae169a2f6ca851ce228cc0e385cf0bda26da65ac70d0e2e157451981b10386071c2c485451b2128ce0a1810b1c5526ae2de85cb03d118762508a750bfe2a2427d8a8e83ff00240028687081e19fc06684ed09ca07fc30e853d1356272e38687170b06394c4e4d529150918763098a8d15161a1c33b8615095a103422c89891ce907fe343840f0cfe033427684e5001223cc0258677261627240ff84ad10b507fe004840f0d0e19fc06684ed09ca23cc025930b13921c3438b87050e321c4c988861d1466046407d804f0a7a07fc6a98e6b02ea185c0e381530bce4e5c088820f1c260a046f641ff801205d43098a8d151618540ff8153010e562c54987212b1239520ffca331516185c6c995d5045e07fc1078dee9393103c38687170a8a04842c48a850a9626de734855f1b3919161d387548c3b1a1c33f84e515160dc454987210d3a184c5468645073a1d5446188830c3a26263218a8e8c8b0dc45498a8b0d1219dc32282b093030c8c4abcbfd183a0e9c5a0485b8e2e185438291ef081904e612582de800b002400281391b4a216c6ea882f1b9e03ec02786150a7a152c2508dd31c5235ec206925102de377401f81a9010e3714065827d05420a746df9235241247aa42dcd3f2596202e2a58dd482730014004880b0272152c42d83e11197232c0d481a71a91232e69c81ab1b09216e69e80090272152c6bc81ad07c2369a0a9c5e7248904e6066804b0c26054c931885b00f210dc22c845724064c2c08c8121027217642f995291b6a39a46ce81b310bd04e604683e707d204e4ab889571b61216e0a986870cee185420684ad0226216c301851a90b719dc3438615081a12b408981430c26054c9318717009e033402587050aaa232c03b822f2616046409089571b5e34f46d58d97087a00f407b816b0abe1e4493387cb0bb2216cae24957809e39646aa8e691b3a00f407b843d036605ac99695c4919719dc3438615081a12b408981430c26054c931804b234a379c04795531b6239647348d9d0abe36b44db818f1301050e02587170c2a022c04480750106060c0a1840c82a7033433f86870c2a054c27284550226103446581831ca1232e6d880cd0d0e19fc0a984e508aa044c27585f1248a07a44ab85cd04161a2438c91450b9206c4259804b012e232c047822f1cb235547348d9d007a03dcafa843d2b25232e30a840d0cee01dc6f3849d1196063c4c0899913121c84a7d48cbaaee54cc02d80770c26232a4abc6890e32451438b804b0e1a1c4c30987050a8a4c4403b805b2a6655dc4ca8db1031e232e4e789571392272c32191c682a71a2434380ab00961c3438b87190e2619dc30986170c2a1c1402e844d22764c2c20684ad0a12142c264815303d2057490385452621054e0c1815290170334004867f0d0e184c30a810b105e202c931844d2276139c20685bb0b92239c2508e5103d1202e00288cb0012042c65a85e70942202a65accb502161854717854508ae17b40c1840d248a07a46c581b101f6169c2ae8d919b6236446ce940d23e2224a717ce2f038e2932728c04b0e2e022403a81438286379a717c10b0e2e1c142aa817b1c5717cc0f44de78e2e1c14205855502f657a40a24dad8d121c64bdf48cb919600226c7c7050e2e1552465c82f021636d472d8e651b1e38d46f38d93007e39c429e84a11c5239ac0658e7702de0dc4150829d0b7237bc70c85d904721b6c4654d8f8352379c6c94cb5905e32d46d683e11c5e06a46c7854b1cc1362e41784a11cc132d630984b324c612e46d58cb50a96396265acd8b03520f84715482f8c2a11544174005800a394473880cd001219fc34386132a02139c9318cb5196f399425c8e5a996b002429e861324c61c5c38685831ca654a465a8cb723be190c65c51df801214f438b870d0c26498c2c18cb50c2a39dc22c958b197a395e3908e558d3a4c02729c1752bed39460028dd89c9f016409480289bf354046ea40059bf2002438b8705000a54042aa8dd50bd2070c0898e3b830607a2002c0051357070c323c19f0d121c641f083928a07042c0f440058012001429e8dd4800b373c07d8df91af60334004867f0d0e1c5c30986150e0a374c0b7800509661394226913b081a15742bf85c729fa36641058d3f0236024c6e392e303725062002cdcf1ba6111c6fc8d7b02de26ac07d80090e1a1c5c30992631b9a12e42818029025216246cc855f196a32dc7148ddd0c8e0012714c7170c2a) (q (ReplayFast.packedGroup 6 0x1c3438c80bb0c0a35e41f3953081770f840a1810500ae1c3433f86870e2e1c6433b86130c2a1c1416f81e90c0e17cc1f483e7068a1384226913b081a161c2aa84ad2a86573c05d8342868b1a1c3448677284a03c407684ad055e55b4016814510b50b7e0e28a4c84a304f400291fb00120f842ff83e707d2012c2a587190e0a0d1416f8d7f0c5e09446ca42df8d1219dc30b821104264e5c09c82ae84a338e470d86890cee0aac6f895cf04fe356c0d68a2e800b47ec09e8005001209446ae8d750e321c141f083e71aca0d146b1831f0c5d09462a58d6e8297047c42f413d800a00246af82df08b22ac49dd8df9001200146af880b05be116430986591b86373c6bd816d0c2a1164206805700961a1c33b8617049609446de8dbb2a56052c6e9853d095a026401c8119027a58343e3414b80a636fc0808d7b007e163c2238e2902964afa16fcdf905bd0cd61f2954485bf202c6ee8dcf089235ec16f8d3f01fe191c19a816d02de370cbbd8dd2866b0cd46dd8e4d1b7a07ac0298ddd047a0104025879d0f821ea4a1d8da48f5339346de810700ae185c30a80a11c3e00e46cc81192911191e6e782df1a7e03fc6bd8ddd08920cd46dd823d0082015c02586890cee36fc904936b055a251c3238e1f1b32059c8f546479a7e4b2c51b45ed9c9a597a16fc2df126d0cd66ea83351bf217b42a582968bdb482433143359bba37e46e78617049e5584abc820f06360cd46bd85ed1ba605bc6c78647094224da323c03f1b8a09f422486890cee34fc15780ff035a5104b2c88e91b7917b602b804b0d0e19dc30a84570a7a061420692b50959095612b924e8297185c13e97e326d504e630b861500ae026401c87170e3207140e08132826b0a04a6b40058012001409a81390c260024259926302961954aa081ff9cce12e472e414b8012115430381130966146a09cc6130966498c30a8dcd0972373c6ec84552a0220bc2068d3f08f2049c3d687c3027215146e987eb1a7e03dc01e804f019a052c6ee8ab12b3636fc6de82bd0466086451981eb1b8655e46dd41398e2e1c146bd855506da17a452e8d98826b00140048135027237340ff8615089a1034309913b24c6033433f868709ce15fc6cc825505bf12846ea425588f21a1c33b8d3f095a049c2a587ad2e8a35ea0ffcdcd0c26498c2648dd88273002430a813908aa5404089882f081a11e40ff8d4f286206c46c941ff8c2a1154206861324c6142423c882f022654046bc81b128621954aa08d5a82730334004804b0e1a19fc34387170e321c4c30987050bda095402e9263227604e427385c911ce15fc71481fe84ab1a1c33f80cd09ca00242f684590c261964066867f0d1209541258e0b1bf60b7c15e8a408bdb033433f86870c2617b409c84e50f5239722f6c0cd0cfe1a1c2f684e51cba184c3d445ed80961c3433f86870e2e1c6438986130c2a1c1402e9263089a44ec273840d0b92239c2bf94fd03ff191c98841398cfe1a1c309926309ce44ec2e48615089a10342dd86770a96541c6bc4135800a0334004867f0d0e184c20781ff0bda04e409a84e51cce1ea65468989151504fe6679589199904d638b86150e0a1154a80840d08f21eec09394310f5a1ea43e187b3285204d43f78555139627247038d871c420a5c09f8de49397044c30183cd0416146cb0195ea8fdf1eec30a8455081a11e409387a90f6650a4a1881b102265404386867f0fde0f34105877b0be235e23f7c1350fde38844e4c3e31c0d1fbe2a287bb0c2a11542068479024e50c40d887ad01ee00f4207804b0fde46944e447ef809e08bc5198e40826b1eec30a8455081a11e409387a90f6650a415a87ad0f8650c40d887ab01ee00f402780cd0c26185c15f82bd026a469c1168249048a08bc7138df1146604fc73685451b2904d60899501081e1c5c382843f04821e743f781350aaa180c6bc47ef905e012c3f789cb00b24c2c0908d86939732d42a289c988aa554c30a840d105e044ca8086771af259c42f889c88fdf059430a8455081a20bc08995010cee1fbc65a85451af259c42f889ca996b184c30b8d811aee08b412481691b051fbe6c38e5302261c3438b8d428f7720bc0899501081e013c066870d0e2e356c21f83e91a8a03e412087bb0fde05d47298cb51a72350e2a285830be2080a65ac17502261c5c38281350aaa180c10147ef905e34ec3f78d39136f059cbb247ef905e34ec30a8455081a103c33f86870a8a354caa9855f150a14246e584ea8f7703e422a882f009634f43dd8d3b0366575c3db87c30f9e32d23ddcd3d012e090407c843f0226013c0668059234a05d49858119024234e4ac8816d1a8e48cc1278d431a820af40f580d9291a1fbc3dd48f3836e352a09cc40f08b223cc07b80f9027220bc5588d4491e7185422c840d08f2103c47987ad0f6e049c09c9501022620bc55886071a8a26dc06d81b11af126de15a82bd254e350a09cc61508b21034066867f0d0e04e2479c61508b2103423c840f009e033433f8687136e06c4a188d8b027313946a884a1028623ccae58255049604e470782bd1bf932d61b6811f1a7257146c249b7881e03344db8cb51b22024c09c95010226364e3038d789b2303342078cb5136e185422c840d08f2013c06c87b50f5602dc09c8d8b905e1f0c22c86130cb24d0c11782511a8e) (ReplayFast.packedGroup 6 0x360278f0300a63fcca3d8da31b420034043818105ae0b6407083550d210606006808500a63fcca3d84d503ea060431c822c89ab40040278f03001a04248058085010e014c7f9947b1b46368416a8979045a18d49269609202202941fb837912be03cc2168a07079226cc4c64181809e3c0c00681071fee4004084900b02063a5c04280531fe651ec6d086850d1e07d48db822d0c6a40441bc895f140e0f243f3898d2472251ca8a82811fe100360278f0300a63fcca3d804d1b46368400684170996137426a82d5201622d40fa85610b3218d421590110bda0de42fc895f11b626ec9c5808f0e621e8c4c69511032e06040eb45f9a8f6013c7818da300a63fcc00684170b32368426e88b505aa07d42f69521084e18e42b080a3009a23740478c3302a90de61bc86db1fed17b60298ff304461666a3d80531fe600346d1804f1e06105c6d082d503ea137445a84cb201601541168247049654847fb90110db627e44ec8a068ac30234210822c882f03bc018802f014602949269697085d00360278f0300a63fcca3d8da31b420b5c16882d92a2e0b547fb869101da56f4808800d28f60fdc23189ad06aa105cb1191b88847065c18c93da882f013c029805508465aec4fc8a070d7a5f521aad5bd28b64c1a006c04f1e06014c7f9947b001a01846d18da10db6402c22784cb0a2e146c23c85d90c0240341aa82d705b21a4492384890aba44f4801435589960d54077863708e2028c3484415889e0f8e265851686f30fa47f643558212113c26595ad085d0bbe16882d52b4618dc98a421b857a0bb20f5c6db08924cca0d0c08501125554910413b81f604ea09cc5350a8e1c72068c28f26e501961908fbe8053466425c9194802b00545268d98803719dc40b4015aa8a00a400d801500ca0dc406885fd093616e2068c065003600141fe87170d1219dc38283d907c60aacabc855880cb006c0c08029002a03d400283fd0e2e1c1491095d3004a00b424d85590aa2051422d8378805300a40328067882e0012032c0290036005402280f5000a0ff438b87050aae060c2fc81e902720fa403340298036005401486770d0e00141fe80f500ca00b406284a7244205ec2d981e907d20dc4386867f00ce0724034c77b0f0901960bd87190c2e1c14032814500ce4ffc1ee83428053006c00a802900ca0f8c033d5671ac203ec7074029aaf2006c00a80f50d1200b41ec83e31159006e386871900d200a46d2811f0036005401691c51ba9006e6d28015008a03d430b80651abe03e404b8dbf27fe191c6dd806700360174177844f03421ea2033c61727fe00141fe86471b723694032956b254a4b040e98ae91446063c588401b800a37341f78ddd00be019c0218dbd299e07ac00d878910661fa420a80d1043500a600a800507fa184c30b83551b9e1584014806500b601746af80f91b7e4ffc3238db9299e27aa2b0c005002a0d546e794270246105e1fe87050f390d5607d81011abe17b46df419589921962034cdcf01f604046af8dbf1c9a0d92032c0450c2e18546c44015832a0d542b0801501fa03dc6b08dbf01ea087c0bd81e90392386200ad545032a03dc00a8e4d07c6357a00ad5450b32191c2b087a905de01940348067000a1f041f18dd31b7a533c6e683ef0abe105ca3e8843002a56c23e0d54507c636623d4c70d0e2e1ea42c44599832a03f407f8dcf0f76383a2b0c1950ac203fc6e780fd07d2383a2b0c35501ea116c28d8561032a03f407b85991ac115863dd845b06aa065407b80f51abe3764267851a86ab06541aa85610c0617a46ec456181fe18146e74355832a03fc386871706aa16242c385bb0cb217cc6e74355832a00141fe87170e0a15843e087c706aa1f0c6cc47c79ba617f473443558bb203f407b806500d200143e38d5f1b7e37343238e4d07de157ca678355082d1f1e00283fd0e2e1c143e1c5fd0aa11f060ca80ff1b9e1efc2f38e648f7f00141fe88148ac3065407b80ff0c26185417784351ada136c7324195832a353c2b08d591a7e00141fe87170e0a239c2f385508ac306546a78d3f0ac2356447381c91a6e03ec6a882ef0f53113caa9461982f607a22b0c1951a9e184c30a8d590c320bbc2b084348c3306546a78d5911ce34fc3098615253a10bcaa9856189b6354407d8d36843f566400241959a7e35640ca8d370392158410f85e71aa918462af913c8ac30604aa2421f9a7e03d40f441959ab21ea40028d3b1a7e0ff438b870501f603e46a88d45032a087c2b08558843f34e438c8705011606040c19553052e351c1a3821f1a81158669f80f91a8a34e403280f52b720f7469e8d49119623cca16831b0646507c6a0419581f6354407c8d450c8e356c6ac8d3f1a72046c00283ef00ca01a407a83fd0e2e1c142af85611aa6060c2ac95b907ba34f446588f3012e0db43e487bf0f8a1f5c41b81950802186430847a98f5235440808d4507d234fa3d4cd3f0f5234dc07c8d450f770f8caa247a99a7e03d46ac817b039217c40f441a1834255123cec7170ab1196630986152261191e22e8ab088270fbc209462f8fda05222ccc4cf1c310d1694a87d12b2d0b7e083948a84a3090c2cc4219802208620ffc4b30bad04f602c8d4c817701540298dfa801335d471c8df103fe2602002c009027a001412880ba828708fca4740bb820a)))) (q (q (ReplayFast.packedGroup 6 0x11c022804b00c2154c3d1881713490186030862d102e198c34b86b50b6623bc4cf899d22a21cc495b818f075e25ec40a896a80c3205c03085b313490186395871f102e198c022804900c220f4bf3839d134a25c446791e32a1a252a41ec8bb237e198c35a8ef5137d205e3318817107a1c7ca58483d902e198c35a883d0faa52c439089c6907b18b44df4817902e20f431689bf0cc61ad43ea805f12d920f63958970902f20f447e86630d6a1f54421870711764a4401d9629102e254c484859b1139205e33188bb252258a435a87d510861c24383921111861fd440b972110b6166c42f889d1219217e472892890b725fc0de893a908722ec90888c30fea198c35a803b0c5a20f43ea8953102e25fca6f88f52e4224ea41ec8bb2422230c3fa86630076255440b898329be23dcb90893c906f00ec4b1482f84ca340237bc3a70ded205e1e493a0902b011c024872b076647da23dc47b10e9202e90891bf07965042401c16106b51fbe35a86de8fdb011c02287eb9d563dea3ebc051136d1f0e1d788e08f3b0eac47e462d808e012c293859b0aad00ee3e1879d00761d0c023804b0fae16d44e98a0d11fa119c88186a3135e1fa44df85270b365cac2dd855713f61c0438f860f0d76160c993840f118622ec1cd8875252218b412d9629042e581c49447e98faa1ad433147d78f3a01844df87c30fae00ea3f1c6b50fa91f5e33186b513a61f56233934e8f871e74023804500961f0c4d247c980a24cba2adc27325820c448f9822b0e7a581c2ad479d93e21e7401d8137134a1f24506872126f622ec8df87d509de26bc4e99323258e26fc8f989fa8fab27c409b87c92f7628323e4c79d134a00ec09b872713a6119c33186b509f64d3c4df852725ce21e443b860b237e4b443e3c6f525551e7601d87690f3a1e123e1c5b30aa61e8e30084a88f3b01f402380450096020439385b70aa615642548527289900ee01d8a1087c70f8c25746478402586a141c28321d100ee01d86470f021e74b6089288f3b01f4023804b01021c043ce46478f021dfc50686470a4e26fc4d789d32eda21c4462937b13e1191e323803b00fa011c02580810aae169cb5d89288c8f1dfc506803b0e3e24a4b5d89bf135e27c44e985212f4516662e8967489bb21a496a43798a42532a01dc01f003a06c40ce87c10f4600ec023804b00fa176404085a70aa601ec0d881e90e9e16e423c88fd06f2274a1eccf831d66069c8114379803e01f40d88163008a011c989901d0bb2008c040818d2036408c81381b90ba24bc425995ab203e157c41e403b80fa01ec0d887c10bb207a43d182b5008e0074025807f0102149cb0180ed06f2155c384871f27b6146c32f803b11e253b447c403b8362011c02292f10076062c26e89828077013c0238045007601247b48e992026408c8109029035a03dc0b7823d1d5607ac1ef901486f31b3c39b877b003e06c4adb858f00f60074b0180ed0a4e15743e085d90f461d3c02380450092012c040851b0f861f1c1bc859909520f6429f87c90956547c1f283410c8d1f262c786cf0e6e1dec3a5868724aa0c24323c99312721d6446287990bb916661bc807d00f606c43e085d903d21e8c3a78047009616e42ac872b0b3224e485545998c8e16623e3c6cf07be0f6c3ee925b07891f0e13993b3072d1f063c081368f471dfc506479d8e1e1cdc3c4c5a70aad191e4bd897f09de21ac4be43678f3619c41b346398d464ce231ac1b31fd917f68358323212917e638d85588bdb1c0438785588b431c6c2ab4599af76261a2b0d01b1e223f8a28ad07121a2186c85f44dd831e063448644d59f0a5a848124415a5ee435a1f1c46d0a350f6634e86a5127d02d604980f7016a5e021bcc2f52cf1018e302905c80c3011c025859b0aa5017e18483732fa1003602d80570d1e1a0c172400b80a6013ca3d8ff31e060034005805f1d2e0184031924b2a323fc480883551fee0a044a3894106f2186c805849520050d5608396da80c7013c781947b00c6402c063c1090829018e030805f1d2e014c7f9947b249654647f8901106f227b44d0861b0b325d1c801406180be3a5c00680531fe651ec356951920220184227859920160de44d04061801a1ab40278f0328f65d1c8018061201604241f14061a8f6014c7f9800d2a324044356805f1d2e0de423e89a080bf002c006804f1e06014c7f9947b2ae6132c805805f0d5a0a947f8951920220de41aa89ec80bf013cae78f028017013c781800b1d2e040c02f400b801609f40278f0300a63fcc1688ff70502135202fc00b04fa013ca0b8f0280171374006804f1e06002c74b810301320a9c2b080c6801713740278f0300a63fcc1688ff7056a0034005800700be018403182ed100a200c40987e30f5602e428a8f671fda0f647fc922f29460c6c7f882a32a291456a3d859908f2014c7f98221045608940278f03009a011c2f6900b0212132c0478515085e10cc2d080310fa917b623e900f0a96400a2ccc44f089a402c23e900289bb014c7f982210456013c78182d11fee0ad400380631ffa5bb426e8fed0b323a5ca6b81ad03563d9c7ec8123014207040cd459980a63fcc0278f0305a23fdc26e89370ac3014c7f9822b2cea003402a86ad12a227644a144dd80a63fcc13e827f09ab492c7f843558c36400c0c0c44d2e8d) (q (ReplayFast.packedGroup 6 0x22963a0969e8f5b1d14b4e401782d6005a349c0432bc511fe34c847e816f09a4349401f867a5df2009c1bf2931001e23e944b0f5a02dc0038013003d226e1d883ad14c921ae8f4966c870347f48ec8303295e199c1c044878316121a41bd25902712096412892c905f0edc8de479b83224f3c3cd462d83225b4c9e793ad0c59209603a807300ae01640f4915525dd208633a867b09c9205e0dc8fe68e0f1c04383858889d3157c2744815a00e12e48054657a5aa4c6432b47ed85220a8c3e1c4df09ae1a423cec2bb046651a21a3c72b068d0d3e0bb95af069d1dbe00e8c3324fd1d4e00e9265255918b61e586f50dfa22943b744bf86121cfc665447ba53a169a159c1c705650f3e01e80f70f210c960a48825079d0b06ae980c5053e027a15cc73f0b0616240b085d4850f0d6c54c835e834b03a4368934681a71cbc6824081807e00f4741407f8d6e219c42984f126cd01ee23286b70979017e34d825d05d20a1a025c01d0e2a3d149574049806200d40d1404782d605a48ae404584ea039c055403b9042206c43888c70b5e19943ac402984e60b72011c2a9055e07c4108402181f612e406d401f808611f4220934a803b017c331802100f6020400f879d0f02146c00e897110d600ec022804900961adc5068963026e2694391869709ea1d4c461886713e21b8cb0c82e7034a252a010c01f135d007600f89af007600744ae84f10d6e21ac4b286a308ca01ec040801f08f2145c3ce89710042012403f8029278e230c4298867097a1b742078641004622c4116895b0c4a436a014c04b12e2012488280471f8a0c848ab832307b645aa011c03b0c36256200ec0d30f3a007427884ef0f02277a00ec07b007601fc01182ff0102007c23c8517003a03bc02282b905d212fc14080291cfd0ae6353825d00f600ec03f802305fe1b142328081003e11e428b897110d6011c0248e111f464394706832506464704b3288a111861b8c3aa8a0081a7008c435894505722532014c0451d8e0afc76f40238f3a25c4435847b14021c8c16084ef13be18b406980230b7a26e499189cc804701ec040801f08f2145c3ce801d007603bc022802300965824217802908fa3a02069c79d003e00ec010802300fe020406984b9058624842e29609045a10bc88e462d88f60b0427789df0f3a0114025862d01a624842e28ee308fa4602316c01d00f600ec00f80ef008a012c7a1847d1cf90b0623d897100f6020400f84790a2e007401d80ef008e12fc1608ef906460c8479e83db1e6d0b0623d84bf10d6280435189710e461d0403d8081003e11e428b862d057e0b043e196f911764c9a3e1c971008e3634706832307be38b2316c86b14021a8c03d8081003e11e428b89712c1e262c47c83af076a458a25fc86b140225c439187410d8a01ec040801f08f2145c00e803b01de01246f48f1f264e230cb4f82c1220111ee03d8081003e11e428b801d007603bc02484f108f637a46f58f1f22021a6415f82c110f65be444f447b803a01ec01d801f01de25c40238045009211ec77c84bf05523edc1f2831d1f5912fe1ef8fc1057e3e8a23dc97106460c8423d914907c2426a23dc04500920f6c1f282a885731a644b887410e461d4c27886990d8a119403d8081003e11e428b879d003a00ec077802100fe230c45d885310ce1b8c36e8641057212fc6b5840f2df222c415b822d1e4d0ae62788699057e0ae471f96f8834b1ab4417407d8d1e12aa030c2e9250d007e030803b003e25a403e899b04ca21ac50b897107460c0c5028697120a226ca57407d80c2007c502807d00c200ec4b482e705d218b44a7407d90d6018400f8a17007625a44b8807d00f601fc04081a51352205c4a783ad04ba478cb0b89f4834b018400f8a0512e20694a6f8061140a21ac50b86970e8200ec4b486b912e201ec022804b00fe0bfc4a783ad04ba478c700912b1d8a11ec46141a590d6018450b803b12d20ed44a788151209007ea9081a52c06007c03e8163003a1ce4188835f07b606748e1462d808a012431647898d2e5b7a0d2d5210cc620dc173886b0076011400f801d009206944b28997125e0ba41e3894d0552240c0cd818b07c2406a0d2d5210cc620dc1738971007601f403d801f003a01fc04086970f02580c3c481a507b60f9cb3c87c30fda237c47696df11c520deb0187392a4259f43c483db07ca20dc494967912e2233c4c987c32251233e00f91e1286a470a465c1b91fb91e2639c801f00fa058c1af87090e3601f4023804b01021e22451c32120d1227639c92e4913722ec9088387031e27723e1c86b0f8625dc4a647c3875a1f0a435c77f0f3b0184508461f914620e430f806580ca453c1918fb0805300a47a746738e56531a162c7450ce50186030879d00be25c41e086ab2afa09b44c982c5074223f2162c83700c21e741e086ab2afa09b44c983c913e2198c34a868504b659e4173805f12e21b0c41e889b0e5a1cbc40f82c513f51e764a588370f3a0ba4331479d80be25c44a589f100f600ec03f82ff00920804435879d21c121ae02483e120d1217e18f8f9890b7206c46a97a690871ab4255406180c22832420c32306423b3241ec3031081019618e8064905f5a642554817808a012413683b52a1920568f196132e411e8e1e4882e8c5b0ed415440618e9e01843b4878480c3) (ReplayFast.packedGroup 6 0xfec01c4d418a424d04bb6479b88ce1e6a69ec72b0c261cf4a224887896e221a025c71900951bde13086f6865f1cac1974d118d4a344269dc5270b3a155a4c0c057130134e622a94729a6f1c2438d85509a3b05bc0b88f789a031a0434584e499e31a1c33f84e481af028405382e08003014489780d700021e4212ac05d08a609524e4c9c902e5333e094962e99970224b8c42c99e6a0b2265ac4f12f111bfe30683030e8e1ccc37f89f690fb063c1c3882310f931968208f71064240b2619c64320b530668c591010c3645fa5f5c08b028a27724cbc265132d2c3e27d978895cf069c7be4a9f953e28845878ae6953f2a7c535818d18c92a7e0c58191153d2ed635a8c1897233a3c76883211d7d2d767769061034e3f3a425c69909f6212ca624b3b88da1b242724b2780b2016c1ad48ddaa0607740eb8105011d1b5643788730ff61fd440d84832cce1b5446e4b1180b6092c047498b931623349634aab83e6084a287c1ad1f0d1436287850d011d0a16a848283850609fc1428eca85070a0c75f4a899d5a42940d68f7c89df13ec2778a8e94f32aac53c84f11511046e028811b265d2ba6142861b171d295627a8a549573021c04682fe949b0e945264ab18cfa19d4ab74a998086010401e8ebc9517063cb844a65a12e41bc1908f7c94bb0cecaf481a2949b098435382c493174764305818f2c0216ac338898a87731cac18583b9222128ce33286ed0b51288e27d91e6942f0e8441e4a11a1ee451c1908fb2941b0f2c0c89352861b0c341074a0b83f21a42503d24b068d22f62ef88bd0eb1281638e855114030ff400249f78c864f424f7c3ab16b9082e1db94d50f061dfc65784790efe082c9d3951b26ee06245ce8d0d13ee198c4f78bf88417082c4fec77f188d27ee18c8197072927e623384fb031a21a42d649f7826e198c27d8cae93eb3ef419090fc93df119c4f7420ba9be082a40ec0ad05ce480234fc6ab04da0edca6a94bb2409082e3bf8d23103a16dc3bf8caf0416080418d839104ee084c1db820b0efe5384b0d8ac0841720743bf8b910c1a2e1c1db839127ba474412d81891676082c2db8b670d3e119c4f886b91731082e10585212fc22df24f8c74524e927be34d874504ba1ae417486e31142182cb9491c0903b0edc1c8867d2379156e12e881c880353d420042e58d9609cc11592c10ab64b1405082e493db022c9c449eb964e1a3c4a282252c0d277e9b488ba937f08ac4df49ddae6e15524e9c4c90b9d273635d86b517d5272e13f80f904720afc176921f2ac910f608e92ba829b01440a6843d2659272625f951c9193183c20888c887030e8c1c047b1ac0a11f43d849b78e621cbc4db49218dd21bd4490462f90de21cc40d88dc83d70c241a14011848207aa007c23328d21edc06a800f002218ba4e3c571038e05ca4dfc6c91056109c07482e504ea09c44b6803902b64f124ddc56d0b9d26e651c8a61298629ba4dbcb25136633b24d7c46729e64c9a4d6c2452d2926a61e094d4934b0f84a6a49a182aa483c072896c933f5f4c4b6499d8e4e155a4cdc73d0d925a6c93b93d70452092c4bb895508ea4dbc22e865e92ef4f5c93b824b045210ac39e86c92d3625dc2c1972502be05e44a2898109d510a60b091bb04561b2c9e2842912da038cb7d4997a5aa063cafe499383c2077c047499185d259324c6c7452ec525be23783fa92c3250c1fd4949807a0104021803f1f2e3a142508f928c4b3b9476186251ddd120601e80430901221635d8ef48a2f115428b483986322512310c723276d0a2e14589ee890f0ea4243428b8f06282c34e862110722304975878314161a7431088850fee20e4460828b1292537c4c883a911f50a2e3c18a0b007a01048f1896f12c20a2c1d888fa92c3098412e8991274e2582240c4fb0901262e37e8386931321349cf46218082010c3908620930f06d40b489052bf248ba4c1c73308221af4234852123ae12f209ec16b02de3d9200ec01d0279260600e8d1c92ff007470f497d803a508a096c01d025925ee00e8cf092ef00749f54971803a4e2a4b6c01d186525ae00e930e92d30074b244965803a46924b1c01d24b9257e00e8bb492bb00749ba495b803a50724acc01d280d255600e930c92a7007497d4951803a4c424a7c01d2615253600e9224929700747a24947803a39224a2c01d24f912de00e84b6928700749444941803a3e8249fc01d246524f600e92288073007401c408f803a023a49dc74d033d240e3618902927308cc11f911688ef02a423b492f8e2e5cd400249298e9658b2102c01d0409248699285aa921b0b8ca2849098d9e1b1c1164899803a116c44c490582d20522009ce530a4e004a440c5c31101236e35c88da88f7060c23d42ef9c9a0bba10dc0f90435240e39895fa91fb1d149b248c78d1a231a03dc4f100f523e63a6937e8277013c09d420382ea080a322c6a50c8923de0ba924482a705d40a948f58c2e27f23efc723157108c611887de91e711b4aa844138872104a022c47500890d56168835491e31ce43f348ef8a5a5c5a406c52d101923b635a979691d303dcbc048e5862a5ac2471c72b270d238639589f686871cac1a143498e560d22005c0510015237e0e0950491bb1d1cb3548db8d36534246ac2392b69233e341971a8cdb1d1433648c78cfa4d2227cc6b709f1))) (q (ReplayFast.packedGroup 6 0x1e041de83db07be3cbc4ee85a7011205e479bc7392c124f041434f2f8e023c9e3bd86750d0a0ab41a58ebf06b53c960b4879e9e3f09a49bc4f1581365772299c5330ce53c4635684ac9e0b0c241a34eff8cea4ba277ec7210e4630ea3a9c3130ea53be612c82dd1de707c410946b38d6a1aca777c2db05c2016c347827104ea2582776ce792ced2e8e5d188b09dcb438488f83211f3d08763668739043a46dc1af8e4106264c14073896081e35b940784edf8d9a13940c08ba98bf20d7a5d1c56d2c11260e18c8038854b2ea45d28ba113062e8a149c2a50525091e720835b048e09141544ed18cf65a62765d6751c81272e6e7909320ee39848578f1d0646272a4b0c961007110f68858fcb22b6450421e905a9d8f04dc27a8cd916de2f1c60d961919993afe0bc85a7011a0d2c10881f329791ec675f86db21963ae43d890c49d7f422c84487b11d4d17f62fe8f751ef20c747bd4e8b9d7e3a2c7db832121f13b0e8ad910b06423f2a755ceab1f01228e7bb88a321053afe745831f063a3e5242fc85f026e3acc27a83a3075a2d4242fc06510be43d25b2c6970d362d9275ec69729ce3a5a759d7951a513abe5d682e916913aae84d832120e13a5e39197e69d1743c47d6832322913a1602a8053009e3c9227fc02f2e21001e27f80069d0700fc021803d1d15384e10894431c253956300890c9b5b0d3438e86891ca9350e07a80151bca1c740378057039e0284ad48dad062e4c146a14e818ada0b8c915443d847e10f26a8cd511ec205a47bc4af595e22bd273fc1d30ac2396a606cc0f09ea303273cc45f0cbe4fc40448e588faf419c6f6923b0fae373a68dc6551a3539b61fe80052bca4d7a735d099212a428c8358ae91d51346e7088d1b224e38867088e209c3f184c32a92089bdb37b408080fd1d61010601f8041007a3a1221fc65524a6387c21f80fd09fe3ac2734c45b07c5291e2718451148d39966dc936b171d398685e86db2169387e9298dcf211a387c7534e579e3a395c7f74e5baf3a2c8272cc45125e5395e0dc90bc9cab0b848c246e5830a5204373856d0c7d187e590869515c25e7430f86e49c17382c11d824322193946ac785cd2ae517e638485f89c53116c0878e290a35392633e97bc9c0f19547038d1b2145390639c8286928304cc4a04ab99572332c2d34e3f836a40626d0c10301323682717c103013257fc0774e0d9fba1b6c7f74df3a11e1b6c86b4d9180a236420fbc1f700711f5e6f987d6948f1b3427384e308e610c22b0c561148e3c140dc8fd49b9f38347c04db1887e373c7bb4d6d9b6235b26c1d6030e6e5824931858c887f360c8638fe71f0210fc8684e2d887a40a2715c239047e41aa6c1c6db1b0536c60808db09c53580c2d34e11848208e411f8e1121e938867088e0e9b07360c21d90ca9c3f13b407f8dce9c332aac1098e138c2e1c72708c34b1aa5383e11d824321d538367bb86db1f1137ce2768d830db6373a416c0410c36111441643cf879e1ecca1447d7a4761f5c7f34d9180a6013c77f400789da48ec6c18df31aa236443eb80069c1743cc11e9160800f001c7f24e078476090c83b4e01a83e0934a1582109bf701446fd45fd8bfa0c7c190906c9bfb37f47d8823d1f1937f611d82431f3135266a485889bf7013c77e4d8d8486363227fc4ff026d37e664581369bef3a7c76f81b71cfd35460b681671fbd353e6a88d4e9a37193c3258d1a9be73e0491d8f791ec23a0c7c48f7f02d237ca015c55913ba00ac0474df38486001a6f6cea701fe42326f5c945242537a678780f71d4d37966f38de495e313ec27a8af0902f205c78a4de781fe03ec73c4de59d6203dc78a4dcfa11a424c7ee84490fad205e40b90b49b9b015c081808e9adb503ca058f2e97cb24a46b646e788be169a372c6e70cc21b925c5cbe505d22e2a1f1c3e30a39372e365969a9b7b015c0518db583e2250a6c7cfad1b1e3d8a6d8c0f91e2936be02e844d011d0d4e494867f0ef50cae395892f00b607bc4a18353065536b60e7978a9727190c5c94dab81f203f473c443f887e1f5a6d1d35d085a0fe42ac4da1a78203ba6ccc16f02ce3fa26cbc1c32865364e30b8719041e0d1a6c8ce931d5e11143eb4d8f9eda261c7e04d8d889649a26c5c2bb057e3bca6c4c10f0a39361ea37953508b6155a4c3c11f130d361639c830906b9360e7c487d71fdd36061ed835e86db169c2ae889327d20db26bcc4510aea05e42d34d778e2a1c2c1af4d758bb21e126b7c5d90e9635b63a487849ad70f9c0f64d658e96174a3d8c3ef0f61358e18481389ac319dc34384aa882712e4067949b08253576029804f1e1935566aa9123047243ca6aac23b047e439a6a9cd531aaa090411991189aab354c8878237224d354e11a8243047e44526a8c237048641e26a7d081046a428a6a6d07d046a427a6a5c31f064643ba6a4c1cd0b0525ae9d5803887230e44188896a9917198c27d84f51915351e39d858891f302cc9ec4839a67623e48158838949706a40d58e82948f15840db81b51df9003e15e800e8c6b409c31a8f1a812702540498f04948b02141434a438882001a520c409007128fe352825d0e8211a43628a3f10ea21bc46192930dda4efa51fc6f90dd653c2426c4f50d6e11a425e884d2961195e5228a47147e290452186571495351622a851c9a87) (q (ReplayFast.packedGroup 6 0x1ddc52b874b03f6151c0bf85a7011a254c19683db087d254e0bf8e59121a0b8c1ef82f5118e254c075802d028a358e6ea8d629a0f3fac85c81b520492faeaa08ddc92a7341c4108333056110fe1f583bd12a63d3a0fdc77f006e295c21f818507b60f943738e591eca0aa4458953f03f62acc96f8abe887f00dc2e68beb00ce24343bb8a57087e05e46bc8fad02c656bc37385a72d4e19cc3848033011a08441ae822d05ea368c650d53f1c0d10fe01b85cd17d61dfc52b858f087e3d94510856109b639e4458953f21ad2fae165819f04da06f49b683190e121c6c2fc8beb081910fe48680370b9a295c1ef83b5033e328426d8eed116210fc6d1d08f1bfa11da68bca211cb611da650c0370b9a0ed40cf8a5707be163c3bf8561144224346508ed10eee3b7a650c0670d9a1d2c7b684d31dda22c473f8476944328846504d0791ce33c2510ca1b09f62882650ca1f1442286c6508a2a987b1e8440282ed05760afc7864a57aa421146302847a86733e8c0d49036865b0aa47cc83328657576c61e894e853719dc34482b081e33ac40d59020806f00dc2f5845105c644843bb874b0536151c29a854502fe169c04680f106560cb41f588f711e10cb619c832d027219dc4eec68905550cae0a28e13005a0aa4a2c8fa081e300dc2f585d1006e17ac22882f507ca0fa414d817f0b4e023403c8e791cb222c429a82e301e20cac72083f7987a4a04339432b828a54740168d0681e305fc2d3808d1cf2396445880f0853700dc2f5845105360cac9ac83f686570a6c01b85eb05c61de4195847b07ce518447b81c9011a1f74720432b853600dc2f58e7908a20b8c89087790b1e0fac0c285a708ae3f0419585d10bf206f43bc89dd14ae074a195c74b1ca202647178269115a0cac1a54a57aeb607443ee93cb1a2d2776046809b1e2a3e840d189dd28b200cc39582108537019c01b85eb08a25d6c17191210ef21d2c2c783e907ca0bd46d18e51262a3d9414d86ad06821ec47458a6314a629646508a569b4700dc2f584512eb60bec1f283e91cf21ddc6d18e2d26b24d5c6bc8fb183a61742716ce2d1cfe435a716c2e30b1e01640bc808f08ae17e492490d7027f3acc77e813e9c0f3e2470390771c5a428a09fceb3026e5c0409f4da3abb63ec49ac93570f5e368a7e2c28f053e1a427d8c2fb05ea03c6aed8e40806f114401b853502fe10b43c082e30dce169c046935901e23d161f38eca81e33d147d881d711e203c27d8c8f124613d167a28f949f3319dc34482ae866705fc930833302713d167a292309f2749649134f4583b64ddc0cf442daf9a54721fbd4612e7e169a01bc78105c644842288f451f264d649ab85a71b464d7421680890e5600c401b83f704223e841544f939e8a11447c9818503060faa7c9c7811e8a11442d384570bda3e4c7cc8fb09f8312a47b2953f0f6246ba7c9c7810b4e115c2f685f91e8a0b8c89084511f623f047c9847b07ce49240ee877b1d7e4e527c9c2e30b4e115c2f68fc128ee019c7c98f9583aa3d0a7c9c5a7011a3e540ec8f929f633d9c3bd4f45ac121e047a285a7011206140bc82f51c813d16228878105c60f9422b85f90bda51dc7e283e922423ec414f8f4506bd3f16b0483e90f020b8c890806708a251dc7e284570a86169c0bc8fcb0e96026c14794372cb61dd4367806f2d9e06727e5cf652a7e46d27e2c5ed1f623f0604d8fa10d061dea7d8cf6509521ec4a9f91b09f5b1d2c0b1873929413e8620180c49f33019c3a589371b4255cc3ba85ed091e518a7cad395236d3e4e0b180330a5619cc1084f8da10a1b6c8534f7f825247840d14f758cf64e727b3c6752de93d967c296631d693c9e8578f89035a3ae2228c74b1e4e17ac3bb82e3224211442a3854502fe169c04683bd028a00b493086770d0e129c06283df12a5114679385eb08a20a7473c85eb05c644841f08f55a11e435c6fec6db2199345e86b8d171dfa3aca68bd08f21ae3acc09b86db2e02461c7aa82bf178d11461e0845094f31d2cb4447b194f213bc27a8a7488ef3e2475c81a72051114679385eb0ba23c9c2f584510eee1de41f083db07be1ec423b81d326b21ddc9ab95a51751114679385eb0ba23c9c2f587770ef20f841ed83df0f6211dc0d881d328ee0b8c8908ded077a0e7413e87690b1e3d9c15a877104d20d2cb7886ad08a2423c85c83d71052345c4038dfd05d911467598f650e460562219c45108653d9e171912101de00c40528f111ecd11de1da84769edb0a449c2447785c6019c890874b00923db414882a30d224b6423b812f1ee3514c2544f6d85c644847688f1100923d9e5d4845708191ec679385eb07be0f6c1f083bd05c644841ce858f02f235e4aed8ebf0dce169c4588ed1086e115c78885d103a2024c7598efd1ec9024e6e78eb92052434404981a70f613d9675981371bf21784bf34f63834e3ac27a7c17f26693d0e31a8e5b21b13c9e3c082e3077a0f841da960928ee3c9c15382951e863d3ca8e81d7284a3cba7a7c74b00ce3d140eb949f2c1251dc7974f4585c605e42d38e2908ae17b46d0877b03b21a0caaf81629e871d2c04d9437033e068c091812900ce5b3c36793c12cb617b2793c7812c1251dc1f083bd05c63c9c0bf81452462547401681d701da3cbe73f91b49e4f1e041ef83db077a3cbc3878f269e5f) (ReplayFast.packedGroup 6 0x1e046d081b111321ddc1ea82e32242295c2548e1308ae4d7470893f1042a2a26a9f861da1a217f452a43d585c6448452b874b0ed2163c7b28a89048e14fc298853d2916350c7418d610e3a4d8473c8f27027e4d649ab85a72be205940c2804907d60dec55c82b507aa209c91d8dfb0c3a39aa44cc78105c644843bf8093006e0f1444c81790b4e115c2548d61096214fc29891e90eee46da44cc3db0f02295c79b83db006e1dfc44c83c49c5b115c2584e2180a24012708d35d26ad36863c082e32242295c049818328c211ec1f4812d08ae4d6425484b10a7e36848db495790be13d44ab4cd19d660ebc6684da1896235843c083e70e961ddc47b81c91aa339049328eee8caf41347df81a71db9080e2fb86010bd63682049c781040638440498e552c1251dc32b81850b4e1dfc22b85b91f81195e04982031c2200dc1f596751571080e708809305c6395401b946107ce0fa49ac877f1c42080c75f96750b7235443d88657227e3a2c1748a2e9aa337e46a84e21a8c24d6452b8eca9c2338241f080931caa0f7cb0494771ea9024e3bf85b90126395401b8e111eca1ec470983eb252e3a2c5304e13830a1b9c2d3845726b23f021aac35506b538463bb82e328c20f9c47b84571751024e1ed80370efe0f1404985d103a222663bb93de81270f6c01b877f078a1ddc44c80929c0f0afc78c409387be0f843bf8e550b1e381c2e88e7903a605e46bc85a7116210dc09f80929c0f115c2d381791f61380633b8687094d37f633b8687095d0c3618692489b4351948db4d879f1a42ba520c4b7148225824b5d02b13f625aa52aca5514b10c36186834094f323843578a789aa3415c8b881ab1dcd2c064c3913295eb54549b0835c92831c6438b894095e306a48124aaf9dca0c8c18f90de94972bc457a84f1160124be36786cd2d9d24260f7890891ab39a4254429d9c42384486f823d224d07ce1978e12806f00dc2fb85410a7e14c40f982e314ae0a74497809b286e1ab446a86130d1251dc6a883e505564f2cab048d5806e17dc17181f3125e50dc24886ad01360a7429f8aaf07ce23543ba877914952abe01b85f705c607cc497943709221ab404d829d0a7a14c429f874b1c021a143ba86c70d9a1de46fe871d0866068c0ce83fb2056381c4b0939507d258f246ac53f0e961ce446a492f853a00dc2fb8a5705c614fc2a0853103e6361c55780bf125e184ca3b8d5107ce0f9470f4d518e1a1a2438c874b2492384c4568d7f07d2560a497caaf0d5a0a7401b85310a7e1d2c70086850eea1c7449783e52bc20aaa497c03703e62abc24885310a7a380436386cd08660fec2fb892f0eea36843a5853f0e3a1b3c05f829d14ae381c9ca83e91aa1381e52b82991c260fac4b1807928c138068db892f806e07cc5578491017e17dc52b82e30a7a14c429f874b0eee1de438e949128c609ac4978185062a169c096807912c124be01b85f714ae07cc1478777053a0fac2289461038e4d64143429d806e17dc171853f0a8214c40f98d87053a0a5415383e1076a24bc04d94370922068c70f8dfd8e9601bc3ba8690925f00dc2fb83db07c214fc0f982a7052a0a742a085311b0e24bc2488e1f1b47295c3a586910eea1b3c36386cd0ef236846a8c1d9050e29ae0bc8fac94971d2c03788d5033a1a1436786cd1efe5b3a46ad2392d112266aed93de83e707ccb04803703e629ac2fb93590b4e0614298853f244e14f4356889909563a049ab48998d5a1b1c5ca87350c261d2c34787528fd73e040d68eb0848f1fac52596bf1ed107ce01b853d0a8217dc0f9824705c623541f28aaf11324924388877b2b1a44842584899955e1ab446a83e5006e17dc52b81f30a7a354402c81791d7e2264be34d51806e17dc52b88d505ea0f947204cd19d660ea46034aaf806e29ae2fb877f0b7123560f982471ece46da123c0370a7a17dc0f985310a7e15043a587770ef21dfc53583e907ca2354356824726ee0d04924829704120c3c1468a7908da12dcb8a85d0848f1ab417a83e50eee1d2c6f08e012cf612aca9e95e7048d29ae3bb81f3006e14c429f85f70e963e64154871d14ae0c247094a57811a51d246ac5f70b7107ce1ef81f28bc33acc09b86970bc21d620f9c3bd03e5210e2988672868b35446e7923b068a42348388eab2136235483d43459aa23834028834483e700dc29f85f70a6207cc52b85a7011a210a52bc0370a7e14c40f9808910871ce43a5877b1c263bfa0f9c0370eca14f4298853f0bee1d2c3bb81f3011a116c1de83df1c263b4442185b883e70f7c0f980370bee1d942dc846d0a7a1ab425584cf0ef21f741ed85a7011205e472041f3806e17dca9c81f292a74b2c69f41f38eee00dc29e874b125e1ab425583df0a6214fc343871d0d1e1ab42fb82ad065e07cca3a8210925f00dc2fb8e08921b04e41988f4e806f1e0401b41fb9d6a06ac812403783f653a401b454394b22abc1d18a6a887f2afc53783a314c10cb636694a72f2507ee01b86cd03f60cb438286770d0e0014473892f07fa296c668432d8b9a295c366874b293e0cb423686ad0d220a5414783eb030a396471484e4865b0b8c48680c508ea027c27282a7053e5cfc72c41fb806e17343bb874b03f611b43568f11095e116c7408a5b099e150c2d3935700ce02dcaf38089030a0a1a0fdc0370b9a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xa94228878105c61dfc00480370e961ddc0038633033e04fc10e831103e508768aa819f05c6295c2dc8067043a06141f582ff0d5e20e210eca5705c6169c09684570bf20e4c99d88c683e707cc29f85310a7a358438e41f380ce3dc209fc2a5000e067cae8877707b64f7a003c7811cf204fc01b878114ae0a942288007030a0fac0bc80090efe07cc2dc830d252e0b3c23686cd11621394ae78247194107ce09f80370f020b8c52b82a508a2001c0c283eb05fe05e4004877f0e9607cc236830d252e0874167c4db0ac217f4570421d8d9a1394168835a83e7019c1718a5705fe163c06582471442158426b86af059d04fe3c08e7907be001c0c2817900ea022c3bb8009054a11443c08a5705c61dfc36680370e96087426d88e7247e3d5429f85310a7a16e438e81f3027e4dcca48413f854a11442b0878114ae0024366807d027e02ac197842712d90cbebc895bf068908761ef800702f201d400482a508a21e0452b82e311623d5429e821c800f1ddc00482a508a21e0452b82e30efe00dc3a585a70dce04b49ac8457000e56dcad78033005a04ac9108533065e4f2c123820d2a7e2acc09b861d0a7e16e46b08a6a8c3b12a45378a7f09f645d460c837f20b50cbe1ed83c51b260cbc1a340078f02169c22b935900f20b8c52b812d0dce002415284510efe1b3401b874b0b1e087430e85b908da1394ae782472a7e28a419f82ff07ca0b446a7800721a1187634980670196091c30e8a2109ae0cfc35789e4843b1ddc3c0877f0d9a0f6c5d485310b7211b410e84e4868b354c6f68e8306891a4e23696ab095118762b08d168a674f6c4639144865b59d4366874b148e22d4075867b00622e24bc8832c887b4dcca3543f7a7be067a1eacfeb03723c6219fc33f072f42d47f381b520410cfe706832b0db63984199c1b520510cae84381b520290a96a908008841f4b245d34203a10a3a9c0d68f7680fb19f403e413f85c2547c03e409388e202aa004c0370126573c0048535027e10b4101865b0136048c0ed819c840700240bf85470a6a3e4c0048535027e10b401b80932b9e080c2a086551e5d080e30281dd08f504fe004817f0a82151401b809306561d2c2f5877705c6032c700883680131e040049609006e024c00482e32442032c19580312be204fc10184a5067e2ae401682a52c861144017863314ae573ca3b820f0c6a396c199433f8e961b3c9e0870d013d0cce2b089ca854b024c01b82e30196080c29e832b0012488401895f1027e535404e8025005e11e43198a572b9e163c0ec83e7067e0fa4b0483972cea0c3468d820f054a54fc21e83d510be2952152c33307aa0fdc76182a522823d6415f918a87ef255c42f8c370752300a1ead175226e45b47df916f229e04040b686928667334476385e08407024c01b82e301960cac0049221006257c4238802d0c66295cae793d31162080c22896431e85080e0ec946108ae4a2c253413f806e0b8c065863314ae573c1f081d9027e14fc29885b7094a0f6c101803705c648841f0809d019611c431983c51b4619fcb6a413f87c2295c03393d311621dfc09f872b14d63e5209fc037251e0f12004c0370126573c195874b0b1e17ac3bc82e314ae032c9108633006200bc04e95f10ba20ccca6a839707aa5244309871928ee083c1a4813f001236521eac5eb012600dc17180cb0e960cac3bc85d106665354910809d006257c40178a570b1e019cb2d8e79041e17e44588349027e435c04980370bd60b8c06592210e961de404e80672cb617e43bb83e711ee0d7a199c2e3244202740658471005e18cc52b95cf07c2074c0bc85a708ae3ccc10783330b6e52441e283db1b250cce25385f90d520f141ed834686571804a9d42039b2619ca049c32b04060cac04982e322420ccc2548d6110850cce04983fd000a14ca195c09307aa14d419585eb2f990cae049837307aa024c29a97cd006e0f54195861d07d62ae4367877f02fe169c03c80930a6a1cac3a5877706660d0c38c8a7907ee496a199d421066518761ea853501265f3417180930eee23dc92d432b81260f5429a97cd01261cac1ea817f066e0cc42d38079028214d43a587770e3a0cacaa243d58f02024c9e583d501260f6c52b87390ef65bf41848909068d0f5604993cb0eee024c01b8e2307b6295c171872b24b605e4015871b0377281cb7e40ed87c24f2a049c7810126547429a854702fe051409292270dce15040dd802d05c603b422892310ba23cba1a6c60114b506ee049817f2a3a48c40dd834d0c0a075a1a6c1bb012654740bf923103ae024c0bf8a57037614d42a38145024a489ca8e8f448377024c2a3817f028a0494a8e85410e961ddc7a781bb1ba9024e01b80930f020b8c8908da1069a0f5444c861d0f0206142d38e2d236d1876544861d0fae067c1234a8994ae4f4a3ebc2e32242295c10a96091511187694d8ab907d50f561a687810ba10d363c082e32242024c1a681791af2169c22b84b1236e12a4298853f1ac201643a587772bb6074438e94a1062612dc52084ab0cfa02aa1a6cda10f020b8c1a6892f236d0d3644c81b11b421e04171912114ae1dfc04980370e961ddc1ea8d430a7e14c429e8d610e3a4d8473c861d07ca0d343eb461d9cf2295c3a582e32242358438e936107d62ae430e945b2a7d350e01b80930efe) (ReplayFast.packedGroup 6 0x1cec29383e10f0a29ac3a4890d0aea35f45144259a8be4f4a09ac03707c213b41ce858f07c6149c2cf813504b21dfc5d185e121ad09661ed83e10f0a29ac3a4876307820efc1db819f04b235f209ac3db0b3e0f8c01b83e1026a1d2c39b96031c5244841a9851300e61344384883926061dea268c7370e96149c494890d0aea17e42b084091ba104d61ed859f07c600dc1f0878514d61d243b183c1077e0edc0cf813504b327240a28561005a0d4c08484d0826b1e143a485270ab254d409a93d704b215bca9f90d884b34f5c293859f042a5284a1e88f5042654fc12c898110bd08562b084cf0996573209ac59f0a4e517c1a985d50ac215dca50943d042a354c09a4dd18ae21dec6d8c97b0d0a024a1f1c03707c20f8c3c28ba317650f8e1f18a289767396c86b43e38b3e149c1f087490ebe1dfc1e083bf076e067c6a793d71afa15147a789c9028a15bc0168bb307c604247a14d7d8ab254d426a4d4f8baa4352521c0ff148533463848d7c97271c9c5c94317832e0c5a510c7452d65264634d8990843708cc10d497f83965e323f7c0a30fdd059e0b39492929f1ce49ef4909847e383a281c17b0a0523be122890891ab015c4bf48cb88e623ba42dc3cb26b5004608080108eeb016494045fda10e232c787424b8796092a2bacdb1033d13462688981098e22d43f78ef88707027c2fe424b90b60e0a01bc3db006d04860ed963d025200e2077c055009e3d4201bc03701de04841f08a210f0a1b3c366957314b5048601b83e101de0f04ae78a5a806f03bc12580370a8e048451087850d0219fc3ba890c82430f843a4854702422434309865524290db602a8e20824315bc6a74037849603bc22d836d259a00dc2898073021217240ea8577024215d44a78547121a1a0434584ea86db092c2a2832d01de2884354854511aa044c0848a5a84970f8412585c901de4a12125c3e1049603bc6e881b109aa1ec42ce859f219e13542b88fc706da4022125c3e101de3744a32824b14435b0c3c2424b81de3744a418a5b1bda13542ce8763095a11c41258cd10ada15c45104dd19ba217241f092849ba337441a98a5a9ba3116c6e0c1130a35368e8d691430db646d252dc1d30ae20762522c2bf06890f8e22d851d0d520f8a1a2c0f901b64b5c17640ef868a073c0e580a101de0d145358785076e0efc2cf923100ce1e143a485270142015c449c04912f50d4e084912081df1cdcb6093c12c122914077434587c20d140bf92310e560cc4293817f1b82296c2e58352868b224c96e8dd111260d145358be59dda3d521a2c0671b82149c2ac8345289e2f94a2943458a4e019c2ac8893022e37046d185271b6201242ce85cb0f0a1d243b1806f25b20d142064ddf8d0e19fc2734dd18b92138a6e0c56f0aee076a6d5d44f03d9224e6d588931b4536c63a693c89127144c23c845b28da06c42ae95db1126423a6d5c5c91b45224e7c28eb51e32224c7f548e98d5a3b44257489391261f343e887ab0f725b2c17488e89b4705840ed4da1a7ce07d40a84d95857a3b022fec5fd2441364e23684029afb1c5438c890c9ac71b44b7f947e8ca311243284d519c5641a411d90828fdf0b5c91e424b8cbe1954042824b292a03ba3edd4252b1e24dcae7846d0fb51e3e3c78e1d0fdd353e1df8d43aa3a075a68dd1892d4644e2118c3fd000a151426a8f552b9e040ca4f95bb0caa09f45888623046133468da8cd122852abe5579056977b19d433e82dc826b3adc8489027217641fc83a8095057604d25afcb5f05d22ef268bd0d92122334636d90ce994325b4b574c71a02a40a436d9020846335f484f907d20e60c841184c379f4a1b6c7e84af19f0a2bc48554c199f4e3f4c36d8fc8975344d48be86db22e52e4ea6a86a127c12ae6091950b0616068a557d0390db6418a544d4471ec929e67dd8faf063a3e5a535c75f0f09296e3c283bf24622956a8e81d2948f47a44ae8f329443494c6d8457388ea15ca4c1cdd11b821b6c6ef496392c60f14bef898283ef0174aef842703ed27960899450939752b437149578d2a1a6c5c74941a4b20d7a467c9fb2a360512186c30d0429231eaca8ca49133048c0d1485f9ebe46440db9062817b02f406089630789210e63883a1186d20e633f94530a7e0cb241bcb93171d1f5e34b869915011a4e6d58de88beb17d4289461fa0423d8c7c045338a663b9230ec1812bca139218bc199062e00e22fec6ad052a1a42299caaf1f3a0c747c54457aad63692228c057293e02644a0443d835a3a7a1fbc1a703523b621a6cf73035a3a92157c6ad055d0d16bc388ce865f1ab413582ac865b19d4b9e42cfaaf62534b2841fb83f642aa152c5471219087626b89e4806f116c28e40099f8e3b9c0d39056800f001ca748008800f1e04003845b0b4e06140bc82a50eee0fdc01b413f857e0f3a01bc0070012133c264878108b6169c0c28179069a13b4152845114ae00dc2b0813f07d60b9c73c88b116420c3457087250c3d04fe3c08e7907be0a942288781000e116c2d381790012133c2b084c90eee0614171834d14ae1b3401b874b116239fc514813f2b0214fc29e89531aa104fe033843d08ed001e152878114ae0b8c00486cd000e05fc2a085a7025a4d6409f8b8928ae1a1c196413f800e15042a382a508a21d2c3bb8d631baa3d3a003c00929d2)) (q (ReplayFast.packedGroup 6 0x274e7e39159063e45c249ccda5036e357a44ccef1036e3da2421d2b118691f663569463140212aa3dac00507fa37f20a1c143036606d4781479d84d254ba11cc239047e24e4a8a90f08f2342dc81181b71e2d050e0db81b2823b04740a14151927e0542226d393089a154a2afc1b72049150e02a804f1ea506ce7a5905103664002268d18d201a06d482f44cd88b22c420a1c31f0285101602a804f1e250f563df80008787250c9c68038868b026c44c42c1831e4122126c3d5217108262a188430a860ea41d78c0283e30dcc10481ea8327332c1f54097892a5e3a023c3a309a1000e14c83ea800343543c287490ba6173c04b90ab217200040e781d109b6137c26b8e2b214207ec2af40018006025c1f285cf0ba61e1400081d329aa5d6c8de87272ca219ec33e8821015606042a985511a6e54743878943068607bc1ae40018006025c1f285cf0966174c0d88785039a3c64023804f0326379486691bd1042434c2238feb213e00046a682432a32435a0c9c5d3039a000c04b83e50b9e1e1404d8e11021a18cc06286a11c1e364c20280f78e0204d2001c0970ba6173c3c28749098a13342678115032609343a485d30b9e13142668115032607c426789d301de57bc25981b1039a0f940238e0b21a642ac78c909f1d6a03dc001424d83a60f94a6a8d390aa634dc1a1951c83e304541604193849a0a3493d924b05fe07c4b0340038006005c000844b2195000e7498fef1fb600f47104001a25e00043c887b70006502204bc5cf0966174c0d883c32156423c1a28e1d03a235b478c83eb217201b415f8af101b61ed43ec90251f0a0dfc04b8192868b1e1485585d30b9e0d140e784db214242e42af8b9303f5157e812855f06fe29a21a2c78507860d1485543c38f0a0fac1e1806d29aa154c94683f52a911236087848d2ba50f0e2e784cf0ba61e140e983eb0ba653546a980492a9235f42a94345a11e173c25985d3036235b478c90b9057e036c3db90d31fd605ac3ce907d068a0d2c1e1924a868b41cc5d18239068938ae7e295ce85830b047e2848da6e61232714d027036a3fb2710c31d1b1938760e685d29c2750d48f04e118246026c0d18e11024658cca1b93772ee138462e981a3205638444a38a4108120e4c4e98e489c2340ac4fd80389c1f0fac0c3894c94c71c3c2a84a3b94e2298c1cf8a3a9c1b142c283837693031ec44c04c05ae6629b23d7c7010f5d2d5eb998b5707563012704c6970d3628ea51ecac3113628f26f4c3a118ad29ce5398c0b075231226e8c10f286d36c6043975e8bc308ac1ad45758bc215d26d1c72b288936360b88d8c9b2b115422783fa9b171a4404f97c286ef0ddc1ba808e967b0ec459e4a51874e0eb45284d7d86e648b26bcd59d013637826a9d0a10332065c8de872729aa173c0e78729205600e44a1920d0aaa20844f692308abf3fac864855f21a5353e35a970897cb1a74a7c4047808e3faa5d1d08f04fe41ca595cf1b03723fb258ecbf7079231fa4bec6890e3225f48a2433f867e12c4b444a7d8b965b0c0b086c71d9528ce05f8a40930313bc53e47e19f0e3adc0d390268bc31f841e585e092ef25dc4c0499f848208e411990dc9303260415d82bf1cf526066ca8e7c92ef25dc0d3898105760afc78349819e120af481749779b163e6c15e8ef6921b3b44156826f12c1104e81290c91e32430c20990cc917f423c07e8eb488b7116c90d4439800a111421c8e5c915f08841ad48a990363cb242fc05700ba138a41cc22900710e2e1c5871c8fc32bac1e48ad68f87267c1af47958eb228cc3ab476d8e861cbc45792c68d071e543f087568beb46fc8f645e1879a2eda2edc6c10d4e0984a61876d10361bcc45f457598fa2cac1e38bf48ad70584bac44d18d2e1e8a19dc59d0b3e0cea249c6972571117e34b8e3d296900de1ef8036817b1c241ae403787b602f4386871906be02f401b87650e1a19fc2b8806887c7088c1ad433f8cf21a2c25540bd806e1d943c28eed006e02f422d946f09da1d943c283e12c062e8c2fa851b06a6122c249853f0a4e01ccb5a87852c061cdc3a5839d0b1e15d419f85711af21dec1fd8db0867f158473f8b0316421adc34a86dd114222a48fe8799296a176c58e40bd806e02f47044231ab9e18cc0ee40bd806e1d943c28737017a15ac2b88d790ef61a0c29e84b107f615ac02c87370e9614fc38e8311097e25ec05f83c4817b00dc3b287850e6e1d2c11885690ada1de419f84a1094a1244a48838307f614fc039871d071602f219fc0370eca1e1411885cb0ad22e8c39b83e3006e1d943c2873707c214fc2ba833e87c70f8429f8541145215d472d8eb91b9e069c638423187c2345a10ac12927c900de01b870d0cfe0f6c10a877b0ae2551210ac06707b61c3438c8785077e53fa09ac96d06bd00de01b83e1026a2f9201bc0370f0a0edc0cf83db07821d8c3a4821507c204d4293823107c6117c4bb865488bf15c42b087c30fde0d6a1f1cda30ae20cfa118c03707c2353a10ac2151dda085422f803707c204d43c28a6b0e921d8c1e083b707b6067c293859f07c615646a78a2909aa08c432a86c908562cecb5443e3921a1cec32a42598252253a10ac3e11eaa04d601b813507c63bb432a873b0b3e149c1f0878514d61d242ba825924ee0854a50943c87c704d401b8eed0caa) (q (ReplayFast.packedGroup 6 0x101c380835f06ba055410981cb07f62e0464c8c2d08c302cc5c843fb8b46435420e871f0bf6152408b83fa883b2e145ef8cc508ea32721fdcb6511da085c97f87571186219c1fd86d71a090fee111808f083a11841fd864108c61b7c36e8b5f09e230545e18cc123aa2daa2d1c6010b4617dc8668117162237ca203c94300721d348f4873d0da617b42ab84071cd920aea8e923101065b3a2f6c5a30bee542c73685ec8edb33dc67c8cbb2206324a37dcc470e4634d236bccc313b23432282c8450a091b561c28c768d3b4a44908888c8cdf1a6c130818f1cc2119c05986d485131a6c174825d0511156e45c88748987183c3b643898d6e343467c8b9d031e11a431789e0807704dc3c1803a86d7063c233836b071111d6278855a86d71bac261403b807631fc1b59521026e0dac01d84748c53076c0ec815b2d1d13aeb2e932911e613aa2b1ceb31a5d13e61d083a5169511d623a85c303c65cb4b7b963d2f0601240948945137e2202275c42106ee13aa226c3c9089911d667b8d3517ee342c58e844d831e240a01dc36b2a4200ea06fc73118bd00ee01d836b026e320406f8662870b1cf427c40df81be31dc1c2937b18e50e1639788bb237e4aaa06fcc5f0ac62dfa01dc13706d6037c09b844d08ea33e43318bf90d7209941d48d0d1a5614840c783850e6652d401d96e711861bbc1cd8d230c8618a2325c3a918ae311c68688bb0606063c90896e688eb192c23a86628c9727341d48a8b0cc61a5c3d18bdc889b170c0f1963d2e5a5bdc024812913d5037e32586630e7a13e45fc85630752311c35c82650d2e1b242e181e32c7a1c8c181875b031207640eb80df089a0ddc1a884211055192e32586630e7a13e423ac3a90d2e1e8c5e8444d8e7a170c0f1963d089a11cc23a87c31942056c1148944889b1b242e181e32c7a19bc275965d089919be36496a709c219042768ebc89d7037c072873d084e10844d08ca10446023a226c5630d92078c2e1920f03b2139c2758049246218042fd844c8ac71cf42e181e32c7a0c24b7e87e702aa08a411185628c97198c39e84f907521a5c35a87a30acf2a2c5ee45638a1a056c4a2897089f3372c4df4385875214840c7803b0709130e37c86f30df619ba1b5c1370f020dac67c836b0d3a130c65e8cef18c24b1c5e68ce289870dac26183a9197613ce3418ce08987317462989f318b50dae34e81b106d62f646968cdd142a320c6998d0f04cf104435e87330c1e148423489e110de21b4429839b10ba130c25e84f90c4e158c2b386d709e6192caae88fd14421edc13380d497b30dac34e8663183e316463b8c6d2eda21bc1cd97a518e92e9634b8c0a86d72e945ec8cd50d8231ec684836b13c12f665d28c7f0d3a2e943598c2b151633125d2c69d0cc61acc5ec86970e620ea454594f90e42340a34ec1370d3a33e45d28cf6979b23343059768974b2e9466f8c5d19720ea43414ba58d2e2e9462d888918a52e9634b83a90f462f04115873d03c65bf45d24bc18d2e2f044448bcc8d3b1a7409b4c57a746311a5dac8cd23fa292234ec69d176a315c66e8c831a661cf4b7e822b17f6099468786b70e8e11a44f0886f13c6349262bcc7f19b230ae98d88cd0c1627846854c29988a285c5fb4bb58d3a34d43988bb518ae1b043b58c6b119a14843059292976b30a466a86c1176930a635a8bb58e62078c3b588cd0c1633644f08c31142e2e945ef469d8d3a2ed46408bb50cc6307e1d4869719b6302e1bc8d0c976b2ed45eccc5526362334305976d18d12ed633183a90d2e1ad43d18a8b176a4c6c46691fd1cba29225dace5d17851a7634e8bb51816316463e87230d2e53dc6364bb58d3a078c5d28d1f07523434290818f06f200ec60f96e917951a7634e8b7f98d253ec3918c068d3b078c5bf869d174b588ca2d96e32d1a178401880491b620f14a8e9221048d2dfe398818f151647245da469d87521cc45bf8a170f461a746154b7f8e622f6c5d28bd90d6a2dfa5f2c3af07522ff25ebc3a918012dfe1d4872317c927c6290846713e11fce67f8bd718522dfc3f98cfc8ccb063c37e86650b593a269b6895d11c11bf63aa88bb2522063c2d685ab0ce21bf43ad4141828204ca337c66f0b5d3a0637887fb118652d231cc7230c7139fe294938c9cfb1b0c3ea43bb8776478242ac0fb10aa503273dd64706c939e639194fa9cd747441ef864880ff1a6403f4be389e22f8a43ec9bf13d519ae0c7887d0cd65c22337c7470cdd27860c789e09cd30f04bad4e618a425c9a502c70d1409397639e822b2df9276620889d89cb31a5ca7c4e5586120d92728c1d3099e075a71ec5cf21a91a7e0de869f26ee510a717d02903523e22716cdd5054938ae26a8765048d38a633087589c435dfc08694d5286d27d64fa914c9c3b45ec2a08e0e95cf406c5738eac9c233de475481a7202d383e856850f1d6d381e85c8e07211d1f0eb1e87c29c17013c1e745318e3a514c29884ae85870afc16191129b27364c8b44dfda0863ecc0d38ed292c325144b04d93a09a453c89b8fff21fe01944c34d7d9d9a3ea40d3903c9ac345141e24d539c5242ea6a6cb27026934e66cc8f82986b114c95e8b10980700141fe8d6097475d9c9464a69849e0d6a502c7050e321c5c502496f964e0d7c09a871b12dd280604580830a35210674488411d75) (ReplayFast.packedGroup 6 0x88c0d28c228163537c2e181e32c7a0e1405840ff826e00ec16980af29be04842808461044603fc61742238b86078cb1e8222815f0b4c0578cf90242198a057c03b026e170c0f1963d015e088e21180e90c921b444f582f7241e11cc28684e682430b4c01d81370242088a113caad2fb5069639194fb29be2f443318b792c3233aa07fc9cd01a612d41fd40af826e00ec68694df188e33e45fc8521274a23043918741096634acb418307060a1afc9d288c310ce1fd445d83af0e82198c1458a13173a1a5c12e82e92e3e0a244c8912d0dc602bc07f844908d6168a058c41d096633e45e88c23137a27045bc86b50e461f7c1748e4508be230c32084490fea5c840588165032d04862e181e32c7a108c07481a52c6e089c0cc8121084e37aa111c13705a600eca6f8474832f1cf43cb96a72bbe13ac2108223032e056c46e44eb8e7a5a9caef8427107111d62e181e32c7a1b24259847509d613ca2d1c78d10ad140677e94fa89e72fe473c8bac89d71cf4309837b03621ae427594fb2e121c7c0c48a4689d71ae439e8697188e1bec5ce83af0fbe4ea412e82e908be230c1e98e450fea20a422497212f6a140223ac5c303c658f43648bdd185e1f7c46187f529be2e0cb9084eb19350b4e09b878105a510761d783b116850fee8f18e9717010f0e9fb93bd16c50b4e01d813703c6537c16983fb26da0ecc9d3951b04b627ec0c483c3083a11d41d884f30b461a5c3a88b9929f62dda2d1c889173913ce1d88b6e883b4db412d93a7083a11d623a86c519e511d697f88ed08ea33dc23485210b5e21bc43889e311a65c1c69244758b4632f220ec663274e4bfc4768697296a22ec948841d08d25ca444a441d8d2e4e9c476915119b50f0e1e1841d1a150f0e9b6827704f24e9c1d986630e56330c6868ce126362f7446887f51706275c14485b3078602b42f58e1c87f700eca6f83fb08ea2e5c279862508d21adc357934f0bd91abe62483ab173d189660e83ab16e113ce1d883af0d2e2d344448b4088eb00eca6f83fb08ea33dc65d868319f102c6a5a88c30fea0ba4144805f08be02c40fe964a88eb198c23a8d352e0e2334305976d19b111d63318697296a0de445d91bf2e0e336a1fdc3fb08c22e141d58c3088c30ec41d78b4487f70fec6718cb309e633921fdc6631a1a330c98d88cd23fa0fec685440784e619a21fdc7df185d0b4e01d94df05a64db49d3951b04b606241fd876d08c10fee1fd8521080e11d423485af10de21c443388d3263618946998b9f17f6279c658462587622e7223ac475076233542d1cd4f19b911d65b68d4f16e5101e3318b651a9e336c1bc8b9f08ea32c21fdc3fb080e168c98d8d0f07622e1a2d1c8d110ce10745c28bdf193a279c684441d87622e0a203ccc507622daa1fdc66311da1bc420e8b650e622f741fd931b29f2234437588a519350fee5b28c8716d61d64b09971e85a704dc01d94df03c60b4cb6c83fb2562091c467817d03250feea6f839d07f6101c67d8cbf19ea309c64b8b7d10923a5a203c461108a4b0435743fb87be0e741fd84070b4634cc66b93b506f1168e2908b6519b60de45cf8cb51961101e33187310a421ad477a92b7119a182c968976d19190fee33184070d965e7c36b42d3826e00eca6f83fb05a611843698b9716ca168c2f683b111122df22f6cc2507562dea2d1ccbd07622da2230cce316ea0ec42f642d3a9be58cc0c481e305a611845cb8d4f0b4618942f285ef219a13c4658889b16cd189670791d11055168e66e889b16e51186290866316ca353c2d1885c85a740aca6f96330332065c0f1874d0d662e5c5b2886d0e621ad43ab876b0bca17ac2f788d11eca43344339231245a022c03a83eb00720b9c66586df04e64cec32087090e2234dc9068e6d26c60b4c68288c70c4a13c4230486d9a1e226c5c347578e621ad4707876b2a3a48b441588d103b60fac139933b10ce0b4417387110dbe530468286431a051acea6f86630d661b2e6878cc7193e3a045c346b3a3a21b5a1fdc03b0312537c1ce83df07b60e3c1fd81cd039e1b4c3ab86630a422d942d186b30d9623b4b84885d973e32c465a8cdc8eaf198ca8884068d971b2c17043fb80760e3c1ef839d29be06241fd87570da521166798cb9276a22223abc6630eae2d942d186b3292e23b4b848b9f1962337423ac47517f51d5e3318407292e1b5c378cbe1198e327c23a8b868daf10745b287310d6a53e43918c2e87f700ec09b839d29be0fec369c76d0bd91abe5b286af197a2f4c64a847516f51abe3ac88c30fea1abc5ea8c972e3e2df2357c68317823214b8f8b688bdb338c6598b7519223a0466f43fb83c658f44be83df29be0fec2f686af0cc51b1666a8d330d825c22357c39d03122d942d186b30d9614841c781890e9a1abc34884630b5e21bc3fd8d4f173e32c43788cdc8d671accb848d348b470de42d18723183517b6331838f073a59042034461990e02cc5b544079a0a101c6878cc517c63272203c407174a331a203ccc317c6326a1fdc19903c658f44be838f07b60e74a6f9633032e062441583fb080e1c7c1098461191217b45f98cd51a661b149a745ed971a168a230c8ed16ca168cb848b9f1962118462445a38a420de4a7d89af191d0fee0f1882b033258f44a18197007225f41c7838d07b60f7c1ce94df2c66)))) (q (q (ReplayFast.packedGroup 6 0x74a312cd4b1f220c747d545f9808e094c2df85f5a9aa1e122f6cb5516ae13d45a845dda08a3edc0d38ed48b9f21041408f8e87c7498c1f18dae8b5f156c0cb45a383523dda078c0f1032d0cfe024842f089e498c19f85678cb2300a2add02103523e02286ce2f215d14063b38f650e12026cac244f986422e3c30d8fb48983130460744f397ca3072275c44f0a35139e0c085f884a7011c12982318b965484b5d81570efe1e04b6186852516058439b81e107ce0f8453e81ed06b62504a2f87090e3649046c182310ab212c42dc42538b9658f40b097d303ae094c4d996bb0e6e5e0c024815b2c8e1dba26ed04b1f7a069c76d44c18bb2303460844bb8a9612aa251d51d0a9a152c1af807d0ea5034608680d129210e261c484a50946154a23fc1a71f750e26a7e809f07125842211c17b26690eee7cf8ec5034e40d2011c6ad00450e264a1826b0d22087c24882d3acb6154a0cbd0cd0eca429a058c4fb09b901ee27a85df10f221dc30585f480c3288cb83404780c23cac2ec806100f6011c6708c231976198c23486b701621dfca6a85b70b9e0e741e083b71cde2de462f869b04c20c0c40c40b18cc601ec02382d3192632ec27a8ce119f2288c43491ec80f701ec03081970cc630bcbb6887111a65c1c4fe407b80c21dfc05885d9008e173c03081970cc613d403d820b19020e841c483c11cd248648b9407b832e02c4a0985d9008e173c1dd87310cc61adc3b588cd0c165db4468886710a613d42ec85131936398c232807b0d32156a1ddc0b10bb2011c03094d50b6e0f8471e4197832e0b4e3bf8060832f011c60d8047016217640cb85cf00c2336c169842318a90b4e2ec83b710fe333481594d504262dbc1008513191644220cbc047198501860308c2300c23114030847f008e0b4c0cb83bb185e5db443788530cc611a435b84f5097a104461f43bb8d8e1cd45ca8c2f2eda21c4462937b18725db443888c510de184c34b94b500fe2e9c1ce83bb1826301c81589fb110d065e0238c1b00c3018467b804700c232ec1698ce109764e9445d92912a4a0624bb484c1032e3172260d3a5147e22ec5bb92912a4a5da40c4920518b9018623f804700c2130416984e71a165db4437885309d6198cbb68873103621bc433885308d21adc27a84bd18fe103c1d088b116361904333974e89cf0b4c685976d10de214c27384eb8cc611a435b84f5097a104469444e78cc6219c42984690d6e13d425e840f11621904ba7869b29be2e6a260c04705a6018433184bb875e120634b84f5117901860238cd9008e01849d288bb25220ebc3918cc30cca3152030c663274a22ec94888c30fea0ebc66188eb031248149608b6f178e0184666447f808e35d4169446b879222a4ba544238742108a03dd70711a61e64468886710a61fec3608481298a11fc03d92f910f6473444b844500aa090407c8593267d118627a84c0889b0ba422f428b8d6e12ea023d521008e0a2c2738c2319f211345bc83ab2d9a338462f818f131647fc676838517a1113667c8b79089a33843318c5f1926063c35a84670c5e16b2226cb79076e5b6481582131926191c675428b808e0a2c273844d016211ac2308c2f08d70eac1ce8b8329aa1fa45b1444d889a02c4023828b09ce30bc230c5211692198c58786b518265b34280444d8162011c14584e7089a198c35a970711a2220c3fa846115162d64639806113ee1b545dc446193aa27445c18c69064e340a226c3b72056084c331970711a61e64a6a85dd0b261644b8388d30f3223443fa888312ae1ad4b6c844d0faa4d3c4d18b63134e3294338846b27a2473c32797b7269511365c18d030c8e326a1ddcc4507622d221b5c4610a42277a183c3a916790a2e02384e7188e082c1118d0d19020c1c5ce4223ad7a27ba06fc93709a9011e06f89a90446537cb97828b008e308a145c6632e0e2334305828b0e62301c27597b1185d0a2eb8388cd23fa1cc43ef84ea8447037c4d494df14e65cbc14582231902192c69a40df81620eec279972f089a198c06f8c23074233846498bd10d320daa06fc0df1896288c955444d89f214342b38c2d089a2eaa2b3c73107420c0c50b866b17b514366338c4d1cfa2eda27cc6b509f214066038a8b185d13e635a873109f2285c2b344f998d21f5462744f390fe35d2023c66318be33dc0238bd089d730a463f43bb87765cbc67c8c47195e320418183a11a1a265c5fc43bb84da0eec273cd75016112d649091c888eb449487483211f4d118671492b688470c0c335441d883a17b21fdc30b09f23022185c3ab07420ebc5ad4307860609840c78387104623aa182c6af11360ebc5a6428b98c633ec6138ce517aa33d4132869706061c8c0c7875a844729cc5dd8bfb17c22ec45fa94b5031e148449083030e4619b20adc049164e068c0ad8134834b0fe421a4197a5822f3a0aac0c92ee6032a058c1370f0602c2090c1d72a3a38aa058c0af2a420b4a057c137007602c405740ff8166119c46d40b18616078c9b683b3037a09dc1b9970b24f60faa057c13705a600ec0578d3529be39ac0588663188a33dcb8388d1110603fc5f78b3913ee2fa207fd70711a2219c5cd8eb3132102c63318cf70b86078cb1e83110e7a05540cb86411cd6537cb8388d110ce2fdc4c88b9a815f198c09b803b05a602bc07f8ce10162) (q (ReplayFast.packedGroup 6 0x427c85c823f02b600dc6ea8671039e495409781a30122359c78c415b84a604843c280470ebe02a49c84121808e00fc1ed86010b7e0ce207bcdd12c8a0f041da968f009205743c285bf0c0214242888585060e10ba01fc0a9008e00fc09080f703f62bc4a8e81d312e6173a07bc1210152056ca858f65007e2a2414f828f01360f943248253008e1e1428086a1006a009c0ae80f682b700fc09086490152094c023815b1eca547491887850116149cbad94d50e4e332c2a8840d030201242c48711267500fe054803f02423d9435781fa824300fc32480a904a6011c2ac841714d6542c0bf8dd50f0a05143a4812524aa048220bc5592a3a19240548253008e1e141ed87490ebe1d8c1db85270aa218bc0e989730e7e25041ad82b90106105c95e945b24c518be2938551140a547409181a30cb25f4a2acc03f0c9202a4129804709aa18bc5358dd50f0a0f6c3a48763076e012429385590b3a19c42b7968928ca1032338c4d5009219c2317c64905df02a412980471a2a1e1201fc6490152094c0ad803f15e21e14077d4d52eb6055201fc15b008e00fc1e095cf0c5d008686680ef004100fe32482ee80433c6415f90c91f0a434c010803f2ca91ace223843b23451abe91683ea82b702a432482530f0a056cbad864904a61e140ad866a8ce31abc0234649808e16fc054859b0c110a0e8558f551885056e02383db1b5503c624d8d89238a54d44f6802d028a34ea054c0a901e2011c0ad867105060f94090864900921abe0b0873f0f850a0e338815b015203c409086490ce2056c3ae8749015203c402380492f0658f4141853d02c21cfcbe989550ede25ec2c6834b2a321a7e1b88e64850758f40b0873f050519c60ad875d0e9202a40788047136616bcae7816106e2075cb47873f00dd19b63b283ea8cd75354b19464f9b3234e40b58f608b5f076c0ec815d2d1d10f621e85af235611148cb424f87b6093c81582108c6f4df417f415b8c92056a2f6c6470db60afc85e45a390c21e842ca804f1e2d156e2d190148a2b156c85344498a2a3aac61d443d888e11221fdcd1d0c6d0c1e2c2805d0e76193c0eb4283afa610f20adc04702c2056a0eec3fb06160c1a0adc2530f0a17dc07880470b0a017405497d303ae1cfc21e40a981e2094c02383e10bfe1e1405494d5126e5c1490540a9808e26cc0ee977504a617fc3c2875d07c2078402380a90a4e5354a288d450aad02a60ee82530bfe1e143ae87610e920f841f4804701520dc47b3873f2d1102a60ee978304a617fc3c28761042606fcbba874907c20fa41f381e101e2011c39f815b06b6573405380a9186a535492685ed16ae04dc3358c2f0506306459f8b4d106e06b4425466b9d160eac1d084fb169d17b64fa828517522d1a19cc73f06710776023816103b913062f684c089d7163416ac4cb09d5077602380f103be07841f383e907c2094c2ff87850e921d840ee873f136607b41ad83392b9a1c64096834b04420aa420b87ef05a9199e6388dcf0352361a2fcc73f0bf1193e04d843c8c9326cc02346378c6e4272323cf0f0db63c7231bc16d1f0511262208449233917e604d89b3087916be221844b233510f6bc1895902ba068a1f1c051009e3c0219cc161280607b2111d0471dae069c7dc41979ef605bc854405380a6013c79140f1808e16fc2e4822301e2070c2fc85b90982388c28987490eba149c19c8197013650dcb19957b010a35e434f88928673011c2df85f90a4e16e43ae87610e9203c41298541245a18da078c0f10bf224dc02385c90b7e144c11184c10b72094c19c81d32a3a16ba19cc5bf0b721d743b08e2307ce0fa4327859d0ccd03c611180470b9216fc12985f90b72130471185130eba03c40e381df03c20f9c1f483390a820f8a19cc5dd0672363c0d4843c85df094c3c24223808e16fc2fc85b91c461d243ae85270446070c0e782ef013658ccabd8e2110fe0fac024864685df088c0e180470b7e17e42dc85c90a2619242a082ee8c93011c2df85c90bf216e4711875d0446070c32483e50a4e1d843a482530cd618de918808b039a17242df873f13660d6caa282b92d12012431b842e8cd7011c2df85c9038619241f285270e92094c10f85570cb307342e485bf0e7e26cc1ad82b92d1218dc93146498a260fac91682ef9bf2065e3f581968447011c2fc822307d20bbc49b862e85df088c1f483e5008e16fc2fc85270b721d843a485c91c46094c123951d0a82074cad3835b05de0ae2111c0470b7e17e42dc87611c46088c49b86490b3a1964333c5712af60facb0a93ef2c4a0274920835a8cb30f9c52d46498bf2088c49b80470b7e16e43ae8e2304a619241f5864f8b7e1724327464987ce18ba111c0470b7e17e42dc875d0ec2388c2e482530c9215c44dd85410b3a167c29e824703c20f9c11144f98a2637e42ee4223808e149c3a485c90b7e094c4d9835b164e23d44728b110696243411184f88c93011c2df85c90bf216e4711864907d6011c2df85c90bf216e43ae864904a6193e0e381df03c20f8a111c3ab07422d5c1118b5116a601ec5aa464b82d2053a1f1c5270e7e0ae44a083e30aad192628983e71bf203c2323c73f06ea25ec3b7867f1b5917e602385bf04a617e43b287848bdb0e841d585ec8b9f573c17a957289f314cc6be8f8f0b9e13e46c9462f82c2) (ReplayFast.packedGroup 6 0x1c9c004877f0baa1d240cf87650ec216dc078957b041209ac1f281c301960324043802f005a02744ad9343059d070e2db957b0e4e03c400487db0baa1d241b881c30a7a4954465823d013e25b211ed5e12729070e004834f0a4e17542ab823d0012070c2ea426b8012067c0a7877f0baa1c9c10485b70ec21d9429387db0aba0ce4135810d2ca2031423f82fb00621b2419d85570caa1034286843704860a944328790854b0024137ce5b0cc509ae336814e847b595c043861c841316dc0aa83710a96232c2a087610e4e149c3a4951d2af6070c04f897a838713647014185806a00b4273414f8012067c2938185029e0f6c0fd82470b72547499e85410a9a04943c287370b8e24a42b38588829f0614293855d0012067c0e183df03f6091c2dc951d0a82152c2a687850ed21d2c39b85c70ef2162402e8567266a24a4045808901060594500820903ba0bfc5558a992bda10f41aa82b50012067c123951d1bca15841f190a507ae209c3e787a1029e08f47ff42098d5a128a0e1c1850a4e1574004819f0386427c0fd84d5078a547413e87850e961cdcb01877904d61ed415282090b1109ae2898d0705e6292c8664209940a0824a2f8a01028a4cd4019854f042223a2104cf1109523b44931950f2b91070e0c285270012067c2dc83eb078a1ab43c2874b0e6e1de40e1856d0ae2150429e853f12a624a4593896f04de1d4a0e1c009033e06141f583c50f0a1de4b01874b0b72070c02c951d0afe38441ec92b3043e0fec11f826b0b2e104c104848b1eda0cbc4728a4084131a4c959861f088e0822209c0590e96149c2a4840912f50826356827d1d0612ac768834b1d0a25dc99f41c38012067c0c283eb078a1e143bc96030e6e1d2c2dc85270b12159c10481c304d71ab478f82ad0d220d2c23892c501e5070e3c287370a4e16241e2859703860fc46a641c38a4e070c2ab42098ace0174356854d266a280425141858a4e1574004819f04120f941ed826b0ade15b42b8859d0f0a1d2c2e38779284a51b42b0818515e2151420941858012067c2dc85410a7e12940c281dd1b8a524438e809f26e607e40398315148106160c28009018224fc3728667124a0dda135c20907b60f942938009033e1e143a587370b8e1de41358af1140a547499e92610b1200cc016854f2a5a14b428880c50a2636c4141452d83ba42aa288c0c128b248ac7d0426b8012067c2dc849b04d654742bf83510c7e0fce32a82cf8cce198a135c5270b1258c40049425033e1584293858909421294167826b24420774043808501060b5428694fd11ca1c2438f836512f225a472d8b2d15d62c4c5c686fc85ab153492c8dad06c909ae060826a859f00b499e82d484d7149c2c4805d094a02fc167821f29fa5244384826b026600e420d8376859f4cf42a68033024a1c74a9689dc841308241678383806e198a167c7850ef208241e296030e6e1d2c15382cf140a011c04f83f30aa634dca8e8d80859f0f141538e230922030405f83830c2a36a410f951d09cd0826004819f041215bc2b8859f0b3a1e143a585c70ef251b41f582cf0a022bc42a385451c024cd2104c009033e1e143a587370b8e1de41f582092a3a0346578821f01a216e2104c10d0a4e1624915850121560824621813d09ea4332280c5b92a8a03420ccc96b033200e227ccc4d19560f245df44f382c21cfc4d99783015113ae0c087110b11037e2dc80de86730ce484a44e78e7e04d2136c26d26e51306309873b0845125e5c182e917b911fe3a48371021a11fa247c48f035606b47b5448f9d0e06a474d434d869a06a40d58e90847b090c11e90ec88ff0344b2b415b9fc2056c3e444558d5e3d921f9c48f07e5112e834882d211110564da8415171d10968a5903f03563b3a20bd483095a252c8a242f3a11e08fc45f82f3100a1f3c3258fea86a753342dc4339acc23de218bc71b0b110c1e3d4897a85df1cfc14342d5843e155c381809e82db05c40b68fb8851f03e40808f3c84a7112c221916c83db1d34b6341c38e1236020aec5411c561e120adc44b088a430209ecbe51bd213ca023c295054e1a4201fcd5d18790026004803f02f605140928d6b008d048601c89550849043e6218aaf035230dc7e340a98b0a01744ac400982ba00fc0548253008e1e140f083e707c226cc0f687090ece1a8435480cb021e279409085c90386002426084f8824307b438d873f02c2139c2c6410f82ba0bba07bced908fe412201fc0a9008e00fc07b8121021e547409e81d31ca20d4a09ed51d14aa042416a95571402146c0a284550a5e16243808550821f048407b803f0152094c0238af109aa043c09e91210f0a17241e09668827b00fc05480f702421354a9a8552824303dc05480470b7e04846a18af0801f434c09e8feb1e32003c83e40f7807e094c07b815b246205742fa89ec82bb5334023415b81ee00fc0548253008e3d94b22810f051e0c1c0ad85c9245651b48908d4900f214b429783172d1d056e0238253015203dc01f8f652c8a0a3c1838dd1092e043c0ad91211196043cb22963d062e5a3c2d7815d0a5e13aa18bc31703790c1e38086a10f090a3e2df860102b758f42fc40f7807e094c02381210f0a0edc07b951d2462048c50081a30b925f4a07bc25302421e141db875f0e92011c01f80f707b60f7c05481b1211e))) (q (ReplayFast.packedGroup 6 0xce01995cf126e563c356877104525cc2019cd6509ca33c441080c48043002403285d30ef21ddc3bf8d650ba2067c02983db078a0084023808d2a3a00ca046c4d7099e0e74959895301be1ab43ec88b5011a36c404e40338012174426d84cf0ba61ddc077803312825a1cb5340ef8e0a1c5c0028c0307fa388c2a84033801217442678ded09ae136c1e2827d0ba61de43bb8d65033e1fb44a0803302ca1f64711908f06da341c866823d0d66247c8f596870539011e010800900ca174c3bf8053078a0f6c1ce87790eee35942e8819f0ae6011c02c951d09aa4acc4a985b90d5a023404e8db12d0e058caf980350a923284b6285071621027623b863b0992198c36d861e811b195423b8563026e198c36d86d91179011e00480650ba61dfc02983c5004209f41ed85d10966067c2b080471c224acc573823f148a4bc2023c00900ca174c3bf87770ef2014c1ed8021078a02dc0238b95033e17442b9808d06b62504a8c808b27e1023631d84270269011e004819f0ac2174c019865504de11da019c08d1c81008600480650ba6014c1ed87771aca008402b8099293e185410f951d0269008600480650ba61dfc02983c507b61de43bb8d650ba202dc04e8021043e011c0778087010a020c01984d326ad00ce0b1803302565372010c05307b6019400485d30efe1ddc3bc83c5016e02741fd82a705420a542e88d65033e15840a88613246e011c71184d3098a423c85c8d55004105462e9877f078a02dc1ed87790eee0a1c04280ef01e31c646c040ef854e35940628046813b0f1415380091aca17442e9951d013a184c5ca8047013e11cc09a40c5a732595a04ed51d050e0236044894080a7002403285d30eee35940cf83eb00a607ec123854d0a9605f499a956123f63e647324053801201942e9877900a6573c04c81032b1e1e7413488ac80a7002403285d307d61de43bf8d650ba2067c046951d02ee0d44578816305b60dd42dc84a509361244019802d043e1a446b684e52a5a09ec4a4827d018257a449e84370cce310c0cb801900a6267c8f5408d801201942e983eb0ef21ddc3bf8d650ba2067c04e8613172a023457885b9094a126c59d809f0842109c06296271b4103164a1803929fa1c24099408d8c2600246b285d10ba64cf40be9335006a00cc016854d0a9e14b4a969459018a0234042825702a24d5a062c0c50cbe36c422e8fa0818b5a9c2648282813b00240cf809d15e216e424d8009033e0fca04ec3eb06ea0fac99e81250a5600cc0be82d506ca591c05b852c80cb002407783e1272e4a741f483e700ca15bc2b685711c76060c0858105013a1dfc3bc93570012067c4a08e4111ca02dc77781dd0a7a03da04ec0ef0012019471d81050226042c03985710ada15bc2b483e707d24e5c1f0819f0baa358c67882091a021e1439394d5084625440c2936127a64f5c10e815c80cb03bc1f383e900124a741f0809d0e6e1dfc2e38779018a03c447b857f01ea04149ab8009033e54740e1929d1b824e5c2ae865d00ca0d2c154890903ba088c2ee844710c90196004819f03860d747428313254216e4011821103ba01041dd82230bba05b47c78977088e0044032879e81e3002494e85c70e6e03c49f696dd0bc20682114c79d2a290686018842f034103c60628009253a171c6e087370e964e5c2ae80f106be0d6c11487090e3613046a3951904a9043e08780f684ab00240cf81c3254216e40118211053a077402083e30776088c2ee816d051e111c9ea40f18e6e1d2c1af87090e361624931871908464bd2062c0090a06042c47b80f10b72031401891a881e3171c004810b135601d447b85030e6e1d2c0788613027f0d7c384838881e30024a1280f1272e3902078c0b705c209d4b08409d81de0f9c1f48009253a4e5c1f085d509661e1404e80f111ee16042bf8965020a358ca6a8209027e197c9eb413f8012067ca8e81850386197457a829d043a0d341dd8dfd22f23b748ba8f4102da111c027813e843b04dc72d88c7106e13ec0598df684133d9c7ba84e48387123c6be4185801215d40c240f181de1e141f389a501e2149c4ce873f030216220d0c31706bd06165ab8dfc82bb0d346c9409d8e9200242ea93970fb6042c47b81e900ea26949f780c50d56476c017802d013a256c177414f8856351a078c00902f607a40a28073030903be004819f029e1d243bf85d501de38aca8e852701e20f6c99e81fb0e4e00d4013802d02ba0c1c0d08e2b0efe0f6c0fd815d267a04942a5872707ca1d2408b820904aa15e4ab0869e81e300240cf814f01de38ac3bf874903861d943b1875f01e215bc71640f18012547429385d50aa203c410e423d8caa2eca10ec0090baa59bc0c082098a4e547470141c3829e1dfc0778009033e07ec0ae87611c56149ca8e85d50e920fac0e1810709b6137c10e870d0b11070e1f58009033e053c0778e2b2a3a1dfc2ea81fb0a96232c0ae85270386380c02e857d041201142734209999625020e1c0090baa067c0fd854b1196149ca8e85731fea0bec0e1805d09cd070e6a382ee8343136c70140f18992380a077c009029e1dfc2ea819f01e2070c07783db0341070e57883831a29068673487270e925474077815503421d8c0e1856f0b3e25020e1c80d0a4e1544502840b104a197c9eb82ef0da2027c27340f1829e) (q (ReplayFast.packedGroup 6 0x91c1ca87090e220c6499a933d0325011e01083b70f0a0f6c03883db000238441ef92b3047e2b9c01083b70f0a1da403e837b07a6209c4098663008e0fec1b7407d800200848e1807d2a3a00840a883db129d054601083b70f0901f6000802100fa470a095c3af1d5d01f61f080010042091c1db87850eee0f7c1ed8779256638445738247076e0ed426a874d00124b04799894f113a19f413c951502564c7407988b50b8e020c2dc807d2be504ae44c92f1036e0afc74c901305020c84599410d86563f72053c3110e7e3602020cd3f1b8a06b46bd403f9cf60d7a000c02100021c64344839307c2000438c868900420e4c3a6870d000a0ff41ef87050e2e06f470c800f8c2619547324001804200240078001253a4e5c01f877f0cbe17542e993d723a2478439f88b3286900fe010800f000201041f3803e8083010446f403f801200049cb961d00421e1494e865f1c0a04aa000c0090002455401080a7007d0106b8e8319267500fe010800f008200248f0943502520f9401f40418012008400091550082029e3bf875d0722174a020c00f004200043a687850b721ddc02094a52e3a0c64037839300fb152403e4041801e002401080010f0a1de431586930b720fac1278777245a080c02082a9059645543a691e106220dd4053943512ba21ac08c8129116614fc2a4836500fa38342e8855d1a8e52cc793810d172e3abc1d783ab17350436120864f02b50006007800100424744004802102a20f9cbba929d021a53545d14151801200843c283e723c2253c09fc0a71e9904ae44e894f045a394c2bf88b0822f06f4a2182a8821f0ebc1d88ac4821b40ac9cb95db011b0d6ca88822c8003003c0108f652a3a48c4a85807508aa02343bf977929aa1c9c0008ccb26aa149c275933a811b00840078f65245a1e14038d51d129d003e1f0800f245a547401083b7007f253c3c2400f801200841c6838f076e0ed41ce874d001e16e41ef83db0f0a1ddc3bc810f03e604ac2e88527125204342a4871f00121744010837b05c200fc58180710afe253a038c55d0012587410980711162112433184f51cb62b542f6909280e31da4004961d0426010432093f1086e01c40468adf163e2b2c96d8b2880e30fec6f68009216a42341e98239104e1e842d180551262248c4268916807f152400485d10aba1da4b0e85b9042611e40c4802106f606bc01f81290afe0674048807102a21124046c4f5026d01c64ab86410caa4fc4311843700e21adc04684f50fe65494437887110ce231436f94b51715023635b908d0dba228430591fd2a4a52d45c282e917bd01c61fd8ded0082354420287a100e21edc41984191e26422c85982bf01b100fe08b8707011a205c09f893d2a3208bc01f412b804216e4087846d03da04342dc849f09660024b0e821308f22084331812b02a310f414e83fb1bda11240a890931e1e013c22541518db63c742f68e0b1d7104fe2fe81358db6395a095c0212a32227201fcd9107f637b402085fd102e04aca0084472bb21e9c01f82e907a104ae1fd90b7216256843e28f7d1fc629940b3410f8932122c0f64097a7321392007c021076e0ed43c283df07b61de404b800f021b0964b8e400f9bda423c84f823f004242e43c280092c3a0e3c78c811705c20afc08683fb21723c6415f804f219a1e140048553021e174410980410022435c22c968727e22c442bf824d001d043e15f90cd0966013c8698447079e3ad204bd08f004242e43c28009071e529478c82e1057e04342a98021012e144c24a848903d9025e00480210f0a52941c7874d0b8e131404b89ed2b8e093456c410d8b1e04340238ad6821b0934aed90d281df429471f8fe081bf063c57640c587fa001406282e281a30ebc1d48adc818b15bca29409d8ab64212046c59f030d019651985b880a7231c27d81368047008c5764047806e001a022c6ad0a1659bc019c54b2d89008e0c78b14804300240cf802107c20f9c01980650ba61dfc3bb83e9008a4a749cb802303ba0eec00485d10ba6197c32b81370cc6255c36d85dd117a13249ab85628047002423d9397008e0aa4004929d272e067c2a995bb00464b340874047804616e2022c17b2a3a2502019c0210012019423d85d30ef235942818033043e0024085937327de140ca4882d280670024010850300ca11ec10f80090042140c032810b07ce0fa423d929d07c2174c3bc87770ba2011402392cd006606042a940478a06067c6b2810b11ee11442e89399017e0a4c02388590a2225ba023c0bf021607a403a8134808b008400480650ba61de42818d65021623dc0f4807507ce11ec3bb877f027e16e2010c00900ca174c023802107ca0f7c00480650ba61de43bb877f0ed235942e8819f00a607ec12385b90a9654749cc8045099e5b143568354808b11e4004819f048e54740fd85390a9615342b0808d03ba42a46e2933524c21c74045807519960ad402290a52d0e094c04e84c90932282c520409d896613946f281f708620fb41eb8827105220d43dc83ff01b63cea046cde10d5a165c99a92610e3a0a3415896c500ea07e4264896080a700841ef800900ca174c3bc877f1aca067c068802107ca0f7c00480650ba61de43bf8d652a3a014c280852c80a70024aa2829f021a3594b2b93991f89008600480650ba60084023c0070cc5) (ReplayFast.packedGroup 6 0x10d4a94816d02b62a120b6c5e5030a036c04c818702fa47ec19a86150c261c5c38685870fca377c21a952903260d8438c816d068610720c9c00507fa55e4732417d8bca05248fd817c830f061c14d41858bca026406d91fb008205f6aa08e7682db300c00283fd0c264e040b68e39118e328a04cc0db043e549c2f28185003a54742d9809902fa0f943ba417d803a02646ef83eb003a026438687170d1219dc30986152af20aac0be4185866a036c10f95270bca061434486770556061eabc9544830b1c5c38685870e321a241cc86130c2a573c22b8ddf03aa10d4a948ac9143a2c2457280f1031e369a06dc185043e036ca8e83df067a47ec3448677055a00141fe8e64830b087ca9385e50e1a1c5c309861501b60074a8e85b30132377c1de817d83b2032c0b98087085e160a0bbce35000a39dc6ac8ae91bdd05b60028de30c3638e20b3c167048608dc6fa41679c4e08d46ff40bb94a6297c52c953709f6399a02ac0551c9a02ea0aac34302a905966dd8db9279a2e3a0b1c617283505460a88dd280ab01540278d6882bb001422084431cbd056e65b8d7282ab5474aa2415182e2370a0a4cdc51a7e06ac6d2413b8bb216fc01d413580f201cc28e412ba4b607ac1ad873d2da104660cf943524bd03c61d283b115dd03161d8856527ed024e1b981ea80430f841ef8093004200041df867f0d120f6c3c280c5036217340e885cb05c203c41178a5728be087c6e3801d0122387c6df8d671abd03c638687191c95031600083bf07b6024c01086130caa0ecc1de800507fa1c4c0628571033e087c19e8a050b7203c46e38c032b9e387c49c8db9163d03c600283fd107e399206dc70d01e103160b983bd0e1a1c640dd409380421c34049409f8e7e368c2bd925a80430f84010409b8e72496a01fc5810af62382010c03f0041024e3f38000807f1d2c09d40218002027c19883bf00420004395815c80430f7c062809b0002027c19e8331066e00fc1df80210e560c6c09581b12e2a1e143b487790eee1c7409b811903a25724049848d2172423c6b68d551e320afc1eb8829100e1ee4178959f01b613d482b40938a52024c254894328720c0432a84148257000404f83bf139223c43c240c580020efc062874b0f09031600083bf0b72000404f813b018a17340a84119a11e427c85c8feb130e409204dc0010136073409a88f10001027e0008021077e1e141ed807c807f00041df872b0d1a00fc198815d029100fe010815526e61a14346867d2d5200fc00081490942056c342868d0cfa573cbee83b307b6074c18486850d1a19f49b980732b9e027c095870f0231056e00083b30e565a3ca27941524aa0b8a0a4c02102aa4dcc03986850d1a19f4b54848d2b9e027c01f868f00020efc39584a702921e140e987771b465bf4a5083f503ea00e20a4c03f00020efc0a4415587be05543468001077e1cac0ad833102bb14e438e87770f09056e1ed8001077e055401f813b02b60c249598e11047e1ddc2dc876915ce06c4347868d0cfa0004395831b068e14c438e83fb1b7a0da440787a707ae0afc978415b800205260a4878482ab00fc09d85cd0d1e1a3433e80010292135419887772b9212bc0a8c5131bf243320a4c1cd11e104ee0008135877e1e12095c68d0e560d1c6da871c82331a3c342868d0cfa0c246d18359068e0b6c6c5409baf82000201fc68d000200fc04d80c5939223c204dc021007e0f6c000807d8612281c6c2403f8d1a000425f85d280430ef400040198b721ab425d40018042006438c86890726006403e80010d121c6401091452b9e1c3433f87190c26185c727977f0c5600fa03ec3b5004100660108019238601f41db802080fb01f404d408387562b8a03ec78500fa0004010874d076a020c0aa85390a9a1de43bb838b2921020e1ef802100021d34004949f0f0a1de4315877707b60064bef8f33129e22741368085045a0464062800907b600843c2800100323ccc1368083113a0f7c3a6949f0ef201f41da867d2d52128423c80872a2a1a3c1f0883f1ada1da41bd85c709ca169ca8c83fb0cc60a74224812b0db6112c02786468257431485e8f1d027620a41e940c58f0a008400483db129e000400c8f3304da5f7c44e83df0e9a527c3bc862b010a08b41da867d2d521a3c3bb83e1018a04666d8863b0afe1742062c00100421d34004949f003201f40d784a12a2a20fc272951918e211240c68647185e06dc532407d80fa026e00c91c3004101f600080210e9a0ed43c283e10ef20f7c246807d010a021c32f8f550cc501f6010800100320ed49b98f32808f1c4466840198042000400c94df0cb5006600c8021076e000433594df00410066000809b00421d34004949f29be0c44b1994470c66591423c808324621e143b487770ef218ac7a68d8106ca4784a8a804727ca12844a4806f0a7e36c4010807d087a193c08c8d6d06f6198c00c80c5025641a48448dfb246a20b2095c00902562b6a062c64f1e3a42f48498fef057e0c9200cc1191ada0f8c00c90a507a6209c3e787a1029209047ff407d835e17f409a8816808f00840048001013618cc0418f4d0ed248c4b22963306221d341bd8e49018a193ca1a8119217209341e988270f9e05247f54001808e1c6400080210d124512023c0010042470c1f08001004248143a680472562))))) (q (q (q (ReplayFast.packedGroup 6 0x2d6204ec09d0196044204ec09d073a0ea41d793cb15b9027604e80c101971cfc0c085828183042c0be409d87fa027458b8afb159e2bbc05986a701e209849ec869d108d02760a1810f11861fec1fe819f276a06140c183c5048e14540659651010a027436d850d23960544a7280c082a3050c0bb8150830700141fe8143021e230c3fd93b5030a22ec8df8151030612fc39f93cb0b065bf41ef95191305060e9da81852e0e060a05dd4df017505f657c8ae1162a1884585410fa77a2be205dc0e70a9214dc07f83fd02fa002405d8083821e020c567410f8012043a05dc005001205449fa80bb02224ed41e188c311761fec8df92ab030b2bdc56588f91625060e5848af311f22b220bec5d9029234620a8cafd16622c640a88ad10d4605f2088c111165105f6059883b27b105de05d866302221ad495b8b1482cf17642df80ae81ff059c0d880fe82cf039c0b385e50a9606c40cf80ab126e1f820b3c16701cd05b61d988e282cf152c2f2816d0a9214dc331800502ce22ec8df8d0d2e0e4fd4670416d82da198c0c68493195d05b60c683fd08ce1a8c2d6886f10e21fec46293d90a1e4ef20b3d37b1a0505960c6967318d5057e29c834682870ec40a1415d94fe2a9496a8a9a82a7294451883a3145d05469de8cae829b40ac0cc40ff81fe342a0a1c3a9158d04ce63f83a51735039e33187810286039c0a68ac30d6a0d4c09941438f020544552814302a31e040a6c14d01cf198c0738abf154a1e040a1ca7f00822b02073c78101ce342c59680ff831a34d465684670b5a21c49e788d318fe4b1c6748d2905ca2fda073c0e7162a039c3c086971a1a1ad407f8c690752216c1e594b50dd21bbca6940ffa9be34646818b83185e0804b0c92df17ba190c1728d0481cf1e0497f85e502a2050c29386970f022be459791030d6a2c0c46594e5164a183c07f8aed07521e8c52682c515b22b3412d86d105ea476c39f82dd01ce4a8c112815f007103fe2938af922062c0ca728b250c1e05740c48153240a2b8456683af01fe4b0456c415d8c1e1ad4493892b15f21a5c0a98ae10fbe089c46185250a46220c3fd898d02ba537c56641438f020634249818d028632bc0c68153188e0ebc31c4163a9be2e720aec46701665ddc4fb826304be1004242415182a22be459787e3161505460c6849302a232ba088cb310d6a04420adc6cf05ea03343ee4155a9d654920a9d41507660464a8d414382860ea46288151a71e348a0a6c5d902930d4c05741438d2e52d445d92910b5a16ac23386ed0dfa3142099caa715021f5454e4113943e286c51580411459044658b8b0d0faa2bea085c3bd2795036e53783c9149d030657c84f1160502ee3988b0a815742ec81381b71e35026635a86c1151d01b61d2866e80d31b0c23540678312050a022c0c1008901961de81f080ab17a422d40418ffa4c84955401d8e4a1bfa00dc16b029900665448af0802b1de4497400f8d4a1bda002c019003a003c8fd8e7500820fa400a800f1c2a019c0029540802b0104007801a800b00142228041001e010c386867f0c261e142b183e707c238943bd8e3111ce271c1d780151b3a366c7924041801e375200ec019001e17ac73840198f7e003e00c800f07ce4b3a00cc00f003a010402e80590e1a1c5c4ff8c4100310106007801d2a6601d4039805d00b6015c02c807700f21a24309804100024db452e845703a6533c48e40419202003a00ec00f00ba179438b870d13fe01642fb8019aa52270a007c00f06e20104386871907ce49ac00e8041001e00641b891fb01b605da020c0191bb100763b2800f801e0064386867f00d1006600e80190222054c3dd401980ca47ec00c81950872007402a8041001e1504036800500861a2438c861700020c6c04c834302a24ffca1081491b860bd495281670726561c00a926880330104036801d0e3200641b894210132055200cc04100da007400786870c2e026405593ff00325082055c71902a902661f2801c8083003c00e806d00820f9414b404180821c641a483e51afe2982020c7190c2e000402093ff069101b61ef801d803a1c34036817b015602641b8800f23f61d9403680db0c2e0f9c601810b0002084c05d95412c55042e04c83710eca01b41f392ec81b753549f74099803a1c34036817b013202ae089815307ce250204cc00f013201b41f3810b02a65512036c06d07d647ec036801d2af21a2433b82ab000a0ff40b24099980616e2032c6130caa2faa00ec065001e036c1b886130caa007404c406581b6087c055818311ce003c38b87190c26185c32a8099003a3e6408581532b7204cc03240db87c202aa00ec7190c2e007410940ab80da0fac007806d23f655d404cc6890e3219dc1a482ab0002550470d8e391be24ff413f8a2e80db003c8fd802117d5003e2fd85f7001d00760b19248801f16d42ff815d01b602640ad821f003a01b446a8de511aa54742ec80ab07ca003a055c7190c2e0d0cbf180aa801f00141fe9579001d01b60a4951d0e32185c03681510686305cbf1816c803b05742ec861305361954abc8151003a23546f280ab82a200140218dd31b86357c6ee804f04a1007614d95790c263e6432a801d0d0e1a240a480ab1c9a05b60b39541000a399c5218d5a82b7026406d870d0e2e184c30a85e50b0e06140be87e51bbe) (q (ReplayFast.packedGroup 6 0x243a006c00d0bde059c11c893300b601d403b807300f20a7449a86b5001a24644f989130a1224443ea827b12290a763c0800c82cf0034480815903c658f202dc00d04722404492805b02b317140b3405b8472249400686072c790036480807300f2146c006815900b628244c78a030752273c150818f1242198495b405b80e601e428d800d02b20a9450c86b513d2266402d813508da13b402e8057054e484c4b383c905390a9e48085c9138a2a2c4ed42a5801a265448083a90d2e0a8627688bd026d016e03980790a3600340ac84ed0472240403a805b00ae01dc4998935121e1a5c35a83a90f46117c326890a82b308e448095210302171c4928933121e246448a86972a9a3d245d3400d826a01cc03c851b09da08e44808785001a548436689251266242c0cc8159120d0a7e480807500e6017402b81e900124db46cb951a853b4fec50c42838b6e04d2113c18f044d08e603a807303620a0c0f4805700b208e42b0429780a6174a141c29d0506015c02c8239052d0a762f98283853a06c403a807300ae01640f48282853b06c402c8057004a009c0ce829d053e06ce7ec8f0b037206ca14fc901031a062c4c2429d83620094013819d00e6240403a805900ae18d401380252a3648142ff814524422d7214dc13924910a5e2f292ee852b0dcc59342938d6a272a147c05b00b21ce472a419785922342006c00d1562065a11bc5c110bd025e02e8057012e1742026c4110e661af4234804d06525db46a0886f10e2164c2c888530736231425e862726f613d427b823711b2194a146c91900ae0a347ab84f5139d0a3602b805d00b208640dc9182850f13a48d04283a2aa18d213fc72319cd09ee2cd823c84df01d403985bb0b9207a211cc1b122a90846188873925a5080e35287a3149d07e635b9742803b148400e415d88da05720c0c05700ba217c664813482bb1ab40874159876207e20a7c6c30f0d039e2f382028097012c5a48181029d012e3318c2f02ba039c09b804b188e1e140ac94d51825056634d846709f609d43fd91f52eb9012e073815d0d3606046038c2f02b225d410886cf032e4cec958846320561c4418c804b031225146098c0d0b5a306c43786b71876219c03f86dd0c8630fa108c239042221c4462877f188a4dec61d4211975a30bc3bf8c45147e306cb018c23102223aa0aec69b02ba04dc073c78314c200245708c2f188a039c954415d873a1764530800107c205743b28c450f0a22f4b0483df09da195468b4181830231147958c2f0422304c2338181188a1dfc623866304ea09bc61d427590de23443e385a884df18340c08c450efe311c33186b509f61a6461784670e8a1fec43389e32e765d74371825b103a2d22108c239030231144fe8c2f030208446224181859a30bc137818115c206443318c2f0e9e1a5ca5a8785118622ec948921111d60d9c6118ae12d76580c5d68c1b04ca3d1a137cc2f0f02311c2d8823995c206060048a6082bb00041f090d4829f537c60340c38da218aa02ac18b0742409c1f0904a80a7068402985b700aa030c3bf8a7f154a29bc3cd8ac081871d2411c40558e9208e451440538e4e01549c880530efe175429383e10e9200841ed81d5029e341c5168a250e7e0d6c10b8d3080ab0e0c029c77f0baa53540c0856d0b3a015402989e50185015639387670cfa19d43a48b9302b9014e0c0877f0baa15c4a6a81a103f6014c02a85611451014e2ce859f00a649dc9eb8db11621014e0fd87270d4253543a481bb0caa28a41cb80ef180a014c8c883331fdd030e39387670cea19ec272859f0185060639394d50a4e1d249aa939103020754701426d820a18620aec15d104109ae43788d123d9098e3808a6284bf111ca4342578012293a12ac2a91ece1e72129c1c503a9094609493e2849f21842ca424380de5a3a0e0c12303824f8a10cc8151e0503563d987a5043203520a9c1dd02a502762f385e3013908f602c92fc847306ec0004213842602ba117c26513c508a60fb8608844f0ea490b82612fca0e1c43897c8844b0ef4099d3cb03aa23c2079c3cb0746202c1c088bb119a4772052d379014a03ca095c373025503060608132844707ac0f7812a843f2a8c55e8a270b6229b210ed7af1581084e00483b900750846bc285b084130ea4160415382a628ea101c5e303ed07e635c844c814b029408741f78b6a027206fc18d01bd00fe0c6818f15dd0016002803e813f001404f41f5800a5ae20f9c0051d1107c60028da283db0014b5441d9800a221a0eac0051391070e00292d88377001425f4013800a004a0d7c005056504e6002813883430014bf04199800a49b20cbc0052d910656002949c83270014ae44187800a23820c2c005098d01be002806e83070014a50417d800a47a20bbc005293d0576002946a82a30014a314149800a19ca089c005116904460029264821f0014348409d8bf616cc04e410b873a470a07fd7cf0011039e05d8662819724849d740bb831a124a04ec781013a039c0658ac101fe29c455d8353022659cc05d40ff86a602ec0858aa501fe064453340cb813a032a073c00501ce152429b809d27ea032a085c113144d03fe020866281972b04bd786630196233495540cb8c16057205dcabf0cc6124c552409d8f02179407f80e70bb2152c29b80bb02920272060c3a90762) (ReplayFast.packedGroup 6 0x5660e2826e828f0aa40d58b0122c9032615b81dd03f603247f5813b83a24352064c14703ae008409d80c902b10ade07b81dd03f60cdc84f833d20e608ec6eb831b03aa341c15b8fea83bb03dc0ee81fb2a3a2fc20eec0f7001204140bd82b10c3205142f983e10f060fa401680eb177a2f140ee917a85670acc74a42b7823e05a4ad942b383563fea01fc03f162d0ac6082817b2a360514016831927b603aa156d25929b103de26a82ad07c203dc1fb81ab1d190ab67b78ea1035a03dc1f084d4855717c483042a99d2a3b247508ee1130e3b3a153c6071b810a963d5889085270d6409c4285a7824e9c000423d80be2cd44c8407f80fe2b045488285157e440c552407f850a2afc1498a91047a01fc52782a715360aa4427860b05490aa623286b7097a103c20891bb156d0a9e55f85bd026e2a9463c88790bbd01fe03f8a9b0b7a172c09b8a29154a4e7c63c884e80ff1d0423286b70d3201fc55b88c9082212f4428879324e2227c1be82b70dc501fe39a86c700fe21bc152d2d515490a4e14985270e6e1e04142874b15222afc09b93c1149e0a942c381bb02c2012c514898929550a961428781152204dc55f858f19522a92149c781026e58245488a9b156e54fc445428dad76293a142c77f04d709ac548823d15822acc1428a390c1a119435b8aa5009a09d4b868a6e850b1d0c23286b70d562a9413a828513c62aca135c3bf07820edc3bf839d1522119434c8a6f1472012c560874704c2176c06d83cb14520a341148ab7154a5a4c135428d9582012c47f88fb14721adc10e876b064e2aca142c4650d6e214c433828d1172293a11ec4f11521068669e945b237608f41c283f92c4105364fd814c82fb0f2c00740d3aa3a15dca3340c9846e0ee2026c20b076e1dfc3c194d5054e06840be85d301a6349c35d94df27ba478468c818904f23bcc06492c7033a048c149828507d2383c0268aa285272ddc5c087d516c1034e10587830d6a05f40d082a7076e5354069813705261a5415284fb19262be453f818d1a9d0a9635a82a51926231c65394a911090a9635a8467269e09d467688672e990a4e67587d51949034e10587830d6a0a9c1db94d501a61dac4698799026e5ce464d417d854e0edca6a8783041606c443f89b7026e05f43318957154a326c00484fb05264e9c24b417d83420a9c1db89fb029a14a439391d1054a05f2153c3b70e4e01ca026c04d119901ce8f0873d00e605f2152c72d04160edca6a89cd0ed64f744668189009b182c02642a1831a47e214fc18d11d50a765da9706817f14842614075817e01d214acc4f1516326a147c6d105ea58fa146c8670ff61a6424186e3015a0b9c5e24287848a29a2141d31f06b509ee39f81f084df0dccb7e835b0e7e05ca133c7392df908f60b093c484731b0cbd542378bca17ec2ff85f7043108963a5822481cf01640a8400d801a039a114c00d085108660068228813b003404e41f7801a07da0a6c00d0299084e0068416824300340904211801a264a0f9c00d03e5081600683d483ff00341bb41d9801a258a0c0c00d1481059e00681d8812f003443e408f801a1dba03cc00d040901de00695ca80eb00344af4073801a2572037c00d12990176006894680b700344a24059801a12da01cc00d0071015e006808e80a701bc08c404d91d616b42338c92804f1ce4ac68b030012582439c967502920c241b996fd135a024c1a383e10a724352006c04d0efe009c4e1805300ae0174006805b09c626c2029c04d0f0601640298a0880b34c6c466860b00b25db44e74059809a1e0c029c02700ea01e409b85a702cd013602b805d001a016c27180270472240403a807300ee01e404b804d00a602bc4898933126a27cc48c4053804e08e4026813700ae016c02c8053030224540f181da80a7240411c805700ba003402d84e300a6244a0c0c097172a08e4026813700b6003402e8057030224742088cd3234213c42d98910809b35d4026818180a624020b3c05b001a017402b805909ea0a1c10c404d804e35d45ca805700ba003402d84e3047224544898933123a01341464097812e17643c289010472014c4924097920208e44928009004e0a3c057405b9202016c14a800880b7025c3bf805a812f025c02dc02700b6174a04bc77902ce016c013800d012e16e20b3c82500b7240402d81358012056409d85e50e51016e8aa8027001a08e4480807500e601dc03c813502ce249446b8915126a2e5411b805a82cf176401389010b8a059a09ac5d9004e24043b4813502cf17941094135804e003411c805d00ae249448a86b50e6204d448989190ed61f5446889111106344c2d9964f16760ff448e891b10621c843c18932826b009c3b481fe80a70a3c0044027847224b407f8900804b1d340dd400d80ea01cc03b807902ce060428d800d03d209bca81829f14b90036006818102ce01cc03c851b004e009409a85c9033a014a09ac00d030204d435481670e4e08e4b1e823d124a00dca71416782ce06063c1800c82cf003409a85b7026a0034354882f0472060448a892500ea01dc039807902ce24d44809707119a182c487954d1231060600689010012060409a9757050600320c0c0090bb200ec2fd872882cf00340b3877d00e601e428d85cd00e601e40c0851a82cf08e4496405b923a244c48c82670422))) (q (ReplayFast.packedGroup 6 0x46ca07cc6812e4503c61158161026e0d441ac844f2e0635bc21a83f903e202f6004804b2a3a29bc1a589f506fe3192035c3e9038e06fc0f1813700d60d441ab804f038a02f407881eb249235bc3c2924b1a7a1aac29c849c81e30024025951d149e0d2c29989f5057e3ce418e8f20817b0d444d681eb0012012ca8e8a4f0a660afc4fa8c651e7202f477d406b86a2470cb3a9609236e1dfc4d6939503d6012ca8e815313e9013e035800906e606fc03580092a360f840e281c707d206c402780f105b62ee47a5913922a6459c88d816501ab03e406a83a51002086a027c06b00120c6c1f081c5038e0fa418481b52492084421b8359009d010e07c823f008501ae0b08a9b00d60f9c1f081c722a6459c0ee835903a1077618d831f2a3a3f0a0e8c1c71c8e01ac1f381e3026e0f840e283e900960c2414d9249231a1644027ce471e9644e48a982930326013c07c823f231a4604021c043253101ae0e281c707d20b6c0788a4e806b1cd43a591bb0456516cb46835b006a5a1c088806a83930b0c79482bb1e6106d61248245068506b655e807f1505025e0d687830012012c0d681b515da067c5968097078a08dc10441b5809a2cb439183af0d064e94a7d8b0311762c2c8df972b035f4b1c5924097965a4e9445d92910e46025ca6f8aec835b012c0048001035a2cb439183af0d0653ec93792c716062c2c4cd8b24835b01340cf802315da41841d087652095068618996f2830b1cfca01835e82ff43ec8798323229505a67e7831f22bd059611f82352225056611b8784824b48b499e81250729051e81584fe82775d5c3c24139820e47449a2413382c2536c004411f8e7e081a084ca6f074e2afa081caa502062b0408e96eb02062b04084804b0b6604dc51c91e3118a1e6433187ff023e2a44b018a9a823f042402591e311764a4408e88eb03124b045599619149d04762db8abf02062b04537811f14721a941d3811d15360de4548411d823a28a4b5d8a4f147e2a4208fca6f020628e408e8a292a422b0208ec261074e064490b8367070e21c437788c50c89043e90b810b91764a441b341038212040c51c810b149e2a9453792c10312124c331410b954a1b0c3529151031229bc08786e902161b82087d4fb277e2a6c45d89b3237e33a451441098b6e2afa081c5b7157e040c0848a0d1452040c1bd85b7021e054c1d397cf153653ec3908b8e821f043c54d811d117646fc11c92c7149e01e41148a8c823b4fdca5a8a36821f1cc41b54109946a2a1c1d3820327ee22ec8df880b14520e149638aa0820716dc3608103146a0e9c0be82030dc228a43978731154208a454b410386f6107c3418a0d1536054cbe78a2881ef2a0403f8aba81e3446c89c82bd1e95000e1de800281bf1d2c09940d1860a28f2041c0090105032618481a0818f002406840bd8352047205cc46f2971025e1d48664812b01e404b406382ea06ba028d02b23a20232023c7090b4100fe3128a10806b1c0405e402fa2ce3f0c0d68ee28047008c06f818b18d100b60788ace803f3ff482581b522cd006e0088db31bae1d346b8868d0d020fa41f08e431c2e0b8471981b7057e0dfc56940118022007c0bb801b07c2375a00fc0112b9e006c1de80088037004400d8db3204a05dc0e4906080370044ae793f30036007c004831b01260dcc14c83eb0392457c8c79143130e403a00fc1770fb61c2c7218d9f1c661f9c00b81b501a1006e00895cf126e1ab4081801b02ee563cabf94250d1a375c17a976102ea0b7412281e91b9a102c939401bab9e00240e2800381260dcc001401782ca00fa008c01b204a00440e4801e8023006c07b8047005e05ec008802d04de0512008c01b00c640e407b8047005e40c482782bb1b6607547eb82331d4203f4082817b0c325b7407584b30da20b743478271002e415c008814500721cac2f98605241a1382008cdb303aa3f5c008816907ce40fa008c125006a014401e8db3012a0044223843b20c6417482a94850271005e25986030996005c82e409581fa1764028803d267e02ccb2582ab20ad018e1f48046805f04140bd8db303aa018c1ee82d101d600bc016812b0289018e08286191d42018c01e8db303aa3f5c082817b0c3240e407e860720ae1764028816b088e025458884cd08a6414c82a847d07de184204ad0572072418c557824100224b8415a84b327d9011e00d9024802f005c82a401fa0c2006e0a383e101ee006c6eb813b03a9006e0a383e1003e434c1ed801b1d69007e064814707c203dc1ed909f02b203240a383e101ee375c7f590b907be22fc847804702721c0429a817f023e341c84f8905130e1f4c3e8831b101200240a2801f056a0b6416b82f105da09f46b095150ec61e0c839810f026e00841b18281261213f4774401f805a5f14a5f401b828e0f7c064814707c203dc6eb8feb00a2427c0b4811f1a0e24143e887cd0f56056404a87cb04be433400f9073007a423c45f95c1003611e406390c8803f042419e801f2a2a22fc13e82910546568405c8185218611e428b4159847608fc839801f211d051e07b81fb020a05ec0ac81dd04a607440048145056218643c1802d0be60fa4075814704aa0c2c8bd41dd9aae06ac71941d186360564064814705a2088a0acc3e703f5032606483e701ee0774064815906b5051e21281470565) (q (ReplayFast.packedGroup 6 0x7459c40fb9aa606c46ed81d5215a4f2c8e18ddb015606c40bb8d5303aa091c07ac01d087d036600e85b90b3607da065c01d0b7102b605081230339027636786c717d902460bf8a7881031d5445d91bf2e0e230c4338ce9258e2f442038cec808308dc83040058b7e001458a80410312001408e811e8083007400285ef0be617ac2de85bb013a16fc2ec80111e3243348699025088e02047f5857f219212e457f80411609020600e85f3013a17bc86685eb21a6111c81280050aba17640a54005803a001404e8011003a00142f9809d02423c62002c01d015a16fc49d8005056a17bc2f985eb013a15742ec80810afe085409481d5219a434c0ce971d1bce1acc0488f1901b23e143db816f049d020600e85bf0be602742dd85eb0bde09342ae942529165c7416f80f50246423c32790cd1eca3fac86983db088e427c7c28081047e046a056c01d0b7e02742f985ef015a067c00280a723a102b62bf812921924334b8e84b91e31001600e80fb0bde17cc2de85bb013a16fc056801b1e320014977855f0afe07548668af1073a032c25c90c8819700745e18bc9179606340654005803a16fc04e85f30b7602b478c801b01f617bc2de8189033e04b42bf81d5042a001486490cd1eca12e41ce8bc317922f2c25a8ba0825b00742df809d0be616ec056824c81f700742f985bb013a16fc0568f19003a16fc04e801b0b7602b42f980fb03aa093207dc01d0b7602742df80ad0be6048407d824c8243157c85c40fb842a381c1ef8f64803724ec00d40cf80224bba020c0fb0972033c42a8b070f7a0104282411f803a16fc596411d8b7a16ec2df811d21c6124c43888c526f616fc58f411d960e11a42d68871118a4dec5914111a962230c43388530d2e13d4a7888b90df21eb207cca7500fe2a3a078d05f1f9a069c77540e580024a3a06ac6cd02b902d675a80b51e3102a6b0e819d025202a205ec0bd0cc5031e0c888b7117652c437686ef184216aa01ac0352ce902f603f8a7e812f58ec1414023812e28a40118001017a008406f4023804602f604b80548047025c09b801d165a28a405e8acd27f2230c43387392cea563401140bd812e04dc00e8b2d14521a5c01394df044a13d406388bc812f025c3c18b2c812f025c3908b20812f02f45148781165e346404b40bd94521e045978aed07525f9c45d91bf012e1e0434b8aed165e28a41d487a315b239740d74097812e2c52059c3cd032e053a056d337002101ee0c6933111d5019e03381b280f31b3c315406182e64f2a02ac01d0f09013600e81030b71008e34d8ad905162c0a00ec023154a018402a804d0046198c3bf8a6f01b60f2c51480791352007451c40798d6a29fc233826b269e01e454d401d80461dfc3c1804d00c2198c02a80db14de0f2c514869b04c21c9c13e811d02760074548806d156e08a4a2d91bb2c465a1c373920c80db288446892c6803b012c5378079070a2a6c55b801d15650186011877f158101563bf8023158201340118055154a008c03089a914fd018633197a7119a476401189b914fe0474bab40558cc61ad43c1813709f64fea011c06d00f6015402586630e9201340308023162a353c0dd8b0a80c30134059866300da1ad402a804b0f0604dc3a48061017a1a6427d84670faa288c13a92ab0ff6219c37a86f32eba5d04bc4898d015a0b9c12d920103762de2030c0b300da015402586630f0604dc64d97cf00c2338205ec2952f9e324a059c0550166012a036c055009601b4059c5b72ead01b63bf820b190201b40c78d0c80db198c3c181370efe32bc27d86990416320403d8b2f00aa012c1df874900da5f3c67c80b30d56348c05e860d17f21ae413289f11a1902f66918663026e32bc27d80c91a560a3c32a8513186502ce6578b9d074a02cc82295d31d3901b63bf8caf0efe3434233820b19021d1c03d8b2f00aa012c1df86630e924f2cbe78345024633e40d192d500da02844378b9d0d563fd40e18d2317f21ac4117407b8efe1e0c0d8804d033e008c02a804b077e535414b81b10cc604dc813929d259a414482c84fb195e0f2c62740558cc61e0c09b831b001200040268023033e0154830876520960e8457689f929aa313a02ac78306360004004804d033e01ec02a8b1480f70134634404f930204da01fc1e32f9e08c401f85c9009e00240d6806b0cc604dc03f807b14e901ae53b807f1545013e4d2823103c61e1201fc23103c60f842fa97cf0012012c1f383e100860fa40ef81e1017a266c401873f0f5e0ab41af8d77022203544d68313149e00fc027806a817b0f9c02181df03c202f406ac185023e22bc09640bd84625f3c025800907ce0f8402181e303be078405e804d0a2604dc0c282ad023e04b41438e8b007e1ec427784f8817b078c2dc81df07c20f9cbe7804b008645ec1568168809f03940904043838a0fa402182db038e013c0e48a4f001202f41f08092817b07141f4804305b6013c0df81c70362072452780092a362ee405e833d01aa3cfc1bf8f0a81ab03c4819903b209608cc06a40f1831e2f7205ec043038a0fa416d81c7009e072452780ed001101ae03582bf08e901ae79c8efb06423c82021c3e1009e07140df81c703c60fa41ac835723860d440358221042210dc07880bd063649242a180f90536064c0f885391eba450c8cf915f0086) (ReplayFast.packedGroup 6 0x5bf439e86552a7e464204cc73114de000c527804b01ea20f2001c18f14de00d404a800303b204dcb7182f500da012c1de83732a7e19541f585f32325000e04e809514de02c41e58a292e5e02640f196e30006012c181818f07461c8c05e8ab5017e2a8a05ec7311cb1000e13482f5077a000c15740b1812a29bc1e58a292e5e02f204ac18f013a02c451c80c514de34441d38731006a087c04a8099018103160588a6f0e621ad4060c3a70dc102560f18a4f01d2170cb9681db009204a404a40b1806a2b0204ec055006b1f04331809d145229bc0c78035149e031c5524035813a17642ae8599013a198c537819f01621b3c514874b006a0302058caa5016229fa060c5d908da0544026953f0caa418c0c88aa4813b54845488663154a1e0409b818f013a1c8455940bb833e065c80c409d8d2e53dc088828d153501cea66805480db0e0446683a328224b248ee4025a9be009202fc37311e2010c1f54025801e061459b8697147201b45ce805f004601cc012800880bf003c0368b9d030a017c51c406d80da04dc0078a39030a027439c81f3009600049d2958d118a2dbc3cc87fe813b003c51c81850d2e2cdc0608b590eb2031445d8023252254845b79769092d01b63c0806c80e703043d18b5880db003c5ce85d9147202cc0078a39030a008c02fc0bb092d003e02f827d001e0ba4036807302420ec404e85d90166008c06480db07be00342f9908e81b7003400285f32266332c1f2801924b205cc4a080ef06b61cf40a39231036a08b2064c05f00da027403981210762003c1748237033245ea039c06d001e017c13e869b00e6030406487a300aa176405980230b62053a064c06d00e6017c0b2809d0bb202cc01180bb18d102ce07f80ae813b017c02a407380be0154007805f00da009402583ab0012008c1e6807301020ba4002913907be459a039c00900460f34025825d05d21a6c05987312c3e1e3c3b9817f0c82085ca2481b2804b00940ee8d1880db003c12e86b900be1a6c04e80c9031e344453789b30102087406d804b0e564db4a8d83b300e61a1413b8aa5156e015409587d500da07340e58a7f2cba2a4206dc18f0d3609fa064c05f158102765608023031e3444b0f804b00c73464537400f949e017c0078bb900c622ec8df8bf90d6a04b404e802301762f7204ec9b31dea0202007c05f17f21ad4096837b02fa003c01180db01fe0a740404063825a017c5248bf880bf1e0402f8063013a0004527409d80be04b4031804b075a3a5c4618883236e02744fb8be680c704b439c81f31772293c1138bdc80bf1ce413e82e900be018c0f980c10211018e025839f075a077a02fc7810192018c025805f03fa0804b048001026e049c4c888a123fa478c0c441278096188c12e86b905d21a6c3209681042e063c74b88c30fea3cd44338289058e1b8cba08127054a194202fc7810192018c02582e9026e1a6c11e805f0c821fc43fa87f72d021fe446188ab042e0bac8f181f903be05fc1e395210045018eb0486c70e721d2c13e872b06121f9c69e818300c618f41b982e901263c141ef8539211d0326064816f05d21e0409b869b0096077cb0c8e971186219c4c881f90e721e04666958d000254fa0efc78102ca063c000963903330f841ef909082df1e0409b80c9009605bc0ca8023078e530c40f8867036626420cac009031d05be174869b0c6258643c488c30046219ca9081f91999032617487390e960dcc3f381f12dfa26b40498f0503aa14e402183df211d020654d80810192548465d80090292147c67094ef03c10206585816f0cc602041018cf881031f040b7819517a2020465d819918be0ea42408662833306545e885d90332077c46681eb03d10656585816f03c222ec908848718be23143cc91bf19d233e439c81f30e72176400086632b1a1ffc65d40c5841e121a040c1950102031467c81998e720a12062c16f032a1b4458587690332077c0628b78810306543c08cf90da22c2c0b7819916f20ec4352816f0cc61ad4040872119d506660b7819926ee324c02586a3269a22ec94882a119c106565858c5f040e33e40ca85c1041106561038cf90e9605bc1d4813704162de40ca8c930d4622f427d8662841705bc1138ce084132c2c62f82072cea33e2103c8a702dd080e05d8ce083d74e9c0b7804b075e2a6a0f4d1fd0c1605bc3ca8ce083bf2c2c67c92c719d207a467640c982de33e40648c5f03c222ec94897b119c10326004816f019223348fe81de81931d3467c92c719da07ac0648bd083d71b0c3b5872d03e507a61728bd083c305bc0efd37b19d5008e011866282830c3c0a041dd815e07662ec805483a300440e384d48393052402a41438bb253340574119833e0464091816c805b050c01641c7836207549774159a9fa032a00ec01d02b1042600e8108810700740414017803a005a07bc01d01ed00b600e802c8183007406041c3803a1bea068c01d01a106fe00e87d6827b007409e40af803a02ba0d9c01d0ac506be00e8304835b007470441a7803a07620cbc01d2ce5064e00e8bae831f007455f4189803a34820c2c01d173505fe00e8cd882df007467b4169803a2cb20b2c01d18fd057600e8aa682a70074549414f803a342a0a5c01d18d504ee00e8ac2825b00745fb4121803a34d208fc01d0789047600e8c308237)))) (q (q (ReplayFast.packedGroup 6 0x4f2015c10f296900a6331818f0056012c5378003004a008c1d18e970f1222ec5279291242200a409b929d01e60d9c55487372782171c01f82a7006e2a1c02684f522e100a60258a6f004a008c3c080f3005100ae015804b0006009401180450b7a00a453783cb00da063a022c02b0006166c0fb90d48057012c5378003004a008c0158045074603cc74b87891176293c948921106ce2aa439b93c0808b00940118a6f033e065c0ae80450c5a04ea022ca6f00061cdc9e08a4f078e4142015c02514de012c01f804f026e29bc00180230056171c0228037009a42aa022ca6f0176008a01fc13714de012c001802500460e7408f802b0b8e00dc0cb815302ba00fc637884e807f11a427a86b7273611840ad8a4e806f01fc3a58e970f12230c45d8a4f10a64a4490880b70d9e0d9c0668a8714ee1adc0a8846308c100ae011802b2a9604ec554921702163a5a015c30301e6065c12540258012012c0018a6f004a0e7401f802b008a17242df81370cc6012401b8a4e80930c0c034813b152a016c5544037804a0024001873f02c2011408f8663007e00ac6c0800304521cfc0b085bf006e172403f803f07be09f438487150e360c4c18a807500a6016404380dd085e01240e940598cea000c11482b50e7e058401f805901c60b640478803083607fa02cc0030b7e17240d881d304860cfc06580b480a709a416e80e7042e2a0c6988a7a808b00240018025007e05840eb97d309e6166c1c1402b873a00aa012c02500a60112012c0530012000c2df8025026d014e00480f4809f0e8c0c74025804a0116004803f2159009600480030b960762003c0450f02009452780072a360392003c045004a198c00383b5001e2cda003c7390f02001c0228025149e58e43a6802100021cac0294045a3a21ce4367800707be0f6c03c92c101ae0b2c0218d4c800f1e0433180590d9e4a0c9d396bb0012001c022807901c6073c958920527b60e740268709034e39fc027404587be011202cc0250e7207cc12b404f8cc6548400496c300d603dc07c81bf00fe0de46494025809e00941ef91c2809f00941ef80451c2600941f28258808b0054b758008804b198c02282b5004901163c08739009e011402c80650bfa0434b8e812f0262061c0de800100b901963c083e107ce06c49cb805080b3011402781b10f0242441f0939707ce0142022c04f036201148488739009e06c402c80892b5e061c022874d03aa0dd4025889d048a228a02cc04f036201143a681d50e72537cb75804b00b20f6c57a88a280bb01348474059a3c204fc8e140458e9a07543c0929d07c24e5c0ba83e700ee40ac022816d041a14cc025404f809e008cb758781026e548433186970012012ca5588c310ce07e4548404f82d25bac0ca4045a6ee045a018c52b028100aeb5d85cb2c060584b678085215a0f6c53e401587d200ac3c0952100ba40ac0a689fb0062019402780cb009a01640c0852908120bf40de8167008a1c2436384b108661de400a842d02b1013e02e89fb029a40ac01595210f02013c02c806f022a517c022871b267618da037c05d205627ec0278059029a00c4204976f0805013e02e89fb005654843c08513009e1ce481581f3009601bc99e807080df45c47e389d3064654b4883406580ba053401587812a420fa42e596bb02ae4354065804d00ca01ba02ec02b2a420fa400185cb2d7615aa015c02b00e6000a015c05500560fa403d814d13f6017406c852920560f942cd85bf043202041f892570b06161493d834301a5020629488cb2ea6024202ec0312a2640ac081880d00b2102403284a9095e548c33e859b00ba0e4a015c07b029a00c4a8980810056040c20484a90c020152015c081029a14a40188083149e0be417b92b126761c2455c8055003a1694015408380f60ad451c800f0cc502064fd902b00f60f941f48081046e4744665927b010502461318553030e0512041c083296e07ca041c04b028a0242040c04d040901ee02a8519299a000a03ac58b05710196293841b0171016e3918110808b3654a91403f807e000a016c1d5073a016c0328075046e354c03d80450106546c016407b846e354c1ce8107108600b417a91d301d6028c06580d5003901160bb8f751ece032c0a886ad014a0114089407580b60e7403a80a10246066c1f58d19245901d60508123073a04e40cd406580b60e740bb80ad03f5016e13681c10bfe004202bc105038a5b5c075404383960942014cac1005200140408135165e0254090937b1a4500a602d8057046e2b042ec81211a1a00d4597818d1a32537c0e1866300ca06bc0aa869700ea336c03d91d10da2010c04083df07b6029c39f862b01ae00a40544075801e058a02dc057046e01d456080050102198c02d8b2f024232041d494b5012b22ec948829f1a1901d602d8b2f1582067c032c0110155016e0a18ac080af08dc56086050c0e015c0908c810752284c50783e907ce0f84899914b22e245dc0808171088e4b0a02bc3e129be198c5ce91d1001d010e17c80e1018500d64d980ae8007000c54d402982f2072c9a881292bb659fc431932b0342016c5c4897f00ae08840144003806a000c56040398d5a4dc403a8038800702743988a6f0006293c1e486c30f16234479a80950aba02641de806506e604ac11b806100860fac173888f042e) (q (ReplayFast.packedGroup 5 0x2c2f983731b92027a007c01729be28e40078017000e2b0400b818f00961ad4139802d1d2e22ec8df88c310ce06b433492c7156d00c60038054805b005c025818f29be0eb451c402b833e011a00fc19f001700c402c801f03aa002c0238023046e463c0db8f5d00ae0f84026401f804600ac02d801e8057011c0118067020a01640bb802b0b1e002c018839d108600f40d5802c807b005c1ce8a6f00060dfc2c2940507d20f9c33183430c0e5e8468d402d835200b4747402b808e00c4011860509a201640ea802b0062011c302800b00b2008c07881771eb606dc8c6402b8062011c302800b00461e048c681b71eb6015c53783cb2a95002e02c80470062008c30281e503ce0fa4024806702ee014c00b831b06e60d6c81d8fd920be002c751904102d600f407e8d8d0f3e00ac832404980ba005c024804680bb01640ea93cb00b70f840234057a582015a02cc031046e39ca026d3cb002d011e0188045846e435201ccd19000500c6023802301560134023803100720754022404d809a00e400181bb002d013602380230156470c0278047006200e40ea81770fc2013486a4047808e01261f091c2808f005c018803903aa03b201cc74d0071006e065801a807335bc54f8db68063016402483e9272e014c00b803100460f9c033810504da38ec92483412542011c065840900720c3202cc3e10091014e3a680231e664b0433e8685009207d4033404f877a0ed400b40499aa6075c011404582ee1f82020c041075e0eac08d404196660ec40c9402b886e2c42012d1671ffa06e479f4017804a067c00b40298f02008200bc025004600ac00b80291bb605dc0554029804a00a4020800d0036005c01281770082003401590b9006f008c2af8f18802f005c0158029004a00dc00d8ddb001a008201bc02b0052009401180370fc254746a940378052005c01b8020808300a40108016806f00940118029005600340e840178056005c0148025004603bc07d951d15e208dc000402b8056005c1f0904b1c6e00a4012802322ce007c0db951d1e7e05dc26e402b8be600040144017805200940158017204e00dc000403f8baa00142eb403780520094011802b002e0e74813800d03f62bc46eb8177038d00ae01f8025005200dc015801700aa009494e939700520004b04865d0366419201fc5f30052009400b8040806f00dc5eb811c806f0ebc1d0814a802f008c0c5818d002e0ebc600402b826e00a40128023033e063401583af006e0f84000904a806f409c0109018805700a4012802300aa00dc331818d00561204a5a8bfd11764a4414f960317fd00de02a80290cc6000477e94ed29d2) (ReplayFast.packedGroup 4 0x8402a81490e7253a4a3c80270196144c0d28cd2801f002406580110142068c09881c8800f005c0048023000306c468c800f0016000c000800f0362002c0068007217206c42f9800a801f00c4003800f000606c468c977529be196c00383e10be600ba007c2372171001e018800f005a0064009800b11be000c011800707c20f9ca6f811906220e4ca1a8129004a03441e68040805b004c02240158766005200cc5d9000e00d4001401380263464a6f85ef0cc608dc2f9800f000600140168039007a5474667801907d500f6001803d024a48c40448050807b008c7b2958f049900e6a6f802d07be0f6c01c93b10116022432f8f548073003ca8880971ea900b60018023001e1d34bef8f33238619f4342827907b600b40f684d503aa0234be28560805b3ccc33e800f0426563c01b40138cc6001c09a8012801f47441f092c10006001c0168039007e00c400691d10622003c1ef80c3008617aca338d80807347441f08045006100b69d380158012000a007d3a7000600248e892c10e9a0754091819d01420f7c9d380090046001c061803f1655000e3318015000e000c3a581bb001d0056009800f005a00e2009c02d00061d3400793a70766546c00a902b06e64ee4095801307d500b600797cf001e018c02a800f00460dec560819f0796))) (q (ReplayFast.packedGroup 3 0x34640068237000a01840cf80cf0045000600680090046000400b80df00a90026006800906e64f2c04983eb001e01540a4809b04ce14e40e681ef27fe07ea007c09300aa46dc4778266801b004c014800f0046000400b830907c2013c0088d81004200340028173033e135485c95cf006d0046010801d0bd6067c008819f0e1e1c2c00b872b004615840ea85548027003c011800107c200aa007c013001e00541ed813300761764004830907c2013c00c802500aa46dc0a4826711de057a012c5d900aa46dc0a4807d0a760cb200cd5cf0c51004e00a83db026600ec2ec8020801f00541ed81330076176400780090362) (q (ReplayFast.packedGroup 1 0x37c0028503262e067c005803f0ba6149c13d86790d16006c01984ac800b001c0008d190be6007a000c0010bb21e040598d19005600042ec87810166) (ReplayFast.packedGroup 0 0xc006800700020fa400281e300be0152002c007000200349e5817b1a32)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37902 : (runProg 6 (evenMask 217) (s37902,get4 s37902 0) p37902).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1.H1 := by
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
  have Z236 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z242 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z257 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z258 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z290 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z291 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z322 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z323 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z327 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z329 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z330 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z332 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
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
  have Z440 := (m.sepC 9 (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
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
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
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
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z717 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z727 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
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
  have Z752 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z753 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z755 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z757 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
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
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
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
  have Z1033 := (m.upC 20 0 [21, 4, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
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
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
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
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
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
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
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
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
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
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1448 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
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
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1575 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1576 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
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
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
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
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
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
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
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
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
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
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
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
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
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
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2445 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2483 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2496 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2636 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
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
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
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
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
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
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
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
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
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
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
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
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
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
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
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
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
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
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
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
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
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
  have Z3898 := (m.poolC true [14] [1, 2] 0 1 (by decide))
  have Z3958 := (m.poolC true [55] [1, 2] 0 1 (by decide))
  have Z3959 := (m.poolC true [55] [1, 2] 1 0 (by decide))
  have Z3971 := (m.poolC true [62] [1, 2] 1 0 (by decide))
  have Z3974 := (m.poolC true [13, 14] [1] 1 0 (by decide))
  have Z3978 := (m.poolC true [13, 21] [1] 1 0 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z3986 := (m.poolC true [13, 25] [1] 1 0 (by decide))
  have Z3987 := (m.poolC true [13, 25] [2] 0 0 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z3994 := (m.poolC true [13, 28] [1] 1 0 (by decide))
  have Z4002 := (m.poolC true [13, 37] [1] 1 0 (by decide))
  have Z4006 := (m.poolC true [13, 38] [1] 1 0 (by decide))
  have Z4008 := (m.poolC true [13, 38] [2] 0 1 (by decide))
  have Z4014 := (m.poolC true [13, 42] [1] 1 0 (by decide))
  have Z4018 := (m.poolC true [13, 44] [1] 1 0 (by decide))
  have Z4034 := (m.poolC true [13, 55] [1] 1 0 (by decide))
  have Z4037 := (m.poolC true [13, 59] [1] 0 0 (by decide))
  have Z4038 := (m.poolC true [13, 59] [1] 1 0 (by decide))
  have Z4039 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4040 := (m.poolC true [13, 59] [2] 0 1 (by decide))
  have Z4042 := (m.poolC true [13, 61] [1] 1 0 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4052 := (m.poolC true [14, 21] [2] 0 1 (by decide))
  have Z4054 := (m.poolC true [14, 22] [1] 1 0 (by decide))
  have Z4056 := (m.poolC true [14, 22] [2] 0 1 (by decide))
  have Z4066 := (m.poolC true [14, 28] [1] 1 0 (by decide))
  have Z4068 := (m.poolC true [14, 28] [2] 0 1 (by decide))
  have Z4076 := (m.poolC true [14, 37] [2] 0 1 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4091 := (m.poolC true [14, 44] [2] 0 0 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4100 := (m.poolC true [14, 49] [2] 0 1 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4105 := (m.poolC true [14, 55] [1] 0 0 (by decide))
  have Z4106 := (m.poolC true [14, 55] [1] 1 0 (by decide))
  have Z4107 := (m.poolC true [14, 55] [2] 0 0 (by decide))
  have Z4108 := (m.poolC true [14, 55] [2] 0 1 (by decide))
  have Z4109 := (m.poolC true [14, 59] [1] 0 0 (by decide))
  have Z4110 := (m.poolC true [14, 59] [1] 1 0 (by decide))
  have Z4111 := (m.poolC true [14, 59] [2] 0 0 (by decide))
  have Z4112 := (m.poolC true [14, 59] [2] 0 1 (by decide))
  have Z4114 := (m.poolC true [14, 61] [1] 1 0 (by decide))
  have Z4115 := (m.poolC true [14, 61] [2] 0 0 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4167 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4171 := (m.poolC true [21, 50] [2] 0 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4175 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4177 := (m.poolC true [21, 59] [1] 0 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4187 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4224 := (m.poolC true [22, 44] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4239 := (m.poolC true [22, 55] [2] 0 0 (by decide))
  have Z4241 := (m.poolC true [22, 59] [1] 0 0 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4301 := (m.poolC true [25, 59] [1] 0 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 59] [2] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4378 := (m.poolC true [28, 38] [1] 1 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [2] 0 1 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4407 := (m.poolC true [28, 55] [2] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4409 := (m.poolC true [28, 59] [1] 0 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4412 := (m.poolC true [28, 59] [2] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4499 := (m.poolC true [37, 55] [2] 0 0 (by decide))
  have Z4501 := (m.poolC true [37, 59] [1] 0 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4503 := (m.poolC true [37, 59] [2] 0 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4539 := (m.poolC true [38, 55] [2] 0 0 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4544 := (m.poolC true [38, 59] [2] 0 1 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4607 := (m.poolC true [42, 55] [2] 0 0 (by decide))
  have Z4609 := (m.poolC true [42, 59] [1] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4611 := (m.poolC true [42, 59] [2] 0 0 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4637 := (m.poolC true [44, 59] [1] 0 0 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4639 := (m.poolC true [44, 59] [2] 0 0 (by decide))
  have Z4640 := (m.poolC true [44, 59] [2] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4661 := (m.poolC true [47, 59] [1] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 59] [1] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [2] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4681 := (m.poolC true [49, 59] [1] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 55] [2] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [1] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [2] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4721 := (m.poolC true [59, 61] [1] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4725 := (m.poolC true [59, 62] [1] 0 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4729 := (m.poolC true [61, 62] [1] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4739 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [13, 14, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [13, 38, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [13, 38, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [14, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [14, 44, 49] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [14, 49, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [22, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [22, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [22, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [38, 44, 49] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [38, 49, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [38, 49, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [38, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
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
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6016 := (m.poolC false [5, 45] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6077 := (m.poolC false [6, 39] [48] 0 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6088 := (m.poolC false [6, 45] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6145 := (m.poolC false [9, 39] [48] 0 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6220 := (m.poolC false [10, 45] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6280 := (m.poolC false [12, 45] [60] 0 1 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 45] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6377 := (m.poolC false [17, 39] [48] 0 0 (by decide))
  have Z6379 := (m.poolC false [17, 39] [60] 0 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 29] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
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
  have Z6487 := (m.poolC false [23, 51] [60] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6545 := (m.poolC false [29, 39] [48] 0 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6556 := (m.poolC false [29, 45] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6560 := (m.poolC false [29, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6573 := (m.poolC false [30, 34] [48] 0 0 (by decide))
  have Z6577 := (m.poolC false [30, 39] [48] 0 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 45] [60] 0 1 (by decide))
  have Z6589 := (m.poolC false [30, 46] [48] 0 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6593 := (m.poolC false [30, 51] [48] 0 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6661 := (m.poolC false [39, 46] [48] 0 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6689 := (m.poolC false [45, 46] [48] 0 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6692 := (m.poolC false [45, 46] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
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
  have Z6865 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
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
  have Z6968 := (m.poolC false [6, 18, 46] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [6, 30, 33] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [6, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [6, 30, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [6, 30, 51] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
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
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 29, 51] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 45] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 45] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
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
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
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
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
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
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 45, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  intro h16 h46 h47 h60 h64 h78 h91 h95 h96 h106 h109 h114 h120 h124 h128
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u27 := (R u91 Z1341 91)
  have u32 := (R u96 Z1606 96)
  have u42 := (R u106 Z2136 106)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s37902 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3545,(R (R Z7262 u47 47) u95 95),(R u1 Z4 1)⟩,⟨Z882,(R Z4714 u120 120),Z882,Z882⟩,⟨(R Z1736 u42 42),(R Z5332 u109 109),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u128 Z2497 128),Z6453,(R u128 Z2497 128),(R u128 Z2497 128)⟩⟩,⟨⟨(R u68 Z167 68),Z3778,(R Z7421 u16 16),(R u68 Z167 68)⟩,⟨Z1088,(R Z4847 u78 78),Z1088,Z1088⟩,⟨(R Z1946 u46 46),(R (R Z5585 u60 60) u124 124),(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨(R u117 Z2743 117),(R Z6728 u47 47),(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨(R u4 Z353 4),(R (R (R Z4040 u60 60) u78 78) u124 124),(R Z7533 u95 95),(R u4 Z353 4)⟩,⟨Z1235,Z5005,Z1235,Z1235⟩,⟨Z2052,(R (R (R Z5820 u60 60) u109 109) u124 124),Z2052,Z2052⟩,⟨(R u121 Z2930 121),Z6907,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u68 Z589 68),Z4388,(R (R Z7773 u47 47) u95 95),(R u68 Z589 68)⟩,⟨Z1469,(R (R Z5168 u109 109) u120 120),Z1469,Z1469⟩,⟨Z2234,Z6118,Z2234,Z2234⟩,⟨(R u128 (R u96 Z3300 96) 128),(R Z7076 u16 16),(R u128 (R u96 Z3300 96) 128),(R u128 (R u96 Z3300 96) 128)⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z3595,(R Z7301 u16 16),(R u65 Z22 65)⟩,⟨(R u91 Z948 91),(R Z4744 u78 78),(R u91 Z948 91),(R u91 Z948 91)⟩,⟨Z1797,(R Z5386 u120 120),Z1797,Z1797⟩,⟨Z2585,(R Z6498 u95 95),Z2585,Z2585⟩⟩,⟨⟨(R u65 Z212 65),Z3827,(R (R Z7441 u16 16) u47 47),(R u65 Z212 65)⟩,⟨Z1119,(R (R Z4878 u78 78) u109 109),Z1119,Z1119⟩,⟨Z1968,(R (R Z5690 u60 60) u124 124),Z1968,Z1968⟩,⟨(R u53 Z2760 53),(R Z6775 u46 46),(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4106 u120 120),(R Z7634 u95 95),(R u65 Z415 65)⟩,⟨Z1302,(R (R (R Z5044 u60 60) u114 114) u124 124),Z1302,Z1302⟩,⟨(R u57 Z2095 57),(R (R (R Z5860 u60 60) u114 114) u124 124),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u57 Z2951 57),(R Z6956 u47 47),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R (R Z649 u78 78) u109 109),(R Z4499 u120 120),(R Z7820 u47 47),(R (R Z649 u78 78) u109 109)⟩,⟨Z1506,Z5197,Z1506,Z1506⟩,⟨Z2275,(R Z6222 u47 47),Z2275,Z2275⟩,⟨Z3353,(R Z7109 u95 95),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3647,(R Z7350 u47 47),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u4 Z989 4),(R Z4773 u78 78),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u4 Z1831 4),(R (R (R Z5412 u60 60) u120 120) u124 124),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2666,(R Z6582 u95 95),Z2666,Z2666⟩⟩,⟨⟨Z270,Z3876,(R Z7463 u16 16),Z270⟩,⟨Z1143,(R (R (R Z4902 u60 60) u78 78) u124 124),Z1143,Z1143⟩,⟨(R Z2001 u47 47),(R (R Z5726 u109 109) u114 114),(R Z2001 u47 47),(R Z2001 u47 47)⟩,⟨(R u53 Z2820 53),(R Z6809 u95 95),(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R u106 Z476 106),(R Z4167 u114 114),Z7676,(R u106 Z476 106)⟩,⟨Z1335,Z5077,Z1335,Z1335⟩,⟨(R u106 Z2175 106),Z5974,(R u106 Z2175 106),(R u106 Z2175 106)⟩,⟨(R u57 (R u53 Z3110 53) 57),Z6999,(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨Z733,(R (R Z4611 u60 60) u124 124),Z733,Z733⟩,⟨(R u96 Z1541 96),Z5259,(R u96 Z1541 96),(R u96 Z1541 96)⟩,⟨Z2435,(R Z6304 u16 16),Z2435,Z2435⟩,⟨Z3413,(R Z7139 u95 95),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3727,(R (R Z7392 u46 46) u47 47),(R u4 Z145 4)⟩,⟨(R u53 Z1032 53),(R (R (R Z4796 u60 60) u78 78) u124 124),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z1865,Z5557,Z1865,Z1865⟩,⟨(R u53 Z2721 53),(R Z6658 u46 46),(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨Z317,(R Z3978 u78 78),Z7502,Z317⟩,⟨(R Z1179 u95 95),(R (R Z4949 u60 60) u124 124),(R Z1179 u95 95),(R Z1179 u95 95)⟩,⟨Z2024,(R (R (R Z5793 u60 60) u109 109) u124 124),Z2024,Z2024⟩,⟨Z2882,(R (R Z6852 u46 46) u95 95),Z2882,Z2882⟩⟩,⟨⟨(R u91 Z538 91),(R (R Z4241 u60 60) u124 124),(R Z7728 u46 46),(R u91 Z538 91)⟩,⟨(R u91 Z1391 91),(R Z5134 u120 120),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2204,Z6054,Z2204,Z2204⟩,⟨(R u128 Z3198 128),(R Z7038 u16 16),(R u128 Z3198 128),(R u128 Z3198 128)⟩⟩,⟨⟨(R u96 Z792 96),(R (R Z4661 u60 60) u124 124),(R u96 Z792 96),(R u96 Z792 96)⟩,⟨(R u128 (R u96 Z1648 96) 128),(R Z5291 u109 109),(R u128 (R u96 Z1648 96) 128),(R u128 (R u96 Z1648 96) 128)⟩,⟨(R (R (R Z2480 u16 16) u46 46) u64 64),Z6358,(R (R (R Z2480 u16 16) u46 46) u64 64),(R (R (R Z2480 u16 16) u46 46) u64 64)⟩,⟨Z3489,(R Z7192 u16 16),Z3489,Z3489⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3550,(R Z7279 u46 46),(R u1 Z9 1)⟩,⟨Z895,(R Z4720 u120 120),Z895,Z895⟩,⟨(R u106 Z1743 106),Z5338,(R u106 Z1743 106),(R u106 Z1743 106)⟩,⟨Z2502,Z6462,Z2502,Z2502⟩⟩,⟨⟨(R u68 Z171 68),Z3786,(R Z7426 u16 16),(R u68 Z171 68)⟩,⟨Z1100,(R Z4852 u78 78),Z1100,Z1100⟩,⟨Z1951,(R Z5659 u120 120),Z1951,Z1951⟩,⟨(R u117 Z2748 117),Z6738,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u68 Z367 68),Z4054,(R Z7554 u47 47),(R u68 Z367 68)⟩,⟨(R u121 (R u91 Z1265 91) 121),(R Z5021 u109 109),(R u121 (R u91 Z1265 91) 121),(R u121 (R u91 Z1265 91) 121)⟩,⟨Z2058,(R (R Z5833 u109 109) u120 120),Z2058,Z2058⟩,⟨(R u121 Z2934 121),(R Z6923 u95 95),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z599,(R Z4400 u114 114),(R (R Z7784 u47 47) u95 95),Z599⟩,⟨Z1473,(R (R Z5175 u60 60) u124 124),Z1473,Z1473⟩,⟨Z2239,Z6138,Z2239,Z2239⟩,⟨Z3319,(R Z7080 u16 16),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3610,(R Z7305 u16 16),(R u65 Z26 65)⟩,⟨(R u91 Z958 91),(R (R (R Z4748 u60 60) u78 78) u124 124),(R u91 Z958 91),(R u91 Z958 91)⟩,⟨Z1805,(R Z5390 u109 109),Z1805,Z1805⟩,⟨Z2635,Z6538,Z2635,Z2635⟩⟩,⟨⟨(R u65 Z219 65),Z3831,(R Z7448 u16 16),(R u65 Z219 65)⟩,⟨Z1123,(R (R Z4882 u78 78) u109 109),Z1123,Z1123⟩,⟨Z1972,(R (R (R Z5702 u60 60) u120 120) u124 124),Z1972,Z1972⟩,⟨(R u117 Z2787 117),(R Z6782 u16 16),(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4110 u60 60) u124 124),(R Z7643 u95 95),(R u65 Z424 65)⟩,⟨Z1313,(R Z5052 u120 120),Z1313,Z1313⟩,⟨(R u121 (R u106 Z2117 106) 121),(R (R Z5866 u60 60) u124 124),(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨(R u121 Z2979 121),(R Z6968 u47 47),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z658,Z4510,(R Z7834 u47 47),Z658⟩,⟨Z1510,Z5203,Z1510,Z1510⟩,⟨(R (R Z2316 u46 46) u47 47),Z6262,(R (R Z2316 u46 46) u47 47),(R (R Z2316 u46 46) u47 47)⟩,⟨Z3372,Z7118,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3675,(R Z7358 u46 46),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u68 Z1004 68),(R (R Z4778 u78 78) u114 114),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u4 Z1837 4),Z5417,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2672,(R Z6593 u95 95),Z2672,Z2672⟩⟩,⟨⟨(R Z279 u78 78),Z3880,(R (R Z7470 u16 16) u46 46),(R Z279 u78 78)⟩,⟨Z1153,Z4912,Z1153,Z1153⟩,⟨Z2008,(R (R Z5735 u60 60) u124 124),Z2008,Z2008⟩,⟨(R u117 Z2844 117),(R Z6825 u46 46),(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨(R Z514 u27 27),(R (R Z4177 u60 60) u124 124),Z7691,(R Z514 u27 27)⟩,⟨Z1339,(R (R Z5085 u60 60) u124 124),Z1339,Z1339⟩,⟨(R u106 Z2179 106),Z5990,(R u106 Z2179 106),(R u106 Z2179 106)⟩,⟨(R u121 (R u117 Z3136 117) 121),(R Z7004 u95 95),(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨Z740,(R (R Z4628 u109 109) u114 114),Z740,Z740⟩,⟨Z1568,Z5266,Z1568,Z1568⟩,⟨Z2445,(R (R Z6316 u16 16) u95 95),Z2445,Z2445⟩,⟨Z3420,(R Z7160 u47 47),Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3733,(R Z7399 u16 16),(R u4 Z154 4)⟩,⟨(R u117 Z1053 117),(R Z4817 u78 78),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u53 Z1885 53),(R (R (R Z5563 u60 60) u109 109) u124 124),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u53 Z2728 53),(R Z6674 u46 46),(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨Z327,(R Z3987 u78 78),(R Z7509 u47 47),Z327⟩,⟨Z1186,(R Z4973 u114 114),Z1186,Z1186⟩,⟨Z2028,(R (R Z5803 u114 114) u120 120),Z2028,Z2028⟩,⟨(R u57 Z2914 57),(R Z6871 u47 47),(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u4 Z554 4),Z4250,(R Z7739 u95 95),(R u4 Z554 4)⟩,⟨(R (R Z1415 u27 27) u32 32),Z5139,(R (R Z1415 u27 27) u32 32),(R (R Z1415 u27 27) u32 32)⟩,⟨Z2216,Z6074,Z2216,Z2216⟩,⟨Z3211,(R Z7053 u16 16),Z3211,Z3211⟩⟩,⟨⟨(R Z806 u78 78),Z4668,(R Z806 u78 78),(R Z806 u78 78)⟩,⟨(R u128 (R u96 Z1652 96) 128),(R Z5301 u114 114),(R u128 (R u96 Z1652 96) 128),(R u128 (R u96 Z1652 96) 128)⟩,⟨Z2485,Z6377,Z2485,Z2485⟩,⟨Z3500,(R Z7197 u16 16),Z3500,Z3500⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3582,(R Z7290 u47 47),(R u1 Z13 1)⟩,⟨(R Z914 u114 114),(R (R Z4726 u60 60) u124 124),(R Z914 u114 114),(R Z914 u114 114)⟩,⟨Z1782,(R Z5359 u120 120),Z1782,Z1782⟩,⟨(R u57 (R u53 Z2524 53) 57),Z6471,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩⟩,⟨⟨Z175,Z3794,(R (R Z7431 u16 16) u47 47),Z175⟩,⟨Z1107,(R (R (R Z4856 u60 60) u78 78) u124 124),Z1107,Z1107⟩,⟨Z1959,(R Z5672 u109 109),Z1959,Z1959⟩,⟨(R u117 Z2752 117),Z6746,(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R u68 Z377 68),Z4076,Z7568,(R u68 Z377 68)⟩,⟨(R u121 (R u91 Z1274 91) 121),(R (R Z5030 u109 109) u114 114),(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨Z2067,(R (R (R Z5840 u60 60) u114 114) u124 124),Z2067,Z2067⟩,⟨(R u121 Z2938 121),(R (R Z6937 u16 16) u95 95),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨Z615,(R (R Z4409 u60 60) u124 124),(R (R Z7792 u46 46) u95 95),Z615⟩,⟨Z1490,(R Z5182 u114 114),Z1490,Z1490⟩,⟨Z2247,(R Z6154 u46 46),Z2247,Z2247⟩,⟨Z3327,(R Z7086 u95 95),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3632,(R Z7328 u46 46),(R u65 Z30 65)⟩,⟨(R u4 Z973 4),(R Z4754 u78 78),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1815,(R Z5395 u109 109),Z1815,Z1815⟩,⟨Z2647,(R Z6554 u46 46),Z2647,Z2647⟩⟩,⟨⟨Z242,Z3837,(R (R Z7453 u16 16) u95 95),Z242⟩,⟨Z1127,(R (R (R Z4890 u78 78) u114 114) u120 120),Z1127,Z1127⟩,⟨Z1976,Z5707,Z1976,Z1976⟩,⟨Z2806,(R Z6787 u16 16),Z2806,Z2806⟩⟩,⟨⟨(R u65 Z431 65),Z4115,Z7647,(R u65 Z431 65)⟩,⟨Z1320,Z5056,Z1320,Z1320⟩,⟨(R u106 Z2163 106),(R (R (R Z5870 u60 60) u120 120) u124 124),(R u106 Z2163 106),(R u106 Z2163 106)⟩,⟨(R u57 Z3011 57),(R Z6979 u47 47),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨Z705,(R (R Z4544 u60 60) u124 124),(R Z7840 u47 47),Z705⟩,⟨Z1520,Z5207,Z1520,Z1520⟩,⟨(R Z2321 u47 47),(R Z6278 u46 46),(R Z2321 u47 47),(R Z2321 u47 47)⟩,⟨Z3380,Z7126,Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3683,(R (R Z7367 u47 47) u95 95),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u68 Z1012 68),(R Z4785 u78 78),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u68 Z1853 68),Z5531,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R Z2690 u60 60),Z6610,(R Z2690 u60 60),(R Z2690 u60 60)⟩⟩,⟨⟨Z291,Z3884,(R Z7477 u16 16),Z291⟩,⟨Z1161,Z4920,Z1161,Z1161⟩,⟨Z2013,Z5746,Z2013,Z2013⟩,⟨(R u117 Z2848 117),(R Z6836 u47 47),(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨(R Z519 u27 27),Z4187,(R Z7698 u95 95),(R Z519 u27 27)⟩,⟨(R u91 Z1375 91),Z5104,(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨(R u106 Z2183 106),Z6006,(R u106 Z2183 106),(R u106 Z2183 106)⟩,⟨Z3176,(R Z7018 u46 46),Z3176,Z3176⟩⟩,⟨⟨Z749,(R (R (R Z4637 u60 60) u109 109) u124 124),Z749,Z749⟩,⟨(R (R Z1575 u27 27) u32 32),(R (R Z5282 u60 60) u124 124),(R (R Z1575 u27 27) u32 32),(R (R Z1575 u27 27) u32 32)⟩,⟨(R Z2449 u109 109),(R Z6328 u16 16),(R Z2449 u109 109),(R Z2449 u109 109)⟩,⟨Z3427,(R Z7168 u46 46),Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3739,(R Z7405 u16 16),(R u4 Z158 4)⟩,⟨(R u117 Z1062 117),(R Z4824 u78 78),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u117 Z1907 117),Z5570,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u53 Z2735 53),(R (R Z6690 u46 46) u47 47),(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨Z332,(R Z4006 u78 78),Z7516,Z332⟩,⟨(R Z1207 u32 32),Z4991,(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨Z2033,(R (R (R Z5811 u60 60) u120 120) u124 124),Z2033,Z2033⟩,⟨(R u57 Z2919 57),(R Z6886 u16 16),(R u57 Z2919 57),(R u57 Z2919 57)⟩⟩,⟨⟨(R u4 Z566 4),(R (R Z4302 u60 60) u124 124),(R Z7755 u46 46),(R u4 Z566 4)⟩,⟨(R (R Z1420 u32 32) u60 60),Z5146,(R (R Z1420 u32 32) u60 60),(R (R Z1420 u32 32) u60 60)⟩,⟨Z2222,(R Z6088 u46 46),Z2222,Z2222⟩,⟨(R (R Z3235 u47 47) u64 64),(R Z7065 u47 47),(R (R Z3235 u47 47) u64 64),(R (R Z3235 u47 47) u64 64)⟩⟩,⟨⟨(R u65 Z843 65),(R (R (R Z4682 u60 60) u114 114) u124 124),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u65 Z1689 65),(R (R (R Z5307 u60 60) u120 120) u124 124),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2489,Z6394,Z2489,Z2489⟩,⟨Z3527,(R Z7212 u47 47),Z3527,Z3527⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3589,(R Z7297 u16 16),(R u1 Z17 1)⟩,⟨(R Z938 u27 27),Z4732,(R Z938 u27 27),(R Z938 u27 27)⟩,⟨Z1790,(R Z5369 u120 120),Z1790,Z1790⟩,⟨Z2572,(R Z6482 u47 47),Z2572,Z2572⟩⟩,⟨⟨(R u65 Z202 65),Z3806,(R Z7436 u16 16),(R u65 Z202 65)⟩,⟨Z1114,(R (R Z4872 u78 78) u120 120),Z1114,Z1114⟩,⟨Z1964,(R (R Z5683 u109 109) u120 120),Z1964,Z1964⟩,⟨(R u53 Z2756 53),(R Z6764 u16 16),(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨Z387,(R Z4092 u109 109),Z7586,Z387⟩,⟨(R u121 Z1280 121),(R Z5035 u109 109),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R Z2080 u120 120),(R (R Z5851 u60 60) u124 124),(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨(R u121 Z2943 121),(R (R Z6942 u16 16) u46 46),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z639,Z4416,(R Z7805 u47 47),Z639⟩,⟨Z1498,(R Z5189 u120 120),Z1498,Z1498⟩,⟨(R (R Z2268 u42 42) u60 60),(R Z6174 u16 16),(R (R Z2268 u42 42) u60 60),(R (R Z2268 u42 42) u60 60)⟩,⟨Z3337,Z7093,Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3641,(R Z7339 u46 46),(R u65 Z34 65)⟩,⟨(R u4 Z982 4),(R (R (R Z4765 u60 60) u78 78) u124 124),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u4 Z1822 4),(R (R Z5404 u114 114) u120 120),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2659,Z6562,Z2659,Z2659⟩⟩,⟨⟨Z251,Z3868,(R (R (R Z7457 u16 16) u46 46) u95 95),Z251⟩,⟨Z1132,(R (R (R (R Z4898 u60 60) u78 78) u120 120) u124 124),Z1132,Z1132⟩,⟨Z1984,(R Z5721 u120 120),Z1984,Z1984⟩,⟨(R u53 Z2810 53),(R Z6791 u16 16),(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨Z461,Z4126,(R (R Z7657 u47 47) u95 95),Z461⟩,⟨Z1328,Z5071,Z1328,Z1328⟩,⟨(R u106 Z2169 106),Z5958,(R u106 Z2169 106),(R u106 Z2169 106)⟩,⟨(R u121 (R u91 Z3038 91) 121),(R Z6989 u47 47),(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨Z722,(R Z4606 u120 120),Z722,Z722⟩,⟨Z1533,(R (R Z5232 u60 60) u124 124),Z1533,Z1533⟩,⟨(R (R Z2398 u78 78) u109 109),Z6286,(R (R Z2398 u78 78) u109 109),(R (R Z2398 u78 78) u109 109)⟩,⟨Z3386,Z7132,Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3692,(R Z7385 u47 47),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1018,(R Z4792 u78 78),Z1018,Z1018⟩,⟨(R u68 Z1860 68),Z5541,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R (R Z2715 u114 114) u120 120),(R Z6638 u46 46),(R (R Z2715 u114 114) u120 120),(R (R Z2715 u114 114) u120 120)⟩⟩,⟨⟨Z304,(R Z3958 u120 120),(R (R Z7486 u16 16) u47 47),Z304⟩,⟨Z1174,(R (R Z4934 u60 60) u124 124),Z1174,Z1174⟩,⟨Z2020,(R (R Z5750 u60 60) u124 124),Z2020,Z2020⟩,⟨Z2872,(R Z6844 u46 46),Z2872,Z2872⟩⟩,⟨⟨(R u91 Z529 91),(R Z4230 u114 114),(R Z7719 u46 46),(R u91 Z529 91)⟩,⟨(R u91 Z1387 91),(R (R Z5112 u60 60) u124 124),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u106 Z2187 106),(R Z6018 u47 47),(R u106 Z2187 106),(R u106 Z2187 106)⟩,⟨(R (R Z3182 u46 46) u64 64),Z7025,(R (R Z3182 u46 46) u64 64),(R (R Z3182 u46 46) u64 64)⟩⟩,⟨⟨(R Z755 u95 95),(R Z4642 u109 109),(R Z755 u95 95),(R Z755 u95 95)⟩,⟨(R u96 Z1644 96),(R (R Z5286 u109 109) u114 114),(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨Z2454,(R (R Z6338 u16 16) u47 47),Z2454,Z2454⟩,⟨Z3443,(R Z7185 u47 47),Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3759,(R Z7412 u16 16),(R u68 Z163 68)⟩,⟨(R u117 Z1069 117),(R Z4842 u78 78),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z1924,(R (R (R Z5581 u60 60) u120 120) u124 124),Z1924,Z1924⟩,⟨(R u117 Z2739 117),(R Z6716 u16 16),(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨(R u4 Z340 4),(R (R Z4034 u78 78) u120 120),Z7525,(R u4 Z340 4)⟩,⟨(R u96 Z1216 96),(R (R Z4999 u60 60) u124 124),(R u96 Z1216 96),(R u96 Z1216 96)⟩,⟨Z2040,(R (R Z5815 u60 60) u124 124),Z2040,Z2040⟩,⟨(R u57 Z2926 57),Z6895,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u68 Z581 68),Z4310,Z7761,(R u68 Z581 68)⟩,⟨(R u96 Z1431 96),(R (R Z5162 u60 60) u124 124),(R u96 Z1431 96),(R u96 Z1431 96)⟩,⟨Z2226,Z6106,Z2226,Z2226⟩,⟨(R u128 Z3245 128),(R Z7071 u16 16),(R u128 Z3245 128),(R u128 Z3245 128)⟩⟩,⟨⟨(R u65 Z854 65),(R Z4695 u120 120),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u65 Z1700 65),(R (R Z5311 u60 60) u124 124),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2493,Z6418,Z2493,Z2493⟩,⟨Z3536,(R Z7245 u47 47),Z3536,Z3536⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3546,(R Z7269 u47 47),(R u1 Z5 1)⟩,⟨Z885,(R Z4716 u120 120),Z885,Z885⟩,⟨(R Z1738 u42 42),Z5333,(R Z1738 u42 42),(R Z1738 u42 42)⟩,⟨Z2498,Z6454,Z2498,Z2498⟩⟩,⟨⟨(R u68 Z168 68),Z3780,(R Z7423 u16 16),(R u68 Z168 68)⟩,⟨Z1090,(R Z4848 u78 78),Z1090,Z1090⟩,⟨(R Z1948 u46 46),Z5586,(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R u117 Z2744 117),(R Z6733 u16 16),(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u68 Z361 68),(R Z4042 u78 78),(R Z7537 u95 95),(R u68 Z361 68)⟩,⟨(R u57 Z1242 57),(R (R Z5009 u60 60) u124 124),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2053,(R (R (R (R Z5825 u60 60) u109 109) u114 114) u124 124),Z2053,Z2053⟩,⟨(R u121 Z2931 121),(R Z6914 u47 47),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u68 Z590 68),(R Z4390 u109 109),(R (R Z7779 u47 47) u95 95),(R u68 Z590 68)⟩,⟨Z1470,(R (R (R Z5169 u60 60) u109 109) u124 124),Z1470,Z1470⟩,⟨Z2236,Z6126,Z2236,Z2236⟩,⟨(R u128 (R u96 Z3306 96) 128),(R Z7077 u16 16),(R u128 (R u96 Z3306 96) 128),(R u128 (R u96 Z3306 96) 128)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3596,(R Z7302 u16 16),(R u65 Z23 65)⟩,⟨(R u91 Z952 91),(R (R Z4745 u78 78) u114 114),(R u91 Z952 91),(R u91 Z952 91)⟩,⟨Z1799,(R (R Z5387 u60 60) u124 124),Z1799,Z1799⟩,⟨Z2613,Z6502,Z2613,Z2613⟩⟩,⟨⟨(R u65 Z213 65),Z3828,(R Z7442 u16 16),(R u65 Z213 65)⟩,⟨Z1120,(R (R (R Z4879 u78 78) u109 109) u120 120),Z1120,Z1120⟩,⟨Z1969,(R (R Z5694 u114 114) u120 120),Z1969,Z1969⟩,⟨(R u53 Z2761 53),(R Z6776 u47 47),(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4107 u120 120),(R Z7639 u46 46),(R u65 Z418 65)⟩,⟨Z1305,(R Z5046 u114 114),Z1305,Z1305⟩,⟨(R u57 Z2100 57),(R (R (R Z5861 u60 60) u114 114) u124 124),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u57 Z2953 57),Z6961,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R (R Z650 u78 78) u109 109),(R (R Z4501 u60 60) u124 124),(R Z7823 u46 46),(R (R Z650 u78 78) u109 109)⟩,⟨Z1507,Z5199,Z1507,Z1507⟩,⟨(R u106 Z2279 106),(R Z6224 u47 47),(R u106 Z2279 106),(R u106 Z2279 106)⟩,⟨Z3355,Z7112,Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3649,(R Z7353 u95 95),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u4 Z990 4),(R Z4775 u78 78),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u4 Z1833 4),(R Z5413 u120 120),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2667,(R (R Z6588 u46 46) u95 95),Z2667,Z2667⟩⟩,⟨⟨(R Z275 u78 78),Z3877,(R (R Z7464 u16 16) u46 46),(R Z275 u78 78)⟩,⟨Z1146,(R Z4903 u78 78),Z1146,Z1146⟩,⟨(R Z2003 u47 47),(R (R (R Z5729 u60 60) u109 109) u124 124),(R Z2003 u47 47),(R Z2003 u47 47)⟩,⟨(R u53 Z2821 53),(R Z6814 u46 46),(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u106 Z482 106),Z4171,(R (R Z7682 u46 46) u47 47),(R u106 Z482 106)⟩,⟨Z1336,Z5079,Z1336,Z1336⟩,⟨(R u106 Z2176 106),Z5978,(R u106 Z2176 106),(R u106 Z2176 106)⟩,⟨(R u57 (R u53 Z3116 53) 57),(R Z7001 u95 95),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨Z735,(R (R Z4612 u60 60) u124 124),Z735,Z735⟩,⟨Z1544,(R Z5260 u109 109),Z1544,Z1544⟩,⟨Z2436,(R Z6306 u16 16),Z2436,Z2436⟩,⟨Z3415,(R (R Z7142 u47 47) u95 95),Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u4 Z146 4),Z3729,(R Z7393 u46 46),(R u4 Z146 4)⟩,⟨(R u53 Z1033 53),(R Z4797 u78 78),(R u53 Z1033 53),(R u53 Z1033 53)⟩,⟨Z1871,Z5558,Z1871,Z1871⟩,⟨(R u53 Z2722 53),(R Z6661 u47 47),(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨Z321,(R Z3982 u78 78),(R Z7503 u95 95),Z321⟩,⟨(R Z1180 u95 95),Z4950,(R Z1180 u95 95),(R Z1180 u95 95)⟩,⟨Z2025,(R Z5794 u109 109),Z2025,Z2025⟩,⟨(R Z2883 u64 64),(R (R Z6853 u47 47) u95 95),(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨Z541,(R (R Z4242 u60 60) u124 124),(R Z7735 u95 95),Z541⟩,⟨(R (R u91 Z1392 91) u95 95),(R (R Z5135 u60 60) u124 124),(R (R u91 Z1392 91) u95 95),(R (R u91 Z1392 91) u95 95)⟩,⟨(R Z2210 u47 47),Z6058,(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨(R u128 Z3199 128),Z7047,(R u128 Z3199 128),(R u128 Z3199 128)⟩⟩,⟨⟨(R u96 Z794 96),(R (R Z4662 u60 60) u124 124),(R u96 Z794 96),(R u96 Z794 96)⟩,⟨(R u96 Z1649 96),(R (R Z5295 u60 60) u124 124),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨Z2481,Z6362,Z2481,Z2481⟩,⟨Z3491,(R (R Z7193 u16 16) u95 95),Z3491,Z3491⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3563,(R Z7280 u47 47),(R u1 Z10 1)⟩,⟨Z901,(R (R Z4721 u60 60) u124 124),Z901,Z901⟩,⟨(R u106 Z1749 106),Z5339,(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨Z2507,Z6466,Z2507,Z2507⟩⟩,⟨⟨(R u68 Z172 68),Z3787,(R Z7427 u16 16),(R u68 Z172 68)⟩,⟨Z1101,(R (R Z4853 u78 78) u114 114),Z1101,Z1101⟩,⟨Z1952,(R (R Z5660 u60 60) u124 124),Z1952,Z1952⟩,⟨(R u117 Z2749 117),Z6740,(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R u68 Z371 68),Z4056,Z7555,(R u68 Z371 68)⟩,⟨(R u121 Z1268 121),(R (R Z5026 u60 60) u124 124),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2060,(R (R (R Z5835 u60 60) u109 109) u124 124),Z2060,Z2060⟩,⟨(R u121 Z2935 121),(R Z6929 u47 47),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨Z602,(R Z4406 u120 120),(R Z7785 u95 95),Z602⟩,⟨Z1478,Z5176,Z1478,Z1478⟩,⟨Z2240,Z6142,Z2240,Z2240⟩,⟨Z3320,Z7083,Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3611,Z7310,(R u65 Z27 65)⟩,⟨(R u91 Z961 91),(R Z4749 u78 78),(R u91 Z961 91),(R u91 Z961 91)⟩,⟨Z1808,(R (R Z5391 u109 109) u114 114),Z1808,Z1808⟩,⟨Z2636,Z6542,Z2636,Z2636⟩⟩,⟨⟨Z225,Z3832,(R (R Z7449 u16 16) u46 46),Z225⟩,⟨Z1124,(R (R Z4885 u78 78) u120 120),Z1124,Z1124⟩,⟨Z1973,(R Z5704 u120 120),Z1973,Z1973⟩,⟨(R u117 Z2788 117),(R Z6783 u16 16),(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4111 u60 60) u124 124),Z7644,(R u65 Z427 65)⟩,⟨Z1316,(R Z5053 u120 120),Z1316,Z1316⟩,⟨(R u121 (R u106 Z2119 106) 121),(R (R Z5867 u60 60) u124 124),(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨(R u121 (R u106 Z2982 106) 121),Z6971,(R u121 (R u106 Z2982 106) 121),(R u121 (R u106 Z2982 106) 121)⟩⟩,⟨⟨Z660,Z4520,Z7835,Z660⟩,⟨Z1517,(R Z5204 u120 120),Z1517,Z1517⟩,⟨(R (R Z2318 u46 46) u47 47),Z6266,(R (R Z2318 u46 46) u47 47),(R (R Z2318 u46 46) u47 47)⟩,⟨Z3373,(R Z7119 u95 95),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3677,(R Z7359 u47 47),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u68 Z1006 68),(R Z4779 u78 78),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u4 Z1838 4),Z5523,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨Z2673,(R Z6594 u95 95),Z2673,Z2673⟩⟩,⟨⟨(R Z280 u78 78),Z3881,(R Z7472 u16 16),(R Z280 u78 78)⟩,⟨Z1154,(R Z4917 u120 120),Z1154,Z1154⟩,⟨Z2010,(R (R Z5739 u114 114) u120 120),Z2010,Z2010⟩,⟨(R u117 Z2845 117),(R Z6826 u47 47),(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨Z515,(R (R Z4178 u60 60) u124 124),(R Z7693 u46 46),Z515⟩,⟨Z1340,Z5086,Z1340,Z1340⟩,⟨(R u106 Z2180 106),(R Z5994 u95 95),(R u106 Z2180 106),(R u106 Z2180 106)⟩,⟨(R u121 (R u117 Z3142 117) 121),(R (R Z7006 u47 47) u95 95),(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨Z742,(R Z4632 u109 109),Z742,Z742⟩,⟨Z1569,Z5267,Z1569,Z1569⟩,⟨Z2446,(R Z6318 u16 16),Z2446,Z2446⟩,⟨Z3422,Z7161,Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3735,(R Z7400 u16 16),(R u4 Z155 4)⟩,⟨(R u117 Z1056 117),(R Z4819 u78 78),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u53 Z1888 53),(R Z5564 u109 109),(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨(R u53 Z2729 53),(R Z6678 u47 47),(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨Z328,(R Z3988 u78 78),Z7510,Z328⟩,⟨Z1189,(R Z4975 u120 120),Z1189,Z1189⟩,⟨Z2029,(R (R (R Z5804 u60 60) u114 114) u124 124),Z2029,Z2029⟩,⟨(R u57 Z2916 57),(R Z6875 u47 47),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u4 Z555 4),Z4266,Z7742,(R u4 Z555 4)⟩,⟨(R (R (R Z1416 u27 27) u32 32) u60 60),(R Z5140 u109 109),(R (R (R Z1416 u27 27) u32 32) u60 60),(R (R (R Z1416 u27 27) u32 32) u60 60)⟩,⟨Z2219,Z6077,Z2219,Z2219⟩,⟨(R (R Z3232 u47 47) u64 64),Z7057,(R (R Z3232 u47 47) u64 64),(R (R Z3232 u47 47) u64 64)⟩⟩,⟨⟨(R u1 Z814 1),(R Z4676 u114 114),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u96 (R Z1653 u95 95) 96),(R Z5303 u120 120),(R u96 (R Z1653 u95 95) 96),(R u96 (R Z1653 u95 95) 96)⟩,⟨(R u128 Z2486 128),Z6379,(R u128 Z2486 128),(R u128 Z2486 128)⟩,⟨Z3501,(R (R Z7198 u16 16) u46 46),Z3501,Z3501⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3583,(R Z7293 u16 16),(R u1 Z14 1)⟩,⟨(R Z915 u114 114),(R (R Z4727 u60 60) u124 124),(R Z915 u114 114),(R Z915 u114 114)⟩,⟨Z1787,(R (R Z5360 u60 60) u124 124),Z1787,Z1787⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6474,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩⟩,⟨⟨(R u1 Z176 1),Z3799,(R Z7432 u16 16),(R u1 Z176 1)⟩,⟨Z1108,(R Z4857 u78 78),Z1108,Z1108⟩,⟨Z1961,(R (R Z5677 u60 60) u124 124),Z1961,Z1961⟩,⟨Z2753,(R Z6749 u16 16),Z2753,Z2753⟩⟩,⟨⟨(R u68 Z378 68),Z4080,(R Z7575 u47 47),(R u68 Z378 68)⟩,⟨(R u121 (R u91 Z1276 91) 121),(R (R Z5032 u109 109) u120 120),(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨(R Z2077 u120 120),(R (R Z5844 u60 60) u124 124),(R Z2077 u120 120),(R Z2077 u120 120)⟩,⟨(R u121 Z2939 121),(R Z6939 u16 16),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z620,(R (R Z4410 u60 60) u124 124),(R (R Z7794 u47 47) u95 95),Z620⟩,⟨(R Z1495 u95 95),(R (R Z5184 u60 60) u124 124),(R Z1495 u95 95),(R Z1495 u95 95)⟩,⟨Z2249,(R Z6158 u47 47),Z2249,Z2249⟩,⟨Z3331,Z7087,Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3633,(R Z7329 u47 47),(R u65 Z31 65)⟩,⟨(R u4 Z976 4),(R Z4757 u78 78),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1816,(R Z5399 u120 120),Z1816,Z1816⟩,⟨Z2648,(R Z6556 u46 46),Z2648,Z2648⟩⟩,⟨⟨Z248,Z3854,(R (R Z7454 u16 16) u95 95),Z248⟩,⟨Z1128,(R (R (R (R Z4891 u60 60) u78 78) u114 114) u124 124),Z1128,Z1128⟩,⟨Z1977,(R Z5717 u109 109),Z1977,Z1977⟩,⟨(R u53 Z2807 53),(R Z6788 u16 16),(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨Z436,Z4116,(R Z7648 u46 46),Z436⟩,⟨Z1322,Z5057,Z1322,Z1322⟩,⟨(R u106 Z2164 106),(R Z5871 u120 120),(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨(R u57 Z3013 57),Z6980,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨Z716,Z4546,(R (R Z7843 u46 46) u47 47),Z716⟩,⟨(R u96 Z1527 96),(R Z5227 u109 109),(R u96 Z1527 96),(R u96 Z1527 96)⟩,⟨(R u106 Z2385 106),(R Z6280 u46 46),(R u106 Z2385 106),(R u106 Z2385 106)⟩,⟨Z3382,(R Z7128 u95 95),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3684,(R Z7373 u46 46),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u68 Z1013 68),(R Z4787 u78 78),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u68 Z1854 68),Z5533,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R Z2692 u60 60),(R Z6614 u46 46),(R Z2692 u60 60),(R Z2692 u60 60)⟩⟩,⟨⟨Z301,Z3885,(R (R Z7479 u16 16) u46 46),Z301⟩,⟨Z1162,Z4923,Z1162,Z1162⟩,⟨Z2014,(R (R (R Z5747 u60 60) u120 120) u124 124),Z2014,Z2014⟩,⟨(R Z2857 u120 120),(R Z6839 u95 95),(R Z2857 u120 120),(R Z2857 u120 120)⟩⟩,⟨⟨Z523,Z4218,(R (R Z7702 u47 47) u95 95),Z523⟩,⟨(R u91 Z1376 91),(R Z5107 u109 109),(R u91 Z1376 91),(R u91 Z1376 91)⟩,⟨(R u106 Z2184 106),Z6010,(R u106 Z2184 106),(R u106 Z2184 106)⟩,⟨(R (R Z3179 u46 46) u64 64),(R Z7019 u47 47),(R (R Z3179 u46 46) u64 64),(R (R Z3179 u46 46) u64 64)⟩⟩,⟨⟨(R Z752 u95 95),(R (R (R Z4638 u60 60) u109 109) u124 124),(R Z752 u95 95),(R Z752 u95 95)⟩,⟨(R (R Z1576 u27 27) u32 32),Z5283,(R (R Z1576 u27 27) u32 32),(R (R Z1576 u27 27) u32 32)⟩,⟨(R Z2450 u109 109),(R Z6330 u16 16),(R Z2450 u109 109),(R Z2450 u109 109)⟩,⟨Z3428,(R Z7170 u47 47),Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3741,(R (R Z7407 u16 16) u46 46),(R u68 Z160 68)⟩,⟨(R u117 Z1064 117),(R Z4825 u78 78),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u117 Z1909 117),(R (R (R Z5574 u60 60) u114 114) u124 124),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u53 Z2736 53),(R (R Z6692 u46 46) u47 47),(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨Z333,(R Z4008 u78 78),(R Z7518 u46 46),Z333⟩,⟨(R Z1208 u32 32),Z4993,(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨Z2036,(R Z5812 u120 120),Z2036,Z2036⟩,⟨(R u57 Z2920 57),Z6888,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u68 Z574 68),(R (R Z4303 u60 60) u124 124),(R Z7756 u47 47),(R u68 Z574 68)⟩,⟨(R u96 (R u91 Z1421 91) 96),Z5147,(R u96 (R u91 Z1421 91) 96),(R u96 (R u91 Z1421 91) 96)⟩,⟨Z2223,(R Z6090 u47 47),Z2223,Z2223⟩,⟨(R Z3237 u47 47),Z7066,(R Z3237 u47 47),(R Z3237 u47 47)⟩⟩,⟨⟨(R u65 Z845 65),(R Z4686 u114 114),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u65 Z1692 65),(R Z5308 u120 120),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u128 Z2490 128),Z6402,(R u128 Z2490 128),(R u128 Z2490 128)⟩,⟨Z3530,(R Z7224 u47 47),Z3530,Z3530⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3591,(R (R Z7298 u16 16) u95 95),(R u1 Z18 1)⟩,⟨Z940,(R Z4739 u78 78),Z940,Z940⟩,⟨Z1793,(R (R Z5370 u60 60) u124 124),Z1793,Z1793⟩,⟨Z2576,Z6486,Z2576,Z2576⟩⟩,⟨⟨(R u65 Z206 65),Z3809,(R Z7438 u16 16),(R u65 Z206 65)⟩,⟨Z1115,(R (R (R Z4873 u60 60) u78 78) u124 124),Z1115,Z1115⟩,⟨Z1965,(R (R (R Z5684 u60 60) u109 109) u124 124),Z1965,Z1965⟩,⟨(R u53 Z2757 53),Z6768,(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4100 u114 114),(R (R Z7602 u47 47) u95 95),(R u1 Z389 1)⟩,⟨Z1288,(R (R Z5039 u60 60) u124 124),Z1288,Z1288⟩,⟨(R Z2081 u120 120),(R (R (R Z5854 u60 60) u114 114) u124 124),(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨(R u121 Z2944 121),(R (R Z6943 u16 16) u47 47),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R Z646 u78 78),Z4418,Z7806,(R Z646 u78 78)⟩,⟨(R Z1499 u95 95),(R (R Z5190 u60 60) u124 124),(R Z1499 u95 95),(R Z1499 u95 95)⟩,⟨(R u106 Z2269 106),Z6206,(R u106 Z2269 106),(R u106 Z2269 106)⟩,⟨Z3341,(R Z7098 u95 95),Z3341,Z3341⟩⟩⟩,⟨⟨⟨Z35,Z3642,(R Z7340 u47 47),Z35⟩,⟨(R u4 Z984 4),(R Z4766 u78 78),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u4 Z1825 4),(R (R (R Z5405 u60 60) u114 114) u124 124),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2660,(R Z6570 u95 95),Z2660,Z2660⟩⟩,⟨⟨Z257,Z3873,(R (R (R Z7458 u16 16) u47 47) u95 95),Z257⟩,⟨Z1134,(R (R Z4899 u78 78) u120 120),Z1134,Z1134⟩,⟨Z1990,(R (R Z5722 u60 60) u124 124),Z1990,Z1990⟩,⟨(R u53 Z2817 53),Z6796,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R Z462 u42 42),Z4154,(R Z7658 u95 95),(R Z462 u42 42)⟩,⟨Z1329,Z5072,Z1329,Z1329⟩,⟨(R u106 Z2171 106),Z5962,(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨(R u121 Z3039 121),Z6993,(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R (R Z727 u16 16) u47 47),(R Z4607 u120 120),(R (R Z727 u16 16) u47 47),(R (R Z727 u16 16) u47 47)⟩,⟨Z1535,Z5234,Z1535,Z1535⟩,⟨Z2432,(R Z6294 u16 16),Z2432,Z2432⟩,⟨Z3388,(R Z7133 u46 46),Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3696,Z7386,(R u68 (R u65 Z117 65) 68)⟩,⟨Z1023,(R (R Z4793 u78 78) u114 114),Z1023,Z1023⟩,⟨(R u68 Z1862 68),(R Z5551 u109 109),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R (R Z2716 u114 114) u124 124),(R Z6642 u47 47),(R (R Z2716 u114 114) u124 124),(R (R Z2716 u114 114) u124 124)⟩⟩,⟨⟨Z306,(R Z3959 u120 120),Z7495,Z306⟩,⟨(R Z1176 u95 95),Z4935,(R Z1176 u95 95),(R Z1176 u95 95)⟩,⟨Z2021,(R (R Z5751 u60 60) u124 124),Z2021,Z2021⟩,⟨Z2878,(R Z6845 u47 47),Z2878,Z2878⟩⟩,⟨⟨(R u91 Z531 91),Z4234,Z7721,(R u91 Z531 91)⟩,⟨(R (R u91 Z1388 91) u95 95),Z5113,(R (R u91 Z1388 91) u95 95),(R (R u91 Z1388 91) u95 95)⟩,⟨(R u106 Z2188 106),Z6022,(R u106 Z2188 106),(R u106 Z2188 106)⟩,⟨(R Z3183 u46 46),(R Z7028 u47 47),(R Z3183 u46 46),(R Z3183 u46 46)⟩⟩,⟨⟨(R Z756 u95 95),(R Z4644 u109 109),(R Z756 u95 95),(R Z756 u95 95)⟩,⟨(R u128 (R u96 Z1645 96) 128),(R (R Z5288 u109 109) u120 120),(R u128 (R u96 Z1645 96) 128),(R u128 (R u96 Z1645 96) 128)⟩,⟨(R (R (R Z2475 u46 46) u47 47) u64 64),(R (R Z6340 u16 16) u47 47),(R (R (R Z2475 u46 46) u47 47) u64 64),(R (R (R Z2475 u46 46) u47 47) u64 64)⟩,⟨Z3456,(R Z7188 u16 16),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3762,(R Z7417 u16 16),(R u68 Z164 68)⟩,⟨Z1070,(R Z4844 u78 78),Z1070,Z1070⟩,⟨Z1931,(R Z5582 u120 120),Z1931,Z1931⟩,⟨(R u117 Z2740 117),Z6718,(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R u4 Z341 4),(R (R (R Z4037 u60 60) u78 78) u124 124),(R Z7527 u46 46),(R u4 Z341 4)⟩,⟨(R u96 Z1219 96),Z5000,(R u96 Z1219 96),(R u96 Z1219 96)⟩,⟨Z2044,Z5816,Z2044,Z2044⟩,⟨(R u57 Z2927 57),(R Z6898 u47 47),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u68 Z583 68),Z4374,(R (R Z7763 u46 46) u47 47),(R u68 Z583 68)⟩,⟨Z1447,Z5163,Z1447,Z1447⟩,⟨Z2228,(R Z6110 u16 16),Z2228,Z2228⟩,⟨(R Z3263 u95 95),(R Z7072 u16 16),(R Z3263 u95 95),(R Z3263 u95 95)⟩⟩,⟨⟨Z864,(R (R Z4698 u60 60) u124 124),Z864,Z864⟩,⟨Z1706,Z5312,Z1706,Z1706⟩,⟨(R u128 Z2494 128),Z6422,(R u128 Z2494 128),(R u128 Z2494 128)⟩,⟨Z3538,(R Z7253 u46 46),Z3538,Z3538⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3547,(R Z7274 u46 46),(R u1 Z7 1)⟩,⟨Z888,(R Z4718 u120 120),Z888,Z888⟩,⟨Z1739,(R Z5336 u120 120),Z1739,Z1739⟩,⟨(R u128 Z2499 128),Z6456,(R u128 Z2499 128),(R u128 Z2499 128)⟩⟩,⟨⟨(R u68 Z169 68),Z3783,(R Z7424 u16 16),(R u68 Z169 68)⟩,⟨Z1093,(R Z4850 u78 78),Z1093,Z1093⟩,⟨(R Z1949 u46 46),Z5654,(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u117 Z2745 117),Z6734,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u68 Z365 68),(R Z4046 u78 78),Z7540,(R u68 Z365 68)⟩,⟨(R u57 Z1244 57),Z5010,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2055,(R (R (R Z5829 u60 60) u109 109) u124 124),Z2055,Z2055⟩,⟨(R u121 Z2932 121),(R Z6917 u16 16),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u68 Z592 68),(R Z4392 u109 109),(R Z7780 u95 95),(R u68 Z592 68)⟩,⟨Z1471,(R Z5170 u109 109),Z1471,Z1471⟩,⟨Z2237,Z6130,Z2237,Z2237⟩,⟨(R u128 (R (R Z3311 u120 120) u124 124) 128),(R (R Z7078 u16 16) u46 46),(R u128 (R (R Z3311 u120 120) u124 124) 128),(R u128 (R (R Z3311 u120 120) u124 124) 128)⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3606,(R (R Z7303 u16 16) u46 46),(R u65 Z24 65)⟩,⟨(R u91 Z954 91),(R Z4746 u78 78),(R u91 Z954 91),(R u91 Z954 91)⟩,⟨Z1802,Z5388,Z1802,Z1802⟩,⟨Z2623,(R Z6518 u46 46),Z2623,Z2623⟩⟩,⟨⟨(R u65 Z214 65),Z3829,(R (R Z7444 u16 16) u95 95),(R u65 Z214 65)⟩,⟨Z1121,(R (R (R (R Z4880 u60 60) u78 78) u109 109) u124 124),Z1121,Z1121⟩,⟨Z1970,(R (R (R Z5695 u60 60) u114 114) u124 124),Z1970,Z1970⟩,⟨(R u53 Z2762 53),Z6777,(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4108 u120 120),(R Z7640 u47 47),(R u65 Z421 65)⟩,⟨Z1308,(R (R Z5048 u60 60) u124 124),Z1308,Z1308⟩,⟨(R u57 Z2102 57),(R Z5862 u114 114),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u57 Z2955 57),Z6964,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R Z651 u109 109),(R (R Z4502 u60 60) u124 124),(R Z7824 u47 47),(R Z651 u109 109)⟩,⟨Z1508,(R Z5200 u109 109),Z1508,Z1508⟩,⟨(R u106 Z2281 106),(R Z6234 u16 16),(R u106 Z2281 106),(R u106 Z2281 106)⟩,⟨Z3357,(R Z7114 u46 46),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3651,Z7356,(R u68 (R u65 Z62 65) 68)⟩,⟨(R u68 Z999 68),(R (R Z4776 u78 78) u109 109),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u4 Z1834 4),(R (R Z5415 u60 60) u124 124),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2669,(R (R Z6589 u47 47) u95 95),Z2669,Z2669⟩⟩,⟨⟨(R Z276 u78 78),Z3878,(R Z7466 u16 16),(R Z276 u78 78)⟩,⟨Z1151,Z4905,Z1151,Z1151⟩,⟨Z2005,(R Z5730 u109 109),Z2005,Z2005⟩,⟨(R u53 Z2822 53),Z6819,(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R Z487 u78 78),(R Z4174 u120 120),(R Z7685 u47 47),(R Z487 u78 78)⟩,⟨Z1337,(R Z5080 u109 109),Z1337,Z1337⟩,⟨(R u106 Z2177 106),Z5982,(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨(R u57 (R u53 Z3122 53) 57),(R Z7002 u95 95),(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨Z736,Z4616,Z736,Z736⟩,⟨(R Z1551 u78 78),(R Z5264 u120 120),(R Z1551 u78 78),(R Z1551 u78 78)⟩,⟨Z2437,(R Z6310 u16 16),Z2437,Z2437⟩,⟨Z3417,Z7146,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3730,(R Z7395 u47 47),(R u4 Z152 4)⟩,⟨(R u53 Z1038 53),(R Z4798 u78 78),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u53 Z1874 53),(R Z5559 u109 109),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u53 Z2724 53),(R Z6662 u47 47),(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨Z322,(R Z3984 u78 78),Z7506,Z322⟩,⟨(R Z1181 u95 95),Z4970,(R Z1181 u95 95),(R Z1181 u95 95)⟩,⟨Z2026,(R Z5795 u109 109),Z2026,Z2026⟩,⟨(R Z2884 u64 64),(R Z6865 u46 46),(R Z2884 u64 64),(R Z2884 u64 64)⟩⟩,⟨⟨Z546,Z4246,(R (R Z7737 u46 46) u95 95),Z546⟩,⟨(R (R u91 Z1393 91) u95 95),Z5136,(R (R u91 Z1393 91) u95 95),(R (R u91 Z1393 91) u95 95)⟩,⟨(R Z2214 u47 47),Z6062,(R Z2214 u47 47),(R Z2214 u47 47)⟩,⟨(R u128 Z3200 128),(R Z7049 u46 46),(R u128 Z3200 128),(R u128 Z3200 128)⟩⟩,⟨⟨(R u96 Z803 96),(R (R Z4663 u60 60) u124 124),(R u96 Z803 96),(R u96 Z803 96)⟩,⟨(R u128 (R u96 Z1650 96) 128),Z5296,(R u128 (R u96 Z1650 96) 128),(R u128 (R u96 Z1650 96) 128)⟩,⟨(R u128 Z2483 128),(R Z6366 u95 95),(R u128 Z2483 128),(R u128 Z2483 128)⟩,⟨Z3493,(R Z7194 u16 16),Z3493,Z3493⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3566,(R Z7284 u47 47),(R u1 Z11 1)⟩,⟨Z911,(R (R Z4722 u60 60) u124 124),Z911,Z911⟩,⟨(R Z1761 u114 114),Z5352,(R Z1761 u114 114),(R Z1761 u114 114)⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6469,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩⟩,⟨⟨(R u68 Z173 68),Z3789,(R Z7428 u16 16),(R u68 Z173 68)⟩,⟨Z1103,(R Z4854 u78 78),Z1103,Z1103⟩,⟨Z1954,Z5661,Z1954,Z1954⟩,⟨(R u117 Z2750 117),(R Z6744 u46 46),(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R u68 Z372 68),Z4066,(R Z7562 u46 46),(R u68 Z372 68)⟩,⟨(R u121 Z1270 121),Z5027,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2061,(R (R (R Z5836 u60 60) u109 109) u124 124),Z2061,Z2061⟩,⟨(R u121 Z2936 121),(R Z6933 u16 16),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z603,(R Z4407 u120 120),(R (R Z7788 u47 47) u95 95),Z603⟩,⟨Z1479,(R (R Z5179 u114 114) u120 120),Z1479,Z1479⟩,⟨Z2241,Z6145,Z2241,Z2241⟩,⟨Z3321,Z7084,Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3613,(R Z7317 u47 47),(R u65 Z28 65)⟩,⟨Z966,(R Z4750 u78 78),Z966,Z966⟩,⟨Z1813,(R (R Z5393 u109 109) u120 120),Z1813,Z1813⟩,⟨Z2639,Z6545,Z2639,Z2639⟩⟩,⟨⟨Z228,Z3833,(R (R Z7450 u16 16) u47 47),Z228⟩,⟨Z1125,(R (R (R Z4886 u60 60) u78 78) u124 124),Z1125,Z1125⟩,⟨Z1974,(R (R Z5705 u60 60) u124 124),Z1974,Z1974⟩,⟨(R u117 Z2789 117),(R (R Z6784 u16 16) u95 95),(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4112 u60 60) u124 124),Z7645,(R u65 Z428 65)⟩,⟨Z1317,(R (R Z5054 u60 60) u124 124),Z1317,Z1317⟩,⟨(R u121 Z2123 121),Z5868,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z2999,Z6972,Z2999,Z2999⟩⟩,⟨⟨Z669,(R Z4539 u120 120),(R (R Z7837 u46 46) u47 47),Z669⟩,⟨Z1518,(R (R Z5205 u60 60) u124 124),Z1518,Z1518⟩,⟨(R (R Z2319 u46 46) u47 47),Z6270,(R (R Z2319 u46 46) u47 47),(R (R Z2319 u46 46) u47 47)⟩,⟨Z3375,Z7122,Z3375,Z3375⟩⟩⟩,⟨⟨⟨Z88,Z3680,Z7360,Z88⟩,⟨(R u68 Z1008 68),(R (R Z4780 u78 78) u120 120),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u68 Z1848 68),(R Z5528 u120 120),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2678,Z6602,Z2678,Z2678⟩⟩,⟨⟨Z281,Z3882,(R (R Z7475 u16 16) u46 46),Z281⟩,⟨Z1155,(R (R Z4918 u60 60) u124 124),Z1155,Z1155⟩,⟨Z2011,(R (R (R Z5740 u60 60) u114 114) u124 124),Z2011,Z2011⟩,⟨(R u117 Z2846 117),Z6829,(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨(R Z517 u27 27),Z4182,(R Z7694 u47 47),(R Z517 u27 27)⟩,⟨(R u91 Z1369 91),Z5087,(R u91 Z1369 91),(R u91 Z1369 91)⟩,⟨(R u106 Z2181 106),Z5998,(R u106 Z2181 106),(R u106 Z2181 106)⟩,⟨(R u121 (R u117 Z3149 117) 121),(R Z7007 u95 95),(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨Z744,(R (R Z4634 u109 109) u120 120),Z744,Z744⟩,⟨Z1573,(R Z5277 u109 109),Z1573,Z1573⟩,⟨Z2447,(R Z6322 u16 16),Z2447,Z2447⟩,⟨Z3424,(R Z7164 u47 47),Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3737,(R Z7401 u16 16),(R u4 Z156 4)⟩,⟨(R u117 Z1058 117),(R (R Z4822 u78 78) u120 120),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u117 Z1900 117),(R Z5565 u109 109),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u53 Z2731 53),Z6682,(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨Z329,(R Z3994 u78 78),Z7512,Z329⟩,⟨(R Z1203 u32 32),(R (R Z4976 u60 60) u124 124),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨Z2030,(R (R Z5808 u60 60) u124 124),Z2030,Z2030⟩,⟨(R u57 Z2917 57),(R (R Z6878 u46 46) u47 47),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u4 Z560 4),(R Z4282 u109 109),Z7746,(R u4 Z560 4)⟩,⟨(R (R Z1418 u27 27) u60 60),(R Z5144 u120 120),(R (R Z1418 u27 27) u60 60),(R (R Z1418 u27 27) u60 60)⟩,⟨Z2220,Z6078,Z2220,Z2220⟩,⟨(R Z3233 u64 64),Z7062,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u1 Z819 1),(R (R Z4679 u114 114) u120 120),(R u1 Z819 1),(R u1 Z819 1)⟩,⟨Z1659,(R (R Z5304 u60 60) u124 124),Z1659,Z1659⟩,⟨Z2487,Z6382,Z2487,Z2487⟩,⟨Z3503,(R (R Z7199 u16 16) u47 47),Z3503,Z3503⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3585,(R Z7295 u16 16),(R u1 Z15 1)⟩,⟨(R Z916 u114 114),Z4729,(R Z916 u114 114),(R Z916 u114 114)⟩,⟨Z1788,(R Z5365 u109 109),Z1788,Z1788⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z6478 u46 46),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩⟩,⟨⟨(R u1 Z180 1),Z3801,(R Z7434 u16 16),(R u1 Z180 1)⟩,⟨Z1110,(R Z4858 u78 78),Z1110,Z1110⟩,⟨Z1962,Z5678,Z1962,Z1962⟩,⟨(R u53 Z2754 53),(R Z6760 u46 46),(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R u68 Z379 68),Z4088,Z7576,(R u68 Z379 68)⟩,⟨(R u121 (R u91 Z1277 91) 121),(R (R (R Z5033 u60 60) u109 109) u124 124),(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨Z2078,(R (R (R Z5847 u60 60) u120 120) u124 124),Z2078,Z2078⟩,⟨(R u121 Z2941 121),(R Z6940 u16 16),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z621,(R (R Z4412 u60 60) u124 124),(R Z7800 u47 47),Z621⟩,⟨(R Z1496 u95 95),(R (R (R Z5187 u60 60) u120 120) u124 124),(R Z1496 u95 95),(R Z1496 u95 95)⟩,⟨(R Z2264 u42 42),Z6162,(R Z2264 u42 42),(R Z2264 u42 42)⟩,⟨Z3333,Z7089,Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3635,Z7333,(R u65 Z32 65)⟩,⟨(R u4 Z978 4),(R (R Z4760 u78 78) u109 109),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1817,(R (R Z5400 u60 60) u124 124),Z1817,Z1817⟩,⟨Z2649,(R Z6558 u47 47),Z2649,Z2649⟩⟩,⟨⟨Z249,Z3861,(R (R Z7455 u16 16) u95 95),Z249⟩,⟨Z1129,(R (R Z4894 u78 78) u120 120),Z1129,Z1129⟩,⟨Z1978,(R Z5719 u114 114),Z1978,Z1978⟩,⟨(R u53 Z2808 53),(R (R Z6789 u16 16) u46 46),(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨Z440,Z4118,(R Z7649 u47 47),Z440⟩,⟨Z1325,(R Z5065 u109 109),Z1325,Z1325⟩,⟨(R u106 Z2166 106),(R (R Z5872 u60 60) u124 124),(R u106 Z2166 106),(R u106 Z2166 106)⟩,⟨(R u121 Z3036 121),(R Z6983 u95 95),(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨Z717,Z4550,(R (R Z7849 u46 46) u47 47),Z717⟩,⟨(R u96 Z1528 96),(R Z5229 u114 114),(R u96 Z1528 96),(R u96 Z1528 96)⟩,⟨(R u106 Z2386 106),(R Z6282 u47 47),(R u106 Z2386 106),(R u106 Z2386 106)⟩,⟨Z3384,Z7129,Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3689,(R Z7379 u46 46),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u68 Z1015 68),(R Z4788 u78 78),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u68 Z1857 68),(R (R Z5539 u60 60) u124 124),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R (R (R Z2713 u114 114) u120 120) u124 124),(R Z6618 u47 47),(R (R (R Z2713 u114 114) u120 120) u124 124),(R (R (R Z2713 u114 114) u120 120) u124 124)⟩⟩,⟨⟨Z302,Z3886,(R (R (R Z7483 u16 16) u46 46) u47 47),Z302⟩,⟨Z1165,Z4930,Z1165,Z1165⟩,⟨Z2016,(R Z5748 u120 120),Z2016,Z2016⟩,⟨Z2869,Z6842,Z2869,Z2869⟩⟩,⟨⟨(R u91 Z525 91),(R Z4222 u109 109),(R Z7703 u95 95),(R u91 Z525 91)⟩,⟨(R u91 Z1377 91),Z5108,(R u91 Z1377 91),(R u91 Z1377 91)⟩,⟨(R u106 Z2185 106),(R Z6014 u46 46),(R u106 Z2185 106),(R u106 Z2185 106)⟩,⟨(R Z3180 u64 64),(R Z7023 u46 46),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨Z753,(R (R (R Z4639 u60 60) u109 109) u124 124),Z753,Z753⟩,⟨(R Z1577 u32 32),Z5284,(R Z1577 u32 32),(R Z1577 u32 32)⟩,⟨(R Z2451 u109 109),(R (R Z6334 u16 16) u46 46),(R Z2451 u109 109),(R Z2451 u109 109)⟩,⟨Z3430,(R Z7173 u16 16),Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3756,(R (R Z7408 u16 16) u47 47),(R u68 Z161 68)⟩,⟨(R u117 Z1065 117),(R Z4838 u78 78),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R u117 Z1913 117),(R Z5576 u114 114),(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u117 Z2737 117),(R Z6694 u46 46),(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨Z334,(R Z4014 u78 78),Z7520,Z334⟩,⟨(R u96 Z1210 96),Z4995,(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨Z2038,(R Z5813 u120 120),Z2038,Z2038⟩,⟨(R u57 Z2921 57),Z6889,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u68 Z577 68),(R (R Z4304 u60 60) u124 124),Z7757,(R u68 Z577 68)⟩,⟨(R u96 (R u91 Z1425 91) 96),(R Z5157 u109 109),(R u96 (R u91 Z1425 91) 96),(R u96 (R u91 Z1425 91) 96)⟩,⟨Z2224,Z6094,Z2224,Z2224⟩,⟨(R u128 Z3242 128),(R Z7068 u16 16),(R u128 Z3242 128),(R u128 Z3242 128)⟩⟩,⟨⟨(R u65 Z849 65),(R Z4690 u114 114),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u65 Z1694 65),(R Z5309 u120 120),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2491,Z6406,Z2491,Z2491⟩,⟨Z3531,Z7228,Z3531,Z3531⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3593,(R Z7299 u16 16),(R u65 Z20 65)⟩,⟨(R Z941 u27 27),(R Z4742 u78 78),(R Z941 u27 27),(R Z941 u27 27)⟩,⟨Z1794,Z5371,Z1794,Z1794⟩,⟨Z2581,Z6487,Z2581,Z2581⟩⟩,⟨⟨(R u65 Z207 65),Z3823,(R Z7439 u16 16),(R u65 Z207 65)⟩,⟨Z1116,(R Z4874 u78 78),Z1116,Z1116⟩,⟨Z1966,(R Z5685 u109 109),Z1966,Z1966⟩,⟨(R u53 Z2758 53),Z6769,(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R u1 Z392 1),Z4104,(R Z7615 u47 47),(R u1 Z392 1)⟩,⟨Z1299,Z5040,Z1299,Z1299⟩,⟨(R Z2082 u120 120),(R (R (R (R Z5857 u60 60) u114 114) u120 120) u124 124),(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨(R u121 Z2945 121),(R Z6944 u16 16),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R (R Z647 u78 78) u109 109),Z4478,Z7810,(R (R Z647 u78 78) u109 109)⟩,⟨Z1500,(R (R Z5191 u60 60) u124 124),Z1500,Z1500⟩,⟨(R u106 Z2270 106),(R Z6218 u46 46),(R u106 Z2270 106),(R u106 Z2270 106)⟩,⟨Z3351,Z7107,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3644,Z7343,(R u4 (R u1 Z36 1) 4)⟩,⟨(R u4 Z986 4),(R Z4767 u78 78),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u4 Z1827 4),(R Z5407 u114 114),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2661,(R Z6573 u95 95),Z2661,Z2661⟩⟩,⟨⟨Z258,Z3874,(R (R Z7459 u16 16) u95 95),Z258⟩,⟨Z1135,(R (R Z4900 u78 78) u120 120),Z1135,Z1135⟩,⟨(R Z1998 u47 47),Z5723,(R Z1998 u47 47),(R Z1998 u47 47)⟩,⟨(R u53 Z2818 53),Z6798,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R Z464 u42 42),(R Z4158 u109 109),Z7662,(R Z464 u42 42)⟩,⟨Z1331,Z5074,Z1331,Z1331⟩,⟨(R u106 Z2173 106),Z5966,(R u106 Z2173 106),(R u106 Z2173 106)⟩,⟨(R u121 (R u91 Z3040 91) 121),Z6995,(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨(R (R Z728 u16 16) u47 47),(R (R Z4609 u60 60) u124 124),(R (R Z728 u16 16) u47 47),(R (R Z728 u16 16) u47 47)⟩,⟨(R u96 Z1537 96),(R Z5250 u109 109),(R u96 Z1537 96),(R u96 Z1537 96)⟩,⟨Z2433,(R Z6298 u16 16),Z2433,Z2433⟩,⟨Z3390,(R Z7134 u47 47),Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3719,(R Z7388 u46 46),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u53 Z1027 53),(R Z4794 u78 78),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R u68 Z1863 68),(R Z5555 u120 120),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R (R Z2717 u120 120) u124 124),Z6646,(R (R Z2717 u120 120) u124 124),(R (R Z2717 u120 120) u124 124)⟩⟩,⟨⟨Z315,Z3971,Z7499,Z315⟩,⟨(R Z1177 u95 95),Z4938,(R Z1177 u95 95),(R Z1177 u95 95)⟩,⟨Z2022,Z5752,Z2022,Z2022⟩,⟨(R Z2880 u64 64),Z6846,(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨Z532,(R Z4238 u120 120),(R Z7723 u46 46),Z532⟩,⟨(R (R u91 Z1389 91) u95 95),Z5114,(R (R u91 Z1389 91) u95 95),(R (R u91 Z1389 91) u95 95)⟩,⟨Z2189,Z6030,Z2189,Z2189⟩,⟨(R u128 Z3196 128),(R (R Z7031 u46 46) u47 47),(R u128 Z3196 128),(R u128 Z3196 128)⟩⟩,⟨⟨(R Z757 u95 95),(R Z4646 u109 109),(R Z757 u95 95),(R Z757 u95 95)⟩,⟨(R u96 Z1646 96),(R (R (R Z5289 u60 60) u109 109) u124 124),(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R (R (R (R Z2477 u16 16) u46 46) u47 47) u64 64),(R Z6342 u16 16),(R (R (R (R Z2477 u16 16) u46 46) u47 47) u64 64),(R (R (R (R Z2477 u16 16) u46 46) u47 47) u64 64)⟩,⟨Z3460,(R Z7190 u16 16),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3763,(R (R Z7419 u16 16) u46 46),(R u68 Z165 68)⟩,⟨Z1076,(R (R Z4845 u78 78) u120 120),Z1076,Z1076⟩,⟨Z1937,(R Z5583 u120 120),Z1937,Z1937⟩,⟨(R u117 Z2741 117),(R Z6722 u95 95),(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R u4 Z346 4),(R (R (R Z4038 u60 60) u78 78) u124 124),(R Z7528 u47 47),(R u4 Z346 4)⟩,⟨(R u96 Z1222 96),Z5001,(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨Z2047,(R (R Z5817 u109 109) u114 114),Z2047,Z2047⟩,⟨(R u57 Z2928 57),(R Z6902 u16 16),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u68 Z586 68),Z4378,(R Z7766 u47 47),(R u68 Z586 68)⟩,⟨Z1448,Z5164,Z1448,Z1448⟩,⟨Z2232,(R Z6112 u16 16),Z2232,Z2232⟩,⟨(R u128 Z3293 128),(R (R Z7073 u16 16) u95 95),(R u128 Z3293 128),(R u128 Z3293 128)⟩⟩,⟨⟨Z875,(R (R (R Z4710 u60 60) u120 120) u124 124),Z875,Z875⟩,⟨Z1712,Z5329,Z1712,Z1712⟩,⟨Z2495,Z6426,Z2495,Z2495⟩,⟨Z3539,(R Z7254 u47 47),Z3539,Z3539⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3548,(R Z7275 u47 47),(R u1 Z8 1)⟩,⟨Z890,(R Z4719 u120 120),Z890,Z890⟩,⟨(R u106 Z1740 106),(R (R Z5337 u60 60) u124 124),(R u106 Z1740 106),(R u106 Z1740 106)⟩,⟨(R u128 Z2500 128),(R Z6458 u95 95),(R u128 Z2500 128),(R u128 Z2500 128)⟩⟩,⟨⟨(R u68 Z170 68),Z3784,(R (R Z7425 u16 16) u95 95),(R u68 Z170 68)⟩,⟨Z1098,(R (R Z4851 u78 78) u109 109),Z1098,Z1098⟩,⟨(R Z1950 u46 46),(R Z5655 u109 109),(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨(R u117 Z2747 117),Z6737,(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R u68 Z366 68),Z4052,(R Z7553 u46 46),(R u68 Z366 68)⟩,⟨(R u57 Z1245 57),Z5011,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2057,(R (R (R (R Z5832 u60 60) u109 109) u120 120) u124 124),Z2057,Z2057⟩,⟨(R u121 Z2933 121),Z6919,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z595,(R Z4398 u114 114),(R (R Z7783 u46 46) u95 95),Z595⟩,⟨Z1472,(R Z5171 u109 109),Z1472,Z1472⟩,⟨Z2238,(R Z6134 u95 95),Z2238,Z2238⟩,⟨Z3318,(R (R Z7079 u16 16) u47 47),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3609,(R (R Z7304 u16 16) u47 47),(R u65 Z25 65)⟩,⟨Z956,(R (R Z4747 u78 78) u120 120),Z956,Z956⟩,⟨Z1803,Z5389,Z1803,Z1803⟩,⟨Z2634,Z6526,Z2634,Z2634⟩⟩,⟨⟨(R u65 Z218 65),Z3830,(R Z7447 u16 16),(R u65 Z218 65)⟩,⟨Z1122,(R (R Z4881 u78 78) u109 109),Z1122,Z1122⟩,⟨Z1971,(R (R Z5699 u60 60) u124 124),Z1971,Z1971⟩,⟨(R u53 Z2763 53),(R Z6781 u16 16),(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4109 u60 60) u124 124),Z7641,(R u65 Z422 65)⟩,⟨Z1310,(R (R (R Z5051 u60 60) u120 120) u124 124),Z1310,Z1310⟩,⟨(R u121 (R u106 Z2112 106) 121),(R (R (R Z5863 u60 60) u120 120) u124 124),(R u121 (R u106 Z2112 106) 121),(R u121 (R u106 Z2112 106) 121)⟩,⟨(R u121 (R u106 Z2978 106) 121),Z6965,(R u121 (R u106 Z2978 106) 121),(R u121 (R u106 Z2978 106) 121)⟩⟩,⟨⟨Z657,(R (R Z4503 u60 60) u124 124),(R (R Z7827 u46 46) u47 47),Z657⟩,⟨Z1509,(R Z5202 u114 114),Z1509,Z1509⟩,⟨(R Z2293 u124 124),Z6254,(R Z2293 u124 124),(R Z2293 u124 124)⟩,⟨Z3359,(R Z7115 u47 47),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3671,Z7357,(R u68 (R u65 Z63 65) 68)⟩,⟨(R u68 Z1002 68),(R Z4777 u78 78),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u4 Z1836 4),(R (R Z5416 u60 60) u124 124),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2670,(R (R Z6592 u47 47) u95 95),Z2670,Z2670⟩⟩,⟨⟨Z277,Z3879,(R Z7468 u16 16),Z277⟩,⟨Z1152,Z4907,Z1152,Z1152⟩,⟨Z2007,(R Z5731 u109 109),Z2007,Z2007⟩,⟨(R u117 Z2843 117),Z6823,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨Z493,(R Z4175 u120 120),(R Z7688 u95 95),Z493⟩,⟨Z1338,(R Z5084 u120 120),Z1338,Z1338⟩,⟨(R u106 Z2178 106),Z5986,(R u106 Z2178 106),(R u106 Z2178 106)⟩,⟨(R u57 (R u53 Z3123 53) 57),(R Z7003 u95 95),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨Z738,(R (R Z4626 u109 109) u114 114),Z738,Z738⟩,⟨Z1567,(R (R Z5265 u60 60) u124 124),Z1567,Z1567⟩,⟨Z2444,(R (R Z6314 u16 16) u95 95),Z2444,Z2444⟩,⟨Z3418,(R Z7159 u46 46),Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3732,(R Z7398 u16 16),(R u4 Z153 4)⟩,⟨(R u53 Z1043 53),(R Z4814 u78 78),(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨(R u53 Z1879 53),(R (R Z5562 u109 109) u120 120),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u53 Z2725 53),Z6666,(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨Z323,(R Z3986 u78 78),(R Z7508 u46 46),Z323⟩,⟨Z1182,Z4972,Z1182,Z1182⟩,⟨Z2027,(R (R Z5799 u60 60) u124 124),Z2027,Z2027⟩,⟨(R Z2885 u64 64),(R Z6870 u46 46),(R Z2885 u64 64),(R Z2885 u64 64)⟩⟩,⟨⟨(R u4 Z548 4),Z4248,(R (R Z7738 u47 47) u95 95),(R u4 Z548 4)⟩,⟨Z1394,Z5137,Z1394,Z1394⟩,⟨(R Z2215 u47 47),Z6070,(R Z2215 u47 47),(R Z2215 u47 47)⟩,⟨Z3209,(R Z7050 u47 47),Z3209,Z3209⟩⟩,⟨⟨(R u96 Z804 96),(R (R Z4664 u60 60) u124 124),(R u96 Z804 96),(R u96 Z804 96)⟩,⟨(R u128 (R u96 Z1651 96) 128),(R (R (R Z5300 u60 60) u114 114) u124 124),(R u128 (R u96 Z1651 96) 128),(R u128 (R u96 Z1651 96) 128)⟩,⟨Z2484,Z6370,Z2484,Z2484⟩,⟨Z3498,(R Z7196 u16 16),Z3498,Z3498⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3581,(R (R Z7287 u46 46) u47 47),(R u1 Z12 1)⟩,⟨(R Z913 u114 114),(R (R Z4725 u60 60) u124 124),(R Z913 u114 114),(R Z913 u114 114)⟩,⟨Z1765,Z5356,Z1765,Z1765⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6470,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩⟩,⟨⟨(R u68 Z174 68),Z3793,(R (R Z7430 u16 16) u46 46),(R u68 Z174 68)⟩,⟨Z1105,(R (R Z4855 u78 78) u120 120),Z1105,Z1105⟩,⟨Z1957,Z5662,Z1957,Z1957⟩,⟨(R u117 Z2751 117),(R Z6745 u47 47),(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u68 Z373 68),Z4068,Z7567,(R u68 Z373 68)⟩,⟨(R u121 Z1271 121),(R Z5029 u109 109),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2065,(R Z5837 u109 109),Z2065,Z2065⟩,⟨(R u121 Z2937 121),(R Z6934 u16 16),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨Z609,(R Z4408 u120 120),(R (R (R Z7791 u46 46) u47 47) u95 95),Z609⟩,⟨Z1481,(R (R (R Z5180 u60 60) u114 114) u124 124),Z1481,Z1481⟩,⟨Z2242,Z6146,Z2242,Z2242⟩,⟨Z3324,Z7085,Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3620,(R Z7323 u95 95),(R u65 Z29 65)⟩,⟨Z970,(R Z4752 u78 78),Z970,Z970⟩,⟨Z1814,(R (R (R Z5394 u60 60) u109 109) u124 124),Z1814,Z1814⟩,⟨Z2646,Z6546,Z2646,Z2646⟩⟩,⟨⟨Z236,Z3835,(R Z7451 u16 16),Z236⟩,⟨Z1126,(R Z4887 u78 78),Z1126,Z1126⟩,⟨Z1975,(R (R Z5706 u60 60) u124 124),Z1975,Z1975⟩,⟨(R (R Z2805 u114 114) u120 120),(R Z6785 u16 16),(R (R Z2805 u114 114) u120 120),(R (R Z2805 u114 114) u120 120)⟩⟩,⟨⟨(R u65 Z430 65),Z4114,Z7646,(R u65 Z430 65)⟩,⟨Z1319,(R (R Z5055 u60 60) u124 124),Z1319,Z1319⟩,⟨(R u121 Z2125 121),(R (R (R Z5869 u60 60) u120 120) u124 124),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u57 Z3010 57),Z6976,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R (R Z675 u16 16) u46 46),(R (R Z4542 u60 60) u124 124),(R Z7838 u46 46),(R (R Z675 u16 16) u46 46)⟩,⟨Z1519,Z5206,Z1519,Z1519⟩,⟨(R Z2320 u46 46),Z6274,(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨Z3376,(R Z7124 u46 46),Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3682,(R (R Z7366 u46 46) u95 95),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u68 Z1010 68),(R (R (R Z4781 u60 60) u78 78) u124 124),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u68 Z1851 68),(R (R Z5529 u60 60) u124 124),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨Z2679,Z6606,Z2679,Z2679⟩⟩,⟨⟨Z290,Z3883,(R (R Z7476 u16 16) u47 47),Z290⟩,⟨Z1158,Z4919,Z1158,Z1158⟩,⟨Z2012,(R (R Z5744 u60 60) u124 124),Z2012,Z2012⟩,⟨(R u117 Z2847 117),(R Z6835 u46 46),(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R Z518 u27 27),Z4186,Z7695,(R Z518 u27 27)⟩,⟨(R u91 Z1370 91),Z5103,(R u91 Z1370 91),(R u91 Z1370 91)⟩,⟨(R u106 Z2182 106),Z6002,(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨Z3158,(R Z7013 u47 47),Z3158,Z3158⟩⟩,⟨⟨Z746,(R (R Z4636 u109 109) u120 120),Z746,Z746⟩,⟨(R (R Z1574 u27 27) u32 32),(R Z5281 u120 120),(R (R Z1574 u27 27) u32 32),(R (R Z1574 u27 27) u32 32)⟩,⟨(R Z2448 u109 109),(R Z6326 u16 16),(R Z2448 u109 109),(R Z2448 u109 109)⟩,⟨Z3425,(R (R Z7167 u46 46) u47 47),Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3738,(R (R Z7402 u16 16) u95 95),(R u4 Z157 4)⟩,⟨(R u117 Z1059 117),(R (R (R Z4823 u60 60) u78 78) u124 124),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R u117 Z1903 117),(R (R Z5569 u60 60) u124 124),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u53 Z2732 53),(R (R Z6689 u46 46) u47 47),(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨Z330,(R Z4002 u78 78),(R Z7513 u95 95),Z330⟩,⟨Z1205,Z4977,Z1205,Z1205⟩,⟨Z2032,Z5809,Z2032,Z2032⟩,⟨(R u57 Z2918 57),(R Z6879 u46 46),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u4 Z561 4),(R (R Z4301 u60 60) u124 124),Z7752,(R u4 Z561 4)⟩,⟨(R (R (R Z1419 u27 27) u32 32) u60 60),(R (R Z5145 u60 60) u124 124),(R (R (R Z1419 u27 27) u32 32) u60 60),(R (R (R Z1419 u27 27) u32 32) u60 60)⟩,⟨Z2221,(R Z6086 u46 46),Z2221,Z2221⟩,⟨(R (R Z3234 u47 47) u64 64),(R Z7064 u46 46),(R (R Z3234 u47 47) u64 64),(R (R Z3234 u47 47) u64 64)⟩⟩,⟨⟨(R u65 Z840 65),(R (R (R Z4681 u60 60) u114 114) u124 124),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u1 Z1663 1),Z5305,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u128 Z2488 128),(R Z6390 u47 47),(R u128 Z2488 128),(R u128 Z2488 128)⟩,⟨Z3505,(R Z7200 u16 16),Z3505,Z3505⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3586,(R Z7296 u16 16),(R u1 Z16 1)⟩,⟨Z917,Z4730,Z917,Z917⟩,⟨Z1789,Z5366,Z1789,Z1789⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z6480 u46 46),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩⟩,⟨⟨(R u1 Z186 1),Z3803,(R (R Z7435 u16 16) u95 95),(R u1 Z186 1)⟩,⟨Z1113,(R (R Z4868 u78 78) u109 109),Z1113,Z1113⟩,⟨Z1963,Z5679,Z1963,Z1963⟩,⟨(R u53 Z2755 53),(R Z6761 u47 47),(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨Z384,(R Z4091 u109 109),Z7582,Z384⟩,⟨(R u121 Z1279 121),(R Z5034 u109 109),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R Z2079 u120 120),(R (R Z5850 u60 60) u124 124),(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨(R u121 Z2942 121),(R Z6941 u16 16),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z637,Z4414,Z7803,Z637⟩,⟨(R Z1497 u95 95),(R Z5188 u120 120),(R Z1497 u95 95),(R Z1497 u95 95)⟩,⟨(R (R Z2266 u42 42) u60 60),Z6170,(R (R Z2266 u42 42) u60 60),(R (R Z2266 u42 42) u60 60)⟩,⟨Z3335,(R Z7091 u46 46),Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3637,Z7337,(R u65 Z33 65)⟩,⟨(R u4 Z980 4),(R (R Z4764 u78 78) u120 120),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1818,Z5401,Z1818,Z1818⟩,⟨Z2658,(R Z6560 u47 47),Z2658,Z2658⟩⟩,⟨⟨Z250,Z3866,(R (R Z7456 u16 16) u95 95),Z250⟩,⟨Z1130,(R (R (R Z4895 u60 60) u78 78) u124 124),Z1130,Z1130⟩,⟨Z1981,Z5720,Z1981,Z1981⟩,⟨(R u53 Z2809 53),(R (R Z6790 u16 16) u47 47),(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨Z452,Z4120,Z7650,Z452⟩,⟨Z1326,(R (R Z5070 u60 60) u124 124),Z1326,Z1326⟩,⟨(R u106 Z2167 106),Z5954,(R u106 Z2167 106),(R u106 Z2167 106)⟩,⟨(R u121 Z3037 121),Z6986,(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨Z719,(R Z4592 u109 109),Z719,Z719⟩,⟨(R u96 Z1530 96),(R Z5231 u120 120),(R u96 Z1530 96),(R u96 Z1530 96)⟩,⟨(R u106 Z2391 106),(R Z6284 u47 47),(R u106 Z2391 106),(R u106 Z2391 106)⟩,⟨Z3385,Z7131,Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3691,(R Z7384 u46 46),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u68 Z1016 68),(R (R Z4791 u78 78) u109 109),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u68 Z1859 68),Z5540,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R (R (R Z2714 u114 114) u120 120) u124 124),Z6622,(R (R (R Z2714 u114 114) u120 120) u124 124),(R (R (R Z2714 u114 114) u120 120) u124 124)⟩⟩,⟨⟨Z303,Z3898,(R (R Z7484 u16 16) u46 46),Z303⟩,⟨Z1167,(R Z4933 u120 120),Z1167,Z1167⟩,⟨Z2018,(R Z5749 u120 120),Z2018,Z2018⟩,⟨Z2871,Z6843,Z2871,Z2871⟩⟩,⟨⟨Z526,(R Z4224 u109 109),Z7706,Z526⟩,⟨(R u91 Z1381 91),(R Z5111 u120 120),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u106 Z2186 106),(R Z6016 u46 46),(R u106 Z2186 106),(R u106 Z2186 106)⟩,⟨(R (R Z3181 u46 46) u64 64),(R Z7024 u47 47),(R (R Z3181 u46 46) u64 64),(R (R Z3181 u46 46) u64 64)⟩⟩,⟨⟨(R Z754 u95 95),(R (R (R Z4640 u60 60) u109 109) u124 124),(R Z754 u95 95),(R Z754 u95 95)⟩,⟨(R (R Z1578 u27 27) u32 32),(R Z5285 u109 109),(R (R Z1578 u27 27) u32 32),(R (R Z1578 u27 27) u32 32)⟩,⟨(R Z2453 u109 109),(R (R Z6336 u16 16) u46 46),(R Z2453 u109 109),(R Z2453 u109 109)⟩,⟨Z3441,(R Z7184 u46 46),Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3758,(R Z7409 u16 16),(R u68 Z162 68)⟩,⟨(R u117 Z1067 117),(R (R Z4841 u78 78) u109 109),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R Z1919 u109 109),(R (R Z5578 u60 60) u124 124),(R Z1919 u109 109),(R Z1919 u109 109)⟩,⟨(R u117 Z2738 117),(R Z6702 u47 47),(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R u4 Z335 4),(R (R Z4018 u78 78) u109 109),(R Z7522 u95 95),(R u4 Z335 4)⟩,⟨(R u96 Z1213 96),(R Z4998 u120 120),(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨Z2039,(R (R Z5814 u60 60) u124 124),Z2039,Z2039⟩,⟨(R u57 Z2922 57),(R Z6892 u95 95),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u68 Z580 68),Z4306,(R Z7759 u46 46),(R u68 Z580 68)⟩,⟨(R u96 (R u91 Z1426 91) 96),(R Z5161 u120 120),(R u96 (R u91 Z1426 91) 96),(R u96 (R u91 Z1426 91) 96)⟩,⟨Z2225,Z6102,Z2225,Z2225⟩,⟨(R u128 Z3243 128),(R Z7070 u16 16),(R u128 Z3243 128),(R u128 Z3243 128)⟩⟩,⟨⟨(R u65 Z851 65),(R Z4692 u114 114),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u65 Z1698 65),(R (R Z5310 u60 60) u124 124),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u128 Z2492 128),(R Z6414 u95 95),(R u128 Z2492 128),(R u128 Z2492 128)⟩,⟨Z3534,(R Z7235 u47 47),Z3534,Z3534⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3594,(R Z7300 u16 16),(R u65 Z21 65)⟩,⟨(R Z942 u27 27),(R (R Z4743 u78 78) u109 109),(R Z942 u27 27),(R Z942 u27 27)⟩,⟨Z1796,Z5372,Z1796,Z1796⟩,⟨Z2582,Z6494,Z2582,Z2582⟩⟩,⟨⟨(R u65 Z208 65),Z3826,(R (R Z7440 u16 16) u46 46),(R u65 Z208 65)⟩,⟨Z1118,(R (R Z4876 u78 78) u109 109),Z1118,Z1118⟩,⟨Z1967,(R Z5686 u109 109),Z1967,Z1967⟩,⟨(R u53 Z2759 53),Z6773,(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4105 u120 120),Z7633,(R u1 Z398 1)⟩,⟨Z1300,(R (R Z5043 u114 114) u120 120),Z1300,Z1300⟩,⟨Z2083,(R (R Z5859 u114 114) u120 120),Z2083,Z2083⟩,⟨Z2946,Z6953,Z2946,Z2946⟩⟩,⟨⟨(R (R Z648 u78 78) u109 109),(R Z4482 u109 109),(R (R Z7812 u46 46) u47 47),(R (R Z648 u78 78) u109 109)⟩,⟨Z1505,Z5192,Z1505,Z1505⟩,⟨(R u106 Z2272 106),(R Z6220 u46 46),(R u106 Z2272 106),(R u106 Z2272 106)⟩,⟨Z3352,Z7108,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3645,(R Z7349 u46 46),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u4 Z987 4),(R Z4772 u78 78),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u4 Z1828 4),(R (R Z5409 u60 60) u124 124),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2665,(R Z6577 u95 95),Z2665,Z2665⟩⟩,⟨⟨Z264,Z3875,(R Z7462 u16 16),Z264⟩,⟨Z1137,(R (R (R Z4901 u60 60) u78 78) u124 124),Z1137,Z1137⟩,⟨Z2000,Z5724,Z2000,Z2000⟩,⟨(R u53 Z2819 53),(R Z6803 u47 47),(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R Z466 u42 42),(R Z4166 u114 114),(R Z7675 u47 47),(R Z466 u42 42)⟩,⟨Z1334,Z5076,Z1334,Z1334⟩,⟨(R u106 Z2174 106),(R Z5970 u16 16),(R u106 Z2174 106),(R u106 Z2174 106)⟩,⟨(R u121 (R u91 Z3041 91) 121),(R Z6998 u47 47),(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨Z732,(R (R Z4610 u60 60) u124 124),Z732,Z732⟩,⟨(R u96 Z1539 96),(R Z5254 u120 120),(R u96 Z1539 96),(R u96 Z1539 96)⟩,⟨Z2434,(R Z6302 u16 16),Z2434,Z2434⟩,⟨Z3412,Z7135,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3725,(R Z7389 u47 47),(R u4 Z144 4)⟩,⟨(R u53 Z1030 53),(R (R Z4795 u78 78) u120 120),(R u53 Z1030 53),(R u53 Z1030 53)⟩,⟨(R u68 Z1864 68),(R (R Z5556 u60 60) u124 124),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R (R (R Z2718 u114 114) u120 120) u124 124),Z6654,(R (R (R Z2718 u114 114) u120 120) u124 124),(R (R (R Z2718 u114 114) u120 120) u124 124)⟩⟩,⟨⟨Z316,(R Z3974 u78 78),Z7501,Z316⟩,⟨Z1178,(R Z4948 u120 120),Z1178,Z1178⟩,⟨Z2023,(R (R Z5792 u109 109) u120 120),Z2023,Z2023⟩,⟨(R Z2881 u64 64),(R Z6850 u95 95),(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R u91 Z535 91),(R Z4239 u120 120),(R (R Z7727 u46 46) u47 47),(R u91 Z535 91)⟩,⟨(R (R u91 Z1390 91) u95 95),(R Z5130 u109 109),(R (R u91 Z1390 91) u95 95),(R (R u91 Z1390 91) u95 95)⟩,⟨Z2198,(R Z6042 u16 16),Z2198,Z2198⟩,⟨(R u128 Z3197 128),(R Z7032 u46 46),(R u128 Z3197 128),(R u128 Z3197 128)⟩⟩,⟨⟨(R u96 Z790 96),(R Z4658 u120 120),(R u96 Z790 96),(R u96 Z790 96)⟩,⟨(R u128 (R u96 Z1647 96) 128),(R Z5290 u109 109),(R u128 (R u96 Z1647 96) 128),(R u128 (R u96 Z1647 96) 128)⟩,⟨(R (R (R (R Z2478 u16 16) u46 46) u47 47) u64 64),(R Z6344 u16 16),(R (R (R (R Z2478 u16 16) u46 46) u47 47) u64 64),(R (R (R (R Z2478 u16 16) u46 46) u47 47) u64 64)⟩,⟨Z3488,(R Z7191 u16 16),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3775,(R (R Z7420 u16 16) u47 47),(R u68 Z166 68)⟩,⟨Z1087,(R (R (R Z4846 u60 60) u78 78) u124 124),Z1087,Z1087⟩,⟨(R Z1945 u46 46),(R (R Z5584 u60 60) u124 124),(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u117 Z2742 117),Z6725,(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R u4 Z347 4),(R (R (R Z4039 u60 60) u78 78) u124 124),Z7529,(R u4 Z347 4)⟩,⟨(R Z1231 u120 120),(R Z5004 u109 109),(R Z1231 u120 120),(R Z1231 u120 120)⟩,⟨Z2050,(R (R Z5819 u109 109) u120 120),Z2050,Z2050⟩,⟨(R u57 Z2929 57),Z6904,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u68 Z587 68),Z4386,(R Z7770 u95 95),(R u68 Z587 68)⟩,⟨Z1450,(R Z5165 u109 109),Z1450,Z1450⟩,⟨Z2233,Z6114,Z2233,Z2233⟩,⟨(R u128 (R u96 Z3294 96) 128),(R Z7074 u16 16),(R u128 (R u96 Z3294 96) 128),(R u128 (R u96 Z3294 96) 128)⟩⟩,⟨⟨Z877,(R (R (R Z4712 u60 60) u120 120) u124 124),Z877,Z877⟩,⟨(R Z1734 u42 42),Z5331,(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R u128 Z2496 128),Z6442,(R u128 Z2496 128),(R u128 Z2496 128)⟩,⟨Z3540,Z7255,Z3540,Z3540⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37902 ok37902)
