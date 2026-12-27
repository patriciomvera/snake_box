import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1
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
private def s32118 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 774706000279355399) (lf 8559982887014198624278) (lf 155653)) (node (lf 18144022470673) (lf 783713205037154334) (lf 18144022470673) (lf 18144022470673)) (node (lf 56630687948871) (lf 113258020077646) (lf 56630687948871) (lf 56630687948871)) (node (lf 8389501029) (lf 1130522266342981692) (lf 8389501029) (lf 8389501029))) (node (node (lf 7379454317793767374980) (lf 102263507877946) (lf 7969840201240773361690) (lf 7379454317793767374980)) (node (lf 11879653541) (lf 810742498443296812) (lf 11879653541) (lf 11879653541)) (node (lf 130306960629957) (lf 1022407284762116108) (lf 130306960629957) (lf 130306960629957)) (node (lf 1720444884832141374) (lf 7969660049559096819724) (lf 1720444884832141374) (lf 1720444884832141374))) (node (node (lf 5436088337) (lf 126452293746693) (lf 999902482375606308) (lf 5436088337)) (node (lf 97318524510351) (lf 963865986091106350) (lf 97318524510351) (lf 97318524510351)) (node (lf 14832787653) (lf 1022405086409916438) (lf 14832787653) (lf 14832787653)) (node (lf 3309873) (lf 1044957168736731148) (lf 3309873) (lf 3309873))) (node (node (lf 10805780629) (lf 102263037575196) (lf 1044956072446328892) (lf 10805780629)) (node (lf 1405154423310975000) (lf 918836586887086138) (lf 1405154423310975000) (lf 1405154423310975000)) (node (lf 811075) (lf 1022408385884373028) (lf 811075) (lf 811075)) (node (lf 3408231) (lf 6125012668180596998164) (lf 3408231) (lf 3408231)))) (node (node (node (lf 1335431) (lf 837764092583575559) (lf 82467533291542) (lf 1335431)) (node (lf 12013838499) (lf 8486340030305348829214) (lf 12013838499) (lf 12013838499)) (node (lf 8486466154191170060422) (lf 117656066490454) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 8523735087) (lf 16846143550) (lf 8523735087) (lf 8523735087))) (node (node (lf 13624369291) (lf 117656670388310) (lf 122060555894810) (lf 13624369291)) (node (lf 12550758563) (lf 963864884297777196) (lf 12550758563) (lf 12550758563)) (node (lf 114912858267791) (lf 1044959917515800588) (lf 114912858267791) (lf 114912858267791)) (node (lf 3178765) (lf 7969687071156861091852) (lf 3178765) (lf 3178765))) (node (node (lf 1812127763) (lf 86868129726492) (lf 122056931262502) (lf 1812127763)) (node (lf 62125695672337) (lf 95665834033198) (lf 62125695672337) (lf 62125695672337)) (node (lf 12618104419557713788950) (lf 1130491477735243802) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 3277119) (lf 6125012664882062114830) (lf 3277119) (lf 3277119))) (node (node (lf 837756402512576650) (lf 117653784674332) (lf 122060556337232) (lf 837756402512576650)) (node (lf 1126002723126591642) (lf 102262098313274) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 131407277777063) (lf 1022420480646676518) (lf 131407277777063) (lf 131407277777063)) (node (lf 3391859) (lf 7969714097152671875092) (lf 3391859) (lf 3391859)))) (node (node (node (lf 1105927) (lf 95665028186119) (lf 990906277297782806) (lf 1105927)) (node (lf 6641602578041397330052) (lf 963857189998084126) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 14564270279) (lf 126451354222682) (lf 14564270279) (lf 14564270279)) (node (lf 974899) (lf 124809335406672) (lf 974899) (lf 974899))) (node (node (lf 7527046280383705464964) (lf 8926298202) (lf 122056528560160) (lf 7527046280383705464964)) (node (lf 97318390292621) (lf 1035922479141126188) (lf 97318390292621) (lf 97318390292621)) (node (lf 1712209) (lf 1022425976594284558) (lf 1712209) (lf 1712209)) (node (lf 3326229) (lf 6936714439023520940044) (lf 3326229) (lf 3326229))) (node (node (lf 10182836931263069331460) (lf 94566456066076) (lf 120958090723376) (lf 10182836931263069331460)) (node (lf 12550840499) (lf 918833288486420532) (lf 12550840499) (lf 12550840499)) (node (lf 999917328870719638) (lf 1022435873004388378) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 3359055) (lf 7305658328797149446158) (lf 3359055) (lf 3359055))) (node (node (lf 85835946946058649289785356) (lf 8322285596) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 12685058221) (lf 102263038115898) (lf 12685058221) (lf 12685058221)) (node (lf 13282128667113555558440) (lf 1022431476434206768) (lf 13282128667113555558440) (lf 13282128667113555558440)) (node (lf 3441023) (lf 846758097833099284) (lf 3441023) (lf 3441023)))) (node (node (node (lf 598057) (lf 918836587625283642) (lf 999889287564787738) (lf 598057)) (node (lf 15503581351) (lf 1035914783230836766) (lf 15503581351) (lf 15503581351)) (node (lf 13758980235) (lf 126452293746788) (lf 13758980235) (lf 13758980235)) (node (lf 7986798679) (lf 6124958620587021942796) (lf 7986798679) (lf 7986798679))) (node (node (lf 113811198697611) (lf 8926511200) (lf 999917875270189088) (lf 113811198697611)) (node (lf 8707655931444491223180) (lf 7896044228741662457902) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 941365585509941392) (lf 1022420479438716948) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 3195173) (lf 122055186382860) (lf 3195173) (lf 3195173))) (node (node (lf 14429708439) (lf 98962086723612) (lf 122059749982264) (lf 14429708439)) (node (lf 99517816152213) (lf 98962758172724) (lf 99517816152213) (lf 99517816152213)) (node (lf 12765696388194831515674) (lf 1130506871300915232) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 3391835) (lf 120955809021966) (lf 3391835) (lf 3391835))) (node (node (lf 88521357615255) (lf 774706003366477854) (lf 88521357615255) (lf 88521357615255)) (node (lf 13356277955) (lf 8486466157483194499150) (lf 13356277955) (lf 13356277955)) (node (lf 1941707) (lf 16846127160) (lf 1941707) (lf 1941707)) (node (lf 117653515763719) (lf 999907978860085268) (lf 117653515763719) (lf 117653515763719))))) (node (node (node (node (lf 286727) (lf 963857187447488519) (lf 720658407912374294) (lf 286727)) (node (lf 53328528777233) (lf 810734800385507358) (lf 53328528777233) (lf 53328528777233)) (node (lf 98531217821735768226848774) (lf 117654455795798) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 7315497005) (lf 122058407960636) (lf 7315497005) (lf 7315497005))) (node (node (lf 2885787659) (lf 102263037575175) (lf 936833390257618970) (lf 2885787659)) (node (lf 1400875) (lf 7896044227642150830124) (lf 1400875) (lf 1400875)) (node (lf 8117504253868195217548) (lf 846753702403866636) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 3195139) (lf 5903633720499123699724) (lf 3195139) (lf 3195139))) (node (node (lf 11879456911) (lf 8456634373) (lf 999906880422182948) (lf 11879456911)) (node (lf 96218744414351) (lf 95665833852974) (lf 96218744414351) (lf 96218744414351)) (node (lf 14832836757) (lf 846759199962005526) (lf 14832836757) (lf 14832836757)) (node (lf 3178809) (lf 999880490666328078) (lf 3178809) (lf 3178809))) (node (node (lf 1269787) (lf 112156629106716) (lf 122059078811710) (lf 1269787)) (node (lf 34638710399003) (lf 927843785336537146) (lf 34638710399003) (lf 34638710399003)) (node (lf 1859747) (lf 1022420480512458788) (lf 1859747) (lf 1859747)) (node (lf 3342697) (lf 693635710636474388) (lf 3342697) (lf 3342697)))) (node (node (node (lf 1335443) (lf 94566926385196) (lf 7674692293861860409366) (lf 1335443)) (node (lf 1351717) (lf 7896125284738862252062) (lf 1351717) (lf 1351717)) (node (lf 4899528773) (lf 117656066588758) (lf 4899528773) (lf 4899528773)) (node (lf 16040714415) (lf 1022435875822960708) (lf 16040714415) (lf 16040714415))) (node (node (lf 24740957921293) (lf 1035945570965700694) (lf 990882088712699936) (lf 24740957921293)) (node (lf 33538393350181) (lf 963864885774172204) (lf 33538393350181) (lf 33538393350181)) (node (lf 113813078204559) (lf 1022401787338113038) (lf 113813078204559) (lf 113813078204559)) (node (lf 3293453) (lf 6125039685380314759180) (lf 3293453) (lf 3293453))) (node (node (lf 14161191059) (lf 86869874556956) (lf 999917875672842278) (lf 14161191059)) (node (lf 11216124826914660876304) (lf 7600896326860307644468) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 119311441748119) (lf 1022413882771505178) (lf 119311441748119) (lf 119311441748119)) (node (lf 3178821) (lf 7674539167076483022862) (lf 3178821) (lf 3178821))) (node (node (lf 102264984453258) (lf 117655261069340) (lf 127558248792168) (lf 102264984453258)) (node (lf 68723570860085) (lf 102262098362426) (lf 68723570860085) (lf 68723570860085)) (node (lf 1071984270166999206) (lf 1022431475763118118) (lf 1071984270166999206) (lf 1071984270166999206)) (node (lf 3187075) (lf 6493992585651732906004) (lf 3187075) (lf 3187075)))) (node (node (node (lf 581639) (lf 95665967710215) (lf 6125039693076896153626) (lf 581639)) (node (lf 810742502202318980) (lf 1035914782559649822) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 15638012101) (lf 8456634458) (lf 15638012101) (lf 15638012101)) (node (lf 2056419) (lf 1044959922079203408) (lf 2056419) (lf 2056419))) (node (node (lf 43433863667727) (lf 8322236421) (lf 936836688792502304) (lf 43433863667727)) (node (lf 103915728511141) (lf 1035922479812231212) (lf 103915728511141) (lf 103915728511141)) (node (lf 62128917192783) (lf 124809334865934) (lf 62128917192783) (lf 62128917192783)) (node (lf 3277079) (lf 990882087370522636) (lf 3277079) (lf 3277079))) (node (node (lf 1237015) (lf 963865983540641820) (lf 999913478297354288) (lf 1237015)) (node (lf 1466531) (lf 927840487606960180) (lf 1466531) (lf 1466531)) (node (lf 12691792317210438467608) (lf 138003608715290) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 3178833) (lf 792711603903922190) (lf 3178833) (lf 3178833))) (node (node (lf 1302559) (lf 8322318364) (lf 1302559) (lf 1302559)) (node (lf 69823216705567) (lf 963882478899740748) (lf 69823216705567) (lf 69823216705567)) (node (lf 909421) (lf 124809469362224) (lf 909421) (lf 909421)) (node (lf 98964972404743) (lf 122055723253780) (lf 98964972404743) (lf 98964972404743)))) (node (node (node (lf 1384583) (lf 963872580610506759) (lf 6936768489915630878746) (lf 1384583)) (node (lf 3288670247) (lf 86869875228702) (lf 3288670247) (lf 3288670247)) (node (lf 42336231399437) (lf 126452159610982) (lf 42336231399437) (lf 42336231399437)) (node (lf 1040507) (lf 7674485122781442850828) (lf 1040507) (lf 1040507))) (node (node (lf 7600842263877932630150) (lf 126452763508836) (lf 792723698129174564) (lf 7600842263877932630150)) (node (lf 1433647) (lf 837765196524503086) (lf 1433647) (lf 1433647)) (node (lf 1728595) (lf 1022425976996937748) (lf 1728595) (lf 1728595)) (node (lf 3211559) (lf 990895281510252556) (lf 3211559) (lf 3211559))) (node (node (lf 2214797335) (lf 98963563118620) (lf 127558247841848) (lf 2214797335)) (node (lf 99517749035156) (lf 98963563511860) (lf 99517749035156) (lf 99517749035156)) (node (lf 14967029966) (lf 1022425977802244128) (lf 14967029966) (lf 14967029966)) (node (lf 3539291) (lf 999907978457432078) (lf 3539291) (lf 3539291))) (node (node (lf 122606352326807) (lf 774706005648179230) (lf 122606352326807) (lf 122606352326807)) (node (lf 8338874188302428700867) (lf 113257214591054) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1958091) (lf 103360737296444) (lf 1958091) (lf 1958091)) (node (lf 6442680327) (lf 122060555845652) (lf 6442680327) (lf 6442680327))))) (node (node (node (node (lf 548875) (lf 86870345089054) (lf 990879889018322966) (lf 548875)) (node (lf 10625756950164884652048) (lf 810734802667208734) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 127007486189767) (lf 117656200626262) (lf 127007486189767) (lf 127007486189767)) (node (lf 7584211047) (lf 1044959920737026108) (lf 7584211047) (lf 7584211047))) (node (node (lf 9597722763) (lf 112157702848519) (lf 1044919782925123610) (lf 9597722763)) (node (lf 3959775243) (lf 837764097012875308) (lf 3959775243) (lf 3959775243)) (node (lf 8707854109071898083468) (lf 1022424876948422668) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 3514795) (lf 999881590043754508) (lf 3514795) (lf 3514795))) (node (node (lf 14026940557) (lf 8456732677) (lf 122060555976740) (lf 14026940557)) (node (lf 8781442908838841073806) (lf 95665028595758) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 120960776290452) (lf 1022431474689376278) (lf 120960776290452) (lf 120960776290452)) (node (lf 3309881) (lf 6936651389728249266190) (lf 3309881) (lf 3309881))) (node (node (lf 50031738724379) (lf 963883575726948380) (lf 122060286918718) (lf 50031738724379)) (node (lf 94905178115550791936065562) (lf 963872581281824826) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 107598678076771388835266596) (lf 1022431475628900388) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3285391) (lf 999883789603913748) (lf 3285391) (lf 3285391)))) (node (node (node (lf 106501) (lf 94566456066055) (lf 936831191234363414) (lf 106501)) (node (lf 55528357437477) (lf 927828392173748254) (lf 55528357437477) (lf 55528357437477)) (node (lf 5436416069) (lf 126450683084890) (lf 5436416069) (lf 5436416069)) (node (lf 13577312605488510992464) (lf 1044959921273897028) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 81000834017446539126980612) (lf 117656804786262) (lf 999890387479085088) (lf 81000834017446539126980612)) (node (lf 33538124849165) (lf 94564711612460) (lf 33538124849165) (lf 33538124849165)) (node (lf 131405532684431) (lf 1022407284896333838) (lf 131405532684431) (lf 131405532684431)) (node (lf 3244303) (lf 720652910354235404) (lf 3244303) (lf 3244303))) (node (node (lf 12013756563) (lf 927836086473162780) (lf 122057602302000) (lf 12013756563)) (node (lf 11879686313) (lf 837768493448773684) (lf 11879686313) (lf 11879686313)) (node (lf 122609976631495) (lf 1022420479841370138) (lf 122609976631495) (lf 122609976631495)) (node (lf 3293509) (lf 8559982882616152113166) (lf 3293509) (lf 3293509))) (node (node (lf 33537319477275) (lf 6711623708) (lf 33537319477275) (lf 33537319477275)) (node (lf 33538661785629) (lf 102262098395194) (lf 33538661785629) (lf 33538661785629)) (node (lf 1908841) (lf 124806381371440) (lf 1908841) (lf 1908841)) (node (lf 3416479) (lf 990882087907393556) (lf 3416479) (lf 3416479)))) (node (node (node (lf 1630343) (lf 98962086723591) (lf 720660606935629850) (lf 1630343)) (node (lf 10847144904496058220550) (lf 86868130267166) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 1663051) (lf 8456536160) (lf 1663051) (lf 1663051)) (node (lf 1859763) (lf 138003609223256) (lf 1859763) (lf 1859763))) (node (node (lf 81605370723245044590043142) (lf 8456454149) (lf 990899680899006496) (lf 81605370723245044590043142)) (node (lf 130304812916909) (lf 6862999539014284247086) (lf 130304812916909) (lf 130304812916909)) (node (lf 62128917192721) (lf 1044959917650018318) (lf 62128917192721) (lf 62128917192721)) (node (lf 3490077) (lf 792710503989641228) (lf 3490077) (lf 3490077))) (node (node (lf 10256777031044749778950) (lf 1035923578652311580) (lf 1044957171152650288) (lf 10256777031044749778950)) (node (lf 1482805) (lf 8486466143189543338036) (lf 1482805) (lf 1482805)) (node (lf 1777879) (lf 1130493677161185312) (lf 1777879) (lf 1777879)) (node (lf 3490135) (lf 891790796243009550) (lf 3490135) (lf 3490135))) (node (node (lf 18144022421519) (lf 126452293746716) (lf 18144022421519) (lf 18144022421519)) (node (lf 1432213954964602910) (lf 112158642569292) (lf 1432213954964602910) (lf 1432213954964602910)) (node (lf 909355) (lf 124807186710584) (lf 909355) (lf 909355)) (node (lf 95666437472284) (lf 7969840197942238478356) (lf 95666437472284) (lf 95666437472284)))) (node (node (node (lf 1384581) (lf 102263641817146) (lf 999895884634652698) (lf 1384581)) (node (lf 3825541157) (lf 783720900679024684) (lf 3825541157) (lf 3825541157)) (node (lf 12249124497688531386380) (lf 138001326563388) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 1711436586065756268) (lf 5903624713299868942348) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 1140973581) (lf 8926511204) (lf 8560081973902582349860) (lf 1140973581)) (node (lf 26941189316623) (lf 927837188266770478) (lf 26941189316623) (lf 26941189316623)) (node (lf 1761491) (lf 124809334915092) (lf 1761491) (lf 1761491)) (node (lf 3457325) (lf 990900779068473356) (lf 3457325) (lf 3457325))) (node (node (lf 3825410069) (lf 927843783054671900) (lf 122058407657532) (lf 3825410069)) (node (lf 1458342) (lf 98964368916532) (lf 1458342) (lf 1458342)) (node (lf 122609909481630) (lf 1022435873407041568) (lf 122609909481630) (lf 122609909481630)) (node (lf 3440993) (lf 999917874062229518) (lf 3440993) (lf 3440993))) (node (node (lf 122606218076303) (lf 7600842271570151194654) (lf 122606218076303) (lf 122606218076303)) (node (lf 11953940559313576148996) (lf 113258019946574) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 2056395) (lf 1130511271226540092) (lf 2056395) (lf 2056395)) (node (lf 126450682527751) (lf 6493947550754970746902) (lf 126450682527751) (lf 126450682527751))))) (node (node (node (node (lf 1138821) (lf 86869874556935) (lf 6936768487716607623190) (lf 1138821)) (node (lf 10805829777) (lf 7896044219945569435678) (lf 10805829777) (lf 10805829777)) (node (lf 127008023044291) (lf 117656066457686) (lf 127008023044291) (lf 127008023044291)) (node (lf 8523735143) (lf 124808529051710) (lf 8523735143) (lf 8523735143))) (node (node (lf 10403045515) (lf 963883579015348302) (lf 990906277566218266) (lf 10403045515)) (node (lf 11611234443) (lf 918828890305691692) (lf 11611234443) (lf 11611234443)) (node (lf 12322920481182758551566) (lf 124809334849548) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 3227913) (lf 693631312187310092) (lf 3227913) (lf 3227913))) (node (node (lf 7674638256168252850316) (lf 783713199668314140) (lf 8560081975002093977638) (lf 7674638256168252850316)) (node (lf 1450033) (lf 95665968152622) (lf 1450033) (lf 1450033)) (node (lf 1761367) (lf 124809469149206) (lf 1761367) (lf 1761367)) (node (lf 3506491) (lf 7969669057857863204878) (lf 3506491) (lf 3506491))) (node (node (lf 85231410240267290920763402) (lf 1035941170838618140) (lf 990900782826569796) (lf 85231410240267290920763402)) (node (lf 1126003273486450858) (lf 963872583160873018) (lf 1126003273486450858) (lf 1126003273486450858)) (node (lf 108203214782563847118798886) (lf 1044959919126413348) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3482023) (lf 720657307998093332) (lf 3482023) (lf 3482023)))) (node (node (node (lf 1155205) (lf 95663551791111) (lf 1044917583901868054) (lf 1155205)) (node (lf 88255274414891845003001860) (lf 963857188119035934) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 7047094345) (lf 126450683117658) (lf 7047094345) (lf 7047094345)) (node (lf 958563) (lf 138003609075782) (lf 958563) (lf 958563))) (node (node (lf 112711552835723) (lf 117656670683222) (lf 999895885037305888) (lf 112711552835723)) (node (lf 90673421238057828838834188) (lf 1035922479141093420) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 8781587041621250719886) (lf 846754801915494414) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 3195157) (lf 990879888347234316) (lf 3195157) (lf 3195157))) (node (node (lf 29139004497941) (lf 94564711235612) (lf 7305757426680649449520) (lf 29139004497941)) (node (lf 3959857203) (lf 7600977391653600460852) (lf 3959857203) (lf 3959857203)) (node (lf 999917878962176198) (lf 1130511268944838682) (lf 999917878962176198) (lf 999917878962176198)) (node (lf 3260743) (lf 7674566188674247294990) (lf 3260743) (lf 3260743))) (node (node (lf 18143888187405) (lf 8456454172) (lf 18143888187405) (lf 18143888187405)) (node (lf 11658617006051033448476) (lf 1035930177198932026) (lf 11658617006051033448476) (lf 11658617006051033448476)) (node (lf 62129454243913) (lf 1022424879364341808) (lf 62129454243913) (lf 62129454243913)) (node (lf 3539325) (lf 6936768486617095995412) (lf 3539325) (lf 3539325)))) (node (node (node (lf 598023) (lf 98964502642693) (lf 999887088541499418) (lf 598023)) (node (lf 15503532199) (lf 86869875097630) (lf 15503532199) (lf 15503532199)) (node (lf 6107521091) (lf 8322416736) (lf 6107521091) (lf 6107521091)) (node (lf 8389566517) (lf 138004280344680) (lf 8389566517) (lf 8389566517))) (node (node (lf 113810124972175) (lf 8322285573) (lf 990906277968871456) (lf 113810124972175)) (node (lf 130303739076749) (lf 810743597954924590) (lf 130303739076749) (lf 130303739076749)) (node (lf 114912858317001) (lf 1022407285298987028) (lf 114912858317001) (lf 114912858317001)) (node (lf 3244321) (lf 999895883695128588) (lf 3244321) (lf 3244321))) (node (node (lf 14429659287) (lf 837768490630152220) (lf 122058407641144) (lf 14429659287)) (node (lf 33538661720085) (lf 98962489688116) (lf 33538661720085) (lf 33538661720085)) (node (lf 1777817) (lf 124805307629600) (lf 1777817) (lf 1777817)) (node (lf 3277145) (lf 990895281644470286) (lf 3277145) (lf 3277145))) (node (node (lf 34636696870935) (lf 6420241643651337650206) (lf 34636696870935) (lf 34636696870935)) (node (lf 1450145) (lf 112158642765900) (lf 1450145) (lf 1450145)) (node (lf 109412288176133264657432618) (lf 124807857881144) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (node (lf 102263641554972) (lf 120956211675156) (lf 102263641554972) (lf 102263641554972)))) (node (node (node (lf 1646737) (lf 102263641899066) (lf 122056125906970) (lf 1646737)) (node (lf 7046897705) (lf 7896017206044386557996) (lf 7046897705) (lf 7046897705)) (node (lf 130306155323589) (lf 1022399588180606988) (lf 130306155323589) (lf 130306155323589)) (node (lf 14020088513050675347516) (lf 666609714423037964) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 2214731789) (lf 126452159528965) (lf 122056796995620) (lf 2214731789)) (node (lf 91277957943850287122169894) (lf 963865984212058158) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 14430134419) (lf 1044959918052671508) (lf 14430134419) (lf 14430134419)) (node (lf 3178801) (lf 990910674673270796) (lf 3178801) (lf 3178801))) (node (node (lf 5973155865) (lf 102261292744732) (lf 990906279847919676) (lf 5973155865)) (node (lf 11946737814) (lf 7896125300132025040954) (lf 11946737814) (lf 11946737814)) (node (lf 193520556703776) (lf 124809469231136) (lf 193520556703776) (lf 193520556703776)) (node (lf 3375461) (lf 6936651393026784149524) (lf 3375461) (lf 3375461))) (node (node (lf 999887088878043278) (lf 783713203292323870) (lf 999887088878043278) (lf 999887088878043278)) (node (lf 13758963909) (lf 113258154197070) (lf 13758963909) (lf 13758963909)) (node (lf 7584194661) (lf 1022431477239513148) (lf 7584194661) (lf 7584194661)) (node (lf 8321728519) (lf 7674539171474529533974) (lf 8321728519) (lf 8321728519)))))) (node (node (node (node (node (lf 548869) (lf 783713199668314119) (lf 6493974572352735019030) (lf 548869)) (node (lf 53328528793629) (lf 6862999530218191224862) (lf 53328528793629) (lf 53328528793629)) (node (lf 98530627489893313900199942) (lf 113258154295374) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 7315693613) (lf 120958896332860) (lf 7315693613) (lf 7315693613))) (node (node (lf 1138699) (lf 102263642095674) (lf 990895282449776666) (lf 1138699)) (node (lf 15637749925) (lf 810742499248603180) (lf 15637749925) (lf 15637749925)) (node (lf 121509793800333) (lf 1022408384273760268) (lf 121509793800333) (lf 121509793800333)) (node (lf 1720444884832075838) (lf 990873291277369356) (lf 1720444884832075838) (lf 1720444884832075838))) (node (node (lf 5436219409) (lf 126452763705446) (lf 8560136017098110894116) (lf 5436219409)) (node (lf 97318524477583) (lf 963865986225324078) (lf 97318524477583) (lf 97318524477583)) (node (lf 14832787605) (lf 1130491477466808342) (lf 14832787605) (lf 14832787605)) (node (lf 3424565) (lf 6124985643284297842702) (lf 3424565) (lf 3424565))) (node (node (lf 14563877013) (lf 927853678659469340) (lf 1044957171957956668) (lf 14563877013)) (node (lf 171527639466008) (lf 918836587021303866) (lf 171527639466008) (lf 171527639466008)) (node (lf 811043) (lf 1022413883442593828) (lf 811043) (lf 811043)) (node (lf 3424615) (lf 6493947549655459119124) (lf 3424615) (lf 3424615)))) (node (node (node (lf 1204363) (lf 963864887183458348) (lf 120956345843734) (lf 1204363)) (node (lf 11476983971) (lf 837756399626174494) (lf 11476983971) (lf 11476983971)) (node (lf 8486466157489772093574) (lf 117656200708182) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 7449731119) (lf 127558583386174) (lf 7449731119) (lf 7449731119))) (node (node (lf 7453250302387237781643) (lf 117656804606038) (lf 1044956070164627482) (lf 7453250302387237781643)) (node (lf 12550758539) (lf 963864884700430380) (lf 12550758539) (lf 12550758539)) (node (lf 131406606508239) (lf 1022398488803180558) (lf 131406606508239) (lf 131406606508239)) (node (lf 3195149) (lf 990876589812301836) (lf 3195149) (lf 3195149))) (node (node (lf 10134659219) (lf 1035914782559158300) (lf 999906880556400678) (lf 10134659219)) (node (lf 11215841098488869093392) (lf 95665968250926) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 103367511405016791359471638) (lf 1022407285701640218) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 3309887) (lf 6493947546356924235790) (lf 3309887) (lf 3309887))) (node (node (lf 86871821664394) (lf 117654187327516) (lf 1044956073788506192) (lf 86871821664394)) (node (lf 1548349) (lf 102262903619642) (lf 1548349) (lf 1548349)) (node (lf 128108608413863) (lf 124805710331942) (lf 128108608413863) (lf 128108608413863)) (node (lf 3424627) (lf 990879888884105236) (lf 3424627) (lf 3424627)))) (node (node (node (lf 122887) (lf 95666438111278) (lf 999913476552523798) (lf 122887)) (node (lf 774711505958748292) (lf 963857190132301854) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 15638012103) (lf 126452159529050) (lf 15638012103) (lf 15638012103)) (node (lf 811091) (lf 138003474939984) (lf 811091) (lf 811091))) (node (node (lf 918828891447050372) (lf 9060515930) (lf 846764695037116448) (lf 918828891447050372)) (node (lf 103915460059301) (lf 94565517000748) (lf 103915460059301) (lf 103915460059301)) (node (lf 53331750412365) (lf 1130512367651176462) (lf 53331750412365) (lf 53331750412365)) (node (lf 3162391) (lf 7231862344203410636812) (lf 3162391) (lf 3162391))) (node (node (lf 12147925139) (lf 810743593928343580) (lf 122057602351152) (lf 12147925139)) (node (lf 12148170915) (lf 7896134304032744914996) (lf 12148170915) (lf 12148170915)) (node (lf 1777753) (lf 124809334964250) (lf 1777753) (lf 1777753)) (node (lf 3408207) (lf 990883187016384526) (lf 3408207) (lf 3408207))) (node (node (lf 10478020867438799962132) (lf 8456503324) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 103916332548268) (lf 963882476483821644) (lf 103916332548268) (lf 103916332548268)) (node (lf 15638257865) (lf 1022435874480783408) (lf 15638257865) (lf 15638257865)) (node (lf 3473791) (lf 81368021663764) (lf 3473791) (lf 3473791)))) (node (node (node (lf 79791760605869320014184452) (lf 927843783054671877) (lf 747682204699901978) (lf 79791760605869320014184452)) (node (lf 8486285992611741450374) (lf 1035914784036143134) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 13893198019) (lf 8322416740) (lf 13893198019) (lf 13893198019)) (node (lf 1908953) (lf 6493893502061884063756) (lf 1908953) (lf 1908953))) (node (node (lf 113811198828687) (lf 8456503303) (lf 122060555943968) (lf 113811198828687)) (node (lf 8707709976289488486540) (lf 837765194242801710) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 114912791199888) (lf 1130506870495608852) (lf 114912791199888) (lf 114912791199888)) (node (lf 3227941) (lf 846753699920838668) (lf 3227941) (lf 3227941))) (node (node (lf 7895918115861830975622) (lf 98962489376796) (lf 120960775290936) (lf 7895918115861830975622)) (node (lf 103915996881045) (lf 98963563479092) (lf 103915996881045) (lf 103915996881045)) (node (lf 12765696388194831515674) (lf 124805307678752) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 3440987) (lf 122055320649742) (lf 3440987) (lf 3440987))) (node (node (lf 88521357615247) (lf 774706003769131038) (lf 88521357615247) (lf 88521357615247)) (node (lf 13624713411) (lf 963883577471844430) (lf 13624713411) (lf 13624713411)) (node (lf 1941675) (lf 15235530808) (lf 1941675) (lf 1941675)) (node (lf 6040027141) (lf 990906277163565076) (lf 6040027141) (lf 6040027141))))) (node (node (node (node (lf 548871) (lf 86867458637831) (lf 7305631311597431685142) (lf 548871)) (node (lf 10625473221738958618640) (lf 810734800788160542) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 118210990497987) (lf 1035945568885227606) (lf 118210990497987) (lf 118210990497987)) (node (lf 15906480301) (lf 124809469460540) (lf 15906480301) (lf 15906480301))) (node (node (lf 5033271307) (lf 102263642112058) (lf 972862187813453850) (lf 5033271307)) (node (lf 3154485291) (lf 837764095133827116) (lf 3154485291) (lf 3154485291)) (node (lf 8707800064226900869260) (lf 1022420478901846028) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 3227907) (lf 6051207673089068548108) (lf 3227907) (lf 3227907))) (node (node (lf 14026940559) (lf 8926511216) (lf 999907979933827108) (lf 14026940559)) (node (lf 131403384938639) (lf 95665968070702) (lf 131403384938639) (lf 131403384938639)) (node (lf 14564237461) (lf 124804636590102) (lf 14564237461) (lf 14564237461)) (node (lf 3211577) (lf 5682272792713718054926) (lf 3211577) (lf 3211577))) (node (node (lf 32437673631771) (lf 1035940071326973980) (lf 120960238354494) (lf 32437673631771)) (node (lf 94905178124558541550665770) (lf 927843786141843514) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 57731139018789) (lf 124805576114212) (lf 57731139018789) (lf 57731139018789)) (node (lf 3359083) (lf 7674539170375017906196) (lf 3359083) (lf 3359083)))) (node (node (node (lf 1597587) (lf 94565516541959) (lf 990895282181341206) (lf 1597587)) (node (lf 29139809902627) (lf 918821193724297246) (lf 29139809902627) (lf 29139809902627)) (node (lf 5436416071) (lf 117656200806486) (lf 5436416071) (lf 5436416071)) (node (lf 131407076245678) (lf 124809335308356) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 42334217805837) (lf 1035945568885194759) (lf 999889287967440928) (lf 42334217805837)) (node (lf 26941055082509) (lf 963864886579478572) (lf 26941055082509) (lf 26941055082509)) (node (lf 122609439694991) (lf 1130488178395004942) (lf 122609439694991) (lf 122609439694991)) (node (lf 3326221) (lf 6493974566855176880140) (lf 3326221) (lf 3326221))) (node (node (lf 10403111059) (lf 810742494416699420) (lf 1044957170481561638) (lf 10403111059)) (node (lf 11879702701) (lf 7896044232040197341236) (lf 11879702701) (lf 11879702701)) (node (lf 122610110881991) (lf 124804904976410) (lf 122610110881991) (lf 122610110881991)) (node (lf 3195205) (lf 7969687072256372719630) (lf 3195205) (lf 3195205))) (node (node (lf 837756402512576650) (lf 117656066375708) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 33539064438813) (lf 102262903668794) (lf 33539064438813) (lf 33539064438813)) (node (lf 8781695141208057757862) (lf 124809469280294) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3219847) (lf 6936714443421567451156) (lf 3219847) (lf 3219847)))) (node (node (node (lf 1171591) (lf 837768495663366196) (lf 6493974574551758274586) (lf 1171591)) (node (lf 1368103) (lf 86868935524382) (lf 1368103) (lf 1368103)) (node (lf 14564335817) (lf 8456732762) (lf 14564335817) (lf 14564335817)) (node (lf 2056403) (lf 124809335472216) (lf 2056403) (lf 2056403))) (node (node (lf 81604190059559036492267526) (lf 8926494810) (lf 972865486348337184) (lf 81604190059559036492267526)) (node (lf 97318390243469) (lf 94566322405420) (lf 97318390243469) (lf 97318390243469)) (node (lf 62127843434513) (lf 138003474399246) (lf 62127843434513) (lf 62127843434513)) (node (lf 3293463) (lf 999889286625263628) (lf 3293463) (lf 3293463))) (node (node (lf 10256524826167014998022) (lf 95663551791132) (lf 990910677089189936) (lf 10256524826167014998022)) (node (lf 1466515) (lf 927840487741177908) (lf 1466515) (lf 1466515)) (node (lf 1549287205854838808) (lf 1044959918455324698) (lf 1549287205854838808) (lf 1549287205854838808)) (node (lf 3244369) (lf 990888684574605326) (lf 3244369) (lf 3244369))) (node (node (lf 18144022454295) (lf 8456536092) (lf 18144022454295) (lf 18144022454295)) (node (lf 69823216607263) (lf 112158508269644) (lf 69823216607263) (lf 69823216607263)) (node (lf 893003) (lf 138003608895536) (lf 893003) (lf 893003)) (node (lf 8926511111) (lf 1044916484390191124) (lf 8926511111) (lf 8926511111)))) (node (node (node (lf 1646727) (lf 963872583899070522) (lf 792718200973688858) (lf 1646727)) (node (lf 3825541159) (lf 86869875327006) (lf 3825541159) (lf 3825541159)) (node (lf 44535388872717) (lf 126452293828710) (lf 44535388872717) (lf 44535388872717)) (node (lf 1007707) (lf 990869992742436876) (lf 1007707) (lf 1007707))) (node (node (lf 7600842271574581174406) (lf 8926396516) (lf 6936768495413189017636) (lf 7600842271574581174406)) (node (lf 34637904994347) (lf 837765196658720814) (lf 34637904994347) (lf 34637904994347)) (node (lf 6107619411) (lf 1022431474555158548) (lf 6107619411) (lf 6107619411)) (node (lf 3309863) (lf 999902480764993548) (lf 3309863) (lf 3309863))) (node (node (lf 3825410071) (lf 98964368424988) (lf 882808885621538876) (lf 3825410071)) (node (lf 846776247694688404) (lf 98964503035956) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 122609909481630) (lf 1130512368859136032) (lf 122609909481630) (lf 122609909481630)) (node (lf 3318163) (lf 990906276760911886) (lf 3318163) (lf 3318163))) (node (node (lf 122606352326799) (lf 774706005782396958) (lf 122606352326799) (lf 122606352326799)) (node (lf 1613893) (lf 113258019897422) (lf 1613893) (lf 1613893)) (node (lf 1958059) (lf 138001326260284) (lf 1958059) (lf 1958059)) (node (lf 9060483100) (lf 1044956069761974292) (lf 9060483100) (lf 9060483100))))) (node (node (node (node (lf 286739) (lf 86869740339207) (lf 999887088273063958) (lf 286739)) (node (lf 10625756950164884619280) (lf 810734802801426462) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 127008023060679) (lf 117654455844950) (lf 127008023060679) (lf 127008023060679)) (node (lf 8523751535) (lf 124807723647038) (lf 8523751535) (lf 8523751535))) (node (node (lf 10403029131) (lf 112159112527948) (lf 999906879751094298) (lf 10403029131)) (node (lf 11745468587) (lf 837764097147093036) (lf 11745468587) (lf 11745468587)) (node (lf 1695823) (lf 1022425976460066828) (lf 1695823) (lf 1695823)) (node (lf 3383707) (lf 5903651734897633214476) (lf 3383707) (lf 3383707))) (node (node (lf 11879587985) (lf 8926511228) (lf 792724797640802342) (lf 11879587985)) (node (lf 1071953480082866318) (lf 95665833902126) (lf 1071953480082866318) (lf 1071953480082866318)) (node (lf 118761350267028) (lf 1022435872735952918) (lf 118761350267028) (lf 118761350267028)) (node (lf 3359035) (lf 675618013592076302) (lf 3359035) (lf 3359035))) (node (node (lf 50031738740763) (lf 113255738097692) (lf 14899970110) (lf 50031738740763)) (node (lf 94905178124557991190806554) (lf 963872581550260282) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 1892455) (lf 1022435873675477028) (lf 1892455) (lf 1892455)) (node (lf 3375473) (lf 8559982885914686996500) (lf 3375473) (lf 3375473)))) (node (node (node (lf 172037) (lf 927837185984806919) (lf 972859988790198294) (lf 172037)) (node (lf 55528894308389) (lf 927828392979054622) (lf 55528894308389) (lf 55528894308389)) (node (lf 5973286981) (lf 7516979290) (lf 5973286981) (lf 5973286981)) (node (lf 13577312605488510992432) (lf 1022435875957178438) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 81000834017453136398098436) (lf 117656670666838) (lf 792721499508572192) (lf 81000834017453136398098436)) (node (lf 90671650296583557193433100) (lf 94565516918828) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 131406606491791) (lf 1022408384407977998) (lf 131406606491791) (lf 131406606491791)) (node (lf 3260687) (lf 7231844329804901122060) (lf 3260687) (lf 3260687))) (node (node (lf 14161240211) (lf 963864884028997660) (lf 1044931877552980016) (lf 14161240211)) (node (lf 11879686289) (lf 837768494254080052) (lf 11879686289) (lf 11879686289)) (node (lf 122609976631447) (lf 1130506870898262042) (lf 122609976631447) (lf 122609976631447)) (node (lf 3342661) (lf 6493974567954688507918) (lf 3342661) (lf 3342661))) (node (node (lf 15944730714125) (lf 126450683035676) (lf 15944730714125) (lf 15944730714125)) (node (lf 68723570810925) (lf 102262903701562) (lf 68723570810925) (lf 68723570810925)) (node (lf 62129454243941) (lf 846773493613166640) (lf 62129454243941) (lf 62129454243941)) (node (lf 3441021) (lf 999889287162134548) (lf 3441021) (lf 3441021)))) (node (node (node (lf 139271) (lf 98964972798004) (lf 7674566195271317061658) (lf 139271)) (node (lf 11342766243) (lf 1035914782559698974) (lf 11342766243) (lf 11342766243)) (node (lf 5302231115) (lf 126451354222688) (lf 5302231115) (lf 5302231115)) (node (lf 1728691) (lf 15235530972) (lf 1728691) (lf 1728691))) (node (node (lf 96216999387275) (lf 8926511194) (lf 999906880153747488) (lf 96216999387275)) (node (lf 130304007577741) (lf 7896017207143898185774) (lf 130304007577741) (lf 130304007577741)) (node (lf 101553310987325458780586000) (lf 1022399588717477908) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 3359007) (lf 6936768482219049484300) (lf 3359007) (lf 3359007))) (node (node (lf 118207768879251) (lf 95665028186140) (lf 103358254252088) (lf 118207768879251)) (node (lf 33538930286629) (lf 963869283820683316) (lf 33538930286629) (lf 33538930286629)) (node (lf 14564384969) (lf 1022408385615937568) (lf 14564384969) (lf 14564384969)) (node (lf 3178841) (lf 122055320600590) (lf 3178841) (lf 3178841))) (node (node (lf 34636831121431) (lf 8322416668) (lf 34636831121431) (lf 34636831121431)) (node (lf 12685025441) (lf 1035940071998275660) (lf 12685025441) (lf 12685025441)) (node (lf 811083) (lf 15234220088) (lf 811083) (lf 811083)) (node (lf 95666571690012) (lf 990895282047123476) (lf 95666571690012) (lf 95666571690012)))) (node (node (node (lf 1646725) (lf 102261024309255) (lf 846761396367982618) (lf 1646725)) (node (lf 7046766629) (lf 6862999537914772619308) (lf 7046766629) (lf 7046766629)) (node (lf 121509793849541) (lf 1022395190134030348) (lf 121509793849541) (lf 121509793849541)) (node (lf 14020088513050675347516) (lf 6051198665889813790732) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 2214731791) (lf 9060728932) (lf 846766893926121508) (lf 2214731791)) (node (lf 34637904994319) (lf 927837189072076846) (lf 34637904994319) (lf 34637904994319)) (node (lf 1728707) (lf 138003474448404) (lf 1728707) (lf 1728707)) (node (lf 3522861) (lf 999907978323214348) (lf 3522861) (lf 3522861))) (node (node (lf 5972893717) (lf 963872580610506780) (lf 1044938474622795836) (lf 5972893717)) (node (lf 1458326) (lf 98964503134260) (lf 1458326) (lf 1458326)) (node (lf 53332287299617) (lf 124809335013408) (lf 53332287299617) (lf 53332287299617)) (node (lf 3473761) (lf 122060555796494) (lf 3473761) (lf 3473761))) (node (node (lf 122606218043535) (lf 7895990176750040891422) (lf 122606218043535) (lf 122606218043535)) (node (lf 11953940561512800755716) (lf 113258154164302) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 2056363) (lf 891816086956720188) (lf 2056363) (lf 2056363)) (node (lf 7516422151) (lf 693636809745448982) (lf 7516422151) (lf 7516422151))))) (node (node (node (node (lf 1204357) (lf 783720896249823239) (lf 792716001950433302) (lf 1204357)) (node (lf 88521290481808) (lf 837756398149779486) (lf 88521290481808) (lf 88521290481808)) (node (lf 127008023109831) (lf 117656200675414) (lf 127008023109831) (lf 127008023109831)) (node (lf 7449927759) (lf 124809065988158) (lf 7449927759) (lf 7449927759))) (node (node (lf 11476787339) (lf 1035941170838618119) (lf 999913476820959258) (lf 11476787339)) (node (lf 11745452195) (lf 918828890439909420) (lf 11745452195) (lf 11745452195)) (node (lf 12322920481182758518798) (lf 138003474382860) (lf 12322920481182758518798) (lf 12322920481182758518798)) (node (lf 3260681) (lf 6936669403027247153164) (lf 3260681) (lf 3260681))) (node (node (lf 1204243) (lf 810734797835190300) (lf 1044926379994841126) (lf 1204243)) (node (lf 62125695688749) (lf 1035923579323858990) (lf 62125695688749) (lf 62125695688749)) (node (lf 48934106488855) (lf 138003608682518) (lf 48934106488855) (lf 48934106488855)) (node (lf 3522875) (lf 999881590177972238) (lf 3522875) (lf 3522875))) (node (node (lf 85232590831888008332066826) (lf 113257214492700) (lf 122060556238916) (lf 85232590831888008332066826)) (node (lf 1126003273486450842) (lf 963872583295090746) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 108202919607636519910162470) (lf 1022413883576811558) (lf 108202919607636519910162470) (lf 108202919607636519910162470)) (node (lf 3506545) (lf 6936696429023057936404) (lf 3506545) (lf 3506545)))) (node (node (node (lf 1220741) (lf 95666572050478) (lf 999906879482658838) (lf 1220741)) (node (lf 95119098552483) (lf 963857188387471390) (lf 95119098552483) (lf 95119098552483)) (node (lf 7047159881) (lf 7517012058) (lf 7047159881) (lf 7047159881)) (node (lf 958547) (lf 1044959921408114758) (lf 958547) (lf 958547))) (node (node (lf 112711552868493) (lf 117656200593415) (lf 87965091430432) (lf 112711552868493)) (node (lf 90673421238059478307602444) (lf 94565516967980) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 8781650092566125297806) (lf 1130506870092955662) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 3227925) (lf 999887087601975308) (lf 3227925) (lf 3227925))) (node (node (lf 83417800140907063963435012) (lf 1035922479140667420) (lf 990895283926171696) (lf 83417800140907063963435012)) (node (lf 3959840803) (lf 7896125296833490157620) (lf 3959840803) (lf 3959840803)) (node (lf 999917878962176150) (lf 1022425977399590938) (lf 999917878962176150) (lf 999917878962176150)) (node (lf 3342663) (lf 990879888481452046) (lf 3342663) (lf 3342663))) (node (node (lf 33537319477269) (lf 6711672860) (lf 33537319477269) (lf 33537319477269)) (node (lf 12685107381) (lf 1035930177333149754) (lf 12685107381) (lf 12685107381)) (node (lf 62129454243881) (lf 1130511270421233712) (lf 62129454243881) (lf 62129454243881)) (node (lf 3359103) (lf 7231916391796985692180) (lf 3359103) (lf 3359103)))) (node (node (node (lf 204817) (lf 98964973010996) (lf 8560009910810986151962) (lf 204817)) (node (lf 11745419427) (lf 1035914782559731742) (lf 11745419427) (lf 11745419427)) (node (lf 6107521035) (lf 8456634464) (lf 6107521035) (lf 6107521035)) (node (lf 7852564533) (lf 127558584352872) (lf 7852564533) (lf 7852564533))) (node (node (lf 113811198713999) (lf 8926494816) (lf 999913477223612448) (lf 113811198713999)) (node (lf 130304812884109) (lf 810743598760230958) (lf 130304812884109) (lf 130304812884109)) (node (lf 114912858316945) (lf 1130500273425743892) (lf 114912858316945) (lf 114912858316945)) (node (lf 3277089) (lf 846753699786588172) (lf 3277089) (lf 3277089))) (node (node (lf 10671546515) (lf 918833285130780700) (lf 1044938474622779448) (lf 10671546515)) (node (lf 93091568025198314593337380) (lf 98963563429940) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 1558312547387064394) (lf 137999447162912) (lf 1558312547387064394) (lf 1558312547387064394)) (node (lf 3293529) (lf 999902480899211278) (lf 3293529) (lf 3293529))) (node (node (lf 34636696870927) (lf 6641602572536254922782) (lf 34636696870927) (lf 34636696870927)) (node (lf 12617908384) (lf 963883575995449422) (lf 12617908384) (lf 12617908384)) (node (lf 1958125) (lf 124808529051704) (lf 1958125) (lf 1958125)) (node (lf 113258757996572) (lf 122055723302932) (lf 113258757996572) (lf 113258757996572)))) (node (node (node (lf 1384601) (lf 102263507779642) (lf 846761396502233114) (lf 1384601)) (node (lf 11342766245) (lf 810742496966901804) (lf 11342766245) (lf 11342766245)) (node (lf 114912724033677) (lf 1022401787203895308) (lf 114912724033677) (lf 114912724033677)) (node (lf 69826975227967) (lf 6936642381429482881036) (lf 69826975227967) (lf 69826975227967))) (node (node (lf 3288473613) (lf 126452763689062) (lf 1044925280483213348) (lf 3288473613)) (node (lf 91277957880799342247591950) (lf 963865984480493614) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 14832836819) (lf 1130531059751780372) (lf 14832836819) (lf 14832836819)) (node (lf 3211569) (lf 999917873928011788) (lf 3211569) (lf 3211569))) (node (node (lf 10268893333) (lf 1035930175722176540) (lf 999913479102660668) (lf 10268893333)) (node (lf 1405154423310975000) (lf 918836584605384762) (lf 1405154423310975000) (lf 1405154423310975000)) (node (lf 1585320401054597152) (lf 138003608764448) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3391845) (lf 7969669061156398088212) (lf 3391845) (lf 3391845))) (node (node (lf 999887088878010510) (lf 8486285987109820284958) (lf 999887088878010510) (lf 999887088878010510)) (node (lf 918844288368394372) (lf 1035941171509903438) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 8389533805) (lf 1130517868296405052) (lf 8389533805) (lf 8389533805)) (node (lf 8455946245) (lf 7969687076654419230742) (lf 8455946245) (lf 8455946245)))))) (node (node (node (node (node (lf 90119) (lf 810734797835190279) (lf 720658407509721110) (lf 90119)) (node (lf 53328528793617) (lf 7600869293167915466782) (lf 53328528793617) (lf 53328528793617)) (node (lf 98531217785703672605851654) (lf 113258154393678) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 8389501005) (lf 124809335242812) (lf 8389501005) (lf 8389501005))) (node (node (lf 1006739467) (lf 102263037575173) (lf 999902481704517658) (lf 1006739467)) (node (lf 15637815465) (lf 810742499382820908) (lf 15637815465) (lf 15637815465)) (node (lf 130306960629901) (lf 1022413881831981068) (lf 130306960629901) (lf 130306960629901)) (node (lf 14093884496544902529086) (lf 999880490532110348) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 9731956877) (lf 126452293746695) (lf 122056797044772) (lf 9731956877)) (node (lf 131403519221927) (lf 95663954804782) (lf 131403519221927) (lf 131403519221927)) (node (lf 14161584277) (lf 1022407285433204758) (lf 14161584277) (lf 14161584277)) (node (lf 3473717) (lf 666610814337318926) (lf 3473717) (lf 3473717))) (node (node (lf 14563942553) (lf 963882476215304220) (lf 122058944577598) (lf 14563942553)) (node (lf 1405154423310975000) (lf 7896134307331279798330) (lf 1405154423310975000) (lf 1405154423310975000)) (node (lf 1892579) (lf 124805576065060) (lf 1892579) (lf 1892579)) (node (lf 3457383) (lf 693635710233821204) (lf 3457383) (lf 3457383)))) (node (node (node (lf 1335435) (lf 94564711235591) (lf 122055857471510) (lf 1335435)) (node (lf 12013854883) (lf 837756400431480862) (lf 12013854883) (lf 12013854883)) (node (lf 8486466157489704943750) (lf 1035945569556414550) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16040911055) (lf 1022425980218163268) (lf 16040911055) (lf 16040911055))) (node (node (lf 1155085) (lf 117656804655190) (lf 1044957169676255258) (lf 1155085)) (node (lf 1417261) (lf 963864884968865836) (lf 1417261) (lf 1417261)) (node (lf 122609573945487) (lf 1022399588314824718) (lf 122609573945487) (lf 122609573945487)) (node (lf 3244301) (lf 999883789067042828) (lf 3244301) (lf 3244301))) (node (node (lf 10403094675) (lf 86868935032860) (lf 999907980068044838) (lf 10403094675)) (node (lf 91882494582086001678942224) (lf 95665968349230) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 12618104419557713690646) (lf 1130493676758532122) (lf 12618104419557713690646) (lf 12618104419557713690646)) (node (lf 3350935) (lf 6936669404126758780942) (lf 3350935) (lf 3350935))) (node (node (lf 102265185853586) (lf 117654455762972) (lf 122060556402776) (lf 102265185853586)) (node (lf 33539064504365) (lf 102263037837370) (lf 33539064504365) (lf 33539064504365)) (node (lf 131407143297191) (lf 1022424878693253158) (lf 131407143297191) (lf 131407143297191)) (node (lf 3252619) (lf 999887088138846228) (lf 3252619) (lf 3252619)))) (node (node (node (lf 188423) (lf 95665833492487) (lf 122060555862038) (lf 188423)) (node (lf 810740302977712260) (lf 86867861782558) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 14027399365) (lf 126452293746778) (lf 14027399365) (lf 14027399365)) (node (lf 679987) (lf 124809469624400) (lf 679987) (lf 679987))) (node (node (lf 918828891648401540) (lf 126452897726554) (lf 990895282852429856) (lf 918828891648401540)) (node (lf 95119232770189) (lf 94566322307116) (lf 95119232770189) (lf 95119232770189)) (node (lf 62127843434573) (lf 1022431474152505358) (lf 62127843434573) (lf 62127843434573)) (node (lf 3211543) (lf 7305649320498383061004) (lf 3211543) (lf 3211543))) (node (node (lf 12147957909) (lf 837765192095219740) (lf 999907980739133488) (lf 12147957909)) (node (lf 12148170899) (lf 927840485325258804) (lf 12148170899) (lf 12148170899)) (node (lf 53332287348809) (lf 138003474497562) (lf 53332287348809) (lf 53332287348809)) (node (lf 3440975) (lf 999890386271125518) (lf 3440975) (lf 3440975))) (node (node (lf 10478020867438799962124) (lf 126450683117596) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 34638576082975) (lf 963882477960216652) (lf 34638576082975) (lf 34638576082975)) (node (lf 15638257833) (lf 124809335144496) (lf 15638257833) (lf 15638257833)) (node (lf 3506559) (lf 972858889278521364) (lf 3506559) (lf 3506559)))) (node (node (node (lf 1187975) (lf 927843786880041018) (lf 990883187821690906) (lf 1187975)) (node (lf 1384489) (lf 1035914784170360862) (lf 1384489) (lf 1384489)) (node (lf 13893197963) (lf 8456634468) (lf 13893197963) (lf 13893197963)) (node (lf 1900760) (lf 6936615359831718608908) (lf 1900760) (lf 1900760))) (node (node (lf 6420178585566483398790) (lf 9060728928) (lf 1044956070567280672) (lf 6420178585566483398790)) (node (lf 8707709974640019669132) (lf 837765194913890350) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 114912791167120) (lf 124804502372372) (lf 114912791167120) (lf 114912791167120)) (node (lf 3260709) (lf 7674692288364302270476) (lf 3260709) (lf 3260709))) (node (node (lf 1253401) (lf 98962757812252) (lf 122060286918712) (lf 1253401)) (node (lf 103366241173668) (lf 98964368785460) (lf 103366241173668) (lf 103366241173668)) (node (lf 1810636) (lf 1022424878290599968) (lf 1810636) (lf 1810636)) (node (lf 3473755) (lf 1044913185855356942) (lf 3473755) (lf 3473755))) (node (node (lf 122606352326811) (lf 774706004037566494) (lf 122606352326811) (lf 122606352326811)) (node (lf 13624729795) (lf 963883578277150798) (lf 13624729795) (lf 13624729795)) (node (lf 1958115) (lf 16846143544) (lf 1958115) (lf 1958115)) (node (lf 6040027143) (lf 999913476418306068) (lf 6040027143) (lf 6040027143))))) (node (node (node (node (lf 155659) (lf 86870344892446) (lf 7674566193072293806102) (lf 155659)) (node (lf 87046200935750735069642768) (lf 810734801056595998) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 127007083520195) (lf 117655261102166) (lf 127007083520195) (lf 127007083520195)) (node (lf 15906472108) (lf 138003608993852) (lf 15906472108) (lf 15906472108))) (node (node (lf 1812062219) (lf 963882479503720524) (lf 120956614328346) (lf 1812062219)) (node (lf 3959791659) (lf 837764095402262572) (lf 3959791659) (lf 3959791659)) (node (lf 8707854109071898132620) (lf 1130506869958737932) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 3416479) (lf 6936651388628737638412) (lf 3416479) (lf 3416479))) (node (node (lf 10805715085) (lf 8456634375) (lf 999913477492047908) (lf 10805715085)) (node (lf 792729753094504590) (lf 95664223289390) (lf 792729753094504590) (lf 792729753094504590)) (node (lf 14832672917) (lf 1022424877619511318) (lf 14832672917) (lf 14832672917)) (node (lf 3227961) (lf 5903633721598635327502) (lf 3227961) (lf 3227961))) (node (node (lf 50029859676187) (lf 112158508154908) (lf 122059749982270) (lf 50029859676187)) (node (lf 94905178124558541550665754) (lf 927843786276061242) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 107598678076773038304280644) (lf 1022424878559035428) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3391851) (lf 7969687075554907602964) (lf 3391851) (lf 3391851)))) (node (node (node (lf 1597603) (lf 94566926483500) (lf 999902481436082198) (lf 1597603)) (node (lf 55528357404707) (lf 918821193858514974) (lf 55528357404707) (lf 55528357404707)) (node (lf 5973286983) (lf 117656200904790) (lf 5973286983) (lf 5973286983)) (node (lf 62129722695761) (lf 124809469526084) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 80999653353768227677749252) (lf 117656670568534) (lf 747685502832132128) (lf 80999653353768227677749252)) (node (lf 33538393350157) (lf 963864886713696300) (lf 33538393350157) (lf 33538393350157)) (node (lf 131406606491847) (lf 1022405085873045518) (lf 131406606491847) (lf 131406606491847)) (node (lf 3162383) (lf 720652909951582220) (lf 3162383) (lf 3162383))) (node (node (lf 12013723795) (lf 837764092583575580) (lf 846773490995888176) (lf 12013723795)) (node (lf 11879702697) (lf 837768492777685044) (lf 11879702697) (lf 11879702697)) (node (lf 122610110881943) (lf 137999044509722) (lf 122610110881943) (lf 122610110881943)) (node (lf 3227973) (lf 990876589946519566) (lf 3227973) (lf 3227973))) (node (node (lf 18143888236565) (lf 117656200593436) (lf 18143888236565) (lf 18143888236565)) (node (lf 68723570860077) (lf 102263037886522) (lf 68723570860077) (lf 68723570860077)) (node (lf 1044962122311188646) (lf 138003608813606) (lf 1044962122311188646) (lf 1044962122311188646)) (node (lf 3375485) (lf 738671706910261268) (lf 3375485) (lf 3375485)))) (node (node (node (lf 1237127) (lf 963869285229969460) (lf 720660606532976666) (lf 1237127)) (node (lf 10846892702916925472774) (lf 86869740830750) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 15638077641) (lf 7517012064) (lf 15638077641) (lf 15638077641)) (node (lf 2056371) (lf 138003475005528) (lf 2056371) (lf 2056371))) (node (node (lf 81605370651179753903570950) (lf 8322236423) (lf 120957016981536) (lf 81605370651179753903570950)) (node (lf 130304007577765) (lf 94566456623148) (lf 130304007577765) (lf 130304007577765)) (node (lf 62128917192781) (lf 124809469083662) (lf 62128917192781) (lf 62128917192781)) (node (lf 3326231) (lf 747674508118507532) (lf 3326231) (lf 3326231))) (node (node (lf 84023517438318590189256710) (lf 95663954444316) (lf 999917876343930928) (lf 84023517438318590189256710)) (node (lf 12550824099) (lf 963869282344288308) (lf 12550824099) (lf 12550824099)) (node (lf 12691792317210438467608) (lf 1130531060154433562) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 3424599) (lf 999895883829346318) (lf 3424599) (lf 3424599))) (node (node (lf 18144022454287) (lf 126451354222620) (lf 18144022454287) (lf 18144022454287)) (node (lf 1432179320012783646) (lf 112158642487372) (lf 1432179320012783646) (lf 1432179320012783646)) (node (lf 892971) (lf 1044959919931719728) (lf 892971) (lf 892971)) (node (lf 94560953008133) (lf 846758097967349780) (lf 94560953008133) (lf 94560953008133)))) (node (node (node (lf 1187973) (lf 102263507599418) (lf 7969786158045244817434) (lf 1187973)) (node (lf 7046766631) (lf 783720899202629676) (lf 7046766631) (lf 7046766631)) (node (lf 12249124497688531386436) (lf 126452293927014) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 1007675) (lf 999877191997177868) (lf 1007675) (lf 1007675))) (node (node (lf 7600842271574514024582) (lf 7517011975) (lf 990888686051000356) (lf 7600842271574514024582)) (node (lf 26941189349391) (lf 918829989951537198) (lf 26941189349391) (lf 26941189349391)) (node (lf 6107586627) (lf 1130517865612050452) (lf 6107586627) (lf 6107586627)) (node (lf 3326247) (lf 120955674804236) (lf 3326247) (lf 3326247))) (node (node (lf 5972893719) (lf 98964502642716) (lf 936852081955291196) (lf 5972893719)) (node (lf 103366241058964) (lf 1035926877858742324) (lf 103366241058964) (lf 103366241058964)) (node (lf 14967029918) (lf 1022431475360464928) (lf 14967029918) (lf 14967029918)) (node (lf 3375457) (lf 999913476015652878) (lf 3375457) (lf 3375457))) (node (node (lf 87421577519247) (lf 6641611579735509680158) (lf 87421577519247) (lf 87421577519247)) (node (lf 11953832472922519257092) (lf 113258154115150) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 1859787) (lf 882808887701962812) (lf 1859787) (lf 1859787)) (node (lf 8926298140) (lf 1044957169273602068) (lf 8926298140) (lf 8926298140))))) (node (node (node (node (lf 548883) (lf 86869874556933) (lf 999889287296352278) (lf 548883)) (node (lf 10625756950164750401552) (lf 7527109338470707314718) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 118211393151171) (lf 1035945568885276758) (lf 118211393151171) (lf 118211393151171)) (node (lf 7584211023) (lf 138001863180350) (lf 7584211023) (lf 7584211023))) (node (node (lf 11476770955) (lf 112159112544332) (lf 990900780007997466) (lf 11476770955)) (node (lf 11611234467) (lf 7896125292435443646508) (lf 11611234467) (lf 11611234467)) (node (lf 44535523106831) (lf 1022431474018287628) (lf 44535523106831) (lf 44535523106831)) (node (lf 3178761) (lf 6125012663782550487052) (lf 3178761) (lf 3178761))) (node (node (lf 14027071633) (lf 8456732679) (lf 990888686185218086) (lf 14027071633)) (node (lf 1071953480082833550) (lf 95665968119854) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 120960373522580) (lf 124809334931478) (lf 120960373522580) (lf 120960373522580)) (node (lf 3391803) (lf 7305586271203111387150) (lf 3391803) (lf 3391803))) (node (node (lf 50031738707987) (lf 113256140750876) (lf 127558247841854) (lf 50031738707987)) (node (lf 103916399648923) (lf 8486466146488078221370) (lf 103916399648923) (lf 103916399648923)) (node (lf 57731273252903) (lf 124809335046180) (lf 57731273252903) (lf 57731273252903)) (node (lf 3408241) (lf 6125039689778361270292) (lf 3408241) (lf 3408241)))) (node (node (node (lf 303109) (lf 963865986695086126) (lf 120956345892886) (lf 303109)) (node (lf 55528894341157) (lf 927828393113272350) (lf 55528894341157) (lf 55528894341157)) (node (lf 7047028805) (lf 8322285658) (lf 7047028805) (lf 7047028805)) (node (lf 13577312605488510795824) (lf 124809335324742) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 95117487743115) (lf 117656804884566) (lf 7674638256163890004000) (lf 95117487743115)) (node (lf 90673421238059478307651620) (lf 94566322225196) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 8781650092566125297862) (lf 1022413881966198798) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 3293455) (lf 7674566187574735667212) (lf 3293455) (lf 3293455))) (node (node (lf 7748434236364146507923) (lf 94564040146972) (lf 846773491130138672) (lf 7748434236364146507923)) (node (lf 797232803100295312) (lf 837768495059386420) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 118211661586583) (lf 137999044558874) (lf 118211661586583) (lf 118211661586583)) (node (lf 3162439) (lf 6936696425724523053070) (lf 3162439) (lf 3162439))) (node (node (lf 33537051025429) (lf 7516930076) (lf 33537051025429) (lf 33537051025429)) (node (lf 68723570810909) (lf 102263037919290) (lf 68723570810909) (lf 68723570810909)) (node (lf 57731273498697) (lf 1022420481317765168) (lf 57731273498697) (lf 57731273498697)) (node (lf 3473789) (lf 747678906165018644) (lf 3473789) (lf 3473789)))) (node (node (node (lf 204807) (lf 98964972896308) (lf 7969714100451206758426) (lf 204807)) (node (lf 11745435815) (lf 86868935573534) (lf 11745435815) (lf 11745435815)) (node (lf 6107537483) (lf 126452159529056) (lf 6107537483) (lf 6107537483)) (node (lf 137454121795762) (lf 16846143708) (lf 137454121795762) (lf 137454121795762))) (node (node (lf 113809185431691) (lf 8456454151) (lf 990900780410650656) (lf 113809185431691)) (node (lf 103915460010125) (lf 810743596881182766) (lf 103915460010125) (lf 103915460010125)) (node (lf 101553901283135817486237712) (lf 1022401787740766228) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 3178785) (lf 7674638245168773726220) (lf 3178785) (lf 3178785))) (node (node (lf 10671562903) (lf 95665833492508) (lf 936852081955274808) (lf 10671562903)) (node (lf 33538930286613) (lf 963869284625989684) (lf 33538930286613) (lf 33538930286613)) (node (lf 14564384921) (lf 1022413883174158368) (lf 14564384921) (lf 14564384921)) (node (lf 3211609) (lf 846754799432466446) (lf 3211609) (lf 3211609))) (node (node (lf 34636831121423) (lf 8456634396) (lf 34636831121423) (lf 34636831121423)) (node (lf 1548465) (lf 112158508449868) (lf 1548465) (lf 1548465)) (node (lf 811051) (lf 16844832824) (lf 811051) (lf 811051)) (node (lf 98959536390151) (lf 999902481301864468) (lf 98959536390151) (lf 98959536390151)))) (node (node (node (lf 1253521) (lf 102263641866298) (lf 84666556547098) (lf 1253521)) (node (lf 3825606697) (lf 7527082324569524437036) (lf 3825606697) (lf 3825606697)) (node (lf 121509793849485) (lf 1022398488668962828) (lf 121509793849485) (lf 121509793849485)) (node (lf 1711436586065756220) (lf 6124985642184786214924) (lf 1711436586065756220) (lf 1711436586065756220))) (node (node (lf 3288473615) (lf 126452763590758) (lf 90164114685988) (lf 3288473615)) (node (lf 34637770711055) (lf 927837189206294574) (lf 34637770711055) (lf 34637770711055)) (node (lf 1728659) (lf 124809469132820) (lf 1728659) (lf 1728659)) (node (lf 3359023) (lf 990906276626694156) (lf 3359023) (lf 3359023))) (node (node (lf 3825475609) (lf 102260621656092) (lf 990900782289698876) (lf 3825475609)) (node (lf 11946737814) (lf 98964503232564) (lf 11946737814) (lf 11946737814)) (node (lf 193520556769360) (lf 138003474546720) (lf 193520556769360) (lf 193520556769360)) (node (lf 3490145) (lf 1044956069359321102) (lf 3490145) (lf 3490145))) (node (node (lf 720663361889681550) (lf 783713202621235230) (lf 720663361889681550) (lf 720663361889681550)) (node (lf 13490495683) (lf 113257214672974) (lf 13490495683) (lf 13490495683)) (node (lf 1663147) (lf 1022425979681292348) (lf 1663147) (lf 1663147)) (node (lf 8321728517) (lf 6936669408524805292054) (lf 8321728517) (lf 8321728517))))) (node (node (node (node (lf 1138823) (lf 810742499852582956) (lf 999895884366217238) (lf 1138823)) (node (lf 2617548835) (lf 837756398552432670) (lf 2617548835) (lf 2617548835)) (node (lf 7896134315035445444742) (lf 1035945568885309526) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 7449927727) (lf 138003205521470) (lf 7449927727) (lf 7449927727))) (node (node (lf 13624270987) (lf 113257214492679) (lf 990910675612794906) (lf 13624270987)) (node (lf 12550791339) (lf 927836088755142700) (lf 12550791339) (lf 12550791339)) (node (lf 12322920480632667160590) (lf 124809469067276) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 3293449) (lf 693631312589963276) (lf 3293449) (lf 3293449))) (node (node (lf 1543675923) (lf 837756396002066460) (lf 999902482509824038) (lf 1543675923)) (node (lf 62125695688745) (lf 1035923580129165358) (lf 62125695688745) (lf 62125695688745)) (node (lf 12618104419557713788998) (lf 1044959918186889238) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 3309885) (lf 8559964868217642598414) (lf 3309885) (lf 3309885))) (node (node (lf 102815008776339) (lf 113258019799068) (lf 999917877820325958) (lf 102815008776339)) (node (lf 1126003273486385306) (lf 102261024571450) (lf 1126003273486385306) (lf 1126003273486385306)) (node (lf 108203214782563297027211302) (lf 124805710282790) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3539313) (lf 720657308400746516) (lf 3539313) (lf 3539313)))) (node (node (node (lf 1351813) (lf 95663954444295) (lf 990900779739562006) (lf 1351813)) (node (lf 99517413499043) (lf 8486466131094915432478) (lf 99517413499043) (lf 99517413499043)) (node (lf 13490512069) (lf 8322318426) (lf 13490512069) (lf 13490512069)) (node (lf 958515) (lf 1022435876628267088) (lf 958515) (lf 958515))) (node (node (lf 774698310208405636) (lf 6443188231) (lf 972865486348288032) (lf 774698310208405636)) (node (lf 97318390292645) (lf 94566322274348) (lf 97318390292645) (lf 97318390292645)) (node (lf 8781650092566125265038) (lf 1022424877082640398) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 3277077) (lf 8560009903114404757516) (lf 3277077) (lf 3277077))) (node (node (lf 10182728842672787832836) (lf 94565516541980) (lf 999902483180912688) (lf 10182728842672787832836)) (node (lf 3959840787) (lf 918833287546896436) (lf 3959840787) (lf 3959840787)) (node (lf 972895731106496662) (lf 1130512368456482842) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 3375437) (lf 999887087736193038) (lf 3375437) (lf 3375437))) (node (node (lf 33537319477261) (lf 126450683084828) (lf 33537319477261) (lf 33537319477261)) (node (lf 12685107373) (lf 102262903799866) (lf 12685107373) (lf 12685107373)) (node (lf 62129454227529) (lf 1022425978875985968) (lf 62129454227529) (lf 62129454227529)) (node (lf 3383707) (lf 990888684977258516) (lf 3383707) (lf 3383707)))) (node (node (node (lf 335889) (lf 98964502642695) (lf 6936714446720102334490) (lf 335889)) (node (lf 127005338427555) (lf 86868935606302) (lf 127005338427555) (lf 127005338427555)) (node (lf 13893214411) (lf 8456732768) (lf 13893214411) (lf 13893214411)) (node (lf 8523800679) (lf 138004280361064) (lf 8523800679) (lf 8523800679))) (node (node (lf 96217938911371) (lf 8322285575) (lf 8560226086891635212320) (lf 96217938911371)) (node (lf 6936768500368374268044) (lf 810743598894448686) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 114912791199944) (lf 124804502323220) (lf 114912791199944) (lf 114912791199944)) (node (lf 3293473) (lf 76969975152652) (lf 3293473) (lf 3293473))) (node (node (lf 118208171532435) (lf 927840484519739420) (lf 14898675768) (lf 118208171532435)) (node (lf 93091568025196665124454420) (lf 98964368736308) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 1558312547387064346) (lf 846764697520144416) (lf 1558312547387064346) (lf 1558312547387064346)) (node (lf 3342681) (lf 936826793187852302) (lf 3342681) (lf 3342681))) (node (node (lf 34636696838159) (lf 6862963501421172195358) (lf 34636696838159) (lf 34636696838159)) (node (lf 1597507) (lf 963883576398102606) (lf 1597507) (lf 1597507)) (node (lf 1941731) (lf 124809065988152) (lf 1941731) (lf 1941731)) (node (lf 117653515763717) (lf 999906879348441108) (lf 117653515763717) (lf 117653515763717)))) (node (node (node (lf 1646745) (lf 102262098051079) (lf 7231970438291049119770) (lf 1646745)) (node (lf 11879653543) (lf 810742497369554988) (lf 11879653543) (lf 11879653543)) (node (lf 130306960662733) (lf 1022405085738827788) (lf 130306960662733) (lf 130306960662733)) (node (lf 1720444884832141422) (lf 666609714825691148) (lf 1720444884832141422) (lf 1720444884832141422))) (node (node (lf 5435957261) (lf 126452159528967) (lf 846766894060372004) (lf 5435957261)) (node (lf 91277957943850287122137102) (lf 8486466139891008454702) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 14564352197) (lf 1022401787874983958) (lf 14564352197) (lf 14564352197)) (node (lf 3244337) (lf 122060555780108) (lf 3244337) (lf 3244337))) (node (node (lf 10805780631) (lf 102262098051100) (lf 990910677894496316) (lf 10805780631)) (node (lf 171527639564328) (lf 918836585276473402) (lf 171527639564328) (lf 171527639564328)) (node (lf 827491) (lf 1044959918857977888) (lf 827491) (lf 827491)) (node (lf 3424613) (lf 999881590580625428) (lf 3424613) (lf 3424613))) (node (node (lf 999886538786652302) (lf 783713204097630238) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 1630279) (lf 1035941172315209806) (lf 1630279) (lf 1630279)) (node (lf 7584194637) (lf 972880880249536572) (lf 7584194637) (lf 7584194637)) (node (lf 8926511132) (lf 990876590483390486) (lf 8926511132) (lf 8926511132)))))) (node (node (node (node (node (lf 155655) (lf 837756396002066439) (lf 6936696430122569564182) (lf 155655)) (node (lf 53328528777241) (lf 7896017198347805163550) (lf 53328528777241) (lf 53328528777241)) (node (lf 98531217821732469624815622) (lf 117654187360342) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 8389500973) (lf 138003474776124) (lf 8389500973) (lf 8389500973))) (node (node (lf 1812045835) (lf 102263507894330) (lf 8560136011600552755226) (lf 1812045835)) (node (lf 1044931881915957412) (lf 7527109346167288709164) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 8707854109071898132676) (lf 124803965452300) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 3162371) (lf 8559955859918876213260) (lf 3162371) (lf 3162371))) (node (node (lf 10805715087) (lf 8926494832) (lf 990899681167441956) (lf 10805715087)) (node (lf 131403519221903) (lf 95665028546606) (lf 131403519221903) (lf 131403519221903)) (node (lf 14832836805) (lf 1022408384944848918) (lf 14832836805) (lf 14832836805)) (node (lf 3522869) (lf 990873291411587086) (lf 3522869) (lf 3522869))) (node (node (lf 972865490711134356) (lf 112156226453532) (lf 120959567183934) (lf 972865490711134356)) (node (lf 1531963) (lf 8486430117691059191866) (lf 1531963) (lf 1531963)) (node (lf 1859779) (lf 846766896543399972) (lf 1859779) (lf 1859779)) (node (lf 3211625) (lf 6936669407425293664276) (lf 3211625) (lf 3211625)))) (node (node (node (lf 1597579) (lf 1035922479140667399) (lf 846759197478977558) (lf 1597579)) (node (lf 8338730055520019054755) (lf 837756400565698590) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1646665) (lf 1035945570361720918) (lf 1646665) (lf 1646665)) (node (lf 16040911023) (lf 1022431477776384068) (lf 16040911023) (lf 16040911023))) (node (node (lf 24740957888523) (lf 117656670470230) (lf 6493992592248802672672) (lf 24740957888523)) (node (lf 26941055131661) (lf 8486466138791496826924) (lf 26941055131661) (lf 26941055131661)) (node (lf 122609439695047) (lf 1130485979371716622) (lf 122609439695047) (lf 122609439695047)) (node (lf 3260685) (lf 8559982881516640485388) (lf 3260685) (lf 3260685))) (node (node (lf 12013707411) (lf 86869740339228) (lf 999913477626265638) (lf 12013707411)) (node (lf 11216124826914795094032) (lf 7527109350565335220276) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 12618104419007622332438) (lf 1022408385213284378) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 3547567) (lf 693632412101591054) (lf 3547567) (lf 3547567))) (node (node (lf 102265185853578) (lf 1035945568885194780) (lf 1044956074325377112) (lf 102265185853578)) (node (lf 33539064504349) (lf 102261293056058) (lf 33539064504349) (lf 33539064504349)) (node (lf 1071984270166999238) (lf 1022425978204897318) (lf 1071984270166999238) (lf 1071984270166999238)) (node (lf 3449251) (lf 8560009907512451268628) (lf 3449251) (lf 3449251)))) (node (node (node (lf 319495) (lf 95666438127662) (lf 1044957169407819798) (lf 319495)) (node (lf 810742502000967812) (lf 86868130218014) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 14564270277) (lf 8322416730) (lf 14564270277) (lf 14564270277)) (node (lf 111830139851395718072385586) (lf 138003609157712) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 1171471) (lf 9060614234) (lf 999902482107170848) (lf 1171471)) (node (lf 103915460059277) (lf 94566456524844) (lf 103915460059277) (lf 103915460059277)) (node (lf 62127843434569) (lf 1022435872199081998) (lf 62127843434569) (lf 62127843434569)) (node (lf 3227927) (lf 7969732107153134878732) (lf 3227927) (lf 3227927))) (node (node (lf 810731505810817156) (lf 927837185984806940) (lf 990906279042613296) (lf 810731505810817156)) (node (lf 1532083) (lf 927840486801653812) (lf 1532083) (lf 1532083)) (node (lf 53332287348761) (lf 124809469181978) (lf 53332287348761) (lf 53332287348761)) (node (lf 3457359) (lf 6936768483318561112078) (lf 3457359) (lf 3457359))) (node (node (lf 10478020867438799912972) (lf 7517011996) (lf 10478020867438799912972) (lf 10478020867438799912972)) (node (lf 69823216705583) (lf 963882478765523020) (lf 69823216705583) (lf 69823216705583)) (node (lf 128108541313192) (lf 138003474677808) (lf 128108541313192) (lf 128108541313192)) (node (lf 3539327) (lf 120956211626004) (lf 3539327) (lf 3539327)))) (node (node (node (lf 1253511) (lf 963872583764852794) (lf 999890387076431898) (lf 1253511)) (node (lf 2751782949) (lf 86869741010974) (lf 2751782949) (lf 2751782949)) (node (lf 1679437) (lf 8456732772) (lf 1679437) (lf 1679437)) (node (lf 1024123) (lf 639588117061419020) (lf 1024123) (lf 1024123))) (node (node (lf 7600770206283894702214) (lf 126450683117573) (lf 1044957170078908448) (lf 7600770206283894702214)) (node (lf 8707709976289488437388) (lf 837765195719196718) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 114912656949392) (lf 1022424877485293588) (lf 114912656949392) (lf 114912656949392)) (node (lf 3162407) (lf 7969840193544191967244) (lf 3162407) (lf 3162407))) (node (node (lf 1677910037) (lf 1035926877187244060) (lf 14899970104) (lf 1677910037)) (node (lf 103366241173652) (lf 98964503003188) (lf 103366241173652) (lf 103366241173652)) (node (lf 122609976598687) (lf 1130511269347491872) (lf 122609976598687) (lf 122609976598687)) (node (lf 3490139) (lf 990900779202691086) (lf 3490139) (lf 3490139))) (node (node (lf 88521357582479) (lf 8486276979910565527582) (lf 88521357582479) (lf 88521357582479)) (node (lf 14161600707) (lf 963883578411368526) (lf 14161600707) (lf 14161600707)) (node (lf 2056431) (lf 127558583386168) (lf 2056431) (lf 2056431)) (node (lf 6442680325) (lf 999917874464882708) (lf 6442680325) (lf 6442680325))))) (node (node (node (node (lf 286731) (lf 1035914782559158279) (lf 7969714098252183502870) (lf 286731)) (node (lf 10625756950164884652056) (lf 8486313008707584557086) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 118211393167559) (lf 117656066408534) (lf 118211393167559) (lf 118211393167559)) (node (lf 1957999) (lf 1044938474623098940) (lf 1957999) (lf 1957999))) (node (node (lf 5033385995) (lf 112156629106695) (lf 122056125956122) (lf 5033385995)) (node (lf 3959808043) (lf 837764096207568940) (lf 3959808043) (lf 3959808043)) (node (lf 8707854107422429315212) (lf 124803965501452) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 3449251) (lf 990874390789013516) (lf 3449251) (lf 3449251))) (node (node (lf 11879456909) (lf 9060728944) (lf 999917875538624548) (lf 11879456909)) (node (lf 1071953480082866342) (lf 1035923578652721198) (lf 1071953480082866342) (lf 1071953480082866342)) (node (lf 120960776290500) (lf 1022425977131155478) (lf 120960776290500) (lf 120960776290500)) (node (lf 3277113) (lf 6493929531958414721038) (lf 3277113) (lf 3277113))) (node (node (lf 50029725442067) (lf 112158642372636) (lf 120960775290942) (lf 50029725442067)) (node (lf 94905178124558541550600218) (lf 963872580879171642) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 107598678076773038304280612) (lf 1022425978070679588) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3457387) (lf 990876590349172756) (lf 3457387) (lf 3457387)))) (node (node (node (lf 7158066364012550996100) (lf 94566926499884) (lf 8560136009401529499670) (lf 7158066364012550996100)) (node (lf 55528894275619) (lf 927828390697353246) (lf 55528894275619) (lf 55528894275619)) (node (lf 7047028807) (lf 6711672922) (lf 7047028807) (lf 7047028807)) (node (lf 62129454063665) (lf 138003609059396) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 81000833945388945089052676) (lf 117655261069319) (lf 990883188224344096) (lf 81000833945388945089052676)) (node (lf 59926672416781) (lf 94564443177004) (lf 59926672416781) (lf 59926672416781)) (node (lf 122609439662223) (lf 1130491476929937422) (lf 122609439662223) (lf 122609439662223)) (node (lf 3211535) (lf 6936696424625011425292) (lf 3211535) (lf 3211535))) (node (node (lf 14161207443) (lf 918828887084204060) (lf 120958090674224) (lf 14161207443)) (node (lf 11879702673) (lf 837768493180338228) (lf 11879702673) (lf 11879702673)) (node (lf 119311441649815) (lf 846761398985261082) (lf 119311441649815) (lf 119311441649815)) (node (lf 3260741) (lf 999883789201260558) (lf 3260741) (lf 3260741))) (node (node (lf 18143888236557) (lf 6443188252) (lf 18143888236557) (lf 18143888236557)) (node (lf 68723570860061) (lf 1035930175722520634) (lf 68723570860061) (lf 68723570860061)) (node (lf 1071983720075411622) (lf 1044959919260631078) (lf 1071983720075411622) (lf 1071983720075411622)) (node (lf 3391869) (lf 7231862348601457147924) (lf 3391869) (lf 3391869)))) (node (node (node (lf 1368199) (lf 963869285364187188) (lf 6936696432321592819738) (lf 1368199)) (node (lf 88859811084653856798556166) (lf 86869875048478) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 15638143177) (lf 8322318432) (lf 15638143177) (lf 15638143177)) (node (lf 1859795) (lf 124809469689944) (lf 1859795) (lf 1859795))) (node (node (lf 81605370723237347941498886) (lf 9060712538) (lf 122056528609312) (lf 81605370723237347941498886)) (node (lf 103915728511117) (lf 94566456721452) (lf 103915728511117) (lf 103915728511117)) (node (lf 62128917192777) (lf 138003608616974) (lf 62128917192777) (lf 62128917192777)) (node (lf 3162395) (lf 999890386136907788) (lf 3162395) (lf 3162395))) (node (node (lf 10256777027746147745798) (lf 95664222879772) (lf 122060556075056) (lf 10256777027746147745798)) (node (lf 12550824083) (lf 963869282746941492) (lf 12550824083) (lf 12550824083)) (node (lf 1549291054346862616) (lf 1022407286104293408) (lf 1549291054346862616) (lf 1549291054346862616)) (node (lf 3473751) (lf 846754799298215950) (lf 3473751) (lf 3473751))) (node (node (lf 34636831121435) (lf 126452159528988) (lf 34636831121435) (lf 34636831121435)) (node (lf 1432213954964701214) (lf 112158508318796) (lf 1432213954964701214) (lf 1432213954964701214)) (node (lf 909387) (lf 103360737280056) (lf 909387) (lf 909387)) (node (lf 94560953008135) (lf 7674692292762348781588) (lf 94560953008135) (lf 94560953008135)))) (node (node (node (lf 1253509) (lf 102260621656071) (lf 990888685379911706) (lf 1253509)) (node (lf 3288670245) (lf 783720899873718316) (lf 3288670245) (lf 3288670245)) (node (lf 100344827885064449117683724) (lf 8456732784) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 2056379) (lf 5682263784414951669772) (lf 2056379) (lf 2056379))) (node (node (lf 1187857) (lf 8926494820) (lf 999895885305741348) (lf 1187857)) (node (lf 34637904994343) (lf 927837187193028654) (lf 34637904994343) (lf 34637904994343)) (node (lf 6107586579) (lf 1022435872601735188) (lf 6107586579) (lf 6107586579)) (node (lf 3375405) (lf 122055186432012) (lf 3375405) (lf 3375405))) (node (node (lf 2214797333) (lf 918836583665713180) (lf 120958896029756) (lf 2214797333)) (node (lf 12013854871) (lf 1035926878798266420) (lf 12013854871) (lf 12013854871)) (node (lf 14966964382) (lf 1130517866417356832) (lf 14966964382) (lf 14966964382)) (node (lf 3408225) (lf 990910674807488526) (lf 3408225) (lf 3408225))) (node (node (lf 122606218076311) (lf 6862972508620426952734) (lf 122606218076311) (lf 122606218076311)) (node (lf 97926681079912863791333380) (lf 113257214640206) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1859755) (lf 1022424880169648188) (lf 1859755) (lf 1859755)) (node (lf 6711115783) (lf 5903651740395191353366) (lf 6711115783) (lf 6711115783))))) (node (node (node (node (lf 77978150488493595035746308) (lf 86870345105438) (lf 999890386807996438) (lf 77978150488493595035746308)) (node (lf 10805829785) (lf 7600896314765679738910) (lf 10805829785) (lf 10805829785)) (node (lf 127007486173379) (lf 117655261151318) (lf 127007486173379) (lf 127007486173379)) (node (lf 7584210991) (lf 138001997414462) (lf 7584210991) (lf 7584210991))) (node (node (lf 13624254603) (lf 112158642372615) (lf 999907979262738458) (lf 13624254603)) (node (lf 12550774955) (lf 918828889500385324) (lf 12550774955) (lf 12550774955)) (node (lf 12322920481182758551622) (lf 1022435872064864268) (lf 12322920481182758551622) (lf 12322920481182758551622)) (node (lf 3211529) (lf 6493947545257412608012) (lf 3211529) (lf 3211529))) (node (node (lf 14027202705) (lf 774706000279355420) (lf 999895885439959078) (lf 14027202705)) (node (lf 1071952929991475342) (lf 1035923578652753966) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 120960776175764) (lf 138003474464790) (lf 120960776175764) (lf 120960776175764)) (node (lf 3473723) (lf 7674521152677973508110) (lf 3473723) (lf 3473723))) (node (node (lf 50031738707979) (lf 113256409186332) (lf 7674737355146901635140) (lf 50031738707979)) (node (lf 103916399583387) (lf 963872582355566650) (lf 103916399583387) (lf 103916399583387)) (node (lf 108203214782563847118798918) (lf 124809469263908) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3457393) (lf 6493974571253223391252) (lf 3457393) (lf 3457393)))) (node (node (node (lf 565253) (lf 963865983540641799) (lf 122055857520662) (lf 565253)) (node (lf 88253503491431971867082756) (lf 963857187716382750) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 5973352521) (lf 8456503386) (lf 5973352521) (lf 5973352521)) (node (lf 974965) (lf 124809469542470) (lf 974965) (lf 974965))) (node (node (lf 112709673787531) (lf 117656200593413) (lf 990888685782564896) (lf 112709673787531)) (node (lf 90673421238059478307651596) (lf 94566456442924) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 8191291231262545068174) (lf 124804099670030) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 3178773) (lf 7969714092754625363980) (lf 3178773) (lf 3178773))) (node (node (lf 1220629) (lf 94564442800156) (lf 7231970450385677025328) (lf 1220629)) (node (lf 1466419) (lf 837768495193604148) (lf 1466419) (lf 1466419)) (node (lf 122609976533143) (lf 1022424877887946778) (lf 122609976533143) (lf 122609976533143)) (node (lf 3211591) (lf 720654009865863182) (lf 3211591) (lf 3211591))) (node (node (lf 33537051025421) (lf 8322236444) (lf 33537051025421) (lf 33537051025421)) (node (lf 68723570745373) (lf 1035930176393625658) (lf 68723570745373) (lf 68723570745373)) (node (lf 57731273498665) (lf 124806381420592) (lf 57731273498665) (lf 57731273498665)) (node (lf 3506557) (lf 792714902036152340) (lf 3506557) (lf 3506557)))) (node (node (node (lf 335879) (lf 98964972994612) (lf 990879889286758426) (lf 335879)) (node (lf 127005338443943) (lf 86869740879902) (lf 127005338443943) (lf 127005338443943)) (node (lf 6107553867) (lf 126452293746784) (lf 6107553867) (lf 6107553867)) (node (lf 8389566565) (lf 127558584336488) (lf 8389566565) (lf 8389566565))) (node (node (lf 96217938927759) (lf 9060614240) (lf 999907979665391648) (lf 96217938927759)) (node (lf 130304812884133) (lf 810743597149618222) (lf 130304812884133) (lf 130304812884133)) (node (lf 101553901350691461164236816) (lf 1022405086275698708) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 3211553) (lf 990888684440387596) (lf 3211553) (lf 3211553))) (node (node (lf 118208171548823) (lf 95665967710236) (lf 120958896013368) (lf 118208171548823)) (node (lf 31339638464533) (lf 963869284760207412) (lf 31339638464533) (lf 31339638464533)) (node (lf 1777865) (lf 1130500274231050272) (lf 1777865) (lf 1777865)) (node (lf 3227993) (lf 7674692289463813898254) (lf 3227993) (lf 3227993))) (node (node (lf 17044242358287) (lf 8456732700) (lf 17044242358287) (lf 17044242358287)) (node (lf 1548449) (lf 112158642667596) (lf 1548449) (lf 1548449)) (node (lf 614443) (lf 124807723647032) (lf 614443) (lf 614443)) (node (lf 102263507337244) (lf 8560136008302017871892) (lf 102263507337244) (lf 102263507337244)))) (node (node (node (lf 1384593) (lf 102263507681338) (lf 120956614279194) (lf 1384593)) (node (lf 7046832169) (lf 7600869300864496861228) (lf 7046832169) (lf 7046832169)) (node (lf 121510062301381) (lf 1130484879725854732) (lf 121510062301381) (lf 121510062301381)) (node (lf 1711436586065690684) (lf 6493920523659648335884) (lf 1711436586065690684) (lf 1711436586065690684))) (node (node (lf 5435957263) (lf 126451354222599) (lf 120957285367844) (lf 5435957263)) (node (lf 91276186993368266130636814) (lf 963865983809404974) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 14430134467) (lf 138003608666132) (lf 14430134467) (lf 14430134467)) (node (lf 3457327) (lf 999913475881435148) (lf 3457327) (lf 3457327))) (node (node (lf 5972959257) (lf 102261024309276) (lf 999907981544439868) (lf 5972959257)) (node (lf 1360022) (lf 7600977394952135344186) (lf 1360022) (lf 1360022)) (node (lf 193520556769312) (lf 122056528912416) (lf 193520556769312) (lf 193520556769312)) (node (lf 3514795) (lf 5903633724897170210836) (lf 3514795) (lf 3514795))) (node (node (lf 999887088878043286) (lf 783713203023888414) (lf 999887088878043286) (lf 999887088878043286)) (node (lf 13758931139) (lf 113258019979342) (lf 13758931139) (lf 13758931139)) (node (lf 9224444023323630321834) (lf 936852083230507068) (lf 9224444023323630321834) (lf 9224444023323630321834)) (node (lf 8926494748) (lf 693636810148102166) (lf 8926494748) (lf 8926494748))))) (node (node (node (node (lf 1204359) (lf 837764097616855084) (lf 846759197344727062) (lf 1204359)) (node (lf 11208532131) (lf 837756398820868126) (lf 11208532131) (lf 11208532131)) (node (lf 8486430125394151096454) (lf 117655261184086) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 8523735119) (lf 16846127166) (lf 8523735119) (lf 8523735119))) (node (node (lf 11476885643) (lf 113258624172110) (lf 999917874867535898) (lf 11476885643)) (node (lf 11745452171) (lf 927836089560449068) (lf 11745452171) (lf 11745452171)) (node (lf 122609573945543) (lf 138003608600588) (lf 122609573945543) (lf 122609573945543)) (node (lf 3326217) (lf 7674539165976971395084) (lf 3326217) (lf 3326217))) (node (node (lf 1812111379) (lf 86867861291036) (lf 120957419634726) (lf 1812111379)) (node (lf 62125695688721) (lf 1035923580263383086) (lf 62125695688721) (lf 62125695688721)) (node (lf 12617969311018801217558) (lf 1022405086678351898) (lf 12617969311018801217558) (lf 12617969311018801217558)) (node (lf 3162431) (lf 5903651735997144842254) (lf 3162431) (lf 3162431))) (node (node (lf 102815008776331) (lf 113258154016796) (lf 990910679236673616) (lf 102815008776331)) (node (lf 9224218816401005428890) (lf 1035930175722438714) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 131407277777095) (lf 846767996055027750) (lf 131407277777095) (lf 131407277777095)) (node (lf 3359091) (lf 7674566191972782178324) (lf 3359091) (lf 3359091)))) (node (node (node (lf 1613957) (lf 95666438012974) (lf 999907978994302998) (lf 1613957)) (node (lf 99517413531813) (lf 963857189192777758) (lf 99517413531813) (lf 99517413531813)) (node (lf 14027399367) (lf 8456536154) (lf 14027399367) (lf 14027399367)) (node (lf 974931) (lf 120960238510160) (lf 974931) (lf 974931))) (node (node (lf 918813498284261508) (lf 9060483162) (lf 120957016932384) (lf 918813498284261508)) (node (lf 103915728511147) (lf 94566456492076) (lf 103915728511147) (lf 103915728511147)) (node (lf 8781650092016033906830) (lf 1130511268139532302) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 3293461) (lf 6493992581253686394892) (lf 3293461) (lf 3293461))) (node (node (lf 10182836929063844724740) (lf 94566321848348) (lf 8560136023695180660784) (lf 10182836929063844724740)) (node (lf 1482931) (lf 918833288352202804) (lf 1482931) (lf 1482931)) (node (lf 999917878962077846) (lf 1022431474957811738) (lf 999917878962077846) (lf 999917878962077846)) (node (lf 3457357) (lf 999889286759481358) (lf 3457357) (lf 3457357))) (node (node (lf 33537050976269) (lf 7516979228) (lf 33537050976269) (lf 33537050976269)) (node (lf 103916399665325) (lf 102263038017594) (lf 103916399665325) (lf 103916399665325)) (node (lf 62129454227497) (lf 1130512369932877872) (lf 62129454227497) (lf 62129454227497)) (node (lf 3408255) (lf 999895884231999508) (lf 3408255) (lf 3408255)))) (node (node (node (lf 598033) (lf 98965107228724) (lf 990882088310046746) (lf 598033)) (node (lf 15503515811) (lf 86869875130398) (lf 15503515811) (lf 15503515811)) (node (lf 13758980291) (lf 126451354222692) (lf 13758980291) (lf 13758980291)) (node (lf 8523800663) (lf 5903597691702104670220) (lf 8523800663) (lf 8523800663))) (node (node (lf 113810124955787) (lf 9060712544) (lf 990910676015448096) (lf 113810124955787)) (node (lf 8707709976289488486564) (lf 7600896323561772761134) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 941365585509941392) (lf 846758100450377748) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 3178789) (lf 120955674755084) (lf 3178789) (lf 3178789))) (node (node (lf 14429642899) (lf 963869282075574300) (lf 122059078811704) (lf 14429642899)) (node (lf 103915996995733) (lf 98964502954036) (lf 103915996995733) (lf 103915996995733)) (node (lf 1558312547386998810) (lf 1022420480244023328) (lf 1558312547386998810) (lf 1558312547386998810)) (node (lf 3359067) (lf 972855590743687182) (lf 3359067) (lf 3359067))) (node (node (lf 10551681742394114621454) (lf 7895981169550786134046) (lf 10551681742394114621454) (lf 10551681742394114621454)) (node (lf 4765294659) (lf 963883576666538062) (lf 4765294659) (lf 4765294659)) (node (lf 2056429) (lf 15235514424) (lf 2056429) (lf 2056429)) (node (lf 117656670355484) (lf 990900779605344276) (lf 117656670355484) (lf 117656670355484)))) (node (node (node (lf 1646761) (lf 102263641997370) (lf 7674692296060883664922) (lf 1646761)) (node (lf 15637749927) (lf 810742497637990444) (lf 15637749927) (lf 15637749927)) (node (lf 121510062301325) (lf 1130491476795719692) (lf 121510062301325) (lf 121510062301325)) (node (lf 14093884496544902529086) (lf 7674512144379207122956) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 3288604689) (lf 126452897906790) (lf 990895283120865316) (lf 3288604689)) (node (lf 91277957943849737030778894) (lf 963865985285799982) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 14564352149) (lf 1130488178931875862) (lf 14564352149) (lf 14564352149)) (node (lf 3260721) (lf 1044956069225103372) (lf 3260721) (lf 3260721))) (node (node (lf 14563877015) (lf 102262903357468) (lf 122060556173372) (lf 14563877015)) (node (lf 171527639564312) (lf 918836586081779770) (lf 171527639564312) (lf 171527639564312)) (node (lf 843875) (lf 1130531060557086752) (lf 843875) (lf 843875)) (node (lf 3457381) (lf 5903651739295679725588) (lf 3457381) (lf 3457381))) (node (node (lf 1318945) (lf 783713204902936606) (lf 1318945) (lf 1318945)) (node (lf 47834058006599) (lf 1035941172449427534) (lf 47834058006599) (lf 47834058006599)) (node (lf 7584194605) (lf 1022435875286089788) (lf 7584194605) (lf 7584194605)) (node (lf 8455946247) (lf 999883789738131478) (lf 8455946247) (lf 8455946247)))))))
set_option maxRecDepth 524288 in
private def p32118 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1dba3a0c7bd0e8148a62bf9228a563197430c867ca55f042407352ad853a49322cbc4010b2d49463ba9250a5570d3428783f7005d48961a39224a553112404052a78daa1b3e3d486cea54b1b6c951c69b00c54a8636c870d8f4a1c3294fc75b0e231dac388452189d6148294ec15501014a6e3099268a5331a4c33e478f8c2619f22ecc78f0bb14a5e21b92128d1b1a343d75221868e48ca349c66b0f761efc349868d0f5a1d8491085cb0ced4a560c491b6a48319ac22a860524814a4e34987ad0ce54a46337829d07394a3e92b85f6a51b038c25d52698cd61dd49349250a4ef49dc3a6528b8ca61442934c75f0cfa1a4c31b9268a5131ef43af52518cd6157c2ae85cf24a11a0e3348682a50f01e403e821aa50b106c8d752838c3e1a0a940d1b90e811dd633387bb0f7e1a4c34687ad0ec24a02348c6910ee9470e33791c2a423018c9088384a503157c2ae85cb0c7619c293fc2a3033e49328dbc66f236d48f6303923ca4fb13cc27a802ea4f705841bc527982c214fa93bc7a70f81118e2328463005d49d6334865d0c3219fa2cec57f0b3949ce2c28625083616ba938c45d248549be2c2858904c546d68da867c8f171a4c3c585d8a4db17643d687bd0f1549ae3488766a4d31eb43385267868e0624932c66f0741498e30292618cd24974338925f8f5a1a4c3af87bb2389497622b861f0cd218dc31d867d09c6156a92dc7b10ec1496614b86d2a4af118422f802e89c7138c3b0525583122b22929c5b30b3148b691687c0a4a318fc33e524f8b0e1624017524d8cde0d1c1d0524b8cbe19f239fc7990e7d492631992478f5e1ec43ca5245a3661e4a921c60b23e549063df868d0ec21eec34987ad0ce218ec2ad523f8cd219fa91ec67724771eb491ac693246948e60719237853a0c4a91ac7bb0cf948ce0b08372a463485c3dd522f8ca61502916c7a70f050be614782f8a4570a2c18d82f88f1b1e342ec522988021672913c7850f321d3a912c5eb0bce0e628e0c66b051e0f1c0c891c10d09488e0c891d4a44319ac2ad863b0ce9487e2e685d70c6a0bb424c467d8cd219f2347c6690d1d48762648574a437156c238875f0f7a1cf2347c7830d1e1f0433e52198ebe485e3de87ac8def1e6437b42ff8cd20a3c1e382ff0d0a1bdc3cc87c2a42b03b4075802300ea058a909c38300c64846387869b8f221a6a907c34b0caa04bc1b9520d87c2107a182c04f0b420c14131520b807a09ec10f8244817b00e416780bca4131ae4903c7ab0dad481607c820a825304a40938654833300140038198a4070d041cc5201867e0dca8ffc03b067e0d2c0a350dd887610dc86e51fd8b0a16942fb51fb843e090a8fcc04f05260a5413151f784fa09ec16f44a7894e0f9420e51f5a3ea47dc2118421093e0f8424351f7887a10fc24351f5894e46b28f9c66f052e17da8f8c62508ba17da8f7c27704e6429a8f6c125028d47ae13a837aa3d31eac37d45318a6219528f3c43f093e13928f2c051088602028f1c2d523bd47868ef80bf0c160b7a8efc03901791b863d586e08e6b1ea439a46798cce1c4c38c86930d221eb43b3855d0abe18ec2e58678a3bb113404051db8c5212fa8ecc7bd0e25077e0ef8c4084a70d241298370a3af085c0aa81fa8a0314042ba51b98f7a1db2271c68d0f7d137626e807909c5317e20a802e959319bc14b83bd0739077e63581df14c227345648bb718be0ebc6344c5f939a46e434987ad0cd2317c63451d58cd20f1c310828f0d0647068e6838e959331ac0ef8a61139a46e434987ad159231a28dfc57d0cb6180c8e051b98f761d7c33491bf23aa19f42e791b90abe06445db51d58cbe30948e9c55109e2058429d51cb86820daa8e4c6c70f4a1ac28dfc669238a2fec2b38c250cbe13ac8df51c58cd2187c22b867d0c7e156a8dfc67d0b9e156a8dec6690792062c1d5828d071d46c60c9839297a70d1c32a4501a3661db20efcc6b03be31a42808bb7079246fc8e945018a022f4a564c6691592317e33a865718bd2b2633491b1237a2b225b6c6590c0e2db25e9c6690da60a7414b8b1b1592188434187bb0d261eb48d84b6d876619ca369c66f068e0e62280c66f2389077e6358669074647241e583c916362edc1a3829d077a19bc1d08c69139a2b241b98189040605245b687ad0f5e1edc349868d0d221b4c3b786d103be15e40e280c7098202940558bd307aa0c4c2ed85e50bd2122c32a8501091947261d18c6b239219bc6348c41176e064c8e551c998d619a48ea8bb723921a4c3d68c6916db0e8c33a86770cb2181c5b683bf159147263dd875f18d647545db86690d021a0c1a3863f0b9e188458d829d074206248e451d5874631a48e9d1cf1399474633491d0a39719a48e551d18d021a0c31b85c90ce5473e334818b2397472c34987ad0cea18dc31e8681071a47363df87158f621c528e5c6690e261eec1c686410d0147262b18c40a38f0ce41c551c587962c6c8e1c347053a0e628e0c2350b2146fe1d789cca37b0a5c33783a307320d044e683b516d946ee334875f0ec21a4c34687ad0f7e19c42e4867ca37319bc334867d068e173c310855f1636062414e83a08e931ab43d48748a36f0d1c1cd51b58bb21efc3c6c7b10f1946ce3de87baa363181c33b83b7139946be2c2862704c216ba8d6c3e5084946ae2298401092d) (ReplayFast.packedGroup 6 0x486a7cac04b265d3a6e00e92da9a070d2c9854ca7994e340a3dec6672479069e33681a68f6300e48f045978cc2165a17fc62105fd1eae02891f48f530ebc8e747a78cda46c23d2c61b23551e7e2bf931e874319bc1d0479983763a6a3cbc66d1f291e4602292e28f130d1c1b8477d8cd24ae23bdc66b256d1dde30b922a8ed7013490a459b8afe166a1c7c66d071d16362be858c827700cc09d4239806a08e211bc035046d0fbe01b83ee87db00dc1f643f1806e0fc2058c031016102b601880ac815f00c405740b3806202ca0a7c045029d0536022814c82a301140a8414b808a052a09fc033027d032e02180ca819f010c06740cd80860332068c04301a1093e023824e84a3011c128424d808e09320a0c03302810fce01b83f2827b00cc09e440580921012203c049080d100e02484028813012420446818cd21a022ccc57f0b311ce63d8877a8c8f1ef4323472f8f221cba372c7910dc91a9e3c886a68dff1e4437f46b38f221aca396c7910e71005e3d280168e4f1e9439646c78f4a1b1a35dc7a50d751c1e39387068de71c9c37947518eee1d42368c7770da117663cc85d88ebb1e643cb47038f4e1c0a399c7a70ef91c9639287328e771c943c4472b8e4a1d72391c7250e751c7e3b587228e3b1dac38e47018ed61c02375c76b0dd51a263d586888dcf1eac39546878f521a1a34fc7a90e3d1a763d486e68c8f1e7c32340638d3e018a34bc69d00c51a5634b80628d171a5403140178d16005a344c689002d1c6e38d87270f8e48fa929c6110afe494a3b0c3c903260e343228669071e175c32085d1247e1efc3d887610ac14a0e3349282871719b41c543938cda0e4a1c6c66d07190e4633683908ce3199c33846778cce19da2afc66b0abd156e335855a8abb19ac2ae45618cd615822c7c57d0b1d16462be8590a63b014498e531b80964c6a957c04b255d0c1613e8304817b043c05e520d80a2483291cc62924714cd630f924aa40719bc90144a780a2129a8fdc27b23f547b601d91ec84c7013c131442180a21082212c0510849107e028841e883b014420e442380a2108a8d6c0512359090e01e8242818700e406140bf807202fa113c589044d0fa62c383e8828f00ec0a340e9809603a2076c04b01d916be2c285ae82c701340b140eb809603aa072c04b01c9039e02580e6818300e406040c5807203122d6c5850b5916ae2c285aa8b5316142d445a78b0a169a120c03d0481092601e8248848b00f41224247807a091a1fdc03f07f50e663378398873719bc1cd439d8cde0e721cfc66f073d2db63338b6ca633199c98c4021807a0082937c04f24dd1a1e3438016a667040c909533182d6484a997c0e501364cb604e85f6a6571084994c58707ce1952744ce891eee06cc7f753278caa04d499053258bde0a8c1508655264713dc27c802ea64317bc99052eb82e600dc97553218bda028c927531f8c32166298ec3e5083d4c6e04e80e6a63319ac3368ba2a62f180c11a82b4a62b114c2618498a627197432f8c26a61b05649864b1d8c42186458e52db804e119496d4eed9dda3f640dc90cca623119406f80a2a61f06b40dc8ea28aab155429e530d8aaa14fa985d2d1005204ac1318378a6133fa40dc8efca60f42ac7d28357218100860348021048939b67978f09036639b2982c15506e51dfe38d87270efd1c4e3338712a60746cc3bc5301851e4ace1e393008f5f4acc3d753018c421eee33387baa52705c490952178cae1804339c6670ce51bc63cc86f0a38f06cc68f5049807600f48e54f97a0963e5c0d98eaa8ceb199c33a4f95851e471a754d0491d5206cc7ca47bb8ce6485c3dd516ba2d645ca3a3c7990e8d45ae2c5916a9d5f3a6c75781b3209d3a6e0d681b91d351c4e94987128eff1f1c93a47058efe1e6438252ff83721fda97ec03b007a4bee19f83688deb1ef437a52f9846a362297bc2671b5d0e8618083a0a5d3018c97480b28f071e0c3d38744a5eb154429c52f38f321dfa978c043019a0f2c06746998f4a1a6403152c7a58e018a965c063259608da67fc6570c0215f41b4836704520e8c2c7867319571df43d387b2994f33fc6678cab0a6e072c6534cff83a2073467f85371a91340e6bd8d21195e14dc0eb8d028ea71d4c361c7a90d851e863d887a10c8d4bbe24a851b11314bae975813d0eaa1ae63d586b8a3d315a471c46a38d4647a419452ed950a0ea454952eb8866153a974d2d30d2d4b9e36c8214a5cb05d490946b58e021dac35a52e3823a0532970c32707064b7e38686fca40f481c35152dd8852484a96dc421097d4b6632692d0a5af196c3d1c7a70f46191a96ac6d50d5b1ea435647578eae1e9436c52d38f561a8a968c04d009e0dd240ec3ad07522072967c1150101230e46188c101014b3607a80ff195d4b2e3708696a593153c34dc0630d361d62963c6990f4a1d2a371c7a50dc523ce47888f301011d9e08580808d0b154429d41a78cbe13ac2ae87670eee1c643e2838f0ba21a120d2c1a7004606928e0c6210cbe47022b1c38f2372158a962c2030af14b0e1f383e10a1d4b061a7834d24ad46e638d87270ed11d7e2bc91b90ebd1d363d3874ca57f1c9c38d47858f321e123ddc7bb0e2619fe334867f0c820e2a95ed1d90f594aee3198319061d4ae6275855ca56f13ac2ad52b58cda064c2af52b38f62)) (q (ReplayFast.packedGroup 6 0x46cc95854b1852e0ef436954af87820d92a56c26306e149e62b39278a95703ec19180ad25a61beaa54c44907f5529e20093350f861d1c24b54a5a556528e93594a18f6e19daa4fc6130bfa1334318549d851a0e2a4a7c9550cae253a4a8d2b112a1526e2d883190c6552661fb83e8a92f17ec33b47398e721e52572c5b10cc91e76379879c95af2b5c2fd8ae51296524c571549585ce0b8c11e8299005d524e1d7867695cb2b5c2fd861324d219c432b8ae50322253a56bc5fb292619c432b865915ad524e2fd86770bf6184c1d19493076e0d041cd93cd031249a4536549387460d042fd861312960e6c0c49268a92317ec338548f8cb20ea43395245a48a19f2a46c5fb0cb219c2901c66f2405314e0ef8c52a9171374273810b097d054e014802302a6505aa44c357046d521e1a4825f06e104b6097812d0ca95216048810523be02fca1780e52907117431493c2a90305ec8ff8654a8ff189c187547d804a041c0f3825b01c951ee0bf852f02c551e608e813e8bd3176c2f4848a892316bc2e34489892217842444475890a11d42fb5477869a0a841cf5475827651ce1bd87110d7d093e2ca824ea8e300c407e868a8b3f167c258841ea8df03e40188045023a1a5435c9468a8db178c2fa848ca8d711342735469837204f2a33c11f035a04f2391c4430b46171a25ec7230d9912de25b84bca07f0124022903e864b1a5c38083248d570fb439286aaa8cb045c273546388fe139aa30c11109c9517e2ed85e909194f0e30593c2a8bb01fc03b84e4a84b17eca12545b885e1a62a2cc33f06e148be0b0922f24f5515e31382610b5151562f085f505bd514e27e8654a89f513c0665451894203a2098c13101260e540d4544f8d761ac2a26c1310ca9512e08e813ca8930cfc32a422184420912a23c361028d51162508422a88704ec00680aca8830dbc32a543f89e214eaa1ec11f036604f2a1dc093017d50e604f81a2a86f021406680af286b4b4c3575433869600baa18c085019d50be048810501cd19fe8d991d90cfd50b63288374a85748fca14d1cd0715317e99194170a72057462f542785020912a12d2490ce14ff623193fca8471ac4363814ca55300fc9544015a546018c3648723029e00542014c77806600c463b54218122477aa0fcfb91f560aac73d541d99561632a0dc6410715506604680cc9f5f00cc01b80351f5d452e10e8250a28f42dc8a58573228d505e991853aa3eb10f48fa5415843a08daa09c2cb0485504630086071549503e01391dea81b0edca05c6070ced2f4e3378bd2a8130a5c1ce5407a46219daa02c10d0189500e08380eaa803189412f85aea7ff1ae436253fd8c4a17da9fdc09303454fe604c81a2a7ef188491f4f3783ae3cda9fac6a70d794fce14e9264a7db4a8c9f653f18c422c429f7cb63189a08d455d53ed8eb2152a9f5c65f0d010de61308378a7d304ac0b14d039a06098c01281a2a7cf18fc9f2c5cf0ab54f8e3e287b70d061a042e493e18c6e19c29ecc76924d64afc3e293d8a7bf189420d85a6a7bb08d432d858ea7b7175c1c953d987921a0c34085d10c820e4a9eac3cb27a94f5e1d48796a7ab188434153d3867e0d9a9e8c27f279f16142e353cd877a4e3a9e5c34904c54f262e68390a78f0cfc1b253c585260c4a9e1c2930bed4f060c98390a77f08d41ad4a978c0a2a5a561c6010c0e2b0a901c341264a480a9dec3950ca94eee1d789d4a6ef18949bb45d38ba6156a9dcc091005d4ede30386709637188458d41a78322069a9aec65926b94ed630383b705694ece3029348a37719648dd9250952f181c54b53b18c0231929d7c7750d0148563119214a75b0a8c1ce53ab8b6216a29d4c1930726175c95a53a7853a4dd29d2c3b52747196433a53a18396073c81946478c8e1eb29cfc6430bb14a96952820aa73b0434245539ba7362dc41d38bbca7370ed41d78b32a73301dc03d821a95032a041da83b115952a065b883b715014b7e1fb850e86534b7c1945397882e00ba9cac07509cd4e4e16b85f6a71b187c94184c3271a4c529c8c6290bed1ea61e487a8a71f0a5c1cc538d83aa15e29c5c3410ca94e261468390a70f1ebc2bb5385a58e13529c1c6010cae19c29c0c09b01d94dfe14b9374a6fb0a84151927ca6f702548ef5379847a0b7a9bbc41b09694dd61dd9202a47746ec2ad85cb0b9e48ec33853738ede1db434691b30ce2172433e5371a366156c2e7867ca6df16c41fe85a6a6db49ac2ae536ba46219ca9b4c6270b4d4d9e1108240a6cb0f8420e52e9a676130c97487b6a6c713c428740d3853e034c18953618f6e19c29afd25b0ab54d761da8672a6b70fb43928062a6b33e5425c5357853a0c5a9aac09901c94d4e3808696a6a30a741cc534fa692157a9a6c09901d94d2e0948146a6934864339534784f209ac3cf53458d121aba9a1c6c30d154d0604c92aea67f0264073533d865e0cb4040533b8c0a19c299cd2190ce91e9626187a4a66f1814971932fa43219c298fc10b01d54c2e08a821aa5d31a442ba52e389d64b6e22a855aa57309d490952b7850a171a955c4570ab548f61998331010148ae22a855ea43f1a5c38083288e8b1d143a6851ca437042407552158516176225bc5e9096d47d61f08420a3c30d3c95551cf80624ba267fc66719fd158e3368562a363188c90f51ab8cd6) (ReplayFast.packedGroup 6 0x52be19f94aeac8f10fc20f43158d5a1b0c066800d02950c3618a85eb06195916149832b29ce0b8ab21c7c70d0559061a083bb06cd58beb178486ac7f0eb44bb563da49e0f8432a834d005d58ee3da92f30b2158e6083933eac6f0434b1ac09323bd58ce2fd948eac6302e414c80a2ac5f182c8ef8488a7ff04749ff562d82ce512ab15c41d2ba21082a26c133289958a604280f1015d0b1616285f6829f1b240a75627843a0932b12c03708624a8ab11c3df08520fb2b10c4410101587e04695c8ac3b07a410d561b887e128420e5619895e07aca1755578222555ab0bc4a50216039ab0ac1c92909584e1ab8384ac2311ec1fd560f86ae567a173d2a30d92052a16ec2dd0bc60b9ab06c0492add582e1a8837aac1314640a75607897a101ab02c1852b75580e1a58654ac03078ca4254e1a9c21522affc1b32bdd57f62218420abf7043424180beabf3043405f55f78276482410555f5821a477aaf9c47b09bd57c607e846b015d57be04380aeabdb05ac13c95eb82960e0caa9c7110d954ffe0b393ff2aa557a62f084beabcf07849f455e5810a578e07880ccabc304b40b155df84164a841c155dd88821072aedc6d7042957660488105017d575e14191e4a8b70124a2d401f8036007c04040198032007404055bf83de56faa21d2d32885575602281cb25490f8e1f183fa8f431e843c0859caba701241ef935aaba318942d4546782de519aae7c1330351573604a80970bed56fe29695beab9700cc10a86d70db21ae434c80070279537613d94dcab93125406655c783ae5062ab7c0332add57160198173086e55baae1c97912ca0ea44e455c187be165420255bf82fe4fa2adec10523bd56ee01c810d010156e622584e6ab6f0fb43738736ab6b12a425885f686030c0418385f6ab6707bc9f455b18a360532ad7c11f06ae04eaad6c2ab016156ae016841704c50aee135837a85670acc2e682baab53110c2d1931c8eaf08343ab8548ab4f05fc2968162ab4b011c90855a38e220deaad0c6eb04a104be299812f02c5567e138837aab3b108c2128079004e03a2acdc4af08395666131802501c9565e257933eab2b13c42a88512a7ff4ffc09e40038e5a4a8c0018402ab27026c18080e8ab230834904813cab1f10f42579364a3bb045c8ee558d8606098c01280e8ab1700dc21992a29cdf023406547998f3239bc0d88e7aab1324a448e83c7123155aeab581bd036231eaac3cc950ae6325aac2c17506fd386670d85731c31560e04c924eab0335042b98d3ea9e75534a79557b8bde55eaabfc65106ca1994a788146aab7556c6c28dd106b23372abec0f3198955ee172956305c555e63178d6caaef193c1f58512816711ac07e80b2aaeb0d540b8813aaae7059caa9c11d02954bdeaa98e31086239226c0cd8125ee3662ab8c013046d50561ac9414aadf4a8c35e813caadb041404880e4aa6b54d4105556b9a6206bc645555f8bde19442c482e305be53d4aaf55699ba206c4695556781f2559604380acaac71624a135561820603d4662555f86ce0912aaec65106e152b619594acaab7556c670835319b1556e1aa83571b1155666fc85731bfd555e23f80be9b0309cc1368d80aaab00dc01a8d8caaa710e421a8e26a59708749655551aaa206ec0d88cd4aaa333840d68d30aa9f03e40808c94a8871ae4a21554d803a019405f554b808e010c6595549812203a2192c62f0649551eaa38dcd04d236baaa3c27704da366a295c4410a5555166bc8e450ae6393aaa1c1ad1a8d55066b281ad1a6d4bae0d6811f25d554fe720953d8c5e3712a9dc1e106e51d4e0a687530a9154e68f6806729e953960bd94e4aa6f1ab406555358daa1b0c0a555339bb6375c2358c86aa6334ac691835719a954be250841eaa5b05a40a6552b817e54a60118146aa4f193c2c285870a7a14ec24f841eaa4b036425d55238b1254861418244aa3f0644a8ec4eb0ab914ae2c285870a561082192c2f10649546e23b844507f5546613f8370aa2f05f41b955158ca24b42a7ac03b29e9544e3288372aa23366467c83571bcd543e12a828687e7018c39283f2aa1b16144b489670b662592a85c445022211ec27355098b0a01ac03485c68eff0f1c3bf8796aa0f32640dc8cf0aa0b079c1b955039b0a162c6eb55019ae632640dc81af19e2534c6a154638222518a9a9d353064553fe905830ea9fb044426f54fb9ab2353c1ab8cd6a9f338dc727851b1a3153de13e8262a9eb0494a79c093249d53c62c294ef80fa01ec2e354ed88ae157aa75c11709c91a6e34d8548a53f0e0c94f854aa9d31a5c38891eaa9cf176c2f18312a9cb048c0a354e3877646daa70c72f0eb1537e29a8654a9bb087c12054db821e477aa6cc34706e5535e1a6905d85420e627d5c181028d3b0682e8ec103663eaaa6ac60b05c9534e0c191eca73b04549ce54d1821a1232a67c10726a95336026804b03f9532e28984830a2153262788654a98f197c275923aa7674ecc97154c58c0e530e9b5867ca98313aca5e45978afe165a3e8c7d112a552fe0be8162a97b19c490c92aa8fa31f444ab54b98f6a1d7431852e7883614e23e9c69925cd1f46a5c863f0cbe25244aa8ad70f5a4a241a387d10fa619bc9929265129652ee0c4855ca973184c33e87bf0d1a2b5c4aa54b781260e728f8c58523e152d633a94b38f5a))) (q (q (ReplayFast.packedGroup 6 0x5dce39483ecaee3159c973576f8cda0a342ff85d8aedb062c52552a581fe4a92bb5c14501015da614982deaecf038c19587618c524f122b1c761239a158abb2d2bf0f8e1c6493584eb247e173c2b0576396ba06444b557618c861582bafc41b0a815d7630f8b46aeb70e9c56d5759857a0b342fb49f193e24f7c4fd5757942e4f7c51057558be60c4aba9c3b105160c6cb63575189f24daaba7c19114895d369189382ae971c4c1c55749852a5482ba3c70306b55d16b5885aeae8707c49fc574180ea0cd2b9fc41507d15a8e309861f17dd4dbe026804b03e9174e229863126de125a108c7b30f5a1e8c94485d2841f083c02d82108e9f5a8c3a7573da4624cd2b9dc44d28c9097614d825c8e371c6c1c956c38cda0a3422996c2ae731df4271c4e324955cde309924aae6b59440d45733a3f60dd2afcc0932bf15cc619c835c8e0b08d49ee870506b950ae1e38621051e50aab97c0e30c525cb6946972b8bea0c4ab94c1cd25495c9e19c8b66ae4b0a7c18b56f388ae5bcab91c0e303f55c862f582e2ae3f096c1b8571d8c321672959c3ad051a181c959571b878e4fdab8cd1c329ae098ab8bc28f072153a613a94e8acff0ea4b3f46478672191ca4756a985260cacb54558d84fa5632b43c3c52d0d5c5608380e6ae2709f419a5711a3f60d925e7cbcf17e2131462c5433869250ca1b5c03d00760daab4dc17b2d355c3e151924c8dbf038c186433d867a0cec34386df046d4f660c993d90ab95c364e0970ba70626eab3fd67f0f2d5c2622e848aadb35944b6c4e93837e3a4ab83cef9286e3dbab82c75d0ee55c0e0838f94ae0315fc30d84570bb11c1e38387b8adff0d1c926819f25a2067492756fd8a861992b7dc66124a55be6585826118895bde31285a6a32b064c0c589b88b5318bc8ca425d84ba16a21f7c58b07dd5bd60d98eb88d531c4435456f38c461762b78c5b128ad5bbe02780510b5d5bb62fa82e0add701fc13156e9843e098a106d2d504195b9e08f813aada715fcb695649898a5922b72d1fb28b14a760fc81f701ae4a72b71c24b0b315b862b085d7071d5b7e04981a8adbb18a425a56db8f3a18d2b6cd44d03515b5e39c8630adab064452756d38cc21e8ab68c5e10bea0b92b67c03d00720b72b66c18b032626dab65c45d09195b261d191c2ad8f02ac30482b6ad8b3f4c77481b921895b0e30485d8ad8306fc86256bf852e0d041df839ea043072c81056bd88ae1582b5dd077217e06bc76f56b9821e0312b5bc6170c655ad67ac90c503a240aab59d0b71f7a06b483756b180a2106401756af822258d2b56c5b318d94d662f585ef0bea4d62b55c17f02c55aa6130947ead4f013402581faad4b009c073568d869a5a3493256a38f0a1672946c62925194d7e92584eb26be1efab50c09301854de614a9378ad3f4bcc3ae858f055218ca113c33f047a089aa4dc26106e116a6313830f293616a2b4ec0d9096d5a6e0918162844f0a6c12d8226ad33180432b858ead2f182c2475695831a4942b49c28b262d4aee313945704c216c495d567d8f5a1744b3e456383261a0c34085d10b9e18fc2b15691a35e515c221841cad1f2db491893d4a84f182ca6a942705c55a36012802903454d3e22a934ea96f030c04a94b6ad170ecc145831b16da5a2698b86f38de61ee29b5d36b247d5a1ea4792bd27ad527619c83a529391e862bf87a0ab9705bcae555d582d2575294fc179253d1c8e13f8722a7fb16149fe4001808a000262fc56718bd478632991e0800710b400154e188665382ad1c2712b4556460b79590aba710a4ae956858b0a1952aafc5dd2abd51d60b89474a64b19bc992532b80a24caa8d5c45523555a0e0bc8382acd310ecb34567182d2567ab01d26f2c05054e0378152a8df05a4a3754a78c3e529ab30c1712cc14b3e02692ceab5f05c4ad7561f81ee587aad6c0fb2b59572607b95c8ab8310d4ae055b182da56c2a0ac267282953ce01c94f2ab1b0424ac6546982de51a2a1bc0f1286d093e136824ea91309c4a445631888659c2acbc4612c6155ee2ee957aaacf07c4acb5537835e559a2cfc4430b3d165e30d8596a86303c4a1854138502504a9a3c65d268d2a5e2fd8a96958717ec561479f8cba1e7a3c8c1670f210c9e07a83272a6e1be24a2c7d1128900560828014ab7b0244ade55938212564aaa4c1052a914d9621e9364a41b10f490651fb807a47eab40c62901c60c5ab25c3452c9559fe95f87b90ce959f68ec838aacf706442af5679a3720e4227cc5c90b9a50aa06ac625083616bc12c940127be0d1c33785850caa170c1b984f90a664c8c0ac8463097e035400c567785020902b3ac1110189053e2828654802b0244a17862901c9000e024851b000300540018001029d59ce022816d0d314cb608480e92b264cb2b38c5a3083d59be08584a503e24cfab36c5e1097559ae31484b8acd309e4b33c1790d311c9e01b87270d32599600583eca6ab043cb1a474982124d52269c74909a5598e2f585f5097d59861ab8140acbf4b4cb14565da40e0852b2dc11108fe50eab2cc0932876477c92181a8acaf073473756558bb617ac16f56538dfe1b6a8eec28523b95946050809f0bed593e08b82850669593608a84e6ac970d0c01744df8216137a967c17d259d5386a7083eca71719bc9c5564988a611b2923d2470c69) (ReplayFast.packedGroup 6 0xdcc0a4817f01024cf40698313005e036c0af8c03185619849148401244e149217bc3a304ca4eec6328909121a1614635865106e2092c12a827b04fa2c8c30e8c5b18de180432b92170f6a4bcc37b87850b3616d41e782f72a06141c6ef43cf98ca19446a7858b1aca142c1b494fb16e50bde0ba92130706081407980ff0e120bdc17d869f051e0f3a2cdcde71afa37342c6859b02ea03fc96e53bb87ae4eeac0cc10706254eee63285ef0ca21b4c5df98190b621c1463786010cae606c1b282290b1e1ccc3d993bb242d606e2f785dd2a460f6416f47058b6231942c48acd2fd6180c9e38b730cb6556c19c83a5026e1c12c0cc5ef0da62efc632890f0ca219941ec8c6f06e2605c56691fb2f2e0eb46c4823516e5605e0c285ef0bba0b8c8fb85572b7560569dd8c6eb027334471182f31b9960366688e2305ea36babc7c35506ae43fa901c44b09c90dae1b59202ae3b03e40b781b9041559b629e83fd111557a6278853c8ecf112c3b353e58bf64982445d2b1245a5c7243fd43705f521c6016825f083d21962ed966c90c313c45e947d98bb657a22d5c54310ea5e3c432888310e216ac43087d90ede15d4266887e8fb3496c34692db0c764cea2d5c0510096117443f85fb0fb212e426085750ee61dbc3ae925b0d1a19c431d93e50b551f6643f85fb0c1e1894445897b24d24ac43df87c50d1a1a4433b857703621f622d5c87f00a2013c02584b9098218c42d885ab301a21e2c08c453294d603e3469382af1f21e4441887500a2013c43f888b2f1e25ec33185acaf1f180495885b32f1e1f0ac06c5b312f5602e22b935eaf234a34bf69790b0130ed4bf947078e0e0d72aebc03d2bad601e0b883850e161ae43709805827e004c11c5803a9622b322a0c04d00a215029a2d34501995cfe22c8560ac430144b10523588ba0fdcb9f473da46a1cf2970c27525c160063e087030f861bc49798603051a0ce41d2865b046a4f7415a835b2f8e0d742c8843504ee4a4abffc60724d10bf61dd93d3236e1b4c092943885ef0bf42e882f6affb0eb414683c72ff718843dd57f983125ce2bfbc607076e19cabb2c24b06ed5b6e3299304a7b707347b1439389d65d949ed83930f7e174491f56bd89d65af2b63c5fd0c2e0c6cb6d96c6afdb10fc210574b86721964ba557d1875e1c5c3da97ed2fa148a63309228a4db15f4300926d242d1c4e3898390af6b0a3cbda5429822251aa3ddc7bb2fee18f4a1457f7a47e18dc3dd54a18bf65282bfac6370f1d5fce2fd8672afe30eb4303828d0e321edc0c897ef8ce618f41c8538983224e22bf6c63d0ce55fae141824285430d341509264afd30d1c1dd8364a453186c91457e78cba530abf2c65f29855f8e302935caea3024c017567d861e4cf40ac83768f075c743c1849c89f313e4ba8967d0ce55f860fb809903f55f7e01e803b06d1549626d9524afbb0cfc91957db808e4b2a9e0c19327825f66322855cafaf02ec24557d58886107abe9c5db09695f460c58390af9f0eec0d257cd8bea121abe5c289249958e60f196389ee34384a018f70af930f1c4ff57c7857203ec15a57c584e25a62be1d7c30af203fc07c82b6af87040c07e82b6a6e34a249b84415882a12d2be0d19303aa3dcabdfc5f92f195ef6a2b8b0093e327c44f957bb8c4219f2bdcc19124a15ede9188682af6b0f141c757b3878e1a0abd8c41b2ebe4ddca00815f08c5506e34186810ba2506ab96c28f2de557de3e193d4a2d745ac87e474f8e9e149a9f1c6130d054ebe2d98596a72f05bcafb532f8c4a097c25d84b501be4e5a93dc3c705f12bd630a861715e92eee25a8b9f888210824bdc97b173d2ee61f5850e976f181431f8637265e4b6a5c3d24127c61a04935863f25b528862a8856a92f72e1c510897b031a2ee43ba8bbb24a249ac3db927b0c6e2eda9b0c77524a24ebc341926b0c6e17249b041ab825602640d5523b8c264d7a8d5c609015646aa5c3cbb9170e2eea5cac4c90bf615d43d78670970f2e7c5c38b9509d62ebc32b865f24752ede3c78bb6a87f115c30f935e970f2ee45c38bbb287e1eb494491b3238a2e7aa1fd27b24ba2e7a93dc6710bf62eda5c3cb870d0b05842b392330ca61a12917c1610ace038c0fd972d245e0954a1f81850102110422584b6a45f159c917927b2d02105414f9432ae5b038c314811502265cb2bd7c4f10d0900a6012802903515eb625a84b901c615b2965c26725955eae04280caaf530b3c9aa57a785925372bd2c18123d95ae606180c52d425ae4a02802300ea051cb5957a380ea051aba3cb6d076608d4ba387b2a7230a749c857a189d64aaabcfd69919564e0abcec19129d95e6e9048140af330474ab745638792158abcbc6512e210fbe21a83eead8306e4b60568d85425a32b41c2792d05054e0338152ae3b1974b8e56ff8bde5bfa9eec60327b958f6028963cab4b00d4ad2576986565da2bcac45508e14c2698490e28bab1d8c3b487a3257e17541c85793874a2b3abc8c0e323b55e3e3ae978d8c2a1324318578b851e0e2abc4ccab0ce15e1e1f083faa7b71c5492d93daaf0b1aecb16578381b20462bc0c4c90c695dfe26685fd0c695df63098630aef717f454c577989922f52bbbc4c10ae9594eb29820a8ea705b43a944cb8996125abb5c50f0a220fe4bb553dba7b61582bbac21f2a41)) (q (ReplayFast.packedGroup 6 0x569e21395a7085e60be2cd8e24aac7194416483672ac560b604894dab057024405e58298cb61964562565381fe594c19158278bca17bc1898d9cb04703cc07f8cb4b03f17942f7804b009e0c5ac0bc5510cc9386670c8d62adab00ec2c485870132049401753b18bf64ec28cad1952daa24a2befc6d5041553de32885892fbe0d941b3941329ed5e5ebc98b75166e0ebc4b65793af260ed41d38bc0af27275c1d48980a5db4bb45e0979316e95dde6838d1d0b2a343a032d4f500ca58d2aacd55912815ab66bc8cf5193a51bc68c563b98a216cc62d551b8b0e546ab12c6010cae58ec9c155a7886a10ec714557f833a067c927555faab22b3c4a083af15255566aac8bc1076e2602aacc3ad0756275aa56c01923bd34ae69593bb837206bc66a53338b124eea976d2ed07660eb459b5229a9960fea8e3cc7d1aaa0aac6a74e2385e2354a70dc27f04c51cce9ee87330f662db26e9cd4f1ab20d4c6af4d2ba38e335a67fcd891b6a0aac6454cef84e209d46c14ce59b16374c1ab8ce497a347ec1b8459b8b0a161c297842085ef55646af42058b0a0bdc102859b12035ab4633459b9202166c1a8865106e60dc490594e52a2124062cd865106e20d44a8997d529e25454327827f0cc64aa4c0e459b8ca224045e88cef050a0f541b8859b2f2d33bea8997d529e21614a8a82050bca17b42f786510bba0dc413f926f0cc6171c954831313ae31742268bf907b655141e081f32b7a29ac245820317b235b46b2846b18f92fe6999821a97a308145ba49019202081417b85e50bde2dd41e08acf07aa373418d8b25061e0c4c8fd95bd1b320aac6504901840a19442c2858916ea0d945e8823f295a08142f786d317823844a8a955f12012f463288905af2e0dc2480ce230712352a390d3dd157d1ace1ab94748b3b19842cc454f83e6569a102c2f70b0a153c48085b12a261674102866311c6315c30886b329ca048c1a88bd11c5237742fd980f0c6618c413a810306fa1c3cb12938302ea1ed46b892f307ae5a64114957e8d6737742d8865119fe33bca918b6706ae364a102c9010cc60bdc2ce89012a265f54a7885b12a2a153c2fd85851bba1acc10d8d7102ea1c844e887ff0ff624a43088205301e18c431984cf25711c8610d8d710cae17ec2c28203270629943da861125e61d74a12858d04ea2412359c6510b0a07241b8815b1c3609fc93785c705d201cc22683d1249e38f4390808301ba134435980cb198d24162c2821b1ae2081c101820907062064532870f0c225894318459d9202544cbea94f10a9e0bdc2fd858518c2272cc11861118a219dc3da87b70f0a1a442ce8a5f0436080c3318d709203153c17b85fb0ca216143329817303e2fe44808c613046314430886770f6a1edc3c2869106e616742a8969a92032fe417b9817303e19942a785850b6616f42df8901120a315c9c187b70d2214246ef857702ea08249094bf98ca20dcc17b9817303e153c2fd85851a563184c118c510c2219dc3da87b70f0a1a442ce982714bd16762c28c6111e254542f285ed0ca248cc1b8815b1846092c9278661245216745fc83fd01be5ddc25c4d2b85ee605cc0f95150a9e16142d985bd0b7e24044828c5712064e0c3db8691304e29940ad924f0aee081c104921319ba06b40dc8d2b0126321ac13c2030aed607e2c289d10b66272ac0bc6650ca2605c4e5981f19fe25b4a889825a4160dc2c0bc6652a2a1944c0b8d7d06e660942c48587035a06e46a58ca1012604ac01c802eb04b33e4c0fc5091cad605e33295150bde19441eb83d90da638441b883b7075e605c549454f8a9e150c5e85789af1216325ffc3c104852f46a8a86510cca53c4bea95192551153e2a1866517a2195cc0f95150ca25f7c2a18ae505ee17ec2f285ef0b0a53c4bea951319fe048cc07924f0ce21ed4979858f0b1a08a421993c707aa0f5c1b8827f24de171c18980e1089a0374b4d85190a9e184430a8bfe8a9f08a42a186310c66040c137929f1ab215cc2a74bd1b03e150c57282f70bf617b432885dd0b0a162463089cb0c22608c3328c510cee1ed43db875d0da218c426084cd0ae62f4424580a5038e04dc1b3836907825faac11c5ef07460ebc3698bb4b043150c3278512b03f150c3279513303b5394289580fb01e1e52c0dc1050101605619c83a906b554f6a9e8e569b3b09fc937454f9b0a37746ac8ddb006a05dc21b854f0eb24a8c02480470f9637646ce827f23c95f562c2958380f201dc2e355798b0a161cbea553f8cae5092a81c65106060dc2a7bc12326410b262c482c927770a0412153338bca17bca8981e706254be6a9f8e56a5bb35f4abc8d54a44f193c635c4470a211c16006946885ef17bc9dd82f70da62efc382922718ca2424486858518d660546e88d5f1b6a384413c817501fe16d49095227a44e17bc17b86d3177e31943288589065a0cac1218acd06ca2dcc1d292f8a44f16143288589180753dc1b8490fa4de0dc2382c5ef05ee1b4c5df93bb0ca21c141b883db04fe166e195926e85ef161417b93bb121224342f285ef0ca20dcc1b8827f0cc60f542e3926f18b6109c22683132a8a07cc534859b1ae235546ac8d6d02f2187613a93328b37080c4ea42f78cca155c17b43cf8256560a17bc90f1216161463585e50bde19442c485870a860bdcaae824b24de) (q (ReplayFast.packedGroup 6 0x2146b192f103ba508a000cd6d1ae210dc69b8cd702e6363407b800d0c9e16149068d69092a2fec009812b0a7a340428d8bdf17c235946be85b7000135963278587089248a25fdc585001a48346b48d711a6e335c2c38c7d037e357c6b98d6507f6119c63e8d6d086e335c0b980f700662fec66b80330b0a4adc2e3827f0506354c6a794fb238e5f6a5fdc0851ada125421b80f7008635f45fd92dd0592353c139947100c61ab439595c90a96072428c856a97f716145fa8bfb0b6e4e126b2c3f90ac934de006850d1a6e35946b94d8d9ada35c406385e50bda013402888631a0212e49778d689acb06048f681e505fa069269bc50d1ca534360c081e52615339e28d8271000132f60f0821a992350d40564a6dacbe1b5a431c64f009a014429e47e780964ee2193c2f3064d1b96091924e801b1b941028e2d0ca20034bea94f10fce3594b0e83728fcf16143318e291bae05e47098e27086e04042b987e90fce1f4c4de9347245a4ac2372c6e5001b19940068ce70a1238aa2a7c1230a9d1b96a7897d52a1238b40068ce70bca17b432785850cc638a46eb81791c26389c21b88631b724adc22183d91aca1b9425c856f0ad214f41ea81ef29ee5392372ce2702021b940068ce72daa324469b9213036209c46f782c91b19218e7138a6d1c5a16142c382750206218c65e8c91242601240228e25306a3432648c00d19ce00ec01895551922548c0488143249d218e713810304ea003467385e50bda16240638043242600c4aaa8c912fd6575ca9194f51c4a12e4b5f8d37092a06444314e1382f253c4bea95091c5a0034673803b0b0a11348f391dd307613942e38e251b7212941418049085a32f4aaa80f5242529b60068ce70bca17bc2ee8e2b0aca1424714926f282a3594a2185731c4e11fc64881bd035e37bc69b85b5197a0f543328db91c260c4cc1e82f31b1a0b841558a6ca88716146178c31186a195c30093830f6a4bcc2c685b3186550560068ce71c56159471685ed0bba06049ce961d2a2549be4db89b10c02195c2c289b327061ed4979858d0b6626d26d2c47f2ce92fe6327850e8b6b012cb6a43d384525892192c5850b0e5fb2010c1070435003671685b5001a2fe4aa08da519223594715965b07a636e407f8dd7064a05c49378e292b7e343408e8021027d49be09b982097f30f4c3288bf91cdf4e64718c95306e12fe67098da519220c941e98db91bae05c432881c906e20dcc8f58bf903ce1c2469b8cbd0d5a03d41798e6e9b4b16d400683d3036634dc0dc8d652aba2fe632889532a764e624a9c5e50bde49bcc0c86512a2e2fe21e9c5b5001a254c64881b9037e35941e98dee92a70f642da800d1aca55040dd97a91bdd1b96023804328b516d66eb813704ea09c46dc95631b1900360069512864b375c2c4835106ae0d546c68def05aa091a010c11d008a389c6eb8171006616142c386b70d7a1b0c951842708563894b048420801b375c0b885b50e1e0034b098d8c802716242c380392ea100360108e270dca00cca218dd702e2004c65e80430d2a4b4c2da86bd009a04dc2f285ef0b12161c01e95631b720c941a8813b0236003408f802f1a6e024c64880ad054a5fac8fd8e311b4a0c4431782f112a50c9609b95631b72010c6eb8171006616249059523048e369471882a50649004e0108e270dca16d435e9443009a375c0b880330b1250546dc80131b1a00f41e78d37023e04ec1a883552416548c1238def1b4a38c415282d53066324496986fe802716d435e94151b72008471386e5288601346eb817100660d5cad7813b1a6e001c00983cf0d2a00e43708c91055608daa0acdd7026e558c6c695af1a6e07b4a8187488dcb040c08098311b7116d60108e270dca16d408180f7282a36e4a2dccbd1b4a1f5613e830324dd16d601980211c4e510c6eb81712546011c6d280071bae16d49058d8d06ae1f52a21c427086e10acc178e288b6b0d44a3a40218b6a34dc08f8dd700420d44c1d9474804316d469b811f1bae05c4010813b0d7e1c44c1d837a8dff021c07d80ac804316d469b8dd7307605c409b80330c9e194432485850b12161c1ab83551b1a37bc01e9563048a548c010824724160b546dc807f1c620a946d28c9101f6011cab286a50d32516cad38e252a5e4c9a2dacdd70dfe35942da835507ae37ba2dac1370ca260e464885b51b1a0da4a218def2af60ac44955443826e19442da836930721bfc6b283d31b1a32442f785dd1b720b84155892a8b6b1bfc6b29839192260fc6eb983b02e200cc2c285893082548c123920b1c620a946d29443008e1a544b385b512c9610637f8d650ca254ec32881372f9e0d9ac1fc0fb07b236e2c1cc1370c9e60fa37fc6ff01e660e2c1dc58504ca09e4718844d0b8d1bfe6eb81710dfe60eac1fd65b0a291bfe6eb86d90db61bfcc1f8d8d30860d44c2058439bae04dcab18db904ea05c401985850b12161ca9182472416091471882a51b4a01fca2d83231c4a0bc420f84a1197961066eb8137307e3634ab18db904ea1b64386817106f560fe36c870d2c1f05c4b07583d8b125fac1e09522b077082c70981d5307338b4b378cbcb06f09dca2d582dace61ac2a0ace270b12040c07b80fd1b7232f4648982b282660b46f78d8d054a5052c1ac4af0a6e1092c19c04704da1a52c18c3d91ac9) (ReplayFast.packedGroup 6 0xbc44a347db818e17942f68585118a0b3c25c87db1c75231606385e50bda231425c8e3b0b0a1f6a462c03f0bca17b432786510c9216142c38051241a10f48fa84bb07f6159c295853729961b1e6dc9326859f17942f68585241a12ec8fa85670b0e10f41fd85dd0a1a534467442318002031c00685e50bda16141fe823112a60b3c36384b91c921f6e4cc88c5132d1b1e3638587088a0fec23394370392370a363cbdf022a010c0638ca1085e0f6464280f504ee1b1c3ed817d19791f6e5ef8c790fb631d40b397988fb72f7c63c844507fa17942f6850b192e549c28d89911a1a12fa363c0f517be00fc63d87db18f2075cae386b10d761b1c67047db84ee03d42178043018e0134990811b024631d4ab78171190d0b3e1fe84490fb603c407a82cf17be16dc64247db8b0e11241fd846707fa1f6c35286b12c520b3ca8d811517be16dc6428c5f01a232560e48ce898bf0ba41788d9d19050b3e2c3844907f6031c2f285ed059d1f6e2c3844907f6119c1fe8043018e17942f68c5f039250dc6cd82cf8972325424180670fb656ec142827f059e37041788da899c358b40908c752b6234c262fc3fd018e317c6708db7010a0b3c6e1d51b022a33a26dbc0c707fa338462f858708920fec2338043019e1abc96980af059e366e5ef86bb089216142e382650506321c64080352cc231ac63a8d318a16325a674c06704350b3e2c3844907f617942f685ef0972325424187db00ce251c16795ba99c311242db4c5f889216dc62f82e91b3a366c1798da298bf0bc417a8c5e98d710b4b334c5f8892161495b8db692a716142c38d6d088a2f7c1fd8c7d08ce00c404280f1015e1a9435086ad019e0ba44a98d9d1aa60bc495b8d5492a7010c6be842f07a635c42858cd71ab205c413c869887a7010cb348d5884630ff400080c70bca17b426084b9046200346b98507132e19942d88e29133908c62f683fd0bca031c26084b901ee0004006823107a6394c4a985691ca5254e327851912a607240f281e90a7a142c9a3495380ce2fea1e9c48313062654266899a8463003400085ed07fa179406384c1097208c41e985071bae193c29c8e2729f226421e9c5851332265c2f685dd0b0e12341fd8449118a395a118c5ed07fa179406384c1097200343ed803f0bba4c844a98231091a230a118c00d07fa17b42f280c7098212e43ed803f2642254c32786510c924c9c1e98931023603dc02185070462325c727817d0b1207a4b0e93990226090c6e182ab1b2508c611881e90add08c649889970b1233d4ae282650462090c6cb495387fa193c28581230a7a26442868e4b0a363452463c3ad0ce50f4e2f685e50972265c4ce86570c0216144cc83d3074619cc3da92f30b1a23162d9899a87a726744cb85ef0bba0f4c17248c38c9e161c63583fa8b5714b42b542cf84fe0c42000c00d000216ac68f88c31ae62f7c6b680f70086161c283850d090635c46b28cd707f643740b98d7d006606d403c8d5f018a0a9416a82cf1aaa47bc96e921e918731f4695883b8a1a35ca2d5c001001a33a42d5850d10760f5c46181b50366322a461cc75036e338241dcc7b001a16ac2868cd5037e0f5c69845ab818e00fc2c285ab241a230c0358449088e489c990811b024601fc1ec89532a8e20ec6a148c38b5617b42ee858707f6123443cc11509c920ee0218e351932392c68a803101e210b40eb816d268656c2033c03f0c9e161c03e807b00ce01d40c2922907f516ae06385e50bda161c0a984b9088a04541fd85ab030a4bc22d5cd43018e17b42f281530972111408a84bf2c3a086c2d582050bde194493285670392124c01f808d107602041328e351932392c68a803101e2578c216982c907720ec0c8886b110621e432b94c69077607ca84804f00d2161441d45ab8bde1944932864f007e19242c2850b264e01a40279509303e16ac6a181911077231c41d88c3118a16ccc0641538bde17b4051803f0c9e194432485dd0b0a16242c38051087a47d499083fb091a136c24f81530436057462f850b264d054e0c2815299d3031c00685e50bda16142c3810d17be33a4906843d23ea12ec1fd85670a56120c978821a99d30004716800d1c4a17b45ef85e5018e12e4674810d0b0e4bbc2858447030a0fecb0e821b1bea072407b85690a324d1e6a18cf11a2a50648e48790a5df4bbc0f49512a5e300fc327807b00ce48a6bb59228a5df0434327851124df060410d52298c9e0fe42888181003e051a716c00d1ca63896241856499d32f7c6748d3f07ae37e40da8ceb0a1a39026facbdf09063902674c5850926483424a8d3b19d2143471a4ce999d206d41eb8df497bf161c2229610800300045ef8e249c570f1c1024bdf9ca6031c00685e50bda1614a8d84bb241a2f7c5f1ce45092a38da5efc00d0a0e1614906864f0a72389ca7c8bdf17c238ac2d98be29c570034283864f0b0a483429c8bdf17ca38a632b86012f11389e0be95e69c4b00046bc4013809a04ac0094d37aa3635ca000cd37001a193c000951b0a2235cc0f28e13822a37be0c2821a800300046ebc1e51b7306946c6c5ef0ca20f5c1cc4bfb821a086a2dbc585256d000600680010a0e35ca000cd6d01ee34dc66b80c7001a17942f6864f0b0a161c6b881730002124c25c843d23ea0fec28c8537299634041028c7d023a))))) (q (q (q (ReplayFast.packedGroup 6 0x390400984391b8a54f468a827709ae01149634ca5801a33a42838e569947198c67447f180ce000408080ff1b8116ae0068ce90b0a15448fa437b99d200342c287f10b560dec69d47f1998214ac666437b8b0a16acb378e36859f352c668966f1cb5019e0068ce9088e1774283850b118617b4033848d0b6e00040ff803f0b0a0b3c02585ab0faa558c6c0837b2cde0f3c72d8e37085e5ab21bdc00d19d2111c2ee85070a16230c2f68067091a16dc16787d52ac636042c285ab00020dec0b781171a1a13942528e5b1a8e327471b80f9085e1fc2167c00106f6019c0068ce90a0e142c4618467194a14ac65182cf18e632a43f7c0f928ce4fd467042cf801a177467485070a16230c2f68067091a343422385b700021fbc1bd816f022e119c01f80f3059e01340bf93210102046c132813d2ade1af43539629194210bc6494ca586f617740068ce90a0e142c46185ed00ce123408b8d0d08ce111c2f28ccd193a58a427286a5097e1aec2cd962d1a31328e1bd800d19d2111c03385b7000214acadf82cf18e633446608ca5085e51bc13c8cb6859f0dec0068ce9088e1774283850b118617b4033848d022e34342338ca319a60b3ca1b4cd3a7fe31e2651c00103a20754685437b8bba003467485070a16230c2f68067091a045c6868467088e000463a8cf509ca124c2528ca3286e07440e68cd32b7e3352033c00d19d2141c2858cf100ce5ea40068ce90a0e00041bd8d4f1992350c72994670a561adc71a86ad18bd353e000800d17be0dec0a9816f00ce5ea42c4941319d2141c2238d91198a34fc0218e450a5616dc71a8e4904e610bc66c437b800205bc03397a9021e00345ef8d0d19d2141c223850b007e193c328804b01221f54927811b026a05fc2cd808110c638d4132828506f655bc215842f1c910dee000816f1a1a0034025803f0122493c08d813d0d7e1c442c4941317be04041bd8d9106ae376a69bc00d19d2141c7204067800234c40b7800d19d2142c2c4941300ce3434283955b02821af435f871106f634dc6ca8ddf1ca609c42958e35009210ac9514d37800234c40b7858928260034674850b2ab634340a086bf0e222f7c6ed959f1b210dee0068bdf00020174080837b1bb534c60068ce90a16141c6784d0d801a33a4283850b0002541c64a97a919e200346748507000206ec7024c95801a33a4283850b192a0002674d55d001a199422493d08e0b1c140574ce1835e57ba66cc1ad197b047cab747f1823e58323f7c58500861fbc3f88cd10b661fca007c00f049932566a181ad19e131ae6a181b11c091b9602686e498bf0734b0f499781fe03e464248c58a361a6a431c049008e369a363c1751bb908360e6820d2cad054e080957c80cf00cc01a8cd880030034363800102a6019a41dcd1d085e343a033c067020e086c0f3951282a7054c431800c8003054c000800d10c633221e9c1210ea5054e0068153089216dc2f285ef0ca20dd61898d9d06e1054e00684490b6e161c1fd86c7007e17942f685ef0bba012c083815306ea0f4c2838185091a4aa42b5809104fe0c3c07243d3801a1b1c0a98375089216dc2d8864f0b12359446297eb132e4e640f381eb0a760f4c41d4997801a11249e7483ba9f2327441d8dc90556365a462c44906ea35942db85ef0bba0f5c1714375820e012c22485b70b0e0fec2f685ef0bba060428692a9091a56f414183d705bd054e3638107001a112432786510b0a546c2d584e50b8e129413f86630a7214440a9837490772a947148aaa8d8f003446284490b6e34dc0068001195a20ec46284490b0a171c6ac8d6d19ae05c42c3844907f6012c01f85ed0bba162413f82831aa6353ca7d86c71ae2141c2468091005e046c09f95a30d7d1b1e0238d550206335c0198543086e359436392ca92a71f54a1648c59ae6218e28386648fb70d8ca9146c78b120a94bf591c68ad716242c3804b012215aa2d5c4a1241915ae017864f0ca2079c0f1813487a7041c327858523ea14ec0f3823182fa086a0a9c1e72d350006006800102a608c42c2800d092648342f6864f0bba161c1e98be30ad6142c0c0850d0b560fec246810d2c3a14f42b445ab8ad6142c22486648ad71614249920d17c6193c2d585ef0ca2161c363928707f6532c2b583d70fb60e640d247db8b0a124c906864f0a7a218c063803f02be4c82363c6510b0a124c9068be303ca193c0f480c7007e192436392d1264d1b1e2d58d650cc916ae2c28493241a2f8ca8981e90b550f4e0068445022a0b3e24984e484631614249920d0b0e35a424a8d6d1af21114a8d8bdf07f631f423396290d4a1aec118850b1ae231f407880310086031c1e98d7d0b6e609c6aa8d5304d231ac6ac42318c9e335c288962d1a0256fc68f943d02e235620a9c001001a08c40a98d69059e161c21e83fb0b0a47d490680c70bca17b425d85371a021b1c2418d728d8f119c2f685dd18fa1234b14850d0d4a5e1466b42cf9ad21614906849f1af1054e0068587059e1114a8d811517be0fec233815319263254a1b4153888a161490691f517be0454a8d80c719d2054c0f085512a4d0b3e063800d007e17942f6864f0ca219242c287db118a014490691f5059e12ec2b3852b0a6e359436348c58bda179406384b9001a1f6c22485850b8e031c2f285ef050a09fc6de8da70622) (ReplayFast.packedGroup 6 0x405402085a5265a4804ad5902506e60d4c3e49432846f011c80b80431e360c0c13e8109066a08dc812442b887e0b4625084e0846f0b4c74882d1205a010c78d82a5000a014c02b82370dc61a9405681bd07b2404a201c2bd059a0f3a11bc047202e40fc0048d1b1a320a9420183cf057e0af411b4403854a0b441668237a05a40541a98236879f0c0cada958d0b4a4cb21e6c2f106450e8603b807b2a52477a167c1cb02d254d2164c4ff0ca90aee1ab8fd682a7054c000424f83222caa0cbd561196a03dc6e0415387d6065a09dc0390b12161c3f3405f894a517202ec00107d62fe202dd5770001003602f80ef000203e4079800d00b6553c63980bd0faa3284641821519260f7c2ca805d18f204ec63d81210396054c20384bd2a59054e10a8c930a36327464b84a5240504eeb378c9c80cf581c3c8405d81f2016c006954f017a32840798c730faa320c10a8c930b2a019c02583cf00b9019e0008585007a019c474405d80b603e400680f318e61f54641954f017a328410a8c930b2a17bc328858518f60174645839f12f60e2464740678b16320202ec05d00761b9402d80f9001a03cc63987d51906553c05e8ca1042a324c2ca8001059232042c58c7b0bde19442c28c8f24ca073c4bd8a5b01ba38ac58b405d81f2016c63d800d01e631ccaa7805d0592016c07c800d01e631cc3ea8c8319020004aa780bd1942162c10a8c930b2a161464781cf14b607cc64e405d98f631d40d687d5190602f465085ef0ca2322c1cf805d191e16141c481cf12f624742ca80df06f6324a02ec7d5190602f4650804b0b0a323c1c481cf0fae25ec48e924f0b2a05741928c9280b70034080805b0b1200e4a09805d02a660ac6c8804b01221f546fc924f1b52046c09d86e500ce33ac35f83590e220aec6ed413b80ba00344a9815280cf37e401c80130dca55446758359027501761679513089600040798067049e33041ef800d017a33442c494131962162c01c805f01de01340bf808104fa32cc2ca805d0e620fc202ec21d00ba5682167c00d017a1992127c0f300ce0dec24f8ccc842b12841bd406780ce596c00083eb009653d40cbc64f0a29019e02580390122493c00687d5017a1624a09805301de19440338215255e03a417483a1059e0dec0ad811b0002161467e8d051a0e343cbbb821d07be093c4bd81970dd10dee2c285872c8d0b3e006809101de085407482e900ce012c01c924f02361f5405e85892826016c02e8d1d1b5e352c6cc86e519f206b4167813b0d6e1a74b134215809600e4048924f0236003405e85892826124c25284a104290b3e2c494132a21065e00080370b0a08742c58689032e30e210ac651001a1f540298001006e17bc2c28dab1b2e351c71b8e5b043a0f7c2c585952b8230e439b868924ca065c5d740bd889a16da033c0670392072ca1784a51a8d019e0068091009600e492787d501de019c0748493094a12846d5811b00b6052c006805f0d921cb471b814900020f7c20195c129f2396c22585b680cf162400694130122012c01c924f0faa017417480bd0d96019c3758d272c4e348a05ec11b00b6052a033c00d05d2024405e87d50b12504c02e86cb0e3e1bac10a80671b16589c6d142159b42589c6c4406787120f32006c0ff0202608c4cb8dc10122555c6e24001801a00040338215132e2f7c3f8421580020034674850b0a0e0854a838d3102de019c2c4837b0856099466982cf0d4a1aec0a08351048a198ca88437b842a34c40068ce90a0e142c461846700020dec3f78c9d0a56324a1bdc001001a33a42858507042a541c26b86c50bba230c2f6848d1a62119c2c2837b088e0474b1681d10d7a54b435385192c5247d46494447801a33a422385ab1c6e166c68c45ab8a56343cadf8d3a885700040068ce90a16141c10a950709ae230c698816f0066119c02483fd0d2a10bc21587ef059e1a9435d962d0cc6352c72d95bf10750b3e000800d19d2141c28588c308ce34c42ee85ed091a10ac3f795072c52198c167442b8cc6328210ac00d19d234c40008bdf042a004c2d594670d7a325426b86af0a0e111c2cd8e35009205fc026816f006600fc720842b18be4a8c6648265303508560068bdf000234c40b7803300ce33a428382150d7a39046e28d15008a394c2958e3508564a8c13a8dde842b08540008d3102de00cc033800d19d2141c7208dc51a2a011408e962d1ca604fc101852b06a238d4215870525461b24ab947058b12099413782451b29135e0068ce91a62000435c94670a0e142c46184670e0a58b426b85ab002634522d5c00d19d2141c6a144d799d231ec63c95bf193908560008d3102de00cc033800d19d2141c28588c308ce135c5ef89972a0e328c2d582150dae1b643828c85306e324a10ac001001a33a4285850709ae2f7ca838067132e34c40b78214994700040068ce90a16141c26b8bdf2a0e019c4cb8d3102de328caed8001001a33a428585072a0e019c4cb8d3102de230c23386b90e0a0504643835106ae548c6404ca380020034674850b0a0e135c5ef950700ce265c698816f1186119c65095db0e0b4b4c35c870489af328c65280671952135c669c27904ee36c2654c4391a6d135e26b87f11a62572c00044d799461fc42ee800d19d2141c28588c30bda12340008d3102de00cc0338467192a)) (q (ReplayFast.packedGroup 6 0x46cc2d59737251200ec01f97b92b2a219a3efd737007600fcaca87de8e5b1f543d691b30b561cb43c747e78faa1eb48d985ab2e6e1f5c2fd86130fce2284934834703124bf4932884d052e5a2c41147e7807e00ecaca47d78faa1eb48d992890b5623043f697372d2a5ee4453880d244221da3eac5ab0bf652449c186770cb20e8c42987ed2092524c43b47cbafea5242396c01b007600fc32f9595106916ae97e85ab10aa20a447586010e591f2614797fa8e030eb43dd45ab8b56195c47545ab803600ec01f883f0e02565431087ad0b5622b23c1c3c727ad1cb600d883f296221ec38fc28f078e1c161d4974a8e03006c41f803d25662db443d97e910a91bf601d803d0776472a37dc78f0dc748c4a4846dd8bc6122a234c4690bb11b268ec91b30792506a26bc16106ed0b5e459888124422042020cb6d195646fa00dc01b007600fcaca80411166197c36487c30eba1b7446d86e3105a0a4c48386130bf20b5c2d885b309ad0b5e01c803d0c6218cc266831905ae224a371c7c325e64bf442b93dd0b62515c47d85b3120d1b7602088ee8d93006c36e867c80831bec47585fb007e00ecaca86c90dc64bf402086768df71b2401f803b2b2a4bf430086e3242e01061d191c30082207440f46e380361ed43d6875d23664ac437186fb0c265cdc411829325751beeb5488288dc71bec00d46c9807e00ecaca801b0dc61b2495886fb91525cdc47a46c9a5fa1efc3468b6d10a6181c97e8657242e5b2436446e38c0e4bf400d94570b621b8c3e187bf0d1a2db442a88530c26195cb4f92168dc71b8c39988552e6e2132371c8eb2e6e229a36ec613120d1b2e32b933a8d932db433983ad10951ade30986af88aa4d7a2d5d1b32495166e9588c528b2b0d1ca4d44e18c7e1e3a26bd45711f502c630f94c2803723c446989130c024bf442d865b003600fc01d9595117202c4bcf94c1046a227cbb3882e890b15f496b401b807e00ecaca856d11c2205c037806d0ffa086c101803f0076565400d806f02c600f4900930710b511e627594a4888f3e8475b81b320a910ae95a85d72781104e302934e8807075c80943e58ca614521e7c6530a250c268288f3720110bfe7d196f520ad0b5e30582e0816316c4a2b80b085a30a941e142a99cf63e6c0d78f86846f05d47e241a1810a03c464897aa81b7038c3148313061a17d413097908163242c2d9890280830cacb674009808e010c81f90171e36010400480b11d22036c0d091fb0e4640548238223203a0aac4158825046e162c82184792075088e08497128343010c78d903f0342410c085842a8343036c0588e91008e405c81f91fb0e464054823823711da22442c582232f0e40ea06dc0b11d2201040239017207e182c391904701b610fc1119043046e224206dc0410c16010c78d903f2f0e40ec168903f008e405c0208723208e182c0588e91046e030623588908163002402080431e36011c80b903f2a92128482180b10c160b6480a8723208e08dc06d88ec8163010cade8f1a8013010c78d80091d220414058400980120a940218f1b008e405c181901d05560c22058c009054a010ca108f1a8013068402080431e360024748810501220b6c17f80c0801306840218f1b008e405c181901d05d20104004800500a6015402b83230dfa1bec38686e325a602c41548f7d204a47aca448351202a0b5ca6e42a9a07e088c23380431e360aa4168d04302160b42154c46b208a143481d4223887e10f4821846b20750686023901704aa09840218f1b06064074174800500ae40b4b8c82a90446404c1e78e91295606fc0db8f7d1ffe049404c81e303410f3e023901700863c6c181901d0552576417fc047202e098402080490c1620c444588268447011c80b80431e360c0c80e82a904460bfa154c047202e0a941548309a3f6405217fc0431e36011c80b8303203a0ba4002805300aa015c68d8d1906461c0436e94ab0416585474842238082010c78d81bd1d22411424295d881b7162c81d843d2f0d01060218f1b008e405c81f8d1b1a32010403c822306120c2c06d84030bed088e111903700863c6c020810b208601dc03c8047202e40fc68d8d192b6a21c413185a323fa411c04e83e5046e2104076841d121a0f1c910887c8447010c78d80410212407481b810b208604147488077008e405c81f8d190bd617d411182630b46411c11b8841121a0f1c900887d23e620aca6e82ab202901060218f1b008e405c81f8d1b079e104c250904309ae168c20d9047046e010442088af0cbe0bfca6c887c808340fc0218f1b1a36011c80b83cf0826135c68c84b11f2a56d411184e1082e111c04d80410f960204a199304846f08dc317901c89c3011c80b825909af40fc0239017079e346c0218f1b08263464ada82230942410c024826304fa09fc80e90470c5e23dc445890c888f01fc2088262882703a40138025013602748fe96eb083d0f3e0218f1b008e405c81f8d1b1a320c24181830b2b6a40742fb95a9208e0f3c81f83e508a2227420184132d2246b2209c043008e012420988f7121a186c3c14403ab52515c98e43cf80863c6c81f862f20860afe21f84a109c908de0218f1b008e405c81f8d1b1a32042413e8303066a08dc1e791f9008e405c13e80431e36042418183351a32346c81f8237079e0afc816809b0806) (ReplayFast.packedGroup 6 0x5f845d744658c4a5bbc939841b27be097c13f876711e211949bb84bf089a042c98680808ecf4f7c939827f04be106c31296ef18be14e4baf815f02fe118c3b384be99a705848d782610c4e0de420c8baf01ba5c92668c5752e0a18c2664d2e3032259e265ec219042e020265ad1f5097132ce18d96b69963117c1f44cab91960fa2654cbd311ee1b4a652c5fb280e5cda47cc65911f1320e3008c82994700c401a8ec51d8e146c7454ca1869e118a237c031006e114c2fe84c508dd32562cb922d2669324e32c93b29923092c3c4482d875e20b247cc03500660ea4b9848e791ce23e2647c6450721239e01a80372c4a239a641c6570b21219e0ec816b1152554c8f5474585e6219a372c6610802186c22b84eb0e8a125a00dc01b0dc91d9e00d87669903006cabf456b803615aa63cc01b2c4131ce00d967c98bf006cbd84c3980364cba5fcc01b2ed52f7e00d9744975f006ca194af580365bfa4cbc01b2d61254e00d929c9227006c96740d580360352485c01b2c95241e00d963c9207006c8ee48fb8036525247bc01b26f923d600d93fc91e7006ca0b48f180364c8a477c01b267923b600d932491d7006c99048e9803648f2470c01b2581236e00d91e088c7006c23148d38036495a465c01b24f9231e00d924e918b006c8f2402f803600ba040c01b0101230e33781a4918305b446246a98d520e1245cc01b245d22ce99c855c915b5edcbf948a982d6052a453ce27114313c4a40433d806a0cf2411c607104501ce07c8072879b03d41e642cf82420b3a1b5c34106d5227e333926c8727197c1c948958cd65cb2449c6592e8d212e2f9884a912319bc9c84887889a4f3a440c607118d21ee0be961c90ef1964c04487188ba549240fc11f103d1fc608587f080e3119403842238606088a436c2672c4d219e079965689db13b4b9f44f789ee48d242dc61315e9215e07897aa80130114004485583c6533a196c32d04aa0c3219ec3390679214e2fc969e909b09bcad242118cd60842425c5e326b1211e08696588997185426548438cb259fa420c66b2de5000e0b68002907f00dcae947278bfa592201fc3632f4d004623587270d4a02bc0028011007d20ee1659354906b0edc1d9896c905f1a3438a8339291e17341c5482d83165ed2415d1ff059120a627885510a21209e2ed85e10971209675c90d908d64342411c28d075a5fba40fc1b52ae9207600d920f251d205e19f94c88dff0ab40db86fe841b03cc106481187be10a41f8480d88d656b23fec03101fa1a5a3fbc03101e21a2a3f8c4a101cd1fb627892f48fbf14e429e81610add1f5e1bb93cb06e51f56071862926ad1ee622594648f2f03e4670472d806600c473845d38c2a1d743a384c50ba51bf604c8e9a86430bcc178911e856b3d2c7a182ef1ec10ace2ff828b06360ad2054c0a906420aca301c3a5051a0ce411a865b0c061ed43d987ad25e61bc438191d9237e0ad4be382b9302a0d741c8843504ea06cc0b88cbc8deb009c01581a88de7042ca28446982da05ac8b143358c160a6405c82e080db06bc036414d82da0532039c1af2cba54da038c29f01c2028a037c719257e49ac3dc85610b9619da036c03101f2575201fc03708d610c49ad401ba5fa006a01ec5db0bd60b9201dc5f5091500e618d9692803700ec00d88470072221c14789130dfa0ea419c890b0bf61ff437a948e807300ec48580390076006c4238319063600f441740398076244c00d88470dfa01bc036807100e600e444a87d5105e0ecc1458b6d2d1223ca01cc03b12161bf437994b10076242c48985fb0cce006c42386170dfa01b401c803f00e20cd441783b305162db46d991371da611a43da46f38076244c00d8847077a20bc37987fc807b00e401e872c8dfb00ec42d46f58f5a47641c8819111a516ae0dc81ad1d2d0b5e32d93be85770aec8ad83591f9500ee97e85ab10ae1bf400d806d007200f4038803b066a0b5c3ef806d003601c401d83350dea16ac48394b111021e5c3e3d2bf0f8e4f8a37ac5ab0fad0b5e1d182d680771bf437a803b007a3ea43f690eb0fdf0d5487447ed807200f475f803b1f5216ac1eb92ff214d1bf62d589070fbe00ec01f8319063620b4b6783a3077a1bf237ac01b00da00e401e80710dea0c6419a83d505af5b4416b47d7878e52c444042d78b56241c3ef8621007200fc46d88ef05ae17e43c9863509821334449860b09151bd62d589070fbe00ec01f86f5063620b4b6783c107460ef442b86fd91021f9c32f959511651bd63eb86fc85af16ac48387df0c4246cc37a973727aa22cc40882d702c20f1cbb282f88faf16ac48387df0c4200ec01f959511665cdc3e1875d11de1f5c3fb88cb03665ce237ec5ab120e1f7c01d8039007a1bf43f683d506da215c1ac83571db51fb62d580390fda0c6c41696cf077a0f044408857078e0d5c76e47ed8b5600e4768835725fa215a37ec5ab120e1f7c2d5803b00721fb473d87ef11021bf442b83531cf11fbe01c803b078e39f23f6c5ab007600e41ea8e771cfa0c6c1e3882d077a22023f3c33928551f7e00d85ab10851f5e2fc803b007e18cc2c58fba85770d4c15d47d5807200f414b83bd29a91bce5b686f32ea51f261e387c88e5b0ef416e45ab8fae195c3ea87ad236616ac2fd872d0fbe1f9c3f6886d075e4c023f6c7d50f5a))) (q (q (ReplayFast.packedGroup 6 0x358c1ec85570cc639740c28dcb0c5e0f5c96c93991c1a38846e585f30bce177cadd8081193e0b8c08382ad199e0c4c1798a709ac719347cd92d1030a358a7cdcde50cc6397413c81c902fa391c3268f871c4e079c6a48ccf1c4202341b8827d1b9618bc19345539bca198caf68e5c82fb05f41eb8e0c82fb3e1c0be81e1118505f60be83d91b9637946a48cf7089f0d5413a881f02e251ca1dccc9f1b9637946a48cf71c420ab41aa8171077105f67c383d9074605f42278bfb074619341b885f30bbe0b8c326971129c9113e227817d0c961504326821929ca02041b28283302d113e22785530cc9113e325844f088614e27c3c64d06e53df62f885df0aca141c9ce417d8c9605f40c2853a8cf7021c1ef867a8d4b17742f6848a815f03f434586990d5a1a94af284c3015d3dde75d9059036e431a7b0c3610ca93d2e7a5912f04de43da7a5c27104ea43b2136cf4b04da09dc134911a84db3d2c889826d22653d2e135827904ea44627a1d0af04d642fa79bc35506b243d2789c20b25aa032a76ec17f18f112f60f785388813146cad884bd08111c7613896710e121c2c36186e12ae2052a35fcb2b16ae0f1c56943b9836a5b9c1c486bf0e3a0ee2757d3ad005d23b61a388ec994344c48b0862f22d11e6615481bd0f3122469a8889129ae3282738c1b5036e39c2154ceaf05513b467fb905103a23c9a765cecb03b6073c0ec8f0c9d970c240e681cb1e25100e763840303963c6a763d05908063cf2008c43100211e2e147878a9d8b0fdc01746238c0e0a2c33384570c463b142ec87650f6a4aac31d93b69d8b190c31c94bc9d8707b4477830c9d7f1614a244eb791a6490a380c28d0e01180e3da92f30c064f7274ec6072ff915360b6851b0a990f4e21b83d29d2f194c2874e9182e605dc0bc8f989d17179c2f884b89cb717b42f284b89c9f008c0ad80e49c97026404f83129c8b05c41ab980491432284b4d4e4182221114af9475782ee1d5a1f1c21f060a013c22491fb2eb2234c1f146478cce191a201c1cd080538b603d97409c5718a4bd64e2583220e448dc877c9bf33e2482881b91d3937d68668fd9035a42326eec17102ea3dda6ebc1911445370e8ca8a269b7b41e47c8835720c136e614584cd2d8d33264ea8c49199230aa6dbc1f503ee038c2b44daf899a46aa6d5c1b3035e3e726d4c1090101369e6d1891f2e9e28726d1cda312ee06345ce4da38316064c4d74da184e20d5cc034d9d8c265d726cdce851dc20d5c7654d959dfa42840d98fe89b1b0a346644d8b8a7a159cabc4d8188ba189425c4d7d809a013c1bb4d65809e09fc0404d63843202026a9cac50f7e4ac26a7c73f24b61a444594d47837e06f47d24989899a130c4cd44c5937e262426289949a773bac7ea81b9218d34de1588d318b1624e2693c037006a00c47614a6d94da5c721b5c1912e71007e0c8836a8033006400f81a89a471cbc3874ceb9ffe07447974c8f95a20f2c5014ac7878a2b72562c71524b60644b3d855d0bae323a546c5cb0c76156a53fc71924d64b6a4f2c3a70fcd24e65628ac713ca2a3453f8938956343f48a983571f9929fe6758ab093cb2794c148a7f28b247ecbf449e5958e2b1469187ad23662792691c939158a1e248fd97e9274a29fa68ed45923f64bea68cc3c903264d8268ad45923f64f1a687c3c7108534362eb855a916711542fe84cd1166157a1a1c34304850e3e14783c7071d33ae1d78ac1af7249ac3db8cea954b15e43d7867694df195428783eb0001279653789e524422a94a638ab094df4f549588a6f0b2a2b02685c5b327b90d3e1a7819d07351d7e22a84cd031a080c3af855e9a0f3f541ab910087eb0fd42ab85128f17185c3c5478d8bfe19ac1458617063618d43ca925b2ec21e32682c07d272933f614183688c0b1814a5192e299e310cc1f84cd1af2217d4231825b2d011b8e3719736983b4dc43d64b1d8672121218bc261062d2c6e24f856895fb18643098b1a954f0aaca9b46b3823e1aca52dc5a304fe042418188c502aa56624f3c03101f64a8a473c1072acd22ce2bc81af2f2920be1d4882e8d5718542648cd08cf757c423586aa8153197c32e8afd0cba19ec91080a91492062432e863f06d6294a33dc0a90cbe197431f867b0312302c1b58c148cf7197c32e8afc86d74db438c42d78c6e18fc45940a98cbe1974320863715fa0b5c0548c1c85af0624a58867b0cbe19749108c0b154e5ffc61340a9868e4b445318a3d01522c741dd836a8153203ca5889e711ce0ecc5b687b50f664bcc37887031246296c11a91bf27ba0b5c054835d086a16fc9494afda9624ab4a718b1d14b6307457e922114c6279cb4589fa95fb2bf4553968b184d2c7658e8a0e99d719dc33a85c90c6e4a62341c7190d021a0c93593e6963b48845a848ff84f25f122d7c1e92d350c5e31285af082e038c18b829f05362ebc017815b06f11e9e322838c8e331f149f187b70e321e9c94186810d0618dc2e486210ce22c84600928518511e9e3e293ea8e331f149f587c50d061f143db85c90e324f8434047198f8a49d461386810f8a49d458e88ff0c3e2ff445c8a630ba21c6432087a719d621844e782031b1a358a675d3e31779307653092211849296e60e922114b533a60bc921099c3036410c81fa99ab09ecb744c5fa60a475c06f8bae8ecf) (ReplayFast.packedGroup 6 0xd0e1a1824895732c3418d8ab89f172b249bd839c996b1174a2f8cb509113ca609281a89d6b2eac1d38b64847732ac11d8f289d3f3ef48724e6397fa115c6214d1b9a36398a695cd2b035e06b473c4e7f9cfe3e2c74f90529cff3ad474f81af1cfd3ad675a8f9e957324e42d98ab88fdf4e2c0d242d98fde0b627dbc60b23e60692586cb0f0b662c321a6c19f069a00ba7bfc0b91efe3ea630582c70bed3e5e50889db075a280a2d5c5ab1f2d1fbe3f78fb706a63ea2711ce231959346e07f8d1aa237012ca4280911efd42b630590ad0a0e122a88cc1b3036a3ba27aec60b05c53ca6305829505c13c5e78b8ff91e5207748444f17a2323d7478b511983b6075c81851159e8e41a40eb90189fd740a47ab81d720fd3e0e7f59119218939c6161936685ff39c417f4f5d83b23d72190c5c501010ad619082b51f064502874d36f11d1434618183769d5f051c9a5802323be3aba864d38b21a13f8e7f181b91de942ce2458564a01b432480681d920a5412e85981d9209540f6016962a80770c4ca73803a9fd73fac77481af21053fae0d8911a9f7b3fac0dc8efe9f273ef485b4ea7833e232a743c3d727a539de022903c98f731ec7538f928b573a1c2d581af1ced3a9e0dc8ea69d3f06b40dc8e9ea14f429c7834fbd9dae06e47de4ec58bba17b42434eaf8bba17b4247434386860d9a655c8d31d8a32aa470d4d7069e3aba36ec39b11c21b741ce434386860db280ac26328b1402e86c9179037a3bd27c1c2f522293dfe328864f202939ce0da90569217242c1b347ef85b20d643f74d63808a358a58bc049008a402a2dcc5bd0b722c5a136ce7304da43a413991329e3f3bd40d08f6a9d273c7c86c4e71a61e3e3c0d78e828f3317ec23c42a98f320aa47388e931efd3a1e2d58f829a573a640dc8f8498f706b40d78e86921f19444874c759a5631f49dd8c75035a31ea1afc2c906be434288dc1bd1d45446675c81b720ad444e4b189c1075225da87dd011219a076482b432186420ad2295c52b1cb543d622e96969de306e477850f1817202ecb1750ed82ea48422a7d5bf0a9e23aa169c5dd0bde0b92160c2c105a617da85ac5dd0bde0b8a094c1830252511c164505bac5e02fa7d3c5db2e4126267d389891f453e9eb6281bd03763a0a4c4d6c11d71260eb5989830c5e436485a90989307439485181ad1fd5131626289890992260a75ecfa71d7a06cc82d50eb8882108a161c2c3272543760d6903e9d6b06cc75a50d183064d2a85ac1ad1fc542be04995cea15b182c24650a7837239aa40ec349103931862be857f18c141261868313009e17d414d829f1955411ea8780809bcf0dcc5d783f707c90b66875912d06ae3ee2162c2d9058936662f096ec9a9727741d489e8995732ac0174cf9886a10bc8cb42ed9b3233e46a586b31bcd0a9e15382ed034140fe78a920928cd40ee47483daa03717ec2ff977a9fef17eca5c8fd69fe325ec5cc96fb17653f5e32c97f29e8305d4aef4ed18092011c0218f409b9b09141108ff69b0737346c14d638092358a755ceab039e072c80d4eaba0d6074c7f84e7384da3f5a6e6c0ff1d55360e755810301f63ad269bc033006a00c47394c8580020b746428db51b9a34dc6c143099da20c22812c5e32f99407604680cca02f09d413490aca02b04d44634fef83b2413a78fd0b70c5e4392765c225005d0c261848ecb1e3e07747f750098396074c8474f1d9e2e18bc78e426d84ee09bc13a826d21f53f5e1368fd69fef162432a4fd9824257b2136d20b04d93f5e138827921e13ce6138835702813cce13a835502810fce01a858b086a0fca3fbc7f70d5a50c276ac0451da93c36027827d01013c2e785906b03ba3fc2785c1db03ae406a25ec4bd0a793b560218f0c846f3a4411b46bd9ff6074c84546a78d7a1a9caff4da9809636a2768cecb1da207540e98f0a9d573aac07c81011da93aae75580fd216939a623191da9cc7398c79980f11d55397e7348f3901fa03dc72f4f399d6a03c479c4e6981f204040798e689f9705bcbcd820a9f8b0a041b44e6381f203cc7314997932e0fa27ddd2170cae50726eec16b1bb93e6e31396ee9ef7014421e80809e2b05bc1054f13a34615cc8d34f03855624e26b1c0431e2934c61558d309a3703d407d8e5e99b30f9c28a48c1808a2302066c0cd0d5a5f7a433c16902ee3dea1c2c037070a1c2c38786e72cca4a8a2a9c2ef05e63c0a1f6c2f31e250f7608884e687730484433414182e251cc0a0417d82fa35ec1dc85f10bbe391c2b98e511caa15942838e2f0916391c2188467020219bc1ee86631cba379413c83ed1a9204acb6f43ed82de519c66c86bd00161cbc1f643dd9a36047433783dd1a9206940e485531a350f7668d81ad03964ffa1dcce4719ee15cc72885091ca905f6723817d1ac60ee432585f10bce0f643328443089212d48f4850f0aca39446e58de51c5e119c081827502f220fa1dccd631c8e192c1ec83d71ca2372c6f28e0d086e040c13a81791caa15947cd8e3907ba085c0c088c329960ee27cdc467009220fc717850d090633dc64f81bf055a473a1eece471ac6394472a817d07b215942338de502f2372c13a8103086e17c42f38fbb04363e6c25d8ccf083a4d9402183dd1c5e00dc9ad4fbb8be2179c2ef8107273a12ec9b24f9b8c9a54126b1ce470aae)) (q (ReplayFast.packedGroup 6 0x5354198850517f20912433c12510cd3bd61ed8d0526c139ae09280930352219c09296a128764dfcbd148db8cca1c8c1bb48678ada06a4a6b937b11b632ac1fb83991636409234cc69922fe4d5c9b391928d3315b42b481c903e2124c96b846721e2262490497070ae61a647b594371de91a662b681c91312119c2b48493241239ac433820b0db25c1c58d84db09b20f6c6b181871206020477f8265050210ec69b8698a1e315a496b845d0ada07c49bb83db26aa043cbb390f10662061c7bd8d810fad4ddeb5784d926ed4b5e2b484930ada07c40e4937d13124e4418a92d6a7230f6c0c39360a6fb5a84a1d807926ed3dae7b585731e754deea6b834f005d4dde1ed818711d14d9e7f490e3208a074c9ff534389b20f6c47793429e27232c96f43e384e23d0c78983e3215141063148312862b11a472f820b0daa1ab49b3857320820c547b553679df257947b74e6b81f203cc7355361920619929adc97f12d60e9449f535992fa274c1d6893ca6af438c0dd8fe8a69f17ec2ff893ea68f275c41a8940a687593c332533d874e2e2a39cd5c30bf218cc39c95c30b1a196c32b896aa6775e4c59b83af16e943969cd896913a60ea44be408b84c20dda044c08b01121762789cf1321c94ce618a86d4a5fb4bf40de90dea65f56241e483cb12894cb6bc9896ca64f111421f83e894e70edc5394959875a0ecc4ac50cda31e462c2b990cca64b4c9451283cb15d14c961e497c88ac32554bad8ae889c7184c2718560a6472f449e35321a022435428d90de963b19b458e531d8c265ce298dd58328d54c3e19f9733278d408e30094c288d3408c2349010a61b45f4862857322f14bfe97f90e2a60307bc90052ffa34215cc8d2501d82ee15cc84c901d1ed54bf677c96a121394bd692e94c6a5e3195ca614d8f9fb645741ab910487e700041f9883f1b1d32062f7865119024992977d08f1fb606cc77752dd866a32aa941d3092c6a469a853cec70bd25b62831cd451f6b35d40d78c9a9e4f3b3428491a29e4302e46554f05a14e3cea766d2dd1f4a3aec0d990589ccf452489382ef231927f64fe83c9250539867828e6705de0bcc7304e679d9a399a782c55303663c1417782f31e413c1679382f120c5154e2a98fb505e23c1296ed2dd1f2206bc74252dd837206b475252d98216139211dd59704754b56303828d0e2543ee96a90faa5af3e8c9ff9010a5ab4b540e981cb21194b567fe81cf20690fb61f690e2a3d709943eb516984ee09d48b443ed9a3647ac1f6914e9c77000421a84291c75210e1e28842a59f2ef45b887e716414b2e62c8abb17523a7458852c7a57e590a960c04b00a212da95ac25f005d27f651183c713f91d9e3b383728f5f080c3d78576951b19dc54686748f5f1ebc9d2525fa4ba497c33a52b3a366471294ec77f16254a6e13a92e4a51f17349ae528387962b9a93ecbbd078e2c82180d31b060142b622e90aca4ef17c4b6c446188c203a2183c307243549d62fd87c8a49317ec92494969eeb17ec94d4eff9eea50dc77f52478bf6491ca4b4f0f8c2618445324f0b9e163c3a936c25906ed3b1e2ef85f1091533ae23196dc8807100c6758ec6a4af35ec6a481cd199d493eade963503f933ee67d8d7a8eff31745d58b650efe3152922d7cf23d9490e252922ea47b04ac9fd48ad975e0dca1a6d09b039e4632008c0fd002108de30988ac833b06741a6416f82de08da201c1890805452e33597009f7718047dd454d885a15321fac4f307e932ce2ff8cb29e9317ecbc643cd84d20f32133c267229506ae0f681aa82cf059ca3c452b8a5648b267cc43919f12fee0c08bfa90cf05bc43349078cde241a791cfb305563a12787cf491e1e07647914cfb9c42073c6a44cf399e633ec6ba438d87920e328f5d7c121c532660d78c988f8f57348f5438d8f8e0e3291ac1fb2d4e04ac0174f678092010c7b34e77809239da918c5e70be212fa35ac44b10f10c8e17980d181ea034435a8322a45f042c901522d8bda179425d52298cde4ef2913c2f3085e1fda1f6d1671dfa464c7b98175010a0fb290fc2751e813b361788ecca4133ceca1b8eb88d4f03f435351eb9f52477a6ccd1eb1b325f4a8fecabf06362c528f9c6292e5659aa8f7d6d70b1d3f7e028802f11960f8428a4ef19de23f7a8f1c2d523c601dc12151eb9b320b842f584b49777161c2c285ed0bca2eea2d4d18d0b52450a8f2ce5323463954a4250a3a14642628f0c5db0bc60c3a8eed0e7217218bc86d51cf975e0dc28e5d1cb020203fc8a451cba172040c86d51c782de04f267dc1ad1a8933b666d8ced0c5e33ea8dfc9c10bf63ef28d6d17f214206c48714e73a35a39cc7d181b11f1d39ce8d681bb1ce546b67e990c5035a420a8d5d13d230618bc8bd502382ea05a481151a7a1423fa40d690e2a3473bf485081af21c5399607980f91cc9149632f867d24ee14928cbce070362351281ed4dd207a091a851d06f0c5e428a8a0cd7d11d132d66c08cb4a26f0a041a14fb19fa63f1c1a98fb0a1d343a41ed4fe397a623dc9264d6f8cbe1f9a112c04f044a32aa657cf931d3e18bc7f18e9298ff32bca1b8c7e9aaf35bc6ab862f1afd44ce01992929d970144ae884171d9544be08a95b8a23f491431a50538bf217fc49c4fbd938625344e089770e3e258a7cfd1ff06e52c361a794e3028d) (q (ReplayFast.packedGroup 6 0x12e44838ecb0dba159466c411f8ad2198c1ec821907ae07940f581e9039233e47b58557030a07fc47280811ed214242b28507023e0ff47b7920106ee0dcc93684ab049609ec19b82bb104e222c41281c6904f58ec62b41c7911630c460a8e2512f5047e22e8265104e12e46c0848b0bd6029490083771cca12ac94e91f7158619dc3db86d1023e071c8a9916b1b4243f267cc569030a0f6410c81eb23e60cb463c42bb8576421a08fcfaf1ac6071c0e2811f057633e47cb95ed252640a407b8f109f2f3d3c89691550c5e0c9a15dd15b227e40bc88182bb07713dbe83d9153204e3f648b94f6ba4022c3a7b4d1812106455c7ec902a9db73b6c7e081b320e53d8632b8c2e91cb22fc46f88a511ae23947afc6932e6d3d0e2fd94069e5730dc0c88bac9e53182c1e14f1b8a5615a266ccb9f23ea336235ed26507850f8e1f186bd219d3c666be88ac9e27293450d83a914111a9600083eb0d493c0e15180a29dff41fc8b681d920513bd685a8f6105b939ee01980311cf529be328864f14dd32c66be8373115a194c65848f591ea4032259c4b320aa432c0ec900e9cd739ac77a903303ae3d7a77ac1d903b63c62351c6a319ce076478d4ed5852653fa75ac275295539ce8b590fd1e063b8a156c0fb04ea0ab20cdc005000e066a735cf2b211607747fd46ffa1c2073c8c846a383b6339a193c08d03b60c9a156c2ad0d461bfa732d20b06ed0e961d28f969cbf0244ab6825b005d352e02480431ed10f8e35e83e299cf3d8c84781d7206d2fe6a3b839d054632aa224c4491ac92c6e1bb8d650cc929f6013961a84d30bbc134935294db29b40e793da94db423c0ea8f2e8d7b1af48048ffe91eb23d40e781cb206123d684481d31ff11af60e781cb206d1a667509081055a41b2259d3a10d790e966a583a5076628921f4c05d007b32a401e420f91964b7c01740af896629f434c403d815e45fc01e820f015e2c3c39c83e927a6051411e94af129a1994a2c90e9047e170c13143e9a35a247c6d190a0841f02bc8bf83e9015e00f41a881a50392438c47a820f0db21c34ac2916691eb438c9ab81bd024a5b7c77e43e9815e00f4587917e87a7024c79442bd8322420a106d6a30cf902be01e80af041a46dc15e95bd1f06270c4bb856d0ad207cc07188f514d90af639c90c522fa05dc8418f59039a03cc10986d50d5a2fe4a0c420d815e00f4564820d0ada15a40e481f3095e12949008b0f210645f4815917507a645e2106c0af007a15b41f4820d0ad2056c0aa93c721d20f6c15e86650c961124287420da9ca2c3c7398fd3210645f48628f5922de270c4bb8173078e08321f4c56d03ea02be1f480af007a15b40f794d90e7207bc58d8bf9892615a253ec4b3076a0edc53e47398e722a2e5fc83b7075e2a2a5fccabd07562eaa057c0af07d307c42b640af807a02bc2b6920103120fa42b44b0fa2262c3c75a43e9a962124cbb38b1b161e0fa45894b1ba2fa43140bb90c520563d64b5a80f32672084a587d113075e0ed45974a6d83921294257918b211a463c81a918707a7146c1e9494d86560f6a47ac3c71299219e1d79274904b25ec1478b0e847b08f49e3481f9c5a0f6a39cc9c12c7e24da1f4cbab16ca317419c83c707d11a664b183b3126d12ce55e89c107622d92255d1bf137d0fa661a839318310c5616583da859b196419c8712807b00f41f482cd25fe0f6c259919322fe5a6c8d690a121c6459c7f48389039e0d5448e94e312350b361f4803d0ada15a40f981c909260f6c34c8315059a53940bd812323fe0d9415e96e4859b11a49868e73059a415c86c90bf1f46023407b944f103d0b3607984ab203a023484e42bd85020cac15e82cd047a23d480a469987d215b42b483db1dea13640aa9141268512ce0aa9360895703cc066901d02ea458a234cf6b1edd0fa601e83e922fe464c0fb91ad21f642841c491b712390fa61ed803d0ada15a40fa84a5096612ac18a84691f060fa2234c2c12b790c566ba83151c850fa61ed8569007a15b40fa84a5261a46dc2b484ab095e15b406f831924020dcc45690e5265a194c33283e90c2616c41f5873887c741640ec9012859f040416743158ae6393201ec03d015e4bfc1f18315039207b423484670d32262477e90e31fd229b47b94469862a07b40e480af25fe3bf423489890d3305ec9b083da88d34bfc87191a51ee605dc07c8085019a124c26e431582560c521f1c12b01265abca5881a8815f07bc2b6403d807a1a640578125062a5f840d494d71e264dea18ac1a528721b4a057c03d1dea4bfa01ec699024a15a4ba18e6b10ce00f446d8cb4807b1a6473581252e86219c72f930d0ad2124c2b681c903120f6c23480af201600f497e85731ed610dc75c8ed5217e579401886b124261c341388f4306fe42a410f83512ced00f609297432ece0cc418a94d7033e4dec9bf84630cca4b0ca90803d09710c56092802908c61f5c1bb86650c4a168c25c40af88d20c546ba90d91d72482486f8f3b1daa42fc21b8031010a2094057827907c5219e34c8e6b0ad215b4092974303122c6c77a83db10ce00940cf809f09b611a4260849317f24094b3b8eff22ae45f486291752056399487f842d19cd40960a293609dff0c6487292ed0c26414c31a87950f26496c34691b30f1e5cdc31f86370aba52446074bf9a1ea) (ReplayFast.packedGroup 6 0x184c24a44ab87460f6a1f6c61307da12566038c190bf649a21f6c6132e720e5c1d78c34872f197c30997390cfa3d0c61a438f962a2bbcb9e8ad6865f35e467a81b919390c9e683915884af37e46d58eb1035a39f2111cf991d5a06cc82642139dee3f940dc90da81b7036c69d41fba7ee47341c74117a35a045c8d3411f8a1211fc76641179ca60d7a06dcd471d7606ec74240d38cc6034406d81fb01a65a9c08f844b022e519447488ef1e1a1e241b8945907aa1ce48ff84ab1a7611fc941411f81a6034408f81f904262b2411187888427036c068811f03f2038c06981fb2d4e04242ab88e91e1a0f54ade837128b247fc15484aa823f036c5dd80d101a65a9c08f83d5195107eeb53807b04ad047e06d80d12d4e0e6a06dc0d301b6112ca75410f8ab2155c47740db81b6034c06881f92b2649340fb817f2d4e0f542ab88e911de56f408f40db81a6043c04c80da821f034c1ea80d12d4e07ec8eb812b021e084c8e194b12e261e22109c3d50dea06a4aee80931a96084c174894d11de1ce421390c722f63d6c8ac918322ee3bac0ba8279092a1fda109c3d5023e07f62ab88e8821f034c1ea80d12d4e043c1978333023e3204654411f8e72382c706917b104a460c415862d27a634ec7de40db821207b486880e881a7198c06896a707b6036c06980d919c2047c08884db0aca084c3378c8106be07f2109c0d103f204ac1ed96a70052118c73281fd1caa0d7a0fed30907d904c67768f9305e63c1208fc0db01a2034c06c81f900f20f6cbc1969d10ca2394098866f077a0e5c99591f12d41034e06883db0746072406981f9245e084a069c0db01a20f6cb538543064e1304085811109ba034c3378c8117a6067c1af84fb11964c24a4389af1346047c4ca40d383f604ac077807707b65a9c37a8029035257744698d4b0b5a13f4a73830d01a60dbc2f281fc89fb243c27e45ada3d239746e58c9f1af63794217827700624b9227ec02909fa18ac13196d928b23ca227ec5a70b5a176c1b781fc864f03441ed83a30392084e4128327194209e48b4915081b70344b538213089656e490180db03ee07e40bf84a101be0204143c15b04a632aa06dc0d107b6084cadc920308965a9c2ac808104a6036c64086e481b7117422584c101a21bd414381ed1cca036a143d6a70ecd036e1d186f501b6128c06881ed246a024c14385e70c9a1bf412c8370850f062422e835f050e13ec27e90f51a3a0f0a143c3a30caa51241b783c3050e5744161929d0c1e17ec33b87b50f5a1d7494491b30c62209cb9b9251180d095e0bf972304ad084e068877f03920f6c1d185592d4e155c0408265064e5cbc5dd8fe30426128e4df8c170946316a109c5590aae020413282128eff156406896a70aae020413283db074607241938bbb04a60e6c372cea717a50e6e37a88e503da026445643278426209217ac65f2531084e8e58ca123ba05d41c192a10425095e0bf8c5f0fae105cb7b41e3982e316c6298ba916222d8c33087e6823f1b944de40d187b2047c0688afd03c507f632a945309f6123a0f1d4cd01e332047f140d18736112c08a84e52c9a117408f818501a2078c37a81fd08960454272964d08ba399437a8e27030a0f5c33180f118f249b45cf40f189261174b3187d9097e358c91891f1289a47ac0d480931f4e1ce4078917122b23d6c8c1902d1dd645dc0b5922681e3358c80c913f1da644b47a39139085e00c4078933083fb1b7c8ed979104ae31e2096c2f305ea445a068c39b0896061408a811f299a020413284e50926593422e854303920f5c3318d8103fa05241968e65025a0ff45fc83271c1a38846e58ccf0e720bcc06843279cc2099424991f5265647fc1b7833f07ca0a1c2558b0f28c640f4736877f227a034615280d0825b198c13296630fb248c48f8812d04a632acacb8739227a460c55c83269ccb179419284be8eff1dfc730c2592ba11dfe30b84c123ea4cac8ff836f067e0f94587877f28c639849234d818736061408a844b023e533404084e52c9a079c06f84a11cca3e1c6c04e658b0e3c626c0c253241e32aa67ccfe30bde3f8c328926497f3305c62d8b110c421492586c8cb17a50c9e842913d22e20c9c7ad439b8cc60e6a251cba918664704588439b87ae0e6c57e91b687370f5c1cd4439a4ea30d21cdc11f08722c341ec92c1043206142ab8081094642148d5839a961b078c472c4b708822eec37a962b173e169425d85e124ed0aee15d91728873239421c8afd9c4e536221cc8e51c4e0f5c08f818507b200249008f9f161e3f548c1915922f644f4019817108721872472c3d7236e2392483cc511376304c6178ba72d460daa472c3d9023e53341eb8219030a155c04084a32356209662d8c1718b25a8c32f86dda53230ca251cb0f0e7208fca57439b986626fc0c88ba8823f198c0f283d7023e112c08a91e72c9a139436e84a303d607a40c283d907351b76564834f29c62fe405788e48737112c27281c907363dac2d3844b0982239404086dd24020ddc1b98f9f069612ac905929d1d8208ec9f78f690a0e209415d882715722bf492348259ce644d236ec47f2a160dcc7cf83e487370c34bb3804f23f6411a0e3d07b1f9a06cc771411f830a198c10c83d703ca07ac2b4811f15920d3ca71839d07360a8c7c58b0d015e17ac2fa865311ca)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1e043469496846f315c330857f18ba316c2fd8659053508360458bad18ba0ebc068820d18a2485c3da92f318ba314432b8c5b0bf61994a2c85b104c2163c58a82290c2e52bc21c420d8116316c5d68c5d075e2d9c19c8fd70f5a47641068bad0ba23cac1c8420d98b62eb462e83af16ce3f5c3d691d90f6a1d7497983390bf631441068b151e565c5a106d457257616c41498720811703440458767041a2ea45c88bab12f6184cb9b87c30f7e1e143468877047a2cba106c08b0ece083462c8c53075e186436e420d81161d9c06886130cfa1f0c3c2820d18aa08dc11ec66528b216c4b7142378116083462a8c190ece184c33e87c30eba1e149798b0f16ca4a7462785b3275e17e4685863317e22af418c80e30ec108363b386130cfa1efc34687c30f0a03441d79299041a184c33294590b62092c2cc8c30841b184c372408b811603441068ba9172221d45d597370f7e1a3443b8b2f0cca0cfc90085c3260a07a45d384ab242d08361068c1718b2197c1d7823728b20984626872f0c024bc211bc65f11ae2d8c3068659062e3134b519022841b022c068820d0cca0cfc90094590b8635f498281e904c212ac36d420d961e083460c88df16ca197c3f38b13062e15a2106c6130bf61f2410694570b620bd4bf994c30f6a197c9798b4f18265aa49ee8aa2841b2b5457c86592fc9078e32c86468117022c0688d7d03c60e8c5458b0f27a64f1c11e866528b248040918229067a1c8c2d88e1b089a5d9c4a681e72c8a3c84483856523425e7c5e741e38116034411b866528b216c412581e318ba316462a87670c261a3c3cf41e3846e48040ad81e328b2096c12a824b01a219942d88d7d0116083462d8c171752314c64a879f17de1e04bb380e308c639a438a868d15764a342218823122606244a9420d846e516412580d10cca16c404585fb041a306c62b86610c2216643c0868d0ced083611b81e31afa48040ad945904b6095406886650116171c391844d19d613f4106423783c6022c068823718b22d8c32c8c5b18a618643b38c170cca16c464a8bef2ece531455d423781a208dc60c866518aa31742d88c9517e2038c8eb832d2b06171c462844d096d08de2fd823718362eb45b38c570cb215fc330829a846f184c1c741e3811603440f1866528b216c470d821f295e1e6436f823683c7022c0f1929d09462eb458a8b67051e196479584948947078c397838f8ece17eca6182f58cb2195c5b0408b9afa0e3c17a808b28ae46bc0aa85c30b8a231410c895285eb0bd460b8c1918362e444338af885eb034433285b10b860cf4251823705ea1b7e30b86df087347f462e953f18a10cf66be83a3161e51649e98145095608646b242f5894608dc30b833d175a2eac17a8b9c846f2c4c11b8b14867b0cf4795819108710cf61478617054a47544718c5d18a230dc2fd8657113e5e7ca12871308b2116c19e4799a596316a306cc5b17522c446b78b62867b09bc19e44958bf61f24b938712871f034433285c30f321254306838f1832306c5c88af928221f22306cd7d011609840aa8ec2871f125406886650b861e642e281891afa1614412838f0dea189462f808119c221c4095860d0aca0fecb9a864b0a1d125606886650b861e642e281892d52209401486f5094621941c78495183521966be862518be0204474821919c2036443883db025648d42b283c1028e024c98447999afa0e8c58793d3240205140f084aa871f0e3c251879923aa08dc5d5479998ba1e645f94825980e30dc61a8c33173a30bc582872f0cbe0f1c2fd83af0cae4daa111cd2b04451fde77890d487db07d425281f68537191c2758c3681a7534c4c440d181a2268c06983ed137e24dc4e089c32e6e1efc3468b6d292e258ca71873881a703441f685431592270c4d189c1137e5cdc3df868d0f821d3432f89772c66258c4d7852102924802068c825053631741028c1b07da034c0688c5b0fee2afc1db8569186e219447282ff09fe1dfa472c8bf09d62afc2fd80a518a2485c3da87ad0de24a2468682b6917f0c6491c91fc90cb317461b84eb10c91fde1f68ac90fed219661b8bad1e56209e9b697f0904b13ec14d820517a61fde14d8c5d18362eb41d78f2b186e13ac3ecc55d18a249ac3db92168eff19bc864477daaa2357a3b3c65f0cba3052106c20d2562197c60a44fd8f7e1a4c34684fc846f128c3b386370cbe08dc5c883c715f11d9e251872f0bf64a647b094c285370fb4068829b26de03c2397c61327e11b967eb929916b10a6e06985690aae15641f680d126de12ac14d86df89461b6c5ce8b911ebe2eaa36dc4a30db6064461a927516090a6e9b78db70c52043c36f80e3062617cc2f7829b053e232ca2044ab8e7223a4255438f871e2c421f6c3ed134626fc4d789c30c265fe236dc4a3072e12521c7cb13071e2be2315c72f0db50fb60c483ed182e316c62c8c330efa49ac31583af076a0edc5d48b6326fe2aea315c7c50f6e316462d8c170cbe19f42d6c5c90ced0fb60c483ed0b5a306c5d68c5d186e17ec275855d24d61edc9ae8b6726fe2afc1db94968b5b062424a86130ab2155c31585ad0cbe062433e86e52e7230d237ec3fd19551b961db8775117e23a4557462b81a212ac2d6c189092a06241cb44fda42e30ba1f6c3ed1836317461b83af09d6157493594a0892b) (ReplayFast.packedGroup 6 0x4d2c162913b22f23f4c18f84cf099a00cc0b88897242502fe6be87d7197a055481d407f80fe1f5ca72855707ea1994a548516813f52c41eb808b07aa5d9c99d8995007a0064152849301a601dc03d826509ce0b1404f86631d2602fca72813112a637d4b5990a303e60bcc0d68f06826335f40f7839a817f0f5c1b98f9f07ca0fec01386f5017e0bfa04fc1c9013d034e6be87d729ca055404080d9056a098c0148df52d660bcc7838f3b035a3cb204fcb1b064607cc97f403d803252c404597671afa08142b2845d0c16027c162803d00fe13642ab83f90fae122c33294e50172532c2d8864b0ca6232c1b88295049617dc3078187044100f62b2845d2ece35f499d8205007a01dc03d833104a60f6c069847f0172120c09888cb050e150c3318509058a0a642f3920f195612b48d5429983fe022c15d8298858b4cec17542bb83d221d214cc2051f0e0b1415d8901270e525a143d81d1635034e045833107b607fc1298d7d05ba509c905828305320ddc33280d302920a1c2a184c107fa15ec3b8876f0e9a1a342dd86610a4618ec27586751895027ea58808b0aca182c22e80192ece081404f807900fe13642ab83f90fae1994b848c6129ca16c4a6584e90c96194c3e383710c1e092c0c385bb044219845df8c6f16e64ec40f141878f6a061c3c2859d12f606446224221a676525c2dd8bc1189616745628780830f1ed43d6878525121674a8e8c44813f0f54a58933b0aca0064bb38187031204c4049809f066a08a43058d7d040a00f4905828306e219943268337215a2074260860f04422efc6378c4916460a3c33c8390844308845ba8c671202196c18ec5f923dd08869d888e4830f0f5c1ea94b10aca253422e8d7d2ece081401e8253030e034c11085e7241e32ac25684b103f108862b2848305aa4cec1028fa90c9a3e1c1b894e51c360884175cbbf18de31245b993b1058319640fd422199da355c0d68d2d1a4a34e46a6858b1b41061e1f68287093e12840fc40d380f601dc3058d7d2e1242b48fa8287163500f6305845d1afa1f5c2e381550cca020428384db2fad00666be82050c4a10442638cbd00320f6c474930502aa19341a5834908c60b040c3803d01a63e0a0c3c5650ab2182c8f8818711b60a642868cb08033131c20886251afa08141ea8a8b003211743058a7b0102136c05d96ca82631bd46be81a902b622b200cc20529624cecbb383d5151610444ca82210dea0fec2638d7d082232f417591ed0032145406c90af02610baeb6d85590a1d0886a58808b2676131c6be8411197a0c742738081260a156419b90cd228e0bac1108bbf19922f5a18ec62501b207d415a94e502b6097c17f846307ba02d47ef84b884433414982855902aa451c11081f511b60c7418f95d91cee4c84b5d8ca325ca1514267919e9517131c6be8411197a18942b2845d1507243c53dcd7d260a15640aa864d06960d2473888db25b926565928b0b0c0a2bb2191c469219a0c8c8a349538aca07e40fb95d929ca0bfa4a6c0df2b2d243e040890789b602ecbc148e58cee1eb48ec88e52f3e16cc4bd9717163d23965da97171631237e33c926b07221edc94745bb8b76077a46bcc2d076a2d5a271c4eb09c522fe1f38424913f42dc83781af1dad22567e390bf03723b7a43ac1e70975219655a8aab0d5e2a62412c0ab1799208e01684208fb3181c5594417adee574420b92b48f4f2bcc01c8bf68f332db4bf18a9a8ecf0ed41db8a788ec71edc5b6935d0bf6600a397c60724291c86a63865916723674357468f8d1e4e94a058a7a8dcb189c12e8eb68dbf4e94a4b8b5a8dbb2dd41d88ace8db72d241d88a9e8d6300e4633468f876e0ed453d4647ad163022316c0391879186e5aa83b11555183631383128b772dbc43b8c6c8b2f0c5c4bd451d8bfe0c6c14582b689970e9c1d58a82882310442e196f6898f1714730449d8496516218bcf9b062d0a46605925f17c108de200861b0cc215fc2758457046e1d943b187470f0a1d3424e84970996165c28e85270c5a131c2dd9673112a452c3588291019517562fc8c3c8ba72d744f28b088b331efc3468ad68b1f0ed41d78b2889fb0ed4269c3af165912ae3d396e0890f4dd447b938a83f719cc3d692890322157c2ae85d70c8a1c4a09ac1430269022e04581fa871f0fe424341fb9382270c4d189bf2e6e1efc346970a815f0f1c0fd408b811612aca7180af18360e3c0c48c3709d6317455f83b70fb112ae0578c5d071e2afc3038c1b01162d9c61b935d0f5a4a24bd08bf309a65f2c2558c5a89a730dc62e8abf0c0e4d743d69289096f13aca5d44ab98ba2afc303935d0f6a1bc41db88bf262e3142209c6590825128e3109298872f03dc269941887270d1c57a92d11fc502be04580af15ea0eec6be8ca8815f0e3c057808b0726305c60c8c07169e2a8c92f8bdd072e2be424ac43923850e5eb458c1287270e3c045865f072e4ab40c4839318b230cc8dd8b628727022c9568189072510e61ea9238872f197c1c780af0e5e0e5c36e8c58872f022c57a83971afa3f8a1cbc189071e0e4e0578396871f52c4045433d8c4e17f42e9432d862e334217ac33907250a6e0c88e250ba25ce211ec66d0ba908de0c896bc841b0984a2c40d18802222a045c0d10116306c5d6820d18ae198411b8b6718b6184462e83af047a)) (q (ReplayFast.packedGroup 6 0x17ec3498659256207ec4bd886b0b0a189420884c7197a08b41ed831911d250942ac8ae4845b32f422e83d51505063e5a68c0f15ee17ec38f94b1171d02be00c82730cbe02bc0c78a81045a13ac9b887ad05322dc424a823d177908b6045818f150202bc32f8c47156608b43de418f815e184cb9b87bf0d1a094c162931d06d6062414a818f16690a5691c83d52521094eb9b87bf0d1a1f0c9798613015e21dc129931d06d606249568a911766342c2cb4253956a232446684951746600461e40af8cbe02bc540825309d64dc43d6829505322dc214ac65f09d64dc43d68a81274a4b3c5908621030e5ce2129cb07188e2acc31087bc815f197c14a82b504a6063c59a8adb2ec602ba129d7370f7e1a343e186f10c26197c43b825306d62a44574803917650a56b9b87bf0d1a0a5416082c58d1e2d7214ad7370f7e1a343e186f110ee0b1414a929526390a5655a83b105290b16b9b87bf0d1a21dc3e186f107460a54160c18726390a5655a862d161109ce00c80ab2ece197ca58827321ca4b3c14a8b5b09462b62139d4b104e60b0459a8b5d2ec64c72160d7370f7e1a3465283af27062cc2139d7370f7e1a343e187850f82184cbb394b10cbe19a443b827309d60dac44182c508220b045d98485066e131c9828cbd20750b165d98ff1090a092c19b83708583220c2088bb307aa0f5c2428337098e4c1448742bb95122b84b458b92856b2a040d38211031f17ec0c7429b8ac20ed41d78ad0853316b494c4253961227945d1423d86720a6a112c7670c3508460d384cb1669069e1d883a7076a2a4205fc7c30f7e353c3e240ab8032022c2b28225017e0a640d397670786094c3b394970f6a1eb43db873f25121a4411e8aa1178613340558210853343946068c29178a2e5c5a981910825069e0d38b4d16aa2cec35f8b86834f069c607828796022e641d39222834f52343da87ad0f6e1cfc94491d90d22069c11ed7b911662de20d3caf70f062e3a05fc2250116006405f81a721ca08f41438c4715962f545de83391b190a1e54b82950cb25f94116c619062e077a0d3d7370f7e496c0d3822d16ba4b8c59f41a7ae6e1f1434887bf0d1a496c3e1875d0c264e9443283b1034e4b8c5628b80834f2f2c266809f293d02febb3828721ca069c14a80bf166606445ad41a7988e49f40d38bbc852b197c9d286590f5a531c8d98b072e362e82143d7370f7e496c34682870dc63294a46863b09fa0ebc96d8b26850f5cdc3df925b0c26197c139836b25c62e02139c5d31745094e80d8613181e2aac5e38455015636bc26684710c7e1cf2112d4b1044908f65ad8b710c0a2cf2116d7370f7e1a34309868f194a1abc1db8a74844b15941a3927f29b20e4ca9d80c329ca07bc984418fae6e1efc3468ca5292629ca069cb2b10ce2b4a05fc0bf27360ebc3718657166102fe32f8ca5166602bc56c40a795fe1e0c5cb409f8aea01fe2d896fc80330064098807f014e027c6168b5718222ab46158b6d0f5a47640698b0323862e6c19c9388813f02fc0c7809f166e2dd41128a84813f063c0988221013e2efc5668225afe20644935951c84432f045678339051a06441c891b92a39027e0c781310cb217ec9ae81fb0f6a2a4c9798221013e0c5c4bd8d0b17690886b458bb4831f2e946258ab716be23545b68603187d02fe05f818f18de08845b9418f817e04c411e822516ea502c3d69289031d089605f91c304a508863b1926b031f4a54a8e40bf869e312c55b8b5f18922db43da92f3017e30fc58593dd1a164a443ea93510b6231140cf8ecb0449029e1e180a7185a2d5c5568c2b01a610e458140d3ad16308a053c0d30786029c637822116e5029e1e1843901160f0c069823d0bfe04c41438b7510ba216456e831b0c2e502c92387b50f5a1edc26786f10eba4a24348851d056618cc3bd951d014e06bc1398459031e15dc2a3947116d608b434342878786034c129c23d0262088459286b10dde4a24107423d959e2a14110c76324d6083ea8e818783120e4a069c3c318962adc5af8c49017e10e458540bfad1630fa03fc0190262022c2b2818701a602fc107807f04422d045eb8bd91706406c160422189d64b8c9358daf177e5fc4637407f80fe2a12107cc49179a083c26682119dd259d48bc40bf826215941a794b71dd2083c8e180be841f209455b40d3811600640c380d30785061e6168b5718222ab46158bc90bf61e6405584cd0f6a1cfcbca41318dba20d41da8a84817f52dc05f8a9b15da2f5c18d913b1c5a0f640a3898881a710e404580190746034c2b283d507ae265405f8a9b16822f5c5ec831b0ec65ae485b8ed724d606bca8e40bf89d602fc3028b7481a72c2c55b8c491b722f3205fc07f25c636bc935876318dd01fe5678c9315350066a58933b2ece00645cd8c2d16ae30445818c2b051e17ec19c865903221c4a01ec23d2a390066a588019007a01fc22e860b017e13641c740bfaece027c99d80d322de02fc19883db227604c417981e71eb1034ebb3809f1afa0f541eb80d304a604c4a72815b030e336465592dd01be482c15a41878cca083c1418334826301ec6be83771f3e09ec19a8de6813f4cec5758b2516162b745919497032213ac16b83390cb2084203fc03d003252c40459767267608144ca807f013e381c8ab80bf00ee01ec132833109ce) (ReplayFast.packedGroup 6 0x3fd40d98e8c823304642b2415daad6357a08cc0190aa2046427884bd03de154446d41198032154408c8157a9ca0a6208cc2730032154433284f107ae0f54aca8187299611dc08c81f3052904661fb936f03ea04640ae81570a6e4aa411d83c305423c0c017427384e61424a728019053313c414ac8db0a7909ce00c82730523120caca42899e6e3eb41a98fc284e700642b382a903d2085c10c8272850f41fc7e781b31dc909ce27885512b2a14f43328f7b0b8a4832129c66329de231429e424f8dea107c21f920d214e0dec352423da18206e477042378092010c7a84225886e1a6a110c58f1691077e8428fd503663baa0c7c1b31fa5061e28884730a25047e23b851281e33ee476981b320d101fe0c0934a807b13242bc876f0eda496c9594019807a01fc5a9803d003201fc5a18b5716aa17ec9308b4c80ff00f403f801916922dd499a87bf24b65e845ae407f807a0064078807f266a1efc34692f5023e13f436f411fa66a1efc34692f529620b1203fc019007a01fc04580f116e618542fd84c9023e4ceca4b87b50f6e1d74348809f1e91047e42f8b5f2f42115c23c8765074604c43a39409069e535c24b819f0df903c65a58b472e6e32943df83a3076e163c92d8a77281206249288b4480ff006401e808b00fe047c97a8b5b099203c208fcb4100fe022c26180f18ad2094a03fcb4b0e422d1201ec0f1023e00f403f8b99074e00645f2808b030e309c6a98c0e830f187c19c83a7014e30a42648b012f7a5aa42d88aab20a6308411a865b23dd029e1e392c72f1501fe00c808b023e4e943d9870301e200f403f88f90f5a47643c191b3030e0ed43db86910f6a1d7405392b10c3e309445585fb09923d2490e8aa5248e10ec0ff8209040e0c6413b83db05a24d4a053c0190116047c9d287b30e0603c401e807f11f21eb48ec8783030e1ed4053818f115e307cb5486031551063e3ae96f11e91029e9d287ad2366187c33e86410f6e1a448ec87b50eba0ed405388370bf613247a4921d154a491c21d8209040e09dc972935311262bea03fc0190116061c5cb93a50f6e1a443da875d1e9201fc90e4187970a4e943d692892f722f6a01ec11f01e20064045818703be197c1438221074e08940c78c4718c6196c01e418f8c4e187cb9b84c90f861efc3a3875d24b65e8446488cd0baa30f4bc68635300216c418c818f1569089632f89e5074e08f458442218c3e602c5d141df97162fac1d3823c831f4da49e283fd018e126a0c3c6590dc64e9432f87ad236619f431092b1266a2e2444e81df15e25aa454e860317e9047e07880192676047c6168b9b17ce0ce4608819111be5e7208fc0f12676006404581c9023e2f044888c0518960ce4110819108ae5e7456287690e864afcb8b8391164a0a242e8832b030e31b411b8c6e830f30143068c6f018e132424c411f8032022c078865926764ec433987b50f5a1d749448187171a547c5f640f18032022c078818f049e15a45f28c2904e652c4555811f2626309c3c787c325e6342c610411f981e52c455585ff044a132492e84570c3e308411a91ef0b62047c0c4878d2f79047e15082472202444488683d7023e1992127c01901e2063c1da93a50f5a46cc95882910b0a093c92f88a30f1249fc12f8b0c849f0ed49d287ad23664ac4148858525122f6c928818911323f8a0cec31b248d063e045818f033a093c143c61f050e0a54c058c46852b132464a94a70b66115c61e42879886398c9af427384a6130cbbc424f833a063c5f58bfd180213ac32f931d26e206243bc8ac9153e342c5fb419d831e15a4127808b266a1efc92d819d04e65e8462342738c3e4cd43e1875d20a6132431885b10f8a1a44b7e921c833b4cd43df925b0f861d7430f8585077a50249c794d7069e06240cf94ed119e311c0ce84c90baa18d418c82531d6e1b946558fa70b4a2c2420694611ccd094e26e85652341093e0c78beb180213ac32f86692e6e4c749b887c103121bbc5648a9f0db61e9c9f98337090a2fda0c7c6590dc6531c9d287ad23664cd45f440f18032022c0788c2d11ae2f9c61593a50f6a1d7432c88b7117618542fd84c91fee2e5431a8aa5087609dc104820727d903c600c80f1180a022c62597a10eca4a243ae876d18de13242ba85430cca16c4bdf8c6681e3196400c808b274a1ed43d6875d251203c40c3d7a1189217ecbc6807f172903c69d287ad2512083c5f640d387562b12057c29909d63072055c3af14e500f62758339032200f200cc0ab003202bc0698225030e2aa45a98c29181a502c32c86070f5a07ec9448b9724a2062445880f0830f02bc00c80ab01a608943098187031e09cc2fd926904a6093a139cb990322354c8ea8c27062e2c02129c5fb0cb21a4c0fd92b112f60c5c15d418f969a303c0c7948d0f5a46cc18b92b11815061e24a80190c2602bc05580d3044a061c53c8b55109e2b4c3de831b0c6e1974a128b510b6249fca6c815b082d061e00c80ab015e034c0c38aab116a2c0418d8c811fc61e24a6c8ca903de5374a7283d5045b44c487783571f7d061e00c80ab015e034c309818f0bf6061c934418f95422d34607864715ed034ebb380d316a630a457f8c0d076a4e9431087ad2532476416b9255014d034ebb394b1031e034c5aa418fa9625d9c0c7828729625d9c0c78613076a))) (q (q (ReplayFast.packedGroup 6 0x15cc6c843f38002322c6c48d311c2103ee0068d5501f631f2059c0012aca02cc69f43ddab0e31f21dfccad198a15cc6634103801a35b40818d5486eb132c000432f9ae234042a68d68850b007400d8001006e1a5496492d31c7a57c464b415d8ba233bc1378d848277174c3638d7080cb01240218cc0803b000421884331c79006e00083eb0bca17b432885dd0b0a161c00d801d030a01940ae844b022a4c2c00c83672c9a1ad4142848f0aa2050c5cf813b097e21ec900415d80ca007432883d902ba0cbc85a8904865f006c328806502ba0d9400e800107d60a1476294052a9a08fc2ab9604850b194411bc50906cd057600e83d90ca20064737406587ae007600d800107d617942f6864f0ca219242ee85850b12161c142844b003a019411b837502ba04942da85090aa2123c3dc83651dea090c0348077005e139474d95bf261d08de00e806500361424009852280cb006c00e850900ca544c2a78e52822f1a54373881080cb006c00e811729a601941df83d2822f007400d85090c92045c00d8663003a060c142844b0aa214242c28587173e0cbc1b18143027615b404583511c7604441ee83d508ce0f04a5682651cae37141f98237040e35ca1f9c20901ea32b211bc00107e60e1411b432f803215b200ec153003a0cbc00e8c75003656fca89401d8b0a161c00d8551173e0a142c495571b4a00740118478850b006c2a8828500360fd42394285850a12d400c801b08e614242a79200896b006c23984e7096a1424291cc6b1ae5139e00083eb024a142429144b580360a1400c83c12b7a3c6a142c01b08e60a1428485970b6a14ac2b84285850a11ce23984b5003219442c484e701260d9c8f183688a473b14a7944e7896a006432885ad06d20b545e844b5896a0cbc27380138026544a273c4b51af2550c67a44b5803615442b6447380020fac2f685dd2166148a1fac5091ca50dd62849500850b006c00083eb0a12288476295d90a5501ae14183648037199400d85d5003219441eb83d906ca0a0c718404d8c9e362a00dc05b009a006c2da866500d6221c03d827f28b247b2051c001006e10cc2e993ec80d7193caa2922d2af214e4045969b29f22f745f18ccc803701ac026805b0bda193c2f785970aca1a94332888728ba544c00d80a3042a4c4429c969a80d7013402d85e50bda193c32482850b6a53d4009806b00a21504a7c84bf14de22942739544850b013402d86490cca0a142fb8a6e850b193caa28285011614e429d95790036037c91642858c9e0a1400d969b012214e49169578850b55142f285ed0c9e16142c3853b2bfa12d4a7c942f080628e2026c05b0ca201340cb8665050a01742b286a5110e53c4141836523d90a16026828503de544a142c66500b60134a78924484a7000401b93ed02ee16ea0cbd53900ca4dfc1e9404d80b60004332819708e6057421987db2a260134a72801b024623ac1a8808303e65a6c28c85d30a961d6c3aa871125a6017c1ea837f1b62376c643880d1b09017e332805f110d065e3248a6f0ca216241ba819700320d94a0983da832f0dd433294f12faa17dc02d86510b0a1624129836528265fac14195d7054a171c21381430276065cc1388630c1e17146b883f51aaa35640bc82848b8b000401b85c52ad206c495c8d288c1f000401b8d5f1ba236d42e292b8850b000401b9353202e09d4ab44253a9e25f5432785ef0b0a548ca72814700461ec414282530ad90dd62f7865107aa19942f2860f078256f41ba460f80b61836a7295128bef11fca1445d58b0a4a1c9cc85c68ba705e40bb8d588ba333bc6d845c582ee35040d88dfe8b7705b468045ad8efa554468f81b519ad0576ab5815d18fa06dc68f45978b2e35ca2ced1971ae9153e026852300ba048c2a745979932350a2c7c1e5118505d60ba858e87630ec4508458f82d605e480745618ac207640e9904c8ac340140e78ff28a7f3aac82590028a47541c6b94517822a479a27ec3b5076e276a067c2f3019d126e24d84fd1fde401a27ec1d3039e3fd224dd0c3204e072c83d429ba676126c14d44e788fe53f2265c429086638ca25ec3b5075e280a251cf55204e075c83d449b878e4c941da8c8e892b00dc0188eb2890b09d413790f2890701dc03d952a88f33c842b24475822649ba239cd711a8206bc64b446185ba5d2417144478c16136cb6584398a1a5c22209c05b08e9103676a94dc87370e6c76d4407883614f20cfc8e1033e00ba1fdcfdb0372433a16bc161244200a416b42bb8576111a1face231aa90fb663d8ebc87cb06e477d439b873606dc0df8f84873739e40da8e98872700dc01a9106871f168c70d437b87be10a4adb840686475394bd7423d847a3f22190c17902e23f4216dc0f502063d5a110c58f267a0882108c2111d510b1e16382db0bed0bae221853c85af14fc02888f2831f3ba40c7908285a323143324157a13a046677c81af21bd006600c8551023200640ab8828857f042c15f42bb85763a040d78f8c857706e40d68ea08423084473a81af1f0108460dc81ad1d2905be0b78e910575069e6468d610372338a055c211034e02aa162c07d028d00ee2f4803a85835c24230848a823304648e98018857742f415ac17102ea3e8214cc04500863c4214ad0c320f606b47e642738b860c8211dd0811dce06cc7e841879ef2) (ReplayFast.packedGroup 6 0x132e0009228896b00047db448380021fba161c001058504a6000812888f30004448447380025782225c0011141111e0008ca88827000440b4409800258021fdc001114d0b2600082c887eb000493843f3800259421f6c0012905053e000814e87bb000442343bf80024e2a1d8c0012b990e7e000944c87330004a6f4381800253221bac00128810cbe0009484864b00049e1430180023e5217bc001241d0bb6000853085c7000432a42df8bf65df2169c18d29d90b360008860856b16543e842b192822db44b642858f6a1e14572849d0f3d09b6bee801883f70ebc0fd4253831a3dd2123c6130c3231a211bc67d2562197c4d34215842a0ec44f44215803213f2102c18d2d9a2e8a0fec959125a0ea4495419fa9ae067a0f8ca490b2a27d20cbd39f0f690576092974282a706346e14141800219bc9c5934a8277486c00081090601040e1548e7f07da0f5431785aa81f703ec536905903b63cf207dca6d219d03360008bd2817b0fec77740bb8c26187c4cd40b587520b32053c621014d012e0258e5e81670624351406582d20192051c0bb088d01b60bc82b480d349045db878e809f013c61c406583a61c7202fc27502810176330874e80b710b4460404d9afa473a00ec42d0811006e3038700802709c4722401184e21aca006c0231f550006a8a800d003a0614009811508960204328805b0026003400e912f07b2061400885dd0036045400083eb0bde1944324836505be3abc0a9401b801a0074009844b002217bc328858907b244bca318f5d003608dc123401b8022004c006801d0896518c1ec85ef225e3d741028663030a4c2c6408543098207fc00d865106ca0b4c64285090af60fccaad877321ca54343ae90532ef9007632880130cca54644434013801a0f64026801300221774006801b0bde1944331855702a60e6400e82e31c0a4be49ac401d80020fac76281850bda17bc2ee810d20b60314b0284830046007416f4013801a0f640268509002201340068663030a006c00083eb0bda1774009939d0916086c2b5852b2b2a15a46e48e0b19ea3ccc6f140138ca20d9c00d8013304a556a026c05d001a0f640068665002200041f585e50bda17bc32485dd0b125f54a78821b0aca122c209804d00be548cbf595d702863c8202fc5ef0ca217741b282df29ca493a026c5850b0e07a40f5804d2bfa396c2b4401187ae0036a8a805f0ca20034034836526660044032818303f901a6306806580be558c006955b0ca20da418c801b040a16144b2896712d654344b486192a7d017e00683da803b42d411f954d010202d4463401392b625a44b1950d099a3922006c3d5002616142c380110aa22e7c00080371ae638d46e2800d009210a494d8dde8027004428480110026154426085430036081400e8585256227144de89a7139e15d432f865726e500763df87c50d1a1a442ba970c80270f540098651003a016e13d8370803b193c324858917fe3732009c05b0ca20da400e85dd002215442f7820500be01941e1801305c1019600083eb0bda19442ee93cd00ca56f485940658ca20da408185e5003648dc3e898132a1a53ec6728dc907960bcc90f8cb680bf15a42b681f10a55016e328801d0bde0da435e801b00b6378c6cb8f3919e9016e00885ef0bba0b842a885e50bda192402d804b2bb23dfc0f9856c80b719441b4826d020616142c38011173e00041f592f7003600dc29580650ae20724176950d2a6253ec81f92e519b9007633180118c9229bc02d8665002216d4092813b003617bc2c2801d110e02f42fb806900f6099413f945d263603ec46391ed2a96124c233808306a24dd40d281c900be0c9428c80a31ae20334663405f800220fc1ba83851bb1007602d801100020fac2f685dd032e42ca008c64914de016c008801d0ca21994443828306ca09fca72942c803b17bc3288011073e016c332801b00020fac2f685dd0b12017c2db844302ba0bdc10a848b07ba0074bf583651c3201b46b68d1f1ba611ac1c48b2680db00041f585ed0bba122cac083f500da0e2415882712a662a1a00ec3dd000200740598d6d1a3e19ec6b440b3854a0f7400680b325a61b5cac0813b0416073c70c421580be004402d86510b12504c1b2860c82bb017c33283190b62006c2c289bb137a26fc2fc86110c66603c4e0406d803a560403694e508f1017e1ed801180b6199409d80010bde19442ee85850fb6004444380bd0bee01a4132931b01f60b8423386bd028620fc475805f042a38da008c3d50021052e09081cb0295004602d86650fb604ec00d80010bde1944081815d04a61af41a8832f02860a141ee80111ada36446ed8d3f1b821aa4553428580361fa43f582850106231a197c6510bde016c12986bd06a219943ed815d0206007409d801b000200dcade8381077e010c951870f065e0074000803700865ca4ac043818ca217bc02d82530d7a0d4433287db02ba040c00e813b0036000401b87e925461c3c19787e9003a11ca197c3811ab1094e1e0801d0206016c33287db02ba0cbc2c2858729ca12d46b88d01008a094c28c851b2bfa35a225ad4e5003a006c00080372b02575423ccd110ae6344a197c05b0782000401b813b00361fa495187590b0a19942c394e508e635c4197869b0a3257f2239c001006e1f4a169c2d3126e1ce467f43f59b26)) (q (ReplayFast.packedGroup 6 0x260414692170f5a476494487b50dee1bc432b866713864b8c3bd951d0856173c047845902a606541b8920104960524290866113a20c5c4ea857b063621fc28e45218afa1ecc275874d0f6a1e143ff87fb0f461484293833b0a8a275434492530e6e1012397c71d13591c8618b86c68e3f18842bd471d846e26a2291c1f90d8d067e1a7819e846f05dc3df868d13564e0c4d24177a7c61c742bd83c712e605dc93f8613046e148c3c4471d82ee184c11b8317135626442fd871e82ef1b1c30989ab0e3a24cc0bb87bf0d1a2db44af801b05fa25ca00dc3c9003505de363861302ed1c764d5871d0d8d1c7e93089a08e3b1c74a5889728e3b34644d04177846e4f8c9ea83c90af616544b940ff899a17f4309876d0f2615d42bc86350c6210ec0bb80ff04ee4fb238dc7930f3646cc3a0869127191c5e22c845b0d0d093612686eb0ff9130e26187a5250215d2389c18d2a3916665738ae315d61664570871315d217ec9308adf0ace13c42a892e715ae52cc4bd459995d22bac57385992e6d1c4e5738ae915d627bc56b87ad25122b8cb4a857a8d1f02e43474541a3ca469c09b8540836b41440da8f9c8e0f140c27247018ae61d5a37ec63f0ab51bbe1e493e28dcb194499342e5a3f233541724417882e430211fc23f278d1b769ec864507924ea22d1c2e30886168c29a932a860317ac2f1810b0601148e12f85228d8f1c0449389290d8e15ec37289171d3a2474337834705921b74b20891a8dbb249c49286c70af61b9437e89168d8f1b1c2d886dc8d8f1bbc4918925124e1b9448b86c70f6a1d74659857b28ae198c380c6ef1246249449386e5122e1b1c3da875d25e619942d88cb3124215ec9ee820d12351bf6b4589208dbb1bbc36e44738aa205fe0bf84728ddf24a449394b30d8d1b9649386c70f5a46cc49492b1124652c448e86df2d5215ea36fc6212f651b76a2b89228db74f4c22592008d8f4e0c49046498cae5242192c649064911b623384cd08da15945dc40b5851e02d235fc17727d909766be825c8d6b35f466944159afa10520cfcd7d033d09ce6be82728d6735f465e45239afa148a087cd7d021d121e6be84868d6335f467c43e99afa0fa2354cd7d12151a966be8caa88f335f423c44479afa111a196cd7d06591a8e6be8c728d3735f445c46979afa23b206acd7d01a91a566be95ba8d2735f4481468f9afa23ea33dcd7d11ed19566be92a88ca335f4478464f9afa23ba231cd7d08c519266be88d28c8f35f4465402f9afa00ba040cd7d0101105e20b91608c6746442b9918c8c5b0fcc0d1461b9ffe3cbc0ee8ce68c230b241b343e5a1c20f947f3460f81161062306c613223d166eb9b859a8a03140433e45718c0e1f242b845f98c2a5e022fbca0f27be28122f7c6530c964f1c1af8368857b151c2a2868a8193187c06482bc8bdb1c5c3e1941a89c31d943e184e10ab517963149236876340e40eb8f6480e30ec403845dd820e49ba2ebc7650f8647122a0c403089615020ded059210a06ec0de8f911d4a112c19784028833106450e891f14ae0ebc52a85fb0bae27dc3e48a588baf295c20c8a1d14aa17ec2eb89e3051a17745058da7016917762ee820d14a5177652a8a5714b2184c2eb89e3123e106450e83af0bba28e41b58a448bbb502c142c5510509175e2eb83c106560f6c9e98bfb24de041cb2245d794ae282c32c891f083228741d78a550bf65aa452c8a531e1e5f9a20cd4b114ae278c20c89f705fa282c52a968b14a1106652a8a57123e278c9d38a0b10ee1ed49798a5514a2342c2ca8a5286f30e042b6425da57609848d7862704ba0a7c20c8bdf175e057c1bc45d58116247a1b0c361029d174e21b81790d2d12b62569364858b008c16245d18d721b5c78a45c588860e3c2d188228b77048445445b7894a4b622dac2dd1f4e3b522d6c1e70895165e2268d648b1304ac9fc439f873e5b7a2c3d5d9064a56f2241c4832f4913a624f9364882f15cc8b2401f8322007c38c863f0c8a49acb3d85d70b9e1c6a065c97b0322064c491400f8d5a1a7400780ca83fb18a4313920c815702ac0fe43418cce1cba15ec4990e8e57da028d6f700a2105a094c9850b0e00645e38bc30aca0af41a08b79075e13a454a83c1025245fa274c3af0cf20a34bf8839124d65f621a0c565130a161c00c8bc729c60eec9bf8a95076e4c048bf42bd930a161c00c81890322538c5bc4129930a161c00c8565111a0af45bc866f29c60eec1a0964103ca0d9409483e8857b26142c38019260226145e18191178e15942c38019057a35141e084e5152a13a4413458794522f0c4c2818d178e2f247ba8bc48b0b0f241d486c9105e1eb43df91d0859f49ac34887512a3a15dc2ba82cf0a4115ee4aa85719296255c4a2894f1a32531c48c89490af60ea42b8457b9296255c4a794c71292251468c891924be19d44a387ad0ace46cc23289508ae35f744a1456b8cb20ea4b1983390e0d153e30386728a9b26d44ea89250ac625f22a5c45709c50af61d782bc83fb07f49ad45419f4a3c240e68f9082a746544c08153174910562318415005d067630b819c8a7706346eb432984ea0ca41c1453182164cfa295c18d03222892000c0012e050b1e00082c680ff000403f452380022c3227ec0011055139e000877e890f000424344e5800251221afc00106bd) (q (ReplayFast.packedGroup 6 0x15fc0198493003a37cc24f8e08806716042c180131a12044466f811d00660114344804d1bda019c2228e41191202147018cb908ee137a031c51900ce01346f68013011a3422019c04d1bda00cc031408d8a3638242748df280cf019c6fe8087809a0cf2033c06700263424043814b1aba019c0468d2f039201346f6963910aa380c0d2847909021592046c0131a1207646f44087997207746f44067829635746fb804d1bda019c031c06319bd019e0268ded002634240228033023a382403385190a3604946f98cb9087a4d9425684a701ee124c0438085011a322469795f92c6e079425a40878b0616049a240679c12004c684811d006610dc0268ded008a160c2c0857f0f22019c3628df30d12020c70195fb191202140438cb911ce34ba0a5cdf7086e15cc0888cdf0296059c0098d090f221b340b8872b0a9104960268ded0026342428c851b2b1e37ca088c04d1bda018e2868e02809b16042be804d00c633c46fe4061802601846844063809a16042be86631c1e10d41f84061839607446978cb92cde3822026c0370026342439887290dd61ab40318d5d024a109c0308433086210d42148dfd1bee383c6f9804d1b66054466f815d0216044465c8c8903a2215caf282e905e2124c6cf9631005a0e3a0a8c6c30026342402285830b0204740a886870392074404187f1197105762c1857f03063594153404d824a10d470784311bee10cc6fe80631aba1c9436080131a1205c4349818319be0134a254125824a37f40ae8cdf0a12380a0aec0631aba052c39486c302a3004cab98d088297004c68481d31bd104960318d5d0e4a1b040098d0902e231c40928cdf023a04fc8e3946906a2013464480191bee0cbc2b98cb903a21062092c72900c635740a58d2f0dce1d541f581511912049404985431d2e143c323905d2b9d049604981251aba05c4aab8df70ae605ec0e493fa82a3382403180131a123574394814b1a5e1ab40ae8cb903a2579424980631aba004c6848729029634bc0ae8cb903a21b0c0b881510a3215a20bdc54902cf1464307414b8d86004c68481710295018e39886eb00c615fc2198431086a10a46fe8df71c1e37cc0c281150b2e575c6cf82671b0d018e39286c10e521cd401b80131a1201142c185810afe05ec66f811d2c5a059c3438351003208e469780631912021465c9639020e124c2028df32ace3822031c17b0e4a1b040098d0919be58b42c080370e5201142c1811d0d0e059c1a88019047234bc0b88c71081258dc65c8dcf06ae361c1658db304ea03d4031423999be004c638818903660234644911b197105ee01b87250e52382411c80131a1201142c1858103ca07ac6978cb9024205ea11cc0131a1201140b8926f08ea03bc6d9806304ea373a0bdc08d0d0d01360dc81ad191234bcb2d8e028027373c0098d9f04d6160c2bf82510dd20e0c6fe86ed0e7609e4707817b19be4f4c37082391b0e54840168025009908e62c1857d06ae08e20bdcdcf0026367c1358c71024605ec1ff8ded028e0d849e343ff8b0615fc0098d9f04a21ba437383831bfa16042be8cf0802731c41b7801305c6140c70140139b9e0e0c6fe8cdf27a6004c385878704f2383cbba960f1b0d09e62bf857d04f210ec2e0401399be373c2be86b90dc2004c9058d868707373c22983ff18e2160c2bf840702e21a74384838287ff31c413583fe88a713ec701440784a20ffe1ba8d9e867b37b42838e0285bf0dbc164417182e237f40bc8dce82e305946388dcf02e213f466f42a784a2367a0ddc3030e9106d60da81b103763e220bbc9c1137e270c0bb8f75135d05de15381771b450a9e15384192fba1752153c17712ee27044df85fb161e0a9c2bd87c913850a9e16f89371382258c0bb8b0f137e270c7eb87ad2d5246cc15342df82ee25dc14689631382196458789bf0bf61c1444087ad2366270c1e485710832175435a82a6828313c441483bf29c901ee278855110524d8c1df814129ca0fe403d84070567171c3324177937e2704a588937056615ec0bb81c905fa258cb4589ba856752c449b89c1137e17ec14e89c30c264e9c4b18b6d0f6a1eb43ae91b325760a9e95889bc82ef106491085d4822f187c24c40ff85661e7465940c98a42114c30a84c5054e03fc2a18551022e05dc4d185d5266a604406487c3137a0cf42bd41778a0218dc97441178cce114c30a85fd138626b4261817725d215d435589d107fa18e43b985b126d217643a3875d0a4d03fe1538521098a03fc08b417788a6185424b87430d1a05da08bc1170f6a05de36589ca822f18542fe875d15ca18c207fc2a70a42114c30a84c501fe146499a98110f861d1c3ae849705be0ff42d881170baa26f406493690af5045e2fe865f0c1a4cd43e1875d05be09dc22986150e8e126407a849707fe012439f846f0f7e1a3428086cb0e4e151c08b40ff88da1f843ee89a302ee46cc07f446d854e13c423644718f6a1f0c3e5446d8a42498c22985fd0fca1f8c4d7846d01fe1cfc8d987b50f950a9e23384dd0a42114c26289d7138219a438d87371c7e11c415384e1136d1cde262852113ae270430a85430aa226ac32f85008e37119c2b244718e362b94a4f42a788a618542fe873f0e8e1d742ec8471262a0a9c2fc4527a36215ea290c99d132601a44cf44c588ce1312047c9b90926) (ReplayFast.packedGroup 6 0x1b1a0b4c16912ba25844b6896927ca25aa0b4c96912da25ac0b686370cba197ca48816912ce257c3d686c7250a46cc9ea857a82db25a44b6896b0df6195c4b2416992c225b4a6386fb12be19742b3846512cd059e2b3846482bb263406489d282a3194429e414da242450c1788f6280b70f0402d414b8cda1e2a098c131268d04f60da8294810b02149ac412780320852038c3f300e1049627f84e68243117ca4c411d8be60c0208dc04704d1046634d832c8223155c2ac808081f3289c1d48a6a81ef03dc5098ac7166d03de0798c8f078e27b2079c3c907961662067c28915610236816908503b245c2042c085075e0eac5654085951e0edc5de4083897a1b1a032c0031a8a01942ce8ccb00ca35d40e685f30bce19bc1ea8e1f0626371c17989ef032227d2032c66f199617cc2f383d907ae387c6e383131c0e076c179838913dd000e0418003065e3e1c0018083065e56f403283c107ae53946794083800656f4032807387820062032c0032b7a01940ff9197065e016c00c4065800601946a29057065e07ac8504065800656f4a04806500e600641a893c705960f6c0f591672326453c1dc904480e70cbc70f8d171c0e480401f81d909790196001810500ca0cbc118859c80cb56f400c81e700b70c549e3402d82d200b201fc2050105000e0428003003242840f99200800701cc2ee808500e635142258ffd1d46415c7c1803f06a20d8c82f907700b6000c03e8065113d01f6181921a800702140398f83007e41dc1b1905f04e23514225800300f9019615580652119016e04280731f0600fc83b836320be0d446a2844b00b601f61af909c80b73ff483282711d46415c07c8169008a00c4001805b21324c7c174886d0d3a1a2c21392d880b708741388437049a2134174921b20dd000e751905701f23ff42498003019d00fe0428ea320ae03e47c180731a8a112c7fe8031011a009c011814720ee01f40c1909d007e03cc6a2844b1ffa05a402292d9213215cc112805b0a32107484a403f84d609c413a906520be00fc837408d810a3a8c82b80f900e635142258ffd006202340a3907700ea060c07380e5213a03cc135827520ca0c0c83740f381e6426425290a081e715cc02d80cfa12a12bc850408d810a033cb0b909920ae03cc84e8573086e01cc08d8d4508963ff404684af212a146c87d8752811b021406796172132415c079909d0ae601cc093802b1d4603e46a2844b1ffa00c407380f700f2016c046909481ef0214957889f04ea41da079c0851f0635141af8072819f0214850408d85da566a043c53b2eda2e82042c0f307ae01cc0428fb5019e112a042c0f3011a01cc1eb90fb010a048407b811902da021caf596ba810f021cb5d40f781e60f5c0398fb506bd021e1388275010e00fc44f40f380e63e0c08380f30b5a480400c926e81e7326c0db8e06811b516404640cf83e6468a046c07329ca0dda043d0a9035e3b22042ce8f035e4042041c52b149901ce17f807307ae063c88c81b71d0501ce7c78ea3037e063c1eb82fe80cf174409e4063839e1b1a019d60b29b900b6090804503960404173400d8cde192c0168067078602ac7008083001a358403194cb0a26069c23b803302ed018e33780ab078600346b084931c1a380432585df08ce53942868df10866018cb84849f094a14f404340638cde3694ade83d31bf632ec6998573039a0e5a006c4930cde0f0c0558e0d0c961174233858f1a66018c0f5807329960034afa40638c96177c0318c8d010a14349ce926e810b380432584670a26338c23b8173287a1a9c6fd40838cde019c05583c31c0d019e016864b0cca53bcac180670a1e1124a2c4067805a1994ac194ef0c9a177c22e806701065c242cb94588107143467e865480cf179c6d295bd09721c8ca2c406397f6532a016c551005a19342f385df08ba124c233806309b2019c042808d0a12060c24780812b7a5abc1d084bf264615b40e4818301020e841a891df01060994ade850906c6198c1ea83d701ee033c1be8de0819f1c2438586ad0dce033cb118d3d1b7e330c9669418819f32fc6dd8e1501e6033a07bcd7f1aa2359c6b58d5b07be0fbc691837c811b119c2498063010a192c28a847f011a19345e88368811b19bc1e180ab1c1a490c043c0730ad90216033806309b200b4337845d08ce11ec23b850b010a129404383c301563832043c50b1a3902162f38493097e15b40e4807306a231dc326855901020da41b38cfd1f8a47ec76883d71a3602143fb8f9305fe3a7c44a842f2b663774a7440859a3617cc2f3831118fe15ec7e5855319b501ce0e4866f078602ac00c8c8d286e32ea033c06309b200b42f385df0cde11742498467057e479c8fa84211d3600ac37a91df091e14240398def28f6100c03340738a120724033cccf1a92327c67b81b3286d018e01685df00c611048fa8421281e5c22031c5df08ba3a2c71595bd00c60b02016c4db0bce19bc016817d10e2369c4618d48805b179c2ef855109b603bc03b80790c9a19bc22e856d0392036425c91f508421eac9ce802d0dea14241218369078602ac6998d6121ba338a031c5072d95018615889d6809b113426d8080806715cc6fd401d855601ca009ce0300ce004c0308d5d009a37b422284772c99004e0098d090222337c08e80871bfa018c0a686c500ce))))) (q (q (q (ReplayFast.packedGroup 6 0x104a13ccc4b0c0e0facbfb87b525e608662c88c3e82bf0cfc0a792fa822b00ac011815f1e31044e08985af03023e7a089c279021a045428484ff0cc6044c10c83d70906459c8d491a122fe428477e914f0c5e0ab213cc18124de003c7cf41bd8032058e0079200825b35240de41059e2e3c2c3178105025a3cc40ec8f1c825b07740ed9000820b3c2c78b862f076204b207cd4cb0ac9012e07c8a12802b55b412a81050102096ca1780150122058c02584630dca1052065c0cb149109be13a826f21f106de0db8fb080cb230c0324271a9221ed43ae87470bf61324a5e91b10c862102135d09f1fce06cc77d42698c524122133c4cf0b7a18c2020c041125d00c601a803105721f320d0c267034211a2133ceb91df215cc78f42658ace105204fc7c30f8a1d74348809f2ef9074e15081d324c9094632e8d0b26061e3a126c2b5139908e61da86c6846317ec33887b70d221ed43ae84c90bf25e345ca857904ee10ec2a392a4845b0f24112c19305e908760c693492a3908560178651132d01be33a86770c7618f42e6806f0721081630089c6816702cc30d41eb8ac241d481090ba83ab3d340ea90b883d35a6c9e941e5887e51120f0c52909c9063e0f290db231a426c72381e1031e1b1c0d7844b1dee410c1978f6d07aa45248b08745239216ea0c7c1e521b6426c0c7917a83c3079486d909b1fca06b436341d1802615920a6cf27213d04b684890890c5e41aa07ac00f042e08642a8866524662c6c32982ea806f261c06489b4801f079c1ec8037061a003c0f4812d0af6516400c404380860bcc11640439ea63c241ab8f3e806f0f5c0f381e103d20f641b791b700860954359842701ea05341a883671a9606d4308814f09ca140c7b9914f2336459c01b91a4836b179cbaa414da9ce072ca72920b2ed202ac19340f584c20584045836f087e5cbc0be93290849010e10b83d903d207841b7800f03ce086402182590d6603d41b38273029a1104332414d8b4e179c0d340f58032072ca72857b24160b6419382f31ea60d4c79f404399aa4f1c00c81cb29ca15ec16c82f3064e36f47a9844f1e11003e0f081eb0032538c1eb81e703d20f640e48043029a0c342cc8f63228645748b89121036a03d400783ab0df20f32021c1eb00320d441eb81e703d20f6419f81d106ce1acc2138042806f03d413a803683d7058439783d703d245748b881eb06a20d54a728fda83d707a4710817707ae079c1ec81cb067e18441b391910a8a010e7108f6322864574164814f008603d413a9191230a00de01b8ce880e318a403841e5869a436a096c12d1e8a0bbc7a641d3854600ba0e8c27b06c907362fd84570c2a3d2426485f92f42126424b85750af209dc07a842f0d7d072e00c8168837f0d24b8f41b7af1e43dc1ac9156836b09d41359116834f0b8c27f8664832f18cc867418f83621b1a0c1c0fb0a45018690080188083250449c893f0cae24f49a7800d0026531c930938312661bec49887ad09e2154432e807b236624ec9f197710035003649a89b50bfe00344c989b9136e05dc4d8804107460eb41d9897502d25904bf4812529ae5fac3324041936e195c30a92172fca1ed44d0875d0aa22b94bc6400d937226d400980612e6e01044d087ed2f5e20a42a8841b29ca4d8c006833f029d01864d88935136e195c30987c30f7e1a345b6921702d20e8c429833f06ca16c42d991fb2ba226ca020c9b52e6e4ac49f189a1136601ec2b3801ba50a4cba009c0131372006c02080cd0a065902020c01b002601843d69289008226b40bd951c8083004c00d818302d2250441a80610f661c0c32c866f07020cdc4e58041046a0fac1ae81372b29060e00989d68037004c4eb8183003619ac009955f1282267c303828d08ae275430a940b032e52920c1c013130105c614683ad032619e4215839124d618f43db888082cf19e4047c7ad251210aa00dc0131282004c4c080131396195c1d688810f5a4a248ec842b0d8e1ffc3018169067e48cc04789ac802705c4009801b12ea0b344d08167194a26d20b3c3a3088d006e00d8167019a19ec2bd862102e22b0c933926882cf006c2bd817702e2004c496862312e225e432b9383298e1eb439791b30d064ac4997816712f5006e0b88013003624b4303926112e225e432b9383298e1eb4397928923661a6c94292512562032a00dc171059a470c1d1801b015e26a20bdc1890d6105c6009897f136e274c00dc613059a1ac4bfc8236802705dc00d89b7127e0a343fa87f908ce05c42b186c700261a0c38c85ed0f7e49ac34886f10e2a12ac1c5949d032a1914320833b02d2156c38b85cb0d425f0caf782b7057209bcbee871d057a0b3a009c01b136e05c42b186c7127e0e1c0bd899d0c3e115ca1f85d70e5e5f741e180132ede274a0bdc3c70af6006c4db81710ac61b1c34d83170e3a003498989cf09d6272495887c1163a05a43838d1c82e30e1c1d18d15015505b634187bf0e2a1c6493586dc8037006c0b68d190d8e006c1c3817101560eb4bee871d298e195c49c4171815e1cbc0b887ad23661b7c958857b0d361ad44cc4171a816525c49e40af8cbe02ba0b6c93513260eb42b8940b0f5a46cc36486c7062e4ac44d9401b8c3e05b449a83ad003615c43de86c70cba197c4d986b5134105b61c3943f24be346439780ab2fba) (ReplayFast.packedGroup 6 0x20f41e38872813f01f4084830304fa1194acc405b804a027416182408043008402d89d480431b1c00d83c90042027c2b18935051a26d44db934f0c261eea04fc6c70042006c04f893f1a3224d204fc6c7079205dc1d6816d136d0086018872f004252c400d89d32fba08c4363402180621cbc02d861300365f7436383c90dde1f0c37b80210af600c439797dd034a1b1c1e0801b0db64804a2c85511a6a38846ea8537049638740c981791c2e0be43f187e5085a0c7c95c4021afba0f0419586db24020f6c0da81590041016e018872f0036275cbee86c7137205c44a08101139500c602d8031014a00c402d89d7003605a4bcb809f131e18144dc40a582d6272a04fc9d713aa05dc33683390cb258cc3d989b909d65b4c4e8814b1395016e32f80310036016c04f8337067e05a432c83a9285613e42bd83c90d8e5d9c05d83a90cb2531cbf285fb1369027e02d865f0062006c04f83c9078e0dcc363857b001e0cacbb383db01760e8c1e0867d02d21efc32c868d2fe6029204fc05b0cbe00c400d868104f21f0c0b486f70782516412580cf2402003c1ed832b0e3e027a067c5190036016c13c8169054e00c202dc0310036016c0b480cf0d8e0f2411289b6819f05a432f80d106e20ddc1a4814929ca003c0e0857b078e1f9c1d183db019e0cc412241c193a6184cbb396a9133a273c64a84010b625bf429240d182d20ce44e9865f049607041d1942b01a215ea0e0c24b02d2184cb9b87c30dee027c1ed8217001e3e1c7cf920b019e5154b2a82dd078e15ec14985870625027e18c832b24f615ea02dc9d300620f0419f823f28b20ac49828373001e0a541ed805b0c16027c19982e504e60702158c519054f0f040f492008173182c7ae937901720a9a156c60b26f21a3c01742a7805e050c35442319a3226d2068d767133a5aa406889ce814b531c4da409f85260cac1e0805b1eb9010649e80410c261abc49a40318062275c4e997370f861e1437b92f30ff21fd4153801b1392600415a8169139e5164106824b0af60f1c3bb403180360a9c04f82ad13962754303828d075a153c3da86f100621d743c286f725e6029415a89d1046215eca2b820d0b621ccc0b442318c0e5a1c1e282b10eed02964e589d50ffe05dc3638231133e02944e882b58cc20ad2052c9cb13aa05dc18b857b0636185cbbf80a5131d0ad66859253056312740b442ad875a153c3d691b30c0e197c2b880b10d925cdc2cd87211335027e153801b013e0eb432b89c7194a272a04fc01b054e0a3431e89d713a6184c3fa81772e6e1fe44e4980102d21efc38a82ad269e19b431c87c30bb2114492d87c50c6e146419f89b703a25b34bd082cf0d8e027c4ce854324020dc42608665001e1c8c8668e2b078e15ea156c39107463452153c177127e24f44a085fb2e6e0104266809e852b263435b89b68513515c4e742058bf6081200dc177130225fc4be85fb003625c49308974803725d44be897912fe195c9c186fb298e1eb432e872f236625ec342801b0d0509e641787bf0752506c95e91d0845f190c31f91b481ff0a9411494dd275603fa10cc28f078e188433f420fa4b61a34546420183f61b1a0cac3af0d8d02964eb89b927061eb494487b50eba1bc43ff8941002606544c0955f0c0605a434280a5096e26b2052c94113aa275c18b857b033a32cc28e9201098216c4052815b00a251b498841958f5a4a2403d820f1359052e10087b70d221eb48ec92890f6a1d743a392f308ce27544eb86010cae15f43ff87fb02d605a44dc81cd133e189420883f513025e5c19c842b0d8e5d9c2bd861702965c5c22c8195098e086433285b12d321634318822f099e1c5cbb942198d6615640889141120d08064ea864913ad05ae4ea810182ee0f041a887ff0ff6275c9e994af067e08a4bcf93830b6216f42df87b70cca1a442a186110a1215dc2ba8de1020243b2094cb7f02d62e0c5c08b7b27ca2ddc342812917022e0ca63865716f905ae5c18b81142a25bc1298b7a826b0d1409a415f98960cfc0af83a307760f044dc8ba5156e181c0b582012fba304404594930f6a1bc43c2875d07ae0dcca2c8c4904960864622866124a630fa10ccc4b0c0e164c12c96f90636067428e8cb30bf2130405285b117da5e0c3328edd2ded08060af83bb174a26e462583c1156e0a343038a4f2fa21bc40a981a507460f5c90082011a42080c61b4201867e112c1b4822905720294209856d1d9905ae1ea815f888e26e40af8ba5278e08a419f8c4b04022adc146940d0f6a1bc49da831902d60f6a100cc4b278e08a411f8c3f2f3e16c40b183db06660706088866482d7003c1b9415f974a4f4c09b93c70452057c19f835111a2312c46a8a4f13720ebc0c581a520fa34cc839844b1fea05ac10c8ab7187e485c3da87ad0f6e4bcc8ec86d12d3223fc1bf882d086a1c3c58592110656080483489e7038108661d7818b1a660d44303828d2fa21bc4be393b505720c6413a80a5242210cc308869882bf26e46258c3f0cae312c13c8c370512121c5d283af182231242fd835111a2235433887b50f6e1bc43488219045252bc9e392fb02be2adc1ea850b1c9a378414697c31e9615142a392108433312c62485fb0ce21ed497983eb043109e619f8c4b0a1a4f4c1b483c104522adc13c8657187d0a2619f923300ca)) (q (ReplayFast.packedGroup 6 0x35dc029805500b2015c0b083db21824d94ace83a300e6434c2d2802b010221142cc88371066212440d93350cbe187c15787c329865b0c32c8384810342e4040883106362432040d0b9078e208418d887c805700240f381ed002a49342fa8230802b004400480150056079ca01406383da4d32015c0472162004400a95491d9e0124892800900564d3498f876b2702419c89385190a5e06bc894857300c6493445e819310e500ae0238011002a5524767800900a601540e481ed20ce06bc10586d725a60584015406380a60164380402b808e004400a95491d9e0124892800526ca448caf8912714fa1bca00ad459008e00ac00480152242079c85881ed20ce006402fc171033100ae0048161002b01240239125002250bc76780152e2a009c04d809d07b2478488b830f28fe07f42cf96472246122c89591270c5e030200ac015008e42c48908011285e3b3c0c29067035e018a00ac04721624484008942f1d9e01248928009070e0a7400a830f03fa448c0159067025614c4a3d91270bd244a42b9817e805706bc0cc4015870e011c8908dad002204ec9a083070bc2419c948805f0331004602381c1023a0044833801501c64484015886f100e063400d402b80560404405402b808e0e2488e81cf07ae42c200ac04700220704833811d0012448401590b103ce005403383c5032620e2015c047002200ac88e91210092449425484b10382419c08e8009039e017c0cc806702c200c2033c803078e206202fcdad035e0894767402b808e004489081c120ce04740048389002a42c40d88198802b16640f3880707962222008c009002a038c06c80df002233540aa815b0055004608e80150012079c0e0801102c24f1c97d83c1006256f48d1850309ca01766bd8d49035e327a008c00929ca00540048161002a006406f80d901c600240f381c90382002c029805500b201240aa815b0056013c25085c523ea00442208f0d00ba3e947d98fed1fba082c2c5862b07e10176003805300aa019c85c90c1260e017a008c00700a600446de8f91272e4162008c011000e014c8608fc9082e5642008c05d0022443c88490ab221a15cc975405d80a6015c7a08fa4809f425c8af8fe10022442a015c25904be01440408463089a013a00ac11d0382002400a969b00564bec02e826101c90176004969b029a017446a885d01c2222202ec045008e0124121897b10d221bc30c84eb00b9090e1e4908f1b1e064c428414da632011c0248807102620244058819100a203c19c865909d6197c30c87a081c3064c6de409f808e012440c888b101d00ae10f827b0486053407080090382047400a809f2d360914a5f802b04ca1aa490542658012070408e8015013e0f5c122c0092d360f6c16a801c829b00240e0811d002a5a6c072d56d003a041c72794be813f5a6c08483031c9e55b4a5f801d9d9a00c200ac1c10012119404f80e5096214d400e8d4909ca00542068cd4802b070400e800920f2027c83880e5022a056400a8ea50942426c207805300aa4184155814d020e3594852862f065105360e0809f003a41c4004811502b2005475290610556423c6a480e509420dbc08e800500ae0f6c10b905905d2096c0a694aa803b002407284a1096204540ac8015013e11941b7811d003a10540708cd51c36090610b823f80a601548a1915d1dde44142d482ab0651007600480e50a5e128408a8159002a027c1b7811d00aa51f410f81bf042e450c0cb90cf220a00747774217801202940be839881cb002408a8159002a027c0e08049212e46248a28ef3042e0094a3e821f037e039486b910b0216073c1558d991001085e0248009022a056400a8ef30382425c04f8465042e194429480e11c36199210bc0490012457c71c846506de14e427282c91fc206cc008910b19aa18a420641ad808e01244bd888b111104760e092ad042e19bc1c381c10012011c02482a1035a0474890912520ce42c40a68198835b041c0f3970f01c904760e08217023a0f5425484b1035a42e4118c66f00120eec1de822529ba539475d90ab1d9a0aac3e741ad8382085c150811d0cde00240a681c1042e0a8408e83d5071e12840d682310b521fca118c387033106b684d90a520e218bc3f9414d8952128425882251d9a06b4091844b035e037c132808b029a15cc84d4225858e56f20d6c4a109623b347938efb1dee048c225857301be0994045411d83820e1c0048049212e462408e823121ae06640d682251fc24dfca724231820e079c425924c8333014c02a81cf0331047602481c1212e0e1c004805300aa0d1c9328297023a07240f390d7044a06660cc92a7041508960d795bd1de5085e8db81c1801206f60f68588830b06ac004417f88d6223a0a5ca27142627ac32c814a82f72f045d687af166d05c61c3803082274ac430c87bf2986083c3ec4073877a01cc018403b807600c43378113007600c400794d8807706f42b6803b0cde044e0bf94d8807706940c2821b021a041c985811307b20f5c6ca92ef03be3df427d85070aca0b8c01d833f053505ae34b86d282970eb496a41499406287c39989dc81a328c45198a2f01a228d40bd8f7481a328d450b8a330d8e0ebc068410183221b1a068cac1145d033e4f98595147901060208932817719bc369867b09c901be90c806e806300c439740a591c6) (q (ReplayFast.packedGroup 6 0xcc01b8a3f14d2531c32b8a5c808f2b0c00a4037806e27546158c650032005401986010cae4e0c0fd87ad177e4a2425b94e2806f00cc00a8037135200640238ac1090e2e5a023c019002a0ebc1db8b9726fe2aa201bc033002a531c0578657138e005401994c70746195c1d78bb1002a00cca6386590176072a019c03700660b345d0403398920e1c01984132fba230c52589b50792021c69a4033989200545ad83a900661614525403380661eb48d98219160e1ad40234037989200dc4da8015090e2e841d78c0d00661eb48d9821928b2166c1308b06808f4ac4620403796b6303400a8c490cbe00dc5d083a90b0a1f9c0198a4b160e1eb48d9859b266a0c5c5f44037989200545ad86592962111c55983a30f7a044c3108c530b2a2c1a019c015242e30ea015c01517621ea452e4023853e1a8a00acc6f13a6008c5de82cd0029008e62c8c47002a007c1e4826d14cd005600a8b2118de1884614802314ce197c1e5923f0f7e496c4e98713188d008e0458c470046274c6378c29002a2c84310801914ce0634b9c402398de00544e98487177a49f400f4015985200545338c6f00462dc4623822d177a165495682472ff1008e6378c29041a31a4330801505fa2ef419f8a670792091c91f87bf0e2a008c0f483728047274c1e091bd159500566148015041a008c5de8c6f048e274c92587bf24b6547c6234023a74e005600c89d280270f640118015006213c4015801302ee1544332850f07f24adcbb894eb261a5f74055402b802a006c018802307b205dc2a886650aca5cec97f90cd261a159c1c480852ab200dc7ba815c802b008c0cf802b002a15942a88141258657a200ac02729b6004c27b83f7002a53ac244402b805600cc087857a8067008c0cf834f005613cc1748e2d03a204941df9137006500ae01183d9005500ce0b48147036d00ae0e883e880470cc4199811124b2199401884f109ae1a1439187de803b49e43ef401589e2102c0904011825604cc7c3960306ed002e0f681ba80131964138400781ea00c2002c00900220054015807d000a018ca01938106de4994005800707b5002e7108cfb00ce201a003c015001200ac008800506de4e0403192650ed60124003800b0a6a02948c4400b802a00240158011000a03b401280eb00ee098c98f806306de4e04932876b0066150c03e942f1d7e14e41c785a500b60902003c015001200ac0088005263e500c031818f06de4e04932876b0066150c0248573032e085c86b4005802a096c00280070ca203340c280050066150c00a825b000e194429c8115005e0f84015801101ce042cb8a8519008e0984a17800b00aa4ab40c7801d013e06b41e4819311a90076752909320b211ac2b994e0800f00540048005022a1464023826106de00cc015805900ae009c04c81d3013e06b41e488d503264a7c83c4005802a098412a800905d20044015807d285e001c002805700925a6c00e80270046026421294bf1d9a45147f08ef322be3ad4a3a804f054a0d44124401d801200acb4d8011285e039cb8a807527d24ab400e4047802a09840158011009246240238423084a01e4b524047802a09840088049231248347108009061600ac03e942f0a3214d42728047004e58c4b23840d047d011e8c28011005650bc7778049231200cc2a1800b00aa5c543f8918d032e11aca704033805600540088009009200cc1b7804700a6017c29790eb29361daa02fc0491fc2457c02f8049002200aca178ef3036606e484b963921ad017e0248015000e015ca3a83572416442a029c12305be51ec71c4047801200cca72801500124594008802b285e3bec03e914d0066001c002805300ae031c7f3804728ea0d5c88794dd054a52ac05682e925a6018ca018f710dae427c37f8f14808f0044015942f07ca58e4135403380560054008800900920dbc02380330ed6098445f90eb1ca21392023ce39233a0bdc0f096aa806714bc7288398805700ac06b801506060ba400481e700a60154024815502c20954130803321ae42e486088c503ca4774970403380120054015825502aa035c0198edd05a100ce0198009002a00ac12d815b01ba1a94aec403380120054015830305d207b40e4805300aa015c0248047212e3bcc8af9145035e082cb2986d9054a0aac38680332215011e0e4800903da00ac06b801502aa0954181805f04c205841748011118a079445f807320f2011c77040738392014c02b8073008e352427280191e8101ce02980551dee3c0476c862f25c1011e002805300aa011c02481af240a1b5436b86cf0d3e4b4c0cd83d10f2e02b444586091136498447e405f80a6015c039402b80560044aa4800903da072400a80550092058402f959d19aa563484b8ef3221645140d79205240e2a9a02fc00900560044aa481ed0392014c02b805f00e7423c777915d035e3d0202fc00902c200ac008954903da012403990971de606bc02f40738012058400a802b002255240f381ed0b8a01cc03c841d07ce00241b781c900a6015c3328f272d0a3d046f240738012058400a85c504b23b74332402b8022552400481e703da0054029804921ae416475d802b04fa042452d80e91dba439c860802721c205540b096831ef6586c38590d321b64b4c23583d51eee57ba015c00903ce42e400880150092435c86795491d76) (ReplayFast.packedGroup 6 0x1c0bb801b02d2007c00483a9136e00ccbcb40098036007c004919513ae26e433c808f1fad002619c85852d9a0e32003c019039600c400d80370746010c2b38177002a0024003857a80130ce405389d7133e00244dc4007806e0064018816100860f0c00a837300621ad40b085510ace032400383d5054a1934329834906960074023804b00f2035c20f86f503e9012e2ed80310d6a0ba40b08551000e479c025830b09ad012e01881770ace07240fa839f049e15940d0404785260c3c192824b131e59b44c54043803200c4003816103ee5f842a882d6806f0064009800707b500b62bd831b127d008e567831b1649007e011802d05fa289c00f8a5f0c02195c100815e805b008c01b802d14bd00de00f80150046284ca4687ad23b20b345139195008500b620c801f002a008c5098a4f291a1edc34887ad25121ecc3a687b50eba00dc53280470c4a17ec32c8815148615b427593370ef6547451684510b9e099c01686310e6638a426089eb07d612ecb54860b2ada5c22016c5b10b7e5bdc33283fd0a86147c2ba802d0aed011e00f8023149e284c32c80d108ae011c3b287b50abe19d40c483a3236e012a023c0d10d8e008c5278457003e00dc5328a13274a014c3d68a27251252c42ca92ab13d6280432183408087008c5098a270672012c9e4802314260ce41c3803714ca007c0a580b52d52280201bc015003e008c527857f142617eca4687ad251200dc27586612a3a078c0c486b1144d00de0118a431426008c00f86590bf6293c36381fb059a289a011c02305fa00dc50d80230086007c17e801508e24bcc0238a190dc6195c50f404780460e8c9e3822905fa007cc0b85b12d32287a021c01f05fa02bc92f820f14321e543df92b112f65d5c10685b10b32287cbcf8229295e005465989dc806f007c01b80430d8e2b044fa804f0f91010e0ca801e806f0054011820d003e17ec3639493075e32945608a49050a28da011c01f006e19640118043008e3c4c50d86751a1e1ed44fa92f32d52515c4f085b127ba291a027c5fb0029011e02380430046007c01b86591e2652d2023ca490087008c00f80370cb2531c0238043074a19d410787ad0f7e4a249589251009e032c00f8659074a19d43da92f301a2515c2d8928513be4f7451d404f803e19641d286750f6a4bcc0278d0f13b227c42d893dd13f1013e00f8a192eae16c40a44043806e008c027801f00862b043634043809e007c32c80430ce21eb48d992b1008e0344a638a1912f65d5c20d9273002a16c430980692492287c905805502520c647dd8451066a50041f581150429013e11c801e8087007c2e485cb04720152011c0370832007ca58802301a2010c00f865913c2181c1d980b10cba07c400a84c90339008e00f80370d8e4e943d691b30046013c06a92b11491013e00f80370d8e4e943d691b3146e4ac4925862103e1008e00f80370d8e4e943d691b325121ed437b83b5296219bc32c94c724a24ac40c492ad236e49341ea85eb009e1a5c067856d13be188400a94d90f1203fc225824b07ae008a027d2b113f602a4bdd4047803e010e11c925e806f00dc00f8083006e1b1ca588126806f282400f8419141a485c3d691b30cae00dca63925f2562281c0689285141d00de4f68015141a007c2fd87c91406188432b92172fca1ed4503875d2962276c18d8cb30bf216c42d985f680470a2c9838d8f0086031cade82fb1b3606e4791401f949a00dc0238a25145610645358015009e1544332801f0dbe4ac44ff8a6304c206fc31381150b86008c5ef401f944a29ac3df925b0d8e034c00f8ac52f3a27a499283a3074e0344149832b142213dc05c404f94d6184c520836b0d8d011e5268a6b002a184c16686b12ff2290201bca6b08320054526845509c248ec5208037059a289201bca6b0eba527c309977f04ee17f4266873f2f2a1154334803713fe0974531857f25625dbc04480bf295500de22a8669078e0a3c1178a7e80670f240b6402b89ea04d2002c0051a95005e00c829a802b00cc027802b008e1eb49448015006e2754169818d0f6e1b4434887b30e061ed4979890d1212316c10192c5245613b42af855d038607142bb843701fa1354632845b0c76191427781730e964e1435d801711fe04fc115835a809f005402783af00ad013e027805780562752027c04f002a0edc0159802809f2efc015c037039200cc00a804f00ae5a5493587b7270600aa02bd4b10066005401b804f031a015c3ba93d480af00dc019804f031a0054b4a877524d64ac43db8c53281a1654538404f938e00dc00a804f00ae15ecba693d480af0e8c01b81c90066470c00d81a5006243941e481931a6a104a027c015138e195c10280370392153433982fd29621eb40b4893d23665a3c958824c808f005490b8c64806f00dc02797dd008d014e22b83af032201bcb3d4047806e013c00c89d5003205a42a88047003213c40298014808f00cc00a85c90b9618040238b6918ca01541d1925921c901569d1820f0f5a1efc94486fd0cf9014e32c8033002a498433887ad23664ac462997711335013e00a80330832013c10787bf006e29a492f8683256203445308053250a27f2029c2cd006d013e20c80530f5a013c5344053802a4e0c52e404f874600540199289236649443418189071246dc5114037802a)))) (q (q (ReplayFast.packedGroup 6 0x5f7400bc00d05fa0082006c007296200342bd8169002e00b47eb87ad236600cc003973727aa007411b4033801a15ec0b4802d12825a2c4e5400d800e0034019923907aa004a019c00d000e00d414e8169002e00b47eb87ad251207444dc8033006e06241ce83470d7900de915807b131d00ce4dc856d135a12dc019400d806a05dc3ff87fb02d2005c0168fd70f6e1a443d692890f6a1d743a380c9133e263c0e6800c806b001c0168169002e3f5c3d691b32e6e0b3411b402d927e00b401a8037139205dc4eb861302d2196c11a80390b620c74264899d25624a144e7403993ae05a41288288806f275c01a802d0c2624fc9a781690f864bcc3ae89c91a1609744e74035805a001c4eb893f002e05a42bd80370f861bc401a4037a7aa0072016c9d7127e005c0b489ab2e6e1f0c378802d0af600d601c89c8805b001c2238007005a07241eb83d503a215b401b968d006a18a47258647099500b64d5801f005a0f541eb9239006f05dc4ce84c913ae26acb9b87c30e8e26dc2b4845709c6045c0c480c7030500b64eb92910026062401e4017800e0e8c01b803b0262005c4d597370f861bdc3ae91c3005900f691c89b70a962672016c177127e184c9a7857b005a17e4bbf8635133a2634260845d007a0f2c00f8013069e1b4c91291b707b607441ee946c807b32443bb403ba962001a01bc007074605aa00ed221003d005e0b483b3000e52c40204009834a000600e801f01f600cc00e8001002e112c00440358066005c00e8541003d00ce3588017006500860108006806700c42098006803b00741eb91b6803b001c000801708963a1a00bc66f0c96001c00e801719f6007a00ec66f003900ae2b28064803b05f46d38d48802f4c2c70981450a26144423b85648003007400b83d927320004003802b003e02cc08385dd1bde0d9c1b6928b079e15941fb82ad068500761eb8016800319bc00f924d255a178c2f58017000202ca00dc3c1077a001a00bc3e303ee007a004c32f1d99001e00381a5000e007c00d8009002e33ec19780fa802f002400d8007002e539400f801d065e0c2200ec01f0c9615b42b785510a7a12bc65340178012001c2b6882905221592004c035003a00cc0048016803b007400d800701f6007a01ad4e50036001c00f801d06110026004801b05fe1594004801b05fe001c23b95950ad900ce00e801b0012001c00f864b24ae01942b7856d0aca1544653853d1d16539408f401d803a0f0c00d8009000e00cc2ef85e70be6192c032805d0ade12942b684af07aa15942a8853d05c20054b8494e507f2040c9058283092100ce00d8009000e007c0198ecd29ca0f8a019c0070066005c252856e802f002400e83d5003616ac111827504ae00541e182a5002e001c00f81031cfe360c33182bb00da10dc01a82030e5a00fc08d8e8904220dbc1bc40338012007400183d507860a9400d8017000e007ca728509006614340f5853f11ea12cc0ba8d8304ea10dc01a82030076125401b403b962e12bc2b74037886e187201ac009000e007c02180370316236446e8c5d23aa4d4a019c5b7058a585a00ec01b002e0024003801f09365394154813d003a080c02180370792317200ec01f209e35840ed832f1e69006e00d801707ae42147068009000e007c8b8808d03b653947ad832f03bd006e0039399250e00741eb80330036145c985891306e6194c2aa856c8067005c003801f1a6637ac07981528037001c00b800907ae007400a801b07b200d403f8032806b001c00b83d7003a005400d928727320f6400f810d065e1a5443d8165053244547f5803d094639ac16d843704ea03dc079861d226600d4488856b110900ce00f8287047603c473d839b038e10dc0bc80f701e6187442489151086222200ec3d7000e0024943939907b2005c00f801d261621e448984a503021d84251803b030e07740ec8f24803b001c00b8009002a006c1ec801f003a041c2ee821b10f6059477f8033047639ec21b8187008a0e6c30e80f0807f01149094033820e21ec19796190c9614f42b6401d800e005c004801500360f6400f830d29ce007410d926f10f6059414c91151fd6041473582db006600ecbba9768807b407c83981d71e9d00ee1ec94e7036a57d4038856e806710dc17485b51cf60e6ca6e82750ba600cc760401d800e0f6418681b50012005c00a801b05d201d4077810d0b6a537403f8287047603c473d839b1d8210dc2428321003a0a642e98033a6a61c44b07941e803b04bc1ba401b87b2007c01d8def0a5a041c3318104802f005400483a3000e007c00d803f002e15bc0964017800e002400f801b007e012c0558b0f04061d7c6909051008e0fb400b401b961e001c00f80090096007401f83d903fe02ac1d1875f008e182cbcb803d263a00cc1108b9909e21544332804f003603e4230404f9052351403f404b8096134c5ae404b876a0e9c5d1403f803e062c0c6803f076a2cb2023c129075e0e9c59f4043975600de00e8009000e007c01b8b9d0b0a30da01bc01f165e1ea45b3401d8012001c00f801d04a6005200ec007003e00240c6933b002a00740b39496803b17ec99d818d110a2eb44448b371fae080c32c87b50f6e05ec552821d25e61b4426784d11736070c09b8139176a56549f683eb0466320a004c0090029006e051926e8013) (ReplayFast.packedGroup 5 0x6419f83d507ae006c1d1801506e24c1400e84e5004a414c8fd8d1d0bde069c97f914f0b6209fc260804d089a171c106885b0c621e543c9925b0d1a46cc33b80232496303c5cc979d17c9009600c85031a390076136808b003239540be833f260a007408585970cca142468e401d82fa369419f930503f206d468d80291a3a05f423b846706a20d8c2848d270cca38bc13f85c51c3601348f48593009210a41bd8de51b9639442a394e8802f000c1368019067e0f5c00d837106e64c140f981ef003a005c2b490631a3a142428686651d8e136c2cb401789ca0cfc2b480170cca09fc2d18d1d009a140c65a401d80320cfc136808b06e6056c0f9930506e2005400183d507ae006c2b4801d23be01e403b84db004a1394279802f002e097c1594025836a3a2c2e295ab00a2108200ec569004e009405b80952082004433280170cca15a42ab811123f6347426385090a1610846ba820704120e4c6f08e1f1996371c72c8f6725720bcc2dc4017867e0b2468e401184e6386a001c01304da006419f83d507ae006c00a800300c2056c1b8801103de005cb3a80c5018601dc0128097012a0cfc2b285692082098c31284b9003a17142728e591b8e18bc721401d8c96168c0d38982802f0cfc2b283511a365aec17f889f04ea0d8c2b4906309ca053c0d38d270b4609a4b5d837d0e1e0bfc325850509fe069c0ab85c502f23d9c908958b085a4662008c0110032159400b8e5509c9005e0fc815b0352028437a802904da022c00c833f0aca192c00b84dd02324c240d3844d1c361714312948a802f4bfc33182c9195d000e00c8565000606ac9004011abb25a840fc400f800e006400f8005839219bc1a380050002536401982e2800b536409581c9000a19bc22383d70896068c00683470cde024c1bc80bc800b19bc00b800f29620d1c00294d7236e1b4c151801129b2007401086512d090046006848700310016358801329b248f4a5883bb0f125374337801329b211cc22586b1025600341ea8347001e005c01682e304fe168c01880332612001400885a11a0500ce299856c800b360c69b816f003e0754109823d07ca00141379296806306f4a6c402d8cde004ca6c84730cc900462b2847d0c59003e008800f00c20032008c3d70da646dc00b9399002250e2009c3bb0025008660183da803b207c9f44017a55a470c00680172d1a00742ca93a70cde53641eb8473247a00849f494ef0cc9007600b856f003a15b2010c66f0646036c1ca8380803b18a41ea85510bca392c0de84af02a1005e9d380138032003600a8017003a00c4337800d0776538c00993d324020fec1ed401d801a)) (q (ReplayFast.packedGroup 3 0xac2ce84f7302e05140a1850d00d601347638011012255b4ade8227005d00462f885e7194e12e2005c00300320f6c00593c727a60cfcbee945924024c142b4821f03e6056c0f784630022004c34984b90886193c2e240138cca069c284859c8023179c18281a680170f6c9e38281067e5164982821f001607e46d481090606155c0088664801748049e39459043e0cfc98283db1076002c68a9645228200842e185570cc9000e0098003003e0014003833f00360dcca2c856f0ada14cc27281590a6e605c2ef85e70be200ac13f804d097256f4b6597090a1a3472009c003003e00140044003802e000c009826d0116) (q (ReplayFast.packedGroup 1 0x3c002800327a6060417e8bfb26160694000856f0ada13c427285df0be200ac21c848c800b000c005801f000a001c19f93d3001206942b7856d0826) (ReplayFast.packedGroup 0 0x34007800502c6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32118 : (runProg 6 (evenMask 217) (s32118,get4 s32118 0) p32118).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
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
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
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
  have Z181 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z182 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z193 := (m.upC 4 0 [0, 12, 36] (by decide))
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
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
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
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z310 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z311 := (m.upC 6 1 [7, 4, 38] (by decide))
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
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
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
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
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
  have Z727 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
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
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z755 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z757 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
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
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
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
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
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
  have Z1076 := (m.sepC 21 (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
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
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1152 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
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
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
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
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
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
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1417 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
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
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1576 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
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
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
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
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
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
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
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
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2445 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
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
  have Z2636 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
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
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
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
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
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
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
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
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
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
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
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
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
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
  have Z3911 := (m.poolC true [25] [1, 2] 1 0 (by decide))
  have Z3971 := (m.poolC true [62] [1, 2] 1 0 (by decide))
  have Z3977 := (m.poolC true [13, 21] [1] 0 0 (by decide))
  have Z3979 := (m.poolC true [13, 21] [2] 0 0 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z3987 := (m.poolC true [13, 25] [2] 0 0 (by decide))
  have Z3994 := (m.poolC true [13, 28] [1] 1 0 (by decide))
  have Z3996 := (m.poolC true [13, 28] [2] 0 1 (by decide))
  have Z4008 := (m.poolC true [13, 38] [2] 0 1 (by decide))
  have Z4013 := (m.poolC true [13, 42] [1] 0 0 (by decide))
  have Z4014 := (m.poolC true [13, 42] [1] 1 0 (by decide))
  have Z4015 := (m.poolC true [13, 42] [2] 0 0 (by decide))
  have Z4017 := (m.poolC true [13, 44] [1] 0 0 (by decide))
  have Z4019 := (m.poolC true [13, 44] [2] 0 0 (by decide))
  have Z4021 := (m.poolC true [13, 47] [1] 0 0 (by decide))
  have Z4023 := (m.poolC true [13, 47] [2] 0 0 (by decide))
  have Z4024 := (m.poolC true [13, 47] [2] 0 1 (by decide))
  have Z4026 := (m.poolC true [13, 49] [1] 1 0 (by decide))
  have Z4027 := (m.poolC true [13, 49] [2] 0 0 (by decide))
  have Z4031 := (m.poolC true [13, 50] [2] 0 0 (by decide))
  have Z4035 := (m.poolC true [13, 55] [2] 0 0 (by decide))
  have Z4041 := (m.poolC true [13, 61] [1] 0 0 (by decide))
  have Z4042 := (m.poolC true [13, 61] [1] 1 0 (by decide))
  have Z4043 := (m.poolC true [13, 61] [2] 0 0 (by decide))
  have Z4045 := (m.poolC true [13, 62] [1] 0 0 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4047 := (m.poolC true [13, 62] [2] 0 0 (by decide))
  have Z4051 := (m.poolC true [14, 21] [2] 0 0 (by decide))
  have Z4055 := (m.poolC true [14, 22] [2] 0 0 (by decide))
  have Z4059 := (m.poolC true [14, 25] [2] 0 0 (by decide))
  have Z4067 := (m.poolC true [14, 28] [2] 0 0 (by decide))
  have Z4087 := (m.poolC true [14, 42] [2] 0 0 (by decide))
  have Z4091 := (m.poolC true [14, 44] [2] 0 0 (by decide))
  have Z4098 := (m.poolC true [14, 49] [1] 1 0 (by decide))
  have Z4103 := (m.poolC true [14, 50] [2] 0 0 (by decide))
  have Z4114 := (m.poolC true [14, 61] [1] 1 0 (by decide))
  have Z4115 := (m.poolC true [14, 61] [2] 0 0 (by decide))
  have Z4117 := (m.poolC true [14, 62] [1] 0 0 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4119 := (m.poolC true [14, 62] [2] 0 0 (by decide))
  have Z4123 := (m.poolC true [21, 22] [2] 0 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4135 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4167 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4171 := (m.poolC true [21, 50] [2] 0 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4175 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4187 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4211 := (m.poolC true [22, 38] [2] 0 0 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4219 := (m.poolC true [22, 42] [2] 0 0 (by decide))
  have Z4223 := (m.poolC true [22, 44] [2] 0 0 (by decide))
  have Z4224 := (m.poolC true [22, 44] [2] 0 1 (by decide))
  have Z4227 := (m.poolC true [22, 47] [2] 0 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4239 := (m.poolC true [22, 55] [2] 0 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4247 := (m.poolC true [22, 61] [2] 0 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4251 := (m.poolC true [22, 62] [2] 0 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [2] 0 1 (by decide))
  have Z4283 := (m.poolC true [25, 44] [2] 0 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 37] [2] 0 1 (by decide))
  have Z4377 := (m.poolC true [28, 38] [1] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [2] 0 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [2] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
  have Z4395 := (m.poolC true [28, 47] [2] 0 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [2] 0 1 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4407 := (m.poolC true [28, 55] [2] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4417 := (m.poolC true [28, 62] [1] 0 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [2] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4487 := (m.poolC true [37, 47] [2] 0 0 (by decide))
  have Z4499 := (m.poolC true [37, 55] [2] 0 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4511 := (m.poolC true [37, 62] [2] 0 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4535 := (m.poolC true [38, 50] [2] 0 0 (by decide))
  have Z4539 := (m.poolC true [38, 55] [2] 0 0 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [1] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [2] 0 0 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4607 := (m.poolC true [42, 55] [2] 0 0 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4617 := (m.poolC true [42, 62] [1] 0 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [2] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [2] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4641 := (m.poolC true [44, 61] [1] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 61] [2] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4645 := (m.poolC true [44, 62] [1] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [2] 0 1 (by decide))
  have Z4665 := (m.poolC true [47, 61] [1] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 61] [2] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [2] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4673 := (m.poolC true [49, 50] [1] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4695 := (m.poolC true [50, 55] [2] 0 0 (by decide))
  have Z4701 := (m.poolC true [50, 61] [1] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 61] [2] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4705 := (m.poolC true [50, 62] [1] 0 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [2] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4717 := (m.poolC true [55, 62] [1] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4729 := (m.poolC true [61, 62] [1] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [2] 0 0 (by decide))
  have Z4733 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [13, 14, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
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
  have Z4840 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [13, 38, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [13, 38, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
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
  have Z4904 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [14, 21, 50] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [14, 22, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [14, 22, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [14, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [14, 25, 50] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [14, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [14, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [14, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [14, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [14, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [14, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [14, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [14, 49, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [14, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [14, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [22, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [22, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [22, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 38, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [38, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [38, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5914 := (m.poolC false [29] [48, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5960 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5972 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5989 := (m.poolC false [5, 29] [48] 0 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5992 := (m.poolC false [5, 29] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6016 := (m.poolC false [5, 45] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6020 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6036 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6040 := (m.poolC false [6, 12] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6044 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
  have Z6064 := (m.poolC false [6, 29] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6072 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6076 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6088 := (m.poolC false [6, 45] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6092 := (m.poolC false [6, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 29] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6220 := (m.poolC false [10, 45] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6252 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 29] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6280 := (m.poolC false [12, 45] [60] 0 1 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6309 := (m.poolC false [15, 29] [48] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 29] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 45] [60] 0 1 (by decide))
  have Z6337 := (m.poolC false [15, 46] [48] 0 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6361 := (m.poolC false [17, 29] [48] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [48] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 45] [60] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 45] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [27, 46] [48] 1 0 (by decide))
  have Z6524 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6536 := (m.poolC false [29, 30] [60] 0 1 (by decide))
  have Z6537 := (m.poolC false [29, 33] [48] 0 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6540 := (m.poolC false [29, 33] [60] 0 1 (by decide))
  have Z6541 := (m.poolC false [29, 34] [48] 0 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6545 := (m.poolC false [29, 39] [48] 0 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6548 := (m.poolC false [29, 39] [60] 0 1 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6552 := (m.poolC false [29, 43] [60] 0 1 (by decide))
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6556 := (m.poolC false [29, 45] [60] 0 1 (by decide))
  have Z6557 := (m.poolC false [29, 46] [48] 0 0 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6560 := (m.poolC false [29, 46] [60] 0 1 (by decide))
  have Z6561 := (m.poolC false [29, 51] [48] 0 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6584 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 45] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6657 := (m.poolC false [39, 45] [48] 0 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6660 := (m.poolC false [39, 45] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6664 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6680 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6692 := (m.poolC false [45, 46] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6696 := (m.poolC false [45, 51] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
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
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [5, 10, 29] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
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
  have Z6794 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [6, 18, 46] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [6, 30, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [6, 30, 51] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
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
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 29, 51] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 45] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 45] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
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
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 29, 46] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  intro h46 h47 h64 h78 h91 h95 h96 h106 h109 h114 h120 h124 h128
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u27 := (R u91 Z1341 91)
  have u92 := (R u124 (R u96 (R u91 Z1427 91) 96) 124)
  have u32 := (R u96 Z1606 96)
  have u42 := (R u106 Z2136 106)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u124 (R u121 (R u106 Z2975 106) 121) 124)
  have u123 := (R u124 (R u121 (R u91 Z3029 91) 121) 124)
  have u60 := (R u124 Z3052 124)
  have u127 := (R u128 (R u124 (R u96 Z3297 96) 124) 128)
  have u126 := (R u128 (R u124 (R u96 Z3303 96) 124) 128)
  have u112 := (R u128 (R u124 (R u96 Z3309 96) 124) 128)
  have good : Claims4 f s32118 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z4051,Z7186,(R u1 Z5 1)⟩,⟨Z760,(R Z4936 u127 127),Z760,Z760⟩,⟨Z1782,(R (R Z5748 u120 120) u126 126),Z1782,Z1782⟩,⟨(R u53 Z2758 53),Z6552,(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R u68 Z174 68),(R Z4414 u126 126),Z7357,(R u68 Z174 68)⟩,⟨(R u68 Z1008 68),(R Z5084 u120 120),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z1967,Z5974,Z1967,Z1967⟩,⟨(R (R Z3234 u47 47) u64 64),Z6743,(R (R Z3234 u47 47) u64 64),(R (R Z3234 u47 47) u64 64)⟩⟩,⟨⟨(R u4 Z352 4),(R Z4705 u127 127),(R Z7528 u47 47),(R u4 Z352 4)⟩,⟨Z1158,(R Z5283 u126 126),Z1158,Z1158⟩,⟨(R u106 Z2167 106),Z6174,(R u106 Z2167 106),(R u106 Z2167 106)⟩,⟨Z3550,(R Z6881 u47 47),Z3550,Z3550⟩⟩,⟨⟨(R u68 Z583 68),(R (R Z4825 u78 78) u127 127),(R Z7764 u46 46),(R u68 Z583 68)⟩,⟨(R (R Z1418 u27 27) u60 60),(R Z5530 u126 126),(R (R Z1418 u27 27) u60 60),(R (R Z1418 u27 27) u60 60)⟩,⟨(R u57 (R u53 Z2524 53) 57),Z6350,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,⟨Z3786,Z7055,Z3786,Z3786⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z4135,(R (R Z7239 u92 92) u95 95),(R u65 Z26 65)⟩,⟨(R u65 Z845 65),Z4974,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1815,(R (R Z5805 u114 114) u126 126),Z1815,Z1815⟩,⟨(R u53 Z2821 53),(R (R Z6592 u47 47) u95 95),(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u65 Z219 65),(R Z4590 u109 109),(R (R Z7392 u46 46) u47 47),(R u65 Z219 65)⟩,⟨(R u117 Z1067 117),(R Z5157 u109 109),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z2010,Z6022,Z2010,Z2010⟩,⟨Z3372,Z6774,Z3372,Z3372⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4745 u78 78) u114 114),(R (R Z7602 u47 47) u95 95),(R u1 Z398 1)⟩,⟨Z1198,(R (R Z5308 u120 120) u126 126),Z1198,Z1198⟩,⟨(R Z2212 u47 47),Z6236,(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨Z3610,Z6919,Z3610,Z3610⟩⟩,⟨⟨(R Z646 u78 78),(R (R Z4868 u78 78) u109 109),(R (R Z7837 u46 46) u47 47),(R Z646 u78 78)⟩,⟨(R Z1499 u95 95),(R (R Z5562 u109 109) u120 120),(R Z1499 u95 95),(R Z1499 u95 95)⟩,⟨Z2646,Z6410,Z2646,Z2646⟩,⟨Z3835,Z7077,Z3835,Z3835⟩⟩⟩,⟨⟨⟨Z88,(R Z4239 u120 120),(R Z7279 u46 46),Z88⟩,⟨Z911,(R Z5027 u126 126),Z911,Z911⟩,⟨(R u68 Z1853 68),(R (R Z5828 u109 109) u120 120),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u57 Z2922 57),(R Z6658 u46 46),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨Z277,(R (R Z4626 u109 109) u114 114),(R (R Z7441 u47 47) u92 92),Z277⟩,⟨Z1105,(R Z5178 u114 114),Z1105,Z1105⟩,⟨Z2030,Z6074,Z2030,Z2030⟩,⟨Z3420,Z6796,Z3420,Z3420⟩⟩,⟨⟨(R Z466 u42 42),(R (R Z4767 u78 78) u127 127),(R (R Z7656 u46 46) u95 95),(R Z466 u42 42)⟩,⟨(R u121 Z1268 121),(R Z5362 u127 127),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R Z2241 u123 123),Z6274,(R Z2241 u123 123),(R Z2241 u123 123)⟩,⟨Z3680,Z6964,Z3680,Z3680⟩⟩,⟨⟨Z673,(R (R (R Z4887 u78 78) u112 112) u126 126),Z673,Z673⟩,⟨(R u96 Z1537 96),(R (R Z5586 u126 126) u127 127),(R u96 Z1537 96),(R u96 Z1537 96)⟩,⟨(R Z2690 u60 60),Z6470,(R Z2690 u60 60),(R Z2690 u60 60)⟩,⟨Z3883,(R Z7118 u92 92),Z3883,Z3883⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z4376,(R Z7317 u47 47),(R u4 Z157 4)⟩,⟨(R u91 Z961 91),(R Z5047 u120 120),(R u91 Z961 91),(R u91 Z961 91)⟩,⟨(R u117 Z1907 117),(R (R Z5856 u114 114) u127 127),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u57 Z3013 57),Z6718,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨Z323,(R (R Z4670 u112 112) u127 127),(R Z7480 u47 47),Z323⟩,⟨Z1125,Z5226,Z1125,Z1125⟩,⟨(R Z2079 u120 120),Z6130,(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨Z3489,(R (R Z6836 u47 47) u92 92),Z3489,Z3489⟩⟩,⟨⟨(R u91 Z538 91),(R (R Z4791 u78 78) u109 109),(R (R Z7720 u47 47) u92 92),(R u91 Z538 91)⟩,⟨Z1322,(R (R Z5397 u112 112) u114 114),Z1322,Z1322⟩,⟨(R Z2320 u46 46),Z6312,(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨Z3735,(R (R Z7005 u46 46) u95 95),Z3735,Z3735⟩⟩,⟨⟨Z732,(R Z4913 u109 109),Z732,Z732⟩,⟨(R u65 Z1689 65),Z5720,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u117 Z2740 117),(R (R Z6520 u46 46) u92 92),(R u117 Z2740 117),(R u117 Z2740 117)⟩,⟨(R Z4015 u78 78),(R Z7155 u47 47),(R Z4015 u78 78),(R Z4015 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z4087,(R Z7193 u95 95),(R u1 Z10 1)⟩,⟨Z773,(R Z4944 u109 109),Z773,Z773⟩,⟨Z1790,(R (R Z5790 u109 109) u114 114),Z1790,Z1790⟩,⟨(R u53 Z2763 53),(R Z6557 u47 47),(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R u1 Z181 1),(R Z4419 u127 127),(R Z7364 u95 95),(R u1 Z181 1)⟩,⟨Z1023,Z5106,Z1023,Z1023⟩,⟨Z1972,Z5989,Z1972,Z1972⟩,⟨Z3319,Z6749,Z3319,Z3319⟩⟩,⟨⟨(R u68 Z366 68),(R (R Z4717 u120 120) u127 127),(R Z7543 u47 47),(R u68 Z366 68)⟩,⟨Z1167,(R (R Z5290 u109 109) u126 126),Z1167,Z1167⟩,⟨(R u106 Z2175 106),Z6193,(R u106 Z2175 106),(R u106 Z2175 106)⟩,⟨Z3581,(R Z6898 u47 47),Z3581,Z3581⟩⟩,⟨⟨Z599,(R (R Z4842 u78 78) u112 112),(R (R Z7779 u47 47) u95 95),Z599⟩,⟨Z1450,(R Z5538 u120 120),Z1450,Z1450⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6362,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3800,(R Z7059 u95 95),Z3800,Z3800⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4174 u120 120),Z7251,(R u65 Z31 65)⟩,⟨Z864,Z4993,Z864,Z864⟩,⟨(R u4 Z1822 4),(R (R Z5812 u120 120) u126 126),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u117 Z2848 117),Z6610,(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨Z242,Z4602,(R Z7407 u46 46),Z242⟩,⟨Z1087,(R Z5161 u120 120),Z1087,Z1087⟩,⟨Z2016,Z6038,Z2016,Z2016⟩,⟨Z3378,Z6780,Z3378,Z3378⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4750 u78 78) u127 127),(R Z7624 u47 47),(R u65 Z422 65)⟩,⟨(R Z1208 u32 32),Z5329,(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨Z2219,Z6246,Z2219,Z2219⟩,⟨Z3632,Z6926,Z3632,Z3632⟩⟩,⟨⟨(R (R Z650 u78 78) u109 109),(R (R Z4872 u78 78) u120 120),(R (R Z7849 u46 46) u47 47),(R (R Z650 u78 78) u109 109)⟩,⟨Z1507,(R (R Z5568 u112 112) u120 120),Z1507,Z1507⟩,⟨(R Z2661 u123 123),Z6426,(R Z2661 u123 123),(R Z2661 u123 123)⟩,⟨Z3866,Z7083,Z3866,Z3866⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R Z4251 u127 127),Z7294,(R u4 (R u1 Z92 1) 4)⟩,⟨(R Z916 u114 114),(R Z5031 u109 109),(R Z916 u114 114),(R Z916 u114 114)⟩,⟨(R u68 Z1860 68),(R (R (R Z5834 u109 109) u120 120) u127 127),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u121 Z2939 121),Z6666,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z301,(R (R Z4641 u109 109) u126 126),(R Z7455 u95 95),Z301⟩,⟨Z1113,(R Z5183 u120 120),Z1113,Z1113⟩,⟨Z2038,(R Z6086 u46 46),Z2038,Z2038⟩,⟨Z3427,(R Z6802 u46 46),Z3427,Z3427⟩⟩,⟨⟨Z493,(R Z4775 u78 78),(R Z7675 u47 47),Z493⟩,⟨(R u121 (R u91 Z1276 91) 121),(R Z5371 u126 126),(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨(R Z2264 u42 42),(R Z6284 u47 47),(R Z2264 u42 42),(R Z2264 u42 42)⟩,⟨Z3689,(R Z6973 u95 95),Z3689,Z3689⟩⟩,⟨⟨Z705,(R (R (R Z4892 u78 78) u114 114) u126 126),Z705,Z705⟩,⟨Z1569,(R Z5679 u127 127),Z1569,Z1569⟩,⟨(R u53 Z2721 53),(R Z6482 u47 47),(R u53 Z2721 53),(R u53 Z2721 53)⟩,⟨Z3911,(R (R Z7125 u47 47) u92 92),Z3911,Z3911⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z4387,Z7333,(R u68 Z162 68)⟩,⟨(R u4 Z976 4),(R (R Z5053 u120 120) u127 127),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1931,(R (R Z5864 u120 120) u126 126),Z1931,Z1931⟩,⟨(R u57 (R u53 Z3116 53) 57),Z6725,(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨Z330,(R Z4674 u114 114),(R Z7501 u92 92),Z330⟩,⟨Z1129,(R Z5233 u126 126),Z1129,Z1129⟩,⟨Z2083,Z6142,Z2083,Z2083⟩,⟨Z3500,(R Z6844 u46 46),Z3500,Z3500⟩⟩,⟨⟨(R u4 Z551 4),(R (R Z4795 u78 78) u120 120),(R (R Z7730 u47 47) u92 92),(R u4 Z551 4)⟩,⟨(R (R Z1338 u92 92) u122 122),(R (R Z5404 u114 114) u120 120),(R (R Z1338 u92 92) u122 122),(R (R Z1338 u92 92) u122 122)⟩,⟨(R (R (R Z2448 u109 109) u112 112) u127 127),Z6322,(R (R (R Z2448 u109 109) u112 112) u127 127),(R (R (R Z2448 u109 109) u112 112) u127 127)⟩,⟨Z3741,(R Z7019 u47 47),Z3741,Z3741⟩⟩,⟨⟨Z738,(R Z4919 u126 126),Z738,Z738⟩,⟨Z1706,(R (R Z5728 u109 109) u120 120),Z1706,Z1706⟩,⟨(R u117 Z2744 117),(R Z6533 u95 95),(R u117 Z2744 117),(R u117 Z2744 117)⟩,⟨(R (R Z4023 u78 78) u112 112),(R (R Z7167 u46 46) u47 47),(R (R Z4023 u78 78) u112 112),(R (R Z4023 u78 78) u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4114 u126 126),(R Z7198 u46 46),(R u1 Z14 1)⟩,⟨(R Z782 u32 32),(R Z4950 u126 126),(R Z782 u32 32),(R Z782 u32 32)⟩,⟨Z1797,(R (R Z5795 u109 109) u127 127),Z1797,Z1797⟩,⟨(R u53 Z2807 53),Z6562,(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u65 Z202 65),(R Z4499 u120 120),(R Z7368 u95 95),(R u65 Z202 65)⟩,⟨(R u53 Z1043 53),(R Z5113 u126 126),(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨Z1976,Z5998,Z1976,Z1976⟩,⟨Z3337,(R Z6761 u47 47),Z3337,Z3337⟩⟩,⟨⟨(R u68 Z373 68),(R (R Z4729 u126 126) u127 127),(R (R Z7561 u46 46) u47 47),(R u68 Z373 68)⟩,⟨Z1178,(R (R Z5294 u112 112) u120 120),Z1178,Z1178⟩,⟨(R (R u106 Z2185 106) u122 122),Z6210,(R (R u106 Z2185 106) u122 122),(R (R u106 Z2185 106) u122 122)⟩,⟨Z3586,Z6907,Z3586,Z3586⟩⟩,⟨⟨Z609,(R Z4850 u78 78),(R (R Z7788 u47 47) u95 95),Z609⟩,⟨Z1472,(R Z5552 u112 112),Z1472,Z1472⟩,⟨Z2585,Z6378,Z2585,Z2585⟩,⟨Z3823,(R Z7065 u47 47),Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R Z4187 u127 127),(R Z7259 u95 95),(R u4 (R u1 Z36 1) 4)⟩,⟨Z877,(R Z5008 u120 120),Z877,Z877⟩,⟨(R u4 Z1831 4),(R (R Z5818 u109 109) u112 112),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R Z2880 u64 64),Z6622,(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨Z251,(R Z4608 u120 120),(R Z7420 u47 47),Z251⟩,⟨Z1093,(R (R Z5166 u109 109) u114 114),Z1093,Z1093⟩,⟨Z2022,Z6046,Z2022,Z2022⟩,⟨Z3385,(R Z6784 u95 95),Z3385,Z3385⟩⟩,⟨⟨(R u65 Z430 65),(R Z4757 u78 78),(R (R Z7640 u47 47) u92 92),(R u65 Z430 65)⟩,⟨(R u96 Z1219 96),(R Z5334 u114 114),(R u96 Z1219 96),(R u96 Z1219 96)⟩,⟨Z2226,Z6254,Z2226,Z2226⟩,⟨Z3639,Z6930,Z3639,Z3639⟩⟩,⟨⟨Z655,(R (R (R Z4877 u78 78) u109 109) u114 114),Z655,Z655⟩,⟨Z1517,(R (R Z5573 u114 114) u120 120),Z1517,Z1517⟩,⟨Z2666,(R Z6450 u92 92),Z2666,Z2666⟩,⟨Z3875,(R Z7091 u46 46),Z3875,Z3875⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R Z4283 u109 109),(R Z7298 u95 95),(R u68 (R u65 Z118 65) 68)⟩,⟨(R Z941 u27 27),(R (R Z5036 u112 112) u114 114),(R Z941 u27 27),(R Z941 u27 27)⟩,⟨Z1871,(R (R (R Z5842 u112 112) u114 114) u127 127),Z1871,Z1871⟩,⟨(R u121 Z2943 121),(R Z6680 u47 47),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z306,(R (R Z4645 u109 109) u127 127),(R Z7464 u46 46),Z306⟩,⟨Z1117,Z5194,Z1117,Z1117⟩,⟨Z2050,Z6094,Z2050,Z2050⟩,⟨Z3456,(R Z6818 u92 92),Z3456,Z3456⟩⟩,⟨⟨(R Z518 u27 27),(R Z4779 u78 78),(R Z7685 u47 47),(R Z518 u27 27)⟩,⟨Z1288,Z5385,Z1288,Z1288⟩,⟨(R u124 (R u106 Z2271 106) 124),Z6296,(R u124 (R u106 Z2271 106) 124),(R u124 (R u106 Z2271 106) 124)⟩,⟨Z3722,(R Z6985 u92 92),Z3722,Z3722⟩⟩,⟨⟨Z710,(R (R Z4897 u78 78) u127 127),Z710,Z710⟩,⟨(R (R Z1578 u27 27) u32 32),(R (R Z5697 u114 114) u127 127),(R (R Z1578 u27 27) u32 32),(R (R Z1578 u27 27) u32 32)⟩,⟨(R u53 Z2729 53),(R Z6494 u92 92),(R u53 Z2729 53),(R u53 Z2729 53)⟩,⟨(R Z3982 u78 78),Z7132,(R Z3982 u78 78),(R Z3982 u78 78)⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),(R Z4392 u109 109),(R Z7340 u47 47),(R u68 Z166 68)⟩,⟨(R u4 Z984 4),(R Z5069 u120 120),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R Z1948 u46 46),Z5914,(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R (R Z3179 u46 46) u64 64),Z6733,(R (R Z3179 u46 46) u64 64),(R (R Z3179 u46 46) u64 64)⟩⟩,⟨⟨(R u4 Z335 4),(R (R Z4690 u114 114) u127 127),Z7510,(R u4 Z335 4)⟩,⟨Z1135,(R Z5264 u120 120),Z1135,Z1135⟩,⟨(R u121 (R u106 Z2112 106) 121),(R Z6154 u46 46),(R u121 (R u106 Z2112 106) 121),(R u121 (R u106 Z2112 106) 121)⟩,⟨Z3531,(R Z6865 u46 46),Z3531,Z3531⟩⟩,⟨⟨(R u4 Z560 4),(R Z4815 u78 78),(R (R Z7738 u47 47) u95 95),(R u4 Z560 4)⟩,⟨(R (R (R (R u91 Z1389 91) u92 92) u95 95) u123 123),(R (R Z5413 u120 120) u126 126),(R (R (R (R u91 Z1389 91) u92 92) u95 95) u123 123),(R (R (R (R u91 Z1389 91) u92 92) u95 95) u123 123)⟩,⟨(R (R Z2452 u112 112) u127 127),Z6330,(R (R Z2452 u112 112) u127 127),(R (R Z2452 u112 112) u127 127)⟩,⟨Z3760,(R Z7028 u47 47),Z3760,Z3760⟩⟩,⟨⟨Z746,Z4926,Z746,Z746⟩,⟨(R Z1736 u42 42),(R (R Z5736 u112 112) u126 126),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u117 Z2749 117),Z6540,(R u117 Z2749 117),(R u117 Z2749 117)⟩,⟨(R Z4031 u78 78),Z7176,(R Z4031 u78 78),(R Z4031 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4119 u127 127),Z7228,(R u65 Z20 65)⟩,⟨(R u96 Z792 96),Z4970,(R u96 Z792 96),(R u96 Z792 96)⟩,⟨Z1805,(R (R Z5800 u112 112) u126 126),Z1805,Z1805⟩,⟨(R u53 Z2817 53),(R Z6578 u95 95),(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u65 Z212 65),Z4520,(R Z7384 u46 46),(R u65 Z212 65)⟩,⟨(R u117 Z1059 117),(R Z5136 u126 126),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R Z2001 u47 47),(R Z6014 u46 46),(R Z2001 u47 47),(R Z2001 u47 47)⟩,⟨Z3353,(R Z6768 u92 92),Z3353,Z3353⟩⟩,⟨⟨Z384,(R Z4734 u78 78),Z7576,Z384⟩,⟨Z1182,(R (R Z5302 u114 114) u127 127),Z1182,Z1182⟩,⟨Z2189,(R Z6222 u47 47),Z2189,Z2189⟩,⟨Z3595,Z6912,Z3595,Z3595⟩⟩,⟨⟨Z620,(R Z4854 u78 78),(R Z7799 u46 46),Z620⟩,⟨(R Z1495 u95 95),(R Z5557 u126 126),(R Z1495 u95 95),(R Z1495 u95 95)⟩,⟨Z2635,Z6394,Z2635,Z2635⟩,⟨Z3830,(R Z7071 u92 92),Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R Z4223 u109 109),(R Z7263 u95 95),(R u68 (R u65 Z62 65) 68)⟩,⟨Z888,(R Z5022 u112 112),Z888,Z888⟩,⟨(R u4 Z1837 4),(R (R Z5823 u109 109) u114 114),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u57 Z2916 57),(R Z6644 u47 47),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨Z264,(R Z4618 u127 127),(R Z7431 u47 47),Z264⟩,⟨Z1101,(R Z5173 u112 112),Z1101,Z1101⟩,⟨Z2026,Z6061,Z2026,Z2026⟩,⟨Z3413,(R Z6789 u46 46),Z3413,Z3413⟩⟩,⟨⟨Z452,(R (R Z4762 u78 78) u114 114),Z7645,Z452⟩,⟨(R u57 Z1242 57),Z5352,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R Z2236 u123 123),Z6264,(R Z2236 u123 123),(R Z2236 u123 123)⟩,⟨Z3647,Z6940,Z3647,Z3647⟩⟩,⟨⟨Z663,(R (R (R Z4882 u78 78) u109 109) u127 127),Z663,Z663⟩,⟨(R Z1521 u32 32),(R Z5579 u126 126),(R Z1521 u32 32),(R Z1521 u32 32)⟩,⟨Z2672,Z6462,Z2672,Z2672⟩,⟨Z3879,Z7108,Z3879,Z3879⟩⟩⟩,⟨⟨⟨(R u4 Z147 4),(R Z4309 u127 127),(R Z7304 u47 47),(R u4 Z147 4)⟩,⟨(R u91 Z952 91),(R (R Z5041 u112 112) u127 127),(R u91 Z952 91),(R u91 Z952 91)⟩,⟨(R u53 Z1888 53),(R (R (R Z5848 u112 112) u120 120) u126 126),(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨(R u57 Z2953 57),(R Z6696 u46 46),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z316,(R (R Z4665 u112 112) u126 126),(R Z7475 u46 46),Z316⟩,⟨Z1121,(R Z5204 u120 120),Z1121,Z1121⟩,⟨Z2057,Z6114,Z2057,Z2057⟩,⟨Z3471,(R Z6826 u47 47),Z3471,Z3471⟩⟩,⟨⟨(R u91 Z529 91),(R Z4785 u78 78),(R (R Z7694 u47 47) u92 92),(R u91 Z529 91)⟩,⟨Z1305,(R (R Z5390 u109 109) u112 112),Z1305,Z1305⟩,⟨(R u124 (R u106 Z2284 106) 124),(R Z6306 u92 92),(R u124 (R u106 Z2284 106) 124),(R u124 (R u106 Z2284 106) 124)⟩,⟨Z3729,(R Z6997 u46 46),Z3729,Z3729⟩⟩,⟨⟨Z717,Z4904,Z717,Z717⟩,⟨(R u128 (R u96 Z1652 96) 128),(R (R Z5707 u126 126) u127 127),(R u128 (R u96 Z1652 96) 128),(R u128 (R u96 Z1652 96) 128)⟩,⟨(R u53 Z2736 53),(R Z6506 u92 92),(R u53 Z2736 53),(R u53 Z2736 53)⟩,⟨(R Z3996 u78 78),(R (R Z7141 u46 46) u95 95),(R Z3996 u78 78),(R Z3996 u78 78)⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),(R Z4400 u114 114),(R (R Z7350 u47 47) u92 92),(R u68 Z170 68)⟩,⟨(R u4 Z990 4),Z5079,(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z1962,Z5962,Z1962,Z1962⟩,⟨(R Z3183 u46 46),(R Z6737 u92 92),(R Z3183 u46 46),(R Z3183 u46 46)⟩⟩,⟨⟨(R u4 Z345 4),(R Z4701 u126 126),(R (R Z7519 u47 47) u92 92),(R u4 Z345 4)⟩,⟨Z1151,(R Z5278 u112 112),Z1151,Z1151⟩,⟨(R u121 Z2125 121),Z6162,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z3545,(R Z6874 u46 46),Z3545,Z3545⟩⟩,⟨⟨(R u4 Z566 4),(R (R Z4820 u78 78) u114 114),(R Z7755 u46 46),(R u4 Z566 4)⟩,⟨(R (R (R u91 Z1393 91) u95 95) u123 123),Z5523,(R (R (R u91 Z1393 91) u95 95) u123 123),(R (R (R u91 Z1393 91) u95 95) u123 123)⟩,⟨(R (R (R Z2478 u46 46) u47 47) u64 64),(R Z6338 u47 47),(R (R (R Z2478 u46 46) u47 47) u64 64),(R (R (R Z2478 u46 46) u47 47) u64 64)⟩,⟨Z3775,Z7043,Z3775,Z3775⟩⟩,⟨⟨(R Z755 u95 95),(R Z4931 u114 114),(R Z755 u95 95),(R Z755 u95 95)⟩,⟨(R u106 Z1749 106),(R (R Z5742 u114 114) u127 127),(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨(R u53 Z2754 53),Z6546,(R u53 Z2754 53),(R u53 Z2754 53)⟩,⟨(R (R Z4043 u78 78) u126 126),Z7182,(R (R Z4043 u78 78) u126 126),(R (R Z4043 u78 78) u126 126)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4055,Z7190,(R u1 Z7 1)⟩,⟨Z762,Z4938,Z762,Z762⟩,⟨Z1787,(R (R Z5749 u120 120) u127 127),Z1787,Z1787⟩,⟨(R u53 Z2760 53),(R Z6553 u46 46),(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨Z175,(R Z4416 u126 126),(R Z7358 u46 46),Z175⟩,⟨(R u68 Z1012 68),(R Z5086 u126 126),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z1968,Z5978,Z1968,Z1968⟩,⟨(R (R Z3235 u47 47) u64 64),(R Z6744 u46 46),(R (R Z3235 u47 47) u64 64),(R (R Z3235 u47 47) u64 64)⟩⟩,⟨⟨(R u4 Z353 4),(R Z4706 u127 127),Z7529,(R u4 Z353 4)⟩,⟨Z1161,(R Z5284 u127 127),Z1161,Z1161⟩,⟨(R u106 Z2169 106),Z6176,(R u106 Z2169 106),(R u106 Z2169 106)⟩,⟨Z3566,Z6888,Z3566,Z3566⟩⟩,⟨⟨(R u68 Z587 68),(R Z4838 u78 78),(R Z7766 u47 47),(R u68 Z587 68)⟩,⟨(R (R (R Z1419 u27 27) u32 32) u60 60),(R Z5531 u127 127),(R (R (R Z1419 u27 27) u32 32) u60 60),(R (R (R Z1419 u27 27) u32 32) u60 60)⟩,⟨(R u57 (R u53 Z2525 53) 57),Z6354,(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,⟨Z3787,Z7056,Z3787,Z3787⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4154,(R (R Z7244 u46 46) u92 92),(R u65 Z28 65)⟩,⟨(R u65 Z849 65),(R Z4975 u120 120),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1816,(R (R Z5806 u114 114) u127 127),Z1816,Z1816⟩,⟨(R u53 Z2822 53),(R Z6594 u95 95),(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨Z225,(R Z4592 u109 109),(R Z7393 u46 46),Z225⟩,⟨(R u117 Z1069 117),(R Z5158 u112 112),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z2011,Z6030,Z2011,Z2011⟩,⟨Z3373,(R Z6775 u46 46),Z3373,Z3373⟩⟩,⟨⟨(R u65 Z415 65),(R Z4746 u78 78),(R Z7609 u47 47),(R u65 Z415 65)⟩,⟨(R Z1203 u32 32),(R (R Z5309 u120 120) u127 127),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨Z2213,Z6238,Z2213,Z2213⟩,⟨Z3611,Z6920,Z3611,Z3611⟩⟩,⟨⟨(R (R Z647 u78 78) u109 109),(R (R Z4869 u78 78) u112 112),(R Z7838 u46 46),(R (R Z647 u78 78) u109 109)⟩,⟨Z1500,(R (R Z5564 u109 109) u126 126),Z1500,Z1500⟩,⟨Z2649,(R Z6414 u95 95),Z2649,Z2649⟩,⟨Z3837,(R Z7078 u46 46),Z3837,Z3837⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R Z4246 u126 126),(R Z7280 u47 47),(R u4 (R u1 Z89 1) 4)⟩,⟨(R Z913 u114 114),(R Z5028 u127 127),(R Z913 u114 114),(R Z913 u114 114)⟩,⟨(R u68 Z1854 68),(R (R Z5830 u109 109) u126 126),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u57 Z2926 57),(R Z6660 u46 46),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R Z279 u78 78),(R (R Z4628 u109 109) u114 114),(R Z7444 u95 95),(R Z279 u78 78)⟩,⟨Z1107,(R (R Z5179 u114 114) u120 120),Z1107,Z1107⟩,⟨Z2032,Z6076,Z2032,Z2032⟩,⟨Z3422,Z6798,Z3422,Z3422⟩⟩,⟨⟨(R u106 Z476 106),(R Z4768 u78 78),(R (R Z7657 u47 47) u95 95),(R u106 Z476 106)⟩,⟨(R u121 Z1270 121),Z5364,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2242,(R Z6278 u46 46),Z2242,Z2242⟩,⟨Z3682,(R Z6967 u46 46),Z3682,Z3682⟩⟩,⟨⟨(R Z675 u46 46),(R (R (R Z4888 u78 78) u112 112) u127 127),(R Z675 u46 46),(R Z675 u46 46)⟩,⟨(R (R Z1551 u78 78) u126 126),(R Z5672 u109 109),(R (R Z1551 u78 78) u126 126),(R (R Z1551 u78 78) u126 126)⟩,⟨(R u124 Z2700 124),Z6474,(R u124 Z2700 124),(R u124 Z2700 124)⟩,⟨Z3884,(R (R Z7119 u92 92) u95 95),Z3884,Z3884⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z4377,(R Z7323 u95 95),(R u4 Z158 4)⟩,⟨Z966,(R Z5049 u126 126),Z966,Z966⟩,⟨(R u117 Z1909 117),(R (R (R Z5858 u114 114) u120 120) u126 126),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u128 (R u124 Z3095 124) 128),Z6719,(R u128 (R u124 Z3095 124) 128),(R u128 (R u124 Z3095 124) 128)⟩⟩,⟨⟨Z327,(R (R Z4671 u112 112) u127 127),(R (R Z7483 u46 46) u47 47),Z327⟩,⟨Z1126,(R Z5227 u109 109),Z1126,Z1126⟩,⟨(R (R Z2080 u112 112) u120 120),Z6132,(R (R Z2080 u112 112) u120 120),(R (R Z2080 u112 112) u120 120)⟩,⟨Z3491,(R Z6839 u95 95),Z3491,Z3491⟩⟩,⟨⟨Z541,(R (R Z4792 u78 78) u112 112),(R (R Z7723 u46 46) u92 92),Z541⟩,⟨Z1331,(R (R Z5399 u112 112) u120 120),Z1331,Z1331⟩,⟨(R Z2321 u47 47),(R Z6314 u95 95),(R Z2321 u47 47),(R Z2321 u47 47)⟩,⟨Z3737,(R (R Z7006 u47 47) u95 95),Z3737,Z3737⟩⟩,⟨⟨Z733,(R Z4914 u112 112),Z733,Z733⟩,⟨(R u65 Z1692 65),(R Z5721 u120 120),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u117 Z2741 117),(R (R Z6522 u47 47) u92 92),(R u117 Z2741 117),(R u117 Z2741 117)⟩,⟨(R (R Z4017 u78 78) u109 109),(R Z7159 u46 46),(R (R Z4017 u78 78) u109 109),(R (R Z4017 u78 78) u109 109)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R Z4091 u109 109),Z7195,(R u1 Z11 1)⟩,⟨(R Z779 u32 32),(R Z4945 u112 112),(R Z779 u32 32),(R Z779 u32 32)⟩,⟨Z1793,(R Z5791 u109 109),Z1793,Z1793⟩,⟨(R u117 Z2789 117),(R Z6558 u47 47),(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨(R u1 Z182 1),(R Z4420 u127 127),(R Z7365 u95 95),(R u1 Z182 1)⟩,⟨(R u53 Z1027 53),(R Z5108 u112 112),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z1973,Z5990,Z1973,Z1973⟩,⟨Z3321,Z6750,Z3321,Z3321⟩⟩,⟨⟨(R u68 Z367 68),(R (R Z4718 u120 120) u127 127),(R Z7549 u47 47),(R u68 Z367 68)⟩,⟨Z1174,(R (R Z5291 u109 109) u127 127),Z1174,Z1174⟩,⟨(R u106 Z2177 106),(R Z6198 u95 95),(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨Z3582,Z6901,Z3582,Z3582⟩⟩,⟨⟨Z602,(R Z4844 u78 78),(R (R Z7783 u46 46) u95 95),Z602⟩,⟨Z1469,(R Z5540 u126 126),Z1469,Z1469⟩,⟨Z2576,(R Z6366 u95 95),Z2576,Z2576⟩,⟨Z3801,Z7062,Z3801,Z3801⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4175 u120 120),(R Z7253 u46 46),(R u65 Z32 65)⟩,⟨Z866,(R Z5000 u126 126),Z866,Z866⟩,⟨(R u4 Z1825 4),(R (R Z5813 u120 120) u127 127),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R (R Z2857 u120 120) u127 127),(R Z6614 u46 46),(R (R Z2857 u120 120) u127 127),(R (R Z2857 u120 120) u127 127)⟩⟩,⟨⟨Z248,Z4603,(R Z7408 u47 47),Z248⟩,⟨Z1088,(R Z5163 u126 126),Z1088,Z1088⟩,⟨Z2018,Z6040,Z2018,Z2018⟩,⟨Z3380,Z6781,Z3380,Z3380⟩⟩,⟨⟨(R u65 Z424 65),(R Z4752 u78 78),(R Z7630 u47 47),(R u65 Z424 65)⟩,⟨(R u96 Z1210 96),Z5331,(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨Z2220,(R Z6250 u92 92),Z2220,Z2220⟩,⟨Z3633,Z6927,Z3633,Z3633⟩⟩,⟨⟨(R Z651 u109 109),(R (R Z4874 u78 78) u126 126),(R Z651 u109 109),(R Z651 u109 109)⟩,⟨Z1508,(R (R Z5570 u112 112) u126 126),Z1508,Z1508⟩,⟨Z2662,(R Z6438 u47 47),Z2662,Z2662⟩,⟨Z3868,Z7085,Z3868,Z3868⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z4258,Z7295,(R u68 (R u65 Z115 65) 68)⟩,⟨Z917,(R (R Z5032 u109 109) u120 120),Z917,Z917⟩,⟨(R u68 Z1862 68),(R (R (R Z5837 u109 109) u126 126) u127 127),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u121 Z2940 121),(R Z6674 u46 46),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z302,(R (R Z4642 u109 109) u126 126),(R Z7456 u95 95),Z302⟩,⟨Z1114,(R (R Z5188 u120 120) u126 126),Z1114,Z1114⟩,⟨Z2040,(R Z6088 u46 46),Z2040,Z2040⟩,⟨Z3428,(R Z6803 u47 47),Z3428,Z3428⟩⟩,⟨⟨(R Z514 u27 27),(R (R Z4776 u78 78) u109 109),(R Z7678 u46 46),(R Z514 u27 27)⟩,⟨(R u121 (R u91 Z1277 91) 121),(R Z5372 u127 127),(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨(R (R Z2266 u42 42) u60 60),Z6286,(R (R Z2266 u42 42) u60 60),(R (R Z2266 u42 42) u60 60)⟩,⟨Z3691,(R Z6978 u46 46),Z3691,Z3691⟩⟩,⟨⟨Z706,(R (R (R Z4893 u78 78) u114 114) u127 127),Z706,Z706⟩,⟨Z1573,(R (R Z5685 u109 109) u126 126),Z1573,Z1573⟩,⟨(R u53 Z2724 53),(R Z6484 u47 47),(R u53 Z2724 53),(R u53 Z2724 53)⟩,⟨(R Z3971 u127 127),(R Z7126 u92 92),(R Z3971 u127 127),(R Z3971 u127 127)⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z4388,(R Z7334 u95 95),(R u68 Z163 68)⟩,⟨(R u4 Z978 4),(R (R Z5056 u126 126) u127 127),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1937,(R (R Z5865 u120 120) u127 127),Z1937,Z1937⟩,⟨(R u57 (R u53 Z3122 53) 57),(R Z6727 u46 46),(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨Z332,(R (R Z4678 u114 114) u120 120),Z7502,Z332⟩,⟨Z1131,(R Z5234 u127 127),Z1131,Z1131⟩,⟨(R u57 Z2095 57),Z6146,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3505,(R Z6845 u47 47),Z3505,Z3505⟩⟩,⟨⟨(R u4 Z554 4),(R (R Z4797 u78 78) u126 126),(R Z7733 u95 95),(R u4 Z554 4)⟩,⟨(R Z1339 u122 122),(R (R Z5407 u114 114) u127 127),(R Z1339 u122 122),(R Z1339 u122 122)⟩,⟨(R (R Z2449 u109 109) u112 112),Z6324,(R (R Z2449 u109 109) u112 112),(R (R Z2449 u109 109) u112 112)⟩,⟨Z3756,(R Z7023 u46 46),Z3756,Z3756⟩⟩,⟨⟨Z740,(R Z4920 u127 127),Z740,Z740⟩,⟨Z1712,(R (R Z5730 u109 109) u126 126),Z1712,Z1712⟩,⟨(R u117 Z2745 117),(R Z6536 u95 95),(R u117 Z2745 117),(R u117 Z2745 117)⟩,⟨(R (R Z4024 u78 78) u112 112),(R Z7168 u46 46),(R (R Z4024 u78 78) u112 112),(R (R Z4024 u78 78) u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4115 u126 126),(R Z7199 u47 47),(R u1 Z15 1)⟩,⟨(R Z783 u32 32),(R Z4951 u127 127),(R Z783 u32 32),(R Z783 u32 32)⟩,⟨Z1799,(R (R Z5796 u112 112) u114 114),Z1799,Z1799⟩,⟨(R u53 Z2808 53),(R Z6570 u95 95),(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R u65 Z206 65),(R Z4506 u126 126),(R Z7374 u47 47),(R u65 Z206 65)⟩,⟨(R u117 Z1053 117),(R Z5114 u127 127),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z1977,Z6002,Z1977,Z1977⟩,⟨Z3341,Z6764,Z3341,Z3341⟩⟩,⟨⟨(R u68 Z377 68),(R (R Z4730 u126 126) u127 127),(R Z7567 u92 92),(R u68 Z377 68)⟩,⟨(R Z1179 u95 95),(R (R Z5296 u112 112) u126 126),(R Z1179 u95 95),(R Z1179 u95 95)⟩,⟨(R (R u106 Z2186 106) u122 122),Z6214,(R (R u106 Z2186 106) u122 122),(R (R u106 Z2186 106) u122 122)⟩,⟨Z3589,(R Z6908 u95 95),Z3589,Z3589⟩⟩,⟨⟨Z615,(R (R Z4851 u78 78) u109 109),(R (R (R Z7791 u46 46) u47 47) u95 95),Z615⟩,⟨Z1473,(R Z5553 u114 114),Z1473,Z1473⟩,⟨Z2613,Z6382,Z2613,Z2613⟩,⟨Z3826,Z7066,Z3826,Z3826⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z4211,(R Z7260 u95 95),(R u4 (R u1 Z37 1) 4)⟩,⟨Z879,(R Z5010 u126 126),Z879,Z879⟩,⟨(R u4 Z1833 4),(R (R (R Z5819 u109 109) u112 112) u120 120),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R Z2881 u64 64),Z6634,(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨Z254,(R Z4614 u126 126),(R Z7425 u95 95),Z254⟩,⟨Z1097,(R (R Z5168 u109 109) u120 120),Z1097,Z1097⟩,⟨Z2023,Z6050,Z2023,Z2023⟩,⟨Z3386,Z6785,Z3386,Z3386⟩⟩,⟨⟨(R u65 Z431 65),(R Z4759 u78 78),(R Z7641 u92 92),(R u65 Z431 65)⟩,⟨(R u96 Z1222 96),(R Z5336 u120 120),(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨Z2228,Z6256,Z2228,Z2228⟩,⟨Z3641,Z6934,Z3641,Z3641⟩⟩,⟨⟨Z657,(R (R Z4878 u78 78) u109 109),Z657,Z657⟩,⟨Z1518,(R (R Z5575 u114 114) u126 126),Z1518,Z1518⟩,⟨Z2667,Z6453,Z2667,Z2667⟩,⟨Z3876,(R Z7092 u47 47),Z3876,Z3876⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),(R Z4290 u114 114),Z7301,(R u4 Z144 4)⟩,⟨(R u91 Z945 91),(R Z5037 u112 112),(R u91 Z945 91),(R u91 Z945 91)⟩,⟨(R u53 Z1874 53),(R (R Z5843 u112 112) u120 120),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u121 Z2944 121),(R (R Z6690 u46 46) u47 47),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z310,(R (R Z4646 u109 109) u127 127),(R Z7465 u47 47),Z310⟩,⟨Z1118,Z5199,Z1118,Z1118⟩,⟨Z2052,Z6102,Z2052,Z2052⟩,⟨Z3460,Z6819,Z3460,Z3460⟩⟩,⟨⟨Z523,(R (R Z4780 u78 78) u120 120),(R (R Z7688 u92 92) u95 95),Z523⟩,⟨Z1299,(R Z5386 u120 120),Z1299,Z1299⟩,⟨(R u124 Z2276 124),Z6298,(R u124 Z2276 124),(R u124 Z2276 124)⟩,⟨Z3725,(R (R Z6989 u47 47) u92 92),Z3725,Z3725⟩⟩,⟨⟨Z711,(R (R (R Z4899 u78 78) u120 120) u126 126),Z711,Z711⟩,⟨(R u96 Z1646 96),(R Z5698 u120 120),(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u53 Z2731 53),(R (R Z6498 u92 92) u95 95),(R u53 Z2731 53),(R u53 Z2731 53)⟩,⟨(R Z3984 u78 78),(R Z7133 u46 46),(R Z3984 u78 78),(R Z3984 u78 78)⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),(R Z4395 u112 112),(R Z7343 u92 92),(R u68 Z167 68)⟩,⟨(R u4 Z986 4),Z5074,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z1955,Z5954,Z1955,Z1955⟩,⟨(R Z3180 u64 64),Z6734,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R u4 Z339 4),(R (R Z4692 u114 114) u127 127),(R Z7512 u92 92),(R u4 Z339 4)⟩,⟨Z1137,(R Z5266 u126 126),Z1137,Z1137⟩,⟨(R u121 (R u106 Z2117 106) 121),(R Z6156 u46 46),(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨Z3534,(R Z6866 u47 47),Z3534,Z3534⟩⟩,⟨⟨(R u4 Z561 4),(R Z4817 u78 78),(R Z7739 u95 95),(R u4 Z561 4)⟩,⟨(R (R (R (R u91 Z1390 91) u92 92) u95 95) u123 123),(R (R Z5414 u120 120) u127 127),(R (R (R (R u91 Z1390 91) u92 92) u95 95) u123 123),(R (R (R (R u91 Z1390 91) u92 92) u95 95) u123 123)⟩,⟨Z2472,(R Z6334 u46 46),Z2472,Z2472⟩,⟨Z3761,(R (R Z7031 u46 46) u47 47),Z3761,Z3761⟩⟩,⟨⟨Z749,Z4928,Z749,Z749⟩,⟨(R Z1738 u42 42),(R (R Z5737 u112 112) u127 127),(R Z1738 u42 42),(R Z1738 u42 42)⟩,⟨(R u117 Z2750 117),Z6541,(R u117 Z2750 117),(R u117 Z2750 117)⟩,⟨(R (R Z4035 u78 78) u120 120),(R Z7177 u92 92),(R (R Z4035 u78 78) u120 120),(R (R Z4035 u78 78) u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4123,(R Z7229 u95 95),(R u65 Z21 65)⟩,⟨(R (R Z806 u78 78) u112 112),(R Z4971 u109 109),(R (R Z806 u78 78) u112 112),(R (R Z806 u78 78) u112 112)⟩,⟨Z1808,(R (R Z5801 u112 112) u127 127),Z1808,Z1808⟩,⟨(R u53 Z2818 53),(R Z6582 u95 95),(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u65 Z213 65),Z4535,(R Z7385 u47 47),(R u65 Z213 65)⟩,⟨(R u117 Z1062 117),(R Z5137 u127 127),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R Z2002 u47 47),(R Z6016 u46 46),(R Z2002 u47 47),(R Z2002 u47 47)⟩,⟨Z3355,Z6769,Z3355,Z3355⟩⟩,⟨⟨Z387,(R Z4735 u78 78),(R Z7586 u92 92),Z387⟩,⟨Z1186,(R Z5303 u120 120),Z1186,Z1186⟩,⟨Z2198,(R Z6224 u47 47),Z2198,Z2198⟩,⟨Z3596,(R Z6914 u47 47),Z3596,Z3596⟩⟩,⟨⟨Z621,(R (R Z4855 u78 78) u120 120),(R (R Z7812 u46 46) u47 47),Z621⟩,⟨(R Z1496 u95 95),(R Z5558 u127 127),(R Z1496 u95 95),(R Z1496 u95 95)⟩,⟨Z2636,Z6402,Z2636,Z2636⟩,⟨Z3831,Z7072,Z3831,Z3831⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R Z4224 u109 109),(R Z7269 u47 47),(R u68 (R u65 Z63 65) 68)⟩,⟨Z891,(R Z5023 u114 114),Z891,Z891⟩,⟨(R u4 Z1838 4),(R (R (R Z5824 u109 109) u114 114) u120 120),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u57 Z2917 57),Z6646,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨Z270,(R Z4619 u127 127),(R (R Z7435 u92 92) u95 95),Z270⟩,⟨Z1102,(R (R Z5174 u112 112) u120 120),Z1102,Z1102⟩,⟨Z2027,Z6064,Z2027,Z2027⟩,⟨Z3415,(R Z6790 u47 47),Z3415,Z3415⟩⟩,⟨⟨Z461,(R Z4763 u78 78),(R Z7648 u46 46),Z461⟩,⟨(R u57 Z1253 57),Z5354,(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R Z2238 u123 123),Z6266,(R Z2238 u123 123),(R Z2238 u123 123)⟩,⟨Z3651,(R Z6942 u46 46),Z3651,Z3651⟩⟩,⟨⟨Z664,(R (R (R Z4883 u78 78) u112 112) u114 114),Z664,Z664⟩,⟨(R u96 Z1527 96),(R Z5580 u127 127),(R u96 Z1527 96),(R u96 Z1527 96)⟩,⟨Z2673,Z6464,Z2673,Z2673⟩,⟨Z3880,Z7110,Z3880,Z3880⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),(R Z4310 u127 127),Z7305,(R u4 Z152 4)⟩,⟨(R u91 Z954 91),(R Z5042 u114 114),(R u91 Z954 91),(R u91 Z954 91)⟩,⟨(R u53 Z1891 53),(R (R (R Z5849 u112 112) u120 120) u127 127),(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨(R u57 Z2955 57),(R Z6702 u47 47),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z317,(R (R Z4666 u112 112) u126 126),(R Z7476 u47 47),Z317⟩,⟨Z1122,(R Z5206 u126 126),Z1122,Z1122⟩,⟨Z2060,Z6124,Z2060,Z2060⟩,⟨Z3472,(R Z6829 u92 92),Z3472,Z3472⟩⟩,⟨⟨(R u91 Z531 91),(R Z4787 u78 78),(R Z7695 u92 92),(R u91 Z531 91)⟩,⟨Z1310,(R (R Z5393 u109 109) u120 120),Z1310,Z1310⟩,⟨(R (R Z2316 u46 46) u47 47),(R Z6308 u92 92),(R (R Z2316 u46 46) u47 47),(R (R Z2316 u46 46) u47 47)⟩,⟨Z3730,(R Z6998 u47 47),Z3730,Z3730⟩⟩,⟨⟨Z719,Z4905,Z719,Z719⟩,⟨(R u96 (R (R Z1653 u92 92) u95 95) 96),(R Z5717 u109 109),(R u96 (R (R Z1653 u92 92) u95 95) 96),(R u96 (R (R Z1653 u92 92) u95 95) 96)⟩,⟨(R u117 Z2737 117),(R Z6510 u92 92),(R u117 Z2737 117),(R u117 Z2737 117)⟩,⟨(R Z4008 u78 78),(R (R Z7142 u47 47) u95 95),(R Z4008 u78 78),(R Z4008 u78 78)⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),(R Z4406 u120 120),(R Z7353 u95 95),(R u68 Z171 68)⟩,⟨(R u68 Z999 68),(R Z5080 u109 109),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1963,Z5966,Z1963,Z1963⟩,⟨Z3229,Z6738,Z3229,Z3229⟩⟩,⟨⟨(R u4 Z346 4),(R Z4702 u126 126),(R Z7520 u92 92),(R u4 Z346 4)⟩,⟨Z1152,(R Z5279 u114 114),Z1152,Z1152⟩,⟨(R u106 Z2163 106),Z6164,(R u106 Z2163 106),(R u106 Z2163 106)⟩,⟨Z3546,(R Z6875 u47 47),Z3546,Z3546⟩⟩,⟨⟨(R u68 Z574 68),(R Z4821 u78 78),(R Z7756 u47 47),(R u68 Z574 68)⟩,⟨(R (R Z1415 u27 27) u32 32),(R Z5524 u109 109),(R (R Z1415 u27 27) u32 32),(R (R Z1415 u27 27) u32 32)⟩,⟨(R (R Z2480 u46 46) u64 64),(R Z6340 u47 47),(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,⟨Z3776,Z7048,Z3776,Z3776⟩⟩,⟨⟨(R Z756 u95 95),Z4932,(R Z756 u95 95),(R Z756 u95 95)⟩,⟨(R Z1761 u114 114),(R Z5743 u120 120),(R Z1761 u114 114),(R Z1761 u114 114)⟩,⟨(R u53 Z2755 53),Z6548,(R u53 Z2755 53),(R u53 Z2755 53)⟩,⟨(R (R Z4045 u78 78) u127 127),Z7183,(R (R Z4045 u78 78) u127 127),(R (R Z4045 u78 78) u127 127)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z4059,(R Z7191 u92 92),(R u1 Z8 1)⟩,⟨Z767,Z4941,Z767,Z767⟩,⟨Z1788,(R (R Z5752 u126 126) u127 127),Z1788,Z1788⟩,⟨(R u53 Z2761 53),(R Z6554 u46 46),(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R u1 Z176 1),(R Z4417 u127 127),(R Z7359 u47 47),(R u1 Z176 1)⟩,⟨(R u68 Z1015 68),(R Z5087 u127 127),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z1970,Z5982,Z1970,Z1970⟩,⟨(R Z3237 u47 47),(R Z6745 u47 47),(R Z3237 u47 47),(R Z3237 u47 47)⟩⟩,⟨⟨(R u68 Z361 68),(R Z4707 u127 127),(R (R Z7536 u47 47) u95 95),(R u68 Z361 68)⟩,⟨Z1162,(R (R Z5285 u109 109) u112 112),Z1162,Z1162⟩,⟨(R u106 Z2171 106),Z6178,(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨Z3568,(R Z6892 u95 95),Z3568,Z3568⟩⟩,⟨⟨(R u68 Z590 68),(R Z4840 u78 78),(R (R Z7773 u47 47) u95 95),(R u68 Z590 68)⟩,⟨(R (R Z1420 u32 32) u60 60),Z5533,(R (R Z1420 u32 32) u60 60),(R (R Z1420 u32 32) u60 60)⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z6358 u92 92),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3789,(R Z7057 u92 92),Z3789,Z3789⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4167 u114 114),(R (R Z7245 u47 47) u92 92),(R u65 Z29 65)⟩,⟨(R u65 Z851 65),(R Z4977 u126 126),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1817,(R Z5807 u120 120),Z1817,Z1817⟩,⟨(R u117 Z2844 117),Z6602,(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨Z228,(R Z4596 u112 112),(R Z7395 u47 47),Z228⟩,⟨Z1076,(R Z5159 u114 114),Z1076,Z1076⟩,⟨Z2012,Z6034,Z2012,Z2012⟩,⟨Z3375,(R Z6776 u47 47),Z3375,Z3375⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4747 u78 78) u120 120),(R Z7615 u47 47),(R u65 Z418 65)⟩,⟨Z1205,(R (R Z5312 u126 126) u127 127),Z1205,Z1205⟩,⟨(R Z2214 u47 47),Z6240,(R Z2214 u47 47),(R Z2214 u47 47)⟩,⟨Z3613,Z6922,Z3613,Z3613⟩⟩,⟨⟨(R (R Z648 u78 78) u109 109),(R (R Z4870 u78 78) u114 114),(R (R Z7843 u46 46) u47 47),(R (R Z648 u78 78) u109 109)⟩,⟨Z1505,(R (R Z5565 u109 109) u127 127),Z1505,Z1505⟩,⟨Z2658,Z6418,Z2658,Z2658⟩,⟨Z3854,(R Z7079 u47 47),Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R Z4247 u126 126),(R (R Z7287 u46 46) u47 47),(R u4 (R u1 Z90 1) 4)⟩,⟨(R Z914 u114 114),(R (R Z5029 u109 109) u112 112),(R Z914 u114 114),(R Z914 u114 114)⟩,⟨(R u68 Z1857 68),(R (R Z5831 u109 109) u127 127),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u57 Z2928 57),(R Z6662 u47 47),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R Z280 u78 78),(R Z4632 u109 109),(R Z7449 u46 46),(R Z280 u78 78)⟩,⟨Z1108,(R (R Z5181 u114 114) u126 126),Z1108,Z1108⟩,⟨Z2033,Z6078,Z2033,Z2033⟩,⟨Z3424,Z6799,Z3424,Z3424⟩⟩,⟨⟨(R u106 Z482 106),(R Z4770 u78 78),(R Z7670 u47 47),(R u106 Z482 106)⟩,⟨(R u121 Z1271 121),(R Z5365 u109 109),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2247,(R Z6280 u46 46),Z2247,Z2247⟩,⟨Z3683,(R Z6968 u47 47),Z3683,Z3683⟩⟩,⟨⟨(R Z676 u46 46),(R (R Z4889 u78 78) u114 114),(R Z676 u46 46),(R Z676 u46 46)⟩,⟨Z1567,(R Z5676 u120 120),Z1567,Z1567⟩,⟨(R u124 Z2701 124),(R Z6478 u46 46),(R u124 Z2701 124),(R u124 Z2701 124)⟩,⟨Z3885,(R Z7123 u92 92),Z3885,Z3885⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z4380,(R Z7328 u46 46),(R u68 Z160 68)⟩,⟨Z970,(R Z5050 u127 127),Z970,Z970⟩,⟨(R u117 Z1913 117),(R (R (R Z5859 u114 114) u120 120) u127 127),(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u124 (R (R (R Z3102 u92 92) u122 122) u123 123) 124),Z6721,(R u124 (R (R (R Z3102 u92 92) u122 122) u123 123) 124),(R u124 (R (R (R Z3102 u92 92) u122 122) u123 123) 124)⟩⟩,⟨⟨Z328,(R (R Z4672 u112 112) u127 127),(R Z7484 u46 46),Z328⟩,⟨Z1127,(R Z5229 u114 114),Z1127,Z1127⟩,⟨(R (R Z2081 u112 112) u120 120),(R Z6134 u95 95),(R (R Z2081 u112 112) u120 120),(R (R Z2081 u112 112) u120 120)⟩,⟨Z3493,Z6842,Z3493,Z3493⟩⟩,⟨⟨Z546,(R (R Z4793 u78 78) u114 114),(R (R Z7724 u47 47) u92 92),Z546⟩,⟨(R (R Z1336 u92 92) u122 122),(R (R Z5401 u112 112) u126 126),(R (R Z1336 u92 92) u122 122),(R (R Z1336 u92 92) u122 122)⟩,⟨(R (R (R (R Z2398 u78 78) u109 109) u112 112) u126 126),Z6318,(R (R (R (R Z2398 u78 78) u109 109) u112 112) u126 126),(R (R (R (R Z2398 u78 78) u109 109) u112 112) u126 126)⟩,⟨Z3738,(R Z7007 u95 95),Z3738,Z3738⟩⟩,⟨⟨Z735,(R Z4915 u114 114),Z735,Z735⟩,⟨(R u65 Z1698 65),(R Z5723 u126 126),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u117 Z2742 117),(R (R Z6524 u47 47) u92 92),(R u117 Z2742 117),(R u117 Z2742 117)⟩,⟨(R (R Z4019 u78 78) u109 109),(R Z7160 u47 47),(R (R Z4019 u78 78) u109 109),(R (R Z4019 u78 78) u109 109)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4098 u114 114),Z7196,(R u1 Z12 1)⟩,⟨Z780,(R Z4946 u114 114),Z780,Z780⟩,⟨Z1794,(R (R Z5792 u109 109) u120 120),Z1794,Z1794⟩,⟨(R (R (R Z2805 u114 114) u120 120) u126 126),(R Z6560 u47 47),(R (R (R Z2805 u114 114) u120 120) u126 126),(R (R (R Z2805 u114 114) u120 120) u126 126)⟩⟩,⟨⟨(R u1 Z186 1),Z4480,(R (R Z7366 u46 46) u95 95),(R u1 Z186 1)⟩,⟨(R u53 Z1032 53),(R Z5109 u114 114),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z1974,Z5992,Z1974,Z1974⟩,⟨Z3331,Z6754,Z3331,Z3331⟩⟩,⟨⟨(R u68 Z371 68),(R (R Z4719 u120 120) u127 127),(R Z7554 u47 47),(R u68 Z371 68)⟩,⟨(R Z1176 u95 95),(R (R Z5292 u112 112) u114 114),(R Z1176 u95 95),(R Z1176 u95 95)⟩,⟨(R u106 Z2180 106),Z6202,(R u106 Z2180 106),(R u106 Z2180 106)⟩,⟨Z3583,Z6902,Z3583,Z3583⟩⟩,⟨⟨Z603,(R (R Z4847 u78 78) u126 126),(R (R Z7784 u47 47) u95 95),Z603⟩,⟨Z1470,(R Z5541 u127 127),Z1470,Z1470⟩,⟨Z2581,Z6370,Z2581,Z2581⟩,⟨Z3803,Z7063,Z3803,Z3803⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4182 u126 126),(R Z7254 u47 47),(R u65 Z33 65)⟩,⟨Z871,(R Z5001 u127 127),Z871,Z871⟩,⟨(R u4 Z1827 4),(R (R Z5816 u126 126) u127 127),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2871,(R Z6618 u47 47),Z2871,Z2871⟩⟩,⟨⟨Z249,(R Z4606 u120 120),(R Z7412 u92 92),Z249⟩,⟨Z1090,(R Z5164 u127 127),Z1090,Z1090⟩,⟨Z2020,Z6042,Z2020,Z2020⟩,⟨Z3382,(R Z6782 u92 92),Z3382,Z3382⟩⟩,⟨⟨(R u65 Z427 65),(R Z4754 u78 78),(R Z7633 u92 92),(R u65 Z427 65)⟩,⟨(R u96 Z1213 96),(R Z5332 u109 109),(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨Z2222,(R Z6252 u92 92),Z2222,Z2222⟩,⟨Z3635,(R Z6928 u46 46),Z3635,Z3635⟩⟩,⟨⟨Z653,(R (R Z4875 u78 78) u127 127),Z653,Z653⟩,⟨Z1509,(R (R Z5571 u112 112) u127 127),Z1509,Z1509⟩,⟨(R Z2663 u123 123),(R Z6440 u47 47),(R Z2663 u123 123),(R Z2663 u123 123)⟩,⟨Z3873,(R Z7086 u95 95),Z3873,Z3873⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z4278,(R Z7296 u92 92),(R u68 (R u65 Z116 65) 68)⟩,⟨(R Z938 u27 27),(R (R Z5034 u109 109) u126 126),(R Z938 u27 27),(R Z938 u27 27)⟩,⟨(R u68 Z1863 68),(R (R (R Z5839 u112 112) u114 114) u120 120),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u121 Z2941 121),(R Z6676 u46 46),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z303,(R (R Z4643 u109 109) u126 126),(R (R Z7457 u46 46) u95 95),Z303⟩,⟨Z1115,(R (R Z5189 u120 120) u127 127),Z1115,Z1115⟩,⟨Z2044,(R Z6090 u47 47),Z2044,Z2044⟩,⟨Z3430,(R Z6809 u95 95),Z3430,Z3430⟩⟩,⟨⟨Z515,(R (R Z4777 u78 78) u112 112),(R Z7679 u47 47),Z515⟩,⟨(R u121 Z1279 121),(R Z5382 u109 109),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R Z2267 u60 60),Z6288,(R Z2267 u60 60),(R Z2267 u60 60)⟩,⟨Z3719,(R Z6979 u47 47),Z3719,Z3719⟩⟩,⟨⟨Z707,(R (R Z4894 u78 78) u120 120),Z707,Z707⟩,⟨(R (R Z1574 u27 27) u32 32),(R (R Z5686 u109 109) u127 127),(R (R Z1574 u27 27) u32 32),(R (R Z1574 u27 27) u32 32)⟩,⟨(R u53 Z2725 53),Z6486,(R u53 Z2725 53),(R u53 Z2725 53)⟩,⟨(R Z3977 u78 78),(R Z7128 u95 95),(R Z3977 u78 78),(R Z3977 u78 78)⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),(R Z4390 u109 109),Z7338,(R u68 Z164 68)⟩,⟨(R u4 Z980 4),(R Z5065 u109 109),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R Z1945 u46 46),(R (R Z5868 u126 126) u127 127),(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u57 (R u53 Z3123 53) 57),(R Z6728 u47 47),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨Z333,(R (R Z4679 u114 114) u120 120),(R Z7508 u46 46),Z333⟩,⟨Z1132,(R Z5257 u127 127),Z1132,Z1132⟩,⟨(R u57 Z2100 57),Z6148,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨Z3506,(R (R Z6852 u46 46) u95 95),Z3506,Z3506⟩⟩,⟨⟨(R u4 Z555 4),(R (R Z4798 u78 78) u127 127),(R Z7735 u95 95),(R u4 Z555 4)⟩,⟨(R (R Z1340 u92 92) u122 122),(R Z5408 u120 120),(R (R Z1340 u92 92) u122 122),(R (R Z1340 u92 92) u122 122)⟩,⟨(R (R (R Z2450 u109 109) u112 112) u127 127),Z6326,(R (R (R Z2450 u109 109) u112 112) u127 127),(R (R (R Z2450 u109 109) u112 112) u127 127)⟩,⟨Z3758,(R Z7024 u47 47),Z3758,Z3758⟩⟩,⟨⟨Z742,Z4921,Z742,Z742⟩,⟨(R Z1734 u42 42),(R (R Z5731 u109 109) u127 127),(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R u117 Z2747 117),Z6537,(R u117 Z2747 117),(R u117 Z2747 117)⟩,⟨(R (R Z4026 u78 78) u114 114),(R Z7170 u47 47),(R (R Z4026 u78 78) u114 114),(R (R Z4026 u78 78) u114 114)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4117 u127 127),(R Z7212 u47 47),(R u1 Z16 1)⟩,⟨(R Z784 u32 32),Z4967,(R Z784 u32 32),(R Z784 u32 32)⟩,⟨Z1802,(R Z5797 u112 112),Z1802,Z1802⟩,⟨(R u53 Z2809 53),(R Z6572 u95 95),(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R u65 Z207 65),(R Z4510 u127 127),(R Z7379 u46 46),(R u65 Z207 65)⟩,⟨(R u117 Z1056 117),Z5129,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1984,Z6006,Z1984,Z1984⟩,⟨Z3351,Z6766,Z3351,Z3351⟩⟩,⟨⟨(R u68 Z378 68),(R (R Z4731 u126 126) u127 127),(R Z7574 u46 46),(R u68 Z378 68)⟩,⟨(R Z1180 u95 95),(R (R Z5297 u112 112) u127 127),(R Z1180 u95 95),(R Z1180 u95 95)⟩,⟨(R (R u106 Z2187 106) u122 122),(R Z6218 u46 46),(R (R u106 Z2187 106) u122 122),(R (R u106 Z2187 106) u122 122)⟩,⟨Z3591,Z6910,Z3591,Z3591⟩⟩,⟨⟨Z618,(R (R Z4852 u78 78) u112 112),(R (R Z7794 u47 47) u95 95),Z618⟩,⟨Z1479,Z5554,Z1479,Z1479⟩,⟨Z2623,(R Z6386 u46 46),Z2623,Z2623⟩,⟨Z3827,Z7069,Z3827,Z3827⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z4218,(R (R Z7261 u46 46) u95 95),(R u4 (R u1 Z38 1) 4)⟩,⟨Z882,(R Z5011 u127 127),Z882,Z882⟩,⟨(R u4 Z1834 4),(R (R (R Z5821 u109 109) u112 112) u126 126),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R Z2883 u64 64),(R Z6638 u46 46),(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨Z257,(R Z4616 u126 126),Z7428,Z257⟩,⟨Z1098,(R (R Z5170 u109 109) u126 126),Z1098,Z1098⟩,⟨Z2024,Z6054,Z2024,Z2024⟩,⟨Z3388,Z6787,Z3388,Z3388⟩⟩,⟨⟨Z436,(R (R Z4760 u78 78) u109 109),(R Z7643 u95 95),Z436⟩,⟨(R Z1231 u120 120),(R Z5338 u126 126),(R Z1231 u120 120),(R Z1231 u120 120)⟩,⟨Z2230,(R Z6260 u95 95),Z2230,Z2230⟩,⟨Z3642,Z6936,Z3642,Z3642⟩⟩,⟨⟨Z658,(R (R (R Z4879 u78 78) u109 109) u120 120),Z658,Z658⟩,⟨Z1519,(R (R Z5576 u114 114) u127 127),Z1519,Z1519⟩,⟨Z2669,Z6454,Z2669,Z2669⟩,⟨Z3877,(R Z7098 u95 95),Z3877,Z3877⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),(R Z4298 u120 120),Z7302,(R u4 Z145 4)⟩,⟨(R u91 Z948 91),(R (R Z5038 u112 112) u120 120),(R u91 Z948 91),(R u91 Z948 91)⟩,⟨(R u53 Z1879 53),(R (R Z5845 u112 112) u126 126),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R (R (R u121 Z2945 121) u122 122) u123 123),(R (R Z6692 u46 46) u47 47),(R (R (R u121 Z2945 121) u122 122) u123 123),(R (R (R u121 Z2945 121) u122 122) u123 123)⟩⟩,⟨⟨Z311,(R (R Z4647 u109 109) u127 127),(R Z7470 u46 46),Z311⟩,⟨Z1119,(R Z5201 u112 112),Z1119,Z1119⟩,⟨Z2053,Z6106,Z2053,Z2053⟩,⟨Z3469,Z6823,Z3469,Z3469⟩⟩,⟨⟨(R u91 Z525 91),(R (R Z4782 u78 78) u126 126),(R Z7691 u92 92),(R u91 Z525 91)⟩,⟨Z1300,(R Z5388 u126 126),Z1300,Z1300⟩,⟨(R u124 Z2278 124),Z6302,(R u124 Z2278 124),(R u124 Z2278 124)⟩,⟨Z3726,(R Z6992 u95 95),Z3726,Z3726⟩⟩,⟨⟨Z713,(R (R (R Z4900 u78 78) u120 120) u127 127),Z713,Z713⟩,⟨(R u128 (R u96 Z1647 96) 128),(R (R Z5703 u120 120) u126 126),(R u128 (R u96 Z1647 96) 128),(R u128 (R u96 Z1647 96) 128)⟩,⟨(R u53 Z2732 53),(R (R Z6500 u92 92) u95 95),(R u53 Z2732 53),(R u53 Z2732 53)⟩,⟨(R Z3987 u78 78),(R Z7134 u47 47),(R Z3987 u78 78),(R Z3987 u78 78)⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),(R Z4396 u112 112),(R (R Z7344 u92 92) u95 95),(R u68 Z168 68)⟩,⟨(R u4 Z987 4),Z5076,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1959,Z5958,Z1959,Z1959⟩,⟨(R (R Z3181 u46 46) u64 64),Z6735,(R (R Z3181 u46 46) u64 64),(R (R Z3181 u46 46) u64 64)⟩⟩,⟨⟨(R u4 Z340 4),(R Z4694 u120 120),(R (R Z7513 u92 92) u95 95),(R u4 Z340 4)⟩,⟨Z1146,(R Z5267 u127 127),Z1146,Z1146⟩,⟨(R u121 (R u106 Z2119 106) 121),(R Z6158 u47 47),(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨Z3536,(R Z6870 u46 46),Z3536,Z3536⟩⟩,⟨⟨(R u4 Z563 4),(R (R Z4818 u78 78) u109 109),(R Z7750 u46 46),(R u4 Z563 4)⟩,⟨(R (R (R u91 Z1391 91) u92 92) u123 123),(R (R Z5417 u126 126) u127 127),(R (R (R u91 Z1391 91) u92 92) u123 123),(R (R (R u91 Z1391 91) u92 92) u123 123)⟩,⟨(R (R (R Z2475 u46 46) u47 47) u64 64),(R Z6336 u46 46),(R (R (R Z2475 u46 46) u47 47) u64 64),(R (R (R Z2475 u46 46) u47 47) u64 64)⟩,⟨Z3762,(R Z7032 u46 46),Z3762,Z3762⟩⟩,⟨⟨(R Z752 u95 95),(R Z4929 u109 109),(R Z752 u95 95),(R Z752 u95 95)⟩,⟨(R u106 Z1740 106),(R (R Z5739 u114 114) u120 120),(R u106 Z1740 106),(R u106 Z1740 106)⟩,⟨(R u117 Z2751 117),Z6542,(R u117 Z2751 117),(R u117 Z2751 117)⟩,⟨(R (R Z4041 u78 78) u126 126),Z7178,(R (R Z4041 u78 78) u126 126),(R (R Z4041 u78 78) u126 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4126,(R Z7235 u47 47),(R u65 Z24 65)⟩,⟨(R u1 Z814 1),(R Z4972 u112 112),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1813,(R Z5802 u114 114),Z1813,Z1813⟩,⟨(R u53 Z2819 53),(R Z6584 u95 95),(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u65 Z214 65),(R Z4539 u120 120),(R Z7388 u46 46),(R u65 Z214 65)⟩,⟨(R u117 Z1064 117),(R Z5144 u120 120),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R Z2003 u47 47),(R Z6018 u47 47),(R Z2003 u47 47),(R Z2003 u47 47)⟩,⟨Z3357,(R Z6770 u95 95),Z3357,Z3357⟩⟩,⟨⟨(R u1 Z389 1),(R Z4737 u78 78),(R Z7594 u47 47),(R u1 Z389 1)⟩,⟨Z1189,(R Z5305 u126 126),Z1189,Z1189⟩,⟨(R Z2210 u47 47),Z6226,(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨Z3603,Z6915,Z3603,Z3603⟩⟩,⟨⟨Z637,(R (R Z4857 u78 78) u126 126),(R Z7824 u47 47),Z637⟩,⟨(R Z1497 u95 95),(R (R Z5559 u109 109) u112 112),(R Z1497 u95 95),(R Z1497 u95 95)⟩,⟨Z2639,(R Z6406 u92 92),Z2639,Z2639⟩,⟨Z3832,(R Z7073 u95 95),Z3832,Z3832⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R Z4227 u112 112),(R Z7274 u46 46),(R u68 (R u65 Z64 65) 68)⟩,⟨Z895,Z5024,Z895,Z895⟩,⟨(R u68 Z1848 68),(R (R (R Z5826 u109 109) u114 114) u126 126),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u57 Z2918 57),Z6654,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R Z275 u78 78),(R (R Z4623 u109 109) u112 112),(R Z7439 u92 92),(R Z275 u78 78)⟩,⟨Z1103,(R (R Z5176 u112 112) u126 126),Z1103,Z1103⟩,⟨Z2028,Z6070,Z2028,Z2028⟩,⟨Z3417,Z6791,Z3417,Z3417⟩⟩,⟨⟨(R Z462 u42 42),(R (R Z4764 u78 78) u120 120),(R Z7649 u47 47),(R Z462 u42 42)⟩,⟨(R u57 Z1254 57),(R Z5359 u120 120),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R Z2239 u123 123),Z6268,(R Z2239 u123 123),(R Z2239 u123 123)⟩,⟨Z3671,(R Z6943 u47 47),Z3671,Z3671⟩⟩,⟨⟨Z666,(R (R Z4884 u78 78) u112 112),Z666,Z666⟩,⟨(R u96 Z1528 96),(R (R Z5582 u120 120) u126 126),(R u96 Z1528 96),(R u96 Z1528 96)⟩,⟨Z2678,Z6466,Z2678,Z2678⟩,⟨Z3881,(R Z7114 u46 46),Z3881,Z3881⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),(R Z4311 u127 127),Z7310,(R u4 Z153 4)⟩,⟨Z956,(R (R Z5043 u114 114) u120 120),Z956,Z956⟩,⟨(R u117 Z1900 117),(R (R (R Z5852 u112 112) u126 126) u127 127),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u57 Z3010 57),(R Z6704 u47 47),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨Z321,(R (R Z4667 u112 112) u126 126),Z7477,Z321⟩,⟨Z1123,(R Z5207 u127 127),Z1123,Z1123⟩,⟨(R (R Z2077 u112 112) u120 120),(R Z6126 u92 92),(R (R Z2077 u112 112) u120 120),(R (R Z2077 u112 112) u120 120)⟩,⟨Z3473,(R (R Z6830 u92 92) u95 95),Z3473,Z3473⟩⟩,⟨⟨Z532,(R Z4788 u78 78),(R (R (R Z7702 u47 47) u92 92) u95 95),Z532⟩,⟨Z1313,(R (R Z5395 u109 109) u126 126),Z1313,Z1313⟩,⟨(R (R Z2318 u46 46) u47 47),Z6309,(R (R Z2318 u46 46) u47 47),(R (R Z2318 u46 46) u47 47)⟩,⟨Z3732,(R Z7003 u95 95),Z3732,Z3732⟩⟩,⟨⟨Z722,Z4907,Z722,Z722⟩,⟨Z1659,(R Z5718 u112 112),Z1659,Z1659⟩,⟨(R u117 Z2738 117),(R Z6514 u92 92),(R u117 Z2738 117),(R u117 Z2738 117)⟩,⟨(R Z4013 u78 78),(R Z7149 u47 47),(R Z4013 u78 78),(R Z4013 u78 78)⟩⟩⟩,⟨⟨⟨(R u68 Z172 68),(R Z4407 u120 120),Z7354,(R u68 Z172 68)⟩,⟨(R u68 Z1002 68),(R Z5081 u112 112),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z1964,Z5970,Z1964,Z1964⟩,⟨(R (R Z3232 u47 47) u64 64),(R Z6739 u95 95),(R (R Z3232 u47 47) u64 64),(R (R Z3232 u47 47) u64 64)⟩⟩,⟨⟨(R u4 Z347 4),(R Z4703 u126 126),(R Z7522 u95 95),(R u4 Z347 4)⟩,⟨Z1154,Z5280,Z1154,Z1154⟩,⟨(R u106 Z2164 106),Z6170,(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨Z3547,(R (R Z6878 u46 46) u47 47),Z3547,Z3547⟩⟩,⟨⟨(R u68 Z577 68),(R (R Z4822 u78 78) u120 120),(R Z7759 u46 46),(R u68 Z577 68)⟩,⟨(R (R (R Z1416 u27 27) u32 32) u60 60),(R Z5526 u114 114),(R (R (R Z1416 u27 27) u32 32) u60 60),(R (R (R Z1416 u27 27) u32 32) u60 60)⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6342,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3778,(R Z7050 u47 47),Z3778,Z3778⟩⟩,⟨⟨(R Z757 u95 95),(R Z4933 u120 120),(R Z757 u95 95),(R Z757 u95 95)⟩,⟨Z1765,(R Z5745 u126 126),Z1765,Z1765⟩,⟨(R u53 Z2756 53),Z6549,(R u53 Z2756 53),(R u53 Z2756 53)⟩,⟨(R (R Z4046 u78 78) u127 127),(R Z7184 u46 46),(R (R Z4046 u78 78) u127 127),(R (R Z4046 u78 78) u127 127)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4067,Z7192,(R u1 Z9 1)⟩,⟨Z771,Z4943,Z771,Z771⟩,⟨Z1789,(R (R Z5789 u109 109) u112 112),Z1789,Z1789⟩,⟨(R u53 Z2762 53),(R Z6556 u46 46),(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R u1 Z180 1),(R Z4418 u127 127),Z7360,(R u1 Z180 1)⟩,⟨(R Z1018 u92 92),Z5103,(R Z1018 u92 92),(R Z1018 u92 92)⟩,⟨Z1971,(R Z5986 u92 92),Z1971,Z1971⟩,⟨Z3317,Z6746,Z3317,Z3317⟩⟩,⟨⟨(R u68 Z365 68),(R (R Z4714 u120 120) u126 126),(R Z7542 u46 46),(R u68 Z365 68)⟩,⟨Z1165,(R (R Z5288 u109 109) u120 120),Z1165,Z1165⟩,⟨(R u106 Z2173 106),Z6182,(R u106 Z2173 106),(R u106 Z2173 106)⟩,⟨Z3570,(R Z6897 u46 46),Z3570,Z3570⟩⟩,⟨⟨(R Z595 u92 92),(R (R Z4841 u78 78) u109 109),(R (R Z7778 u46 46) u95 95),(R Z595 u92 92)⟩,⟨Z1447,Z5537,Z1447,Z1447⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6361,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3794,Z7058,Z3794,Z3794⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4171,(R Z7248 u95 95),(R u65 Z30 65)⟩,⟨Z859,(R Z4978 u127 127),Z859,Z859⟩,⟨Z1818,(R Z5809 u126 126),Z1818,Z1818⟩,⟨(R u117 Z2845 117),Z6606,(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨Z236,(R Z4598 u114 114),Z7399,Z236⟩,⟨Z1079,Z5160,Z1079,Z1079⟩,⟨Z2014,Z6036,Z2014,Z2014⟩,⟨Z3376,Z6777,Z3376,Z3376⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4749 u78 78) u126 126),(R Z7620 u47 47),(R u65 Z421 65)⟩,⟨(R Z1207 u32 32),Z5328,(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨(R Z2215 u47 47),Z6242,(R Z2215 u47 47),(R Z2215 u47 47)⟩,⟨Z3620,(R Z6923 u95 95),Z3620,Z3620⟩⟩,⟨⟨(R (R Z649 u78 78) u109 109),(R Z4871 u78 78),(R Z7844 u46 46),(R (R Z649 u78 78) u109 109)⟩,⟨Z1506,(R (R Z5566 u112 112) u114 114),Z1506,Z1506⟩,⟨(R Z2660 u123 123),Z6422,(R Z2660 u123 123),(R Z2660 u123 123)⟩,⟨Z3861,Z7080,Z3861,Z3861⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R Z4250 u127 127),(R Z7290 u47 47),(R u4 (R u1 Z91 1) 4)⟩,⟨(R Z915 u114 114),(R (R Z5030 u109 109) u114 114),(R Z915 u114 114),(R Z915 u114 114)⟩,⟨(R u68 Z1859 68),(R (R (R Z5833 u109 109) u120 120) u126 126),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u57 Z2929 57),(R Z6664 u47 47),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z281,(R (R Z4636 u109 109) u120 120),(R Z7450 u47 47),Z281⟩,⟨Z1110,(R (R Z5182 u114 114) u127 127),Z1110,Z1110⟩,⟨Z2036,Z6082,Z2036,Z2036⟩,⟨Z3425,Z6801,Z3425,Z3425⟩⟩,⟨⟨(R Z487 u78 78),(R Z4773 u78 78),(R Z7674 u46 46),(R Z487 u78 78)⟩,⟨(R u121 (R u91 Z1274 91) 121),(R Z5369 u120 120),(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨Z2249,(R Z6282 u47 47),Z2249,Z2249⟩,⟨Z3684,Z6972,Z3684,Z3684⟩⟩,⟨⟨(R Z678 u46 46),(R (R (R Z4890 u78 78) u114 114) u120 120),(R Z678 u46 46),(R Z678 u46 46)⟩,⟨Z1568,(R Z5678 u126 126),Z1568,Z1568⟩,⟨(R (R Z2715 u114 114) u120 120),(R Z6480 u46 46),(R (R Z2715 u114 114) u120 120),(R (R Z2715 u114 114) u120 120)⟩,⟨Z3886,(R (R Z7124 u46 46) u92 92),Z3886,Z3886⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z4386,(R Z7329 u47 47),(R u68 Z161 68)⟩,⟨(R u4 Z973 4),(R (R Z5052 u120 120) u126 126),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1924,(R (R (R Z5862 u114 114) u126 126) u127 127),Z1924,Z1924⟩,⟨(R u57 (R u53 Z3110 53) 57),(R Z6722 u95 95),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨Z329,(R Z4673 u114 114),(R Z7486 u47 47),Z329⟩,⟨Z1128,(R Z5231 u120 120),Z1128,Z1128⟩,⟨(R (R Z2082 u112 112) u120 120),Z6138,(R (R Z2082 u112 112) u120 120),(R (R Z2082 u112 112) u120 120)⟩,⟨Z3498,Z6843,Z3498,Z3498⟩⟩,⟨⟨(R u4 Z548 4),(R Z4794 u78 78),(R (R (R Z7727 u46 46) u47 47) u92 92),(R u4 Z548 4)⟩,⟨(R (R Z1337 u92 92) u122 122),(R (R Z5402 u112 112) u127 127),(R (R Z1337 u92 92) u122 122),(R (R Z1337 u92 92) u122 122)⟩,⟨Z2445,Z6320,Z2445,Z2445⟩,⟨Z3739,(R Z7018 u46 46),Z3739,Z3739⟩⟩,⟨⟨Z736,Z4916,Z736,Z736⟩,⟨(R u65 Z1700 65),(R Z5724 u127 127),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u117 Z2743 117),(R Z6526 u92 92),(R u117 Z2743 117),(R u117 Z2743 117)⟩,⟨(R (R Z4021 u78 78) u112 112),(R Z7164 u47 47),(R (R Z4021 u78 78) u112 112),(R (R Z4021 u78 78) u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4103,Z7197,(R u1 Z13 1)⟩,⟨(R Z781 u32 32),Z4947,(R Z781 u32 32),(R Z781 u32 32)⟩,⟨Z1796,(R (R Z5794 u109 109) u126 126),Z1796,Z1796⟩,⟨Z2806,Z6561,Z2806,Z2806⟩⟩,⟨⟨(R u1 Z193 1),(R Z4487 u112 112),(R (R Z7367 u47 47) u95 95),(R u1 Z193 1)⟩,⟨(R u53 Z1038 53),(R Z5111 u120 120),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z1975,(R Z5994 u95 95),Z1975,Z1975⟩,⟨Z3333,(R Z6760 u46 46),Z3333,Z3333⟩⟩,⟨⟨(R u68 Z372 68),(R (R Z4720 u120 120) u127 127),(R Z7558 u47 47),(R u68 Z372 68)⟩,⟨(R Z1177 u95 95),(R Z5293 u112 112),(R Z1177 u95 95),(R Z1177 u95 95)⟩,⟨(R (R u106 Z2183 106) u122 122),Z6206,(R (R u106 Z2183 106) u122 122),(R (R u106 Z2183 106) u122 122)⟩,⟨Z3585,Z6905,Z3585,Z3585⟩⟩,⟨⟨Z606,(R (R Z4848 u78 78) u127 127),(R (R Z7787 u46 46) u95 95),Z606⟩,⟨Z1471,(R Z5551 u109 109),Z1471,Z1471⟩,⟨Z2582,Z6374,Z2582,Z2582⟩,⟨Z3806,(R Z7064 u46 46),Z3806,Z3806⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4186 u127 127),Z7255,(R u65 Z34 65)⟩,⟨Z873,(R Z5004 u109 109),Z873,Z873⟩,⟨(R u4 Z1828 4),(R (R (R Z5817 u109 109) u112 112) u114 114),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2878,(R Z6620 u47 47),Z2878,Z2878⟩⟩,⟨⟨Z250,(R Z4607 u120 120),(R Z7419 u46 46),Z250⟩,⟨Z1092,(R (R Z5165 u109 109) u112 112),Z1092,Z1092⟩,⟨Z2021,Z6044,Z2021,Z2021⟩,⟨Z3384,Z6783,Z3384,Z3384⟩⟩,⟨⟨(R u65 Z428 65),(R Z4756 u78 78),(R (R Z7639 u46 46) u92 92),(R u65 Z428 65)⟩,⟨(R u96 Z1216 96),(R Z5333 u112 112),(R u96 Z1216 96),(R u96 Z1216 96)⟩,⟨Z2224,Z6253,Z2224,Z2224⟩,⟨Z3637,(R Z6929 u47 47),Z3637,Z3637⟩⟩,⟨⟨Z654,(R (R (R Z4876 u78 78) u109 109) u112 112),Z654,Z654⟩,⟨Z1510,(R Z5572 u114 114),Z1510,Z1510⟩,⟨(R Z2665 u123 123),Z6442,(R Z2665 u123 123),(R Z2665 u123 123)⟩,⟨Z3874,Z7087,Z3874,Z3874⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z4280,Z7297,(R u68 (R u65 Z117 65) 68)⟩,⟨Z940,(R (R Z5035 u109 109) u127 127),Z940,Z940⟩,⟨(R u68 Z1864 68),(R (R (R Z5841 u112 112) u114 114) u126 126),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u121 Z2942 121),(R Z6678 u47 47),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z304,(R (R Z4644 u109 109) u126 126),(R (R Z7458 u47 47) u95 95),Z304⟩,⟨Z1116,(R (R Z5192 u126 126) u127 127),Z1116,Z1116⟩,⟨Z2047,(R Z6092 u47 47),Z2047,Z2047⟩,⟨Z3441,(R Z6815 u47 47),Z3441,Z3441⟩⟩,⟨⟨(R Z517 u27 27),(R (R Z4778 u78 78) u114 114),(R (R Z7682 u46 46) u47 47),(R Z517 u27 27)⟩,⟨(R u121 Z1280 121),(R Z5383 u112 112),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R (R Z2268 u42 42) u60 60),Z6294,(R (R Z2268 u42 42) u60 60),(R (R Z2268 u42 42) u60 60)⟩,⟨Z3721,(R Z6982 u92 92),Z3721,Z3721⟩⟩,⟨⟨Z708,(R (R Z4896 u78 78) u126 126),Z708,Z708⟩,⟨(R (R Z1576 u27 27) u32 32),(R (R Z5691 u112 112) u126 126),(R (R Z1576 u27 27) u32 32),(R (R Z1576 u27 27) u32 32)⟩,⟨(R u53 Z2728 53),(R Z6493 u92 92),(R u53 Z2728 53),(R u53 Z2728 53)⟩,⟨(R Z3979 u78 78),Z7131,(R Z3979 u78 78),(R Z3979 u78 78)⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),(R Z4391 u109 109),(R Z7339 u46 46),(R u68 Z165 68)⟩,⟨(R u4 Z982 4),(R Z5067 u114 114),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1947,(R (R (R Z5871 u120 120) u126 126) u127 127),Z1947,Z1947⟩,⟨(R u121 (R u117 Z3149 117) 121),Z6732,(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨Z334,(R (R Z4686 u114 114) u126 126),(R Z7509 u47 47),Z334⟩,⟨Z1134,(R Z5261 u112 112),Z1134,Z1134⟩,⟨(R u57 Z2102 57),Z6150,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨Z3527,(R (R Z6853 u47 47) u95 95),Z3527,Z3527⟩⟩,⟨⟨(R u4 Z557 4),(R Z4814 u78 78),(R (R Z7737 u46 46) u95 95),(R u4 Z557 4)⟩,⟨(R u91 Z1381 91),(R Z5411 u127 127),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R (R (R Z2451 u109 109) u112 112) u127 127),Z6328,(R (R (R Z2451 u109 109) u112 112) u127 127),(R (R (R Z2451 u109 109) u112 112) u127 127)⟩,⟨Z3759,(R Z7027 u46 46),Z3759,Z3759⟩⟩,⟨⟨Z744,Z4923,Z744,Z744⟩,⟨Z1735,(R (R Z5734 u112 112) u120 120),Z1735,Z1735⟩,⟨(R u117 Z2748 117),Z6538,(R u117 Z2748 117),(R u117 Z2748 117)⟩,⟨(R (R Z4027 u78 78) u114 114),Z7173,(R (R Z4027 u78 78) u114 114),(R (R Z4027 u78 78) u114 114)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4118 u127 127),(R Z7224 u47 47),(R u1 Z18 1)⟩,⟨(R u96 Z790 96),Z4968,(R u96 Z790 96),(R u96 Z790 96)⟩,⟨Z1803,(R (R Z5798 u112 112) u120 120),Z1803,Z1803⟩,⟨(R u53 Z2810 53),(R Z6576 u95 95),(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R u65 Z208 65),(R Z4511 u127 127),(R Z7380 u47 47),(R u65 Z208 65)⟩,⟨(R u117 Z1058 117),(R Z5134 u120 120),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R Z1998 u47 47),Z6010,(R Z1998 u47 47),(R Z1998 u47 47)⟩,⟨Z3352,Z6767,Z3352,Z3352⟩⟩,⟨⟨(R u68 Z379 68),(R Z4733 u78 78),(R Z7575 u47 47),(R u68 Z379 68)⟩,⟨(R Z1181 u95 95),(R Z5298 u114 114),(R Z1181 u95 95),(R Z1181 u95 95)⟩,⟨(R (R u106 Z2188 106) u122 122),(R Z6220 u46 46),(R (R u106 Z2188 106) u122 122),(R (R u106 Z2188 106) u122 122)⟩,⟨Z3594,Z6911,Z3594,Z3594⟩⟩,⟨⟨Z619,(R (R Z4853 u78 78) u114 114),Z7797,Z619⟩,⟨Z1481,(R Z5555 u120 120),Z1481,Z1481⟩,⟨Z2634,(R Z6390 u47 47),Z2634,Z2634⟩,⟨Z3829,Z7070,Z3829,Z3829⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z4219,(R (R Z7262 u47 47) u95 95),(R u4 (R u1 Z39 1) 4)⟩,⟨Z885,(R Z5021 u109 109),Z885,Z885⟩,⟨(R u4 Z1836 4),(R (R (R Z5822 u109 109) u112 112) u127 127),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u57 Z2914 57),(R Z6642 u47 47),(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨Z258,(R Z4617 u127 127),(R Z7430 u46 46),Z258⟩,⟨Z1100,(R (R Z5171 u109 109) u127 127),Z1100,Z1100⟩,⟨Z2025,(R Z6058 u92 92),Z2025,Z2025⟩,⟨Z3412,Z6788,Z3412,Z3412⟩⟩,⟨⟨Z440,(R (R Z4761 u78 78) u112 112),Z7644,Z440⟩,⟨Z1235,(R Z5339 u127 127),Z1235,Z1235⟩,⟨Z2233,Z6262,Z2233,Z2233⟩,⟨Z3644,(R Z6937 u95 95),Z3644,Z3644⟩⟩,⟨⟨Z660,(R (R (R Z4881 u78 78) u109 109) u126 126),Z660,Z660⟩,⟨Z1520,(R Z5577 u120 120),Z1520,Z1520⟩,⟨Z2670,(R Z6458 u95 95),Z2670,Z2670⟩,⟨Z3878,(R Z7107 u92 92),Z3878,Z3878⟩⟩⟩,⟨⟨⟨(R u4 Z146 4),(R Z4306 u126 126),(R Z7303 u46 46),(R u4 Z146 4)⟩,⟨Z950,(R (R Z5040 u112 112) u126 126),Z950,Z950⟩,⟨(R u53 Z1885 53),(R (R Z5846 u112 112) u127 127),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u57 Z2951 57),(R Z6694 u46 46),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z315,(R (R Z4660 u112 112) u120 120),(R Z7471 u47 47),Z315⟩,⟨Z1120,(R Z5202 u114 114),Z1120,Z1120⟩,⟨Z2056,Z6110,Z2056,Z2056⟩,⟨Z3470,(R Z6825 u46 46),Z3470,Z3470⟩⟩,⟨⟨Z526,(R (R Z4783 u78 78) u127 127),(R (R Z7693 u46 46) u92 92),Z526⟩,⟨Z1302,(R Z5389 u127 127),Z1302,Z1302⟩,⟨(R u124 (R u106 Z2282 106) 124),Z6304,(R u124 (R u106 Z2282 106) 124),(R u124 (R u106 Z2282 106) 124)⟩,⟨Z3727,Z6995,Z3727,Z3727⟩⟩,⟨⟨Z716,(R (R (R Z4903 u78 78) u126 126) u127 127),Z716,Z716⟩,⟨(R u128 (R u96 Z1648 96) 128),(R (R Z5704 u120 120) u127 127),(R u128 (R u96 Z1648 96) 128),(R u128 (R u96 Z1648 96) 128)⟩,⟨(R u53 Z2735 53),(R Z6502 u92 92),(R u53 Z2735 53),(R u53 Z2735 53)⟩,⟨(R Z3994 u78 78),Z7135,(R Z3994 u78 78),(R Z3994 u78 78)⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),(R Z4398 u114 114),(R (R Z7349 u46 46) u92 92),(R u68 Z169 68)⟩,⟨(R u4 Z989 4),Z5077,(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z1961,Z5960,Z1961,Z1961⟩,⟨(R (R Z3182 u46 46) u64 64),Z6736,(R (R Z3182 u46 46) u64 64),(R (R Z3182 u46 46) u64 64)⟩⟩,⟨⟨(R u4 Z341 4),(R Z4695 u120 120),(R (R Z7518 u46 46) u92 92),(R u4 Z341 4)⟩,⟨Z1150,(R Z5277 u109 109),Z1150,Z1150⟩,⟨(R u121 Z2123 121),(R Z6160 u47 47),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z3540,(R Z6871 u47 47),Z3540,Z3540⟩⟩,⟨⟨(R u4 Z564 4),(R (R Z4819 u78 78) u112 112),(R Z7751 u47 47),(R u4 Z564 4)⟩,⟨(R (R (R (R u91 Z1392 91) u92 92) u95 95) u123 123),Z5521,(R (R (R (R u91 Z1392 91) u92 92) u95 95) u123 123),(R (R (R (R u91 Z1392 91) u92 92) u95 95) u123 123)⟩,⟨(R (R (R Z2477 u46 46) u47 47) u64 64),(R Z6337 u47 47),(R (R (R Z2477 u46 46) u47 47) u64 64),(R (R (R Z2477 u46 46) u47 47) u64 64)⟩,⟨Z3763,Z7038,Z3763,Z3763⟩⟩,⟨⟨(R Z754 u95 95),(R Z4930 u112 112),(R Z754 u95 95),(R Z754 u95 95)⟩,⟨(R u106 Z1743 106),(R (R Z5741 u114 114) u126 126),(R u106 Z1743 106),(R u106 Z1743 106)⟩,⟨(R u117 Z2752 117),Z6545,(R u117 Z2752 117),(R u117 Z2752 117)⟩,⟨(R (R Z4042 u78 78) u126 126),(R Z7179 u95 95),(R (R Z4042 u78 78) u126 126),(R (R Z4042 u78 78) u126 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4134,(R Z7238 u92 92),(R u65 Z25 65)⟩,⟨(R u65 Z840 65),(R Z4973 u114 114),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1814,(R (R Z5803 u114 114) u120 120),Z1814,Z1814⟩,⟨(R u53 Z2820 53),(R (R Z6588 u46 46) u95 95),(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R u65 Z218 65),(R Z4550 u127 127),(R Z7389 u47 47),(R u65 Z218 65)⟩,⟨(R u117 Z1065 117),(R Z5146 u126 126),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z2008,(R Z6020 u47 47),Z2008,Z2008⟩,⟨Z3359,Z6773,Z3359,Z3359⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4744 u78 78) u112 112),(R (R Z7601 u46 46) u95 95),(R u1 Z392 1)⟩,⟨Z1192,(R Z5306 u127 127),Z1192,Z1192⟩,⟨(R Z2211 u47 47),Z6234,(R Z2211 u47 47),(R Z2211 u47 47)⟩,⟨Z3606,Z6917,Z3606,Z3606⟩⟩,⟨⟨Z639,(R (R Z4858 u78 78) u127 127),(R Z7833 u46 46),Z639⟩,⟨Z1498,(R Z5561 u109 109),Z1498,Z1498⟩,⟨Z2645,Z6409,Z2645,Z2645⟩,⟨Z3833,Z7076,Z3833,Z3833⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R Z4238 u120 120),(R Z7275 u47 47),(R u68 (R u65 Z65 65) 68)⟩,⟨Z901,(R Z5025 u120 120),Z901,Z901⟩,⟨(R u68 Z1851 68),(R (R (R Z5827 u109 109) u114 114) u127 127),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u57 Z2921 57),(R Z6657 u46 46),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R Z276 u78 78),(R (R Z4624 u109 109) u112 112),(R (R Z7440 u46 46) u92 92),(R Z276 u78 78)⟩,⟨Z1104,(R (R Z5177 u112 112) u127 127),Z1104,Z1104⟩,⟨Z2029,Z6072,Z2029,Z2029⟩,⟨Z3418,Z6794,Z3418,Z3418⟩⟩,⟨⟨(R Z464 u42 42),(R (R Z4766 u78 78) u126 126),Z7650,(R Z464 u42 42)⟩,⟨(R u121 (R u91 Z1265 91) 121),(R Z5361 u126 126),(R u121 (R u91 Z1265 91) 121),(R u121 (R u91 Z1265 91) 121)⟩,⟨(R Z2240 u123 123),Z6270,(R Z2240 u123 123),(R Z2240 u123 123)⟩,⟨Z3675,(R Z6956 u47 47),Z3675,Z3675⟩⟩,⟨⟨Z669,(R (R (R Z4885 u78 78) u112 112) u120 120),Z669,Z669⟩,⟨Z1531,(R (R Z5583 u120 120) u127 127),Z1531,Z1531⟩,⟨Z2679,Z6468,Z2679,Z2679⟩,⟨Z3882,(R Z7115 u47 47),Z3882,Z3882⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),(R Z4312 u127 127),(R Z7316 u46 46),(R u4 Z154 4)⟩,⟨(R u91 Z958 91),(R (R Z5046 u114 114) u127 127),(R u91 Z958 91),(R u91 Z958 91)⟩,⟨(R u117 Z1903 117),(R (R Z5853 u114 114) u120 120),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u57 Z3011 57),Z6716,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨Z322,(R (R Z4668 u112 112) u126 126),(R Z7479 u46 46),Z322⟩,⟨Z1124,Z5224,Z1124,Z1124⟩,⟨(R Z2078 u112 112),Z6129,(R Z2078 u112 112),(R Z2078 u112 112)⟩,⟨Z3488,(R (R Z6835 u46 46) u92 92),Z3488,Z3488⟩⟩,⟨⟨(R u91 Z535 91),(R Z4790 u78 78),(R (R Z7715 u47 47) u92 92),(R u91 Z535 91)⟩,⟨Z1320,(R (R Z5396 u109 109) u127 127),Z1320,Z1320⟩,⟨(R (R Z2319 u46 46) u47 47),Z6310,(R (R Z2319 u46 46) u47 47),(R (R Z2319 u46 46) u47 47)⟩,⟨Z3733,(R Z7004 u95 95),Z3733,Z3733⟩⟩,⟨⟨(R Z727 u47 47),Z4912,(R Z727 u47 47),(R Z727 u47 47)⟩,⟨(R u1 Z1663 1),(R Z5719 u114 114),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u117 Z2739 117),(R (R Z6518 u46 46) u92 92),(R u117 Z2739 117),(R u117 Z2739 117)⟩,⟨(R Z4014 u78 78),(R Z7154 u46 46),(R Z4014 u78 78),(R Z4014 u78 78)⟩⟩⟩,⟨⟨⟨(R u68 Z173 68),(R Z4408 u120 120),Z7356,(R u68 Z173 68)⟩,⟨(R u68 Z1006 68),(R Z5082 u114 114),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z1965,Z5972,Z1965,Z1965⟩,⟨(R Z3233 u64 64),Z6742,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u4 Z351 4),(R Z4704 u126 126),(R Z7527 u46 46),(R u4 Z351 4)⟩,⟨Z1155,(R Z5281 u120 120),Z1155,Z1155⟩,⟨(R u106 Z2166 106),Z6172,(R u106 Z2166 106),(R u106 Z2166 106)⟩,⟨Z3548,(R Z6879 u46 46),Z3548,Z3548⟩⟩,⟨⟨(R u68 Z581 68),(R (R Z4824 u78 78) u126 126),(R (R Z7763 u46 46) u47 47),(R u68 Z581 68)⟩,⟨(R (R (R Z1417 u27 27) u32 32) u60 60),(R Z5528 u120 120),(R (R (R Z1417 u27 27) u32 32) u60 60),(R (R (R Z1417 u27 27) u32 32) u60 60)⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6344,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3780,Z7053,Z3780,Z3780⟩⟩,⟨⟨Z758,(R Z4935 u126 126),Z758,Z758⟩,⟨Z1770,(R Z5746 u127 127),Z1770,Z1770⟩,⟨(R u53 Z2757 53),Z6550,(R u53 Z2757 53),(R u53 Z2757 53)⟩,⟨(R (R Z4047 u78 78) u127 127),(R Z7185 u47 47),(R (R Z4047 u78 78) u127 127),(R (R Z4047 u78 78) u127 127)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32118 ok32118)
