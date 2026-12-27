import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H2_R1
import Mathlib
namespace Q7.Orbit012347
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
def fstPort (b : Bool) : Nat := if b then 0 else 42
def sndPort (b : Bool) : Nat := if b then 48 else 44
def common (b : Bool) : List Nat := if b then [16,32] else [40,46]
def exclL (b : Bool) : List Nat := if b then [1,2,4,8] else [10,34,43,58]
def exclR (b : Bool) : List Nat := if b then [49,50,52,56] else [12,36,45,60]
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
    (degree : ∀ p ∈ [0,42,44,48], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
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
end Q7.Orbit012347
namespace Q7.Orbit012347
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

end Q7.Orbit012347
namespace Cert012347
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
end Cert012347
namespace Cert012347
open Q7.Orbit012347
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0,42,44,48]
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
  if b then [7,11,13,14,19,21,22,25,26,28,31,35,37,38,41,47,55,59,61,62]
  else [3,5,6,9,15,17,18,20,23,24,27,29,30,33,39,51,53,54,57,63]
def which (s t x : Nat) := if x = 16 ∨ x = 40 then s else t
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
end Cert012347
namespace Q7.Orbit012347
open Cert012347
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
end Q7.Orbit012347
namespace Q7.Orbit012347
open Cert012347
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
end Q7.Orbit012347
namespace Q7.Orbit012347
open Cert012347
variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 42 44 48 = [0,1,2,3,4,7] := by decide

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
end Q7.Orbit012347
namespace Q7.Orbit012347
open Cert012347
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
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0,42,44,48]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))
end Q7.Orbit012347
open Q7.Orbit012347 Cert012347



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
private def s30074 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3178857) (lf 57349) (lf 57349)) (node (lf 24741897609229) (lf 8265096202707324796972) (lf 24741897609229) (lf 24741897609229)) (node (lf 972888033719779464) (lf 122607895969840) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 16040960235) (lf 828755799856988180) (lf 16040960235) (lf 16040960235))) (node (node (lf 1138699) (lf 113262784528430) (lf 1138699) (lf 1138699)) (node (lf 4362477609) (lf 7379535399074901999670) (lf 4362477609) (lf 4362477609)) (node (lf 5436448841) (lf 7231862342004387381256) (lf 5436448841) (lf 5436448841)) (node (lf 132507192107241) (lf 9002857874867945439268) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 116558232961156) (lf 954876383787122766) (lf 116558232961156) (lf 116558232961156)) (node (lf 1531963) (lf 8855392020763685584954) (lf 1531963) (lf 1531963)) (node (lf 1007709) (lf 828752500785184780) (lf 1007709) (lf 1007709)) (node (lf 1121531563521933496) (lf 103365502009386) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 127004935774343) (lf 9371846801737359360040) (lf 127004935774343) (lf 127004935774343)) (node (lf 1581121) (lf 9372026966613175435342) (lf 1581121) (lf 1581121)) (node (lf 7047258149) (lf 134149814779916) (lf 7047258149) (lf 7047258149)) (node (lf 3227941) (lf 1062952878501363772) (lf 3227941) (lf 3227941)))) (node (node (node (lf 1597587) (lf 3375481) (lf 1597587) (lf 1597587)) (node (lf 97318390292621) (lf 1008906378532012078) (lf 97318390292621) (lf 97318390292621)) (node (lf 59928551710789) (lf 134154580066420) (lf 59928551710789) (lf 59928551710789)) (node (lf 62129722466349) (lf 1098979474081218580) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 5167489029) (lf 900822190994817082) (lf 5167489029) (lf 5167489029)) (node (lf 133603213631667) (lf 9150485880549023481910) (lf 133603213631667) (lf 133603213631667)) (node (lf 102762089264516544363790356) (lf 7010555456314998652936) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 16577880243) (lf 6567833615037838524454) (lf 16577880243) (lf 16577880243))) (node (node (lf 12550627467) (lf 1144037459110920227) (lf 12550627467) (lf 12550627467)) (node (lf 105015911211163) (lf 7822338327135587500096) (lf 105015911211163) (lf 105015911211163)) (node (lf 2056395) (lf 7010528436916257636364) (lf 2056395) (lf 2056395)) (node (lf 7852630077) (lf 846777896827060272) (lf 7852630077) (lf 7852630077))) (node (node (lf 57727112224777) (lf 864785690750468140) (lf 57727112224777) (lf 57727112224777)) (node (lf 869299194305118384) (lf 1004399483054063624) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 9003074085041038983332) (lf 6936741461720796839950) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3408183) (lf 15570763880) (lf 3408183) (lf 3408183)))) (node (node (node (lf 13221568645) (lf 3408255) (lf 13221568645) (lf 13221568645)) (node (lf 8707709974640019669132) (lf 954868679756480558) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 130305886822541) (lf 1099008065611399276) (lf 130305886822541) (lf 130305886822541)) (node (lf 1080994217999302828) (lf 828755800930730020) (lf 1080994217999302828) (lf 1080994217999302828))) (node (node (lf 113259295359110) (lf 1116999922454822970) (lf 113259295359110) (lf 113259295359110)) (node (lf 7852040213) (lf 9150593966940080570422) (lf 7852040213) (lf 7852040213)) (node (lf 1777875) (lf 8781496930589865377800) (lf 1777875) (lf 1777875)) (node (lf 134706416615636) (lf 104464745218086) (lf 134706416615636) (lf 134706416615636))) (node (node (lf 19193348110) (lf 8264916056523206393896) (lf 19193348110) (lf 19193348110)) (node (lf 532541) (lf 9372062987713613070400) (lf 532541) (lf 532541)) (node (lf 1810637) (lf 8781442889593360089100) (lf 1810637) (lf 1810637)) (node (lf 1148553160883421374) (lf 104465416306736) (lf 1148553160883421374) (lf 1148553160883421374))) (node (node (lf 128104447385737) (lf 9150404810258172526636) (lf 128104447385737) (lf 128104447385737)) (node (lf 8412670172896167502018) (lf 1044951121422778380) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 62129454227529) (lf 882806691564388366) (lf 62129454227529) (lf 62129454227529)) (node (lf 3293509) (lf 8781713131959281877052) (lf 3293509) (lf 3293509)))) (node (node (node (lf 11208351879) (lf 878304193461829676) (lf 11208351879) (lf 11208351879)) (node (lf 34637770711055) (lf 954876376337989678) (lf 34637770711055) (lf 34637770711055)) (node (lf 131405532717199) (lf 6051171642093026263048) (lf 131405532717199) (lf 131405532717199)) (node (lf 1144046262788374734) (lf 96768029491236) (lf 1144046262788374734) (lf 1144046262788374734))) (node (node (lf 1225023082331226124) (lf 927851487487967304) (lf 1225023082331226124) (lf 1225023082331226124)) (node (lf 7010591510958326464662) (lf 8265042167208377647162) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 5973385289) (lf 6936615359831718608908) (lf 5973385289) (lf 5973385289)) (node (lf 17114783927) (lf 828760199379959850) (lf 17114783927) (lf 17114783927))) (node (node (lf 3020234789) (lf 9371765736944066543656) (lf 3020234789) (lf 3020234789)) (node (lf 8523358271) (lf 9372062992111659581512) (lf 8523358271) (lf 8523358271)) (node (lf 1925349) (lf 8707709956493916209164) (lf 1925349) (lf 1925349)) (node (lf 3490065) (lf 134152230699056) (lf 3490065) (lf 3490065))) (node (node (lf 90068884532267570048622626) (lf 9371810775139363586092) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 57729796874309) (lf 950362886474530852) (lf 57729796874309) (lf 57729796874309)) (node (lf 132506789388457) (lf 1098956382189256718) (lf 132506789388457) (lf 132506789388457)) (node (lf 3359067) (lf 1071984262045827152) (lf 3359067) (lf 3359067))))) (node (node (node (node (lf 1106053) (lf 3342697) (lf 1106053) (lf 1106053)) (node (lf 59926403964941) (lf 8855446056262632734764) (lf 59926403964941) (lf 59926403964941)) (node (lf 1044953874296242312) (lf 116010288545840) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 16846282987) (lf 828759098391920660) (lf 16846282987) (lf 16846282987))) (node (node (lf 9597722763) (lf 131954482479150) (lf 9597722763) (lf 9597722763)) (node (lf 132503030833321) (lf 8264979114614571089974) (lf 132503030833321) (lf 132503030833321)) (node (lf 62128917192777) (lf 6272640657369000624136) (lf 62128917192777) (lf 62128917192777)) (node (lf 132507124990184) (lf 8560172045895129923620) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 18790645768) (lf 1117005965339246627) (lf 18790645768) (lf 18790645768)) (node (lf 34638576115755) (lf 9150593969139103825978) (lf 34638576115755) (lf 34638576115755)) (node (lf 1007643) (lf 8707601870102859120652) (lf 1007643) (lf 1007643)) (node (lf 1121530463204868280) (lf 8707746001783609655338) (lf 1121530463204868280) (lf 1121530463204868280))) (node (node (lf 1035920284480454790) (lf 8855364989270316662824) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 1441187619047702576) (lf 9371954912317672259668) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 7852564549) (lf 6936714440123032567822) (lf 7852564549) (lf 7852564549)) (node (lf 3211559) (lf 104465953325118) (lf 3211559) (lf 3211559)))) (node (node (node (lf 1409359877) (lf 3506553) (lf 1409359877) (lf 1409359877)) (node (lf 130303739125925) (lf 864793387331960878) (lf 130303739125925) (lf 130303739125925)) (node (lf 59928820162573) (lf 122608163618876) (lf 59928820162573) (lf 59928820162573)) (node (lf 132507057873101) (lf 103364025614356) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 13758472331) (lf 918836583665786938) (lf 13758472331) (lf 13758472331)) (node (lf 1089971177395601554) (lf 9150503894947532996662) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 134704738771093) (lf 8707655911099364409352) (lf 134704738771093) (lf 134704738771093)) (node (lf 958579) (lf 8781442903887011250214) (lf 958579) (lf 958579))) (node (node (lf 12684845205) (lf 1144046257687216240) (lf 12684845205) (lf 12684845205)) (node (lf 7010609527555859234970) (lf 9371864829330008408128) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1810525) (lf 8707628891700623392780) (lf 1810525) (lf 1810525)) (node (lf 1711434935858593852) (lf 1062950678941237296) (lf 1711434935858593852) (lf 1711434935858593852))) (node (node (lf 92919941079177) (lf 954857684640055340) (lf 92919941079177) (lf 92919941079177)) (node (lf 1663171) (lf 1062965519663857672) (lf 1663171) (lf 1663171)) (node (lf 16040927463) (lf 8781415869095107444750) (lf 16040927463) (lf 16040927463)) (node (lf 3506491) (lf 16376070260) (lf 3506491) (lf 3506491)))) (node (node (node (lf 11074183301) (lf 3539327) (lf 11074183301) (lf 11074183301)) (node (lf 26941189349391) (lf 918844280247222318) (lf 26941189349391) (lf 26941189349391)) (node (lf 1062962225558880396) (lf 16375513171) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 62129856700463) (lf 8560054952304818077732) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 1006739465) (lf 900825483422752832) (lf 1006739465) (lf 1006739465)) (node (lf 34638307680295) (lf 9372062982216054931510) (lf 34638307680295) (lf 34638307680295)) (node (lf 1777815) (lf 104462731952136) (lf 1777815) (lf 1777815)) (node (lf 8523817079) (lf 134151559610406) (lf 8523817079) (lf 8523817079))) (node (node (lf 157234323734542) (lf 819747494782418984) (lf 157234323734542) (lf 157234323734542)) (node (lf 12953559227) (lf 9371864833728054919240) (lf 12953559227) (lf 12953559227)) (node (lf 1843297) (lf 8707664920497642422284) (lf 1843297) (lf 1843297)) (node (lf 3252619) (lf 107763951239216) (lf 3252619) (lf 3252619))) (node (node (lf 128105521160329) (lf 7600896322462261133356) (lf 128105521160329) (lf 128105521160329)) (node (lf 8412670172895966150788) (lf 950356287928270862) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 66527500509225) (lf 1098979473678565390) (lf 66527500509225) (lf 66527500509225)) (node (lf 3457353) (lf 882809985938522174) (lf 3457353) (lf 3457353)))) (node (node (node (lf 7305658333200028598407) (lf 1008913530458210348) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 91277957880799342247591950) (lf 1144027563506122798) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 1071978770998050958) (lf 6567680476157833232392) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 62129856946281) (lf 9002812838871671652388) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 3422724115) (lf 1080973869248479299) (lf 3422724115) (lf 3422724115)) (node (lf 9076653869361651826838) (lf 7600977394952135344186) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 8120967257) (lf 78074720927756) (lf 8120967257) (lf 8120967257)) (node (lf 13872496543863466164312) (lf 846777896424407082) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 774711505958748292) (lf 8264979106917989695528) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 4228309039) (lf 9150539935839179931724) (lf 4228309039) (lf 4228309039)) (node (lf 1925351) (lf 104463000387596) (lf 1925351) (lf 1925351)) (node (lf 3424537) (lf 1071957878330212402) (lf 3424537) (lf 3424537))) (node (node (lf 129205167038635) (lf 8265042159511796252716) (lf 129205167038635) (lf 129205167038635)) (node (lf 99135754527527676485877828) (lf 1062972118612672548) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 136905372803241) (lf 8781713106670514438158) (lf 136905372803241) (lf 136905372803241)) (node (lf 3318163) (lf 15972810832) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 1597573) (lf 3342701) (lf 1597573) (lf 1597573)) (node (lf 33538393350157) (lf 9372026947921477763116) (lf 33538393350157) (lf 33538393350157)) (node (lf 15772262603) (lf 1062965522348212272) (lf 15772262603) (lf 15772262603)) (node (lf 15772246187) (lf 828760197903564820) (lf 15772246187) (lf 15772246187))) (node (node (lf 10403045515) (lf 139648916504622) (lf 10403045515) (lf 10403045515)) (node (lf 131953275011240) (lf 7379562420672666271798) (lf 131953275011240) (lf 131953275011240)) (node (lf 696403) (lf 6494019600652427411464) (lf 696403) (lf 696403)) (node (lf 132507124957360) (lf 8707908128071660404772) (lf 132507124957360) (lf 132507124957360))) (node (node (lf 1269787) (lf 1144027568137027662) (lf 1269787) (lf 1269787)) (node (lf 105016045559979) (lf 9372062984415078187066) (lf 105016045559979) (lf 105016045559979)) (node (lf 1810635) (lf 6936723446222775697420) (lf 1810635) (lf 1810635)) (node (lf 1007675) (lf 11409162282) (lf 1007675) (lf 1007675))) (node (node (lf 26940786663461) (lf 9371900844932887904296) (lf 26940786663461) (lf 26940786663461)) (node (lf 12953575613) (lf 9150666047623862812768) (lf 12953575613) (lf 12953575613)) (node (lf 15638241477) (lf 90169483231246) (lf 15638241477) (lf 15638241477)) (node (lf 3195179) (lf 13154844740) (lf 3195179) (lf 3195179)))) (node (node (node (lf 2483134469) (lf 3375485) (lf 2483134469) (lf 2483134469)) (node (lf 97318390243469) (lf 954865381221548078) (lf 97318390243469) (lf 97318390243469)) (node (lf 100344827885064449117683724) (lf 12617146428) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 132507057823917) (lf 130851816718356) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 13758734477) (lf 927843783054745658) (lf 13758734477) (lf 13758734477)) (node (lf 4094058517) (lf 8855364996966898057270) (lf 4094058517) (lf 4094058517)) (node (lf 9003002018649834406036) (lf 855785093397463048) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 958565) (lf 846777896155971622) (lf 958565) (lf 958565))) (node (node (lf 1548429) (lf 774711497971826728) (lf 1548429) (lf 1548429)) (node (lf 9224218816401005428890) (lf 9150512907644345892928) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 6241820749) (lf 6567833600744187363340) (lf 6241820749) (lf 6241820749)) (node (lf 1720444884832141374) (lf 7231970450385677025328) (lf 1720444884832141374) (lf 1720444884832141374))) (node (node (lf 128104984289447) (lf 1144008871808188460) (lf 128104984289447) (lf 128104984289447)) (node (lf 97926681115941660810297348) (lf 950356287794053132) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 16577847527) (lf 7010555459613533536270) (lf 16577847527) (lf 16577847527)) (node (lf 3440961) (lf 107764756545596) (lf 3440961) (lf 3440961)))) (node (node (node (lf 1006706695) (lf 107213658374184) (lf 1006706695) (lf 1006706695)) (node (lf 61026184060967) (lf 1117002666804314158) (lf 61026184060967) (lf 61026184060967)) (node (lf 1695823) (lf 828739306377019400) (lf 1695823) (lf 1695823)) (node (lf 132507192090831) (lf 6567833613938326896676) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 5435940873) (lf 954868685058244672) (lf 5435940873) (lf 5435940873)) (node (lf 101717107957927) (lf 7822284280641524072506) (lf 101717107957927) (lf 101717107957927)) (node (lf 1827015) (lf 127552476479496) (lf 1827015) (lf 1827015)) (node (lf 8523800631) (lf 7010555475006696325162) (lf 8523800631) (lf 8523800631))) (node (node (lf 319523) (lf 918826688060964904) (lf 319523) (lf 319523)) (node (lf 1564735) (lf 8265096218100487585864) (lf 1564735) (lf 1564735)) (node (lf 193520556769360) (lf 101164465651724) (lf 193520556769360) (lf 193520556769360)) (node (lf 3547567) (lf 11811815472) (lf 3547567) (lf 3547567))) (node (node (lf 8560118005452542083208) (lf 9150422824656682041388) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 15503794375) (lf 122605076611086) (lf 15503794375) (lf 15503794375)) (node (lf 136905372803303) (lf 103363622961166) (lf 136905372803303) (lf 136905372803303)) (node (lf 3457359) (lf 12751339582) (lf 3457359) (lf 3457359)))) (node (node (node (lf 598025) (lf 100066497314862) (lf 598025) (lf 598025)) (node (lf 3288719405) (lf 1144030862041055278) (lf 3288719405) (lf 3288719405)) (node (lf 62127843434573) (lf 8559928836122088685576) (lf 62127843434573) (lf 62127843434573)) (node (lf 62129856913457) (lf 101166076264484) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 12013756563) (lf 1144024264971190307) (lf 12013756563) (lf 12013756563)) (node (lf 136901614297257) (lf 9150503897146556252218) (lf 136901614297257) (lf 136901614297257)) (node (lf 991321) (lf 828743704692031500) (lf 991321) (lf 991321)) (node (lf 1693419988264484952) (lf 1098979475557613610) (lf 1693419988264484952) (lf 1693419988264484952))) (node (node (lf 1026915284114751620) (lf 7379562412976084877352) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 106115691405495) (lf 9371954907919625748556) (lf 106115691405495) (lf 106115691405495)) (node (lf 1925315) (lf 1062926485121794060) (lf 1925315) (lf 1925315)) (node (lf 3359007) (lf 9002857882564526833714) (lf 3359007) (lf 3359007))) (node (node (lf 8633913990596238000266) (lf 7822338316140471222316) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 128106595147973) (lf 950362886608748582) (lf 128106595147973) (lf 128106595147973)) (node (lf 9150666052579048063144) (lf 6493992585651732906004) (lf 9150666052579048063144) (lf 9150666052579048063144)) (node (lf 3473761) (lf 130857453863016) (lf 3473761) (lf 3473761))))) (node (node (node (node (lf 1597575) (lf 3375473) (lf 1597575) (lf 1597575)) (node (lf 59927477723173) (lf 900819985864507438) (lf 59927477723173) (lf 59927477723173)) (node (lf 8634004080183119200394) (lf 1062965522482430002) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 7315742797) (lf 846777894948012052) (lf 7315742797) (lf 7315742797))) (node (node (lf 13624500363) (lf 1008913531129298998) (lf 13624500363) (lf 13624500363)) (node (lf 3959873587) (lf 9371810780636921724982) (lf 3959873587) (lf 3959873587)) (node (lf 1728659) (lf 8560054936911655288840) (lf 1728659) (lf 1728659)) (node (lf 16577896691) (lf 130852890460196) (lf 16577896691) (lf 16577896691))) (node (node (lf 1269907) (lf 1144030866671910996) (lf 1269907) (lf 1269907)) (node (lf 103916399648923) (lf 8855337980866691924032) (lf 103916399648923) (lf 103916399648923)) (node (lf 1826971) (lf 6494019602851450667020) (lf 1826971) (lf 1826971)) (node (lf 17114816699) (lf 134151828045866) (lf 17114816699) (lf 17114816699))) (node (node (lf 57727649128487) (lf 9372026945722454507560) (lf 57727649128487) (lf 57727649128487)) (node (lf 106115557171377) (lf 950336496316022792) (lf 106115557171377) (lf 106115557171377)) (node (lf 15906676901) (lf 8560036925811680657422) (lf 15906676901) (lf 15906676901)) (node (lf 3457327) (lf 134152767570000) (lf 3457327) (lf 3457327)))) (node (node (node (lf 4630814725) (lf 3506557) (lf 4630814725) (lf 4630814725)) (node (lf 130303739076749) (lf 1144016568389681198) (lf 130303739076749) (lf 130303739076749)) (node (lf 112713566560397) (lf 1062965523690389572) (lf 112713566560397) (lf 112713566560397)) (node (lf 1080994218402152620) (lf 828753601907441700) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 647183) (lf 1008913531397734458) (lf 647183) (lf 647183)) (node (lf 7852154901) (lf 8855392018564662329398) (lf 7852154901) (lf 7852154901)) (node (lf 680007) (lf 1098979473275912200) (lf 680007) (lf 680007)) (node (lf 1117027414004498644) (lf 846767994779959334) (lf 1117027414004498644) (lf 1117027414004498644))) (node (node (lf 14832607381) (lf 7379472340983537303592) (lf 14832607381) (lf 14832607381)) (node (lf 4362575931) (lf 8855446067257749012544) (lf 4362575931) (lf 4362575931)) (node (lf 15101305037) (lf 7231916387398939181068) (lf 15101305037) (lf 15101305037)) (node (lf 140204310388927) (lf 8781496952580097933360) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 97318121808009) (lf 7600878308063751618604) (lf 97318121808009) (lf 97318121808009)) (node (lf 112713432342661) (lf 122607895674892) (lf 112713432342661) (lf 112713432342661)) (node (lf 15503777959) (lf 8707655914397899292686) (lf 15503777959) (lf 15503777959)) (node (lf 3547567) (lf 12617121852) (lf 3547567) (lf 3547567)))) (node (node (node (lf 10134560903) (lf 1008913530189774888) (lf 10134560903) (lf 10134560903)) (node (lf 25841409253391) (lf 1008918473160097838) (lf 25841409253391) (lf 25841409253391)) (node (lf 12322920481182758551566) (lf 8559919828922833928200) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 140203773485263) (lf 792723699739787300) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 5436219405) (lf 1116998271643877440) (lf 5436219405) (lf 5436219405)) (node (lf 101717107859607) (lf 9371810782835944980538) (lf 101717107859607) (lf 101717107859607)) (node (lf 2023575) (lf 134149546344456) (lf 2023575) (lf 2023575)) (node (lf 16712130743) (lf 8707655929791062081578) (lf 16712130743) (lf 16712130743))) (node (node (lf 1368227) (lf 1116985074618056744) (lf 1368227) (lf 1368227)) (node (lf 4362592311) (lf 9150593976835685220424) (lf 4362592311) (lf 4362592311)) (node (lf 876645) (lf 12349177868) (lf 876645) (lf 876645)) (node (lf 3326221) (lf 8781713125362212110384) (lf 3326221) (lf 3326221))) (node (node (lf 32438747504683) (lf 7600923344060025405484) (lf 32438747504683) (lf 32438747504683)) (node (lf 15503777927) (lf 950356289404665892) (lf 15503777927) (lf 15503777927)) (node (lf 136904835915945) (lf 882783597659455502) (lf 136904835915945) (lf 136904835915945)) (node (lf 3424597) (lf 134153170223166) (lf 3424597) (lf 3424597)))) (node (node (node (lf 109960357789828) (lf 109955994992675) (lf 109960357789828) (lf 109960357789828)) (node (lf 7583703087) (lf 1117024657037197358) (lf 7583703087) (lf 7583703087)) (node (lf 62128917192783) (lf 78074452492296) (lf 62128917192783) (lf 62128917192783)) (node (lf 62129722499121) (lf 12349374500) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 5704425477) (lf 1008918479804039244) (lf 5704425477) (lf 5704425477)) (node (lf 136352328261814) (lf 8855364999165921312826) (lf 136352328261814) (lf 136352328261814)) (node (lf 15101272265) (lf 6125057699778824273932) (lf 15101272265) (lf 15101272265)) (node (lf 136905641238713) (lf 8560136020396645777450) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 88859811084653856798556166) (lf 7822320299542938452008) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 105565935583414) (lf 9150539936938691559502) (lf 105565935583414) (lf 105565935583414)) (node (lf 8929278100447367282850) (lf 127552744914956) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3490079) (lf 129754318340146) (lf 3490079) (lf 3490079))) (node (node (lf 33538393350187) (lf 9371864818334892130348) (lf 33538393350187) (lf 33538393350187)) (node (lf 119310502109321) (lf 1004406082405629994) (lf 119310502109321) (lf 119310502109321)) (node (lf 9150666052578913616040) (lf 8707601874500905631764) (lf 9150666052578913616040) (lf 9150666052578913616040)) (lf 3162467))))) (node (node (node (node (node (lf 90117) (lf 3211625) (lf 90117) (lf 90117)) (node (lf 59926403964965) (lf 8855392013067104190508) (lf 59926403964965) (lf 59926403964965)) (node (lf 1044945627757707400) (lf 950362887279837232) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 16846266603) (lf 6936741465019331723284) (lf 16846266603) (lf 16846266603))) (node (node (lf 1006739467) (lf 123156241842222) (lf 1006739467) (lf 1006739467)) (node (lf 7583703081) (lf 7527109351664846848054) (lf 7583703081) (lf 7583703081)) (node (lf 62128917192781) (lf 8560027915313891016712) (lf 62128917192781) (lf 62128917192781)) (node (lf 132507192107185) (lf 103365099356196) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 12282159251) (lf 1008919579315667022) (lf 12282159251) (lf 12282159251)) (node (lf 34638710399027) (lf 9150539925943575281722) (lf 34638710399027) (lf 34638710399027)) (node (lf 761883) (lf 6936714439023520940044) (lf 761883) (lf 761883)) (node (lf 1121531563521802424) (lf 104465013653546) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 127005875298439) (lf 8265060171711282511912) (lf 127005875298439) (lf 127005875298439)) (node (lf 1441187619047702576) (lf 9372062995410194464846) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 7852630117) (lf 828743704826249230) (lf 7852630117) (lf 7852630117)) (node (lf 3309861) (lf 1071960077756121148) (lf 3309861) (lf 3309861)))) (node (node (node (lf 7158066364012550996100) (lf 3408249) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 130304007577771) (lf 1080963973643681838) (lf 130304007577771) (lf 130304007577771)) (node (lf 42336231399437) (lf 134155385372788) (lf 42336231399437) (lf 42336231399437)) (node (lf 7315693645) (lf 12349243412) (lf 7315693645) (lf 7315693645))) (node (node (lf 5167751181) (lf 900827140340645946) (lf 5167751181) (lf 5167751181)) (node (lf 133602945163411) (lf 9371846809433940754486) (lf 133602945163411) (lf 133602945163411)) (node (lf 102762974726248130400632852) (lf 7231916385199915925512) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 16846315699) (lf 828759099599880230) (lf 16846315699) (lf 16846315699))) (node (node (lf 1269909) (lf 1144037461594194016) (lf 1269909) (lf 1269909)) (node (lf 138001528610987) (lf 8265060184905422045248) (lf 138001528610987) (lf 138001528610987)) (node (lf 1663131) (lf 7231889365801174908940) (lf 1663131) (lf 1663131)) (node (lf 1711434936395595868) (lf 855785096081817648) (lf 1711434936395595868) (lf 1711434936395595868))) (node (node (lf 57727649128457) (lf 900814488306303020) (lf 57727649128457) (lf 57727649128457)) (node (lf 565315) (lf 950362884595482632) (lf 565315) (lf 565315)) (node (lf 7449944167) (lf 765690007347609614) (lf 7449944167) (lf 7449944167)) (node (lf 3424567) (lf 1071986466035187820) (lf 3424567) (lf 3424567)))) (node (node (node (lf 10000375941) (lf 3441023) (lf 10000375941) (lf 10000375941)) (node (lf 8707709976289488437388) (lf 1008911876090232878) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 130306960629901) (lf 15839420524) (lf 130306960629901) (lf 130306960629901)) (node (lf 1957999) (lf 6936741473815424745508) (lf 1957999) (lf 1957999))) (node (node (lf 113259295359110) (lf 1144016570873266234) (lf 113259295359110) (lf 113259295359110)) (node (lf 1387172460931465236) (lf 9371954895824997842998) (lf 1387172460931465236) (lf 1387172460931465236)) (node (lf 1827033) (lf 103363220307976) (lf 1827033) (lf 1827033)) (node (lf 136355885383892) (lf 11140726822) (lf 136355885383892) (lf 136355885383892))) (node (node (lf 19193643034) (lf 8855211866882985787432) (lf 19193643034) (lf 19193643034)) (node (lf 4362575917) (lf 8265060189303468556360) (lf 4362575917) (lf 4362575917)) (node (lf 1843423) (lf 9002803818478277361676) (lf 1843423) (lf 1843423)) (node (lf 9408965512754617893054) (lf 882802289357127728) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 101716705222793) (lf 9371765739143089799212) (lf 101716705222793) (lf 101716705222793)) (node (lf 7822338331541218279556) (lf 1098994316951322636) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 66528037642313) (lf 101164599869454) (lf 66528037642313) (lf 66528037642313)) (node (lf 3342661) (lf 129754989428796) (lf 3342661) (lf 3342661)))) (node (node (node (lf 13355835527) (lf 954857689941966892) (lf 13355835527) (lf 13355835527)) (node (lf 61027123585063) (lf 1008919572671741998) (lf 61027123585063) (lf 61027123585063)) (node (lf 131405532684431) (lf 6124958618387998687240) (lf 131405532684431) (lf 131405532684431)) (node (lf 1144046262788341966) (lf 828760198977306660) (lf 1144046262788341966) (lf 1144046262788341966))) (node (node (lf 1225023082331226120) (lf 1008916280780783688) (lf 1225023082331226120) (lf 1225023082331226120)) (node (lf 9076653869361651925158) (lf 8855337977568157040698) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 8120901717) (lf 639588118269378572) (lf 8120901717) (lf 8120901717)) (node (lf 16577781943) (lf 7010564482205951082538) (lf 16577781943) (lf 16577781943))) (node (node (lf 88255274378863047984037892) (lf 7379535391378320605224) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 4228341815) (lf 8265069198701746569292) (lf 4228341815) (lf 4228341815)) (node (lf 1990885) (lf 8781496932788888633356) (lf 1990885) (lf 1990885)) (node (lf 3522833) (lf 846777896961278002) (lf 3522833) (lf 3522833))) (node (node (lf 90068884478223274941366282) (lf 7527172396562072010796) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 44535120437257) (lf 1004406082002976804) (lf 44535120437257) (lf 44535120437257)) (node (lf 136904835899561) (lf 9530114062) (lf 136904835899561) (lf 136904835899561)) (node (lf 3391835) (lf 15570108496) (lf 3391835) (lf 3391835))))) (node (node (node (node (lf 1138821) (lf 3178861) (lf 1138821) (lf 1138821)) (node (lf 33538393350181) (lf 9150593961442522431532) (lf 33538393350181) (lf 33538393350181)) (node (lf 1663051) (lf 122607358312496) (lf 1663051) (lf 1663051)) (node (lf 16040943819) (lf 6936768486617095995412) (lf 16040943819) (lf 16040943819))) (node (node (lf 10403029131) (lf 136347495284771) (lf 10403029131) (lf 10403029131)) (node (lf 132504104607917) (lf 8855274924974350483510) (lf 132504104607917) (lf 132504104607917)) (node (lf 6510223433) (lf 828753600028393480) (lf 6510223433) (lf 6510223433)) (node (lf 1085498367919587504) (lf 1044925280483409956) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 153937533632520) (lf 1117005968225271886) (lf 153937533632520) (lf 153937533632520)) (node (lf 94905178124558541550665754) (lf 9371954898024021098554) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 12765696388744587329562) (lf 9002749775282748817420) (lf 12765696388744587329562) (lf 12765696388744587329562)) (node (lf 2056315) (lf 107763548586026) (lf 2056315) (lf 2056315))) (node (node (lf 8486322021408760414342) (lf 9150512894450206359592) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 175926223028272) (lf 9150666041026793046100) (lf 175926223028272) (lf 175926223028272)) (node (lf 6778560549) (lf 8560027918612425900046) (lf 6778560549) (lf 6778560549)) (node (lf 3227943) (lf 1062953978012991550) (lf 3227943) (lf 3227943)))) (node (node (node (lf 2483101701) (lf 3539321) (lf 2483101701) (lf 2483101701)) (node (lf 130304812884139) (lf 900822184887795758) (lf 130304812884139) (lf 130304812884139)) (node (lf 59928551661581) (lf 1062965523153518652) (lf 59928551661581) (lf 59928551661581)) (node (lf 132507057873069) (lf 9932767252) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 112711552835723) (lf 918841538850160698) (lf 112711552835723) (lf 112711552835723)) (node (lf 1089973376418857106) (lf 9371864823832450269238) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 134704470204565) (lf 8781442887394336833544) (lf 134704470204565) (lf 134704470204565)) (node (lf 8121131093) (lf 9002803832771928522790) (lf 8121131093) (lf 8121131093))) (node (node (lf 1220749) (lf 1144046259834699888) (lf 1220749) (lf 1220749)) (node (lf 9224227824150620029098) (lf 7822347334334842257472) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 6510321749) (lf 8781415867995595816972) (lf 6510321749) (lf 6510321749)) (node (lf 1711431637323710524) (lf 1071957878195994672) (lf 1711431637323710524) (lf 1711431637323710524))) (node (node (lf 128104447402149) (lf 1008900880973807660) (lf 128104447402149) (lf 128104447402149)) (node (lf 1613893) (lf 950340894631034892) (lf 1613893) (lf 1613893)) (node (lf 16577798375) (lf 93468018163726) (lf 16577798375) (lf 16577798375)) (node (lf 3350935) (lf 7231979464182001549372) (lf 3350935) (lf 3350935)))) (node (node (node (lf 13221666949) (lf 774711505823563816) (lf 13221666949) (lf 13221666949)) (node (lf 61026184060971) (lf 927851479636181038) (lf 61026184060971) (lf 61026184060971)) (node (lf 1062970472097464460) (lf 5239505895649074839560) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 69826438094895) (lf 8707628904894762926116) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 3288457229) (lf 900827140743299136) (lf 3288457229) (lf 3288457229)) (node (lf 1396180759832092722) (lf 7379562422871689527354) (lf 1396180759832092722) (lf 1396180759832092722)) (node (lf 1728711) (lf 8707745983091911983112) (lf 1728711) (lf 1728711)) (node (lf 8121147495) (lf 6567833617236861780010) (lf 8121147495) (lf 8121147495))) (node (node (lf 1843393) (lf 837761893560336424) (lf 1843393) (lf 1843393)) (node (lf 12685107373) (lf 8855365006862502707272) (lf 12685107373) (lf 12685107373)) (node (lf 1585320401323098192) (lf 97865930522636) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 3293443) (lf 1044931877553176624) (lf 3293443) (lf 3293443))) (node (node (lf 6789194545579406164104) (lf 7822257251347178405932) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 1630279) (lf 1004399483456716814) (lf 1630279) (lf 1630279)) (node (lf 108807751488355205487820840) (lf 12349194254) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 3391821) (lf 8560172060188781084734) (lf 3391821) (lf 3391821)))) (node (node (node (lf 1122313) (lf 1080958476085461027) (lf 1122313) (lf 1122313)) (node (lf 91277957943850287122169870) (lf 1008922871206674478) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 1071978770998018190) (lf 828740405888663560) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 62129856946257) (lf 97867541135396) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 10134659219) (lf 1117002666804314147) (lf 10134659219) (lf 10134659219)) (node (lf 9076653868811560468630) (lf 7822338323837052616762) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 794713) (lf 6051198665889813790732) (lf 794713) (lf 794713)) (node (lf 1693419988264583272) (lf 855785095679164458) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 1026915284316102818) (lf 8855274917277769089064) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 69823216672815) (lf 9371900864724097204300) (lf 69823216672815) (lf 69823216672815)) (node (lf 1990887) (lf 882782498147827724) (lf 1990887) (lf 1990887)) (node (lf 3473689) (lf 1098979476094484530) (lf 3473689) (lf 3473689))) (node (node (lf 837764100167843978) (lf 8855337969871575646252) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 99135164195684672269221896) (lf 14161313828) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 132506789159081) (lf 129751902421006) (lf 132506789159081) (lf 132506789159081)) (node (lf 3375457) (lf 16375513168) (lf 3375457) (lf 3375457))))) (node (node (node (node (lf 1138823) (lf 3162479) (lf 1138823) (lf 1138823)) (node (lf 59927477755949) (lf 9372062976718496792620) (lf 59927477755949) (lf 59927477755949)) (node (lf 13758980235) (lf 1062972119417978928) (lf 13758980235) (lf 13758980235)) (node (lf 9224444023324234301610) (lf 6936777493816350752788) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 11476787339) (lf 864791194952532022) (lf 11476787339) (lf 11476787339)) (node (lf 131954281685164) (lf 7600923349557583544374) (lf 131954281685164) (lf 131954281685164)) (node (lf 1745107) (lf 6936741458422261956616) (lf 1745107) (lf 1745107)) (node (lf 132506990739632) (lf 127554355527716) (lf 132506990739632) (lf 132506990739632))) (node (node (lf 221203) (lf 1008922877850550356) (lf 221203) (lf 221203)) (node (lf 105016045559963) (lf 7527172407557188288576) (lf 105016045559963) (lf 105016045559963)) (node (lf 2056413) (lf 747674509326467084) (lf 2056413) (lf 2056413)) (node (lf 8523833403) (lf 8707908131370195288106) (lf 8523833403) (lf 8523833403))) (node (node (lf 22542605918217) (lf 8855446054063609479208) (lf 22542605918217) (lf 22542605918217)) (node (lf 106115691389105) (lf 9372026976508780085344) (lf 106115691389105) (lf 106115691389105)) (node (lf 15638241445) (lf 6494001589552452780046) (lf 15638241445) (lf 15638241445)) (node (lf 3244331) (lf 127555697705040) (lf 3244331) (lf 3244331)))) (node (node (node (lf 4630618117) (lf 3391869) (lf 4630618117) (lf 4630618117)) (node (lf 130304007577765) (lf 1008908577555300398) (lf 130304007577765) (lf 130304007577765)) (node (lf 100344827939109294114947084) (lf 14161510460) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 132507057627309) (lf 134150351650836) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 918828891447050372) (lf 927848738104918074) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 7852236851) (lf 9150512902146787754038) (lf 7852236851) (lf 7852236851)) (node (lf 9003002017000365523092) (lf 1044936277747367944) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 958549) (lf 101166210482214) (lf 958549) (lf 958549))) (node (node (lf 1810573) (lf 6715389554328785485864) (lf 1810573) (lf 1810573)) (node (lf 9224227823600260169882) (lf 8855392024062220468288) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 761941) (lf 828759097855049740) (lf 761941) (lf 761941)) (node (lf 1720444884832075838) (lf 846773492338098224) (lf 1720444884832075838) (lf 1720444884832075838))) (node (node (lf 128105521160359) (lf 6863008545114027376684) (lf 128105521160359) (lf 128105521160359)) (node (lf 97926681115943859833552900) (lf 1004399483322499084) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 16040911047) (lf 7231916388498450808846) (lf 16040911047) (lf 16040911047)) (node (lf 3473729) (lf 1044938474622943292) (lf 3473729) (lf 3473729)))) (node (node (node (lf 2617319431) (lf 819747502097350696) (lf 2617319431) (lf 2617319431)) (node (lf 34637904994319) (lf 1144024264971190318) (lf 34637904994319) (lf 34637904994319)) (node (lf 61028331806735) (lf 6936606350433440595976) (lf 61028331806735) (lf 61028331806735)) (node (lf 140203907735783) (lf 828759099465662500) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 5436219407) (lf 954870336271843392) (lf 5436219407) (lf 5436219407)) (node (lf 101717107957911) (lf 8265006138411358617658) (lf 101717107957911) (lf 101717107957911)) (node (lf 2023647) (lf 8781713103371979554824) (lf 2023647) (lf 2023647)) (node (lf 16712130803) (lf 7231916403891613597738) (lf 16712130803) (lf 16712130803))) (node (node (lf 352291) (lf 927833887449923624) (lf 352291) (lf 352291)) (node (lf 35738356244527) (lf 8855392028460266979400) (lf 35738356244527) (lf 35738356244527)) (node (lf 15101305049) (lf 1062950676525318156) (lf 15101305049) (lf 15101305049)) (node (lf 3178765) (lf 8707908134668730171440) (lf 3178765) (lf 3178765))) (node (node (lf 8560118009301034123400) (lf 9371783753541599313964) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 13490512007) (lf 1062965520469164052) (lf 13490512007) (lf 13490512007)) (node (lf 132506789404873) (lf 8781505941087655018510) (lf 132506789404873) (lf 132506789404873)) (node (lf 3539279) (lf 127556100358206) (lf 3539279) (lf 3539279)))) (node (node (node (lf 4899282953) (lf 102265520603182) (lf 4899282953) (lf 4899282953)) (node (lf 3288719401) (lf 1080987063388209198) (lf 3288719401) (lf 3288719401)) (node (lf 5436465229) (lf 8707502788712033533960) (lf 5436465229) (lf 5436465229)) (node (lf 62129856716849) (lf 1062950678135930916) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 7748434236364146507923) (lf 1144024267454660680) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 136902151184553) (lf 9371864826031473524794) (lf 136902151184553) (lf 136902151184553)) (node (lf 15101272277) (lf 6936642381429482881036) (lf 15101272277) (lf 15101272277)) (node (lf 1693419988130267224) (lf 12349423658) (lf 1693419988130267224) (lf 1693419988130267224))) (node (node (lf 1368103) (lf 7527136365566029725736) (lf 1368103) (lf 1368103)) (node (lf 140200686117051) (lf 9372026965513663807564) (lf 140200686117051) (lf 140200686117051)) (node (lf 1925283) (lf 1071933684510752780) (lf 1925283) (lf 1925283)) (node (lf 3408159) (lf 103366038880306) (lf 3408159) (lf 3408159))) (node (node (lf 1053944578863022218) (lf 8265060173910305767468) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 110514274869385) (lf 1062965521677123622) (lf 110514274869385) (lf 110514274869385)) (node (lf 8855486620552901755048) (lf 6567779561946705330196) (lf 8855486620552901755048) (lf 8855486620552901755048)) (node (lf 3490145) (lf 134155988795496) (lf 3490145) (lf 3490145))))) (node (node (node (node (lf 1204363) (lf 3457393) (lf 1204363) (lf 1204363)) (node (lf 59926403915789) (lf 918834384642424878) (lf 59926403915789) (lf 59926403915789)) (node (lf 1679437) (lf 116011094704188) (lf 1679437) (lf 1679437)) (node (lf 7584194661) (lf 855785094202769428) (lf 7584194661) (lf 7584194661))) (node (node (lf 7453250302387237781643) (lf 1116992774085738550) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 7717969971) (lf 7600959378354602573878) (lf 7717969971) (lf 7717969971)) (node (lf 1744981) (lf 93467615510536) (lf 1744981) (lf 1744981)) (node (lf 16846332147) (lf 134151425392676) (lf 16846332147) (lf 16846332147))) (node (node (lf 1269899) (lf 1080987068958376032) (lf 1269899) (lf 1269899)) (node (lf 105015911276715) (lf 9150485886046581620800) (lf 105015911276715) (lf 105015911276715)) (node (lf 1728715) (lf 6567806579146423091212) (lf 1728715) (lf 1728715)) (node (lf 16846315707) (lf 828760199782613040) (lf 16846315707) (lf 16846315707))) (node (node (lf 57727112241161) (lf 9372062974519473537064) (lf 57727112241161) (lf 57727112241161)) (node (lf 12953559225) (lf 1004379691844468744) (lf 12953559225) (lf 12953559225)) (node (lf 16443547845) (lf 8707610878401625505806) (lf 16443547845) (lf 16443547845)) (node (lf 3326259) (lf 1507408) (lf 3326259) (lf 3326259)))) (node (node (node (lf 9463472261) (lf 3539325) (lf 9463472261) (lf 9463472261)) (node (lf 6936768500368374268044) (lf 900825483422728238) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 130305886871693) (lf 1826896) (lf 130305886871693) (lf 130305886871693)) (node (lf 8855504637150434525356) (lf 91270471270436) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 5301985295) (lf 1080966176089964602) (lf 5301985295) (lf 5301985295)) (node (lf 4093943829) (lf 9150539923744552026166) (lf 4093943829) (lf 4093943829)) (node (lf 974931) (lf 12349145096) (lf 974931) (lf 974931)) (node (lf 136355885498596) (lf 8707709970787567370278) (lf 136355885498596) (lf 136355885498596))) (node (node (lf 14832607373) (lf 7527046293573482151976) (lf 14832607373) (lf 14832607373)) (node (lf 4094124077) (lf 9371954901322555981888) (lf 4094124077) (lf 4094124077)) (node (lf 1843421) (lf 792710505600253964) (lf 1843421) (lf 1843421)) (node (lf 1148555360443678942) (lf 9002857881465015205936) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 128104984289445) (lf 7822239236948668891180) (lf 128104984289445) (lf 128104984289445)) (node (lf 125908377215173) (lf 950363984375562252) (lf 125908377215173) (lf 125908377215173)) (node (lf 9076870068535266164902) (lf 8781442890692871716878) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3178821) (lf 8707908141265799938108) (lf 3178821) (lf 3178821)))) (node (node (node (lf 11208302727) (lf 94568939110444) (lf 11208302727) (lf 11208302727)) (node (lf 61026049810471) (lf 1080976068271767598) (lf 61026049810471) (lf 61026049810471)) (node (lf 12322920481182758518798) (lf 8707493781512778776584) (lf 12322920481182758518798) (lf 12322920481182758518798)) (node (lf 140203773452495) (lf 8560081973902582349860) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 5436219401) (lf 1116999922857476160) (lf 5436219401) (lf 5436219401)) (node (lf 135802102669479) (lf 7527172404258653405242) (lf 135802102669479) (lf 135802102669479)) (node (lf 9076798002143725928598) (lf 6272532573176966791180) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 17114783987) (lf 8781442906086034505770) (lf 17114783987) (lf 17114783987))) (node (node (lf 1400995) (lf 1144006672784932904) (lf 1400995) (lf 1400995)) (node (lf 69823350956087) (lf 9371954905720602493000) (lf 69823350956087) (lf 69823350956087)) (node (lf 876647) (lf 7231970430594467725324) (lf 876647) (lf 876647)) (node (lf 3375377) (lf 9003074054247129382960) (lf 3375377) (lf 3375377))) (node (node (lf 25841543503883) (lf 7822284272944942678060) (lf 25841543503883) (lf 25841543503883)) (node (lf 8486430125394151096454) (lf 1004399484933111844) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 128108608430249) (lf 1044913185855504398) (lf 128108608430249) (lf 128108608430249)) (node (lf 3490133) (lf 13153992772) (lf 3490133) (lf 3490133)))) (node (node (node (lf 900812293645844612) (lf 109955995164718) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 4362477613) (lf 1144046255204073518) (lf 4362477613) (lf 4362477613)) (node (lf 6510223439) (lf 6272631650169745866760) (lf 6510223439) (lf 6510223439)) (node (lf 62129454063665) (lf 846766895268331556) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 696341) (lf 1117004865827602467) (lf 696341) (lf 696341)) (node (lf 136351858475176) (lf 9150512904345811009594) (lf 136351858475176) (lf 136351858475176)) (node (lf 16711950553) (lf 6272631652368769122316) (lf 16711950553) (lf 16711950553)) (node (lf 136905641107641) (lf 8707709972986590625834) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 88859811120682653817520134) (lf 8265042157312772997160) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 139650863194298) (lf 9371900865823608832078) (lf 139650863194298) (lf 139650863194298)) (node (lf 7315726437) (lf 9003074034455920082956) (lf 7315726437) (lf 7315726437)) (node (lf 3522847) (lf 134152364916786) (lf 3522847) (lf 3522847))) (node (node (lf 26941055131661) (lf 7822347323339725979692) (lf 26941055131661) (lf 26941055131661)) (node (lf 128106595131529) (lf 14161362986) (lf 128106595131529) (lf 128106595131529)) (node (lf 7449976939) (lf 9002749779680795328532) (lf 7449976939) (lf 7449976939)) (lf 3195235))))) (node (node (node (node (node (lf 90119) (lf 3228009) (lf 90119) (lf 90119)) (node (lf 33538124898317) (lf 9150539918246993887276) (lf 33538124898317) (lf 33538124898317)) (node (lf 8560262138234951729288) (lf 1004406082808283184) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 15906726091) (lf 8707628896098669903892) (lf 15906726091) (lf 15906726091))) (node (node (lf 2885787659) (lf 123158389325870) (lf 2885787659) (lf 2885787659)) (node (lf 7583834161) (lf 7600896327959819272246) (lf 7583834161) (lf 7583834161)) (node (lf 6510223437) (lf 8707601867903835865096) (lf 6510223437) (lf 6510223437)) (node (lf 132507192074417) (lf 104464611000356) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 12282159239) (lf 1080977167783411747) (lf 12282159239) (lf 12282159239)) (node (lf 34638710399019) (lf 9371900854828492554298) (lf 34638710399019) (lf 34638710399019)) (node (lf 1007691) (lf 7010501415318493364236) (lf 1007691) (lf 1007691)) (node (lf 9187586568371679461560) (lf 882798990822244394) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 819747502366670982) (lf 8855355982071061905448) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 1441187619047702576) (lf 8855446078252865290324) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 7315693637) (lf 6272631653468280750094) (lf 7315693637) (lf 7315693637)) (node (lf 3326245) (lf 1098981675520393276) (lf 3326245) (lf 3326245)))) (node (node (node (lf 1089541) (lf 3424633) (lf 1089541) (lf 1089541)) (node (lf 103915460059301) (lf 1116992771199516718) (lf 103915460059301) (lf 103915460059301)) (node (lf 59928820162629) (lf 1728696) (lf 59928820162629) (lf 59928820162629)) (node (lf 7315497005) (lf 7010609506107596963860) (lf 7315497005) (lf 7315497005))) (node (node (lf 9887797121270128132100) (lf 918836583665713187) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 837769598262853778) (lf 8265060179407863906358) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 134704738771141) (lf 792708306576998408) (lf 134704738771141) (lf 134704738771141)) (node (lf 9224480056519836713138) (lf 7010555472807673069606) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 1269901) (lf 1144037459110920259) (lf 1269901) (lf 1269901)) (node (lf 102816351084699) (lf 8855355995265201438784) (lf 102816351084699) (lf 102816351084699)) (node (lf 2056347) (lf 765688907835981836) (lf 2056347) (lf 2056347)) (node (lf 1711434936395595836) (lf 101166881570864) (lf 1711434936395595836) (lf 1711434936395595836))) (node (node (lf 97318121824421) (lf 918828887084220460) (lf 97318121824421) (lf 97318121824421)) (node (lf 1614019) (lf 122604673957896) (lf 1614019) (lf 1614019)) (node (lf 7047274535) (lf 8560054940210190172174) (lf 7047274535) (lf 7047274535)) (node (lf 3506487) (lf 1099008063799459948) (lf 3506487) (lf 3506487)))) (node (node (node (lf 11074117765) (lf 3473791) (lf 11074117765) (lf 11074117765)) (node (lf 26941189349415) (lf 1116998268757737518) (lf 26941189349415) (lf 26941189349415)) (node (lf 1062970472097464516) (lf 15839518828) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 69826572574799) (lf 7010528450110397169700) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 13825597578) (lf 900825483422728227) (lf 13825597578) (lf 13825597578)) (node (lf 1387172460260261908) (lf 9150666024534118629430) (lf 1387172460260261908) (lf 1387172460260261908)) (node (lf 1777863) (lf 7231979435594699227144) (lf 1777863) (lf 1777863)) (node (lf 2023543) (lf 8707908129171172032550) (lf 2023543) (lf 2023543))) (node (node (lf 157234323734542) (lf 9150359772062875484200) (lf 157234323734542) (lf 157234323734542)) (node (lf 499757) (lf 8855355999663247949896) (lf 499757) (lf 499757)) (node (lf 1827023) (lf 96766418878476) (lf 1827023) (lf 1827023)) (node (lf 3162371) (lf 8560172052492199690288) (lf 3162371) (lf 3162371))) (node (node (lf 128105521225897) (lf 7379535393577343860780) (lf 128105521225897) (lf 128105521225897)) (node (lf 8412634141899923931268) (lf 14161117196) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 66528037642281) (lf 1044936278150021134) (lf 66528037642281) (lf 66528037642281)) (node (lf 3408201) (lf 130854501072956) (lf 3408201) (lf 3408201)))) (node (node (node (lf 11208417415) (lf 954870334929666092) (lf 11208417415) (lf 11208417415)) (node (lf 61026049777679) (lf 1080977167783411758) (lf 61026049777679) (lf 61026049777679)) (node (lf 1071978770998051014) (lf 6272532570977943535624) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 1144045712696983758) (lf 6936777502612443775012) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 1225023082331209736) (lf 1080973869248479267) (lf 1225023082331209736) (lf 1225023082331209736)) (node (lf 9076653869361651925142) (lf 9150485882748046737466) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 729173) (lf 8559928838321111941132) (lf 729173) (lf 729173)) (node (lf 9372063017957968363702) (lf 8707664936990316838954) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 95119098552453) (lf 7527109343968265453608) (lf 95119098552453) (lf 95119098552453)) (node (lf 4228341807) (lf 9150512914241415659596) (lf 4228341807) (lf 4228341807)) (node (lf 1876163) (lf 9002857861673805905932) (lf 1876163) (lf 1876163)) (node (lf 3375385) (lf 101167015788594) (lf 3375385) (lf 3375385))) (node (node (lf 90068884532266470469812234) (lf 7600959372857044434988) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 57729259970569) (lf 1044957720103157796) (lf 57729259970569) (lf 57729259970569)) (node (lf 128108474212521) (lf 8707908115977032499214) (lf 128108474212521) (lf 128108474212521)) (node (lf 3490139) (lf 1071986461069115472) (lf 3490139) (lf 3490139))))) (node (node (node (node (lf 1204357) (lf 3244397) (lf 1204357) (lf 1204357)) (node (lf 26941055082509) (lf 9371954890327439704108) (lf 26941055082509) (lf 26941055082509)) (node (lf 5302231115) (lf 1044951123838697520) (lf 5302231115) (lf 5302231115)) (node (lf 16040943787) (lf 8707655917696434176020) (lf 16040943787) (lf 16040943787))) (node (node (lf 11476770955) (lf 136347495456814) (lf 11476770955) (lf 11476770955)) (node (lf 132504104607913) (lf 9150422830154240180278) (lf 132504104607913) (lf 132504104607913)) (node (lf 7583965257) (lf 6936723444023752441864) (lf 7583965257) (lf 7583965257)) (node (lf 1085498367919587504) (lf 1062939679261327396) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 18791202836) (lf 1117005965339246659) (lf 18791202836) (lf 18791202836)) (node (lf 94905178124558541550600218) (lf 9150666026733141884986) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1827037) (lf 90169349013516) (lf 1827037) (lf 1827037)) (node (lf 1040507) (lf 1044928579018293290) (lf 1040507) (lf 1040507))) (node (node (lf 1035927981061849222) (lf 8265096200508301541416) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 175926223011888) (lf 9372026969911710318676) (lf 175926223011888) (lf 175926223011888)) (node (lf 15906709733) (lf 8707601871202370748430) (lf 15906709733) (lf 15906709733)) (node (lf 3326247) (lf 1098982775032021054) (lf 3326247) (lf 3326247)))) (node (node (node (lf 4630585349) (lf 3187075) (lf 4630585349) (lf 4630585349)) (node (lf 130303739125901) (lf 918836583665713198) (lf 130303739125901) (lf 130303739125901)) (node (lf 100344827939109294114947140) (lf 1062972120223285308) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 130307900154029) (lf 127553281785876) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 11610988677) (lf 927843783054671907) (lf 11610988677) (lf 11610988677)) (node (lf 8929061901273685835922) (lf 7822347328837284118582) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 9003002018649834406084) (lf 96766150443016) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 991349) (lf 96768163708966) (lf 991349) (lf 991349))) (node (node (lf 1548437) (lf 1144050655733727352) (lf 1548437) (lf 1548437)) (node (lf 9224227824150620029082) (lf 8265069192104676802624) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 6510321741) (lf 9002776796880513089548) (lf 6510321741) (lf 6510321741)) (node (lf 2089087) (lf 1098979475960266800) (lf 2089087) (lf 2089087))) (node (node (lf 101716705222823) (lf 1080958476085477420) (lf 101716705222823) (lf 101716705222823)) (node (lf 46734412161093) (lf 1004392886252634124) (lf 46734412161093) (lf 46734412161093)) (node (lf 15638257863) (lf 828759097989267470) (lf 15638257863) (lf 15638257863)) (node (lf 3375425) (lf 9002866895261339729980) (lf 3375425) (lf 3375425)))) (node (node (node (lf 13221798021) (lf 878296496611885096) (lf 13221798021) (lf 13221798021)) (node (lf 34637904994343) (lf 1008916274136809518) (lf 34637904994343) (lf 34637904994343)) (node (lf 8707854107422429315212) (lf 6272523563778688778248) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 110620845065368920025317422) (lf 9002776810074652622884) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 5435940877) (lf 918841539252813888) (lf 5435940877) (lf 5435940877)) (node (lf 1396180759832092710) (lf 7527136375461634375738) (lf 1396180759832092710) (lf 1396180759832092710)) (node (lf 2023635) (lf 9127460872) (lf 2023635) (lf 2023635)) (node (lf 8121147447) (lf 828759099868315690) (lf 8121147447) (lf 8121147447))) (node (node (lf 1835200) (lf 864783491727212584) (lf 1835200) (lf 1835200)) (node (lf 12953559213) (lf 9150512912042392404040) (lf 12953559213) (lf 12953559213)) (node (lf 1585320401323098192) (lf 846777894411141132) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 3326211) (lf 1062946276331094064) (lf 3326211) (lf 3326211))) (node (node (lf 8560118009301034123428) (lf 8264979109117012951084) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 5302198343) (lf 116010825924622) (lf 5302198343) (lf 5302198343)) (node (lf 108807456308923179341512744) (lf 846754800640425998) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3359055) (lf 107764890763326) (lf 3359055) (lf 3359055)))) (node (node (node (lf 73735) (lf 1080958476085649452) (lf 73735) (lf 73735)) (node (lf 1450033) (lf 1080980466318344238) (lf 1450033) (lf 1450033)) (node (lf 8781650092016033906830) (lf 6936615357632695353352) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 62129856946225) (lf 846777896021753892) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 12013707411) (lf 1117002669690388552) (lf 12013707411) (lf 12013707411)) (node (lf 106115288719529) (lf 8265060181606887161914) (lf 106115288719529) (lf 106115288719529)) (node (lf 8120901705) (lf 6272559594774731063308) (lf 8120901705) (lf 8120901705)) (node (lf 1693419988264583256) (lf 1044936280029069354) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 8412490009117514285188) (lf 9150422822457658785832) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 8523341879) (lf 8855446073854818779212) (lf 8523341879) (lf 8523341879)) (node (lf 1892547) (lf 107761535320076) (lf 1892547) (lf 1892547)) (node (lf 3490073) (lf 12349489202) (lf 3490073) (lf 3490073))) (node (node (lf 1053944578930204834) (lf 9150485875051465343020) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 99135754527527676485877768) (lf 14966620196) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 136904835670185) (lf 134149948997646) (lf 136904835670185) (lf 136904835670185)) (node (lf 3408225) (lf 8781713156148537688168) (lf 3408225) (lf 3408225))))) (node (node (node (node (lf 1204359) (lf 3244399) (lf 1204359) (lf 1204359)) (node (lf 59926672416781) (lf 837769590141796398) (lf 59926672416781) (lf 59926672416781)) (node (lf 15772278987) (lf 14161412144) (lf 15772278987) (lf 15772278987)) (node (lf 1941613) (lf 9002812830075578630164) (lf 1941613) (lf 1941613))) (node (node (lf 13624270987) (lf 927848737836482614) (lf 13624270987) (lf 13624270987)) (node (lf 131954281685160) (lf 8265006136212335362102) (lf 131954281685160) (lf 131954281685160)) (node (lf 1728707) (lf 7231889363602151653384) (lf 1728707) (lf 1728707)) (node (lf 1990771) (lf 9003074047650059616292) (lf 1990771) (lf 1990771))) (node (node (lf 221195) (lf 1117009268907638868) (lf 221195) (lf 221195)) (node (lf 138001528627387) (lf 7600959383852160712768) (lf 138001528627387) (lf 138001528627387)) (node (lf 1810587) (lf 8560036924712169029644) (lf 1810587) (lf 1810587)) (node (lf 17114816755) (lf 9003074050948594499626) (lf 17114816755) (lf 17114816755))) (node (node (lf 57727112241189) (lf 9150593959243499175976) (lf 57727112241189) (lf 57727112241189)) (node (lf 12953575609) (lf 9372063005305799114848) (lf 12953575609) (lf 12953575609)) (node (lf 16443613413) (lf 828753600431046670) (lf 16443613413) (lf 16443613413)) (node (lf 3326251) (lf 129754720993360) (lf 3326251) (lf 3326251)))) (node (node (node (lf 2483200005) (lf 3416479) (lf 2483200005) (lf 2483200005)) (node (lf 130304007577741) (lf 1080966172666970158) (lf 130304007577741) (lf 130304007577741)) (node (lf 100344827939109294114897932) (lf 14966816828) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 130307497500845) (lf 6272640672762163413028) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 1171471) (lf 954865386523361338) (lf 1171471) (lf 1171471)) (node (lf 3422855189) (lf 9371873831031705026614) (lf 3422855189) (lf 3422855189)) (node (lf 729159) (lf 1062950676256882696) (lf 729159) (lf 729159)) (node (lf 136905641320661) (lf 1044936279760633894) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 1810621) (lf 6862963506918730334248) (lf 1810621) (lf 1810621)) (node (lf 1548349) (lf 9150539929242110165056) (lf 1548349) (lf 1548349)) (node (lf 761933) (lf 6936768482219049484300) (lf 761933) (lf 761933)) (node (lf 14093884496544902529086) (lf 8560136023695180660784) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 128104447402121) (lf 7379517379178834346028) (lf 128104447402121) (lf 128104447402121)) (node (lf 117111747322053) (lf 950357387305697292) (lf 117111747322053) (lf 117111747322053)) (node (lf 16040911015) (lf 792711605111881742) (lf 16040911015) (lf 16040911015)) (node (lf 3506497) (lf 1062952873400860732) (lf 3506497) (lf 3506497)))) (node (node (node (lf 2617368583) (lf 837761900606865448) (lf 2617368583) (lf 2617368583)) (node (lf 61026184060943) (lf 927853678659469358) (lf 61026184060943) (lf 61026184060943)) (node (lf 12322920481182758551622) (lf 7231754255613330292744) (lf 12322920481182758551622) (lf 12322920481182758551622)) (node (lf 132507192058063) (lf 6936768495413189017636) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 3288440841) (lf 1008911880586788928) (lf 3288440841) (lf 3288440841)) (node (lf 135802102669491) (lf 8855301948771138011194) (lf 135802102669491) (lf 135802102669491)) (node (lf 2023623) (lf 129751499767816) (lf 2023623) (lf 2023623)) (node (lf 17114800375) (lf 792726998274670634) (lf 17114800375) (lf 17114800375))) (node (node (lf 417827) (lf 1008898681950552104) (lf 417827) (lf 417827)) (node (lf 4362592315) (lf 9150539933640156676168) (lf 4362592315) (lf 4362592315)) (node (lf 123709958095064) (lf 1071957875780075532) (lf 123709958095064) (lf 123709958095064)) (node (lf 3244301) (lf 8781695110963702595632) (lf 3244301) (lf 3244301))) (node (node (lf 8560118009301034107016) (lf 7379562415175108132908) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 15503843527) (lf 14966489108) (lf 15503843527) (lf 15503843527)) (node (lf 132506789404841) (lf 9002866869972572291086) (lf 132506789404841) (lf 132506789404841)) (node (lf 3375445) (lf 129755123646526) (lf 3375445) (lf 3375445)))) (node (node (node (lf 110512261111943) (lf 107214866432046) (lf 110512261111943) (lf 110512261111943)) (node (lf 4362477615) (lf 1117015860944044078) (lf 4362477615) (lf 4362477615)) (node (lf 53331750412361) (lf 8781289765007005958152) (lf 53331750412361) (lf 53331750412361)) (node (lf 62129722695761) (lf 1071957877390688292) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 1220629) (lf 1144024269602144328) (lf 1220629) (lf 1220629)) (node (lf 105565532897448) (lf 7822347331036307374138) (lf 105565532897448) (lf 105565532897448)) (node (lf 14564368585) (lf 8707529812508821061644) (lf 14564368585) (lf 14564368585)) (node (lf 136905775554745) (lf 7231970447087142141994) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 30239724216359) (lf 9150449844055423057960) (lf 30239724216359) (lf 30239724216359)) (node (lf 140200686117047) (lf 9372062994310682837068) (lf 140200686117047) (lf 140200686117047)) (node (lf 1990851) (lf 9395896332) (lf 1990851) (lf 1990851)) (node (lf 3440927) (lf 104465550524466) (lf 3440927) (lf 3440927))) (node (node (lf 1417261) (lf 8855355984270085161004) (lf 1417261) (lf 1417261)) (node (lf 128106595147913) (lf 1004399485335765034) (lf 128106595147913) (lf 128106595147913)) (node (lf 9150634525732254580904) (lf 828752501322055700) (lf 9150634525732254580904) (lf 9150634525732254580904)) (node (lf 3514795) (lf 134156257230956) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 1335435) (lf 3482023) (lf 1335435) (lf 1335435)) (node (lf 59927477723149) (lf 927841584031383598) (lf 59927477723149) (lf 59927477723149)) (node (lf 44535388921925) (lf 129756533555308) (lf 44535388921925) (lf 44535388921925)) (node (lf 7584194637) (lf 101165002522644) (lf 7584194637) (lf 7584194637))) (node (node (lf 1155085) (lf 1116999922186387510) (lf 1155085) (lf 1155085)) (node (lf 92487031319406406267060242) (lf 8265042165009354391606) (lf 92487031319406406267060242) (lf 92487031319406406267060242)) (node (lf 64327135043605) (lf 828759097586614280) (lf 64327135043605) (lf 64327135043605)) (node (lf 16443662515) (lf 6494019617145101828134) (lf 16443662515) (lf 16443662515))) (node (node (lf 1532059) (lf 1117015863829921888) (lf 1532059) (lf 1532059)) (node (lf 105015911276699) (lf 9371846814931498893376) (lf 105015911276699) (lf 105015911276699)) (node (lf 2056403) (lf 828755799320117260) (lf 2056403) (lf 2056403)) (node (lf 16846250171) (lf 7010564485504485965872) (lf 16846250171) (lf 16846250171))) (node (node (lf 26940786647049) (lf 819749693805674540) (lf 26940786647049) (lf 26940786647049)) (node (lf 12953559217) (lf 1004392885984198664) (lf 12953559217) (lf 12953559217)) (node (lf 16443547813) (lf 6494019603950962294798) (lf 16443547813) (lf 16443547813)) (node (lf 3391797) (lf 1062977067757174888) (lf 3391797) (lf 3391797)))) (node (node (node (lf 10000343173) (lf 3359103) (lf 10000343173) (lf 10000343173)) (node (lf 8707709976289488486564) (lf 918839882200645678) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 130306960629957) (lf 1062977069569114216) (lf 130306960629957) (lf 130306960629957)) (node (lf 1080994218401956012) (lf 6494019616045590200356) (lf 1080994218401956012) (lf 1080994218401956012))) (node (node (lf 5301985295) (lf 1080971125435793466) (lf 5301985295) (lf 5301985295)) (node (lf 7852236837) (lf 9371900852629469298742) (lf 7852236837) (lf 7852236837)) (node (lf 974919) (lf 846751502105542664) (lf 974919) (lf 974919)) (node (lf 136355885498580) (lf 8781496947082539794470) (lf 136355885498580) (lf 136355885498580))) (node (node (lf 990895282450497676) (lf 7600833269868454576168) (lf 990895282450497676) (lf 990895282450497676)) (node (lf 499771) (lf 9150666030031676768320) (lf 499771) (lf 499771)) (node (lf 14832804045) (lf 8560081960708442816524) (lf 14832804045) (lf 14832804045)) (node (lf 1148555360443547838) (lf 103365904662576) (lf 1148555360443547838) (lf 1148555360443547838))) (node (node (lf 101716168319113) (lf 8264961094718503436332) (lf 101716168319113) (lf 101716168319113)) (node (lf 117111478853765) (lf 1004407179904008204) (lf 117111478853765) (lf 117111478853765)) (node (lf 1908841) (lf 9002803819577788989454) (lf 1908841) (lf 1908841)) (node (lf 3195205) (lf 8781695117560772362300) (lf 3195205) (lf 3195205)))) (node (node (node (lf 13355786375) (lf 107213926809644) (lf 13355786375) (lf 13355786375)) (node (lf 61027123585067) (lf 1117004865827602478) (lf 61027123585067) (lf 61027123585067)) (node (lf 131405532717255) (lf 8781280757807751200776) (lf 131405532717255) (lf 131405532717255)) (node (lf 1144046262788374758) (lf 8707655926492527198244) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 1225005487863463944) (lf 1144019869408149568) (lf 1225005487863463944) (lf 1225005487863463944)) (node (lf 105015642841255) (lf 7600959380553625829434) (lf 105015642841255) (lf 105015642841255)) (node (lf 1777753) (lf 6493893502061884063756) (lf 1777753) (lf 1777753)) (node (lf 16577880247) (lf 9002803834970951778346) (lf 16577880247) (lf 16577880247))) (node (node (lf 1466531) (lf 6863008542915004121128) (lf 1466531) (lf 1466531)) (node (lf 4362592303) (lf 9150666034429723279432) (lf 4362592303) (lf 4362592303)) (node (lf 106994141370981130044981282) (lf 846753701128798220) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3440913) (lf 129754184122416) (lf 3440913) (lf 3440913))) (node (node (lf 58827026571307) (lf 8855301941074556616748) (lf 58827026571307) (lf 58827026571307)) (node (lf 1646665) (lf 116010826104868) (lf 1646665) (lf 1646665)) (node (lf 136905372803301) (lf 1062927584633421838) (lf 136905372803301) (lf 136905372803301)) (node (lf 3539285) (lf 129755526299716) (lf 3539285) (lf 3539285)))) (node (node (node (lf 109962438189190) (lf 109964249595950) (lf 109962438189190) (lf 109962438189190)) (node (lf 62126769446957) (lf 1144050653250650158) (lf 62126769446957) (lf 62126769446957)) (node (lf 7583965263) (lf 6493992579054663139336) (lf 7583965263) (lf 7583965263)) (node (lf 13577312605488510795824) (lf 8560136017098110894116) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 14295408787) (lf 1117004865827602499) (lf 14295408787) (lf 14295408787)) (node (lf 1116998273120780456) (lf 9371873833230728282170) (lf 1116998273120780456) (lf 1116998273120780456)) (node (lf 16711885001) (lf 6493992581253686394892) (lf 16711885001) (lf 16711885001)) (node (lf 136904835801273) (lf 8781496949281563050026) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 100616656707719) (lf 8855337967672552390696) (lf 100616656707719) (lf 100616656707719)) (node (lf 139650863194294) (lf 9150593980134220103758) (lf 139650863194294) (lf 139650863194294)) (node (lf 7852597349) (lf 129751768203276) (lf 7852597349) (lf 7852597349)) (node (lf 3178789) (lf 855787295641944124) (lf 3178789) (lf 3178789))) (node (node (lf 59926672416811) (lf 8265069181109560524844) (lf 59926672416811) (lf 59926672416811)) (node (lf 128107668906121) (lf 14966669354) (lf 128107668906121) (lf 128107668906121)) (node (lf 7315742763) (lf 90169885884436) (lf 7315742763) (lf 7315742763)) (lf 3309923))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3309929) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 59927477723179) (lf 9371900847131911159852) (lf 59927477723179) (lf 59927477723179)) (node (lf 1044953874296258696) (lf 950367285326413872) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 15906726059) (lf 93468420816916) (lf 15906726059) (lf 15906726059))) (node (node (lf 2885804043) (lf 131952334995502) (lf 2885804043) (lf 2885804043)) (node (lf 106114751766697) (lf 7822257256844736544822) (lf 106114751766697) (lf 106114751766697)) (node (lf 7583965261) (lf 90169080578056) (lf 7583965261) (lf 7583965261)) (node (lf 132507057856689) (lf 882795692287361060) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 100065692762246) (lf 1080977167783411779) (lf 100065692762246) (lf 100065692762246)) (node (lf 33539064487979) (lf 8855446063959214129210) (lf 33539064487979) (lf 33539064487979)) (node (lf 614427) (lf 738667310071709708) (lf 614427) (lf 614427)) (node (lf 1121531562716496056) (lf 8560172049193664806954) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 1035927981128999074) (lf 9371864816135868874792) (lf 1035927981128999074) (lf 1035927981128999074)) (node (lf 175926223028284) (lf 9150593983432754987092) (lf 175926223028284) (lf 175926223028284)) (node (lf 7315693605) (lf 6493992582353198022670) (lf 7315693605) (lf 7315693605)) (node (lf 3162407) (lf 12617973820) (lf 3162407) (lf 3162407)))) (node (node (node (lf 872488965) (lf 3449251) (lf 872488965) (lf 872488965)) (node (lf 95119232770189) (lf 1144014369366392878) (lf 95119232770189) (lf 95119232770189)) (node (lf 44535388872717) (lf 116011093852220) (lf 44535388872717) (lf 44535388872717)) (node (lf 110016382146554406048989228) (lf 9002857866071852417044) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 11610988683) (lf 918836589504331834) (lf 11610988683) (lf 11610988683)) (node (lf 1089973376620322978) (lf 8855355989767643299894) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 119311307415701) (lf 8560081958509419560968) (lf 119311307415701) (lf 119311307415701)) (node (lf 2007157) (lf 8707655927592038826022) (lf 2007157) (lf 2007157))) (node (node (lf 1548443) (lf 1144037463741677664) (lf 1548443) (lf 1548443)) (node (lf 138001260109995) (lf 9150503900445091135552) (lf 138001260109995) (lf 138001260109995)) (node (lf 9224371956932425629850) (lf 8560054939110678544396) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 1711434936395464764) (lf 1044936280431722544) (lf 1711434936395464764) (lf 1711434936395464764))) (node (node (lf 101716168335525) (lf 927836086473179180) (lf 101716168335525) (lf 101716168335525)) (node (lf 1630403) (lf 1044957718224109576) (lf 1630403) (lf 1630403)) (node (lf 7449927719) (lf 8707628892800135020558) (lf 7449927719) (lf 7449927719)) (node (lf 3391803) (lf 15839199340) (lf 3391803) (lf 3391803)))) (node (node (node (lf 13221601413) (lf 3506559) (lf 13221601413) (lf 13221601413)) (node (lf 34637904994347) (lf 1144019866924613678) (lf 34637904994347) (lf 34637904994347)) (node (lf 990904631520952460) (lf 15973736558) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 69826572574767) (lf 765702101975515172) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 13825597574) (lf 900825489529700416) (lf 13825597574) (lf 13825597574)) (node (lf 1499191) (lf 9372026953419035902006) (lf 1499191) (lf 1499191)) (node (lf 2023641) (lf 8560145008904202862600) (lf 2023641) (lf 2023641)) (node (lf 8121147507) (lf 8781713119864653971494) (lf 8121147507) (lf 8121147507))) (node (node (lf 19193643022) (lf 9371720700947792756776) (lf 19193643022) (lf 19193643022)) (node (lf 106115557187757) (lf 9150503904843137646664) (lf 106115557187757) (lf 106115557187757)) (node (lf 2089183) (lf 828760197366693900) (lf 2089183) (lf 2089183)) (node (lf 3195139) (lf 8707746005082144538672) (lf 3195139) (lf 3195139))) (node (node (lf 128104984289417) (lf 7527109346167288709164) (lf 128104984289417) (lf 128104984289417)) (node (lf 8412670170696942895236) (lf 14966423564) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 62129453998121) (lf 1071957875914293262) (lf 62129453998121) (lf 62129453998121)) (node (lf 3424585) (lf 134153036005436) (lf 3424585) (lf 3424585)))) (node (node (node (lf 13356032135) (lf 1008900885470511148) (lf 13356032135) (lf 13356032135)) (node (lf 61027123585039) (lf 1117005965339246638) (lf 61027123585039) (lf 61027123585039)) (node (lf 999912930287337614) (lf 6493893499862860808200) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 1974385) (lf 8707664933691781955620) (lf 1974385) (lf 1974385))) (node (node (lf 1204243) (lf 1080973872671359048) (lf 1204243) (lf 1204243)) (node (lf 9076626847213796245654) (lf 9371846811632964010042) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 6510288969) (lf 8781289767206029213708) (lf 6510288969) (lf 6510288969)) (node (lf 2039929) (lf 97867943788586) (lf 2039929) (lf 2039929))) (node (node (lf 125905692598437) (lf 7600896320263237877800) (lf 125905692598437) (lf 125905692598437)) (node (lf 8523341883) (lf 8265096220299510841420) (lf 8523341883) (lf 8523341883)) (node (lf 1876131) (lf 103363488743436) (lf 1876131) (lf 1876131)) (node (lf 3408153) (lf 1062950679075455026) (lf 3408153) (lf 3408153))) (node (node (lf 102815948431499) (lf 7822320301741961707564) (lf 102815948431499) (lf 102815948431499)) (node (lf 57729796874249) (lf 1062965521542905892) (lf 57729796874249) (lf 57729796874249)) (node (lf 136905372803273) (lf 8781695092272004923406) (lf 136905372803273) (lf 136905372803273)) (node (lf 3539291) (lf 15838576720) (lf 3539291) (lf 3539291))))) (node (node (node (node (lf 1335429) (lf 3309933) (lf 1335429) (lf 1335429)) (node (lf 59926672416805) (lf 9150666019036560490540) (lf 59926672416805) (lf 59926672416805)) (node (lf 13893214411) (lf 1044957720908464176) (lf 13893214411) (lf 13893214411)) (node (lf 16846250155) (lf 96766955749396) (lf 16846250155) (lf 16846250155))) (node (node (lf 13624254603) (lf 136352529055790) (lf 13624254603) (lf 13624254603)) (node (lf 105564995944616) (lf 9371783759039157452854) (lf 105564995944616) (lf 105564995944616)) (node (lf 7584096337) (lf 91268592222216) (lf 7584096337) (lf 7584096337)) (node (lf 132507124990128) (lf 11006509092) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 18791202824) (lf 1117005970372755534) (lf 18791202824) (lf 18791202824)) (node (lf 105016045559987) (lf 9372026955618059157562) (lf 105016045559987) (lf 105016045559987)) (node (lf 1810643) (lf 6494001588452941152268) (lf 1810643) (lf 1810643)) (node (lf 1007723) (lf 1062942977796210730) (lf 1007723) (lf 1007723))) (node (node (lf 1384489) (lf 9150539916047970631720) (lf 1384489) (lf 1384489)) (node (lf 106115691421881) (lf 9372062998708729348180) (lf 106115691421881) (lf 106115691421881)) (node (lf 16443580645) (lf 8781388847497343172622) (lf 16443580645) (lf 16443580645)) (node (lf 3162411) (lf 12752191550) (lf 3162411) (lf 3162411)))) (node (node (node (lf 1409392645) (lf 3219847) (lf 1409392645) (lf 1409392645)) (node (lf 103915728511141) (lf 927843783054671918) (lf 103915728511141) (lf 103915728511141)) (node (lf 100344237589254090412032012) (lf 1071972722408276028) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 132507057823949) (lf 129752305074196) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 13758472325) (lf 927843788759089210) (lf 13758472325) (lf 13758472325)) (node (lf 4094058533) (lf 8265069186607118663734) (lf 4094058533) (lf 4094058533)) (node (lf 8117540287063797563540) (lf 846777894142705672) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 8121131093) (lf 7010564480006927826982) (lf 8121131093) (lf 8121131093))) (node (node (lf 1810581) (lf 1144050657881211000) (lf 1810581) (lf 1810581)) (node (lf 9224227824150619963546) (lf 8855365002464456196160) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 794717) (lf 93467883945996) (lf 794717) (lf 794717)) (node (lf 1720444884832141422) (lf 12349472816) (lf 1720444884832141422) (lf 1720444884832141422))) (node (node (lf 97318121824393) (lf 1116987273641312300) (lf 97318121824393) (lf 97318121824393)) (node (lf 97926681079912863791333380) (lf 950350790235832332) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15638257831) (lf 6936768483318561112078) (lf 15638257831) (lf 15638257831)) (node (lf 3408193) (lf 104466221613116) (lf 3408193) (lf 3408193)))) (node (node (node (lf 1105927) (lf 92369915854888) (lf 1105927) (lf 1105927)) (node (lf 26941189316623) (lf 1080973869248479278) (lf 26941189316623) (lf 26941189316623)) (node (lf 1062970472097415308) (lf 6493884492663606050824) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 140203907735787) (lf 93469494558756) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 3288457225) (lf 927848738507571264) (lf 3288457225) (lf 3288457225)) (node (lf 105015777091763) (lf 7600923351756606799930) (lf 105015777091763) (lf 105015777091763)) (node (lf 1728663) (lf 8781695088973470040072) (lf 1728663) (lf 1728663)) (node (lf 8523800679) (lf 6936768498711723900970) (lf 8523800679) (lf 8523800679))) (node (node (lf 303139) (lf 900812289283047464) (lf 303139) (lf 303139)) (node (lf 105565801365676) (lf 9371873840927309676616) (lf 105565801365676) (lf 105565801365676)) (node (lf 193520556802136) (lf 855785093665898508) (lf 193520556802136) (lf 193520556802136)) (node (lf 3350935) (lf 1071953475720052784) (lf 3350935) (lf 3350935))) (node (node (lf 8560081976655523119240) (lf 8855274919476792344620) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 13893181639) (lf 122607895691278) (lf 13893181639) (lf 13893181639)) (node (lf 108807751456828358694338600) (lf 8707709957593427836942) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3440975) (lf 1044939574134571070) (lf 3440975) (lf 3440975)))) (node (node (node (lf 335881) (lf 1144021519279570988) (lf 335881) (lf 335881)) (node (lf 26941189365801) (lf 1117009263874179118) (lf 26941189365801) (lf 26941189365801)) (node (lf 44535523156041) (lf 639585919246123016) (lf 44535523156041) (lf 44535523156041)) (node (lf 62129856913489) (lf 855785095276511268) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 12013723795) (lf 1117002666804314179) (lf 12013723795) (lf 12013723795)) (node (lf 136902151184567) (lf 8855355991966666555450) (lf 136902151184567) (lf 136902151184567)) (node (lf 729161) (lf 6493920523659648335884) (lf 729161) (lf 729161)) (node (lf 13872496543863466164312) (lf 1062950678538584106) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 1026913085091496068) (lf 9371783751342576058408) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 8523341871) (lf 9150593979034708475980) (lf 8523341871) (lf 8523341871)) (node (lf 1990891) (lf 1044912086343876620) (lf 1990891) (lf 1990891)) (node (lf 3522841) (lf 7010609522600271380530) (lf 3522841) (lf 3522841))) (node (node (lf 1053936882281627786) (lf 9371846803936382615596) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 99135754527527676485861384) (lf 122607895887910) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 9150666052579048063176) (lf 6272631656766815633428) (lf 9150666052579048063176) (lf 9150666052579048063176)) (node (lf 3440993) (lf 129757942218856) (lf 3440993) (lf 3440993))))) (node (node (node (node (lf 1335431) (lf 3342703) (lf 1335431) (lf 1335431)) (node (lf 33538124849165) (lf 864791188308672558) (lf 33538124849165) (lf 33538124849165)) (node (lf 13893197963) (lf 14966718512) (lf 13893197963) (lf 13893197963)) (node (lf 7584194667) (lf 97866467393556) (lf 7584194667) (lf 7584194667))) (node (node (lf 11476885643) (lf 1008906383028650038) (lf 11476885643) (lf 11476885643)) (node (lf 1466419) (lf 8855301946572114755638) (lf 1466419) (lf 1466419)) (node (lf 1990867) (lf 765686708812726280) (lf 1990867) (lf 1990867)) (node (lf 7852679219) (lf 129753378816036) (lf 7852679219) (lf 7852679219))) (node (node (lf 483355) (lf 1144030864524427348) (lf 483355) (lf 483355)) (node (lf 103916399648939) (lf 7822320312737077985344) (lf 103916399648939) (lf 103916399648939)) (node (lf 1827019) (lf 91268860657676) (lf 1827019) (lf 1827019)) (node (lf 17114816747) (lf 129753781469226) (lf 17114816747) (lf 17114816747))) (node (node (lf 26940786663433) (lf 9371954888128416448552) (lf 26940786663433) (lf 26940786663433)) (node (lf 12953575601) (lf 9372063014101892137072) (lf 12953575601) (lf 12953575601)) (node (lf 15906676933) (lf 747675608838094862) (lf 15906676933) (lf 15906676933)) (node (lf 3359023) (lf 130854232637520) (lf 3359023) (lf 3359023)))) (node (node (node (lf 4630683653) (lf 3441021) (lf 4630683653) (lf 4630683653)) (node (lf 130304812884133) (lf 1116994970222805038) (lf 130304812884133) (lf 130304812884133)) (node (lf 130305886871749) (lf 14966833214) (lf 130305886871749) (lf 130305886871749)) (node (lf 1080994218402152652) (lf 6494001601647080685604) (lf 1080994218402152652) (lf 1080994218402152652))) (node (node (lf 385039) (lf 1008908582051905594) (lf 385039) (lf 385039)) (node (lf 7852154917) (lf 8265096208204882935862) (lf 7852154917) (lf 7852154917)) (node (lf 974937) (lf 1071957875511640072) (lf 974937) (lf 974937)) (node (lf 136905641205973) (lf 12349390886) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 12684796045) (lf 7084324435803647606824) (lf 12684796045) (lf 12684796045)) (node (lf 4362575931) (lf 9371900858127027437632) (lf 4362575931) (lf 4362575931)) (node (lf 15101305045) (lf 7010555458514021908492) (lf 15101305045) (lf 15101305045)) (node (lf 140204578824383) (lf 8707709976285125509168) (lf 140204578824383) (lf 140204578824383))) (node (node (lf 101716705222821) (lf 7527091331768779194412) (lf 101716705222821) (lf 101716705222821)) (node (lf 125907840344261) (lf 116010825908236) (lf 125907840344261) (lf 125907840344261)) (node (lf 16577781927) (lf 8560081961807954444302) (lf 16577781927) (lf 16577781927)) (node (lf 3522881) (lf 1071960072789819452) (lf 3522881) (lf 3522881)))) (node (node (node (lf 9597689991) (lf 900827139132686376) (lf 9597689991) (lf 9597689991)) (node (lf 34637770743847) (lf 954875276826345518) (lf 34637770743847) (lf 34637770743847)) (node (lf 12322785372643846045710) (lf 630578719991365640) (lf 12322785372643846045710) (lf 12322785372643846045710)) (node (lf 140203907735759) (lf 7010555471708161441828) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 5435924489) (lf 1008913531800387648) (lf 5435924489) (lf 5435924489)) (node (lf 105015777091751) (lf 9150449853951027707962) (lf 105015777091751) (lf 105015777091751)) (node (lf 1630359) (lf 130851011411976) (lf 1630359) (lf 1630359)) (node (lf 16712130791) (lf 8560081977201117233194) (lf 16712130791) (lf 16712130791))) (node (node (lf 1351843) (lf 1080956277062221864) (lf 1351843) (lf 1351843)) (node (lf 69823350956091) (lf 9371900862525073948744) (lf 69823350956091) (lf 69823350956091)) (node (lf 843877) (lf 1098979473544347660) (lf 843877) (lf 843877)) (node (lf 3293453) (lf 127555160834096) (lf 3293453) (lf 3293453))) (node (node (lf 1400875) (lf 7527136367765052981292) (lf 1400875) (lf 1400875)) (node (lf 13893165191) (lf 1004396186398179364) (lf 13893165191) (lf 13893165191)) (node (lf 136904835915977) (lf 104463134605326) (lf 136904835915977) (lf 136904835915977)) (node (lf 3391829) (lf 130854635290686) (lf 3391829) (lf 3391829)))) (node (node (node (lf 92368171745412) (lf 107215269134382) (lf 92368171745412) (lf 92368171745412)) (node (lf 62126769446959) (lf 1144037459110920238) (lf 62126769446959) (lf 62126769446959)) (node (lf 5436465225) (lf 9002650693891923230728) (lf 5436465225) (lf 5436465225)) (node (lf 62129722695729) (lf 1098979475154960420) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 172037) (lf 927853686511222860) (lf 172037) (lf 172037)) (node (lf 1116998273120780456) (lf 8265069188806141919290) (lf 1116998273120780456) (lf 1116998273120780456)) (node (lf 16711885013) (lf 81373255860236) (lf 16711885013) (lf 16711885013)) (node (lf 136905775456441) (lf 846770193803214890) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 88859811120685952419553314) (lf 7527172394363048755240) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 140200551866551) (lf 8265096221399022469198) (lf 140200551866551) (lf 140200551866551)) (node (lf 1990819) (lf 8707908114877520871436) (lf 1990819) (lf 1990819)) (node (lf 3473695) (lf 11946033202) (lf 3473695) (lf 3473695))) (node (node (lf 26941055131685) (lf 9150503889449974857772) (lf 26941055131685) (lf 26941055131685)) (node (lf 128107668906181) (lf 950362886877184042) (lf 128107668906181) (lf 128107668906181)) (node (lf 9150666052579047833768) (lf 6936714443421567451156) (lf 9150666052579047833768) (lf 9150666052579047833768)) (lf 3539297)))) (node (node (node (node (lf 1597579) (lf 3252619) (lf 1597579) (lf 1597579)) (node (lf 97318390292645) (lf 954863182198259758) (lf 97318390292645) (lf 97318390292645)) (node (lf 59928820162635) (lf 129757338861676) (lf 59928820162635) (lf 59928820162635)) (node (lf 7584194605) (lf 1062950677062189076) (lf 7584194605) (lf 7584194605))) (node (node (lf 5167489035) (lf 864793393975787578) (lf 5167489035) (lf 5167489035)) (node (lf 102816619585683) (lf 8855337975369133785142) (lf 102816619585683) (lf 102816619585683)) (node (lf 102762974726248130400632900) (lf 6936768480020026228744) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 16846348531) (lf 6567806593440074252326) (lf 16846348531) (lf 16846348531))) (node (node (lf 12550627475) (lf 1117015865977405536) (lf 12550627475) (lf 12550627475)) (node (lf 138001528610995) (lf 7600977398250670227520) (lf 138001528610995) (lf 138001528610995)) (node (lf 1728667) (lf 6936741460621285212172) (lf 1728667) (lf 1728667)) (node (lf 1144052310303654074) (lf 8707664940288851722288) (lf 1144052310303654074) (lf 1144052310303654074))) (node (node (lf 57727649128485) (lf 837764092583591980) (lf 57727649128485) (lf 57727649128485)) (node (lf 12953526449) (lf 950356287525617672) (lf 12953526449) (lf 12953526449)) (node (lf 15369543845) (lf 828755799454334990) (lf 15369543845) (lf 15369543845)) (node (lf 3359031) (lf 1071984267011932264) (lf 3359031) (lf 3359031)))) (node (node (node (lf 11074084997) (lf 3383707) (lf 11074084997) (lf 11074084997)) (node (lf 8707709976289488486540) (lf 927847081589604398) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 121509793800333) (lf 15571083368) (lf 121509793800333) (lf 121509793800333)) (node (lf 1067481769849749676) (lf 6567806592340562624548) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 9597698182) (lf 1116994973108994106) (lf 9597698182) (lf 9597698182)) (node (lf 7852236821) (lf 8855446061760190873654) (lf 7852236821) (lf 7852236821)) (node (lf 1540295949653000262) (lf 8707709954294892953608) (lf 1540295949653000262) (lf 1540295949653000262)) (node (lf 1117027414004498644) (lf 103365233573926) (lf 1117027414004498644) (lf 1117027414004498644))) (node (node (lf 4228079631) (lf 7822194198753371848744) (lf 4228079631) (lf 4228079631)) (node (lf 4094124077) (lf 9372026958916594040896) (lf 4094124077) (lf 4094124077)) (node (lf 1810645) (lf 8707655913298387664908) (lf 1810645) (lf 1810645)) (node (lf 1148555359906676926) (lf 8781505959779352690736) (lf 1148555359906676926) (lf 1148555359906676926))) (node (node (lf 128105521160357) (lf 8855256905078282829868) (lf 128105521160357) (lf 128105521160357)) (node (lf 125908377247941) (lf 950367282910494732) (lf 125908377247941) (lf 125908377247941)) (node (lf 66528037642341) (lf 96766553096206) (lf 66528037642341) (lf 66528037642341)) (node (lf 3227973) (lf 127555966140476) (lf 3227973) (lf 3227973)))) (node (node (node (lf 10134610055) (lf 837764099630121004) (lf 10134610055) (lf 10134610055)) (node (lf 61026049810447) (lf 1144026463994478638) (lf 61026049810447) (lf 61026049810447)) (node (lf 113813078204559) (lf 76974940848136) (lf 113813078204559) (lf 113813078204559)) (node (lf 1080995317913796814) (lf 9002803831672416895012) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 1225023080049508360) (lf 927851485340483656) (lf 1225023080049508360) (lf 1225023080049508360)) (node (lf 135802505322675) (lf 7822320309438543102010) (lf 135802505322675) (lf 135802505322675)) (node (lf 6510288981) (lf 828740406157099020) (lf 6510288981) (lf 6510288981)) (node (lf 17114783975) (lf 96768432144426) (lf 17114783975) (lf 17114783975))) (node (node (lf 1351717) (lf 8264961092519480180776) (lf 1351717) (lf 1351717)) (node (lf 69823350956079) (lf 9372026963314640552008) (lf 69823350956079) (lf 69823350956079)) (node (lf 1892581) (lf 8560136003903971360780) (lf 1892581) (lf 1892581)) (node (lf 3457297) (lf 130853695766576) (lf 3457297) (lf 3457297))) (node (node (lf 90067113590792198824411146) (lf 9150449846254446313516) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 57729259987013) (lf 122607895871524) (lf 57729259987013) (lf 57729259987013)) (node (lf 132506789388489) (lf 1071934784022380558) (lf 132506789388489) (lf 132506789388489)) (node (lf 3359063) (lf 1062977062656868432) (lf 3359063) (lf 3359063)))) (node (node (node (lf 109962438189188) (lf 113260637044782) (lf 109962438189188) (lf 109962438189188)) (node (lf 7583703085) (lf 7084387493895012302902) (lf 7583703085) (lf 7583703085)) (node (lf 53331750395977) (lf 6936714436824497684488) (lf 53331750395977) (lf 53331750395977)) (node (lf 13577312605488242360368) (lf 8707709969688055742500) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 14295408773) (lf 1144026468625399884) (lf 14295408773) (lf 14295408773)) (node (lf 136352328261800) (lf 8265096210403906191418) (lf 136352328261800) (lf 136352328261800)) (node (lf 761931) (lf 6567779557548658819084) (lf 761931) (lf 761931)) (node (lf 1121531563521933528) (lf 9002857878166480322602) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 127005875314855) (lf 9150485872852442087464) (lf 127005875314855) (lf 127005875314855)) (node (lf 139650796044470) (lf 9371954909019137376334) (lf 139650796044470) (lf 139650796044470)) (node (lf 7047258181) (lf 130851279847436) (lf 7047258181) (lf 7047258181)) (node (lf 3195173) (lf 103366441697340) (lf 3195173) (lf 3195173))) (node (node (lf 33538124898341) (lf 9150512896649229615148) (lf 33538124898341) (lf 33538124898341)) (node (lf 1044953874296258756) (lf 116010826203184) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 7449960491) (lf 6494019607249497178132) (lf 7449960491) (lf 7449960491)) (lf 3342691))))))
set_option maxRecDepth 524288 in
private def p30074 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x13f42f38706a27f1c3426f9133227b1fac89dc83f107944de353910ca2571b441ad8730a2530dac49851218a7e0474890912d128214bc38686b70d6a44ac275854f0fd61fbc41f88270ee21f3441e8769226624cc0878071127244dc2839128a2671b441b68730a25344cc2a2893d08f602e48948458a2670dc4249884b109a44cc17786d909ee44e62eb8706a26f050c1b78930a26b14bc3938833106a1fb48935121a25a2504353893706824482899c4090af2149c308832ea2630d7c498512da25a052c49b512d8d4e0d04898512b8d4e212c4268335223224fc8958941024e052c49b834f225a251c898c70d06c20e1c897c7ad0f5e20fc41a87711066050c2818726a25b14dc2a186b509ee1b5438c873b0e7a43f41bb85a905ea1c1a895c4eb0a5e0cd4353854f0fda1fcc41a87f510661ed4393870b0e1a1c444a389350a8e1b541a48937070e0d4439e51298c9624c2893c4eb0a9d44963989123907a20fc3d68386a2430d84885c52f21de442c41984b7106a1fb42a7511f822e1c4414c836306161e9c41a8773028544761e78406a23720d441951198d4e445e27284910a6603ec884510d89ca1244295910ca22b0d54889c1170285443607d910ca2231f6c3fa88390e4d1f163eb88350f89443e393902509bd1f6641387d8a21b128c81484dea2171c348778731106620d4420510989460434883c7d7106a1d9a882c7190daa151c1b9873ca2071c9c2a79025a04a20ca880c6d50a8e17442bc87170c9e1cea87fc0b901c543f624986b70c1215e287dc5090e4d43e63fa8778a1ef1fcc3fa8828a1eb0e1c879c77121e320fc3d650ef8e1a1c9a876c4f70e05058e01c8162a1d713d429f84aea1d314f41da84aea1cf13c408745b9811a41322dbc5b90b6e136a872c60d0cb9438e38c86e10e79207e0ac85b9103d43862b9856900b6062286fc82921bb1fd43b650db8b1a17c204bc0970a4d43662d481d0a1af13f426d50d58c0642d2869c60703d943462b78638a19f1a1c2c685af036217c2866c15d05ba16bc0d881869023057440850cb8c020902864c5ff04be021c0f150c78b5e06c484450c580be136a81cc4c5098e40e2861c5a90cb94306043825903c542fe04981eea17b1e3c3be50bb82ba1a7415450b982ba1a8c15447c18fd21f0285bc7870ef942d621d84430a4d42ce1e88406a16316ac2bc50af87260a52856c3d3004542ae04280a4a153057400a82a883bf092404381de9ff717fc7fd41df829e07dc0ef50a78cce18da852c6670be1428e27a84daa05b1a042f9481f80ce062a384c04b20591c0638084c70e11201640f8804a143180431c411f8242047c011509f8e6e197284ec83f1041426e3c9874920951d163a280068e8f1d1c00350998b3218e284bc60f0a4d425640f880c87930e9422083c88b130e8c2c4849d07653ff60ab8ffca12710f421b85268edf043c3a8c7510edd4246290844a82df055c2c9816ea11f1664846c15702dd422e1d283c8a11301840c45087830a061c009856903e542162ce816b82ae05aa828c15720a1204607690568e9f1d3c4084787905a1e1a3c5c157009a167c0b747498e921e2a3ffc55d0e9e1ffa841c5fd03c1420631b907f8c06181429341398272149a83ec5790046060c2bc80230dc641ee08282e882e3055c2ce869d02e2003415450798d3a1aea83bc7890f2320bc3c85069834a055c83b816d0abe158483450778012002c0c4856903dd41d630381eea0e70474196507182ae05c2837c3a5009a167c1e2506d874a01342cf83c6a0d7055c2c9816a8f1f20b43c750698312004c0f7444f89920ba2224c44f0a221122833c3a50792008c2a084130895419600a8100a0c740ac09e5061814a203c3abc7e90ead417e27a905d8a7e12c282dc75520b3207c3df50578d3a0aaa0b4c15702d141560ab804d0b3e05b23c0c81f0f01414e308809903e141462ce869d055600340b8504f8ea60292826c60d03dd19063c7882d101518f631e85610c81412e0a9805504b205e2824c75b018f20fc3b840c5818a004c06350478d3a1afa822c15d02320474155504380a616940bc50418bde06ec2c68240a07f130c260811b207b0264293503b8d3a163c35c40918986130404880950a4d40e62a1873b0a42119281bc0fb135117e640e87c88bef17e42af85f6a06b09e413889dca067150c24984f309b540862a19020977b183432f4bbb97762ef426d50318c1e07ba7ced0310cf619e47ce50319e4e19d479446e589b6149c34f85790e2e1b92817c33108131c7438d8578880710242628402a05b0e94255859b0791182e0ab859f02e1182630586090a4d40ae08c811b004540a63f69027906a1f5a812c8350fd9407627c8543203a14442aa50238a8a0f3c810c40f08cd407e2a183cf08d540761e7854308cd406e38c873ea033150c29c8554a02f103c22246638c1a07ca330c6630ad2198280ac10f20271dc441f8764a0231b841bd500f8e6240363bc87f5108d0cae0f581ef023a183c308852686530cac2928328a017168c2ff864ca013163c2f74337866e0e1a803c2990595401627886eca00719bc3358fba89bf137c295854e885f14b4242842ea003123c7ffc4eb0aa1152e2968485011f13ac2a5408b8116023c2934ffd809205c27fdc15304ba0c140f04ff981da0aa27fbc14f02c5) (ReplayFast.packedGroup 6 0x1daa3dcc7f50fb51d8e3dc87628f9b20fc3e6479982b641d21b5c36b0f31456e37f91752201455e8c087b093f711ec4fd50e9896e0b32256c49309593aa624990e88b9317242768073079a11dc1f64e9d8f6e0e3240dc81d1035364e36b85d10dfd24de74e8d9304be3aa2419c2731d491e660ba82cc8ee320743cc43578dda0b8e1718832866f0cdc0a5893706ae456a23fc355222a11fc3b850e386aa0e1c8799114928f09d405b916f07111da688d87ae86af1da41ab8947066e150c8c44357866e052c1ab494586ce46aa4a0c4f1234d0d5e1ab8945126e24d63648361236611fe41f87ad08fd0cde4a08357128a13a4297854f0fd620fc3b8833722ae24d2498c0f502150cde49889470ed2151c19b837521c524c64a08357128a13a436489310ef30dbc05b91b3028e20fc3bc87eb0fea153c42385010e6146de2a39188a263103c293433786ae25144a08937066e24d419c87110d5a24ca19bc7692262151c19b90e2a263251c4a0893722620d5c4a286c909d245ea8dad19b0dd90cde49b876906a246d44a38377126a24c408b80b7028a0cdc3b851b592820d5c4a284e906a21b248bdc52f0e1a45ea8d9c771107a050c2848730a36313c435691a6a35f437c37642e3906a208a170c2e109b20b8a8d6c7110d5a452a8c7d18f0dd146ae8078142a353144c28a832ca343124435584a2a3130ddc8714337907e1eb419b5103a2ba050a425c84b071124fe33487229273409c411493389d21fce29791028ed346241ab894512661b340a5894109d214bc8d0854f0fe61fbc3fa882710521da4376810f0d4e1aac038893f1272417e249905ea34324cc1ab894509e21b3407a91a1234f043486f9004a34b0b2c18587a10f4f20d43d351a3807602ca84ed09d05951e7e41f879ea3430d5c3568944a33f20844128829107e209c3fa87710fde1db40a3855101a2043a84ed09d0f3d1f7e89d8820897f20fc3ef84bea33b1b6c36f8578a3130d5c17e9188a3370afc086505d892641728ccc5092265465e2a184f90aa91ede3dc87b6a32b1abc37647d1903a1f428c9c071021d46268c48936a3231ab437650078d9a401a8bdc731227a153a8b1c4ed0b861bc28a7c36f229d44a624b8526a21716bc2f944758932124c0804357a2520d5c38085bd2216052c4a084eb08ea24cc36c870309ee13f48b1893f127201f43f780710916209c66c87c70ed20fbc24e810a88eb442c0a5894108ea45ec4a3518f897a0fb28c6c6d90e05462e3869132a24344843d6477b8f721dea8c4c931051e09d4797512988ea251c88582ef12661b440a589410e1a14bc89387eb107e20f48948730a2f70db48bd5187857a39aa3d1c8270f45461608691838fde46064138768a2ff1b5c8bec6d30af145ee23a8947127a44cc41e8847107e1fd43f587792257449c2818142a21724dc23a894706c20d5c3868341070e1eb43d787b10f6a20fc41a88270fea20f488588330ed21fcc39885030e4e12dc89386b3021a250449f80f509f6448e29d9170a1eb43d40a15119906a20cc39450f1852e0cb24a1c7ad0f6a20fc3fa87710fe6050c281854e927b1424280893b82864534893435b86b6448c895484ba1e220f21c2c7ad070911fe1a0838688eb0d5c36a9119126e441449a847f1276212c38184c509ee13ec27e893f128224e42958475011e1fac41f877122ad11d62a3848908ea250c49e840f22f3195c232447fa23224dc88289350daa0d5c0a589410a5a24c442587030e02137423f9153822e15343f5883f06ca442a425d119126e441436a82ef126624d42a3884b07360e5439e871522a511fe241847f1286179c49c514da29a1dc28bbc7170e2a15e28bac4970e2a1a928a2c779228a0e22258c4930a7a12c28b9c6b3221945c624984b0895b0ed4256516f8f6a43e40a2516d8b1a18e28b5c0f5021945a624984aca2cf1fd43f95165a026043203fc3d309b501f603e800900fd458e27b84fb09fa24fc4a089390a564586245808ea233446438c915b926a0ce41aa91150ee220fc3d6915b071144062ee9100a2331b542a3873d06a2456c88c915d8ee220fc3d6838aa05b16a42c6902ca23344640a3515b84ea24c288cc0b71261213614c8f7286af0d5c4a38547109a250427d9119127e14dc2aa484d8a5e13ac2a787eb0fda1fcc41f88350fea1dc441987b522ba1a9c1ab8947109a24dc8ad85470daa250c39e83511262457e13b838aa2bb213449b8357128e1b542a386a722b61cf439d83510cae24c449e80bd028d456e38587190e4e0ce449a484d86ae251c36a854710962134882893522b61d0439d8351072e1a6c08b81430ee2052c41f89410fd640044a186910b1e44028adc357128e441449a814b1282455c3b8883f0fd640044a18657127a456623d8ffea2af045c0a1836512614556383858f0d81454e1638363054e0cf414c8f6ea2a3193c3298578a21f0d04887514f8c8e1cca8a6c83f0fd5452e19e8726a26f153c896c7eb224320fc885c77102850d5e89089350d4e0cf489b893706ae442c8968940a26f448449a833d0e261a9c0a5913512814486890893f226e24dc1b086a70fad442627284912211452626f9147870e1fcc8a2c7f50f69450e1a090ee8faf124427280fb021a1d943b3883f106a1dc43eb81430a06128a89bd121127e052c89b8940a283)) (q (ReplayFast.packedGroup 6 0x1b543835265800e1b2c36387fea4c745342a652618daa1cea92fc2a10d49497636891f88bc7178c2bc525b8b3e422a92cc3632225495e322925588b2141c0a0500786c6401a929c05b0399494626a846ca49f0d9c0a1524d808e0f12925c6a31ff11ee63dc87228f9f46043e752498ea220ea923c0890165479e8f384a2a48b03ec8f39232a48710cc920c5050e4548fe3f6923da04e48ce2999232a47713bc087523980e2473291bc04100f148d627a86b7077645a2919c0fb0d66128a918d181021947c608b91f0a45f015c03c522d8172473a915c7190e7948a639e873b06a2190c0a38459241b1f443bb407f80be01fa8f7c0fb2211466627580fb23dd0fb62de83eca31f010401d8448a20f441c08449e1811602ca4efc0c72276276e8cc917893b31abc07d894093af15e44eac4150ca211923f4d17513aa1fa44eb848100e2053429d89d713aa155466684f313b60eb4409d18f1fb51fa68ba89d5029a204c29d920113be406426284f3241a11dc4ec840f0fd2119487c86430cae211c4f0870d0d921cba906c9df241a276a8e8c3270a4d403e05b836f201e051a8bad1d902991f7e89987df2009420e01e80789027053440989db1bc313cc84149dd8e32149a409c14d13ba204c246848713aa476c4eb4813829a277491091d113be1aac29984e5093614ec4ee91db13aa01c42e188130f8a0eac9078de100ae030403c840f201300ec2234de193ba277c4ea85c322ea37846ed858f201215ac35c47c587de1f1424f520f8152483a913c09320991f3e3ba87cf239d48960879223a1be4012910c14d243f14ec900521d86da4814899521ba33a1cea90cc03b0166004c03c52178c2a19f290ac6c90e61484e3048461083148461e78466a41f104c22347e5879a115a2e5c5cb0fca200a8e8c9d70c7a47428c7c041078526862e1918e9027268414988131949483635586bd1fd5482e2ca8638a4130eac24f52078822149a821c105208548164239203a1f2051a900c4fb0aa947fe06387eb0a9d40a626f9029093d47f63f580c7028147ee36491f98e1a1cc28fbc61d0cf947d62cd83c48d87103c23246bd8d86158c35e51f38d5614cc88451f18e260d8c8d551ef8a561aac2a69029094547b6304865ea3d71d2c3f351e98dc21cf28f3d107021541ee0be907a87d31ff41f491e307561a9c25951e58d5640128f0d1e1021d182e026860aa3c346048f051e38b861bca8f0c7ef0aa11bc606387eb0aa10fa63e387fd0b860fa425e86f088ab103422a51bf8e1a453a8a9c3cf07fd443e01e8041095d43f608290d380ba136a860c3bf22d1421e2ca85970dfe13541ff50838a6e1552833c6150e45410e0818022a083012c83350358d6a43f241fd0410bed172623b85c8906b14bc887432b82b60caa1b5c6d106d520be2759152905b01143054827857e46fa0b1c58b02c520960ad9086903b056c869481782a24302409c275206920260cd90428feb054c841429d82aa0a720bcc15102f105de0a8817683c7054c0f141e582a607920f0c15303c10ebe1d183ae87630e8c1d843b387460eca251c4910945127e248849e8fc71fd43f147618fea1d823f2c82f0fc91d1e41787468f7b20bc3de477f905e1dfa3afc81d0ebd1ff641388248e9b20d43a647cb906a1f2a3cec8350f391f8641f87e08f2f20fc3cb47ab8f56205a3fdc7ab10111f0e3d587c28abb20b42ae4745905a1d123fcc82d102515763fc855c8fcf1ff42ae47e58ff61572285c7e70a151f8e3f2850a8fc31f84285474d8fc6142a003c74d000d477e36489458e26045c4a251dd8b4a05ee0a8817aa1d7006c15544ad89ea14f425650058d9a40122c4c49321d500de01b8588a193054c86450bf82b642fa844c159211116e60ad85b8a08f1674823505782ba415a818c15b2061406e2a3901a8cc7056c33143c1874a0f021e3c3a5078d1a9624b86a481e71264079416d82ae05b20c5c159031506360ac818c83d7056c0f545558a8615520c4c1590311061e0ac8186830b05640c244b3892612ca257c493095d10661d4841887870e941e143c5874a0f12233c54508cd0f6e1d383da83e7056c0f941ed82b607b20f8c15b03e107be0ad81ee88d3151423444658a8a1192235c54508d511b62a2846c8e87151c3a1473b8a8e1cea39fc5470e7d0aae0ae82aa855b057415642a982ba0aa2152c15d05490a9e0ae82a69ff305747fc473d8a8e1cf23a0c5470e81431e0ac90c6a0a7056c8295069843e41a28edc4f920311fa62a19021081e02d423281470cae1fa44f051d98a76465a8ebc5c500de13c48eb876d90521fd43b6810ea3af1ab437951d58eca043a8e9c00b0181474630e8fe6a39f05042838456a39b13ac0879183011d472e275876f09bd4726207844a8edf1dbc3fb51c780de04228e2c7df0dd9470e01d8076a36703ec8d951c18a8a0f3c26d51bf858239b284ac7a70ee519fe141867e8f7f42543df47b98f7220e23e4c81d097a1f241f642e385c61c9a8dec10f21be1bc28ddd181021d1f1e41387c6a373455c087483d907e20f43985137a26e12dc8d545c980e61722250c491094146ce35791088b931724071875d8f8e209c3ae51a78daa1c0a3f4c36f13411d2e00387e90e9541360ad904ca31301bc087517986da050a8bac0b7134145be1b48142a0eb0f3c8bc47db8bf2) (ReplayFast.packedGroup 6 0x1d943b390dd097e409c414849f07be1bba4dac797252a26d44f389bf8a5e40a24dac9bf13fe26d2814c48b247126d696c92eb091627b481b89b493ff0d2408e83730e32406c197864f03de004c005807925364bbc66687eb00e2031c4da917913451e5e94a87971402282c4edc53323651e5e4ff89bb140614bc4ed89cb0f2e153a4ffc9bf13b64b6423d9029066e0a342f586910cae27244ff89b9206f0d8c8cf91e4a05301bc8e549db869204741b9871920361cf4197832d0c9e1b6c0f7801b055126fe4df8a0f23ca43dc26f49c183ae4a548aa902913821fa44ed8a01140e280c2979037226e272a4edc7e903ae4a548aa902913824b9c29589db206e44fc962923f22c14b1689b89c4a27f14ac4f789d309164b2281bc2ef06920dc41d0826d051a0cdc03e806f258a44fc24591610fde1fdc8c087630216038c05b9036a27f44fc4d152c593de26c42459161016e48f63fb876301c544fe1b78cc893b74b944f549c1a27e4b9c3f4852b25ba122c038916113821fac3fb80c70ec648f44ed89c3252f44dc4d9523d8fd20d2491e9297258e0e8294bc26d258a038a91ed17925bd40a68aa87e903ae40a417786d92282280c50486d905de14ac91e9141142244dc4e7523d8db20bbc27e834906e21c1c8a083a10bda0a428f3c36f225940a68aa9295205244fe50089bb140e421e368836d22f540a627e91550fd24a540eb9029141228342f38533210e4a5c4e691410e024a8426a86a70ee6409c24f83ab07fd421e2999295210d40a627e81d70fd214ac89f85e7252e450438084d50d4e0ffc1d59028a10f179c27e8349023a421c8a08701099a134c26a86d70d4e0ffc20383a50b360104035908b23ce150407a813d088210e43498527051a4b6c20450878bce13f41ca839f05e61a443498601210e18fc91e86ff1b26135436983ff080e0e941dc857925b7005c03b523d8d821a6c34e832ca27f284489f89bea2ab1fa494a81d7247a0dd48aa910525b628044f389cb0a5e122c95f52db8daa1d0497392d92537122c23d929aa5b348fc977529b93d6195c4f251558daa0dd439e871509fa455291ec7e9252a075c94d87e9220a48f450089e71376272c29792e924b148f63f49105247a26f44da89b30a56122c96d523d8fd2441496c923d25d54b6696c923da4b248f43b952ef8a561532976c65708c94bae4e2848b13994b664e6853309be1fac06392d8a5d3031c3f59160a5374a5494d86d51402280c297914113820e544fd86570e814a6e36a929b137e4a5c8a0529b89fa441436a929722821c1c4e785ed24b20cdc8ddc77500de46ea94bc2f3252e0cda0ebc7e902964a6c94a8a0103ae4b9e4f492e580e249128aac2ef0dc245548d352e3a01e26aa970c279016e038a96fd13f13614b764da913f13dd4b6696c89b325b720bc4ce52d9a2f24b5e92c899ea537075c94a929aa5ab0a7c01152a785de1cf43a091a70e0e1c5c38a85a90b1e15e294dd29913ce14bc247923893b744ec06389db24b2274a947c7150d8145e61b4912d816e051a4ecd1770e7527061799293066d1e5e1b1811722591de650386c90ef109a6308809903dd075e94784fd252a1fa44ec81d71402282c35586bd1f51075e94a928f0fd227640eb84fd20021fac3f687ef2276409c88d87fd04d24a6c503852f0d5a4aca134d2331409075e3f484c9098e27041ba82e902e64a64297848f20021fac3cb89a9105e02dc13c89cb0692047438c832f0e86075c3218268938313f44e089bb140a40043f7903f8ffa4a724e0c4fd207e137c3f580c72536270492c89d0a07f1fa427e848f23321c6426383730e86190c1a4811d065e137c24787f1103640fc2a089f70c3a4a9c33e503f8c1a40fc0f7510981f6043488487650a06031c8bc52d38f4a1e8c87c92d19086276a89bc11706ce1c4c89b52cf808a41c2966c6c90dd94b2e2b081ee8ef31de44d452c9905e26c2963c351028e4b1605b899ca5871654960c6010af14aee87b9004a51f1fa494a89d9222e28042979001091e1fac3f687ef2276446c3fe92c122964a3c95d89caa5831a9c3568a05234e281c8c5918d13754aee8db92c0a51f26ec947918b200a0cdc50392bb14094b0650391bf13514afe41789a8a2971c448a552bd8d6647ba95dc5ed24cd4ae63f387c1075d4ade2f283b707fd4ad638c832c8edb01bc3b692b0a5671c3436487230dd219a439752b18b8a1bca957c0b924a94ab62f68706a557037c0a0809d022204f2954c0b902814a9e13c89aea54b150429352a386ea45dc39e52a1822e493a86ac4110a82111c222812521a94a7e0ce8f2ea52b13942758a0093b34a544ec8a0120021fbc3fe9181021e01bc19b82ed13764a76356900493b34a541cf86e70d7a1abc7b08283066e0bb494d89bd0d9a276294dc48f23314a5694a8a0b140a4a6691f84dea52b0bcc19b9295091e280494bc6b300de03ec29991e6a52b0bcc19b928f222f1acc88b529380de4732948c7c30f094a3e500928d80de4a2e29791cca513196c32c8578a50f165c1e252858e221f82941c05701854a062b586baa4ff104c226527da2ce153a93dc69b0d7549e638c8742a4ef13542035275879e1192282c5050865490630e9241085949ce32b873aa4e3011c1e1526f8a46112a936c3c70b2e112a935c061031949a61e6922ca4cf))) (q (q (ReplayFast.packedGroup 6 0x68c5ce46418c8243229e8c5b5030d4f3e0308184a7870d749e153cd86de2b629e5c0b914c94f2605c8a3ea78f17ec31353c586c20db450b53c38a8e0d541b08a38a783114c80553bf80b606129dec05b277716bc0c453b986de0da44b051f18da247c29dbc52f226d4ed62a38a2906ce291a9d9c053273d4ec61b18ad8a75f15840f953ad835e016c2da8188a757151c1bd417b80a605ea9d4c5450a8e19825e8c54501b62f429d3c5ff03c54e9633893a38b46173202ac05504ca4e7a9d0c25b273f169c0bc539d817229a29cdc66727114e66825907721914e5e0498662931311ec247898897a303145e8539588f615429c9c4bd0e614e462e687fb8ff61e32844c5b521114e3e0158ff6a71b181c11190bea71700c47fb4f658c961cca70ece1d1ce20ad47b253898c0218da9c3c65507aa11929c2c53d081e18bc1df8444a7070fec2c88041078d4e062c685950dfd4dfe2738550a6fb1504058813ca6f734d472a821b1e6d4de60f681f3011a090a7c9c0410b220fec1e24ee39f2a3c9433b8f929d3f07cc11d424782b605640ae82471dc63a7c1268ecaa6ef0f742f753758b724dce9b98f3d1cc2085c6a25373a6e63a0c1068d66a6e7082c1088d0c9cb7396c77c8e7d03ee3cd272dce5b03f2082c7244e5b9cb607fc76b5367a6ce393c69782171e014d9e9b3820503fe34329b3d3671d053c769b98f1d1a3e080c6814f1d84123c729b9cd611cfe080477d5371a6e2081410b8e4aa6e334a40ff8d08a6df08247da50db8d02436a9b6c91f0b86238a9b5c017003246729b4c59902d93c0e1838f02a6cf359c1008f00a6cb39ec6ae820d1e653c7610d8e429d2b4bac17d4e5f83ee07f40fd8e631ece4bd46a34e4d9c9a3a540fe8e5e9a17342c74a82151cbd3abe15b8e329d43398468682151d2d399e30681ec9ca306e40b44e3f9c7e394478f81f71ccd39460fe82031ca138fe7728ecb041e38fa123ceaf048e095c7504eaf9e3a091475753638b323ff2708cf6b1c220b047314cffa6c633fc0fb8d30a6c708040fd8e50a6c3346c765820d1c7d4d7e2cc816aa4d716d4935535d88b24d6e27f854ca6b303d499d53578e7e1d0436f9176a6ab17ac88e53538a5a15328f0c48b00e247829a8c04909654d3e024804d095d4d362b685710cbd488e2b0865e93cf279c2a74ea989ea12b475486a701ea488a9a5c4f522391f6e27885c300e2043c3ed83eea69313c408653478b2a1aea9a2c70d201d4b9e15386a325cd4d0e35d859b095d4d062898515065d4cfe13c8f40a67b105c011533b89ea3aa299cc1ef0c1a181c34740438086011c257524b865e492c1945337a33a1d0297ac04525e94cd604480c2a667195c34853318e46028c282513fa27e0ec2997cf5101aa35d2995c7fb0f094bc62908444a5d74cac97892eb221b1abc88646bf8ade1afa975c39505e61af499584f125e20bb41cd92eaa65b01c466651b58a9e1fbc3fe918123694bae356852f0a9e3f1c3f7833d0ffa1bb436286cd25d61cf438c8a86a6574bc40a582f305da445c55d852f25f229bc8ff9178a6531b448bd511f867a447a993c2b305954bc60a582f325e24c9688b8b86a6474a441d752f182960bb497889db156e401c57f52f182960bb417989db0d7a4bc41b986ad156e3f641b48a6aa44713c4911810ca643083410d8e0ca63f103422c531d8d4e2502803d0070f4a496298dc5210e7d4c6630e87110e514c5e03584009edf0a641b1833d1edd1e9687c87a4a06f40dc0a453158d5a1c4419e8932a223444425153138e2e1d0a988c7810ea91f6627285330d6648cc3ec883722954c3e3128728a58f1ab49635309a6124c449878ecf042e3462988c1f7041a082c68f530f83fe080469a5309a612395467e82051c794c269848cfb0422390a986c1f7041e082c77d530b83fe080c79b530983f607e4681530783ee083469653059e76350c1028edca0cb0024832530380924c062ce9070a5ff0dbc1b38a14a5fb002c00d8100a2cb45940a152fb8b5a16ac26d52f989d62e1a97bc15303ee058a96dc1ff04163b7a8c3d2db25ee461c7b952f785660adc74152db9d364b6c7e352f58b3208e483844a1875a1282979c36d06de287a978cb89156e1f7e38686ad0fbd4bbe35691c58e1a471439852eb8d921b3455e50f78dda43dc2a652e98d921b3456152e78d421cf2972c4f124614aee27892baa5c71a747fc52df865a40c419452dd845a1e6296dc2af1ef54b660f48578a59301c457352c786ae46b2962c48f011d250e1ac8943070d4afe08e92b4a57714bc35692bb0a9d0ef61de80ff0b114a6e26285548ef31de41ff529985de1b648a0529580de0cda91fc4fd0bce0ffa8e5d11b0ee5470e0058078a31b0bbc8c640078f86001a8cfc3710741455613c80e2a27f15743dd50998c0e42620ebc7e90296075a81bd20d08b527fe288855493f702340f749e793be1faa4e0c2cb0f3e1d924dac05b23851e5e242848b13c51de6020908a87bf0ea429341d7a52a27040eb83df141a282c364870d25c50f7e94c87791409075e4e087e9252a075c1ef86e10fd20dd43cb8a09236e1d044e6865713fa26ac06280b906ca375a3cbc6e106ea4a64501852f236e1d044e5865713f64afa377c2ed097f0a341d043dfa52a1e5c4da8a01137a27a450584910a661b3403886ab021e) (ReplayFast.packedGroup 6 0x1b9c35e8e951f51511e1ba83a0a88b18ac2bc5443898e113a929d25300f151062a383730e32406c49485270c9e195c20c543ba22650ec0a3543f960a20bc538543d816e09c4070543b816e28e2a1ac37307412ce6274918288bb117459c854b0fde1ff43f6911b09d214b495d8a970d5a46b43768ad50d9246dc59f5431a236409c29a84e30d56127ca1a8490a62745e451a492b8b3a1aea22ec45d09e224ac5c986c925de0dbc539492ba6262afc49591b7160d24ae29a91ad125620c2989c6ad0d9a401c8028b0710420d2408e879f2276462c5c9871906e60cb414b82cb06d229ca495c0c71256444a4bed389262618da495c36514e51176a1884e90a6a153c3f7918122d61172494c5470e3240f4197445d8a6a13a42a787ed223625f43f787fd08ba24a429a86ad235a1bb43648b0e925314d4274854f0fda446c4be87ef23021ff43f587cd018e0474a1d943d0a7e04f405680a70d5a124c274810f0dda1b1425e86c9125224ac2428071208648b45af8b8109ea4702a1ec4e90a6a1b9c35e86ad1f8e46cc8da86c9171950ee29a84e90a9e1fbc3fe841b0c7a50ec50886ad259950ee31283451f8525f619a8349069a25f44e786ad28731894392497d8a6a46b222ec53509d2153c3f6911b235a14d4274854f0fde4604a1c845d05da46dc9fa896a88bb14fc24986e106ea151c29a84e90a9e1fbc8c087fd0fd61f3406387ed0836117445e88bb0d5a12149fa86ed0dd6043c998896b097a16f40358071139e41ec143922d03aa074c5718af902ce05940bf84f520c645dc8e0808b2085117629f84930dc2151c08e8719257e49e409e832f0a4e057414f860d011a0ea420c845d03de02b4011904320f6428c08793f500e225f2a1cd1b723662c02a1bc36f14d950d62108722a86314d4274854f0fde1ff4a1894338d9a4642a18c53509d2153c3f787fd0fda446c35691ad0dda2a2c36286c9158e50be1b9922aa663446c3e585350c4a4cc2a16d27b0d760a84196542ba0de12caa14c1d90619460e0869183224d509e1ac8355151d251e08b8339128d50961a0838721ea1ebc284911b06821ab4393531f8c924c7a3b4c7690711508e004800b017d508627c911ca2bb02dc1ae915d028d507e20680b90282483422b541d8ed20e32a0dc36121ea14248925419821a45943b28509227644caa0bc11706aa440a282c53506860e343d787cb22361ca4280c5010a0946ce29891b2a82b03f407f8022907b1b241b0838b22061eb4284883ca8271ab430e8724a8234854a07c509028546f627891bca81b17542f091769b9f397497f8ed89b1b373c6c681ff1b4d3c560f8856120e13b761d3849509b539367268edd041e07dc78a4edd9eb6080c76e540b9a8612746774f09a81608540fd8f08a8173d1c1048ed29f5b15842b485f499d733d4675820f19dd3eae0ae815905cd3cc6266849705560b9a705cf311e7612747054e259c4a3eac24e8faca813101c20085912115465602b803b00f50c1e7888f77060e3ee25e7c4e323292f365e78bcd09b5124624885310e991bae37584b70de54a1608b92849fc3138c7f046bf8ac21afa7cec6e10db60aa2250c53109413b8e7ce8ee2a63314d498c524589ca49129fac4f1231148962789224a56313c495852138a22484a8f1c4e723c520d63598834928f0d744a353d385e64fd25e8c0cf17a14f161b793c4a76b4f4c9da530b807a01da97fc1f726154be627892f8a4670db497f472b8b361caa4dac1af1369436e2d490da9ca300fc728520f8a82483a83ac4e52465058e2a39074829f053c0b15407844620725fcc6a10ade15ac32f86a30e851ea62798bf886170c2c3d490f925414cf6235846907ae4cf2a02c6df0db645dc8a8873ea147124c85154038a4e484e04a921286af1b241ab90eea2ab01c48aa53fb874a15d42b2853f27f5500619c9318a7ff3c3c7a681f91f6944463599110a56b0d2408e837325694ff6279853722d14fee35d91689fc31aac2514fdf9fbe3d2c3368fe0a7f3197423653f7837205b29b6d36d12354fd614685e903a54fce0af8f1d04324dc2190c3210a4d4fc69f78eef041e3b329f7c1f704063ca29bcd37904794fb66998d5303fa34729f5c3a9074e4bb291fc3a5074e48fa9f4c1bb27c147de27b8f698a7e12ba73ac4f7095d30b67b48e75055e3e0a3dcd3890c6e180c39d44a38a661ee42514c05890e47da5fcc537095d1cae25583c68bc717642f1467d84fe19f2392c7250a021caa33ec61f0cf92fd62a28be3817202dc4d34bdb90921cca5ebcbdb17c62fe41058bd697c707e45f14bdb980a2f6c0ff8bf49827002400980b297d330b45f4820b0432304a5f4cbdb04262fa21e4c0470b2e0f229f3c0b914c54f960f581ed00164f92622cc45186a08645f653d982ba056c19852dd811a4b72404c5450a8e150c5bf848b169d1a96352857882a305444044b9d973a4f625f1c1f717c530b66168c05041e2f8a9b4c04526d14f962b0816ca7c702340f553e18b2601140b653df9802085460f53dd8b5e061a9edc37d06594f5e2d782d7030d2ff660b8bc703f62ff25f2c593038200fc0b64ba7836a4f5a5cecb9d174e06745f24b9d833e2e729eccbdb174206846074bef86ce29fa5efcc0117de06445ef53d78b5e016c0c553d58bfa078a9e9d3c306de151c1b28ad8973b)) (q (ReplayFast.packedGroup 6 0x24860a5892512420e0420d86e7027e1874a2a945b25d60e6c1ca86ad1fea2abc31e8fd91f8e38cc17d82bb05623a6c7bd92f50452166482282d5027a1ee49a092c8a8b75154a245459846618f2a2bcf85057639da081c2e105d2040c15554558dce249435e545384421862a0cc59b008e422a924c6e70d7924960a58924a0f31c443868b0e924b0e0409f861d124a106c490941924923f0c1cf8f5d0c3a38bc37382b11ef241e43568ff4a0f341e42c78fef0cf63f9aa28c831018e444aa20c2350c7950664928381027e1874490841b24923e9a9aac4c30a4d492629f84930dce2abc8c286370d761814301905d20be12cc261906f0a4e41148c351b18d3a24aa8c2c5950b2e12ca557c5630ade18da492c381027e1874490841b069a18f41cd8fa692430e04333845d829604fa0afc4f526a904fe09f845d02bd1ffe1b692ee82bf49240af47e18b3241c23cdc36d2831188e36691b082bf04fc22e815e8c330234059445d89d203d48c2854a858b079c197415f827e117420d87e1069204740af942f099a04bca20415f88ba057c09f429d8c4a0d14392415f81ea2abc3f0853506920c0427880f5124a248453b86ad016e04344a087650ece1b2c36380c70f3a446c0a0850902261c8c30a86230c4a186450687ff05161e6c14e82c502be04ac12152d58b3a423257bd1f317111f8607a812d0fc214d427892d506ae2a2451983750dc20bb408680b70e8225a43b5865700de09cc3af8af708e6038a1abc4f106ad4b5696a943f9f0e0cf454447e181ea1f84557c6c923611f8629a8b0b0fc22aba964d2c906ce0dbc51952c9a5922c2a977c6c925dd0d5e8d6883921ba043209fc357027e492622e943f2491513e29f942ba0be50aaa26c0c722f1512e1b48a76a87f04741a482c708361b9ca1f942f099a510429f8e950d7a51263568fa8a87f1f7c35690051042031c8bc8a76a5a31dd496851cd8cae4732a18cf011dbe082c72753438eea46049fa533387ae11b2924d0070d5a401441080c722f228ca3f1c53f0a4d17267288e8286af04fc22e83570a6a1f8c2e4833506922abc1ba86e10e7a1c2c29a84f10d5a1c9c4188839018e4374087807115c22a145264aaf89e22abc36491df26662b82557c4f116162d6c03891ad2492043a2e4c7e30b922abc38686c909e2403c526933380e21ab48d7d1af021d494e29f9211a6864172557c4f116b62abc24080710a7e043c3b2876b018e1d7c95580b714ed17261ba86e1236e1d04377865700fa03142e4833d198646667dc8c4981a237422e4cae112d228cc57b8273016e17223f1c6e70fc646648ef87e124a6312437386bd0d5a0e6c7d447e18e22045c29a84f1235a4b1c41884bb018e1f840a0840b081a02d49088b7ea4a71b9c9298c4989ea417c2c483bb27f63122929c6e70d7a1ab419e8fc6a3331b9c45c91b315fe417c2c483bb1892494a3f1c6e7236e1f8c55786e70fc61ab436484f10dda208489d91fb06de46cc5354aafa3662e223f1d05f0b120eec8cc43578d5a14d4278841b23662adc249853f06ae2a742408071021e1d9c3a8911b266220ac8d689bd0dda2a241a692e9023a51021abd1b3156e1ab429a84f10dce417c2c483bb24f61aec34e9333066a0d241ab8a891586045c8d692c70e222abc41c84bb0fc54cce8d98ab70a6a13c420d943f1512045c19e91ad0e2250c49998838a87f14fc249811d28820cb456192e906a24bbaa18cac325d22512999caaf18621f8a0bec17d00454b561ba86e1288e3e3c3a08f870516399c3418ef31f4e0c1410389cc955f102c2068163155d4b261b28a76a4a72c2c364870d201e28ca90dd00f144104fe95d813ea39b058c9998521082a177c90d4be386e6406a479c2bb1d1d10be92981d4827f11748e6842f027e14fc4794a8586ca444a479c4e90a961fbc8c0810f0ffa1fb488d852d0d5a452c37686eb0d8a1b242de8be3259201c41b883490a961fbc8c087ed11ea23cc24293f5266226044f782ed15092f8e35683750e821cf432b870b018a24cc39183450c2a1a4c145839f17c6372a09fc54b0fde4604274810f23661ff437386ad0d7a1bb409f86c900e22d5a8e6c42f289214fc249854b0fde1ff43f6911b09d214b420d8485239a1ab48a586ed0d924a8c1a4811d288201c455152a380e22a028e0d0252295312695186ba8a0f410c8e0442f8dce10bc62484f520be16241d283bb2332152c3f791810ffa1fb488d87eb0f9a031c35384e90a5a1b9c35d92a30a0e452c08786ed0dd601ac25e85bd090a48b488e8afc8a0f141c2a552a38dba15dc2b592a2a3330d2408e83712859312621792d50d5a1b9c35e854b027e141c2968485233250fa09fc54b0fda446c3f5852d06ea1b846248fd90e7a1d0438586570e4603143128ded03ae04fc14594310fc23d84206825314c14b56356854b0a0e46dc37386bd0a961fbc8c087ed204e12149fa907513220bb47cc4a85823a04f405680a720862a14362907b25aa0b92542c54b0fde1ff427486ec8a0f1fbc3fe84e9259910bea24858907760eac82f84f50a7e1a9c29684e90a9e1fb488d87cb0fd6031c37386bb24f61a748a58507069210ba283c52d09d2153c3f791810ffa1fac3e680c7090a043c37686eb00d612f42de911d245a2a12217c11d027a0cb404e83510286141c21754498d5a) (ReplayFast.packedGroup 6 0x504a2fccb3b0a7617e44e08a228bf32ceca4980c51b9602e44e08a1c85a70b4c26d450589e6448a161c4f9079e100204cc0a1126a028441c850501322cec2fc429d874e42b204cc6e7023a106c04c829d01ea1ab416140998dce124c59d811d0a76150c19a834b025a1ab482f87a928aa0eec93d86bb0a4e1a7404c838d04f626c204cc41b0f621ff48c086eb21ce16f4035942108320264199835128211e760388a528a0b20e405085050f3a2cec49a85f88f3b1ab420d811d235e03d4161d3490ece446c3ce82c28de70d0ca1c42c38a6a0d04393941105861c2c1a890f08a0b028441c83350696526459d8a5313621204051862504f614122fcd1b314e116fe3e5911b2485141e3ad80e288630eac218443386d2291a14ec29d086502868ec80a0886704743d4905f077649ec35d869d27b510b60f3823e853b13e49fd83bd0926047429d8543027a1ea482f83bb28aa49ec35d93d90116149c34c850681434a7433388390bf21c6414e811d01421ab48d99496814314ec2a184930a4e102c20d91af01ea126c24384f10fb6043446488c50ece1d4429a86ad0c3a1f2c88d882b128210b421987230de61b2c36380a10e1e16fc89f529d8bf20a7441c929d107217e437386bd0d5a46dc17c8fa8a53b0474278841b235e03d4086875110564cc494e949aa66313c408687650f9a031c29d848100e21ab49349225266246dc54b5331a92646dc54951af8a764cc22fcc29d107246cc08e84f1083614d435694950bf22c5c59b80710d9246ba2fcc53b083617e458e86c9128203d4998d1a1027917e6278848100e2043c3b587510bf21d7c41586ed097a1b241f5842b2662037aa4ac6ad023a13c429d9495021e4d2403880f5027a2c5c8d0c4f300864682a4ac7650ece031c88d87230a121c340a09331816e291a14ed1d910725254278834b0fd20a743669331293746dc548549590720d2c3f494950d920a76356829c904704b482e429d89e21bb4411911b053952562788b1d26631ab4240807126625252a4cc6c928351de61e784f90ef250828e2c4f10d920d848e2541d814e410a41cc8391bc25072a09c3412825507659d847f236628c2a09d41d282546f61ae8a348f9346f43e4876aa92f2c5ca448b32a92b1d9c08754938cae524681c8554a91f09fc072541f8dc21cea25cc40d017211cca0f8141097252363a68772a9170d9452352c78a76155241ccde10d5a14d427891b315a246b49638831107220dc25d90dd0ffa4a1408786f3081a01ac03885bd1656508458b47db8fb652241d586a727f9522627880710b86043c86f86eaa90f17ac346511181f64442a40c1f71d0551d6386871115b140f681e832aa84b16342f7516f8a2652028aec6ab0e4d44661c390f521f71ebc284911895a7148c09e49c186b2472c4e08386952b2b4c54a49c18d9a43ec15f82b313824d2287dc6cd200a51d44a04a95952a50441ae835914412a56278824d152a1b3429a86ad0dda208441180c70f3e446c5218369059625048b782b121f52cee13a915c95a72cec49a8ad3236e50441ae8a76a82314d4a124b3b96762b4a98fc0c72276504259dc4f1049a4c7c97791b716754c7e12691b716760dbc52151cb8d9a13c43d687b10f3e1ff48c082cb200a0ae4086447188e202f498f4ad3849a472c1268ad2a90b159c2bb86baa9073a6c71982b51ef55206292813c95a72b4c1ae835514652b4ea408ad2a39714d48e5548186ca290a8e5c6ad284a2b4c88991cb22954a062af92809fbb410c7ee45078a0e1062a3fc5650aea1aeaa31c55f28c54fe62b683a70ae20ea49fc547d811202fca3dc009016551e60449470a897512c5615477844618f2a3ac2b1213951ce1188e50a8e3015c05f525b809a496aa37c049211951b6969836d059551ae04480bea8cf03b41555449a6064d0683793fca49306140c380650b6d4686279912323ea1ea27f7c18900ca0b927cbc66d1f2d3f8604c81f29fbb0f4c8514fd984163a5a7cac60703e13de60ab815b04753b261578e76886b0dbc1b68a20853f057414f907c886310c427f843495ef2bdc1b3836315852bde585836d151124e61588f6c9243170c7f14811816e09e46d8424d8d5a093222ec0cb028109360a5824d1242117430e80f50a6a1b9c76488110e221c3449c8f791d2a46dc57b4f79a4923ea2764c24d24924baca24493989e22bfc4b491a112724ac2408cfe10e46263441b87fd2561188e08e8719065d17167948fa30ce63e52126c14b04990d5e05b827901c1093649080fd01fe126c22e861d0cce14d420d86e728d60d5c17d812d0c4604741b885c51fea3f641cf8f61211e461c1688ec9049a3d8474d819112a9171633386e70e124d0496a942d1fba3f0c74b858f1fde170c2e294668c47199c37386230cce3fd455782ab211e461a311d34125aa20447e18f79055e3a5a1abc0fd01ea1b9c17683570c460d2408e946d06e64ba44a0546da49651b47fa863d155e08a41549186a8db4d0485d8fc31ef20cb4157927b0b3a3a5a311c623151151ae373841b08ba199ca34c61d1f4e4d047d454678072162c1d887c10f060d140a754658c0e18daa31c5690c6d51860248100a8bf1c847f7545d8c4a28420bec4c9098e0b9c7d5817c88bb0e0422e545b87a601d420254558ac215bc35d5341955e4d1a492c05700ed)))) (q (q (q (ReplayFast.packedGroup 6 0x1fac87b935d0f9a4a72036c549070216fc09f806d09d214bca0887ed2236268436486ad236a43ba4d0c4e90a5e2dcc8868b3923c22e3407a933b16bd229620794de8f5702e492b45bf80da0e0427485490a5e50443f587ed0fde44ec813911b0ffa1f1c24785bf25761ab483a914b16724acc4d08abd151e03d4551853f023a0d2409e933b013a485a2dfc52f00da1b9c2a4848f252613a4a0887f70ec61fbc3e387fd0fda446c81387eb22760e04356907522962ce495989a101ea499429f87ab023a0d241b8813d013a0d5c2df88a524762d223d5c52f09d250443f787fd0fd644ec3f6911b2566123c94986e712de1eac176946915e5499635e899105da3ea291dc11d0dce417c2c4859b285922961a4811d0a7e03d409e933b26fa02bc52986c90dda1a9c16082bf09660efc8388e7a8f5740043f791810fd6031c27483e9021a03d44524489a67612b407a931c87d313a43d584890fde528c1f452178b7e2aaa8f1cfb90e423f9a532c3ab248125ae52f8a8515e522a64b78a8512b5229699d8ae7150a294a30dc351018e186a374c5410a460494226461ba63e50ea30bc7bd100501b6356806d09d21c641b994110fde1ff437686c50e7903de23d92ae80db4c542a486e900da0e044b5406d89d250443f791810702152403680b70d5a28b42df80c9021d01b624784e928221fbc8c087ed22361fac063852f0282142408a81130d5a1c8c30e86170c3622a4452810d021e43dc07b806d24c925ae09f8aee8dd325ac37484e9091e4f2a4d0c071134124ce20791e50896190c90b46e98dd22994274848f0aa21fbc8c08933016e28ac4e2c071247524ce29784e9091e15443f787fd0fda446c3f580c70282044428486ad12661c8c19a861f23c627149be80f51671413e51591791501299620784e9091e15443f580c720464794a6f80b50c86050408884e9091e15443f8881b070219f40eb88b1869a4df43a2c0f523051ba6274848f0aa21fdc3b187ef0ffa1fb488d87eb0f9a031c29787450dd22b7451788ad816e45523a2c4e9091e15443fb87630fde1ff43f6911b0fd61f34063841b0a5e1ba445888ad145e299413c80b701c2038c0a0802700da142408a81130e461d1430f904e94cb1a9c35584ad15e91ba605c922d255e050425e85090d5a1ba249fc541016218d4121859f08991ba649f86e892d725ac23d848b14ca2be4571840f29be44345804a6589d229949049239818e1faca085209822e050454280b526b5299608b8a6515630d9449d496b89d215443f587ed0fde031c8139181156253bc9fa852f12d64c4c370837505da41ec904923915c54826207902329be02fc580920f0d564822a77c4e9279715443f6911b0a5e46b28f2c40f24e92ac627485510fd61f340638ab10dc20dd48f28af9255e190c3a051e589d215443f580c7022e444c0a0836527952ac63f787fd0fd6031c5588a8b23ca26fc5808ea915c52ac608b925925522ac2989d4ef26262a2aa77d11324b20d945115005a00a051c05b8a14a9db103c32d9128a9d701c407154e980e22d7a9add023149d115e3bb80c70fa21fac9ad8456a9cf15149c39128a9cb2d3c99d8b7a84d70d9413554d78a4a1484a6b813c8fb74e143ed54e3881e4e1c2a283cf13aa44a431783b7202d44a62bc84092251538637083750e81058e32b91cd02c60e5c98d54df8a820ed499d812b088d09ae13881d904d5537608b8140a7d74bb426a93eb24e54d763bb80c70fa21fac9ae53eb8a42195c23492ed270e058c9f5874100c60e5c05f868f0d220074317940d0be94bb620792ec95a72b4c2235405a80a1cf2a6dc5972115536608e93d8a9af1134395c04b0e55535613e8388a9a71abc3eb47ab891215423c6c7ab0f1912be25791f522e1260e1268982a4fb49f43da54d1809205a2a52c3592949509e1b09426a99f1b847ee54cda82a417aa65c15d02b60ca2a64c04925a9531e136838ca2bf0d748af54c580c2062aa61c5970b2a45a23e9c7d30ef60502a60c447089652fe2cb8638a97b0d8c49d54bb8ad218e22dfc52f09d204fc30e84830a9a16fc3f654b98ae618e2a5bc61527da082410a8ecca96b0d9452c5015a02a0502a59c33f0e5144462999110a18b018c862493b8a5e24ea8c1c52f230552c656691df165152be84a830ca95b0d9451e54ab80ae008a920c535248149b69368446a9530d6488154a784ea038aa52c35d1429528e07a92e4a8bb1874a2e54a1850a0e22a4fc1e7066152761a1827b0711455e8ab838c8117022c20c549b80c202fa8a2d1450285524ea4986570a22144c23284d50e754bbe832908289db13b497754978996149aa4ac749273d4486890827707113f761de8fdd2829504e35e85210a2649ec1df9412a87318cc058844aa827165422254118a5e153a9edd11714d543de27490f69d3b3a7441553318f9a4aba987c50321e94a7625e922c97df0db45f744e3875a138c298849e918b2314293524394e6195c531520d9a8a32b40648dbe814302e420680a0a35f089c30c513f83ea2782891c34b027943c6370837724f142b62cb83c0952b16e41974a4786f21cf2464c53506864c3a126c24d01322a52050c147241a0282462c71912520cbc308841890730a141c647db8812149a2fcc0b901c1028623984568133026405088390dce46dc17c85f9050a) (ReplayFast.packedGroup 6 0x289c2bc86b52319538e063924f0fde460408b84eb028202e48c98b4ea61713dc2f383b52676100c1ff84d500ba1c1c179930aa9bf0efca7194df2305538e0638ae723ce28aaa6fc7ef230213aca6f919315cd537e3f79181018e479c8c98a2aa9bb11ec2458adca49f045c063924ea9ab0efc3ed852f296752cc3f59126a967031ca598a85226e29f2a59cb11155a28daa1ed40f09d6042aa1bc0b929b9503e0388ae4a6ff2a348438b10a5e7151ca7652c5817202dc533493381c2027449952bf8126526a3e9c503011d116605c87d308b14a561ac835d1449473e319844c9387270c8bc89b0a307122c9bf4db5823a0d2c9be4d0386b20d745134433a78a10cc54c445788f602e42739161079a1fac22b87cd239d2fe65fc8ff8985317a438343bf877e15240a68373236e48ac36d92be877f15241df8bd5870205325bdc0c72276503c3994ab98b3a1b021adc70d06820d6a559c23f211e08ea556c0c723cd26e610a8d0291e7459c9624809a2f24534047474581da5182377c5931ff917e62ca86c0877f13ac3a283be896301c44c043bf8a9205341a484eb28221fb481390750fee1d8c88d852f077e04742a087db027a4df404e84b103ae0d142fc86ef14e22e34247943c8ddf13aca0887ed22361fac89d852f210e1c3455c872906e20bbc30f94371ef912c62a0811d0a9205341a4813d015e4df427594110fda446c29787db09264cec37788f31cea12c421c86a7137243bc393870b0a4e202461449b9a60215240a684eb28221fbc8c08345021e460c15d929505e639e2479c4eb28221fac06391e11b691bbe2a0811d0a9205341a4813d015e4df423d88f2853f0a8414f45f997162e3c30f85dd8e1a1ca21dfc549029a0d24275811d0a8250443f587ed018e409c83a89b906e2532c55982ef0db21bbc1d085dd04da0a2c2fc8aad09ee1c1c2e883bf231a1a1c09e84ab08910efe249811d0a8204ac05781691cea0e9421c83bf0812149c5f68bd5057630d2556ca6123ce2dea2fcc4eb28221fdc3b18541155a02742fc4ab389d650443f580c7023a15043ed8ab308a203148c5c0b908f6378a6daca5123ce2d8255acce301aa36d2559cab3081e4f2409f8b8f23ce29ba559ca6723ce2e0a4dcc4eb0a9205341a4811d0a8226e4556c745027926e627594110fda409c83a87ef2302446c3f5913b018e14bc1a4811d0a821f6c556847b1372103c9e4810f09d64784068814706a2532c09f94e325e62d5a556c0af016204ac479ce2b1f7223cc15f93011fd525fe038897e937304ac05889b92316043c03894e493732ad45568ab3137212c41a286a721dd529624c8497055123ce4798fb8a9470d0ca6a5497a06a12c2a34c5470e320f7c22584470b2e44a255cca1f237e2ae217ac6d5234e1bfc2f482f4a4a702f492952039eca211c05e9202a2571d948c080c70fde44aa95fc34906e64afc08e854128d23fe409e49a187562682a34c37306921504058923aa10f13ac84344b189ee12c29e5c4eb23054c7605c847b0fd6031c9498503028117762a2840f270e4c749e491290bba18bc380859b08894c7638e865126394f2600c801f074e02fc233512d818e4d748968a1ca6bb031c05c8146a6b745e453e531f89d6504298ec545081e525c36152b39676297a93cc35d06aa28b2932ca8510ed495e02291aea4a70d740a34a7f86ca29fa91dc719023a151c197903d0b72133493c51ff8a5a47fc542521786de47ea8dac0b7279129963538a6487bf12541ef5131840a3b7a891c657097d4436319844aa1ef2cec5295005816e28ea611c5b30cbd308629790ee952b047409880b115292d2608e813c957b04748914aa3a04a1ca24d0c52b093d26461aa94a491531c4430f94b28bf311ec2fc47db80da186e2a4814c80db01b4274c6c909d250443f787fd232112fe2078468827f124c2a2840f270e1f6a07bc545226101b607b8549070201b4333813f0c3612fc95d8aaa897f13a4a0887ef2576443435687fd2302478425f8abd076a2a8a30dc0f70a920e040368667027e13a4373861b221a1ab4297941123c2460c5b587ed169203d488d84f520be452c9298af30e361a7408e834906e20cb230dc4e928221fbc8c0861b07360e74098810f1e5e03546ac461b89d203dca0887ef23024fd4036861b023a22a44c880f526fa4cec8f0898113de294c14682ed068a09c4790499189d2460a454c06d01ee186c08e84e928221fbc8c093f50a820e0437386bd0d5a043445480f5051a0bb409e937d0152075c6108c231f0a3cb419581f91de122a688689908c3713a4a0887ef23024fd43f580c70c361bbc454464fa2f22a3a25fc4e923c2043c3758aa300d616f420140f781ee01b427486e7097e04741a4871906e650bc5f192bf065e131c36d864f0552268400d9435051607ba25fc4e900da15241c08667027e03dc98a94110fde1ff43f580c7200a0d4425f8a83a5762a0a802c6ad200912fe03680f7262a13a4a0887eb018e1fbc8c093f50b7e0a3425f839b069a4aec50a89b304e23cba25fc52f09d21b9c25f8e9525762ce48f093591501268674a918301ea494a4b3c28b286916fe4ae9179129503de03684e9236e1b841ba87410c86195c06293150b7e02dca0887eb0fde031c3e6918101ee4fd44b382ed1b9516fe2748a2f0a5e504423d80b90d5a)) (q (ReplayFast.packedGroup 6 0xe0427585410fd61fb43f780c7223646045429259021621fc42e887511620d3445448b18a8221d43f6911b070221f4454c1d70a5e22a243ec541016224fc31a839f089a535c2c8870090eb1adc43a485d8a4a13ac29788a922ee21741a6887c90ff05740ac887105de0b8243ec87d10ba01c4498937c82171b543a0865b0e7a14942a38541149e22244438071021603d4a4b924514d903962a4814d07da058c14e83bd09d60efc2a080e506a20dd41c8852f0a9a1fac3f787f7018e46043b18143209e4c4c0888071115a042c07a813d26fa0274a47899e81cb15240a683ed02c60a741de86d50e7a1d0438a87170cb614bc072487589ee4302378c6f122251fc674a82f88f8b148c90944e18dba497a250c4e109411e769e193b48edb18447f0473f89e21db2372c47724d11b7e27087c48ca71394884444f8a6a5002072c08f0fee1d8c1df844f0ca61b7c2bc80e50b1a178c2c88449026202c414883a081cb1fdc3b187ed204e1c1c38084f70b2a166c9c2844900e2027409880e504da0e8236fc8bb114222b4439465385e640a49498962889f22f445188ad10e90ef636a92ed2246195c93984c5074e0f5c3a08715017e0e5400e91010e0d0a761f681630daa15240a684eb077a0a743ba80c723021fac22784fd0ca60e5438385ed0a5e023c8c489888ca713f436a84eb0e821cf438a87170cbe157c2eb86ff021a4d64360444f853a031c3f583bd09d6113c3298550889f031c3f59394853b0ef41f681630daa15240a683bf089e1b548be829d0a5e023c3f587f110361b7c1a88375225a45e451746df95f245f436a84eb0e821cf432185250cfa22c44e4444f822e2a1492c911302820d4405c87410e7a1c5c2274653891e122c5a5444f943a197c17785a90b6a113c38344578a820d3409894c0879752fc22343bd87da15240a6816309d60efc1e583bd0eee1dc422b86df08f6122c3298375223e2a6a329ca4b016e238446f86d50e821cf432186530a4209ac8bb89e5069a0a2c49f46df89d61bc41de4457818e1faca6e8550877b15240a683ed02c60f2c36a83bf077a045c5429259222605041a880b90e7a292c50e887f11021c5403882ef2202499c92284f714c10f2e36a84fd22824c2c2f3839f072a1bfc349873d0b2a4a3a1dec4eb29ba0a748f08adc853b02e40a081470a060d4404787410fd6190c998416389d6058c08b83bd053a408c05a923902810a763ed81630796031c3f5877523021dcc81383bd09d614bc2a6847b12160a7483a8b788797045c1e543bd82c60fb42a4814d0fb6115c9f583bd0dbe031c3f58ffe8dbf0ef4207811709d62a1492c911302820d4405a8a5100e2137c3218a79144a14bc370873d0a4a45843f787f12302206c08580f50cfa26bc1a6937c88af045c1e580c70fd6115c8c18b4c88af031c3f5915887974b140a043bd891e122c5ae416389d60fb42a4814d077e15043ed852f08ae058c57d83cb08f6498a0b1c8c1117e058c1de8b0d2002123c51b87f70fe209e43b1881b12650f2e46088bf09d6151c2a08afb017211ec0a081470a9a04441a887eb0f9a48b495783cb0c861cfc3a0851d0a42131c26c86e10dbe1b9494992b712d9115e1f68549029a0efc2a087db15ca503c245916108ae1fac3f787f715f6031c8c08763287a03d49f58b0d077a4aac071834d04fe274226fd2510e810ef605b8a36853b0ed41de933b09ea483c07a80fd053a4c5c08543ed87da26843ce93b7022e2d7c26f90010fd6031c0a080b9016a408c5428a6889bf2e3426f87eb018e050405a80b920462e025afc4eb095a2c063538af58a5e4704a08479d87da26849db8af509d615443f580c70f3a0fb44d093b725162bd6247848b16bd1e76542879c93430fb4a6a83bf13422bd45879001091e1fb48138b0120ea2c12580c7ef23021fac3e680c709d613f41df88a5076a4cec57e80f5245a4c7408583cb12de01ac2f6840495eb46341df8af5091e2c0426f87eb155a28d257ac4eb077e15443f58aad23362bd2951cd751ea207ec788519b8fd6031c81180b50282140c1e784eb09fa1dbc949806b080e17b44a54af5877e2bd28c6c3bf114a2bd48bec48f08f62be257ac4eb0aa21fac06387cd155a28d43d58a2e934313ac1df83ed22a63ffc4d087ed204e4e14038876e93430efc1f694d5134226fc57349a1877e454c7ff87eb13be031c2a4814d23ce2bd44d05153891e122c5714af58db20bbc27587ef23021f1c27b83bf0a821c1c2de8a2b00e20fbc08583ab01ea39d2543c52f09d61fbc8c087ed22361c8c8cd8728934313ac3f791812546043a1f6c3ed0fd64c7a1f6d4d50a920534063918d1342493c542925907da4a6451343ed87da137c8c18b5687db496454281170fde1f1c2758a870282103c05a846714a6289c26284d50796122c03882ef07da1c1a543ca85022e4e740a049a1a31a53542a4814d077e537c2f3923f09fa26842079387204647948a9911d0ca20edc1dc892528e20bcc00e917d228126864d084df22b22bd24d0c549029a031c4d089df22f228e24d0c4eb0fde46043f6902713420bcc177810f00de25724d0c4fd0bce450438084d50db21a9c1ff89a1150d4e1683a8adea31b031c2a4814d29aa4c2ca6f8117249e2a1492c931f29c6463405a8140a31b4e14207938709ee12fc32893c91122) (ReplayFast.packedGroup 6 0x164492647fb8b4a1fea9bdc5a30b9a20043c3825b02a12d7e2d2819b0ff717343fd904a8c43066c2d283e5005a16145af81510c424e429b8c04526b307d40b4535383ea182a953c53d254d4d460fa803f02d14cc60fa8e50a63b016403b510b8362442a98dc047078a417c8455317807e4fda943c041250d4c4ea2a863ea61716647fe944ea5ff15bc31f52ed9ffa4c0436089e5094a4d3a96fc3dd00f11f2627885c3091a01c43e489c4a57313948884a8b86aa045c5454b7b86c22dea0a2c145201a453a95bc4f913fe49d2957c4fd0db20bc49565291a522053a955c4b7021d4a9e0269350a51f01c423b80dea3a3045c19c914488b70f3423b845aa2b71b548ad509584ea0e22563c6d524550c9619291d089bf4c6c26f4145816e0dbc0a24ac586a248aa54bcbf926f92a2e07d916494472a2c54b8b3b14451d863b087b4957f42548c24aa7822e24ea545caa7158e052c55f84eb28221fac063928f158a44145458a8514454a3e0a587db157d2a9e0a58abf00fe2a9c2a587eb155a288a454c55f0b521b0437f45f382ba056417044d78afe22a2002c5a70bfe096c00244d189a2131426b84cb25f6071c1fa85f2a5130d840504dd99bb631bc1f28dd89e0b3c141f28c969d0f0f94743527d8fb60932939c58d0c6d48567e28f0104b63afa425c70d0686212c90a5269a61208ec3f45267892e0aaa931cb3d04f2291292fc27514f14956592824d167949463598b68a0b7416c052520b841238f286bc55f29751afe35f920aa0071ab43598b3498471ab43598b8a942f28a41b18a16935b136c3048c2293571b245e749a3934626aa4d3c11d064640f24d1c9a3243e26ba4d2c4ef0219268e0a589ad0fd214ec8cb89a3013227144d287652032031c3e684c509e61b944d489a715364bb44d849ad935a02644d249ad8fd226b437391db1346170c1498071050a3cbc7ab8cad039217da73fd1b71262399c39d45f18be617c436c90d69cab39548018fb30cd23ed272acfb71f7a19d47e04e439c864c3497f8ece9c87395473f81fd1c8548b619e8f869fe70cf4426485da8be3fca413c85d104e515a909c2bd1cc548261598a9e9ec739b415b8f62a40f06ec83551e18046047c16246df89020eb436f5037879a11dc05c90368b9f11f41db457d805215f41f2849d0762185c2e751c1805605ec85b8ff682d706dc0b5519b845e3942602c03d03862492397c317055519162c3821b27151156322847d0e1a301440c87cd2276115425e872ea31b0bbc36c82e4a04b40949a9430b8e26045c1b3830aa30b1c4419f9428a30749f41c451478a5e13ac8a3854ea2fb481c2bc516180ce06228acc4972511441e3649124a1373f0c74182031e0103ae0758100870b0d845bd83849ee318bc2bc4e8187464ae240bd09b102d39a636a87409ccb46142599171088213d49264e278b220f1a70ac42507c60eba0c5c4c905b2062a0b5c22f02d5384e2fe81e48317207c0c5806509b537ee1fd91069bef004c005807a9be737cc7b88e13057a0abc70a4df39be637dc74082b91cc937de15882bf1cd137ce6f98df7056637ea709cf711c260adc7134f7185820aec15a8f70a2ab004c00580769e3b3c749b8821d040e33ea8a9c66b278d2e9e16d8ba6a25b0ff403e400582f200140f149d98cae46744ec51078b2217d2250d10709414426368946ca1830b3c152504f9c460ad47b64ead832606747565029a052413c6fe82b11cd5413e15d82af1c2d40a67418e29056a3dca7f7ccc307ca3ec27f0c01f002202ca7c2c01d001e02ca7b5c59b24993c5600a801b01853b261268b669d8322e444c9007123d3a167a08ec10332065c0c88fd3199226e47424e959d2a3d5c3378f509d2b19cc3388fe29c331a741534df58a82103ca1c4b818af616941f386750b992d7e2bf8151169b0ebc5a5c7bd0f112be60e180769313024c0f949639312258a54fcf6b1d923e1254dc6ab238929861ba86e109ee4a9a517c6070c060cba50ec46508d20f5c05f49e58d8239d435d49c9844a0c5c45882ab00363c524dcc03f02dd26866fa82b91ced26264c489a1041608346b049a1931234fc10b937a9313086410d820f1a69258e4b1898919fa08749bd4989842626e24b1ce5d1a12084473f49338da20b32498c60f03d9242e06392a891cf124c24b86c091c312348aa48df890a498c8bc47438dc21d0a45ed1b70dc207cc307873a8fa716342fa429d88f60edc3f587d305391d1e38c873a813f0e8c3c487bd0e8e027c1d748b1801a002c18b822503e215bc15548a987ca0eba43fc31b0cc521f611487e090bb386471082bd1be91dc61a08361070d1bc630390be8aa30b842b586dd1fdd115e08e80a901624b7a1dec0c7028d0ede3e680c7255d0a7604784ff08b109ae05c80c70f9a4d741a887410c8649520b1c3651489042e1ae8a3681cb005c00e80be80ff0fb40b186d509d60a7420780e52046479427e80b50cb64f2403f873d06a248e40a3407f8a8e147403f80bf003a483c1db917681cb15240a683ed02c60a741de83bf01ca122c2479153149e239c90487770ee2042c1ba911f153d042e05b86d5081e4f241de83810a821cf43a087150e2e190c944845704d621d443e81d681cb13ac072810b06a21bc2085c4eb0aa20fb414e81630daa15240a687410cb61cf407283bd081e))) (q (q (ReplayFast.packedGroup 6 0x4633e808f049a02ec4598719011e1b9c1568021011e213400f8019018215d437385650d720e9400883a7003202e43e7856d10de246447a827b1b9213e42008af91b7915b641e8a9b04f62192010c34b023a004401086ad02024df48e288fe817702ec33e808f109a22e412688ab23b61f3c451408f8ada14ec2b69201011d15b633e808f0176213445c856d124e221405e910511ae1c6436a810711f2103492987770fa211c448d922908de48fc471456d8c9619f444488d7017622e4386884d0ada0d441b88885113202f436892050e6915b633e864b0e5a21342b8801f0ada006406080b9110a19941b78dd28c9719f4426864b1109222633e808f109a0d841d283411112244c29f8e7501ea1dc4a0d888f8f6212dc91848898e1a14cc3599143106244ec7b2888490331b543a3467d8032007c060918b1099124640c867c876f14f473a41078e32151c1d48495023a4a92047c08f0296023c05d88c1055a2454459870b11ee236a047c84d0176230448f829d020e047423d85470e320f7c294808f0fd60edc9ae864321e222741b4888e820f24bc325888e8177041c05d8491123e045c49d8365111d041e083814b0fb6045c44488cb02861dcc3d3824d11f2063443491851109222608b84911372246c49d8365111126e63ed8491020e02ec426801f0032477c49389b90b7a4db405c847d286e03043bb875f1562401c44c4ab1874a15d41d3856506ea2ac4035840509ea221435c83650d5a3752558d2e1110926e624889b9150a22124dcc7750ffa1ab437549198d562462465c365110921de77b8ed50416391a42cc2850715215e41880c72229214612688f8820f11fc08347419e023cf40fe8fc28cff13c49ce445b8f524c0c9fe42ad89e64fea0c6c541074a0ea405891ce820f041c46b884d0022006429d9197119601e423b932c820f14bc426847b020d02ee426847f08b611ec05d852f020f20bc43b40bb860226e422d867f020e02ec36a8011003201e4426847b0ae215d4010801f0ada07cc42882ad031a4f4c32f874107220c1a428c2f30daa15d40108375280102ee36a85471dba004400c8079109a11ec2ba8021003e159442b80c310b20bbc37d82ad10a2423405d8c6118d20adc63b485988f6214405d8c6a90a34a3442841078022006433f8079109a116c23d8107199a215e038806f10ad041e4dc86d510b2041c26487070ae215b42f4865e820f006401082ef020d19fe4dc86d50a8e13f476e867f10b3008400c94e1020d19fe4dc86d50a8e13f476e867f2699206e27e881a88b726e4248847f109a116c46b481b85e64ab233fc4fd074a00441d391410bce0bcc98e840488b71b542a380110ada006408b80b902821dd48c0845b0c8653843a093eb06a2137427e8885031a462403c88e3029221649e9891a88b7045c05c81410eee206c3e88ab105de116c47184fd25324abc383891b10b216f423e867e9563045c44c93eb06c613f481b88e29373213424889b9276e1244389884d06ce480c44249b9924e11ec297808f0fd6031ca1b49a19372384415b89a092234fcc78e49039a42395c72281fb1a09240654f92131ec504e60948138919b398c78d81f71dc1124623f884d119a052c08b840d09221dcc93244918a6a1c441d2911b0922234c9fe86a72295233623f884d0022007c00c80b9018223340a591db00f22402466c14b11992406465807118f1233e27d901891031504222484d909a220448848b38a8614ec08e83de909b22cc480870d109a233c47bc4e506824442459c70d1206213446783a5075214dc9fe86a7068222cc39387250a6a185422288f691672134467883b916620ea481c88112222134467890309d650443fb88b38f6e1dc2440cab111661c642a3811d07be14fc4404ab1909a11fc467490f8e1a20d2426c14b12062134036890e9373384471082b51ced22560e089b8909b2134440d1171201213642688b30296240c88289110a5e449c3f580c723ce2202426c14b120621349db8910909b00842ba830105560cf455884f71a6e213444a4d378daa15c42b682ef06ea53841d087070d0a197a558c14b12060d24459811715622202690cd21041a08047684d219a6e07dc69054d59a0234741018d52a9830d2419454bf86aa2c3aa5dc22f210951163189444a92f163c2f8548fa0fe45b2a3dc21f262d51b60de92d4a8bf08cc9035457867a4c6237fd2d50dfd513e6998d0103ee3472a1ec08928f64cd24a7c06f00e2253aa1cd1671ffd50a675f93d11f89443e59d89a2a1fb43f48878076a2c7458c41490dd1389503e36c82f118514b4e36c85e905e21c1a944c14b0fd124ce9698932985313ec61450b784ea268a470d0b7271d0f361e692888f9f02e423b83cd0f9e27120a4c0b711c20522776d34f2601371675a8dc504b23bb2961c0891439174636b85d10e0d3ace36b86d3258539c67928eb3032239c2961c69325861a42a00c2ab05c94fde01e892491c3412447048df8a5a237a26bc02d09ad4fae00c8021020e3b728d2c54727a2492428e92608ec31d841c144a181f6128209fc53d027d1e9614c8117067a46921b5c36b0f4a479a9e1c58f0d724ed62b585f48a6301cc29846df890a4a4a298c5310dbd4e760379395822e4052545c4e515150c4e1898315216918ee30086830c754e4650e80c4a70b) (ReplayFast.packedGroup 6 0x15e4270837c809f0e5c149804f069605ea0f2c015003602fa0bdc397029a05ec0f0c4c103c105ee0628397009e05ec0a6837b0a8a049c09a85270e6e52420bdc39706f6031428884610ab5013e1cb82950376071414990c7018a05ec09581e5009e0de41ea82410b1a0dec1bc8123025e053481c84750a3a507a23ac545203242021eac123025e151404981f30eda183c44e8526809f05ec091812f009e0e5c14a81c50526431c06285450b1e0df41ea815b01260c8c18d81e9017e0f7c02f82e70aa62afa1eac3970b1e07940bd812b052a06ec1499423018a09042c685ef024604bc0958475072e0a540dd8293048216342a2852708ca222450e83d5003a10222f7c39706fa048ca1180c50752148420b841508be53641989043157e03b40a690330201163e1cb80c502f604bc0f2855ba92205322a9c1bb038a163c157d209120107960bd8123025e04ac0278397052a06ec0e28293018a151423085a91112079419087370cb2149ca6c91290b1a163c120809310fe24041578bdc8643197487290ca83cb2224062846102f6048c097812b072e0a540dd81c5052615141bc837b0e724e5c2ad873704823eac293858d22b105ee1cb817b098205340f0c50f0aa905ee1cb814d072e0a540e28293218e508c062853b00c602fc02f92c7098e13ec27c817b06f20dec173903910fe11842d48553107d05ee96384f309f6508c29d8063072e0a540dd81c50526031408e8abd1916088429083312076209a031c013003a007c0449062809f078402780c502f64b0c031417b83ca07841cb817b06020dec02780c50a8a16a439b85ef0a4d07960f281e106420e5c14a81bb052604cc2a082412712018a2f7c397052a0c840dd8293024a090491091752849156e26492c7029907960f08397009e0c8414a81bb052603142c68241011204940998c8a83c30e5c0bd830106f20a540e290c7113905ee1908397052a071c0c7829303ea431c0bd81e117e22fdc6598ba283c305ec32181e100c70c841cb829503760a4c120858d018a07940318545210214ec0a64063809e0c841cb829503760a4c12081e50b1a03142a285410c5a03dc23283a707aa018c05f801d225245dc1bd41e5872e149408e8d0483c305ec321804f258603120bdc1e113ba0e5c1bc82c70642327414a81bb038e063c14981f5218e09042c6817b0b5248842f7814d09f2306a0bdcefd19823af46b180850f221e240bd85570ab64e3c85e81e493bb0e5c149832103c20a540dd8241018a15140e2804f029a047429d8c2d0b52180460d865d09822772616cc2f0a4e0c7c6164c1b8b1a31dc2aa4553824a322a0f0c397052a0224099804f038a03140928c1b1915013e1908c9d072e0a540e281c7031e0a4c0fa90c7018a148420b8461017e013c2a98d1106023e0c2fd8d21191a324c0f0825b292a1e4a690c587271e1df43c3878f1d6200147744d11872e34122a9c397052a07140e3818f0526154c1808d0586f2507c1bd455383ea154c11a8efb1d7632fc7e08cb38bfe096c0f090772765154e0fa85531966341464693a1192534166828d111a3e096c9d94d059a0a035c77b4d05810a2fbc06b8eb88f231dfc3c8938f0ab207922a9c7890aa632ce7db8cc101ae358a2a9c7910aa6323464985ff03c1154e3bf8791271e156477481e503c2021468841e184b60782190cc9d072e0a540dd81c5031e0a4c0fa80c5044608842a983210eda118418d8f811a9a32cc2148f7e9967161c32287850e9e3dfc8a98c2c8643024c50e8c1b06411ce680883788aa7024c0628511143a143c04980bf00be018c1cb80c50a8a16a4872873909b6154c0a64c9d872e0a540dd8e82864315142308321272d322e2a28a1d0b52149c304909e98ef14e49c44bef8bfe096c5f74c698db21b541be4befa76641dc0f1432186460c8255fc6dd21612ac61f086b8942f502c69c49b9a89e26e472981fb1c8126e610682011d99141e13a8aad016e141a471c019003e02fc471492f8a1224a630e8a8687630f941d844d98d0e51020c5c4d90315246e4c88a1692331f6c4d146b980721ae248ac22527c9244e04994708dbf14b436f48ff8dc239fa47cc5851c29227624c889c8767162c1d948f584524262479c1c9225906ce0d993d691130ea444448e3a7f200423e2c51b0f89236e01f946c91af08c49f448d384724da243ac53d10e9232e13a82710fd1230632c92f2916717cc83e47ab88fa1eaa455c4f12321228e0908928913b133c7984889a7920042442c537234121be1b08bee876700e41d94851822e2a141b28abe909b0a14a54838b0a0623cc3da44e18e361382396c5410a7e422a35cc58b2646053a18cc5871fed03c618c80f120ad19f615a82b91d35192e73982151a0115d62ba8c8b1d46068c75a45758aea065c0cc8cb28aeb32740cd8f268ae332ec0c98e788adb0b2473145659d5e37f212ac6ad24a109462c3938e849f093c76382551b35093e128824f1bd10ab66878d4104ca337205dcea71eb209946dc408f8b0207fc0d08ffb217a4e3a036c36f240500867f18fe70cd23fa2008c0110176023c0a58021020e01b449386c90e1a403c4424021811e01b40a58851011d004604786e7109a15d400f8565003219f400888d7055a1ae446986ab018202e46f640118cfa02ec0478011049a23e40838935124d)) (q (ReplayFast.packedGroup 6 0x37c26fcc5930b321a4a4c8cdf91321398e78d8e63041e3d9a4c8ce771ca5138e27189909c1b07ec7044e019c023bc415c8ee099eb33d40fd82091c1933d667781fd19e93c9e3f085308aa707c445890708a63154c2984eed9dda45a278ec1f703fa3a5a77ec1f7041a34ba767cecf1cc13b763008681218526464c88edd0436482a76eccfd040634626fcd3f11c8207f47394c019bde07f46fc4bada7be30045d64c1fa09e39e2600cc01041e307a15ace531c120ad478d4ecf9dbe08046a24ec79a1a39840fd8e4e97ff08545ff4ebd8c96394a75dc2151ce53ae67d48e23058239e20f8c5610ac643ac0f84eb5822e52bc92c4eb18b3a4b3a757cf2f1de607dc0fe81fb1cf23e9c97a8d589d434cbc6664e7f8406383273bd3ef1d9937be7028dff041e37ba733c0471c4d391613680db019e2ad2710c26d1d42083c1068d7c9c2b04741974e11891e48f48004dd5a01a479a6e9c32921720cba6e4c9870c3a26626dec95506de265a4c2c48f090a2612081c10323d1358636a873c90334ee440c89489a6f14f427b91689a4314f493f4d118fd6152a5e7d1fd0a9529fe38c83329323138c72e8ed9040234fa171c5330e1a1b2435582e3179d04860f7826903da0484293491b9322246c1b48a7e9a135354104821b1c8133ee0f688a303dd33067968e53056e3c6a659c4cd0c1245fa64ed157021d324e33493c6991b161401983ae8187024c0614c8b8d0a101a529c36106ba294a63bc58103423fda617c5ff04b6078a616c085032608045f74c1b892a11925fbc4f7078d1a960ad887f0d492fc629e80f6974713dc26d42378b3208dc7fe44e589ca4be2081c7150e321b8408194e10b6a062400a810528012d0e2d28816957f3ebc78082571d7d0c267d783091ee52a8e33a8fa68e2f1c5438b9151266d0c261848f008907120c8129318953f05fc17449f192564d024eed00313b900661d380110032195c236454d954615324eec6bd1f8d276608b94bc8ed31da439449ab92be0a644b4497589e64842480d26b1d7d2276024816e87970f2c31e484b8932499a41fc36f06ca274a115c22b103920661b6895a8fc72f4c620849d18710c4611283111ccd1f5e12593a68f67185c2e64791837e05ba3c6c04129b51d862c081950b4a173224ac5a909291ce602d8af88c27147c287813c892b125c24a858d258117be34185df8c02197a2e9c03b092a126404494aa8b7b13049aa45a18a7a112a2c7c5a700aa1e34326457d83f235822adc55b0afa34641038d348afb08741048ece8ab734fc76c82051e6d154ea5b93ed03f63bba298d4b71e51138e271820d042a07ec72544e389c634240fb8d2889c707f41078cfa894741bca64916888eb4acc594445f89ca128a1eac55f0ac219721e1c08929350e0e245848f16890c5624987e28033006400f80be809f0e5c1a880b5009e05346f0853b243e155427c8315166a2c6c0a38775230203ec4d24315872e053429d855509f213742608de1009e508c0628545016a0e0c18a84610e6e149c088812524da0f0c038901487872c4c8d98b1687070e5c0a6853b0aaa13e46f0804f07060d4405a920523f50e0e59b8b1d00c701c4922404f872e0314031804f029a0c5629d949082fb04b4157404f872e013c0a6417b8a8249b2048c487091e2d0a027c397018a018c32b8295031e1cdc2308889009e0794a1185451bc214ec90f81010aaa024426084f928e2526c2938127024a04749368379078605ec0e8817d208e3e847c88eb71f52388c2d286ad0afa32ea0bdd0c1036e40a2031c889009e0e5c062837b06fa05ec0a68de10a76487c2aa84f90992131c7d584c5098204740f294230a8a040435e84e100c6024429380f72806526c20a83c30b760b9c2bc830f027a278411a82310b41018ea11831f062a0b9c031949a85ef1514265845f0a4d05ee1cb814d0a76155427c8397243e0dec6f0837d059e0794a11817b05260a541a581b702021af46f9417b872e14ec2aa84c50982487c6f0804f018a0dec08e837d059e0794a11854506a202d408086bd05fe0a240db89a702f61a242308527062a37ca0bdc26d0d061194361852106620cd41c187af0f621ecc81387fd0ebe0bdc83a8b6902f62d5217bc2f70d5e26ac95984e321ed0bde17b817b16d6212c4f842f7926a2d5a0bdc48129d501ce59d8a50809f031402786850d0e01cc2078a1d011202562a0844a80e70e5c91080c5072e013c342868707aa05ec14780950b7a0d4405a82f706960de41bd941f0a4249d403942f7818a0e5c02786850d0e0f5423a817b284605bc0f281011be6209c16782f689db04ac413407384da13b493e807316362cd4298897480e709b41a087d700e513b6801927d06821acc039c98f14de2d5403984810ec2529a23ac4750d790f566f0814c812b13b40628397009e1a1c34283d50bce174c2ef86bd01290f561cb80c5009e1a1c342817b051e508c0b784ed03ca0d2c1ea881906ee1d1c35e82f71f3a0abe1578f63153d0f562768397018a013c343868502f60a3c1a5835107a913b60628397009e0deca49814c87ab11d41ea8b29164e13b45894475872e48821eac6bd04aa0d047e3417b911217a42ea85e10d7a02541bc837b283e1484a06801d143902564448095017e287400b841502f5025600e8093012a1024309817b93b2) (q (ReplayFast.packedGroup 6 0x2a92162c375296a3eba0b1c36321d5045642b844e821705dc0a68163022a093408582c506aa46f2162c53b21c60e1c3d89181138a465c571410b822a18747e1845d058a0d5408542c58a6a187414294a121f6451208ac11515de251c52d4115a4f23ebc08a82851e7a013c6e880b71459058e0a682c5049a058c90f8b3c82c710841a8861d1f86155c0b18ad68aaf13ec36a938112f9108630e8fc308422b5c22ec6d509f63a8a210d45126310b1656694ad022e2c940a6853b232e2c4c0a48a3c82ef108416281771e7a41e456a828502ee3cf45948fc320f22b544898d67186630d429d8af3049a51d429a87291062031c2ab8ad9022e11722abc86f06ce2b5c06584fb0db205049c0811121010c8603e80d5198505de5948fc30c7a518c11a945928ee3c046b380851d0600c40fa837b052a3bbc1908faf031e0b1c7e2825d0bfe078c3c987810e923fdc2ab858102ee3efc0d88ebe96532ca483c8ad595aa52fc59f4b2986f63ebc30e8af39bde2ca41aa8af295ab0d841b38ad4a0f30dec7d74eef86f6246c7d74def86c20d9c566442182960b166f782c50c2a434479e84211d9a244c6b34ecd81b23ee2489cc33186a04cc09290810b1a3efc33d8fb888432e4c5b68b070a6a493c77742c59bde30c47e18e7f058a434479e891302660494766925b1f62108433c8fb888432e4c5b68b0720f24a8429a8421022e5232766cc33186a08f49bc876d212d0b1629f8fc31cfe30d48688f3d122604ac05690e509ee417425786b725923ebc162837f0db24abc808908d21fa3b344aa50e5a1ca2dc457691df16dd439630e824d1721434613691109227359c11f8f3d019603546e88913198539fe8968a090c3a27ca6f7c37b21c91c7e2b190d08c1f183c38f4c01980237bc0fb8e7ea26307d4149442f807610ba896c61f0c4a2db2890c70d257138ee0cb8e3a9d77083475d51158ac64bfa888d2c916d1443688f8b0aa1fb09e41398992a1d73e1c162c3951f5d047e08f802308120b12872d2c91f5d432e5c8827914e9430e13c8b68a18301c403789709ee310247b850bd868e467a85cc28b074142c644a8cc2953f1b8c54f49019f8a24046e8509f82ce090a459c1e703d222ca84cd0231499425605b80b924853a760058e9ca1170de47d7507d850a09d453d5077819a405274ec41324d91bb674e86ec874f0e9c3bb4f71a5b20cba3d2c3630f4924ce1b689329c873dc49314c9383264702646ce43267931de2bd8c92876315fc1d849d78cde275a0c5c4cf03152e060cd8b80805700ac63b442b8856323247cc02d11f11f1628b87c4813f009c04f5057814e18f2827c19b26f51e9638887a49d0b063c74248ad891a22b2823c59d25d940ee2ca931293af097c9e044d58dc6135436e89d6874f1f441d3446f819631e2206c6eb0cee1c921d4d4390f690e9e206846e80230e9c1d48010a07303dc8f6503786aa4512426c3b508911f961ac884c88df11bc3f2502586ba4482808c49321f9403632b92609fff10248be488fa24a223c1c34ffd8926530c8404e9f8c5a3a7a7fdc53922190c36186824b0e650d7e1af90949f8322240114fab9586265c0ba8a769f23099449b4f8393ce28527c0c381278916de26d85b722c104160829043023e527a7bfc27723053dc6142925e9edb14e48e44f6385123d8a00cc3a900313d962b5856f0cbd1da613b861d0ed13d8e31885e10d25038e038847701c53bbe41885dc87670ecc7ed47238c3a1c8a759cd4519d2034c6ba4ea3a7021ee25bdc5210a460cb252bcd2d0d1e2dec2078a569ccf19bc79a4b7b8d261114733844a96d70e7c7c347178e2e50125b4cf3d072e3eba2a6c52f0e220cf42a64809891e20225b3c339228d24ee1b3893a9643144c290844695d71ab45374a5788221992382d13d1ffd1b3e3148f708d63164c2ce870488db4dcc96e8e4a802311b400846a99d661c02089c11316d61ac45b384eb14ae48e48f341138d622d9c0898b210d9e2bac88286a88d9f1ac45b3811712760d9452b46b18226052c59046a98fb62da208ac28523a1044e59d8a5680a30d8438687710d521ac43d687af0f62449487a80c716f6446c8c084b70d9e044c08a81470bba043c08685fb00a200a48f54e77848608eca6194648e471c34368836d22662104421911b0f461c8c993872889474d3c25192d528550ece94883b282df01140b741a199863a0c0d08fbe9ce7359c7e182091e01397672e8dad04b23a8a704ce091e5a0ae478d4e5d848a09246ca4d099a123bbca6a82011ce50f7e008854507bd21de43b8e7703fe397273bce771cf53cc67988f6c9e6f158c9da4f319cf20adc7d44cff99fe4d8277fcc9f03fe324277dc4c5098e16ea778cd1f1e7a44c46a24ee99dae34f41028f349dc307ec1088ef89a3f347c78082111a5d3b3673c929f197539de43b81f91cb1397677b81f71e65392ea188e4b29023cf2725d2db03f23982721c3a7075211940084dcf9c86373c72e81f90426392a72ece5d040e38f26e7ce43261a08646e74e6d88ca3906913826908cd37c66f88e6d1dd207dc7904df19be23b341058e409be307fc0fc8e529a5b1a3c2d486929a534c146948d6503f63bfa694c21103f234b268fc1fb0afb07e46b3455b8ab6347c69481fb0af934a668f8efb042234a268fc213042a07f468f4c019802) (ReplayFast.packedGroup 6 0x3ee46b383210853036479e43238bfa3c02190c24b00fa0bc60e18f8685b307d431e4261810a020c1308f00849710cc661424993c6187c5a241df8b2e49320d1c3e707c63efc9c28fb0833b10a47dc419799863a0c0d081930b1a442c75f410b8496092429d919700fa330c085819d1e7a065c19b81a306424b744698e4a83473cf46198c351f861d0410a832b011a359a0cec14b051d042e12582490a76042c178919700fa330c180845d1e7a065c2ab8631033a068c4698322834714ec8cb807d19863cf40cb81de833b14ec8cb807d198608b41914197986630d40ce819703463a0c75f8f871f7e4f742d7859305b20b6c2fa84fb0b6d155e125824905e211742ab853b232e1a4c6fc921f1a5a17d22abcfc303ea14ec8cb807d19863a0c12182510f061f0429d919700fa330c095888524e23ec447c8fb888bb0a2c7c3921f05fd10ce6b380d71f710bc61788f3d23b210ca190c3211acd10ce03e8748864703546b342f182960a52124c24b02160bc429d872904920c8c0a58ad90fd2155426289d5086618fc2f085990d224dd472544338e823904347432384921ca429d9197023a30cc61a8323134e0cac7d7808d0f2604f49b9944925f90c8e12487291e7a42dc3a08d1f25ea392a124c7291e7a14ec08e8c33186a09240a5832315b2532c22e84331f7222242aa8f63098a2754a738521065e23142ab43239e7a063c1808fb9243e0c8c7b187f5118b08b441dc0d91acd0c8e0a5853b232e0c8c11f812b110a2772124c7291e7a14ec08e8c33186a09247d7845d1356503c41d8631285a3f1c13a83610d5a29f241dc11d0aaf503ca658de111123d8c69686bd09c23dc222ed49308b9092679e818f0602092431885570feb077c97a83de83bf3c0479e853b232e3a0c11d80ad249a3ec497b877d0f1e077c6e8922f0e93330c352c0db1f71155e11683df9d9a359a124cf3d0a76465c1808fc3064608fc11e812b20de38a44428fb10492503c35e8fc7093a09d457542499e020e0479e824912fa155c6348c28864714ec08e832303ce07a41ef8de1243e15547b1868f1a5a131c35e86a48e5314ec8cb8667023a0c04144828d118a1ca43a48fc3145e18fc6f0921f0b2a20ea3a4c7e90fea3c043a482091ba251f46b347f58fd230cc61a832b011a024c6b38dd104361fd480248c5851214ec8cb811d0e523ebc4628fc30d061a1c517863f1f72406c7df859714a60f847d848c59f5e04744628f01065e1c64529879304061fd2462cfaf186630d419588a3011a294c6b3879304361fd6741906f15e51e4e1ae89a28e530a2429d9197009e37443948fb88e931d241018e83037206ec0d2906f19863efc75f8fef0af62d7a3a4c087031e268c70982590f263afc3c081b1034a06bc7df8e83198615ec9c745579e0207d430a87f5047a1e4c0d381bf037a1d2475f8fbf02a2330a22ec71911890bc6125814b0aae3cf4085824b130611748db8f3d20fa24d47c382f11c85260e2ab8f3d0496260c22ed21f24aa09e422e49839306092a41dd0031f8d155e125814b0aae052c14981f510752bce0dc81bb02c520ee163883b1f0d2b6606291b51ba110ce1be84331f5d155e125921f0aad26ae1c0837d1f5e3e046814983a43e25f61c085569203210c3fe88aa9077070c0db81c5035a330c7418fbf1d7e16042d28c92886b014441d90ee84c34e346e8424b8216092c0a6843504c246dc1b88faf07420bbc186836f10ad098621a89011f5e0e844be82f304c125f60cc836910af29641268a7484c3215c2f384fd04c23744a1180c5124a447221acb6b0299099e1b7830c8497042c0a68b6b1e7a092c13382f31f0d099e8828f3d04c23744a118925198624047d783a11b7a0bbc0cb93cf1d7d098688289011f5e0e84177843504ce0984a144435886a29da4a7c1f50165215e03e8cc30f4f01bc42b4729819a03446b39219198505de4da8ebe82c73fbc7df410b8216058c0a6921f029a05dc4a787a70e5125ee126949925651e9e1bd8faf15e60d841ae824d14f91ca629d91970e52503c3d347298a76465c3948b27163612047dc494f82ee053429d9197292603146e8897b281e01f466180b7129d25ee05b80b9258a093452a49138196359a3d3c07d2182330a20ec98313290c365b8824d17290666552824d1581058e0b1819902964b247d7837f05de3e1a0ccc14b02c64b24210811716d210748898b9514ea1dcc3bd87130f4e212418641638296042c0b186670332244c0628dd11f7225ec2f4828d212a1a424bdc07d01a2330a489c6571cd224061a890ea90af01c44bd41998daa450494c85e709fa206c1ca839f1f7e46949738f3d1d7e3dcc0cc89aa82c7052c085842110ae058c560871106c63ad45b4824914e9215e33394e10cae031484a8dd082c709340b147b988fe2c323a6c117206d1ca612694b08aaf0be47c3445d947a0934522444f9ba203346b3442195da0934584441fa75a3afa20ed27d16e2477c576424b84960934865424b96da09e452c4249848a09241258900858b181c3b6809703e505de48d908a8217042c0bb814b18620b145b68b070a6a045c3888a73150a1dcc88d874d0e52107c7dc42c5858a2bb42438fb8858b30c4162824d0a6a187498c8fc31062031c942841d150a29d220ec6d50f72165c7d8841d1f710b16162816382c6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3afc0ca8004848b00c485541b3835e015c99a91e52329067e000841b18ee20343c08e830056330c4078757100a202c3c38669033e3afc0ca876100aa053c1ee8dd11f62015c91b419f9d0600ac66180910002106c0d790e1277e05e46b38031014a020c7c38dd105a230148144179844227ea061cfc3018642c404888d71ace3f14000841b004e06cc0dd821f20d5030e7e18fc50122000420d8e8302f2330c0cf8d670062030c0d9cf01010a02943a9878f21924f546e890c72429030e00080911f8a3f0c0bc8cc3033e359c39481c700ae030c8f2807c833f071c7418587083606cc780819f0b0e46541ee83fb1f723ec48a980390f7e0eba0d9cc33186a08840d1c08d033b150419541799d06161c7e281791ace068c0ce8ebe834702440c9938f0efa1e1c9d9805504c637440278fae833b16dc04841798b0e3f140488001033a3c040d18ebf242a014c0c985a711c205e20d1c5870836431c0cfcdd121921e543a791531f7106760488221033e3afc0c9819d066d067e0468091044200040d881eb27ba3e1c16b82d108ad05de5588fb08217089c2dc40919e7a3ee441d8f3d1f720e0c0d14033a046197a001cfef09ae185c1284001821600cc0bb80910002000c74181b911a5000e0008235012200ec05980031f7e0224a298f01033e1a0ca20419f8b023ee46e88fc50cde114c2ff825f20162054402819f031e45520cfc5a30b1e173475f83dd035e37da001c68720ad0006048800104723cf401d80b3011237440698fb8800302447dc8f3d007600040598089064500060488fb91d063cf401d81f5045a029c78081b31f7e19ec0cf80030c0209641ee824b1f620e941e485970e5a000475f82f10c6d00060cf824500010bc66198c3500b60bc419140018b0216943b0880110061e1c3bf817900023fda178c1590b6a40aca2294cd0d36500a12cc19f250e3ec41f0824a80073efc2c08f3d033e3ee47e2869106420f749d2880110061e3c3bf87d700063fda0d9c22d1e0207d401d8c33186a3e4c7d881b31f8a1a0419083f507fa0bc40c790db1f0e1bdc12c42f186420f747c9824b1f6106ce01d8c33186a06cc1ee83f507fa092c0c781911f0e3afc5d38259a63a136a125c4850d7106ce01d81b3031e064403d805b1d7d06ce97b877d0f0e1e3c00290c91d7e37440da91948123068c11a809111a6235c2cc818f034a3efc31d8fc51f7219bc7e28ebf008a46bc0598f01242a02242ff8dd108a6163a048ce8303663efc2c081a11f72330c0d18235186630d40488403008e165c39689e10c0618fa048c3e70a920c840ef80910d063ec47e285a30b9a200c3de848509ad06ce26c81a283170b5c7d741778066042c0c583f128e63f0c74181b302ee3a0c7dc818f0076514c78082030b0e3e4c7d88039084a09641ee83af0f82203c12542599f263ec4212803b28a63c042fe8321232a199c3428dd10c4e19047e241779f7e06540bb41b39f8600eca298f010406161c7dc82591f7e19d40d983dd05e2261434493ad1d7e1fec213c9251ba106ce7df8fb91f8600eca298f010bfa1e5c19082890d1246549d681b31ba10fc60c580331e7a3ee41c1d4790647034c6e84321890a0e0a12ccf931f62109424586b8831700cc0c58045034608c412c82db831e05a212cccc31f86235c7df8231008a514c0598f01011217f46e882db06423afc12c8621105a3ec2190c231008a02cc00981a502da157c0c442db866e06940d9cb431d7d068e3a48f3c8317330c085803303161a9479e418b9d06330c7e18c33186a062c0fa82031e0202340d1818f0342064c75f8f870b5e06cc9f1832b030e0b448d441a39f863a0c0c582031e0207d466181a31f72080c78081f51892023482690bf0c2249d4a1e41a39f72023482681a31f62011c96583c48347068c7e28fc30cd610944bb8b45033a1a220c5c18b1f71094633493a2833b07147c3418b9d06330c6198c35033a3ec40238251031e06840c9938507ee0fc475f8f87281216bc0c590a305b64922128c0470b0e330c12887850e9e092e242848f28a60c8c313419d9d06161c6618c33186a0f8c21288f90d721f040c781a10326203c75f8f8722a616bc7e2818b0d0a4f740c482d100ce525c8c340339ace00cc7d8819d0b2e092c7dc8321085610a2190c0331f6206742cb8d671d060c840fa82011e02181c31f432180663ec41258f931f7e359c7dc819d0082042c21485811ace00c413083210eaa1e047fb81951f0e1ce475f4321890a02920cec0331f620c841ee8d671f86092c0208f93033a3ee4213842903721e2a017c0850bfa38a4313802f20c1109e7df8fc31f7219d46b38e830436109c75f85e104861a4c4fa45e1819a37440d78924884f06543b0932b0c890f7e10f8093065500ce01983df1e7900ce213824b00663f0c22ec599085708cc98b4033884e092c19083dd1ace06747dc803303ea082498b8f010ac242fc0668dd0806710ac3e0880f0b0a00cc8a9808501063f147808dd1043e489a213cd6708ba359c190824b0bc23f0c741842704023c049c687299ba218f60668fb8884f359c190824b0bc23f0c1308e830b160f7401984271f7100ce019905b075d1786741803307ba0674215821b0f861d640528081010651c46e845b78192431c6e8455783ea1f8227dc3e1075d11767668f3c8643) (ReplayFast.packedGroup 6 0x8b412e42db807e423216bc05d07fd098e2a08ad280234e34008860702b646743a3940684c3004c8e1425d811a468a12cccf31ab612746b242518bd20bcc0e6424b8436359a0d9c1ab0b26019e03393dc82ef1a644954027804e05dc64f40678b5e4eec03381b283df07d40f7417782ee3cca122cef726de3572101c05921a507b6289909083ab145493741b380ca17c20d0c1a11f7506560ca8fb483470c5436041a19cfa080c77c419f9b12080c6d0419789262e8a0cacef7040639ea0c9c4f3094505de0688dae829f1ad487640c38ad616c445440a583ea07b2045c1330116000a048c29d1315020e2d485930be9009e0138cbd01a631b2040c42f03a901ee82182e680b702c49f040398d86131480c4037899a147439d40359bc2496a019d14d0a9500ae1ee83c4804f036c0678dcc800704cc0928526800302440018027000208cc3418599214100060018091004e1a0c000841b186630d4741802b031e3e1c0198cc3275a3afc0ca8fbf0b1a134481690db07ba0ff41fd86f71f723ec426d80350072162c1d78f010f861d6401b8d6700ab0804122403780764c72019ce830c021a0c03581930342065c75f85a9218e00ca015ce83004e000c0488001083600ac6618fb9006a3c0401b8d670062080412287550f023fdc0a785811f623efc0e383fb205900de9d68ebf1d0608d4a3c8dd1006e3efc2d280811696412a01bc683018500d60138091271a4b74227402f8c021a0c111881d02421c641ea86388057000c04880271f7200ac06b8d6680571a0c11a8b6b0525009e00180910002106c7e180271f7e15ec0158d67006a01540c7803719863ee422486750b3e4154a3d946f03ea00bc7804055806a000404880031f86009c7df802b0af6106c01b8cc3275a06e401f8ebf0b4a3ee422486750b3e4154a3d81f51e0217f440b86271ba2203402b880500f60f742e64037800202440018fc3004e3efc0158432806b009c7df800301223a0c01a81a1032a107a01ac0010122000c7e180271f7e00ac6b380310436106c32287830eae02940418dd11f72035c6618057231e067a015c02b1d0608c401a8e51198500d60158e830462106c01a8ebf1f722e0440187bd09ae182c7d84035834a42248cc402b800a3c042fe841b040600ac66193ad1d7e06549d68ebf0b4a001478082030bfa15ec40b8dd11f7219d4313880d0f020c6401a8e29180a3e1a015c57b083600ac3c2874f0c4e19d47dc40278122000c3428f87038a0e7c14a40058c1a05e2001c09100023f14001800508ba330c0138fbf006e3afc0cd84330b46330c20d84411f723ec47f7866f0afe1ecc26b40378122000c002845d198606944698432804f0244001945f000b000c7e2809100023a0c02d80051f7e00dc75f80271ba24e3478082011ace11040408fb91f621f0433783e1100e1d82013ce83000a3efc01b8ebf032a000c7e2800100aa1e243de80270103160420d84411f723ec401c84fa806f3f140028fbf0b463a0c2c0805b00060244000841b006e3c041008d6708823ee47d8866f00720f841d787bb0f821fe440389d70b9a37440d981a0806f000c048938d1ba24b74013c63d1acd001602d8e83000a000c7e280910002106c34380271d7e00dc78092150402359c2208fb91f62020466180c3838e0a42040c58b0072064c02983e3169a4e7a013d0c71ba2009c78082011ace3ee406889b51985009e343802680b73a0c00180010836030c7df858101023c0402d8ebf032a05dc6b3818b848a4c449c54177883611040bb8fb880b7000c0d18cc31f8a17fc0488001083606bc7c3805b1ace098412287530f1e43240f18dd104ba062c9e7405b80b600ec57c41a38002106c01587830eae1f0412284d70345020674180c3000a020400141a39f6211046b340819d063efc2c080910002106c96e87991ace004c0058081006202943aa87811fee06840cfcaf91f0d030e7418005000602440008687006e030c0c7829081873c047e28337038e06c46618ebf242a30b49d98d670f1211043bf814f1f6100de04880030d0e3a0c00280278c0e45b2002c0031f8a0244000841b03ea08d411186331ace3c0413085ff048a1d543a987810f1e078c864921504ba37447d790c71f7e16049c5818f215e3e1a001c09100023f0c00281f50006009c78082030b91009e0fa8e5103ea3f0c6198c351d06086c0d18d66800700140fa8fc51f860244000841b198600dc0138f010412359c02288d71f7e15ec33480c305b6000a061c8d71f7e41540d28fb91d7e0f9c827402799863f0c0488001083641a475f80c31f7e15ec0cd8003086630cc61a80268187481c04840379d063f0c00282031e02086c6b381f5000230d4619802704d22202013c08d004d000e66180031f61009e21f832a800b3f147e185fb0122000420d80c31f7e168c3348c77101620343c787f920b200140138cc3033e3afc01b8f01242a4324617864d1ba202142288057266a359a01bc1b928f6087c2ce859f1f8e3ec401b94d11c51067e01f81b920d23c048648426804f00147e28001083631dc4078757101a416440284d71f62009c75f8b811f71009e04880010836069483490551e0208c46b38085004e0292002cfc50002106c63b880f0eae20343c0880b0f1e1e1c0488e830056330c0cf8f01219237441228d670366)) (q (ReplayFast.packedGroup 6 0x46c40bb927b020a0b92354d043153e3dc22a8c2a10aa11a9615482ae8cbf532c11f824303ce07a40b2857920862a7a327c29f2319193652f836915551916a6591e08c8313ac3b791268c7b111496e84468c6f02d48914627842a3cca312ca3715e2237c546461794f22ab45cb4611868e42e22ffc28b288d17c62a787eb018e17c4556864e8be33e0c51c45e1a282179c35445dd850609e44a645cd8cd23d3a2c5c4c70db648422c3c06f0506384229bc49317e113be318937889430e7c79e41938a6e064a0a7c6d3029d077e22081de893f14d43b440518682014223dc4d31965040e1ba810288df14dc4ba4457907e26c221fcecf1dfa3b1a215c5b50d21109e23d848b13aa2d3a20fc35d133d0f161ae8f7e8763150481c43839eba3c7478b434f83f63c5a031c14b00c50c6617c8d088527529c824814680c7487c0314115967628b207cc1c30e0d018e6f0834f00c6445c59a406387060d3c18c80f923b2018c8db834b05f20a4c7218f2e80c7018c88b8b8b022a2c0a1c1c53b0632524c8cb834f222e2d543e78b7880c72d1c0318112869f03e42a4824d13b6044a18cd21f06310c862378c5e8633052c07c8321069e0e0c5a08ad70e26476418c8b1b00e20ec4277812d0f524a841b383ab0eea1dec3e3884927260faa1d8c34f0706476458d807101f22c9c2508b3487070e0c1a7c34f06420ec423f8b1087630d3c1908de107610c8619080f9078a2c9c5a0834b0fd2028c07c8b270fd2189419a858b026204b46be903b0a090f1619083838a92093407c854908ea1c341e24321869e0d2c29d80f9070611d4509919701460c840988d74870737841c1434f81f20cd41a743f1849a4aca1a7c54912f503e60a580f886471f5483a40f9a43e03e2124c649147503e607c824923b60c8c038848d069e378435e900319b2098494191b51bd90d3e29c91db081e37846668131088e01040bd4323a3b62c6c27885cd1bc210aa07cd21f01f2092419a807109de46e441c40f9866a09248ed88390f621ff43d687cd018e173414280f906961d345728add115611f494e40f9849203e41428667069e46dc17c842681f3092414291db066a0c8c1a580f886471d3421f883d15c903e68ed83351bc2107c07c42e38d9222aa124d1db0646092458c85cd05c5092690f824887132cec5274249864609248ed90191bc204c409684c707e201c46f083890d7a360466c8fa91fd6036403e81c31ec10fc65ae8b5329a62b141f8442b96362c5458b86af23de03ec281810d20264aa2191d01909ba04b40988de10492524c46791db0646115c038842b16622cac07d86af23de38ac67b850320ed115e58d8b15162e02e407d86af23de38ac67b850301ae4052191d1db0492233c0989019098e524c19a8457093e01c4191826d0bba09849418eb309af032c06c8de2893f438c59d8a2a88af46dc17c80c51ab23e6c0668dca885702e423b8ccd1bc60984941432380e21d341918afb017211dc13585f087e32d4c5458ae28493487c12442e38f9e2cba124c2e323b60cd41248b97167e53a4191827b0855092617183350e1a0fc4124834b15aa441c3dc43f19bc2127a124c9350492283a171c1311bc2476c2a4833505c60d3c22b84d70bc201c41f8858688af0cd42ff858b08ae0f222ffc33529320ec2171c34b1bc21af419a82e309ae03e403885870d5a0c8c7f580d91b01161e9228b8e81f327bc5ab8b6111e209ec07c42e3866a0b8c38683350b0e0e0a20fc70d0b0e107a22cd42708b117c63ad80e28bc32c7423f8ae68bbb333462f80d91959173680c84c52042378429c840f23b6508c098926c8b9301c42468ccc8b6f48dc804458f80ba408224fc49f167d0b8e171858ba2422cd2171c33505c5135e88b8b36885f50dc82484fa84930d84a4e87ad04fa092421743838e1a0d2c19a84d704f60e0a2c3c6c906c244922bdcf27137114ce385833289f711f487f44d98d5a3cb226bd2b9140913466ea91be89472514037924f096e475224fd1211665116643793b11531115e22b94752571115e1b38ad088a711f448588210dd619a422c42cd8d9a0b32228d15f21e6494a13ec61f04fa528c8a2850321f5113e0648d50887f1d345734435891a01c41498ca488672b9499d8b028857284423f834b161d0e26353850518450e161b0842a8493092413d886d10d610aa124c70d070a0e2432187ad0f5e1ec4063913b223646048fc8143096e140c0a385dd016a12fc80f8249232627aa124c8c9138a0922217c0c70286140c0a380b9120e241421a442ba61e10d2214c1f5069d109e1498f2e8157104c0558ffa884b2b2c3e78ace85c70f241b782e31481107e47b8b5487630ec423f8b0287631c3447b40f9a3e603e429986ab09e20e3419186ed0f5e1ec436586c7204e446c3fe849f07621bcc375857f07ca1c3c74043f581a6036462543f1a1c625ec88b86331bea2c142248afd076a1f3c57343d581ae33721e4c6c9120247ea1e2c6c9049a403c51e43b18a6645721d2c07118dd0d7e55687ad06bd0e0e19a836107121eb43d780c7155a446c445888d0286140c02890ee864713c464e432196c212045ba431996361204593426584be099464442f185e2377c06b8ce685e303440648d7285cf0b9c69280d119b50b9e06480d71b4509762af85690c7d00b601683b0845b) (ReplayFast.packedGroup 6 0x24ec4b0417582ea25a2139c09102960bcc17780dd04e60d3400a874d05db190427582ed067a447c875836512910bb64ae894b11be25920bac95d210e25ba048c14b002a03740ba82ed04e6024417d844d08390bee29782fb226e4c544cd42fb92da13a44b7409185da53840a5874d0c86195c20e87db012105d61a6801502ea052c17d852f0fb616fc3ed937e85f72bdc3a3829d96162a243ef8b0882eb0bec139828b069a00540a583950e9a4b9c0ba8ec1053a1c5c37b8f6f112d0a762b0816709dd05d625087db09d6189206ec0dd04e605d40a582ef069a005414e86eb15ee1d1a14ec14b05de00543758b0b15120dac5194175872a0a2c1a680150e9a39a432b83951cd2190c0a582ef02ea0a741b18746853b01bc275829d0dbe4e5405b8a5482eb128c51981751511128e14e86df15d105d61b4817481bb052c2a6827301ba12e426f86eb09462e5226fc14b0fb61b2a25cc18f089b0d34319828b016208fc1218541002a0bec3c5844d0dd2104c3a4937c81bb09cc2a6867f0e9a0e540a58711031e0a2c08b86ed123e2dbc48e85350e2e12e42af8b7d0cae137c8e694e11bf2531403e80dc8ddb1bb4a7086430cae0a749628bcf16c919fe3a683950296199c3ed927d0cfe02d405c909509be2d8a3a6c39505160d3400a80b1031a18cc7bc823f0e2e1db449f46ed8dbe2aa43768a5c8d971b2c18645bfa26e447c564454d84e6052c0c7828b069a00543758421016218cc121878b08910a0e30e854c84e70a0c139834d002a0bcc0a582ef0b7e19064af911f12d116fe17782f3094213aca0887eb018e16fa141c273073e0e540a582ef069a00541418a2309421d34544428389420a0c583807f0c810a0e3a682831e820da4519471389422a22320c6df15dd128619e800087d3445c57f4273829612841f482ed002a09cc4b689950e2213ac29793cb0c821f6419e87f301ea263c353905f12fd09ce250834d002a09ca241c7d9067a2e1c241811284e71c4c21982730dd62e42389c7130e9e2e2a389c0fb0fb21c4a3a7cb870e9b01bc247928a8e930bb49d7946e8943052c1f4801505da0d343ed8749049a0cf43a6899316da19fc25080b112251d3619e86ad05da0d3487583650e7e25523a4cb0723ae25a239ac7d9131a1cfc5c24713a7962c221f4c3e90fe200543898a8d0e6a052c5604747867a43aa39ac4eb137e4f2c55080f51602417a389c14b002a0fa43f8911f0867126c5848b0d279613ac24780f5282226fc3f6843315ca1f2c88d8af10b12299482f43e9829600541a68735144613c43f886ad07d20cf457a871287d314fc54483e92796123c8008a8101ea1fb42c4933b0f96446c1d5924115051cd60a592bb0fe200548038b070d5a0934a448aed1d522b82389d0eb06c70d8c1b28a208de73c0c7ba4175831e05d2365d343254109ce19e86ca82eb09cc0ba86f28def22dc45c87168de73a9441293d1279e3b4479f825f1b61061e95892cd172503760c380dd1d5a38ea00ac14b002914a627c940883231c34364900e830f03746438191191d03766568ead1cc100668ed86330a72295a00ac71300320054294853f01ba0dcc1b88187044e099c1b593da81bb005429f85290e2600641a391a9052e037488282ef030e089c13386d106da0b2c3d0902706d60b8e83a8a6a84cf4af45c44227a22e2ada06ec0150a7e1c4c00c80dd030f445c4c640dd8dee46dc38980150a820d1c8d482d110ae0e7c1338e84802b0e543898019002a0bbc8db80dd132e36f41e4899481bb00548db82ef0e2600641cf80dd14ea29dc9fa90df05c5037606e836f00de09cc05b8ca11b6206168aa947081bb2e5403793f504e602dc3b5875f01ba027455e80f50de636fa00ac71300320bec882801512aa257c3638996802b006417d9105073e1c4c08e8347002a492c0f38227030e4efc9ee8185103e01942af86d7001241940cb908d1739089e07a94cb044e1c343a3888914420db488b86d1238e29ac3b29415018e1e7c89d814705961cd405a80b9052e190c5318b7b26651d1e1b78e84844f29dc7d5944b1065005655e801905f6441408e8347044e53046e98297002a06143a34227844e40a414b8747030e06142b590a88e8f3a14a25836f2212288239ccabd1566012411d47299b922a1a389c71305de0064394852f224e1fac06386eb0fb6266c8f389588e5346dc389c6f7220a1c4c00c84eb28221fac297864100de252455689608e271bdc882801909d61bac40c941126521faca26895a8e1f2ab468846f780320bea379ccad27ee383a376c4eb237645e200fc01f0026002c00d86448dd714bc03786408d970a0c250401982960062363c6d12689162e29f8373256a48ac7ce80fd0b15006600c86c705da0bcc36586db972a2b0438686d1201e29d2365c2ed05e614bc89387eb0d961b4e5648aad14491b2e27583bf210e2dd446f8a7c8d8f0bb400c87db25d2093427888ab104220a489d90dd05ca1ffc90b8a2085cb04741a38b7122d64df200cc2ed25d60bcc1a3837329960b9400c8717256a14fc91585631ff2162a172c373050e0bb417982e50d8e2e445608a7506d24cfa363c2f325d614fc9e580f50b1650ba172c71906e60bb497583470fb613c412692b5023a0a5c1728a59154a1aae366943306d24272172c537152d0416a65816702ca))) (q (q (ReplayFast.packedGroup 6 0x40e00a837507420a1c08141878a5e449c3f580c7030e2c345428a78830f14bc89387eb018e13ac2478187146e0a0c52e4187950a10ca083d0751716120c581401f8fb6007c08386e7061a1b24386900f10ad041e019801f0fb60d3400a837524fa46dc3738421067a52d47be4105a36e00ca00fc105003e1f6c1a692c901ba1dec42491fb0e8e2c2a082c1071b6a03fc01983710fb602c4373834d002a061c1458633031a090c4268199020a13842504199a5aa1e9c03e8cb5195e1c8465c418789e236d407a803306e2007c3ed8015068e0a1c0868f8f0ea236f441586ad030d041e37386bd0d5a00547d4401f8066041c00f801506ea17cc1a681190fb602c4373819903d20a7c539833d06ca43aa14fc6ad067a52248758365149907a658387c915c10666256947f09261b842a38541095a0ed499d8fdd0246104c69085270e2a4d1a083c34d0fb600cc08c91b7002a1ab40cc8735050e041a0ccc9db15fd041e37386ad0d7a189426c401f89260d3408c83750a8e005408e92b50e32007c3118db521e2041c0f480ff0762157c14f4119802a17fa019c14b006502460ab9485134100ce08c8091033200cc15240fb8d6603ec22f42a5958628841b780b7028e1dec42491bf0549099e29f826715790a96511828b016e0dbc0a387752302226444b80150bc2271454e4267813a10c473a40338a5e04640488199069a005401984eb0a9e1fbc3e3918104ce288c85c835122f61b1425e9141054a28641f6848b00e2269450d83eb01ea0eac1d691f7143d0a96275854f155a1faa133c52f09d6153c3868175226e28541df8929143505d6247870d0e0a453a019c1190122289c05b803302ea288a019c34d002a42e41a883ed028e00cc5554175816e14bc2479001105e1fac54780c7077e05044978aaa829f269484c411985ca0d3400a819902ea42e4152809106fe047408c801505161c3436889df201e1d9444188890bc227145264119802a0a2c493892316e229dc29a917904ce1dd429f84f7029e46042e89445138a2d6c8a085e7246a0462172c19902ea0a940488df505ca1c34368921d201e4f9a172c015069a42e41a882e482eb024415282ed064205d438686d1201e46ac5398a590a061c8a190c2ed054a02440cc8b9316e2443430e8535023a099c29f8a7709262dc45c98487002a45e413c87750eee46043e8875f138a11c49708b5b16fe01bc91a8545132e42041438f2885db0a94048819902ea0b9492e884110862114423902723021f4487c86c705c629cc3d58a63138a229452642e58836005453b911f22f22c2c3ba8db523021e8c07a82e5021227148e390e900d62d6c4cb81730bda0a1c0e942a78a5e449c089892917190a9604882a50a5e13ac4ec85f0854b02441a68015054a0a2c85c835109d6504489587eb018e051c08780cf819e3cba152c3bf09d6421ca0887eb0fda031c3e5917914be29ec24291170c3a4f2c5388a8701ea14fc280809d1579046623d868a81230d340cc910501221c4c1a68199220a005404883630daa151c08c814f09ee0a9c9f58707220a3fcc7c78a33116e0e5c8808f2f04f22c1a08cc199220a024400a834d245a0fa2048c01503320244882814f054e13ac00a834d28221fbc8c08f8712720432048c34d03321b54882811909d6024400a854f0fde46048c491171f0e2714176833d10362b7a14ed20d1c8a0c8208cc1990daa441408c827381ea4f2a08cc0b1002a0d349be916f02321cf4152835109bd066614e81990db6066414e84eb28221fac36984eb28221fac063852f13ce4d6a113c0b1044e4df20ccc29d03322b0420e8ac1069a005408e92b504e60dcc311852b172229d45b782790c3a0da47c582231e45066614e81990b1613ac1a6801500fe16fc7c3429d881a1f6c97484e50fb61034974852d0f4a0a72296c24d09e250cc3ff882921ba0b92206c1990fb614b41268aa5069a00542068a23051650d4a1f440d8d5a0d3400a94890e7e2a744af933b095a0a1c07a92e326924ad43b387511512446c415833d081a3c82296c7db069a0054296828b286a0e841a880dd207e1dd2296c1990fb613c4366852d0f4a1084583848922c62b82296c24d023a4ad41b982970a561aac52c44e595861c3490d40dda22603740a342278c6607520ccc19909ca14b499284e5033214b497488ab13b61ff411392d1171114b63ed852f0a9e1fb48139075171e279c55d41998a5a0e5c0cc80150a9a0d8c7c7454d80fe1532312c0b11aae03647cc45bf867a1892296c1990a5a15342109325200e089a2a6c19909ca1f6c048854f0fda409c83a8113160647fc537452d83320054058807f0a5a1074560452d8d5a1af47968d5701aa48941134199823a4ad413983730a5613942968199264a1ab4366894101f63b22296c0910a9e1fb481387db20ea2e2c5378809157514aea5287190a8236d407b8bf889df0dbc40844e98cea3cd226fd0eb097324e471144a3a0f61912250d09f0cbd11365c88b0914ea0d94861441da23e2c2208fd4cb02ce059408f4347802a42f2139c34704e50dae36b84fd22710d8e1b18a3306d22a220c2c18519750bee284906684e700544b3417586da512a06ec0b71465007e1a383730e32007a048c52d0a56044a00ac0dd002a024417782f3029609cc0ba82fb223e257a17dc11713b2) (ReplayFast.packedGroup 6 0x298450584f1049a1ab44f9813f267627a43e78071291227f480a8637141104fe1c081d710ce21a408189cd223e26f45308a0b09e2045c07a829f22c904261de87ac820705f40818a0d220a282c08489db050504260818a0d220a282c12689f30a820dcc38c8547069204744338869092614dc45189fd0f9e27a4754933b299e26f2081c349027e0a9c4de836d13be442449990eb0eca05cc15882b3138a1e6c08491c70ca627a426e806b066e0a0c17985ed0a7e040c0e8413f827e05f60be87e8827f282c364811d10ce21a41c081d7049a27cc24489e90f9e458c4fe813f141105f623f89cd070205f41638a0d236e26f2163c17d141a1fa41638359222e0d044e08283070e43d450584f70f5e1ec428185092236460488c87270d4e0bd482e8e7f01ea12b44d289e882fb1fa40be835b137905f638687e906c20f2447b8a0b02fa0a0a153c17d054b0e040eb417d82fa0d043f482ef067a27341b889a306de3e3a0bec4f702fa1fa41b090f5070e140c28487af111e446c07a905d0d4e450a0bec17d069200020bec9cd05de13dc29f81030616493c4a282970eca20c425b817d0d4e43bc29a89f3054a45ac1db42a589ee14fc08184ab183d05f617784f702fa417214fc36513450a2e23c83a907190a0e1418a0125122cec4d44287877e152c089428389d60a0c50394110fd6031c8f389a88507075c3ed8a05050626ec297835910ca218c1a08943070e43d426e84b70f5a1ebc284879f22360b2c39382970d4e456c3f28a02850746dc4e58947135105d613681750309099e48c89ae83d31d040fc82131e2d074e84d81d31d2e081c72741d383fe086478b419988fa11dc58c418d9d2a3d7c7f8867b1fd1061e0c38f4b1ea619ac7aa4187830e19d43378f58830f17347a641859fbe19cc33c8fec82eb19c433d8fe482bf057c06580d31aa1057e6e180d919bd053e1038d84828b07e4676849d1a45047e10882051bfe127476941198822112a087c217040a393a083c26f1cae38f412b8e36820b082476f41038c163bb207ece9f048503ee72e8d9e81bf12e47c340158296005206ec4f725a500ce1b88e14804714fc056812b095d007e056941c802b007c0838033069a0054081802305164a6485c834706a203743b987750ef6409c8c0884901be47e425b929920ea03ec27b92d30f4e043a07dd19316a1037e4e28b5a80470d340198103020e008c96480dd0ef6212406f80fb237e1d1c58340fb8e8e28ca06fca7717262c2c13c833d16d1008e1a68033003e040c47186d9020e005408e80fd01be03ec29f84f7020a03d4011826d050e046452c8a7312aa187422a806f14c615147fe901119690466386900f155a12dc3b2810c80470dc41a680150045041627b853f002a0dc42f9811d069a061c73a905d157a15442cd80ad014e3dc482185690c9d008e29f802281f71c340828a5914e629ac30e80fa820b479c556877b0faa21248df90751709037e07e801500660dc42f9811d069a007c08188e3020e36d406f82870aa2041443a8f7106d601f43d38cba820b419497e80bf27b602dc1b78dd681bf36d405885f3023a1b6406f80f520ca4bf405f810514e62e145568322820b13bc17187d50fba031c3e687510f56053c53140fd869a00cc081810714ee02dc1a68033020600540ba8287132e01bc0c28dca81bf21d407e80ff01be41eca0a864503ce104c04d871d0e36102406285e302fe229484181d281bf02c42a0855111661ce200fc107003e29d405b810516121c4408b8365150a1dd43bb877b0f8e1d7c4248119172a403c03681450e6612dc25e84bb16fa2e443218df516de14d4285840b24ea2d64038848107d6108c06f4119820e007c0828b0900660d3408c833d08990416083801f14ea04145ca870d201e479c556806d096e1dec3b287d516fa21248df8b9120ea2e1c087806b00de01c44ca815f16b1008e09580fd01fe008a083c107031a14bc019834d224e1fac3f69027023e0fb40cc870d226e2ab4516848520ea2a1c9498a310c3a252c27b92d31469066629791270fd6031c00a896b033242e41a8943a833314bc89387ed2236066451c945714f5066629791270fd6031c05b8a85028224bc587411f8a5e449c3f690270fd600cc36c834d002a0dc41df86110be6238c08f870d155a07a452d9075150e12145368615252606644ab41e98a5e449c3f58aad0e1a0efc8b981e9091e14bc00a83710be60efc89386d9069a2a1c94986150c3a06644a841e98a5e449c4948112823f0dc400a8611077e14bc89387ed204e1f2c36c834d023e297c53d9075090a18745389293150e099c4ad870b01fe03f4251411f8a5e00541b885f30c220efc89387ed204e1fac06386d9069a02dc0a08509023e2dcc83a8a87090a2e3430a9293133206661438198823f14bc89387eb018e02dc0a0850906e2005430883bf0fee1d8c3f69027069a123c2c38357013a41d4153853f157a03fc07e8023050e1ca2011c4f70be61b6473b86b1211a41ec011811f03ce518c11f4199a0f6061c095842d2829061e27b853f0be6047473a8abd20ba3dac1dd80ad014e1ad43544107831a14bc00f94b3020e0a2c0bac3470065041e0cc852f224e1fb481387eb09d6063400f80330c2e123c9498175050e0d1c0c3810682eb25640ba899a83330fb40c6c033069a)) (q (ReplayFast.packedGroup 6 0x7672f8f1a801f007400781cd02122364139911711a213dc82e86a709d614bc57a889f047a224c4f388dd04a2091c1a88335027508f629791270fda446c35384eb15ea227c0ab815d205246dc19a8c2111b904ee49e87f282131b9c0e694850d5a14bc59c80f50211007611e801c8213055c0ae9482803b04ec19a81cd08fe0074084823f06a20d74439825182b6057408e8a7e847f45241c388b50f6a459c1434109a28e056c0ae835106c2245c4618835023a14ca00ec15d039a11fc09d833502b604241a8836106ba0074461811d0fb60ccc496870b09ee41743539134803b11fc00e8ac710e500760e6847f0fb6007445f4109839a04ec19a9146803b1c642a381090aee15cc00e85670a7e047418a823f04a210e498d8419201a1aea128c15d02b6047453f837702760d2c059871902120734007857302ae00742b383bf0c7e10648068318847f15dc2b3823e847b04b409dc1cd047a0d0427594110fee1edca63813a847b055c0ae90288213073423f8341047a22ec43982770a5e0a2c8af835d204a0f1445781090a12139c05a849f1142408c453423d868208f4128826f06ba0d84448426f868209f4059834b0001094608e815b02ba091c53f834b06a209f4059423d9676221a0e6c1cd047a2cec44142478e32536211ec00f11aa073690f80630aee055c2b3815d0d76461a0b0c67d0ac904ee096812b020f056c0ab8f79261202ca048c23d1b9e02ca007c015016615dc0ad815702b2159c0ae82a7020e05840e68091120633fc123800f05920adc17986bb260e3aaa048c161054e0a0c2bb856701220bcc97586bb05c604ec09b8e648123058408382a7012107360b08107054e0a0c1c78090801f0054059815b001e15ea048c0150166056c007857b05060d240ab8159039a018c00a80b30aee056c007856702ba04ec09b89a1012227942f485ed23ea110470e8e3f05320a92123c15b02ae05640ae890319fe0b2471b8e3503f633e20b0c107050600540598161048e0e6c14f424782c2041c1538283109e091c14c834910a9058608382a705060054059838f02c2213c1388283071e0a9c79741618ae6056c0ab81590ace05740b08bdf132226e44668e5317ba18fc14c826f062621ca083c283020e0e3c15380150166056c0ab815d087e04dc60f4107854e0054059815702b20b1c176810704a215dc2b386bb05ca226a083c0150166056c0ab815910a60584083887085db0a0c1cd85f285cb056c0ab86ad1ec23c640fb8e9a85c70a0c00a80b302b6055c0ae8e3f05c6138a163c2a70506005405985770ae6056c0ab856702ba18e471f84e3058e17cc17786bb05c7393415c813718010b1e0ad81571446187c1c142a7873a0a0a14fc15702b205740b08e6f0ada38e2141c01501660a7c1a2828302b60574194887302b6056455f429f802a02cc1a2829e854b22dc24788ba853f0054059815b02ae392c1c98f8685070054059833b02b60574184413fa0a624c409f81ea84cf157c91142418a264bc20b4d35f02d201140be423f93ca12ca0f4c5490499075e1f08cc683a30864730417d8ab608fc059414383d21d0476f82071eb9040e12089110165037606e8a3906c228a206ec35d279902ce08180b302fa0a9c08184eb28221fac06380b3150a099a059c17d053e1fa408180dd0a5e02cc27594110fda409c88d9075050613dc0a189d322961a9c411414381ba040ca0887eb018e0cd436a81d10d4e1fcc284870b0e7a0d440a141d189ee03741cd91a682fb040c2a480dd0692053209fc31525f9037606e861b0205037608181d70a7e124c05981d1027e05f41b8811d020613ac03f87db13f2284c2a587eb0fde031c8c09189066e0374a2e8a870a121c2c0a0832f17ea40f20e8c17d027e0ddc87886230c1a0a9424981d0854b040c0ebd1730505074629f8cfa82fb05f408184eb027e07443f482a528221fac0638a8504ce222442d8a6103ad05f608184eb28221fb4813817d027e07443f4886110be040c1528a61054f1f6c4e842a58166274c0818457154d07460e882a516ce040a152c355083d0746152838103a10a9615287f70f6e0d041c642a5a63e040a09fc1030a92053409f810309d60a944d9807f136e47fc4ce42a5820601fc08184eb054a152c46f87eb018e4b5a152c10313b2271a0bed075050504fe08184eb28221fb48139075050614fc08e93cb01ea04f409f8373247504fe08184eb28221fac06389c3016702cc09f81030a5e44dc89387eb155a267c081870d0d4e13ac3f9833502fa0a0c29f811d04e604f209fc17d050614fc09f84f722e203d49e58102827f040c3ed807f13ee1c3c13340b382061f6c0be82830a7e04ac059917120be13dc15240b382061f6c14f87e902560a9c29791370e1a02cc4e8807f210e449c4e38f6b027e2a1c30e9299139d02ce08187db053e1fa409582a7077e3f847c28125025604c40be82830a7e12942cd80471ed61864059801b058e1ad41718329205e0e541b542e3824a04c415482ef06e20cbc1b58408858f4844940869d205d0a9e0be82830a7e040c2c48e75054b26fc4f6429f820615245ea41d19196267a0bec17d0fd2243c081417d89360a9209fd2970207040c8879288820705f408189cd027e28348ef91f114160a9c4de413f8206273408b838103ae219c434911f137a) (ReplayFast.packedGroup 6 0x27c2259c1e10a86127c049853b095e10b490f806302b64b7492b8a1d0c1a4e5c08e83210a4e0c9c6f0919709661a4c09593c31be5152e27980228a6f419420f44af84d20cac26584ae8a5b1c34028c34100a244bc3b8449f893e1314963449f88ce144424f8554815b02b40b28242893f119c28892012042524c59d83ad89e613e424f8a5d14a229bc0388481075a204c666449f8702026423a8a9b02250f5624f8f4c81b70f5406d43338a5a14dc1998c7c8a6f083c1098c7e8a5b32a4642820b197d127e10c8e58884725c42408972869f103c31783208667086464f429b9a9e32c406b8f888437127c11441dd9ae2084c69d418588d611a426289fe82a3071c14a4061811201847e040258846002c9a983c50b3a09440f783c526a6054434e802482a32ae48fb892a824f188468b40e997322e6c293409f981a303c2934025824e12941a78537030a04140939353094a14dc78483a302aa115419981bf034e108c01f8025078a086c76c8ca91d4e3d4c074808507ca014c2d2857f0a961d2c04f829b02a207743f3434f88f608541a7447b9a5e07f46be439187360cce211800b094a049c2989353078a167412881ee826b2edc5ff8c1c824f049c09a847b0d364d4c2ce83c50a5a108c00584b907220ccc214839b1d5d0e46031839102990fd672283f48a9711540c78423007e4d4c252853719523d1c7538f5300a647742bf83e5013d0dae2d4836a8a6f108c01f8c4f078a33bc012800b08aa4d4c69c83a31a7e16142a5856f0d2a1a74698815501d234cc0df81a71a7a343c29b80530b4a07bc68c85fd03b647aa2a5c47b0a7e2ae22a2c1bd26a114de46d9353189e188469c44fb84d2112a21ac27f0a720f74207843509f616dc03c44fb80ae163a063c4fb0eb6031c3e686e48a67198c45e4485822612142398b768a03034c0668c4e87ab034428040db956a036c1ea452f8f3a30da02ac0150a2500c6018805483c7311c3388c3e80ab021402a87550ea61e043c78ff70ab2078a296c69d13c905860b08e6b1ef60b0470b452b8692128212bc2570c41144e031814c8a1741fc2cb83828923173c23e84908a03391455a80c91a75137e2c98457089a05f211ec59906e5061e2cc84de830b3b2c11e82091a6105d60c381750cee06120cbc34b032d13be1f4844889d74d4c22244e79a9633dc15c8d8089cb530c1c14299823a0c820fac1f50531138e0fa8552827f07d409f44df83ea428215bc1f522290a7e0fa82b682d307d40b440b383ea0a7a00fc01f0165008e01180b281fb03f40594227844e02ca26ec7390165006600c80b2802b0054059425d83ea097226cc1f5248d13560fa90d6886b07d421a40ab815602ca25ec1f5182512ee0fa871e833b07d40ce44b983ea1e6225bcffb016512ce7b180b2895f07d473641f183ea07c222dc1f508b512b60fa86ee894b07d4758412183ea0482251c1f522d912860fa93e2879707d41e5449f83ea3e5224ec1f5291d0cde19b80b2891707d4a68448983ea41aa241c1f50de111ee0fa904688f307d4985447183ea40ea22fc1f50c75115e0fa920688ab07d4842444f83ea1afa226c1f5259d10ce0fa88fe886307d4498442d9bea02ca134c1f504d1108e0fa9300884336d4059441f957a02ca20ec1f5207910660fa9362881b07d440e440b83ea2f92204d37d01650fb60fa922687d707d482643e983ea4d7a1e4c1f526710f160fa9302877f07d490c43bd83ea16e21ddc1f520a90ede0fa9052875307d4828417183ea05c21d0c1f520610e5631680b2847308e40594233846602ca0b2c16501650e4e0fa9070845f08bc0594231846202ca11ac235016502c605880b2815b02b40594229845202ca112c2250165087e10f80b28447088c0594221844202ca053c0a7016505b60fa816c851f07d4147429183ea0a420f5c1f503d50e3e31580b285130a2405943878c6602ca1c1c1f50c7d090e12180b286ff18d4059416782ce02ca1bac631016508ee11d80b286e707d431c432b83ea0caa0f3c1e7016507de5fd837303f207dc5f04373980607fc5ec42b184b20ac46ff820519dd0dc61588cec84b3096469881f91a35096610882051d9505160a283711ea505160fc82131e25047e694811f1c1609640fd8e03093a3bd208fc11f028a285a1b8c2071dad0db67da8e7b041e3cca1b5c60d058d007e444801e86cb22249ab407b911201ea1adc8891ffd0d5e44484d4869b2224367434b911245fa1a3c8890e2d0cde4449444866b22244604323911244a2190c88929cd0c66444940c86272224a0a430d9112410a185c8890bc50bd6444903485e722248ce42ef911245da176c88920c50b96444902a85c7222420442c9911240ba163c8890af10ade2b394b8854f0a9c74881ff1e250a9e10c82071c910a960fc8c7a826f04dc685429f84ba1f4a14cd04d02050a2e666844f1b8509f61b3948a803b380400e827c84570d2411542879e32381c24e8f0a85072fec60a81fb1789007615c801c84fb383467842738b6a17ba137c5711d6d092e1258e831a1a087474b424b84de092c7e1426f8432085c6be42518ade51548fb86c0847f387c7b382b91f4908f678f8d4903f63b9210dccf51c0907369908cea82774f7c5dc4137826e086c7ad820d026f35ec1078d428213268466081371cc63aec6ab82b71a01)))) (q (q (q (ReplayFast.packedGroup 6 0x3564004839f0296000400a820505b21a0c14681890706181408783bb048605b423c800b143a042a0c4c2170b3239e2004c397002a1654004811d145e0e0a004c015072e165422f82f50086052c0008205073e06941488687021e11741dd816d075209741c184030012002ca118605031228741708eeb07b60d8c919842705ce325a0d2c015072e010c000839f034a0ea49b341a58b2a117c17a820526ce06941708eeb2466028c3264319863234aa0facd2703ea357a18ccd4103f2358a17ac3650ae60e0a175cbeb17da149a166cf33042e3962165c82701da0aba152cc8303fe3262021c043073e0b2a014c02904160a92165d2dd25ea00540988e4a854b0a9463e4043a5ea010c143c13109d9042e78882870909010e0958595002a0e0c30182d9056e4d1c36088e7021614fc27b8043249a4504269913e854f155c2754297863e0c7485a426b9b5236943378da2833f181c07d8120829f36340cf8219029d06560ca826b040e0864723426b9e1e07fc746414f829e3632128cd71040a3c3a121c599009205b211dc23b1a4e0874789423b840e08146bb4225849612840e941a1854e0682100c599070507f668e8d3303f235320fac1f91a7907ae1038d7c821f043c00a409784d210c404b81ea83e7006c006894e83b3076472541df8972002c43e416982d2038a0edc48907d21a2a0ecc14325ea3bc20c5ce4b089a3bc200cc1f725ea00620bdc53f05e905e61b0838b22061eb43d8850922764604955873082e702c42a54031840200c20a9c2010315008e05880228217158412840fd81a2140207dc6a3096503ce0ad836a81cf138c11240e3a61208ea067c15d0d3a0b1a05ec00f208102ae9d483b080db02f41d3814680c32b941268ada80a714ec90089350a76465c029800700da120403880ab0a0e0182055c3cd121a2424031409b92c6090a036c8fd11f6018e1a0838480c3487c29d9493000e0eb42aa4053800e487c47588ef168e0d841c040299dfe31f200ccbfb003207e41038c108033300c0fe8c2a800f00a48ed840f000e14e446780630a8637842aa80390982131426384c92042508c07281e5003202d41f6926d00c2052c0958125000601b4328840f270e077c1a6834f0d461a6c1bd82eb08b2051c3ba877b230221244e2805323f6026c7128b5681370d0c8fd8b1c80db405c83681d280d702a404d406982fa10649844053963629445b0834306bd00a601480199bc2001c00c8289019d00a6199802923b6031400380630296033c8da842d04e2014c0388b1d162a1c3403640539b7e36ac63c81b91b2207fc6e84029a3b637840628063019e03f413d8028800f14e40319493232e378400380cf01fa09ec0628029868600a47c38f3d1f7203440e18cc280530d0c6e840079bc214e48cb8063000e03f40674007800e14e48cb88cf02962c6ca498b3108ee40642638063005202e41358dcd0eb6038c108928e8053524c06240078296406426484c7098a378429c91972926018c06780ab067e03f4003805300d202a401440699d3a01a40bd804b027a45bc08e8a4680d3148421b81f50e75014e00380630a72465c6f09019019e03f4a4980ab067e132426384c5241e00a422484470a421cec341826924d100a605781250256003c36680c5236a10b41b481470eea46043d190e705960b34035829702e603cc0348fc0800f018c29c91971bc2406406780fd2926132426284c10836150c0ab906d241e43540ec80af024a04ac07d81a511ae05e40db81b9018a46d421680691b8a31ac6cf8dc31b2a37046c18fc100520f9c0a981db00a60e8c2bf83af01ce001a07dc15703e61a3c349810b037e06ac06291b501f610b20f9c62f216a0d1c18c87370d21076622484470a46106409e40fd81620e1c0f9828920da090a055c0cf0a72465c6f08063236e076405880ab03e60a2483680fc867f2a443e78a9283b3524c0318433236e03148da833f1b4210b40ec8424885b28fc3e78a3a844f1e2c9b884ee83e702c41c38448819f406427c84f3098e052c4678063019e10b405884b7070e02ac113852108221124025872b20da389c1e381030d12157c0f98665236e1cf417e887f055d033e80c84f309f213040a5853900c6150c14780cf1d3a14b40ce9308819f052c14780cf11a6016c34940cf80c6052c14780cf1c9510ae2d7842a8a6b0f841f38c9503fe3202296c3bb09dd12ce193860e867f0d0c19f8424893f127c5ec8be704262f8224fc49f04160864608449f9856083c60143338a86127c046819d09824062067c543011a14e4134863d008e12bc0ce84c1018a07bc2b088cf09260f1c26584cd099e052c2b483bd25ba018c34694871bf6016c19982ff019e2f3224fc2690a72112c25c901909f213cc74e43f1998633643908cd482bf057c6998dad019a3c921f5c26907d628721c0c5350a5909be24f80930a8614ec257842d09661f14137838125ba1a3a1c0c53b09661db42a1849f012612bc29b841e84df14ec137855485370fc453e426fa43e0e042a1849f012614ec25782890966088402782ff0a360f7c95f94712926510c14d826f103112ce2a1849f012614ec257806327224e5c259811d044204f429bc0bf1bc24192259c4b30a86127c049853b095e10b490f806302b618349cb811d064202fca38856306ea090c29b85932696) (ReplayFast.packedGroup 6 0x892000c009002a0d14000421186760662105c21519510776105800903ba189c6ae41dd843a0772105c13b1e9a08446b841fb8a3202220e8c21303a1009600480251ce507de7828f0c83e300247d98f0d03fe3a2a0f5c00926cd01961ec84db00ca16ea0e9c0090dd210220d3c00908d90696004846d070d068e0d181a507c6326c0fc8cac834b3d240fc8f0a83473d440fc8f1083330024000416b80123a0a0aac549049a14ec8cb80071491050e004826100fa0a240dc83bf0656040a09fd06f24b60944851413b80123f0a09bc00926ca00240b5820b0422341a098c0091c9504b6004849703ee056c30382c68253003c163410980123a3c7dc81ff1e210416004814281e300240168055011a0e8413480f9000602960048c44812f0a843f840898a2a147c08e809680ab00240e9402d8012092a012c0251e2e08746974025840a07aa004c513004a02740528025013a144c00a802d07320e44004402d805a0e74289402d804a144c00a808903f63cba012c13100aa009428980151ab20e64004c02d01e200241f440558a2604c402a83991ab1009609880250a2602961ce8054804b144c00a813108aa00940db8d5881130294779400980124a9c9754069807602240344055814a10fc02a40f18aae00b2073c1bd05b500b6052802d1eba04146a240a580aa09740cc8513045614ac0528349076e039c1cd8701051a04dc08440e78736039c1a483b70a5638640f8869d01e210cc307813b0345039e01283490a5605545d68129027d029629580e70692515405240e7825a0e6c07381a703490a3625680e684bb0d24289425980921e4212bce2f1c6219a471642539e66399c79c4251898e49da0f9c00703e5093e3038372848b3ea415f8e22840f0914128821d040e3492121ce87199908fe7f38fe30cee3d4211bc0c91bc5075e0eb8ccd1f920f947e741d783ae33141f38fca83af0f8c0eb422f97d2127c0ce40bb849e02ea10cc21118b50856109821d189d083676a82071e65051610481450426081c33a8ed48413082433c84e884133ecc33b8f3283eb07d47708ee8824f150431e40e7804a049c0738530840300fc2ab41fd992a082462a41cd9ae235bc3348d7281cf0c5c0734139823a15041ad4137909604dc0d394670d4604ec09c41a7834e3af20cfc19f0f15069e16081cc833f17b48364127847e049c10a8e0882ab07f415a4127833e33c2016c26d1c42055423d8d7d005a084c6bf8d6707da0c440128ce91ad24d4c106820104a635b41c985931af235642a281a7024e317a0aac2151f4e151406a8cd4805b3884136847b1afa19b42fd82131ace00949a98d811ada160c1d1820d031e08041c985630b2627246bc8d4b0b46055434b8d590b9615740de86af0f7600b462f420180920802106d3590916080645884e683fb192c106820f1aa506960988136833f355c15c8d46833706fc2444199873a10a20cbc00f0d6a1adc0cb83d9058d06261a88743123505c606e827d06a60d9c14d416d86da0f54109820b1d1905ae1668d3a82d30664597848d1629052e29d8b48826b4304029806f0961047e02284d8811704cc83f90b50115044e4c384811301043e01f807d00ee13e416b410b85961a9207ccc3317d6086462140e9842e2f1200ec1b70039029e0e380f881470d0419e8aca80d3015c7e040438ef6190c5ed4033984a00cc11881b7073e0a3a019c1b7092600648368033008608bca5d919b0916122405380690216147c28e851b092e126426584cd099e143c2608bbf014603a45e0872f061e0aa41688bfb1776095c5d74069892600648368497093230e40348ba90fc630f415482d107ca2fcc0cd89788217010c0db822f26b2002c0b58561041207bc5fd40a78916125c24c82ab122a01a4051820917f5010e249849928c2184a019c3e90465006600c803326a60152019c01926a60064026849324b6147c24c81010811006600c8033014e00fc02185570a8a04d2053c4c109961002051cbab17860ae45da406997a6310415c8c188087143c00c851f0086015409e404389261264a30403389261264a3084cb0982100400c851f0a1e466c09e40198996130400c88d704624cc420240198066010c00c80148087132c26084010066130444a801902ae011424c84cd014e3f04a2d86ff05fe309200cd25702620062019c51b0996143c2608445088e10041ff840b047100760dd87068013005416c8033001201a400a840d069212e4005868317c6181c00e853f09ca130c021401d80d20054004840d069212e400d800b003a181c1c185950202209a034c39f0067002400a803306921032021c607070616642ca8827059604041578493033d00ce00e804326e6005200ec0090c0e080400a40098086007400480e300d200541e2916f0066042c12c80a306e20054085800900d2010c00e80e3078a45bc01982110561042e051801d1e01028e00e8043002a028c2be80a3003a002402180e300d200541e2916f00660ac469a4033802a0ea401981708147007400a8009040a07ec79e4069802a0024021801d00d2010c004801d002a038c23c925b023e044c051801502d24bac0fe401d8012010c00a8349056e042c2cc8237004a0fa41c98479001a4bac155801d1c02043c0fd8f2c821f00746ab410b802a0024021839b137100261ce8043073e)) (q (ReplayFast.packedGroup 6 0x50846f090ad0046524c2a4938708ca119c34180e501f600a42cc8299021b00041bd817103ad00a62a180e3005204ac0018161066d03ee1f6939706ea0a62040c25308d101a600082f8802f02040038de100d2005c3bc80e9047101a62b3837503e601a480e80e88103001c04083751bc21de407d826100fa0a2434880e30cc64bbc0a540fb81020dd40038de10f1a117401f80071bc21de4087922f037a057a03cc079245e0f5c2354081800e020407d845d021a1a4207dc081000e03ec086c601070502062cc808101f70614348938d03d502062cc80808017181c0f784830016006c64640818d06069a00bcde1000e1de411680e9071e08d4348865500763784003877900fa48bc03c8081243e005c16380fb012e0b2207dc001243e524c003854906f605c47a08dd701a63f42074c007077d029e0008007029902261998fea804b4d4c04d40118022049405380110a32022401240a78022110431493530a32147c2928515024207aa008d353042e004408680e88023085c21e86290b2e05e40869353022e069c00880fb07020d2c171813d0096051c053813481f710340f54011842e04342cb9353034e1a0c07d801103d503ee086935303d603eca098316822f1a1c08b42499b7e03347a84217a6a604340818269012905e61dd810d02f200b4074c0e9178e2fb410b82d681d310dc016843d21260bac07482cc82f30eec08681eb021a07b42cb83bb02b612e4206800b05c61c6c193817903da165c1dd927b062d05e60a38d93068e055625586c0828f13f45fb41359b2642cc3954117834e07b2086d353088203c2070c493003241b2051c001026902861b38090805300a404ec403004502662079275004501ce7d68f370b5e164c163406380022912030c48d124101462e385c102a5008e028802307120262028c391243e001c2a4805100c211fc04c40518722008c04c83890a76018c900805080c7026459d815480a3001c028809916c22d1ca4991b705fa4b145289295014211cc13a935d096a1d6c3b2810d01c203d404e814a80470e4404c802300c62cec039885923962862039c0991676008c1ac8a1880c7487c03980988047008c02890f70131008e04c847f0132008c17e8451236e28aa011c0990682018c08b87b123024d2407a80230146276c56f40a380c61b9c35e87db0722093438c90f1023a0ddc165814b01462a5400282550569045e04c80a30719008e3ed839109e609343d787b1223646049a480f50a0a1a9c39286150c3e008c0a58f6d15b5018e04c8391243e045c5728063282d045e1c8921f11da14ec37085470cce1c64878811d06ee0ae4150911716aa124c279846f065a03fc189830d09b60f5c4d6406384ee2942028c39100a2026402988e511d2018a028c05101470a1404c40518146026443c887b00a101be037817881472cec04c405186c20144281910281330e4400080a31626487c04c8b1a814700041248117081e14ec4638a3b016e028c54291790282051c5658a9102220d4438c90f10cb2196c54a94688147000451d921f1636045c3b9911b07362b2c42880b11eda185435680a30e490e6e1248117081e14ec08e87190b7a1552124c001000e2c6458e84d11475045e00082fd000e2c6408b82490921045e000921f16360bf40038b1907362b2c08b94370ee6446c19e86ad235a1c9427f84528737000490f8b1b05fa001c58c8421147603d432485cf0eca4d22028c70d06c201421ccc00122610bf60008b151676292a168c0010302060c17e41618d461a6c0b04029869a0c741f3802902c50b0616082d087270e4c0b542c1858208721cbcf8d057e386a1c9c2bd057638ca0b5ce9b02d60afc6fe42c9823a0b221c8c00102990e2e1a2819886db00046b0836d08b100de2a380370e7641fc1794385801e004c00592fd05d90de60008378841f2ef408141d1834e0e140e8820f02d507460e88fd8870b084c0e88f5c8703056c0f5425381264e42102c2051db50026004825282c700240b142638012098a0a2c009028908260048208845f0024117420d8012083218cc009063107d600481f4821700240854029801200a21b8c009093d03e600480f8840f0024103414b8012052a1b6c00920e502b600480ac86d700241f840278012009a0d0c009034106560048194831700240c54369801210221b3c00909bd05b6004816c86cb002470a42478012091a083c009020d037e00480de86c70024311435f801213721adc00916f50d4e0048ef0869f00246f8430980120c220bec00902f90d3600488768693002472a4347801240a219fc00929b1026e004809a867700248b743338012478a198c00929950cbe00493d8865b0024451414f8012053a183c009060d0cae0048bd6865300249ff431f80122fa218ec0091cb50c5e004918681c7002407142ed80120bb2164c00905910c460048dcc861f00247db42f580123ce2170c0091f79040e00481028123002404842db8012309a16bc00918690b460048e28859b0024619413d801204f2165c009065d0ae6004832c856f00247d942b580123cea158c0091e650abe0048d5c85570024629429b801232f2148c00919c10a36004833084bb00241944251801231b2125c0091b5d08ae0048fb8844b00247df421d80123f1a109c0091e79083e107813a83b300240ec40158012) (ReplayFast.packedGroup 6 0xf741e0425587ba0f1a129c3dd0bed008e203802284870ffc011423b8802008a118c3b5004508b61dc802284330fdc011421787e6008a10ac5eb0045083e2ed8022841b1794011420b8bae008a104c3fd0045081e1fd802283fb0fe401141f989ea008a0f9c3d3004507c61e8802280c713f40114027a22e0e440318de1004d07961b1818b06ee3fe20d5c1ab1999077e2ef820e83af082409d41cd8cf219ac79541698a3204f204fc2d505a5006620584cb00322fec2e984670046027c13d81f902d20b6a04fc51f0a3a301c60483e1013d068e0d181988313100c01181cd03ae062465241d787c20f9c65141cd8806008c7a58ca707c63d120c2c1850331049e0088269024d06f60cc81f10806008c78281ff048506ae7f183e51fb5068606481cc832706640c981a107c63a240ff8f0683430a940cc41938a6a06620c2c20b042a0862051cd6b18ae35bc20180a280f70834194403f8dba00fc00d82a301ce01ea06ec18501b905ae0b58393058106460ef8228819f033c664412d8122180c30285690ac204b4195852683170474146417183ae027206ec18b02e203720c5c35501b906267a183e51e95059e27b90c50625058e1598f7681e34b74078414f81a2035c148413f853604fc188400582760d2400281950cea068209fc0d101920aba08fc517054d0436142818881d31e2c04d40b3816619e433582f481670ac4336830e815b100c0b1802281470f940114081863e02441b8841c80fb5084011407580ea008a03cc2330891018e1a0819880870f3c011403380220e1a014c4f90045007e8cb8022802f3db406240038006002e8ec802280070f74001826f003e005c0059493243e01f4130806300520fac1b78289015a479c03c870d0085000e00b80030016024408180e9051201f200fd493000e152412681610322020a00bd21f002e008c6f0800b00e21af41b54017802e3784001800b000e0f3c27c82c32812322c023809a802f487c29d8de1002e002ca49808104d2465c344868f0512028c9e1836a802f3784001800b0206001c00b9271008e0f3c29440178586002c00f801706d5007e001800b0122040ca49800701460a240ca84bd01a251ac0a74017a43e1af2001c53b02ae002ca4980070a8615249008003002e00cc08f82310d1a19443e2846328d651e41e1805f284204fc011810d023a0c840b380b30aea007a08fc01700064804a4980070a9237848cb925b03ca508c011922f021a04040a54033802e000c0058007023e062c0a381b92842002c0018017000e047c0c58147037200cc2a1802320de0f7c0b1820704760f841f381fd1995062e34683ed02f9000600093aa831300042ee4185800206220b4c00102d105e6000843482a300040a84173800214ba0b8c00104f9037600080dc82df00046824161800211d20a6c0012005051e000828e8287000414a413580022c7a090c0011645045e0008b308227000451f410f80022b3a07dc001165903960008ad081bf000456b40bf80022b32059c00105fd025e0008a288107000451e40738002290a022c00106f900a60008b40804f000459940178006002c00b8692803f0004a4980070146333408980530845005e00b8007232e007c0138045043e0a240c9811d0052107a022c027002e007c003919720de00cc2a1845b023a052c20e80298e8a0a32013c01f0066001c2a18045227e08c200fc5210051005e0038017232e41bc01980030016150c8cb80232402524c00385490286043200bc00300161a4a001d20102ae524c00385430b26465c00b80030052146c2908523082a009c2ea81c103760b1c14e8045227e05cc92b80e5025600040dd81c1053a524c1bd801e804f164c2fa80830b5a11aa00fc0010b26055ca4981bf0382009c35e839708b20d5c00f82e880534a6c23340038052001c3e286510b26055c0018299272d000e2a180070016164c01486510caa1a140ab82c7092e48048cb8083037e1f140be812b00061a8c06f40298052024c0058543095e087c347402980e6465c2c99201001605f40dd85f5270e148c01440738016235c3474029913a04f200bc1ab00e5002e00080170052524c1bd921f1bc21af41be84e10016003c2c68687012e17540c58336812f000400b86810052524c1bd921f1bc21af41be84e100164adc2c68687000e17d405982ff270e144404b816f06bd025e14380e28017000400786810b1a181c005831b04520b1c79885d505fd00a629d80170d024adc0c2858d0aaa13144ea809700ae01f447990830baa07040144097802e1a042aa84c508ca105c2918de1030a02fc04b92dd20ca04f204bc0170d02155426284650a420d9490092b70046524c0388096819f3f341f18fd0812f0004003854902e23322014ceb9019e307a00bc0290a46148429d8555098a2754260921f000e005ca108de1215a008ca4985430a92043419780fb06ca0d6c96e812104461a4432a8461066e025c0af40fb800215240039493002e50840118de1215a487c086837d01f61af427040fb805214842918549000e524c00b942100463784856921f021a0cbc29d8555098a2754260854301f6048419b82230caa10ac77d40fb80020df4197828d05ba03ec32a8efa81f7008c8568163068a0cda072c001051a0b2c150837c805314ec2aa84c513aa130490f8007002e))) (q (q (ReplayFast.packedGroup 6 0x1b5c254820302ce103c5908065053a02b401786830316009c1bc80f10cc100162b5855f000a1b0429e801b03aa1124255813c803715ac2af80050d824a0427b80910bb2029c058844d003616cc00380de803702c4013801b0732029200dc2310485001602a801b0892029c013855f016211341a2800480ab006c22482410122029c013855f041e15040588445089a123428d851703f6065200dc0550036024400785ab041e029c013855f0a8202940e281c7071602c40ea8103012a04f43b6848d03ce146c28b804b04aa0c4c25390c50515029604d80b1091a05b202ac01b0b5202440538027037606fc066401b80364d4c0488165014e009c2af8541016207540f691c906d20154253825502021d140fe80a51e2a0a72052c21f036e062c021830715463e8202ad019072100b601484f304a9006e04880d10a82029c2b5855f001e05ac0698ff928ce1b8c8db802d0162112c8e4801b0a36145c3308efb015100b601680f9014a015421c832481a315ac0bf85b501be06b40854091814e02440a180d0817b012c129821925f608c407540a98096157c2dd80650179024605882270152051c1178090817b07c4189825480371124009801b0826168405e40d38ad6157c1a38155062d03460748448819b17140e68f971e4902ee6ef8ddb0cd23772059c00f01de0c3485d408b816604ea001c003004d01de333814280df15542e4802880b7009c246847d090e0a1c018808b02860e6405d822100ee016c03781b1038a371c3358da704b6366a02dc02708fa121c24682870062022c1cc8077044202ec0a180d100b60334069866b0cde097c78940d399a619d466740cd836207141328cb68117009c23e848d050e02040188487091e022c068805b19562e7c5d0866b0cde32a465392dd019a097c648408b804e11f42468287010200c4243848f00de36ec1258bcb179219ac6dc92dd0b1a3674066864704b624dc0ac85af0366019c6c3818f03fe1ae46d9844102c20bbc04540cd94aa298c29d8125093a02c2040c28504f2044a037c031004e01bc339866b0cde36dc05d8de480df00c40138de70cf619d46dd80bb1bd1016e01880d300b601bc7af80270286070c05d8fa30cea3e7a037c15101a63d7a02dc0d30062009c2468287090e123c23e866b0cde016c96e806f017602040da81c903823e4452a834f016102ee1cc823481034b740048ed704be044c52a8343016101be96e82870286234c037831d1dae097c03bc0b114a901be46992dd050e4ef47c88a55034e02c202dc28700de050c06f820700b64ef405d405b94aa298c095853b024a090402d808103a501be03780df03923ca2037c18f073206bc0e382211d8a05c47894031804e123423e848701b603f401880d3019a0364335866f00de35dc0a88d3e80df0a1c08781431a7a2ec45d982070412163403382ad022629544a9826321aa00f4037807714d24dac101410f831e05e469e8207041a070469c80e3021e33f20bcc18f073206bc11181c71a2a349c0b8c5a72731036606680d31a82050c0e18d548063009c06d80fd090e00c467380d91b76050c1cc81b9031e071c6c78de70cea16046f48153044609aa018c0270cd637ac013866f0ce6123406d80fd090e00c40a18dbe8063063c0188db7040e07041068db301c6361c087c24f0d7100c60c78027073206bc0dc8223038e09ac6c58ce50062366206dc02701ae034406d82f1028619bc67281c519bd03f601381710cde043c06680fd18b2050c0e28c50821f009c337866b07ea121c6338c4b18e631c40a18399044608cc0d8818f021e3184631803184b600c20b8cc5d019a31d20b4c339022504ce15580cd04a1043e62680cd18c9042614485df04e64362078c09d02e2123408781f6800f0e4490f83910266049409580f1032605e40038027003e123408440078a86051c0038eb900aa070c0e281e10a1605a20bcc179028d064e1c880f1094a064c23880548327001c6f0844f00a905e60db8245033105a60de81930139052612a802383e2008a08ac6670731044624681aa81e302340f78561089a03c2087c351060a0d8c021408384f2020a07ac693004d039610a802681bf05d43468026818f097402140bf8a1a05a2036c20b051d010e1c8921f01be28dc1c8804301be02fc1ae80c715e2000c005806d15f5037e1c880c7017e07a408a40c78722001c021c043004d02fe06f8043004e0e442a48007049a02fa021c391018e010c08a8549049a010c59d8a36818f0e442a080430cce0a1404b80710f92031c57d840f02f202c48e484470b2e03941b48111146e0d740a440e58096378412a40978a82007a021c0df052a0e4412680bf00860394278866700e212342e187cf021e05e405882630756025c1f7875d1159039601480f501c905060f98075047503d61188f688087037c07a812b01ca1ab497294890eea20dc11880430892140c17d4043a552050408780b500864082072d11701c90a563ed80de84ef103c13b4291800e009a140c387004d00ae058802a80df0a04037428f83e2090a143c04308d5059e249816680c7018c021802284fb0b7c35082a884ef010c2334005800a075a13ac35106d908be25c822e8117049404541fb83f61072137cdd90139051630a814482e746dc299411f8a1a047a035c11b00d50006000817284c3) (ReplayFast.packedGroup 6 0x1143a2402f8a82024c0b1802f088e2c8420780670446433c04d804f008f01dc09c805f031e011c66640678a8200bc223851700da058c2c680bd021a00cc0338e7101b102f60178b2101d61504223840f241e036c0b1858d017a05442d781cb2506057a05ec18f241e036405e831303f2050206cc41b1cb21ae47a140bd8d7a0a140a68f98805f150406d8163072a163421b80e9001e00bc06c80bc81d3012c0a8801b04a903660498541041e081c06c8c0b17a22e9205ec58d021a42946058c09017900be03b80930a82058c2c681c7005e04240748edc805f433c21b80930a820e542c6802f041e30ec06c416380aa04e42a091c9018a35d411b8ccc805300a412141618cce077a02fc66700bd01d63338074809b0c0402640178cce005a01cc6670071006633380188123199c04840bd8cce02f2018c6670061016e333805a82a3199c9bb40338cce094a00dc6670035009e01980268273199c0a84127824e009a021c1390085029e053802680230044013415d852e010a00ac3010029056e0d2802682b3199c12740dd860203720aac66704cd052e0a5804280a7014c01341438602086a000c301000104de33381868257199c11e412986ca010a090c6670bbd047633382d88233091c02141138cce3d92088c667053d02ae33380aa80cf199c033410f8cce1352085c6670975040633384a281ff0c040b740fd8602262207cc667079503c6333908081df199c93940eb867e010a074c33500850386a34804281b7107c02140d98646010a069c66728c50346180876c819f199c55740cd8cce5102063d1b70085030617180428177199c5de40b78602198a05ac71b008502ce333865c814b1a3c013409f8d0e009a04dc2cb0085025e146804281270474021408f90ba089202bc05723a64b7a043c071016e10bc0b4408582fa13ec02a4079802601e202fc2671eca16a407985df00be1122040c205063101d609b88f5254501b6287851b088d018637e901880ab0154224405f8026040a012c02508910166116809c80ab004c04d40519dba16a439b805105dd013602a8042802f025c00b80b5097e00e6013804d091a150490f92c500de01840a88f50802f009c04b848d0162005c6f0803904aa031402c40178b2e164400b80ba80bb150405883950231016602083a4809b02e4040404785e20b9c0238bef010e021467140479b2e032468940378d2200da022c4f3072100fe7e98fd70cd23f52015c0470055002604780090cf619cc1704037831a009a01ac1d7047e121c24783410241004e1c88035000b1e2c026859f02ae02c40028013014e009c01b8421007e06e40e0807500ba01641c88255206614140bb834b072a05d4331817c807f02c401f804504660a72022c03706d202c40ea403f806e02c405f80050b3e013439680e100be0e4401690c5003e095482e86991256065c1ca8016806f001483284a70b3e0134396855507210016058859f009a1cb43c5815705da001412a8313006e0a241c3817d0126027a01bc04d000a4b7c2e48026800b0134058859f0e5a055c176823101d60b940368005046600fc1c28231053a00dc060819f00c500de1188037004d00fe013878b0b3e03840ab81c103fa085c052909309b61a7c059818c800b0134058859f0e5a055c176823101d601b401381010f16038404a8005018e472428b8411019a06e40e081a9042e00fc022834b03fa136a066c0270202033c0dd879102fa2ef406640cf804e3d9478a805b199a068405d406d8f160a241c382150d2500de35e8ea100da00dc142814c818f00142258411025102ce30485b1058d01560b7805481530b2402140a58a860e4202ac30900aa031a04fd2df053902460ab829f0205023e00482b70ce20c3a036cd8119b2035c7f5406b8222027202ac0550de501a606a8cd680cb16040a9405182ba056c19880430612014402ac30506063b9a028c15d02b60cc402186f3061101160348ee2806f351406b8cac803700142b4855f06e6009c01b82310836006c2d785b5031a08cc111848d1fc635d474780511e21006e01b84a7000a15a42af8027046203fc249801b0b5616a4017848d187601141018ea0808b4b7c750401b806e129c00285690abe0dcc0138231086e006c07f8493001e01141898055031a08cc111806b009e123496f8fd11fc63fa41158e8f1e22023c6664055804e16cc02a8069091a3fac1158c3b013e058a02ac027091a3e6a022c027001e004c1ec80450b624ea410184db061a01a47d08cbb07ce3e6a022c5bb0dc612340348f9a806f006c07f853d092600142b5800f088e34dc9078b2122d2145c2078313098e07e401b80451df6015401386610e7a01940c882c502e60c6c0348f3080cb07940219467091a0c1a02ac005070e1a0c1e481d8808b15ac0c082d10306423c08540378a7a006c8b481f91a6e126c00285690abe106c2d785a9005e0114013837304a600dc0c78895091a0ecc74740458b520e1c0d285d503b500de0178027091a3a82017c687004e0dcc129848d0466088c0e38ec3199a3c446ba8fe9185a3a3a00dc0ff0a7a124c002856b0ad2157c0079347095212ac36b844700da483c59085170a460c4c101819701660c3400d85a9006e09d402280ce803712ac907800f01fe15a429e84470a2e00142b593470626065c18680b30926)) (q (ReplayFast.packedGroup 6 0x360008003001600442cc802d01ce008400982131ec2305400682bf1c1d004e01280691afd0046005800f802a0044044400b836e0102003c0010c2a000c047800b0111000e00080070c2a00640018015003e013a006c123025e00f2003c001000e3fd410e8039006200ec2c686070c060032003c001000e00e4018803b0b1a181c3018199001b003c19e80a902520b3c7fc82a9072600340df908c800f04ec15e82bf1d2e09647174003838a0102000c3910002378435e40018052000400180430b2a00bc018802d0446005c3018605017e17e418a8093208a0132001c19900261be40008029006e000c37a86fb000e030c00e81030036009c2cd804b00c5001e01480010dea1bec003801d803a0102003c6f9000d006e37c804880271be40008029006e000c0198048800f011c15d8e931d32006c74b4003801e1be437d91f70a7e000c19d813d0236024c1088013020602dc06e80ff0069000e35b8007024a00ac0028023000630ec0bd40378002070c02040298052000437c80370386012201bc04100031be40008595005a00da010c045182d000637c921f0001000e0108002806b00fc0014001800200d4001404f80060004041404b80020982024c06b0005011e12b8002808b078c001404380020474001404180ee000a01ec003000203c201dc00101de000a01cc0030002034a019c001283100c600080cf000500be00080cd000500b60018001273500a60008708804f02ec00140258ce2000a00fc2850005006e33480028033187400140178002429c00140118cf6000a005c675000500261a2813a800b0e44001848d0015000e1c880050172000c005847700e2333402b8de2800b000429d92010006001408b8b6500a6002c5c1848100e208ac19c8008800b00040018549049a001409a4009818e4a54962829314cd001659d8a548003029c0088005000212340188099018900060048077000204340028e951e9d00260028017018a016c0c780110012000420d8037004235d47f1807904463a3c0328f10802f063c0028099091a00440048001083600dc0108d751fc601e411185c11d1e054c7884005872200440048017243e009400c8005005212340138013003e058400d8017000a009400c8029091a009c00f921f022611ba014c0050032000404e8231003d001600c800100b2006401280170022002424680270026012c0b08009004a00642468027002600042da800504da073c0864005891a00440128019000a005c0a580871bc5009e008800104de028c0648ccc8033004400c8041007900660008019002e004422481210b6600a424680250072378a00cc01702aa14e400c4025802e031200fc01702aa0044004801302c200040168148802f14e4008840f088e00247b6837f002e010400cc02d0aa9005e2e4800100f900460588009868a002408a8011000202b400481470372049c00381ea8013002400080f5001200440008017031208040e8401780fe002413d8271052201ca004c001002e09fc00481451eb9002600b800101be0ef4004401780124b74098800904fe00042208189007610ec22181110256047c00c90d4801309fc000802500ea005c07181f5026e19bc0408008802f00942a0860704d203e2000c38b014e007c00080b1002e015200fc001003e0a0404f819b02b5007e2a08001004e0e44030801f006607140238042804f00040178045028e009a022c1c5037e04c200bc1c500ed00567b082130e423d72002c13f029e04ca000c38b002a3e6c23e848f009200140cc8001067203ea000c0b1008a005c02e8005009e00547cd848d00ee03f40818001041a083c2a0840f0132111c02880b3045a0864007849505e602ac86282e4807b00f4131404f802a3e6c246847d091e0124002827708fe03ea024c0450a82005400f921f0066071c03740458a8200540228391003e1234023827f1ea1011e2a08555098a007c246921f016201542c681510b521b0c02b8ea0808b005401380b11d66135c12440438162150400f848d0091009e13f834504250056002801500860054013815b0502483c0a1840b06a6068c07288d28087150404280a501620ef40824015813e005c00a80b10206034404a4005800a029a00bc8d70376051c03c4005800a005c2d4854101620174049805f0166103c08c80e0800b00142468099018a016a00bc005002e00bc0218115068a0ef40454043802e00bc246844904624e0c08a827f030a0a7406b83ed1a7e19ac6a04017802e0244022858d0216043c08a828317fa010a022c10308ae05f200bc017000e028200bc0070b1a044408780c1020210ec2218441091a024c05780a9025204b42de811f02ba102c265823a800b001413f81151816302400b834d00f6055c2c9810b021e010a00bc005022a00bc00b81dc805f16340ac4017811a001413f81151812302c0ce40058162058c00b8223000a00bc2a0809300ce03ac04d8097009e43340228447081e011a022c58d072a0d2c1118097086e16f4022869d0e0501161ca804480cf0e5405a800f008b0c2c03b401782c600142c680e3008a2c8405a80f3002e0e42022c163020e024c02280499ea235d40658de2808b1504062840f01ee0bdc60d40058a82036c0498157045208cc0028049088e01b4590920f0a2e026c04b889501da0a747e0827d218a) (q (ReplayFast.packedGroup 1 0x1c00080430011000600180051d1e00040028feb057a08aa001c0030002002c006808f1eae166411c80e71af20354668400d8002002c00692f5001d) (ReplayFast.packedGroup 0 0x51f36)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30074 : (runProg 6 (evenMask 217) (s30074,get4 s30074 0) p30074).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H2_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z3 := (m.upC 0 0 [1, 2] (by decide))
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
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
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1045 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1046 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1097 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1150 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1153 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1326 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1495 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1496 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1524 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1526 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1528 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1537 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1548 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1553 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1567 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1581 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1584 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1586 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1588 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1589 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1590 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1591 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1592 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1611 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1654 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1656 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1657 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1659 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1662 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1663 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1665 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1668 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1769 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1770 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1878 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1883 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1944 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1946 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1986 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1987 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1989 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1992 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2034 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2035 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2038 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2041 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2050 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2052 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2053 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2056 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2057 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2058 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2059 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2060 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2062 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2063 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2064 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2065 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2066 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2067 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2068 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2069 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2195 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2196 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2197 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2217 := (m.upC 42 0 [40, 58] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [43, 40] (by decide))
  have Z2227 := (m.upC 42 1 [43, 46] (by decide))
  have Z2228 := (m.upC 42 1 [43, 34] (by decide))
  have Z2229 := (m.upC 42 1 [43, 58] (by decide))
  have Z2230 := (m.upC 42 1 [43, 10] (by decide))
  have Z2232 := (m.upC 42 1 [40, 34] (by decide))
  have Z2233 := (m.upC 42 1 [40, 58] (by decide))
  have Z2234 := (m.upC 42 1 [40, 10] (by decide))
  have Z2235 := (m.upC 42 1 [46, 34] (by decide))
  have Z2236 := (m.upC 42 1 [46, 58] (by decide))
  have Z2238 := (m.upC 42 1 [34, 58] (by decide))
  have Z2239 := (m.upC 42 1 [34, 10] (by decide))
  have Z2240 := (m.upC 42 1 [58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2327 := (m.upC 44 1 [60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2640 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4353 := (m.poolC true [21, 55] [16] 0 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4385 := (m.poolC true [22, 35] [16] 0 0 (by decide))
  have Z4387 := (m.poolC true [22, 35] [32] 0 0 (by decide))
  have Z4388 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4394 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4396 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4409 := (m.poolC true [22, 59] [16] 0 0 (by decide))
  have Z4411 := (m.poolC true [22, 59] [32] 0 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4488 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4521 := (m.poolC true [28, 37] [16] 0 0 (by decide))
  have Z4522 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4523 := (m.poolC true [28, 37] [32] 0 0 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4525 := (m.poolC true [28, 38] [16] 0 0 (by decide))
  have Z4526 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [28, 38] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4553 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4555 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4594 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4605 := (m.poolC true [35, 55] [16] 0 0 (by decide))
  have Z4606 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4607 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4609 := (m.poolC true [35, 59] [16] 0 0 (by decide))
  have Z4610 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4611 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4617 := (m.poolC true [35, 62] [16] 0 0 (by decide))
  have Z4618 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4637 := (m.poolC true [37, 59] [16] 0 0 (by decide))
  have Z4639 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4657 := (m.poolC true [38, 55] [16] 0 0 (by decide))
  have Z4659 := (m.poolC true [38, 55] [32] 0 0 (by decide))
  have Z4661 := (m.poolC true [38, 59] [16] 0 0 (by decide))
  have Z4662 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4663 := (m.poolC true [38, 59] [32] 0 0 (by decide))
  have Z4664 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4705 := (m.poolC true [47, 62] [16] 0 0 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [40] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [40] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 53] [40] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 18] [40] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 24] [40] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [40] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 30] [40] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 30] [46] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 33] [40] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 51] [40] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [40] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [40] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 27] [40] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 27] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 39] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [46] 0 1 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [17, 27] [40] 1 0 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6364 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6386 := (m.poolC false [18, 53] [40] 1 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6448 := (m.poolC false [20, 63] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 51] [40] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 57] [40] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [27, 63] [40] 1 0 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6580 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [29, 54] [40] 1 0 (by decide))
  have Z6597 := (m.poolC false [29, 63] [40] 0 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [30, 63] [46] 0 1 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6688 := (m.poolC false [51, 63] [46] 0 1 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6698 := (m.poolC false [53, 63] [40] 1 0 (by decide))
  have Z6700 := (m.poolC false [53, 63] [46] 0 1 (by decide))
  have Z6708 := (m.poolC false [54, 63] [46] 0 1 (by decide))
  have Z6709 := (m.poolC false [57, 63] [40] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 20, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 20, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 20, 63] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 27, 33] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 30, 54] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 30, 57] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [18, 24, 30] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [20, 24, 30] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 24, 30] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 27, 54] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 39, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 53, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 30, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 30, 57] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [29, 30, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [30, 54, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [30, 57, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  intro h8 h12 h15 h16 h26 h28 h62 h64 h76 h78 h79 h80 h87 h90 h104 h126 h128
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u72 := (R u8 Z353 8)
  have u14 := (R u78 Z671 78)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u47 := (R u45 (R u43 (R u15 Z2395 15) 43) 45)
  have u49 := Z2488
  have u113 := Z2489
  have u11 := (R u43 (R u15 (R u12 Z519 12) 15) 43)
  have good : Claims4 f s30074 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3793,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1101,Z5494,Z1101,Z1101⟩,⟨(R Z1885 u104 104),(R Z6456 u28 28),(R Z1885 u104 104),(R Z1885 u104 104)⟩,⟨(R u113 Z2708 113),(R Z7217 u28 28),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z194,(R Z4396 u87 87),Z194,Z194⟩,⟨(R u8 Z1218 8),Z5654,(R u8 Z1218 8),(R u8 Z1218 8)⟩,⟨(R u8 Z2062 8),Z6786,(R u8 Z2062 8),(R u8 Z2062 8)⟩,⟨Z2867,Z7459,Z2867,Z2867⟩⟩,⟨⟨(R (R Z509 u76 76) u90 90),Z4652,(R (R Z509 u76 76) u90 90),(R (R Z509 u76 76) u90 90)⟩,⟨Z1466,Z5739,Z1466,Z1466⟩,⟨(R u45 Z2300 45),(R Z6936 u28 28),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R Z3100 u128 128),(R (R Z7604 u64 64) u128 128),(R Z3100 u128 128),(R Z3100 u128 128)⟩⟩,⟨⟨Z972,Z5389,Z972,Z972⟩,⟨Z1625,Z5849,Z1625,Z1625⟩,⟨(R u49 Z2526 49),(R (R Z7036 u64 64) u128 128),(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3491,(R Z7737 u28 28),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3858,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1124,(R Z5527 u87 87),Z1124,Z1124⟩,⟨Z1949,(R Z6562 u28 28),Z1949,Z1949⟩,⟨Z2750,(R Z7255 u28 28),Z2750,Z2750⟩⟩,⟨⟨(R u8 Z260 8),Z4518,(R u8 Z260 8),(R u8 Z260 8)⟩,⟨Z1293,Z5677,Z1293,Z1293⟩,⟨Z2177,Z6821,Z2177,Z2177⟩,⟨(R u113 Z2934 113),Z7501,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u109 Z664 109),Z4705,(R u109 Z664 109),(R u109 Z664 109)⟩,⟨Z1506,Z5762,Z1506,Z1506⟩,⟨(R u109 Z2325 109),Z6963,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R u62 Z3176 62),(R Z7643 u28 28),(R u62 Z3176 62),(R u62 Z3176 62)⟩⟩,⟨⟨Z1005,(R Z5421 u87 87),Z1005,Z1005⟩,⟨(R Z1673 u128 128),Z5984,(R Z1673 u128 128),(R Z1673 u128 128)⟩,⟨Z2574,Z7098,Z2574,Z2574⟩,⟨Z3574,(R (R (R Z7762 u28 28) u64 64) u128 128),Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3882,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1146,(R Z5545 u87 87),Z1146,Z1146⟩,⟨Z1988,Z6694,Z1988,Z1988⟩,⟨(R Z2786 u126 126),(R Z7413 u28 28),(R Z2786 u126 126),(R Z2786 u126 126)⟩⟩,⟨⟨(R (R Z348 u72 72) u79 79),Z4544,(R (R Z348 u72 72) u79 79),(R (R Z348 u72 72) u79 79)⟩,⟨(R u26 Z1327 26),Z5699,(R u26 Z1327 26),(R u26 Z1327 26)⟩,⟨(R u107 Z2226 107),Z6853,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R (R Z2997 u90 90) u126 126),(R (R Z7545 u64 64) u128 128),(R (R Z2997 u90 90) u126 126),(R (R Z2997 u90 90) u126 126)⟩⟩,⟨⟨(R (R (R u15 (R Z746 u11 11) 15) u16 16) u47 47),Z5322,(R (R (R u15 (R Z746 u11 11) 15) u16 16) u47 47),(R (R (R u15 (R Z746 u11 11) 15) u16 16) u47 47)⟩,⟨(R u62 (R u26 Z1532 26) 62),Z5787,(R u62 (R u26 Z1532 26) 62),(R u62 (R u26 Z1532 26) 62)⟩,⟨(R u109 (R u78 Z2364 78) 109),Z6979,(R u109 (R u78 Z2364 78) 109),(R u109 (R u78 Z2364 78) 109)⟩,⟨(R Z3262 u128 128),(R (R Z7666 u64 64) u128 128),(R Z3262 u128 128),(R Z3262 u128 128)⟩⟩,⟨⟨Z1031,Z5451,Z1031,Z1031⟩,⟨Z1778,Z6082,Z1778,Z1778⟩,⟨Z2640,(R Z7130 u28 28),Z2640,Z2640⟩,⟨Z3639,Z7791,Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4328,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1165,(R Z5566 u87 87),Z1165,Z1165⟩,⟨Z2038,Z6733,Z2038,Z2038⟩,⟨(R Z2837 u87 87),(R (R Z7433 u64 64) u128 128),(R Z2837 u87 87),(R Z2837 u87 87)⟩⟩,⟨⟨(R (R u8 Z377 8) u16 16),Z4596,(R (R u8 Z377 8) u16 16),(R (R u8 Z377 8) u16 16)⟩,⟨Z1407,Z5720,Z1407,Z1407⟩,⟨(R u43 Z2244 43),Z6892,(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨(R u107 Z3044 107),(R Z7578 u28 28),(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩,⟨⟨(R u26 Z894 26),Z5362,(R u26 Z894 26),(R u26 Z894 26)⟩,⟨(R u15 Z1582 15),Z5815,(R u15 Z1582 15),(R u15 Z1582 15)⟩,⟨(R u113 Z2507 113),Z7005,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3397,(R (R Z7687 u64 64) u128 128),Z3397,Z3397⟩⟩,⟨⟨Z1064,Z5472,Z1064,Z1064⟩,⟨Z1849,Z6314,Z1849,Z1849⟩,⟨Z2667,(R Z7161 u104 104),Z2667,Z2667⟩,⟨Z3733,(R Z7834 u104 104),Z3733,Z3733⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3800,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1105,Z5499,Z1105,Z1105⟩,⟨(R Z1889 u104 104),(R Z6470 u104 104),(R Z1889 u104 104),(R Z1889 u104 104)⟩,⟨(R u113 Z2718 113),(R Z7228 u28 28),(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨(R u65 Z221 65),(R Z4408 u87 87),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1240,Z5658,Z1240,Z1240⟩,⟨Z2066,Z6793,Z2066,Z2066⟩,⟨(R (R Z2887 u104 104) u128 128),Z7469,(R (R Z2887 u104 104) u128 128),(R (R Z2887 u104 104) u128 128)⟩⟩,⟨⟨(R (R (R u12 (R Z586 u11 11) 12) u16 16) u28 28),Z4661,(R (R (R u12 (R Z586 u11 11) 12) u16 16) u28 28),(R (R (R u12 (R Z586 u11 11) 12) u16 16) u28 28)⟩,⟨Z1477,Z5744,Z1477,Z1477⟩,⟨(R u45 Z2311 45),Z6942,(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨(R Z3104 u128 128),Z7614,(R Z3104 u128 128),(R Z3104 u128 128)⟩⟩,⟨⟨(R Z985 u87 87),Z5399,(R Z985 u87 87),(R Z985 u87 87)⟩,⟨(R (R Z1649 u16 16) u64 64),Z5856,(R (R Z1649 u16 16) u64 64),(R (R Z1649 u16 16) u64 64)⟩,⟨(R u49 Z2530 49),Z7073,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3500,(R (R Z7742 u28 28) u104 104),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3863,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1128,(R Z5532 u87 87),Z1128,Z1128⟩,⟨Z1959,(R Z6580 u104 104),Z1959,Z1959⟩,⟨Z2763,(R (R Z7264 u64 64) u128 128),Z2763,Z2763⟩⟩,⟨⟨(R u78 Z282 78),Z4523,(R u78 Z282 78),(R u78 Z282 78)⟩,⟨(R Z1304 u90 90),Z5684,(R Z1304 u90 90),(R Z1304 u90 90)⟩,⟨Z2197,Z6825,Z2197,Z2197⟩,⟨(R u62 (R u26 Z2953 26) 62),Z7509,(R u62 (R u26 Z2953 26) 62),(R u62 (R u26 Z2953 26) 62)⟩⟩,⟨⟨(R u78 Z703 78),Z4718,(R u78 Z703 78),(R u78 Z703 78)⟩,⟨Z1513,Z5767,Z1513,Z1513⟩,⟨Z2329,Z6967,Z2329,Z2329⟩,⟨(R (R u62 Z3182 62) u64 64),(R Z7648 u28 28),(R (R u62 Z3182 62) u64 64),(R (R u62 Z3182 62) u64 64)⟩⟩,⟨⟨Z1018,(R Z5425 u87 87),Z1018,Z1018⟩,⟨(R u113 (R u65 Z1723 65) 113),Z6014,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u113 Z2602 113),Z7104,(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3595,(R (R (R Z7768 u28 28) u64 64) u128 128),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3886,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1151,(R Z5551 u87 87),Z1151,Z1151⟩,⟨(R Z1992 u104 104),(R (R Z6709 u64 64) u128 128),(R Z1992 u104 104),(R Z1992 u104 104)⟩,⟨Z2797,Z7418,Z2797,Z2797⟩⟩,⟨⟨(R u8 Z354 8),Z4555,(R u8 Z354 8),(R u8 Z354 8)⟩,⟨Z1371,Z5706,Z1371,Z1371⟩,⟨(R u107 Z2230 107),(R (R Z6862 u64 64) u128 128),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R u43 Z3005 43),(R (R Z7566 u64 64) u128 128),(R u43 Z3005 43),(R u43 Z3005 43)⟩⟩,⟨⟨(R (R u15 (R Z750 u11 11) 15) u47 47),(R Z5328 u87 87),(R (R u15 (R Z750 u11 11) 15) u47 47),(R (R u15 (R Z750 u11 11) 15) u47 47)⟩,⟨(R u78 Z1548 78),Z5795,(R u78 Z1548 78),(R u78 Z1548 78)⟩,⟨Z2435,Z6988,Z2435,Z2435⟩,⟨Z3322,(R (R Z7672 u64 64) u128 128),Z3322,Z3322⟩⟩,⟨⟨Z1035,Z5457,Z1035,Z1035⟩,⟨Z1782,Z6122,Z1782,Z1782⟩,⟨Z2648,(R Z7135 u28 28),Z2648,Z2648⟩,⟨Z3656,(R Z7797 u104 104),Z3656,Z3656⟩⟩⟩,⟨⟨⟨Z139,Z4352,Z139,Z139⟩,⟨Z1171,(R Z5571 u87 87),Z1171,Z1171⟩,⟨(R Z2046 u104 104),Z6737,(R Z2046 u104 104),(R Z2046 u104 104)⟩,⟨Z2841,Z7442,Z2841,Z2841⟩⟩,⟨⟨(R u1 Z414 1),Z4607,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1411,Z5725,Z1411,Z1411⟩,⟨(R u43 Z2248 43),(R (R Z6900 u64 64) u128 128),(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨(R Z3073 u64 64),(R Z7588 u28 28),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R Z930 u90 90),Z5368,(R Z930 u90 90),(R Z930 u90 90)⟩,⟨(R u15 Z1589 15),Z5825,(R u15 Z1589 15),(R u15 Z1589 15)⟩,⟨(R u113 Z2511 113),(R (R Z7015 u64 64) u128 128),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3434,(R Z7694 u28 28),Z3434,Z3434⟩⟩,⟨⟨Z1077,Z5476,Z1077,Z1077⟩,⟨Z1858,Z6336,Z1858,Z1858⟩,⟨Z2672,Z7167,Z2672,Z2672⟩,⟨Z3756,(R (R (R Z7841 u64 64) u104 104) u128 128),Z3756,Z3756⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3817,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1109,Z5505,Z1109,Z1109⟩,⟨(R u109 Z1924 109),Z6478,(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R u113 Z2726 113),(R Z7238 u28 28),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R u65 Z231 65),(R Z4418 u87 87),(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R (R Z1250 u72 72) u87 87),Z5663,(R (R Z1250 u72 72) u87 87),(R (R Z1250 u72 72) u87 87)⟩,⟨(R u45 (R u43 Z2103 43) 45),Z6806,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨(R (R Z2891 u104 104) u128 128),Z7479,(R (R Z2891 u104 104) u128 128),(R (R Z2891 u104 104) u128 128)⟩⟩,⟨⟨Z618,Z4672,Z618,Z618⟩,⟨Z1494,Z5751,Z1494,Z1494⟩,⟨(R u109 Z2315 109),Z6950,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u62 (R u45 Z3115 45) 62),(R (R (R Z7622 u64 64) u104 104) u128 128),(R u62 (R u45 Z3115 45) 62),(R u62 (R u45 Z3115 45) 62)⟩⟩,⟨⟨Z990,Z5407,Z990,Z990⟩,⟨(R u80 Z1654 80),Z5863,(R u80 Z1654 80),(R u80 Z1654 80)⟩,⟨(R u113 Z2551 113),(R (R Z7081 u64 64) u128 128),(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3519,(R (R (R Z7753 u28 28) u64 64) u128 128),Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3873,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1133,(R Z5536 u87 87),Z1133,Z1133⟩,⟨Z1966,(R (R Z6597 u64 64) u128 128),Z1966,Z1966⟩,⟨Z2773,(R (R Z7291 u64 64) u128 128),Z2773,Z2773⟩⟩,⟨⟨(R u78 Z293 78),Z4527,(R u78 Z293 78),(R u78 Z293 78)⟩,⟨(R u26 Z1313 26),Z5689,(R u26 Z1313 26),(R u26 Z1313 26)⟩,⟨Z2204,(R Z6840 u28 28),Z2204,Z2204⟩,⟨(R u62 (R u26 Z2964 26) 62),(R Z7522 u28 28),(R u62 (R u26 Z2964 26) 62),(R u62 (R u26 Z2964 26) 62)⟩⟩,⟨⟨(R u80 (R u78 Z711 78) 80),(R Z5313 u87 87),(R u80 (R u78 Z711 78) 80),(R u80 (R u78 Z711 78) 80)⟩,⟨Z1517,Z5771,Z1517,Z1517⟩,⟨(R u45 Z2334 45),Z6971,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨(R (R Z3234 u47 47) u64 64),Z7653,(R (R Z3234 u47 47) u64 64),(R (R Z3234 u47 47) u64 64)⟩⟩,⟨⟨Z1022,(R Z5430 u87 87),Z1022,Z1022⟩,⟨Z1755,Z6054,Z1755,Z1755⟩,⟨(R u113 Z2612 113),Z7110,(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3616,(R (R Z7781 u64 64) u128 128),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z4260 u87 87),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1155,(R Z5556 u87 87),Z1155,Z1155⟩,⟨Z1996,(R Z6721 u28 28),Z1996,Z1996⟩,⟨Z2816,Z7423,Z2816,Z2816⟩⟩,⟨⟨(R u8 Z360 8),Z4566,(R u8 Z360 8),(R u8 Z360 8)⟩,⟨Z1388,Z5711,Z1388,Z1388⟩,⟨(R u107 Z2235 107),(R (R Z6877 u64 64) u128 128),(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨(R u43 Z3018 43),Z7570,(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z5332 u87 87),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1572,Z5802,Z1572,Z1572⟩,⟨(R (R (R Z2460 u16 16) u47 47) u64 64),(R (R Z6995 u28 28) u104 104),(R (R (R Z2460 u16 16) u47 47) u64 64),(R (R (R Z2460 u16 16) u47 47) u64 64)⟩,⟨Z3339,(R (R (R Z7677 u64 64) u104 104) u128 128),Z3339,Z3339⟩⟩,⟨⟨Z1039,Z5461,Z1039,Z1039⟩,⟨(R u107 Z1818 107),(R Z6148 u104 104),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨Z2659,(R (R Z7144 u64 64) u128 128),Z2659,Z2659⟩,⟨Z3684,(R (R (R Z7807 u64 64) u104 104) u128 128),Z3684,Z3684⟩⟩⟩,⟨⟨⟨(R u12 (R u8 Z159 8) 12),(R Z4374 u87 87),(R u12 (R u8 Z159 8) 12),(R u12 (R u8 Z159 8) 12)⟩,⟨(R u8 Z1204 8),(R Z5576 u87 87),(R u8 Z1204 8),(R u8 Z1204 8)⟩,⟨Z2052,Z6743,Z2052,Z2052⟩,⟨Z2847,(R (R Z7447 u28 28) u104 104),Z2847,Z2847⟩⟩,⟨⟨(R u65 Z449 65),Z4617,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1448,Z5729,Z1448,Z1448⟩,⟨(R u43 (R u12 Z2252 12) 43),(R Z6907 u28 28),(R u43 (R u12 Z2252 12) 43),(R u43 (R u12 Z2252 12) 43)⟩,⟨(R (R Z3077 u28 28) u64 64),(R Z7595 u28 28),(R (R Z3077 u28 28) u64 64),(R (R Z3077 u28 28) u64 64)⟩⟩,⟨⟨(R Z934 u90 90),Z5373,(R Z934 u90 90),(R Z934 u90 90)⟩,⟨Z1599,Z5831,Z1599,Z1599⟩,⟨(R u113 Z2516 113),(R Z7023 u104 104),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3460,Z7703,Z3460,Z3460⟩⟩,⟨⟨Z1093,Z5482,Z1093,Z1093⟩,⟨Z1866,Z6366,Z1866,Z1866⟩,⟨Z2676,Z7190,Z2676,Z2676⟩,⟨Z3761,(R (R Z7847 u64 64) u128 128),Z3761,Z3761⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3826,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1113,(R Z5523 u87 87),Z1113,Z1113⟩,⟨Z1939,Z6518,Z1939,Z1939⟩,⟨(R u62 Z2742 62),(R Z7248 u28 28),(R u62 Z2742 62),(R u62 Z2742 62)⟩⟩,⟨⟨(R u65 Z239 65),Z4496,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u26 Z1255 26),Z5671,(R u26 Z1255 26),(R u26 Z1255 26)⟩,⟨(R u109 (R u107 Z2141 107) 109),Z6813,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨(R u113 Z2921 113),(R (R Z7487 u64 64) u128 128),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u109 (R u78 Z651 78) 109),Z4692,(R u109 (R u78 Z651 78) 109),(R u109 (R u78 Z651 78) 109)⟩,⟨Z1498,Z5757,Z1498,Z1498⟩,⟨(R u109 Z2321 109),Z6959,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R u109 Z3147 109),(R (R Z7632 u64 64) u128 128),(R u109 Z3147 109),(R u109 Z3147 109)⟩⟩,⟨⟨Z996,Z5414,Z996,Z996⟩,⟨Z1662,Z5954,Z1662,Z1662⟩,⟨(R u113 Z2555 113),Z7090,(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3540,(R (R Z7757 u28 28) u104 104),Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3878,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1140,(R Z5541 u87 87),Z1140,Z1140⟩,⟨Z1976,Z6638,Z1976,Z1976⟩,⟨(R Z2782 u126 126),(R Z7401 u28 28),(R Z2782 u126 126),(R Z2782 u126 126)⟩⟩,⟨⟨(R u15 (R u8 Z309 8) 15),Z4536,(R u15 (R u8 Z309 8) 15),(R u15 (R u8 Z309 8) 15)⟩,⟨(R u26 Z1317 26),Z5694,(R u26 Z1317 26),(R u26 Z1317 26)⟩,⟨(R u43 Z2216 43),(R Z6846 u28 28),(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨(R Z2993 u126 126),(R Z7533 u104 104),(R Z2993 u126 126),(R Z2993 u126 126)⟩⟩,⟨⟨(R u78 Z716 78),Z5318,(R u78 Z716 78),(R u78 Z716 78)⟩,⟨(R u62 Z1523 62),Z5779,(R u62 Z1523 62),(R u62 Z1523 62)⟩,⟨(R u109 Z2357 109),Z6975,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3255,Z7657,Z3255,Z3255⟩⟩,⟨⟨Z1027,Z5447,Z1027,Z1027⟩,⟨Z1770,(R Z6064 u28 28),Z1770,Z1770⟩,⟨(R u113 Z2617 113),Z7114,(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3620,(R (R (R Z7786 u64 64) u104 104) u128 128),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4296,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1160,(R Z5561 u87 87),Z1160,Z1160⟩,⟨(R Z2020 u47 47),Z6726,(R Z2020 u47 47),(R Z2020 u47 47)⟩,⟨Z2827,(R Z7428 u104 104),Z2827,Z2827⟩⟩,⟨⟨(R u8 Z369 8),Z4578,(R u8 Z369 8),(R u8 Z369 8)⟩,⟨Z1394,Z5716,Z1394,Z1394⟩,⟨(R u107 Z2240 107),(R (R Z6883 u64 64) u128 128),(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R u107 Z3035 107),Z7574,(R u107 Z3035 107),(R u107 Z3035 107)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z5337 u87 87),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u15 Z1578 15),Z5808,(R u15 Z1578 15),(R u15 Z1578 15)⟩,⟨(R u49 Z2491 49),(R (R (R Z7000 u28 28) u64 64) u128 128),(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3380,Z7682,Z3380,Z3380⟩⟩,⟨⟨Z1044,Z5466,Z1044,Z1044⟩,⟨(R u107 Z1830 107),Z6302,(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨Z2663,(R Z7152 u104 104),Z2663,Z2663⟩,⟨Z3710,(R (R Z7817 u64 64) u128 128),Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R (R Z189 u72 72) u76 76),(R Z4385 u87 87),(R (R Z189 u72 72) u76 76),(R (R Z189 u72 72) u76 76)⟩,⟨(R u8 Z1211 8),(R Z5581 u87 87),(R u8 Z1211 8),(R u8 Z1211 8)⟩,⟨Z2057,(R (R Z6747 u64 64) u128 128),Z2057,Z2057⟩,⟨Z2856,(R (R (R Z7452 u28 28) u64 64) u128 128),Z2856,Z2856⟩⟩,⟨⟨(R u12 Z474 12),Z4632,(R u12 Z474 12),(R u12 Z474 12)⟩,⟨(R (R Z1462 u76 76) u90 90),Z5734,(R (R Z1462 u76 76) u90 90),(R (R Z1462 u76 76) u90 90)⟩,⟨(R u107 Z2273 107),Z6932,(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨Z3093,Z7600,Z3093,Z3093⟩⟩,⟨⟨Z959,Z5384,Z959,Z959⟩,⟨(R (R Z1619 u79 79) u87 87),Z5840,(R (R Z1619 u79 79) u87 87),(R (R Z1619 u79 79) u87 87)⟩,⟨(R u113 Z2521 113),(R (R Z7030 u64 64) u128 128),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3465,(R (R Z7729 u64 64) u128 128),Z3465,Z3465⟩⟩,⟨⟨Z1097,Z5487,Z1097,Z1097⟩,⟨Z1878,Z6416,Z1878,Z1878⟩,⟨Z2680,Z7198,Z2680,Z2680⟩,Z3765⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3794,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1102,Z5495,Z1102,Z1102⟩,⟨(R Z1886 u104 104),Z6458,(R Z1886 u104 104),(R Z1886 u104 104)⟩,⟨(R u113 Z2712 113),Z7218,(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨(R u1 Z195 1),(R Z4402 u87 87),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u8 Z1220 8),Z5655,(R u8 Z1220 8),(R u8 Z1220 8)⟩,⟨Z2063,Z6788,Z2063,Z2063⟩,⟨Z2870,(R (R Z7460 u64 64) u128 128),Z2870,Z2870⟩⟩,⟨⟨(R u107 Z554 107),Z4656,(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1467,Z5740,Z1467,Z1467⟩,⟨(R u45 Z2301 45),Z6937,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R Z3101 u128 128),(R (R Z7611 u64 64) u128 128),(R Z3101 u128 128),(R Z3101 u128 128)⟩⟩,⟨⟨Z982,Z5392,Z982,Z982⟩,⟨(R (R Z1646 u16 16) u28 28),Z5851,(R (R Z1646 u16 16) u28 28),(R (R Z1646 u16 16) u28 28)⟩,⟨(R u49 Z2527 49),(R Z7043 u28 28),(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3495,(R Z7738 u28 28),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3859,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1125,(R Z5528 u87 87),Z1125,Z1125⟩,⟨Z1950,(R Z6564 u28 28),Z1950,Z1950⟩,⟨(R u62 Z2751 62),(R (R (R Z7256 u28 28) u64 64) u128 128),(R u62 Z2751 62),(R u62 Z2751 62)⟩⟩,⟨⟨(R u8 Z263 8),Z4520,(R u8 Z263 8),(R u8 Z263 8)⟩,⟨Z1296,Z5679,Z1296,Z1296⟩,⟨Z2178,Z6822,Z2178,Z2178⟩,⟨(R u113 Z2937 113),(R Z7502 u28 28),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R u80 (R u78 Z698 78) 80),Z4706,(R u80 (R u78 Z698 78) 80),(R u80 (R u78 Z698 78) 80)⟩,⟨Z1507,Z5763,Z1507,Z1507⟩,⟨(R u109 Z2326 109),Z6964,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R (R u62 Z3179 62) u64 64),(R Z7644 u28 28),(R (R u62 Z3179 62) u64 64),(R (R u62 Z3179 62) u64 64)⟩⟩,⟨⟨Z1008,(R Z5422 u87 87),Z1008,Z1008⟩,⟨(R u49 (R u1 Z1688 1) 49),Z5994,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u49 Z2576 49),(R Z7101 u104 104),(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3575,(R Z7763 u28 28),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3883,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1147,(R Z5546 u87 87),Z1147,Z1147⟩,⟨Z1989,(R (R Z6698 u64 64) u128 128),Z1989,Z1989⟩,⟨Z2787,Z7414,Z2787,Z2787⟩⟩,⟨⟨(R (R Z349 u72 72) u87 87),Z4550,(R (R Z349 u72 72) u87 87),(R (R Z349 u72 72) u87 87)⟩,⟨(R (R u26 Z1330 26) u28 28),Z5701,(R (R u26 Z1330 26) u28 28),(R (R u26 Z1330 26) u28 28)⟩,⟨(R u107 Z2227 107),(R (R Z6855 u64 64) u128 128),(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨(R (R Z2998 u90 90) u126 126),(R (R (R Z7556 u64 64) u104 104) u128 128),(R (R Z2998 u90 90) u126 126),(R (R Z2998 u90 90) u126 126)⟩⟩,⟨⟨(R (R (R u15 (R Z747 u11 11) 15) u16 16) u47 47),Z5323,(R (R (R u15 (R Z747 u11 11) 15) u16 16) u47 47),(R (R (R u15 (R Z747 u11 11) 15) u16 16) u47 47)⟩,⟨(R u62 Z1534 62),Z5791,(R u62 Z1534 62),(R u62 Z1534 62)⟩,⟨(R u109 (R u107 Z2409 107) 109),Z6980,(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,⟨Z3263,(R Z7667 u104 104),Z3263,Z3263⟩⟩,⟨⟨Z1032,Z5453,Z1032,Z1032⟩,⟨Z1779,Z6094,Z1779,Z1779⟩,⟨Z2645,(R (R Z7131 u28 28) u104 104),Z2645,Z2645⟩,⟨Z3641,(R (R Z7793 u64 64) u128 128),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4346,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1166,(R Z5567 u87 87),Z1166,Z1166⟩,⟨Z2041,Z6734,Z2041,Z2041⟩,⟨(R Z2838 u87 87),(R Z7434 u28 28),(R Z2838 u87 87),(R Z2838 u87 87)⟩⟩,⟨⟨(R (R u8 Z378 8) u16 16),Z4604,(R (R u8 Z378 8) u16 16),(R (R u8 Z378 8) u16 16)⟩,⟨Z1408,Z5721,Z1408,Z1408⟩,⟨(R u43 Z2245 43),(R Z6895 u104 104),(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨(R u107 Z3045 107),Z7580,(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨Z906,Z5364,Z906,Z906⟩,⟨(R u15 Z1584 15),Z5818,(R u15 Z1584 15),(R u15 Z1584 15)⟩,⟨(R u113 Z2508 113),Z7006,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3399,(R Z7688 u28 28),Z3399,Z3399⟩⟩,⟨⟨Z1065,Z5473,Z1065,Z1065⟩,⟨Z1850,Z6316,Z1850,Z1850⟩,⟨Z2669,(R (R (R Z7162 u64 64) u104 104) u128 128),Z2669,Z2669⟩,⟨Z3735,(R (R (R Z7836 u64 64) u104 104) u128 128),Z3735,Z3735⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3810,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1106,Z5500,Z1106,Z1106⟩,⟨Z1890,(R Z6472 u104 104),Z1890,Z1890⟩,⟨(R u113 Z2719 113),Z7229,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u65 Z225 65),(R Z4409 u87 87),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1242,Z5659,Z1242,Z1242⟩,⟨(R u8 Z2067 8),(R Z6796 u28 28),(R u8 Z2067 8),(R u8 Z2067 8)⟩,⟨(R Z2888 u128 128),(R Z7474 u104 104),(R Z2888 u128 128),(R Z2888 u128 128)⟩⟩,⟨⟨(R (R u12 (R Z587 u11 11) 12) u16 16),Z4662,(R (R u12 (R Z587 u11 11) 12) u16 16),(R (R u12 (R Z587 u11 11) 12) u16 16)⟩,⟨Z1489,Z5746,Z1489,Z1489⟩,⟨(R (R u45 Z2312 45) u47 47),Z6944,(R (R u45 Z2312 45) u47 47),(R (R u45 Z2312 45) u47 47)⟩,⟨Z3105,(R (R Z7617 u64 64) u128 128),Z3105,Z3105⟩⟩,⟨⟨Z986,Z5400,Z986,Z986⟩,⟨(R (R (R Z1650 u16 16) u28 28) u64 64),Z5857,(R (R (R Z1650 u16 16) u28 28) u64 64),(R (R (R Z1650 u16 16) u28 28) u64 64)⟩,⟨(R u49 Z2532 49),Z7077,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3501,(R Z7744 u28 28),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3864,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1130,(R Z5533 u87 87),Z1130,Z1130⟩,⟨Z1962,Z6586,Z1962,Z1962⟩,⟨Z2764,(R (R (R Z7282 u64 64) u104 104) u128 128),Z2764,Z2764⟩⟩,⟨⟨Z283,Z4524,Z283,Z283⟩,⟨(R Z1305 u90 90),Z5686,(R Z1305 u90 90),(R Z1305 u90 90)⟩,⟨Z2201,Z6826,Z2201,Z2201⟩,⟨(R u62 Z2958 62),Z7510,(R u62 Z2958 62),(R u62 Z2958 62)⟩⟩,⟨⟨(R u80 (R u78 Z708 78) 80),Z4720,(R u80 (R u78 Z708 78) 80),(R u80 (R u78 Z708 78) 80)⟩,⟨Z1514,Z5768,Z1514,Z1514⟩,⟨(R u45 Z2330 45),Z6968,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R (R u62 Z3184 62) u64 64),(R Z7649 u28 28),(R (R u62 Z3184 62) u64 64),(R (R u62 Z3184 62) u64 64)⟩⟩,⟨⟨Z1019,(R Z5426 u87 87),Z1019,Z1019⟩,⟨Z1731,Z6034,Z1731,Z1731⟩,⟨(R u113 Z2603 113),(R (R Z7106 u64 64) u128 128),(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3613,Z7769,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4254,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1152,(R Z5552 u87 87),Z1152,Z1152⟩,⟨(R Z1993 u104 104),Z6713,(R Z1993 u104 104),(R Z1993 u104 104)⟩,⟨Z2807,Z7419,Z2807,Z2807⟩⟩,⟨⟨(R u8 Z356 8),Z4556,(R u8 Z356 8),(R u8 Z356 8)⟩,⟨(R (R Z1383 u11 11) u28 28),Z5708,(R (R Z1383 u11 11) u28 28),(R (R Z1383 u11 11) u28 28)⟩,⟨(R u107 Z2232 107),Z6865,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R u43 Z3007 43),Z7567,(R u43 Z3007 43),(R u43 Z3007 43)⟩⟩,⟨⟨(R u80 (R u78 Z819 78) 80),(R Z5329 u87 87),(R u80 (R u78 Z819 78) 80),(R u80 (R u78 Z819 78) 80)⟩,⟨(R u78 Z1553 78),Z5798,(R u78 Z1553 78),(R u78 Z1553 78)⟩,⟨(R (R Z2456 u47 47) u64 64),(R (R Z6991 u64 64) u128 128),(R (R Z2456 u47 47) u64 64),(R (R Z2456 u47 47) u64 64)⟩,⟨Z3325,(R Z7673 u104 104),Z3325,Z3325⟩⟩,⟨⟨Z1036,Z5458,Z1036,Z1036⟩,⟨Z1784,Z6124,Z1784,Z1784⟩,⟨Z2650,(R (R (R Z7136 u28 28) u64 64) u128 128),Z2650,Z2650⟩,⟨Z3672,Z7798,Z3672,Z3672⟩⟩⟩,⟨⟨⟨Z141,Z4353,Z141,Z141⟩,⟨Z1172,(R Z5572 u87 87),Z1172,Z1172⟩,⟨(R Z2047 u104 104),(R Z6738 u28 28),(R Z2047 u104 104),(R Z2047 u104 104)⟩,⟨Z2843,(R (R Z7443 u64 64) u128 128),Z2843,Z2843⟩⟩,⟨⟨(R u65 Z434 65),Z4609,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1412,Z5726,Z1412,Z1412⟩,⟨(R u43 (R u12 Z2249 12) 43),Z6902,(R u43 (R u12 Z2249 12) 43),(R u43 (R u12 Z2249 12) 43)⟩,⟨(R (R Z3074 u28 28) u64 64),(R Z7589 u28 28),(R (R Z3074 u28 28) u64 64),(R (R Z3074 u28 28) u64 64)⟩⟩,⟨⟨(R Z931 u90 90),Z5369,(R Z931 u90 90),(R Z931 u90 90)⟩,⟨Z1590,Z5827,Z1590,Z1590⟩,⟨(R u113 Z2512 113),(R Z7016 u104 104),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3436,(R Z7695 u28 28),Z3436,Z3436⟩⟩,⟨⟨(R Z1089 u87 87),Z5477,(R Z1089 u87 87),(R Z1089 u87 87)⟩,⟨Z1859,(R (R Z6346 u64 64) u128 128),Z1859,Z1859⟩,⟨Z2673,(R (R Z7169 u64 64) u128 128),Z2673,Z2673⟩,⟨Z3758,(R (R (R Z7842 u64 64) u104 104) u128 128),Z3758,Z3758⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3818,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1110,Z5507,Z1110,Z1110⟩,⟨(R u109 Z1925 109),Z6480,(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨Z2731,Z7239,Z2731,Z2731⟩⟩,⟨⟨(R u65 Z232 65),Z4474,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R (R Z1251 u72 72) u87 87),Z5665,(R (R Z1251 u72 72) u87 87),(R (R Z1251 u72 72) u87 87)⟩,⟨(R u109 (R u107 Z2129 107) 109),Z6809,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨(R (R Z2892 u104 104) u128 128),(R (R Z7482 u64 64) u128 128),(R (R Z2892 u104 104) u128 128),(R (R Z2892 u104 104) u128 128)⟩⟩,⟨⟨(R u45 (R u15 Z631 15) 45),Z4676,(R u45 (R u15 Z631 15) 45),(R u45 (R u15 Z631 15) 45)⟩,⟨Z1495,Z5753,Z1495,Z1495⟩,⟨(R u109 Z2316 109),(R Z6953 u104 104),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R u45 Z3121 45),Z7623,(R u45 Z3121 45),(R u45 Z3121 45)⟩⟩,⟨⟨Z992,Z5408,Z992,Z992⟩,⟨Z1656,Z5865,Z1656,Z1656⟩,⟨(R u113 Z2552 113),Z7083,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3521,(R (R Z7754 u28 28) u104 104),Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3874,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1134,(R Z5537 u87 87),Z1134,Z1134⟩,⟨Z1967,(R (R Z6598 u64 64) u128 128),Z1967,Z1967⟩,⟨Z2776,(R (R Z7292 u64 64) u128 128),Z2776,Z2776⟩⟩,⟨⟨(R Z296 u72 72),Z4528,(R Z296 u72 72),(R Z296 u72 72)⟩,⟨(R u26 Z1314 26),Z5690,(R u26 Z1314 26),(R u26 Z1314 26)⟩,⟨Z2206,(R Z6843 u28 28),Z2206,Z2206⟩,⟨(R u62 (R u26 Z2965 26) 62),(R (R Z7525 u28 28) u104 104),(R u62 (R u26 Z2965 26) 62),(R u62 (R u26 Z2965 26) 62)⟩⟩,⟨⟨(R u80 (R u78 Z712 78) 80),Z5315,(R u80 (R u78 Z712 78) 80),(R u80 (R u78 Z712 78) 80)⟩,⟨Z1518,Z5775,Z1518,Z1518⟩,⟨(R u62 (R u45 Z2335 45) 62),(R Z6972 u28 28),(R u62 (R u45 Z2335 45) 62),(R u62 (R u45 Z2335 45) 62)⟩,⟨(R (R Z3235 u47 47) u64 64),(R Z7654 u104 104),(R (R Z3235 u47 47) u64 64),(R (R Z3235 u47 47) u64 64)⟩⟩,⟨⟨Z1024,Z5443,Z1024,Z1024⟩,⟨Z1756,Z6056,Z1756,Z1756⟩,⟨(R u113 Z2613 113),Z7111,(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3617,(R Z7782 u104 104),Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4266,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1156,(R Z5558 u87 87),Z1156,Z1156⟩,⟨Z2006,Z6722,Z2006,Z2006⟩,⟨Z2818,(R Z7424 u28 28),Z2818,Z2818⟩⟩,⟨⟨(R u8 Z363 8),Z4568,(R u8 Z363 8),(R u8 Z363 8)⟩,⟨Z1389,Z5712,Z1389,Z1389⟩,⟨(R u107 Z2236 107),Z6878,(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨(R u107 Z3028 107),Z7571,(R u107 Z3028 107),(R u107 Z3028 107)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z5333 u87 87),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1574,Z5803,Z1574,Z1574⟩,⟨(R u80 Z2474 80),(R Z6997 u28 28),(R u80 Z2474 80),(R u80 Z2474 80)⟩,⟨Z3372,Z7678,Z3372,Z3372⟩⟩,⟨⟨Z1040,Z5463,Z1040,Z1040⟩,⟨(R u107 Z1819 107),Z6218,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨Z2660,Z7149,Z2660,Z2660⟩,⟨Z3688,(R (R Z7811 u64 64) u128 128),Z3688,Z3688⟩⟩⟩,⟨⟨⟨(R u8 Z160 8),(R Z4378 u87 87),(R u8 Z160 8),(R u8 Z160 8)⟩,⟨(R u8 Z1207 8),(R Z5577 u87 87),(R u8 Z1207 8),(R u8 Z1207 8)⟩,⟨(R u8 Z2053 8),Z6744,(R u8 Z2053 8),(R u8 Z2053 8)⟩,⟨Z2850,(R Z7449 u28 28),Z2850,Z2850⟩⟩,⟨⟨Z455,Z4618,Z455,Z455⟩,⟨Z1457,Z5731,Z1457,Z1457⟩,⟨(R u107 Z2269 107),Z6908,(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨(R (R Z3078 u28 28) u64 64),(R (R (R Z7596 u28 28) u64 64) u128 128),(R (R Z3078 u28 28) u64 64),(R (R Z3078 u28 28) u64 64)⟩⟩,⟨⟨Z936,Z5374,Z936,Z936⟩,⟨Z1602,Z5834,Z1602,Z1602⟩,⟨(R u113 Z2517 113),(R Z7024 u104 104),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3462,(R (R Z7704 u64 64) u128 128),Z3462,Z3462⟩⟩,⟨⟨(R Z1094 u87 87),Z5483,(R Z1094 u87 87),(R Z1094 u87 87)⟩,⟨Z1867,Z6386,Z1867,Z1867⟩,⟨Z2677,Z7191,Z2677,Z2677⟩,⟨Z3762,(R (R Z7848 u64 64) u128 128),Z3762,Z3762⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3829,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1114,(R Z5524 u87 87),Z1114,Z1114⟩,⟨Z1943,(R Z6534 u28 28),Z1943,Z1943⟩,⟨(R u62 Z2745 62),(R Z7249 u28 28),(R u62 Z2745 62),(R u62 Z2745 62)⟩⟩,⟨⟨Z244,Z4502,Z244,Z244⟩,⟨(R u26 Z1258 26),Z5673,(R u26 Z1258 26),(R u26 Z1258 26)⟩,⟨Z2155,(R (R Z6817 u64 64) u128 128),Z2155,Z2155⟩,⟨(R u113 Z2924 113),(R (R Z7488 u64 64) u128 128),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨(R u109 (R u78 Z653 78) 109),Z4696,(R u109 (R u78 Z653 78) 109),(R u109 (R u78 Z653 78) 109)⟩,⟨Z1503,Z5758,Z1503,Z1503⟩,⟨(R u109 Z2322 109),Z6960,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R u109 Z3150 109),(R Z7633 u28 28),(R u109 Z3150 109),(R u109 Z3150 109)⟩⟩,⟨⟨Z999,Z5416,Z999,Z999⟩,⟨(R u80 Z1663 80),Z5956,(R u80 Z1663 80),(R u80 Z1663 80)⟩,⟨(R u113 Z2556 113),Z7091,(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3561,(R (R (R (R Z7758 u28 28) u64 64) u104 104) u128 128),Z3561,Z3561⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3879,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1142,(R Z5542 u87 87),Z1142,Z1142⟩,⟨Z1979,(R (R (R Z6672 u64 64) u104 104) u128 128),Z1979,Z1979⟩,⟨Z2783,(R (R Z7410 u64 64) u128 128),Z2783,Z2783⟩⟩,⟨⟨(R u8 Z310 8),Z4538,(R u8 Z310 8),(R u8 Z310 8)⟩,⟨(R u26 Z1324 26),Z5695,(R u26 Z1324 26),(R u26 Z1324 26)⟩,⟨(R u43 Z2217 43),(R (R (R Z6847 u28 28) u64 64) u128 128),(R u43 Z2217 43),(R u43 Z2217 43)⟩,⟨(R (R Z2994 u90 90) u126 126),Z7535,(R (R Z2994 u90 90) u126 126),(R (R Z2994 u90 90) u126 126)⟩⟩,⟨⟨(R u78 Z717 78),Z5319,(R u78 Z717 78),(R u78 Z717 78)⟩,⟨(R u26 Z1524 26),Z5782,(R u26 Z1524 26),(R u26 Z1524 26)⟩,⟨(R u109 (R u78 Z2359 78) 109),(R Z6976 u104 104),(R u109 (R u78 Z2359 78) 109),(R u109 (R u78 Z2359 78) 109)⟩,⟨(R Z3258 u128 128),Z7658,(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨Z1028,Z5448,Z1028,Z1028⟩,⟨Z1771,Z6070,Z1771,Z1771⟩,⟨Z2626,Z7115,Z2626,Z2626⟩,⟨Z3632,Z7787,Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4314 u87 87),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1161,(R Z5562 u87 87),Z1161,Z1161⟩,⟨(R Z2021 u47 47),Z6727,(R Z2021 u47 47),(R Z2021 u47 47)⟩,⟨Z2830,Z7429,Z2830,Z2830⟩⟩,⟨⟨(R u8 Z372 8),Z4580,(R u8 Z372 8),(R u8 Z372 8)⟩,⟨Z1395,Z5717,Z1395,Z1395⟩,⟨(R u107 Z2241 107),Z6888,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R u107 Z3037 107),Z7575,(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z5339 u87 87),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1579,Z5810,Z1579,Z1579⟩,⟨(R u49 Z2495 49),Z7002,(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3392,Z7683,Z3392,Z3392⟩⟩,⟨⟨Z1045,Z5467,Z1045,Z1045⟩,⟨Z1833,Z6304,Z1833,Z1833⟩,⟨Z2664,(R Z7158 u104 104),Z2664,Z2664⟩,⟨Z3713,(R (R (R Z7822 u64 64) u104 104) u128 128),Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R Z190 u72 72),(R Z4387 u87 87),(R Z190 u72 72),(R Z190 u72 72)⟩,⟨(R u8 Z1215 8),(R Z5583 u87 87),(R u8 Z1215 8),(R u8 Z1215 8)⟩,⟨(R u8 Z2058 8),Z6780,(R u8 Z2058 8),(R u8 Z2058 8)⟩,⟨Z2859,(R Z7455 u104 104),Z2859,Z2859⟩⟩,⟨⟨(R u26 (R u12 Z475 12) 26),Z4637,(R u26 (R u12 Z475 12) 26),(R u26 (R u12 Z475 12) 26)⟩,⟨(R (R Z1463 u76 76) u90 90),Z5735,(R (R Z1463 u76 76) u90 90),(R (R Z1463 u76 76) u90 90)⟩,⟨(R u107 Z2274 107),Z6933,(R u107 Z2274 107),(R u107 Z2274 107)⟩,⟨Z3094,Z7601,Z3094,Z3094⟩⟩,⟨⟨Z960,Z5385,Z960,Z960⟩,⟨(R (R Z1622 u79 79) u87 87),Z5842,(R (R Z1622 u79 79) u87 87),(R (R Z1622 u79 79) u87 87)⟩,⟨(R u49 Z2523 49),Z7032,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3467,(R (R Z7732 u64 64) u128 128),Z3467,Z3467⟩⟩,⟨⟨Z1098,Z5488,Z1098,Z1098⟩,⟨Z1879,(R (R Z6446 u64 64) u128 128),Z1879,Z1879⟩,⟨(R u49 Z2682 49),Z7200,(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3767⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3795,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1103,Z5496,Z1103,Z1103⟩,⟨Z1887,Z6460,Z1887,Z1887⟩,⟨(R u113 Z2713 113),Z7223,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u1 Z200 1),(R Z4404 u87 87),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u8 Z1221 8),Z5656,(R u8 Z1221 8),(R u8 Z1221 8)⟩,⟨(R u8 Z2064 8),Z6789,(R u8 Z2064 8),(R u8 Z2064 8)⟩,⟨Z2873,(R (R Z7467 u64 64) u128 128),Z2873,Z2873⟩⟩,⟨⟨(R u107 Z558 107),Z4657,(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1468,Z5742,Z1468,Z1468⟩,⟨(R u45 Z2309 45),Z6938,(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨Z3102,(R Z7612 u104 104),Z3102,Z3102⟩⟩,⟨⟨(R Z983 u87 87),Z5393,(R Z983 u87 87),(R Z983 u87 87)⟩,⟨(R (R Z1647 u28 28) u64 64),Z5853,(R (R Z1647 u28 28) u64 64),(R (R Z1647 u28 28) u64 64)⟩,⟨(R u49 Z2528 49),Z7069,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3496,(R Z7739 u28 28),Z3496,Z3496⟩⟩⟩,⟨⟨⟨Z35,Z3860,Z35,Z35⟩,⟨Z1126,(R Z5529 u87 87),Z1126,Z1126⟩,⟨Z1955,(R (R (R Z6566 u28 28) u64 64) u128 128),Z1955,Z1955⟩,⟨(R u62 Z2754 62),Z7257,(R u62 Z2754 62),(R u62 Z2754 62)⟩⟩,⟨⟨(R Z272 u14 14),Z4521,(R Z272 u14 14),(R Z272 u14 14)⟩,⟨(R Z1301 u90 90),Z5682,(R Z1301 u90 90),(R Z1301 u90 90)⟩,⟨Z2195,(R Z6823 u104 104),Z2195,Z2195⟩,⟨Z2942,Z7504,Z2942,Z2942⟩⟩,⟨⟨(R u80 (R u78 Z699 78) 80),Z4707,(R u80 (R u78 Z699 78) 80),(R u80 (R u78 Z699 78) 80)⟩,⟨Z1509,Z5764,Z1509,Z1509⟩,⟨(R u109 Z2327 109),(R Z6965 u104 104),(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨(R (R u62 Z3180 62) u64 64),(R (R Z7646 u28 28) u104 104),(R (R u62 Z3180 62) u64 64),(R (R u62 Z3180 62) u64 64)⟩⟩,⟨⟨Z1016,(R Z5423 u87 87),Z1016,Z1016⟩,⟨(R u113 (R u65 Z1714 65) 113),(R Z6008 u104 104),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u49 Z2579 49),Z7102,(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3578,(R Z7764 u28 28),Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3884,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1149,(R Z5548 u87 87),Z1149,Z1149⟩,⟨(R Z1990 u104 104),(R (R Z6700 u64 64) u128 128),(R Z1990 u104 104),(R Z1990 u104 104)⟩,⟨Z2795,Z7415,Z2795,Z2795⟩⟩,⟨⟨(R (R (R Z350 u72 72) u79 79) u87 87),Z4553,(R (R (R Z350 u72 72) u79 79) u87 87),(R (R (R Z350 u72 72) u79 79) u87 87)⟩,⟨(R (R u26 Z1331 26) u28 28),Z5702,(R (R u26 Z1331 26) u28 28),(R (R u26 Z1331 26) u28 28)⟩,⟨(R u107 Z2228 107),Z6856,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z2999,Z7557,Z2999,Z2999⟩⟩,⟨⟨(R (R (R u15 Z748 15) u16 16) u47 47),Z5324,(R (R (R u15 Z748 15) u16 16) u47 47),(R (R (R u15 Z748 15) u16 16) u47 47)⟩,⟨(R u62 (R u26 Z1537 26) 62),Z5792,(R u62 (R u26 Z1537 26) 62),(R u62 (R u26 Z1537 26) 62)⟩,⟨(R u109 (R u107 Z2419 107) 109),(R (R Z6981 u64 64) u128 128),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨Z3317,Z7668,Z3317,Z3317⟩⟩,⟨⟨Z1033,Z5455,Z1033,Z1033⟩,⟨Z1780,(R (R Z6098 u64 64) u128 128),Z1780,Z1780⟩,⟨Z2646,(R Z7132 u28 28),Z2646,Z2646⟩,⟨Z3653,(R (R Z7795 u64 64) u128 128),Z3653,Z3653⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4348,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1167,(R Z5568 u87 87),Z1167,Z1167⟩,⟨(R Z2043 u104 104),Z6735,(R Z2043 u104 104),(R Z2043 u104 104)⟩,⟨(R Z2839 u87 87),Z7435,(R Z2839 u87 87),(R Z2839 u87 87)⟩⟩,⟨⟨(R (R u8 Z379 8) u16 16),Z4605,(R (R u8 Z379 8) u16 16),(R (R u8 Z379 8) u16 16)⟩,⟨Z1409,Z5722,Z1409,Z1409⟩,⟨(R u43 (R u12 Z2246 12) 43),Z6896,(R u43 (R u12 Z2246 12) 43),(R u43 (R u12 Z2246 12) 43)⟩,⟨Z3047,Z7584,Z3047,Z3047⟩⟩,⟨⟨Z921,Z5365,Z921,Z921⟩,⟨(R u15 Z1586 15),Z5820,(R u15 Z1586 15),(R u15 Z1586 15)⟩,⟨(R u113 Z2509 113),Z7007,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3432,(R (R Z7691 u28 28) u104 104),Z3432,Z3432⟩⟩,⟨⟨Z1067,Z5474,Z1067,Z1067⟩,⟨Z1853,Z6332,Z1853,Z1853⟩,⟨Z2670,Z7163,Z2670,Z2670⟩,⟨Z3739,(R Z7837 u104 104),Z3739,Z3739⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3813,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1107,Z5502,Z1107,Z1107⟩,⟨(R u45 Z1892 45),Z6474,(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u113 Z2720 113),Z7234,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u65 Z226 65),(R Z4411 u87 87),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1245,Z5660,Z1245,Z1245⟩,⟨(R u8 Z2068 8),Z6797,(R u8 Z2068 8),(R u8 Z2068 8)⟩,⟨(R Z2889 u104 104),(R Z7475 u104 104),(R Z2889 u104 104),(R Z2889 u104 104)⟩⟩,⟨⟨(R (R (R u12 (R Z588 u11 11) 12) u16 16) u28 28),Z4663,(R (R (R u12 (R Z588 u11 11) 12) u16 16) u28 28),(R (R (R u12 (R Z588 u11 11) 12) u16 16) u28 28)⟩,⟨Z1490,Z5747,Z1490,Z1490⟩,⟨(R u109 Z2313 109),(R (R Z6945 u64 64) u128 128),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R u62 (R u45 Z3108 45) 62),(R Z7618 u104 104),(R u62 (R u45 Z3108 45) 62),(R u62 (R u45 Z3108 45) 62)⟩⟩,⟨⟨(R Z988 u87 87),Z5403,(R Z988 u87 87),(R Z988 u87 87)⟩,⟨(R (R (R Z1651 u16 16) u28 28) u64 64),Z5859,(R (R (R Z1651 u16 16) u28 28) u64 64),(R (R (R Z1651 u16 16) u28 28) u64 64)⟩,⟨(R u113 Z2549 113),Z7078,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3506,(R Z7746 u28 28),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3866,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1131,(R Z5534 u87 87),Z1131,Z1131⟩,⟨Z1964,Z6588,Z1964,Z1964⟩,⟨Z2770,(R (R Z7286 u64 64) u128 128),Z2770,Z2770⟩⟩,⟨⟨(R u78 Z290 78),Z4525,(R u78 Z290 78),(R u78 Z290 78)⟩,⟨Z1306,Z5687,Z1306,Z1306⟩,⟨Z2202,(R (R Z6828 u64 64) u128 128),Z2202,Z2202⟩,⟨(R u62 (R u26 Z2959 26) 62),(R (R Z7511 u64 64) u128 128),(R u62 (R u26 Z2959 26) 62),(R u62 (R u26 Z2959 26) 62)⟩⟩,⟨⟨(R u80 (R u78 Z709 78) 80),Z4726,(R u80 (R u78 Z709 78) 80),(R u80 (R u78 Z709 78) 80)⟩,⟨Z1515,Z5769,Z1515,Z1515⟩,⟨(R u45 Z2331 45),Z6969,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3211,(R Z7650 u28 28),Z3211,Z3211⟩⟩,⟨⟨Z1020,(R Z5427 u87 87),Z1020,Z1020⟩,⟨Z1742,Z6044,Z1742,Z1742⟩,⟨(R u113 Z2604 113),(R Z7108 u28 28),(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3614,Z7774,Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4256,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1153,(R Z5554 u87 87),Z1153,Z1153⟩,⟨Z1994,Z6718,Z1994,Z1994⟩,⟨Z2810,Z7421,Z2810,Z2810⟩⟩,⟨⟨(R u8 Z357 8),Z4560,(R u8 Z357 8),(R u8 Z357 8)⟩,⟨(R (R Z1385 u11 11) u28 28),Z5709,(R (R Z1385 u11 11) u28 28),(R (R Z1385 u11 11) u28 28)⟩,⟨(R u107 Z2233 107),(R (R (R Z6873 u64 64) u104 104) u128 128),(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R u43 Z3009 43),(R Z7568 u28 28),(R u43 Z3009 43),(R u43 Z3009 43)⟩⟩,⟨⟨(R u80 (R (R (R Z828 u72 72) u76 76) u79 79) 80),(R Z5330 u87 87),(R u80 (R (R (R Z828 u72 72) u76 76) u79 79) 80),(R u80 (R (R (R Z828 u72 72) u76 76) u79 79) 80)⟩,⟨(R u78 Z1559 78),Z5799,(R u78 Z1559 78),(R u78 Z1559 78)⟩,⟨(R (R Z2457 u16 16) u47 47),(R Z6992 u28 28),(R (R Z2457 u16 16) u47 47),(R (R Z2457 u16 16) u47 47)⟩,⟨Z3327,(R Z7674 u104 104),Z3327,Z3327⟩⟩,⟨⟨Z1037,Z5459,Z1037,Z1037⟩,⟨(R u43 Z1789 43),(R Z6130 u28 28),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨Z2651,(R Z7139 u104 104),Z2651,Z2651⟩,⟨Z3680,(R (R Z7802 u64 64) u128 128),Z3680,Z3680⟩⟩⟩,⟨⟨⟨(R u12 (R u8 Z146 8) 12),Z4355,(R u12 (R u8 Z146 8) 12),(R u12 (R u8 Z146 8) 12)⟩,⟨Z1201,(R Z5573 u87 87),Z1201,Z1201⟩,⟨Z2048,Z6739,Z2048,Z2048⟩,⟨Z2844,(R Z7444 u28 28),Z2844,Z2844⟩⟩,⟨⟨(R u65 Z440 65),Z4610,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1444,Z5727,Z1444,Z1444⟩,⟨(R u43 Z2250 43),Z6904,(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨(R (R Z3075 u28 28) u64 64),(R Z7592 u28 28),(R (R Z3075 u28 28) u64 64),(R (R Z3075 u28 28) u64 64)⟩⟩,⟨⟨Z932,Z5370,Z932,Z932⟩,⟨(R u15 Z1591 15),Z5828,(R u15 Z1591 15),(R u15 Z1591 15)⟩,⟨(R u113 Z2513 113),(R (R Z7021 u64 64) u128 128),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3437,(R (R (R Z7696 u28 28) u64 64) u128 128),Z3437,Z3437⟩⟩,⟨⟨(R Z1090 u87 87),Z5478,(R Z1090 u87 87),(R Z1090 u87 87)⟩,⟨Z1862,(R (R Z6348 u64 64) u128 128),Z1862,Z1862⟩,⟨Z2674,(R (R Z7172 u64 64) u128 128),Z2674,Z2674⟩,⟨Z3759,Z7843,Z3759,Z3759⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3821,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1111,(R Z5521 u87 87),Z1111,Z1111⟩,⟨(R u109 Z1930 109),(R (R Z6490 u64 64) u128 128),(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨Z2734,Z7246,Z2734,Z2734⟩⟩,⟨⟨(R u65 Z233 65),Z4488,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R (R Z1252 u72 72) u87 87),Z5667,(R (R Z1252 u72 72) u87 87),(R (R Z1252 u72 72) u87 87)⟩,⟨(R u109 (R u107 Z2139 107) 109),Z6811,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨Z2893,Z7484,Z2893,Z2893⟩⟩,⟨⟨(R u45 (R u15 Z633 15) 45),Z4684,(R u45 (R u15 Z633 15) 45),(R u45 (R u15 Z633 15) 45)⟩,⟨Z1496,Z5754,Z1496,Z1496⟩,⟨(R u109 Z2317 109),Z6954,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R u109 Z3143 109),Z7628,(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩,⟨⟨Z993,Z5409,Z993,Z993⟩,⟨(R u80 Z1657 80),Z5867,(R u80 Z1657 80),(R u80 Z1657 80)⟩,⟨(R u113 Z2553 113),(R Z7085 u28 28),(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3525,(R (R Z7755 u28 28) u104 104),Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3875,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1137,(R Z5538 u87 87),Z1137,Z1137⟩,⟨Z1969,(R (R Z6600 u64 64) u128 128),Z1969,Z1969⟩,⟨Z2779,Z7398,Z2779,Z2779⟩⟩,⟨⟨Z300,Z4530,Z300,Z300⟩,⟨(R u26 Z1315 26),Z5692,(R u26 Z1315 26),(R u26 Z1315 26)⟩,⟨(R u43 Z2212 43),(R Z6844 u28 28),(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨Z2975,(R Z7526 u28 28),Z2975,Z2975⟩⟩,⟨⟨(R u80 (R u78 Z713 78) 80),Z5316,(R u80 (R u78 Z713 78) 80),(R u80 (R u78 Z713 78) 80)⟩,⟨Z1519,Z5776,Z1519,Z1519⟩,⟨(R u62 (R u45 Z2337 45) 62),Z6973,(R u62 (R u45 Z2337 45) 62),(R u62 (R u45 Z2337 45) 62)⟩,⟨(R Z3237 u47 47),Z7655,(R Z3237 u47 47),(R Z3237 u47 47)⟩⟩,⟨⟨Z1025,Z5445,Z1025,Z1025⟩,⟨Z1768,Z6058,Z1768,Z1768⟩,⟨(R u113 Z2614 113),(R Z7112 u104 104),(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3618,(R Z7783 u104 104),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4270,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1158,(R Z5559 u87 87),Z1158,Z1158⟩,⟨(R Z2017 u47 47),Z6724,(R Z2017 u47 47),(R Z2017 u47 47)⟩,⟨Z2819,Z7425,Z2819,Z2819⟩⟩,⟨⟨(R u8 Z365 8),Z4570,(R u8 Z365 8),(R u8 Z365 8)⟩,⟨Z1390,Z5713,Z1390,Z1390⟩,⟨(R u107 Z2238 107),(R (R Z6880 u64 64) u128 128),(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R u107 Z3031 107),(R Z7572 u104 104),(R u107 Z3031 107),(R u107 Z3031 107)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z5335 u87 87),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u15 Z1575 15),Z5804,(R u15 Z1575 15),(R u15 Z1575 15)⟩,⟨(R (R Z2482 u104 104) u128 128),(R Z6998 u28 28),(R (R Z2482 u104 104) u128 128),(R (R Z2482 u104 104) u128 128)⟩,⟨Z3375,Z7679,Z3375,Z3375⟩⟩,⟨⟨Z1041,Z5464,Z1041,Z1041⟩,⟨(R u107 Z1827 107),(R (R Z6232 u64 64) u128 128),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨Z2661,Z7150,Z2661,Z2661⟩,⟨Z3707,(R (R Z7814 u64 64) u128 128),Z3707,Z3707⟩⟩⟩,⟨⟨⟨Z177,(R Z4380 u87 87),Z177,Z177⟩,⟨(R u8 Z1209 8),(R Z5578 u87 87),(R u8 Z1209 8),(R u8 Z1209 8)⟩,⟨Z2054,Z6745,Z2054,Z2054⟩,⟨Z2852,(R Z7450 u28 28),Z2852,Z2852⟩⟩,⟨⟨Z459,Z4620,Z459,Z459⟩,⟨(R (R Z1460 u76 76) u90 90),Z5732,(R (R Z1460 u76 76) u90 90),(R (R Z1460 u76 76) u90 90)⟩,⟨(R u107 Z2270 107),Z6913,(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨Z3082,Z7598,Z3082,Z3082⟩⟩,⟨⟨Z941,Z5379,Z941,Z941⟩,⟨Z1605,Z5836,Z1605,Z1605⟩,⟨(R u113 Z2518 113),(R (R (R Z7026 u64 64) u104 104) u128 128),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3463,(R (R Z7711 u64 64) u128 128),Z3463,Z3463⟩⟩,⟨⟨Z1095,Z5484,Z1095,Z1095⟩,⟨Z1873,Z6404,Z1873,Z1873⟩,⟨Z2678,(R Z7192 u28 28),Z2678,Z2678⟩,⟨Z3763,(R (R Z7851 u64 64) u128 128),Z3763,Z3763⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3830,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1115,(R Z5525 u87 87),Z1115,Z1115⟩,⟨Z1944,(R Z6554 u28 28),Z1944,Z1944⟩,⟨(R u62 Z2748 62),(R (R Z7251 u28 28) u104 104),(R u62 Z2748 62),(R u62 Z2748 62)⟩⟩,⟨⟨Z247,Z4504,Z247,Z247⟩,⟨Z1280,Z5675,Z1280,Z1280⟩,⟨Z2175,(R Z6819 u28 28),Z2175,Z2175⟩,⟨(R u113 Z2928 113),Z7489,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u109 (R u78 Z654 78) 109),Z4698,(R u109 (R u78 Z654 78) 109),(R u109 (R u78 Z654 78) 109)⟩,⟨Z1504,Z5760,Z1504,Z1504⟩,⟨(R u109 Z2323 109),(R Z6961 u28 28),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R u109 Z3151 109),Z7635,(R u109 Z3151 109),(R u109 Z3151 109)⟩⟩,⟨⟨Z1001,(R Z5419 u87 87),Z1001,Z1001⟩,⟨(R u80 Z1665 80),Z5972,(R u80 Z1665 80),(R u80 Z1665 80)⟩,⟨(R u113 Z2557 113),Z7095,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3564,(R Z7759 u28 28),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3880,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1143,(R Z5543 u87 87),Z1143,Z1143⟩,⟨Z1986,Z6674,Z1986,Z1986⟩,⟨(R Z2784 u126 126),Z7411,(R Z2784 u126 126),(R Z2784 u126 126)⟩⟩,⟨⟨(R u15 Z320 15),Z4540,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R u26 Z1325 26),Z5697,(R u26 Z1325 26),(R u26 Z1325 26)⟩,⟨(R u43 Z2222 43),(R Z6850 u104 104),(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨(R (R Z2995 u90 90) u126 126),Z7536,(R (R Z2995 u90 90) u126 126),(R (R Z2995 u90 90) u126 126)⟩⟩,⟨⟨(R u78 Z722 78),Z5320,(R u78 Z722 78),(R u78 Z722 78)⟩,⟨(R u62 (R u26 Z1526 26) 62),Z5783,(R u62 (R u26 Z1526 26) 62),(R u62 (R u26 Z1526 26) 62)⟩,⟨(R u109 Z2360 109),Z6977,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨(R Z3260 u128 128),(R (R Z7659 u64 64) u128 128),(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩,⟨⟨Z1029,Z5449,Z1029,Z1029⟩,⟨Z1772,Z6072,Z1772,Z1772⟩,⟨Z2628,Z7116,Z2628,Z2628⟩,⟨Z3633,Z7788,Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4316 u87 87),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1163,(R Z5563 u87 87),Z1163,Z1163⟩,⟨Z2034,Z6728,Z2034,Z2034⟩,⟨(R Z2835 u87 87),Z7430,(R Z2835 u87 87),(R Z2835 u87 87)⟩⟩,⟨⟨(R (R u8 Z374 8) u16 16),Z4586,(R (R u8 Z374 8) u16 16),(R (R u8 Z374 8) u16 16)⟩,⟨Z1397,Z5718,Z1397,Z1397⟩,⟨Z2242,Z6889,Z2242,Z2242⟩,⟨(R u107 Z3041 107),Z7576,(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z5352,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u15 Z1580 15),Z5811,(R u15 Z1580 15),(R u15 Z1580 15)⟩,⟨(R u49 Z2505 49),(R Z7003 u104 104),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3394,(R (R Z7684 u64 64) u128 128),Z3394,Z3394⟩⟩,⟨⟨Z1046,Z5469,Z1046,Z1046⟩,⟨Z1837,(R Z6310 u28 28),Z1837,Z1837⟩,⟨Z2665,(R Z7159 u104 104),Z2665,Z2665⟩,⟨Z3715,(R (R Z7829 u64 64) u128 128),Z3715,Z3715⟩⟩⟩,⟨⟨⟨(R (R Z192 u72 72) u76 76),(R Z4388 u87 87),(R (R Z192 u72 72) u76 76),(R (R Z192 u72 72) u76 76)⟩,⟨Z1216,(R Z5585 u87 87),Z1216,Z1216⟩,⟨(R u8 Z2059 8),Z6781,(R u8 Z2059 8),(R u8 Z2059 8)⟩,⟨(R Z2864 u64 64),Z7456,(R Z2864 u64 64),(R Z2864 u64 64)⟩⟩,⟨⟨(R u78 Z492 78),Z4639,(R u78 Z492 78),(R u78 Z492 78)⟩,⟨(R Z1464 u76 76),Z5737,(R Z1464 u76 76),(R Z1464 u76 76)⟩,⟨(R u107 Z2276 107),Z6934,(R u107 Z2276 107),(R u107 Z2276 107)⟩,⟨Z3098,Z7602,Z3098,Z3098⟩⟩,⟨⟨Z970,Z5386,Z970,Z970⟩,⟨(R (R Z1623 u79 79) u87 87),Z5844,(R (R Z1623 u79 79) u87 87),(R (R Z1623 u79 79) u87 87)⟩,⟨(R u49 Z2524 49),(R (R Z7033 u64 64) u128 128),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3488,(R Z7733 u28 28),Z3488,Z3488⟩⟩,⟨⟨Z1099,Z5489,Z1099,Z1099⟩,⟨Z1883,(R (R Z6448 u64 64) u128 128),Z1883,Z1883⟩,⟨(R u49 Z2688 49),(R (R Z7201 u64 64) u128 128),(R u49 Z2688 49),(R u49 Z2688 49)⟩,Z3773⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3799,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1104,Z5498,Z1104,Z1104⟩,⟨(R Z1888 u104 104),Z6466,(R Z1888 u104 104),(R Z1888 u104 104)⟩,⟨(R u113 Z2714 113),(R (R Z7226 u64 64) u128 128),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u1 Z206 1),(R Z4406 u87 87),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1238,Z5657,Z1238,Z1238⟩,⟨(R u8 Z2065 8),(R (R Z6792 u64 64) u128 128),(R u8 Z2065 8),(R u8 Z2065 8)⟩,⟨Z2879,(R Z7468 u104 104),Z2879,Z2879⟩⟩,⟨⟨(R (R Z559 u76 76) u79 79),Z4659,(R (R Z559 u76 76) u79 79),(R (R Z559 u76 76) u79 79)⟩,⟨Z1471,Z5743,Z1471,Z1471⟩,⟨(R u45 Z2310 45),(R Z6940 u104 104),(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨(R Z3103 u128 128),Z7613,(R Z3103 u128 128),(R Z3103 u128 128)⟩⟩,⟨⟨(R Z984 u87 87),Z5396,(R Z984 u87 87),(R Z984 u87 87)⟩,⟨(R (R (R Z1648 u16 16) u28 28) u64 64),Z5854,(R (R (R Z1648 u16 16) u28 28) u64 64),(R (R (R Z1648 u16 16) u28 28) u64 64)⟩,⟨(R u49 Z2529 49),Z7070,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3498,(R (R (R Z7740 u28 28) u64 64) u128 128),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3861,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1127,(R Z5531 u87 87),Z1127,Z1127⟩,⟨Z1956,(R Z6578 u104 104),Z1956,Z1956⟩,⟨Z2757,Z7263,Z2757,Z2757⟩⟩,⟨⟨(R u78 Z281 78),Z4522,(R u78 Z281 78),(R u78 Z281 78)⟩,⟨(R Z1302 u90 90),Z5683,(R Z1302 u90 90),(R Z1302 u90 90)⟩,⟨Z2196,Z6824,Z2196,Z2196⟩,⟨Z2946,Z7508,Z2946,Z2946⟩⟩,⟨⟨(R u80 (R u78 Z700 78) 80),Z4708,(R u80 (R u78 Z700 78) 80),(R u80 (R u78 Z700 78) 80)⟩,⟨Z1510,Z5765,Z1510,Z1510⟩,⟨(R u109 Z2328 109),Z6966,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R (R u62 Z3181 62) u64 64),(R Z7647 u28 28),(R (R u62 Z3181 62) u64 64),(R (R u62 Z3181 62) u64 64)⟩⟩,⟨⟨Z1017,(R Z5424 u87 87),Z1017,Z1017⟩,⟨(R u113 (R u65 Z1720 65) 113),Z6012,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u49 Z2588 49),Z7103,(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3591,(R (R (R Z7765 u28 28) u64 64) u128 128),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3885,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1150,(R Z5550 u87 87),Z1150,Z1150⟩,⟨(R Z1991 u104 104),(R (R Z6708 u64 64) u128 128),(R Z1991 u104 104),(R Z1991 u104 104)⟩,⟨Z2796,(R Z7417 u104 104),Z2796,Z2796⟩⟩,⟨⟨(R (R (R Z351 u72 72) u79 79) u87 87),Z4554,(R (R (R Z351 u72 72) u79 79) u87 87),(R (R (R Z351 u72 72) u79 79) u87 87)⟩,⟨Z1360,Z5704,Z1360,Z1360⟩,⟨(R u107 Z2229 107),Z6858,(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨(R u43 Z3002 43),Z7561,(R u43 Z3002 43),(R u43 Z3002 43)⟩⟩,⟨⟨(R (R (R u15 (R Z749 u11 11) 15) u16 16) u47 47),Z5326,(R (R (R u15 (R Z749 u11 11) 15) u16 16) u47 47),(R (R (R u15 (R Z749 u11 11) 15) u16 16) u47 47)⟩,⟨Z1547,Z5793,Z1547,Z1547⟩,⟨(R u109 (R u107 Z2420 107) 109),(R Z6982 u28 28),(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,⟨Z3319,Z7669,Z3319,Z3319⟩⟩,⟨⟨Z1034,Z5456,Z1034,Z1034⟩,⟨Z1781,(R (R Z6100 u64 64) u128 128),Z1781,Z1781⟩,⟨Z2647,(R Z7134 u28 28),Z2647,Z2647⟩,⟨Z3654,(R (R Z7796 u64 64) u128 128),Z3654,Z3654⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4350,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1168,(R Z5569 u87 87),Z1168,Z1168⟩,⟨(R Z2044 u104 104),Z6736,(R Z2044 u104 104),(R Z2044 u104 104)⟩,⟨Z2840,Z7440,Z2840,Z2840⟩⟩,⟨⟨Z406,Z4606,Z406,Z406⟩,⟨Z1410,Z5724,Z1410,Z1410⟩,⟨(R u43 Z2247 43),Z6898,(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨Z3052,(R (R Z7587 u64 64) u128 128),Z3052,Z3052⟩⟩,⟨⟨Z922,Z5366,Z922,Z922⟩,⟨(R u15 Z1588 15),Z5823,(R u15 Z1588 15),(R u15 Z1588 15)⟩,⟨(R u113 Z2510 113),(R (R Z7008 u64 64) u128 128),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3433,(R Z7693 u28 28),Z3433,Z3433⟩⟩,⟨⟨Z1076,Z5475,Z1076,Z1076⟩,⟨Z1856,Z6334,Z1856,Z1856⟩,⟨Z2671,Z7164,Z2671,Z2671⟩,⟨Z3741,(R (R (R Z7839 u64 64) u104 104) u128 128),Z3741,Z3741⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3816,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1108,Z5503,Z1108,Z1108⟩,⟨(R u109 Z1918 109),Z6476,(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R u113 Z2725 113),(R (R Z7237 u64 64) u128 128),(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨(R u65 Z227 65),(R Z4412 u87 87),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R (R Z1248 u72 72) u87 87),Z5662,(R (R Z1248 u72 72) u87 87),(R (R Z1248 u72 72) u87 87)⟩,⟨(R u8 Z2069 8),(R (R Z6805 u64 64) u128 128),(R u8 Z2069 8),(R u8 Z2069 8)⟩,⟨(R (R Z2890 u104 104) u128 128),(R (R (R Z7478 u64 64) u104 104) u128 128),(R (R Z2890 u104 104) u128 128),(R (R Z2890 u104 104) u128 128)⟩⟩,⟨⟨(R (R (R u12 (R Z590 u11 11) 12) u16 16) u28 28),Z4664,(R (R (R u12 (R Z590 u11 11) 12) u16 16) u28 28),(R (R (R u12 (R Z590 u11 11) 12) u16 16) u28 28)⟩,⟨Z1493,Z5749,Z1493,Z1493⟩,⟨(R u109 Z2314 109),Z6947,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R u62 (R u45 Z3113 45) 62),(R Z7619 u104 104),(R u62 (R u45 Z3113 45) 62),(R u62 (R u45 Z3113 45) 62)⟩⟩,⟨⟨Z989,Z5405,Z989,Z989⟩,⟨Z1652,Z5861,Z1652,Z1652⟩,⟨(R u113 Z2550 113),Z7079,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3517,(R (R (R Z7747 u28 28) u64 64) u128 128),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3868,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1132,(R Z5535 u87 87),Z1132,Z1132⟩,⟨Z1965,Z6590,Z1965,Z1965⟩,⟨Z2772,(R (R Z7289 u64 64) u128 128),Z2772,Z2772⟩⟩,⟨⟨(R u78 Z291 78),Z4526,(R u78 Z291 78),(R u78 Z291 78)⟩,⟨(R u26 Z1312 26),Z5688,(R u26 Z1312 26),(R u26 Z1312 26)⟩,⟨Z2203,(R Z6839 u28 28),Z2203,Z2203⟩,⟨(R u26 Z2962 26),Z7514,(R u26 Z2962 26),(R u26 Z2962 26)⟩⟩,⟨⟨(R u80 (R u78 Z710 78) 80),Z4728,(R u80 (R u78 Z710 78) 80),(R u80 (R u78 Z710 78) 80)⟩,⟨Z1516,Z5770,Z1516,Z1516⟩,⟨(R u62 (R u45 Z2332 45) 62),(R (R Z6970 u64 64) u128 128),(R u62 (R u45 Z2332 45) 62),(R u62 (R u45 Z2332 45) 62)⟩,⟨(R (R Z3232 u47 47) u64 64),(R (R (R Z7651 u28 28) u64 64) u128 128),(R (R Z3232 u47 47) u64 64),(R (R Z3232 u47 47) u64 64)⟩⟩,⟨⟨Z1021,(R Z5428 u87 87),Z1021,Z1021⟩,⟨Z1754,Z6046,Z1754,Z1754⟩,⟨(R u113 Z2605 113),Z7109,(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3615,(R (R Z7775 u64 64) u128 128),Z3615,Z3615⟩⟩⟩,⟨⟨⟨Z88,(R Z4258 u87 87),Z88,Z88⟩,⟨Z1154,(R Z5555 u87 87),Z1154,Z1154⟩,⟨(R Z1995 u104 104),Z6719,(R Z1995 u104 104),(R Z1995 u104 104)⟩,⟨Z2815,(R (R Z7422 u64 64) u128 128),Z2815,Z2815⟩⟩,⟨⟨(R u8 Z359 8),Z4564,(R u8 Z359 8),(R u8 Z359 8)⟩,⟨Z1387,Z5710,Z1387,Z1387⟩,⟨(R u107 Z2234 107),Z6875,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R u43 Z3016 43),Z7569,(R u43 Z3016 43),(R u43 Z3016 43)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z5331 u87 87),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R (R Z1567 u90 90) u126 126),Z5801,(R (R Z1567 u90 90) u126 126),(R (R Z1567 u90 90) u126 126)⟩,⟨(R (R (R Z2458 u16 16) u47 47) u64 64),(R Z6993 u28 28),(R (R (R Z2458 u16 16) u47 47) u64 64),(R (R (R Z2458 u16 16) u47 47) u64 64)⟩,⟨Z3328,(R Z7675 u104 104),Z3328,Z3328⟩⟩,⟨⟨Z1038,Z5460,Z1038,Z1038⟩,⟨(R u107 Z1815 107),(R Z6132 u28 28),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨Z2652,Z7141,Z2652,Z2652⟩,⟨Z3683,(R Z7803 u104 104),Z3683,Z3683⟩⟩⟩,⟨⟨⟨(R u12 (R u8 Z158 8) 12),Z4368,(R u12 (R u8 Z158 8) 12),(R u12 (R u8 Z158 8) 12)⟩,⟨Z1202,(R Z5574 u87 87),Z1202,Z1202⟩,⟨Z2050,(R Z6742 u104 104),Z2050,Z2050⟩,⟨Z2846,(R Z7445 u28 28),Z2846,Z2846⟩⟩,⟨⟨(R u65 Z446 65),Z4611,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1446,Z5728,Z1446,Z1446⟩,⟨(R u43 (R u12 Z2251 12) 43),Z6905,(R u43 (R u12 Z2251 12) 43),(R u43 (R u12 Z2251 12) 43)⟩,⟨(R Z3076 u28 28),(R Z7593 u28 28),(R Z3076 u28 28),(R Z3076 u28 28)⟩⟩,⟨⟨(R Z933 u90 90),Z5372,(R Z933 u90 90),(R Z933 u90 90)⟩,⟨(R u15 Z1592 15),Z5829,(R u15 Z1592 15),(R u15 Z1592 15)⟩,⟨(R u113 Z2515 113),(R Z7022 u104 104),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3439,Z7697,Z3439,Z3439⟩⟩,⟨⟨(R Z1091 u87 87),Z5480,(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨Z1863,(R Z6364 u28 28),Z1863,Z1863⟩,⟨Z2675,Z7189,Z2675,Z2675⟩,⟨Z3760,(R (R Z7845 u64 64) u128 128),Z3760,Z3760⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3825,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1112,(R Z5522 u87 87),Z1112,Z1112⟩,⟨(R u109 Z1931 109),(R (R Z6492 u64 64) u128 128),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R u62 Z2736 62),(R (R Z7247 u64 64) u128 128),(R u62 Z2736 62),(R u62 Z2736 62)⟩⟩,⟨⟨(R u65 Z237 65),Z4494,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1254,Z5668,Z1254,Z1254⟩,⟨(R u109 (R u107 Z2140 107) 109),(R Z6812 u104 104),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨(R u49 Z2902 49),(R (R Z7485 u64 64) u128 128),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R u45 (R u15 Z634 15) 45),Z4690,(R u45 (R u15 Z634 15) 45),(R u45 (R u15 Z634 15) 45)⟩,⟨Z1497,Z5755,Z1497,Z1497⟩,⟨(R u109 Z2319 109),(R (R Z6958 u64 64) u128 128),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R u109 Z3145 109),(R (R Z7629 u64 64) u128 128),(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩,⟨⟨Z995,Z5411,Z995,Z995⟩,⟨(R u80 Z1659 80),Z5870,(R u80 Z1659 80),(R u80 Z1659 80)⟩,⟨(R u113 Z2554 113),(R Z7089 u104 104),(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3536,(R (R Z7756 u28 28) u104 104),Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3876,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1139,(R Z5539 u87 87),Z1139,Z1139⟩,⟨Z1975,(R (R Z6628 u64 64) u128 128),Z1975,Z1975⟩,⟨(R Z2781 u126 126),Z7399,(R Z2781 u126 126),(R Z2781 u126 126)⟩⟩,⟨⟨(R u15 (R u8 Z308 8) 15),Z4534,(R u15 (R u8 Z308 8) 15),(R u15 (R u8 Z308 8) 15)⟩,⟨(R u26 Z1316 26),Z5693,(R u26 Z1316 26),(R u26 Z1316 26)⟩,⟨(R u43 Z2213 43),(R Z6845 u28 28),(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨Z2986,(R (R (R Z7530 u28 28) u64 64) u128 128),Z2986,Z2986⟩⟩,⟨⟨(R u78 Z714 78),Z5317,(R u78 Z714 78),(R u78 Z714 78)⟩,⟨(R u26 Z1520 26),Z5778,(R u26 Z1520 26),(R u26 Z1520 26)⟩,⟨(R u109 Z2356 109),Z6974,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3252,Z7656,Z3252,Z3252⟩⟩,⟨⟨Z1026,Z5446,Z1026,Z1026⟩,⟨Z1769,(R Z6062 u28 28),Z1769,Z1769⟩,⟨(R u113 Z2616 113),Z7113,(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3619,(R Z7784 u104 104),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4280,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1159,(R Z5560 u87 87),Z1159,Z1159⟩,⟨(R Z2018 u47 47),(R Z6725 u104 104),(R Z2018 u47 47),(R Z2018 u47 47)⟩,⟨Z2821,Z7426,Z2821,Z2821⟩⟩,⟨⟨(R u8 Z366 8),Z4572,(R u8 Z366 8),(R u8 Z366 8)⟩,⟨Z1391,Z5714,Z1391,Z1391⟩,⟨(R u107 Z2239 107),(R (R Z6882 u64 64) u128 128),(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R u107 Z3033 107),Z7573,(R u107 Z3033 107),(R u107 Z3033 107)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z5336 u87 87),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1576,Z5806,Z1576,Z1576⟩,⟨(R u49 Z2490 49),(R Z6999 u28 28),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3378,(R (R Z7681 u64 64) u128 128),Z3378,Z3378⟩⟩,⟨⟨Z1042,Z5465,Z1042,Z1042⟩,⟨(R u107 Z1828 107),Z6300,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨Z2662,(R (R Z7151 u64 64) u128 128),Z2662,Z2662⟩,⟨Z3708,(R (R Z7816 u64 64) u128 128),Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R (R Z188 u72 72) u76 76),(R Z4384 u87 87),(R (R Z188 u72 72) u76 76),(R (R Z188 u72 72) u76 76)⟩,⟨Z1210,(R Z5580 u87 87),Z1210,Z1210⟩,⟨(R u8 Z2056 8),Z6746,(R u8 Z2056 8),(R u8 Z2056 8)⟩,⟨Z2853,(R Z7451 u28 28),Z2853,Z2853⟩⟩,⟨⟨(R u26 (R u12 Z473 12) 26),Z4624,(R u26 (R u12 Z473 12) 26),(R u26 (R u12 Z473 12) 26)⟩,⟨(R Z1461 u90 90),Z5733,(R Z1461 u90 90),(R Z1461 u90 90)⟩,⟨(R u107 Z2271 107),(R (R Z6916 u64 64) u128 128),(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨Z3087,(R Z7599 u104 104),Z3087,Z3087⟩⟩,⟨⟨Z958,Z5382,Z958,Z958⟩,⟨Z1611,Z5838,Z1611,Z1611⟩,⟨(R u113 Z2519 113),Z7027,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3464,(R (R (R Z7722 u64 64) u104 104) u128 128),Z3464,Z3464⟩⟩,⟨⟨Z1096,Z5485,Z1096,Z1096⟩,⟨Z1877,Z6414,Z1877,Z1877⟩,⟨Z2679,Z7193,Z2679,Z2679⟩,Z3764⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3854,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1122,(R Z5526 u87 87),Z1122,Z1122⟩,⟨Z1946,(R Z6556 u28 28),Z1946,Z1946⟩,⟨(R u62 Z2749 62),(R Z7253 u28 28),(R u62 Z2749 62),(R u62 Z2749 62)⟩⟩,⟨⟨(R u8 Z251 8),Z4514,(R u8 Z251 8),(R u8 Z251 8)⟩,⟨Z1292,Z5676,Z1292,Z1292⟩,⟨Z2176,Z6820,Z2176,Z2176⟩,⟨(R u113 Z2930 113),Z7490,(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩,⟨⟨(R u109 Z663 109),Z4700,(R u109 Z663 109),(R u109 Z663 109)⟩,⟨Z1505,Z5761,Z1505,Z1505⟩,⟨(R u109 Z2324 109),Z6962,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R Z3153 u126 126),Z7639,(R Z3153 u126 126),(R Z3153 u126 126)⟩⟩,⟨⟨Z1002,(R Z5420 u87 87),Z1002,Z1002⟩,⟨(R u80 Z1668 80),Z5982,(R u80 Z1668 80),(R u80 Z1668 80)⟩,⟨(R u113 Z2558 113),(R Z7097 u28 28),(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3572,(R Z7760 u28 28),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3881,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1145,(R Z5544 u87 87),Z1145,Z1145⟩,⟨Z1987,(R (R Z6688 u64 64) u128 128),Z1987,Z1987⟩,⟨(R Z2785 u126 126),Z7412,(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩,⟨⟨(R (R (R Z347 u72 72) u79 79) u87 87),Z4542,(R (R (R Z347 u72 72) u79 79) u87 87),(R (R (R Z347 u72 72) u79 79) u87 87)⟩,⟨(R u26 Z1326 26),Z5698,(R u26 Z1326 26),(R u26 Z1326 26)⟩,⟨(R (R u43 (R Z2225 u11 11) 43) u47 47),Z6852,(R (R u43 (R Z2225 u11 11) 43) u47 47),(R (R u43 (R Z2225 u11 11) 43) u47 47)⟩,⟨(R Z2996 u90 90),(R (R Z7538 u64 64) u128 128),(R Z2996 u90 90),(R Z2996 u90 90)⟩⟩,⟨⟨(R u15 Z738 15),Z5321,(R u15 Z738 15),(R u15 Z738 15)⟩,⟨(R u62 Z1528 62),Z5785,(R u62 Z1528 62),(R u62 Z1528 62)⟩,⟨(R u109 (R u78 Z2362 78) 109),Z6978,(R u109 (R u78 Z2362 78) 109),(R u109 (R u78 Z2362 78) 109)⟩,⟨(R Z3261 u128 128),Z7664,(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩,⟨⟨Z1030,Z5450,Z1030,Z1030⟩,⟨Z1774,Z6074,Z1774,Z1774⟩,⟨Z2639,(R (R Z7117 u64 64) u128 128),Z2639,Z2639⟩,⟨Z3635,(R (R Z7790 u64 64) u128 128),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4326,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1164,(R Z5565 u87 87),Z1164,Z1164⟩,⟨Z2035,(R (R Z6730 u64 64) u128 128),Z2035,Z2035⟩,⟨(R Z2836 u87 87),Z7432,(R Z2836 u87 87),(R Z2836 u87 87)⟩⟩,⟨⟨(R (R u8 Z375 8) u16 16),Z4594,(R (R u8 Z375 8) u16 16),(R (R u8 Z375 8) u16 16)⟩,⟨Z1399,Z5719,Z1399,Z1399⟩,⟨(R u43 Z2243 43),(R Z6891 u28 28),(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨(R u107 Z3042 107),(R (R Z7577 u64 64) u128 128),(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨Z883,Z5358,Z883,Z883⟩,⟨Z1581,Z5813,Z1581,Z1581⟩,⟨(R u113 Z2506 113),Z7004,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3395,(R (R Z7686 u64 64) u128 128),Z3395,Z3395⟩⟩,⟨⟨Z1063,Z5470,Z1063,Z1063⟩,⟨Z1840,(R Z6312 u28 28),Z1840,Z1840⟩,⟨Z2666,(R Z7160 u104 104),Z2666,Z2666⟩,⟨Z3716,(R Z7833 u104 104),Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R (R Z193 u72 72) u76 76),(R Z4394 u87 87),(R (R Z193 u72 72) u76 76),(R (R Z193 u72 72) u76 76)⟩,⟨(R u8 Z1217 8),Z5653,(R u8 Z1217 8),(R u8 Z1217 8)⟩,⟨Z2060,Z6784,Z2060,Z2060⟩,⟨(R Z2865 u64 64),Z7457,(R Z2865 u64 64),(R Z2865 u64 64)⟩⟩,⟨⟨(R u78 Z503 78),Z4648,(R u78 Z503 78),(R u78 Z503 78)⟩,⟨(R (R Z1465 u76 76) u90 90),Z5738,(R (R Z1465 u76 76) u90 90),(R (R Z1465 u76 76) u90 90)⟩,⟨(R u45 Z2299 45),Z6935,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R Z3099 u128 128),Z7603,(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩,⟨⟨Z971,Z5387,Z971,Z971⟩,⟨(R (R Z1624 u79 79) u87 87),Z5846,(R (R Z1624 u79 79) u87 87),(R (R Z1624 u79 79) u87 87)⟩,⟨(R u49 Z2525 49),(R (R Z7035 u64 64) u128 128),(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3489,(R (R Z7735 u28 28) u104 104),Z3489,Z3489⟩⟩,⟨⟨Z1100,Z5491,Z1100,Z1100⟩,⟨(R Z1884 u104 104),(R Z6454 u28 28),(R Z1884 u104 104),(R Z1884 u104 104)⟩,⟨(R u49 Z2694 49),Z7215,(R u49 Z2694 49),(R u49 Z2694 49)⟩,Z3774⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30074 ok30074)
