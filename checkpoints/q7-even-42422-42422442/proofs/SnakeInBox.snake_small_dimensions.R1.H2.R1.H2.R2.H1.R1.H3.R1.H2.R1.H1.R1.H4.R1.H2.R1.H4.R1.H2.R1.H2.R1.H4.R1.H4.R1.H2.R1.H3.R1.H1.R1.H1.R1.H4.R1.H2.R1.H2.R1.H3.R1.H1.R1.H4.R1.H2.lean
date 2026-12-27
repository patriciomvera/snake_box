import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H4_R1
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
private def s20287 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 102261024309276) (lf 90117) (lf 90117)) (node (lf 11342766217) (lf 8560027915313891016712) (lf 11342766217) (lf 11342766217)) (lf 1679437) (lf 2023543)) (node (node (lf 13490004101) (lf 6863008545114027376684) (lf 13490004101) (lf 13490004101)) (node (lf 7449600015) (lf 882782497342357516) (lf 7449600015) (lf 7449600015)) (lf 1744981) (lf 3309885)) (node (node (lf 12013756563) (lf 7822347340931912024140) (lf 12013756563) (lf 12013756563)) (node (lf 12819292311) (lf 1062939679261065252) (lf 12819292311) (lf 12819292311)) (lf 14832804045) (lf 837768490630152227)) (node (node (lf 414347110381682700) (lf 950373881725190182) (lf 414347110381682700) (lf 414347110381682700)) (node (lf 1614019) (lf 1044942872669356080) (lf 1614019) (lf 1614019)) (lf 128108541542600) (lf 810731500105793560))) (node (node (node (lf 1597579) (lf 756691603112132638) (lf 1597579) (lf 1597579)) (node (lf 8633913990596238000266) (lf 882780298319101960) (lf 8633913990596238000266) (lf 8633913990596238000266)) (lf 130306960662733) (lf 2007261)) (node (node (lf 7453250302387237781643) (lf 7379535397975390371892) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 92487031301390908245950482) (lf 8707908114877520871436) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (lf 974919) (lf 3219847)) (node (node (lf 117110136316053) (lf 1071972718918615048) (lf 117110136316053) (lf 117110136316053)) (node (lf 34638710399019) (lf 8781587017975575740452) (lf 34638710399019) (lf 34638710399019)) (lf 1876131) (lf 954863187500105782)) (node (node (lf 1294488) (lf 14160461872) (lf 1294488) (lf 1294488)) (node (lf 125908377182341) (lf 1062957271447273532) (lf 125908377182341) (lf 125908377182341)) (lf 7315693645) (lf 7822338305145354944536))) (node (node (node (lf 11074084997) (lf 7527091324072197799966) (lf 11074084997) (lf 11074084997)) (node (lf 33538393350157) (lf 8560226073697495678984) (lf 33538393350157) (lf 33538393350157)) (lf 131405666967751) (lf 3178761)) (node (node (lf 11610988677) (lf 837769592691966006) (lf 11610988677) (lf 11610988677)) (node (lf 1482805) (lf 1044913185855340558) (lf 1482805) (lf 1482805)) (lf 5973385289) (lf 94568939094044)) (node (node (lf 10268893319) (lf 950352989393338382) (lf 10268893319) (lf 10268893319)) (node (lf 33539064438813) (lf 1044928579018031146) (lf 33539064438813) (lf 33539064438813)) (lf 7852564517) (lf 113262784528448)) (node (node (lf 99517145063557) (lf 134154579509308) (lf 99517145063557) (lf 99517145063557)) (node (lf 8486430125394151096454) (lf 8781695128555888640080) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 7449976913) (lf 837761893560287260))) (node (node (node (lf 13355786375) (lf 6863008542915004121128) (lf 13355786375) (lf 13355786375)) (node (lf 129753983254668) (lf 7231862344203410636812) (lf 129753983254668) (lf 129753983254668)) (lf 5436465225) (lf 3178789)) (node (node (lf 1171597) (lf 102261024358458) (lf 1171597) (lf 1171597)) (node (lf 12148056213) (lf 1098959680723976212) (lf 12148056213) (lf 12148056213)) (lf 1007691) (lf 13087014940)) (node (node (lf 10268876937) (lf 1098994317488193556) (lf 10268876937) (lf 10268876937)) (node (lf 4228341815) (lf 8781587021274110623786) (lf 4228341815) (lf 4228341815)) (lf 15638257863) (lf 837753097467166744)) (node (node (lf 8486322021408760414342) (lf 7231754255613330292744) (lf 8486322021408760414342) (lf 8486322021408760414342)) (lf 128107668971721) (lf 7852679219) (lf 900818886352863260)))) (node (node (node (node (lf 77978150488493595035746308) (lf 116553870213148) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 15637749925) (lf 747672308155727880) (lf 15637749925) (lf 15637749925)) (lf 59928551661581) (lf 2023655)) (node (node (lf 110512261243017) (lf 837764092986343468) (lf 110512261243017) (lf 110512261243017)) (node (lf 4362477609) (lf 1071933684510490636) (lf 4362477609) (lf 4362477609)) (lf 4280059004650550607892) (lf 3227973)) (node (node (lf 46731190509587) (lf 950340894362599432) (lf 46731190509587) (lf 46731190509587)) (node (lf 105015642841255) (lf 9002812838871671652388) (lf 105015642841255) (lf 105015642841255)) (lf 778319) (lf 107214463828020)) (node (node (lf 1302559) (lf 1098994318696153126) (lf 1302559) (lf 1302559)) (node (lf 46734412161093) (lf 1062963868517138480) (lf 46734412161093) (lf 46734412161093)) (lf 128108541313192) (lf 7527091320773662916632))) (node (node (node (lf 1089541) (lf 774706001621647390) (lf 1089541) (lf 1089541)) (node (lf 33538393350187) (lf 1071931485487235080) (lf 33538393350187) (lf 33538393350187)) (lf 130306960629901) (lf 2023615)) (node (node (lf 42334217674763) (lf 837768493180338228) (lf 42334217674763) (lf 42334217674763)) (node (lf 133602945179827) (lf 7010501416418004992014) (lf 133602945179827) (lf 133602945179827)) (lf 1777875) (lf 83567178965016)) (node (node (lf 954862087250813074) (lf 950350790235832332) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 105015911276699) (lf 91263492030502) (lf 105015911276699) (lf 105015911276699)) (lf 1892515) (lf 107214598307894)) (node (node (lf 417827) (lf 129756532932656) (lf 417827) (lf 417827)) (node (lf 8412670170696942895236) (lf 1062977062656868412) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 130307900154029) (lf 810734797835190300))) (node (node (node (lf 13221601413) (lf 900806791725056030) (lf 13221601413) (lf 13221601413)) (node (lf 59927477723173) (lf 6051171644292049518604) (lf 59927477723173) (lf 59927477723173)) (lf 131405532717199) (lf 3326217)) (node (node (lf 918828891447050372) (lf 954863182198341686) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 29140480991253) (lf 6567779561946705330196) (lf 29140480991253) (lf 29140480991253)) (lf 794713) (lf 100066497314844)) (node (node (lf 10671546503) (lf 1044951121556996110) (lf 10671546503) (lf 10671546503)) (node (lf 33538661785629) (lf 882798990016872490) (lf 33538661785629) (lf 33538661785629)) (lf 15638241477) (lf 13087014976)) (node (node (lf 8412526040113757855906) (lf 1062965523690389572) (lf 8412526040113757855906) (lf 8412526040113757855906)) (lf 57729259970569) (lf 7449747505) (lf 810742494416699420))) (node (node (node (lf 11208417415) (lf 837761893963087912) (lf 11208417415) (lf 11208417415)) (node (lf 7449485355) (lf 8781388846397831544844) (lf 7449485355) (lf 7449485355)) (lf 6510223433) (lf 3162407)) (node (node (lf 1712271) (lf 927843784262795322) (lf 1712271) (lf 1712271)) (node (lf 1098977826827436180) (lf 7674593222366639472676) (lf 1098977826827436180) (lf 1098977826827436180)) (lf 1810635) (lf 89620801388574)) (node (node (lf 1946378251) (lf 950357388916310052) (lf 1946378251) (lf 1946378251)) (node (lf 105015911309471) (lf 104457765879856) (lf 105015911309471) (lf 105015911309471)) (lf 16577781927) (lf 954846689523630104)) (node (node (lf 22542605918217) (lf 639585917098639368) (lf 22542605918217) (lf 22542605918217)) (lf 8560226109437932765320) (lf 1108019665060905138) (lf 837769590141796380)))) (node (node (node (node (lf 1335429) (lf 109957605818396) (lf 1335429) (lf 1335429)) (node (lf 1400875) (lf 765686706665242632) (lf 1400875) (lf 1400875)) (lf 3984911095072614334476) (lf 64878971519064)) (node (node (lf 10403029131) (lf 900814488306450476) (lf 10403029131) (lf 10403029131)) (node (lf 3288703017) (lf 936825693676208140) (lf 3288703017) (lf 3288703017)) (lf 9003002018649834406084) (lf 3318163)) (node (node (lf 46731190509573) (lf 116007604027400) (lf 46731190509573) (lf 46731190509573)) (node (lf 12282306713) (lf 1044925280483246116) (lf 12282306713) (lf 12282306713)) (lf 942187) (lf 837769597188259894)) (node (node (lf 423372451913842702) (lf 950363986388828202) (lf 423372451913842702) (lf 423372451913842702)) (node (lf 97926681115943859833552900) (lf 1071984262045827120) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (lf 15906726091) (lf 7600896311467144855576))) (node (node (node (lf 4630585349) (lf 6715425577628246376478) (lf 4630585349) (lf 4630585349)) (node (lf 24741897609229) (lf 9002812823478508863496) (lf 24741897609229) (lf 24741897609229)) (lf 8707854109071898132620) (lf 3187075)) (node (node (lf 9887797112474035109892) (lf 954862082686713908) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 133603213631667) (lf 765690005200125966) (lf 133603213631667) (lf 133603213631667)) (lf 1728711) (lf 900827138058944536)) (node (node (lf 1677910035) (lf 950367282910494732) (lf 1677910035) (lf 1677910035)) (node (lf 104466155389082) (lf 1062940778772693030) (lf 104466155389082) (lf 104466155389082)) (lf 1990851) (lf 927848738104918074)) (node (node (lf 1466531) (lf 950363986925699122) (lf 1466531) (lf 1466531)) (node (lf 6912860231) (lf 8560226103384309628990) (lf 6912860231) (lf 6912860231)) (lf 15906480301) (lf 900806791724777500))) (node (node (node (lf 7231862348606289805445) (lf 86867861569566) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 130303739125925) (lf 6272559594774731063308) (lf 130303739125925) (lf 130303739125925)) (lf 1071971074416656526) (lf 3260685)) (node (node (lf 5301854223) (lf 7822338321638029361206) (lf 5301854223) (lf 5301854223)) (node (lf 64325524299813) (lf 765693304540315668) (lf 64325524299813) (lf 64325524299813)) (lf 14564368585) (lf 4295254044)) (node (node (lf 13745439023113) (lf 950352989795991572) (lf 13745439023113) (lf 13745439023113)) (node (lf 11658630518499183001628) (lf 1071950177185005610) (lf 11658630518499183001628) (lf 11658630518499183001628)) (lf 15906676901) (lf 954875284275494988)) (node (node (lf 1368103) (lf 1062977069569114216) (lf 1368103) (lf 1368103)) (lf 128106595147973) (lf 7047094321) (lf 900814488306286620))) (node (node (node (lf 40134926082057) (lf 918826688061112360) (lf 40134926082057) (lf 40134926082057)) (node (lf 4228259855) (lf 7231889365801174908940) (lf 4228259855) (lf 4228259855)) (lf 14027432137) (lf 3260715)) (node (node (lf 1712265) (lf 954873077803057216) (lf 1712265) (lf 1712265)) (node (lf 531458844581576742) (lf 7674611236765148987428) (lf 531458844581576742) (lf 531458844581576742)) (lf 1663131) (lf 774711505823563816)) (node (node (lf 10671579283) (lf 1044951123033391140) (lf 10671579283) (lf 10671579283)) (node (lf 105015844192414) (lf 129749620326448) (lf 105015844192414) (lf 105015844192414)) (lf 860263) (lf 6862945483724127797272)) (node (node (lf 57727112241161) (lf 6125057697579801018376) (lf 57727112241161) (lf 57727112241161)) (lf 1663051) (lf 7852433461) (lf 927841584031383580)))) (node (node (node (node (lf 1335431) (lf 954876376337989660) (lf 1335431) (lf 1335431)) (node (lf 129205167038635) (lf 8560054936911655288840) (lf 129205167038635) (lf 129205167038635)) (lf 112713566560397) (lf 7785480280)) (node (node (lf 11476787339) (lf 94564442964012) (lf 11476787339) (lf 11476787339)) (node (lf 32439284424723) (lf 1098955282677465100) (lf 32439284424723) (lf 32439284424723)) (lf 9003002017000365523092) (lf 3228021)) (node (node (lf 99516071190675) (lf 950373879711924232) (lf 99516071190675) (lf 99516071190675)) (node (lf 12215189656) (lf 8707745998485074772004) (lf 12215189656) (lf 12215189656)) (lf 1892581) (lf 900827140072210486)) (node (node (lf 10671546511) (lf 1062965521945559082) (lf 10671546511) (lf 10671546511)) (node (lf 125908377215173) (lf 1098976173398392882) (lf 125908377215173) (lf 125908377215173)) (lf 15772246187) (lf 918817891968090136))) (node (node (node (lf 2483200005) (lf 7822230222052832739358) (lf 2483200005) (lf 2483200005)) (node (lf 59926403964941) (lf 1062924286098374664) (lf 59926403964941) (lf 59926403964941)) (lf 4058707078566841499718) (lf 3285391)) (node (node (lf 9887797121271134789636) (lf 954862083492184116) (lf 9887797121271134789636) (lf 9887797121271134789636)) (node (lf 8929061901273753084066) (lf 882783596853985294) (lf 8929061901273753084066) (lf 8929061901273753084066)) (lf 1630359) (lf 89620801110044)) (node (node (lf 3691241495) (lf 1098994316951322636) (lf 3691241495) (lf 3691241495)) (node (lf 35738222026797) (lf 93462515286058) (lf 35738222026797) (lf 35738222026797)) (lf 7047258181) (lf 107214866743354)) (node (node (lf 88255274378863047984037892) (lf 116011630624828) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 13490512007) (lf 8781695118660283990078) (lf 13490512007) (lf 13490512007)) (lf 16040943823) (lf 86867861291036))) (node (node (node (lf 2617319431) (lf 6862963506918730334248) (lf 2617319431) (lf 2617319431)) (node (lf 129753983303844) (lf 6125057699778824273932) (lf 129753983303844) (lf 129753983303844)) (lf 44535523156041) (lf 3178773)) (node (node (lf 10671480967) (lf 900822184887844922) (lf 10671480967) (lf 10671480967)) (node (lf 12148170901) (lf 1098959680723877908) (lf 12148170901) (lf 12148170901)) (lf 761931) (lf 109964249595932)) (node (node (lf 48380189507592) (lf 950367283447365652) (lf 48380189507592) (lf 48380189507592)) (node (lf 35738356244511) (lf 7674728333653995716650) (lf 35738356244511) (lf 35738356244511)) (lf 7047274567) (lf 116561319559252)) (node (node (lf 127004935774343) (lf 1099008065611399276) (lf 127004935774343) (lf 127004935774343)) (lf 128107132035269) (lf 60480119504944) (lf 94564442800156))) (node (node (node (lf 13490004103) (lf 6715425585324827770924) (lf 13490004103) (lf 13490004103)) (node (lf 2886000655) (lf 8781415867995595816972) (lf 2886000655) (lf 2886000655)) (lf 1745107) (lf 3309875)) (node (node (lf 3025491222364862709779) (lf 112156629106752) (lf 3025491222364862709779) (lf 3025491222364862709779)) (node (lf 12819292339) (lf 855774093315014692) (lf 12819292339) (lf 12819292339)) (lf 6510321693) (lf 918841537642201128)) (node (node (lf 12550627467) (lf 950357389050527782) (lf 12550627467) (lf 12550627467)) (node (lf 35738289143856) (lf 1044939574134423600) (lf 35738289143856) (lf 35738289143856)) (lf 7047028777) (lf 774702703086764056)) (node (node (lf 57727649128457) (lf 738665109706276872) (lf 57727649128457) (lf 57727649128457)) (lf 13758980235) (lf 16443547861) (lf 900822184887795740))))) (node (node (node (node (node (lf 90119) (lf 109955995140124) (lf 90119) (lf 90119)) (node (lf 15637749927) (lf 8707601867903835865096) (lf 15637749927) (lf 15637749927)) (lf 42336231399437) (lf 974903)) (node (node (lf 11342651529) (lf 819749694476828716) (lf 11342651529) (lf 11342651529)) (node (lf 495422350108704782) (lf 936825693676109836) (lf 495422350108704782) (lf 495422350108704782)) (lf 64327135043605) (lf 3350935)) (node (node (lf 7748434236364146507923) (lf 954875277631717452) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 16577454263) (lf 1071946878650023972) (lf 16577454263) (lf 16577454263)) (lf 1810645) (lf 837768491234181172)) (node (node (lf 414364153013288980) (lf 1044951123167608870) (lf 414364153013288980) (lf 414364153013288980)) (node (lf 1630403) (lf 1062957271447273520) (lf 1630403) (lf 1630403)) (lf 128108541542568) (lf 7822230218754297856024))) (node (node (node (lf 1335443) (lf 756691605259616286) (lf 1335443) (lf 1335443)) (node (lf 1053944578863022218) (lf 936823494652854280) (lf 1053944578863022218) (lf 1053944578863022218)) (lf 130306155323533) (lf 1941725)) (node (node (lf 1155085) (lf 7527109350565335220276) (lf 1155085) (lf 1155085)) (node (lf 92487031319405306755432466) (lf 9003074034455920082956) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (lf 581655) (lf 107212584484888)) (node (node (lf 117110136283269) (lf 1098994316682887176) (lf 117110136283269) (lf 117110136283269)) (node (lf 33539064487979) (lf 8781713118765142343716) (lf 33539064487979) (lf 33539064487979)) (lf 1925351) (lf 954863182198366262)) (node (node (lf 303139) (lf 116011630624816) (lf 303139) (lf 303139)) (node (lf 8412670172896167502018) (lf 1044949469739221052) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 7315497005) (lf 954846690329395224))) (node (node (node (lf 13221568645) (lf 7822239229252087496734) (lf 13221568645) (lf 13221568645)) (node (lf 59927477755949) (lf 8707800026287440527368) (lf 59927477755949) (lf 59927477755949)) (lf 131405666967695) (lf 3211529)) (node (node (lf 13758472325) (lf 900819985864589366) (lf 13758472325) (lf 13758472325)) (node (lf 33538661834789) (lf 1062927584633257998) (lf 33538661834789) (lf 33538661834789)) (lf 729173) (lf 107213926793244)) (node (node (lf 12282175639) (lf 116008006680590) (lf 12282175639) (lf 12282175639)) (node (lf 35738221977645) (lf 1062942977795948586) (lf 35738221977645) (lf 35738221977645)) (lf 6778560549) (lf 116559171977280)) (node (node (lf 99517413499013) (lf 1044951124778221630) (lf 99517413499013) (lf 99517413499013)) (node (lf 1646665) (lf 8781713142954398154832) (lf 1646665) (lf 1646665)) (lf 7449976881) (lf 92363272028188))) (node (node (node (lf 10134610055) (lf 819747495453573160) (lf 10134610055) (lf 10134610055)) (node (lf 3288686631) (lf 7674584201973245181964) (lf 3288686631) (lf 3288686631)) (lf 6510223439) (lf 3227941)) (node (node (lf 14026924173) (lf 7822320309438543102010) (lf 14026924173) (lf 14026924173)) (node (lf 16443154597) (lf 8781587009179482718228) (lf 16443154597) (lf 16443154597)) (lf 614427) (lf 819744752982736926)) (node (node (lf 1253513) (lf 950350791846445092) (lf 1253513) (lf 1253513)) (node (lf 34638576148511) (lf 936846584397054000) (lf 34638576148511) (lf 34638576148511)) (lf 15638257831) (lf 83567178907672)) (node (node (lf 1035927981061849222) (lf 7674476113383164837896) (lf 1035927981061849222) (lf 1035927981061849222)) (lf 128107132035209) (lf 16577896691) (lf 918833285130780700)))) (node (node (node (node (lf 1106053) (lf 6442975260) (lf 1106053) (lf 1106053)) (node (lf 128104447385737) (lf 7010510420318724866056) (lf 128104447385737) (lf 128104447385737)) (lf 3984911095072614334532) (lf 2023607)) (node (node (lf 1006739467) (lf 7527109346167288709164) (lf 1006739467) (lf 1006739467)) (node (lf 401449) (lf 1098955282677366796) (lf 401449) (lf 401449)) (lf 134704738771141) (lf 3260741)) (node (node (lf 29139004497941) (lf 950349690455752712) (lf 29139004497941) (lf 29139004497941)) (node (lf 9076653868811560468630) (lf 855774093315112996) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 778271) (lf 918841538447507508)) (node (node (lf 423355409148067854) (lf 116009885630506) (lf 423355409148067854) (lf 423355409148067854)) (node (lf 55531042086981) (lf 1071971067906097200) (lf 55531042086981) (lf 55531042086981)) (lf 128108407095464) (lf 7822239225953552613400))) (node (node (node (lf 872488965) (lf 7527046288075924013086) (lf 872488965) (lf 872488965)) (node (lf 26941055131661) (lf 1098953083654111240) (lf 26941055131661) (lf 26941055131661)) (lf 8707854109071898132676) (lf 1958079)) (node (node (lf 42333143932933) (lf 900818886352961588) (lf 42333143932933) (lf 42333143932933)) (node (lf 102816485367955) (lf 7231862345302922264590) (lf 102816485367955) (lf 102816485367955)) (lf 1777863) (lf 89620398735384)) (node (node (lf 954862087049461892) (lf 950352989259120652) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 105015911211163) (lf 855775192826642470) (lf 105015911211163) (lf 105015911211163)) (lf 1990891) (lf 102265520652346)) (node (node (lf 1351843) (lf 130856044576816) (lf 1351843) (lf 1351843)) (node (lf 8412670172895966150788) (lf 1071984262045827132) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 15906676941) (lf 819741997224149020))) (node (node (node (lf 11074183301) (lf 918821190502973470) (lf 11074183301) (lf 11074183301)) (node (lf 59926403915789) (lf 6272532573176966791180) (lf 59926403915789) (lf 59926403915789)) (lf 131405532684431) (lf 3178765)) (node (node (lf 1171471) (lf 100062001102902) (lf 1171471) (lf 1171471)) (node (lf 64324987412517) (lf 738671706776043540) (lf 64324987412517) (lf 64324987412517)) (lf 6510288921) (lf 107214597963804)) (node (node (lf 12282224791) (lf 1098994317085540366) (lf 12282224791) (lf 12282224791)) (node (lf 95507501207548606221221916) (lf 936842186350624810) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (lf 15638241445) (lf 918844288233209928)) (node (node (lf 8412490009117514285188) (lf 1071972722945146948) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 57729796874249) (lf 7315726417) (lf 819749693805658140))) (node (node (node (lf 13356032135) (lf 7527109343968265453608) (lf 13356032135) (lf 13356032135)) (node (lf 4228259879) (lf 765688905688498188) (lf 4228259879) (lf 4228259879)) (lf 114912858317001) (lf 3309863)) (node (node (lf 1155209) (lf 954865382027067450) (lf 1155209) (lf 1155209)) (node (lf 1499191) (lf 8560036937906308562980) (lf 1499191) (lf 1499191)) (lf 1810587) (lf 107212987432990)) (node (node (lf 3959660571) (lf 116009483075620) (lf 3959660571) (lf 3959660571)) (node (lf 12819325111) (lf 107756703416368) (lf 12819325111) (lf 12819325111)) (lf 15503777959) (lf 83569326391320)) (node (node (lf 57727112241189) (lf 7674485120582419595272) (lf 57727112241189) (lf 57727112241189)) (lf 8560262138234951729288) (lf 2007157) (lf 100059853537308)))) (node (node (node (node (lf 1597573) (lf 927853678659469340) (lf 1597573) (lf 1597573)) (node (lf 3959791659) (lf 765686707470549000) (lf 3959791659) (lf 3959791659)) (lf 3984911095072614285324) (lf 7919796328)) (node (node (lf 11476770955) (lf 918828887084367916) (lf 11476770955) (lf 11476770955)) (node (lf 4362477613) (lf 1044912086343712780) (lf 4362477613) (lf 4362477613)) (lf 8117540287063797563540) (lf 3195235)) (node (node (lf 46732801187861) (lf 950363984107126792) (lf 46732801187861) (lf 46732801187861)) (node (lf 12148088985) (lf 1062939679261163556) (lf 12148088985) (lf 12148088985)) (lf 876611) (lf 878304194132918326)) (node (node (lf 10671579287) (lf 950367284923760682) (lf 10671579287) (lf 10671579287)) (node (lf 117111747322053) (lf 1099005860212703280) (lf 117111747322053) (lf 117111747322053)) (lf 15906726059) (lf 7822257240352062128152))) (node (node (node (lf 1409392645) (lf 6862999530218191224862) (lf 1409392645) (lf 1409392645)) (node (lf 59926403964965) (lf 882780298319200264) (lf 59926403964965) (lf 59926403964965)) (lf 8707854107422429315212) (lf 3227907)) (node (node (lf 9887797121270128132100) (lf 98962489475124) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 133602945163411) (lf 765690006005432334) (lf 133602945163411) (lf 133602945163411)) (lf 2023635) (lf 918841536568459288)) (node (node (lf 2080579607) (lf 1044951121422778380) (lf 2080579607) (lf 2080579607)) (node (lf 102816283967642) (lf 1062940778772791334) (lf 102816283967642) (lf 102816283967642)) (lf 1990819) (lf 954865381221548067)) (node (node (lf 1351717) (lf 1044951123972915250) (lf 1351717) (lf 1351717)) (node (lf 5302181895) (lf 8707800055974254477374) (lf 5302181895) (lf 5302181895)) (lf 1067481769849749676) (lf 918821190502694940))) (node (node (node (lf 1105927) (lf 7822338308443889827870) (lf 1105927) (lf 1105927)) (node (lf 130303739125901) (lf 666609713886167052) (lf 130303739125901) (lf 130303739125901)) (lf 1071971074416623758) (lf 3293453)) (node (node (lf 9961593097067773902854) (lf 918834385984782390) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 64325524299797) (lf 81367887380500) (lf 64325524299797) (lf 64325524299797)) (lf 14564368537) (lf 10939269148)) (node (node (lf 13745371906056) (lf 116008409235476) (lf 13745371906056) (lf 13745371906056)) (node (lf 1564735) (lf 1098971775351881770) (lf 1564735) (lf 1564735)) (lf 16443547845) (lf 112163273048140)) (node (node (lf 3691307015) (lf 1071984268823871592) (lf 3691307015) (lf 3691307015)) (lf 110514274869385) (lf 60480388137040) (lf 918828887084204060))) (node (node (node (lf 9740205152082650513412) (lf 954855485616947240) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 7449600049) (lf 7674611223571009454092) (lf 7449600049) (lf 7449600049)) (lf 114912791199944) (lf 3162419)) (node (node (lf 114358739894408) (lf 109957605818432) (lf 114358739894408) (lf 114358739894408)) (node (lf 531458844581576726) (lf 8560054952304818077732) (lf 531458844581576726) (lf 531458844581576726)) (lf 120960373571738) (lf 878304193193394216)) (node (node (lf 10671579275) (lf 1062965521542905892) (lf 10671579275) (lf 10671579275)) (node (lf 35738356260913) (lf 130849266171952) (lf 35738356260913) (lf 35738356260913)) (lf 860261) (lf 756688304577249304)) (node (node (lf 26940786647049) (lf 6272631650169745866760) (lf 26940786647049) (lf 26940786647049)) (lf 5302231115) (lf 13724904574675183108148) (lf 954863182198259740)))) (node (node (node (node (lf 1597575) (lf 113256140750876) (lf 1597575) (lf 1597575)) (node (lf 837764100167843978) (lf 801715503818473480) (lf 837764100167843978) (lf 837764100167843978)) (lf 130305886871693) (lf 8255332411)) (node (node (lf 13624270987) (lf 819754092523339828) (lf 13624270987) (lf 13624270987)) (node (lf 63225878470707) (lf 8707745985290935238668) (lf 63225878470707) (lf 63225878470707)) (lf 729159) (lf 3309941)) (node (node (lf 117108257235091) (lf 936823495659749384) (lf 117108257235091) (lf 117108257235091)) (node (lf 12080971928) (lf 8781532974780047196196) (lf 12080971928) (lf 12080971928)) (lf 1925349) (lf 918841538581725238)) (node (node (lf 12819095695) (lf 1071972721200316458) (lf 12819095695) (lf 12819095695)) (node (lf 117111478853765) (lf 1062953972912341052) (lf 117111478853765) (lf 117111478853765)) (lf 1071986469458493610) (lf 927825091357048856))) (node (node (node (lf 4630683653) (lf 810734800788160542) (lf 4630683653) (lf 4630683653)) (node (lf 33538393350181) (lf 1098953083654209544) (lf 33538393350181) (lf 33538393350181)) (lf 3468348217263261270030) (lf 3293443)) (node (node (lf 11610988683) (lf 837769590544482358) (lf 11610988683) (lf 11610988683)) (node (lf 8929043885775664726162) (lf 936826793187737614) (lf 8929043885775664726162) (lf 8929043885775664726162)) (lf 2023575) (lf 107212987154460)) (node (node (lf 3691175943) (lf 950340894765252622) (lf 3691175943) (lf 3691175943)) (node (lf 35738222026781) (lf 855777391849898026) (lf 35738222026781) (lf 35738222026781)) (lf 7047258149) (lf 109964249595968)) (node (node (lf 88255274414894044026257412) (lf 127557509644348) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 15503843527) (lf 8781713133058793504830) (lf 15503843527) (lf 15503843527)) (lf 16040911055) (lf 774711497837576220))) (node (node (node (lf 9597689991) (lf 774711499179786280) (lf 9597689991) (lf 9597689991)) (node (lf 1062944631225090188) (lf 6272631652368769122316) (lf 1062944631225090188) (lf 1062944631225090188)) (lf 53331750412365) (lf 3227925)) (node (node (lf 13892706439) (lf 918836583665762362) (lf 13892706439) (lf 13892706439)) (node (lf 16443154611) (lf 801722101559345172) (lf 16443154611) (lf 16443154611)) (lf 1007709) (lf 112163272884252)) (node (node (lf 1253527) (lf 1044951121959649300) (lf 1253527) (lf 1253527)) (node (lf 4362592311) (lf 8560172049193664806954) (lf 4362592311) (lf 4362592311)) (lf 7047274535) (lf 711652306021744664)) (node (node (lf 819747502366670982) (lf 6272523563778688778248) (lf 819747502366670982) (lf 819747502366670982)) (lf 114912455598217) (lf 59380607877168) (lf 819754091852234780))) (node (node (node (lf 110511187370119) (lf 6862999537914772619308) (lf 110511187370119) (lf 110511187370119)) (node (lf 7449436199) (lf 9002776796880513089548) (lf 7449436199) (lf 7449436199)) (lf 1728707) (lf 3178813)) (node (node (lf 10134659219) (lf 954876376337989696) (lf 10134659219) (lf 10134659219)) (node (lf 12282388647) (lf 882795691481890852) (lf 12282388647) (lf 12282388647)) (lf 6241820749) (lf 94562295316515)) (node (node (lf 837756402512576650) (lf 116009617293350) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 4362584112) (lf 1062953972912341040) (lf 4362584112) (lf 4362584112)) (lf 7047028777) (lf 7822194189957278826520)) (node (node (lf 11342766245) (lf 7010501413119470108680) (lf 11342766245) (lf 11342766245)) (lf 13893197963) (lf 16443547829) (lf 918836583665713180))))) (node (node (node (node (node (lf 155659) (lf 112155286831132) (lf 155659) (lf 155659)) (node (lf 128104447402121) (lf 8781388844198808289288) (lf 128104447402121) (lf 128104447402121)) (lf 44535388872717) (lf 2023667)) (node (node (lf 13490135177) (lf 7822239236948668891180) (lf 13490135177) (lf 13490135177)) (node (lf 4362477613) (lf 1044912086343614476) (lf 4362477613) (lf 4362477613)) (lf 4280059004650550607940) (lf 3178821)) (node (node (lf 1220629) (lf 954876377143345230) (lf 1220629) (lf 1220629)) (node (lf 12282290327) (lf 1098968476816900132) (lf 12282290327) (lf 12282290327)) (lf 1810637) (lf 878304193998700596)) (node (node (lf 414364153013288972) (lf 1062965521677123622) (lf 414364153013288972) (lf 414364153013288972)) (node (lf 1663171) (lf 1098986069003108400) (lf 1663171) (lf 1663171)) (lf 1049465172316979368) (lf 6863008534118911098904))) (node (node (node (lf 1597587) (lf 6641602572536254922782) (lf 1597587) (lf 1597587)) (node (lf 1417261) (lf 1044909887320358920) (lf 1417261) (lf 1417261)) (lf 130306960629957) (lf 16376496348)) (node (node (lf 24740957888523) (lf 7600896326860307644468) (lf 24740957888523) (lf 24740957888523)) (node (lf 102816619602099) (lf 6125057700878335901710) (lf 102816619602099) (lf 102816619602099)) (lf 974871) (lf 878301993096364056)) (node (node (lf 810731505810817156) (lf 950340894631034892) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 34638576115755) (lf 9003074047650059616292) (lf 34638576115755) (lf 34638576115755)) (lf 1990887) (lf 954870335600754742)) (node (node (lf 319523) (lf 116012436029488) (lf 319523) (lf 319523)) (node (lf 7822338331541218279556) (lf 1062963868517138492) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 15906726093) (lf 756691601501437980))) (node (node (node (lf 10000375941) (lf 819742000042917918) (lf 10000375941) (lf 10000375941)) (node (lf 59926672416781) (lf 8781587002582412951560) (lf 59926672416781) (lf 59926672416781)) (lf 131405532717255) (lf 3227913)) (node (node (lf 13758734477) (lf 918834384642506806) (lf 13758734477) (lf 13758734477)) (node (lf 33538661834773) (lf 8560145012202737745934) (lf 33538661834773) (lf 33538661834773)) (lf 5973385241) (lf 98966985670684)) (node (node (lf 10671546515) (lf 950363984509779982) (lf 10671546515) (lf 10671546515)) (node (lf 35738221977629) (lf 1098971775351783466) (lf 35738221977629) (lf 35738221977629)) (lf 15906709733) (lf 116561319460928)) (node (node (lf 125906229502117) (lf 1071972722542493758) (lf 125906229502117) (lf 125906229502117)) (node (lf 57729796874309) (lf 8781713156148537688168) (lf 57729796874309) (lf 57729796874309)) (lf 7449944145) (lf 918826688060915740))) (node (node (node (lf 11208351879) (lf 7379517376979811090472) (lf 11208351879) (lf 11208351879)) (node (lf 4228259883) (lf 8560027917512914272268) (lf 4228259883) (lf 4228259883)) (lf 5436448841) (lf 3260709)) (node (node (lf 1171593) (lf 7822338323837052616762) (lf 1171593) (lf 1171593)) (node (lf 16443154581) (lf 747687701318516772) (lf 16443154581) (lf 16443154581)) (lf 4501428942933141831706) (lf 878301993499017246)) (node (node (lf 1777817) (lf 950352990869733412) (lf 1777817) (lf 1777817)) (node (lf 4228341791) (lf 1044932977064558640) (lf 4228341791) (lf 4228341791)) (lf 16040911047) (lf 918817891967795224)) (node (node (lf 1384489) (lf 8707493781512778776584) (lf 1384489) (lf 1384489)) (lf 8560262142083443769540) (lf 16443662515) (lf 954862082686615580)))) (node (node (node (node (lf 1138821) (lf 918844280247222300) (lf 1138821) (lf 1138821)) (node (lf 15637749897) (lf 7674593206973476683784) (lf 15637749897) (lf 15637749897)) (lf 3394561239868911419404) (lf 16577781943)) (node (node (lf 2885787659) (lf 7822257251347178405932) (lf 2885787659) (lf 2885787659)) (node (lf 532529) (lf 855760899175579660) (lf 532529) (lf 532529)) (lf 134704738771093) (lf 3293509)) (node (node (lf 46731190542357) (lf 950350789967396872) (lf 46731190542357) (lf 46731190542357)) (node (lf 12282405033) (lf 882795691481989156) (lf 12282405033) (lf 12282405033)) (lf 876645) (lf 927848737702264884)) (node (node (lf 423372451913875478) (lf 950357389318963242) (lf 423372451913875478) (lf 423372451913875478)) (node (lf 97926681079912863791333380) (lf 1098992666072973360) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 7449960491) (lf 819738701508034584))) (node (node (node (lf 1409359877) (lf 7822194193255813709854) (lf 1409359877) (lf 1409359877)) (node (lf 59926672416811) (lf 801715504489578504) (lf 59926672416811) (lf 59926672416811)) (lf 8117504253868195217548) (lf 16510730430)) (node (node (lf 42334217805837) (lf 918833285130879028) (lf 42334217805837) (lf 42334217805837)) (node (lf 133603213615283) (lf 8781388847497343172622) (lf 133603213615283) (lf 133603213615283)) (lf 2023641) (lf 83567380529176)) (node (node (lf 954862087250813060) (lf 116007872364556) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 104466155454634) (lf 936839987327270950) (lf 104466155454634) (lf 104466155454634)) (lf 1925315) (lf 107214866481210)) (node (node (lf 1368227) (lf 134154579509296) (lf 1368227) (lf 1368227)) (node (lf 1630279) (lf 1071986461069115452) (lf 1630279) (lf 1630279)) (lf 15906676909) (lf 837756396002066460))) (node (node (node (lf 13221666949) (lf 927828389891932190) (lf 13221666949) (lf 13221666949)) (node (lf 59927477723149) (lf 639588116121894924) (lf 59927477723149) (lf 59927477723149)) (lf 1071971074416656582) (lf 3195149)) (node (node (lf 5301723147) (lf 7822320307239519846454) (lf 5301723147) (lf 5301723147)) (node (lf 64324987412501) (lf 9002749779680795328532) (lf 64324987412501) (lf 64324987412501)) (lf 729161) (lf 102265520603164)) (node (node (lf 12282159239) (lf 950349691261059092) (lf 12282159239) (lf 12282159239)) (node (lf 11658630518499585720364) (lf 1044928579018129450) (lf 11658630518499585720364) (lf 11658630518499585720364)) (lf 16443613413) (lf 954873085252239432)) (node (node (lf 8412526037914533249156) (lf 1062965524495695952) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 3837319128084159971396) (lf 7315726385) (lf 837764092583575580))) (node (node (node (lf 7305658333200028598407) (lf 7822257249148155150376) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 3288653839) (lf 765688906493804556) (lf 3288653839) (lf 3288653839)) (lf 14027448525) (lf 3162411)) (node (node (lf 14026907785) (lf 918844280247222336) (lf 14026907785) (lf 14026907785)) (node (lf 34638307680295) (lf 765702099828031524) (lf 34638307680295) (lf 34638307680295)) (lf 1728715) (lf 900827138461597726)) (node (node (lf 3959676955) (lf 950363985986175012) (lf 3959676955) (lf 3959676955)) (node (lf 12819325087) (lf 114354578489392) (lf 12819325087) (lf 12819325087)) (lf 9076870068535266164902) (lf 6346391613663047041048)) (node (node (lf 26940786663433) (lf 666607514862911496) (lf 26940786663433) (lf 26940786663433)) (lf 8560262142083443769480) (lf 7852679253) (lf 900819985864507420)))) (node (node (node (node (lf 1138823) (lf 954875276826345500) (lf 1138823) (lf 1138823)) (node (lf 90068884532266470469812234) (lf 7231889363602151653384) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (lf 130306155323595) (lf 7919796312)) (node (node (lf 13624254603) (lf 927836086473326636) (lf 13624254603) (lf 13624254603)) (node (lf 4362477609) (lf 1062926485121630220) (lf 4362477609) (lf 4362477609)) (lf 9003002018649834406036) (lf 3309923)) (node (node (lf 83417800140907063963435012) (lf 950367282642059272) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 12215287976) (lf 1098968476816998436) (lf 12215287976) (lf 12215287976)) (lf 942147) (lf 100066497396790)) (node (node (lf 10671579279) (lf 950373881993625642) (lf 10671579279) (lf 10671579279)) (node (lf 125907840344261) (lf 1071986461069115440) (lf 125907840344261) (lf 125907840344261)) (lf 16040943819) (lf 837753100017549336))) (node (node (node (lf 2483134469) (lf 810734798640676894) (lf 2483134469) (lf 2483134469)) (node (lf 33538124898317) (lf 936823494652952584) (lf 33538124898317) (lf 33538124898317)) (lf 8707854109071898083468) (lf 3252619)) (node (node (lf 9887797121271134789642) (lf 7822338320538517733428) (lf 9887797121271134789642) (lf 9887797121271134789642)) (node (lf 133603213598867) (lf 8560054940210190172174) (lf 133603213598867) (lf 133603213598867)) (lf 1728663) (lf 927848735823216664)) (node (node (lf 1677910023) (lf 1062965519932293132) (lf 1677910023) (lf 1677910023)) (node (lf 855786745484361882) (lf 8560226090190170095654) (lf 855786745484361882) (lf 855786745484361882)) (lf 8929278100447367282850) (lf 954865381221621818)) (node (node (lf 29140078370853) (lf 1071972721737187378) (lf 29140078370853) (lf 29140078370853)) (node (lf 13893181639) (lf 8781587032269226901566) (lf 13893181639) (lf 13893181639)) (lf 1957999) (lf 927828389891653660))) (node (node (node (lf 1006706695) (lf 6641602578033813061672) (lf 1006706695) (lf 1006706695)) (node (lf 130303739076749) (lf 666609714691473420) (lf 130303739076749) (lf 130303739076749)) (lf 1071970524325265550) (lf 3326221)) (node (node (lf 10671480971) (lf 927841585239539766) (lf 10671480971) (lf 10671480971)) (node (lf 64324987297813) (lf 936830091722620948) (lf 64324987297813) (lf 64324987297813)) (lf 14564270233) (lf 4496818204)) (node (node (lf 48380189523988) (lf 116008409333780) (lf 48380189523988) (lf 48380189523988)) (node (lf 35738356244535) (lf 8560145027595900534826) (lf 35738356244535) (lf 35738356244535)) (lf 16443547813) (lf 954876383787122766)) (node (node (lf 88859811120682653817520134) (lf 1099005866588143720) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (lf 128107132035271) (lf 60480388137008) (lf 927836086473162780))) (node (node (node (lf 79791760605869319544422404) (lf 92365419708456) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 7449485327) (lf 8560054939110678544396) (lf 7449485327) (lf 7449485327)) (lf 696403) (lf 3227955)) (node (node (lf 1812111379) (lf 927853678659469376) (lf 1812111379) (lf 1812111379)) (node (lf 531454995955236886) (lf 8707628904894762926116) (lf 531454995955236886) (lf 531454995955236886)) (lf 6510321749) (lf 92369916002344)) (node (node (lf 12550660251) (lf 1071972720797663268) (lf 12550660251) (lf 12550660251)) (node (lf 35738289143856) (lf 134148203708464) (lf 35738289143856) (lf 35738289143856)) (lf 860233) (lf 6641602569237720039448)) (node (node (lf 57727649128485) (lf 738665108900970504) (lf 57727649128485) (lf 57727649128485)) (lf 13893214411) (lf 16443662549) (lf 100062001020956)))) (node (node (node (node (lf 1204363) (lf 6641584558137745408030) (lf 1204363) (lf 1204363)) (node (lf 1053944578930204834) (lf 74770817613832) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 130306155323589) (lf 8255266875)) (node (node (lf 11476885643) (lf 7822239241346715402292) (lf 11476885643) (lf 11476885643)) (node (lf 92484965266054652776169490) (lf 8707800028486463782924) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (lf 974937) (lf 3252619)) (node (node (lf 117110136283283) (lf 1044951121154342920) (lf 117110136283283) (lf 117110136283283)) (node (lf 1531963) (lf 8560226089090658467876) (lf 1531963) (lf 1531963)) (lf 1990885) (lf 927848737836482614)) (node (node (lf 855771350710796430) (lf 1098994318964588586) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 125907571875973) (lf 936856480001851452) (lf 125907571875973) (lf 125907571875973)) (lf 1941613) (lf 954846689523925016))) (node (node (node (lf 4630814725) (lf 6863008537417445982238) (lf 4630814725) (lf 4630814725)) (node (lf 26941055082509) (lf 7674701293364533772296) (lf 26941055082509) (lf 26941055082509)) (lf 4058707078566841499662) (lf 3318163)) (node (node (lf 13758472331) (lf 7527109351664846848054) (lf 13758472331) (lf 13758472331)) (node (lf 8929061900174174208146) (lf 1044913185855242254) (lf 8929061900174174208146) (lf 8929061900174174208146)) (lf 1108004269683425430) (lf 92369915805724)) (node (node (lf 10268893331) (lf 950349690858405902) (lf 10268893331) (lf 10268893331)) (node (lf 33539064504365) (lf 882798990016774186) (lf 33539064504365) (lf 33539064504365)) (lf 7315693605) (lf 112163272884288)) (node (node (lf 99517413531813) (lf 129756532932668) (lf 99517413531813) (lf 99517413531813)) (node (lf 13893165191) (lf 8781587035567761784900) (lf 13893165191) (lf 13893165191)) (lf 131407344877774) (lf 810740295393411100))) (node (node (node (lf 10134560903) (lf 6862999535715749363752) (lf 10134560903) (lf 10134560903)) (node (lf 129753983303820) (lf 738667307924226060) (lf 129753983303820) (lf 129753983303820)) (lf 5436465229) (lf 3277077)) (node (node (lf 13892837519) (lf 927843783054721082) (lf 13892837519) (lf 13892837519)) (node (lf 99517816152213) (lf 9002812830075578630164) (lf 99517816152213) (lf 99517816152213)) (lf 761883) (lf 113262784528412)) (node (node (lf 10268876937) (lf 1062965520469164052) (lf 10268876937) (lf 10268876937)) (node (lf 35738356211743) (lf 8560226092389193351210) (lf 35738356211743) (lf 35738356211743)) (lf 16040927463) (lf 756688302966538264)) (node (node (lf 1035927981128999074) (lf 630578717843881992) (lf 1035927981128999074) (lf 1035927981128999074)) (lf 128107668906181) (lf 1990771) (lf 837768490630152220))) (node (node (node (lf 110512261111943) (lf 810742495222071340) (lf 110512261111943) (lf 110512261111943)) (node (lf 4228210703) (lf 76969840869388) (lf 4228210703) (lf 4228210703)) (lf 1990867) (lf 3244349)) (node (node (lf 10403094675) (lf 113256140750912) (lf 10403094675) (lf 10403094675)) (node (lf 16577388723) (lf 936838887815643172) (lf 16577388723) (lf 16577388723)) (lf 6241820701) (lf 94562496806956)) (node (node (lf 33537050976269) (lf 950363986120392742) (lf 33537050976269) (lf 33537050976269)) (node (lf 4362567728) (lf 1071961172301299760) (lf 4362567728) (lf 4362567728)) (lf 128108608430249) (lf 6715425574329711493144)) (node (node (lf 92919941079177) (lf 7231862342004387381256) (lf 92919941079177) (lf 92919941079177)) (lf 15772246155) (lf 16443416757) (lf 927843783054671900))))) (node (node (node (node (node (lf 286731) (lf 113254932676636) (lf 286731) (lf 286731)) (node (lf 11342749833) (lf 9002749773083725561864) (lf 11342749833) (lf 11342749833)) (lf 51132458639373) (lf 16577880247)) (node (node (lf 13490266249) (lf 819749696624312364) (lf 13490266249) (lf 13490266249)) (node (lf 401453) (lf 1062926485121531916) (lf 401453) (lf 401453)) (lf 3394597273064513765396) (lf 3195205)) (node (node (lf 46730922074131) (lf 950337595827666952) (lf 46730922074131) (lf 46730922074131)) (node (lf 16577388711) (lf 801730897652367396) (lf 16577388711) (lf 16577388711)) (lf 794719) (lf 98966985769012)) (node (node (lf 414364153013239820) (lf 1071972720931880998) (lf 414364153013239820) (lf 414364153013239820)) (node (lf 1613893) (lf 1044949469739221040) (lf 1613893) (lf 1613893)) (lf 1049465172316979368) (lf 819738699360550936))) (node (node (node (lf 7158066364012550996100) (lf 6715389548831227346974) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 26941055131685) (lf 1062924286098276360) (lf 26941055131685) (lf 26941055131685)) (lf 130305886822541) (lf 2023663)) (node (node (lf 42333143932939) (lf 7822257255745224917044) (lf 42333143932939) (lf 42333143932939)) (node (lf 100617462112403) (lf 738668407435853838) (lf 100617462112403) (lf 100617462112403)) (lf 4353854988144442130454) (lf 878304192119652376)) (node (node (lf 954846693886673028) (lf 950349690724188172) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 105015911276715) (lf 765703200144965670) (lf 105015911276715) (lf 105015911276715)) (lf 1892547) (lf 100066497658934)) (node (node (lf 352291) (lf 127557509644336) (lf 352291) (lf 352291)) (node (lf 8412634141899923931268) (lf 1071971067906097212) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 15906726061) (lf 774706000279355420))) (node (node (node (lf 11074117765) (lf 837756396404949022) (lf 11074117765) (lf 11074117765)) (node (lf 33538124849165) (lf 9002947931467330224136) (lf 33538124849165) (lf 33538124849165)) (lf 113813078204559) (lf 3293449)) (node (node (lf 112711552835717) (lf 927841584031465526) (lf 112711552835717) (lf 112711552835717)) (node (lf 64325524299827) (lf 738671705970737172) (lf 64325524299827) (lf 64325524299827)) (lf 6510288969) (lf 107214463729692)) (node (node (lf 12282159251) (lf 950367283044712462) (lf 12282159251) (lf 12282159251)) (node (lf 35738221912093) (lf 855777391849996330) (lf 35738221912093) (lf 35738221912093)) (lf 16443580645) (lf 10939531328)) (node (node (lf 6641602578041397330052) (lf 1044951125180874820) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 44535120437257) (lf 7449944113) (lf 954855485616750620))) (node (node (node (lf 13355835527) (lf 7822239234749645635624) (lf 13355835527) (lf 13355835527)) (node (lf 3288686607) (lf 8707601870102859120652) (lf 3288686607) (lf 3288686607)) (lf 6510223437) (lf 3309861)) (node (node (lf 14026924169) (lf 918836585008037946) (lf 14026924169) (lf 14026924169)) (node (lf 134702322458773) (lf 7010510435711887654948) (lf 134702322458773) (lf 134702322458773)) (lf 1810643) (lf 878304192522305566)) (node (node (lf 2080612379) (lf 116009482977316) (lf 2080612379) (lf 2080612379)) (node (lf 4228309023) (lf 1062947375842476080) (lf 4228309023) (lf 4228309023)) (lf 16040911015) (lf 927825091356753944)) (node (node (lf 26940786663461) (lf 6051171642093026263048) (lf 26940786663461) (lf 26940786663461)) (lf 7969930299079227113608) (lf 16577880243) (lf 98962489376796)))) (node (node (node (node (lf 1204357) (lf 927851479636181020) (lf 1204357) (lf 1204357)) (node (lf 1044928033423917192) (lf 8560036922513145774088) (lf 1044928033423917192) (lf 1044928033423917192)) (lf 3984857050227617071116) (lf 7986913385)) (node (node (lf 9597722763) (lf 837764095133827116) (lf 9597722763) (lf 9597722763)) (node (lf 35737416605737) (lf 882782497342455820) (lf 35737416605737) (lf 35737416605737)) (lf 134704470204565) (lf 3342661)) (node (node (lf 46732801155093) (lf 950352988990685192) (lf 46732801155093) (lf 46732801155093)) (node (lf 12282405017) (lf 936838887815741476) (lf 12282405017) (lf 12282405017)) (lf 942181) (lf 107214464090164)) (node (node (lf 423372451913875470) (lf 116009885728810) (lf 423372451913875470) (lf 423372451913875470)) (node (lf 97926681115941660810297348) (lf 1062977062656868400) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 16040960235) (lf 837753097870065688))) (node (node (node (lf 2483101701) (lf 774706003769131038) (lf 2483101701) (lf 2483101701)) (node (lf 33538124898341) (lf 7674647250169005228040) (lf 33538124898341) (lf 33538124898341)) (lf 8707800064226900869260) (lf 3162371)) (node (node (lf 9887652997285959254020) (lf 927840484519837748) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 102816619585683) (lf 747675607495917582) (lf 102816619585683) (lf 102816619585683)) (lf 1777815) (lf 107212584779800)) (node (node (lf 1237015) (lf 116007872462860) (lf 1237015) (lf 1237015)) (node (lf 104466155454618) (lf 1044926379994775590) (lf 104466155454618) (lf 104466155454618)) (lf 1925283) (lf 900827140340645946)) (node (node (lf 1400995) (lf 116010422599730) (lf 1400995) (lf 1400995)) (node (lf 5302198343) (lf 1099008059235991612) (lf 5302198343) (lf 5302198343)) (lf 130307497500845) (lf 86865713807388))) (node (node (node (lf 13221798021) (lf 954849988058808350) (lf 13221798021) (lf 13221798021)) (node (lf 95119232770189) (lf 639588116927201292) (lf 95119232770189) (lf 95119232770189)) (lf 936862535504150670) (lf 3244301)) (node (node (lf 5301723143) (lf 900819987475267638) (lf 5301723143) (lf 5301723143)) (node (lf 33538661720085) (lf 765693303735009300) (lf 33538661720085) (lf 33538661720085)) (lf 729113) (lf 107214866432028)) (node (node (lf 1253401) (lf 950350790772703252) (lf 1253401) (lf 1253401)) (node (lf 11658617006051033448476) (lf 1062942977796046890) (lf 11658617006051033448476) (lf 11658617006051033448476)) (lf 15906676933) (lf 109964249792584)) (node (node (lf 8412526040113556504708) (lf 1071972723750453328) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 114912455614661) (lf 7315529777) (lf 94562295316508))) (node (node (node (lf 1122313) (lf 837761896110571560) (lf 1122313) (lf 1122313)) (node (lf 7449485351) (lf 7010528436916257636364) (lf 7449485351) (lf 7449485351)) (lf 14027448521) (lf 3244331)) (node (node (lf 1712269) (lf 927851479636181056) (lf 1712269) (lf 1712269)) (node (lf 279253416822489110) (lf 765702100633337892) (lf 279253416822489110) (lf 279253416822489110)) (lf 1728667) (lf 927848736225869854)) (node (node (lf 3959644179) (lf 950373881590972452) (lf 3959644179) (lf 3959644179)) (node (lf 12819292319) (lf 127550328635440) (lf 12819292319) (lf 12819292319)) (lf 1908841) (lf 711652308303462424)) (node (node (lf 57727649128487) (lf 7674512142180183867400) (lf 57727649128487) (lf 57727649128487)) (lf 8560262142083443753096) (lf 7852564565) (lf 918834384642424860)))) (node (node (node (node (lf 1204359) (lf 112156629106716) (lf 1204359) (lf 1204359)) (node (lf 102815948431499) (lf 7674611221371986198536) (lf 102815948431499) (lf 102815948431499)) (lf 130305886871749) (lf 7919698008)) (node (node (lf 10403045515) (lf 954857684640202796) (lf 10403045515) (lf 10403045515)) (node (lf 1466419) (lf 1071933684510588940) (lf 1466419) (lf 1466419)) (lf 9002984002601856041108) (lf 3285391)) (node (node (lf 83418980840616371454885892) (lf 936823494854443016) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 12215287960) (lf 7231979450987862016036) (lf 12215287960) (lf 12215287960)) (lf 106994141370981130044981282) (lf 107214598045750)) (node (node (lf 12819095707) (lf 1044951123436044330) (lf 12819095707) (lf 12819095707)) (node (lf 112713432342661) (lf 1099008059235991600) (lf 112713432342661) (lf 112713432342661)) (lf 16040943787) (lf 900803493190172696))) (node (node (node (lf 4630618117) (lf 7527082316872943042590) (lf 4630618117) (lf 4630618117)) (node (lf 59927477723179) (lf 1044909887320457224) (lf 59927477723179) (lf 59927477723179)) (lf 1695823) (lf 3260675)) (node (node (lf 81000834017453136196747268) (lf 7822347327737772490804) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 6863008549520194945170) (lf 78069352497166) (lf 6863008549520194945170) (lf 6863008549520194945170)) (lf 2023623) (lf 107212585041944)) (node (node (lf 3691192343) (lf 1071972719187050508) (lf 3691192343) (lf 3691192343)) (node (lf 35738222026805) (lf 8781587019075087368230) (lf 35738222026805) (lf 35738222026805)) (lf 7852597349) (lf 954870335869190202)) (node (node (lf 88253503491431971867082756) (lf 116011227922492) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 15503794375) (lf 8707908142365311565886) (lf 15503794375) (lf 15503794375)) (lf 909391) (lf 954849988058529820))) (node (node (node (lf 1543577607) (lf 6715389554328785485864) (lf 1543577607) (lf 1543577607)) (node (lf 95119165653132) (lf 8707529812508821061644) (lf 95119165653132) (lf 95119165653132)) (lf 1712209) (lf 3162383)) (node (node (lf 13892706443) (lf 954863183003811894) (lf 13892706443) (lf 13892706443)) (node (lf 12148170917) (lf 1062930883168043028) (lf 12148170917) (lf 12148170917)) (lf 119311240331416) (lf 13086752796)) (node (node (lf 48380189523976) (lf 950363984912433172) (lf 48380189523976) (lf 48380189523976)) (node (lf 4362592315) (lf 8707718980185845383210) (lf 4362592315) (lf 4362592315)) (lf 15369543845) (lf 113262784675918)) (node (node (lf 100616656707719) (lf 1071986467847127148) (lf 100616656707719) (lf 100616656707719)) (lf 119311039013061) (lf 60480387940400) (lf 954857684640038940))) (node (node (node (lf 11342520455) (lf 7822338313941447966760) (lf 11342520455) (lf 11342520455)) (node (lf 4228210727) (lf 8707628891700623392780) (lf 4228210727) (lf 4228210727)) (lf 679955) (lf 3277107)) (node (node (lf 3422724115) (lf 954875276826345536) (lf 3422724115) (lf 3422724115)) (node (lf 531458844581478422) (lf 90163980402724) (lf 531458844581478422) (lf 531458844581478422)) (lf 6510321741) (lf 107213658521640)) (node (node (lf 12550627475) (lf 950352991003951142) (lf 12550627475) (lf 12550627475)) (node (lf 4362584124) (lf 936853181466918960) (lf 4362584124) (lf 4362584124)) (lf 860201) (lf 6715389545532692463640)) (node (node (lf 57727112224777) (lf 6567779555349635563528) (lf 57727112224777) (lf 57727112224777)) (lf 15772262603) (lf 16443662517) (lf 102258876825628)))) (node (node (node (node (lf 1335435) (lf 6715371534432717832222) (lf 1335435) (lf 1335435)) (node (lf 1053936882281627786) (lf 855758700152225800) (lf 1053936882281627786) (lf 1053936882281627786)) (lf 114912724033677) (lf 2007277)) (node (node (lf 13624500363) (lf 837768491032854580) (lf 13624500363) (lf 13624500363)) (node (lf 92487031319406406334308386) (lf 8781587004781436207116) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (lf 729111) (lf 3187075)) (node (node (lf 117108257235077) (lf 1062965519663857672) (lf 117108257235077) (lf 117108257235077)) (node (lf 34638710399027) (lf 8707800041680603316260) (lf 34638710399027) (lf 34638710399027)) (lf 1876163) (lf 954863182198259747)) (node (node (lf 1302681) (lf 116010422517808) (lf 1302681) (lf 1302681)) (node (lf 125908377247941) (lf 1044942872669356092) (lf 125908377247941) (lf 125908377247941)) (lf 7315742797) (lf 83569326686232))) (node (node (node (lf 10000343173) (lf 819741997895434270) (lf 10000343173) (lf 10000343173)) (node (lf 59926672416805) (lf 7674728314962298044424) (lf 59926672416805) (lf 59926672416805)) (lf 4058707078566841466894) (lf 3326211)) (node (node (lf 112711552835723) (lf 7822257256844736544822) (lf 112711552835723) (lf 112711552835723)) (node (lf 8929061901273685835922) (lf 1062927584633159694) (lf 8929061901273685835922) (lf 8929061901273685835922)) (lf 6510288981) (lf 107213658325020)) (node (node (lf 10671562903) (lf 950350790370050062) (lf 10671562903) (lf 10671562903)) (node (lf 33539064504349) (lf 936842186350526506) (lf 33539064504349) (lf 33539064504349)) (lf 7852564549) (lf 113260637044800)) (node (node (lf 95119098552453) (lf 130856044576828) (lf 95119098552453) (lf 95119098552453)) (node (lf 15503777927) (lf 8707908152260916215888) (lf 15503777927) (lf 15503777927)) (lf 7449976937) (lf 819747494782369820))) (node (node (node (lf 11208302727) (lf 810740296198815784) (lf 11208302727) (lf 11208302727)) (node (lf 1062944631225090188) (lf 738667308729532428) (lf 1062944631225090188) (lf 1062944631225090188)) (lf 53331750412361) (lf 3293461)) (node (node (lf 927828394254614662) (lf 954865381221597242) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 134702322573477) (lf 1062930883168141332) (lf 134702322573477) (lf 134702322573477)) (lf 1007699) (lf 10939531292)) (node (node (lf 1253525) (lf 1071972719723921428) (lf 1253525) (lf 1253525)) (node (lf 4362592287) (lf 8707800044979138199594) (lf 4362592287) (lf 4362592287)) (lf 16577798375) (lf 819738698689249304)) (node (node (lf 1035920284480454790) (lf 630578718649188360) (lf 1035920284480454790) (lf 1035920284480454790)) (lf 128106595131529) (lf 8255348851) (lf 98960341893148))) (node (node (node (lf 11342520453) (lf 7822230229749414133804) (lf 11342520453) (lf 11342520453)) (node (lf 4228177935) (lf 855760899175481356) (lf 4228177935) (lf 4228177935)) (lf 1728659) (lf 3277117)) (node (node (lf 12013707411) (lf 116554675683392) (lf 12013707411) (lf 12013707411)) (node (lf 12819292327) (lf 1044925280483147812) (lf 12819292327) (lf 12819292327)) (lf 6241755165) (lf 918828892922937388)) (node (node (lf 270231922305826828) (lf 950367284655325222) (lf 270231922305826828) (lf 270231922305826828)) (node (lf 565315) (lf 936856480001851440) (lf 565315) (lf 565315)) (lf 128108474212521) (lf 6862999526919656341528)) (node (node (lf 128104447402149) (lf 7674584199774221926408) (lf 128104447402149) (lf 128104447402149)) (lf 8634004080183119200394) (lf 1103514964915290292) (lf 954865381221548060))))))
set_option maxRecDepth 524288 in
private def p20287 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x15a425e4917835a0c5418384bd0ad6245a297c52b0a5e040415e4a3d808a0322517c2b70cc128362a2858293df15142d94663813a13ca180c3010cc510d62b38597086a078a4f5c5930439278e03184bc8cff1a5c33f491b83360dc248bc06b03bd217604c821e85b706c416d85e505751a36348868c8dff151448c46998192106e20d842909e51a261db83ec8ce707ac506465b90be217419d87bc8c9b011409246358772009a318c37f09060e3a317c1b10a4614ac0f18017057d177e0d88015003a078c29282be8bbb022c057458b89a212f2247c04d17dd00a60148a171446304c0148a17144609a43158a44891b05e40bb802685db1a84326429f8c5e0022014c1ab053e0c742468597044600a40fd8a0d01320bb214fc48d053e28bc01481fb141a0bb401481fb141a288c0d58099183e2f8214fc29f091b288c01481fb141a09bc52242ed944609b44f5429f805207ec506829f05da18ac51e43018d3a19f214fc48f0052082452081fb141a06941808a2303560a7c14e85e113de291c02582e70aaa073c128848c891f00a40fd8a0d1446307401481fb141a123c18886ff06d20682247c02903f6283433986310602288c0d5826d04de27ac5228a350132165c10f824f037a278c2478c2513dd123e32c80f702fa00cc08a8425829e0c5a1d5c381084e0eaa20bc37f0a7e120c1c8440789a2125207ac425082e13ca014ca23035600a411280f50396011c60c89e281eb00a451185511486090c51a40298b16291c51a848f001e00a4023804f0096278c51f80f513dd0ade34f867281eb120c29f817d0602288c0d5891b122e03d41a8834f06e60c7451e84070c7a03dc51782d705f20ada203c1ab0bba178451782d705f20aea07ac4830a7e0dfc33e86350cb61a2434c8117072217cc07a84070806177c272463d8be6045c31e869a94c3300c339448f9792123c5304c1787020eaa247c251091d305603584bc979330a45e44c038d3e19ea530ca230356072c2a585511805162e2c58a348fc701940ef46ff944606ac137826d148a27ac04c8be08b17123c2c5824f0aaa09440d586ff05c6073237fc9e314860c0402781c3009628fc21789ef081205f43f1458b8aaa06ac17181c8891f285c511858b04ce123c03289ea891f285c51181ab0b1609a40ef856714890c060d582c1091e0c7418086ff182e07340078a61148e30546058251145e285c1918a3494c30b041808a60982f15446144c03891a290237fc3010582288c0d581c9038e15440238a43182e1bfa180ca350602123c18e82c1144606ac61080ff13de0b4c52385e503f6300c15c4c21891e0c741608a2303560adc0fd8c028cd31a7c3344c17848a278a247c2c1091e06ac60b855103920734128800f009628d44f782d3058a291c51785e518420aea60bc48f182d30a65218a230a9617345204c278356013c2ab81cc8dff30545238a430582288c0d58c090392071c51f85190016011c02589e3085e27bc20482cd0dfe28bc17d81e2982f305452382c114c3288c0d58a35058e0b4c51789ef0096073428e8a6105f6300e17c8c02982b15545e44c03982e28f25e4ca43144617345e48a41123315742c1448f98060c061808a2e891b17345214301858228d416282c713de291c6128c15147a0b045118919146a0b144f781fb04120c44180830300962834137826d148a27ac096848d091e12f41f48c1b8706019c22585650781305660d8a229807300c60a4c2582be0c5a611c59109e5308650b8a230b1609941848a3c9807300c4f780ff00960b040d58c2318420ada611ca23064e306c51e4c218622049260dc1fb182f09ac5064c038582288c60b8a171806093c51a89e302fa0b4c52381fb141a306c60fc327183b09ac51e4c1b8bca28d451181ab05720be451e83730fed300e60182c10356073c006800f18360af42958220983706ac16081cf1836011c4f18a23064e28f451a817d06e61f3a60dc04713c6288c60cc2411469305e1088c1583f6162a609c26514793046005800d03be148c10f46778ac6160a336c593043d0a7607b829c8c7318e433b465f8702013c2ab83a68ca70e040278557075118f631e865e886b005410f442f886a13a4217464b8d22194a05bc03302fa0e0404681a7064603dc10a866d0c62192c32c80b7022e100424083aa981f193c606c69d0d11302e2f282bc981306ac02785570395301e34e8662980b166404f82209807155452382d314691bfe50686ff0b1609b413789eb148a300604c8bff8b2e087a5fec55d0b012fee2f282df0bfd2fe616d82f9062d2fde2a5858097eb027c2794bf38b1e0e1420d85350b760ffa500c0990b26088a2c5ca0d1446098c50b45898b1614642c443dd83de079c50043d187ba0f4425e4bf18b2e16f21f7cbdf033a05cc01343e987de12ac1f44bef8702123c2a983aa97db16542794beb82e602825f4c4f903012f9e1f9840c97cb0ed41fa846b089d2f8e1da845297c3165c1114bdf828a05c40ce4bdd866e0dda5edc5a50b5614d25eccbd910020ce43ec4bd986760d1c4474bd78a16059c5e74bd58b4e16b429a4bd386fe11a4233838c97a3133c30a4bcf86ba2f2a5e6c5c50b822ea25e5c13903192f265228a430b86288a5e3c091012a13ca530c0ff057527f60d181b893c327f401a802f13c127f6530802b13f9) (ReplayFast.packedGroup 6 0x17f42688c3a993f1f3c3bc889909f204342678487070e01bc64e8c77899e31dc6284c9d8ade15d41f488909907039403f83ee97e72fcc60883870bd6126261bc04f0aae073a608c5750c312fce2ba8c8293d70fcc21c46a198661a7e02683a68d2f1a5c059469d87ea113a34bc55b0c9d1a5624487ce8d2700fc02184928d230534347c0610979051e0a380268d0f142461b40b7858a02da04ac09517e506e62a181b8886b06bc4f543dd835e10d214ec1ed07b906a60d4829c8a1706bc608418f8a16063a150c1a905410a8e0d482a2842b069c10a438d86fe0e321c7c37f071d0e461bf83908377068c0dd443b8a1210ea242c4750909062e285818a8323142c0c8443f8a1210fa21cc509087110f6284843c836f068c0db455b8d3a156a322c69d0c8918de35086368d071a84343465d8d061a3a323c6910c8d195e34b865c853f1a7c14f463f8d3e195a28bc6950a2d18de3498516801318fc00446338c6e00222adc633001107562ad81a5834a075264dc1390319209e2688501104d32663018bd08733140c1cc44178076105a42ec1af10b91f8e0d687e2947f06bc51f4a01835e28025fdc55517f5302e0d88c0a97c3159c5f849ff835e2f820e7c1ab039d07360d581cc87470e041d143a987020ea2081c47f020507260d581c8839706ac0e541c78356071a0f0c1ad03c1078e0d681e2843706bc10d41df835a077a0eec1ad03b9076e0d681da893311e424c449388f2124a24bc479092d0ffe1c283fe874b0e041d243a787020e9a1e0c3830781088e0d78222843b06bc10e4221835e088210fc1af043d00a601489fe857b06c415e42bf83620afa15dc1b105750ae60d882b8984b0da461246058c0a17a2602c1af1809325e1cb842c992b0edc25e4c93876a11bc1f64c7f88c631fc6174c9187e6102a647c4cb02ad32361fa8430991711c41f34c89826e0bda1ccc4790bf20e62643c3b5097930e624189ac80e3133c038857b1871317e3018614986313f40868c30988711a42ec488b96de2bdc417c1ab188512264178489067631bc3784489891220bc447888b0de10de61ab83789117317c26482950aee0dec1a986170c3218042f5888b190b16d4316488b8bb21754233859d18d2222a62fc33b18dd30e663b815696570d6c1bd46758d3a19d2417c6f1105e1de426785770c2e1294595482f91321bc42bb8c39112a118c2db882e98af03bc2154c378ba610e42ce8c3698731bc426485771902220c30581431872135404283b508de0fb425e83e70a9213b42c185bb089930e637884c90aee3204441889108d232141c38c57190e225c62f8c38990f11e4269815f092532162bb8c83879a128430b4c3d876a11bc61e4c818c06185a63fc0dd11290486269812098fb028c2084c7b8186009a243c475090d31e61a2837c831b142c0c64c77894a185a63ac61f085d315e282850311260e2444b4c2f88ce11a4231889311222f9444a4bff89d618925e7c50b179d18ee00486910c75291e2858c2e824317f4090466d835e2ffa24ac5450a69124623c850318ad122624884890de20d7c6364489892206243788899034213e4264850b0aee19b40b386170c32180425286030bd6063444183530c5a291c4488495112e122461cc30f10f9125626a847902be1252523c5b508d220be14585d88cdb059c2758503112e122443e86170a161294301818d11060d4c60c448988ea044c2f8848882b306bc336415382b2127c0a9482b88ea130c08985f109fa1222413c47918711db623c8a4689231bc42488829105e31d43b684cb104e182c1b5862d0b6a15dc14a86190bb217542f584670b3a31a441548278de220a463a876d099631c44134c7598e6209c14a837d068a0c3c4124c73899231c63018c0089230db40ba832f03622be40cf831887330e642484c018aee185a595c15502ae0414085810d00e221f444b8891080f11e428185fd080d2be63058c01187d287e50f8b2b03d22be2628c4c518a1048623c8503024131be144837c98db0a241bd4c6b826e0bd40f8815698d314143124c67821a060a630c479024130061b5817518023092091c4cf02a90476091811d004d30960a5885b82ea067242cc16b067e042c0c148578a0618923ddc3f509e51bc63dd86f110b2216c19d8c6110b621561ab828d16d11bc642b860b18c218b442d86f1184a21543dd8c65868a30d2631c34506ed318642b836b10b20d4c42d87bb17df0cec5f74c5f822613f462ec5f11805304e27e810d1825316e1ab837698b3181430485348cf719ec1a74c5789a6125262ac35b06ed215e42b885b18a70d6c6104c51821a05525e5c1670a160d9c5e54c0198020cc2627c33b189b0d541bb412182421252625c4cd189315d430b4c4781ba2f922c2c5630b0931165e380269887152c0e44c418996055260fc50702da04cc60f4443888616f22f4c47d0bd130fe1b6862c987b03742274c3b88f2125261cc393092130de1f88432986b0a341be4c3388f212424f7c58f13dd30c60b5833b030530be099818c979304cc5e44c2d829230ae1dc84bc985316d42ec4c25854a0cbc196817917fd3086146837a983f0d940c64c1d854a0cb260cc2a5065d304e2628c0388ea12225f7c28d06f12f26285835902da06320dcc03d0371291e28083930925290e2678156947f024c5ff456b8ad6)) (q (ReplayFast.packedGroup 6 0x2e9257fc5270a3e160a575c08914e5283e5df8b870b862f0214eca0915fe0a7457581f3141d29ce1c0838309aa0faa531ca6314e536c60d982330492355a195c32b09e536be23d83831a6f182c6d74b2f89ee116c69b4aff9412289457f81e9165d36be0a184bc9b5b0cfc0b581828e7b1cf41c4874481af035c1fd844e9b5704342434da9899e32021d5c0490a9e0eaa6d3c41d0cbd36960d881af066533de0498cf6945f28bc1514d4f808e353a6d1c093043536862a58d9f808e072a6cec5e10545366e01a8d8a9b33158c17f81dc9b2f152c1058d898082072a102c2051b1136560398d938c8e199a6c8c5230b65363e0be84830fad363601a808b1b1734540dd41e18ac607826c4c56300be07826c3c56703b91a0632586809b0b0b5c1974d8380be077a6c0c05f03b535fe18981a09a2b34540574d7d81a2063a6bdc56703bd069602c81a48b5316a429a4d79813227fa6bbc16717d135d609c81909ae7159c3f142f1806a06da177c2f1094a0bba6b8c037071a303c0584d6f805e27f2032c06b00ca113a221c58f0ace110a6b6c03513f910ee1d7845f087510f62db8463087917962f282ba87bf0f7c2a48043075135ae07e8097004d35a60328d3a9acf29f457b824b16e1359610e8223012609826b1c0430a920f7c1d34d618b26154412885b29abf093c02380c89abb140c2828c169ab70f0c2c04d59896e12b41f58ae581e20f92504ca0903ea07bc0fc89f094132b940fb81eb14112b9657289f49a9b155417185fe95e72bcc5a68b11044e2dba579cd4d045208ec5794d4d95fe08bc5a04a6594ca2c44549823d16dd29966a68a85047629926a6c24704822bfa531ca63161e08c45484a63846a08bc5314a73969629cc1238af0846735646a68a6d0466297a6a6c2391a99356654a8b1304622d3a6abcd57046a091c57a4d5794ee08bc5334d558016005c0934d5389921852388c7110e2631626a8c0411a9f15440e5474f8e9e11a4233874a8e9f1d3c23087569a9b092c5774d4b8b2e0872572c1f115c932ee2648c0089bb15440e441878ace32ea0bfc17f09ba061a6a4c1ad0356083a6a3c04b09313516025804f0925350e293852d0b793506292852b0b7a18b269fc55d0b0234f628d85bc9a77078c30485670c5934e64508c498992312269bc3f3082134d66198c3b009a0492699cbdf1a6606741f784f1077a113a699c4b90292113c698c3fb004d34be278819c8edb13443b64d2d8b220ffa695c5230b0134a60228049092533f62678cfc80ff01fc03b80269a03011c6804d27877a036c2274d258a5617fa37dc1710df5348e0998cf29a4304dc6794d1f82e213ca68ec1371881346e22d8d1987e610f20a2c149028915662ac85169a2f0ffc2794d15980e193a689c25714020982686cd0d1a2a344c59c824714d53456113823d047629b2689c22f046229f2686cd0d15ee297411a8aec9a1b343452d824115dd3446113823f04762d3a687c22f04662dc2686c22b0452297a685c5250bfd2d165ba8a8b046a2d12684c04b1a0f15540e747a389921e8a682c04d182d1e8e26184cf0f45340e2b0855f09790d4627a8c0286030c041a84d018aa209540e74155826e055267fc5f109f6300a67ec575190133ee2678617094a055267cc00d043d33de129815899eb086429a4123826e048a096c4f9199904a6096800f025133ce0858c4099e302640134cef821a3102676c5eb193133ae1c284f299d315bc2ec4ce789760672672c55d0a8e14d2671c599013e087a0b6c16d06ca063a670c1751831337e02381ce99bb15f42bf853499b7153466cc58f0a69291e0b68365148d335e2dd85b90a6933562a783a699a7059c0c64899878212f23e7c4b707d9015e02b815f0f9d220e1da844c8f9f22643e784c90a06015c2698c3b0bd6334437886150c060c444414cd18aee1862667c4e1082133360b3818299970fcc2724cc980920e92663c4f1086133160248cc38aa60ea2660c3af13d532fe27a84bf197b0e242434cbb80ca078a65cc2b10bd1225e2ab8c1690fb116c4f547cf912e1f3c244805710560c4c43e4c9b88e20f9c0798397017a009a1b1c36302da326a65bc353190932d62c785b2996704dc6284cb180920e9a657c60b06de18b2615c0170249018e0318c2a995b132c0878c5c99570554654c4a50c29329e1fb8534994b2f6c1fb842a8553181c15485e8994700740924ca1813219b264fc59d0bad11265f6844907fd31fe1da844e98eb0fe42164157826e055a617c0430749051e0a681469053209c1c98c748ef304cc64e40578ef2226402b8c2f18fe032c41481330f9e32760b3818a98bb13d462e4895819610f20a2c145004d224e2fe84989123154c1d3488987e610ea37ec4e308751bee0a281028d2b159c0f1415197da16f202bc0570f9e1a543bc8c9d1131015e44a80e90f9e1de4267869503ca22640d08c9f094a054409b80570262220c612888902d62fa437d8c4911211bee01586fd0df60f0c238807311261904053829e993f133c62881551942225a28bc63b0a2d225644c87790f9e225434a8c9d991e054c09b810b11060c3443e4895993e225c3bc87cf113201bc27c84cf1942055425184a50c2a185c2f5856f0aea3274448838709a2209c6498893112a0fcc20585bf0871328628184cf020a042c5f9887d1122) (ReplayFast.packedGroup 6 0x68c29f837f014e06ec05280090c66197432b8417015a045a052c0a501520e4408b40a789060dfc33086650cce0a7c32b868d022e029c20b42a18bc20a820dcc031037201ca64fc0d11ae901ee26a8635004e01ec1f34c75810a135428083930eda11c473083e7023618d405e8c748723327c1c8411581ee0452757c0fd02f506e66c981b89d5b15bc755c4c90c2d063e0b3818e9bcf379c12e81c69d530104753c54b03993a9623f8479025537ce1738df294cf0154015807294bf299c52f4e2f86da05d47174ea382ea30fc65083309ad334ec6b48149033931862698c60873713441cd4ea182fa045a057c03302fa02ba6b6c2e31bb1359e0fa8d6c94cf299c6b3823b047a2a526b3ca67150e091c6b34a678492092c11f8a7c94bf299c52f8a5d049a359a52fc24314bd299e5808a6704822c4a74fc56b1131332e28484f719953a7607e812497df0d5c5f74e9b8c1618b274cc2af05f6009c0df820e9d2f0f241c64deb864e27fa6e0c2511bb921762c9885c8c6f117431b4cbd82ee370227ac4bf09e913062608cbc8c5f16646f545df86120c9c2ef862f044532ae2678caa816f08d405b4e9587ee166a749c25d1bce095a52fc24514bd3a4623185b71d0516162a581ff0b093a3e5f288ae988b11a462246fd89461bf206bc46f01ad3a362fc86249d17118c45b40a187f20282675c47b19d53a262b285bc9c3b15d42e94dc1855e3702343ce1d0d0d3a1e2368e8587ea1142740c5b10c49327e32b868a89eb13d42424bf3899215d42348e3f17e511ae1fa846b1d0210c42da8c9e9d07128c21f4e8187ea11ac4414a41875a162a0f4ca41163a07a459a4e7f8682238273ec5751b65311623188ee89f717c427d4141896a050462243bb877612f273dcd030b0539e61a080569cef0d9445d4e758b6203146f44e73978e032227fc34109fd32962828471010e209c1c985f507d215f46528cdc9ce330ec24c84d10cbd32de3008cb691db11a423388ec982f153c60b4e6f81fe39b6025812a9cd7075c0364e6988d213342818bf28cf70adc33d4e678b6a310e2ba8c429123124c4488c3a9ccb141406285b11c85398e0828be89cc3135408f839a9b5f050c305836b1cbe18b423c850309a636bc25e848d0aca0f0422284f29cbf06c40d6830a9cbb0d140964e5b861a061a65cc5f5197139660eb8afe9caf15dc14a85d89cab06c40d7832c9ca70d1c71c48578bfa215a0c6c35f184104ce099818c9ca30a941744e4f9a4e1232726c60b06d618b41858be106690116022812685cb1db417288268d3b11b434e4e4b8bd6125a724c5750939391e23883930859278e03389e29993107c66444ff89fe02b40c24e4586b22fba721c3f508da10c2720c53b037538fe0828cfa9c7b0a543e3450f8546143c0dd4e3b8a8606ea642c601190938e6149837c9c6f0c340ef439b87361a4c6948d4500a1330622c8cc09c6b0d7c6be4e338af61272713c39309a218d403c83e69c170a342ec4ca9893e32a209cc60302710d761af8c62831b059c1af818c82730d7409c8e0a89f713ec1c48e269c63050426c4e2f9c4213ca64ac60d192938b623e8607097938ae305836b0c5938a62a783a29c4f13342424e258bf617dc29a4dc98526372263ec25904ae167463e4e198cbe38641d34e238aee1272710cd250662387e2cc83fe9c3b0e1c1e64e1b837a0c6231ac3830c6938662a782589c2f15d44554e1585da190a709c5450b0138461f984e49c1f17ac6684e019c02009a706c6090c59382e0c882f704da0dea704c5f91875381e2fc85ad0c492f8e2378be29c0b15d423285d89c07117406886369c03051c0eb807701b60ef40364dff810e0fb26fec0471bb137ee27684549bf3148429485808a3f147c29385809bef14842948582912f013c44b4df58a36148c2c14df3809607321f1c3e30b1137c607f82bc9bdf18343038bd480d3076c0ee80690ad537b65d78b9704762c926f5c09f044513661dc858a882706ac0d78256881f103c26c84129bd306f41304de78aa207326f2c59304452986530834a9bc70c2415f4de18a9a153c24c4ddf87720fb26eec551039d376e10b83309bb315540e64dd7876a162a6e9c4c909ee17c46e94dd5899232aa682c54f1a09035e1da80d69ba70e242424d2597ea0cc2667c51b1a4918de2db8d1889b7136c667459f8b42167c31b4dd19602343c5a14dcf935237364e885c713ad372e1c1847b097937262d185d69b8f11e42818bc69b8b02ec0608026941b28342a28d909b8708241ec805094a72a2c2418a529b8304f40814dbf96d62bec1248b829b7b05040364dbb96d62dd42418ad295ff0ee40364a73810a2bfc53946198a92305a272c47509f61392309c6cb0d92009a24ec613093a1862371c6e30dca009a63fc46f18fd36e619c837585260dd267fc4cf021e33fa65ec4fb19791c46305871099a3133c6684c5d89923172608c4c71821343e1138d0e88ef0dac60c4157899e055a07cc47701f1357e0498d5e99c3026410d436986d233820dcc1a3037136de2f38d40890f12fc27a84869a130b9c684439989a20e626dac2ad0c092efe0898bbe9a63114c22883bd1a6136ce23485da8b1711e42c5443988be0ebc21c444989e6026c224406180c20f4c1e04ccd82ea14142794bbf89ea333221dc3f308752d7e5af8b890452))) (q (q (ReplayFast.packedGroup 6 0x6821aac29d092d006e1c0801b06aa062437081a102ce183c5e787288c1f0c3c386870f10561d621aac74900370e040c481a100361b5c01287170c0631cc37b86ef1d550096187870d0e1220ac3a2401b87020d5400980250042006c09c860f1d52184a307c3810c1e1ad230ac577052217621aac38106aa1ad439686cf0c1f03441af818e87030d5430783810e71183e1c0860f0d6e1b0c1c2847b199a14b43a987590c2a0da467f870e8c2b1b8435b852d0eb20434091872888b30ebc22c88888c1f067c361449d8c063122173cc3305ce124a24bca5f0de110ee0858dd486a304341a843818d860d541c083830876183c353849d0c2a01bc35885eb0d661cdc26883eb092e15bc71f46b388760d5435386cf19663ad438946b189920d541c18c5f17a21c4c300814b0b161cdc60986ce8c2b1b3c1c08153020a043439b8a4309a2392c654449d8d4e1cbc2ba86cf070231dc24e8cfb0e6e17ac08284998a061262307c6c308760d5409f84c90c1e185424e86011b9613542ba872e8c1f10ec1aa84c90c1e185c30086030e260dbc6a1862c8c1f183c2b785770de62bac624872e8a5b140c675443b99d613241c2847b199a140c21d86db0ea220ac38583690e36180c6598c711892185c35986f90e621d2a21dc36d02ea14b4293843b0b7a179a21dc6b508b633ac28180cb087634642da8c3f195e12b4363874d0db21c64659819f0d611b1e1c0838301d203941f346c386aa1b9c00980250042006c3758d4318a638ac37146bf88b612844f546a389f2319a28fc4d10a060e0400980250dda124a239cb4b167e08ec578435588e61b74009847b004a0e0c010801b0a3e2fbc1aa86130d7e1c7435146bf8026009436e84730a3e2fbc010801b06aa184c5e48eb50d750d56264860306aa1cf43518137158a1b1c17b8da918e2055c6dc81d10ade1afc03786c30e9f06f4107473d8c060e041c184d5010a3ab41f5451f8a3e1b72398c56f15d51c7626a8d368ddb1c74619451f97de1b82239c7310dba1ad42db874f08e6147c37685751a862f02376c74f08e61d2c35a8d19063a14b401085270036088c2de83571c062c4c5da86ed06de078a398c6dd0e622fbc36c47318dba1cc4370850507020e142ba873d0e83315c219473d8b3a0a346d9473197de1b7238ec5fd02491c3623d838309a634da36ec74909921c3437b86b5070615dc36e8c710e2e052c30586d7033e1c74357873b18ee162c3a2471d80e2067c35746dd8dee15dc23184c9063a11ec1c181a114e61cec1d78c73079a1c5c69b84d30dba1cf2386c6b50e1a1abc3a484630dde132418e871d09a6135439d83af079a1cf4282819f1bc11c7623d83831a6e1c5c0cf83630dd51c36386871d0e2e180c75587488e3b053c75a81a08e1b0e0429683830a4e15bc2ba873b010e1d241f584d10e8a1c3438b85bd183e32bc375470d826e314436b46ef8ade15d4575873a8dbb14146f040a79b62029a35ac7570dde1ad429685270e621b7438681371d621c72398c6ef03411c3637786b5070233bc6798c410eaa1c34082850311251bbe3ab87410dba39743988c4f0e3a3ad472286ee9d6b14b42938eb18b7a32ba72ec7410dba3ac467586ef02ce2f3c38e8e5d061e1c3272ec741070220ac72e8755020a3ace269849299d705d46754eb18e821b74281875510561c340cf86ef02ce2f3c187871c9d53350c715420b84163aa274fc14b1b953a5e2818c328a6f14dc1e4803a9d1332ec2528c409d03081c6b64e7b8c063aaa154c5f7055139e61ad8c6296ab3a8c42d4ac5826e132c1bb82f3058a055255acab504ce09c45aa4ab5958a099455a4e479a8a341a60acc151d3d347e23f8d1e96b300c45ac4c9f86ce327a713c471086109e65948ab704f22ce2706c2ff1b0d37ce20e8cd49bc30084012817b19d518c62698c32807700ec3184d9d81ee36726edc04319a918f6241803b01ee1784166863c977b29141e48bbc9a8f013c6a34d8b828a12f26bac5c30b9a274a6abc34706e9060627e810d0301343e28184f28d2f0a1434b45958b2a0ffa673cbcd09e213ac238876d1c8e31d407e8e9d017a389c08e4cb1896e0f9a5e6c4f109d611c41cb80c308592e662a58e7a96fb15546f94b598a723a5a59bc17506da0cc2589cb6104f22cda0f8cb1315d207c40f44b13836607dc0f44a1796b20f2450b49e180622782584c1dd1b0e38321c9c501072610aa583cd0d04ae015a56ec3571b712b6e0d881af06692b3623e82bc907b0d7c1ad8357107914f65bc8b7d0b7e2dea125c24b0a7a362a565c4bd17da3a220a0c13d02812b262ba8b8694b7296c5e68ba30b7e2e9252dcba71756172c5d64a2f945e34446878b38945f2bdc589822d15dd245e013848d1bb508ce2828e8082cb05940ad84bc80d308cc034463386ae3082035c06b03bd179e673862c818f1a4c44840bf817e031c01345e3867639e2286c50d0a2228bc0dd45b39bc2126461d842709a232c2287c5630fc5105e1fe859a872315241d442d587b20e8a164c2250b650a7e3378c070cea143a119c305122d068e2a58676815308cc05481a305a20b0c56e423384660a7c58a82cd160d0a7e16282d3161108ce5648acb058e2b320d1c0a915b60b2c57040a985aa0b3c1648b98814f08cc6ab824d046e296a052c5e30bce0ba2004c2d50906) (ReplayFast.packedGroup 6 0x25742048958836708f4120896a81ef11f423d8ce4811b03dc0d9808d05ae0994315896c836706cc10880a3051a2c1a144ce41037615044ea4269806a00cc4a641a988f212c42548c171c52010c1f640f781ee0234132862b1361023604682690351023616280f7011a19ac307817d06e607441158211014609a44e2830905ae095c17787ca842b15040dd408d81ee19ac132808d063a0852046c17d0456023416083a4842b11f423f8269136a378c4e240f781ee0c8c2778211052e0ccc10a822b011a084405182c102fa1f3412b81bd0f820a241d2c0af064b1a041a5421584d2257c10a8263129d085614f867481ef255413480f7042906a6131898681ef06a419289b701ee144401a822b058226fc28a82f104ce199c323864b045602340d3847905fe383414f82010d2a241c00580530c7601cc059837f078610041d289468a2b0794706451388fa11ec66d41fd83fa360a0cdc19b0341144610a851104d2099c0fd89bf1ae6250a288c21503520c944b682ff04d2099c4ba8187127914360f78970835306a410ac26312f506a60d4822b011a0b044aa803301ee0854133893d053e09a44ba429f8ace396c3f142158a1a0a7c10a41a992aa08ac04681a7006603dc0d486790c7219c410a851304ca18ec029851105fe26da288c1fb03b506a607b8033045602340d382c1054606a428a8511042a19bc2ad81fb05d6014c0ed467584ce24ea335c26912bd196613480588c1f09a44da42c584d226fa102c38d022b0f0c2c44059840a259402c82e1022a0164102896505430b8c0f0c4e70c4904564a8811500b2263c102896509de11e412a86c70756264c16b82e3040e08244c68333133a243c4cb866b0a7e120c1e485e311c5075653081a8822b262c4c7892b048201641028965022a002c0e1804103821bc402b890f03f207b41b9899712ee264417f81e0822b11e423f8115024e263c495895102fa01644c5820512ca11e416b82e3131a267429f89930ca607541ef83db0e5a265a0eac479040a25944c7895109de24ac0be805905ae263419982e3133a14fc4c988970802194c2f080f70066262c12082c10172193c33a82a305420c7c1758991123611c407941159316263c495824100b20b04102896509de053c0ea8951006605f416b82e3061e2634199899d01ee04542f086590cae0adc32882a30bba0c7c4a0891b1321075602c820505c2259202cc47f08fa13bc02c833305760be41984059931e262c23e847f057a263402c899106e60c7c0ea860f121e08144b280470e36265c335873111b1075623f820512ca11e4736892b131e11f423f82bd131a01644c8831f12a205f416287dc80b311f423f82bd131a263c4c5820512ca075417587191256090417f897700b20104025890f12a207b40be82c50f9206fc3de4059925608144b28de70e36081c4cb890f005601620eac1d512561c661028965008e1c6438dc2091d4d1c664c5820512ca34044cc85cd132d19ae23c84b109520fac1f6841f112d183e10289651a0208144b284e70db218920eac20512ca028c0ea890f0082081c6f341d5814611f423f82bd131a263c102896503aa25dc33581fb0e32012c749860e8e3308144b281fb1316263c12080a312a205f43e487bd1d2607e400581e1132d19de23c847f1cd919ae102896503f619da0eac719131501664c581ed00b208144b2847903aa19ac323807307860f2432989928db70f0c3294677840a259416282c712a22df44ce43918086305a102c3910366095c102439181d6262c1c8899b04de25dc13989910db61d2a1c8c677132a0e442e889968723243c33b8995005e07cc3a986670c8e11e42ae871b0e7a06b4008897700b201cc1e183c70722264a38dc677132a173c4cc4677921e19dc1e18755132e03a44a0826d0eae25da33bc90f005e07cc3a986670c8e08140d9872f12821d6412d807300b225dc38d89970a8a080c33b4759921e07cc01787530cce191c39780e312811c6e4c582050366096c221871a8eab08140d987310eaa096a3abc2030b111d5623c83c30792264c20e8e288ea7081411289fd036e150429d82c1133a1bdc4cb47518aba1cf23a6c54907cd1cc623c87308def11f423c86f6840b08144c541e3861a078a102c98f0476015c1b98991040a18ac4cd4205840a1d2e2e38996840b263c11d820512ee015c1b989910c5609bc4cd471984da1c62102c98f0476080c37881f3121e081417f899106e6015a39ec47d08f6151466c47378b1e16f2398c3c307920f2c4c98cc913291cbe02a80728e5b17444ca471b8b8e266a38cc91b12811c4e1148a9484731c4c11c8a6b046e29f211cc24d04722ce2389ca87168608d45b8470f847a09144b9470b8962111c27946f989da113237bc5470bfd01d66c980748de70f0c66a46ef94a62a02376c175065d0c061e4838e80730c040dd400980720022125c03504951b9e1b68ea28c7b00cc7504351897e0d4229fc53f0c7913162628daa8dc708f46b342cd859a367236ec06f13c100ee29f803a8db7080c6cc46b3829a1aca36cc0411d011b1e12a8d4e813f027c70f46c389d23882106c20d1b851ade0bc8d248d6b181c65c46b380fa3962358c2091ad9183e02582e1038d125e24b860f15fa07bc58e460f83d6079c5c34497966a2cb40fa8ae8851f0a3c1be43818312)) (q (ReplayFast.packedGroup 6 0xba4316847d08fe0c9c17c82be80670b04019805f04d2070c0e281b70cce192c07b81bb03aa170c2e7895f137e273c0be81df017107561348479137a25744eb817d0b9227340fe81d5080202e20fec9c90a860a3401c41bb81ee06ec6e641df88f2100420489cb03ab152416a41c580be03dc4ba81c50b8e25c20e2c05f038a03dc0fe41c580be03dc4ba808d00b202cc2b1826f12c5070e11e805f011a0164387822501ee25d442e81c280bf017c07b808d00b212c425981df038a08940ea8200838b077c02f803301ee023402c86f104a207146e741df80be03dc0ef820513a617344eb420583be017c07b85c31b9d080612081ef848a26f20efc05f01ee023402c84b10966077c0fd856c83ab15440ef81cb0a1615b20e2c05f037703dc6ba405f8146017c0f1803301ee06ec0e2821102fa07544e4847904121f1c24182e313b1071607b805f0376090405184e700be13b40f18433006603dc0e2817d12be170c4ae41c58f8a06f43e941bb937a170c4df405f811a01640ef856301ee017c0d9c97b04de26fa02fc08d00b20944019824104121bc2019c0f7011a016425884b303ca017c01981ed036608040f781df04a215b46cb81bb121205f430f81c5124507be01981ef03ce07b448580f712ea07941f185c912dd080601981e701ee0a840fec9750b8625ca0eac4090b86272a0d9c241048a26f41208225006607b40f281b303773544488403380be00cc120897a8067017c019898501ee170c4c340338066017c4a781e5011a016423c8251181225fc30f897b1b1e2622019c05f03ca11e44b1823d03ea07cc4c1890d07be25fc019840507c62602019c2c112c6253c01985430376199c3468204838709d449e40b3835e11f423d81c280bf02cc02f82c1036607f42b1824b02fa08040f281d51b01092e4b581f513750756175824b05f60bfc4b481d512d9092e17581f505f60bfc4d989c303ab0c7c1b981d4840308040fa81f31239080648581f912e107f605981e501ee360c0ee820105fe07f2100c20104e625d2100c1f304e624820fec96d03e6244a059c08d00b202cc0ef82a083c713b423c84e7112e194c1ec843083bf06bc23e847b0b26154429a40b380be079407b808d00b211e42b180b303f2274c17189d5137609040be81df04a230243eb8483138d077e2e189d08167158c02f81e501ee023402c80b312422474488824102fa0b8c49181c504a216fc48f41c588f230243eb8483122902ce0f2808d00b2146402081cb04a20a8202fc0f7011a01640d782c108f611fc4af80b303be158c4ad81f91212010402f8027013207120efc2c1011a016405980f712be07940fe890903f2256c28781c584ea24ea059c1e5035e11f423d847904d2253411e81f503e6256c484850f0ac60f7c49d89590116150c0dd86670c9602cc10881c38b26125207bc08d00b2070c07b81e3127606bc05184ef096a09b44a78567038a077c10b82610a260ba423b8deb1b0e06746bf41e381ee0a7c4a7826b01ee18ac4ab40f781ee0a7c0f1897b0c5609ac4db41e3811a01640d781c301ee32846bc80a304c20a7c3a8831d044a09a40be81e304d6070c0468059035e32840518d7904c21d441348225063a0a7c0f181ef05820d3c33e8c0705e225b4193861f05d107be0f3850c83c70b040f18963036e199433f834e83c707946b9828881ef070c0f1824102fa03dc0f781e5040224f449f81f30ace360c4834201838609a4046805901460b0404585dd0c9e301c1008261038a258c1258984840307940d787510402144c2b3828992c607d44c1420185820ba4144896305f6361a0f7c0f70482070c134808d00b2165c0d780a3058211f423d81ef0bba193c3288c070cfe0bc44b18567038a077c29a8261063a15341a582e906e6177c4b641ef8b2e06bc160847d08f624f449f81b70ace07140ef86650a6a098418e867f0a9a0d2c17483730bbe251207bc08d00b2165c0d784e703de1d4407b862483df070c134824103de09b44a4853b058200e41b9862b1289078e18481e283df09b449e41e383de070c134808d00b2028c10041df8ace27fc00a81e303bd08061128597035e0b0423e847b12d625ec13085670ea214d428989bb0512153c17489c10cce26e417d868d0a6e0774100891083df023402c830912f607162b3866d07ba005471b41c3811a01642cb81af0a220b5c17181c50a820b144d789c112aa26ec4bd81ef061200cc0d785970a2226ec23d847908fe02646508d7903860c7401382cd00a6016c33c89110d1a191c29b80730db626e2162c08d00b206bc2cb8511064a0b144ad82ef194209441d242c584820b8c0d7859708f611e423f84b1095205f428a860f058a1f5c10f826d090600544a388970ca630241038c9a858b139c162460f84da252a28ac4e7058a3282192c241038a1504046805905c60b5c1608989129e25e40be83251af20c7433d82cc864b05f41208325063a14522a0c1fb1c191456019898912f224fc16685dd0c9619e2192c4e71a960b161288624838b0b5c0468059058213bc1978d79038a145412082c512fa253c4bc893f06e600cc0be831f064a177228ac515128507162cb81af08fa11ec2b38535038a352a28ac26d12f5144623e847b0aba152c29a43a58b9a2572184c26d12850bbe136893a858b09ac13689448423) (q (ReplayFast.packedGroup 6 0x13541da8311010a324c237824a84ff13242ba8e050c2e129464e827119a507164278bcb1192237c1b28cd3094a0c4465d887282d3071462981c502d209fc33a878a84ff07141ae8e5306c6119c0b481a102ea137c442828d06f631e41b682ff1ad20a8444e8867055606f413f820f0ade3aac2ec86010b6a30fa26fc369184a032c06e84df0b6a38aa26fcd1b18ca22da1aec16911ae0d8c0e281a106d2309409488b901d20374146810b120a117456a4169838a05a41b1835d08ce0bfc5f7886d051a31e418688a686c70714098836318a6235a1b1c363038a04c40d0836918ca22e21b1c131038a0d765f788ea838b1e741ae88c90c0604dc47f8131193231cc6798c41191e3aac2f5887311620414037856f038a237c3ce8603026e06840ba836d05420a5c17a81d10cd507160c78057037a0ba414b81c486bb23fc1ae879d034230941b480cb01ba19ea1aec8df11fe04c43ce818f00ae06ec458835d195e16d41b7814b05521d143a184a711f61afc1b144a781ba16ec2dc819d17aa38945ff436399760c34439435d8f3a291c427416982d222fa125c24b0b050a6e3018c4a851f2f3424641d389e20cba0c7c16b09fd05b62e28b6e826304c40168633101100b60b6819f005904ee26f861d0a2e04ec1d984a682db0a6c098802d02da1944187818f03a60d646ab828e82db19440988bef109e05b40688e6511f5063e264884f06ca063a14dc13102d2313c1b1884e83a72b74416402d8ca204c4016867d148e2fbc427836f037622c4305862d063a0a6c0e980571a96084c1438b3883a714140e9429b8a0a178c0e9c5b11cea18947078872805b04c40b4835d058219f409b83611932180c6258da902ae048c63982f305ee15cc016829b03a617cc34d864700e519f65f7879c86bb0d740dd8c4f11610d76627879c82d32fbc4644131826205a41ae818d10110d760cf87b682d304c40b4867d061e0d740cf868198ca20e233ec35d18a6067c421435d833e213a147cc6310fd05a609881690ca106d61a3828e82d305a40da830f02ce0d7c71a8c63116e39946ab887e836b0c3c458835d00ae0d241888057050e22c44398577036a222a1aec2330bd6388c1888872831f063c66980cb01a2129447d861717ca15d447841698cfa05a41af8bd718da355c4338e75110905a633e835d02d119f65e588c882d304e444e41318ca205a409887ff1012068461280e901ba206461280cb051a118c4d28ccd0cf30fc421e41318ca219e433e8131114e237c2828e53111a16c431285eb19a239d443641318cfa237c33c87350e6613e4098467d8cf205a432881a1184a0da406580dd01d219ec61280cb06d2319445b8e8b087a0a341f889a5199919ee45888fb1d2233ca33cc1690f261e7433ac1a106d231943c1427f8e421c94043807f119a03540788469165a09fc55d4671817a31ea335cd85041d05fe20f826082d319440b4817f1012314c3f9417f82fe19ac4648e53110a08cc2f58cd11cea219a335c5050cd6237c729888d0b6233b4312466b98a619aa337c35b05e519ae28287430e8a19ac1b68b37193217ac31282330b56169462c86e705de19b625a885a8cd72f2c427417f8ed21e2c3ce87a318be394c2f582330ef505a633581690fca20243f9860306b62b120b4c66b0cda13e439188c90e3e2274098c345021633cc1be815302fe060c0988135005605a434b466d9a42314c458466b8ed21e2c3ce8e790f05194633588530ca223da335c66b11ca23dc5f788148cd719ac0cf87a08cd720540a7836d02ea240c47b8c5311a2309407480dd1202306445a8129051a118c0858ad4861302141844651902a1944468835f18da318c43b830d116919465eb88148c97053c1c0463b813e0caa31ccda314bd183e68682570de1081614e85150de1043e102810f0ec5181e24486c08017349c1fa800a8a872b1c1698b04818f134c0b080c68a83134c23c8d291ce511ce2398543045e15022a1c543161d002e00580150191161e50e822f142115365b58a81046a2cf22a3c2411699150e239822915f915065a5822716d914de1c18385089a006a28aca2f0a2a14dc114824315e914de580823715d914565178d1104923742289c2091b410ab667c81ca814b0ab42fb80a50bd11446100801d001a140c69a849909a23352286c5091c21142e5a2850b153208ac5a9450b848208a453d42398472142c286822b0e2514362858b4f048229da285c243048a08b4536449584da2c9a23dc4791a1d07b64fd81ed15cd0ace2998607004e0acc2f4440989a6140c1f1cc371c8e30ca1efc10102f50f7600781010d310e9668185868737140c1cd43738aaa337a1b3c2011d3a345a1a5c54b0b050c962da85d6863f11c42d8842e8613135464942ff852a32ec72b8cb706f5087610f8ce3043a05e427942f1907a0bc41b08367108d0bc673b883e85df087435b821e85ab11240ce42c589121f2215fc5031c110a861b686ec853f14ec0fb89fc8513119c3b542738a323642134c5050861092e3a685888423002c61542058226042c3ce4201801a328a0fec143182a0c2a0efc3b702c907560af80a8838b0d84179410f821e2022046c08d0615070e2a48547186506ee27c8858836f06d41098aee81ef0d5c3e6408d862201a202fc47f159900ce07b84b3011a016402f80330c3e) (ReplayFast.packedGroup 6 0x12f2175c00300e50b1604582c485b306d412b42c5878a101429c8d7084ef09dc3fb83610fd509de1ab835b0fd106d62c9862f034f198c11141a58a5e13ca09ac5f115c104ce23683f51c9e1eea097cb2904ee2ce207dc0fb1a69001e0da8133036a053c0d08135034e394c097800717de314c440830d091104be729836d02ea0da400381b50912079459b81a519c611ec0988cef021a131463b812f02a60e1c2b785750649069630181a4834f04d41628007034e2f6471c42c5800e069c5ec8c5b111d069e72981a6850b12d42598b54834f0da40038c53110d069600381b5026e32cc1ad813105e611ec14b8ce3066504d609a800718ca394c412413598ca001c09a82c5186904d6003836d02ea2b6c57c8c65000e06d40d28347054221e414b8134834b0df4142800718aa21e209ac603026e19ba003c1b5029e001c0d040d380fe39ac34d4007851a0b6465785b506c60de41ae823303120bac0da837d0676310c212813119de043460985ed0bde31dc26284a3026a054c744857106fe00c403986410c8619a431f8683034a2f4c5ac85d713d6167c0d3800701a510962da836910ae16742ea85d70aee119c186886a86f30a3416c8caf02960dbc3058e5f06c60aa41b481b506f204c460985eb04660df419d873911ce129c474845d09822ffc212819c89830da42da859d0ba615dc186886e884b032c31b437985b232bc0a5836f0c16397c1b182a906d20df419d88570b3a17f411985b50e72239c2eb84a70cf90d8e16c81b5029e0d8c65785b506f23194212813119de043460985ed18ee30c426284a5026a054c2b787030e020e1c1e480311a7232ec039806f0ae20a3418f83e90c86228c22b859f0bad109616c814b06c60dbc65785b5036a053c1bc8c650c16397c212828d06fa0cec62187051142339c6eb858b114622941d6887c884b140c23c82d902960dbc65781b5029e0de40ce80e11af211242d8825c86c706d40a782d9195e0d8c1bcc14b06de182c72f8175184a0cbc59b80dd01aa039406c831b055e086400d87210b790dde4ff825c83af075c10742d997de0b621aec1b5068b17ac2fe835102610c96037842485b30d7411281b5029e0b641a2828d06f60d4c1bb8325026233bc0868c77098a04d40a98e890ade15d40378861037a06e4563820f1aaa34ea192c5fd10ae08cc2ce85ad0b4e22f4388832486ef0d1414681b506f60d4c1bc814f06ee04c4677810d18ee131409781531d1215bc2ba838700de0684212c17510b635a407483e90cd621921bbce550bfa215c119859d0b5a169c1bb86e510823164192c467064a18b21bbc52d08490b661ae81b518a61ca439388c1051a0de4422836d05421094098810d182617ac11988d30982233c1bb84e9187a235422e84df025e216c07482d915a9137e62881b486ef08cc59b8219054217dc31285ad18b20ddc16c8952884b17dc23c85fd0a06215c34e82330b5a18241bb4379826606d21bbc70f1c5d0d7621281b4868b0d6c0da815700de133c640856f026e180c0a782f703a21d3c18c42ff87ea11b469386da836b06340da82ff06260d7217fc1b506ba0c3c1a2834709120a341bd835b0cea16a440f8e2305fe17ac233823310810d162d4837706b631bc40f41b5831a0a340da42c586760d1c43d41b598f206d42d484df06f220ca0dac18d068a0d741888c650b520d1471585b50cea20740da85771c460b140b485eb046620da1a2c18d186a0d142d48c53106119d60c68c35068a16a41ae883b061e0c4c33a47238ade185a34bc6970b7919d6422867510451c7e2f582328d4f20ac09846a599aa09820e1c1c30b0516a60cf835c86c70a342d4837c86bb394c1b1835d09120c341468c790ee90d8e1ae8c530eed0d760d0835d195e0dbc305814b1cbe1c7c3528c3506760d8c35382a9094e1e4423182ff061a1dc238fc1a10d4a1e5419d835d06de21521aec6a518a60d72352c1a105422cdc10b86a506d2309471580d901ba039418d801b17e2157438946a58e3e1c8c629828d0d4a132415082ab02ea0db46b48b37042e369418c8e75037a01fc3c4820f08ce15bc392c617190a1762391cc530f191c7e1468c790e3e0dea390c027037e2f842ae820e8e3f0d6c3be471999ea0cc2361c4f10d8514de29b8d30863f031418f43018a720c0214fc02f053d131627e84c48dc714ec37147139a923a62361c4ed0d8507c603781f08e1f335c61f46ed8386160236dc67101e51ade08d8cbc877718341dd46a18a6a17e41cf86308d3b2f5442b469b9b8a03ca34cc59b1d2a13a43508c3a8d2f12345f6468d8a5e2fb2340c04f07d119f622e88e88cf7113c00d437586be0dd22d7c4ef033916a619d834511510e562d4842f08620e54653406b897a15ac03545a98b5e16a233ac35b18d917de2fb8db48be7052c1b7860b05b20c2a295c01b1d3e30f426b451781ba34bc61e44bb987e0db425d885a866b0db40ba8334827b005c09e889889ff09646fe825c89bf0cec1a2883285071494141436386760d143bf435d97de1e12141c52b0b79034e069828284ff037434e424b8af217620e2c5b7087105a614684670bb104c60988169038a314c0cf818d108507160e2813102d2067c187868080db036403641c5831a04c60b488ff0262067c4278e0311f62f2c46481c51c5616d42dd827f11e2))))) (q (q (q (ReplayFast.packedGroup 6 0x175464c8da9196604142f588b1000e385c2688503187500b600380ab0f021c1c384814b06de32bc2da802d115e03745ef819d09e205cc61e89ff115611a40388e1d1886217c2ce82871c02015c0df8298805b02ac003889f015632bc2da860b06de052c00387070e12118c01688ad031e346c66086bf13d6015c06588ab19760eb45ef819d10be162c03b84ef02e61acc09484bd004e034c6e283d7037e0142016c0ab195e16d4003878109961c1c3848505005a0424652831a8213118c70b88ab0ba60ebc21c859d079a0fc41c38740805b1004098802d06a21c7c2f140cd8a0a09fc25887ba815702ac0c180cd068a08cc088813119660422088c5f706da05d46d2852d022104260c180ab019a05d46d2836d068a08cc59b8219042e0a8415583691ad217dc0038717118a0424098811188f61a7436186090b7630fa084c0070e2e36940868499197e01fc4618cdd0cd5033600384c90d5e1aac055817503060da43c3860306da0a8459b8d690556085c638877300fe3ab433540ab8306001c0a980ab0f1e22ec26581370c06326468e85eb020a36a40ab856f00de033414b82f518d607443a78868819b386c17440ab8306054c0b580ab022204c42fe88570a0611e406681090631044627c800706a204342628181196617ac0518233118a10142018499037a37a463e85a7000e043465f88c30446035c46385b719de128c43e4109837a0b62055c0070992054c3c3816b030631c43b981bd01561e7423c85fd0a06215c16c80cd8146398c2d940ab800e060c0a98787099231c43b98e750f3206f4301816b0a0e31243cb828509f2060c23384e118fa186c00386ad0d5205ac3178c3d0f3616dc31b887d019a128c1d88109015616742d082610276028c0888be88157186c27084db081602ac1c5813a8213042407c428589ca14341f88c3d0f35054e0a980070f1e0a9c14288df021a3a241868868854f001c2f585fd06a2237a0a9c40f068a054c142c18304660dbc305862d0b6a052c72f82a908f2140c42b81b50b3a0a1434e85670be60c2c16b85b304ad0a16003851f11da387439d4153881e0d141b7814b0c16397c316816b0552060c098810d030213140518387070a054c5ea8bff0509054e1b7814b0c16397c2b385650be60c2c16b82a702a601bc028806d0be10e161c2852a881f001c357836f0296182c72f862d0552060c20785eb0bf6187c3108cd70f3611ac2fe879c88d7001c26484f90d5a1aa431685b502d6060c23a8c03090a0444084838708d61e641c586370d7e332c43e80cd019e184430d861d0ab111ae062843309e20a12207c36f0c1618b42da814b04661e642338389033a2ffc2ce85d705160c343b943898196037468d879a86ef197c3524285833a18b406a83768307060c1b48175000e015c27c8b3719c611ec0988285199a0e2420784670b4602b420884e30301103e0038cb311890e26003879908ce168c056840f165e0e243cd8c3d0f2d0a161b682848307001c02b861503060a1c23583410bd911ae003846b117623646598683024517b60038057050e17b4109813110ae10d459c4183861a060a30ac00700ae1e3c1a083968933001c74488628307060c1bec3690631060e18c836f000e015c1be8183068221a47448071020a043433e88d883070df40038057195e16d46a5818310d218ec30a418389f205ac0c7802d030a060c2fe80a3020a3434604849886fb001c02b878f050e0d041098b3906fa352c5b9437d86fa338459c4509894a3aaa1becb6905022ada0b7c37d1a6503e60b780f8805700ac2ee414d829a39aa1d0c5f90741102609084088277142409d43679d4a0d9a33ac51b0d3101de03b8c8287bb00741ee4025800e009209ec47f027914c602f868c856714c415943a18742126231dc67b08d22362235ccfd188622ec2da8cae872f05ac27c805704260a1c0c781850f32028c28283970f2e19d473e879b0b3a390a1cbc63b00ae0a1c35586af08e211ac3cd85b70bae16742188363085e0fc460283f9072e10f45b08145019618ac0ce4683820a19f620381308cf7118c23388dd188e236a33ac2870b6e310a337c6e1000e1d22334c8cb000e1fd214cc0c104b503e614c80f88c83214400387b88c7f2b5c5c18483172d18ee23484630f2e311c3cd45f187de0354013402d805a17b60b586a28bab226c09187808b531464685459f909e001c3db4571800e1eb2297c849000e1ec226fc51b1a5513067158c250b6a2252259c603191112560988808860b00bc0fb83cb1b2a0a7a133c26709290bce18282f2855b164c12885510559129e0cb81a0860300c4180437f86fe1b7a24acba3146a0f245ce44258bd22f521c1c22b15210dfe003874686fb0e0c1c2867a86f3164c10e435d800e23f211ec96b134208f4497433b86ba2682118ca55151e120c54c41ff96162d1c1188a8c834707fc0d1427986762bdc50e81f716dd087e112821e80bb017434740b5816a09e20e4c1c9038e146c67c436389d6331a133c267173e0f2c5194267878a0f1c51b4263895a32c20d3c09f0c76069a05cc145033902d605a8ab304c62aba05ac2670929000605a800101710d76019892e868f27044dc848312a90cee19d89f903f22c4219dc1f503e628da192c3c3074d02c6015808b14ce38540584307805e345414f42f3860e) (ReplayFast.packedGroup 6 0x96c0358a5b022200a4080c65b06a2001c17a409788f2134c69b80670a061c3408f8013013a023431580971b8e081431883cf0c16050c6eb806101e5004e046862b06d6182c033839909a61c3408f801308f234dc23d862f020218d41fe82050a6a0be42f441118222054608d845d027b0d7440d411b91f2001c40b411188c604442338103800e204a080c14302360be4081408d8c16019c71881431bae1c3408f80130a0611e474d86970c16019c0a18dd71d36047c09085030b7a14c4046406789a61c3408f80130242140c23c8d3702861bb403383bd1b5e04f40a885b50c56110422284f3011a07fc080815683ff11e428184f30242046c7578dc7013a302c6f886310a3a07fc34f408d8242182c0a184d308f202320ffc1210a0610c41cf859d0442102415f8007051a0e241c5839708d21fe429787d106b207fa1cbc0070f721f641af81fe8717298c5d185750fa10e265ec82d908d2175a16cc0070ff20cdc3f042bf80ae298c15f81ff067a1f7c2f1889e857f07f423488d906ca21220fec8e106ca21420a8c0670e1a11e42698d370026047c1de81510a0607f408d80270a6e0fec279809d040a18c46f9801308f2134c69b8067077a1c3408f81fd0236009c28183fb09e6027431282058bf217d430f84170a6907f603384d3002605442818e8711210546009847909a634dc1de8daf023e140c386844b088e1c2c6b5809709220afc44885f50c3e399429a821b0b3504f6657836f18360fba033c11f024211e42698d370c1604f41e0806702a230941b781fd02be055e605849082a3182c26984791a6e047c1e086910286305428186ed0242054471585bd17e20c440ab858f04b608120a8c47909a634dc08f83c1002a182c09e870d0a0605ec23d862f02a20b641ff86a108f2134c69b811f07820054305813d02f611ec317850302a20b641ff85f50c6203d431242d988f6182c26984791a6e047c1e086910286140c376801307ee308c33a83111ada070c2a082d8870b140c70341c38242140c188825b038609621bbc747005a1b4a0e1c15f03850c0e38380070d89070e30f849082af0484281831104b6047c0a184d30d6a0c0c12c815705fa16b42d381c31b9614d40d68355053a021406343038d6a047c28181af0e1a0d245ea8e8c85fb0c0c17e832c86ab1bd400386bc869306bc67a433186620be4199433d86920cf41a187f68443140c30f85b1074e18c210cc0bd07f209a20b0c821000e1e9208fc14309a611e42b58311023e1024306814309a611e464a8d03097a0efc0b085eb0432088452f84890de238cc3e842218432004c08f831108f2134c0a18d030c1a12f41df8409077614a429385230a062f1c2a080270d6e046c11084930a2a107c24486f10faa125c23187d88433047c188847909a6050c64a8d030c1a12f41df861f02c3102428c850308f21244318811b02c21a7c14e86f10432109c1bc860e843314a4293867114bd047e009847909a6050c30684bd077e047c29485270a46086413082590126009c35b8d6486a31f0c19b87c085eb0cfc43442198242140c188825a83e302ac5c38b8f0b822e42055c0ab0b9617145ca40ab81562e220f4ca0f0b92173c5e241818b8e17445e1411f8b62004c0a184d30a0611e408f82530c3e18c464a8e18823f187c2d8814309a6140c23c84910c6232540c040138026050c23c84d30c1a12f42b285031a52351408f849105ea003430f852304be38ac111401389a600440098503023e12442fa82f517aa0862014c1f103d219cc01442f5823e0e842818e6108f2050c2698311074a12446a28d290d260b6630f84790c1601ac1aa42b5845229442418a70855f090411a8acf09062cf2155c23516750aa631c8514854f29946d18af28533152c5fe42978a0218c2125c28b04950a162348e1c84b7134c6138d451bb218c210ccd451a5209820eec4cf1801076e2e58b6e80fb01f46ef418f891a009c19782b50e3106162468330830715942c54181809a0dda0bfc2e11ce1055e2d884ff0465008620e817e802f07740ed8525002e0aea00ec021002a003400e8e55122d054e1228b6c82770e2c2f784f48223119c231873f18ea23d2084ce67195d00b60cf802c81a7162426a8b98815716fc5c5407197be0af2016c0ab062e00b4055800702960dbc3058caf1cbe16d40388175184a032c06a80dd00360c6c069810908f6140c1f88595194a31142608bf311dd04260168caf0b6a01c40ba8c2501960374069810b18ba04c2069c0070f36346c3cc882b0f3a11e4280867909e501c665785b50c16052c016800700e2042c0dd8cf3195a32ac25188df0bd611e4281863b17e6236441384d1190e236c4f588dc80e332bc2da860b06de052c01684f9000e1e3c0b5833f10561e74038879b01ba16ec6eb819d0f2e05cc23485751c3a310c0c2839713fe16740518ab517ee096a038c007005a132427c882b0f3a140c0558caf0b6a0dbc0a5860b1cbe118c038819d030a028c0698799198227ac520879681a71abc6738797075e15d434340718d5e16d40a58e5f01960e2418d843f0f3232941d78796805b02ac003878100e202ac0038781195e16d40168c25019603744578d1b115a038406c80e902960db40ba84cb0e0e1c24726843d055e14141f885f1192e0422016c00701561e0401680719136)) (q (ReplayFast.packedGroup 6 0x2841858199833e0c5a097c0cd050600543158077012a066459b862717be0af4050819f03f60c2c18b40a1827e052c18b40958802100c09782a080ef18ac00a80770802141417740778c5600540d580a100ee06640e080950b1e03342de85650ace0e1403640958c56066459b8015012a00b4186827703e20abc5bd822916ad0abe12182ae83e32e6c5a3822d16d1066600a862b014201dc04a81ab033211840468bdf090a0bfc088419987a22cdc01685510c3e1b1c0e585051a8e012c118880915ba1ffa03bc1ab0082051403b80eb03961544046406d828a01b401340a181aa0282035cbb316ee173c2e68bb0802b18ac066828303320eec28280c5035601ac0ff801483330eec1b6811f0c4e0662097cc2510b62f7c25c82bb04fe0a0a071c35b06c2238204ac1ab03e20a0c28286270c560b7c14383bf073e036406a8435080207fc2a882f90ace025424980e3025d02562008095025f04bc24c439f8a0a0e7c177c597080619b4177439f956e2da413e8b3885bf14140d583bb023e06640ff83f5002b27fc3178015001a05cc27984b5060507fe6bc84608333155406281ab02ea0a841cf82df17f615940ff8479033203a425e848b085d0efe1df8b37086a216c2cb84b505dd0efe1df8e7f10151186070808c87eb031403541f188da03741fa827f1a4e12e4315819d09d607c2066c3f508da349c28280cd03e305cc24941e983d2206c230881083d311a4231880e80c307c403085cd03d1028605e8173014112665b48a8d04562d1a249cd1f0356009c1cb804f08590e1617082d70df50b9e667821e844b089417340a7844a029a154c2250551015e1c280568037006c02b4395872a015a0c7c18f00ad12366898056817f02fc02b40218042015a00ec01d00ad0e961d2805686f308941bc4489844a3622242c2251b3d11d611289ee88130894204439f873e015a1ccc39900ad0566112815888d70894739400b844a002a22ec2250a2509ce112827286e708941b9421d844a0872225ce6500ad0c7e18f805687bb08941ee42ef844a0bba223c225105d1116112885c8883089465a443d844a30da21ccc7d00ad10d611286e687170e2c02b4431844a338a212c2251a0d107e73a8056882f08946ee4413844a10d21c4c38900ad0dfe1bf8056881f0894506440b844a365a201c2251a9510061128ca087ff089468443fd844a2be21f7c22514790f8e1128a3e87a3089460442f585ea015a1e0c5a700ad095612a8056837f06fc02b41cf844a073a127c24f00ad094e129805684a3094402b43bf844a2f620dec1bd00ad072e11281ca8437089410d40c9844a0322130c26100ad0ef62d6805684af095c02b40bb8176015a060c0c100ad085e10b8056877716c402b43b182963252062c0c500ad08be02c822f0452089c4b5422f934208bc4b342e785ce0f8a1d7c24315410ad615a82410452276a15ac9dd046a2842157c237167507260e482b50482090c54d8aa30906295a118c50b055e36ec118822b15a2120c5a442b58c7e093437742af855e0ad437741c99b7608c41228adf1742120c5d740a78392029a1d3cba5161e08fc5b643498b2e0afa00dc01b06910e5600d8394831f006c0c740bf803602fa1d2c01b084904ce00d81328743006c6c540b9803602e21cfc01b0e310bfe00d82fe8733006c34e428f80360a3a1cbc01b0ce101de00d807680ff006c03f4145803605120a0c01b02810e2e00d871280f7006c03d4389803637ba1bfc01b1b89051e00d814686bb006c6b54359803612321aac01b19b90d4600d8cd6823b006c08e433580363162181c01b07dd0be600d8bda85eb006c5ea42bf803614d2013c01b004d0a9e67b8a18830b006c0c2425f845227ca12ecb8f16de09345424259962a2c941218b048473150c57b4233897212bc64542219096001c3d94205988a23cc23088fc83ff2f7c61285e4838f006c25e8d8b03322faa0d2c9a31872254a02fc05f0349070e5a0854714e9006600c837f0e0e070c35586d3005a348c37441c380320dfc2648707035606c4369882b0e8607542f58c5f00261c5200fc0070d99006600c831d000e0c0c00f86b906b2070a00fc337000e06b462686c88033071c00381af0046004400f81b100321b3419a86b90272184c0098380838f14cc0d58023002214840d885ff060604ac05441c3800e0c0c5ee86cc835b182c0d681b106de052c18541b7800e1b220c0c1af0356104c686805682af096428a8056823f08cc02b41118a3234f207bc01b035e33c2053c4dd038e011c04640259166001c3f3401b804a006c36786330dad006e053802500361b5c62986cb01ba3092053c0250dae063435d4097851a310a012c0070cde00b437580a7004a025a053c0070cde00b41c086ea812f2f2c38b408d847201ae12e805680cf097c053805780ce001c02b406780ce015c035835f0f4d01ae02b806700d60d6c3e5406b8d822be402b80f700cf308402b4061830207a2014c5a30235004e009860b0286397c1b5802906220d540908303035e06ac0e18061000e12240db872a80c3182c0a18013035e070c18883551cbe0dac0d586c10aee37dc15340298622048418181af067a070c3034013823e0484281847909a634dc305814300ce375c046836b06de18ac00980971d5e124424983110eda187c1e88061079e) (q (ReplayFast.packedGroup 6 0x5bc054828300e1009601284db08d2118c74788aa84ef0eec0628066836306c41ca427590d2001c3e0425989c6136c01688b281c709dc003802d01c60af2111c36d0171063e1118335187d036e06d8ac316e209d45b880db158618ac1388b9a81b703a45d280e1152a063c5d08405085e023404c826116e2081c2e48259050e0a2c1468bad175221c46bc82bf0aba18ac2a582cb01b50afe070808d16e218ac5f082bf1735063e070808d013209845d28b71040e013c2ab85c904b22eb45d4855d080235e45f8862b01b7036c0c74447800e203213ac27517590afe1358b328427084c1438b3908262dc214bc447175d02460498091045e106a0a0c47d045e06bc2c982be8257134c6948140824b049414b812a83ff00d40ff40a18a0a02820b6cb6d02da2dca24cc4ad0f9d092656b8ad304922b1a166c56102c907ce09882cd0b3e04e440441e783e6079c50541eb83d62cc2199c5bf16e60934199444796ea091454c44298bea17e415f43a78482279211bc243049a277211acb3f046e2db2047c08f01b2009a0edc2350b9e076a11acba30b9a2db2080c101156208d455b439f8a1608ac2e3824116a1070e0e184e4872b0ba400c427f8852109c61984ab04fd0b7616e8e6e85571264155850686b7187c13042598b9617445b8423f9bda0964124823f16e90c8e29e83230b9a170c5dc432386462eda1a6c9ff0c590d1e1ab801483af01fc0eb433b822604c2199c5bf15110c8e2e38bba862b1d8c016879e83e30dbc0f8405181820142185c64108ce088217fc80909f62012038cc2500e107c60a581f0859b04c43f942cb81820d6a137c5cf0b922eb411d8b2284ab0dcc046409d813a2fd2123c147061508f661182c8802306c40088023073d08361a98e9b05e106d612b81b504c1082e00181b880eb01d44fc8a07058e27da03ac07514620b44516407585860b2c51d402f805e01d46b74207835606bc0ab41ef874e0d34121823b163d078e26b850c8083010434041e185fe21d20d2c093019104065268a4f0452292a05bc4ff047a0904123896680b3124c01dc5970b1e055a019c03308f211f46a6403388f200ec44b810104120f44027871b05c20b5c062803b07a2069402c83d908f2013c44b8557035611f427381e3072a0cec3a88563016e00cc494826f126d02de4cf8953125a26ac2c680b6834b093c12881e28203040423c803b112e0f4425884a908e237fa080c4790076047c44b403b82020b8401d40af815e24bc49a8243125902be05781ef134102be120824d135100ee08082e3007603bc0d5847f096212a41f383e5081601e41bf403b820209541e181ab096212a40d283eb062a00ec49681e10ea2358432c89368077081c19d82c108f200cc4a989a3007605f4345865d10120b3432b86550ffe18f419c8005015d081e49c80331359069608081e10416081c0d2820d006624e2103c33b08f2202410387ff067206f41288059064614741a3420789de1544020820705ae072c1288332859b0c744d68953134600ec34282b7059a0d1e16b899e84170404105820d08f204c2106c1a50066083218ac101068e083418a8100868f24e418ac0330349083649284831261082e4b0893902fa2702080c4b1095204041058ae48203040425484b107d6152c1f386770a26073c1068446820312a425883eb0cee144c277847904121bdc28a8251062a0cc428c851f068e0a2c080451f8262147671e88088a3311e44a989a1125a06944d682d302fa1f9228ac4a909620fac37b81e08a27340425884a90a260fac2a5847908fa17fc0f04513896212a410580ed07c910b602c842d125e08a4496442d846a08ac4d0425588e213b425884e7095210ac21683e707ca102c12a44ff89fe08f20e1c1c3046a08ac5b744d78a9a08ac1208b488557135c155450d8a9a08a453844e594ea1394549450b8a1608a454985c7152d142e53c85c714e9141e24c84d714fd13fe496823b124d0e0e5a5838316d9097e1df823b04be27d226bc241045229ba0acc6231846106c164405d80f2135c02e40a188620564050421b88620cac10d44e584522a1210dc4310cc6086a271c4db0fbd05660ac800d1b81138622d8c9089bb164c16444db800e136c0c687a889b7001c26d8c530fb5136e26e83fd09b513760cf8caf06de136c6128b37054212e400e80dd01b22fc42ae838b0635136e3198094899f0d5c1bd41bf837e009a25cc0e51849124e6b2815687fb06b41fe4485807a38ea177c1af05dd10d6686825687bb11fc1ee426194be0982201c0bb02390fd64778007101d0efe2c389f4873f049c174438582621ffa1b0c36112ce25cc121896a86c30d8411d824913510d864de823f13410d6e0df8260869b0d345c4434f86360a9418c4349869e0d6c1a489f486b708fc12189f8869f289c501823b14710d361248afc8693092450e4341953a090c541433d877610ba17fc02d0f850bbe2ae834885bf0cf404a834106721f7a15ec8cb005a1faa157c44501e5081658d83c9140907fe68a89fc802f0bec00b41f18c160c2a097c15f0341040e2338463020604ba0f4c205000e07a2097c46708c623d2066c0070fd1028621e8432812b1f74003889e80ef0d3c003834c802b23840038800801f00543158077012a2cdc31381ab019a0a0c09781ff082e0be40078567057a) (ReplayFast.packedGroup 6 0x9d42e6840114fa2adc0588313005a06820d1c063032f023406d80f3080209f205ac06304c2197c3298501087a01ec630809b812e0682031c1b3086a018c05a8da7016a008c0d9809b038609dc15283c9045502d60d9806308e210d42a884410136070c1cf827b03f615dc07e409b80c603a4031809b036610d40d183d907c2188c1128297085a308c30f858f07aa02d46578b37032e038c15540b5885a10d40c081a10e3a36f40f982af0462012c1ac409b80c603a40d984350b0a02d2031c063036610d404d820907a1026e04d81b30562008c03180d3886a10b4079823301a608241a5843481a715f42ae855f01a6066c31642b18706046415283c70457277c1158a12854b2a3c1158b488137018c20780630366082421a406381e606cc21a842d0302099c027843d054a197c44b849909a2018c203835d023a026c23d42a584ce06cc21a80f5054a03cc0ca843504ce10f41e8830d055f0bc41b882aa854b099c0d98435087a070c1c185d102da0b5c315832c83670abc0d982a508421074238802306f224444dc83c913750a966b082998c4602da0d9c5930366008c15782978a8a11c416441b38a8a164c0c083c3088a03cc1648505082a0a5c19a85810aba158c316841303660caa14bc5930a8a0b2428289a1043909d613a8b730b9a2eaa13bca1d04ee2dba122ca1d048a277a13dcb29167209ec5b9417f85c605fa147c261140210d213fc54509b909f613f85cf04f909fe5b685c3174d09f62e08b72834b06940ab427787922daa13ac5c30b7e2dba133c3e904ce008a10ac2d104290996218842a816f10d405b837884bf0c640de8316848f0ed40114213904e008a107c1bd041d080e42680070f6907f622d8be680cb182c715836b08ee0a9460e84f102f20a3c5e6824700ca2f82007c60b06de32bc00781fd02e60d3400541fd82960dbc0ce8d7901c210d20f8c765000e1e620f4c31d092507861df825f13f2089c50941d9853a075e10780fc81eb03d40e0c4790066194a0d8c085004506661f4802283231ff400388dc830b182c0a58c8681130224011417b86be034423181910dfa38d20b0c1671d06062a0a9c4fd09020cec6d641098b3a023206ac2d703e1025e06a809702c2008a04bccaf004615d404b815303d234fc305836f02960c7408485b501d235e42ec8bb104ca2d720a9ccaf004615d404b831d0b7216ec0a9860b06de052c18e80dd021306740b9834d0211054e14c8e130925042655a8b7902122b0413e8b4c82130c845a040d581aa025c18e83471841035606a802308d215d462486010c5a16d470540d586a6308204bc109012e0354003802305361fd2084c10901aa008c6128e2b0aea0a3407480dd03d234fc5c340978212035401181530b6a025a0a9c36d0c5a1804624410981aa001c011801518920a3430181090fd103560a9819f062a008c06a80dd184a33f415e40d5804605ec0cf82a105360af461283fd024a12e469f80d501b20e2a0bdccaf02c30a6c15e41538fee00b400a41338b6e117c1254127851603f2011c023024e063429741278046001c146813301ba049c0a94133804604cc0038161184a1fe416c8c5a82c3008c146800702a72cac3f641338046001c1468c5306f61fb41ab83690ff1008e40181331186054c01183810a5d054e00988f110560c3c45541339006008c5e5852e824f001c1fa81e9024e1fe40ba84c107fa0da459b8e2b07e20fcc5f8880d023e11ec2d4412783d232bc2da8e5701fa316c18e830d05b103f607e8127031a0582093c0fd000e049c0cf875c824f03f4146814f024a133c13a40fd8f86049c3b9813301fa0c3c42f882b002621ca099c7c303c22f2c410412783c2192c4104125869e0a8208ccb6d143a0f1c5b540fd8f7e001c43140c3900a00b408d40a1868e07f2048c8ed08ce11a4223407b81220d6c03d83d10a0a187c218843280f702443108431014217f40e0861f00f502a612e8333150d028605080918c3e0232047caa31516090c14b407f8146098203dc4331c4e330a038c241048a036a022c237144d0096012804502a62a42022c24d0681009606d8b8904822a72008ca93048a0972005c1570b56009413b861f001610d42118427018602f40388045104e0fa404280790022009a022c277004a055c2d5861f086a1414022407188fe023c0ac4045817a030c21180e1045e11cc0ac808f008a067c0cb81e9084609fc008816e808b05ec0f481331d0a18ac72a402391e600b4401400b82ae187c0128277086a08bc03880910186106c011808f072e002c2c48e1300fe07642b0806d1afd002e30f80c30046023c1cb800b084e1694413807b008a0ba4054834f0dfe0c64657817a815301e431a835504060c342fb806d06e236da047c0fd011d01ee03d8119011f0f741744023804637dc6fc81b105ca0c4c0934071886a108c0ab4025803209dc282843502ae024411784230b4a16ac239833500e2023c30f80a901c20092054c0c3084e106c00c818502f6049409980a90652350415d418587ba03f4054408f803210d413b81570122030c03885a50b560cd4117841b011e0dac715832d030a05dc15882f90aca15740eb81650635023e0ab859d05be3abc1ef861f0152084c04a4071886a055c13b822f0836108c00c817103320dbc65782590c3e067c061864d011e)))) (q (q (ReplayFast.packedGroup 6 0x140c06340318c1612f2012c02500de00946b183911bb60f6c1e980310082021c18c4041880e134423c800b061a0bcc07e8079008204740488496808306bc07582568063376c1e9804300160ef46ae83910c3e00642688479001630ec18b83890a220e84097402981f639c2012c65f112e010c2ab8d5d010e05fc0e6400b806200a4020843507a2002c20580250b1237d4207829701a500a60148025006202dc01282ad0083002c1048025053200c6005845d004a010413980250016384c012800b006215f43638119081d00c6005845d0062010608c8024806300940058545006200cc0a0403181c20094005847517c603bc2a28029178e0104696804704fe02a4239400b804a00c4077800b084e01240d48041805211aa005c03101d6002c077803b04520fa401180250082011402583c719ee2d72025ccf716b50116075800b04520a9a020c0eb001608a407783e9004601041e283cb19ee2852020c0eb01de33dc50b403b87d2008c01d804100da288a020c3c50796288201dc3e9008a008a018c031005202dc0124031804a154401d8139004a187c005803b00661544014804101d211c42208d6105920ad461180651ab2078c01881c307860e7c080805500e2012c11883010cba19242bb807280e3154420b81cb0c5a0c4c2534065804a11c46b08033005215441648c230b22060402780ed079e0f5c21e81210342129c0e381750556182c0714041804a00ec0198551005201041f480f3082e072c03280f5047901960ca8d7e8077008c2ba803a808b2e1c0228a248077009401d800b038600940148065048224cc1bc4065804a00a44d38378808b0f1c5c0403b8aa204b404d4025816200a401d802504c20ffc04680af008a10941cd8ccf0439011601d826105c602c2012c03b04c2019404680af0046197c0388025015a00a426f821c804b0f141e4802501e20114005406580f600ee01d815701620b8c12a403b811e31a401d82e306e500ee0778065011e02f463480ef01921064053803b07260b9a064c029011e03bc132408f81d6002c0778029011e035c0498d5f01920fbc312803b0692012406d83c700460e6c17340d782ae011c06480ef011e024604880d7020504e60438488825b020c24440ed883a305a061c4b50b5d02c6014862480e302c4061807116d502b612e8071075e2a4a014c505005202b40484045808a08dc1d340c3816201c41268b82815b188c282802908ae13a4081888318fe100423040a988ae110422881028123008c0488465023500a601480a30c46098405480f10052188c31085030a0a225c00580ad048209345cb8b8315ae05f4169853f09c60b5c5b340ad8a0a00a40768007015a030c09740ed801600a43118621048209345cb850305ba2d9c16382e109c502a6311802901460092014c5050052188c05480ed011f023c09640a98c461414014800b01de023e0f78d5f0272090c5af40298152140c282862304c2188444b808f01620a1c54380290b46030c11088050ca2120c6bb40b195022a6c1218a8e815302a4311800702aa07bc01d80ed0162138a0aac2930a0a357c0778139846a2d7a054c505052602a40148623150d02a6054800702a902a60038505034602a40d0822102ba002c1a1833909c61fec0d281390fdd0696275847682ab069425f81a3020a140c282819f025202a40f881550fde0da456e87fa834b140c0d18105034a202428280a90ca1069600388ff005a35dc2cf41a38a0614140d18651034a2024054c5a3052637242ed85b50ade188c05441a58a0604c20d1c6210a0614143118261112e07220cbca4904da2962058c3430161056626a802282a315842ae8452816b1eac003883e814b065c003875a80df03ac130403b84c200ec075834880cb055c13083e300c100ee037800b04c2215c01d802300ca036c1e381a303dd019605a8cc518d100ee154815704c2024c42b8361040e00ec02480c908e21414634841903de0cac2f58ccd00ca0f8c0f9826f0c5a130c05586010c2100ee154815704c2024c037836102b20fbc05281a307d200ec2fd82ef04c618b4310821a807701bc00582a902b2068c1f4815704c2024c1f780a501b6215c103823f1ca206940cf80e102a212ec01d8354834b06840f98313090603f41488248834703bc130415988e2055c282826482a30aa41be81a081b736fc1218dbf04762c62036cb7f07922e1a008c1730c6a01b2005c01101b6002c02484270756371c064406387d6008a005c01101de099c22e8011001603bc133400b81b6004467b80db0a8a0044117800b02b211d427880ef001611cc03180231106040e0818150823333dc0054063823207842398063078e089c5864197862a1dba06dc01101b602c40ed827d07c6004422e8156825b036c5b681ef045a357c5a540b58092197c0d240b181de0042053c4df043d018e5a483c716950046031801100f701ec6344011814e025c03180db0b4600a40088261044206842048651016220145df812d115a041417181c88163018c06d85a306ea0882053c063032e018c13080b1014e02c4237806304c2023406d820904ea165c10f8111001a073a058c47100c6036c2d180b10ca2004413082e304c20b840e440b1802213442fe8e968023018c06d824504c202341e8843d03ca02d41e181a308e20f6400880290b46) (ReplayFast.packedGroup 6 0x8a040c471004501f6237802280f702040114079879e008a038c087004501b62be802280d70e7401140678afe008a032c3d70045018603c802280bb134401140578772008a003c8c5000e1fba028c787000e1d7a025c8db000e1fea022c78f000e1d82021c0cd117501062b8884680671e6c00387668063231c00387f0805306dc38a401f803e1caa007c007006200a40218835001e01040228851108e06ec009876e801f01140058007006200a4374800f0406010435a8032808b00c4014859f000e00c40148043106a044c62e8850808700a402281a08067015c1a88e2a806301041c08013000e00c447f8033105622ca019c045070100c60058031089601041c080130262010c415803306ca142466940338082001c0198467008a025471585b50bb20a2c18880fc808b0c3c0204033861e22b2018c00f000e192c3cd800f000e010400988fb061e20ac457402f830a025a016c4b11bf500a60168041001e04f4008c36f0296145c04b400f801e118c0168031002208842db89eb075a012c01180410c16001c0d081430b1604c4415830f1069004621b8011050604440078031005a001c020800b0776031463485eb00521dbc00981310bfe13d420f838701fa019419e40298bd600b40038345087620d2008c029001e00c401684630b6e0684003802d008238ac423800b0022004c01181310496054c07e841f106900a6007802d0062118c2db82210096346c06789eb075a002c011802d008206840a780130e3a02140988921006625d409d802f051626aa008c00b005a11c418f80c5174e2a7c414838702fa121c2cf400f808a00540038747086e010430580610296003c04b836f033e32bc18a81110506004412c810b067e00a409881290bfe04d2014c00b08f2140c26c858b09a20b542b2817302e22fc439b802706fe35140334011886e01040308caf0506025c0a5860b0016001c3a380110262060c1cc4011800e0184020819f062a1d1c1b780970296182c240806b0196030c262801100ba02041814011808201841b7814b00d6032c0ce84eb000e1d1c21b8caf0506067c18a809700160e1c0088567005217ac609401186de052c0ce8bdf002203542f9805080d7001c0308041008a003c31b88f880c3011400a816b000e21440508d7c808b002c21b8041000e38ac1b5811105060074022885107020c3c00986a7116501167158c25033e12e41508b3701b20494177838a80830114020806b00c2067c016800719321e7a035c06d0aee03f42b78041008a01ac0cf8097010e002c1de800706ee0f0419a86230c3e00b43cf807111fe11e42688e971876324c616804d003638bc1b38403036901c604b808700160ef4003837707820cd4016882b1166083c0e880710c561a542b381490a2e1cda038c1370c0630fc07182f680d7002c036857701fa15bc0038041012e0114301802d00d6021c0cf820f0f3e074409b8c990bd62ffc6b4835305ed01ae016800704b220ac47f85030c4a17ac64c806a80db010400380451b5201ae0cf8314808301145e5804080c317ac02fc00b023d010602280070c82010402f876f0246326408685eb093a084c2cf405f8c820104022806108e2017a030c0450c82010403086030992020c00580c501e6127430b80230ade1354649807d01be0eec10c406180c21902032c46d08e2080c0998022808301040d0406198e603f2020c641008a010402fc49d0045012e2db8cc080831904110830b09f21354042804b040616dc43e86bf075a126c020872307d501061c38be709c2028c2ce804104c1012e0228309008f15bc73d4045808a001c33482bd09f202d401888c7076a012c46284670c9611bc3c384d5010a0c241f3856f070e010402380cb17c631fc2da83f10ba610342ce807e808f001c15e80b5008e19a2025c0070cd20af405a8031118e01145f280cb0095011602f80b502ce008c00580070cd200c4263864b118e1e1c22588c5008a1294669818b04e20a04702405f800e0af2021c56f0aea010c1c0404b800e011e64e84a5093e1de43c38045800e00c446386170ade15d4021c309004500c623185b701a20582014c00b0089006e02788970aae010432f84d1038206ac005825f00521ad400d82fd066205e41ac814709b1006e0d5800b0036085c0a38c948053002c020825f112e197c02180290c161362014c0250356013c0e088970cbe155c6ae804102fe002c12f8047005239c421485f505ea010c1c38031096e0ed41e7804b01462f1c013838100be1904110820309ee07f202fc1710df62fb45fc862c80970234079809d0b3203dc02f86fb01bd00c62688030808f225c020865f09a207041d881a08053225c02785571aba05fc020865f09a207040d5800b091e08041088029192a0acc022c2f50c49010e0a581a0808300940d5804f0aae070444b865f1aba048412d815f1ce2010435881fb008602340ad85f506220484005809d00962bfc0138061008a006c15c86fb008d01862cb862703be10a2025c04b0c4e11246bc8e3106b1012e2fa800b008a10a400d859908f60654023c20d06e20c8a021c0e1008501161db86090ad9010e0ad812104b607ec73886b10082134418881ab15fe010c214819f01de324c030810317da18ac1ac82f100d5010e26880ef0d11010630f8e70804b00940428025185e)) (q (ReplayFast.packedGroup 6 0xc57e800901d2002c0068afb13ea0f2452e8aa70056193c32280388013000c04a800101e22bf2001c00b04a6000c0008a83001203c44ee40098016000c12980011506003454083c903ee06e402a80e91499000e0058253012a00042b78035001200945b6803b1446003c2a7829f03ee000c33286670cfe191c03980bf00be01dc0268130804b002429d8095001615bc0068025004e003e29d856f0212042c007829d059e0b0c16889ed143628ac07f82fb05b5009e0058009001a022c013803d01d22ae2013c1f7004d00f604580030ade002c004800d007a03a4034403d801606e4013c0e913d1009613c8a1d04ee2dac105810a8013187c29d800b0012022c088810b058207942bd81b1063500260008009156e039c5b640098002009401e853b001203c455d4009806a002c1298095035e039c04c8b8d05a2085400786610006001415b805b00122b5401f802701fe2d8c2f080b1054500f65bf80e7157100062e88001007a002c04a825300a600945408afb0a76018408880e5157101865b582d10c3e2e12029c03d0016094c04a85d10b8a115c2b780f300922a245818a290212000c1824049812a06bc0ec8567030e189c30f82fb015d00f62e885cb007a289c0008b830016013c130804901262c0422b80ab0ade06bc18281d900a61a5401380590c560bec0408078807b174400085cb1706002c027806e807315dc53340018ba2172c22b8039000202ac2008abf020a0f8c54340018072172c2e88539078a0004543824f1602115c055856f070e0664030807101fa35ec0f54039878a14e42e885c50016094c0008a890016094c2e880950a720f140008a5d007a29f4315861f14fe2a2c1688485022e00e2000c405006e0e34607800082670bac085413182620b3c168861f15b104c630f8238825b1324392405f80be0c9204bc05f012d010602f8040818f017c063401b80be006a012c05f0049001e02f80068207017c081410d80be0432094c05f0615049602f8220811b017c046411b80be07c2025c05f009503b602f811a81af06c40d040d580be1bca062ca1f03ce07b205fc0bf01e502de18e80d481630c741474015824a0052051c0b10029016618e8058813f12e400a401d803a005204ec4c10029023e1b48014811b38bc00a408787160052042cc250029020e18e89fe810305dc00a4079865e0052034c9e915720f2455e405f80d2017c171808c80eb058c0d0406980d20274130406980160312032c1590362021a010c55f0b05005e2db80ea801b00840428083009e076402780ef04c20084040807d086a0604074808500f2020c032800d03ca187c0938017008a01a417d85df161101a6311861f013e028430282e901463414097856908f2069c047401783ca0b0400b806900ea035c0fb8966801b008403e804f01de10d45f082610c3e153c0508181001a03f41898045066a18b42ef81d4801b0684010807d009e03bc21a8be104c2188c2a780a101d212ec05b81b5001a11e4076408f818612f40c984f28043013c0778261011e013400680210a9e025c21a80e91bca140c30f849118760684257836d10b5023e2a7808e8193154c06483250bfa0232048c09102da17442e48baa809f013c046801a809f013c00d411f85420052027c04f037a35b402f411d8af22e1a08cc1590341045e332867f06ae01da089c03701f5003e0078d9a8223003c6c6410d801e0bfa085c00f03fd042600783068057003c0154105801e0b12080c00f051100e6007803881f7003c2ee40f7801e1b4a07ac00f022d0006007800081d7003c40340e3801e1daa06fc00f0fd5034e0078762819f003c36a40a9801e1b42053c00f0f5d02460b68ba30b8e2e9a046c0cf013a029c066800b018a023436c8260811b006406780a9013a029c066855307ee0cd41fc850500160314646808d04c203cc317804f01a6122c0488bfb0336074a069c62f09da278c06f82a1028a034a048c15909a6024206bcb6f17260b1c5b240cf819e0202069c4f109da0c9c565862c819f017c2f58e48819b13a431240bf863a123204ac00b04a1023e20e832480af003c405404b801e2012022c00f09c5010e123807d010d010604780250045007e1a8844c802b005400f8469008a132c62585751822128467d83cd020a120c7348384803f03346298043002a011414680cf01a601040a580d70322118c2db85d90c160dbc2b7801f01c601741c28cad1cae025418680fc803f005406b819108c616dc066828d0bae1674069804118a6010c1b7814b019e007c1d6805713d610fc02580cb033a2f7c00580bf06c5038e25e802301ca030a06bc0d301ae010206dc0dd0185035e0668c530022010a069c18d0199033e0668015019e01040bd80d2819f03341468c530086033c06580d58296115c305836f195e06742da80ef02e6175c1a68108819f033c069c07d0321033e31b8081009502a600580c501510116067804481a3091c03e8452819f003c3fb819f031a0102053c00b018a029a066c00f0fed03262a98090818f008c30c8086817b091c22740b7835e063a058c175044502be00583a4815b13dc27040a980160cf2053c09d04d1028e00582f48143002c1e0409d80160eea04dc00b0779025e1e183a281230f0c1d4402387da008a047c3e50045021e1f38022810b0f64011408387b6) (q (ReplayFast.packedGroup 6 0x17ac005862d0b6a000c00780308017002c25684b70019000e0058011000200141a9812d0aea15dc07e80710ade008400185d7075a032c2ce800d17fe12bc0ce81a08027004c0048001000a0d4c09685750052001c6a98c990c021284018862d0b6a0062004c007001e19a2003c011034200540058caf0b6a0dbc00b80fd0002175c2ec859d0ade15d40388007010a007408f40078016016400381bd16d2002402240178022000414581a10aee30a4657400188ae000408140138022008c0528025002600a40198017002a007c1b7809d0036001c06580b716ed007e0088051002a003a009c01101c6131c01180a50aea32040288caf0b6a009a008c023033e190401584c70aea320405a80130b3e007c008402b833e190409481590362002c0148203002a16dc2ec80210ade0eb4006402980fa0002007cb2b001d000e68d8002804f003c0b48002804b04040014023831a003a010c87d0005007e6e98002803718dc001401993d6000a00bc3f30005002619b800e800f0d5c007400586f6003a000c003001e005c2ba84650012001400b80010016006c28d85210a8a152c13081e9017603040514005802e00140034017802e000405e83fb09e2034400f80f300f6006200fc017000202f41fd84f101a2002c0608019801e18ac05c81ad18a600a200bc00f051a0014320800101a216d4123803b03410006007800b000a03741468007048e04a40d0806501c2013c13084350b3a00042ed4007800e00942b784cd0342320418880b4800f003c0018465051a2b22002c007004a091c00281890342056403280410a92038400f4007800a005c1238189000e0464020400780e2002c06082470312019c0d0815900ca001c0708d5d08f2048406880190c4e04ac25e40178006001400580c1031206841888313008a13ec0f98023025e140c0648eb2800b06240028261002e008430f81a10047000c0978311062612440f984fb0089008600b8189000a098404d84350016091c0d0802700da02cc21a82610b26060419a8164802f003c0c480050056098404d80fd0342009412380d70232008c010850f06be0314315801702c900ae03a80f2803705446ad400580360012012c0fd022a00aa002c189034200141238064800b000c0c481a108ca01d400280fd024e00ac4d2854b004900160078209000900ae001800f08ca0a5408e401f9232034200bc4b10df10056146800f8006005c0078465002a03dc0d0836f0296007c6578085018606745ef85b509e205cc66080eb005e020c255824b089e03f407780f1029a002c0df8434803f000c06580dd08b203aa00bc00f002a004c0868011861e0112007c003002a002c02b84f708ce003c25781590232017465780d306de12542da8cad008a023c00880eb07e6346c35f80cb03ba067407e8173037a020c21c400f80ae0054305800f06de32bc0a585b5002e03ac06d802e802f000c2338d1b13d6032c1d680c30979003e001801501ee029c0d08013001e050c0d8824700fa010c69b8e2d018e01ac276801e802b00ac0cf800301be015c00b84c908ce13dc63880fd0016005407580d31932048c2f586250a0612540878483008a2f9c0de807e802f000c2ce800b002a03ac1f9803500ae119c06f84c918e203f40168353002e18dc0e285d30bae09b42b784b3004e034a016c00301be015c264846709ee31c407e859d002a03ac1f98411015a00dc07b80a101360cd400580350056033c054862d0b6a188c4f58d191982174c25183b30196044c045856f0ae6030c3278027011a30342ad80d3071e041c07c401580ae00ac06f80f7007200b42da84c9001631c407e803d002a1674142807100fa05bc06080f2802b037c02b84c9007e00e401a80cd089e005403e403f8bd6317a01ec62b005b00d401c8455005613c42f3802d08a6037c314803d01a633f403e403d806a00ac09f84bd002a056201dc1590006119c674804080730374015403580060eb402b803901d6005c43e402b8056037c01a80eb007300541234035993e029a015c05701be31cc07e800b002a011c0d0802782b2022400640158536037a006c023001a018a001c0030095001e0ac80c68007009c001819f0235000e01380ed029e002c1468b2b000e052c1b7800306f604b41ab856f010a027c08f8015003b007406c80868007115c001810301ba34bc05e4027831a0492012c58300420b32007ce0301d500261468b86800b0a3401d400388ca11a40764001800600240fa853b0b8e002c12980010ade003c07980250dc600d43338647000a04cc0248a44800b000c2e3800b04a603cc000856f000a01245de4005800600242e3800b04a603cc01286e30cca195c29d81f50216001401a80010ade153c06a8097009a1204024809115c60b3c07a40258016094c000856f00922a7a004c009001f15d403881270005002600185c7001602542b780090af6003c0068205004a009c1e48aab0c5609c458b402793ce18ac13889fa804b110c0eb400f8006171c0058253012a00042b7800e8013000c2e3800b04a60254000856f0012003e079804916410026001800b04a60254006807d01d200245f08a09001e279c13689f0801f1b740078aa504d618ac554400f8e5e190c17680fb032d00262e38b1b140a2ab4534803703f21cbc70a80fa8007002c12980950002) (ReplayFast.packedGroup 0 0x15000e0004004800506a604b42b785750aee00a407e80710026))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok20287 : (runProg 6 (evenMask 217) (s20287,get4 s20287 0) p20287).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H4_R1.H2 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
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
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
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
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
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
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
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
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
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
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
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
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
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
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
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
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1524 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1525 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1527 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1533 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1536 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1540 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1541 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1544 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1545 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1583 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1584 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1586 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1589 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1611 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1670 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1748 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1769 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1770 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1773 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1777 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1801 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1802 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1874 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1880 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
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
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1936 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1961 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1983 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1986 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1989 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1992 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2034 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2035 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2038 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2041 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
  have Z2050 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2051 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2052 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2055 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2057 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2061 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2063 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2066 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2088 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 0 [42, 44, 8] (by decide))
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
  have Z2197 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2205 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
  have Z2224 := (m.upC 42 0 [58, 10] (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [43, 40] (by decide))
  have Z2228 := (m.upC 42 1 [43, 34] (by decide))
  have Z2229 := (m.upC 42 1 [43, 58] (by decide))
  have Z2230 := (m.upC 42 1 [43, 10] (by decide))
  have Z2232 := (m.upC 42 1 [40, 34] (by decide))
  have Z2233 := (m.upC 42 1 [40, 58] (by decide))
  have Z2234 := (m.upC 42 1 [40, 10] (by decide))
  have Z2238 := (m.upC 42 1 [34, 58] (by decide))
  have Z2239 := (m.upC 42 1 [34, 10] (by decide))
  have Z2240 := (m.upC 42 1 [58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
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
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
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
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2898 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4081 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4083 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4149 := (m.poolC true [13, 31] [16] 0 0 (by decide))
  have Z4150 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4151 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4329 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4331 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4338 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4425 := (m.poolC true [25, 28] [16] 0 0 (by decide))
  have Z4427 := (m.poolC true [25, 28] [32] 0 0 (by decide))
  have Z4428 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4489 := (m.poolC true [26, 41] [16] 0 0 (by decide))
  have Z4490 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4491 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4529 := (m.poolC true [28, 41] [16] 0 0 (by decide))
  have Z4531 := (m.poolC true [28, 41] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [40] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [40] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 17] [40] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 18] [40] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 30] [40] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 33] [40] 1 0 (by decide))
  have Z6005 := (m.poolC false [3, 39] [40] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6010 := (m.poolC false [3, 51] [40] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 53] [40] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 54] [40] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 57] [40] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 17] [40] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 18] [40] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 33] [40] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 51] [40] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 54] [40] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [40] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 17] [40] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 18] [40] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 30] [40] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 33] [40] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 51] [40] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 57] [40] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 18] [40] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 30] [40] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 33] [40] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 51] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 54] [40] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 57] [40] 1 0 (by decide))
  have Z6294 := (m.poolC false [17, 18] [40] 1 0 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6318 := (m.poolC false [17, 30] [40] 1 0 (by decide))
  have Z6326 := (m.poolC false [17, 39] [40] 1 0 (by decide))
  have Z6330 := (m.poolC false [17, 51] [40] 1 0 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6338 := (m.poolC false [17, 54] [40] 1 0 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6358 := (m.poolC false [18, 24] [40] 1 0 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6370 := (m.poolC false [18, 30] [40] 1 0 (by decide))
  have Z6374 := (m.poolC false [18, 33] [40] 1 0 (by decide))
  have Z6378 := (m.poolC false [18, 39] [40] 1 0 (by decide))
  have Z6382 := (m.poolC false [18, 51] [40] 1 0 (by decide))
  have Z6386 := (m.poolC false [18, 53] [40] 1 0 (by decide))
  have Z6390 := (m.poolC false [18, 54] [40] 1 0 (by decide))
  have Z6394 := (m.poolC false [18, 57] [40] 1 0 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6418 := (m.poolC false [20, 30] [40] 1 0 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 24] [40] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 51] [40] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 54] [40] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6502 := (m.poolC false [24, 30] [40] 1 0 (by decide))
  have Z6514 := (m.poolC false [24, 51] [40] 1 0 (by decide))
  have Z6522 := (m.poolC false [24, 54] [40] 1 0 (by decide))
  have Z6570 := (m.poolC false [29, 30] [40] 1 0 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6590 := (m.poolC false [29, 54] [40] 1 0 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6610 := (m.poolC false [30, 51] [40] 1 0 (by decide))
  have Z6618 := (m.poolC false [30, 54] [40] 1 0 (by decide))
  have Z6634 := (m.poolC false [33, 51] [40] 1 0 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6642 := (m.poolC false [33, 54] [40] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 53] [40] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 54] [40] 1 0 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6678 := (m.poolC false [51, 54] [40] 1 0 (by decide))
  have Z6682 := (m.poolC false [51, 57] [40] 1 0 (by decide))
  have Z6690 := (m.poolC false [53, 54] [40] 1 0 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 17, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 20, 23] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 30, 51] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [30, 39, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [30, 51, 53] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [30, 53, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  intro h16 h23 h28 h56 h60 h64 h72 h78 h80 h87 h88 h92 h94 h112 h120 h124 h128 h176
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u176 := posOk (f:=f) (i:=176) ((endpointIff z 47 (by decide)).mpr h176)
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u96 := (R u128 (R u92 (R u80 Z1670 80) 92) 128)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u127 := (R u128 (R (R (R (R Z3315 u96 96) u112 112) u120 120) u124 124) 128)
  have u126 := (R u128 (R (R (R (R Z3316 u96 96) u112 112) u120 120) u124 124) 128)
  have u206 := (R u176 Z3758 176)
  have u208 := (R u176 Z3759 176)
  have u210 := (R u176 Z3760 176)
  have u213 := (R u176 Z3762 176)
  have u214 := (R u213 Z3763 213)
  have u184 := (R Z3831 u214 214)
  have u209 := (R u210 Z3861 210)
  have u188 := (R Z3863 u214 214)
  have u207 := (R u208 Z3875 208)
  have u205 := (R u206 Z3881 206)
  have u111 := (R u127 (R u109 (R u107 Z2420 107) 109) 127)
  have u125 := (R u127 (R u126 (R u109 Z3134 109) 126) 127)
  have u62 := (R u126 Z3158 126)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3434 u209 209)
  have u142 := (R Z3452 u207 207)
  have u143 := (R Z3460 u205 205)
  have u151 := (R Z3536 u205 205)
  have u155 := (R Z3572 u205 205)
  have u160 := (R Z3618 u214 214)
  have u164 := (R Z3654 u209 209)
  have u166 := (R Z3672 u207 207)
  have u167 := (R Z3680 u205 205)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have good : Claims4 f s20287 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z5143 u78 78) u112 112),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u92 Z1023 92),Z6788,(R u92 Z1023 92),(R u92 Z1023 92)⟩,Z1943,Z2999⟩,⟨⟨(R u72 Z180 72),Z5443,(R u72 Z180 72),(R u72 Z180 72)⟩,⟨(R u23 Z1168 23),(R Z6975 u88 88),(R u23 Z1168 23),(R u23 Z1168 23)⟩,Z2155,Z3603⟩,⟨⟨(R u65 Z449 65),Z5817,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u92 Z1392 92),(R Z7430 u88 88),(R u92 Z1392 92),(R u92 Z1392 92)⟩,(R u109 Z2360 109),Z4425⟩,⟨⟨(R (R Z693 u16 16) u142 142),Z6378,(R (R Z693 u16 16) u142 142),(R (R Z693 u16 16) u142 142)⟩,⟨(R u113 (R u65 Z1714 65) 113),(R Z7668 u88 88),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,(R (R Z2675 u120 120) u124 124),(R Z4981 u96 96)⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z5198 u96 96),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1093,(R Z6822 u88 88),Z1093,Z1093⟩,Z1983,(R u128 (R u126 Z3196 126) 128)⟩,⟨⟨Z244,Z5599,Z244,Z244⟩,⟨Z1278,Z7027,Z1278,Z1278⟩,(R u43 Z2222 43),Z3868⟩,⟨⟨Z501,Z6018,Z501,Z501⟩,⟨Z1468,Z7476,Z1468,Z1468⟩,(R u113 Z2510 113),Z4490⟩,⟨⟨(R (R (R u80 (R Z826 u78 78) 80) u96 96) u112 112),(R (R Z6458 u88 88) u94 94),(R (R (R u80 (R Z826 u78 78) 80) u96 96) u112 112),(R (R (R u80 (R Z826 u78 78) 80) u96 96) u112 112)⟩,⟨Z1777,(R Z7778 u94 94),Z1777,Z1777⟩,(R u56 Z2746 56),Z5030⟩⟩,⟨⟨⟨(R u65 Z64 65),Z5250,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1109,Z6869,Z1109,Z1109⟩,Z2028,Z3351⟩,⟨⟨(R u72 Z285 72),(R Z5658 u112 112),(R u72 Z285 72),(R u72 Z285 72)⟩,⟨Z1307,(R Z7140 u94 94),Z1307,Z1307⟩,(R u43 Z2244 43),(R Z4130 u78 78)⟩,⟨⟨(R u107 Z547 107),Z6118,(R u107 Z547 107),(R u107 Z547 107)⟩,⟨Z1527,(R Z7573 u88 88),Z1527,Z1527⟩,(R u49 Z2531 49),(R Z4564 u96 96)⟩,⟨⟨Z923,(R Z6594 u94 94),Z923,Z923⟩,⟨Z1833,Z7834,Z1833,Z1833⟩,(R u56 Z2843 56),(R Z5077 u78 78)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z5352,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R (R Z1147 u88 88) u94 94),Z6939,(R (R Z1147 u88 88) u94 94),(R (R Z1147 u88 88) u94 94)⟩,(R u56 Z2055 56),Z3488⟩,⟨⟨(R u80 (R u72 Z381 72) 80),(R (R Z5712 u96 96) u112 112),(R u80 (R u72 Z381 72) 80),(R u80 (R u72 Z381 72) 80)⟩,⟨(R u92 Z1347 92),(R Z7263 u94 94),(R u92 Z1347 92),(R u92 Z1347 92)⟩,(R u45 Z2309 45),(R (R Z4172 u78 78) u112 112)⟩,⟨⟨(R u92 Z605 92),Z6226,(R u92 Z605 92),(R u92 Z605 92)⟩,⟨(R u23 Z1583 23),Z7620,(R u23 Z1583 23),(R u23 Z1583 23)⟩,(R u113 Z2604 113),(R Z4910 u78 78)⟩,⟨⟨Z986,Z6724,Z986,Z986⟩,Z1880,(R u49 Z2902 49),(R Z5118 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z5151 u78 78) u96 96),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u92 Z1030 92),(R Z6794 u88 88),(R u92 Z1030 92),(R u92 Z1030 92)⟩,Z1962,(R u127 (R u107 Z3042 107) 127)⟩,⟨⟨Z187,(R Z5454 u96 96),Z187,Z187⟩,⟨(R u23 Z1206 23),(R Z6979 u88 88),(R u23 Z1206 23),(R u23 Z1206 23)⟩,(R Z2178 u170 170),Z3635⟩,⟨⟨Z466,Z5962,Z466,Z466⟩,⟨Z1397,Z7442,Z1397,Z1397⟩,(R u45 (R u43 Z2393 43) 45),(R Z4432 u96 96)⟩,⟨⟨Z724,Z6394,Z724,Z724⟩,⟨Z1742,(R Z7674 u88 88),Z1742,Z1742⟩,(R (R Z2679 u120 120) u124 124),Z4994⟩⟩,⟨⟨⟨Z35,(R Z5212 u96 96),Z35,Z35⟩,⟨Z1097,(R Z6826 u88 88),Z1097,Z1097⟩,Z1989,(R u128 (R u127 Z3244 127) 128)⟩,⟨⟨Z257,(R Z5603 u112 112),Z257,Z257⟩,⟨Z1284,Z7074,Z1284,Z1284⟩,(R u107 Z2226 107),(R Z4081 u96 96)⟩,⟨⟨(R Z508 u78 78),Z6046,(R Z508 u78 78),(R Z508 u78 78)⟩,⟨Z1504,(R (R Z7503 u88 88) u94 94),Z1504,Z1504⟩,(R u113 Z2514 113),(R Z4496 u112 112)⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z6478 u88 88),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1781,(R Z7787 u94 94),Z1781,Z1781⟩,Z2770,(R Z5060 u78 78)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z5268 u96 96),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1113,Z6886,Z1113,Z1113⟩,Z2038,Z3359⟩,⟨⟨(R Z298 u78 78),(R Z5666 u96 96),(R Z298 u78 78),(R Z298 u78 78)⟩,⟨Z1315,Z7191,Z1315,Z1315⟩,(R u60 (R u43 Z2248 43) 60),(R Z4142 u78 78)⟩,⟨⟨(R u107 Z556 107),Z6150,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1536,(R Z7598 u94 94),Z1536,Z1536⟩,(R u113 Z2551 113),(R (R Z4572 u96 96) u112 112)⟩,⟨⟨Z931,Z6638,Z931,Z931⟩,Z1853,(R u56 Z2850 56),(R Z5089 u78 78)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z5363 u96 96),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u23 Z1152 23),Z6943,(R u23 Z1152 23),(R u23 Z1152 23)⟩,(R u56 Z2066 56),Z3498⟩,⟨⟨(R u80 (R u72 Z388 72) 80),(R Z5733 u112 112),(R u80 (R u72 Z388 72) 80),(R u80 (R u72 Z388 72) 80)⟩,⟨(R Z1358 u94 94),Z7405,(R Z1358 u94 94),(R Z1358 u94 94)⟩,(R u109 Z2315 109),(R Z4214 u96 96)⟩,⟨⟨(R u45 Z627 45),Z6306,(R u45 Z627 45),(R u45 Z627 45)⟩,⟨Z1610,(R (R Z7652 u88 88) u94 94),Z1610,Z1610⟩,(R u113 Z2616 113),(R Z4915 u78 78)⟩,⟨⟨Z992,(R Z6736 u88 88),Z992,Z992⟩,Z1886,(R Z2942 u125 125),(R Z5127 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z5160 u78 78) u112 112),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1042,(R Z6806 u88 88),Z1042,Z1042⟩,(R Z1967 u166 166),(R (R (R u60 Z3073 60) u64 64) u188 188)⟩,⟨⟨(R u65 Z225 65),(R Z5464 u96 96),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u56 Z1214 56),(R Z7003 u94 94),(R u56 Z1214 56),(R u56 Z1214 56)⟩,Z2202,Z3756⟩,⟨⟨Z477,(R Z5994 u94 94),Z477,Z477⟩,⟨(R u92 Z1447 92),(R Z7456 u94 94),(R u92 Z1447 92),(R u92 Z1447 92)⟩,(R u49 Z2499 49),Z4470⟩,⟨⟨(R (R Z749 u16 16) u143 143),Z6418,(R (R Z749 u16 16) u143 143),(R (R Z749 u16 16) u143 143)⟩,⟨Z1756,(R Z7679 u88 88),Z1756,Z1756⟩,(R u113 Z2713 113),Z5005⟩⟩,⟨⟨⟨(R u1 Z39 1),Z5235,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1101,Z6837,Z1101,Z1101⟩,Z1993,Z3318⟩,⟨⟨(R Z269 u8 8),(R Z5611 u96 96),(R Z269 u8 8),(R Z269 u8 8)⟩,⟨Z1293,(R Z7095 u88 88),Z1293,Z1293⟩,(R u107 Z2232 107),Z4088⟩,⟨⟨(R u43 Z516 43),Z6074,(R u43 Z516 43),(R u43 Z516 43)⟩,⟨(R (R Z1516 u94 94) u125 125),(R Z7508 u88 88),(R (R Z1516 u94 94) u125 125),(R (R Z1516 u94 94) u125 125)⟩,(R u113 Z2518 113),Z4528⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z6502,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u43 Z1801 43),Z7803,(R u43 Z1801 43),(R u43 Z1801 43)⟩,(R u126 Z2780 126),(R Z5064 u78 78)⟩⟩,⟨⟨⟨Z87,(R (R Z5272 u96 96) u112 112),Z87,Z87⟩,⟨Z1128,Z6904,Z1128,Z1128⟩,(R Z2046 u111 111),Z3376⟩,⟨⟨(R u23 Z320 23),Z5681,(R u23 Z320 23),(R u23 Z320 23)⟩,⟨Z1325,(R Z7218 u94 94),Z1325,Z1325⟩,(R u107 Z2270 107),(R (R Z4149 u78 78) u96 96)⟩,⟨⟨Z567,Z6182,Z567,Z567⟩,⟨(R Z1545 u62 62),(R Z7602 u94 94),(R Z1545 u62 62),(R Z1545 u62 62)⟩,(R u113 Z2555 113),Z4628⟩,⟨⟨Z936,Z6674,Z936,Z936⟩,Z1866,(R u56 Z2859 56),(R Z5093 u78 78)⟩⟩,⟨⟨⟨Z161,(R Z5374 u96 96),Z161,Z161⟩,⟨(R u23 Z1156 23),Z6964,(R u23 Z1156 23),(R u23 Z1156 23)⟩,(R u72 Z2088 72),Z3522⟩,⟨⟨(R u80 (R u72 Z397 72) 80),(R Z5755 u96 96),(R u80 (R u72 Z397 72) 80),(R u80 (R u72 Z397 72) 80)⟩,⟨(R (R Z1382 u28 28) u155 155),Z7417,(R (R Z1382 u28 28) u155 155),(R (R Z1382 u28 28) u155 155)⟩,(R u109 Z2326 109),Z4254⟩,⟨⟨(R u109 Z657 109),Z6330,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨(R (R Z1619 u87 87) u96 96),(R (R Z7656 u88 88) u94 94),(R (R Z1619 u87 87) u96 96),(R (R Z1619 u87 87) u96 96)⟩,(R u60 (R u56 Z2633 56) 60),Z4941⟩,⟨⟨Z999,Z6779,Z999,Z999⟩,Z1890,(R u60 Z2962 60),(R Z5131 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z5172 u78 78),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1077,Z6813,Z1077,Z1077⟩,Z1976,(R (R (R u60 (R Z3078 u28 28) 60) u64 64) u188 188)⟩,⟨⟨(R u65 Z232 65),(R (R Z5468 u96 96) u112 112),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1266,(R Z7007 u94 94),Z1266,Z1266⟩,Z2206,Z3845⟩,⟨⟨Z488,Z6006,Z488,Z488⟩,⟨(R (R (R u92 Z1464 92) u96 96) u124 124),Z7470,(R (R (R u92 Z1464 92) u96 96) u124 124),(R (R (R u92 Z1464 92) u96 96) u124 124)⟩,(R u113 Z2506 113),Z4480⟩,⟨⟨(R u80 Z755 80),Z6434,(R u80 Z755 80),(R u80 Z755 80)⟩,⟨Z1771,(R Z7703 u94 94),Z1771,Z1771⟩,(R u113 Z2726 113),(R Z5013 u96 96)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z5241,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1105,(R Z6852 u94 94),Z1105,Z1105⟩,(R Z2017 u167 167),Z3324⟩,⟨⟨(R Z273 u8 8),(R Z5638 u112 112),(R Z273 u8 8),(R Z273 u8 8)⟩,⟨Z1302,(R Z7111 u88 88),Z1302,Z1302⟩,(R u107 Z2239 107),(R Z4122 u78 78)⟩,⟨⟨(R u43 Z531 43),Z6094,(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1521,(R (R Z7569 u88 88) u94 94),Z1521,Z1521⟩,(R u49 Z2525 49),(R Z4536 u112 112)⟩,⟨⟨Z906,(R Z6574 u94 94),Z906,Z906⟩,⟨(R u107 Z1819 107),Z7809,(R u107 Z1819 107),(R u107 Z1819 107)⟩,(R u127 Z2827 127),(R (R Z5068 u78 78) u112 112)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z5316,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R (R Z1143 u88 88) u94 94),Z6932,(R (R Z1143 u88 88) u94 94),(R (R Z1143 u88 88) u94 94)⟩,Z2050,Z3412⟩,⟨⟨(R u72 Z331 72),(R Z5708 u96 96),(R u72 Z331 72),(R u72 Z331 72)⟩,⟨(R u92 Z1336 92),(R Z7236 u88 88),(R u92 Z1336 92),(R u92 Z1336 92)⟩,(R u45 Z2299 45),(R Z4156 u78 78)⟩,⟨⟨(R (R (R Z591 u16 16) u28 28) u140 140),Z6206,(R (R (R Z591 u16 16) u28 28) u140 140),(R (R (R Z591 u16 16) u28 28) u140 140)⟩,⟨Z1575,Z7612,Z1575,Z1575⟩,(R u49 Z2578 49),(R Z4676 u112 112)⟩,⟨⟨Z972,Z6694,Z972,Z972⟩,Z1875,(R (R (R u56 Z2865 56) u64 64) u184 184),(R (R Z5097 u78 78) u112 112)⟩⟩,⟨⟨⟨(R u72 Z174 72),Z5431,(R u72 Z174 72),(R u72 Z174 72)⟩,⟨(R u23 Z1160 23),Z6968,(R u23 Z1160 23),(R u23 Z1160 23)⟩,(R u109 (R u107 Z2129 107) 109),Z3560⟩,⟨⟨(R Z429 u137 137),(R (R Z5763 u96 96) u112 112),(R Z429 u137 137),(R Z429 u137 137)⟩,⟨(R u92 Z1387 92),(R Z7426 u88 88),(R u92 Z1387 92),(R u92 Z1387 92)⟩,(R u45 Z2333 45),Z4284⟩,⟨⟨(R u109 Z664 109),Z6358,(R u109 Z664 109),(R u109 Z664 109)⟩,⟨(R (R (R Z1649 u16 16) u64 64) u160 160),(R Z7662 u88 88),(R (R (R Z1649 u16 16) u64 64) u160 160),(R (R (R Z1649 u16 16) u64 64) u160 160)⟩,(R u56 Z2647 56),(R Z4956 u96 96)⟩,⟨⟨Z1008,(R Z6784 u94 94),Z1008,Z1008⟩,(R u109 Z1925 109),(R u126 Z2989 126),(R Z5139 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R (R Z5148 u78 78) u96 96),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u92 Z1024 92),Z6789,(R u92 Z1024 92),(R u92 Z1024 92)⟩,Z1950,(R u60 (R u43 Z3009 43) 60)⟩,⟨⟨(R u72 Z184 72),(R Z5444 u96 96),(R u72 Z184 72),(R u72 Z184 72)⟩,⟨(R (R u23 Z1171 23) u151 151),(R Z6976 u88 88),(R (R u23 Z1171 23) u151 151),(R (R u23 Z1171 23) u151 151)⟩,Z2175,Z3613⟩,⟨⟨Z455,(R Z5823 u112 112),Z455,Z455⟩,⟨(R u92 Z1393 92),(R Z7431 u88 88),(R u92 Z1393 92),(R u92 Z1393 92)⟩,(R u126 (R u109 Z2361 109) 126),Z4427⟩,⟨⟨(R (R Z694 u16 16) u142 142),Z6382,(R (R Z694 u16 16) u142 142),(R (R Z694 u16 16) u142 142)⟩,⟨(R u113 (R u65 Z1720 65) 113),(R Z7669 u88 88),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,(R (R Z2676 u120 120) u124 124),Z4985⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z5203 u112 112),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z1094 u87 87),(R Z6823 u88 88),(R Z1094 u87 87),(R Z1094 u87 87)⟩,Z1985,(R u128 (R u126 Z3198 126) 128)⟩,⟨⟨Z247,Z5600,Z247,Z247⟩,⟨Z1279,Z7032,Z1279,Z1279⟩,(R u43 Z2223 43),(R Z4052 u78 78)⟩,⟨⟨Z505,Z6022,Z505,Z505⟩,⟨Z1471,Z7483,Z1471,Z1471⟩,(R u113 Z2511 113),Z4491⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z6466 u88 88),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1778,(R Z7782 u94 94),Z1778,Z1778⟩,(R u56 Z2750 56),(R Z5042 u112 112)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z5252,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1110,Z6870,Z1110,Z1110⟩,Z2032,Z3352⟩,⟨⟨(R u72 Z286 72),(R Z5663 u96 96),(R u72 Z286 72),(R u72 Z286 72)⟩,⟨Z1312,(R Z7141 u94 94),Z1312,Z1312⟩,(R u60 (R u43 Z2245 43) 60),(R Z4132 u78 78)⟩,⟨⟨(R u107 Z548 107),(R Z6134 u94 94),(R u107 Z548 107),(R u107 Z548 107)⟩,⟨Z1530,(R Z7574 u88 88),Z1530,Z1530⟩,(R u49 Z2532 49),(R Z4566 u96 96)⟩,⟨⟨Z926,Z6610,Z926,Z926⟩,⟨Z1837,Z7837,Z1837,Z1837⟩,(R u56 Z2844 56),(R (R Z5078 u78 78) u96 96)⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z5353 u96 96),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u23 Z1149 23),Z6940,(R u23 Z1149 23),(R u23 Z1149 23)⟩,(R u56 Z2057 56),Z3491⟩,⟨⟨(R u72 Z383 72),Z5719,(R u72 Z383 72),(R u72 Z383 72)⟩,⟨(R u92 Z1348 92),Z7280,(R u92 Z1348 92),(R u92 Z1348 92)⟩,(R u45 Z2310 45),Z4206⟩,⟨⟨(R u92 (R u80 Z608 80) 92),Z6294,(R u92 (R u80 Z608 80) 92),(R u92 (R u80 Z608 80) 92)⟩,⟨Z1584,(R Z7637 u88 88),Z1584,Z1584⟩,(R u113 Z2605 113),(R (R Z4911 u78 78) u96 96)⟩,⟨⟨(R Z988 u87 87),Z6725,(R Z988 u87 87),(R Z988 u87 87)⟩,Z1882,(R u113 Z2921 113),(R Z5119 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R (R Z5152 u78 78) u96 96) u112 112),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1031,Z6798,Z1031,Z1031⟩,(R Z1964 u166 166),(R u127 (R u107 Z3044 107) 127)⟩,⟨⟨(R u1 Z195 1),Z5456,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u56 (R u23 Z1208 23) 56),(R Z6980 u88 88),(R u56 (R u23 Z1208 23) 56),(R u56 (R u23 Z1208 23) 56)⟩,Z2195,Z3637⟩,⟨⟨Z471,Z5970,Z471,Z471⟩,⟨Z1412,(R Z7453 u94 94),Z1412,Z1412⟩,(R u45 (R u43 Z2395 43) 45),Z4440⟩,⟨⟨(R (R Z746 u16 16) u143 143),(R Z6402 u88 88),(R (R Z746 u16 16) u143 143),(R (R Z746 u16 16) u143 143)⟩,⟨Z1748,(R Z7675 u88 88),Z1748,Z1748⟩,(R (R Z2680 u120 120) u124 124),Z4996⟩⟩,⟨⟨⟨(R u1 Z36 1),Z5214,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1098,(R Z6827 u88 88),Z1098,Z1098⟩,Z1990,(R u128 (R u127 Z3246 127) 128)⟩,⟨⟨Z265,(R Z5608 u96 96),Z265,Z265⟩,⟨Z1286,Z7075,Z1286,Z1286⟩,(R u107 Z2228 107),(R Z4082 u96 96)⟩,⟨⟨(R Z510 u78 78),Z6050,(R Z510 u78 78),(R Z510 u78 78)⟩,⟨Z1506,(R Z7504 u88 88),Z1506,Z1506⟩,(R u113 Z2515 113),(R Z4514 u96 96)⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z6482 u88 88),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1782,(R Z7788 u94 94),Z1782,Z1782⟩,(R u126 Z2777 126),(R Z5061 u78 78)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z5269 u96 96),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1114,Z6888,Z1114,Z1114⟩,Z2041,Z3372⟩,⟨⟨Z300,(R (R Z5667 u96 96) u112 112),Z300,Z300⟩,⟨Z1316,(R Z7193 u94 94),Z1316,Z1316⟩,(R u43 Z2249 43),(R Z4144 u78 78)⟩,⟨⟨(R u107 Z557 107),Z6162,(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1540,(R Z7599 u94 94),Z1540,Z1540⟩,(R u113 Z2552 113),Z4592⟩,⟨⟨Z932,Z6642,Z932,Z932⟩,Z1856,(R u56 Z2852 56),(R Z5090 u78 78)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z5365,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u23 Z1153 23),(R Z6959 u88 88),(R u23 Z1153 23),(R u23 Z1153 23)⟩,Z2076,Z3505⟩,⟨⟨(R u80 (R u72 Z390 72) 80),(R Z5738 u112 112),(R u80 (R u72 Z390 72) 80),(R u80 (R u72 Z390 72) 80)⟩,⟨Z1360,Z7406,Z1360,Z1360⟩,(R u109 Z2317 109),(R Z4216 u96 96)⟩,⟨⟨(R u45 Z628 45),(R Z6314 u94 94),(R u45 Z628 45),(R u45 Z628 45)⟩,⟨(R u127 Z1611 127),(R (R Z7653 u88 88) u94 94),(R u127 Z1611 127),(R u127 Z1611 127)⟩,(R u113 Z2617 113),(R (R Z4916 u78 78) u112 112)⟩,⟨⟨Z993,Z6742,Z993,Z993⟩,Z1887,Z2946,(R (R Z5128 u78 78) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z5165 u78 78),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u23 Z1044 23),(R Z6809 u94 94),(R u23 Z1044 23),(R u23 Z1044 23)⟩,(R Z1969 u166 166),(R (R (R u60 (R Z3074 u28 28) 60) u64 64) u188 188)⟩,⟨⟨(R u65 Z226 65),(R Z5465 u96 96),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u56 Z1216 56),(R Z7004 u94 94),(R u56 Z1216 56),(R u56 Z1216 56)⟩,Z2203,Z3767⟩,⟨⟨Z478,Z5998,Z478,Z478⟩,⟨(R u92 Z1453 92),(R Z7457 u94 94),(R u92 Z1453 92),(R u92 Z1453 92)⟩,(R u49 Z2500 49),Z4472⟩,⟨⟨(R u80 Z751 80),Z6422,(R u80 Z751 80),(R u80 Z751 80)⟩,⟨Z1768,(R Z7680 u88 88),Z1768,Z1768⟩,(R u113 Z2714 113),Z5006⟩⟩,⟨⟨⟨(R u1 Z40 1),Z5236,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1102,(R Z6849 u94 94),Z1102,Z1102⟩,Z1994,Z3321⟩,⟨⟨(R Z270 u8 8),(R (R Z5612 u96 96) u112 112),(R Z270 u8 8),(R Z270 u8 8)⟩,⟨Z1296,(R Z7098 u94 94),Z1296,Z1296⟩,(R u107 Z2233 107),Z4092⟩,⟨⟨(R u43 Z519 43),Z6082,(R u43 Z519 43),(R u43 Z519 43)⟩,⟨(R (R Z1517 u94 94) u125 125),(R Z7535 u94 94),(R (R Z1517 u94 94) u125 125),(R (R Z1517 u94 94) u125 125)⟩,(R u113 Z2519 113),Z4529⟩,⟨⟨Z883,Z6514,Z883,Z883⟩,⟨(R u43 Z1802 43),Z7804,(R u43 Z1802 43),(R u43 Z1802 43)⟩,(R Z2783 u120 120),(R Z5065 u78 78)⟩⟩,⟨⟨⟨Z88,Z5286,Z88,Z88⟩,⟨Z1131,(R Z6905 u88 88),Z1131,Z1131⟩,(R Z2047 u111 111),Z3378⟩,⟨⟨(R Z322 u8 8),(R Z5682 u112 112),(R Z322 u8 8),(R Z322 u8 8)⟩,⟨Z1326,(R (R Z7229 u88 88) u94 94),Z1326,Z1326⟩,(R u107 Z2272 107),(R (R Z4150 u78 78) u96 96)⟩,⟨⟨(R (R (R Z586 u16 16) u28 28) u140 140),(R Z6186 u88 88),(R (R (R Z586 u16 16) u28 28) u140 140),(R (R (R Z586 u16 16) u28 28) u140 140)⟩,⟨Z1572,(R Z7603 u94 94),Z1572,Z1572⟩,(R u113 Z2556 113),(R Z4632 u112 112)⟩,⟨⟨(R u23 Z953 23),Z6678,(R u23 Z953 23),(R u23 Z953 23)⟩,Z1867,(R (R (R u56 Z2861 56) u64 64) u184 184),(R Z5094 u78 78)⟩⟩,⟨⟨⟨(R Z164 u8 8),(R Z5376 u96 96),(R Z164 u8 8),(R Z164 u8 8)⟩,⟨(R u23 Z1157 23),Z6965,(R u23 Z1157 23),(R u23 Z1157 23)⟩,(R (R Z2096 u112 112) u120 120),Z3553⟩,⟨⟨(R (R u72 Z402 72) u88 88),(R (R Z5756 u96 96) u112 112),(R (R u72 Z402 72) u88 88),(R (R u72 Z402 72) u88 88)⟩,⟨(R (R Z1383 u28 28) u155 155),Z7418,(R (R Z1383 u28 28) u155 155),(R (R Z1383 u28 28) u155 155)⟩,(R (R (R u109 Z2328 109) u111 111) u125 125),Z4272⟩,⟨⟨(R u109 Z659 109),Z6334,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1627,(R (R Z7657 u88 88) u94 94),Z1627,Z1627⟩,(R u60 (R u56 Z2639 56) 60),(R Z4942 u96 96)⟩,⟨⟨Z1001,Z6780,Z1001,Z1001⟩,(R u45 Z1892 45),(R Z2971 u62 62),(R Z5132 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z5173 u78 78) u112 112),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z1089 u87 87),(R Z6818 u88 88),(R Z1089 u87 87),(R Z1089 u87 87)⟩,Z1979,(R u45 Z3124 45)⟩,⟨⟨(R u65 Z233 65),(R Z5588 u96 96),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1267,Z7018,Z1267,Z1267⟩,(R u43 Z2212 43),Z3848⟩,⟨⟨Z489,Z6007,Z489,Z489⟩,⟨(R (R (R u92 Z1465 92) u96 96) u124 124),Z7471,(R (R (R u92 Z1465 92) u96 96) u124 124),(R (R (R u92 Z1465 92) u96 96) u124 124)⟩,(R u113 Z2507 113),Z4484⟩,⟨⟨(R u80 Z758 80),Z6438,(R u80 Z758 80),(R u80 Z758 80)⟩,⟨Z1772,(R Z7772 u94 94),Z1772,Z1772⟩,(R Z2731 u125 125),(R Z5014 u96 96)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z5242 u112 112),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1106,(R Z6854 u94 94),Z1106,Z1106⟩,(R Z2018 u167 167),Z3325⟩,⟨⟨(R u72 Z276 72),(R Z5653 u96 96),(R u72 Z276 72),(R u72 Z276 72)⟩,⟨Z1304,(R Z7112 u88 88),Z1304,Z1304⟩,(R u107 Z2240 107),(R Z4124 u78 78)⟩,⟨⟨(R u43 Z532 43),Z6102,(R u43 Z532 43),(R u43 Z532 43)⟩,⟨Z1522,(R Z7570 u88 88),Z1522,Z1522⟩,(R u49 Z2526 49),(R Z4556 u96 96)⟩,⟨⟨Z908,(R Z6582 u94 94),Z908,Z908⟩,⟨(R u107 Z1827 107),Z7812,(R u107 Z1827 107),(R u107 Z1827 107)⟩,(R u127 Z2830 127),(R Z5073 u78 78)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z5317 u96 96),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R Z1144 u88 88),Z6933,(R Z1144 u88 88),(R Z1144 u88 88)⟩,Z2051,Z3415⟩,⟨⟨(R u72 Z333 72),(R Z5709 u96 96),(R u72 Z333 72),(R u72 Z333 72)⟩,⟨(R u92 Z1337 92),(R Z7239 u94 94),(R u92 Z1337 92),(R u92 Z1337 92)⟩,(R u45 Z2300 45),(R Z4160 u78 78)⟩,⟨⟨(R u92 (R u80 Z597 80) 92),Z6214,(R u92 (R u80 Z597 80) 92),(R u92 (R u80 Z597 80) 92)⟩,⟨(R u23 Z1577 23),Z7613,(R u23 Z1577 23),(R u23 Z1577 23)⟩,(R u49 Z2579 49),(R Z4904 u78 78)⟩,⟨⟨(R Z983 u87 87),Z6718,(R Z983 u87 87),(R Z983 u87 87)⟩,Z1876,(R (R (R u56 Z2866 56) u64 64) u184 184),(R Z5115 u78 78)⟩⟩,⟨⟨⟨Z176,Z5432,Z176,Z176⟩,⟨(R u23 Z1161 23),Z6969,(R u23 Z1161 23),(R u23 Z1161 23)⟩,(R u109 (R u107 Z2139 107) 109),Z3598⟩,⟨⟨(R u65 Z434 65),(R Z5768 u96 96),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u92 Z1388 92),(R Z7427 u88 88),(R u92 Z1388 92),(R u92 Z1388 92)⟩,(R u45 Z2334 45),(R Z4329 u96 96)⟩,⟨⟨(R Z665 u78 78),(R Z6366 u94 94),(R Z665 u78 78),(R Z665 u78 78)⟩,⟨(R (R (R (R Z1650 u16 16) u28 28) u64 64) u160 160),(R Z7663 u88 88),(R (R (R (R Z1650 u16 16) u28 28) u64 64) u160 160),(R (R (R (R Z1650 u16 16) u28 28) u64 64) u160 160)⟩,(R u60 Z2648 60),Z4960⟩,⟨⟨(R u92 Z1017 92),Z6785,(R u92 Z1017 92),(R u92 Z1017 92)⟩,(R u109 Z1931 109),(R u126 Z2990 126),(R Z5140 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R (R Z5149 u78 78) u96 96),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1025,Z6790,Z1025,Z1025⟩,Z1956,(R u127 (R u107 Z3037 107) 127)⟩,⟨⟨(R u72 Z185 72),Z5448,(R u72 Z185 72),(R u72 Z185 72)⟩,⟨(R u23 Z1203 23),(R Z6977 u88 88),(R u23 Z1203 23),(R u23 Z1203 23)⟩,(R Z2176 u170 170),Z3632⟩,⟨⟨Z459,(R Z5838 u112 112),Z459,Z459⟩,⟨(R u92 Z1394 92),(R Z7432 u88 88),(R u92 Z1394 92),(R u92 Z1394 92)⟩,(R u126 (R u109 Z2363 109) 126),Z4428⟩,⟨⟨(R (R Z695 u16 16) u142 142),Z6386,(R (R Z695 u16 16) u142 142),(R (R Z695 u16 16) u142 142)⟩,⟨(R u113 (R u65 Z1723 65) 113),(R Z7671 u88 88),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,(R Z2677 u120 120),Z4991⟩⟩,⟨⟨⟨(R u65 Z32 65),Z5209,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1095,(R Z6824 u88 88),Z1095,Z1095⟩,Z1986,(R u126 (R (R Z3209 u94 94) u125 125) 126)⟩,⟨⟨Z255,Z5601,Z255,Z255⟩,⟨Z1281,Z7068,Z1281,Z1281⟩,(R u43 Z2224 43),Z4076⟩,⟨⟨(R Z506 u78 78),Z6034,(R Z506 u78 78),(R Z506 u78 78)⟩,⟨Z1477,Z7484,Z1477,Z1477⟩,(R u113 Z2512 113),Z4492⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z6470 u88 88),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1779,(R Z7783 u94 94),Z1779,Z1779⟩,(R u126 Z2768 126),(R Z5057 u78 78)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z5253 u112 112),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1111,Z6871,Z1111,Z1111⟩,Z2034,Z3353⟩,⟨⟨(R u72 Z289 72),(R Z5664 u96 96),(R u72 Z289 72),(R u72 Z289 72)⟩,⟨Z1313,Z7147,Z1313,Z1313⟩,(R u43 Z2246 43),(R Z4138 u78 78)⟩,⟨⟨(R u107 Z551 107),Z6138,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1531,(R Z7576 u88 88),Z1531,Z1531⟩,(R u113 Z2549 113),(R Z4568 u96 96)⟩,⟨⟨Z927,Z6618,Z927,Z927⟩,⟨Z1849,Z7843,Z1849,Z1849⟩,(R u56 Z2846 56),(R Z5080 u78 78)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z5354,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u23 Z1150 23),Z6941,(R u23 Z1150 23),(R u23 Z1150 23)⟩,(R u56 Z2061 56),Z3493⟩,⟨⟨(R u80 (R u72 Z384 72) 80),Z5726,(R u80 (R u72 Z384 72) 80),(R u80 (R u72 Z384 72) 80)⟩,⟨(R u92 Z1349 92),(R Z7399 u88 88),(R u92 Z1349 92),(R u92 Z1349 92)⟩,(R (R u45 Z2312 45) u173 173),Z4208⟩,⟨⟨(R u92 (R u80 Z610 80) 92),Z6298,(R u92 (R u80 Z610 80) 92),(R u92 (R u80 Z610 80) 92)⟩,⟨(R u23 Z1586 23),(R Z7638 u88 88),(R u23 Z1586 23),(R u23 Z1586 23)⟩,(R u113 Z2613 113),(R Z4913 u78 78)⟩,⟨⟨Z989,Z6727,Z989,Z989⟩,Z1884,(R u113 Z2928 113),(R Z5121 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z5157 u78 78),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u92 Z1035 92),Z6800,(R u92 Z1035 92),(R u92 Z1035 92)⟩,(R Z1965 u166 166),(R u107 Z3045 107)⟩,⟨⟨(R u1 Z200 1),Z5458,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u56 (R u23 Z1210 23) 56),(R Z7001 u94 94),(R u56 (R u23 Z1210 23) 56),(R u56 (R u23 Z1210 23) 56)⟩,Z2197,Z3639⟩,⟨⟨Z472,Z5974,Z472,Z472⟩,⟨(R u92 Z1441 92),(R Z7454 u94 94),(R u92 Z1441 92),(R u92 Z1441 92)⟩,(R u49 Z2491 49),Z4444⟩,⟨⟨(R (R Z747 u16 16) u143 143),Z6406,(R (R Z747 u16 16) u143 143),(R (R Z747 u16 16) u143 143)⟩,⟨Z1754,(R Z7676 u88 88),Z1754,Z1754⟩,(R u49 Z2694 49),(R Z4997 u112 112)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z5216,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1099,(R Z6830 u94 94),Z1099,Z1099⟩,Z1991,(R u127 (R (R Z3263 u111 111) u125 125) 127)⟩,⟨⟨Z267,(R Z5609 u96 96),Z267,Z267⟩,⟨Z1287,Z7079,Z1287,Z1287⟩,(R u107 Z2229 107),(R Z4083 u96 96)⟩,⟨⟨(R Z511 u78 78),(R Z6054 u88 88),(R Z511 u78 78),(R Z511 u78 78)⟩,⟨(R (R Z1514 u94 94) u125 125),(R Z7506 u88 88),(R (R Z1514 u94 94) u125 125),(R (R Z1514 u94 94) u125 125)⟩,(R u113 Z2516 113),(R Z4516 u96 96)⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z6486 u88 88),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1784,(R Z7791 u94 94),Z1784,Z1784⟩,(R u126 Z2778 126),(R Z5062 u78 78)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z5270 u96 96),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1115,(R Z6889 u88 88),Z1115,Z1115⟩,(R Z2043 u111 111),Z3373⟩,⟨⟨(R u23 Z316 23),Z5674,(R u23 Z316 23),(R u23 Z316 23)⟩,⟨Z1317,Z7200,Z1317,Z1317⟩,(R u60 (R u43 Z2250 43) 60),(R Z4146 u78 78)⟩,⟨⟨(R u107 Z558 107),Z6174,(R u107 Z558 107),(R u107 Z558 107)⟩,⟨(R Z1541 u62 62),(R Z7600 u94 94),(R Z1541 u62 62),(R Z1541 u62 62)⟩,(R u113 Z2553 113),Z4600⟩,⟨⟨Z933,Z6658,Z933,Z933⟩,(R Z1858 u164 164),(R u56 Z2853 56),(R Z5091 u78 78)⟩⟩,⟨⟨⟨Z139,Z5367,Z139,Z139⟩,⟨(R u23 Z1154 23),(R Z6962 u94 94),(R u23 Z1154 23),(R u23 Z1154 23)⟩,(R u72 Z2079 72),Z3517⟩,⟨⟨(R u72 Z392 72),(R Z5753 u96 96),(R u72 Z392 72),(R u72 Z392 72)⟩,⟨Z1371,(R Z7411 u88 88),Z1371,Z1371⟩,(R u109 Z2322 109),Z4220⟩,⟨⟨(R u45 Z634 45),Z6318,(R u45 Z634 45),(R u45 Z634 45)⟩,⟨(R u127 Z1614 127),(R (R Z7654 u88 88) u94 94),(R u127 Z1614 127),(R u127 Z1614 127)⟩,Z2626,Z4922⟩,⟨⟨Z995,(R Z6752 u88 88),Z995,Z995⟩,Z1888,(R u60 Z2949 60),(R Z5129 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z5166 u78 78),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1067,Z6811,Z1067,Z1067⟩,Z1972,(R (R (R u60 (R Z3075 u28 28) 60) u64 64) u188 188)⟩,⟨⟨(R u65 Z227 65),(R Z5466 u96 96),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u56 Z1219 56),(R Z7005 u94 94),(R u56 Z1219 56),(R u56 Z1219 56)⟩,Z2204,Z3773⟩,⟨⟨Z480,Z6002,Z480,Z480⟩,⟨(R (R (R u92 Z1461 92) u96 96) u124 124),(R Z7459 u94 94),(R (R (R u92 Z1461 92) u96 96) u124 124),(R (R (R u92 Z1461 92) u96 96) u124 124)⟩,(R u49 Z2502 49),(R Z4474 u96 96)⟩,⟨⟨(R u80 Z752 80),Z6426,(R u80 Z752 80),(R u80 Z752 80)⟩,⟨Z1769,(R Z7682 u88 88),Z1769,Z1769⟩,(R u113 Z2719 113),(R Z5007 u112 112)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z5237 u96 96),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1103,(R Z6850 u94 94),Z1103,Z1103⟩,Z1995,Z3322⟩,⟨⟨(R Z271 u8 8),Z5626,(R Z271 u8 8),(R Z271 u8 8)⟩,⟨Z1299,Z7102,Z1299,Z1299⟩,(R u107 Z2234 107),Z4096⟩,⟨⟨(R u43 Z521 43),Z6086,(R u43 Z521 43),(R u43 Z521 43)⟩,⟨(R Z1518 u125 125),Z7552,(R Z1518 u125 125),(R Z1518 u125 125)⟩,(R u113 Z2521 113),Z4531⟩,⟨⟨Z894,Z6522,Z894,Z894⟩,⟨(R u107 Z1815 107),Z7805,(R u107 Z1815 107),(R u107 Z1815 107)⟩,Z2787,(R Z5066 u78 78)⟩⟩,⟨⟨⟨(R u1 Z89 1),Z5314,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1140,(R Z6908 u94 94),Z1140,Z1140⟩,(R Z2048 u111 111),Z3380⟩,⟨⟨(R u72 Z328 72),(R Z5688 u112 112),(R u72 Z328 72),(R u72 Z328 72)⟩,⟨Z1327,(R Z7232 u88 88),Z1327,Z1327⟩,(R u107 Z2277 107),(R (R Z4151 u78 78) u96 96)⟩,⟨⟨(R (R (R Z588 u16 16) u28 28) u140 140),(R Z6198 u94 94),(R (R (R Z588 u16 16) u28 28) u140 140),(R (R (R Z588 u16 16) u28 28) u140 140)⟩,⟨Z1573,Z7607,Z1573,Z1573⟩,(R u113 Z2557 113),Z4652⟩,⟨⟨Z960,Z6682,Z960,Z960⟩,Z1869,(R (R (R u56 Z2862 56) u64 64) u184 184),(R Z5095 u78 78)⟩⟩,⟨⟨⟨Z165,(R (R Z5377 u96 96) u112 112),Z165,Z165⟩,⟨(R u23 Z1158 23),Z6966,(R u23 Z1158 23),(R u23 Z1158 23)⟩,(R u45 (R u43 Z2103 43) 45),Z3557⟩,⟨⟨(R u1 Z411 1),(R Z5761 u96 96),(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R (R Z1384 u28 28) u155 155),Z7419,(R (R Z1384 u28 28) u155 155),(R (R Z1384 u28 28) u155 155)⟩,(R u45 Z2330 45),(R Z4274 u96 96)⟩,⟨⟨(R u109 Z660 109),Z6338,(R u109 Z660 109),(R u109 Z660 109)⟩,⟨(R (R (R Z1647 u28 28) u64 64) u160 160),(R (R Z7658 u88 88) u94 94),(R (R (R Z1647 u28 28) u64 64) u160 160),(R (R (R Z1647 u28 28) u64 64) u160 160)⟩,(R u60 (R u56 Z2645 56) 60),Z4953⟩,⟨⟨Z1002,(R Z6781 u88 88),Z1002,Z1002⟩,(R u109 Z1918 109),(R u126 Z2978 126),(R (R Z5133 u78 78) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z5195,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z1090 u87 87),(R (R Z6820 u88 88) u94 94),(R Z1090 u87 87),(R Z1090 u87 87)⟩,Z1981,(R u45 Z3125 45)⟩,⟨⟨(R u65 Z237 65),Z5592,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1275,Z7023,Z1275,Z1275⟩,(R u43 Z2213 43),Z3854⟩,⟨⟨Z495,Z6010,Z495,Z495⟩,⟨Z1466,Z7474,Z1466,Z1466⟩,(R u113 Z2508 113),Z4488⟩,⟨⟨(R Z776 u111 111),Z6442,(R Z776 u111 111),(R Z776 u111 111)⟩,⟨Z1773,(R Z7776 u94 94),Z1773,Z1773⟩,Z2734,(R Z5015 u96 96)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z5247,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1107,Z6857,Z1107,Z1107⟩,(R Z2020 u167 167),Z3326⟩,⟨⟨(R u72 Z277 72),Z5655,(R u72 Z277 72),(R u72 Z277 72)⟩,⟨Z1305,(R Z7113 u88 88),Z1305,Z1305⟩,(R (R u107 Z2241 107) u111 111),(R Z4126 u78 78)⟩,⟨⟨(R u107 Z542 107),Z6110,(R u107 Z542 107),(R u107 Z542 107)⟩,⟨Z1524,(R Z7571 u88 88),Z1524,Z1524⟩,(R u49 Z2529 49),(R Z4560 u96 96)⟩,⟨⟨Z920,(R Z6586 u94 94),Z920,Z920⟩,⟨(R u107 Z1828 107),Z7820,(R u107 Z1828 107),(R u107 Z1828 107)⟩,(R (R Z2836 u87 87) u120 120),(R Z5075 u78 78)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z5341,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R (R Z1145 u88 88) u94 94),(R Z6934 u88 88),(R (R Z1145 u88 88) u94 94),(R (R Z1145 u88 88) u94 94)⟩,(R u56 Z2052 56),Z3417⟩,⟨⟨(R u72 Z335 72),(R Z5710 u96 96),(R u72 Z335 72),(R u72 Z335 72)⟩,⟨Z1341,Z7246,Z1341,Z1341⟩,(R u45 Z2301 45),(R Z4164 u78 78)⟩,⟨⟨(R u80 Z602 80),Z6218,(R u80 Z602 80),(R u80 Z602 80)⟩,⟨Z1578,Z7618,Z1578,Z1578⟩,(R u113 Z2602 113),(R Z4905 u78 78)⟩,⟨⟨(R Z984 u87 87),(R Z6719 u88 88),(R Z984 u87 87),(R Z984 u87 87)⟩,Z1877,Z2893,(R Z5116 u78 78)⟩⟩,⟨⟨⟨Z177,(R Z5433 u96 96),Z177,Z177⟩,⟨(R u23 Z1162 23),(R (R Z6973 u88 88) u94 94),(R u23 Z1162 23),(R u23 Z1162 23)⟩,(R u109 (R u107 Z2140 107) 109),Z3601⟩,⟨⟨(R u65 Z437 65),(R (R Z5769 u96 96) u112 112),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u92 Z1390 92),(R Z7428 u88 88),(R u92 Z1390 92),(R u92 Z1390 92)⟩,(R u45 Z2336 45),(R Z4331 u96 96)⟩,⟨⟨Z688,Z6370,Z688,Z688⟩,⟨(R (R (R (R Z1651 u16 16) u28 28) u64 64) u160 160),(R Z7664 u88 88),(R (R (R (R Z1651 u16 16) u28 28) u64 64) u160 160),(R (R (R (R Z1651 u16 16) u28 28) u64 64) u160 160)⟩,Z2664,Z4979⟩,⟨⟨Z1018,Z6786,Z1018,Z1018⟩,(R u109 Z1936 109),(R u126 Z2991 126),(R Z5141 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),(R (R Z5150 u78 78) u96 96),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u92 Z1029 92),Z6791,(R u92 Z1029 92),(R u92 Z1029 92)⟩,Z1961,(R u107 Z3041 107)⟩,⟨⟨(R u72 Z186 72),(R Z5449 u112 112),(R u72 Z186 72),(R u72 Z186 72)⟩,⟨(R u56 (R u23 Z1205 23) 56),(R Z6978 u88 88),(R u56 (R u23 Z1205 23) 56),(R u56 (R u23 Z1205 23) 56)⟩,(R Z2177 u170 170),Z3633⟩,⟨⟨Z463,Z5958,Z463,Z463⟩,⟨(R u92 Z1395 92),(R Z7435 u94 94),(R u92 Z1395 92),(R u92 Z1395 92)⟩,(R u45 (R u43 Z2383 43) 45),(R Z4430 u96 96)⟩,⟨⟨(R (R Z697 u16 16) u142 142),Z6390,(R (R Z697 u16 16) u142 142),(R (R Z697 u16 16) u142 142)⟩,⟨Z1731,(R Z7673 u88 88),Z1731,Z1731⟩,(R Z2678 u124 124),(R Z4992 u96 96)⟩⟩,⟨⟨⟨(R u65 Z34 65),Z5210,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1096,(R Z6825 u88 88),Z1096,Z1096⟩,Z1988,(R u128 (R u127 Z3242 127) 128)⟩,⟨⟨Z256,Z5602,Z256,Z256⟩,⟨Z1283,(R Z7070 u88 88),Z1283,Z1283⟩,(R (R u43 Z2225 43) u171 171),Z4080⟩,⟨⟨(R Z507 u78 78),Z6042,(R Z507 u78 78),(R Z507 u78 78)⟩,⟨Z1503,(R Z7492 u94 94),Z1503,Z1503⟩,(R u113 Z2513 113),(R Z4494 u112 112)⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z6474 u88 88),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1780,(R Z7784 u94 94),Z1780,Z1780⟩,(R u126 Z2769 126),(R Z5058 u78 78)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z5258 u96 96),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1112,Z6872,Z1112,Z1112⟩,Z2035,Z3357⟩,⟨⟨Z292,(R Z5665 u96 96),Z292,Z292⟩,⟨Z1314,(R Z7190 u88 88),Z1314,Z1314⟩,(R u43 Z2247 43),(R Z4140 u78 78)⟩,⟨⟨(R u107 Z554 107),Z6142,(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1533,(R Z7597 u94 94),Z1533,Z1533⟩,(R u113 Z2550 113),(R (R Z4570 u96 96) u112 112)⟩,⟨⟨Z930,Z6634,Z930,Z930⟩,Z1850,(R u56 Z2847 56),(R Z5082 u78 78)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z5357,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u23 Z1151 23),Z6942,(R u23 Z1151 23),(R u23 Z1151 23)⟩,(R u56 Z2063 56),Z3495⟩,⟨⟨(R u72 Z386 72),(R Z5727 u112 112),(R u72 Z386 72),(R u72 Z386 72)⟩,⟨Z1353,Z7403,Z1353,Z1353⟩,(R u109 Z2314 109),Z4212⟩,⟨⟨(R u45 Z622 45),(R Z6302 u88 88),(R u45 Z622 45),(R u45 Z622 45)⟩,⟨(R u23 Z1589 23),(R Z7639 u88 88),(R u23 Z1589 23),(R u23 Z1589 23)⟩,(R u113 Z2614 113),(R Z4914 u78 78)⟩,⟨⟨Z990,Z6733,Z990,Z990⟩,Z1885,(R u113 Z2934 113),(R (R Z5122 u78 78) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z5158 u78 78),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z1038 u88 88),Z6801,(R Z1038 u88 88),(R Z1038 u88 88)⟩,(R Z1966 u166 166),(R u60 Z3054 60)⟩,⟨⟨(R u65 Z221 65),(R Z5459 u112 112),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1212,(R Z7002 u94 94),Z1212,Z1212⟩,Z2201,Z3641⟩,⟨⟨Z475,Z5978,Z475,Z475⟩,⟨(R u92 Z1442 92),(R Z7455 u94 94),(R u92 Z1442 92),(R u92 Z1442 92)⟩,(R u49 Z2492 49),(R Z4452 u112 112)⟩,⟨⟨(R (R Z748 u16 16) u143 143),(R Z6414 u94 94),(R (R Z748 u16 16) u143 143),(R (R Z748 u16 16) u143 143)⟩,⟨Z1755,(R Z7678 u88 88),Z1755,Z1755⟩,(R u113 Z2708 113),(R Z5002 u96 96)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z5217 u112 112),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1100,Z6833,Z1100,Z1100⟩,Z1992,Z3317⟩,⟨⟨(R Z268 u8 8),(R Z5610 u96 96),(R Z268 u8 8),(R Z268 u8 8)⟩,⟨Z1292,(R Z7086 u94 94),Z1292,Z1292⟩,(R u107 Z2230 107),(R Z4084 u96 96)⟩,⟨⟨Z512,(R Z6066 u94 94),Z512,Z512⟩,⟨(R (R Z1515 u94 94) u125 125),(R Z7507 u88 88),(R (R Z1515 u94 94) u125 125),(R (R Z1515 u94 94) u125 125)⟩,(R u113 Z2517 113),Z4520⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z6498 u94 94),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u43 Z1789 43),(R Z7792 u94 94),(R u43 Z1789 43),(R u43 Z1789 43)⟩,Z2779,(R (R Z5063 u78 78) u96 96)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z5271 u96 96),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1127,(R Z6892 u94 94),Z1127,Z1127⟩,(R Z2044 u111 111),Z3375⟩,⟨⟨(R u23 Z319 23),(R Z5675 u112 112),(R u23 Z319 23),(R u23 Z319 23)⟩,⟨Z1324,(R Z7215 u88 88),Z1324,Z1324⟩,(R u60 (R u43 Z2252 43) 60),(R Z4148 u78 78)⟩,⟨⟨Z565,Z6178,Z565,Z565⟩,⟨(R Z1544 u62 62),(R Z7601 u94 94),(R Z1544 u62 62),(R Z1544 u62 62)⟩,(R u113 Z2554 113),(R Z4604 u112 112)⟩,⟨⟨Z934,Z6662,Z934,Z934⟩,Z1864,(R u56 Z2856 56),(R (R Z5092 u78 78) u96 96)⟩⟩,⟨⟨⟨Z141,(R Z5368 u112 112),Z141,Z141⟩,⟨(R u23 Z1155 23),Z6963,(R u23 Z1155 23),(R u23 Z1155 23)⟩,(R u72 Z2082 72),Z3521⟩,⟨⟨(R u80 (R u72 Z394 72) 80),(R Z5754 u96 96),(R u80 (R u72 Z394 72) 80),(R u80 (R u72 Z394 72) 80)⟩,⟨(R (R Z1381 u28 28) u155 155),(R Z7414 u94 94),(R (R Z1381 u28 28) u155 155),(R (R Z1381 u28 28) u155 155)⟩,(R u109 Z2324 109),Z4228⟩,⟨⟨(R u45 Z637 45),Z6326,(R u45 Z637 45),(R u45 Z637 45)⟩,⟨(R u127 Z1617 127),(R (R Z7655 u88 88) u94 94),(R u127 Z1617 127),(R u127 Z1617 127)⟩,Z2628,(R Z4927 u96 96)⟩,⟨⟨Z996,Z6758,Z996,Z996⟩,Z1889,(R u60 Z2960 60),(R Z5130 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z5167 u78 78) u112 112),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1076,Z6812,Z1076,Z1076⟩,Z1975,(R (R (R u60 (R Z3077 u28 28) 60) u64 64) u188 188)⟩,⟨⟨(R u65 Z231 65),(R Z5467 u96 96),(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1254,(R Z7006 u94 94),Z1254,Z1254⟩,Z2205,Z3823⟩,⟨⟨Z484,Z6005,Z484,Z484⟩,⟨(R (R (R u92 Z1462 92) u96 96) u124 124),Z7461,(R (R (R u92 Z1462 92) u96 96) u124 124),(R (R (R u92 Z1462 92) u96 96) u124 124)⟩,(R u49 Z2505 49),(R Z4476 u96 96)⟩,⟨⟨(R u80 Z753 80),Z6430,(R u80 Z753 80),(R u80 Z753 80)⟩,⟨Z1770,(R Z7683 u88 88),Z1770,Z1770⟩,(R u113 Z2720 113),(R Z5012 u96 96)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z5239,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1104,(R Z6851 u94 94),Z1104,Z1104⟩,Z1996,Z3323⟩,⟨⟨Z272,Z5632,Z272,Z272⟩,⟨Z1301,(R (R Z7109 u88 88) u94 94),Z1301,Z1301⟩,(R u107 Z2238 107),(R Z4104 u112 112)⟩,⟨⟨(R u43 Z522 43),Z6090,(R u43 Z522 43),(R u43 Z522 43)⟩,⟨Z1520,Z7554,Z1520,Z1520⟩,(R u49 Z2524 49),Z4532⟩,⟨⟨Z904,(R Z6570 u94 94),Z904,Z904⟩,⟨(R u107 Z1818 107),Z7808,(R u107 Z1818 107),(R u107 Z1818 107)⟩,(R u56 (R u23 Z2797 23) 56),(R Z5067 u78 78)⟩⟩,⟨⟨⟨(R u1 Z90 1),Z5315,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R (R Z1142 u88 88) u94 94),Z6913,(R (R Z1142 u88 88) u94 94),(R (R Z1142 u88 88) u94 94)⟩,Z2049,Z3382⟩,⟨⟨(R u72 Z330 72),(R Z5693 u112 112),(R u72 Z330 72),(R u72 Z330 72)⟩,⟨(R u92 Z1335 92),(R Z7234 u88 88),(R u92 Z1335 92),(R u92 Z1335 92)⟩,(R (R Z2294 u112 112) u124 124),(R (R Z4152 u78 78) u96 96)⟩,⟨⟨(R (R (R Z590 u16 16) u28 28) u140 140),Z6202,(R (R (R Z590 u16 16) u28 28) u140 140),(R (R (R Z590 u16 16) u28 28) u140 140)⟩,⟨(R u23 Z1574 23),Z7608,(R u23 Z1574 23),(R u23 Z1574 23)⟩,(R u113 Z2558 113),(R Z4656 u112 112)⟩,⟨⟨Z970,Z6690,Z970,Z970⟩,Z1874,(R (R (R u56 Z2864 56) u64 64) u184 184),(R Z5096 u78 78)⟩⟩,⟨⟨⟨(R u72 Z173 72),Z5391,(R u72 Z173 72),(R u72 Z173 72)⟩,⟨(R u23 Z1159 23),Z6967,(R u23 Z1159 23),(R u23 Z1159 23)⟩,(R u45 (R u43 Z2115 43) 45),Z3559⟩,⟨⟨(R u1 Z414 1),(R Z5762 u96 96),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R (R Z1385 u28 28) u155 155),(R (R Z7425 u88 88) u94 94),(R (R Z1385 u28 28) u155 155),(R (R Z1385 u28 28) u155 155)⟩,(R u45 Z2331 45),(R Z4276 u96 96)⟩,⟨⟨(R u109 Z663 109),Z6350,(R u109 Z663 109),(R u109 Z663 109)⟩,⟨(R (R (R (R Z1648 u16 16) u28 28) u64 64) u160 160),(R Z7661 u88 88),(R (R (R (R Z1648 u16 16) u28 28) u64 64) u160 160),(R (R (R (R Z1648 u16 16) u28 28) u64 64) u160 160)⟩,(R u60 (R u56 Z2646 56) 60),Z4954⟩,⟨⟨Z1005,Z6782,Z1005,Z1005⟩,(R u109 Z1924 109),(R u126 Z2979 126),(R (R Z5138 u78 78) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z5196,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z1091 u87 87),(R Z6821 u88 88),(R Z1091 u87 87),(R Z1091 u87 87)⟩,Z1982,(R u128 (R u126 Z3195 126) 128)⟩,⟨⟨(R u65 Z239 65),(R Z5598 u96 96),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1276,Z7024,Z1276,Z1276⟩,(R u43 Z2214 43),Z3866⟩,⟨⟨Z500,Z6014,Z500,Z500⟩,⟨Z1467,Z7475,Z1467,Z1467⟩,(R u113 Z2509 113),Z4489⟩,⟨⟨(R u80 (R u72 Z808 72) 80),(R Z6450 u88 88),(R u80 (R u72 Z808 72) 80),(R u80 (R u72 Z808 72) 80)⟩,⟨Z1774,(R Z7777 u94 94),Z1774,Z1774⟩,(R u56 Z2737 56),(R (R Z5016 u96 96) u112 112)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z5248 u96 96),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1108,Z6863,Z1108,Z1108⟩,(R Z2021 u167 167),Z3327⟩,⟨⟨Z283,Z5657,Z283,Z283⟩,⟨Z1306,(R Z7114 u88 88),Z1306,Z1306⟩,(R u43 Z2243 43),(R Z4128 u78 78)⟩,⟨⟨(R u107 Z545 107),Z6114,(R u107 Z545 107),(R u107 Z545 107)⟩,⟨Z1525,(R Z7572 u88 88),Z1525,Z1525⟩,(R u49 Z2530 49),(R Z4562 u96 96)⟩,⟨⟨Z921,(R Z6590 u94 94),Z921,Z921⟩,⟨(R u107 Z1830 107),Z7833,(R u107 Z1830 107),(R u107 Z1830 107)⟩,(R u56 Z2841 56),(R Z5076 u78 78)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z5342 u96 96),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R Z1146 u94 94),(R Z6937 u94 94),(R Z1146 u94 94),(R Z1146 u94 94)⟩,Z2054,Z3418⟩,⟨⟨(R Z352 u87 87),(R Z5711 u96 96),(R Z352 u87 87),(R Z352 u87 87)⟩,⟨Z1342,(R Z7261 u94 94),Z1342,Z1342⟩,(R u45 Z2307 45),(R (R Z4170 u78 78) u112 112)⟩,⟨⟨(R u92 (R u80 Z603 80) 92),Z6222,(R u92 (R u80 Z603 80) 92),(R u92 (R u80 Z603 80) 92)⟩,⟨(R u23 Z1580 23),Z7619,(R u23 Z1580 23),(R u23 Z1580 23)⟩,(R u113 Z2603 113),(R Z4909 u78 78)⟩,⟨⟨(R Z985 u87 87),(R Z6722 u94 94),(R Z985 u87 87),(R Z985 u87 87)⟩,Z1879,(R u49 Z2898 49),(R (R Z5117 u78 78) u96 96)⟩⟩,⟨⟨⟨(R u72 Z179 72),Z5437,(R u72 Z179 72),(R u72 Z179 72)⟩,⟨(R u23 Z1165 23),(R Z6974 u88 88),(R u23 Z1165 23),(R u23 Z1165 23)⟩,(R u109 (R u107 Z2141 107) 109),Z3602⟩,⟨⟨(R u65 Z440 65),(R (R Z5774 u96 96) u112 112),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u92 Z1391 92),(R Z7429 u88 88),(R u92 Z1391 92),(R u92 Z1391 92)⟩,(R u45 Z2338 45),Z4338⟩,⟨⟨(R (R Z692 u16 16) u142 142),Z6374,(R (R Z692 u16 16) u142 142),(R (R Z692 u16 16) u142 142)⟩,⟨(R u49 (R u1 Z1688 1) 49),(R Z7667 u88 88),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,Z2670,Z4980⟩,⟨⟨Z1019,Z6787,Z1019,Z1019⟩,Z1939,(R Z2996 u124 124),(R Z5142 u78 78)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p20287 ok20287)
