import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1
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
private def s30415 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3391869) (lf 57349) (lf 57349)) (node (lf 11879620749) (lf 136351656640540) (lf 11879620749) (lf 11879620749)) (node (lf 132505178595529) (lf 9298276015816687157320) (lf 132505178595529) (lf 132505178595529)) (node (lf 1085498367919587504) (lf 8781713142954398154832) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 2885787659) (lf 1135014319085289502) (lf 2885787659) (lf 2885787659)) (node (lf 135802505322663) (lf 1080963976731164702) (lf 135802505322663) (lf 135802505322663)) (node (lf 6241755165) (lf 846754804666581004) (lf 6241755165) (lf 6241755165)) (lf 8523849851)) (node (node (lf 12282159239) (lf 1135030264486920288) (lf 12282159239) (lf 12282159239)) (node (lf 614467) (lf 136351522422836) (lf 614467) (lf 614467)) (node (lf 15369543845) (lf 11141382182) (lf 15369543845) (lf 15369543845)) (lf 3490073)) (node (node (lf 15369412773) (lf 1116998268757737496) (lf 15369412773) (lf 15369412773)) (node (lf 100344827939107644646129676) (lf 9298059832039456702516) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 13429788191944845590604) (lf 114360350015526) (lf 13429788191944845590604) (lf 13429788191944845590604)) (lf 3539273))) (node (node (node (lf 1335443) (lf 10938974232) (lf 1335443) (lf 1335443)) (node (lf 62126769446953) (lf 1008918473160097820) (lf 62126769446953) (lf 62126769446953)) (node (lf 16376365204) (lf 9372081032898448162936) (lf 16376365204) (lf 16376365204)) (lf 68727597867109)) (node (node (lf 5167620109) (lf 13423370312) (lf 5167620109) (lf 5167620109)) (node (lf 66524279021593) (lf 9150666011339979096094) (lf 66524279021593) (lf 66524279021593)) (node (lf 1843297) (lf 936852085981970444) (lf 1843297) (lf 1843297)) (lf 1711436585663037532)) (node (node (lf 10671579275) (lf 123151744991256) (lf 10671579275) (lf 10671579275)) (node (lf 13893181639) (lf 131954281152576) (lf 13893181639) (lf 13893181639)) (node (lf 1908841) (lf 1540256) (lf 1908841) (lf 1908841)) (lf 3227941)) (node (node (lf 31338833174565) (lf 1135039055815114776) (lf 31338833174565) (lf 31338833174565)) (node (lf 8707800064226900869260) (lf 1116998272918945856) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 16980484301) (lf 107763951239216) (lf 16980484301) (lf 16980484301)) (lf 3539291))) (node (node (node (lf 10000375941) (lf 136352529055768) (lf 10000375941) (lf 10000375941)) (node (lf 1089970077883973778) (lf 1144046255204073500) (lf 1089970077883973778) (lf 1089970077883973778)) (node (lf 2023575) (lf 846753704886501384) (lf 2023575) (lf 2023575)) (lf 16443547829)) (node (node (lf 5435940877) (lf 107215270101056) (lf 5435940877) (lf 5435940877)) (node (lf 4362592287) (lf 7084360464600666636328) (lf 4362592287) (lf 4362592287)) (node (lf 1925349) (lf 936826793187803150) (lf 1925349) (lf 1925349)) (lf 115457101795695841518534718)) (node (node (lf 88521357582479) (lf 12080021528) (lf 88521357582479) (lf 88521357582479)) (node (lf 110514274869385) (lf 123159127523406) (lf 110514274869385) (lf 110514274869385)) (node (lf 136904835899561) (lf 8560036937906308562980) (lf 136904835899561) (lf 136904835899561)) (lf 3244337)) (node (node (lf 57728186064937) (lf 1144001175226662940) (lf 57728186064937) (lf 57728186064937)) (node (lf 113813078204559) (lf 1144052856032051324) (lf 113813078204559) (lf 113813078204559)) (node (lf 140203773452495) (lf 114361155321906) (lf 140203773452495) (lf 140203773452495)) (lf 3211625))) (node (node (node (lf 13355835527) (lf 131954482479132) (lf 13355835527) (lf 13355835527)) (node (lf 103915996995733) (lf 136350046027806) (lf 103915996995733) (lf 103915996995733)) (node (lf 104576584825608356753915930) (lf 96766150443016) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 16577781943)) (node (node (lf 12013756563) (lf 1008916280780783688) (lf 12013756563) (lf 12013756563)) (node (lf 175926223028280) (lf 9371846801737359360040) (lf 175926223028280) (lf 175926223028280)) (node (lf 7852597349) (lf 801722101290909716) (lf 7852597349) (lf 7852597349)) (lf 3514795)) (node (node (lf 319523) (lf 1116991671687872536) (lf 319523) (lf 319523)) (node (lf 13893214411) (lf 900819993112412212) (lf 13893214411) (lf 13893214411)) (node (lf 16040960235) (lf 12617809956) (lf 16040960235) (lf 16040960235)) (lf 3440961)) (node (node (lf 1044931881915957384) (lf 16643981340) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 62128917192783) (lf 9150512907644345892928) (lf 62128917192783) (lf 62128917192783)) (node (lf 62129454063665) (lf 1044942878306795588) (lf 62129454063665) (lf 62129454063665)) (lf 3482023)))) (node (node (node (node (lf 1106053) (lf 3506557) (lf 1106053) (lf 1106053)) (node (lf 12684927117) (lf 927847081589604380) (lf 12684927117) (lf 12684927117)) (node (lf 132506252353737) (lf 8855365009061525962828) (lf 132506252353737) (lf 132506252353737)) (node (lf 1085497268139327664) (lf 130857453863016) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 10403029131) (lf 107214598897704) (lf 10403029131) (lf 10403029131)) (node (lf 1107986125593821334) (lf 9150449838557864919070) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 16980386013) (lf 936836692819181580) (lf 16980386013) (lf 16980386013)) (lf 1040507)) (node (node (lf 10330428896601853558792) (lf 1135039060579942512) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 1613893) (lf 13423263816) (lf 1613893) (lf 1613893)) (node (lf 7449927719) (lf 11812470832) (lf 7449927719) (lf 7449927719)) (lf 3440925)) (node (node (lf 1324114368224616482) (lf 1080973869248479256) (lf 1324114368224616482) (lf 1324114368224616482)) (node (lf 130305886871749) (lf 9150512901047276126260) (lf 130305886871749) (lf 130305886871749)) (node (lf 139104127639757) (lf 11408965674) (lf 139104127639757) (lf 139104127639757)) (lf 3391821))) (node (node (node (lf 2483101701) (lf 107213658325016) (lf 2483101701) (lf 2483101701)) (node (lf 12953460905) (lf 1144026463994478620) (lf 12953460905) (lf 12953460905)) (node (lf 974937) (lf 9396019212) (lf 974937) (lf 974937)) (lf 16712114419)) (node (node (lf 112159649513604) (lf 16107724912) (lf 112159649513604) (lf 112159649513604)) (node (lf 11511308769138242289688) (lf 98967321215016) (lf 11511308769138242289688) (lf 11511308769138242289688)) (node (lf 1585320401457348688) (lf 8707800028486463782924) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 139104664395965)) (node (node (lf 1279072873654468628) (lf 139646432673816) (lf 1279072873654468628) (lf 1279072873654468628)) (node (lf 8486430125394151096454) (lf 112163608428616) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 66527500509225) (lf 13154648132) (lf 66527500509225) (lf 66527500509225)) (lf 3162407)) (node (node (lf 26940786663433) (lf 756691601501437980) (lf 26940786663433) (lf 26940786663433)) (node (lf 1695823) (lf 1135017069474971720) (lf 1695823) (lf 1695823)) (node (lf 69826572574823) (lf 114361021104176) (lf 69826572574823) (lf 69826572574823)) (lf 3440993))) (node (node (node (lf 13221666949) (lf 107213658325020) (lf 13221666949) (lf 13221666949)) (node (lf 31339638579221) (lf 92369580261406) (lf 31339638579221) (lf 31339638579221)) (node (lf 6510288921) (lf 78074452492296) (lf 6510288921) (lf 6510288921)) (lf 8523817079)) (node (node (lf 3288440841) (lf 123157517459552) (lf 3288440841) (lf 3288440841)) (node (lf 106115691372703) (lf 8855247895680004816936) (lf 106115691372703) (lf 106115691372703)) (node (lf 1925351) (lf 12617629710) (lf 1925351) (lf 1925351)) (lf 140204310388927)) (node (node (lf 105014031999119) (lf 13690830872) (lf 105014031999119) (lf 105014031999119)) (node (lf 114912455598217) (lf 139651802185806) (lf 114912455598217) (lf 114912455598217)) (node (lf 136904835670185) (lf 792723698129174564) (lf 136904835670185) (lf 136904835670185)) (lf 3391797)) (node (node (lf 92919941079177) (lf 900812289282998300) (lf 92919941079177) (lf 92919941079177)) (node (lf 8191291231262545068174) (lf 8855337980866691924032) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 1144046262788374734) (lf 127555966140472) (lf 1144046262788374734) (lf 1144046262788374734)) (lf 3178861))) (node (node (node (lf 2751668233) (lf 139651063988252) (lf 2751668233) (lf 2751668233)) (node (lf 103915996881045) (lf 7379508364282998194206) (lf 103915996881045) (lf 103915996881045)) (node (lf 1827019) (lf 882780298319167496) (lf 1827019) (lf 1827019)) (lf 13872496543863466164312)) (node (node (lf 29139004497941) (lf 1135017070347386952) (lf 29139004497941) (lf 29139004497941)) (node (lf 106115691421873) (lf 9371864816135868874792) (lf 106115691421873) (lf 106115691421873)) (node (lf 7315693637) (lf 1098959680723943444) (lf 7315693637) (lf 7315693637)) (lf 3244301)) (node (node (lf 1368227) (lf 109963377180696) (lf 1368227) (lf 1368227)) (node (lf 8634004080183119200394) (lf 1116992775226589236) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 16846282987) (lf 134151425392676) (lf 16846282987) (lf 16846282987)) (lf 3547567)) (node (node (lf 15771984011) (lf 864790088797028380) (lf 15771984011) (lf 15771984011)) (node (lf 5436448841) (lf 9150666030031676768320) (lf 5436448841) (lf 5436448841)) (node (lf 13577312604388730732592) (lf 15570796648) (lf 13577312604388730732592) (lf 13577312604388730732592)) (lf 3277173)))) (node (node (node (node (lf 1597573) (lf 3408255) (lf 1597573) (lf 1597573)) (node (lf 846773498378748044) (lf 1144019866924613660) (lf 846773498378748044) (lf 846773498378748044)) (node (lf 1080987069898670284) (lf 9372081008709192351820) (lf 1080987069898670284) (lf 1080987069898670284)) (lf 16846332147)) (node (node (lf 11476787339) (lf 12080930868) (lf 11476787339) (lf 11476787339)) (node (lf 35737953542169) (lf 9298059819944828796958) (lf 35737953542169) (lf 35737953542169)) (node (lf 794719) (lf 93467883945996) (lf 794719) (lf 794719)) (lf 17114816755)) (node (node (lf 10330573028832560988168) (lf 92361661317144) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 13758963909) (lf 16107618416) (lf 13758963909) (lf 13758963909)) (node (lf 15638257863) (lf 104464342564920) (lf 15638257863) (lf 15638257863)) (lf 3359007)) (node (node (lf 127005875314855) (lf 1117004865827602456) (lf 127005875314855) (lf 127005875314855)) (node (lf 114912724033677) (lf 9372026952319524274228) (lf 114912724033677) (lf 114912724033677)) (node (lf 132507057823949) (lf 801737494453698608) (lf 132507057823949) (lf 132507057823949)) (lf 3359055))) (node (node (node (lf 4630618117) (lf 13087719448) (lf 4630618117) (lf 4630618117)) (node (lf 131954281685160) (lf 1135020364117164060) (lf 131954281685160) (lf 131954281685160)) (node (lf 679959) (lf 1826976) (lf 679959) (lf 679959)) (lf 139104933028069)) (node (node (lf 113810124955787) (lf 16913031292) (lf 113810124955787) (lf 113810124955787)) (node (lf 1414197356559417370) (lf 112161460944936) (lf 1414197356559417370) (lf 1414197356559417370)) (node (lf 1013431976714698912) (lf 129751768203276) (lf 1013431976714698912) (lf 1013431976714698912)) (lf 1139548160517701820)) (node (node (lf 1302559) (lf 1116979577059786776) (lf 1302559) (lf 1302559)) (node (lf 57729259970569) (lf 138551887888456) (lf 57729259970569) (lf 57729259970569)) (node (lf 136905372803303) (lf 13959954512) (lf 136905372803303) (lf 136905372803303)) (lf 3326247)) (node (node (lf 57727112241161) (lf 864777994168942620) (lf 57727112241161) (lf 57727112241161)) (node (lf 100949364644900102929465358) (lf 1135019268498227276) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 110621361578709332567834702) (lf 8781713125362212110384) (lf 110621361578709332567834702) (lf 110621361578709332567834702)) (lf 3539297))) (node (node (node (lf 2617319431) (lf 1597468) (lf 2617319431) (lf 2617319431)) (node (lf 64324987412501) (lf 98966650126366) (lf 64324987412501) (lf 64324987412501)) (node (lf 761931) (lf 6493992579054663139336) (lf 761931) (lf 761931)) (lf 16712130803)) (node (node (lf 1225023082331226124) (lf 139650191876222) (lf 1225023082331226124) (lf 1225023082331226124)) (node (lf 105565935550622) (lf 1008906383364194344) (lf 105565935550622) (lf 105565935550622)) (node (lf 1990891) (lf 103364831641620) (lf 1990891) (lf 1990891)) (lf 1148553160883421374)) (node (node (lf 8191210140077751713934) (lf 16643981336) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 936859236700815496) (lf 139653010145376) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 9150634525732254580904) (lf 846774597486788644) (lf 9150634525732254580904) (lf 9150634525732254580904)) (lf 3277113)) (node (node (lf 128104447402121) (lf 12080021532) (lf 128104447402121) (lf 128104447402121)) (node (lf 1712209) (lf 7600977398250670227520) (lf 1712209) (lf 1712209)) (node (lf 62129856946257) (lf 13153894456) (lf 62129856946257) (lf 62129856946257)) (lf 3342701))) (node (node (node (lf 110512261111943) (lf 13087522846) (lf 110512261111943) (lf 110512261111943)) (node (lf 846776247694688404) (lf 8855247890182446678046) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 1663131) (lf 936852085713534984) (lf 1663131) (lf 1663131)) (lf 13872496543862660726840)) (node (node (lf 12147925125) (lf 1117004870861127756) (lf 12147925125) (lf 12147925125)) (node (lf 869299194305052832) (lf 9372080988917983051816) (lf 869299194305052832) (lf 869299194305052832)) (node (lf 16443580645) (lf 104463537258516) (lf 16443580645) (lf 16443580645)) (lf 3457297)) (node (node (lf 10773348927599102173218) (lf 136351656640536) (lf 10773348927599102173218) (lf 10773348927599102173218)) (node (lf 59928820162629) (lf 7527136372163099492404) (lf 59928820162629) (lf 59928820162629)) (node (lf 15772246187) (lf 96768163708966) (lf 15772246187) (lf 15772246187)) (lf 3260741)) (node (node (lf 11879669901) (lf 1080962874132037660) (lf 11879669901) (lf 11879669901)) (node (lf 62128917192777) (lf 9372062987713613070400) (lf 62128917192777) (lf 62128917192777)) (node (lf 132507192074449) (lf 114361960628286) (lf 132507192074449) (lf 132507192074449)) (lf 3424633)))) (node (node (node (node (lf 1597575) (lf 3539327) (lf 1597575) (lf 1597575)) (node (lf 1062952877562298508) (lf 1117002666804314140) (lf 1062952877562298508) (lf 1062952877562298508)) (node (lf 942163) (lf 9298276019115222040654) (lf 942163) (lf 942163)) (lf 1126035163149394098)) (node (node (lf 7453250302387237781643) (lf 1491011) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 66524279119897) (lf 8855364983772758523934) (lf 66524279119897) (lf 66524279119897)) (node (lf 1843423) (lf 103363488710668) (lf 1843423) (lf 1843423)) (lf 14020088513050675347548)) (node (node (lf 237595) (lf 105557411463192) (lf 237595) (lf 237595)) (node (lf 13758931077) (lf 109964048269376) (lf 13758931077) (lf 13758931077)) (node (lf 16040911015) (lf 104466222415934) (lf 16040911015) (lf 16040911015)) (lf 3490079)) (node (node (lf 8486322021408760414342) (lf 1117015860944044056) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 130305886822541) (lf 900825490804768832) (lf 130305886822541) (lf 130305886822541)) (node (lf 16175177933) (lf 11811618864) (lf 16175177933) (lf 16175177933)) (lf 3424599))) (node (node (node (lf 9463472261) (lf 112163272884248) (lf 9463472261) (lf 9463472261)) (node (lf 133602945179827) (lf 1135030259721961500) (lf 133602945179827) (lf 133602945179827)) (node (lf 103367511432038938879508502) (lf 1540179) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (lf 136905641205941)) (node (node (lf 113260302033034) (lf 900827139937992756) (lf 113260302033034) (lf 113260302033034)) (node (lf 16980123837) (lf 136350717116456) (lf 16980123837) (lf 16980123837)) (node (lf 876647) (lf 10738581518) (lf 876647) (lf 876647)) (lf 14093884496544902529118)) (node (node (lf 10551960982613777367054) (lf 100066832744472) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 99135754527527676485877768) (lf 131955086458956) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 128108608430249) (lf 16375873652) (lf 128108608430249) (lf 128108608430249)) (lf 3309867)) (node (node (lf 31338833158153) (lf 1008893184392282140) (lf 31338833158153) (lf 31338833158153)) (node (lf 131405666967751) (lf 1117015865104990304) (lf 131405666967751) (lf 131405666967751)) (node (lf 140203907735783) (lf 11945836594) (lf 140203907735783) (lf 140203907735783)) (lf 3309923))) (node (node (node (lf 11208302727) (lf 107215269134364) (lf 11208302727) (lf 11208302727)) (node (lf 64324987297813) (lf 112160789856286) (lf 64324987297813) (lf 64324987297813)) (node (lf 679963) (lf 6494001586253917896712) (lf 679963) (lf 679963)) (lf 17114783987)) (node (node (lf 10134659219) (lf 1135014321366990912) (lf 10134659219) (lf 10134659219)) (node (lf 139650796011678) (lf 8265006128515753967656) (lf 139650796011678) (lf 139650796011678)) (node (lf 1990819) (lf 9002749779680795328532) (lf 1990819) (lf 1990819)) (lf 3252619)) (node (node (lf 123158188531870) (lf 864790088797028376) (lf 123158188531870) (lf 123158188531870)) (node (lf 1663051) (lf 138555109113976) (lf 1663051) (lf 1663051)) (node (lf 7449976939) (lf 1044925280483213348) (lf 7449976939) (lf 7449976939)) (lf 3522875)) (node (node (lf 128104984289417) (lf 13690830876) (lf 128104984289417) (lf 128104984289417)) (node (lf 5436465229) (lf 9298077853035035983936) (lf 5436465229) (lf 5436465229)) (node (lf 62129856716849) (lf 15972810808) (lf 62129856716849) (lf 62129856716849)) (lf 3342703))) (node (node (node (lf 109962438189190) (lf 900827138461597726) (lf 109962438189190) (lf 109962438189190)) (node (lf 1098981675319459988) (lf 900819991636017182) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 6510321741) (lf 127552476479496) (lf 6510321741) (lf 6510321741)) (lf 136905708437736)) (node (node (lf 1677910023) (lf 1135020366734786638) (lf 1677910023) (lf 1677910023)) (node (lf 106115489988768) (lf 112162266251316) (lf 106115489988768) (lf 106115489988768)) (node (lf 15906676933) (lf 134150351650836) (lf 15906676933) (lf 15906676933)) (lf 3375385)) (node (node (lf 12148088997) (lf 918839882200645656) (lf 12148088997) (lf 12148088997)) (node (lf 100344827939109294114947140) (lf 9150449850652492824628) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 68727060930637) (lf 11140530214) (lf 68727060930637) (lf 68727060930637)) (lf 3408201)) (node (node (lf 15906201765) (lf 109963377180700) (lf 15906201765) (lf 15906201765)) (node (lf 114912858317001) (lf 8855365006862502707272) (lf 114912858317001) (lf 114912858317001)) (node (lf 132507057856689) (lf 129755526299716) (lf 132507057856689) (lf 132507057856689)) (lf 3539321))))) (node (node (node (node (node (lf 90117) (lf 3416479) (lf 90117) (lf 90117)) (node (lf 15906250917) (lf 138550679928860) (lf 15906250917) (lf 15906250917)) (node (lf 132506252353743) (lf 9372062992111659581512) (lf 132506252353743) (lf 132506252353743)) (node (lf 8892402629997261095088) (lf 129756331606096) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 5033271307) (lf 11275624488) (lf 5033271307) (lf 5033271307)) (node (lf 855784546461073558) (lf 1116992773750194206) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 8389369885) (lf 78074720927756) (lf 8389369885) (lf 8389369885)) (lf 8389615731)) (node (node (lf 819742003734659206) (lf 1144037463741677664) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 1614019) (lf 138550545711156) (lf 1614019) (lf 1614019)) (node (lf 1892455) (lf 103365502828586) (lf 1892455) (lf 1892455)) (lf 3522841)) (node (node (lf 8412526037914533249156) (lf 1135012667535654936) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 100344827939109294114897932) (lf 9371846808334429126708) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 139104396091627) (lf 127554489745446) (lf 139104396091627) (lf 139104396091627)) (lf 3244363))) (node (node (node (lf 1597587) (lf 4496523288) (lf 1597587) (lf 1597587)) (node (lf 7583703081) (lf 1080976068271767580) (lf 7583703081) (lf 7583703081)) (node (lf 16376168596) (lf 630578720192692232) (lf 16376168596) (lf 16376168596)) (lf 68727597867061)) (node (node (lf 9887797112474035109892) (lf 13691805772) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 11511056563710483300376) (lf 9298239963929923944478) (lf 11511056563710483300376) (lf 11511056563710483300376)) (node (lf 12986944728738600517712) (lf 12617613324) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 139105067245805)) (node (node (lf 86871821664394) (lf 131948911755288) (lf 86871821664394) (lf 86871821664394)) (node (lf 15503794375) (lf 136352327729216) (lf 15503794375) (lf 15503794375)) (node (lf 66528037642341) (lf 936853186835775550) (lf 66528037642341) (lf 66528037642341)) (lf 3260709)) (node (node (lf 22542605918217) (lf 1144046255204073496) (lf 22542605918217) (lf 22542605918217)) (node (lf 8707854109071898132620) (lf 1135012671428460608) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 9298240007368016167116) (lf 8560226095687728234544) (lf 9298240007368016167116) (lf 9298240007368016167116)) (lf 3318163))) (node (node (node (lf 11074117765) (lf 138551552344088) (lf 11074117765) (lf 11074117765)) (node (lf 1089971177395601554) (lf 1135043453861691420) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 135254830006422) (lf 8707493781512778776584) (lf 135254830006422) (lf 135254830006422)) (lf 9298276040563618513076)) (node (node (lf 3288457225) (lf 109963377926216) (lf 3288457225) (lf 3288457225)) (node (lf 8523358271) (lf 7379508369780556333096) (lf 8523358271) (lf 8523358271)) (node (lf 1990885) (lf 1044913185855307790) (lf 1990885) (lf 1990885)) (lf 140204578889967)) (node (node (lf 105014166282391) (lf 1490968) (lf 105014166282391) (lf 105014166282391)) (node (lf 128107132035271) (lf 131955220676686) (lf 128107132035271) (lf 128107132035271)) (node (lf 136905372803273) (lf 91270471270436) (lf 136905372803273) (lf 136905372803273)) (lf 3162419)) (node (node (lf 57727649128457) (lf 11274616860) (lf 57727649128457) (lf 57727649128457)) (node (lf 131405532717199) (lf 7527172407557188288576) (lf 131405532717199) (lf 131405532717199)) (node (lf 9372026984762366017742) (lf 134152364916786) (lf 9372026984762366017742) (lf 9372026984762366017742)) (lf 3228009))) (node (node (node (lf 11208417415) (lf 136352529055772) (lf 11208417415) (lf 11208417415)) (node (lf 134702859460787) (lf 138549069316126) (lf 134702859460787) (lf 134702859460787)) (node (lf 1810635) (lf 846774595607740424) (lf 1810635) (lf 1810635)) (lf 2039929)) (node (node (lf 801725406134829203) (lf 1080973874818842696) (lf 801725406134829203) (lf 801725406134829203)) (node (lf 175926223028272) (lf 8265060171711282511912) (lf 175926223028272) (lf 175926223028272)) (node (lf 7047258181) (lf 9002812830075578630164) (lf 7047258181) (lf 7047258181)) (lf 3547567)) (node (node (lf 352291) (lf 1135006070465789976) (lf 352291) (lf 352291)) (node (lf 15772262603) (lf 918834391621926964) (lf 15772262603) (lf 15772262603)) (node (lf 16846266603) (lf 104464611000356) (lf 16846266603) (lf 16846266603)) (lf 3473729)) (node (node (lf 1044931881915941000) (lf 16912449564) (lf 1044931881915941000) (lf 1044931881915941000)) (node (lf 6510223439) (lf 9298086860234290741312) (lf 6510223439) (lf 6510223439)) (node (lf 13577312605488510992464) (lf 13154877508) (lf 13577312605488510992464) (lf 13577312605488510992464)) (lf 3506545)))) (node (node (node (node (lf 1138821) (lf 3539325) (lf 1138821) (lf 1138821)) (node (lf 15906349221) (lf 1080969471201902620) (lf 15906349221) (lf 15906349221)) (node (lf 8855446076609906966728) (lf 8855446073854818779212) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 7852679219) (lf 130857722298476) (lf 7852679219) (lf 7852679219))) (node (node (lf 11476770955) (lf 900827139132686376) (lf 11476770955) (lf 11476770955)) (node (lf 1107989974220062870) (lf 7600959365160463040542) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 1810637) (lf 10738565132) (lf 1810637) (lf 1810637)) (lf 17114833147)) (node (node (lf 10330573011789929414664) (lf 1135043458626453624) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 97926681079912863791333380) (lf 13691699276) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 108203214782563847118569510) (lf 103366039699506) (lf 108203214782563847118569510) (lf 108203214782563847118569510)) (lf 3473693)) (node (node (lf 10847144904496058220550) (lf 1144024264971190296) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 112713566560397) (lf 9371873829932193398836) (lf 112713566560397) (lf 112713566560397)) (node (lf 16980484331) (lf 1044938479052324906) (lf 16980484331) (lf 16980484331)) (lf 3457357))) (node (node (node (lf 4630585349) (lf 1335320) (lf 4630585349) (lf 4630585349)) (node (lf 16174686377) (lf 1008919572671741980) (lf 16174686377) (lf 16174686377)) (node (lf 729111) (lf 122608298491966) (lf 729111) (lf 729111)) (lf 136905641320629)) (node (node (lf 1171471) (lf 16644333688) (lf 1171471) (lf 1171471)) (node (lf 4228276267) (lf 12215189544) (lf 4228276267) (lf 4228276267)) (node (lf 1585320401457315920) (lf 114358605185036) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 1139548161054703836)) (node (node (lf 1279072873654468620) (lf 10603446296) (lf 1279072873654468620) (lf 1279072873654468620)) (node (lf 1646665) (lf 123158724870216) (lf 1646665) (lf 1646665)) (node (lf 108807751488355205487820872) (lf 1044949473497514064) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (lf 3211559)) (node (node (lf 57727649128487) (lf 10603446300) (lf 57727649128487) (lf 57727649128487)) (node (lf 61028331806735) (lf 1144024268729729096) (lf 61028331806735) (lf 61028331806735)) (node (lf 69826572574799) (lf 8707908134668730171440) (lf 69826572574799) (lf 69826572574799)) (lf 3473761))) (node (node (node (lf 13221798021) (lf 286748) (lf 13221798021) (lf 13221798021)) (node (lf 64325255864371) (lf 9150341752166807830558) (lf 64325255864371) (lf 64325255864371)) (node (lf 8120901705) (lf 87970057486344) (lf 8120901705) (lf 8120901705)) (lf 8121147495)) (node (node (lf 5435924489) (lf 123158390030432) (lf 5435924489) (lf 5435924489)) (node (lf 140200686117047) (lf 9150395800859894513704) (lf 140200686117047) (lf 140200686117047)) (node (lf 1990887) (lf 104463134605326) (lf 1990887) (lf 1990887)) (lf 1148555360443678942)) (node (node (lf 8191075032088930599054) (lf 13825064984) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 128106595131529) (lf 131956428636256) (lf 128106595131529) (lf 128106595131529)) (node (lf 9150666052579048063176) (lf 8560081973902582349860) (lf 9150666052579048063176) (lf 9150666052579048063176)) (lf 3424565)) (node (node (lf 128104447402149) (lf 918826688060915740) (lf 128104447402149) (lf 128104447402149)) (node (lf 8781650092566125297806) (lf 9150485886046581620800) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 1144046262788341966) (lf 129754989428792) (lf 1144046262788341966) (lf 1144046262788341966)) (lf 3195245))) (node (node (node (lf 4899151881) (lf 10603487262) (lf 4899151881) (lf 4899151881)) (node (lf 134702859460773) (lf 7527082316872943042590) (lf 134702859460773) (lf 134702859460773)) (node (lf 2056415) (lf 1044909887320424456) (lf 2056415) (lf 2056415)) (lf 13872496543863466164280)) (node (node (lf 83417800140907063963435012) (lf 1144024269602144328) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 106115691421857) (lf 8855446054063609479208) (lf 106115691421857) (lf 106115691421857)) (node (lf 7315693605) (lf 9932570644) (lf 7315693605) (lf 7315693605)) (lf 3293453)) (node (node (lf 1400995) (lf 112162400469016) (lf 1400995) (lf 1400995)) (node (lf 1679437) (lf 1135007173736103988) (lf 1679437) (lf 1679437)) (node (lf 16040943819) (lf 846770199574429734) (lf 16040943819) (lf 16040943819)) (lf 3178821)) (node (node (lf 128654337392778) (lf 900818886352863260) (lf 128654337392778) (lf 128654337392778)) (node (lf 62128917192781) (lf 9298239982621621616704) (lf 62128917192781) (lf 62128917192781)) (node (lf 132507192107241) (lf 15839232108) (lf 132507192107241) (lf 132507192107241)) (lf 3252619)))) (node (node (node (node (lf 1138823) (lf 3441023) (lf 1138823) (lf 1138823)) (node (lf 1062952877965000868) (lf 918844280247222300) (lf 1062952877965000868) (lf 1062952877965000868)) (node (lf 1080987069898670280) (lf 8855446074954330406990) (lf 1080987069898670280) (lf 1080987069898670280)) (lf 16443662515)) (node (node (lf 13624270987) (lf 13087703092) (lf 13624270987) (lf 13624270987)) (node (lf 66524816023605) (lf 8855355976573503766558) (lf 66524816023605) (lf 66524816023605)) (node (lf 778319) (lf 792710503989641228) (lf 778319) (lf 778319)) (lf 17114816747)) (node (node (lf 10330573028832560971784) (lf 229400) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 15369576645) (lf 16644489336) (lf 15369576645) (lf 15369576645)) (node (lf 15638257831) (lf 114359947362360) (lf 15638257831) (lf 15638257831)) (lf 3408159)) (node (node (lf 819747502366670982) (lf 1144026463994478616) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 121510062301325) (lf 9298276004821570879540) (lf 121510062301325) (lf 121510062301325)) (node (lf 16175177957) (lf 855780690384846896) (lf 16175177957) (lf 16175177957)) (lf 3440975))) (node (node (node (lf 2483200005) (lf 105564055535640) (lf 2483200005) (lf 2483200005)) (node (lf 1466419) (lf 1144027563506122780) (lf 1466419) (lf 1466419)) (node (lf 974919) (lf 14966718512) (lf 974919) (lf 974919)) (lf 16980582645)) (node (node (lf 86871016292486) (lf 17046683683) (lf 86871016292486) (lf 86871016292486)) (node (lf 11585104751532353863706) (lf 113260972589096) (lf 11585104751532353863706) (lf 11585104751532353863706)) (node (lf 123709958095008) (lf 130851279847436) (lf 123709958095008) (lf 123709958095008)) (lf 9335178535360133824700)) (node (node (lf 10551960965571011592206) (lf 1144001175226662936) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 99135754527527676485877828) (lf 139651399532616) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 132506789404841) (lf 15570567272) (lf 132506789404841) (lf 132506789404841)) (lf 3162411)) (node (node (lf 31339370061861) (lf 900806791724777500) (lf 31339370061861) (lf 31339370061861)) (node (lf 100949364644900102929432590) (lf 1144026467752984652) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 13503521126143666995278) (lf 129754184122416) (lf 13503521126143666995278) (lf 13503521126143666995278)) (lf 3162467))) (node (node (node (lf 2617368583) (lf 12215148572) (lf 2617368583) (lf 2617368583)) (node (lf 31339638464533) (lf 12215107614) (lf 31339638464533) (lf 31339638464533)) (node (lf 1007709) (lf 738665109437841416) (lf 1007709) (lf 1007709)) (lf 17114800375)) (node (node (lf 1225023082331226120) (lf 139651064447102) (lf 1225023082331226120) (lf 1225023082331226120)) (node (lf 139650863194294) (lf 1116992774421282856) (lf 139650863194294) (lf 139650863194294)) (node (lf 1925315) (lf 10738630676) (lf 1925315) (lf 1925315)) (lf 9408965512754617893054)) (node (node (lf 123708011454623) (lf 16912449560) (lf 123708011454623) (lf 123708011454623)) (node (lf 1044945627757707400) (lf 136355548954736) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 9150666052579047833768) (lf 9002812838871671652388) (lf 9150666052579047833768) (lf 9150666052579047833768)) (lf 3359035)) (node (node (lf 97318121808009) (lf 1490972) (lf 97318121808009) (lf 97318121808009)) (node (lf 44535523156041) (lf 8265060184905422045248) (lf 44535523156041) (lf 44535523156041)) (node (lf 62129856946225) (lf 13959299128) (lf 62129856946225) (lf 62129856946225)) (lf 3162479))) (node (node (node (lf 92368171745412) (lf 100066498166814) (lf 92368171745412) (lf 92368171745412)) (node (lf 1098981675319574692) (lf 9150395795362336374814) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 2056347) (lf 12617580552) (lf 2056347) (lf 2056347)) (lf 13872496542763149099064)) (node (node (lf 98966046916740) (lf 1135019267223158860) (lf 98966046916740) (lf 98966046916740)) (node (lf 106115624304816) (lf 12215287860) (lf 106115624304816) (lf 106115624304816)) (node (lf 15638241477) (lf 107762072190996) (lf 15638241477) (lf 15638241477)) (lf 3522833)) (node (node (lf 10773348921001831055364) (lf 138550679928856) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 44535388872717) (lf 7600923348458071916596) (lf 44535388872717) (lf 44535388872717)) (node (lf 1941613) (lf 846774597621006374) (lf 1941613) (lf 1941613)) (lf 3293509)) (node (node (lf 15906250923) (lf 1116991671687872540) (lf 15906250923) (lf 15906250923)) (node (lf 6510223433) (lf 9372081002112122585152) (lf 6510223433) (lf 6510223433)) (node (lf 132507192074417) (lf 134153170223166) (lf 132507192074417) (lf 132507192074417)) (lf 3449251)))) (node (node (node (node (lf 1204363) (lf 107212987195422) (lf 1204363) (lf 1204363)) (node (lf 1062952877964951692) (lf 1135017065582231580) (lf 1062952877964951692) (lf 1062952877964951692)) (node (lf 16443285653) (lf 9372081009808703979598) (lf 16443285653) (lf 16443285653)) (lf 2007157)) (node (node (lf 1155085) (lf 1597622) (lf 1155085) (lf 1155085)) (node (lf 35737953443865) (lf 9150512888952648220702) (lf 35737953443865) (lf 35737953443865)) (node (lf 1827023) (lf 936825693676175372) (lf 1827023) (lf 1827023)) (lf 1711436586065756268)) (node (node (lf 253979) (lf 109955994845208) (lf 253979) (lf 253979)) (node (lf 8412634141899923931268) (lf 112163071557696) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 16577781927) (lf 107764757299268) (lf 16577781927) (lf 16577781927)) (lf 3522847)) (node (node (lf 1035927981061849222) (lf 1135030259721961496) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 130306960629901) (lf 918839889314283584) (lf 130306960629901) (lf 130306960629901)) (node (lf 139104127590605) (lf 936852088397889584) (lf 139104127590605) (lf 139104127590605)) (lf 3359067))) (node (node (node (lf 10000343173) (lf 123156241842200) (lf 10000343173) (lf 10000343173)) (node (lf 819754100241744018) (lf 1144037459110920220) (lf 819754100241744018) (lf 819754100241744018)) (node (lf 2023647) (lf 1827004) (lf 2023647) (lf 2023647)) (lf 16712114357)) (node (node (lf 113260302033030) (lf 1008913530995081268) (lf 113260302033030) (lf 113260302033030)) (node (lf 16980091061) (lf 138549740404776) (lf 16980091061) (lf 16980091061)) (node (lf 942183) (lf 90169483231246) (lf 942183) (lf 942183)) (lf 14093884496544902398014)) (node (node (lf 86441664369572064459407374) (lf 864783491727163416) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 99135754527527676485861384) (lf 136353133035596) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 136905372803301) (lf 6494001601647080685604) (lf 136905372803301) (lf 136905372803301)) (lf 3326251)) (node (node (lf 57728185999397) (lf 1080950779503951900) (lf 57728185999397) (lf 57728185999397)) (node (lf 114912858267791) (lf 1135030263614505056) (lf 114912858267791) (lf 114912858267791)) (node (lf 132507192058063) (lf 1044938479589195826) (lf 132507192058063) (lf 132507192058063)) (lf 3342691))) (node (node (node (lf 13355786375) (lf 109964249595932) (lf 13355786375) (lf 13355786375)) (node (lf 11363716797751741530132) (lf 113260301500446) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 1007691) (lf 8560036922513145774088) (lf 1007691) (lf 1007691)) (lf 16577880247)) (node (node (lf 10403094675) (lf 1144019869408149568) (lf 10403094675) (lf 10403094675)) (node (lf 1581121) (lf 8855301938875533361192) (lf 1581121) (lf 1581121)) (node (lf 8929278100447367282850) (lf 90169885884436) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3318163)) (node (node (lf 123158188531870) (lf 900818886352863256) (lf 123158188531870) (lf 123158188531870)) (node (lf 5302231115) (lf 139654620758136) (lf 5302231115) (lf 5302231115)) (node (lf 7315742795) (lf 1098968476816965668) (lf 7315742795) (lf 7315742795)) (lf 3350935)) (node (node (lf 792726454291169416) (lf 13825064988) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 53331750412361) (lf 9371864829330008408128) (lf 53331750412361) (lf 53331750412361)) (node (lf 62129722695761) (lf 16375513144) (lf 62129722695761) (lf 62129722695761)) (lf 3375473))) (node (node (node (lf 109962438189188) (lf 918841536971112478) (lf 109962438189188) (lf 109962438189188)) (node (lf 105015642841255) (lf 918834390145531934) (lf 105015642841255) (lf 105015642841255)) (node (lf 8389402717) (lf 129751499767816) (lf 8389402717) (lf 8389402717)) (lf 16712122600)) (node (node (lf 10671546515) (lf 1080987066810892384) (lf 10671546515) (lf 10671546515)) (node (lf 1597507) (lf 113261777895476) (lf 1597507) (lf 1597507)) (node (lf 15906676901) (lf 103365100175396) (lf 15906676901) (lf 15906676901)) (lf 3408153)) (node (node (lf 11342749829) (lf 927847081589604376) (lf 11342749829) (lf 11342749829)) (node (lf 100344237589254090412032012) (lf 9371810779537410097204) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 110016824881924623630630988) (lf 1044938478783889446) (lf 110016824881924623630630988) (lf 110016824881924623630630988)) (lf 3424585)) (node (node (lf 12684976269) (lf 112162400469020) (lf 12684976269) (lf 12684976269)) (node (lf 123709085573325) (lf 9150512912042392404040) (lf 123709085573325) (lf 123709085573325)) (node (lf 132507057660081) (lf 8707908152260916215888) (lf 132507057660081) (lf 132507057660081)) (lf 3187075))))) (node (node (node (node (node (lf 90119) (lf 3441021) (lf 90119) (lf 90119)) (node (lf 12685025421) (lf 139650191573020) (lf 12685025421) (lf 12685025421)) (node (lf 123709085556937) (lf 9372081006510169096264) (lf 123709085556937) (lf 123709085556937)) (node (lf 1085498367919390896) (lf 8781713156148537688168) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 2885804043) (lf 13087604776) (lf 2885804043) (lf 2885804043)) (node (lf 1107989974220161190) (lf 1135007172259708958) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 1843421) (lf 81373255860236) (lf 1843421) (lf 1843421)) (lf 8389615723)) (node (node (lf 31337759301641) (lf 1117024662070427760) (lf 31337759301641) (lf 31337759301641)) (node (lf 1630403) (lf 139650057355316) (lf 1630403) (lf 1630403)) (node (lf 7449944167) (lf 11409817642) (lf 7449944167) (lf 7449944167)) (lf 3375389)) (node (node (lf 1368103) (lf 1144019866924613656) (lf 1368103) (lf 1368103)) (node (lf 114912724082885) (lf 9150503893848021368884) (lf 114912724082885) (lf 114912724082885)) (node (lf 132507057873101) (lf 129753513033766) (lf 132507057873101) (lf 132507057873101)) (lf 3293515))) (node (node (node (lf 7158066364012550996100) (lf 13086457880) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 7583834161) (lf 1117004865827602460) (lf 7583834161) (lf 7583834161)) (node (lf 134155184144532) (lf 103363220496392) (lf 134155184144532) (lf 134155184144532)) (lf 13724918087124272316468)) (node (node (lf 13758472331) (lf 13826023502) (lf 13758472331) (lf 13758472331)) (node (lf 11511308769138242388008) (lf 9372062969021915398174) (lf 11511308769138242388008) (lf 11511308769138242388008)) (node (lf 12986944728738600517712) (lf 104463000387596) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 139105067245757)) (node (node (lf 1279038238836817932) (lf 136347495137304) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 15503843527) (lf 138551351017536) (lf 15503843527) (lf 15503843527)) (node (lf 66528037642313) (lf 12751994942) (lf 66528037642313) (lf 66528037642313)) (lf 3309861)) (node (node (lf 57727112241189) (lf 1144050653250650136) (lf 57727112241189) (lf 57727112241189)) (node (lf 8707854107422429315212) (lf 1008916279908368456) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1957999) (lf 8707800048277673082928) (lf 1957999) (lf 1957999)) (lf 3375457))) (node (node (node (lf 13221601413) (lf 139651063988248) (lf 13221601413) (lf 13221601413)) (node (lf 1482805) (lf 1144050653250650140) (lf 1482805) (lf 1482805)) (node (lf 6510288969) (lf 76974940848136) (lf 6510288969) (lf 6510288969)) (lf 2023543)) (node (node (lf 5435940873) (lf 112162401181772) (lf 5435940873) (lf 5435940873)) (node (lf 69823350956063) (lf 7527082322370501181480) (lf 69823350956063) (lf 69823350956063)) (node (lf 1876163) (lf 9529917454) (lf 1876163) (lf 1876163)) (lf 140204578889919)) (node (node (lf 105014166282383) (lf 12885426200) (lf 105014166282383) (lf 105014166282383)) (node (lf 128106595147913) (lf 136353267253326) (lf 128106595147913) (lf 128106595147913)) (node (lf 136905372803241) (lf 846770199440212004) (lf 136905372803241) (lf 136905372803241)) (lf 3227955)) (node (node (lf 57728185999369) (lf 100066832744476) (lf 57728185999369) (lf 57728185999369)) (node (lf 131405532684431) (lf 7600959383852160712768) (lf 131405532684431) (lf 131405532684431)) (node (lf 1144046262788374758) (lf 104466221613112) (lf 1144046262788374758) (lf 1144046262788374758)) (lf 3309929))) (node (node (node (lf 13356032135) (lf 138551552344092) (lf 13356032135) (lf 13356032135)) (node (lf 134702322573477) (lf 139648580960286) (lf 134702322573477) (lf 134702322573477)) (node (lf 2056413) (lf 103363220275208) (lf 2056413) (lf 2056413)) (lf 66528440295481)) (node (node (lf 1220629) (lf 1117002671837872200) (lf 1220629) (lf 1220629)) (node (lf 1441187619047669808) (lf 8855355982071061905448) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 7047258149) (lf 97866467393556) (lf 7047258149) (lf 7047258149)) (lf 3178765)) (node (node (lf 417827) (lf 1144013269854748696) (lf 417827) (lf 417827)) (node (lf 13758980235) (lf 927841590876684340) (lf 13758980235) (lf 13758980235)) (node (lf 15906726091) (lf 107763145932836) (lf 15906726091) (lf 15906726091)) (lf 3506497)) (node (node (lf 1400875) (lf 17046683676) (lf 1400875) (lf 1400875)) (node (lf 7583965263) (lf 9371873836529263165504) (lf 7583965263) (lf 7583965263)) (node (lf 13577312605488510795824) (lf 13960183888) (lf 13577312605488510795824) (lf 13577312605488510795824)) (lf 3391859)))) (node (node (node (node (lf 1204357) (lf 3359103) (lf 1204357) (lf 1204357)) (node (lf 15906152589) (lf 1116998268757737500) (lf 15906152589) (lf 15906152589)) (node (lf 1008921229322191048) (lf 9298276018015710412876) (lf 1008921229322191048) (lf 1008921229322191048)) (lf 111830139851395719213236274)) (node (node (lf 13624254603) (lf 1080956277062393896) (lf 13624254603) (lf 13624254603)) (node (lf 9076653868811560468630) (lf 8855337962174994251806) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 2072797) (lf 90169349013516) (lf 2072797) (lf 2072797)) (lf 16980599027)) (node (node (lf 10330573028832560988180) (lf 1144052856904466556) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 11953940559313576148996) (lf 13825917006) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 16040927463) (lf 11946688562) (lf 16040927463) (lf 16040927463)) (lf 3490077)) (node (node (lf 10847144904496058220550) (lf 1008918473160097816) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 130305886871693) (lf 8855446060660679245876) (lf 130305886871693) (lf 130305886871693)) (node (lf 15906726093) (lf 12617859114) (lf 15906726093) (lf 15906726093)) (lf 3490125))) (node (node (node (lf 1409392645) (lf 1597464) (lf 1409392645) (lf 1409392645)) (node (lf 16174817457) (lf 1080977167783411740) (lf 16174817457) (lf 16174817457)) (node (lf 680007) (lf 122609506451536) (lf 680007) (lf 680007)) (lf 16980549875)) (node (node (lf 5301723143) (lf 16644595832) (lf 5301723143) (lf 5301723143)) (node (lf 1414197357364789274) (lf 105564391079976) (lf 1414197357364789274) (lf 1414197357364789274)) (node (lf 123709890896033) (lf 8707908114877520871436) (lf 123709890896033) (lf 123709890896033)) (lf 1139548161054703804)) (node (node (lf 10478164980977407000588) (lf 810734797835190296) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 57729796874309) (lf 131954818023496) (lf 57729796874309) (lf 57729796874309)) (node (lf 108807751488355205487820840) (lf 1062963872007028816) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (lf 3227943)) (node (node (lf 31338833174537) (lf 810734797835190300) (lf 31338833174537) (lf 31338833174537)) (node (lf 100949364644900102929465414) (lf 1008918478931624012) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 69826438324303) (lf 8781695110963702595632) (lf 69826438324303) (lf 69826438324303)) (lf 3490145))) (node (node (node (lf 7231862348606289805445) (lf 1335324) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 29140480991253) (lf 9297915704756752678942) (lf 29140480991253) (lf 29140480991253)) (node (lf 5973286937) (lf 10738532360) (lf 5973286937) (lf 5973286937)) (lf 8523800691)) (node (node (lf 5436219405) (lf 136352529563768) (lf 5436219405) (lf 5436219405)) (node (lf 140200686117023) (lf 9371756729744811786280) (lf 140200686117023) (lf 140200686117023)) (node (lf 1892547) (lf 127552879132686) (lf 1892547) (lf 1892547)) (lf 1148555360443547838)) (node (node (lf 8191210140627843104918) (lf 15033171992) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 128107132035209) (lf 136354475212896) (lf 128107132035209) (lf 128107132035209)) (node (lf 9150666052579048063144) (lf 96768029491236) (lf 9150666052579048063144) (lf 9150666052579048063144)) (lf 3178809)) (node (node (lf 97318121824393) (lf 1008898681950502940) (lf 97318121824393) (lf 97318121824393)) (node (lf 8781650092566125265038) (lf 9298059838636526469184) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 1974385) (lf 1540152) (lf 1974385) (lf 1974385)) (lf 3244397))) (node (node (node (lf 4899282953) (lf 10940039198) (lf 4899282953) (lf 4899282953)) (node (lf 134702859460757) (lf 7600869293167915466782) (lf 134702859460757) (lf 134702859460757)) (node (lf 1826971) (lf 1062924286098341896) (lf 1826971) (lf 1826971)) (lf 13872496543863466033208)) (node (node (lf 10182836929063844724740) (lf 1008918479804039244) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 106115691323553) (lf 9150593959243499175976) (lf 106115691323553) (lf 106115691323553)) (node (lf 6778560549) (lf 936852086518841364) (lf 6778560549) (lf 6778560549)) (lf 3375377)) (node (node (lf 1466531) (lf 113261912113176) (lf 1466531) (lf 1466531)) (node (lf 59928551710789) (lf 1144014372990861364) (lf 59928551710789) (lf 59928551710789)) (node (lf 16040943787) (lf 792724797640802342) (lf 16040943787) (lf 16040943787)) (lf 3195205)) (node (node (lf 11879669925) (lf 927840484519739420) (lf 11879669925) (lf 11879669925)) (node (lf 6510223437) (lf 9372026958916594040896) (lf 6510223437) (lf 6510223437)) (node (lf 132507192107217) (lf 15973449838) (lf 132507192107217) (lf 132507192107217)) (lf 3375481)))) (node (node (node (node (lf 1204359) (lf 3473791) (lf 1204359) (lf 1204359)) (node (lf 1062946280492531852) (lf 927851479636181020) (lf 1062946280492531852) (lf 1062946280492531852)) (node (lf 1080987069898653896) (lf 9298239990318203011150) (lf 1080987069898653896) (lf 1080987069898653896)) (lf 16577880243)) (node (node (lf 11476885643) (lf 1490979) (lf 11476885643) (lf 11476885643)) (node (lf 31339638497305) (lf 9150503881753393463326) (lf 31339638497305) (lf 31339638497305)) (node (lf 1040479) (lf 96766418878476) (lf 1040479) (lf 1040479)) (lf 1144052860663513322)) (node (node (lf 1269787) (lf 98959536390168) (lf 1269787) (lf 1269787)) (node (lf 13490495621) (lf 16912924796) (lf 13490495621) (lf 13490495621)) (node (lf 16577847527) (lf 127554087092280) (lf 16577847527) (lf 16577847527)) (lf 3440927)) (node (node (lf 1035927981128999074) (lf 1117005965339246616) (lf 1035927981128999074) (lf 1035927981128999074)) (node (lf 130306155323533) (lf 9372062981116543303732) (lf 130306155323533) (lf 130306155323533)) (node (lf 139104396091597) (lf 936845484885475376) (lf 139104396091597) (lf 139104396091597)) (lf 3457359))) (node (node (node (lf 4630683653) (lf 107215269134360) (lf 4630683653) (lf 4630683653)) (node (lf 11289920812058490978322) (lf 1080987063388209180) (lf 11289920812058490978322) (lf 11289920812058490978322)) (node (lf 581655) (lf 679992) (lf 581655) (lf 581655)) (lf 139104933028021)) (node (node (lf 927828394254614662) (lf 17046683715) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 12953559221) (lf 123156577386536) (lf 12953559221) (lf 12953559221)) (node (lf 843877) (lf 87970460139534) (lf 843877) (lf 843877)) (lf 1139544861982818492)) (node (node (lf 10551960982613777399830) (lf 11274616856) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 99135164195684672269221896) (lf 113263388508236) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 136904835915977) (lf 15839002732) (lf 136904835915977) (lf 136904835915977)) (lf 3195179)) (node (node (lf 26940786647049) (lf 918821190502694940) (lf 26940786647049) (lf 26940786647049)) (node (lf 100949364644899552838074382) (lf 1117005969500340302) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 140203907735787) (lf 130853695766576) (lf 140203907735787) (lf 140203907735787)) (lf 3195235))) (node (node (node (lf 9597689991) (lf 13087719452) (lf 9597689991) (lf 9597689991)) (node (lf 64325255864357) (lf 105563719991326) (lf 64325255864357) (lf 64325255864357)) (node (lf 761883) (lf 8560027915313891016712) (lf 761883) (lf 761883)) (lf 16712130791)) (node (node (lf 1225023082331209736) (lf 1116998271643877440) (lf 1225023082331209736) (lf 1225023082331209736)) (node (lf 139650863194270) (lf 7379562412976084877352) (lf 139650863194270) (lf 139650863194270)) (node (lf 1925283) (lf 6567779561946705330196) (lf 1925283) (lf 1925283)) (lf 3162371)) (node (node (lf 12886220958) (lf 17046683672) (lf 12886220958) (lf 12886220958)) (node (lf 1044949476249747592) (lf 138554572243056) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 9150666052578913616040) (lf 97867541135396) (lf 9150666052578913616040) (lf 9150666052578913616040)) (lf 3391803)) (node (node (lf 128104984289445) (lf 12885426204) (lf 128104984289445) (lf 128104984289445)) (node (lf 53331750412365) (lf 8855355995265201438784) (lf 53331750412365) (lf 53331750412365)) (node (lf 62129856913489) (lf 15570108472) (lf 62129856913489) (lf 62129856913489)) (lf 3244399))) (node (node (node (lf 109960357789828) (lf 878307491057238046) (lf 109960357789828) (lf 109960357789828)) (node (lf 1098981675319574676) (lf 9297969747952281223198) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 1126021967398912154) (lf 104462731952136) (lf 1126021967398912154) (lf 1126021967398912154)) (lf 136905708437736)) (node (node (lf 1237015) (lf 1135019269370642508) (lf 1237015) (lf 1237015)) (node (lf 106115624304800) (lf 105565196386356) (lf 106115624304800) (lf 106115624304800)) (node (lf 15638241445) (lf 129752305074196) (lf 15638241445) (lf 15638241445)) (lf 3277077)) (node (node (lf 88255274414891845003001860) (lf 139650191573016) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 59928820162573) (lf 8265006135112823734324) (lf 59928820162573) (lf 59928820162573)) (node (lf 68727060930667) (lf 103365233541158) (lf 68727060930667) (lf 68727060930667)) (lf 3342661)) (node (node (lf 12684976293) (lf 1144013269854748700) (lf 12684976293) (lf 12684976293)) (node (lf 7583965257) (lf 7600977402648716738632) (lf 7583965257) (lf 7583965257)) (node (lf 132507191877809) (lf 114362363281476) (lf 132507191877809) (lf 132507191877809)) (lf 3473785)))) (node (node (node (node (lf 1335435) (lf 112163272884259) (lf 1335435) (lf 1335435)) (node (lf 1450033) (lf 1144024264971190300) (lf 1450033) (lf 1450033)) (node (lf 16376365252) (lf 9298276029010826690656) (lf 16376365252) (lf 16376365252)) (lf 68727597867123)) (node (node (lf 1946263563) (lf 12886237248) (lf 1946263563) (lf 1946263563)) (node (lf 66524816023593) (lf 9298086841542593069086) (lf 66524816023593) (lf 66524816023593)) (node (lf 2089183) (lf 1044912086343680012) (lf 2089183) (lf 2089183)) (lf 1711436586065756252)) (node (node (lf 221195) (lf 112155286536216) (lf 221195) (lf 221195)) (node (lf 1630279) (lf 113262583201856) (lf 1630279) (lf 1630279)) (node (lf 15503777959) (lf 127555966599272) (lf 15503777959) (lf 15503777959)) (lf 3178789)) (node (node (lf 1384489) (lf 1144037459110920216) (lf 1384489) (lf 1384489)) (node (lf 8707854109071898132676) (lf 927847088569040960) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 16980484325) (lf 12617908272) (lf 16980484325) (lf 16980484325)) (lf 3391835))) (node (node (node (lf 11074084997) (lf 123158389325848) (lf 11074084997) (lf 11074084997)) (node (lf 1089971177462849698) (lf 1117024657037197340) (lf 1089971177462849698) (lf 1089971177462849698)) (node (lf 2023623) (lf 13959323728) (lf 2023623) (lf 2023623)) (lf 16980549861)) (node (node (lf 1006739465) (lf 1135014320561684532) (lf 1006739465) (lf 1006739465)) (node (lf 138551351550132) (lf 139649252048936) (lf 138551351550132) (lf 138551351550132)) (node (lf 106994141370981130044981282) (lf 792711603501269006) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 14093884496544365527102)) (node (node (lf 88521357615247) (lf 1008898681950502936) (lf 88521357615247) (lf 88521357615247)) (node (lf 114912455614661) (lf 138552156323916) (lf 114912455614661) (lf 114912455614661)) (node (lf 132506789388489) (lf 747687701855387684) (lf 132506789388489) (lf 132506789388489)) (lf 3178801)) (node (node (lf 57727112224777) (lf 1116979577059786780) (lf 57727112224777) (lf 57727112224777)) (node (lf 131405666967695) (lf 1144037462869262432) (lf 131405666967695) (lf 131405666967695)) (node (lf 140203907735759) (lf 12617924658) (lf 140203907735759) (lf 140203907735759)) (lf 3359079))) (node (node (node (lf 10134610055) (lf 112163272884252) (lf 10134610055) (lf 10134610055)) (node (lf 11363716797751741415444) (lf 123155906297886) (lf 11363716797751741415444) (lf 11363716797751741415444)) (node (lf 614427) (lf 792708304966385672) (lf 614427) (lf 614427)) (lf 17114783975)) (node (node (lf 12013707411) (lf 918844280247222307) (lf 12013707411) (lf 12013707411)) (node (lf 35738356228145) (lf 9150449844055423057960) (lf 35738356228145) (lf 35738356228145)) (node (lf 1876069) (lf 93468420816916) (lf 1876069) (lf 1876069)) (lf 3350935)) (node (node (lf 15033958561) (lf 1008905279020367896) (lf 15033958561) (lf 15033958561)) (node (lf 5167996939) (lf 139654889193596) (lf 5167996939) (lf 5167996939)) (node (lf 7315742763) (lf 11006312484) (lf 7315742763) (lf 7315742763)) (lf 3375425)) (node (node (lf 1044931881915957412) (lf 15033171996) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 62127843434569) (lf 8265069192104676802624) (lf 62127843434569) (lf 62127843434569)) (node (lf 62129722695729) (lf 1044939579771912254) (lf 62129722695729) (lf 62129722695729)) (lf 3441009))) (node (node (node (lf 1138699) (lf 1008895937332641822) (lf 1138699) (lf 1138699)) (node (lf 100617327796375) (lf 927841589400289310) (lf 100617327796375) (lf 100617327796375)) (node (lf 6510321693) (lf 130851011411976) (lf 6510321693) (lf 6510321693)) (lf 16712106216)) (node (node (lf 12282159251) (lf 1080987068958376032) (lf 12282159251) (lf 12282159251)) (node (lf 565315) (lf 123157382692916) (lf 565315) (lf 565315)) (node (lf 16443547845) (lf 11007164452) (lf 16443547845) (lf 16443547845)) (lf 3424537)) (node (node (lf 15369314469) (lf 1008911876090232856) (lf 15369314469) (lf 15369314469)) (node (lf 100344827885064449117683724) (lf 7527172400960118521908) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 13429788193594314408036) (lf 12617826342) (lf 13429788193594314408036) (lf 13429788193594314408036)) (lf 3457353)) (node (node (lf 15906201741) (lf 113261912113180) (lf 15906201741) (lf 15906201741)) (node (lf 132505178595533) (lf 9371873840927309676616) (lf 132505178595533) (lf 132505178595533)) (node (lf 132506789224625) (lf 8781695128555888640080) (lf 132506789224625) (lf 132506789224625)) (lf 3219847))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3473789) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 15906250893) (lf 900825483422728220) (lf 15906250893) (lf 15906250893)) (node (lf 132506252353741) (lf 8265069198701746569292) (lf 132506252353741) (lf 132506252353741)) (node (lf 1085498367650955440) (lf 129757942218856) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 9597722763) (lf 100066833752104) (lf 9597722763) (lf 9597722763)) (node (lf 1107989974220161174) (lf 1144014371514466334) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 15101305037) (lf 87970325921804) (lf 15101305037) (lf 15101305037)) (lf 1024123)) (node (node (lf 31337759285257) (lf 1135039058432458864) (lf 31337759285257) (lf 31337759285257)) (node (lf 1663171) (lf 12886392896) (lf 1663171) (lf 1663171)) (node (lf 7047274535) (lf 103365905481776) (lf 7047274535) (lf 7047274535)) (lf 3391773)) (node (node (lf 1324080283297005574) (lf 918844280247222296) (lf 1324080283297005574) (lf 1324080283297005574)) (node (lf 114912724082829) (lf 9371864822732938641460) (lf 114912724082829) (lf 114912724082829)) (node (lf 16175177963) (lf 792726996664057898) (lf 16175177963) (lf 16175177963)) (lf 3375437))) (node (node (node (lf 872488965) (lf 107212987154456) (lf 872488965) (lf 872488965)) (node (lf 1369155863667154984) (lf 1135019264605519900) (lf 1369155863667154984) (lf 1369155863667154984)) (node (lf 729159) (lf 9395920908) (lf 729159) (lf 729159)) (lf 139104933028083)) (node (node (lf 13758472325) (lf 15033983072) (lf 13758472325) (lf 13758472325)) (node (lf 11511308765289616048152) (lf 9372080983420424912926) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 1585320401457348696) (lf 107761535320076) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 139104664527037)) (node (node (lf 10478164980977407000588) (lf 138546786828312) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 13893165191) (lf 139650862661696) (lf 13893165191) (lf 13893165191)) (node (lf 66528037642281) (lf 936856485370658884) (lf 66528037642281) (lf 66528037642281)) (lf 3326245)) (node (node (lf 31339370061863) (lf 1144052852273938456) (lf 31339370061863) (lf 31339370061863)) (node (lf 8707854109071898083468) (lf 1117002670965456968) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 69826572574827) (lf 8781587024572645507120) (lf 69826572574827) (lf 69826572574827)) (lf 3408225))) (node (node (node (lf 11074183301) (lf 107212987154460) (lf 11074183301) (lf 11074183301)) (node (lf 31339638579237) (lf 1144052852273938460) (lf 31339638579237) (lf 31339638579237)) (node (lf 8120967257) (lf 846754804398145544) (lf 8120967257) (lf 8120967257)) (lf 8121147507)) (node (node (lf 5436219407) (lf 113261912809550) (lf 5436219407) (lf 5436219407)) (node (lf 8523341855) (lf 8264952085320225423400) (lf 8523341855) (lf 8523341855)) (node (lf 1876131) (lf 936852086116188174) (lf 1876131) (lf 1876131)) (lf 140204578824383)) (node (node (lf 105014032031887) (lf 13422362648) (lf 105014032031887) (lf 105014032031887)) (node (lf 128107132035269) (lf 138552290541646) (lf 128107132035269) (lf 128107132035269)) (node (lf 132506789159081) (lf 93469494558756) (lf 132506789159081) (lf 132506789159081)) (lf 3309875)) (node (node (lf 97318121824421) (lf 864783491727163420) (lf 97318121824421) (lf 97318121824421)) (node (lf 8781650092566125297862) (lf 8265042170506912530496) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 1080995317913796814) (lf 114361826410552) (lf 1080995317913796814) (lf 1080995317913796814)) (lf 3342697))) (node (node (node (lf 1122313) (lf 139648916504604) (lf 1122313) (lf 1122313)) (node (lf 134702322573461) (lf 819754098831556638) (lf 134702322573461) (lf 134702322573461)) (node (lf 1810587) (lf 855758700152291336) (lf 1810587) (lf 1810587)) (lf 66528306077753)) (node (node (lf 15944596496403) (lf 1135017068199903304) (lf 15944596496403) (lf 15944596496403)) (node (lf 175926222979120) (lf 9298077839840896450600) (lf 175926222979120) (lf 175926222979120)) (node (lf 7852630117) (lf 103364025581588) (lf 7852630117) (lf 7852630117)) (lf 3195149)) (node (node (lf 1351843) (lf 105565330604056) (lf 1351843) (lf 1351843)) (node (lf 15772278987) (lf 1008906384169500724) (lf 15772278987) (lf 15772278987)) (node (lf 15906726059) (lf 129753378816036) (lf 15906726059) (lf 15906726059)) (lf 3522881)) (node (node (lf 1342130965958639626) (lf 100067638149148) (lf 1342130965958639626) (lf 1342130965958639626)) (node (lf 53331750395977) (lf 8855446067257749012544) (lf 53331750395977) (lf 53331750395977)) (node (lf 13577312605488242360368) (lf 1099005865044639848) (lf 13577312605488242360368) (lf 13577312605488242360368)) (lf 3178869)))) (node (node (node (node (lf 1335429) (lf 3383707) (lf 1335429) (lf 1335429)) (node (lf 15906349197) (lf 1135012667535654940) (lf 15906349197) (lf 15906349197)) (node (lf 1080978823360118984) (lf 9372062994310682837068) (lf 1080978823360118984) (lf 1080978823360118984)) (lf 16577896691)) (node (node (lf 10403045515) (lf 12080021539) (lf 10403045515) (lf 10403045515)) (node (lf 35737953542185) (lf 9150485867354883948574) (lf 35737953542185) (lf 35737953542185)) (node (lf 16980353229) (lf 91268860657676) (lf 16980353229) (lf 16980353229)) (lf 16980599019)) (node (node (lf 84628054252196339615170568) (lf 86863432089624) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 11953940561512599404548) (lf 15033876576) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 16577798375) (lf 12617777208) (lf 16577798375) (lf 16577798375)) (lf 3522845)) (node (node (lf 100616656707719) (lf 1080976068271767576) (lf 100616656707719) (lf 100616656707719)) (node (lf 130306155323589) (lf 9150593965840568942644) (lf 130306155323589) (lf 130306155323589)) (node (lf 139104396091621) (lf 114360618450986) (lf 139104396091621) (lf 139104396091621)) (lf 3539277))) (node (node (node (lf 2483134469) (lf 107214463729688) (lf 2483134469) (lf 2483134469)) (node (lf 132504104607913) (lf 1117005965339246620) (lf 132504104607913) (lf 132504104607913)) (node (lf 974931) (lf 1310803) (lf 974931) (lf 974931)) (lf 139104664576181)) (node (node (lf 5301854223) (lf 16912769148) (lf 5301854223) (lf 5301854223)) (node (lf 1414197357364723738) (lf 109962437656616) (lf 1414197357364723738) (lf 1414197357364723738)) (node (lf 123709958095056) (lf 127552744914956) (lf 123709958095056) (lf 123709958095056)) (lf 1139548161054572732)) (node (node (lf 1279072873654419468) (lf 1080950779503951896) (lf 1279072873654419468) (lf 1279072873654419468)) (node (lf 44535120437257) (lf 136352864600136) (lf 44535120437257) (lf 44535120437257)) (node (lf 108807456308923179341512744) (lf 1098992669026058320) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (lf 3260711)) (node (node (lf 57728185999399) (lf 100066161573916) (lf 57728185999399) (lf 57728185999399)) (node (lf 100948774286038799349235726) (lf 1117004869988712524) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 69826438291535) (lf 127555160834096) (lf 69826438291535) (lf 69826438291535)) (lf 3514795))) (node (node (node (lf 1105927) (lf 548892) (lf 1105927) (lf 1105927)) (node (lf 64324987412517) (lf 9371702681051725103134) (lf 64324987412517) (lf 64324987412517)) (node (lf 8120901657) (lf 6125057697579801018376) (lf 8120901657) (lf 8120901657)) (lf 8523800679)) (node (node (lf 5436219401) (lf 138551552819324) (lf 5436219401) (lf 5436219401)) (node (lf 140200551833759) (lf 864791195288076328) (lf 140200551833759) (lf 140200551833759)) (node (lf 1892515) (lf 129751902421006) (lf 1892515) (lf 1892515)) (lf 1148555359906676926)) (node (node (lf 8191210140627843072142) (lf 16107044888) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 1044949476249747652) (lf 138553498501216) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 8855486620552901755048) (lf 801730897383931940) (lf 8855486620552901755048) (lf 8855486620552901755048)) (lf 3211577)) (node (node (lf 128104984289447) (lf 1144006672784883740) (lf 128104984289447) (lf 128104984289447)) (node (lf 8781650092016033906830) (lf 9371846814931498893376) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 62129856946281) (lf 12751192120) (lf 62129856946281) (lf 62129856946281)) (lf 3309933))) (node (node (node (lf 40134926082057) (lf 10603749406) (lf 40134926082057) (lf 40134926082057)) (node (lf 134702322458773) (lf 8264952079822667284510) (lf 134702322458773) (lf 134702322458773)) (node (lf 2056395) (lf 9127264264) (lf 2056395) (lf 2056395)) (lf 113643491687329514818043960)) (node (node (lf 12147925139) (lf 1080976073842098252) (lf 12147925139) (lf 12147925139)) (node (lf 106115557105825) (lf 9298239969427482083368) (lf 106115557105825) (lf 106115557105825)) (node (lf 15906709733) (lf 12617678868) (lf 15906709733) (lf 15906709733)) (lf 3440913)) (node (node (lf 1351717) (lf 123157516910616) (lf 1351717) (lf 1351717)) (node (lf 59928551710733) (lf 7379562419573154644020) (lf 59928551710733) (lf 59928551710733)) (node (lf 16846250155) (lf 8560081975002093977638) (lf 16846250155) (lf 16846250155)) (lf 3227973)) (node (node (lf 12685025451) (lf 1008905279020367900) (lf 12685025451) (lf 12685025451)) (node (lf 7583965261) (lf 9298276011418640646208) (lf 7583965261) (lf 7583965261)) (node (lf 132507192107185) (lf 16376103028) (lf 132507192107185) (lf 132507192107185)) (lf 3408249)))) (node (node (node (node (lf 1335431) (lf 3506559) (lf 1335431) (lf 1335431)) (node (lf 1062952877965000844) (lf 1080973869248479260) (lf 1062952877965000844) (lf 1062952877965000844)) (node (lf 680003) (lf 9372026966613175435342) (lf 680003) (lf 680003)) (lf 16846315699)) (node (node (lf 13624500363) (lf 1491107) (lf 13624500363) (lf 13624500363)) (node (lf 66524279119913) (lf 9298077834343338311710) (lf 66524279119913) (lf 66524279119913)) (node (lf 778271) (lf 97865930522636) (lf 778271) (lf 778271)) (lf 2072701)) (node (node (lf 2080612379) (lf 12214042648) (lf 2080612379) (lf 2080612379)) (node (lf 15369609413) (lf 17047142526) (lf 15369609413) (lf 15369609413)) (node (lf 16040911047) (lf 1310776) (lf 16040911047) (lf 16040911047)) (lf 3473695)) (node (node (lf 1035920284480454790) (lf 1080987063388209176) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 121509793800333) (lf 9372080995515052818484) (lf 121509793800333) (lf 121509793800333)) (node (lf 16980517101) (lf 1044931877552980016) (lf 16980517101) (lf 16980517101)) (lf 3539279))) (node (node (node (lf 4630814725) (lf 109964249595928) (lf 4630814725) (lf 4630814725)) (node (lf 100617462112403) (lf 1117015860944044060) (lf 100617462112403) (lf 100617462112403)) (node (lf 974871) (lf 127555966140499) (lf 974871) (lf 974871)) (lf 16712114405)) (node (node (lf 113259295359110) (lf 17047249022) (lf 113259295359110) (lf 113259295359110)) (node (lf 139101174472885) (lf 131952670539816) (lf 139101174472885) (lf 139101174472885)) (node (lf 876645) (lf 103364831592462) (lf 876645) (lf 876645)) (lf 2089087)) (node (node (lf 10551960982613777399822) (lf 810740295393411096) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 99135754527523827993837576) (lf 123158993305676) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 136904835915945) (lf 15973220462) (lf 136904835915945) (lf 136904835915945)) (lf 3244331)) (node (node (lf 57727649128485) (lf 927828389891653660) (lf 57727649128485) (lf 57727649128485)) (node (lf 131405666967755) (lf 1135020368009855054) (lf 131405666967755) (lf 131405666967755)) (node (lf 132507192090831) (lf 1098976173398360114) (lf 132507192090831) (lf 132507192090831)) (lf 3228003))) (node (node (node (lf 10134560903) (lf 105564055535644) (lf 10134560903) (lf 10134560903)) (node (lf 64325255864341) (lf 109961766567966) (lf 64325255864341) (lf 64325255864341)) (node (lf 680011) (lf 90169080578056) (lf 680011) (lf 680011)) (lf 16712130743)) (node (node (lf 3422724115) (lf 1116999922857476160) (lf 3422724115) (lf 3422724115)) (node (lf 1144019871287656606) (lf 7527136365566029725736) (lf 1144019871287656606) (lf 1144019871287656606)) (node (lf 1990851) (lf 738671706507608084) (lf 1990851) (lf 1990851)) (lf 3187075)) (node (node (lf 15033704606) (lf 100067638149144) (lf 15033704606) (lf 15033704606)) (node (lf 1044949476249731208) (lf 139654083887216) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 1925227) (lf 103365099323428) (lf 1925227) (lf 1925227)) (lf 3506491)) (node (node (lf 128104447385737) (lf 13422362652) (lf 128104447385737) (lf 128104447385737)) (node (lf 62127843434573) (lf 9150503900445091135552) (lf 62127843434573) (lf 62127843434573)) (node (lf 62129856913457) (lf 15838576696) (lf 62129856913457) (lf 62129856913457)) (lf 3285391))) (node (node (node (lf 900812293645844612) (lf 900809546275553310) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 1098977826827436180) (lf 9371756724247253647390) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 1810525) (lf 114358336749576) (lf 1810525) (lf 1810525)) (lf 16712122612)) (node (node (lf 2080579607) (lf 1008919579315667022) (lf 2080579607) (lf 2080579607)) (node (lf 106115624206496) (lf 109963242962996) (lf 106115624206496) (lf 106115624206496)) (node (lf 16443613413) (lf 130851816718356) (lf 16443613413) (lf 16443613413)) (lf 3293461)) (node (node (lf 10773348927598900822020) (lf 900825483422728216) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 59928551661581) (lf 8855301945472603127860) (lf 59928551661581) (lf 59928551661581)) (node (lf 68727060930661) (lf 1044926379994841126) (lf 68727060930661) (lf 68727060930661)) (lf 3375433)) (node (node (lf 11476967565) (lf 105565330604060) (lf 11476967565) (lf 11476967565)) (node (lf 7584096337) (lf 8855355999663247949896) (lf 7584096337) (lf 7584096337)) (node (lf 132507057856721) (lf 127556503011396) (lf 132507057856721) (lf 132507057856721)) (lf 3506553)))) (node (node (node (node (lf 1597579) (lf 2349039640) (lf 1597579) (lf 1597579)) (node (lf 4362477609) (lf 927853678659469340) (lf 4362477609) (lf 4362477609)) (node (lf 14765555860) (lf 9372063005305799114848) (lf 14765555860) (lf 14765555860)) (lf 68727329415221)) (node (node (lf 1946263557) (lf 13087801408) (lf 1946263557) (lf 1946263557)) (node (lf 66524816023577) (lf 9150593953745941037086) (lf 66524816023577) (lf 66524816023577)) (node (lf 1826975) (lf 9395699724) (lf 1826975) (lf 1826975)) (lf 1711436586065690716)) (node (node (lf 10671579283) (lf 113254932381720) (lf 10671579283) (lf 10671579283)) (node (lf 5302198343) (lf 123158187999296) (lf 5302198343) (lf 5302198343)) (node (lf 9076870068535266164902) (lf 134153036365940) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3195173)) (node (node (lf 26940786663461) (lf 1117024657037197336) (lf 26940786663461) (lf 26940786663461)) (node (lf 8117504253868195217548) (lf 1008911881861857344) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 15906676941) (lf 104465416306736) (lf 15906676941) (lf 15906676941)) (lf 3490139))) (node (node (node (lf 13221568645) (lf 131954482479128) (lf 13221568645) (lf 13221568645)) (node (lf 8929043885775664726162) (lf 1135039055815114780) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 1630359) (lf 630578718380752904) (lf 1630359) (lf 1630359)) (lf 16980549813)) (node (node (lf 3288457229) (lf 1144021519816441908) (lf 3288457229) (lf 3288457229)) (node (lf 1564735) (lf 819754099502645288) (lf 1564735) (lf 1564735)) (node (lf 1892581) (lf 96766553096206) (lf 1892581) (lf 1892581)) (lf 14093884494345342271550)) (node (node (lf 105014166282395) (lf 1116985074618007576) (lf 105014166282395) (lf 105014166282395)) (node (lf 128106595147973) (lf 139651667968076) (lf 128106595147973) (lf 128106595147973)) (node (lf 136904835899593) (lf 846768000416923684) (lf 136904835899593) (lf 136904835899593)) (lf 3211569)) (node (node (lf 31339370061833) (lf 1134993975837704220) (lf 31339370061833) (lf 31339370061833)) (node (lf 131405532717255) (lf 1135043457754038392) (lf 131405532717255) (lf 131405532717255)) (node (lf 140203773485263) (lf 104465550524466) (lf 140203773485263) (lf 140203773485263)) (lf 3178857))) (node (node (node (lf 11208351879) (lf 123158389325852) (lf 11208351879) (lf 11208351879)) (node (lf 103915996995749) (lf 131951999451166) (lf 103915996995749) (lf 103915996995749)) (node (lf 1007643) (lf 8560081958509419560968) (lf 1007643) (lf 1007643)) (lf 17114783927)) (node (node (lf 12013723795) (lf 918844288233209928) (lf 12013723795) (lf 12013723795)) (node (lf 1441187619047669808) (lf 7527172394363048755240) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 7315726437) (lf 96766955749396) (lf 7315726437) (lf 7315726437)) (lf 3482023)) (node (node (lf 303139) (lf 1080962874132037656) (lf 303139) (lf 303139)) (node (lf 99740291179273090748661770) (lf 864791196093382708) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 7449960491) (lf 1044938478649671716) (lf 7449960491) (lf 7449960491)) (lf 3408193)) (node (node (lf 1044928033423917192) (lf 16107044892) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 5436465225) (lf 8855365002464456196160) (lf 5436465225) (lf 5436465225)) (node (lf 62129722499121) (lf 12752224318) (lf 62129722499121) (lf 62129722499121)) (lf 3457393))) (node (node (node (lf 1006739467) (lf 1008913529518686238) (lf 1006739467) (lf 1006739467)) (node (lf 105015642742935) (lf 1008906382693105694) (lf 105015642742935) (lf 105015642742935)) (node (lf 8389369933) (lf 639588116658765836) (lf 8389369933) (lf 8389369933)) (lf 2056315)) (node (node (lf 12282224791) (lf 1117015865977405536) (lf 12282224791) (lf 12282224791)) (node (lf 581699) (lf 131953475846196) (lf 581699) (lf 581699)) (node (lf 16443547813) (lf 103365234393126) (lf 16443547813) (lf 16443547813)) (lf 3473689)) (node (node (lf 12148056197) (lf 1080969471201902616) (lf 12148056197) (lf 12148056197)) (node (lf 100344827939109294114947084) (lf 8855337974269622157364) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 13429734148749317144652) (lf 107763280150566) (lf 13429734148749317144652) (lf 13429734148749317144652)) (lf 3490121)) (node (node (lf 12685025445) (lf 123157516910620) (lf 12685025445) (lf 12685025445)) (node (lf 123709085573321) (lf 9372026963314640552008) (lf 123709085573321) (lf 123709085573321)) (node (lf 1085498367919587536) (lf 127557308317776) (lf 1085498367919587536) (lf 1085498367919587536)) (lf 3375485))))))
set_option maxRecDepth 524288 in
private def p30415 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x12343594f7d8142049a7bdc36108e93de631684da9e9b124423d86811e993dde0868eb90cd90a1640187ee85070a0c22082849eeb1c343d788089ee71a1c7b8c6230d393d167a286689c47388c09a4f6f8cbe3d5e24e8f569edb14942f34f6b8c920b0c77b4f69826a3b441724f67877a02e27b2c4950c920b0c34482250d763d8e76782e29ec302fc1714ee78c923b9a770c491088e11ec770475590061d523f6ceff0fd93d7e32c865d09b53d7624c8409095d1d9e3b487669eb720543cac7e10f29385670a8f5988ba04aa7abc68b0d993d5603581109d3b18fc74e4f5380d631ba7a8c0a100d630fa7a7c44708fa129a7a6c6bb1e02129a7a5c44b1e93149433844a3888a0fc42514f478d1a1aba7a2c43306713d0e32b86769e83121c20384ae9dcb14ec77284da9e7f03a40944f3d80d6042a772c5830d1e1aaa763c1170d020b1c0948ec71dc93cee22283f309493ce624684209e2f11f477d47118eba1d9440787af0e221eb478b81349e6f3bec07b87b1026a1c6e3b4871a9e6b343c68f825519f53cce3d48f318fe61bf2797c6550ca2136a767cecf10193c3678687109e5b0ef42e34f2b8d261a4426d4f298d221862793c48b08413c96188841c9e471ebc3d6423b81ba08ea790c11902513c7e0948f1d8e0e1bea765c11701ee3b2c09a4f1b9c52043203dc0f71dd501e603c800900f53c6624486ae9dbf14ec76f47eb8a1a13bc3f54f178856129a78ac5210cf53c4e03583349e231a1c34e4f0f8b6a16e426d4f0b892a3c2a786c80f0f493b9624a8ee49e17129c3d2880f1dcb1c444068ee49deb125477a4ef989323be2784c8090f5e1c340944f0785c23c163d687af0ec93c0e2a1867a9e031e9477fc80f10193bf624785950d613bee22484a69df312142594ef78d762034407875d05c13bd623d8ecd1dce200421488030f4e129a779c4991da93bc619083549ddf38f434e4eed90062002775c4970582046c09a4ee990061de2773c4950d023b3435d880110062042772c135086e1aea771c50d0d953b8634e84a71c7b38f44004edf8ca6127429884db0d2616d43654edd8c6e390c26d4edb8c361a7276cc6270c62136a38cc7af0e313b5e71f81288e0f200c3834ed5891212ca769c7ad0f5e1fda768c7111d9f203c3ae4ecd8d021a72765c1291d931c44763c80f0e09397e24c8e5e9d8b194c761c63b0ced05ce01b81729d83122c188841e9d7f0a7c22781108a3b147428d84429d7b15b42e24ebb8cbe1b3226ac4d109aa03841204eb98fee3ade3d787009d6b13bc2a64e9f8a123a7a1c6c38d04213ace04a84749d5305b47544eb189fa190a757c55f1d4d3ab628981cf1cd13aae28685c49d5303741338e649d4f02140f34ea5890a1082751c6571d43152433c4e9f82be06840c44e9d891a1aba74dc3a70e391dce3d1877287371ca438e438d871a0e6c23a4e9986460d5274bc0dd008203ca74ac55d0b013a362e78e8c9d270204051430d85fa0c32748c16d099213440cd801504851f4638f87d1044d3a3e0b680130036066c26582429d1b15642be47eb8bd6153a3e1c7eb0f851b9e3fe86e68dab1cdc36c818a800f1b540034e8b829202ca744c5d70a593a1e2b784749d0b1fac3e647438ff61d0a371c1110dc61c0a3a2c46f07451ad63a287eb0e6d1ab635684650d693a0e03284429d0314342a74e7f8a1a15323f4c7d70fd139f62be82270fa21f2a36bc55d02c61b5a734c05f032d1f463fe873e8daf02041bb857f0f921b5c73446dd8dba1f42394c7fb0e5139ee0b3804b0a02060a396c7c90afd1b6636c872c8f7712f436e87ba9cf30c1403083c50a2e0ca273bc5a31ceb158c2b284749ce7089c738c7290ff61cf239ac10105151cce30986428def1cac3fe87348dcb0e9c37246db8606012c280831a81db03b436d86f6874f1fec39943a1874e118c1d04e6f8f9e1bae3d186ea9cdb1ba4735c7eb0edd39a639981e69ccf1f34390c7eb0e4105de275803302ed399630982409cc71dac18747b78db21edc25e4e618e661fec3e44e5f890a12c20c5c16300a6062a72cc80f0e212fe6279854a817713e435540b98172004c05d4bf59cb22fd45fb83d917f12fd61f783e517e9397614e829f1271396e15089669cb30fd41f483df1811395e0288507031539560f081db09ea152a370c09708e91b7e048856703d5043e3fa87f70dbe1b843be8701067210d408745558fc21df22a9c555097e154a729c225129d394624c844298ab06ac0cf8c549c9f12642594e4d89320fec1b083c8879b126c1e64e4b867e110a724c56d0b8d391e36485c88b87390c2e14e459c3a054409080249c8715ac2b484749c8311f409384a51c7f1c1c71ec8030f4d38ee1ad837a9c73127422186c508e938de24c83ff1c66118c2574e3589360c841b083f907910f3619083cc9c670c8424c83ff079138c624c8405090e12ba717c361073938b630b82408b9715b40f545c98b9613242e44e2b822238a6388880f0df1389e32f82d49c4b125c08d8689026e388e35d87190f5e205a710c1190559387e282855f0b65387607d811f02a1386e278854a8b370a4c17045898b12166c26d4e198142034270bc58b0b3a136a5b4c97117420a445b44e1588f20fb41bd4e1389220fdc22484aa9c2302240468474847f037411f4e0f82be05ca706c0410151) (ReplayFast.packedGroup 6 0x412627e831aa08f11741d750459c86171a821c7211c1d410632f86cca07f13cc18d503989063c4239ac18f0e6940de81c8668a0671ecc8199037061240f630d8424a0773b4c255503988660cca81bc5250ce540d63d284aaa0671dec3d98525066610cc33850318d161b2a817d0150d95406e1ad83ac9f871c1c3f04f9188fa40a27a7c41d084203c418d4f3f80920c6a79dc54906ad3b7632b86789d970c841a74ec7807600fc20f4ea782023a3602d84429cc70c5c20e4e5b8c3603942114e57890a12ba722c61b0ae61a62720c0fd004938963148edc98ab0bf4731480f8926406a401c2911f851ff62418ec68ff7125c765471189221c42087c44d021d1fce24f8e448fe3124472047e582363e423f0c4831e7d1f661638e248faf124479d417389da05ca3e9c4831d991f2e2488f4e8f8f137c74647bd82c23a9a3dcc29d1cb51ebe0d48c548ed306c472b417782be05da09bc497026d061e0b0818689571244255423582ca08d20c4c1610311079e0b181e686170bf4185430f85fa0c3a0b8c15f02e10ebe24983ae8953124425446bb892a1aea09dc497027504ce24b81328273125c09c46bd892a1af235cc4950d711b0624a86c0876b124c1da43b389260eca1d6c49307590ec624983b082eb057c0ba47598ed21d623cdc7af0f351c363d7870c8eff1ebc3bf479d8ffa1e723b6c7fd0ed91c7e3fe871e8f6b1ff43e5478b8fc21e2a378c7e10de110e63f984388f671fcc3f8474b8fe61d2a306c8030c191e1640187848f13200c3c4474990061d22285c80f0a151e6640787988ea7203c3a9475b8eb61f623d1c75b0f8d1dd63ad877486bf1e8c1af47518fae1d4237ac7d70de912f63fd84bc800f1fec00347a18ff61f4a306c7e50c19142e3de850a897b1ecc25e479f8f7212f23cec7b5097911863d084608f371e7c23047998f3611823c2c79d08c110e63cc843886bf1e141af47838f060d7a816c6491f131a2408d8f88a057141c0c6c1610319128e24884a2826b125c09a50298892129624884a4a04f006c1204f2589163c9235fc4950d7d3e5e2468f969dc71274771423b82da08ea76ac49d1da93abe0b18eae9cd305a473446df82d61b7a732c16d1cc938b60b68e2c8b9705ac2e5418382ce060a0ccc1690331066e0b4819a8963126425844af893212ba0cbc169032d06560b48194832705a40c94369860e0da218dc30306350f2624d83c886530c1419441eb82d607aa1e5c49b07950f1e24d83c6879f126c1e746d3893a1b4a365c49d0d951b3e24e86ce848305b4120424382da090a11ec16d047908fe0b6823e829f127c0a7414b893e052a0a6c49f02991b3624e86cc8da3127436850258d163e52811c2cb1edd3ca632c8f289d5b05a47564e1d893e3872810c03f00e53b9633b867d1f3a19447724151893e054280fc323088540761f585791c05406e099845d075d40661b083a28dc71b8c3d85017807201ca7cbc63d1f2d3b8e32e8ee2a02b18f43168f0ea0271a2c75d43378a520cda2c1c5831ebd404624d83210885403e3aa8712a01b03fc14350018932121c20284b09e83088c2f34e858afe1dbe742876e9e2f120c7904efb90121e363d7878c9dd312647a047ad863e38ec19a8ee90f111df627a854e8dfb124477d87ad0f521ebc3f987f70dfa3f02380c4911e2d0cde037844f0542400421b843302221bfc38087e10f5e1df43fb83370ce6402e184861b083940263f084330efa0ce27e0c44f054201bc2948fc0894f124425350078d0e3b82802cf1f02113e4607b8f90a003113c1508529200219c421a87f50fee1f843d7877d0e020cdc08490038612039420f5001889e0a8403785291fff044475c86709ffb192434084830c46200434e4ffb8fde19a27f3c6531fcd3fe624b80f702693fde1ed8fbc9feb3cc40884ff381ca10827f8c68f0d1a136a7f7c46708e61aca3bdc7f30ef53cce79981089fdb0b7c7d381109fbf163c7ef4feb851e37327f4c6571fcf18cc33b4fe588523bda7f1cfbf05bd3f863d88f210e1f1da43874fc19f8204427efc58309b53f762448f5c9fb703947904f6b892a1a247b5480d901e125440686ba9fb30a741704fd79da619c27eac7091e6204227e9c0a118893f4632b86350ced3f3e23e86891f9b04641638f0b9e1610ac711c4291c453f2e32b867a9f9318d433e4ebb893e0b3c75d4fc7814204aa7e2c0a107da32aa7e1c0e91f520b9a259c49902aa12ca7b4c4971ed13f0621b86709f7f1c1c3af4fbd863e0ce27bec4811ef93eee33d851108853ee632986769f6f09440944fb588fa045c79bc4971e6d3ece07b810c9f6301a40884faf81ca04a27d6c5550dfd3e862408fa08de71da43794791901e1e42089cfad0bcd0426089842b02111c0e381849307621da43cb4fad9dfe1f6a7d5c45f08a604a27d4c10d1f4f3cc43b04fa581420f640684fa38ece0b9a3efc7e10fbd3e86050812e9f3f110433b4f9d8caa14c433a4f9b891e1aaa7ccc5270ce13e5e189841c9f2b127432986cc9e7318cc79c4f93891e1ac27c8c6870c923e22400c66d050b0a144004ed1858203dc1708ed11dd53e3e776875e9f1b120c0748f3f1e3a04327c5c6891f130b1c711c4951c453dde2278f769def125477b4f8781e203bc0124f858c463b827c1c52506713e0608c8f3e887f10fc21e82869eff)) (q (ReplayFast.packedGroup 6 0x47b615c912e9bbb0aac6c64d8b9bba0aac6c551eb8de61ec28f4c0a101a9479e1fd84ae9b2744fc2a64d918556362205dc48d0c7a02ec20e4d879b22364c1558d86a1bb1bec3838124a0a71c1c8294db7855634126a9c24719f9353e0d88d3a99c7111c2938fd7094d338689a8f8099ab33846718d5304ae3352671c25504a6338a670cdb719c209646a7412f8a324372092c12508aa04ba8f2c447094d163e246858f0c7a1aaa8f1c6cf0da2197479551638a8e458a8f0c4790949477e02291dd810e02a270ac7a70f121c1c23e8e14a3b7022c05451d9881a475e30483bd0c014756023804b083d474e26684d30b8d4746263800f09b203cc3218420a0771ac42c186ae8b2b16543044f49888e0fc481d8f48a39f11ec25244578e2e1e5438a8497015e0c7c21c8457075d049e38980a10902049a086c44f0219472e23f91caa39b116c1d651cb8d0215e42428e5f07a20d6c84d88110f123bb41bc900b0d3144161ad85ab06fe441435c51c989ee190a8e3c485237f10748df8420a38b385c35851c3847a185630b86150d994706210841d01ba46fe02480f2a37b1a043f6c66d0fda1ae28ddc009015146e6238815082eb44440ba51b78082011420f502f8a4a38222c1c68b0b0640ba8dacf5f0da146ce04380b6a363112425351af8116084a8d6c52f0f461c9a8d5c46f0739403e80782ac829b047c07d814ca353444418551a7891e46962d086b0a3471e9c38051a1877a10428cfc039015146761ea835b0761466e10991998436022c0f54f599eb20dfa8cbc5970d61465623786cea32703dc4d750b19c9e119c23282cd2162464616686cca2b315cc8ac518f8ae61a7a8c6c1171ff1462e2bc91898d0e1a7a8c3c06706a146161b48474a307188c80351818f3620228bfc6930da545f639086e88dbf084436f821a9003188c400517b81b2040a8bcc2c714a53c6e07b8f1b1ff10d0e1a18442a2ef14442878442a27f13c489f517582c605ca8b9cdef1b7a093c6b05155a2aa12928b8c66d1da612928b7c64912e945b622787b31e6219c421b810ca2d703dc5415169815e33228b3c229043520064008f72a2cb0464241812aa2c70c842008354a2c30fdc25450ef88fa43ba8afc6dd0afd45762bf8e6103cd456e1d381e69c5f165471751598b4a18028abc6571e05455640687a4a2a71c343ab515180d204228a7c48f0b2a0e723f8c3ed01421fc28a6c543069d452e7768712a293202438687e0a28f002c03a4f8b8c92045c07b8f8aa28b1e6438251438c363ee28a0c09100491e0e3db8782a27f13bc356513d89de19f289dc4bd0ed544e63d387071e2d44de78b91359c7e1c02899c10b022209241564fb185423ec2898c30708e944be11782f2a25b1ec437980d2a25716f41e3512982363fe2893c6571f720b2c33d86cd0da218e4892c50d1e55448e36686d11f7219ec34986910a1a13c426d4f0b82360b1c3448f0aa2431924336479f8f3e1dcc18551158cbe170488a511f8d26171a88ec2a10a4e19ca88dc5490cf544660988156a22f02bc099511585963cac36650bb823642ea889c1b51b3144463ba8726a21f17042df84daa21b13e418d51038d961b342d282bf22060eca885c77f1011442608b8134a20f0ca4221505b815e416a882c78d102d440e3cb871b026d44063828e590f22433e86781329f4b3e942e9837ea1ff37a487ec4f11c3643ee26586428eb30ab43ac880aa1f33c8c25350f78c22190a87ac321078d43ce2c48ff10d5541363838eed209943c622d837ea06f1ecc3bd9036a1df045c09450ed8b7a1b2a2c1c58f0b0543ae1ad8798a1d3001c3e450e78a8a3f22872c0af026d438e18f901aa1c3151433d50df8a8a19f286ec05f033538be1fe8e2e8e5b12f4396455b8ab61e6286dc6530cf543662b985e8a1af15cc1d250d58d16434e32986ca8a83150426d50d18f2a1eaa867c435075d43361848352a19716ac864c3b3076210d422e8132a18f01640ee41278e0e049a862c43d079d430e167814ca1830c241bd470381ee02bc381810ca17f14342e350bd815e1f6281ec06b207942ee1638ff8a173011418d50b7875a3d6c35c50b59d8e078a859cf31101d42c6220814ca15f0c7c057880f215b1dec19c50ab8ef60cd2837c0ff0cbe0b3c143433b889a186c2128309067641bc19a50a9886a0442853c46f0749429604d83a4a147197c16786d2a1431e2c385509f8a92150418d509d80aa01d284dc68121171924845509980ea425e00a80f2a12b1e5438b50939fe211d2848c6810d71423e14c810d211b10dc336508b8b561ae2844c03f00720e82843c45d06f542161b184daa1070d8c1ce46198cb608e430c508188b61ae21b3c4db06ce16dc1e34ffd889e0a647fe507f8ab2137c297907d8afe41ee3da87c0a0f31e541d850778d0241d632486b8a0e700ec03a5071803603ca407c7150f26203a837c4350cce044281ec525207941b679c863301ca1074085830920d710d419a503d86760ce418484350866042c33480e5207941a62b985e4a0cf1a24832c6490d753fce30d8ff2a0c70c841e450619f3a3fc4357505f863a0eca82ec6491e99416e18f83ae9e8b14947a250598bae0ce2720c1011c81415e07b81170265415678084a6a0a71e9c2524f83863e3e0a828c649209f1a0435d504d9f561a72825c5790bc9) (ReplayFast.packedGroup 6 0x4c1e330865b1c2d4c1636d92828327064c0ca80630a394c0e752904924d54c061a48ec706354bfe04b81ea8707059c0b5821086fb0df42288382977b0b1c5de52fd8a4a37fa97dc1e303b6144c70d4807a512201a97cc17922cd4bde2e68527158540fe1a3903e8acb13e42b285a2a5eb159c2d152f3845a0be2978c4c109a2190a87bd2dd23911a563088695098243da977c05500e54bb61659040958f0a8468b493d958e257414b893ca5d70a0c14580fd04814ade0ee92b703c54ba607b9116a5cf0a8455a52e58cbe1b42971cd991bb2175c6ea52e18c264aea96fc4f709f2109296ec4c309a2168a95fc623257d4b6e1ea91e0a5b315cc10b52d789fe060a96ac2c716a12b1e14c82a1158d4b4e38a8f311f610c9e19383cea5a31a2c35852cf84261a3c8cc52cd8c924ad2863d0c703c54b2e71e8f10a59308b417952c785960bca962c17f0435161e2c384daa58749c40bc90c7a18e01d2960c2c720cd4afe22384a70f521ecc798908ea57b016403b52bb89fe190a95cc3cb079e0c8420a52b780b2066a142c2850cd54ad607b8f88a31711fc8c58f8f9f1e0b8a959c009001602ca778c3ff1de142561ad80af026642541d74f6982360b047b452b18d3e43c622990f0a55f188c956c5790d353afe16080f7225238a475f52ab889e0a7c3384fff889e3ffa954c17903b54a9e1828442a54b1274246868b1c214a8e6e88dd706ee327a950c16d02d20a2294fc055007201da94ec85510a60092335c66b085219ca94dc27904e2184c12152998c921a242d590b6a52f0b0c50251bd8c9246f288ec47f23153f1e2408fc69f63113c7d848f7889e4472306c2b511ed05c6272817088331064306435f86020d7a94ac2b7250935162868d44a3cf121c8f3529380ae45ea861c0ff218505ce0af8172a163054c8585291891212ba947c68905864192946ce511cae0eec73c85170812171a93fc2330562079410b825f04291d5e2d591cd0d791c6615687570eaa1c64408927ea517128c1f887ab25131f7c2f452878cba19647958f0f0d9d0efe7288517077e171a213c689084d4a1631a86aca20b0f5c8825283890a1072940c2b505f137f62438e4e9bf71a5423a4ce99bf6368c2e98dfc99b33354674824719b1317e2e283ce98b711cc3584c4f9082149441b4889911223f23d7cc4f18be1ebc6a081b518b549fe08d927d858e1aec21b8134a4f708bc2a281e0a1cb0b1c872527987fa453e1818307229d44ae1838305225549de2cb82bb0d59317e6278c5f1a96068c6b7514d86060c148a652759f2238fc7c0527381fe0a2a938c1790452078a937c29f021949b60bc82728ac748042d185630d95412e1f7904aa4d7121420f5269a2f6036400480f28a8314dc2a046a18ca6448a34dc69b08a61a82933c499093e055a786c4a91e1a04da932c8af1162136a3b4c1610ed1498e02c8072a4c3144c0ca525d83a249720ccc5190331497e1a680768daf13a436b525d8a2601640cc525b8aba079a7ffc0f71ffd496628c8194a4a716ac4ed5245a4a649125a1ca5f015e2d0a92bca55015e2c7292ac5590afd494e24e849f24a30b041618a64a49f3c2c4f2524d80b2065a925c0592493144c0cb5239a47230ea923c47b1e15491624e849f248729541638b26a4830b541434fcd89061a1c7e6523f80a2489291ec1cd2477016428c8196a4730ad4618c499093e056c6184085810a079a91bc051031948d61ca91a0a467126c24e85c8a463157c0f3522f8bae48b6282852ea457014c9125229957a0b1c524522780a60632912c509031916362c684daa447014c81552218122172a90fc7a30e6148762e685c8a43714647344e9b9d36079a90cc273083609c290bc0291c1d4856032805f0791484e275920f2423399c2bf51ad8a0a13948d6920e9e5b158428c85ed1e59483e0178e0ea41b1b6c18d803f03c5482e1a486daa413123423a5207896a12e42bf52058102079a8eec03923b9480e278850d0ada386c31484daa40315842d14cd399a633f41298d16a3ff1234319841ca3fb16ec19283c6a3f7122c1b083fd0b2247e618b839ca127123c84951f789de13dc33a51f5888a0f6c25251cf888a473a40bc44b0a4a40da213c3e10b56109c35c84290866129486883ac884f205440b87951e460eb421384a49ae711f46b5cf07094d354601f84f306960c6a62cc8610a4a216a628c297053224e23f6c6490fd9221e7ab8659057231446b58023110e408c1218dbc98a30ae47ab865d0d161b3c8128c5118b2364c2f982f29a9f0cac2a54c5198a231660b58167001e007415c8229042608442d080a898a30ae4443816d02ce220c6a88c5102d205b40d28d7298a305b46dd4ac989f213f43564ac3959214945614c4f98a206dc0d581c3189d314662881bd034a3162628cd4f18a147ce0508b389ad735ac34580baa3e30f242e351ef84f2362e06e82429ad70ae47ab868b0d9e3d7c2b0848d0d6105c60d281709a8b17ac75a48ef827a023c059488991fe1494470488785721a2c24686b1110e07cc1794887a0463d5c32c865d05721a2c24686b111ee47bc81285971d6a23bc8f88d6b0d62362c6a281a5110e222470b51f185720aac6ef51ef82d2066400c8e1691ef08a417948ef84060bca471c8f711de238c1f588de91df0fc41f388ee91ef23f447083dd11ed))) (q (q (ReplayFast.packedGroup 6 0x441aa04c68b1e314f7e16d936116d14f1e07487faa50b0aec9424ecb87f23b2a9dcc47907da12a2901c49308f243aa840c48d0d161aaa67cccf91bb6094c6b44fa581b603ca369c3f3278d1b0632f86d287630ecc1d8843321010ed69dc87a4827304e409b8435086e117422f83b51eb61b02378c35b07b202bc24080a1022e04cc9c987130e2e1e243788fa4a06b13a41bb92029ff3009c26f83771ed30cc41854bc7a7be2f1c1fa8be69d7f0b0408d84471d7e3fe47b48e59019e40d2a03c47d094d501607281070675500e08082868a7f0b4481245358a7e14d479553cd8f2239649e652ff88f612a2864c0af1cb21e4482382bf0da216948644e91802e00740594e638c6e398a2b2c16d02d20a0c44b438987121592747c57125fd09ee13d8e8f1d2207aa836c48d20d940ce2259032a3a300848e8508f889e423a901c03118a940de0b5920288af0f7c22b47ad889640da1e9c3d30f59431686286d0a80314d433a46078c0e0e3c30053ff88661b029fec47b25964db29fdc6331e4949f608d8eff1cb21a2493e53f9815e2d129bcc09126f14e4e057939307614e069c087b0a7ef073c11853f58a7619e29f9c80d0eb94fc632a867aa7df0c1c18183a4a7db1a0434f47578c363b3235fc6bf08661d5a193c361064d4fae00c801f060a02cc1e450478f2239640578139026e10d4823533da67a259a782cf0509554fa6149829f12c94f9e7b98b70a7cb05e455e4f6981ee0a7c7b453e38b320e8a9f0c3f709554f7e1f983f717914f7628b85c68bc714942f153db874a0e841b08412a7b311ec76643cb86c20f2a9ebc5a10d654f5671e869ea7a70d841fe83a28a8f151c1a74f7b89363dea9e8c319083d432e05790caa79f3b047548f24a707111c29293b307e21ea49c19032a79b02bc8644ce38542338a9e5c2cb12853d160358f44a0d3169483447bb8c3a1eea9e4c36107f243d29e3c06b01a547d632f82cb0da1433e1ad80af219d42ae1ed90ab23e94a2e292928aa78b0c942215015a2ee1532794c68b0b1e40547948f0ea78716ac50453c1801e008407953bf81ca1092986c2bb26194ef6345858f15814a1e3838f8095834a1c3664297958224ec14b895895830a641508ac0a74f4e9c17053bb85c61d749dcceff251d4cce07293a49c373b8c9998e1b0d554ede1198288a76b0fc4225848d20654ece1f884aaa7631d6c39853af883e412421053ada1f21d9249bc293053a0a7c49b53ab989a33f40d18d009f5f3ebc21053a982da05a414653a78ebe1c1c7d553a58c7e3a929d1c61b1d494e8608b80e91e354e7e0d4923ea73b0a4c4a04f7f8c7e3dfa9cdc4650d991d363a682a2a733039478b5397863e0f4c19a412d813604b29cac4f909ee10729c9c7970e3604ca78ecf1d1f654e461ac8798a71f186c21150c186b643029c6d13522c94e2e40987b30cd138ae07b8e2b02653cde23d8f369a23149448d42d785ae34429c4c0f712e54e1e7b0895282e305c41cd902a8fcf12f43f35385858235ca9bdc0af168d1c6608d871881db035c0764f61a6f6244c77c894d088e4db43d287a70f623964383876705823d829c1c0e522d94e063b382e28e8f089417140ed81da1d1a872c11b21c93d8608b848302563d8409b537fa072026c404870d22c94df67088368a6f70a7c68b537980be02ca9bbd1b701514cee1bc93350d314ac699d85bd0806118c23283c7087a1b2a871c579090602841f7812b0e161c3c3c5880b256142861e990e286f70d6c850837aa6eb111c9b653738d0e3e3c34e5371853e25029b7c317250542ae85587a8a6db11ec25353418eb61c9a8b8c44722e13e8e7d187f8a11b10ac8464333866608949a0536b901640e235ac2350d6a079a758c41f1d6210829b4c2db26cf0af4690536588fe1a7c22d83789eeb3dd4095533186124cc29b1cd09189a06d467e5101815e0d6c880812aa19b0c748664fbf89020284112812b1f7e0b9a199c52508961ecc19984331e95088611082e6a6c30a4c14f8956a6870d6c9a1535f8a8e078a9aecb4b0b7a2d029adcc9518c202f465f53598cc2407a9abc47f1e214d5632490bca6a7100c72b53519dc6152a9a7c2931ed54d361ff84aea69715c41b45349844a0b9a9a3c3d91c75125e057835b08fe125c08d82c10d0e04dc84a871308621e128c5c2c123154d160f282aea6870f641d74381a66a0e0282dc3e906b6416a9a0c76105cd4cfe19083ff06a14cf614c8b5ea6630394935500ba36e4c0a5f2cff1266119ce2018be486671ecc3bd867320160cca804c22516a93ffe7ff90090dfd4cee20184aea12b125c84a442d885a1e1299ccf0f0d954cde32f86caa12b0d6c05783d9212a04cc21687850e254cd6184861b25053ae6227806b0a4a044475c866aa66713bc2a553318d621abc3168e16a65f0d6c3c88799085a406a26cc4c709b2190a996c4c10b2607ac10a532b80864b5a87dc4bf21f54ca614f8ed08eb31d647885327898a135c3215325898a13342a64dfb89ae134c1838dfaa6471314266854aa64345dc2a54c5f899a0c14269830718bd4c7e043931d80aa02ca98dc28b0506196c120531980d6313298bc07918994c5614c8b6aa6271304264854ca623011c0c1530f80d23ffa159c34d0aa505960b1816505654c360bc8278a3df47bc139530b810e02ca984c0dd0481) (ReplayFast.packedGroup 6 0x115e07b86f08873115c21c8459222d52c608b94b11ef93cf62268f3caa070b3c97250b3815e0f7c18f80f721663d52a80cfa5001650c2857c44d00d642baa05c43d0ca20d9a741ce83281553fe00793c1260553f6011801101e64c0aa7dce571d4a4a0c2798049207e0d1c203854e9d93045c8778ec9026953e671f8fc6a9ef0d3420a54e583a2492a717c48f1c5d08fe309823e8a631954298867a887712348ff86331e7219f433b830309e601249e0843b0caa19447d284db1fe25392a7ac4cb0cc24266120828698cb00ec84c406f80de31929e3c2c7278d3b9624686331dc93da60158f68a10318fc84054f38032008c08192a69aef0b2c14545358ca614d433d4d6d9aee06dc6b651258ca6515489286cca9e339e40a85061a3fe18cc2468ac920c153be24193c6a263007c0118123226153b60349004a9d701a408d8e2aa20312048804f8d822e03dc7c64f1b822e3c6aa74c1551df140ee246868b2075539e2048e56a9cb39d435554e3872240fa90fc4f32171062e283852f243e062aa70c7a10b653b4e06b8ed2a94b141c02994a4a9bf1dbc2bd54dd8a0e5292a6dc03f2219340e6818d0aa9b30cac03a4fff81ee113c14f852507ea01ac7ff8f54a9af186c8e054d580d60a7c1fa852505ca1d843bd8f3129a7508c7aa4ae9843e2ba2a68d4150ebd0ec638d88190e2e1e5405785ab076135ce1618d72a99f195c88d54cd89da0c34888d11102e5532e02f80b6a993430c23990a2a98f0c7c1ef83b2a26b0f8ca0f46198d1a186234dd1351e41116e77d869e87031c2c387878b10161a7c34d845b070153160bc8276a57f120c07492bea95f0394a615195853e423493750c581d20a4486281250e121c1c798875f0212033c17350c5819a032c7eac2e71f4f3e9c08447f98fde1fdc3fc87071d6e1d9c0748291024a52bc0844c559faa049204fd1952189001e04f809d000e3152a61c63b1e4d530601c8075297f004c05454bd82a63bcaa5dc48101424d1a19dc33b01ca04240858667020952e672c9108a96f1c143838eff0f4e1aec21484a6901b1c14322880ca96b168410b54b381ca3df28f5d1eb0951440608b80a107b24402a58d0cf0e0952be06482e6a7b3186c9ec54ad8ad60da2a55c39123bd52a61de85c8a02b13d480a531189fe4c42a53c16d02d20a0a7b4c4e31ed15116284855f288912e639483a7031612e43de54a5831a487c29654a3822e02bc71554a189de168aa4fc48b06220e72799cf33094d3d062938f409e0f3c1c380549d81d2188c847549b88223c942095499811202a2a4bc55d0102028ca4ac6e503cd024e04980b6a9270b045294e6d9cda028a9bed37d08e94f762218e4327b952461fa85251b454c3e29382a1261d523e0728124a91b195c761548b81fe197c75d82cf08e61a4ca44d2e5251a0542a43c54d0cae110aa42c48d0a1d520e6e68d61034235f29c5c64927164b02a40cdef0cce37a2a3fc2e905da3482a3ec67b28f713c47dc5237805248dc1cd8e0ea8f313ac9074f59890602849f688090e1a1e347ac54778b560f94340904b0fb651d63c88eff203610cc35c44a38c92128aa39c657050d51c62248f4c9daf039476b546f8eae3d0aa2dc489056e4a5431a945b0a1d51b601e80729c7b38f48f0513781d244daa35c2b9259138863438e20a8d3373c1748d98a0bb111c82e53ada75a0b8a87cc42921f11f9e14887e70c49519e81c80e50466186c13b546587f60f2aa31c065032d1d663438758a0ab111c82a928e8a1f1abc33e86770a1e3fc2a30c649053e3bda782c29108923c14170545f853e3daa2c8c59109b542ae222831f21554ebe76393aea8bb12147639302a8b718e489e545987aa478490187a48f3f0bf43cf5457844e1d0436c922a8dab1b543de54558ca61b42a29c5131cd151466688d1f04ae343a042c55d0109513e1b8832f061534662fe83430aa5340e68c82ab1a0551363ad85b29d6b17e475a543f869650faa25c013001601daa24c013001601caa23c5d324a933ce2e89254806700cc01b8cf2846b182c11a47318e621ceca22c18d000a079aa21d1df23ba0d42692cd211a4a0ba4684544188e60542a1fc4f30aa13d562268f54a87b0b34443543b80aa46caa1cc11f0295433e3c88e59022e433a1bdc4811d4a4a0c072830906f604926dbcd251b6e3432672cce504a609346dc4ce599d6091c67240eb81ae03aaa1bcd6119de09346de426798e60cc46f1423f84ce08faa1ac015003602da097c12f0a3202e48e985c90b8e3aec2608f2aa867175c2ee8e0aa863036c091542f86ee484aa0cc5ab283150b610986b30d1e07aa786c1171e1950ae9dc91eba3d6034276dcedb1d493b4e3948743246e12ec11a44a3888e14942518ed30cd14bde01e8b7f89ea060a561d2f7158614a45bf54298c2608f2829c47f0142414c8b24f79891a163c7bc86aaa62309bc988476d89c61da4185876d0e55509e04881eaa84b015403a800b016d508e2158435067104162268435020a0ce2a10c1531df130b66168474a83f0ed4a0d541d886e4fcaa0dc447095550663c88eff0761505e227829f0cd9505624187071dda3c5c9d18f10a8271c143ff94119e2e40e49d1c0e52745503e16482f4a2470b2c32f9122a81b16f486a4d59836e483a6a4cd491ab206ac69e4cd799ae09446ad540b8a3a)) (q (ReplayFast.packedGroup 6 0x20a42f89532815b001c329849d254e02b4213c023003247d436882cd020502b600386531e06474a003c007060652ec452951f19ae1c5c1f1844909561e9493e80072a2e1ad42138303015a47fca8788ce815b220443d85a12529001e35a8427114a1c5c1f195172a3e335c344830305f6007c00c847b1e16182c05a81571036209c423952120521e9c3838eed056a04ac78b90390d3e32dc68d80e709ce02b4003460b893e182c46988308c171c5c23d88a52a2e1ad41f1801109ae008c00f801920521e9c3838eed2a1e090c94e8f170c1640e235ac8a50e2e1a6ca8f8cd72a22236423d8f0b10ea543c46044278e2e2294a8f8cd708f20d6c21383e311c220fc22486b520a62182470c36b114a1c5c1f1951f19ae004400c953121be19f40398543081a238441488372a6701b463b48e18d122382a98c63b2a2d238622483e3187a31dca2c806b0232216a38bd51f114a335c38b951f2a1e232a38bd51f107a2294008801f003202d443f80af21ca232ca9788fd22ae01d438b88e0aa5f02bc3449530aa2f2294a8f8cd72a5e545aa98c3e5076554be00880232a4e03cca9783e32a6220947e788312a1e209aa98d0290f4e3bb4181938f1e2154be41e88bb10be04643f088cb0e0a3964872950f10fd545ea8f9519114a547c1f19511117a210ca93927510c9335e422890307c6335c43452e982364ba266bc11908fa3e4493a87a7117e1c1c094830301ca545a66ac0110046335476280f299ab194c24e8303083e11943669191059653ca126c24d19aa092c1278cd6aa5b1e9496d552b816e053aa94d51f114d549e424885f09065462424c47b109154960df81ad1ae1548608d8119108d4ffe23986aaa12b03dc84a471780d631221d9c71b10321c5c3ca85ab058e4ffc1d954bba3fe210a901cfb90c3640e279bc70b0f1652ea6b9c3d524061e9497f469b8d3620b2424c47d2a4d1ad618191ff12111a6ea9088a50d360b0435a8fb51e6e547ca8c46b58d3601ec38d881905820044011801f003221a434486bd253a16ac4308ed105364604424469b90a21a6c08c95250d12547ca8c84491ae61c0423e82910f4e1c1c790812b01ce1ad2a92c30323fe243235ac7a51dfe1d4c08c82c3055a0abc35e86bb0102157c32686b4aa330c0ca94469b8d365494423469b893e547c34d88d381fe546234dc0110046007c00c929d0606120c34d88cb11a60394161938f1de95486a90952b108e54444409525aa4a1e9c380951f10fd549618187071dda5492a95c30305823cdca8f95271f6a54a68ff8900aa4f0c0c8ff88649e6f547c08d82c11e6e01ec3898eed0e0e0c0c42f95259e2e396c81c5523859e4092110c29b04411a6e0088023003e0064465869b25395486329849d254e0c0c8ff82db0022008c76280f3057a107c2328d2102861b32a8fc3030022008c93592832a3b18ec079551b8c364652a8cc657254d545e31d8422a5f3101c2438599073944c68588d5b8d1644c266cc2b525f1093666a8cd9049209346ad551389324a9a97bc1d725ed543e32b9509893e03fc9534127822e049c884548588d6110a7fbc4451fed399e2ac84eb0afa399c90b4c5b88ce316aa38c06b01d20a6480252b988fa49d27c6c44f05323e3278ecf1d02494866246841ca2ab121c25750af81ee42ba2c3c5930b0d41863ad873a9b170bcc17c8b0d828a4c7215bc55d2409059616482cd057e418415b8153028a05945874783817e33220b2c49102ca2c4458b8b1513a6250c1fb868908fa046422493e11b1649d48aa87a50f4e2c4c579842f1dfe1afc94a85a10f0a1af458683590b4a4ae20b2cb1102ca2c5a15bcef905922c3c16482cd056e2c5a305c0e50c360ad413a42b78592418458882b7057e0b240b2c9d307ee1a1c23d8491023212a43d287a70ea63bfc35f87071dda38840b2904f0d7a45947e390390d3e182c44c842f0c9e169c04e84e70f061e12780c2b51a410ade83082c916223be415b82c9059a0afc58789d308fa111c1fb84a50f4a3bfc8338b169b173c0483342b785922c541648b13091a0b243198f3923fe0c0c15b86af15921a346c5948502ce45cc90c8890856f0adc21d4f019e02384a979c57913b146ee04391bb23654186a109060a3cb479449a806b155d4796034806d128d41861648b0f25e60b2416682bf20c2274c23e8b1723ca2c4a830c2c912860bac16482cd057e2c5c4e99061162a51c4a8786451d85418644b9060a5e754241648b0f05920b3497951e58d124792979c2bf162e544c15c92f2a3cb419478091e4aa2b0afc82e5513962a4174589550d81d22c02a84d5092a1a3482830d0612a230c0c8ff550d8592274c164950d12860ad4a87d13715e5543615a843b1629542e9b68429209d54261648b0eaa0f06cc6b85505a2ee19e2a7cc19b1ca947367988f3c9c371a2c70d4d9781d23f523fbcea71d8e01ca1eec31f07ba16ac8e690748feb01ac29283f51e961fd43fb85551d6e534a317c1a11b2d186631786188e331a2438c54778b9236d29ddc2a118dd460632b90e0a20b1a2437850a58ae6429283cd4f92771129e253842b1dd51afe77f87910b560f9435f4f63a3024472216d299085a20421d8c2c3277504e62d583b1015e04e27acc57907de3d62378cf630d790e6e1cd921688b3426c1ad85ab220a51dc40a80bf20f1) (ReplayFast.packedGroup 6 0x206c440926b250603cc13680b522d120de1818831a4d64a0c413c0e50c3620ba40ec303104a49ac94188d90232039430d88432072120c784481b891212648984717904a004400c8e312646216c62c8830841f120c18183070e0e3bb409590a50d3d040e081820f114d16b60728ec0884f1e9c38383030e2e23d2107c85102ea2294107847d088e0f8c25287a70e0e0c0c2139275105216b438bd0071cb63c5a2d6c90d117a0ad411692c7119d109e422849d05f6210c246840ba87a356a17dc47d088e12943d38eed0e0e0c0c183868720a6459441c869f0136122c86b420f914a1924428847d088e0f8c25287a51dfe1a2435c85af0b5a173441488b108fa111c25287a71dda1c1c18182fb200e414c78b86210c3a186c34f80e50afe10943e4848b103a12f2081c10302ea3be40a98870820705d409884271dd2083c00f8023024612641818307060a00649359283090a53f446c826d1bf60bcc16581031c71083e1168175881605d444f88a5041e1c5c40d882702321f2c23e87a70e0e04a40728303083e108c246861b200e233a413c0110046007c00c929c90371c5ca7388ca8e2f1c5c41388251036197ca848ebf108d209e18181190f9611f43d287a70f52415472c87070f6604a40728827053e3b4443895090c8a4e3ca0b4827908a127432f92a72a1203d477588268e2f539c38b865f107a0a7ca848ed110fd109e1818011060a00642134717860600441828019084e240ca2f883c884f109c2048716903744d4434420f9036102c0ba889f000e229441b885f10c208941f2820f10ba0dac181928324d6218426984d7098a236443285a30c8615e4412826d053e372a107c303060e0c142438405073e0d3c1a8839d264a07641078d9a906f206c2058175113e001c4528011003e20a441b88fd12020f94420861b1e4a526c47680a9014232aa420c119207220bc40480e50e1a3b047e388ec906f0c0c26b84c524d64a0c072861b0c8609b441788eb1085206e2058175060620dc3e5847d0f4e1c1c79080e510362102431c29f2691210623e87cb0f4e1c1c79080e51dda04641818ec10846186c81c883f9f8e23d241bc44710c24f843d38eed1052219488e847b1e22186c792885c90530c0c0088023091a20a420f440b800e0c0c20588ff24d64a0c072861b11b2242c431882f89063c5c387880b1e2112ae1128689058616ac378440b90820c0c008802308160394255848d1053234c20e44ab8892242c23d936d1fc2218a205c303083e108c4318477091a186c38092cb121505d6003882902ea102c246883f095623fc47284450606218c20f847d01ca3f849d944ab913e20a40ba840b114e2294003883f088e0f8425588a5000e20fc1f087a70e0e20bc0728889106e2092444c48d053e4e0c42d883788fa3c82417c7a9091a0c0c212861b0c7e20bc14f90330f523cc43d9848d232a222442d482f891a0c0c212863f106e20bc14993b4911303a445c483f891a241447e830310c2107c08c87cb08fa3b5a205c1751052227c4548007114a0c0c183840b11fe239448583e1239e1a1c23d87a71dda447434f88f10ae6122c209839c8817001c9918303107e102c24588bb11be222441e829f1ba9237e24187cb200e1e9c30d87071fb6109245dc8bb1085102e08c80072646229420588e3187a37fc444852511d2237c3438d72907f20940039323107d22ee14f8901270623a245cc29f11764e0c45c483f853e229442f885b18b20f6c6ff93830916102a0bac00710524c8c44f88a506060044011883f115a2364935928301e609bc136824502ea3164412829f1b9105d60ba88eb853e37320bac1190606313c4218d5f1b92378461b8483006e13b414e887b02ea0c3a470c5251ba923661818011004649ac94188d38c7e03ca43dc68709260d6c7b1483f920a20fc14f83030022008c935928301e609b46e6483180ea01ac63c4829913e001c4528829106221ec42848c180d631ca43dc1190926004400f80191dd202a443d88f106b6120446080a11f8e242c38286870f3201d4420806b184521ee008801f1dd202a4249830311a60d6c460926b01ca1204790870502320284445887b1085230677483031181234e77488a291834a0c31f94fc91170a7c0359004906320a444f8007114a0c0c18388e510b6046441888eb251e20443838fc725f2237a418c85b0232124c008801f1dd2237c054835b07b212047e380a10e0a1c2c3c5837f0ae621ec41888e890f71a1c613879890634204a7e482991422294453883110a2111496d87a70e0e20a2418c8a3114a229c1ed883110a121d6874857e9063046423e844509561e9c383812b0136166424593ee905304647e3481b891a107a38bc07306a11ad622782a129d51a6e04d91648c1712840ac45478d3a3bb47fd442786060c142048546815b0b3c75d80ff2881001e34d889f2a3e001ca9480ad084e182c3298011003201d445283e309a6133435a819b24f6104c2e386d11bca0bac69846b58ca6135c01182cb23ea0a1c8e98241225e098c86f460b8ca6133400c81971aee226a213c011003202b403a8007114a54a41f18653099a1314213867b0c161ad42a785f118ee01ac034888a8d6b001c32984270cf6134c26686b48c1722941f184d3099a182c35ac5450b8d182e41b8011003201d426684c50a9e)))) (q (q (q (ReplayFast.packedGroup 6 0x22848a688ad20ee49948a788a301523f121fcc123114e20b4008801906560fcc035807518ed048e0039353016b001c05a83f911460fec24384b1000e02d41fc88a307f60c1c2438305078e3934091849b003221c4477814108ea1b0ca8943f98d36178c454869b116215e426284d306d6168c1fc8123016a004400c86532a261b4c450882d00ea01ac63d46d3800e0c0c183801f1c664cfc0a0931c8d37236405a45e3915a22a44588579098a134c1b585a3016a001c008801f099a214461b83ff015222842a580a10a4a32b21fccef90169048e00380b5060a0c1c26984cd0b8a0f1c1ff88a100320044416807500d6001c1fd88a30022007c068c85101523f4a05ac8a9000e0c1c2698305099a21240688123016a228c20a83c7121a171205ac849099a131445488a701a2228443487a91e621ecc1fc88b7016a22b42a586491e962284008882d1f820a6444288bb11250fe642483f919aa22b21fcc1231092133426288a9114e0fdc06888a110d21ea43d587df07f2198c2a588511142229ca1e88b108f6004400c85e32516088c442882d00ea4afc93888928bc750f445880ab114e228443487b10de61e9c38380070bc60ef434d85d30da620b234dd02f1141178e2b983030d360e821fcc8a11152001c1838305079e237c2d2943d19aa22b42f188b1060a001c18383c91e621dec3d9889b1151048e45488a71092034445088690f523cc43bd87b3003e0064059887111be242c45883f9024622b444dcb0d1059048e48588b10ca61a1c44d812305964e6a1fcc90b126e22c2068c8491152001c00f801901a202cc46f8e351146242c44f40d19152229c1fb80d107f12436a1e889f916215e449b43f9895211f442840d181a2313c45640d1914e0fe445187a70f1222a40688223110a21241fb8011003e214405480a11052228c45484d3098a22c42d1857919b243c47c2889287f321240b288a901a2088c44288a7099a134c00393c90b8a2144a1e88b107f222b441692bf0c1a224a1fcc0070606152476540d1914e22a41fb800706060c1406888ad113e02ac4289527121a47ac3d880a10de6228c06983f9230d227e45388491152001c46f8e3511464ee43d587df1216227c45840d19092229c45483f7000e0c0ca0d87b10f561bcc3ef8851187a242c458889f0156034404d80a111460fe49e49069074130f600384d3099a171446f93c901563864451490ba046226a44fc007060e0c141e78e350b4a412c4514849914e22a41fb889f115a242c42484a89217242c00f8019187a02cc627d50f113530f63d587df1152001c1838305079e237c2d285e70a42436a44fc8a7121622a41fb800706060c1c182941b0f621eac37987df113e0f241e380ab0b4a034c2f380670a4214941ab88a0913f227c45383d128361ec43b3890b05ce0a7c4164c379152001c1828307078e131490088a310a2004400f80a907de02846544b0d87a2113c003857911460fe4245903d114124de45383f708f624343d38eed114e11ec8c4490d8952229a091c307000e0c141e48579114638d41fd88a1114e214443481190245242e44f82251151241604383bd2995240e26f85050f8e41ec29749018bea468247fd493160d1db6015876c825f05a409748fd87da414a421c037108523d624193ec91e30244586460b8262182a476c037299923a6274944e91cb194ca3e48e389d63a52187c4ed061d21c6183887091bf317c0034097812e4d2a467c48b1cc5232e8958006917f49e400348bd88963d1245dc229258522e6226906c914b0fc4819488987ca432a440c493265d21fe88a91f490e34fac0034869888a4eca14bc937052d2196244919690c31214805430f806e0c3a42fc6b91eb6531a42ec1d12499216e32a85370cf5211e1f6942a908b028423f87071dda3f1c092845f01ca3b6a421c4ed235205ca420c2d302ca0b6241fc4eb1c1d20e613180e11cc920de24593d0903b103c6fe84128c5f20743178d49034e06bc6a5481d903a35b40d981bb1add207669e8d3b03823502317c19f034a18ba40dcd2d06ee349a3c9c4eb242d16b627494df061d129607f931a884f089c7388188884705e42a7432986560ca21eec47d1e190bee3c9881307b909be20e826f083d083e99380f3084905d61818011004603cc993842282730f9409c4137822e04da081c44521421e44a9640b586060044011848b083a5474245841e800f001c4568851114a05d405a8447023211f408183e1094a1e943d38eff0e0e1c5c107882d1f0211f4181812901ca123420584250c7e22fa107c8a5016a040c23e844707c212943d38eed041e0bec88e842685f7083c23e844707c212943d38707023220fa107c47d088e0f8425287a70e0e046410788430252122c23e844707c212943d4877b0b5a23a42928ff7020e4e0a107c48b02321a1c10782fa8817127420547178d12422a081c1031151083e3808123841e1e9a05ac8a7020602d409188d91211048e41b8860816b040c0ba8007114a207422780b511b22194343812321625484423871710ba11fc84a412390ca0c0c941861b090a1264011801f10d237ec324909b0246204c0a987b30962472c334885d080a316205ac0b5106e05d424c8023003e006424288d91bf6048c0a988cf059203fca9540b5906e22940ba83030022008c00f80192162) (ReplayFast.packedGroup 6 0x27445df8ce104b642c44ee425b84b62efc4ee425b93c2338472b83d108ca1a2c3488eb101ca0a6412d8d1b1376101c7ae92b1136a26cc4db806b063e042437c8791203616948fa89ae9a371a44232868b1d623be44d791f51a760ee49ca8dcd1baa375c17785dd1b31096e14c844f08ca1a2c3488eb101ca3ecc37c8e5922520afc232868b0d223ac4072809f0c460a642278fb30df63bb43a48f7304b611fc15584650d161a4475880e501ee3ddc32286d11a764e542378dcd1bb6362427e81fb074a2762670c0ed13a92efe5df89d099530b2c32f900c977f027c4f086230cfe3b825dbd1f50b7a29be165865f08e603fc8068151286a38b2457cd271e85225e6938f9e8d8b4e541dc8600813f1a2c04f89e2877313cc278841c813f027c5378ca8813f1a2c68d8b4f1df20ee48fa88af0d8a32a4074809f28aa0bac44b8cee813f47d4074868b177e113c14c8ce11a82045c07b8fb30df2396409980ab013e445c5db4d418d162a12670c68b057e3c6c53148af81da33843628ca9125a42c44574ca98d16254a60cc47308ca19dc33d850d1c490ee634583b912a51f5e71f87d6915f1a2c5a743b987721a2c5378b4e8d871b0c36385a50d221a2c2378465093a3ac469d9395062e0e9404d91b7024a03cc38280d91c3a1e4422180ab20bd0ee636186c501da1a443458465093a395c4578eb11a7612fc9ca8ca90772479c18b8d4a877303a4361868b167a12047c087091e620ee460c844f05322f8c7d990b115390ee61ff83b9290a03d466a8f3d180132a623288af0d161a447588d3b272a12fc65486c30b4a1b14076867f093a0ea469e841b1a92352c5ec90b11a81352e23784651c620e948db80f3002a03648834d419a822a5a6a4c119090222043828f809a8303dc08c93cd27261c142288f809a7b12fc23291bf083a005406c8313220d34ee232868b23a205d436186910c863cac8df851701b25212457cd1b08ca316434588af22462c5268dc0ed19c31a2c5924ca994de1a2c6548b4e99ab0a640864ca987a2395a537c6c5125b11f467047d788fa1f5a362c68b16050eee1ad8fc718724512076c68b0d8a03b45814137853e258a076c0ed0d8a2bca076c47301da430c16d815d01da0b3c66a40ed81da1b144e840ed87761b145808ca90d8a24b409b40d781ae00b40768234925b346c496829f1e0e50545374d1b85b63d84a0a8158826f32a436287a70f961d7c3898a5115fa04dc1718d2d256202bc57d4ca98d8a34ea565c1591a410eee56586c51a762b2c15f94550cbe1a4c2398465093a430c07f8151195212bc22183bb1a350b7616e8dcc9a770b045284acb8d160b6c15e8ddf15960b6c16781549a5b089457f4d1b8a2e39e47ae85c68d8b1b1432986910d26127468d816d1c5a008c06f867b11ca45dc26d4d1b8d8a239469d8d2d0d160b6c15e8acb0d8a194c3488693093a346c9e084db0cf645dc07f81549a771a2c16d82bd004600440798d1a9a5b1a2c16d82bd15961b1444b8d1a9a4f13c433d4d1b9b7a373462fc24919dd225e32986910d26119424e93c118b219dc31b84db0cf645dc892814324d11b1662f88970d8a1a2c16d82bd13c2373433f84831a361a74404870d0d221a2c23293991d61346e12b824b19cf3c5c8a98e2098bf1a2c16d82bd18bd335e3118f711012201475b87b3211d32b6160892a912f0b6c44b868b26cd225e65682db02ba225c15f8cd5a5ca03fc2398151196f197c349928c995b0b6c0aa4ca985b60572653d309050d31ee0728eb0912f225c34586c50d22119475880e518f620bc4e94c7b8c462c4a44bc6530d160b6c15e8691047a1a4c2328c7b083a0c0c44b867922e6150473d4c7b8d8a186c4e9894318ef04648a4903898b3008c008830301e6107a627c4830cfe11943838eed02523fcc34e490d9cf6107a362cc4f121a1a2c16d82bd14c60b0462c868b0d8a4b9458a46c58d1602d445786910d261b1462f8b590a8219ea62fc2931b9931663638dde989f1a2c16d82bd0d163fac55d4bf7a4364b92586c21f15752436586890d0d160b6c15e8bf7059e11cc07f81510d221a4c345942712a60a440748c3d2612339a61ecddd1b7930de3af82e297ef2c34167868b05b60af44a982911b892c363458b1495971a2c9b449378ea61d72486c68b13c5201e2bc88072239242e741828a91971a2416182e11dee43e43b2417789d648440bb48b78356488a458c519032e004c2e548a191421c72454c5ed2401138628284e10382199c74448a783924932451c509031122861d3925a913f13940d285070a5d226e1b5919e91270cac03c48858be246823b6c3310ed921c62f788698ac2171a428c1cd2495014e02981869093142491593b10b6520b636d9311083914a629492128dcf1efc3e087290dce40ac00080a28def0a6c56546d3897e13042e2401f87e60fdc5fb40198032007c059469b828a0bb40aa45e38bc6329c6fa83751bf10f0624d83c108e9178e2f18e0306e632c22f1c37106ee32aa26bc2e51d9e1af2269c3e91791133671382d0898b121c244920087f3157c91f86f703cd048e196884281a3443c86a40b5816a001c091840111420ff44518011003e0064416807500d60342091c82d10a2048c45380b5119622dc0038305060e0f1c2d2801109a6135c00f84cd098a1c043d28eff07f2)) (q (ReplayFast.packedGroup 6 0x120c387880b1ee62c4a0b7c06f07b6027c2418fb90c363e04387936a80470f6c076806f013e119424e82cd2162008c0b7867e8da30a645a6467fa26e14d62418f810a6a2d32337d18312a1008e07690b1129a027c076801107b6250c166869108e611bc2328ca901fe540c716930902a229bc011918310fe0ef4891899f25be40748fc899087b70f6c07690b115fa0f6c337806f121a027a337c0ed21620044037809f0232257c5b98b8c8c0f0fc4a02938287b72944232868b0d22027c03783db0c0e250404f806f057e120c89487131dda450c7884607890629444a082bf18f61fea1edcaf301fa03b41ed8af30cbe1a44232868b013e01bc05a86071d6220c44e38ca700923902303c11912822dcc57e43db99c208f60ab82f681fb03b434880fd05de0ba40f782290b8208f46db4241a8d2358c1238dbe81fb03b407e82bf05da087469280ec81fb03b434883db01fa07cc12085c18d22197c97591f50a32065c00a8101213103f607e8d208acb04642418f75207108be28386d481fb03f42e081f101da055c2b286910d1611947589309045d170607680fd02ae0f6c34886930d1611942b28eb1138e07ac10c83bb1cf64a0a2b2c49d0ca61a8467094f287b708a40764241847a08ba07ec0ed059a119424e80fd02df194ca2a8c59183103f607e80ed216201bc04f82410cbe05ba120c0ed059a1b4407e806f013e1a44239824114de03fc97585c102a2093602f8229032d0906858816f845205ba117cc3d1bbd05be0b78b01177244dc4b8416f82de37344ab82a1157d05be6288dcc81fb03b417781ef01da0b34348814d048236da008c3db002225440088565049a03b407e8bb707b642c4166806f013e2d3422492b9119a107447e83e3175e47ec5da40118aca01bc04f80ed01fa0b348588bb70cfe3e144a680e9049a0f6c34584650022107425f8f850c4604642418f170e121d2c3d98f31129a113c14c8cd504ba10dc5bb816f0cde2b44290822f256d159612680ed01fa2edc1ed90b100de027c2b2860701ca3c5c38387a711864dd45b348c3971e25842248f9111fa0f8c5c291fb1711181e348868b08ca3ac22b2c3db01da03f4166868b08ca004420ec6910d263c3c8da424d8d2203b407e8bb7047a0f6c34584c702ce4f04321824d11210f6e07680fd21620b34037809f023251545db85bd0aca10749e0882b0fc21c1c3d388c9118e112495c92db07b6231476088c2883b119432980ed01fa0b34a2a86910b7a001c20e456581da03f416694550b7a001c329869108ca224420ec25b1e1d083e21594b881fb03f4037809f0cfe1594303820f083a29fc7c68b1294ff2a0c95f8a7e883b25c47c2896e841f1194345801101da08b43488f5d1d62395c203841d138e25649bb932c8023008c0088303041d181e07e8af2883b119434586911d624744349847308de12747af86431e1e3cac8df841d0da2003406c8e3922ee0c8c303831a8acb03f4037809f08ca194c12d8c5915e61a445b88bbf29de0afca2a85651e1d2dc6329869116e219ea5dfd0db0d2220ac76f40fd81da0b2ca5380ed23ea11bc182865f0d221a2c2328f0f115e3ac407691f50d2211bc1828f0f0cbe2efc45780fd0b7a1a2c232849d1a7a03cc1dc92bb0076346c11781e29a3703b48fa86910cbe2efc08085b90596065c9754c558012425a5dfc46f060a2efc07682cb0cbe1a443458465194e3ac25dfc0ed23ea1a44787865f08ca096a5bbc0e9052a53b25b8c86d1dbd0a16142903896df35741248d54921b04641fb890c96bf0fac71e911c921b120c2548c4f0f4d20d630d844527f90eee988890c81db03b441a8b5f077611945b88e4f02aa194c349847301fe0b3ca44483587761a2c15e80ed16ee2efc41a88331a422dbc0ac4bbf81da2ddc5df8b1e984b06441454bbf813e44dc0374b77877601bc04f811916ee1f84387880b24052dde2328e4f02aa03b44198835077611945b78e4e96e32dc4037809f01da2c7c89b894496e7313c8d14b6f8d221a4c232865304b6136c24e8c1916de3eea5b8c0ed15e92dbe0a19454938f002c8384959a5764c121ddc68b057a0eec361c15d1a4114d6387880b1ee50eee29a868b057a01bc04f8119090603b4348846507762ddc6908eb101ca04a43878b5f10163c4488e861b16e24dbc69d950302a90eee29a868b057a01bc04f811901da119425783bb07fe271c5b78b22877714d4037809f0232120c07686c31c620eec404870d1f0204ac0508978877701bc04f848301da25645b992af07762f7a5b9c0ed07762f82361c4650d1603b404f806f023212bc1e88e4f0a6a0af42078155138e03a45b78be10d86540c5d04b6f8fc21c2479887b32939271e4c0897712fe188c29290ff1bdd25669f38bd68a6b1a2c15e806f013e046407686910cfe11947ae92b10a6a3ba4037809f0232120c0768959077625ec5f09471178925665e18bd728e225e21ddc4930d160af4037809f0232120c33f83ba8a6b120c4ac8b7316de124c72b8eb1080e03946328b7102520d6c0358705184a1e621e7c06b18a90c161828007003216f41e7425b877218dc33a406f922603b45df825b13a21a2c15e885910ae194c34886930a6a19ec5038541138e01e414a806e977f274c5df825b13ba338616594a72a3e1a825dfc09f0892096c8a193fc84b7) (ReplayFast.packedGroup 6 0x1c1c72c87a7094d36fe15c8d209ae701ac8554d6f8c92338a6b6c7a50f4e1d4c38380d79dda035a6b4c2cf083a3aea6b1c2c30fcd356e24782b90b424b426aac01121a5164623986cc8b0b16142c84d4b814e4b126a4c29305cd350e3838eed02561a7c04d92d89a8314849384d3d9f6210dc6714d3b856a4b22693c29522a134963d394069a3f0a846e64d1b8722086a685c2252701035e08c8e21090640e478b91651f6e035a3f3c68128c211ec2248ef526da3d343d287a70f6219343278eff1dda1d9c35e93ed05c2139c2ac87e699f31cb49f64cf1a686433471d44d984de1362672c21b04224e5497a4281856a466a13fc27f05023a0a137c6db04dd33868ea90b499a3121487e83b90e9520b62d5868108fe15e41ad94750f0e1ffc99d44d9a3aa20b496b8420898f131c26c874a885b1c5c1ad842c8f3743dc9ca874a87831e6c4048f728127121c7bd406180c211d41e08092995344441874ca7a4d60e4472b4b7f80862dfa62fcc731ac206f46f4493f927e1bda317cc570c5d0ed61da87ca927f0a5c148828f127d25862248f328def0a5c4b086f716f121fe43f8db91aaa09546e14c5998be36f243fc87f1aba093c6ed4c5798ae316492e8c891b32067c6bc4c898342541a62bcd5d1a9a06fc0d38c5724ba350a63dcc591aba35340df8c5698b3316463781b318c131660dc911298a318142868608987b1234346862d0d5d306696a8a5c977f11bc8fe8ff0977302540a54bb78cae3e7c14545eb8ac217ac75548a181022284a3c4b6f99ca2dbc66d4bb58d12046c163900f21752ebe0648124971b45dc2a84b898c363d0a5c2d27d0e092dce01d80f284b333e412c825504ae336a12ccceb04b235725b8c83908e92d0614c80e9089e3c7259bce57090a12647638075080a4d341a4926b166b271c7d29184965713d42a64ad3921a0ad417a40479e02011a55fc3f7225a384a537c2830a3229ba174c65f01fe0a2ca64921b029d090602a9449016d011e12082e904522aa456980471e6a3aa455f4047808e2b4e6878d0b048e092c1248d1f19f64c446684acf88e6119c8d24abf9a1e33ec1298cd0953f123c9eb4a7f87ee0fb45724a6f832a065c32f94028b8313c41a94047808e5144732800d0cfd011e02393090986060a120c229043a0bd40ff8aab13222aa42e09229048117062e09040848351a46b1824104aa094c6f98ea919e11d6608c87589323053407f814f094a53d4734495780224bb2486c653119b0044366472d89ce1cb2463c4e706de1cb2342cb15204a2c5a076c3ef0af203b22adc6850ab61a7a21ac5a12509043621a810c918b120c78f926e8f1b0284386878d210e3f1a461c2e30eba1d94448ceff1e46542a2f3c52507ea179a43fc247049635a2415c3971cba0a6c4b8481b890641323a5d2831e7e3a92364c44d0ef63cc485483348d3701541de839e8cff099496b44bf8b9e49521f0c4e900620c2a1d1c5cf20fd0e7e04880b6872f2b3c72e8ad282db13940de8e0e829302040d183f8828f123c1d1405d8a1a17cc02e83bd2952391c2e380b9093a051c0a483431c86103c243841280bb17cc286839f010e01740b685c70b8a126c1e286c9088505b60b6947f0be60e5c0a383e10b7e0b521cbc16d073e0e5c2b485f3010e01140548f7b07c10e5e1cb91de873f51fc2f9869b046207641cf43e18b92391c05c849d0292392c73c844287b7122c7bd439f9a6231340658c8a86ff122c80c416f89ea07542a7416d873e05bc2f9816d0a1a17cc33f85c507b60f840b7837f078a1a6c25f947b0e95017602e8e8a8cff0f6c0b7837f078a17cc286869b098219fc3a584bf846206740ec8d3107da12fa3a5c16504524c7c1a8854e8cff0e7c0b785f302db0e8433f869b02d90f6e1bf83c50be6143427a81d507b50e7e101850d0be613bc1bf83c5073e0f6e118854f02ca0d441e1d2b325dd0e7e2f983e102de0dfc1e1869b033a0764103839f07b612fc698439f9e760e7c00f8d3087c31a6c69883e102ca05bc75685f30d3619fc3a583a104024c7c11493ab02651d2e1f0850d04523ad21f0c16f0be61a6c118819d03aa0764698867f06d612fa0b6c16d07c119fe1fb83ed167112fe6268d2919fa116e1978842803f0fb400f43e196720fdc698416fa8fe05ba1cfc48f073d0f6e1b585e30ac252820b7c5f3046207641bf83c50752143434d816f07b615842e28e5f26ba34c41fa835116550f6e1d085e31cbe2cda1bfc5f30d36397c1bf8b4b16820f94698437f8a1a17cc438869b02de0e842f18b39166a0f84698416f8d360814690416d90363222099c3f7156d03f60e5921a81db117422f845b06fd027e8ee8c7280df046487140238c821082008c011112200449e0806f105603a40b3816d19ca336a008c01107b603b423280fd004601bc04f811909061a4434584651d620394094870f10163dcc4a840fd928600461ed806f013e44dc076846502de0044011cc592245004604f806f07b60464241801122923dca008c46f013e01bc07683db02de04cc165865f004603f4008811909061a44349868b08ca2a7c72b8eb123ea3d9c69d8b77097e0ee452585c723ce38cc39a895920e6078a099c0e90232120c7c680f71f0202d43828709224639647988b4d026602ac79e93f91c662cba0b7c3db013e01bc241816f1f02))) (q (q (ReplayFast.packedGroup 6 0x2c344a980e905220b7c7dd876109023cc456240b1934e30445788b97023212045bb4025962a402435b951f12a60b0c0128bbb1605009632b80ff1ca2121424f863b1d4a4a0c76e92a101e203bc1dc833f22ee24dc882900d0a9e08cc2d28289031e3a0c01280b128c91ade1df8b5c8443052c24282db04423d7435b9181291a01e415e88c88d6f08842428f5d1dd20b6c1df82d30d6e0b0c6ef8ae90c760af235bc6b712e908861df849f174a195c07f822105863ebca0a8f830ebe1bec40882e305c2413c1128e53052210dc57f863b1d4a3a8c0728f3d165908861df8483282a1d7c5ab8955044a01bc11082e7167e2af41488fdb1f112e965d28b16877f0efc6a1c4851eba3ba4a8f86531d8a096c0088fb929fe18a499c43bf890a127c3298e4f1d8a004448686cb027e050c72183bf08e923d630d837a8d6f23d435b4ba5858650543af82e3044a2c425b6c2250de30b0c3784b6781da2c42574c4850e962b861dc867c959b50d470e48f58c76437c7ce94fb0cf923268f28c72901b02841bd46b7890a12bc2018f5d1dd2120c40680e501d249ac5c18b8717160c2435b480d890a3d74464880d05360a445b69181159920364068108919301a40358ae123022eaa406cee90df63cc43838761024a3efc17380a123022ba23ebd03f0cf91ade050806b089a0f4a0a5c7d701ae052c192cf3901ca3ea20a5c80d0d2e546435b849f05b6057424686331e7246fc4e393c1002a047c06c814d02960b4c05b865708860c94030825b1fe1203631a86972a323ce47e880e501e20b0c4b7900f11923ce407291ff1ff63b945888747101a1d849fd877b1e622e9403583f51171035e3eb88f516ce0b6c15e80d72016254a06bc47d0d020b0c06b88c30e0208746a187a69ac705749b44b67a91a2c5406b88951132358a47ac7d711ea0b0c57e8bbb129923d6a46896f11ea2d9c4b74bb380d20a6c08848e780ce458a3ebc8e71fce3fdc8ff83090c6638547a187d717653fde7f38b5097833fdc78048e791ce407408c907917822cfc7a1861b16ba20bc9fe80e5088a3b045994bc197822ecc3eb861b105e4ff407284451d822eaa3ebc47d1e4e3c940728bab0fae3c8270ac0a11c2a4ee280ecb5111cf0b6c0ae8ec526d10f561ea88e7233903b605080ed21c5403631d8f4f07723b727d7c2c328261d4c9db8e209f530b0c23e8689296e3c826b6c2331f212eb63838bac81af1a0423e82c31ada52dca8580d710212eb623381151f5d23ee79c91ff009218cc2468ec321ce19f432a865111f613cc879909e901b1a245d6909f090219e44068f209dd71a24161900c96cf0b0c5b38bbb8d12403247acbbb05861254241868102323bac7fd82e11f523bdc3ae875f01ca10bc3cc87071dda530c75a88f506de2eb2775cec30c8a413c40887071dd5406e1488af29217195c751890aa01f4e9c7d4500d81d20a447d4cef705c210dc2148fa891f34e5473b48e7a1a212a2081c8e7020623e2805c92d16053fee14d8ad09fef1a3c79c8633237e4f0406c8ff11e5e54127facec1104e3c927f5c0e51fc7186c7934fdba95e2c127eac59710ca08ac9674fc5892643aa7e0c21f1579350e08c8755268a350a775c7551dda3baa7bac58704292b9e05a80248a8b08ac2a24ac5958a2b9c1489150958b3dd45624fbf9f422eca7ddcfe31e413bae0bc8eea9f673e0c144493782321a2416189369f57026ca5a4fa78d7e1d727c8c2bb24d93dd610f8f749f13195c790882f12aa1c24383861b0ef63cc43af8ea30cf24d245998f858a4204127c1c4430a3a518a7bdc75f26913dde14d80691f4e4d227bac29b00d23f527b9c4f30a9d24de49b82e28b1b167c2c64f71844a2d4a16ec2dd1bbd3d8e10f8ab88b23540c07f82cf0cbe3d1428c8e690b2205427adc15d1b853d1632f82cf24e53cee818858b1ebd3cd601c944b01512ee62e5922117713cce1c3839308e93c7e1098b7f042d3c76109932b042d0c1e7e38948860b0c1c1824eef9dde4db2787cf2b21a53c3688780b89e131a1c382870f0ea6202c8c7927e820b3cf41fa81049e0316847cd4277842a391413b4eeb9c42519c78b4edf880e4f8a76bc06b07be034a768c2912741365e1488d969d9f0dac8ee4cd7890603a466b4ebfa0ee456447a4eb5823204aa755c1191f7d3a2e3b084371fe93a2637c86fb1dfe1c1c7d5908a885b1a2424a842c9cf31ffc9f640d78eaa035a738c3f505f61dec72e4e63826205547b04e5d889e01ac7c14e5b859e03fc32f84051d76540c23994f12909393621990ac9c97196c14345458a8a05e495b4e47a3b6084a5c2cb8522c9116632483ef0af21a0423f84589c7f0024a5f4e3d87fe397a71cc06f162138be1168957056a4b1a2b1c65323ee158a423c0a1108d38b60b282f29c4f118c23786ae9c3354bc8724bbf815e0c7c1ef910287fb0ff47178ac9177d37f60748f3c825b09d410b80e5025937ee16482f095830b24179441d883a2b026facb89105d133e350865311ca005c2678169001e059c33d854f00ea076a089c5250b56044c38b4df39b3a0bb46ef4ddd8b56217a66cc57319b1372e6e68cef18b2095c7328dee9b8b49f43d293e1085610a47c44937926e0ab26e1d0c308e63aea685c47d22c11c466859160894f046423e82c10e220b8c253812b019a02fc1ee44a78e0a) (ReplayFast.packedGroup 6 0x2cfc66b80e901620464240861b1116401460d88e7180923be7b589a688bf09dc477845f28be2c12477c965058609dca0a88ee92cb09dc59f89650142188c2b24c1b87022e5c59f8c1b218a203266bc277172e2cfc07487f9211e028486e48ef90221d7c4774137852604da624cee900c12e061618b5c86cf10f432d836696730a4c9b848ef85c241449f4438187020b6ca74948b1629234605f8c4887030184a738ee905b653a4a45838101ca3a9430d856501422c2a1c0c277090604644a1888b16110c666ce82e3818631ca049c277090a0cca030c27700c2024c17189a113461d6494742e38126018413b945f16ad024e030809312a60a7613b94131dfe4a3c4aa409380c223440498277053e517c7558b3e812709dc14f8e5707a21214718945f06663012030c061129e01845aa806101262c4416d815519ae09dc241829f0cbe0b3c07f950927520464a0a875f05ce087410f8b3923e62adc7e3856502f20e0430d82870e6a15cc75282611e1246bc7c3409380c20b6c0aa8cd706322c42030c09312a6024c24180ed11de2524112827705b60554a0a875f26920b8c14e82bf12861e3445684850932197c07f94a72a123944030893491df089413b94150ebe35244a0409384ee0b6c0aa829f11a23aac9a487610f663cc4335852501262cf418c8ba91d823c94072951a86331e3445684850932197c16780ff2a1239449d480611f063d12049c277053e4d243b0866b0a4a3cc43d98eab044a2cf4008848511de186c9418ea51e4a46fc18c8fa51752024c1678acc91df09dc227829f211a465440180e51d822e02030c0ff0cbe3d1439a81910fe63cac477806091a309dc14f822511a1370e9948a628cd71ecc8b693a30cd535b640287092821358e2428d25892e2cfa66bc45f15fd23162ee8de888bf09dc14f862319ae03a422f881b118a1fbc8464c378c7e0aeca04439d814212041ce82de983f1a2c5e0c2bb1d392e9613082631d492346a6882e6915b19049b747599dfe504a13bc2770eb121ce1dc854a8f1b03c441b47658aca0f6447a449781420fbc2409349073b1d7c3b287070f1a400c0924277804a09dc24b8ba511a23dc44398b5301fe2d6445588ad090a1264a0a875f0ef24d24171895105220a6c15f82c316022ae45ad8e5b0cbe3d14728828703220c7411c858d073a4f3c741439d86c240441ce8b2f061211341fa8f1291a300944398b5904ee2e94a458b5b0d02125424b8483090a0b0c08c941528262344408809b209e3b7c2179390974b00944398b59092e09dc5308ba51ee20b04a0a8c36974b3ba413b49379cb2504a47dcf830519125e13b802511f62d6c24b948b14c1125e01288fb16b621cc5ac8b3b04ee125c012887316b22d4c7b8918a892f4ac424b8b4491f721cc0128b59167623ec7ac8b5291f7028416188d184ee00944398b590d0221f440886fb0ebe254417182e1209e08747b18291086e10a4580817911a20394752861b0ac923460858f3d00ce4d7c597487d89061c1c776948f1db521ce13b802505b621cc43e8b5b02aa3b5243ec873004a404c5ad4873804a09dc4398ee916a623ec4a88f711eee2ae443e8b010c7e35b449b487384ee009443993a512a22344580887d85220b0c807487381ca21f40128f7110e521f613b802510fa23ee07293a511a354344a8487d84ee122425783d126a63f74012895116762cbc5a280a100d60dec092863f0e122c047988291021121ce16182e3004a1d7c3838fa116750ebe22883ae8c6f126c33093c484ef00944a88873004a09dc4688ba505863c1c1488b0084ef09dc43980250c7e18dc224887d1f5223ec072930d1ec509de16d82771ac52e964968b9491a321cc0128c1f1dd62e3a13bc02510e618dc23e84490e021e943d387530e0e3bb443e82c3275a08747b1811904ee2d6243ac65f206216e42da868b0b2e3de2439c8d110e5020e041836f10e909de24186871e2e459471082af01ca026c119817903ca09da586c45d0fc12b160088eba90e718dc43987010f4a396403d802514c123ee23e8025275a0b0c5ad48d185b605746e1875890fb00945ad4873804a25423ebc2bb1c2e3dfa3acc025162518de0128b4c8a7f194c31b863b0c5214fa342d335255914fe3298011267113167f88864864b540471242d78202063c14442c589061d6206bc4851d4a46fc8e080d90511009601280d705b653a20a5c65323ee131206bc02501ae0b143198f431e72039416b853f1fce052c46883248a7f21cc192d1ff06063b9216bc32508760b6c0ac91ff0606173447d853f0fae2ef416b4325a3fe0c0c43e8ee4858b035c01282c50d0a3ce49e091ff060601244e38e410c6612348e08fe70cae0b6c92042c5804a035c5878ac50649052e162814a958b3ce40728b1121de1c1c3d38d0a864b3f9c1924685a91a2b14762868495d3385c79794008d0b0c943428fb51f9e25d2342c697057e0b143424325864a2a1a562d48d161d232680d89428c6f18dc9fa47d79ff625ba35bc48b1e4e46fc8e080d928e50efe0728f271615052e8778ec90e0e10ac692402582960efc012433fa3fe18cc46c84892522127c32b8fd101fe394412d833f067a1d2a1dfc22108750cfe31988cf1781088679c91ff009218cc94884350fad00960a58221077e2c540128ee92302523405882c31606)) (q (ReplayFast.packedGroup 6 0xa7c95f82e71e0e087415f83b50232459481c8eed0d0e1a7c2b9809b265217343a9849105b6299458288b5116603fc93f839d25561484300815d177236da1dac27707020a7c2dc87b10ece0b9c10e87a90f661e9c77687a51dfe19241e78521255503e6041802d070209dc01282db26523d6c52e40838702117c1da402d8702117c1e0892d162e2bcc0168c1f162900b61c083c10b721e9c383847d1e421ea4798877b1dda09dc803802d162244745858ff50916181c584402d84ee0f041c090070c4216e43d38eed08fa1a1c34f87071e42039c08c812b005a1ea479887b3089e0a7c44c88950f4a12442e6839d2556129c088843101f2156c0418784873b1874776839d0d3d129e1e0827707020a7c2dc87b10ece0b9c23e81190f4e1c1c095809b125a2bcc10e86870f4a1d4c776869f0ae649fc803861b1e4203940e194c51555125e0128a5c885f196c32143cf9d7e09da1e0c025161d0ed60128b50870309dc1e083b507010f061e08381079e1734729847d04ee111c65693ac879f009416d89551eb6250a1e0c3c1079e10bc2538025107620f44cb8875004a25ba217c025094e26721e7c277004a0b6c0988159270d0f064a1895512560ebe01282db1eb50e76217864b0ab6231c3c24381804a253212ec22516ad04f609e9044843f3e8c33640bb8d0e0f02049d0c124d501867f887d6804b009403082bb04ee23ac1ce80931ca635b2049c061004a30dc4aa4025843e009404980bb04ee0a7c242849715f102ee1ce802515fd024e4a08025890a0b6c25980bb01d209dc0498485004a0a4c10f934d19d6271c62a9377193e02dc6628225017a365a05dc093043e09dc2428293092e2522049c025043e0e741c0825d08be03a413b8293167e120408c8f81200a1c14384870b0e0e1e443c5875f00ce02842408277052643143358d490a42030c7788cf1182d0096049845f073a087c04980bb075e09dc14f8061090a009443083cf1c36327c6ea852501422df21e7c497170d0ebe1ce8aff0177024c22f8277075e02ec049829f043e018424282db02aa3b5469240bb81260ebc10f80bb08be0f3a05dc27701260a7c10f839d00c21a2c80980bb0e96186c2c143cf84ee0a7c6b143af812603a413b829f043e0e7459691f3079d024e4a0821f070209dc14984850126125c4c34381873a253a12ec06120260e74588421f9c620b6c10f81551de6018210fc557073a018413b90130a520a7c10f825d01260e045c1425d87022e4210fc485095e0f448f3852901d2155c13b829f01fe0184809836b073a236424c821f0c3610849b78f0123824f047f886610a3a110c146831d057e2eec2cd875d0ebe1d843c887071e62049408480bd00d60eba10fc7f901d209dc227829f211e505c84686fb0dfe10cc40187070e921554112821f024a09742b880c919520cd21d7cbfd075e3e022b8c38117fd14a613b939d0aae0184809839d04ee14a42b8809387ea024a2b8c3811315155e13b936106d60e740308485095e0f442ab85710d163c0430d80251c3609dc6ea8583158606746968dcd1b320b9c0ff87611aba32a4588881716c1160e13b844f0ff242345888225100515c613b83810ae21d849a48b108aaf0e7413b9361090a12bc1e8836b00c2155c3458f012852163c2c18dcc8b1f0e744af809312b5160e16d8e531b3208c40ff819d16de3574654841b1ba115c63358b110a4a2eaa2abc27726c245bc29493490ec21ecc7a589688a53257c9a789a2873b01847698277167212140308f5d1dd20b6ca74839d202614a474e8481014204641c08eb50e122ccc24284af07a209dc035888b26621b22294c2db00c253a41ce9013070225521cec48500c212bc1e893531dd209dc1ce829f26c225b44b5863f10190e762428061095e3bcc16d94e91dd23d7446c869709323aac345858f0e9618b431f942929fe218479493bd0b064ce415f813f028a050c7af84750aae15c41e8852901420e7463f821d018608543008c3f03ae1362294c02504ee252459485cd00d614a411582150c021b6c0eb8c6918da30fc01885ac8a5301e426c8b8d18da30fc635852918a53aae0308eab1da718fc93b4eab890a3ba47ae88611d553b26632945c9d57327c0508e9d87022cfa430c485236e02a44e388609c4b0f64a5849038b9e240a70ac5090b65362e0d192368b37166c13b493f85b624fa25fc4df097d0ba616782e890570b6c41548af8cae22ba6bbc65f1aed2a4e1248a929adb0ec413b4d5987b2433a0b6c02902d90f861bb83e0912f110444b426584ca4b82474c02b11d1335e2728d5898930114a7145b98f9609da2dad0d50b6a16e4a0680071db10cee225833a917b0fd445e43b38d120eca60dc0911b152a6632a940a952706b47694965844a53521d1c505074523be1ef90ae91cf121410d821301164dda030c0611df11d9654980b115310e067b58276826f38449bb406180c204dc13b945f12a50a76760826d1e4904de030838116b901860308381026e0a7422fd45f04ed0a7613b829f29a20b9c10e8119282a1bec7e0829d02f22cfc0508fc70aca1c2430d866b1d4a148407281e300ce042214ec277053e12143c68d6d1fea19ac5998521066e4f94863413787020a72058c0a10ec9018613b83811892117c09b88ef28be01841c08c4908be09dc09b88ef172e) (q (ReplayFast.packedGroup 6 0x2fc0648e2a870303a408b87e10e0a1c242428e591e6203dc79e911716660d9e9a68b48860f035c2c783ae855b03dc08b87fb1e36114c711425181ae0c1c1568b5112ba0d9c128899a855b155c18382ad01ad09461638250855b26744cc8689022e0b1c96088110eaa0abc0f282ad12ba0e044cd82b90e0e37342c1893d0492120411481251f5626322abc307075d09463fe927d0e321ffc12887d2860f035c2ab843b12aa045c2d6927d0e0a0c1a2d6ce571dd20fec2d6899f1c3226522d6c6490b3742f44a5458f826253a22c1d2c110261ecc4088707022e40b47db8f21049242322b8c13102a9155e06b8955076a254a29ac0a117090ed693e9412821b54bc2d59117111210dc3ca88152121035e1da80d7021a14d457e83b501ae043429a8a5d076a035c0868535161e3fa416482b91b9a0bcc14a829904522bb229ac535297a294229ac43b0a6a52f453045358572125e14c8dcc821b0f041da80d7021a0eba216c06b00d22b521ebcbe10b56220219fc7f5086e3ae213bc48107ae10b212dcb210b562c72086d4e9073a043414c8025067e2c8a086c27701d203fc12d848919d6271c9bb8c9f0876126401280a117ae1a2422784971fba4d649a68bd517a216ac38b810d1bb21fb440884510b86186c5d64497804a31947a98bc284b703a4675843b1c62479c7748c6518de03a4012806b17962f245e28717021a20442289286821b0f94744810d253104469b7908481af0ed406b811115fa0ed406b8111169e096c1da80d70222125a269c2ef1a2d125e58780e91be9117e14a8ad0886341ac79e425b876a035c0888535169d0446088942104b629d453b8483086229c40768a6b1c62479c8aa8a6914da0f44226806b14ce195c7a1867b0c3614843e9910b1f7910c6a738a6900d610c212dd42104b62a9c07484971546117c7188a9701420fbc092870509a62a741ff83211c6e510c65544d387de16ac344947488bf125c5518aa701d22a4422f806b23ce155c54e44979dd2539c22fca9701422a440358ec910c2311212dc1112842117c24b825b090a4d34718848301d21d94076882f171229ea12dc0e904b6479c6fa8e3914f5096e074882f0c363d0c5888a7904b629f224bce5708063ba40748df514fa02c453d445f81d220bc30d8f43150d0446a10811114ea29dc53986490d02120c227848508be3d7453880ed14d63c941888ec10c36039440d85471022148484d8ecb14d9117e539848314d201ac2188a7101da39c453591e714d910c6774843114d50446a108a6309065084242845f154a04447ae8aa101da38c454a411189062a3c03584971542096c08844979dd22a54218cec910c23f4a088c0ed1536479c54a40d7876a10c41d780d70221117606c91be81af035c1e0425b863e117206bc0d70497009459240d784ee125c07f86571ca21a0424180e90932009412d80d7049603b4269901117a20464a09882f16ee1afc30d8ad7057e242a269c48301da00947648bc300d60af4639424b863a120c0128bd5108a02843bc81250e161c3c3c5880b0d3a186c9418309268e2f7c1908bc909a6113478940d781fe547c24c88cf0496035c9ac84051e4a3b0431493c10b1a136c1b1949e81af009458c80ff0cae03a424c806b07ea0af42b883fb1d0620bc30d80d688bb0fd407485ab08ba10dc79e86f90df61e443838b0d0759117634090b70d7211747e1881084973fd40128483090a03a45e4806b057a046441790050c36092c75291c118ca318a12dc6570906121407480251dd246047ae825b0e96186c40d869d0df6202438681250142349c56b455587ae20b224bc277090600942aa8497079e03b458d4497857a38c40128b9900d631dc30d84971d4915c66768c6518e1155e2d585c919ee319463e45558d02120c24280e9004a3ba42578f5d07a2100c76488610a5202840928c450e1e01ac4058bc511ea1a72294c025173512cea1491c088630ed421883c0894f33bc24bcc6518e510c6218802516f62fcc5f8845f8c4603a440d87ef0df6423a218c02516463ff459243679fd225ba17dc40106ce4042089c52508960fd43248ddd05f60c7c089877b01860ce21e7c02516410ed61da894c8783009457a43b581f2508449543af804a2c7a1c0c62307010e760128b068703120c7734277804a2c9a088c02514a903e6012894481071984612402d9f2e4d64030402584ee009407c82bb02210096012838104ee113c14f9385010600b45284083810600960128afd005a09dc1c0844f092e0b04768402d81f200b415d8277022323ac1c04083925a0e02016c0f9005a404c0418111070209764968b04810700b407c90130105044622f838081f3009416d827707020a7c07c81591a2d03e6016802505b63d6c13b8381053e03e42dc87b10ece0b9c088845f04b90446088827707020ebc6e1411184ee03e41c0829f1e0e0afc2dc87b10ece0b9c10e83b50b9a1ea479887b30f4e3bb438387a50ea611f4248802d004a0b6c1e083af02b23d8408c86871e2e459481c869f10de21ac072809b0c360e742b9927f2556531432f849d089e29240e1811101ea23ea1d7c02d075e0ed21e0c3b5005a197c13b80f907020a7c78382bf11990ed607c83b504ee0e0414f8b811e0d0ed601280f90b721ec43b387a90f661e9c77687070f4a09dc23e802d0702) (ReplayFast.packedGroup 6 0x75c1f98ade831736746f5920b1bc613a40fb8d8d0b760cac1a688f51bd233242ee808503161cdc6be87c30a5e140c45345bb83ee36346ce8deb082a10341d4882d19921bfc0428de90c021cdc2dd86d9114e1b4237fc5cd03ae242c2f880590dfe37b2485c03924bd23ee1b8884291eb37ac6f484df1b3a17740fb8d8d0aba23ac6be89051bda1804917850508221efc1d494e091d7141c29787a30e6123768ec8414919b35843c58c72918f173c91643318b9a17f42fa8de91bda0cc491645b19ac231cc3c584eb18e61e4c39386dd07da0fdc0f885b10afd23061f680a2911702f4664479f98e61e7c6b08c73065610c4250888b1bca0d1c6f48c5f017a33244808ded0b9e46b2445c0cb18e50c366c68081017e33244458ded24621cdc735830c916b367465180cd1bc921d619587f909d20f843b980cd10f602fc3e78de50102332443a8d8c91670f843b987cf09d210c4250887b097e01fc6f689011991226666b81b70e4e1e8c05f8895a45e33246f6888b8bda4682444c7950abe3a6c0b94881920248f46648d7d034a12e438e817290f700c4736830a90eb0d3434d8de9097e37b2437ce6919911e1640d843109421e146f4816d0e3a0e9c05e8cc9120207cc6f692311b191e162fd8431094207cc6c680bd082233241de8ead0f0921ae6b08c7306ee210c62f81a31afa215605e8ead1991214e6b08173108b06cc6e6483d9946367421884a1019a10546f2483b9b3a10c4250840d0f0620b601e805523ae075c03b4825839248ea3bec50d03ae1df23e2cca30f3f03246ce45b18aba3632295c5cd18e610c425080cb1bca17f42fa8ded0a5615ee1d4840c8a5715646f4850518e610c42958de30db6358462f879329c21c72295c5590a0a137c013837706623fe446e876b0ee61e7c3d087cf0f8a16c42bd852f0a56192423d81c50c3a45c240dc08103e6363240ac4a1082a032c6f2480b9bca37ac30483711015203627c90b89017487c6f1480386ea0dcc6f594db1bc51ff62fc8de88ff70eac51647f986ea0ddc6f287ef8692378a3f0c37513b11f5e11589c28f2b06ec6e6478b837237323c2cded029235f23b2c91100d627223a4c23105da520c02347199bc623a46f2470d9bd636342ae819d03b2074c0e68de9043235f48ee85070daa3322385ca1700d6248a37fcd7d0ab22122368c8b71af9155e1de8e48886310c42ab89dd1a42054c36881451bbe1be44e992b11d7611947ae9425122623044eb46d19a42054c4ec89d512261b444e989d7015a01ac37c89e518e61a24a30807923022782368c4091c6e37941ec89da8aaf10c42ab89dc8d7f4f0c508466da52e27da2abc9df1a42054c35f8c3b0da2155c33689d301fe3aeca819359223d1b4669081530da205140a08ddf0df2274c75d8cb72a051b466908153046238dc4e980ad0da2377c37cc9d50dcb0b0c4f246d193aa0afc4eb891300d6259463989e103b23f2a35fcd9d0d7308944ea466d8b9237b4310d25313c9163e2b79426886310c431089ab13ba19b42c7469d92ee01b449d409f813e3792310c69d086234844ee89ab0d7218846ce46b9843a37cc16389e48c43027c6f284030c41027e06680c7019e027a310c62113551a7621889dd0cdb26ac958862181723324253c0af13b510c621884a68b7334444924431886216e44ee86210cda1a747f484890d724d3450280f702361a2493e92b521760b1c429885513f21be4214871328b601ac3aa913313cd1ae650290bb162254bc4fe469d904a2084a2d843a8cdb3fa44d746218b7226ac489862113c919ae51e85ab145d188607b902d13c1170e91e8d7c8b7310c481189d28acf159c74785ad9d6607aa26ac4d508e9163e16a8ddf05822752229c11b10f510c6229843113c6277c4ec85791bd6158c61d89e10b06119423986931cee528427d84f91bd235846f185270a4a23b22c1d2ed13a5114e4d589d5086227644898583147e4ca403d8a3d0e26114c7dc458393c644748a5807a8aaf2fd42078de4894f0554690449788fe4fb2229ceed0c364d5a218c453092e288c4dd8a3f0862290224bc9d913c6244c4d589e52176452c88e409f9992027c651445388a6248c51189bb147e290423f927d0fca2c443ff946f1479114e97989e2886311fc93e8e7887033a3c74343079b9a3584a4181b9247a31ca135c6e5246109a6135826908410ab6012848109062f6206bc0d722390946035844d0ef63cc4218410b804a2fbc1da8a8881af49f43ff40b381ae09441c080b315fa0ed40858af31fd22c0a085d2cd160102ce08580d704a20c1c1c080b3055a10ec5a742ad81ae09441838381016603a40988c190da20ab2085c0d704a20c1c1c080b3022e53bc3f08f8d0e1e202c3e9861b169a3d0c5de40b388a603a424b843b021633bc62a89c7090a04c40598cc926f6479c9a69377094e134e05e8ca28217121472782ef05d603a407b92b5058e49f42148d9f0df21c145d7810a892f134c074813119de271c62a80b31992125c9e393f90902479c59d44d385724b345ac445381d21ff21c0cb0501ae09441838b51162e0e042298fe916b9114e074813108a60ae477c8cef138e315426982bf1b9a0a5417982292451134e0748131231a37cc389870701661e0c09244539842155c14c845309a636622abc4971841114e08b844f1682)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1f343948721244a000441f43cb9bda379400f8cc907961fea1c9c39304350fc6a72809e872736746b0809f003e0dac1c88de3055237a40db8ca8855335846ce813d1afa067c654413d80b20744485409f813e31cc6ce82ff003e03f61ca8330813f31cc6ce83311b3a31cc17f8deb003e0e446f184e9013e31cc6ce836b03ee36342ae80fd1bd217747428f6881fb027c0fb8d8d003e367463981b51bda0e446f183930a1a17c46398d9d003e30ec0618d2119920ef407e8e31027a055a07ecd9d013e31cc0618cc901fa35f428685f109ea15742a586631b9a275c0d4805109d2007c1b5806b030e1cac39787b50ea215fc11282a886e7496c39b86d9030d06d61c88de309d20daca2387c90f9a1ca41d38e6b273e3da46be8de90a26072c0fb8d8d010a21ba04fcc731b3a007c04f83311b3a35840da836b072a0e646f2845b1bc5027e6398d9d06623674639809f05ff033c6f2409f98e6007c1b58d9d1bd6358401481b5107e1c943b98391061e378a00fc01f013e080c17f430d8182332217fc30d1bca0fc41958d61003e0bfc04f8207194600bc40d843111821ba439083731bc635446f484e50f2a483a1b9c4ed06e621ea1f8c01f05fe027c1038ca30862536c4018de314260fc419687fd14450c366b082ff0862128404f801f0bf610541a48de3101637a41038ca3103607cc6c68881111237b204fcd9d013e15ec19582ff0a56482c6f1801f041a328c018877d1bd2138c6ce8431094207e4186457b8862128420a801f0a56083465181f91b1a02043be8de9086212842e685ed1bda48c439d875b0af6387a3bec52b003e083445a801f05fe10c4250893a8b631ba439088528a57367404f8d611b3a0bfc00f84310942256c651852b06560d346f484e5113114ae6b0843105fe007c4ad8ca31b3a1284a6d8de310a620f438f85cd0bee17b439f8de91bda02fc0db8cc9127a0b766c68d2111e20b7411342ff85fe14ac101801e8a5731cc2958de50b621c360658ca28b630bfc103801e8a5731cc6b082ff003e081c3c28ca285ff31cc6ce833105fe083400f42ff98e6367417f83318192328a17fcd9d18e6007c21882ff0656027c6b08d9d094224446f4889502d90bfe6ce801f0862027c63984a1122220346f4401f803e37ac65185b10662007c6518deb08621284295880b1bd20bfc6b081d3007a482c6f1837713961c3419588b28e1b01dc02c84bd9afa0cd60d78dcc85ff10c425083310a56202c6f4801f194637ac17f832b0ff20d244598de285ff12844058de907a210542e685f51bda1e54282855902be137c0339479235a484ca17871d0e4e11146f186dd0f46478401f90490f8e14b43d48def0ef6187419a82ff09791bd61a386da8a57007c6518c73111631cc37a8de90a5607146e6452b8a560cac6f586f51bd2137c1988431094224046f688c70f7e1e8428285cf0ab21c3420883a90b651c363eb83308a570cc400f8ca31bd610c4250852b08291bd637a8c730662007c6518deb086207542fe8ead102a35f41a38de306ee272c0d6c1ad1b991bd600f8ca318e60cc46f584310dea14ac40a46f58662007c6518deb06561e7c4358de28b631f846f243458be21df2198cd9d013e0cc46398d9d003e328c6f584310942086c9058de310ea20ec20a4331803e1f12046c05f073d007e00f8deb086212840f882011b1a358407591dd00721c340548f35011a0a8c6f28331068a37a40d285c30fa90d166f284311aa20d146f183c906e20f8c50f433187da272a151c8f5105903ae1008d6103e236342508c730b62379446687930e3a0e9c0758085199103ae1008d610f261c9c3d1871d074e1ca427581f11b1a477c4808de31bda0cc4a2284151afa0cac75688c71bd1007e07580391b3a37ac21884a10152022c109801f0b76027a075cd9d18e603ac021827b8152021c13d40eb98e637ac6ce8d61036a1e4c39387a30e4a1dcc21884a10426022c0548041008a33bc6f188e91bca03ac6f682a31bd21774133889f018635f44828cc88547221413dc0c3199103ae63981b50f261c8c3a886f50e3a1ca49cf8d7d036a00a46e68253020e0a8c07582dd04f636f23eac4e51bca33246f685d50756157c70f87d50f861e5428288490a5e35f419581cd2895257e2728507113e1efc3e087290e3e06340008e0e92bb45d438e8729074e51147578d7d1992074494f495b9ac23674250893b1bd206dc0fe8d8d127a37b42f6841506560d244768de2927b24ec6f484e5036e24f41958349245e378c3e0871f22e924f649d8de90bae06dc20694db0752378c70f934122e924ee2fb94f6912b13940da87270f46030c44a480d9ac213946398d9d036a10542f68ded101a378c133922f0f821c7c0b949119ac236746248de3094217dc20a832b036a23b247ac80b0f2a37a2416c1f11b1a13ac2ae880b1bd220b419583491bc622040b98ded0e4e1e8c463482d901637a401c81f11b1a10542fa8ded0a0a08ac94f80771992016436a8d7c901717f4a7b45bb833a07dc6c685bb0dff37a4368c1c11b9916ee2ae834d12161054206929f00b217342f883a9199235f46f6808520c2385200fcdeb1b3a12840c58de50bbe07dc6c6855d003e0cac2dd8de90c12137c4758a7f039235f22ddcde51bd635440eb8de306e22ac200fc4a10316379400f86091016) (ReplayFast.packedGroup 6 0x176c0f68d8d0aba1b542bf8cc90f9a01543e18077065614ba051d23d1afa074c0518cc903da36342ae86d481470ef41204027814635f40018005003e37ac03f8de90002328c013807d06d607b46c68e930dd21b643b440a3803e000c0028deb00fe37a40008ca300fa071c90d888a80fb01fc6f480050006358403e8c5f034a170a03ec01f000600146f5807f1bd20004651802f06d651e439286eb033e028c6c6807d0b9505be639923d0979000600082011ac100060f88d8d0aba0dac0918c73247a35f40d2923d1afa141c0f88d8d0aba137c36a8cc900aa46cc1de8de50bb615fc3e487cd0e521c8441f80012055048e26f836b02da1c9439387730dba3da42bf8de30bb60e446f2407f9bd60014001801f0be614340918d7d05ba328c0b7807f00060c1c002407f803e000c00281231afa0b74651850d0be637ac03f8d6102df05bc0f68d8d06fe31cc1a2834b07410dfe00f836b004e0dfc3748e9286ff0cac73583e10196378c1a38de480ff007c0018005024635f416e8ca30a1a17cc6f5836b005e51e439286eb033e028c6c6807f1c9233241de837e85bb37ac1008307040235840f88d8d09d614342f982dd199212e438e879302e631cc6f181d906963dca16ec2011ac20b7463981d900724bba16ed2170e3a07e6394818780a2061a091c0050a1a000c2f98c3b039e49640cb806500c6521c369865f1f05001600180050406048a0dbc0bd18e5063600f836b02da1c943758773033e3da46f183991945048e6b080051bda000c00f836b040e07cc6518d8d1036157ca4a819e800b37b46f585590006007c1b580051bd214142e784bf0f920e9c3d08123031a31cc0f68d8d1d5e48c42d98cc901020ea402a91b3194506360918ded003e0dac25f87cf0dd6000c00f836b03da36341008ca30102009c05141239bda007c1b584bf0f9e1bac3e687210f920e9c39480031ac205b463981231b1a3abc664819f194606346be81a52889067e0178e92831b073402a91b327924a7a091c5cf0ab23584001801f06d607c46518795242500166f58ded0006007c1b5800504020754651812318e607b46c6808124621ce437580a30062378c1a580788247000c1008ca3003e0dac01381ed031900166f58ded0006007c1b58d61000a31cc01b8ca3005e048c0c6d4971b19048e6b0801f000637b46f5800518e600dc651802f06d621440918cc900fe028c3748721290651e2091c1d900aa0e7c9e48078806f07646b084eb0ab20dac0f88d8d024635f428480371992520c36a403789d6015494f890b06560d2c6f28de319e600dc3b7830a82473ab409e8cc91bca3abc7308cf2800b35842758ded000a328c0918d7d10aa000a002c4eb1bda000c0028d8d013e35f4091c051034614241cd818c813f3ab46648eaf0e6e1c843c58792800b07c4001c4e31ac2367404f8de9036e00146f28003003e0dac091409f9ac2367400f809f000607e40028de508b636341e58d9d0a9635f40cf836b073200e46f1817310861c7419584b905b9116e0028de50006116c6ce454b8a1a217222dc1fd079507e60028de51b3a000c22d81f889c700146f280031b3a116e10683ca83f300146f280031b3a007c1b58d6103f237a40db8123819a328c1cc81231bc507e66b080051bca36740fc826b818e33220fcc0051bca36746f68003013e007c1b581f91afa067c0668ca3073207f46f18d8d10860cac4ae41f988b6027a002c003000a027c01e801f072a328c1c78de3006236741b581f91bda0d146f484e304d6363404080a310f61ba419586d9104a35f445b82dda13a3322135c09f03f237b4001801f072a328c3be8d9c83f3000c002801f072a328c1c78de300620dac13581f91b1909ae040826b01450016001801f071e378c6ce85b1000a37b4001801f072a328c1c78de30062027c6ce836b017e028c66480810d363632002c003003e0e546b08ca3071e378c018809f1b3a0dac0028de9036e175c66b87250e3e1bac39f80bf0146332404082dc800b000c00f83951ac2328c1c78de30062027c6ce836b10a61c7439287290dd602fc0518cc9000a116c6be819f2449116e0e89452800736743ad8de500060f2e0668ca2800737ac22d8de909be36742ee8003013e007c1b5872f1bd637b42ac875b08b618246f28d9d1bd2177404f8003003e0dac1e584bf0f921e842a58d7d035638541ef83a28a9701546f6803d06d6152a3adcdeb08b637a426f8d9d0bba000c04f801f06d615ec651875b1bda20946be81ab0a0e0fc46c6877d8d361e0a3adcdeb003e027c001845b0af6328c3ad8d9d1bd217741b585590a0a12fc3e48729074e1e843be8d7d035622dca228e15031a33246c683a9009e0e7a3bec03d00b2072403b475b813e367443a87ee8af737ac6f4836b0af6137c6ce85dd06d61cbe4128d7d0356141c1f881f71b1915ee6f58de91b3a37b42bd8d7d035612fc3e48729114515ee01e8deb1b3a01642a5c1c900ee0cac36883a28a57015403b445b813e000c0eb8d9d249635f41c9809f0006075c4e14345869a0d121c9c1a71b99000e6ce8003072618246f58de50bbe277a218cd8d07e315748af8730800737ac6ce83931bca177c00f8d6109d60dac1f88d7d033e10c46f680c7199248846c6855d0afe1f243e683a70e42496c001883e8863067c2758cf30f92)) (q (ReplayFast.packedGroup 6 0x277a013c0271bd635f46ce80a3005637a40d5805100fa00f40a08ca3042e22d405f8cc90d3614ac6f6832b0ff20e8a0a0cd9d1bd206ac0518deb0bba014403e84df031607dc6f28d8d04d6157419588ea80fb36740d58deb0bba000c0128d610436257c113832b0e824a7c36c88b7199101466ce81ab000600942838c7300fa0cc40d580511bd6177444684df0a0e058402181f704ce36343568def0aba1cc457787bb29b901f66398deb1b3a177411f82fe8057009c6be80a31b3a37ac1c9802b18e601f455b85df0ba637941a28dec80fb00ac6398deb1b3a0e4c6b0821b00fa37941a68c491e6a378c1b582a880fb09ac195834b11f6378a015c0a300fa198c0018d9d1bd6050419880cf1bca00941c9822f1bda12e41a38de3005613a41958b7f008607dc12282671b1a37bc2ae80c319920ef4208836b06161dc43ba87e90e6212ec31241419b3a0e4c0a0407d9bd636741c98c3b0aa60cac1938c7305660d2c6f28de30bbe0dc447d8ae51ac2422403e9014864f37ac6ce8003072600940a0818d1bda08be2e98028828336746f58d6104261e4c38e8729273e030c6f680cf199214342ab8de4814736746f585cd0146198c0a08de90c12180428384df035652942968cc90f7e1ca41d3822f064e1a6c0c58d8d056e328a117c76918e505066ce8003004a150c1c9814118e608bc2f88de5066a085c063922119910cd66f28d9d04d74a7c135414187260502152c0571d19028e2e68d9d014637a4304860103560a94193818b19461df410b418b8af6062a193cd9d0356000c01282130d363324186ce73116d0a962e680a31bd218242838d9d035608fc63983311b3a37a40d58deb09be141c30485cd054a0cac29781f70f460f2c6c642a59b3a37a40d58deb09be141c0618cc911ba07dc1b5843084cf4c4433f8cef1b9a36f462c810715261d3211fcc731bd6137c6ce8d6102da1c9c10d80c30f46332429794ab04cd028e6ce8003004a028c0a08c73045e17c46f280c7199217c46f2850d287e378c11f803d25dd08fe6f58d61043623ec195929e845f36742e68003004a18146f6834d28ae3324295929f007a086a0a0c5cd005237b42f882fe81470e4c6ce4077807a4b5a029ce730ed1009e19a8077061a009c6518d7d1bd6087402981ed06e63634639855d007a028c02382ed15562edc33f8282814731cc001802515b62b640508d0b07ee2b5c3d88de50de60c9c069822f1bd1014e19a80770cc60c340018025004e328c6be8deb1ac251e438e872304321ca43a882310e92011c6e68e9f1bda0a94029856d048a095412982471992055c4868def19de36f40a085c50b9218dc11f4077861a009c19a84ed194635f46f581ed1b1a15741b98c730a1200f46f485070daa332402a807706561fe41d18ded014637942ed8ab686e707b46c6808100a20dca276cd7d061a009c6518deb1ac20864a3c871d0e521c943b9833509da31cc6e68e9f1bda014c664869b1bca0dd4977908914fe2b8a276cd6109d635f40288dcd1d3e37b46c5902b00a6140c6f48cc90a9a155c2798718866b0c341168003004a2ab2186c0271afa0cd4a418ca3035a31cc01e8dcd035e37a42768de525de0c32284c2b3031a154c0f68de51bda0d2c6c685d10dae378a19ac027194637aca418d7d0a120cd46f445098b9a000c0128d7d0bfa17cc6f28ded03da08b428485591b1a02040f38b1f0e760f8ca2644ed90160c9e01e8345069a104c03b852b064d0b7601b86b0834718fc73d413388ca1d1201bc465214d009e0f88027013608740018deb1afa36342ae82011ac200dc05581a3156a11f409991ea8347068c0d28c731bd2090494f91dd05ba4f2201bcd7d040233243de87370db2520c029402783e2080401b85f30bea37ac6be8d8d1ac237a46f2855d0a0e069400080270daa378c8ef8cc8806f08b40018deb1afa35846f68025155a2c7c0d181a518e637a42fe80371bca0fb458d44e5963e138e01289dc897f018ca4344bd869a01e225cc4f51d01116e22d8519243649640cb82cb0cbe0194366846f0ad247c222dc50d0b921714369856b20c63a021e5c55d0e610e6e280804b0456060a0d0c39b079637240d08d5e880331c462080c1188d0f2e1e5839a87c30a5c49f829513010f2e0d781a51aad0ee629888a687534a7c200943a873735ec69f81bb1ae90d862b690be865f141c296432d925201ac50e41f98d72277a0dbc6290ced025e04b85ac833f122c1dc418d89ea39fa0c3c03d24c505be720828880ff129c4d5407d80ae01ca017c3471cad00a6739939e804f0cb447d401f89d648443c9400586560c6a001c003004e080c0028003060e358401380050006007c1b5802918e601fc6c68207194600bc0cf86e90e42383c0b984e51bc637a40ec834b0fd500a66b08027003e0dac03e8d7d02de379403f8d8d0052328c0cf86e90db2061a014c02906d60e646f184ed065e0c2c0fc876a82df3584013801f06d60e3c1ca8de3194613b403f8d8d033e45f490b407f804e07cc001407d9ac2019c00280270006007c28c887106c201f490a8197039e37a40f9818d1b1901f60138005003e0e547968ca3036e3322013c005000601fc6f4807d004e05ba1bfc57f1cde3a4a03ec07d003e000c0028deb00fe37a426f836b004e31cc91e81d3007a35f428380a31bca) (ReplayFast.packedGroup 6 0x4f46f6939f0e561c7c07ec0fd000210541a38de30192328c0fe8d8d041a45d46b0413d8ac20ef485f4123845203ee18c8cc881d7493428d8059249219ea062c3950829027e5f48025147901f62b0850d0fd6171c1e2835080c71274363814080a703eca1c40518026451a013c4f72279007e2ce8f3a8003009c000801f03da367402881c918e607dc1984051804e00044588027003e00040f68d9d1bd637b42e98051156e009c000801f03da36740298cc928a61bfa029c01f000207dc65181ed017e3672028c1ed1b3a1804302945303ae014200fc001003e014c2b6919880a7018c029819d1ac237ac00f8d9d0002000c0138ded00fa37a43009167013614142ac85d309d600941138e7d16961d0439e873f09061c843e187a10f6a1e4c0b988c70b66511c22283d280fb36740e882f905e631cc06181dd1991018e00f80010436022c2e5801f000600946f58d9d1bda174c5908deb003e36746f685d300a606746b08003004a009c30081d118e61f443c940539bd6007c000802700c6086c0298d9d116237b42e98ab680a73674458805280c735844228d9c80a718043029453027a01461718cc8803f358400f800100a207c46518027039a31cc910888a80a308a401381cf1bd237ac6f685cf0ab20734639819d0002000c012822b17ce07c46519213235a0dac1958814803f009c00088b11bd637b400f805100a637a42e7822d156d014e01380011d5a21446648c7303e2134a00fc003004a014455640019bd630ec013801f0b9a00040298d9d0bba37a40e580c480a7000400f8deb004e071c0298ded247a486c6398cc90402134a029c1c70b9a30ec2e780c51bd100061098001045235840138001039a31cc6c68deb039e37a42ae8003004a086409180eb163d00066f58d61004e01f410c80631bda146402981971bd2000471f4063803e36346f58063004d01466b08051004d01f600f85cd0461018e2e785d11bd2379409e809f18e5007e013801f00c601f40e381c9036b367463982f905e6099c664822f066101f6031801f0452084a031cd8d000600946f58027036a367403e921b1992021403183a71bd21cf4368822680fb06d46f58d8d1b3a01f42ae81630006009461c8ded00c637a426f850503722bac4468e7d044e1d0439e873f0f861edc3d087b50a5e1a0c70f8119288e1114a2c41b98da23672031c02700c601f461d80c480fb06d46ce80631b1a000c0128deb004e085c0dc921b199202141d3873d044e031c0618de518e617c403e41b9842e18043028513027a31cc7348267199106d6013801f00c608b455b8c3b1b9a03146f481c5030e31ca062c4f500cb062c93040638426007c6b08027045a2adc028cdcd037206ec032401f804e007c02881c7039607246ce8c7304ce085c6648063120a0bfa031c6010055014600f8deb1b1a15740018025004e358410c8213039e07341158de918e62f9c09180ea803f363400180251bd6009c00f80511b3a085c031921b199202141d3873d044e030c0638c731bca0d1403ec57b0b75018e00f8051042e373400180251b3a009c0318adb038206fc032cde9249631ca031cded008636746f580270c02181409e8c73036a09ea028c01f004e014428c923d2436065c0ca8cc900ca018c6e68c730006009461d80c515b601f415140c598e617d40628de480a3007c6c68003004a014459042a3838a37a2028cdcd1bda37ac2ae8003004e080465182a30cc60ee463980511bd2137c28281c50a5a028483e40519d5a17f402842a3800600946e68027054637a40c38c73038a2ab2151cded000600942898ead0bfa13d42a88cc91bca0f341d58b1c803f37ac6c6855d004e358410c82130546146491e819718e60c1c00f42a39b1a37ac6b08213043213ac2ae8027055215fc1b58dcd054608c200fc01f06d638fa151c003004a37ac0138e3f249237a42ff81bb054603ac56c42a99bda1f243e683a70e423abc6648ead046237a42ff83a902da31ca135c60f257508fe2898d92845f017c0a2930a83bb05149bc41d783960d3401e92bc80a30144200418b8a26492403284be80fb13d4a434053839e3ab42f9923324b24924080845b1c7e014c32f82cb0d9a0044a468d1880a71b4c2e48e351d01009e013819d000637ac6be80250d8609ac6ce805300fa328c0c58de90bba0c346648c1b047d062e6f58d9d1946000c012819d017e3324048821b03ae31cc11785cb1bd901f66be807d03ee077203ec08b1b3a37ac03e85cd0ba6177c6f68de50a1a155c66481f71b3a31246f180c318e6226c154407d9b3a06740c58cc900fa306c639405384d6367400180251bd6009c0ce8d8d0aba014c651920511420e9c6b080c90e7a31cc11381d71189014e1358d8d1b3a000c0128d7d1bd6009c0ce83271bd2141c26f85dd00a60c341f88c731d9e3322193c26b042635f46ce86c3000600946f58027033a075c63982f304ce08bc0b28cc91bda3d9c17f426b8d8608a401340539bd636742ee8003004a014a133c0c31b3908fe0648c7280fb000c012822f1bda033c6f285f100f9062e0ce818b1ac2075c171418b8006009427582270e821cfc39086d90f6a485c0b9922718e6378c903836b1aa105861888bf8828311d404a85ca81471a2c8d3407d8a1a155a028c051194202f4663405181960314640402b879e))) (q (q (ReplayFast.packedGroup 6 0x3e448c891f124e24a449182250b561a043784111819e0444097948d004a530c31d80e5063104be774948d16210446067948d018a27da067d1e703ae04bc00380cf090e38c424c8e571df2101c0a982ef05720bac0d682b50022474497686cd0d9e197432c88731d62271c62a8c65286211d408892bb25f606643d7893883af0c4c06781d7216204bc2438e311cae3be41e882b905d62d6424182b500224bb436686cf22d619642d28eb101ca2a0c08b81290e0a1c249e68f311e7a2fea189c313019e3be417582b91cae075c858812f090e126415a80110d9a196475889c7286211d41c288308627033c15c8b47019e3be417582b91cae0f4422781d72162121c24c82b500221b3436792ed0cb2169498a8eb101ca271ca18847506b21c0c54241d7825e033c0d6c4a1056a02ca097c91313c2033c15c80cf035a04bc4ed90b103ae26bc15a895683af0c7c1ef8493089e03dc05790b311de203c3328438825f033c77481ad1c620dc4a10812f060e149473888ef138106b671889d6825f26dc3f28a32819f479ca74812f019e06b4809839c835b033c09784a1057602ca097cee9019e38c40d68a09140e24645068a0b025e39c4508901313ed06b6a7489131dd203f47188e57035a0f44243829f066600aa0d6ca19053e27e472d8197804a06b2067d1e7019e53a2097ca07123228345048a0b062626c2067c1d7019e3ba40978b06819f479c07e8ee903ae065c7318197004a244c01280cf053e113c1a8806b06e60e4e1fa93490fea1494726876086e7395c72d8b1086a300947188e571cb627e20cbc025147e0d440cb812faa0602b40978f44819f033c4dd41d7a3ce075c5938ee903ae38c41b98b230d0e38c41c9839512fe25dc089897a872b2c841ca8e7116390e565e287590e2d0e4e5038919141239c450543798d7e282a1b9c98317de2fac5f18e711799075e8f38ee9004a38c41b88e5707a20dcc340837903ae0a7c7b2892283af00940eb81b086f3009404f866b16d90dce0128a1d125229145198a411cba0a7c3c0876726910dc651f8a43148e286c4938e7114610d5e0128a43148e517c493405b9d8e01d402bc05700b63942170cfe505c10d460128a0285c30b847458ef6869700944e843458236425219ac4511d990cc699e8b68864f1ee45d04319894202cc14e831907ea2e6218cd28306122e8c78b8b9904a21c22189c52511dd0c1e52089bb259a248a181c9f5053224a217fc5b90a4a0a644f542fb948e4b344df425b84b62c9a09dc11b076604ea087c3f50a4a01ac0878f4a85c7076c0c8887285534a0c0f181db068e144c5fc42a3aa5e42ea0b9cbd700de2832067c697019e089401282db053e055473182e720021d844d9877b1e6205ca13dd11d1449099e012891704ce218c0128a0084cf1d7c7768025223a27ea067c02505b6033c492426184c239447528263087d0986130828683bb009416d866d004a1d1c3af81dd13f507f62bc8eed0d0a07f2117c35b1df60de20fec7891dda4d920f9c579092d07762bc8eed092d075e324928f10261ecc7a589d6839f009437241c58d921d820e1c02513b106ee0128f6b140906e67b58b3e836b1f742f441b1804a3dac52041ad9ed628720d4c02513bd05ce14f8172832f00944df892705b605548008fff143505ce292806b07ea534a085cbd7130228345f788d711aa046408580a11f8e02c42b2870917c2186c75292831742039418480ff0c6e05cc5e5806504a105ce18982fa8217042c506416d99f23b320a0c025135504f601289e482471ee41cb40fd804a278207dc02513c5033e01289271cc6243a062c02513a501f6012891280cb2f2c1f48bd680bb00944e14003804a275a000c05d000200a4118400180ba00a46398003004a00040a08cc900ca01f46f28bc701960d5c651839923bd01f60328de900ba00046398029000600941038ca30142080c6b0816d0e4a1dcc7b48de3071e2c6a032cc7300ba00040328de5019606b2032c1d51ac231cc0a08cc91d5a35f400081f31b1a081c65181491bda0ef40b9405d80ba36740148c73000600940328de903862ab2032c05d000213bc07e8c3b00c901766ce8c730002067407d80c9019e328c6f294ab018a378c195820d11da3582014c05d005231cc000812303e6363403e921b1d5a080c6f68de91ac2157c103816d19461c7440d915a824708a402e407d832e01760da802998e600046be805d005217bc2fc8ded027a37a2014c05d0b9a35f46398003004a36740d4807d005237b203ecc7300ba367400085ed05fd01766be8c730002048c07e805d1bd201f46f6813d83e6363409e81ad840e328a09ec1b10002206c1fc407d98e606c40cb807d1bca06c409e8ab7156a0fac558407d80020ef4480841306d60e3c101832b1bc6210c6b0405d81fa048c6398d7d000206e40f98d8d00ba37b403e8207000101f665181490406358202ec00109de31cc6a281730bd606b41de807d060601744419124837303f40cbcc73028233220b9c50d10e10506000820709a503f66be8c73000600946ce81a9028237b49cf80cf0e56379438f80fd1bd2175c01440fd9b3a06a407e8000828303ec6398d9d05fe000406492351945048e1148122827b0dac000876d1bc60e64386412398e6048c6f280cf1b39048e0918d7d18e607846ce819d0002) (ReplayFast.packedGroup 6 0x113c032808d03524ac47ae805f0216033c4fc89fd00d60424637826d28b9023603280cf04ce197c07f82cf04c1017e03292b1000e3d1475d9503015a05a428c805f011a39a434891b302f208ac7ba409f937e0194858809e80cb075c4f281d71df2071406781fd00ca243c48e80d700ca043448d81c5121e033c48e810726a6247a083d05b0f2e1c6c872406583fa019408381f30ffe49f40e289aa820f041c175810d038a033c50989b500d606ec76482c718e90196032810705d604340e280cf142e26ec38580f7037627c4764825080cb07f408382eb021a033c088806501ee06ec10f8e571d92100c50a89ed00d609461639129176a319c38a82492399087e23f86810689019603281c5021a26cc03581bb135a033c7648c6f052a26bc8c089a8822304340e28065019e284c4da8e570806287c088865713f507f608382b913c504360eb821f03fa0434a7381c5121e035e06b8922843f0434067891c83fb043408382b9124d04360eb810c823730548808aa2821b07f408d8681021a11fc0e2821f03e615543ff927d136d087ea7381c513760d14516411b820e0ae408694e7038a26fc51f80f7023607f4518411b87de0d6c2d5811b272507f6242934c821b075ca7380cf1446043471e81fd143d043608394e7019e288c0e289b505de0bac0fe8a1f1c6e0c841ff9443058e04320fec0cf038a0a8c4da41dd8d0e04643cc41c5a842041a0cbc1970eca01b448d41b18c7606c40e24107820e075e25081bb016507460128b98838b18ec0e241bb80ca18ec0dd81c5819e12145708f4e837701940d8ce5725060d1c33e410780ca041c21d82bb020f041c48941ad91a23112083c107027a2842083c9d5020e0af20cbc0690ec9041ea748689032e019406781b10cae03fc0d686770cf618e4136826305124fdc28981f90a9e366466f81d1020e31820d8ca0303ba2c420d6c4990cae03fca67867704c63eca0cbc06529ce523433689f900d60b8414d85310a8a2712085c0cf13b103b697d82a88163009458d409f81f6283a032c0650942042c059406580ca3be415c81531cae033c0588a43124a291451289bd0d0211fc04f811b0e2642547768a2f080609ec51e40b180ca3be415c8153019e042c07680b108fe121472b8197035a06c4201879b060e33442bc8e0705fe375a0d8c1b112524d5448f41b188fe1f94343811b212a28ca0d6c9ad121e270414c844f0c9220020cbc40907fe0c1c0b9819708b21f9448f419788fe0c0c5198c3508a505ce4db8459138102c60328ef90572054c06780b081db3be415c815301d9042e15a806481db0bec49340b1923a28a451387e51369027e0a990bb137901960cb80b117e21a2424a8981019e2f5c5068481014204647e387050e121c3c04f8065179601ac07682bb16f23b2443080e918460944230830906da4a0c3538c4281db033c5f88bef02e6042c5f4409f941a120472b83d108120ffc1eb809e8163065c4a294e90162113c0cb80cf09420aec05989e914220a6434489f701fe03b40dd8a0681db215c42c8a11091212647ee934d1f2e4d641bc8ff10fda186c0eb40b1832e06b40d88a1117e612040768bed1cae02c433941b18c9206b40cb81b1164a1a1c72b848507a2071410f806b04d207f4505426988fe113c292911d0a8e202475b877f0675087e23f8a0701da2f220e2c3d1090a1a1c20181c500d627540fec0a10aca21f43bc86fb0675071650380b1178906c65928e5708120ffc0d8806f08b228220d8ca0b01622f7a0d6c1ad032f03f40cb807c82134a0c752830901ca04249cb4197853e033c0e282bb1df205540d88197037701ac7648c6e83630a7c4148e570912113c01284991fba3e5c9a681b1044a4d243b087b31e6206ec07f93591ed6219c7f881d70c36087c8ca864501ca394419e926a83af122424c91bf1d4a1aac006858b16690716067829f0372009415e83571cae121413483d1038a06c4a2f8f5d032e0cb419b8c6f139e01449d794c1045609b4996874a838b07f47bd41ad819e2c6a0ccc11b177d04ee0e29348825f01ac226829f0725044678a88ee821b32946f880cd1b3d033e2438e31019e3ba425791e71c9e04440a982ef05720bac09783d1000e133c0d6890f1252247c48d8923124e16ac34080af279a217c08687ff0c8a11543ab8676825f121c0678e4f02220bac7748e3123ce001c17784cf035a121c0678e4f02220bac7748e3123ce001c17784cf0572054c25783d1025e2c444fe9193140a26bc05782c7027504be0978f430cae186c33d85210332276c035844d063e23bc7de89c1137e1ddc3bc85ab0f223bb419a83ac833328b447789ba825f286c50a8a1d1366285c2d593cd021a1ffc22a946f13f1044606781111fce194c76182bc8223044403e8967019e479c088819900fa20cc2438e4f02aa001c24c865701fe233c3198443051a3c02088c11103ae04ba146cff10a2219d2084cfad0211075e25080b2825f27548f381d7051a19b4097428d819e04440cc81d7090e393c0aa84af07a2479c71884990cae03fc1898a3313ea28741968291044a0c643b086ef05be3b5c15f80ab02a211cc7418f0110720a3218cc77b1e6222e2189c4ab13da2854148806b05861a2417041d79dd200aa0ccc2bd0223033c21a8110825f28143a38fa713f904468f38ee90222)) (q (ReplayFast.packedGroup 6 0x2d438087a51dfe01ec38b81ef0c3202d438087a9156612340328aaf20223e5c330806082ef2c4c45580b502ca01ec30c80ff02ee2ae40f7c22902f2020c0ccce1723361304030417787ee059438087b10de601ec1118069157e47a40558b3b02a216842398f7e81a7342c3d587df0f621bcc3d487b307ee111c49a80d30a4e02ac33485e902a2186c2b98fee81d703ac10e807b1c5905b61118934822b1a0403d8119022a3882075c0eb16aa03ac096c94f025a2c4403d82c90c1a2d4c68f8ab6825b05b458841159d9a4fb415782330c3615cc0f2812c81d703ac4a98b150e021ea4798847d059204543068177184234f4578417796b235bc55d4115893e0b2407f89530e021ea4798877b0c76195c145807b1f063a8c11481790e6a2cc413c907300d603940f18f8518b903ae08a80eb02ee059458b81298c1a11f45898d6f15550456075807b05921c043d38eed2072186c30683f70892045403781410002379455880e5091610941a48078822b0fdc07f82c900d22afc0558151022a119c38087a70e0e11f400081291bca01e41a493be82ef05dc0b6c1650c763e7c24f816d176d03ae075807b02ca254430683f7126a149c0008de5056637a2075c1650c1a250c0b2807b01fe195c14580eb000105de31d87010f4e3bb42248141223a0efa069c84701a625249e491e482db18ec224865700f6050407281991f06072c13c413d80f62b02084d40f00f70aec0f782b500f5039e5cf802513fd01ee03d8108813f19dc33e853b153101ee04f80e700f604f2073c07b013e0ad4593409f88f605b40fe805f056a057403d816d08f603142e6894508924db43d38eed27da07e422493fd09ce4db43d38eed0f4a30bc23d8491048a04649c6814103ba156c073836f0afe05dc3e48cfd0e86027a0fcca0d0df241720b6c0c503f20b0c0b68025109e212c3f3416d88f6232c16180250d0e09140b6891683f30ad44a28449291a27dc08c814120f20394a618b9a82db009440f88231dea11ec0fc93ed09ce230c33185cd0cae3c0c48d844526da3d343d287a9086619343278eff0ef61af42ac816d0f3a0f9c3a787c1054e13840df8338843f18743964195832a18ba0fcc7ff11222022084c05f09c90316062810900be031415a83ae818b03140f7c2b50496278a062c0c5056a00aa062c0c5291a07e423d81ef03fb009482a89e083df0ad44a281f908f611249b687a71dda4fb43d28eff0d02017c0ae8b230c9241d467185d31a1207bc10281ff1a0a322c4508cfc83f301ec0fc8a41004a0ad45f641f980f604f40fc948d018907e603d82b514222fc44c284470e02401c5af81410f522f6c3bd8f31053a122c3038bce818b2c44062807b027a0b0c23d871083af057468441d19e1626ea0a0d13926d904361508f98818b0ad4583407b80f60504086407b821a009406289e300fa0094224936d0f4a396403d89aa818b043402f82db018907160b591410fe506ee0c98d70821b0ad408641b188f63bba086cec5021906a605a8540833318ec76e410d821a2c8a0b4c0b51e55050602f84e2821b050402f810d09c5050602f82b5163e04360a0810d01f5050615a8b25021b05a40a082b5004a04344d5416982820ad402f80c59eb603120a0c2b513aa0ad49ba87a7200e186c22387071e2e039479388fd16350446180841703b904363058f6082170b3c9d48d688213017c4ee40cfa7aa4dd204fc25f046a3432032c3f500d61ecc3bd8f31067622f202fc05f00ca033c04f810a820f0b2ca539126819f017c15c806500be42c405880cf0932395c77c848505d6027c00886cd0d9e10f432c8eb1138e041c1db943108e9041e4e3840f295a11d406d91bf16e6106c2e08642813f0ad402fc05f013e042202fd4e900be041c084848900ca004401280cf09323aec19881370a52028464f4109857a041ea7482bb00ca2e9483780cf0162017c156810716ce00945d1410780ca2e9483780cf0a52017a058c10700ca043400880b105724ac400380cf09320422083c0b1021a0194329890d020e3552084cef9090a539c09b84c705de0bac20e84c31d6225644e3932c816353a408880b100be0094032810d0022033c24c8ebb02122604198848529ce04dc5e58ec91ea10426032810d0022033c08482bc822302c402f802500ca043400880cf0932198c24294e729d204dc75d8ec903a20cc47a88966821b0ad405894e900ca2e94837805f004a4ac45ce805f0576092c72b83d1019e0ab4086837b04da49ac1848e3b0f1e1c3c8b2410d8142017a058c0cf0162017a06bc47f045d027e7f3806480bf019406b809f00be00449768a01021724341758ef8820f0bac72f85f10cf5027e0328107013e055477941098912165c35590d3252216d42fa801d001e059c0b580a90429041e02f82bc81af017c03280110b062754032805f057a035c2448663020e4a441e8810926c22c4408589fd269a386c47089f882170894173875d135e0b048234109a5220f4424480111ede4cdc0fc82bf0b4a274414982df0eba1d8c3ef810913b64d344ef8f6d13ad042682389aa820f017c15e809f00c9035e04f8fdd2562274c008865f13b626ac0cc89d6813f404c4e9405f9df20ad402f408d94de47d202fc571057606c402f808d056a26c2046c0652162275202fc09f028227842428913053e) (q (ReplayFast.packedGroup 6 0x90e3838eed1e2e3fac81c4185a91a06120a7c4a10052053a0f9c53f1f71061691c88cf0c763c9433e81b71f3e45dc211827a828305047f593fc830301ec12f8e45042505461658ad2829f055c121411580f6352a088ce47043504266a98d0c81f3173c6d340eb8caa407a04ec2c9029e053408482f729ea09342524029813a24b401480f8813b0ad4014c09d125a00a404e8111059a50f44868011022a4bb48c886cf0b7a06042d284410e0211f47f080e502ca119c0a880ab01d5060656686590882122c0b291bf18aa271c079841b239202dc8db91b90749045608a8b1108fa00a404e8111059a243438081151fc2039400884a107ee0604a1e82cd23221b3c8e1844102ca119c0a891a1244237046c782ab1be1060623e802902220b344868fe101ca50f4008848b2322059632c8eb0822b00a44ab8111813a24b40148af3013a24b408882c9022a47b40148111022a03fc164849f0572165c11686ad18b63c740a8858f1d1e482208ac09d02223fa4014811504ba0a1c0ce81650e021e9477f87a908922c0408c86890e2e1fc483a826115f2169424793c900ca2bda0b2c3f70e021e9c3c487a51dfe1ea434b844901ca12343d98b010d121924032907515ee3b0420f842115f20c2430d80a106fa240c3344115813a04447f4802908fa1c043d48f31050e2c0469e8aa882230444014900b013904460b2809d00520604088892d0e021e9c7768707089211f447e814122ca40e45c380e50136186c2458ff5084a16649e98b83061235cc5c54111925a1a042e687010f4e3bb438387a51dfe112423e849111fa04448b2809b27da15cc580888f15f241dc245855927a604542d782608303059404e892d0052058c5794165813a24b404e8029050e027438087a71dda1ea4224802902ca06045cb8b9511fa40e45c3861b09163c940328b8283032c0c38087a71dda11f476681f315f2186c792848b0e021ea4798877b08920504580860715ed059604e802902ca1c043d38eed08922e5c47e8181028105960148b030052027457987010f4e3bb423e946e813b0274a1e8953055a027401482cd121a19ba0b1c0ff0592127c32b918102573e0c145409d813a25d4156809d023241e44b582bb030a11f44b887cb02ca1e9c3838f2101ca3b04a358969057a2c4204ec2bb091a0614156811908fa12841649079013a264c4d287cb0f4e1ea43838f210256039404d85a11d8251ac9ed898b13460c241f988a504ae205a04ec2c905760614a35894f0d120ab408c9079091a11f42488d0b0f4a1e9c3d487531dfe1c1c3d98f210256039404e84210c36254422386490e2e41d489086690b52169c1248523056210640b181e70e6e1ce43db835f082e1e6215ec6490946095c7a442bb830a0ab43378952830b00a421d811920f206144b5848b12e63fd44b4844527fa3fcc0a04185855a046483c8029093e0b2407f865728e60a2c0c282bb23023e0a0c2c233023241e4014847d1a1606143d389a713263bb424594d71e210aee4d0898f09163fd48e08835131106163448185093e110c18e811908fa342c3d287a70ea61c1c77682b1025602044a9816308fa124408893ed0fa615dc2ba925b0c36187c39b86790f6e148432785a90a1503ae5b180eb16c90ad601483c0855b00a44a0429d8b421ab2143c92d15fd09864968afa830340e40728fe3170d042e07f865f0302042a121c07b1a41077661c836f03b900a603d84a100521b0a11cc2391c95060603d84c10302087e2c9919a8053059469d8028825b52046e641159dc2087c067402d8d0e419440887070eaa3bb408a4029805a0b34443802916aa04b4014c029005a0b344438243162a0b3468587a70e0e05e4114888700f6197c07f94a7050e08e404180b50552046426082810b3e13dc59e94b304bd090e014829d005a0b34443847d1a161ea4798824316b234f455d4243859a221c4a94029855a00a20c3c2cd1e8a2fdc056402987ee4bfc3d38eed0e0e00b4166807b09423c5c81c80e50c36097c130817f030e00a470e8615048500a69778028855b11f41fb92ff0f4e1c1c77691650d0e1a7c04d8cd8830f061c7a242a989b60a9e79586c1054715b42b08212830f061c014429d9d8a00b6250802c83bb120c0ee40cf88f6033a12dc5cd04b50a360d5830c851306741f0412982523bf213dc07b23dd09e603d929a84eb017c6e6427385360c9a138d3df066109b624284d884d301ec059402f805e1b6a133c07b1bf5061e0e48186836f19440db426380be2192130c07b04e9097e03d827884a301ec139423580f609c2117c07b057907f602f940883f308ac0f041ef848a372a062c0c505f105de02f84c4816302c47ea4129917e0ff2075c47907a9034e2428eb080c3017c6ce402d81d6034c0948b11093e3f4416480ff294e186405a8b53005a2adc04181790452385c03084c1050100b605a847d0dfa00b45964129929e034e07580d30e021ea4798847d02ca05dc0948d3d0c1a2af2094c66302ca07bc094417782ca1c043d587df00f605dc7e4929505e614842b9821d07ee17a2069c0eb03f225544a18d0b0f4a3bfc324816500f603fc560821d0d121c5c83a894b0b4a183406941f981d601ec0b289511f924a541fb8d0b05e614842b987ab043a4a22016c619005907be0b280ff294e186423e864919c6) (ReplayFast.packedGroup 6 0x1dc45786570cf63d0c24c8485291a06dc3fb83bb18f608b4176818b25d501de02380f502a602ac53180ab011a01dc083811716ba040c96482bf05c22d62083c0ab011a027407a92ed08ca2d6403482a10d6a31bc15a937a8157011c07a808d0156054c68f8a60815701dc07a809d011a041c05592c9057e04ae49b918c81570ed4a098e5925d2415c5a480ab16ae2d6c03782a10a4e2cfc71a830c820f01a424c865f25da11943fb8c72811b027402380f500ee02344a981531256195c33d8107045a4b1c77489550a6a2522083c15302da001c4aa82c71be5001e45792ed12ae47d4083846f1d02001c00c8e32811b254c02380f502a601dc04683b51255023604e804701ea054c0958933126238bc16591f5030e24bc046827d2906149c0c68de88257255404e80f500ee197c71792ed23ea11942d284af07a2253c4a88f410fb643244a5806f23ce2522067c63b1d8619f432a94fa813b011c07a8153019e0bb404e8b1722f2377a04ec0cf05da02744a18d1f1625033e0a9817302a6033c16c82f2819f054c0c9812b019e05420c9d3cb05e505ce0b98ee929ce14c4136819482e7054424c8d99032605cc3179525035e31846d7807928924c7401e834d1c6232fc0548da901823252067c069019e31bc03c9449263a102466280c71ba504ae58982a11b3104562c6811481eb09840dd80f5059203fc24f812a84c301dc0dd826100522d32130c0770376347c014894c8377055c0234173986606ea0a8c223162103d617b807782a201dc1168ee929ce01e41368c7a80ef011c0a889d301ea01dca46817284bb244c15089e082e7244c4f0806902a60a840b983c318dd01de023815113a6098412e849905da366413386571e8619ec457818b2a4a322403b8c6084cf0acc4894261808e03d40a8849913a6098432b8f430cf622bc0c582830c264baa130c153122601a413092b325de0acc6374261922627840b9c06902a60a846628c6f00f238c471b84a702e5095e97f936d07ee11244914151808e274c0ab815105924b240ab82c9093e03fc0958257124e28e451f8a4305420ac212bc9dd08f6244c4ef8d6f13c105464f280f593a60b2c32f8e2f294e054497691f508ca16940c384af01ea225c33d91231d020ffc00340f593c203d44ef41878cbe12747c18d7681eb03d4257818707a23d020c3c7e31d6e3ec4489415193a6011c0c38156813b3b144864047813a011c4e182ff05b500b60168a4a82072d641538b54813b027404f815104d1027617d809d00be503c48980690206397c32b867b097a3132081c9e100d20a84625807928924c748008cb5233e321c06089ab1a260ffc253409d85f6027411681030592099c4c84103813a244c0a882fb00d2095c18282a104c2040c4dc92cd147509861558a46820711ec08189aa84af455c98b409d82a20bec18180ff0139054617d82cb05d20544130809f05ea0c4c03d8119158e307412b8b8e8627027c5a682a11a1d0bd604f82cb129a0ba602f82f484c30bec717815105d2197c24e826112250ace150829513e509864f080690542312ca24931d196a0acc1308d1485670acc7538d13202e0304643430d80f247942a98c6a84d309a4690430393ba0c0c4df8a471b8a28fa183c09f169d0c1651b8a43137a491c522430393560c0623d924e805b29344d48a4f090600b405942fb9df20bea17fc05f05f10bee4e982f7813e2c3a0b9c9bb136a05cc4df42e78b162ba210fc4c102fa087a170c0f71f6238a409a42df813e02ca16dc09f15690b36224844f146d03ae246863323fe3ce461e88290d5e1ab48df93c10092385c23585a1221a036407542b18c920ac2160cfdd0b2e3ba415ec26d11cd0aee01480b2856b4d3403c42b1888e149c7eb93e082ff05fc005805f090a1e34107401d803a003c0b3816b070602a42cc8212855b17dc47342ab937e42ec07b92d2854f1924987428b93c627448c189e0850f02cc4ee42618a4e277a12ec22313bd095e2418b7682db05b44a7424d871e346a03bc0771a99090e753946c841f4ddc67241f38032237a0eed49911f104ae32b812a829f158410b4103889203dc37191b0819f0a84589409f819e046404f90791679033e067814f0052040c8c18a50819f053c04f810300f64dd43d3870722ca12443d28687019e07741214103829e00a40818a60829f053c081809f03e6093458981f39f9a045c0f9937523061e9c62792ed20f22e1a0f9cfcd022e255c83c8c0e8237130426482a6820700a41078a63041e095c762801121a61694329809f0052046c18290ed03e63c0c08188f28237083c12b8ec5121a0afc00890d3013e00a486d88e5036e3b8c59e825d120e2424887811a84bb0fac1ee937b0b7e4992107c2571d8a00449768029041e3ee430d825d060a21b40f9425da072202479180291a162a02107cec5121a0afc8a1903927fa083c3ff4257813e095c08c90791f9e2cfa12bc09f023241e4121c02914b1050607b8dfc813f053c0a0809f00224bb458a409f8282027c7e78b5c8283090c04f8fcd029e3fd40a08447088a2e9c4ab8c02849b460c5794243813e053c7e68ff50282090c21584450e26442415f890d1665027e0148a63091600a423e8ff50282111c2228a8f10f221dc12187a71a1612a454683d107c614c454581b70b0a027c80c861b26fd))))) (q (q (q (ReplayFast.packedGroup 6 0x298c0038229008202ac08a802d00be004407680e901ee0bcc4ab82bf231a049c38a80771e623ba466a8c0c81db00444a940ab805a0104008800704522dac055805f05f2054c54240ab80be4e2417982bf22121c54798897301d205040938cd5181a38c4600409da2121c5479889a701d205040938c051c623042020c011060e278a016c9e30023001c114802d00be0044242804102f2395c04b8ee9018a239c2fb8ce0812f395ca468179093205fc0238e31115a431c076809726420404839409784be3b0497d90c700ea04049904041800e08a40168011022a121402f849905e6025c7a1918110b6547c0db8657299e22bc33d809d2782271c754841b09b650c473a8041008e05ec0e5816e8083195c24c91e706c609fc1d2804102dd027604b802d0022195c33d88af000e533c0db951f10b6460472b822900be0bcc9358c490706136c04e805f070649ac32b84850932479c41b858d070a09fc10b81e90ade13540b74097805a395c003822900be0bcc0088957022a121424c80771dd23d7410f840301561d2c4e392f10d2a50c48c2407782ea12148e88e5700be126403b817d02f6025c4e38fa51c82041c24c8e3123ce03d204bc17b1cae034c75284cb09a2196c308826505ae2cdc04b84991c62479c13f8e5480ef017c0238077049a49aa08ac05f02a637ea083ce0d11f2085c081c38103d503d6632932101e9025e04b83ff260503d613f81e080ef1214023807718ca0b8c0f14011805a001c114801102f2395c05780f1018a011c0c2809e818b395c242817900be08a47748f5d11ce17dc45d409f81e2001c114928102a6395c0bc805f0932011c71888ad049a027c94140af890a05e402f822904f249ac011800d049a40fc9809270813f05e411488bb26424a4c97d408d82f208d413c8ec101be4c8445d4011805a017c003822905f20bcc0a9808d05b2001c114805f05f2547c242885b02a6126400886531f72434c870911b0cf640dc04f926b27820c9204fce5700be31240a7809e8157017c069926b09861b6c156920c811b00b4003822900be0be40a982f305b200b400382290022121472b808d02ca034c93586cb0986132c268809f29ce3ba42f8920c813f395c2e391e707fe027636d8046811b1214008805f000e08a417c81530932271c62a917b286211d4046821f2562539c774874b25e20da2046ce570932023487d92f103362cdc0ed94f903c209ac1a1408d890a017c24c8ea52506471c06d84751d1e0e241c2808c812f121402f849901a63a94268861125ba025c046c137042d011e242805f008e002c107407780be12647608f25138e4bc434a943103d60e348cd4047890a017c24c88e703ba3392016c02d008e001c0bc860d057e02340728076811b339c41782330c36094203bc23504be186c11982c4808f00b416f895705ee00b6003802d008e01dc31d90de80ef27744e98077000e08a4023807b011a2b040ab83052a2a0bc2046c22900f60c0456089c0808f00b4046804702c627fc003802d008e437c30d8077013a1a040d88449122d0276494844927f902360168007011a02748c089fe813b001c016808d2302001c0168077011a027415f90df0c363bd4502409d800e08a411e408d93ba01dc18080aa80ef00b471789d2805b27744e98007045200b403b808d13be03fc1648657000e1cd4a39847b0106529c11489e5016a244c3408e130f4e3bb404e8179047208dc04f861b1d521a640c08579038a04544ec409f82f2244c70987a91e621dec32b8ea104be275c072907300d625846a08104813b244c22493fd16be186c35b89d8811b04f4145407793ba11ec03b81d1148101de4d58dc513c900b64ee800713a601dc01680b5059603fc11c817900f6020ca53865f0e6a08a408d82a90502167c27b84ef04be078c01d87f323ba1b7a016c9d30596001c016828a80ef001c4e982cb005a08a40ab80c5008f0a2c4ee402d8c1a2432003c0771576001c11680f5011a011c07a8153013e001c7178077126a08b402f92c9057e128404e812b0059001e04f80af0cae03d433d80470942054c04e8007019e02ca057c077008e027c07a809d015e054c49a8a4915721f9455e40af82a64bb423291f5095e3d9c02f8ab7149201bc6648ab1015e479c55940f5813a01dc16d408da9ce3ba402f801d011a0af204fc0771555027603b89c2811b14c4a8f81b70b0d01de023807700be01ec17782eb011a027404f82df12ae00448e186cd0cba06540fa8afd08be373c6c88db8813b01dc02f8047011a055c17582ef00f6027407a80ff28e63d0c7328015001a4b5c0398c7a81eb01a450189ff0d0e11240d889e70c360a5433e8c6f25ee315a04ec07700be011c0468157093e0bbc03d82cd0566366404e8069044631bc07a8103147628e451a89ef146e188c3248ddb237a20042d284770d8a10bc3fb410380ee01ec14540f5940627fc4f3918314010276023807705de023403d82b305d6373c4ab801123861b346dc865d032a07d46c8408d808e01dc175807b00be027448682df011a26ac07a8163122d03d64908929124e095c48b87a70cae3bb49ec8676813b01dc03d805f013a0b7c48a89271242460c49240ab937226fc4d691831379027603b805f013a027c4a6409d80ee01ec4ab8916811b011c03b805f223101de02380f5013a) (ReplayFast.packedGroup 6 0x21fc12c80dd00f6045a0ccc3ed07de2d2a0cac0070329033600380cc832b01ec0664165919227da03bc4e91d2901a603d863f0d59019603b80650bba01a209cc4c906c604e20a2c14502c9062e328865502620494359402b800e00aa0c3c68d0d46061a0c0ce5700be3ce431991ff187a062c3568049071e0604886419381fe4d620c5c05f159218f494141878b3a06020c2c16d0cf102d62898b2a808f02d40234019816a0062062c0b50189060605a82e682ff02d40e2410b816a042a0bdc0b523c505be05a816e82ef02d47874175816a14fa0b9c0b50b19007e05a801e82db02d47974165816a1072068c0b501a1058e05a8fde82a702d48924151816a40ea0a7c0b5260d050605a8e40827b02d43504139816a424a09ac0b5221d04c605a8ff0825702d43f94127816a1622092c0b51c2d046e05a84da822f03cc0249218822b0914059410d800e08ba083c297127e2b72020cd17008233f207cc10101f20f641f18c0a82030f941f783f7180d03e660983ed181103de02f8f1881eb11241488d6a81db33f4686824f1a7103ae0758025109903ae003889c81d3009443340d588ca46aa066c3c113a102c675493090c2e1aca013c0b50d5a009c244850e815f33240a28dde80cb08740328068813b06bc197408d97a600945104079a4ae009403f405d80ba2ab203bc0771b4636ac2e88dac80ef01dc2ed85d51b6101de07c8da480d333a42ec85df1c0901962eb85e11c01015e02b80bf018e326a02bccc1019a31fa020c2551a7100b636b8dd0803312345f24007800e00647f4802d008200640578fe9000d011e23591771fe101060a9800700320ae402082d905e608a406780ea808318cc0fe4019805a001c00c9023008e054c020895100ae08b45308b5b058e019202bc02d008e054c0208a61000e011c15c82f3057e0064020895100ae019405882c080cb12245a989e1256a49f485d8689027210a421987770dda1c6c5a28819269a479c35e8b2f011a2cea02bc00720462d6a020c00705720064023802d02a6408c020822d04520bb402b8065135601a46e782a1149101a60a99229012e0a8403c94491c62467c64f80a114b1019600382b9005a0064811804702a601041168057259a001c15c802d0032408c0238153008208b411480570912279404e844f00d2025c15094a306ce01e2020c00705720064023802d02a6122481182f3057e01dc058805701aa26ac02080e914be295c8338065102503a6718934d14be296452d811904ed01060038019008e00b40a9804081ab001c15c802d0032408c023815305e601dc0588057259a001c02382b905e60afc01680192046054c03b80b100ae03548c68715091203a45ab8065166503a6003802d0032408c023815305720bcc03b80b100ae03542448e31269a2d5c59f84571691035696689e480af255449586490912035493e902d0fb21ddc3ed894f00ae251a06ad34d0b3502c624c8fdd003a02c410f817911b24d4c774827f02ee3b2429981f880ef001c15c8047058201da04bc069277501de00382b9005a0064811804702a601dc2448097149202769668abc812f01a41508c6f1b3201e4a24931d04464d345a18cc480ef0b0449a816d1b3201dc6d78527129d01de24c8d93047e198464495251a9a090c630404780ee0274023801900ee0b24003946b1696006403b82c9294e001c07f80d50c32025c04182b9045203a204bc097003201dc0238007059251ac07f849f05724b9c55a80690a4e31bc6ea807926b2364a06ac019008e001c8118286818b3fc48e24097929a011e00c80770052001c164946b01fe025c06289df000e1864a5382b91c261ea43d980d50c92011c4e18229010603a60bc80b50331031601482c928d6277c01482c9294e03fc24f82b91c261ea43d980c50c92011c4e1808313a208a43248e130f521ecc3d28eff088e0a648908f490ce2186c24680b513ae1a247cb907523823fc42eb8d870ace1aca062c0290189035600380c5a046279200cc019015e00b40a98a52815f01dc055cb0f0052274a04fcf4704f502765a6802913c1025e0148912811b01ac1fa80a120b2035202bc42b07ea14949c594230c36030c86c86ac803300644a18b13259a2c5a00cc131005a001c15c849d110e1a2c6ad82ed2232122420592d10b3a162c61e8bc1026e0e0c00f8f5f0032004402b8b3680ef055c0164047889e0432020d02314c900b66df800680333a4400c8f0c8047070463c4011a6b606b406180c91905001e0088023291a008c00880070452010417f81530c1a3b1416c4023802248e400382290082008c306802d090a395c0628f5d08063b1c13f92a8805b001c0118011008208a404b40238082001c00880231cae031407880ae80470104003801102f248e41148485013e011c0bf8023011900460088b030082001c11482ff02a60044531802d00220104003822900ee0bfc0a980ab2302017c4ab895301d207cc17982bf10b6045c07b918d013a1c4c0db87070eaa3e0434482af024a12040f2809b0706085c2c68b3c81570104003822905fe054c0088a85000e08a4020805f05e60afc0168011022e4e2409a87151e6202ac0748141024e2ec47188ba8815700444b94077805a01040088007045202ac08a807712c62e4c53a89571f162e5a03bc0070452010405581150022)) (q (ReplayFast.packedGroup 6 0x313401680bd197100b634b8029189a00cc645802d03fe0324684402d822e34d40148c4d01ce34140198c8b005a33f401e8d3700820dac47187cd0e4251e40ce921b275501060148c4d0066322c02f8901019634c201ec1491a023ab469981bd0b9e399a01ace6516dd00ce003805f02ba00cc10482228067017c0ae8029032a01ec4e38e971c1a0814104836b26c633f40768ca9083634a2014c19500f6001c014803d006606ec74b8108806700cc0038c308067065401e8b6f04b2045c01480e700f600d46c48d5d1bae1574732810d002a1a94019819d202d00d608b803d032a00d46b3825319e900d60038041045e00f466d8029040a039c6a3819504b22dbc08b80390d2e1aa43528b71012a02a41b5838b1aca00d427480770f921f341d38e6b010a0c2c65d832b2139010601e819504b200a410280e704a6337c66e81b30aba0434352803389d6065401e8b6f04b2045c014820500721a5c3548b71012a02a41b5838b0b0200cc0dc403d841200a6003802901ce065403d8c271852324464f804103fe00f497b8c95195e045c65881e30136323c0e492d70cfa041a04dc4df0aba070428381e90e620fc492d86dd0f460d7408e857d013a11fc05d40418052327c0ca807b191a094c1238c85192e03745b9402d81ce00b2014c0070052065402081bb0211010607a804100520792020c007005206540dd80408103001c0e18b1a8063001c118402d822e0852014c007037605640ff807b25ee00f408b80811cf6060c26e80291a1234d46998d290aba1774018837706fd00a6040809b03fe001c03d80290059056607381588103039c04081599a0a03d600381ba810307fc040805f000e075a040c1ff00f64bdc08b8081041603d42ee8117000e017c0ae8d3481eb173408b805f1c0e0adc2ef83a71bfe02fc66683bd082640d41a481dc8103066c08b808103fe026c016819d00f64bdc0ca805f01ea381c05f8507199e07a40f39231096e382c0db836b02b2178c1de840d065614bc3df8729031107a639b86d9031106de2838427004a0a4c373809c82b3045c03d92f703fe017c1b5920b0c12066470140f5833607fc04d802d0392067403d92f701ea0adc39b873b0db21b740c484b502b2481a0cdc117010207fc04d802d039201ec97b8d831b0a177426f855d01ea45740acc55d06d60dd436d920b065637fc6c081ab1b5103d603d92f7032a06740e486d71b4237dc6bf84df056e1cdc1d387c30e7a02741498226805b039c03d8d991b12045c10a8dd725ee37542ee80f51cf600b207acdd709be17742ae819d039235e428381ab07e20cac1b586db2545039e003807b00be056407a8ac5041e039c4e940f5800e07a40ac819500f6017c74782bb03521be40cd84e5122604340f4811703f6065407a8f0508f20f440a381b68337001c0cd41ad8c02082c0154159821a001c03d805f02b207d44e39431091a087c16a81ad0205087e086848d043d07d602f800702b207d4111ccd30329083e0fa807b2852083a10fc49d0205082e1058e091c0e174c6d7420f832a01ec43f823b04b1082ea198db30b9e17746da41f9894205de02180b2805300a40f48106805337340838177094200a456541779b9a0094059804316ea05dc14a897c83e7132c2618131153d077e7f6941d05c9034602f8fcb227e034201dc16f0076077a0f4c07b087604320f2c1951d52334a0f1ccb10bba32ba0eecdf90bba37da0e5c46727fd046e316863d023507160f585cb22fd06e682187cc836f00940dc8a2481cf0aec014906f01cd06be58f802913a902567088095042906a60e28a0d0532246205ac1cb0169022e1ec808a830f08d4a1b8afe812b0254370417795b200944e641538d5a061c357414ba34e168401b40d18912017c42d80270c4e0312060c2bf0d8223fa049c2110ace086a045c481014238946ac80e50f0e024a031c4090181010e00380431a8608c407580630116434c47281b70269018e6a180eb008608c4045865301a20554242806281a3397c88d881c8117194c3488693035219ea031cd430ca612747ca90d3028604fc9ee4043890a034402f804303ca034402f80430426086c04590d30d2607aa021c6530cf63ee427f8e4f095e034400380eb1a86017c24e8153035e14dc2a4817702d2018c10b80431c2207742078387029611d20eed1e70151018e1b083b700c506be0d783bb1f7106be7dc80eb09fe18ac02f800701a2393c0d7811b02a614340ee8154835f054c0d7814b827e055209ec05f03c5034609e865323ee3ee40758d4323ce158c31380d0827b052c727865323ee001c075849d0cf604f40f4816922ee050c0aa41e98ca619ec6a190d31dc621a20a5cd4308ca052c86941e58546466a0f1c48925a1077624e8143233645dc27a817680e70a9403940f981f230b20edc34b13d1058e26484d102c5016e242805a835f1a4c0d74139898204e20c2c0eb030906ae0d588ea834b1884015416382c604c4358419780d62512091c123105606941cb40c1818200940cb41a584e626020b8c1a502e10306216869c80af015c6498cbd01823652083c1070ded07462d083a0838b009414982911249041e1228289020d06ee02f815c83631a2c78041098212345a0d7c49d1c86434a0d6d2451855066e03d82bb13a9064e24f8192822f043410581950d4e) (ReplayFast.packedGroup 6 0xfc02b811104561234028834901f201c41a081cd00d2001c0a6813723ba11bc01583c9029d001e24680f901d63a3c091841b01222b9c0f585cb0206047c070868f000e05540b7808d1a4502463168091204e0f240c3814f833601da091c48d039610844e3810280a3027c02b803f0636530402884c1042901a6034809fa9b6048c31f923906820d242ce848d0b2e162c02b8d5101d6061400e809f029e110c07f808d02aa34bc69586671a2502360aa84b10119027e31f809e8247536c1a4848d0b16015c07581230c66046c0ac81e700f505660c9820c8247470443f80cc80af354401f81670a021b6c905848d068205642c5859700ae048c07c818503ce053c22180ff041b055c0aa8e5e830b18cc0c240f9893211a4235846d0936499c07c41238b2e395c0468dd280e711742104057841a080c0b3923902f201cc977812300ad05660ac81d30333068c0204159a416354472b8609011a0574698408d833202341fb815883370f941f7820f004a066a0f4c1e913c503061ff8002800f030400342278c66165c020421f845605e40de420f87de0f9450f406580ca00aa0ecc9db004a01f20d2c1a5004a07620dfc3530005058e0b18025145506ee0988f9a8357137c0d5416f841e06ec0b74023837e008a091c16d043e053c091421b86aa000a0dcc1c325ea06e210ac1eb0299065e190800282b3288c012819680a724740128158800f001c02941a9800e06a2060c007018107a6003824a83b7001c0ed4123800e048a0b2c00702c90236003808c83cf001c13841d9800e096a0e2c00711fd06ee00384cc82b7001c0ad4155800e05520cec0071065066e0038bd0832f001c5ea4173800e2e720b1c00717b905660038978828b001c48c40fd800e236a07dc00705a9032e0038b1a814f001c4a2409d800e295204dc007164d01f60038b1c80eb12240b181ea806b00d4066405b88c611bc0c140558cbe03fc808401d81fa089a00bc0151eba119475d4015800e01f44ea81bb000e01f400181970076015472b8e5b06d6005c0038485008602740198063033a07340e9805b1d8e09d40ac865900ea09c4654827b002a029c20d819a802f015401d8485003a01f4021803300b63b1c32c865d213a01d443980bb002e016406d8173019602142ee828c80ab01f401d801d01f6001c02a8231013625e4037894e8137000c03580331d9207640e681d328ba41cc12280db01960564027817080ab001c2428003128a01ac0198ec9298209bc0f3401d8076121472b8ef900aa17ec9ca8063013600740a280ba837703ec10a807d80fa07140a8c29f00f503ee0f4869701f6054400181bb0a4a00aa0ddc66301b61a2c0dd935083d307f409e84f702a203ac72b81e90146086c00f40fb81f606ba0a8c0eb02a1089e0038b2284470fd497e421f89f6168a0e2c0fd008600ea07dc02513c2009407d417f82fe002c0e240fb81f6548c4e94219a69e0332001c0030431009e31a8026843704d42074219800e2c620aec00702b90176003805c835f001c0d740c981ba0184064803282eb03ac32981750ced085e0038b06842b001c5924213800e1392108c00713a905ae0b3816b0001083e00382d082af055c01e41f3810a036c2e78078805300a40f9420b80520b72049c0290125061e014818682a700a40a9414b8052052a0d0c0290341058e0148162841300a4567420580523e4a0c5c02903150076014801c816300a405840278052009a057c029015d00660148018818b00a4062409f8052027a088c029022107fe014824c825b00a409641fb8052389a051c029014507d60148f1e83df00a40f741e9805230f20f3c02919c9079601492d083c700a410b41dd8052316a0a8c02902a1075e014942c838700a410d41c180522b220dec029233506ee014913e837300a410841b78052357a0d9c0290d5d066e0148de2832b00a46f0418980521aca0c1c0290d6105660148d60829b00a410c4149805233ea09cc029042504a60148dba824f00a461c411d8052379a08bc0291b9104360148d9a821300a467f41078052341a07ac0291b8d03b60148d0e81cf00a464c40dd8052328a06dc0291bd1032e0148d7c817700a466440ad805204c40938f92814f3d1413c4053839e490a000c0290b4200ec10c8001194d00ee01480070d85000601485a10d5a00a42d082190002029c469402180520a72000c00123ce00a40008ee90b4204f425080dd0b92008405981a51bd9008601485a1000e3ba410982310c7e3e42000c029014600a406e80150b4208640528007015a000405b815d00a5000601480070b42086405280dd01b602b41098021093e04e4094802901ba008411886ad02ba05341698001039a076401d8661023500060148000815b00a4003815b05aa340a03cc0291bd9018e0148d9c80ab4ac4003807900523ba48dd8ca300c602b41cf805518e6032405d40ad805208ac10b406380523ba48dd8ca300c6090463940638052032c0318de480f300a403c8043000e3324056809d0052026c05dc22b1b39027601481231b99026e0148ee9018602fc0638c731946379420494c080f300a49588007017201e466440958bea52a2042c0291bd501ee0148dcc80ef00a46f2405f80523472020c0290d5900f60148d20806700a4639402d86563cfa014c007037604340198c8b0052))) (q (q (ReplayFast.packedGroup 6 0x3ac01b848f005206c43698018806f03ac27f8024806300b4041801d0056006c04781d10446038a016c01b005a00c404781d5022200041b1836503d500c6016803702fa020c015801b01d601bc1fa80d10062048a037c02b008e006c08640378b4200ac023801b038600dc1fa810c808f00540234037814a123c2d081d709e200b407580d1004900c624785a102360584841402d8106168401881f5262600b405281ea805b006c2d081d11cf6070a00dc01500de076c010802d0036123c2d08209020211ac5b7841b006e029408140838c660082037c02d03ee052c00a802d03ee07b40ed806f01c63ce400e80831dd200ac29280c9002a3ce40ed92f70352045a041c01502ba06a4076406f88360082026c0150421011e1128210805b1684020801500021684247809725ae18cc02681db003a06a4023841f0722078c1cd81d50059011e00a85a1091e025c7d280f301b2076c31981a9138e315400e804d00024b5c037841b010600ac2928047006e078c1ed81d5016e330c63580bd1939011e00a81db0352013400080eb0402011a041cee90075011e00e800109fe186c015852501061264799804701b5020e00a815d020e0cfc112814480df3154a6c404d802a000424785a102a6038c09b9219262213fc31680ad023e034402681db040207240428063035237546c481251af1013604f80d1037d009609881008037123c2d0801b016204da00dc209091e1684058841f002a04040ed80211cca037c00d942908d6184c07584fd015a011c3198661003a06a4a428517004a00b6470802a804b16840d6848f0736040c000401582ce0054250802502ee0072012c167004a00b40f4804d0106209c037404d805a07a4343848302ce0094774802b090e0dac292844b009a13749ca936f033e0c5c27f80850c3606540db85750a8e0bf40af830f0c96191c89d404d802a00b43318167004a3ba42438499009a353c8bb84cb21f61174069404d805a059c0128ee9005614940f480150cc60334311811d050a1ccc0948249105d00b601280a301c9009601280cb002a03340168167090a0054250804d236e02a495280b2809b028401280a702ce03ac0168181003a0a64073402d810200b4072804d02ce00940ec808b0139013600a8ac50099039600a80cd02c6059a04bd1d5236e0532016c09702ce4d4c01581e9090a005401280cb0af202140fc90f7272a3a940169282812f059c9a9802b03d2121400a80eb0932128401280c1032e032c0668579022a021496e939511f211c4078408f83e20804000408d844207a200ac01502aa3be40b34087a6a600aa041c0e3250501be071926a802b0054026c025042d0056a468014802f005c0154015812e120c0128167002a4d4c774801703b2032c04d8681009a186c08c90390ffe049c7e2404d804a059c77480cb26a607640b3928306123a940728f371e2d00560b38485012e1a5c075801d01fe1264037865f002a0b3c728804d1d4a4a0c7a2804901de3e0c0c7851d025605fc57381790652023c04380e311f20532026c0ff02ce197c72882cf002a00ac2428025014e03ac30d8641207220143d988f700ba1cd4041906f065205a411b804d21462b9c090808c80df00ac04b8483003a0094053844f02ce026c32486811cae041430d806f0a8e032c2928022820b059c72b86810056009475280e5023201bc08280230195025e0f480972666059a04bc1e9023200940b3901301361a24053801d02de025c015816b020b19240b38025021e1494089810503b21c248f38f7d0195025e01280a702ce098c2cb8097005e1a3c10f8892820b1dec798810482df07a49488166812f059c1318597012e1a3c10f805c82d7008c06080cb04ee07620b3c025035e055a0b1c4a1022904d61f98162824b157409240fd852209d2078c135078d01368db80f11d8e475407e804c82b33ba4015415381c647fa0a7c1df05ca10a49f94147845600aa0a0c073032e086a09bc0e3083d04962ee81aa824716840dd40ab81560712056c16b0159047e247820a822316840a341018b420812001c34f000503f618a800281f30d1c00140e98692000a071c3110005038619e800281a314e400140b58a7a000a04fc323000502660b9802513f902560ce80251041024607480fc811b48cc822401f803e079202ac0710119005602a8014811b172403c40738a92000a034c0ff0cbe540c75d846508e64f72028c0eb01a100be2048002804710140014019826204940c4400780461b6c00381a30a02059c00c4023800e140436d8167004639ec00cc5390031008e0bc86db00ba001c37a8069091a059c0a9802f03f649dc05a818d005643d40808da91ba6069c6c0400780d214042468167000e014400c808d008206cc2cb846b00e605e4015801d00ba149c6ea80231b5d01ce73d81e100e61472046c50102ce0064246805100d2001c0d1863f03c2064428c81e7035a165c971802a80cb180c03240518c660142034c2030332080c36d804b0a021234003806908360102034c22b03aa071c0bc81ed0402080c0b3806880e30694015406983ba060c0f2805b003211ac03893590966038c03440719d320c8c220851f012a172404c8ef10282057425988411b6d01a60f780cc80af127432e844280a3062c33c4007800e017402b8d51204201640d04007813e) (ReplayFast.packedGroup 5 0x34d2004c001007600bc01580f9000a07ca003c02f005603040aa81f309321724034801a800b000401d80c1005e008c070800510d200242e480570a2a3b547ab814302a90016002820709f2000401d802f0182008c24c80e907a200f425681550ae600ac02380eb03b2001c03880030bca31f465987db017a5062003c01f02f604fc73b4005800200ec0178023000e001400584f9093206e402280a90112121447c400b80760004017802b008e030400581fd00e251da005c001007600142c584890182008c24c80070d46024c02280a901124df2004c4f911510006000803a800b001c0ff80548003001c00081ff00aa0024003800103fe13e4002800d00923a949d280348003003c015800907a20c2410e80010ae613e42d0800500923ce4752801d0c36013a000c00b001204f410e800f00560f44184801100020fec21a8071003a179c29287dd0f5a186c010401180120704002400b800e01140a6800b0012122424c81dd0205003e00484891dd2165c0e080050016003c03a80968013001c00a802b1dd24d4c02c80550b260014004800b008a00fc0084059802a00ac115805d00da224c0194011816e004202ac1c3027201148ed404f8a4a205c0da4015802a013201bc5790101005602a801500b612b46a8930109fa04b401b4015800e0f440f48055061201846a8803f000a13e4042857900a6536400a804f00b2052402f81710211018698c801880ab0fec2e68019025e007402180548097009405c80ba802b0a44035813a800f140402580151cf600ec00380051dd200ac026822500c2074c02dc03300d60062003c05b07a200ec00a800703d203341848023005e030401580650086007403780cb00fa4abc2bc80d680cb00ac0f4806500df089403780850af203f4029406f84060182032c09b0196155403e405b9cae00ea01bc67d0039001e0008006802b00ec0bc80cf002900c6065829b00a500560bc805d002a01ea016c02f0055005600a825c805300540b24025802a01fa00dc01513a5006600a8912800700544f240018b42006c000805b0221000600d8001000616840478c508007006c24785a101d6000c0148f0100321a3c09980d50a02023c0de4003803603ac001811106c6046a001c00300023ba411380cd00361684047801d004a019401885b7005a00dc0d7829301e900de0ad8d30806303ac08d402581d613c4012402d87be04d2001c00101d6000c05a80248007006c001808f01c60742001c00100361652000c01b0b4200b40188065000600dc00080a31d79000e2d0801b005a00c403285170056020c00e80472922038c00140378b42006c016803100ca)) (q (ReplayFast.packedGroup 4 0x1d8477f8f310d7610dc2148bb30031001600b82c30d1200ec00580070032002c172875d1dfe1aec21b87611e62135c004803b029e3d540398fcb013203040024007800e0a44066822103d2000400a4007812a001c00081e9004e0144014401780160ec400e400d801a00c2000c8070001004e0068b3e801f4474000400b844a0002004c5ab0001001e0068052800b019c0358140800700041f7801480030134004800701d6000c109800103d2060400782190039000600680090426001c01e800b1cae020423f80012506186c0e79373043a0012005c0090426021c0039251004a02e407d8cca800b003405780050186031c01980770072467c016801329b1002600d800d002e007400481e9001611ec04093b90f4e3bb4a374017801a002c04083ed283d002e0018007803e001c562801a800f007c00580070035002e010800d0102007c9dc87b10ece051c2c8800b003a005c026805d01563f62010c213002f007c00b801a803f055c043804a802b003404040118086000a006c03b090e12bc01d802302b2003400e804d025e0062006c03b02b20fec021921d001a01e2007ced3005500362e68070801705d40154009844e00aa003c10b0055001603180dd017e02ba000c001007600bc01580c1004603e400280070012172476a81e9006e) (q (ReplayFast.packedGroup 2 0x601d800300021484075800501ee010433a868f0b3a05b2002c003007603ac0008521091218c431393f10189000e0a8801c8003000c01d800b000a000400e8019053e09d2000c0430122004c000818103d1001601d800b002e001402e8007051e003406680010119001e002805d05861a2400582e50eba) (ReplayFast.packedGroup 0 0x4d0032000401d801100050006005800103d2005400782c31f1d)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30415 : (runProg 6 (evenMask 217) (s30415,get4 s30415 0) p30415).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1.H1 := by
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
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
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
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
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
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z994 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1078 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1491 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1492 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1563 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1568 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1588 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1653 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1654 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1659 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1665 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1676 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1678 := (m.sepC 32 (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1697 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1861 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1899 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1913 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1953 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1968 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1984 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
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
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2029 := (m.upC 38 1 [39, 34, 6] (by decide))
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
  have Z2053 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2055 := (m.upC 39 0 [38, 35, 55] (by decide))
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
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2077 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2078 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2083 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2086 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2089 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2092 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2113 := (m.upC 40 0 [42, 44, 32] (by decide))
  have Z2114 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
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
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2217 := (m.upC 42 0 [40, 58] (by decide))
  have Z2218 := (m.upC 42 0 [40, 10] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
  have Z2224 := (m.upC 42 0 [58, 10] (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2236 := (m.upC 42 1 [46, 58] (by decide))
  have Z2238 := (m.upC 42 1 [34, 58] (by decide))
  have Z2239 := (m.upC 42 1 [34, 10] (by decide))
  have Z2240 := (m.upC 42 1 [58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2327 := (m.upC 44 1 [60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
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
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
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
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2600 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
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
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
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
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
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
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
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
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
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
  have Z3906 := (m.poolC true [14] [16, 32] 0 1 (by decide))
  have Z3942 := (m.poolC true [37] [16, 32] 0 1 (by decide))
  have Z4049 := (m.poolC true [11, 13] [16] 0 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4133 := (m.poolC true [13, 22] [16] 0 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4197 := (m.poolC true [14, 22] [16] 0 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4299 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4369 := (m.poolC true [22, 25] [16] 0 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4373 := (m.poolC true [22, 26] [16] 0 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4375 := (m.poolC true [22, 26] [32] 0 0 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4417 := (m.poolC true [22, 62] [16] 0 0 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4589 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5953 := (m.poolC false [3, 5] [40] 0 0 (by decide))
  have Z5993 := (m.poolC false [3, 29] [40] 0 0 (by decide))
  have Z6097 := (m.poolC false [5, 63] [40] 0 0 (by decide))
  have Z6099 := (m.poolC false [5, 63] [46] 0 0 (by decide))
  have Z6264 := (m.poolC false [15, 30] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [15, 39] [46] 0 1 (by decide))
  have Z6289 := (m.poolC false [15, 63] [40] 0 0 (by decide))
  have Z6292 := (m.poolC false [15, 63] [46] 0 1 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6565 := (m.poolC false [27, 63] [40] 0 0 (by decide))
  have Z6581 := (m.poolC false [29, 51] [40] 0 0 (by decide))
  have Z6597 := (m.poolC false [29, 63] [40] 0 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6669 := (m.poolC false [39, 63] [40] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 39, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [30, 57, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h8 h16 h23 h27 h29 h30 h64 h72 h76 h78 h86 h87 h92 h93 h106 h108 h128
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u29 := posOk (f:=f) (i:=29) ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mpr h29)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u22 := (R u86 Z1095 86)
  have u42 := (R u106 Z2155 106)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u105 := (R u109 (R u107 (R u106 Z2129 106) 107) 109)
  have good : Claims4 f s30415 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3874,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u86 Z1133 86),(R (R Z5135 u27 27) u78 78),(R u86 Z1133 86),(R u86 Z1133 86)⟩,⟨Z2081,Z5814,Z2081,Z2081⟩,⟨(R Z2888 u128 128),Z7837,(R Z2888 u128 128),(R Z2888 u128 128)⟩⟩,⟨⟨(R u1 Z200 1),Z4248,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1404,(R Z5254 u27 27),Z1404,Z1404⟩,⟨(R u45 Z2338 45),(R Z6892 u30 30),(R u45 Z2338 45),(R u45 Z2338 45)⟩,(R u45 Z3108 45)⟩,⟨⟨(R u107 Z558 107),Z4704,(R u107 Z558 107),(R u107 Z558 107)⟩,⟨(R u49 (R u1 Z1697 1) 49),(R (R Z5518 u23 23) u87 87),(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,⟨(R u113 Z2558 113),(R (R (R Z7319 u16 16) u64 64) u128 128),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3437⟩,⟨⟨(R u86 Z927 86),(R Z5018 u76 76),(R u86 Z927 86),(R u86 Z927 86)⟩,⟨Z1968,Z5623,Z1968,Z1968⟩,⟨(R Z2759 u22 22),(R (R Z7556 u64 64) u128 128),(R Z2759 u22 22),(R Z2759 u22 22)⟩,Z3660⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4050 u76 76) u78 78),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1219,(R Z5167 u78 78),Z1219,Z1219⟩,⟨(R (R u106 (R Z2204 u105 105) 106) u108 108),Z5872,(R (R u106 (R Z2204 u105 105) 106) u108 108),(R (R u106 (R Z2204 u105 105) 106) u108 108)⟩,Z2957⟩,⟨⟨(R u8 Z262 8),(R (R Z4388 u23 23) u87 87),(R u8 Z262 8),(R u8 Z262 8)⟩,⟨Z1433,Z5307,Z1433,Z1433⟩,⟨Z2435,(R Z7003 u30 30),Z2435,Z2435⟩,(R (R Z3184 u30 30) u64 64)⟩,⟨⟨(R u109 Z659 109),(R (R Z4916 u76 76) u78 78),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨(R u107 Z1815 107),(R (R Z5547 u23 23) u87 87),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨Z2628,(R (R (R (R Z7369 u16 16) u30 30) u64 64) u128 128),Z2628,Z2628⟩,Z3491⟩,⟨⟨Z991,(R Z5052 u76 76),Z991,Z991⟩,⟨Z1992,(R Z5669 u27 27),Z1992,Z1992⟩,⟨(R u86 Z2780 86),(R (R Z7672 u64 64) u128 128),(R u86 Z2780 86),(R u86 Z2780 86)⟩,Z3741⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4112 u76 76),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z1305 u93 93),(R Z5189 u78 78),(R Z1305 u93 93),(R Z1305 u93 93)⟩,⟨(R u107 Z2240 107),(R Z6722 u30 30),(R u107 Z2240 107),(R u107 Z2240 107)⟩,(R u106 Z2992 106)⟩,⟨⟨(R u8 Z357 8),(R Z4476 u27 27),(R u8 Z357 8),(R u8 Z357 8)⟩,⟨(R u29 Z1575 29),Z5342,(R u29 Z1575 29),(R u29 Z1575 29)⟩,⟨(R u113 Z2507 113),(R Z7131 u92 92),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3237⟩,⟨⟨Z755,(R (R (R Z4966 u23 23) u76 76) u87 87),Z755,Z755⟩,⟨Z1867,(R (R Z5567 u23 23) u87 87),Z1867,Z1867⟩,⟨Z2669,Z7406,Z2669,Z2669⟩,Z3547⟩,⟨⟨Z1007,(R Z5072 u78 78),Z1007,Z1007⟩,⟨Z2035,(R Z5707 u27 27),Z2035,Z2035⟩,⟨Z2830,(R (R Z7722 u64 64) u128 128),Z2830,Z2830⟩,Z3794⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4176 u78 78),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1339,(R (R Z5232 u23 23) u87 87),Z1339,Z1339⟩,⟨(R u45 Z2312 45),(R (R Z6828 u64 64) u128 128),(R u45 Z2312 45),(R u45 Z2312 45)⟩,(R u107 Z3045 107)⟩,⟨⟨(R u65 Z449 65),Z4604,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R (R (R Z1648 u16 16) u30 30) u64 64),Z5389,(R (R (R Z1648 u16 16) u30 30) u64 64),(R (R (R Z1648 u16 16) u30 30) u64 64)⟩,⟨(R u49 Z2524 49),(R Z7238 u92 92),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3337⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z4988 u76 76),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u109 Z1918 109),(R Z5589 u27 27),(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R u113 Z2708 113),(R (R (R Z7460 u30 30) u64 64) u128 128),(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3616⟩,⟨⟨(R Z1040 u92 92),(R (R (R Z5112 u23 23) u78 78) u87 87),(R Z1040 u92 92),(R Z1040 u92 92)⟩,⟨Z2057,Z5771,Z2057,Z2057⟩,⟨Z2859,(R Z7777 u30 30),Z2859,Z2859⟩,Z3830⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3878,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u86 Z1138 86),(R Z5150 u78 78),(R u86 Z1138 86),(R u86 Z1138 86)⟩,⟨Z2092,Z5819,Z2092,Z2092⟩,⟨(R Z2892 u128 128),(R (R Z7847 u64 64) u128 128),(R Z2892 u128 128),(R Z2892 u128 128)⟩⟩,⟨⟨(R u65 Z225 65),(R Z4268 u27 27),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R Z1410 u92 92),Z5274,(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨(R u109 Z2358 109),(R Z6926 u16 16),(R u109 Z2358 109),(R u109 Z2358 109)⟩,(R u45 (R u29 Z3121 29) 45)⟩,⟨⟨(R Z586 u16 16),Z4716,(R Z586 u16 16),(R Z586 u16 16)⟩,⟨Z1731,(R (R (R Z5523 u23 23) u27 27) u87 87),Z1731,Z1731⟩,⟨(R u49 Z2588 49),(R (R (R Z7342 u16 16) u64 64) u128 128),(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3454⟩,⟨⟨(R (R Z958 u23 23) u27 27),(R Z5025 u76 76),(R (R Z958 u23 23) u27 27),(R (R Z958 u23 23) u27 27)⟩,⟨Z1975,Z5635,Z1975,Z1975⟩,⟨Z2768,(R (R (R Z7596 u64 64) u92 92) u128 128),Z2768,Z2768⟩,Z3672⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4060 u76 76),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u86 Z1238 86),(R Z5171 u78 78),(R u86 Z1238 86),(R u86 Z1238 86)⟩,⟨(R u43 Z2213 43),(R (R Z6099 u64 64) u128 128),(R u43 Z2213 43),(R u43 Z2213 43)⟩,(R u106 Z2975 106)⟩,⟨⟨(R (R Z295 u72 72) u78 78),(R (R Z4408 u23 23) u87 87),(R (R Z295 u72 72) u78 78),(R (R Z295 u72 72) u78 78)⟩,⟨(R Z1438 u27 27),(R (R Z5327 u23 23) u87 87),(R Z1438 u27 27),(R Z1438 u27 27)⟩,⟨(R (R Z2459 u16 16) u64 64),Z7023,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,Z3203⟩,⟨⟨(R (R Z694 u16 16) u30 30),(R (R Z4920 u76 76) u78 78),(R (R Z694 u16 16) u30 30),(R (R Z694 u16 16) u30 30)⟩,⟨Z1833,(R (R Z5551 u23 23) u87 87),Z1833,Z1833⟩,⟨Z2648,(R (R (R Z7382 u16 16) u64 64) u128 128),Z2648,Z2648⟩,Z3498⟩,⟨⟨Z995,(R Z5057 u78 78),Z995,Z995⟩,⟨Z1996,(R Z5678 u27 27),Z1996,Z1996⟩,⟨Z2792,(R (R Z7677 u64 64) u128 128),Z2792,Z2792⟩,Z3760⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4128 u78 78),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1310,(R (R Z5194 u23 23) u87 87),Z1310,Z1310⟩,⟨(R u43 Z2249 43),(R (R Z6747 u64 64) u128 128),(R u43 Z2249 43),(R u43 Z2249 43)⟩,(R u43 Z3005 43)⟩,⟨⟨(R u8 Z365 8),(R Z4494 u27 27),(R u8 Z365 8),(R u8 Z365 8)⟩,⟨Z1604,Z5348,Z1604,Z1604⟩,⟨(R u113 Z2511 113),(R (R (R Z7144 u30 30) u64 64) u128 128),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3255⟩,⟨⟨Z767,(R (R (R Z4971 u23 23) u76 76) u87 87),Z767,Z767⟩,⟨Z1876,(R (R Z5571 u23 23) u87 87),Z1876,Z1876⟩,⟨Z2674,(R Z7424 u92 92),Z2674,Z2674⟩,Z3564⟩,⟨⟨Z1018,(R Z5079 u78 78),Z1018,Z1018⟩,⟨Z2044,Z5757,Z2044,Z2044⟩,⟨(R Z2837 u87 87),(R (R Z7736 u30 30) u92 92),(R Z2837 u87 87),(R Z2837 u87 87)⟩,Z3810⟩⟩,⟨⟨⟨(R u8 Z158 8),(R Z4188 u78 78),(R u8 Z158 8),(R u8 Z158 8)⟩,⟨Z1350,Z5238,Z1350,Z1350⟩,⟨(R u109 Z2319 109),(R Z6841 u92 92),(R u109 Z2319 109),(R u109 Z2319 109)⟩,(R Z3073 u64 64)⟩,⟨⟨Z471,Z4616,Z471,Z471⟩,⟨Z1653,Z5396,Z1653,Z1653⟩,⟨(R u49 Z2528 49),(R Z7255 u92 92),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3375⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z4993 u27 27) u76 76),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1939,(R Z5595 u27 27),Z1939,Z1939⟩,⟨(R u113 Z2718 113),(R (R Z7488 u64 64) u128 128),(R u113 Z2718 113),(R u113 Z2718 113)⟩,Z3620⟩,⟨⟨(R u86 Z1078 86),(R Z5117 u78 78),(R u86 Z1078 86),(R u86 Z1078 86)⟩,⟨(R u8 Z2062 8),Z5783,(R u8 Z2062 8),(R u8 Z2062 8)⟩,⟨(R Z2866 u64 64),(R (R (R Z7790 u30 30) u64 64) u128 128),(R Z2866 u64 64),(R Z2866 u64 64)⟩,Z3847⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3882,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u86 Z1142 86),(R Z5156 u78 78),(R u86 Z1142 86),(R u86 Z1142 86)⟩,⟨(R Z2099 u72 72),Z5837,(R Z2099 u72 72),(R Z2099 u72 72)⟩,(R u113 Z2924 113)⟩,⟨⟨(R u65 Z232 65),(R (R Z4370 u23 23) u87 87),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1425,Z5283,Z1425,Z1425⟩,⟨(R u45 (R u43 Z2383 43) 45),(R (R Z6970 u64 64) u128 128),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,(R u109 Z3143 109)⟩,⟨⟨(R Z590 u16 16),(R (R Z4905 u76 76) u78 78),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R u106 Z1768 106),(R (R (R Z5528 u23 23) u27 27) u87 87),(R u106 Z1768 106),(R u106 Z1768 106)⟩,⟨(R u113 Z2604 113),(R (R Z7354 u16 16) u92 92),(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3460⟩,⟨⟨Z971,(R Z5033 u76 76),Z971,Z971⟩,⟨Z1982,Z5649,Z1982,Z1982⟩,⟨Z2772,(R Z7633 u92 92),Z2772,Z2772⟩,Z3680⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4076 u27 27) u76 76),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R (R Z1252 u72 72) u87 87),(R Z5176 u78 78),(R (R Z1252 u72 72) u87 87),(R (R Z1252 u72 72) u87 87)⟩,⟨(R u43 Z2218 43),(R (R (R Z6292 u16 16) u64 64) u128 128),(R u43 Z2218 43),(R u43 Z2218 43)⟩,Z2983⟩,⟨⟨Z341,(R (R Z4416 u23 23) u87 87),Z341,Z341⟩,⟨(R (R u29 Z1491 29) u30 30),(R (R Z5332 u23 23) u87 87),(R (R u29 Z1491 29) u30 30),(R (R u29 Z1491 29) u30 30)⟩,⟨(R Z2483 u108 108),(R (R Z7033 u64 64) u128 128),(R Z2483 u108 108),(R Z2483 u108 108)⟩,(R Z3208 u128 128)⟩,⟨⟨Z724,(R Z4934 u76 76),Z724,Z724⟩,⟨Z1853,(R (R Z5557 u23 23) u87 87),Z1853,Z1853⟩,⟨Z2659,(R (R (R Z7387 u16 16) u64 64) u128 128),Z2659,Z2659⟩,Z3506⟩,⟨⟨Z999,(R Z5063 u78 78),Z999,Z999⟩,⟨Z2020,(R Z5685 u27 27),Z2020,Z2020⟩,⟨Z2808,Z7682,Z2808,Z2808⟩,Z3764⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R (R Z4136 u23 23) u78 78) u87 87),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1317,(R (R Z5222 u23 23) u87 87),Z1317,Z1317⟩,⟨(R u45 Z2299 45),Z6781,(R u45 Z2299 45),(R u45 Z2299 45)⟩,(R u107 Z3028 107)⟩,⟨⟨(R (R u8 Z377 8) u16 16),(R Z4510 u27 27),(R (R u8 Z377 8) u16 16),(R (R u8 Z377 8) u16 16)⟩,⟨(R (R Z1619 u87 87) u93 93),(R Z5358 u27 27),(R (R Z1619 u87 87) u93 93),(R (R Z1619 u87 87) u93 93)⟩,⟨(R u113 Z2515 113),(R (R Z7179 u16 16) u30 30),(R u113 Z2515 113),(R u113 Z2515 113)⟩,(R Z3262 u128 128)⟩,⟨⟨Z776,(R (R (R Z4976 u23 23) u76 76) u87 87),Z776,Z776⟩,⟨(R Z1885 u108 108),(R (R Z5580 u23 23) u87 87),(R Z1885 u108 108),(R Z1885 u108 108)⟩,⟨Z2678,(R Z7435 u30 30),Z2678,Z2678⟩,Z3585⟩,⟨⟨Z1025,(R (R (R Z5102 u23 23) u78 78) u87 87),Z1025,Z1025⟩,⟨Z2049,Z5761,Z2049,Z2049⟩,⟨Z2843,(R (R (R Z7753 u64 64) u92 92) u128 128),Z2843,Z2843⟩,Z3817⟩⟩,⟨⟨⟨Z177,(R (R Z4200 u23 23) u87 87),Z177,Z177⟩,⟨(R Z1354 u92 92),Z5243,(R Z1354 u92 92),(R Z1354 u92 92)⟩,⟨(R u109 Z2326 109),(R Z6850 u30 30),(R u109 Z2326 109),(R u109 Z2326 109)⟩,(R Z3077 u64 64)⟩,⟨⟨(R u106 Z505 106),Z4640,(R u106 Z505 106),(R u106 Z505 106)⟩,⟨(R Z1672 u92 92),Z5417,(R Z1672 u92 92),(R Z1672 u92 92)⟩,⟨(R u113 Z2550 113),(R (R Z7271 u64 64) u128 128),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3395⟩,⟨⟨(R Z905 u22 22),(R (R Z4999 u27 27) u76 76),(R Z905 u22 22),(R Z905 u22 22)⟩,⟨Z1955,Z5609,Z1955,Z1955⟩,⟨(R u113 Z2726 113),(R (R Z7511 u64 64) u128 128),(R u113 Z2726 113),(R u113 Z2726 113)⟩,Z3637⟩,⟨⟨(R u86 Z1124 86),(R Z5123 u78 78),(R u86 Z1124 86),(R u86 Z1124 86)⟩,⟨Z2066,Z5787,Z2066,Z2066⟩,⟨Z2872,(R (R Z7807 u64 64) u128 128),Z2872,Z2872⟩,Z3860⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3886,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u86 Z1146 86),(R Z5162 u78 78),(R u86 Z1146 86),(R u86 Z1146 86)⟩,⟨(R u45 (R u43 Z2114 43) 45),Z5850,(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩,(R Z2942 u105 105)⟩,⟨⟨Z244,(R (R (R Z4375 u23 23) u27 27) u87 87),Z244,Z244⟩,⟨Z1429,Z5294,Z1429,Z1429⟩,⟨(R u109 (R u107 Z2409 107) 109),(R (R Z6992 u30 30) u92 92),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,(R Z3179 u64 64)⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R (R Z4911 u76 76) u78 78),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u106 Z1775 106),(R (R Z5542 u23 23) u87 87),(R u106 Z1775 106),(R u106 Z1775 106)⟩,⟨(R u113 Z2614 113),(R (R Z7362 u16 16) u30 30),(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3465⟩,⟨⟨Z986,(R Z5048 u76 76),Z986,Z986⟩,⟨Z1988,(R Z5663 u27 27),Z1988,Z1988⟩,⟨(R u86 Z2776 86),(R (R (R Z7651 u64 64) u92 92) u128 128),(R u86 Z2776 86),(R u86 Z2776 86)⟩,Z3719⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4092 u76 76),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1284,(R Z5185 u78 78),Z1284,Z1284⟩,⟨(R u43 Z2225 43),(R (R (R Z6597 u30 30) u64 64) u128 128),(R u43 Z2225 43),(R u43 Z2225 43)⟩,Z2987⟩,⟨⟨(R (R Z350 u72 72) u87 87),Z4436,(R (R Z350 u72 72) u87 87),(R (R Z350 u72 72) u87 87)⟩,⟨(R u86 Z1560 86),(R (R Z5337 u23 23) u87 87),(R u86 Z1560 86),(R u86 Z1560 86)⟩,⟨(R u49 Z2495 49),(R (R (R Z7067 u16 16) u64 64) u128 128),(R u49 Z2495 49),(R u49 Z2495 49)⟩,(R Z3232 u64 64)⟩,⟨⟨(R Z749 u16 16),(R (R Z4940 u27 27) u76 76),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1862,(R (R Z5562 u23 23) u87 87),Z1862,Z1862⟩,⟨Z2664,(R (R (R Z7397 u16 16) u64 64) u128 128),Z2664,Z2664⟩,Z3524⟩,⟨⟨Z1003,(R Z5068 u78 78),Z1003,Z1003⟩,⟨Z2028,(R Z5699 u27 27),Z2028,Z2028⟩,⟨Z2818,(R (R (R Z7696 u64 64) u92 92) u128 128),Z2818,Z2818⟩,Z3773⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4152 u78 78),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1327,(R (R Z5227 u23 23) u87 87),Z1327,Z1327⟩,⟨(R u45 Z2308 45),Z6794,(R u45 Z2308 45),(R u45 Z2308 45)⟩,(R u107 Z3037 107)⟩,⟨⟨(R u65 Z434 65),Z4584,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R (R Z1624 u87 87) u93 93),Z5377,(R (R Z1624 u87 87) u93 93),(R (R Z1624 u87 87) u93 93)⟩,⟨(R u113 Z2519 113),Z7200,(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3322⟩,⟨⟨(R (R Z826 u76 76) u78 78),(R Z4981 u76 76),(R (R Z826 u76 76) u78 78),(R (R Z826 u76 76) u78 78)⟩,⟨Z1890,(R (R Z5584 u23 23) u87 87),Z1890,Z1890⟩,⟨(R u49 Z2682 49),(R Z7448 u92 92),(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3596⟩,⟨⟨Z1034,(R (R (R Z5107 u23 23) u78 78) u87 87),Z1034,Z1034⟩,⟨(R u8 Z2053 8),Z5766,(R u8 Z2053 8),(R u8 Z2053 8)⟩,⟨Z2850,(R (R (R Z7767 u64 64) u92 92) u128 128),Z2850,Z2850⟩,Z3825⟩⟩,⟨⟨⟨(R (R Z192 u72 72) u76 76),Z4220,(R (R Z192 u72 72) u76 76),(R (R Z192 u72 72) u76 76)⟩,⟨(R Z1359 u92 92),(R Z5249 u27 27),(R Z1359 u92 92),(R Z1359 u92 92)⟩,⟨(R u45 Z2331 45),(R (R Z6877 u64 64) u128 128),(R u45 Z2331 45),(R u45 Z2331 45)⟩,(R (R Z3102 u92 92) u108 108)⟩,⟨⟨(R u43 Z521 43),Z4666,(R u43 Z521 43),(R u43 Z521 43)⟩,⟨(R (R Z1677 u92 92) u128 128),(R (R Z5513 u23 23) u87 87),(R (R Z1677 u92 92) u128 128),(R (R Z1677 u92 92) u128 128)⟩,⟨(R u113 Z2554 113),(R (R Z7292 u64 64) u128 128),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3432⟩,⟨⟨(R u86 Z920 86),(R Z5013 u76 76),(R u86 Z920 86),(R u86 Z920 86)⟩,⟨Z1964,Z5614,Z1964,Z1964⟩,⟨Z2748,(R (R (R Z7530 u64 64) u92 92) u128 128),Z2748,Z2748⟩,Z3653⟩,⟨⟨(R u86 Z1128 86),(R (R Z5129 u27 27) u78 78),(R u86 Z1128 86),(R u86 Z1128 86)⟩,⟨Z2076,Z5798,Z2076,Z2076⟩,⟨Z2879,(R (R Z7829 u64 64) u128 128),Z2879,Z2879⟩,Z3864⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3875,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u86 Z1134 86),(R (R Z5136 u27 27) u78 78),(R u86 Z1134 86),(R u86 Z1134 86)⟩,⟨Z2083,Z5815,Z2083,Z2083⟩,⟨Z2889,(R (R Z7839 u64 64) u128 128),Z2889,Z2889⟩⟩,⟨⟨(R u1 Z201 1),(R (R Z4258 u23 23) u87 87),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R Z1407 u92 92),(R Z5255 u27 27),(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨(R u45 Z2339 45),(R (R Z6900 u64 64) u128 128),(R u45 Z2339 45),(R u45 Z2339 45)⟩,(R u45 Z3111 45)⟩,⟨⟨(R Z559 u76 76),Z4708,(R Z559 u76 76),(R Z559 u76 76)⟩,⟨(R u113 (R u65 Z1714 65) 113),(R (R Z5519 u23 23) u87 87),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨Z2575,(R (R Z7323 u16 16) u30 30),Z2575,Z2575⟩,Z3439⟩,⟨⟨Z933,(R Z5019 u76 76),Z933,Z933⟩,⟨Z1969,Z5624,Z1969,Z1969⟩,⟨Z2762,(R (R Z7560 u64 64) u128 128),Z2762,Z2762⟩,Z3665⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4051 u76 76) u78 78),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u8 Z1220 8),(R Z5168 u78 78),(R u8 Z1220 8),(R u8 Z1220 8)⟩,⟨(R (R u106 (R Z2205 u105 105) 106) u108 108),Z5953,(R (R u106 (R Z2205 u105 105) 106) u108 108),(R (R u106 (R Z2205 u105 105) 106) u108 108)⟩,Z2959⟩,⟨⟨(R Z272 u22 22),(R (R Z4392 u23 23) u87 87),(R Z272 u22 22),(R Z272 u22 22)⟩,⟨(R Z1434 u27 27),Z5308,(R Z1434 u27 27),(R Z1434 u27 27)⟩,⟨(R Z2456 u64 64),(R (R (R Z7008 u30 30) u64 64) u128 128),(R Z2456 u64 64),(R Z2456 u64 64)⟩,Z3189⟩,⟨⟨(R (R Z665 u78 78) u93 93),(R (R Z4917 u76 76) u78 78),(R (R Z665 u78 78) u93 93),(R (R Z665 u78 78) u93 93)⟩,⟨(R u107 Z1818 107),(R (R Z5548 u23 23) u87 87),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨Z2639,(R Z7371 u16 16),Z2639,Z2639⟩,Z3493⟩,⟨⟨Z992,(R Z5053 u76 76),Z992,Z992⟩,⟨Z1993,(R Z5670 u27 27),Z1993,Z1993⟩,⟨Z2781,Z7673,Z2781,Z2781⟩,Z3756⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4116 u76 76),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z1306 u93 93),(R Z5190 u78 78),(R Z1306 u93 93),(R Z1306 u93 93)⟩,⟨(R (R u107 (R Z2241 u105 105) 107) u108 108),Z6727,(R (R u107 (R Z2241 u105 105) 107) u108 108),(R (R u107 (R Z2241 u105 105) 107) u108 108)⟩,Z2994⟩,⟨⟨(R u8 Z359 8),(R Z4478 u27 27),(R u8 Z359 8),(R u8 Z359 8)⟩,⟨(R u29 Z1576 29),Z5343,(R u29 Z1576 29),(R u29 Z1576 29)⟩,⟨(R u113 Z2508 113),(R Z7132 u92 92),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3248⟩,⟨⟨Z756,(R (R (R (R Z4967 u23 23) u27 27) u76 76) u87 87),Z756,Z756⟩,⟨Z1869,(R (R Z5568 u23 23) u87 87),Z1869,Z1869⟩,⟨Z2671,(R (R Z7410 u64 64) u128 128),Z2671,Z2671⟩,Z3553⟩,⟨⟨Z1008,(R (R (R Z5074 u23 23) u78 78) u87 87),Z1008,Z1008⟩,⟨Z2038,Z5753,Z2038,Z2038⟩,⟨Z2834,(R (R Z7732 u64 64) u128 128),Z2834,Z2834⟩,Z3795⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4180 u78 78),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1340,(R (R Z5233 u23 23) u87 87),Z1340,Z1340⟩,⟨(R u109 Z2315 109),(R Z6830 u30 30),(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3052⟩,⟨⟨(R Z455 u105 105),Z4608,(R Z455 u105 105),(R Z455 u105 105)⟩,⟨(R (R (R Z1649 u16 16) u30 30) u64 64),Z5392,(R (R (R Z1649 u16 16) u30 30) u64 64),(R (R (R Z1649 u16 16) u30 30) u64 64)⟩,⟨(R u49 Z2525 49),Z7246,(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3339⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z4989 u76 76),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u109 Z1924 109),(R Z5590 u27 27),(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R u113 Z2712 113),(R (R Z7467 u64 64) u128 128),(R u113 Z2712 113),(R u113 Z2712 113)⟩,Z3617⟩,⟨⟨(R Z1041 u92 92),(R (R (R Z5113 u23 23) u78 78) u87 87),(R Z1041 u92 92),(R Z1041 u92 92)⟩,⟨(R u8 Z2058 8),Z5772,(R u8 Z2058 8),(R u8 Z2058 8)⟩,⟨(R Z2861 u64 64),(R (R (R Z7781 u30 30) u64 64) u128 128),(R Z2861 u64 64),(R Z2861 u64 64)⟩,Z3831⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3879,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u86 Z1139 86),(R Z5153 u78 78),(R u86 Z1139 86),(R u86 Z1139 86)⟩,⟨Z2096,Z5828,Z2096,Z2096⟩,⟨(R u49 Z2902 49),(R (R Z7850 u64 64) u128 128),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R u65 Z226 65),Z4280,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R Z1411 u92 92),Z5278,(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨(R u109 (R u106 Z2360 106) 109),(R (R (R Z6931 u16 16) u64 64) u128 128),(R u109 (R u106 Z2360 106) 109),(R u109 (R u106 Z2360 106) 109)⟩,(R u109 Z3134 109)⟩,⟨⟨(R Z587 u16 16),Z4724,(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1754,(R (R (R Z5524 u23 23) u27 27) u87 87),Z1754,Z1754⟩,⟨Z2600,(R (R Z7344 u16 16) u30 30),Z2600,Z2600⟩,Z3455⟩,⟨⟨(R Z959 u23 23),(R Z5028 u76 76),(R Z959 u23 23),(R Z959 u23 23)⟩,⟨Z1976,Z5637,Z1976,Z1976⟩,⟨(R u86 Z2769 86),(R Z7600 u30 30),(R u86 Z2769 86),(R u86 Z2769 86)⟩,Z3675⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R (R Z4066 u23 23) u76 76) u87 87),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u86 Z1240 86),(R Z5173 u78 78),(R u86 Z1240 86),(R u86 Z1240 86)⟩,⟨(R u43 Z2214 43),(R Z6264 u16 16),(R u43 Z2214 43),(R u43 Z2214 43)⟩,Z2976⟩,⟨⟨Z300,(R (R Z4410 u23 23) u87 87),Z300,Z300⟩,⟨(R u29 Z1477 29),(R (R (R Z5328 u23 23) u27 27) u87 87),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R (R Z2460 u16 16) u64 64),(R (R Z7026 u64 64) u128 128),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,(R Z3205 u128 128)⟩,⟨⟨(R (R Z695 u16 16) u30 30),(R (R (R Z4923 u23 23) u76 76) u87 87),(R (R Z695 u16 16) u30 30),(R (R Z695 u16 16) u30 30)⟩,⟨Z1837,(R (R Z5554 u23 23) u87 87),Z1837,Z1837⟩,⟨Z2649,(R Z7383 u16 16),Z2649,Z2649⟩,Z3500⟩,⟨⟨Z996,(R (R (R Z5059 u23 23) u78 78) u87 87),Z996,Z996⟩,⟨Z2006,(R Z5679 u27 27),Z2006,Z2006⟩,⟨Z2795,Z7678,Z2795,Z2795⟩,Z3761⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R (R Z4133 u23 23) u78 78) u87 87),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1311,Z5205,Z1311,Z1311⟩,⟨(R u43 Z2250 43),(R (R Z6769 u16 16) u92 92),(R u43 Z2250 43),(R u43 Z2250 43)⟩,(R u43 Z3007 43)⟩,⟨⟨(R u8 Z366 8),(R Z4496 u27 27),(R u8 Z366 8),(R u8 Z366 8)⟩,⟨Z1605,Z5349,Z1605,Z1605⟩,⟨(R u113 Z2512 113),(R (R Z7151 u64 64) u128 128),(R u113 Z2512 113),(R u113 Z2512 113)⟩,(R Z3258 u128 128)⟩,⟨⟨Z772,(R (R (R Z4972 u23 23) u76 76) u87 87),Z772,Z772⟩,⟨Z1879,(R (R Z5577 u23 23) u87 87),Z1879,Z1879⟩,⟨Z2675,Z7429,Z2675,Z2675⟩,Z3566⟩,⟨⟨Z1019,(R Z5080 u78 78),Z1019,Z1019⟩,⟨Z2046,Z5758,Z2046,Z2046⟩,⟨(R Z2838 u87 87),(R (R Z7737 u30 30) u92 92),(R Z2838 u87 87),(R Z2838 u87 87)⟩,Z3811⟩⟩,⟨⟨⟨(R u8 Z159 8),(R (R Z4197 u23 23) u87 87),(R u8 Z159 8),(R u8 Z159 8)⟩,⟨Z1351,Z5239,Z1351,Z1351⟩,⟨(R u109 Z2320 109),(R Z6843 u92 92),(R u109 Z2320 109),(R u109 Z2320 109)⟩,(R Z3074 u64 64)⟩,⟨⟨Z480,Z4620,Z480,Z480⟩,⟨Z1654,Z5408,Z1654,Z1654⟩,⟨(R u49 Z2529 49),(R (R (R Z7256 u64 64) u92 92) u128 128),(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3378⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z4994 u27 27) u76 76),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1943,(R Z5596 u27 27),Z1943,Z1943⟩,⟨(R u113 Z2719 113),(R Z7492 u30 30),(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z3632⟩,⟨⟨(R (R Z1094 u87 87) u93 93),(R Z5118 u78 78),(R (R Z1094 u87 87) u93 93),(R (R Z1094 u87 87) u93 93)⟩,⟨Z2063,Z5784,Z2063,Z2063⟩,⟨Z2867,(R (R (R Z7793 u30 30) u64 64) u128 128),Z2867,Z2867⟩,Z3854⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3883,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u86 Z1143 86),(R Z5157 u78 78),(R u86 Z1143 86),(R u86 Z1143 86)⟩,⟨(R Z2100 u72 72),Z5843,(R Z2100 u72 72),(R Z2100 u72 72)⟩,(R u113 Z2928 113)⟩,⟨⟨(R u65 Z233 65),(R (R Z4372 u23 23) u87 87),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1426,Z5288,Z1426,Z1426⟩,⟨(R u45 (R u43 Z2393 43) 45),(R Z6972 u92 92),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,(R u109 Z3145 109)⟩,⟨⟨(R Z591 u16 16),(R (R (R (R Z4907 u23 23) u76 76) u78 78) u87 87),(R Z591 u16 16),(R Z591 u16 16)⟩,⟨(R u106 Z1771 106),(R (R (R Z5529 u23 23) u27 27) u87 87),(R u106 Z1771 106),(R u106 Z1771 106)⟩,⟨(R u113 Z2605 113),(R (R Z7356 u16 16) u92 92),(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3462⟩,⟨⟨(R Z983 u87 87),(R Z5035 u76 76),(R Z983 u87 87),(R Z983 u87 87)⟩,⟨Z1984,Z5650,Z1984,Z1984⟩,⟨(R u86 Z2773 86),(R Z7644 u92 92),(R u86 Z2773 86),(R u86 Z2773 86)⟩,Z3683⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4082 u76 76),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1254,(R Z5177 u78 78),Z1254,Z1254⟩,⟨(R u43 Z2222 43),(R (R Z6492 u64 64) u128 128),(R u43 Z2222 43),(R u43 Z2222 43)⟩,(R u106 Z2984 106)⟩,⟨⟨(R (R Z347 u72 72) u87 87),(R (R Z4417 u23 23) u87 87),(R (R Z347 u72 72) u87 87),(R (R Z347 u72 72) u87 87)⟩,⟨(R u29 Z1492 29),(R (R Z5333 u23 23) u87 87),(R u29 Z1492 29),(R u29 Z1492 29)⟩,⟨(R (R Z2484 u108 108) u128 128),(R (R Z7035 u64 64) u128 128),(R (R Z2484 u108 108) u128 128),(R (R Z2484 u108 108) u128 128)⟩,Z3209⟩,⟨⟨(R Z746 u16 16),(R Z4936 u76 76),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1858,(R (R Z5558 u23 23) u87 87),Z1858,Z1858⟩,⟨Z2661,(R (R (R Z7391 u16 16) u64 64) u128 128),Z2661,Z2661⟩,Z3517⟩,⟨⟨Z1000,(R Z5064 u78 78),Z1000,Z1000⟩,⟨Z2021,(R Z5686 u27 27),Z2021,Z2021⟩,⟨(R Z2810 u23 23),(R (R Z7684 u64 64) u128 128),(R Z2810 u23 23),(R Z2810 u23 23)⟩,Z3765⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z4142 u27 27) u78 78),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1321,(R (R (R Z5223 u23 23) u27 27) u87 87),Z1321,Z1321⟩,⟨(R u45 Z2300 45),(R Z6783 u92 92),(R u45 Z2300 45),(R u45 Z2300 45)⟩,(R u107 Z3031 107)⟩,⟨⟨(R (R u8 Z378 8) u16 16),(R Z4512 u27 27),(R (R u8 Z378 8) u16 16),(R (R u8 Z378 8) u16 16)⟩,⟨(R (R Z1620 u87 87) u93 93),(R Z5360 u27 27),(R (R Z1620 u87 87) u93 93),(R (R Z1620 u87 87) u93 93)⟩,⟨(R u113 Z2516 113),(R (R (R Z7187 u16 16) u64 64) u128 128),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3263⟩,⟨⟨Z813,(R (R (R Z4977 u23 23) u76 76) u87 87),Z813,Z813⟩,⟨(R Z1887 u108 108),(R (R Z5581 u23 23) u87 87),(R Z1887 u108 108),(R Z1887 u108 108)⟩,⟨Z2679,Z7442,Z2679,Z2679⟩,Z3589⟩,⟨⟨Z1027,(R (R (R (R Z5103 u23 23) u27 27) u78 78) u87 87),Z1027,Z1027⟩,⟨Z2050,Z5763,Z2050,Z2050⟩,⟨Z2844,(R (R (R Z7758 u64 64) u92 92) u128 128),Z2844,Z2844⟩,Z3818⟩⟩,⟨⟨⟨(R (R Z188 u72 72) u76 76),(R Z4206 u27 27),(R (R Z188 u72 72) u76 76),(R (R Z188 u72 72) u76 76)⟩,⟨(R Z1355 u92 92),Z5244,(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨(R u109 Z2327 109),(R (R (R Z6855 u30 30) u64 64) u128 128),(R u109 Z2327 109),(R u109 Z2327 109)⟩,(R Z3078 u64 64)⟩,⟨⟨(R (R Z506 u76 76) u78 78),Z4642,(R (R Z506 u76 76) u78 78),(R (R Z506 u76 76) u78 78)⟩,⟨(R (R Z1673 u92 92) u128 128),(R (R (R Z5509 u23 23) u27 27) u87 87),(R (R Z1673 u92 92) u128 128),(R (R Z1673 u92 92) u128 128)⟩,⟨(R u113 Z2551 113),(R (R Z7277 u64 64) u128 128),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3399⟩,⟨⟨(R Z906 u22 22),(R (R Z5000 u27 27) u76 76),(R Z906 u22 22),(R Z906 u22 22)⟩,⟨Z1956,Z5610,Z1956,Z1956⟩,⟨Z2734,(R Z7513 u30 30),Z2734,Z2734⟩,Z3639⟩,⟨⟨(R u86 Z1125 86),(R Z5124 u78 78),(R u86 Z1125 86),(R u86 Z1125 86)⟩,⟨(R u8 Z2067 8),Z5788,(R u8 Z2067 8),(R u8 Z2067 8)⟩,⟨Z2873,(R (R Z7817 u64 64) u128 128),Z2873,Z2873⟩,Z3861⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3906,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u86 Z1147 86),(R Z5163 u78 78),(R u86 Z1147 86),(R u86 Z1147 86)⟩,⟨(R u106 Z2201 106),Z5852,(R u106 Z2201 106),(R u106 Z2201 106)⟩,Z2946⟩,⟨⟨Z247,(R (R (R Z4376 u23 23) u27 27) u87 87),Z247,Z247⟩,⟨Z1430,Z5295,Z1430,Z1430⟩,⟨(R u109 (R u107 Z2419 107) 109),(R Z6995 u92 92),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,(R (R Z3180 u30 30) u64 64)⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R (R Z4912 u76 76) u78 78),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨Z1780,(R (R Z5543 u23 23) u87 87),Z1780,Z1780⟩,⟨(R u113 Z2616 113),(R (R Z7363 u16 16) u30 30),(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3467⟩,⟨⟨(R Z988 u87 87),(R Z5049 u76 76),(R Z988 u87 87),(R Z988 u87 87)⟩,⟨Z1989,(R Z5664 u27 27),Z1989,Z1989⟩,⟨Z2777,(R Z7654 u30 30),Z2777,Z2777⟩,Z3733⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4102 u76 76),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z1301 u93 93),(R Z5186 u78 78),(R Z1301 u93 93),(R Z1301 u93 93)⟩,⟨(R u107 Z2236 107),(R (R (R Z6600 u30 30) u64 64) u128 128),(R u107 Z2236 107),(R u107 Z2236 107)⟩,(R u106 Z2988 106)⟩,⟨⟨(R (R Z351 u72 72) u87 87),Z4452,(R (R Z351 u72 72) u87 87),(R (R Z351 u72 72) u87 87)⟩,⟨(R u86 Z1563 86),(R (R Z5338 u23 23) u87 87),(R u86 Z1563 86),(R u86 Z1563 86)⟩,⟨(R u49 Z2496 49),(R (R Z7081 u64 64) u128 128),(R u49 Z2496 49),(R u49 Z2496 49)⟩,(R Z3234 u64 64)⟩,⟨⟨Z750,(R Z4942 u76 76),Z750,Z750⟩,⟨Z1863,(R (R Z5563 u23 23) u87 87),Z1863,Z1863⟩,⟨Z2665,Z7399,Z2665,Z2665⟩,Z3525⟩,⟨⟨Z1004,(R Z5069 u78 78),Z1004,Z1004⟩,⟨Z2029,(R Z5700 u27 27),Z2029,Z2029⟩,⟨Z2819,(R Z7700 u30 30),Z2819,Z2819⟩,Z3774⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4156 u78 78),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R Z1330 u30 30),(R (R Z5228 u23 23) u87 87),(R Z1330 u30 30),(R Z1330 u30 30)⟩,⟨(R u45 Z2309 45),Z6801,(R u45 Z2309 45),(R u45 Z2309 45)⟩,(R u107 Z3041 107)⟩,⟨⟨(R u65 Z437 65),Z4586,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1625,Z5378,Z1625,Z1625⟩,⟨(R u113 Z2521 113),(R (R Z7201 u64 64) u128 128),(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3326⟩,⟨⟨(R (R Z827 u72 72) u78 78),(R Z4982 u76 76),(R (R Z827 u72 72) u78 78),(R (R Z827 u72 72) u78 78)⟩,⟨(R u45 Z1892 45),(R (R Z5585 u23 23) u87 87),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u49 Z2687 49),(R Z7451 u92 92),(R u49 Z2687 49),(R u49 Z2687 49)⟩,Z3613⟩,⟨⟨(R Z1036 u92 92),(R (R (R Z5108 u23 23) u78 78) u87 87),(R Z1036 u92 92),(R Z1036 u92 92)⟩,⟨Z2054,Z5767,Z2054,Z2054⟩,⟨Z2852,(R (R (R Z7768 u64 64) u92 92) u128 128),Z2852,Z2852⟩,Z3826⟩⟩,⟨⟨⟨(R (R Z193 u72 72) u76 76),Z4224,(R (R Z193 u72 72) u76 76),(R (R Z193 u72 72) u76 76)⟩,⟨Z1397,(R Z5250 u27 27),Z1397,Z1397⟩,⟨(R u45 Z2332 45),(R (R Z6880 u64 64) u128 128),(R u45 Z2332 45),(R u45 Z2332 45)⟩,(R (R (R Z3103 u92 92) u108 108) u128 128)⟩,⟨⟨(R u107 Z551 107),Z4694,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1678,(R (R Z5514 u23 23) u87 87),Z1678,Z1678⟩,⟨(R u113 Z2555 113),(R (R Z7298 u16 16) u30 30),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3433⟩,⟨⟨(R u86 Z921 86),(R Z5014 u76 76),(R u86 Z921 86),(R u86 Z921 86)⟩,⟨Z1965,Z5616,Z1965,Z1965⟩,⟨Z2755,(R Z7534 u30 30),Z2755,Z2755⟩,Z3654⟩,⟨⟨(R u86 Z1129 86),(R (R Z5130 u27 27) u78 78),(R u86 Z1129 86),(R u86 Z1129 86)⟩,⟨Z2077,Z5799,Z2077,Z2077⟩,⟨Z2882,Z7833,Z2882,Z2882⟩,Z3866⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3876,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u86 Z1135 86),(R (R Z5137 u27 27) u78 78),(R u86 Z1135 86),(R u86 Z1135 86)⟩,⟨Z2086,Z5816,Z2086,Z2086⟩,⟨(R Z2890 u128 128),Z7843,(R Z2890 u128 128),(R Z2890 u128 128)⟩⟩,⟨⟨(R u1 Z206 1),(R (R Z4260 u23 23) u87 87),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R Z1408 u92 92),(R Z5256 u27 27),(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R u109 (R u106 Z2356 106) 109),(R (R Z6916 u64 64) u128 128),(R u109 (R u106 Z2356 106) 109),(R u109 (R u106 Z2356 106) 109)⟩,(R u45 Z3113 45)⟩,⟨⟨Z573,Z4712,Z573,Z573⟩,⟨(R u113 (R u65 Z1720 65) 113),(R (R Z5520 u23 23) u87 87),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u49 Z2576 49),(R (R (R Z7331 u16 16) u64 64) u128 128),(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3451⟩,⟨⟨Z936,(R Z5020 u76 76),Z936,Z936⟩,⟨Z1970,Z5629,Z1970,Z1970⟩,⟨Z2763,(R (R Z7563 u64 64) u128 128),Z2763,Z2763⟩,Z3668⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4052 u76 76) u78 78),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u8 Z1221 8),(R Z5169 u78 78),(R u8 Z1221 8),(R u8 Z1221 8)⟩,⟨(R u106 (R Z2206 u105 105) 106),(R Z5993 u30 30),(R u106 (R Z2206 u105 105) 106),(R u106 (R Z2206 u105 105) 106)⟩,(R Z2970 u42 42)⟩,⟨⟨(R u86 Z283 86),(R (R Z4396 u23 23) u87 87),(R u86 Z283 86),(R u86 Z283 86)⟩,⟨(R Z1435 u27 27),Z5311,(R Z1435 u27 27),(R Z1435 u27 27)⟩,⟨(R Z2457 u16 16),(R (R Z7015 u64 64) u128 128),(R Z2457 u16 16),(R Z2457 u16 16)⟩,Z3191⟩,⟨⟨(R (R Z692 u16 16) u30 30),(R (R Z4918 u76 76) u78 78),(R (R Z692 u16 16) u30 30),(R (R Z692 u16 16) u30 30)⟩,⟨(R u107 Z1827 107),(R (R Z5549 u23 23) u87 87),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨Z2645,(R (R (R Z7376 u16 16) u64 64) u128 128),Z2645,Z2645⟩,Z3495⟩,⟨⟨Z993,(R Z5055 u76 76),Z993,Z993⟩,⟨Z1994,(R Z5675 u27 27),Z1994,Z1994⟩,⟨Z2787,Z7674,Z2787,Z2787⟩,Z3758⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4120 u76 76),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1307,(R Z5191 u78 78),Z1307,Z1307⟩,⟨(R u43 Z2247 43),(R (R Z6730 u64 64) u128 128),(R u43 Z2247 43),(R u43 Z2247 43)⟩,Z2999⟩,⟨⟨(R u8 Z360 8),(R Z4482 u27 27),(R u8 Z360 8),(R u8 Z360 8)⟩,⟨Z1582,Z5344,Z1582,Z1582⟩,⟨(R u113 Z2509 113),(R (R (R Z7136 u64 64) u92 92) u128 128),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3250⟩,⟨⟨Z758,(R (R (R Z4969 u23 23) u76 76) u87 87),Z758,Z758⟩,⟨Z1873,(R (R Z5569 u23 23) u87 87),Z1873,Z1873⟩,⟨Z2672,(R Z7414 u30 30),Z2672,Z2672⟩,Z3557⟩,⟨⟨Z1009,(R (R Z5076 u27 27) u78 78),Z1009,Z1009⟩,⟨Z2041,Z5754,Z2041,Z2041⟩,⟨(R Z2835 u87 87),(R (R Z7733 u30 30) u92 92),(R Z2835 u87 87),(R Z2835 u87 87)⟩,Z3799⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4184 u78 78),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1342,(R (R Z5234 u23 23) u87 87),Z1342,Z1342⟩,⟨(R u109 Z2316 109),(R (R Z6839 u30 30) u92 92),(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3061⟩,⟨⟨Z459,Z4612,Z459,Z459⟩,⟨(R (R Z1650 u16 16) u64 64),Z5393,(R (R Z1650 u16 16) u64 64),(R (R Z1650 u16 16) u64 64)⟩,⟨(R u49 Z2526 49),(R (R Z7247 u64 64) u128 128),(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3372⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z4990 u76 76),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u109 Z1925 109),(R Z5591 u27 27),(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨(R u113 Z2713 113),(R (R Z7473 u64 64) u128 128),(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z3618⟩,⟨⟨Z1042,(R (R (R Z5114 u23 23) u78 78) u87 87),Z1042,Z1042⟩,⟨(R u8 Z2059 8),Z5773,(R u8 Z2059 8),(R u8 Z2059 8)⟩,⟨(R Z2864 u64 64),(R (R (R Z7786 u30 30) u64 64) u128 128),(R Z2864 u64 64),(R Z2864 u64 64)⟩,Z3835⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3880,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u86 Z1140 86),(R Z5154 u78 78),(R u86 Z1140 86),(R u86 Z1140 86)⟩,⟨(R Z2097 u72 72),Z5835,(R Z2097 u72 72),(R Z2097 u72 72)⟩,Z2916⟩,⟨⟨(R u65 Z227 65),Z4299,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1412,Z5281,Z1412,Z1412⟩,⟨(R u109 (R u106 Z2361 106) 109),(R (R Z6945 u64 64) u128 128),(R u109 (R u106 Z2361 106) 109),(R u109 (R u106 Z2361 106) 109)⟩,(R u109 Z3137 109)⟩,⟨⟨(R Z588 u16 16),Z4732,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R Z1755 u42 42),(R (R (R Z5525 u23 23) u27 27) u87 87),(R Z1755 u42 42),(R Z1755 u42 42)⟩,⟨(R u113 Z2602 113),(R (R (R Z7352 u16 16) u64 64) u128 128),(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3456⟩,⟨⟨(R Z960 u27 27),(R Z5031 u76 76),(R Z960 u27 27),(R Z960 u27 27)⟩,⟨Z1979,Z5643,Z1979,Z1979⟩,⟨(R u86 Z2770 86),(R (R (R Z7604 u30 30) u64 64) u128 128),(R u86 Z2770 86),(R u86 Z2770 86)⟩,Z3677⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R (R Z4068 u23 23) u76 76) u87 87),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u86 Z1242 86),(R Z5174 u78 78),(R u86 Z1242 86),(R u86 Z1242 86)⟩,⟨(R u43 Z2216 43),(R Z6272 u16 16),(R u43 Z2216 43),(R u43 Z2216 43)⟩,(R u106 Z2978 106)⟩,⟨⟨(R u8 Z307 8),(R (R Z4412 u23 23) u87 87),(R u8 Z307 8),(R u8 Z307 8)⟩,⟨(R (R u29 Z1489 29) u30 30),(R (R Z5330 u23 23) u87 87),(R (R u29 Z1489 29) u30 30),(R (R u29 Z1489 29) u30 30)⟩,⟨Z2476,Z7027,Z2476,Z2476⟩,(R Z3206 u128 128)⟩,⟨⟨(R Z696 u30 30),(R Z4924 u76 76),(R Z696 u30 30),(R Z696 u30 30)⟩,⟨Z1849,(R (R Z5555 u23 23) u87 87),Z1849,Z1849⟩,⟨Z2650,(R Z7384 u16 16),Z2650,Z2650⟩,Z3501⟩,⟨⟨Z997,(R Z5060 u78 78),Z997,Z997⟩,⟨Z2017,(R Z5682 u27 27),Z2017,Z2017⟩,⟨Z2801,Z7679,Z2801,Z2801⟩,Z3762⟩⟩,⟨⟨⟨Z87,(R (R (R Z4134 u23 23) u78 78) u87 87),Z87,Z87⟩,⟨Z1315,Z5206,Z1315,Z1315⟩,⟨(R u43 Z2251 43),(R (R (R Z6778 u16 16) u64 64) u128 128),(R u43 Z2251 43),(R u43 Z2251 43)⟩,(R u43 Z3011 43)⟩,⟨⟨(R u8 Z369 8),(R Z4504 u27 27),(R u8 Z369 8),(R u8 Z369 8)⟩,⟨Z1608,Z5351,Z1608,Z1608⟩,⟨(R u113 Z2513 113),(R (R Z7166 u64 64) u128 128),(R u113 Z2513 113),(R u113 Z2513 113)⟩,(R Z3260 u128 128)⟩,⟨⟨Z773,(R (R (R Z4974 u23 23) u76 76) u87 87),Z773,Z773⟩,⟨Z1882,(R (R Z5578 u23 23) u87 87),Z1882,Z1882⟩,⟨Z2676,(R (R Z7433 u64 64) u128 128),Z2676,Z2676⟩,Z3581⟩,⟨⟨Z1021,(R Z5083 u78 78),Z1021,Z1021⟩,⟨Z2047,Z5759,Z2047,Z2047⟩,⟨Z2840,(R (R (R (R Z7740 u30 30) u64 64) u92 92) u128 128),Z2840,Z2840⟩,Z3813⟩⟩,⟨⟨⟨(R u8 Z160 8),(R (R Z4198 u23 23) u87 87),(R u8 Z160 8),(R u8 Z160 8)⟩,⟨Z1352,Z5240,Z1352,Z1352⟩,⟨(R u109 Z2321 109),(R Z6844 u92 92),(R u109 Z2321 109),(R u109 Z2321 109)⟩,(R Z3075 u64 64)⟩,⟨⟨(R Z483 u42 42),Z4632,(R Z483 u42 42),(R Z483 u42 42)⟩,⟨Z1659,Z5409,Z1659,Z1659⟩,⟨(R u49 Z2532 49),(R Z7259 u30 30),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3392⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z4995 u27 27) u76 76),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1949,(R Z5597 u27 27),Z1949,Z1949⟩,⟨(R u113 Z2720 113),(R Z7502 u92 92),(R u113 Z2720 113),(R u113 Z2720 113)⟩,Z3633⟩,⟨⟨(R u86 Z1122 86),(R Z5120 u78 78),(R u86 Z1122 86),(R u86 Z1122 86)⟩,⟨(R u8 Z2064 8),Z5785,(R u8 Z2064 8),(R u8 Z2064 8)⟩,⟨Z2869,(R (R (R Z7795 u30 30) u64 64) u128 128),Z2869,Z2869⟩,Z3858⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3884,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u86 Z1144 86),(R Z5158 u78 78),(R u86 Z1144 86),(R u86 Z1144 86)⟩,⟨(R Z2101 u72 72),Z5848,(R Z2101 u72 72),(R Z2101 u72 72)⟩,(R u113 Z2934 113)⟩,⟨⟨(R u65 Z237 65),(R (R (R Z4373 u23 23) u27 27) u87 87),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1427,Z5289,Z1427,Z1427⟩,⟨(R u45 (R u43 Z2394 43) 45),(R (R Z6981 u64 64) u128 128),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,(R Z3153 u93 93)⟩,⟨⟨Z618,(R (R Z4908 u76 76) u78 78),Z618,Z618⟩,⟨(R u106 Z1772 106),(R (R (R Z5530 u23 23) u27 27) u87 87),(R u106 Z1772 106),(R u106 Z1772 106)⟩,⟨(R u113 Z2612 113),(R (R Z7357 u16 16) u92 92),(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3463⟩,⟨⟨(R Z984 u87 87),(R Z5039 u76 76),(R Z984 u87 87),(R Z984 u87 87)⟩,⟨Z1985,Z5651,Z1985,Z1985⟩,⟨Z2774,(R Z7646 u92 92),Z2774,Z2774⟩,Z3684⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4084 u76 76),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z1278 u27 27),(R Z5183 u78 78),(R Z1278 u27 27),(R Z1278 u27 27)⟩,⟨(R u43 Z2223 43),(R (R (R Z6565 u64 64) u92 92) u128 128),(R u43 Z2223 43),(R u43 Z2223 43)⟩,Z2985⟩,⟨⟨(R Z348 u72 72),(R (R Z4419 u23 23) u87 87),(R Z348 u72 72),(R Z348 u72 72)⟩,⟨(R u86 Z1556 86),(R (R Z5335 u23 23) u87 87),(R u86 Z1556 86),(R u86 Z1556 86)⟩,⟨(R u49 Z2490 49),(R (R Z7058 u16 16) u92 92),(R u49 Z2490 49),(R u49 Z2490 49)⟩,(R Z3210 u128 128)⟩,⟨⟨(R Z747 u16 16),(R (R (R Z4938 u23 23) u76 76) u87 87),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1859,(R (R Z5559 u23 23) u87 87),Z1859,Z1859⟩,⟨Z2662,(R (R (R Z7394 u16 16) u64 64) u128 128),Z2662,Z2662⟩,Z3519⟩,⟨⟨Z1001,(R Z5065 u78 78),Z1001,Z1001⟩,⟨Z2022,(R Z5690 u27 27),Z2022,Z2022⟩,⟨Z2815,(R (R Z7686 u64 64) u128 128),Z2815,Z2815⟩,Z3767⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z4144 u27 27) u78 78),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1322,(R (R Z5225 u23 23) u87 87),Z1322,Z1322⟩,⟨(R u45 Z2301 45),Z6788,(R u45 Z2301 45),(R u45 Z2301 45)⟩,(R u107 Z3033 107)⟩,⟨⟨(R (R u8 Z379 8) u16 16),Z4578,(R (R u8 Z379 8) u16 16),(R (R u8 Z379 8) u16 16)⟩,⟨(R (R Z1622 u87 87) u93 93),Z5373,(R (R Z1622 u87 87) u93 93),(R (R Z1622 u87 87) u93 93)⟩,⟨(R u113 Z2517 113),Z7191,(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3317⟩,⟨⟨(R (R (R Z824 u72 72) u76 76) u78 78),(R (R (R Z4978 u23 23) u76 76) u87 87),(R (R (R Z824 u72 72) u76 76) u78 78),(R (R (R Z824 u72 72) u76 76) u78 78)⟩,⟨(R Z1888 u108 108),(R (R Z5582 u23 23) u87 87),(R Z1888 u108 108),(R Z1888 u108 108)⟩,⟨Z2680,(R (R Z7443 u64 64) u128 128),Z2680,Z2680⟩,Z3591⟩,⟨⟨Z1028,(R (R (R Z5105 u23 23) u78 78) u87 87),Z1028,Z1028⟩,⟨Z2051,Z5764,Z2051,Z2051⟩,⟨Z2846,(R (R (R Z7762 u64 64) u92 92) u128 128),Z2846,Z2846⟩,Z3821⟩⟩,⟨⟨⟨(R (R Z189 u72 72) u76 76),Z4216,(R (R Z189 u72 72) u76 76),(R (R Z189 u72 72) u76 76)⟩,⟨(R Z1356 u92 92),Z5245,(R Z1356 u92 92),(R Z1356 u92 92)⟩,⟨(R u109 (R Z2328 u105 105) 109),(R (R Z6862 u64 64) u128 128),(R u109 (R Z2328 u105 105) 109),(R u109 (R Z2328 u105 105) 109)⟩,(R (R Z3099 u108 108) u128 128)⟩,⟨⟨Z512,Z4644,Z512,Z512⟩,⟨(R (R Z1674 u92 92) u128 128),(R (R Z5511 u23 23) u87 87),(R (R Z1674 u92 92) u128 128),(R (R Z1674 u92 92) u128 128)⟩,⟨(R u113 Z2552 113),(R (R Z7289 u64 64) u128 128),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3417⟩,⟨⟨Z907,(R (R Z5001 u27 27) u76 76),Z907,Z907⟩,⟨Z1959,Z5612,Z1959,Z1959⟩,⟨Z2736,(R (R Z7522 u30 30) u92 92),Z2736,Z2736⟩,Z3641⟩,⟨⟨(R u86 Z1126 86),(R Z5126 u78 78),(R u86 Z1126 86),(R u86 Z1126 86)⟩,⟨(R u8 Z2068 8),Z5789,(R u8 Z2068 8),(R u8 Z2068 8)⟩,⟨Z2876,(R (R Z7822 u64 64) u128 128),Z2876,Z2876⟩,Z3862⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3942,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1201,(R Z5164 u78 78),Z1201,Z1201⟩,⟨(R (R u106 (R Z2202 u105 105) 106) u108 108),Z5866,(R (R u106 (R Z2202 u105 105) 106) u108 108),(R (R u106 (R Z2202 u105 105) 106) u108 108)⟩,Z2947⟩,⟨⟨(R u8 Z249 8),(R (R Z4382 u23 23) u87 87),(R u8 Z249 8),(R u8 Z249 8)⟩,⟨Z1431,Z5296,Z1431,Z1431⟩,⟨(R u109 (R u107 Z2420 107) 109),(R Z6996 u92 92),(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,(R (R Z3181 u30 30) u64 64)⟩,⟨⟨(R u45 (R u29 Z638 29) 45),(R (R Z4913 u76 76) u78 78),(R u45 (R u29 Z638 29) 45),(R u45 (R u29 Z638 29) 45)⟩,⟨Z1784,(R (R Z5544 u23 23) u87 87),Z1784,Z1784⟩,⟨(R u113 Z2617 113),(R (R Z7365 u16 16) u30 30),(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3488⟩,⟨⟨Z989,(R Z5050 u76 76),Z989,Z989⟩,⟨Z1990,(R Z5665 u27 27),Z1990,Z1990⟩,⟨(R u86 Z2778 86),(R (R (R Z7659 u30 30) u64 64) u128 128),(R u86 Z2778 86),(R u86 Z2778 86)⟩,Z3735⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4104 u76 76),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z1302 u93 93),(R Z5187 u78 78),(R Z1302 u93 93),(R Z1302 u93 93)⟩,⟨(R u107 Z2238 107),(R (R Z6669 u64 64) u128 128),(R u107 Z2238 107),(R u107 Z2238 107)⟩,(R u106 Z2989 106)⟩,⟨⟨(R u8 Z354 8),Z4464,(R u8 Z354 8),(R u8 Z354 8)⟩,⟨(R (R Z1568 u78 78) u93 93),(R (R Z5339 u23 23) u87 87),(R (R Z1568 u78 78) u93 93),(R (R Z1568 u78 78) u93 93)⟩,⟨(R u49 Z2505 49),(R Z7108 u92 92),(R u49 Z2505 49),(R u49 Z2505 49)⟩,(R Z3235 u64 64)⟩,⟨⟨Z752,(R Z4947 u76 76),Z752,Z752⟩,⟨Z1864,(R (R Z5564 u23 23) u87 87),Z1864,Z1864⟩,⟨Z2666,(R Z7401 u92 92),Z2666,Z2666⟩,Z3545⟩,⟨⟨Z1005,(R Z5070 u78 78),Z1005,Z1005⟩,⟨Z2032,(R Z5701 u27 27),Z2032,Z2032⟩,⟨Z2821,(R (R (R Z7704 u30 30) u64 64) u128 128),Z2821,Z2821⟩,Z3784⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z4160 u78 78),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R Z1333 u30 30),(R (R Z5230 u23 23) u87 87),(R Z1333 u30 30),(R Z1333 u30 30)⟩,⟨(R u45 Z2310 45),(R Z6819 u92 92),(R u45 Z2310 45),(R u45 Z2310 45)⟩,(R u107 Z3042 107)⟩,⟨⟨(R u65 Z440 65),Z4589,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1630,Z5379,Z1630,Z1630⟩,⟨Z2522,(R (R Z7226 u64 64) u128 128),Z2522,Z2522⟩,Z3328⟩,⟨⟨(R (R (R Z829 u72 72) u76 76) u78 78),(R Z4986 u76 76),(R (R (R Z829 u72 72) u76 76) u78 78),(R (R (R Z829 u72 72) u76 76) u78 78)⟩,⟨(R u45 Z1899 45),(R (R Z5586 u23 23) u87 87),(R u45 Z1899 45),(R u45 Z1899 45)⟩,⟨(R u49 Z2688 49),(R (R (R Z7452 u64 64) u92 92) u128 128),(R u49 Z2688 49),(R u49 Z2688 49)⟩,Z3614⟩,⟨⟨(R Z1037 u92 92),(R (R (R Z5110 u23 23) u78 78) u87 87),(R Z1037 u92 92),(R Z1037 u92 92)⟩,⟨Z2055,Z5769,Z2055,Z2055⟩,⟨Z2853,(R Z7771 u30 30),Z2853,Z2853⟩,Z3828⟩⟩,⟨⟨⟨Z194,Z4234,Z194,Z194⟩,⟨Z1400,(R Z5251 u27 27),Z1400,Z1400⟩,⟨(R u45 Z2333 45),(R (R Z6882 u64 64) u128 128),(R u45 Z2333 45),(R u45 Z2333 45)⟩,(R (R (R Z3104 u92 92) u108 108) u128 128)⟩,⟨⟨(R u107 Z554 107),Z4696,(R u107 Z554 107),(R u107 Z554 107)⟩,⟨(R u49 (R u1 Z1688 1) 49),(R (R Z5516 u23 23) u87 87),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u113 Z2556 113),(R (R (R Z7306 u16 16) u64 64) u128 128),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3434⟩,⟨⟨(R u86 Z922 86),(R Z5016 u76 76),(R u86 Z922 86),(R u86 Z922 86)⟩,⟨Z1966,Z5617,Z1966,Z1966⟩,⟨(R Z2756 u22 22),(R (R (R Z7538 u30 30) u64 64) u128 128),(R Z2756 u22 22),(R Z2756 u22 22)⟩,Z3656⟩,⟨⟨(R u86 Z1131 86),(R (R Z5131 u27 27) u78 78),(R u86 Z1131 86),(R u86 Z1131 86)⟩,⟨Z2078,Z5801,Z2078,Z2078⟩,⟨Z2885,Z7834,Z2885,Z2885⟩,Z3868⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3877,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u86 Z1137 86),(R Z5148 u78 78),(R u86 Z1137 86),(R u86 Z1137 86)⟩,⟨Z2089,Z5818,Z2089,Z2089⟩,⟨(R Z2891 u128 128),(R (R Z7845 u64 64) u128 128),(R Z2891 u128 128),(R Z2891 u128 128)⟩⟩,⟨⟨(R u65 Z221 65),(R Z4266 u27 27),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R Z1409 u92 92),(R Z5257 u27 27),(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨(R u109 Z2357 109),(R (R Z6922 u16 16) u92 92),(R u109 Z2357 109),(R u109 Z2357 109)⟩,(R u45 (R u29 Z3115 29) 45)⟩,⟨⟨Z579,Z4714,Z579,Z579⟩,⟨(R u113 (R u65 Z1723 65) 113),(R (R (R Z5522 u23 23) u27 27) u87 87),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u49 Z2579 49),(R (R Z7334 u16 16) u30 30),(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3452⟩,⟨⟨(R (R Z957 u23 23) u27 27),(R Z5021 u76 76),(R (R Z957 u23 23) u27 27),(R (R Z957 u23 23) u27 27)⟩,⟨Z1973,Z5631,Z1973,Z1973⟩,⟨(R u86 Z2764 86),(R Z7568 u92 92),(R u86 Z2764 86),(R u86 Z2764 86)⟩,Z3671⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4056 u76 76),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R (R Z1223 u22 22) u23 23),(R Z5170 u78 78),(R (R Z1223 u22 22) u23 23),(R (R Z1223 u22 22) u23 23)⟩,⟨(R u43 Z2212 43),(R (R Z6097 u64 64) u128 128),(R u43 Z2212 43),(R u43 Z2212 43)⟩,Z2973⟩,⟨⟨(R u86 Z292 86),(R (R Z4404 u23 23) u87 87),(R u86 Z292 86),(R u86 Z292 86)⟩,⟨(R Z1437 u27 27),Z5312,(R Z1437 u27 27),(R Z1437 u27 27)⟩,⟨(R (R Z2458 u16 16) u64 64),(R (R Z7021 u64 64) u128 128),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,Z3202⟩,⟨⟨(R Z693 u16 16),(R (R Z4919 u76 76) u78 78),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u107 Z1828 107),(R (R Z5550 u23 23) u87 87),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨Z2646,(R Z7377 u16 16),Z2646,Z2646⟩,Z3496⟩,⟨⟨Z994,(R Z5056 u76 76),Z994,Z994⟩,⟨Z1995,(R Z5677 u27 27),Z1995,Z1995⟩,⟨Z2789,Z7675,Z2789,Z2789⟩,Z3759⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4124 u78 78),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1309,(R Z5192 u78 78),Z1309,Z1309⟩,⟨(R u43 Z2248 43),(R Z6739 u30 30),(R u43 Z2248 43),(R u43 Z2248 43)⟩,(R u43 Z3002 43)⟩,⟨⟨(R u8 Z363 8),(R Z4486 u27 27),(R u8 Z363 8),(R u8 Z363 8)⟩,⟨(R u29 Z1588 29),Z5347,(R u29 Z1588 29),(R u29 Z1588 29)⟩,⟨(R u113 Z2510 113),(R Z7139 u30 30),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3252⟩,⟨⟨Z764,(R (R (R Z4970 u23 23) u76 76) u87 87),Z764,Z764⟩,⟨Z1875,(R (R Z5570 u23 23) u87 87),Z1875,Z1875⟩,⟨Z2673,(R (R Z7422 u64 64) u128 128),Z2673,Z2673⟩,Z3560⟩,⟨⟨Z1016,(R Z5078 u78 78),Z1016,Z1016⟩,⟨Z2043,Z5756,Z2043,Z2043⟩,⟨(R Z2836 u87 87),(R (R Z7735 u30 30) u92 92),(R Z2836 u87 87),(R Z2836 u87 87)⟩,Z3800⟩⟩,⟨⟨⟨Z141,(R Z4186 u78 78),Z141,Z141⟩,⟨Z1343,(R Z5235 u27 27),Z1343,Z1343⟩,⟨(R u109 Z2317 109),(R Z6840 u92 92),(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3067⟩,⟨⟨Z460,Z4614,Z460,Z460⟩,⟨(R (R (R Z1651 u16 16) u30 30) u64 64),Z5395,(R (R (R Z1651 u16 16) u30 30) u64 64),(R (R (R Z1651 u16 16) u30 30) u64 64)⟩,⟨(R u49 Z2527 49),(R (R Z7248 u30 30) u92 92),(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3373⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z4992 u27 27) u76 76),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u109 Z1930 109),(R Z5593 u27 27),(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R u113 Z2714 113),(R (R Z7485 u64 64) u128 128),(R u113 Z2714 113),(R u113 Z2714 113)⟩,Z3619⟩,⟨⟨(R (R Z1065 u22 22) u23 23),(R (R Z5115 u27 27) u78 78),(R (R Z1065 u22 22) u23 23),(R (R Z1065 u22 22) u23 23)⟩,⟨Z2060,Z5779,Z2060,Z2060⟩,⟨(R Z2865 u64 64),(R Z7789 u30 30),(R Z2865 u64 64),(R Z2865 u64 64)⟩,Z3842⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3881,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u86 Z1141 86),(R Z5155 u78 78),(R u86 Z1141 86),(R u86 Z1141 86)⟩,⟨(R Z2098 u72 72),Z5836,(R Z2098 u72 72),(R Z2098 u72 72)⟩,(R u113 Z2921 113)⟩,⟨⟨(R u65 Z231 65),(R (R Z4369 u23 23) u87 87),(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1424,Z5282,Z1424,Z1424⟩,⟨(R u109 Z2363 109),(R (R Z6958 u64 64) u128 128),(R u109 Z2363 109),(R u109 Z2363 109)⟩,(R u109 Z3139 109)⟩,⟨⟨Z589,(R (R Z4904 u76 76) u78 78),Z589,Z589⟩,⟨(R Z1756 u42 42),(R (R (R Z5527 u23 23) u27 27) u87 87),(R Z1756 u42 42),(R Z1756 u42 42)⟩,⟨(R u113 Z2603 113),(R (R (R Z7353 u16 16) u30 30) u92 92),(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3458⟩,⟨⟨Z970,(R Z5032 u76 76),Z970,Z970⟩,⟨Z1981,Z5644,Z1981,Z1981⟩,⟨Z2771,(R (R Z7622 u64 64) u128 128),Z2771,Z2771⟩,Z3679⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4072 u76 76),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1245,(R Z5175 u78 78),Z1245,Z1245⟩,⟨(R u43 Z2217 43),(R (R (R Z6289 u16 16) u64 64) u128 128),(R u43 Z2217 43),(R u43 Z2217 43)⟩,Z2979⟩,⟨⟨(R u8 Z309 8),(R (R Z4414 u23 23) u87 87),(R u8 Z309 8),(R u8 Z309 8)⟩,⟨(R (R u29 Z1490 29) u30 30),(R (R Z5331 u23 23) u87 87),(R (R u29 Z1490 29) u30 30),(R (R u29 Z1490 29) u30 30)⟩,⟨(R (R Z2482 u108 108) u128 128),(R (R Z7030 u64 64) u128 128),(R (R Z2482 u108 108) u128 128),(R (R Z2482 u108 108) u128 128)⟩,(R Z3207 u128 128)⟩,⟨⟨(R (R Z697 u16 16) u30 30),(R Z4933 u76 76),(R (R Z697 u16 16) u30 30),(R (R Z697 u16 16) u30 30)⟩,⟨Z1850,(R (R Z5556 u23 23) u87 87),Z1850,Z1850⟩,⟨Z2651,(R Z7386 u16 16),Z2651,Z2651⟩,Z3503⟩,⟨⟨Z998,(R (R Z5061 u27 27) u78 78),Z998,Z998⟩,⟨Z2018,(R Z5684 u27 27),Z2018,Z2018⟩,⟨Z2804,(R (R Z7681 u64 64) u128 128),Z2804,Z2804⟩,Z3763⟩⟩,⟨⟨⟨Z88,(R (R (R Z4135 u23 23) u78 78) u87 87),Z88,Z88⟩,⟨Z1316,Z5207,Z1316,Z1316⟩,⟨(R u43 Z2252 43),Z6779,(R u43 Z2252 43),(R u43 Z2252 43)⟩,(R u43 Z3016 43)⟩,⟨⟨(R u8 Z372 8),(R Z4508 u27 27),(R u8 Z372 8),(R u8 Z372 8)⟩,⟨Z1617,(R Z5353 u27 27),Z1617,Z1617⟩,⟨(R u113 Z2514 113),(R (R Z7169 u64 64) u128 128),(R u113 Z2514 113),(R u113 Z2514 113)⟩,(R Z3261 u128 128)⟩,⟨⟨Z775,(R (R (R Z4975 u23 23) u76 76) u87 87),Z775,Z775⟩,⟨(R Z1884 u108 108),(R (R Z5579 u23 23) u87 87),(R Z1884 u108 108),(R Z1884 u108 108)⟩,⟨Z2677,(R Z7434 u92 92),Z2677,Z2677⟩,Z3582⟩,⟨⟨Z1022,(R Z5087 u78 78),Z1022,Z1022⟩,⟨Z2048,Z5760,Z2048,Z2048⟩,⟨Z2841,(R (R (R Z7747 u64 64) u92 92) u128 128),Z2841,Z2841⟩,Z3816⟩⟩,⟨⟨⟨Z161,(R (R Z4199 u23 23) u87 87),Z161,Z161⟩,⟨Z1353,Z5242,Z1353,Z1353⟩,⟨(R u109 Z2325 109),(R (R (R Z6847 u64 64) u92 92) u128 128),(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3076⟩,⟨⟨(R u106 Z495 106),Z4636,(R u106 Z495 106),(R u106 Z495 106)⟩,⟨Z1665,Z5413,Z1665,Z1665⟩,⟨(R u113 Z2549 113),(R (R (R Z7264 u30 30) u64 64) u128 128),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3394⟩,⟨⟨Z883,(R (R Z4997 u27 27) u76 76),Z883,Z883⟩,⟨Z1953,Z5608,Z1953,Z1953⟩,⟨(R u113 Z2725 113),Z7507,(R u113 Z2725 113),(R u113 Z2725 113)⟩,Z3635⟩,⟨⟨(R u86 Z1123 86),(R Z5122 u78 78),(R u86 Z1123 86),(R u86 Z1123 86)⟩,⟨(R u8 Z2065 8),Z5786,(R u8 Z2065 8),(R u8 Z2065 8)⟩,⟨Z2870,(R (R (R Z7796 u30 30) u64 64) u128 128),Z2870,Z2870⟩,Z3859⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3885,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u86 Z1145 86),(R Z5161 u78 78),(R u86 Z1145 86),(R u86 Z1145 86)⟩,⟨(R u45 (R u43 Z2113 43) 45),Z5849,(R u45 (R u43 Z2113 43) 45),(R u45 (R u43 Z2113 43) 45)⟩,(R u113 Z2937 113)⟩,⟨⟨(R u65 Z239 65),(R (R (R Z4374 u23 23) u27 27) u87 87),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1428,Z5290,Z1428,Z1428⟩,⟨(R u45 (R u43 Z2395 43) 45),(R (R Z6991 u64 64) u128 128),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,Z3158⟩,⟨⟨(R u45 Z622 45),(R (R (R Z4909 u27 27) u76 76) u78 78),(R u45 Z622 45),(R u45 Z622 45)⟩,⟨(R u106 Z1774 106),(R (R (R Z5531 u23 23) u27 27) u87 87),(R u106 Z1774 106),(R u106 Z1774 106)⟩,⟨(R u113 Z2613 113),(R (R (R (R Z7361 u16 16) u64 64) u92 92) u128 128),(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3464⟩,⟨⟨(R Z985 u87 87),(R Z5047 u76 76),(R Z985 u87 87),(R Z985 u87 87)⟩,⟨Z1987,Z5652,Z1987,Z1987⟩,⟨(R u86 Z2775 86),(R Z7647 u92 92),(R u86 Z2775 86),(R u86 Z2775 86)⟩,Z3688⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4088 u76 76),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1283,(R Z5184 u78 78),Z1283,Z1283⟩,⟨(R u43 Z2224 43),(R Z6581 u30 30),(R u43 Z2224 43),(R u43 Z2224 43)⟩,(R u106 Z2986 106)⟩,⟨⟨(R (R Z349 u72 72) u87 87),(R (R Z4420 u23 23) u87 87),(R (R Z349 u72 72) u87 87),(R (R Z349 u72 72) u87 87)⟩,⟨Z1558,(R (R Z5336 u23 23) u87 87),Z1558,Z1558⟩,⟨(R u49 Z2491 49),(R (R Z7059 u16 16) u30 30),(R u49 Z2491 49),(R u49 Z2491 49)⟩,Z3211⟩,⟨⟨(R Z748 u16 16),(R Z4939 u76 76),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1861,(R (R Z5561 u23 23) u87 87),Z1861,Z1861⟩,⟨Z2663,(R (R (R Z7396 u16 16) u64 64) u128 128),Z2663,Z2663⟩,Z3521⟩,⟨⟨Z1002,(R Z5066 u78 78),Z1002,Z1002⟩,⟨Z2025,(R Z5691 u27 27),Z2025,Z2025⟩,⟨Z2816,(R Z7695 u92 92),Z2816,Z2816⟩,Z3769⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4150 u78 78),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1323,(R (R Z5226 u23 23) u87 87),Z1323,Z1323⟩,⟨(R u45 Z2306 45),(R (R Z6792 u64 64) u128 128),(R u45 Z2306 45),(R u45 Z2306 45)⟩,(R u107 Z3035 107)⟩,⟨⟨(R u1 Z414 1),Z4580,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R Z1623 u87 87),Z5374,(R Z1623 u87 87),(R Z1623 u87 87)⟩,⟨(R u113 Z2518 113),(R Z7192 u92 92),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3318⟩,⟨⟨(R (R (R Z825 u72 72) u76 76) u78 78),(R (R Z4979 u27 27) u76 76),(R (R (R Z825 u72 72) u76 76) u78 78),(R (R (R Z825 u72 72) u76 76) u78 78)⟩,⟨(R Z1889 u108 108),(R (R Z5583 u23 23) u87 87),(R Z1889 u108 108),(R Z1889 u108 108)⟩,⟨Z2681,(R (R Z7444 u30 30) u92 92),Z2681,Z2681⟩,Z3595⟩,⟨⟨Z1031,(R (R (R Z5106 u23 23) u78 78) u87 87),Z1031,Z1031⟩,⟨Z2052,Z5765,Z2052,Z2052⟩,⟨Z2847,(R (R (R Z7765 u64 64) u92 92) u128 128),Z2847,Z2847⟩,Z3823⟩⟩,⟨⟨⟨(R Z190 u72 72),Z4218,(R Z190 u72 72),(R Z190 u72 72)⟩,⟨(R Z1357 u92 92),Z5246,(R Z1357 u92 92),(R Z1357 u92 92)⟩,⟨Z2329,(R (R Z6873 u64 64) u128 128),Z2329,Z2329⟩,(R (R (R Z3101 u92 92) u108 108) u128 128)⟩,⟨⟨(R u43 Z519 43),Z4656,(R u43 Z519 43),(R u43 Z519 43)⟩,⟨(R (R Z1676 u92 92) u128 128),(R (R Z5512 u23 23) u87 87),(R (R Z1676 u92 92) u128 128),(R (R Z1676 u92 92) u128 128)⟩,⟨(R u113 Z2553 113),(R (R Z7291 u64 64) u128 128),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3418⟩,⟨⟨(R Z908 u22 22),(R Z5012 u76 76),(R Z908 u22 22),(R Z908 u22 22)⟩,⟨Z1962,Z5613,Z1962,Z1962⟩,⟨Z2745,(R Z7526 u92 92),Z2745,Z2745⟩,Z3652⟩,⟨⟨(R u86 Z1127 86),(R (R Z5128 u27 27) u78 78),(R u86 Z1127 86),(R u86 Z1127 86)⟩,⟨(R u8 Z2069 8),Z5792,(R u8 Z2069 8),(R u8 Z2069 8)⟩,⟨Z2878,(R (R Z7826 u64 64) u128 128),Z2878,Z2878⟩,Z3863⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R Z4049 u76 76) u78 78),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u8 Z1218 8),(R Z5165 u78 78),(R u8 Z1218 8),(R u8 Z1218 8)⟩,⟨(R (R u106 (R Z2203 u105 105) 106) u108 108),Z5867,(R (R u106 (R Z2203 u105 105) 106) u108 108),(R (R u106 (R Z2203 u105 105) 106) u108 108)⟩,Z2953⟩,⟨⟨(R u8 Z258 8),(R (R Z4384 u23 23) u87 87),(R u8 Z258 8),(R u8 Z258 8)⟩,⟨Z1432,Z5304,Z1432,Z1432⟩,⟨(R u109 (R u107 Z2421 107) 109),(R (R (R Z7000 u64 64) u92 92) u128 128),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,(R (R Z3182 u30 30) u64 64)⟩,⟨⟨(R u109 Z657 109),(R (R Z4914 u76 76) u78 78),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨(R u43 Z1789 43),(R (R Z5546 u23 23) u87 87),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨Z2626,(R (R Z7368 u16 16) u30 30),Z2626,Z2626⟩,Z3489⟩,⟨⟨Z990,(R Z5051 u76 76),Z990,Z990⟩,⟨Z1991,(R Z5667 u27 27),Z1991,Z1991⟩,⟨(R u86 Z2779 86),(R (R Z7666 u64 64) u128 128),(R u86 Z2779 86),(R u86 Z2779 86)⟩,Z3739⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4108 u76 76),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1304,(R Z5188 u78 78),Z1304,Z1304⟩,⟨(R u107 Z2239 107),(R Z6721 u92 92),(R u107 Z2239 107),(R u107 Z2239 107)⟩,(R u106 Z2991 106)⟩,⟨⟨(R u8 Z356 8),Z4468,(R u8 Z356 8),(R u8 Z356 8)⟩,⟨Z1572,(R Z5340 u27 27),Z1572,Z1572⟩,⟨(R u113 Z2506 113),(R (R Z7117 u64 64) u128 128),(R u113 Z2506 113),(R u113 Z2506 113)⟩,(R Z3236 u64 64)⟩,⟨⟨Z753,(R Z4949 u76 76),Z753,Z753⟩,⟨Z1866,(R (R Z5565 u23 23) u87 87),Z1866,Z1866⟩,⟨Z2668,(R Z7402 u30 30),Z2668,Z2668⟩,Z3546⟩,⟨⟨Z1006,(R Z5071 u78 78),Z1006,Z1006⟩,⟨Z2034,(R Z5705 u27 27),Z2034,Z2034⟩,⟨Z2827,(R (R Z7711 u64 64) u128 128),Z2827,Z2827⟩,Z3793⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4172 u78 78),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1338,(R (R Z5231 u23 23) u87 87),Z1338,Z1338⟩,⟨(R u45 Z2311 45),Z6824,(R u45 Z2311 45),(R u45 Z2311 45)⟩,(R u107 Z3044 107)⟩,⟨⟨(R u65 Z446 65),Z4592,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R (R Z1646 u16 16) u30 30),Z5382,(R (R Z1646 u16 16) u30 30),(R (R Z1646 u16 16) u30 30)⟩,⟨(R u49 Z2523 49),(R (R Z7237 u64 64) u128 128),(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3335⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z4987 u76 76),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1913,(R Z5588 u27 27),Z1913,Z1913⟩,⟨(R u49 Z2694 49),(R Z7456 u30 30),(R u49 Z2694 49),(R u49 Z2694 49)⟩,Z3615⟩,⟨⟨(R Z1039 u92 92),(R (R (R Z5111 u23 23) u78 78) u87 87),(R Z1039 u92 92),(R Z1039 u92 92)⟩,⟨(R u8 Z2056 8),Z5770,(R u8 Z2056 8),(R u8 Z2056 8)⟩,⟨Z2856,(R (R (R Z7775 u30 30) u64 64) u128 128),Z2856,Z2856⟩,Z3829⟩⟩,⟨⟨⟨(R u1 Z195 1),Z4236,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1403,(R Z5253 u27 27),Z1403,Z1403⟩,⟨(R u45 Z2337 45),(R Z6891 u92 92),(R u45 Z2337 45),(R u45 Z2337 45)⟩,Z3105⟩,⟨⟨(R u107 Z557 107),Z4700,(R u107 Z557 107),(R u107 Z557 107)⟩,⟨(R u49 (R u1 Z1694 1) 49),(R (R Z5517 u23 23) u87 87),(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨(R u113 Z2557 113),(R (R Z7311 u16 16) u30 30),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3436⟩,⟨⟨(R u86 Z926 86),(R Z5017 u76 76),(R u86 Z926 86),(R u86 Z926 86)⟩,⟨Z1967,Z5621,Z1967,Z1967⟩,⟨(R Z2757 u22 22),(R (R Z7551 u64 64) u128 128),(R Z2757 u22 22),(R Z2757 u22 22)⟩,Z3658⟩,⟨⟨(R u86 Z1132 86),(R (R Z5133 u27 27) u78 78),(R u86 Z1132 86),(R u86 Z1132 86)⟩,⟨Z2080,Z5813,Z2080,Z2080⟩,⟨(R Z2887 u128 128),(R (R Z7836 u64 64) u128 128),(R Z2887 u128 128),(R Z2887 u128 128)⟩,Z3873⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30415 ok30415)
