import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1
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
private def s38799 : Store4 := (node (node (node (node (node (node (lf 77978150488493595035746308) (lf 3482023) (lf 1062957276547874884) (lf 77978150488493595035746308)) (node (lf 59927477755949) (lf 7822284270745919422504) (lf 59927477755949) (lf 59927477755949)) (node (lf 132506252353743) (lf 114359947386960) (lf 132506252353743) (lf 132506252353743)) (node (lf 62129856913457) (lf 87970862727188) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 13624254603) (lf 810740302842593320) (lf 13624254603) (lf 13624254603)) (node (lf 64325524299813) (lf 9371954890327439704108) (lf 64325524299813) (lf 64325524299813)) (node (lf 1117015867454554312) (lf 129756532932668) (lf 1117015867454554312) (lf 1117015867454554312)) (node (lf 8523817079) (lf 1098968479770247204) (lf 8523817079) (lf 8523817079))) (node (node (lf 10671546503) (lf 1144021520621748288) (lf 10671546503) (lf 10671546503)) (node (lf 12953575583) (lf 9372026958916594040896) (lf 12953575583) (lf 12953575583)) (node (lf 1925283) (lf 101164196954120) (lf 1925283) (lf 1925283)) (node (lf 115457101795695841518534718) (lf 765702099828031524) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 125906229502117) (lf 9297933719155262193694) (lf 125906229502117) (lf 125906229502117)) (node (lf 128106595147973) (lf 950340894631034892) (lf 128106595147973) (lf 128106595147973)) (node (lf 132506789159081) (lf 1044912086343614476) (lf 132506789159081) (lf 132506789159081)) (node (lf 3244349) (lf 1062942977795948586) (lf 3244349) (lf 3244349)))) (node (node (node (lf 1089541) (lf 3219847) (lf 13959299132) (lf 1089541)) (node (lf 3288686631) (lf 9298113868637915480104) (lf 3288686631) (lf 3288686631)) (node (lf 64327135043605) (lf 1004410480049553444) (lf 64327135043605) (lf 64327135043605)) (node (lf 1085498367919587536) (lf 8560027921910960783380) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 2080497671) (lf 954857689941966892) (lf 2080497671) (lf 2080497671)) (node (lf 1098977826827436180) (lf 8855337974269622157364) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 1826971) (lf 15570108499) (lf 1826971) (lf 1826971)) (node (lf 1693419988130267224) (lf 12349341744) (lf 1693419988130267224) (lf 1693419988130267224))) (node (node (lf 1812111373) (lf 1008922877850550356) (lf 1812111373) (lf 1812111373)) (node (lf 12953567392) (lf 8265096221399022469198) (lf 12953567392) (lf 12953567392)) (node (lf 15638241445) (lf 8560145008904202862600) (lf 15638241445) (lf 15638241445)) (node (lf 3211529) (lf 801730897652367396) (lf 3211529) (lf 3211529))) (node (node (lf 1384489) (lf 9150449838557864919070) (lf 1384489) (lf 1384489)) (node (lf 614411) (lf 1062965519932293132) (lf 614411) (lf 614411)) (node (lf 16040943819) (lf 8560145011103226118156) (lf 16040943819) (lf 16040943819)) (node (lf 3293511) (lf 114360618450986) (lf 3293511) (lf 3293511)))) (node (node (node (lf 11074183301) (lf 774706000279396382) (lf 114362363281476) (lf 11074183301)) (node (lf 7449600039) (lf 8855247897879028072492) (lf 7449600039) (lf 7449600039)) (node (lf 12618104422856315781190) (lf 1071979318270083114) (lf 12618104422856315781190) (lf 12618104422856315781190)) (node (lf 68727597867109) (lf 9932505108) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 14027071629) (lf 954870335466537012) (lf 14027071629) (lf 14027071629)) (node (lf 136351858458792) (lf 9298167918430513791028) (lf 136351858458792) (lf 136351858458792)) (node (lf 778271) (lf 8707493781512778776584) (lf 778271) (lf 778271)) (node (lf 17114833147) (lf 104464342564924) (lf 17114833147) (lf 17114833147))) (node (node (lf 105014166282383) (lf 1135030262339436640) (lf 105014166282383) (lf 105014166282383)) (node (lf 1026937276696404162) (lf 9298239993616737894484) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 16040911015) (lf 747685508469276684) (lf 16040911015) (lf 16040911015)) (node (lf 3359007) (lf 127554355527716) (lf 3359007) (lf 3359007))) (node (node (lf 101716168335497) (lf 9298113863140357341214) (lf 101716168335497) (lf 101716168335497)) (node (lf 1495254454881517580) (lf 14161133582) (lf 1495254454881517580) (lf 1495254454881517580)) (node (lf 132507057823917) (lf 666610814203101198) (lf 132507057823917) (lf 132507057823917)) (node (lf 3391829) (lf 127550328635440) (lf 3391829) (lf 3391829)))) (node (node (node (lf 7305658333200028598407) (lf 1008893184392323102) (lf 134156391448686) (lf 7305658333200028598407)) (node (lf 11216124835161333661736) (lf 9150485875051465343020) (lf 11216124835161333661736) (lf 11216124835161333661736)) (node (lf 6510288981) (lf 129756532932656) (lf 6510288981) (lf 6510288981)) (node (lf 139104933028053) (lf 7674728321559367811092) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 7748434236364146507923) (lf 954868685058244672) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 8389140541) (lf 8265069192104676802624) (lf 8389140541) (lf 8389140541)) (node (lf 1013431976446263456) (lf 6272631650169745866760) (lf 1013431976446263456) (lf 1013431976446263456)) (node (lf 1711436586065690684) (lf 1098992669026058320) (lf 1711436586065690684) (lf 1711436586065690684))) (node (node (lf 1351843) (lf 7379454321087469649950) (lf 1351843) (lf 1351843)) (node (lf 1646665) (lf 1004379691844468744) (lf 1646665) (lf 1646665)) (node (lf 108807751488355205487591464) (lf 6272640659568023879692) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (node (lf 3211569) (lf 12349390886) (lf 3211569) (lf 3211569))) (node (node (lf 1053936882281627786) (lf 7822194198753371848744) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 8781650092566125265038) (lf 122606687879206) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 132507192090831) (lf 93468018163726) (lf 132507192090831) (lf 132507192090831)) (node (lf 3440993) (lf 15570108464) (lf 3440993) (lf 3440993))))) (node (node (node (node (lf 1335429) (lf 3228021) (lf 13960151120) (lf 1335429)) (node (lf 59926403915789) (lf 9298023796645367906344) (lf 59926403915789) (lf 59926403915789)) (node (lf 15101206729) (lf 130852622024787) (lf 15101206729) (lf 15101206729)) (node (lf 62129454063665) (lf 882793497827508244) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 13624500363) (lf 954870334661230632) (lf 13624500363) (lf 13624500363)) (node (lf 101716973740197) (lf 9298276000423524368428) (lf 101716973740197) (lf 101716973740197)) (node (lf 679963) (lf 1728572) (lf 679963) (lf 679963)) (node (lf 974951) (lf 91270203015206) (lf 974951) (lf 974951))) (node (node (lf 18791202836) (lf 1080973874818842696) (lf 18791202836) (lf 18791202836)) (node (lf 139650863194270) (lf 8265069196502723313736) (lf 139650863194270) (lf 139650863194270)) (node (lf 1876069) (lf 936823494652854280) (lf 1876069) (lf 1876069)) (node (lf 1148555359906676926) (lf 8560054952304818077732) (lf 1148555359906676926) (lf 1148555359906676926))) (node (node (lf 8412526037914533249156) (lf 7600869293167915466782) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 128106595131529) (lf 122606285062156) (lf 128106595131529) (lf 128106595131529)) (node (lf 8855486620552901755048) (lf 101164465487884) (lf 8855486620552901755048) (lf 8855486620552901755048)) (node (lf 3408193) (lf 855777391849996330) (lf 3408193) (lf 3408193)))) (node (node (node (lf 4630585349) (lf 3441021) (lf 15972810812) (lf 4630585349)) (node (lf 4228259879) (lf 9298167911833444024360) (lf 4228259879) (lf 4228259879)) (node (lf 12544308434414017740820) (lf 1071979317867429924) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 1990771) (lf 828753600833699860) (lf 1990771) (lf 1990771))) (node (node (lf 10671480967) (lf 1080971124496269356) (lf 10671480967) (lf 10671480967)) (node (lf 1396180759832051750) (lf 8265069185507607035956) (lf 1396180759832051750) (lf 1396180759832051750)) (node (lf 2056395) (lf 1099008065611399276) (lf 2056395) (lf 2056395)) (node (lf 136904835801273) (lf 114359947362352) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 156132396138508) (lf 1135023662652096547) (lf 156132396138508) (lf 156132396138508)) (node (lf 581699) (lf 9371900865823608832078) (lf 581699) (lf 581699)) (node (lf 16443547845) (lf 127552476479496) (lf 16443547845) (lf 16443547845)) (node (lf 3375385) (lf 1044936279626416164) (lf 3375385) (lf 3375385))) (node (node (lf 26940786663433) (lf 8265042151815214858270) (lf 26940786663433) (lf 26940786663433)) (node (lf 1053955576127045770) (lf 14966423564) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 1941613) (lf 8707745985290935238668) (lf 1941613) (lf 1941613)) (node (lf 3457353) (lf 130853293113386) (lf 3457353) (lf 3457353)))) (node (node (node (lf 1105927) (lf 810734797835231262) (lf 130855037943876) (lf 1105927)) (node (lf 11142328850567661961254) (lf 7379562415175108132908) (lf 11142328850567661961254) (lf 11142328850567661961254)) (node (lf 2023641) (lf 12348710960) (lf 2023641) (lf 2023641)) (node (lf 68727329300533) (lf 97866467393556) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 114358739894408) (lf 1008913530995081268) (lf 114358739894408) (lf 114358739894408)) (node (lf 12819259547) (lf 9372026952319524274228) (lf 12819259547) (lf 12819259547)) (node (lf 1826975) (lf 81372987424776) (lf 1826975) (lf 1826975)) (node (lf 17114816755) (lf 936853186835775550) (lf 17114816755) (lf 17114816755))) (node (node (lf 8191210140627843104910) (lf 1144037461594194016) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 1026937276495052932) (lf 9372081013107238862932) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 1908841) (lf 1062937482385784844) (lf 1908841) (lf 1908841)) (node (lf 3490079) (lf 765703200144965670) (lf 3490079) (lf 3490079))) (node (node (lf 128105521160357) (lf 9298167906335885885470) (lf 128105521160357) (lf 128105521160357)) (node (lf 100949364644900102929465414) (lf 1004392886789505044) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 1080994218402152620) (lf 87970460073998) (lf 1080994218402152620) (lf 1080994218402152620)) (node (lf 3539285) (lf 491568) (lf 3539285) (lf 3539285)))) (node (node (node (lf 4899282953) (lf 1080950779503992862) (lf 4899282953) (lf 4899282953)) (node (lf 12148170899) (lf 8855364991469339918380) (lf 12148170899) (lf 12148170899)) (node (lf 6510288969) (lf 1728560) (lf 6510288969) (lf 6510288969)) (node (lf 136905641074869) (lf 130851816718356) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 434197) (lf 1008911880586788928) (lf 434197) (lf 434197)) (node (lf 11658900736126696718380) (lf 9371873836529263165504) (lf 11658900736126696718380) (lf 11658900736126696718380)) (node (lf 942187) (lf 8560027915313891016712) (lf 942187) (lf 942187)) (node (lf 139104664527069) (lf 15570567272) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 1351717) (lf 8855193846986918133790) (lf 1351717) (lf 1351717)) (node (lf 44535120453641) (lf 122606285029384) (lf 44535120453641) (lf 44535120453641)) (node (lf 132506789404841) (lf 765688906493804556) (lf 132506789404841) (lf 132506789404841)) (node (lf 3326257) (lf 8781505954281794551846) (lf 3326257) (lf 3326257))) (node (node (lf 26941055131661) (lf 9297933724652820332584) (lf 26941055131661) (lf 26941055131661)) (node (lf 6510223439) (lf 10738196528) (lf 6510223439) (lf 6510223439)) (node (lf 140203773485263) (lf 801718803024461838) (lf 140203773485263) (lf 140203773485263)) (node (lf 3539297) (lf 16375513136) (lf 3539297) (lf 3539297))))) (node (node (node (node (lf 1335431) (lf 3375481) (lf 1044939574134423612) (lf 1335431)) (node (lf 130303739125901) (lf 9150485872852442087464) (lf 130303739125901) (lf 130303739125901)) (node (lf 696403) (lf 1310803) (lf 696403) (lf 696403)) (node (lf 13577312605488242360368) (lf 1098966279941685268) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 106507) (lf 1116999921246863400) (lf 106507) (lf 106507)) (node (lf 134702322573477) (lf 7822284277342989189172) (lf 134702322573477) (lf 134702322573477)) (node (lf 12765696389844098957338) (lf 1062965523690389572) (lf 12765696389844098957338) (lf 12765696389844098957338)) (node (lf 17114783987) (lf 11141382182) (lf 17114783987) (lf 17114783987))) (node (node (lf 253979) (lf 954876383787122766) (lf 253979) (lf 253979)) (node (lf 175926223028284) (lf 9298113886230101524552) (lf 175926223028284) (lf 175926223028284)) (node (lf 7315693637) (lf 1044936277747367944) (lf 7315693637) (lf 7315693637)) (node (lf 3195139) (lf 90163980402724) (lf 3195139) (lf 3195139))) (node (node (lf 319495) (lf 9150395795362336374814) (lf 319495) (lf 319495)) (node (lf 7969930299079227113608) (lf 1004393985764278284) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 7449976939) (lf 1071957875780075532) (lf 7449976939) (lf 7449976939)) (node (lf 3522881) (lf 1062942977796046890) (lf 3522881) (lf 3522881)))) (node (node (node (lf 4630814725) (lf 3383707) (lf 8781532989073698357310) (lf 4630814725)) (node (lf 7449600049) (lf 9372026945722454507560) (lf 7449600049) (lf 7449600049)) (node (lf 8117540287063797563540) (lf 122606686961702) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 16846332147) (lf 765693303735009300) (lf 16846332147) (lf 16846332147))) (node (node (lf 9597722761) (lf 864790088797028387) (lf 9597722761) (lf 9597722761)) (node (lf 1396180759832051750) (lf 9371873829932193398836) (lf 1396180759832051750) (lf 1396180759832051750)) (node (lf 15101305045) (lf 15972810835) (lf 15101305045) (lf 15101305045)) (node (lf 9187586568371679461560) (lf 1310768) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 1302559) (lf 1144030866671910996) (lf 1302559) (lf 1302559)) (node (lf 1663171) (lf 9371954909019137376334) (lf 1663171) (lf 1663171)) (node (lf 7047274535) (lf 7010402336126691033100) (lf 7047274535) (lf 7047274535)) (node (lf 3490073) (lf 882795691481989156) (lf 3490073) (lf 3490073))) (node (node (lf 57727649128485) (lf 9371846796239801221150) (lf 57727649128485) (lf 57727649128485)) (node (lf 7315480589) (lf 1004396184921784334) (lf 7315480589) (lf 7315480589)) (node (lf 7584194605) (lf 8707908114877520871436) (lf 7584194605) (lf 7584194605)) (node (lf 3539277) (lf 12348522544) (lf 3539277) (lf 3539277)))) (node (node (node (lf 4764852231) (lf 864780749256523806) (lf 129756331606096) (lf 4764852231)) (node (lf 7583703085) (lf 8855301941074556616748) (lf 7583703085) (lf 7583703085)) (node (lf 1728663) (lf 104459175182384) (lf 1728663) (lf 1728663)) (node (lf 112434676543674628493180980) (lf 1098979474081218580) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 1204243) (lf 1135006070465912884) (lf 1204243) (lf 1204243)) (node (lf 137451705614506) (lf 7600959383852160712768) (lf 137451705614506) (lf 137451705614506)) (node (lf 193520556818520) (lf 87970057420808) (lf 193520556818520) (lf 193520556818520)) (node (lf 2056427) (lf 12751994942) (lf 2056427) (lf 2056427))) (node (node (lf 15100813471) (lf 1135039060579942512) (lf 15100813471) (lf 15100813471)) (node (lf 4899528711) (lf 9298276029010826690656) (lf 4899528711) (lf 4899528711)) (node (lf 66528037642341) (lf 6272631652368769122316) (lf 66528037642341) (lf 66528037642341)) (node (lf 3227941) (lf 855775192826642470) (lf 3227941) (lf 3227941))) (node (node (lf 1044936279962468516) (lf 9372026940224896368670) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 100949364644899552838074382) (lf 116008409333780) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 1957999) (lf 1062937482520002574) (lf 1957999) (lf 1957999)) (node (lf 3490135) (lf 936856480001851440) (lf 3490135) (lf 3490135)))) (node (node (node (lf 110512261111943) (lf 1116999920575774750) (lf 110512261111943) (lf 110512261111943)) (node (lf 1482805) (lf 8265096202707324796972) (lf 1482805) (lf 1482805)) (node (lf 729161) (lf 129756533555308) (lf 729161) (lf 729161)) (node (lf 134705544077493) (lf 801730904363253796) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 117110136283283) (lf 1080969474624847936) (lf 117110136283283) (lf 117110136283283)) (node (lf 8523358271) (lf 9298113881832055013440) (lf 8523358271) (lf 8523358271)) (node (lf 1990885) (lf 8560036922513145774088) (lf 1990885) (lf 1990885)) (node (lf 139105000063196) (lf 16375873652) (lf 139105000063196) (lf 139105000063196))) (node (node (lf 88255274414891845003001860) (lf 6641602572536254922782) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 57729259970569) (lf 116007603929096) (lf 57729259970569) (lf 57729259970569)) (node (lf 136905372803301) (lf 8707628891700623392780) (lf 136905372803301) (lf 136905372803301)) (node (lf 3309875) (lf 114360350015526) (lf 3309875) (lf 3309875))) (node (node (lf 59926403964965) (lf 7822230227550390878248) (lf 59926403964965) (lf 59926403964965)) (node (lf 62128917192783) (lf 10738098236) (lf 62128917192783) (lf 62128917192783)) (node (lf 1080995317913796814) (lf 9529950222) (lf 1080995317913796814) (lf 1080995317913796814)) (node (lf 3342691) (lf 11945869362) (lf 3342691) (lf 3342691))))) (node (node (node (node (lf 1597579) (lf 3473785) (lf 1062957271447273532) (lf 1597579)) (node (lf 1062944631225090188) (lf 9150512894450206359592) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 1728707) (lf 116009482977316) (lf 1728707) (lf 1728707)) (node (lf 132507192074449) (lf 828752501322055700) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 11610988677) (lf 864785690951942188) (lf 11610988677) (lf 11610988677)) (node (lf 134702322458773) (lf 9298023803242437673012) (lf 134702322458773) (lf 134702322458773)) (node (lf 2056413) (lf 1062972121565462608) (lf 2056413) (lf 2056413)) (node (lf 13872496543863466164312) (lf 936842191719497770) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 10671579275) (lf 1144027568137027662) (lf 10671579275) (lf 10671579275)) (node (lf 106115691389089) (lf 9371954905720602493000) (lf 106115691389089) (lf 106115691389089)) (node (lf 6778560549) (lf 936823494652952584) (lf 6778560549) (lf 6778560549)) (node (lf 3350935) (lf 1044925280483147812) (lf 3350935) (lf 3350935))) (node (node (lf 126455112851618) (lf 7600923336363444011038) (lf 126455112851618) (lf 126455112851618)) (node (lf 8560262142083443753096) (lf 116010825908236) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 16846266603) (lf 1044912086343712780) (lf 16846266603) (lf 16846266603)) (node (lf 3260741) (lf 7674728333653995716650) (lf 3260741) (lf 3260741)))) (node (node (node (lf 13221568645) (lf 3506559) (lf 8781713133058793504830) (lf 13221568645)) (node (lf 7449436199) (lf 7379508371979579588652) (lf 7449436199) (lf 7449436199)) (node (lf 729159) (lf 14966636582) (lf 729159) (lf 729159)) (node (lf 9224480056519836713138) (lf 81367887380500) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 14026924169) (lf 927848737702264884) (lf 14026924169) (lf 14026924169)) (node (lf 136902151184553) (lf 9298113875234985246772) (lf 136902151184553) (lf 136902151184553)) (node (lf 1826911) (lf 6272523563778688778248) (lf 1826911) (lf 1826911)) (node (lf 8523849851) (lf 114361558630480) (lf 8523849851) (lf 8523849851))) (node (node (lf 10551960982613777399822) (lf 1080987068958376032) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 125908377215173) (lf 9150593983432754987092) (lf 125908377215173) (lf 125908377215173)) (node (lf 15638257863) (lf 7010429357724455305228) (lf 15638257863) (lf 15638257863)) (node (lf 3440925) (lf 1098968476816998436) (lf 3440925) (lf 3440925))) (node (node (lf 10920940892388331929608) (lf 9298086841542593069086) (lf 10920940892388331929608) (lf 10920940892388331929608)) (node (lf 7315431437) (lf 1004410478573158414) (lf 7315431437) (lf 7315431437)) (node (lf 139104396091627) (lf 130851279847436) (lf 139104396091627) (lf 139104396091627)) (node (lf 3457359) (lf 1507376) (lf 3457359) (lf 3457359)))) (node (node (node (lf 13355786375) (lf 927831144039825438) (lf 129757942218856) (lf 13355786375)) (node (lf 35737416605737) (lf 7600959372857044434988) (lf 35737416605737) (lf 35737416605737)) (node (lf 1630359) (lf 122608700391472) (lf 1630359) (lf 1630359)) (node (lf 139104664576213) (lf 1098959680723976212) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 10403094675) (lf 1144021519816441908) (lf 10403094675) (lf 10403094675)) (node (lf 1126004372394033306) (lf 9150485886046581620800) (lf 1126004372394033306) (lf 1126004372394033306)) (node (lf 1013431976714764496) (lf 1044923083607834632) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 68727732019261) (lf 13154648132) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 303139) (lf 1144052856904466556) (lf 303139) (lf 303139)) (node (lf 13490512007) (lf 9372063014101892137072) (lf 13490512007) (lf 13490512007)) (node (lf 62129453998121) (lf 7674584201973245181964) (lf 62129453998121) (lf 62129453998121)) (node (lf 3424553) (lf 11140464678) (lf 3424553) (lf 3424553))) (node (node (lf 1400875) (lf 6641602578033813061672) (lf 1400875) (lf 1400875)) (node (lf 131405532684431) (lf 1098994317488193556) (lf 131405532684431) (lf 131405532684431)) (node (lf 8523735147) (lf 738668408241160206) (lf 8523735147) (lf 8523735147)) (node (lf 3440987) (lf 1044949469739221040) (lf 3440987) (lf 3440987)))) (node (node (node (lf 900812293645844612) (lf 1135014319085289502) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 29140480991253) (lf 9371900847131911159852) (lf 29140480991253) (lf 29140480991253)) (node (lf 16711885013) (lf 1827000) (lf 16711885013) (lf 16711885013)) (node (lf 9150688575524852891828) (lf 882795697656070180) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 116560313360530) (lf 1135012670153392192) (lf 116560313360530) (lf 116560313360530)) (node (lf 516127) (lf 9298167925027583557696) (lf 516127) (lf 516127)) (node (lf 1990887) (lf 7231889363602151653384) (lf 1990887) (lf 1990887)) (node (lf 14093884496544902529118) (lf 747687702123823140) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 125905692598437) (lf 7822194193255813709854) (lf 125905692598437) (lf 125905692598437)) (node (lf 99135754527523827993837576) (lf 1071979315988381704) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 136904835899561) (lf 76969840869388) (lf 136904835899561) (lf 136904835899561)) (node (lf 3408183) (lf 93462515286058) (lf 3408183) (lf 3408183))) (node (node (lf 33538393350181) (lf 9297969753449839362088) (lf 33538393350181) (lf 33538393350181)) (node (lf 62128917192777) (lf 104464342835262) (lf 62128917192777) (lf 62128917192777)) (node (lf 1974385) (lf 130851414065166) (lf 1974385) (lf 1974385)) (node (lf 3285391) (lf 134152767569980) (lf 3285391) (lf 3285391)))))) (node (node (node (node (node (lf 1106053) (lf 3506545) (lf 13154844740) (lf 1106053)) (node (lf 59926672416781) (lf 8265006128515753967656) (lf 59926672416781) (lf 59926672416781)) (node (lf 15101206735) (lf 129753110380627) (lf 15101206735) (lf 15101206735)) (node (lf 62129856716849) (lf 801728704534691860) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 11476787339) (lf 864783498371137576) (lf 11476787339) (lf 11476787339)) (node (lf 64325524299797) (lf 9150666019036560490540) (lf 64325524299797) (lf 64325524299797)) (node (lf 778315) (lf 129757338239036) (lf 778315) (lf 778315)) (node (lf 991351) (lf 11007164452) (lf 991351) (lf 991351))) (node (node (lf 86871553228934) (lf 927851487487967304) (lf 86871553228934) (lf 86871553228934)) (node (lf 17114341567) (lf 9298276011418640646208) (lf 17114341567) (lf 17114341567)) (node (lf 1990851) (lf 74770817613832) (lf 1990851) (lf 1990851)) (node (lf 140204310388927) (lf 765702100633337892) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 6641602578041397330052) (lf 9371720695450234617886) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 128106595147913) (lf 1004384090159480844) (lf 128106595147913) (lf 128106595147913)) (node (lf 136904835670185) (lf 1062926485121531916) (lf 136904835670185) (lf 136904835670185)) (node (lf 3277117) (lf 11408900138) (lf 3277117) (lf 3277117)))) (node (node (node (lf 872488965) (lf 3375485) (lf 15570108476) (lf 872488965)) (node (lf 4228259883) (lf 9371900844932887904296) (lf 4228259883) (lf 4228259883)) (node (lf 12544308436063486623812) (lf 936838888017231908) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 132507124990160) (lf 9002749779680795328532) (lf 132507124990160) (lf 132507124990160))) (node (node (lf 5301854223) (lf 954870334929666092) (lf 5301854223) (lf 5301854223)) (node (lf 1098979476296204436) (lf 9298059832039456702516) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 1728715) (lf 15570108511) (lf 1728715) (lf 1728715)) (node (lf 136905775456441) (lf 10737909808) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 4093861909) (lf 1080980471888609364) (lf 4093861909) (lf 4093861909)) (node (lf 106115624272032) (lf 8855392031758801862734) (lf 106115624272032) (lf 106115624272032)) (node (lf 16443613413) (lf 8707745983091911983112) (lf 16443613413) (lf 16443613413)) (node (lf 3227913) (lf 9002812838871671652388) (lf 3227913) (lf 3227913))) (node (node (lf 26940786663461) (lf 9298023791147809767454) (lf 26940786663461) (lf 26940786663461)) (node (lf 5302214667) (lf 1071979316256817164) (lf 5302214667) (lf 5302214667)) (node (lf 16040943787) (lf 8707718963693170966540) (lf 16040943787) (lf 16040943787)) (node (lf 3342663) (lf 8707908131370195288106) (lf 3342663) (lf 3342663)))) (node (node (node (lf 13221666949) (lf 774708756708950046) (lf 127556503011396) (lf 13221666949)) (node (lf 7449403407) (lf 9150395803058917769260) (lf 7449403407) (lf 7449403407)) (node (lf 1777875) (lf 1099000916034355242) (lf 1777875) (lf 1777875)) (node (lf 68727597867093) (lf 828760197903564820) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 14027071625) (lf 1008905279020367907) (lf 14027071625) (lf 14027071625)) (node (lf 136352328261800) (lf 9371954894725486215220) (lf 136352328261800) (lf 136352328261800)) (node (lf 1843423) (lf 76974940848136) (lf 1843423) (lf 1843423)) (node (lf 16980599027) (lf 129753110380604) (lf 16980599027) (lf 16980599027))) (node (node (lf 105014032031895) (lf 1135030259721961539) (lf 105014032031895) (lf 105014032031895)) (node (lf 954873085387358340) (lf 9372026969911710318676) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 16577781927) (lf 765699906978791436) (lf 16577781927) (lf 16577781927)) (node (lf 3408159) (lf 129753378816036) (lf 3408159) (lf 3408159))) (node (node (lf 128105521160359) (lf 9371900839435329765406) (lf 128105521160359) (lf 128105521160359)) (node (lf 1495254455284170764) (lf 14966439950) (lf 1495254455284170764) (lf 1495254455284170764)) (node (lf 139104396091565) (lf 7010429358823966933006) (lf 139104396091565) (lf 139104396091565)) (node (lf 3424597) (lf 129749620326448) (lf 3424597) (lf 3424597)))) (node (node (node (lf 1122313) (lf 1008895937332641822) (lf 1122313) (lf 1122313)) (node (lf 1466419) (lf 9298059827641410191404) (lf 1466419) (lf 1466419)) (node (lf 5973385289) (lf 130856044576816) (lf 5973385289) (lf 5973385289)) (node (lf 139104933028021) (lf 107762072190996) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 1220629) (lf 954868679756505152) (lf 1220629) (lf 1220629)) (node (lf 4094074925) (lf 8855365002464456196160) (lf 4094074925) (lf 4094074925)) (node (lf 843877) (lf 738665108900970504) (lf 843877) (lf 843877)) (node (lf 14020088513050675347516) (lf 13959954512) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 1368227) (lf 7600815249972386922526) (lf 1368227) (lf 1368227)) (node (lf 44535120453701) (lf 1004380791356112904) (lf 44535120453701) (lf 44535120453701)) (node (lf 108807751488355205353373736) (lf 747674507178983436) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (node (lf 3244337) (lf 855775192826740774) (lf 3244337) (lf 3244337))) (node (node (lf 1417261) (lf 8264916056523206393896) (lf 1417261) (lf 1417261)) (node (lf 8781650092016033906830) (lf 122606956314666) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 140203907735783) (lf 78069352497166) (lf 140203907735783) (lf 140203907735783)) (node (lf 3473761) (lf 1099008059235991600) (lf 3473761) (lf 3473761))))) (node (node (node (node (lf 1597573) (lf 3277173) (lf 15570763880) (lf 1597573)) (node (lf 59927477723149) (lf 9371810772940340330536) (lf 59927477723149) (lf 59927477723149)) (node (lf 16174948553) (lf 130856850292846) (lf 16174948553) (lf 16174948553)) (node (lf 13577312605488510992464) (lf 936836693356052500) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 7453250302387237781643) (lf 1008913530189774888) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 101716973740181) (lf 9372062976718496792620) (lf 101716973740181) (lf 101716973740181)) (node (lf 1007691) (lf 1826876) (lf 1007691) (lf 1007691)) (node (lf 16712130803) (lf 855775199403425830) (lf 16712130803) (lf 16712130803))) (node (node (lf 153937533632520) (lf 1117002671837872200) (lf 153937533632520) (lf 153937533632520)) (node (lf 1581121) (lf 8855365006862502707272) (lf 1581121) (lf 1581121)) (node (lf 7315726437) (lf 1044909887320358920) (lf 7315726437) (lf 7315726437)) (node (lf 1148553160883421374) (lf 8707628904894762926116) (lf 1148553160883421374) (lf 1148553160883421374))) (node (node (lf 8412526040113556504708) (lf 7822230222052832739358) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 128107132035209) (lf 950349690724188172) (lf 128107132035209) (lf 128107132035209)) (node (lf 9150634525732254580904) (lf 882806691430170636) (lf 9150634525732254580904) (lf 9150634525732254580904)) (node (lf 3440961) (lf 882798990016872490) (lf 3440961) (lf 3440961)))) (node (node (node (lf 2483134469) (lf 3506557) (lf 16375513148) (lf 2483134469)) (node (lf 3288653839) (lf 9371954888128416448552) (lf 3288653839) (lf 3288653839)) (node (lf 134704738771093) (lf 14966620196) (lf 134704738771093) (lf 134704738771093)) (node (lf 8255348851) (lf 747678906030800916) (lf 8255348851) (lf 8255348851))) (node (node (lf 13892706439) (lf 1135001675037114412) (lf 13892706439) (lf 13892706439)) (node (lf 170432221659186) (lf 8855364995867386429492) (lf 170432221659186) (lf 170432221659186)) (node (lf 1663131) (lf 1099008066416705644) (lf 1663131) (lf 1663131)) (node (lf 1121531563521933528) (lf 127554087092272) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 156134677889044) (lf 1135023665269669972) (lf 156134677889044) (lf 156134677889044)) (node (lf 614467) (lf 8855446074954330406990) (lf 614467) (lf 614467)) (node (lf 16443547813) (lf 129751499767816) (lf 16443547813) (lf 16443547813)) (node (lf 3408153) (lf 1098979475154960420) (lf 3408153) (lf 3408153))) (node (node (lf 57727649128487) (lf 8855337962174994251806) (lf 57727649128487) (lf 57727649128487)) (node (lf 7315529803) (lf 122606285078542) (lf 7315529803) (lf 7315529803)) (node (lf 8389501035) (lf 107761535320076) (lf 8389501035) (lf 8389501035)) (node (lf 3375437) (lf 134151828045866) (lf 3375437) (lf 3375437)))) (node (node (node (lf 1006706695) (lf 810737553727979550) (lf 134153572876356) (lf 1006706695)) (node (lf 11142328850567661928462) (lf 7600923344060025405484) (lf 11142328850567661928462) (lf 11142328850567661928462)) (node (lf 1777815) (lf 14966784048) (lf 1777815) (lf 1777815)) (node (lf 68727329169461) (lf 101165002358804) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 114359947870348) (lf 1116991674574110772) (lf 114359947870348) (lf 114359947870348)) (node (lf 12819194011) (lf 9298276004821570879540) (lf 12819194011) (lf 12819194011)) (node (lf 1843297) (lf 738678308946083848) (lf 1843297) (lf 1843297)) (node (lf 17114816747) (lf 1044939577892864062) (lf 17114816747) (lf 17114816747))) (node (node (lf 8191210140627843072142) (lf 1144037459110920259) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 1630279) (lf 9150666047623862812768) (lf 1630279) (lf 1630279)) (node (lf 66528037642343) (lf 1098966279404814348) (lf 66528037642343) (lf 66528037642343)) (node (lf 3522847) (lf 93469628776486) (lf 3522847) (lf 3522847))) (node (node (lf 128104447385737) (lf 9371954882630858309662) (lf 128104447385737) (lf 128104447385737)) (node (lf 100948774286038799349235726) (lf 1004396185324437524) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 1135039063399415980) (lf 855771899660582926) (lf 1135039063399415980) (lf 1135039063399415980)) (node (lf 3359063) (lf 882809985133166640) (lf 3359063) (lf 3359063)))) (node (node (node (lf 9740205152082650513412) (lf 1080950779504255006) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 16308936883) (lf 9150512896649229615148) (lf 16308936883) (lf 16308936883)) (node (lf 8120967257) (lf 1826864) (lf 8120967257) (lf 8120967257)) (node (lf 139104664461525) (lf 134150351650836) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 696341) (lf 1008911876090257472) (lf 696341) (lf 696341)) (node (lf 1564735) (lf 8265096213702441074752) (lf 1564735) (lf 1564735)) (node (lf 106994141370981130044981282) (lf 90169080578056) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 1139548161054703836) (lf 1099008062188847212) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 88253503491431971867082756) (lf 9150341752166807830558) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 57729259986953) (lf 1004392885984198664) (lf 57729259986953) (lf 57729259986953)) (node (lf 136904835915977) (lf 7010528436916257636364) (lf 136904835915977) (lf 136904835915977)) (node (lf 3162419) (lf 104464745218086) (lf 3162419) (lf 3162419))) (node (node (lf 59926672416811) (lf 9371720700947792756776) (lf 59926672416811) (lf 59926672416811)) (node (lf 7583965263) (lf 14966587440) (lf 7583965263) (lf 7583965263)) (node (lf 140203773452495) (lf 936849887092932622) (lf 140203773452495) (lf 140203773452495)) (node (lf 3162467) (lf 101167015624754) (lf 3162467) (lf 3162467))))) (node (node (node (node (lf 1597575) (lf 3408249) (lf 12751192124) (lf 1597575)) (node (lf 130303739076749) (lf 9298059825442386935848) (lf 130303739076749) (lf 130303739076749)) (node (lf 942163) (lf 1826976) (lf 942163) (lf 942163)) (node (lf 13577312604388730732592) (lf 10738630676) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 106501) (lf 810742501865848876) (lf 106501) (lf 106501)) (node (lf 101716973625493) (lf 8265006135112823734324) (lf 101716973625493) (lf 101716973625493)) (node (lf 1827037) (lf 1062972120760156228) (lf 1827037) (lf 1827037)) (node (lf 17114783975) (lf 93469226172458) (lf 17114783975) (lf 17114783975))) (node (node (lf 221203) (lf 1008919579315667022) (lf 221203) (lf 221203)) (node (lf 1441187619047702576) (lf 9371900862525073948744) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 7315693605) (lf 12349145096) (lf 7315693605) (lf 7315693605)) (node (lf 3285391) (lf 855774093315014692) (lf 3285391) (lf 3285391))) (node (node (lf 843815) (lf 9297969747952281223198) (lf 843815) (lf 843815)) (node (lf 8560226109437932765320) (lf 116007872364556) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 8255299691) (lf 12349177868) (lf 8255299691) (lf 8255299691)) (node (lf 3547567) (lf 1071950177185005610) (lf 3547567) (lf 3547567)))) (node (node (node (lf 9463472261) (lf 3408255) (lf 8560226103384309628990) (lf 9463472261)) (node (lf 7449485327) (lf 9298275998224501112872) (lf 7449485327) (lf 7449485327)) (node (lf 9003002018649834406036) (lf 116009617293350) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 16443662515) (lf 7674611227969055965204) (lf 16443662515) (lf 16443662515))) (node (node (lf 10805698701) (lf 864790095440904244) (lf 10805698701) (lf 10805698701)) (node (lf 106115288703145) (lf 8265096207105371308084) (lf 106115288703145) (lf 106115288703145)) (node (lf 16980386013) (lf 15973736558) (lf 16980386013) (lf 16980386013)) (node (lf 1121531562716496056) (lf 97867272781874) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 1288081172555055118) (lf 1080987063388209187) (lf 1288081172555055118) (lf 1288081172555055118)) (node (lf 1613893) (lf 9298239990318203011150) (lf 1613893) (lf 1613893)) (node (lf 6912794663) (lf 6051198665889813790732) (lf 6912794663) (lf 6912794663)) (node (lf 3522841) (lf 936838887815741476) (lf 3522841) (lf 3522841))) (node (node (lf 57727112224777) (lf 7822347315643144585246) (lf 57727112224777) (lf 57727112224777)) (node (lf 7315529797) (lf 116008006582286) (lf 7315529797) (lf 7315529797)) (node (lf 8389501029) (lf 127552744914956) (lf 8389501029) (lf 8389501029)) (node (lf 3359055) (lf 104465953177648) (lf 3359055) (lf 3359055)))) (node (node (node (lf 9597689991) (lf 878307491057238046) (lf 9003083079038570184784) (lf 9597689991)) (node (lf 4362477609) (lf 9150449846254446313516) (lf 4362477609) (lf 4362477609)) (node (lf 1827015) (lf 104459980488752) (lf 1827015) (lf 1827015)) (node (lf 139104933028083) (lf 12349243412) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 3422724115) (lf 1144013269854748707) (lf 3422724115) (lf 3422724115)) (node (lf 137451705614490) (lf 7822320312737077985344) (lf 137451705614490) (lf 137451705614490)) (node (lf 123709890961569) (lf 855771899257929736) (lf 123709890961569) (lf 123709890961569)) (node (lf 2072701) (lf 936856485370658884) (lf 2072701) (lf 2072701))) (node (node (lf 123708011454623) (lf 1144046259834699888) (lf 123708011454623) (lf 123708011454623)) (node (lf 98531217785703672605851654) (lf 9372063005305799114848) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 66527500738601) (lf 738667307924226060) (lf 66527500738601) (lf 66527500738601)) (node (lf 3260709) (lf 882796790993518630) (lf 3260709) (lf 3260709))) (node (node (lf 1044928033423917192) (lf 9298275992726942973982) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 131405666967695) (lf 1062965520469164052) (lf 131405666967695) (lf 131405666967695)) (node (lf 69826572574799) (lf 1071944681774759950) (lf 69826572574799) (lf 69826572574799)) (node (lf 3539287) (lf 1044942872669356080) (lf 3539287) (lf 3539287)))) (node (node (node (lf 11342520453) (lf 1134993975837745182) (lf 11342520453) (lf 11342520453)) (node (lf 33538661834789) (lf 8855392013067104190508) (lf 33538661834789) (lf 33538661834789)) (node (lf 991321) (lf 134154580066420) (lf 991321) (lf 991321)) (node (lf 9298276040563618513108) (lf 101166076919844) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 117110136283269) (lf 1080971125838446656) (lf 117110136283269) (lf 117110136283269)) (node (lf 4362592287) (lf 9371900858127027437632) (lf 4362592287) (lf 4362592287)) (node (lf 1876163) (lf 91268592222216) (lf 1876163) (lf 1876163)) (node (lf 1139548161054703836) (lf 6272640672762163413028) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 88255274414894044026257412) (lf 7084324430306089467934) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 57729796874249) (lf 122604673695752) (lf 57729796874249) (lf 57729796874249)) (node (lf 132506789388489) (lf 8781415867995595816972) (lf 132506789388489) (lf 132506789388489)) (node (lf 3326259) (lf 127554489745446) (lf 3326259) (lf 3326259))) (node (node (lf 33538124898317) (lf 8264952085320225423400) (lf 33538124898317) (lf 33538124898317)) (node (lf 6510223433) (lf 14161281084) (lf 6510223433) (lf 6510223433)) (node (lf 1144046262788374734) (lf 8781505941087655018510) (lf 1144046262788374734) (lf 1144046262788374734)) (node (lf 3309929) (lf 127555295051826) (lf 3309929) (lf 3309929))))) (node (node (node (node (lf 1335443) (lf 3506553) (lf 13153894460) (lf 1335443)) (node (lf 129753983303820) (lf 9371873823335123632168) (lf 129753983303820) (lf 129753983303820)) (node (lf 1990867) (lf 122606552743972) (lf 1990867) (lf 1990867)) (node (lf 132507057856721) (lf 738671706776043540) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 94567463469188) (lf 878307491996762156) (lf 94567463469188) (lf 94567463469188)) (node (lf 828761849185206420) (lf 9371810779537410097204) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 1810587) (lf 1071979320820219984) (lf 1810587) (lf 1810587)) (node (lf 1693419988264583256) (lf 1062942981286101034) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 1302683) (lf 1008922871206674467) (lf 1302683) (lf 1302683)) (node (lf 106115624272032) (lf 9298239987019668127816) (lf 106115624272032) (lf 106115624272032)) (node (lf 15906709733) (lf 1044909887320457224) (lf 15906709733) (lf 15906709733)) (node (lf 3514795) (lf 1062939679261065252) (lf 3514795) (lf 3514795))) (node (node (lf 1035920284480454790) (lf 7822284265248361283614) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 1663051) (lf 116007872462860) (lf 1663051) (lf 1663051)) (node (lf 15906726091) (lf 1062926485121630220) (lf 15906726091) (lf 15906726091)) (node (lf 3293509) (lf 8560172049193664806954) (lf 3293509) (lf 3293509)))) (node (node (node (lf 10000375941) (lf 3539327) (lf 134153170223166) (lf 10000375941)) (node (lf 4228210703) (lf 7600869300864496861228) (lf 4228210703) (lf 4228210703)) (node (lf 974937) (lf 122606955397162) (lf 974937) (lf 974937)) (node (lf 2007157) (lf 855765297221992468) (lf 2007157) (lf 2007157))) (node (node (lf 14027071631) (lf 954862082686615587) (lf 14027071631) (lf 14027071631)) (node (lf 105565532881064) (lf 9371900851529957670964) (lf 105565532881064) (lf 105565532881064)) (node (lf 794719) (lf 630578717843881992) (lf 794719) (lf 794719)) (node (lf 8389615723) (lf 127555698163816) (lf 8389615723) (lf 8389615723))) (node (node (lf 105014166282395) (lf 1117015863829921888) (lf 105014166282395) (lf 105014166282395)) (node (lf 117111478853765) (lf 9298167936022699835476) (lf 117111478853765) (lf 117111478853765)) (node (lf 15638257831) (lf 8707529812508821061644) (lf 15638257831) (lf 15638257831)) (node (lf 3473693) (lf 11006345252) (lf 3473693) (lf 3473693))) (node (node (lf 101716168335525) (lf 8265096195010743402526) (lf 101716168335525) (lf 101716168335525)) (node (lf 1495254455284219972) (lf 1004417075643023374) (lf 1495254455284219972) (lf 1495254455284219972)) (node (lf 132507057873069) (lf 134149814779916) (lf 132507057873069) (lf 132507057873069)) (node (lf 3490127) (lf 104457765879856) (lf 3490127) (lf 3490127)))) (node (node (node (lf 11208351879) (lf 927848736225869854) (lf 130857453863016) (lf 11208351879)) (node (lf 62125695672361) (lf 7822320301741961707564) (lf 62125695672361) (lf 62125695672361)) (node (lf 2023575) (lf 114354779979824) (lf 2023575) (lf 2023575)) (node (lf 139104664576181) (lf 9932603412) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 12013707411) (lf 900827140743299136) (lf 12013707411) (lf 12013707411)) (node (lf 4362575925) (lf 9298059838636526469184) (lf 4362575925) (lf 4362575925)) (node (lf 8302034753247350751392) (lf 1062937482117349384) (lf 8302034753247350751392) (lf 8302034753247350751392)) (node (lf 68727329366077) (lf 1044949473497514064) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 319523) (lf 6346436652957855711262) (lf 319523) (lf 319523)) (node (lf 15503843527) (lf 9372081028500401651824) (lf 15503843527) (lf 15503843527)) (node (lf 66527500509225) (lf 8560027917512914272268) (lf 66527500509225) (lf 66527500509225)) (node (lf 3244331) (lf 855785095410728998) (lf 3244331) (lf 3244331))) (node (node (lf 10994736873683535806474) (lf 7084324435803647606824) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 8781650092566125297862) (lf 14161182740) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 8523735143) (lf 747675607495917582) (lf 8523735143) (lf 8523735143)) (node (lf 3318163) (lf 1062963868517138480) (lf 3318163) (lf 3318163)))) (node (node (node (lf 9597722763) (lf 1144021518340046878) (lf 9597722763) (lf 9597722763)) (node (lf 64324987412517) (lf 8855446056262632734764) (lf 64324987412517) (lf 64324987412517)) (node (lf 15101272265) (lf 122608297689148) (lf 15101272265) (lf 15101272265)) (node (lf 9298262528114529304756) (lf 936838893184614436) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 954862087049461892) (lf 1135012667535679552) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 1040447) (lf 9371954901322555981888) (lf 1040447) (lf 1040447)) (node (lf 1892547) (lf 7674611221371986198536) (lf 1892547) (lf 1892547)) (node (lf 14093884496544902398014) (lf 7674593222366639472676) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 99517145063557) (lf 8264916051025648255006) (lf 99517145063557) (lf 99517145063557)) (node (lf 99135754527527676485877768) (lf 14966390792) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 128108474212521) (lf 855760899175481356) (lf 128108474212521) (lf 128108474212521)) (node (lf 3424567) (lf 882798990016774186) (lf 3424567) (lf 3424567))) (node (node (lf 26941055082509) (lf 9371756729744811786280) (lf 26941055082509) (lf 26941055082509)) (node (lf 123709085573321) (lf 107762877620292) (lf 123709085573321) (lf 123709085573321)) (node (lf 62129856946281) (lf 134149948997646) (lf 62129856946281) (lf 62129856946281)) (node (lf 3375473) (lf 1507388) (lf 3375473) (lf 3375473)))))) (node (node (node (node (node (lf 1138821) (lf 3178869) (lf 1062963873617641552) (lf 1138821)) (node (lf 33538124849165) (lf 8855301938875533361192) (lf 33538124849165) (lf 33538124849165)) (node (lf 16174948559) (lf 129756533358700) (lf 16174948559) (lf 16174948559)) (node (lf 62129722695729) (lf 101165808386068) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 13624270987) (lf 900827139132686376) (lf 13624270987) (lf 13624270987)) (node (lf 64324987297813) (lf 9298239971626505338924) (lf 64324987297813) (lf 64324987297813)) (node (lf 680011) (lf 130856044576828) (lf 680011) (lf 680011)) (node (lf 974963) (lf 91270202916902) (lf 974963) (lf 974963))) (node (node (lf 18790645768) (lf 954873085252239432) (lf 18790645768) (lf 18790645768)) (node (lf 140200686117023) (lf 9372062987713613070400) (lf 140200686117023) (lf 140200686117023)) (node (lf 1990819) (lf 855758700152225800) (lf 1990819) (lf 1990819)) (node (lf 1148555360443678942) (lf 7231889378995314442276) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 8412526040113757855906) (lf 7084360459103108497438) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 128107132035269) (lf 87970326142988) (lf 128107132035269) (lf 128107132035269)) (node (lf 9150666052579048063176) (lf 1098955282677366796) (lf 9150666052579048063176) (lf 9150666052579048063176)) (node (lf 3350935) (lf 101166478753834) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1409359877) (lf 3391869) (lf 1099008059235991612) (lf 1409359877)) (node (lf 3288686607) (lf 8855446054063609479208) (lf 3288686607) (lf 3288686607)) (node (lf 12544182333624451366932) (lf 1004417077119418404) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 132507124957392) (lf 90169885884436) (lf 132507124957392) (lf 132507124957392))) (node (node (lf 10671480971) (lf 1008900885470511148) (lf 10671480971) (lf 10671480971)) (node (lf 4228276263) (lf 9371846808334429126708) (lf 4228276263) (lf 4228276263)) (node (lf 2056403) (lf 15571083368) (lf 2056403) (lf 2056403)) (node (lf 136905641238713) (lf 104464342564912) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 4093861901) (lf 1117009266760155220) (lf 4093861901) (lf 4093861901)) (node (lf 12953518240) (lf 9150539936938691559502) (lf 12953518240) (lf 12953518240)) (node (lf 15906676933) (lf 107761266884616) (lf 15906676933) (lf 15906676933)) (node (lf 3293449) (lf 97867541135396) (lf 3293449) (lf 3293449))) (node (node (lf 22542605918217) (lf 9371810767442782191646) (lf 22542605918217) (lf 22542605918217)) (node (lf 15772278987) (lf 1098994316951322636) (lf 15772278987) (lf 15772278987)) (node (lf 16846250155) (lf 104463000387596) (lf 16846250155) (lf 16846250155)) (node (lf 3408201) (lf 127554758180906) (lf 3408201) (lf 3408201)))) (node (node (node (lf 13221798021) (lf 774706001822973982) (lf 8781713136357328388164) (lf 13221798021)) (node (lf 7449600015) (lf 9297969755648862617644) (lf 7449600015) (lf 7449600015)) (node (lf 1827033) (lf 14161362986) (lf 1827033) (lf 1827033)) (node (lf 68727597867061) (lf 801722101559345172) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 87970460827784) (lf 1008905283517022260) (lf 87970460827784) (lf 87970460827784)) (node (lf 1116998273120764072) (lf 9150666023434607001652) (lf 1116998273120764072) (lf 1116998273120764072)) (node (lf 1827023) (lf 720654014831771656) (lf 1827023) (lf 1827023)) (node (lf 16980599019) (lf 134151156957244) (lf 16980599019) (lf 16980599019))) (node (node (lf 8191075032088930599054) (lf 1135030264486920288) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 1026930679425286276) (lf 9298276022413756923988) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 15503777959) (lf 87970325856268) (lf 15503777959) (lf 15503777959)) (node (lf 3440927) (lf 134151425392676) (lf 3440927) (lf 3440927))) (node (node (lf 128104447402121) (lf 8855446048566051340318) (lf 128104447402121) (lf 128104447402121)) (node (lf 1695823) (lf 87970863013908) (lf 1695823) (lf 1695823)) (node (lf 139104127590573) (lf 81373390077966) (lf 139104127590573) (lf 139104127590573)) (node (lf 3473749) (lf 130849266171952) (lf 3473749) (lf 3473749)))) (node (node (node (lf 4899020807) (lf 1008893184392585246) (lf 4899020807) (lf 4899020807)) (node (lf 3557187603) (lf 9371846803936382615596) (lf 3557187603) (lf 3557187603)) (node (lf 8120901717) (lf 130856849883184) (lf 8120901717) (lf 8120901717)) (node (lf 136905641205973) (lf 8707800032884510294036) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 172051) (lf 954870336271843392) (lf 172051) (lf 172051)) (node (lf 8389107765) (lf 9150512907644345892928) (lf 8389107765) (lf 8389107765)) (node (lf 876645) (lf 828752500516749320) (lf 876645) (lf 876645)) (node (lf 1711436585663037500) (lf 1062977066146562152) (lf 1711436585663037500) (lf 1711436585663037500))) (node (node (lf 1400995) (lf 7822176178857304195102) (lf 1400995) (lf 1400995)) (node (lf 40136939708425) (lf 87970057707528) (lf 40136939708425) (lf 40136939708425)) (node (lf 136905372803303) (lf 747674507984289804) (lf 136905372803303) (lf 136905372803303)) (node (lf 3260721) (lf 1044926379994873894) (lf 3260721) (lf 3260721))) (node (node (lf 26941055131685) (lf 8855211866882985787432) (lf 26941055131685) (lf 26941055131685)) (node (lf 1712209) (lf 10738098224) (lf 1712209) (lf 1712209)) (node (lf 132507192058063) (lf 855761998687109134) (lf 132507192058063) (lf 132507192058063)) (node (lf 3490145) (lf 15838576688) (lf 3490145) (lf 3490145))))) (node (node (node (node (lf 1138823) (lf 3342709) (lf 15973417070) (lf 1138823)) (node (lf 95119232770189) (lf 7600959370658021179432) (lf 95119232770189) (lf 95119232770189)) (node (lf 16175079633) (lf 134151156957267) (lf 16175079633) (lf 16175079633)) (node (lf 13577312605488510992432) (lf 1062937482922655764) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 1155085) (lf 1080956280485314600) (lf 1155085) (lf 1155085)) (node (lf 134702591025331) (lf 9372080991117006307372) (lf 134702591025331) (lf 134702591025331)) (node (lf 614427) (lf 1071979319612260414) (lf 614427) (lf 614427)) (node (lf 17114800375) (lf 936839992696242214) (lf 17114800375) (lf 17114800375))) (node (node (lf 18791202824) (lf 1135017070347386952) (lf 18791202824) (lf 18791202824)) (node (lf 1441187619047702576) (lf 8265096218100487585864) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 7852597349) (lf 1062924286098276360) (lf 7852597349) (lf 7852597349)) (node (lf 9408965512754617893054) (lf 93469494558756) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 1368103) (lf 8264952079822667284510) (lf 1368103) (lf 1368103)) (node (lf 128107668906121) (lf 1004392886252634124) (lf 128107668906121) (lf 128107668906121)) (node (lf 9150666052579047833768) (lf 936849886958714892) (lf 9150666052579047833768) (lf 9150666052579047833768)) (node (lf 3473729) (lf 936842186350624810) (lf 3473729) (lf 3473729)))) (node (node (node (lf 2483200005) (lf 3539325) (lf 7674728344649111994430) (lf 2483200005)) (node (lf 7449485351) (lf 9150666016837537234984) (lf 7449485351) (lf 7449485351)) (node (lf 134704470204565) (lf 1004396186532397094) (lf 134704470204565) (lf 134704470204565)) (node (lf 7852679219) (lf 7674593213570546450452) (lf 7852679219) (lf 7852679219))) (node (node (lf 13892837519) (lf 1135014320024813612) (lf 13892837519) (lf 13892837519)) (node (lf 170432221560870) (lf 9150512901047276126260) (lf 170432221560870) (lf 170432221560870)) (node (lf 2056347) (lf 15839420524) (lf 2056347) (lf 2056347)) (node (lf 1121531563521933496) (lf 129753110380592) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 156134677889036) (lf 1135023662652096579) (lf 156134677889036) (lf 156134677889036)) (node (lf 1614019) (lf 9150593980134220103758) (lf 1614019) (lf 1614019)) (node (lf 15369543845) (lf 134149546344456) (lf 15369543845) (lf 15369543845)) (node (lf 3424537) (lf 12349374500) (lf 3424537) (lf 3424537))) (node (node (lf 57727112241161) (lf 9150485867354883948574) (lf 57727112241161) (lf 57727112241161)) (node (lf 7315480645) (lf 1004392886386851854) (lf 7315480645) (lf 7315480645)) (node (lf 8389533805) (lf 8560226075896518934540) (lf 8389533805) (lf 8389533805)) (node (lf 3391821) (lf 101167015542832) (lf 3391821) (lf 3391821)))) (node (node (node (lf 2617319431) (lf 810734798842003486) (lf 127557308317776) (lf 2617319431)) (node (lf 3288703017) (lf 7822284272944942678060) (lf 3288703017) (lf 3288703017)) (node (lf 1728711) (lf 14160461872) (lf 1728711) (lf 1728711)) (node (lf 112434676557187077582389300) (lf 855785094202769428) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 114359947870344) (lf 1116999922052169780) (lf 114359947870344) (lf 114359947870344)) (node (lf 16845889707) (lf 9372062981116543303732) (lf 16845889707) (lf 16845889707)) (node (lf 1585320401457315920) (lf 747685508200841224) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 2089211) (lf 1071961175657136190) (lf 2089211) (lf 2089211))) (node (node (lf 8191210140077751713934) (lf 1144037463741677664) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 5302198343) (lf 9298240000213807661152) (lf 5302198343) (lf 5302198343)) (node (lf 66527500755017) (lf 10738565132) (lf 66527500755017) (lf 66527500755017)) (node (lf 3178789) (lf 101166210220070) (lf 3178789) (lf 3178789))) (node (node (lf 128105521160329) (lf 9150666011339979096094) (lf 128105521160329) (lf 128105521160329)) (node (lf 100949364644900102929465358) (lf 116008409235476) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 1135037413930598572) (lf 882793497424855054) (lf 1135037413930598572) (lf 1135037413930598572)) (node (lf 3424599) (lf 936853181466918960) (lf 3424599) (lf 3424599)))) (node (node (node (lf 11342520455) (lf 1080971123556745246) (lf 11342520455) (lf 11342520455)) (node (lf 16308920467) (lf 9298086849239174463532) (lf 16308920467) (lf 16308920467)) (node (lf 794713) (lf 14966734898) (lf 794713) (lf 794713)) (node (lf 139104664461493) (lf 765702107344224292) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 5704687637) (lf 1008913531800387648) (lf 5704687637) (lf 5704687637)) (node (lf 532543) (lf 8855392024062220468288) (lf 532543) (lf 532543)) (node (lf 1892581) (lf 747672308155727880) (lf 1892581) (lf 1892581)) (node (lf 139105000128748) (lf 15839002732) (lf 139105000128748) (lf 139105000128748))) (node (node (lf 88255274414894044227608610) (lf 9297915704756752678942) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 57729796874309) (lf 1004393985495842824) (lf 57729796874309) (lf 57729796874309)) (node (lf 136904835915945) (lf 7231889365801174908940) (lf 136904835915945) (lf 136904835915945)) (node (lf 3227955) (lf 8560172046994641551398) (lf 3227955) (lf 3227955))) (node (node (lf 33538124898341) (lf 7084360464600666636328) (lf 33538124898341) (lf 33538124898341)) (node (lf 53331750412361) (lf 97867272970290) (lf 53331750412361) (lf 53331750412361)) (node (lf 9372026984762366017742) (lf 12349194254) (lf 9372026984762366017742) (lf 9372026984762366017742)) (node (lf 3260771) (lf 1098979476094484530) (lf 3260771) (lf 3260771))))) (node (node (node (node (lf 1204363) (lf 3424633) (lf 936856480001851452) (lf 1204363)) (node (lf 95119165653132) (lf 9371846801737359360040) (lf 95119165653132) (lf 95119165653132)) (node (lf 679955) (lf 1004393987374891044) (lf 679955) (lf 679955)) (node (lf 132507192107241) (lf 738671705970737172) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 368653) (lf 864785690750451747) (lf 368653) (lf 368653)) (node (lf 134702591025317) (lf 8855301945472603127860) (lf 134702591025317) (lf 134702591025317)) (node (lf 1810643) (lf 1098994320709419076) (lf 1810643) (lf 1810643)) (node (lf 1144050661371822310) (lf 93469226270762) (lf 1144050661371822310) (lf 1144050661371822310))) (node (node (lf 221195) (lf 1117005970372755534) (lf 221195) (lf 221195)) (node (lf 175926223028272) (lf 8855446071655795523656) (lf 175926223028272) (lf 175926223028272)) (node (lf 7852564549) (lf 855758700152324104) (lf 7852564549) (lf 7852564549)) (node (lf 3293443) (lf 882795691481890852) (lf 3293443) (lf 3293443))) (node (node (lf 127004935774343) (lf 9371756724247253647390) (lf 127004935774343) (lf 127004935774343)) (node (lf 8560262138234951729288) (lf 122604942131212) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 7449960523) (lf 855760899175579660) (lf 7449960523) (lf 7449960523)) (node (lf 3178821) (lf 11408998442) (lf 3178821) (lf 3178821)))) (node (node (node (lf 10000343173) (lf 3441023) (lf 114361960628286) (lf 10000343173)) (node (lf 4228210727) (lf 9372080988917983051816) (lf 4228210727) (lf 4228210727)) (node (lf 9002984002601856041108) (lf 1004407181648838694) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 16577880243) (lf 93468420816916) (lf 16577880243) (lf 16577880243))) (node (node (lf 14026924173) (lf 864790088998453300) (lf 14026924173) (lf 14026924173)) (node (lf 136902151184565) (lf 8855392017465150701620) (lf 136902151184565) (lf 136902151184565)) (node (lf 16980353237) (lf 16376291444) (lf 16980353237) (lf 16980353237)) (node (lf 1121530463204868280) (lf 12349341756) (lf 1121530463204868280) (lf 1121530463204868280))) (node (node (lf 1288081174635470874) (lf 1080987066810892384) (lf 1288081174635470874) (lf 1288081174635470874)) (node (lf 5704851525) (lf 9372081009808703979598) (lf 5704851525) (lf 5704851525)) (node (lf 16040927463) (lf 666609713886167052) (lf 16040927463) (lf 16040927463)) (node (lf 3375389) (lf 1044925280483246116) (lf 3375389) (lf 3375389))) (node (node (lf 57727649128457) (lf 8265069173412979130398) (lf 57727649128457) (lf 57727649128457)) (node (lf 5436383245) (lf 122605076348942) (lf 5436383245) (lf 5436383245)) (node (lf 8389500973) (lf 9003074034455920082956) (lf 8389500973) (lf 8389500973)) (node (lf 3408207) (lf 127555697705008) (lf 3408207) (lf 3408207)))) (node (node (node (lf 10134560903) (lf 900809546275553310) (lf 130855843250256) (lf 10134560903)) (node (lf 7583703081) (lf 9298023798844391161900) (lf 7583703081) (lf 7583703081)) (node (lf 2023647) (lf 122608297689136) (lf 2023647) (lf 2023647)) (node (lf 136905641320661) (lf 1044916484390223892) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 3422773267) (lf 1144013272338382900) (lf 3422773267) (lf 3422773267)) (node (lf 137451705548954) (lf 8265042170506912530496) (lf 137451705548954) (lf 137451705548954)) (node (lf 123709890896033) (lf 882793497022201864) (lf 123709890896033) (lf 123709890896033)) (node (lf 68727732084845) (lf 1062957274937262148) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 15101075617) (lf 1135043458626453624) (lf 15101075617) (lf 15101075617)) (node (lf 13893181639) (lf 9372081019704308629600) (lf 13893181639) (lf 13893181639)) (node (lf 66528037642313) (lf 738667308729532428) (lf 66528037642313) (lf 66528037642313)) (node (lf 3309861) (lf 936839987327270950) (lf 3309861) (lf 3309861))) (node (node (lf 1044936279962468488) (lf 9372062969021915398174) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 131405532717255) (lf 1062972117538930708) (lf 131405532717255) (lf 131405532717255)) (node (lf 8523751535) (lf 6272631653468280750094) (lf 8523751535) (lf 8523751535)) (node (lf 3359067) (lf 1062957271447273520) (lf 3359067) (lf 3359067)))) (node (node (node (lf 13490004101) (lf 1134996726899245086) (lf 13490004101) (lf 13490004101)) (node (lf 33538661834773) (lf 9150539918246993887276) (lf 33538661834773) (lf 33538661834773)) (node (lf 15101272277) (lf 1507411) (lf 15101272277) (lf 15101272277)) (node (lf 9298276040563618513076) (lf 90170691387428) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 98966046916740) (lf 1116999922857476160) (lf 98966046916740) (lf 98966046916740)) (node (lf 8523358271) (lf 8855446067257749012544) (lf 8523358271) (lf 8523358271)) (node (lf 1876131) (lf 765686706665242632) (lf 1876131) (lf 1876131)) (node (lf 139104597410012) (lf 747687701318516772) (lf 139104597410012) (lf 139104597410012))) (node (node (lf 99517413531813) (lf 7379472335485979164702) (lf 99517413531813) (lf 99517413531813)) (node (lf 99135754527527676485877828) (lf 116007604027400) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 132506789388457) (lf 93467883945996) (lf 132506789388457) (lf 132506789388457)) (node (lf 3391797) (lf 134151559610406) (lf 3391797) (lf 3391797))) (node (node (lf 59927477723179) (lf 8855247895680004816936) (lf 59927477723179) (lf 59927477723179)) (node (lf 7583965257) (lf 14966587452) (lf 7583965257) (lf 7583965257)) (node (lf 1144046262788341966) (lf 104463134605326) (lf 1144046262788341966) (lf 1144046262788341966)) (node (lf 3342697) (lf 134152364916786) (lf 3342697) (lf 3342697))))) (node (node (node (node (lf 1597587) (lf 3539321) (lf 1044949469739221052) (lf 1597587)) (node (lf 1062944631225090188) (lf 8265096200508301541416) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 1728659) (lf 116009483075620) (lf 1728659) (lf 1728659)) (node (lf 1085498367919587536) (lf 7231862348601457147924) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 1171471) (lf 900814494413422636) (lf 1171471) (lf 1171471)) (node (lf 1098979476296319140) (lf 7822320306140008218676) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 1827019) (lf 13959323728) (lf 1827019) (lf 1827019)) (node (lf 13872496543863466164312) (lf 1071950180540858410) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 1269907) (lf 1008922875703066708) (lf 1269907) (lf 1269907)) (node (lf 12953567416) (lf 9372026963314640552008) (lf 12953567416) (lf 12953567416)) (node (lf 16443580645) (lf 9127297032) (lf 16443580645) (lf 16443580645)) (node (lf 3547567) (lf 11006246948) (lf 3547567) (lf 3547567))) (node (node (lf 1035920284480454790) (lf 8265006123018195828766) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 647243) (lf 122604942229516) (lf 647243) (lf 647243)) (node (lf 15906726059) (lf 1098955282677465100) (lf 15906726059) (lf 15906726059)) (node (lf 3342661) (lf 107763548586026) (lf 3342661) (lf 3342661)))) (node (node (node (lf 11074117765) (lf 756691601501478942) (lf 8560226106682844512324) (lf 11074117765)) (node (lf 7449436175) (lf 7822230229749414133804) (lf 7449436175) (lf 7449436175)) (node (lf 974931) (lf 122606955495466) (lf 974931) (lf 974931)) (node (lf 68727597867123) (lf 936830091722620948) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 10805682313) (lf 954862087988478004) (lf 10805682313) (lf 10805682313)) (node (lf 1116998273120764072) (lf 8855446060660679245876) (lf 1116998273120764072) (lf 1116998273120764072)) (node (lf 778319) (lf 828739306377019400) (lf 778319) (lf 778319)) (node (lf 8523833459) (lf 129754721419372) (lf 8523833459) (lf 8523833459))) (node (node (lf 88521357582479) (lf 1117015865977405536) (lf 88521357582479) (lf 88521357582479)) (node (lf 125907571875973) (lf 9371954912317672259668) (lf 125907571875973) (lf 125907571875973)) (node (lf 16577847527) (lf 81373255860236) (lf 16577847527) (lf 16577847527)) (node (lf 3490077) (lf 8560226089090658467876) (lf 3490077) (lf 3490077))) (node (node (lf 92919941079177) (lf 8855392005370522796062) (lf 92919941079177) (lf 92919941079177)) (node (lf 1495239061718728716) (lf 1062972117136277518) (lf 1495239061718728716) (lf 1495239061718728716)) (node (lf 139104127639725) (lf 6051198666989325418510) (lf 139104127639725) (lf 139104127639725)) (node (lf 3539279) (lf 107756703416368) (lf 3539279) (lf 3539279)))) (node (node (node (lf 11208417415) (lf 954852741804097566) (lf 130857722298476) (lf 11208417415)) (node (lf 62126769446957) (lf 8265042159511796252716) (lf 62126769446957) (lf 62126769446957)) (node (lf 9076798002143725928598) (lf 122609505796144) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 134706483601589) (lf 8560145015501272629268) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 12013723795) (lf 927848738507571264) (lf 12013723795) (lf 12013723795)) (node (lf 68723839311925) (lf 9371846814931498893376) (lf 68723839311925) (lf 68723839311925)) (node (lf 1013431976714764448) (lf 10738532360) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 1711436586065756268) (lf 1062963872007028816) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 352291) (lf 6641584558137745408030) (lf 352291) (lf 352291)) (node (lf 13893165191) (lf 9372081032898448162936) (lf 13893165191) (lf 13893165191)) (node (lf 108807751488355205487820840) (lf 8707601870102859120652) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 3440943) (lf 936849888703545382) (lf 3440943) (lf 3440943))) (node (node (lf 11611234443) (lf 7379472340983537303592) (lf 11611234443) (lf 11611234443)) (node (lf 8191291231262545068174) (lf 14966489108) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 8523735119) (lf 765690006005432334) (lf 8523735119) (lf 8523735119)) (node (lf 3375457) (lf 13959299120) (lf 3375457) (lf 3375457)))) (node (node (node (lf 10403029131) (lf 774711505823563816) (lf 10403029131) (lf 10403029131)) (node (lf 64324987412501) (lf 9150593961442522431532) (lf 64324987412501) (lf 64324987412501)) (node (lf 16711950553) (lf 116011630624828) (lf 16711950553) (lf 16711950553)) (node (lf 9298276040562678857908) (lf 1044925284241702948) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 116560313360516) (lf 1135014321366990912) (lf 116560313360516) (lf 116560313360516)) (node (lf 8523341855) (lf 9150666030031676768320) (lf 8523341855) (lf 8523341855)) (node (lf 1990891) (lf 8560054936911655288840) (lf 1990891) (lf 1990891)) (node (lf 14093884496544365527102) (lf 8560036937906308562980) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 125906229469349) (lf 8855211861385427648542) (lf 125906229469349) (lf 125906229469349)) (node (lf 99135754527527676485861384) (lf 950337596096102412) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 136905372803273) (lf 882782497342357516) (lf 136905372803273) (lf 136905372803273)) (node (lf 3506487) (lf 936842186350526506) (lf 3506487) (lf 3506487))) (node (node (lf 59926672416805) (lf 7379562412976084877352) (lf 59926672416805) (lf 59926672416805)) (node (lf 132505178595529) (lf 116011631378500) (lf 132505178595529) (lf 132505178595529)) (node (lf 62129856946225) (lf 738678309751390228) (lf 62129856946225) (lf 62129856946225)) (node (lf 3441009) (lf 12752191550) (lf 3441009) (lf 3441009)))))) (node (node (node (node (node (lf 1204357) (lf 3195253) (lf 1071971072872398928) (lf 1204357)) (node (lf 59927477723173) (lf 9150449844055423057960) (lf 59927477723173) (lf 59927477723173)) (node (lf 132506252353737) (lf 129757338665068) (lf 132506252353737) (lf 132506252353737)) (node (lf 62129722499121) (lf 87970862825492) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 11476885643) (lf 927848736896958504) (lf 11476885643) (lf 11476885643)) (node (lf 11363716799950764785684) (lf 9372026947921477763116) (lf 11363716799950764785684) (lf 11363716799950764785684)) (node (lf 1007699) (lf 134154579509308) (lf 1007699) (lf 1007699)) (node (lf 1040503) (lf 101166211137574) (lf 1040503) (lf 1040503))) (node (node (lf 153937533632520) (lf 1008916280780783688) (lf 153937533632520) (lf 153937533632520)) (node (lf 17114325151) (lf 9372081002112122585152) (lf 17114325151) (lf 17114325151)) (node (lf 8929278100447367282850) (lf 882780298319101960) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 1148555360443547838) (lf 7674611236765148987428) (lf 1148555360443547838) (lf 1148555360443547838))) (node (node (lf 8412490009117514285188) (lf 7379508364282998194206) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 114912455598217) (lf 116009215295500) (lf 114912455598217) (lf 114912455598217)) (node (lf 9150666052579048063144) (lf 9395634188) (lf 9150666052579048063144) (lf 9150666052579048063144)) (node (lf 3375425) (lf 12349423658) (lf 3375425) (lf 3375425)))) (node (node (node (lf 2483101701) (lf 3416479) (lf 15838576700) (lf 2483101701)) (node (lf 7449485355) (lf 9150593959243499175976) (lf 7449485355) (lf 7449485355)) (node (lf 12544308436063486623764) (lf 1044957720103157796) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 132506990739664) (lf 747678905225494548) (lf 132506990739664) (lf 132506990739664))) (node (node (lf 13892706443) (lf 1008913530458210348) (lf 13892706443) (lf 13892706443)) (node (lf 170428463464486) (lf 7822347327737772490804) (lf 170428463464486) (lf 170428463464486)) (node (lf 1728667) (lf 1071986468652433516) (lf 1728667) (lf 1728667)) (node (lf 136905641107641) (lf 107762877497392) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 4093812749) (lf 1117009268907638868) (lf 4093812749) (lf 4093812749)) (node (lf 565315) (lf 9298113889528636407886) (lf 565315) (lf 565315)) (node (lf 15906676901) (lf 114358336749576) (lf 15906676901) (lf 15906676901)) (node (lf 3326217) (lf 101166076100644) (lf 3326217) (lf 3326217))) (node (node (lf 57727112241189) (lf 7822320294045380313118) (lf 57727112241189) (lf 57727112241189)) (node (lf 13893197963) (lf 14161117196) (lf 13893197963) (lf 13893197963)) (node (lf 15772246187) (lf 7674728317161321299980) (lf 15772246187) (lf 15772246187)) (node (lf 3424585) (lf 129753781469226) (lf 3424585) (lf 3424585)))) (node (node (node (lf 7231862348606289805445) (lf 878296495940796446) (lf 129755526299716) (lf 7231862348606289805445)) (node (lf 11142112670088564097038) (lf 9371756731943835041836) (lf 11142112670088564097038) (lf 11142112670088564097038)) (node (lf 1777863) (lf 14966669354) (lf 1777863) (lf 1777863)) (node (lf 66528305913909) (lf 9002812830075578630164) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 936836692953890952) (lf 1008905279020490804) (lf 936836692953890952) (lf 936836692953890952)) (node (lf 12819259563) (lf 9298239976024551850036) (lf 12819259563) (lf 12819259563)) (node (lf 2089183) (lf 6051198663690790535176) (lf 2089183) (lf 2089183)) (node (lf 2072827) (lf 1310780) (lf 2072827) (lf 2072827))) (node (node (lf 8191210140627843104918) (lf 1144037459110920227) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 8412670170696942895236) (lf 9372062998708729348180) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 9076870068535266164902) (lf 87970325954572) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3473695) (lf 765703199339659302) (lf 3473695) (lf 3473695))) (node (node (lf 101716168319113) (lf 9150593953745941037086) (lf 101716168319113) (lf 101716168319113)) (node (lf 61028331806735) (lf 116009215361044) (lf 61028331806735) (lf 61028331806735)) (node (lf 1135039063399416036) (lf 738678309348737038) (lf 1135039063399416036) (lf 1135039063399416036)) (node (lf 3490133) (lf 134148203708464) (lf 3490133) (lf 3490133)))) (node (node (node (lf 2751537157) (lf 1008913529518686238) (lf 2751537157) (lf 2751537157)) (node (lf 11289920812058490978322) (lf 8265069181109560524844) (lf 11289920812058490978322) (lf 11289920812058490978322)) (node (lf 729173) (lf 134154579509296) (lf 729173) (lf 729173)) (node (lf 136905641205941) (lf 114359142055956) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 172037) (lf 1008911876090232867) (lf 172037) (lf 172037)) (node (lf 8389107757) (lf 9298086860234290741312) (lf 8389107757) (lf 8389107757)) (node (lf 942181) (lf 738665109706276872) (lf 942181) (lf 942181)) (node (lf 139105067245805) (lf 1071984265401319528) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 1466531) (lf 8264898036627138740254) (lf 1466531) (lf 1466531)) (node (lf 57729796874311) (lf 87970057805832) (lf 57729796874311) (lf 57729796874311)) (node (lf 132506789404873) (lf 765688905688498188) (lf 132506789404873) (lf 132506789404873)) (node (lf 3309873) (lf 11140562982) (lf 3309873) (lf 3309873))) (node (node (lf 33538393350187) (lf 9150359772062875484200) (lf 33538393350187) (lf 33538393350187)) (node (lf 5436465225) (lf 14161281072) (lf 5436465225) (lf 5436465225)) (node (lf 140203907735759) (lf 9529851918) (lf 140203907735759) (lf 140203907735759)) (node (lf 3514795) (lf 15972810800) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 1204359) (lf 3252619) (lf 16376070260) (lf 1204359)) (node (lf 130303739125925) (lf 7822320299542938452008) (lf 130303739125925) (lf 130303739125925)) (node (lf 1080987069898670280) (lf 134154579869812) (lf 1080987069898670280) (lf 1080987069898670280)) (node (lf 13577312605488510795824) (lf 1071944682177413140) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 3020005387) (lf 1080971124227833896) (lf 3020005387) (lf 3020005387)) (node (lf 99517816152213) (lf 7600923348458071916596) (lf 99517816152213) (lf 99517816152213)) (node (lf 1007643) (lf 14966833214) (lf 1007643) (lf 1007643)) (node (lf 16712130791) (lf 1071947981517602854) (lf 16712130791) (lf 16712130791))) (node (node (lf 1269787) (lf 1144024269602144328) (lf 1269787) (lf 1269787)) (node (lf 1441187619047702576) (lf 8855392028460266979400) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 7047258149) (lf 9127198728) (lf 7047258149) (lf 7047258149)) (node (lf 3162371) (lf 101166076002340) (lf 3162371) (lf 3162371))) (node (node (lf 335911) (lf 8855247890182446678046) (lf 335911) (lf 335911)) (node (lf 8560262142083443769540) (lf 950350790235832332) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 9150666052578913616040) (lf 1062950676525318156) (lf 9150666052578913616040) (lf 9150666052578913616040)) (node (lf 3506497) (lf 1044928579018129450) (lf 3506497) (lf 3506497)))) (node (node (node (lf 4630683653) (lf 3359103) (lf 8560172060188781084734) (lf 4630683653)) (node (lf 4228259855) (lf 9298239969427482083368) (lf 4228259855) (lf 4228259855)) (node (lf 9003002018649834406084) (lf 116009617195046) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 16577896691) (lf 91269397528596) (lf 16577896691) (lf 16577896691))) (node (node (lf 927828394254614662) (lf 1144008874291871788) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 170432221659174) (lf 9298086853637220974644) (lf 170432221659174) (lf 170432221659174)) (node (lf 9224371956932425629850) (lf 15839518828) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 1121531563521802424) (lf 130852622024752) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 156134677839884) (lf 1135023667417153620) (lf 156134677839884) (lf 156134677839884)) (node (lf 1630403) (lf 9298167932724164952142) (lf 1630403) (lf 1630403)) (node (lf 7047274567) (lf 828740406157099020) (lf 7047274567) (lf 7047274567)) (node (lf 3473689) (lf 855774093315112996) (lf 3473689) (lf 3473689))) (node (node (lf 26940786647049) (lf 9298059819944828796958) (lf 26940786647049) (lf 26940786647049)) (node (lf 5033730061) (lf 1004393985898496014) (lf 5033730061) (lf 5033730061)) (node (lf 68727060930605) (lf 114358605185036) (lf 68727060930605) (lf 68727060930605)) (node (lf 3457357) (lf 11945787440) (lf 3457357) (lf 3457357)))) (node (node (node (lf 4764803079) (lf 878300893987373086) (lf 8781713142954398154832) (lf 4764803079)) (node (lf 4362477613) (lf 8265006130714777223212) (lf 4362477613) (lf 4362477613)) (node (lf 2023635) (lf 14965768240) (lf 2023635) (lf 2023635)) (node (lf 112434528969722038816768052) (lf 936849887495585812) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 114359947853960) (lf 1135006070465789987) (lf 114359947853960) (lf 114359947853960)) (node (lf 104465551409306) (lf 9372080995515052818484) (lf 104465551409306) (lf 104465551409306)) (node (lf 1585320401457315920) (lf 765699906710355976) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 2056435) (lf 1098982773421408318) (lf 2056435) (lf 2056435))) (node (node (lf 12953329823) (lf 1117024662070427760) (lf 12953329823) (lf 12953329823)) (node (lf 6912811079) (lf 9372026976508780085344) (lf 6912811079) (lf 6912811079)) (node (lf 66527500754985) (lf 6125057699778824273932) (lf 66527500754985) (lf 66527500754985)) (node (lf 3195173) (lf 91263492030502) (lf 3195173) (lf 3195173))) (node (node (lf 828755251310133384) (lf 9298239963929923944478) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 100949364644900102929432590) (lf 122605479002132) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 1135039063399366828) (lf 1044923084010487822) (lf 1135039063399366828) (lf 1135039063399366828)) (node (lf 3473751) (lf 12751192112) (lf 3473751) (lf 3473751)))) (node (node (node (lf 13490004103) (lf 1116982328389730334) (lf 13490004103) (lf 13490004103)) (node (lf 1089970077883973778) (lf 9371873825534146887724) (lf 1089970077883973778) (lf 1089970077883973778)) (node (lf 8120901705) (lf 116011631575108) (lf 8120901705) (lf 8120901705)) (node (lf 139104664330421) (lf 90170691289124) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 5704687637) (lf 1080969471201902627) (lf 5704687637) (lf 5704687637)) (node (lf 4362592287) (lf 9150539929242110165056) (lf 4362592287) (lf 4362592287)) (node (lf 1925349) (lf 828753600028393480) (lf 1925349) (lf 1925349)) (node (lf 139105000128732) (lf 15973220462) (lf 139105000128732) (lf 139105000128732))) (node (node (lf 88255274378863047984037892) (lf 9371702681051725103134) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 44535120437257) (lf 1004396184519131144) (lf 44535120437257) (lf 44535120437257)) (node (lf 128108608430249) (lf 8560054939110678544396) (lf 128108608430249) (lf 128108608430249)) (node (lf 3277107) (lf 8560226090190170095654) (lf 3277107) (lf 3277107))) (node (node (lf 24741897609229) (lf 7379508369780556333096) (lf 24741897609229) (lf 24741897609229)) (node (lf 62127843434569) (lf 12349341779) (lf 62127843434569) (lf 62127843434569)) (node (lf 1144046262788374758) (lf 855761998687207438) (lf 1144046262788374758) (lf 1144046262788374758)) (node (lf 3309923) (lf 1098976173398392882) (lf 3309923) (lf 3309923))))) (node (node (node (node (lf 1335435) (lf 3449251) (lf 1044942872669356092) (lf 1335435)) (node (lf 129753983303844) (lf 8855364989270316662824) (lf 129753983303844) (lf 129753983303844)) (node (lf 1745107) (lf 1004396186398179364) (lf 1745107) (lf 1745107)) (node (lf 132507192107217) (lf 6567779561946705330196) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 11610988683) (lf 864785697394393132) (lf 11610988683) (lf 11610988683)) (node (lf 134702591025301) (lf 9150449850652492824628) (lf 134702591025301) (lf 134702591025301)) (node (lf 1810635) (lf 14161576004) (lf 1810635) (lf 1810635)) (node (lf 2039929) (lf 855777398426681386) (lf 2039929) (lf 2039929))) (node (node (lf 10671579283) (lf 1135020368882270286) (lf 10671579283) (lf 10671579283)) (node (lf 175926223011888) (lf 9298167929425630068808) (lf 175926223011888) (lf 175926223011888)) (node (lf 7852564517) (lf 882780298319200264) (lf 7852564517) (lf 7852564517)) (node (lf 3326211) (lf 936838887815643172) (lf 3326211) (lf 3326211))) (node (node (lf 92370185240710) (lf 7379562407478526738462) (lf 92370185240710) (lf 92370185240710)) (node (lf 8560262142083443769480) (lf 101164465676300) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 16040960235) (lf 882782497342455820) (lf 16040960235) (lf 16040960235)) (node (lf 3195205) (lf 104465013653546) (lf 3195205) (lf 3195205)))) (node (node (node (lf 11074084997) (lf 3473791) (lf 127556100358206) (lf 11074084997)) (node (lf 2886000655) (lf 7084360466799689891884) (lf 2886000655) (lf 2886000655)) (node (lf 9003002017000365523092) (lf 1044957720237375526) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 16846315699) (lf 101165002260500) (lf 16846315699) (lf 16846315699))) (node (node (lf 10805698697) (lf 878307492533633076) (lf 10805698697) (lf 10805698697)) (node (lf 136901614280873) (lf 9150539922645040398388) (lf 136901614280873) (lf 136901614280873)) (node (lf 138553499295956) (lf 16376389748) (lf 138553499295956) (lf 138553499295956)) (node (lf 2056315) (lf 104465953980478) (lf 2056315) (lf 2056315))) (node (node (lf 1288081174635470862) (lf 1080987063388209219) (lf 1288081174635470862) (lf 1288081174635470862)) (node (lf 97926681115941660810297348) (lf 8855446078252865290324) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 16577798375) (lf 666609714691473420) (lf 16577798375) (lf 16577798375)) (node (lf 3391773) (lf 1062939679261163556) (lf 3391773) (lf 3391773))) (node (node (lf 10920940892388331929636) (lf 8855364983772758523934) (lf 10920940892388331929636) (lf 10920940892388331929636)) (node (lf 7315529741) (lf 1004407180038225934) (lf 7315529741) (lf 7315529741)) (node (lf 110016824881924623630630956) (lf 129751768203276) (lf 110016824881924623630630956) (lf 110016824881924623630630956)) (node (lf 3440975) (lf 129754720993328) (lf 3440975) (lf 3440975)))) (node (node (node (lf 11208302727) (lf 900827138461597726) (lf 134154378182736) (lf 11208302727)) (node (lf 7583834161) (lf 9371810775139363586092) (lf 7583834161) (lf 7583834161)) (node (lf 2023623) (lf 116011630624816) (lf 2023623) (lf 2023623)) (node (lf 136905641320629) (lf 1062930883168141332) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 10134659219) (lf 1144013269854871604) (lf 10134659219) (lf 10134659219)) (node (lf 137450900242586) (lf 8855337980866691924032) (lf 137450900242586) (lf 137450900242586)) (node (lf 123709622460577) (lf 936836692550746120) (lf 123709622460577) (lf 123709622460577)) (node (lf 68727732084797) (lf 1098986071956291652) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 123158188531870) (lf 1144050657881211000) (lf 123158188531870) (lf 123158188531870)) (node (lf 15503794375) (lf 9298276037806919712880) (lf 15503794375) (lf 15503794375)) (node (lf 66528037642281) (lf 7010501415318493364236) (lf 66528037642281) (lf 66528037642281)) (node (lf 3326245) (lf 1044926379994775590) (lf 3326245) (lf 3326245))) (node (node (lf 1044936279962452104) (lf 9372080983420424912926) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 131405532717199) (lf 1071972719723921428) (lf 131405532717199) (lf 131405532717199)) (node (lf 7584211023) (lf 738668407435853838) (lf 7584211023) (lf 7584211023)) (node (lf 3391835) (lf 13153894448) (lf 3391835) (lf 3391835)))) (node (node (node (lf 13490266249) (lf 1134993975838007326) (lf 13490266249) (lf 13490266249)) (node (lf 64325524299827) (lf 9298113870836938735660) (lf 64325524299827) (lf 64325524299827)) (node (lf 14564368585) (lf 1728696) (lf 14564368585) (lf 14564368585)) (node (lf 9298276040563618382004) (lf 855774099891798052) (lf 9298276040563618382004) (lf 9298276040563618382004))) (node (node (lf 116558232961156) (lf 1135012667535654947) (lf 116558232961156) (lf 116558232961156)) (node (lf 69823350956063) (lf 9150593972437638709312) (lf 69823350956063) (lf 69823350956063)) (node (lf 1925351) (lf 765686707470549000) (lf 1925351) (lf 1925351)) (node (lf 2089087) (lf 828753601907441700) (lf 2089087) (lf 2089087))) (node (node (lf 95119098552453) (lf 7600833264370896437278) (lf 95119098552453) (lf 95119098552453)) (node (lf 99135164195684672269221896) (lf 1062972116733624328) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 136904835899593) (lf 101164465389580) (lf 136904835899593) (lf 136904835899593)) (node (lf 3359031) (lf 101166478655530) (lf 3359031) (lf 3359031))) (node (node (lf 59926403964941) (lf 9150395800859894513704) (lf 59926403964941) (lf 59926403964941)) (node (lf 7584096337) (lf 104464342736958) (lf 7584096337) (lf 7584096337)) (node (lf 1144045712696983758) (lf 129751902421006) (lf 1144045712696983758) (lf 1144045712696983758)) (node (lf 3309933) (lf 129754720993340) (lf 3309933) (lf 3309933))))) (node (node (node (node (lf 7158066364012550996100) (lf 3187075) (lf 1062963868517138492) (lf 7158066364012550996100)) (node (lf 129753983254668) (lf 8855392010868080934952) (lf 129753983254668) (lf 129753983254668)) (node (lf 1744981) (lf 122606552842276) (lf 1744981) (lf 1744981)) (node (lf 132507124990184) (lf 7674584206371291693076) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 2080497675) (lf 900827139401121836) (lf 2080497675) (lf 2080497675)) (node (lf 1098979476296319124) (lf 8265042163909842763828) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 2056415) (lf 1062977070374420584) (lf 2056415) (lf 2056415)) (node (lf 1693419988264484952) (lf 11409817642) (lf 1693419988264484952) (lf 1693419988264484952))) (node (node (lf 1269899) (lf 1008922871206674499) (lf 1269899) (lf 1269899)) (node (lf 106115624272032) (lf 9372081006510169096264) (lf 106115624272032) (lf 106115624272032)) (node (lf 15638241477) (lf 7231979435594699227144) (lf 15638241477) (lf 15638241477)) (node (lf 3178761) (lf 828760198977306660) (lf 3178761) (lf 3178761))) (node (node (lf 126455045701766) (lf 8855301933377975222302) (lf 126455045701766) (lf 126455045701766)) (node (lf 876619) (lf 950367282910494732) (lf 876619) (lf 876619)) (node (lf 16846282987) (lf 9395732492) (lf 16846282987) (lf 16846282987)) (node (lf 3162439) (lf 8560226092389193351210) (lf 3162439) (lf 3162439)))) (node (node (node (lf 13221601413) (lf 756691603313459230) (lf 8781587035567761784900) (lf 13221601413)) (node (lf 4228177935) (lf 8264952087519248678956) (lf 4228177935) (lf 4228177935)) (node (lf 974919) (lf 1004410480452206634) (lf 974919) (lf 974919)) (node (lf 68727329415221) (lf 1062930883168043028) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 14026907785) (lf 954862082686738484) (lf 14026907785) (lf 14026907785)) (node (lf 136352328261812) (lf 9150593965840568942644) (lf 136352328261812) (lf 136352328261812)) (node (lf 1040479) (lf 7674476113383164837896) (lf 1040479) (lf 1040479)) (node (lf 8523833451) (lf 1507488) (lf 8523833451) (lf 8523833451))) (node (node (lf 105014166282391) (lf 1135030259721961507) (lf 105014166282391) (lf 105014166282391)) (node (lf 125908377182341) (lf 9150666041026793046100) (lf 125908377182341) (lf 125908377182341)) (node (lf 16040911047) (lf 738678309214519308) (lf 16040911047) (lf 16040911047)) (node (lf 3522845) (lf 8707800041680603316260) (lf 3522845) (lf 3522845))) (node (node (lf 128104447402149) (lf 9150539910550412492830) (lf 128104447402149) (lf 128104447402149)) (node (lf 1495254455284219916) (lf 1071979316391034894) (lf 1495254455284219916) (lf 1495254455284219916)) (node (lf 139104396091621) (lf 666610813397794830) (lf 139104396091621) (lf 139104396091621)) (node (lf 3375445) (lf 114354578489392) (lf 3375445) (lf 3375445)))) (node (node (node (lf 13356032135) (lf 954870333990141982) (lf 134156257230956) (lf 13356032135)) (node (lf 62126769446953) (lf 8855337969871575646252) (lf 62126769446953) (lf 62126769446953)) (node (lf 1777753) (lf 127558314950704) (lf 1777753) (lf 1777753)) (node (lf 139104933028069) (lf 104463537258516) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 12013756563) (lf 954868679756480547) (lf 12013756563) (lf 12013756563)) (node (lf 4362575917) (lf 7822347334334842257472) (lf 4362575917) (lf 4362575917)) (node (lf 1013431976714698912) (lf 6125057697579801018376) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 1711436586065756220) (lf 1071971071261786192) (lf 1711436586065756220) (lf 1711436586065756220))) (node (node (lf 417827) (lf 7084306415907579953182) (lf 417827) (lf 417827)) (node (lf 8486430125394151096454) (lf 122605076635662) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 108807456308923179341512744) (lf 90169349013516) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3457327) (lf 1044936279760633894) (lf 3457327) (lf 3457327))) (node (node (lf 15772000427) (lf 7600833269868454576168) (lf 15772000427) (lf 15772000427)) (node (lf 8781650092566125297806) (lf 122606553661476) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 140203907735787) (lf 7010528438015769264142) (lf 140203907735787) (lf 140203907735787)) (node (lf 3408225) (lf 1062977062656868400) (lf 3408225) (lf 3408225)))) (node (node (node (lf 11476770955) (lf 878296496611885096) (lf 11476770955) (lf 11476770955)) (node (lf 33538661720085) (lf 9298167914032467279916) (lf 33538661720085) (lf 33538661720085)) (node (lf 16711885001) (lf 127557509644348) (lf 16711885001) (lf 16711885001)) (node (lf 2023543) (lf 1062939682751217700) (lf 2023543) (lf 2023543))) (node (node (lf 10671546515) (lf 1144019869408149568) (lf 10671546515) (lf 10671546515)) (node (lf 8523341855) (lf 9298239982621621616704) (lf 8523341855) (lf 8523341855)) (node (lf 1925315) (lf 93467615510536) (lf 1925315) (lf 1925315)) (node (lf 14093884494345342271550) (lf 91270471270436) (lf 14093884494345342271550) (lf 14093884494345342271550))) (node (node (lf 99517413499013) (lf 9150359766565317345310) (lf 99517413499013) (lf 99517413499013)) (node (lf 114912455614661) (lf 1004380791624548364) (lf 114912455614661) (lf 114912455614661)) (node (lf 136905372803241) (lf 936825693676109836) (lf 136905372803241) (lf 136905372803241)) (node (lf 3522871) (lf 1044928579018031146) (lf 3522871) (lf 3522871))) (node (node (lf 33538393350157) (lf 7600923341861002149928) (lf 33538393350157) (lf 33538393350157)) (node (lf 14027448521) (lf 107762877718596) (lf 14027448521) (lf 14027448521)) (node (lf 62129856913489) (lf 747685509006147604) (lf 62129856913489) (lf 62129856913489)) (node (lf 3457393) (lf 936856486981271620) (lf 3457393) (lf 3457393)))))))
set_option maxRecDepth 524288 in
private def p38799 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x46328c9c429227627aa8c8d13b13b5463e382918d8bbe178c283518b89764514834515b897e456a8c3c8310fb9456e26891458fba4466418874102691f1e3f387c7084d046608c80a5028910a68ad89e12232256c21489db230e276433189e905c245128c4c467229310448a451878852276c16d91868eff1e4c3bf5187a232256c21489db22b645144f0517f8622453e3f2914d8fce1e3a8a5c47f0afa1aca89ad14b0f8110a688c895b22b6278420884bf0c7604448a7914d13c6130c89b80eb226a27a435c82e513b20ad418f82eb026a1d043a18831104e1cd43df87d7025210a41d78490a29b44644ad915b13c2453407789d90cc645fc4f451858fba4606418882ea29b456c8a689e0a29f44644ad915b13c246048a789e8a30715f4313518182aa278c8bfc6b920d21f748abc831105e45e28a7d15b13c2453c8a8c15513c5453e33189d901de4536208863b22a144668ad89e1082218ec8a6911913b6054c4f1846101d6453a88cd14d22b62784208863b08ce03ac21387c70fce20ac88c89e90cc6455c4ec511985c244628bec6b922f712fc34382f10df54536264915b13c218ec8a689e90cc644dc4ec89e301de454a8b9c11b099241bc16980ff04dd453631d914d05f63b428a6c30113b60b848a6515b8cc227a48ad89e30d7219a44ec84bf0c760b948b95179897e1a1c17e86faa2ef0bfc09a515b8cc227a433489d90c760b948ad914d13b5450e17b9142a2b70b9426186b922da054c4ad811101d2456a8bac2bb0d65456e095915b0e7945ce36f8825104e1f7c8b751718afa18928b7c46d09a145b623c84b109b945ae37d9169905e20c43c38310a2cf175437e514d8d0e0bc48a65165898644da8b1c355072d45864138824905320a43e18426a2bf1f7c834515d8f8e456e3f3882b0dbd44d60758411022244d42338426a2b30df43d2c7c1104e1e923e1c8170f85451617b9144a2af03bc8a9915582a2278a8a9c41122a311848a7c4270ac641a28a6c4bf0d72446437d88252297209c4195149884e04248a3c7c1104e1caa8a2c4bf0c7604448a189e90cc6276407791418256450439b5143897e44644129141904e1d0c09a513f81d6445a89ec74110621f74268513b8d9a1a3489cc4c706061c1a89bc47d225144d63e188170e7204aa899c5350e09422e8458824a2631a3426385650a0e1b2c2ef8704a25f194c32f8506a25b1f9c3a4512b904e1cda894c4b309b9449e3f287e710354496177907322470c44890c741223f20c43c3511d898e446e3468706a2331ae436f5117822241cc095874110621cd22e7c4c30b9d445625a84790865444e334911188f21aba0b7c03102dd443e239810ca21b0e9c841510b80fe430a2a2c5450a861172884c5a30bdd441e87a8633003a141a0cec1630a8a0672882c81b22071f9c39851018a36161a87fc51d0b0d43a628d85c8a1af435c3a750c98a7643a24d6c5410b4643240cf47f9888e11244d647838ff21e0a87ec5350bdd43ee2588432a1f3020c0f050f7a0ce026a87ac167051a18cc137479b8fb61e6a879c357072d16de2fd85b6a1e30c9c2108336a1df056428b828102d916de2c885b6a1db11dc22e50938a3a1622406c6150b11067602f819c8e33010c84946b58e322032356c6ad08921ad2875c11f023a007a874c05b033d439e024801ea1cb20c4408470f8e1e0002871c05b03c213dc0cf50e1823a0b4a388c7110001437e23b84328ed7207c3b5471d8e3a1cca376c6ed09321bd21a4c32d0691437602f845ca1b714d42c4480b8a6a161a3ccc7990ff2202a86cc05b0335435e4108760a1ab0584022852d0311166e2cc859b095d434e0b0852b0c66062c003826e8edf16740f047138e261dba868c32d008a14b41a250cf865a01142968346a19b11e421a50cb8b3a1722864c00d03c1431e0b080450a5a061a3a8c80f0ea1431604190c38b4607822e7c4b108ea136a2e5c5cb09de173a860c8310e8142fe28f8584a17b149437550bb826e42e62208745102e1f3285bc633052219e2710d0b71c420a0c79a50b785020a1472a50b583aa073c2908584a167022425750b18c66147433950af8a0e17942e450ad8a82165c2fb50ab8d021a7c854c315214f205440b878a935b130c26b870509520f6a2c7c58f12c226b42ab89aaa14b20043d450a3898611ec20484da8b1f163c4b5855512d1163e2ac855b139916362c784ed0b194286261841708ea1172674c1ab034633a284fc4c308fa137284ec4c52109426e2d185f08b4b16940f0509985ae1b4636886cf0a0d425e83b814d212b046400f439986ae0d640cf43938732111c1c95093865a10b429483488b3f16842cf84ae8ac71f7c2b0c8270f81138e2b184e30ac142462128129211f1f0c40b8738a11b1cdc845c8270fbd422616d830c8f770e741de471b8e361eea843c47b09860fec841849709b142161aa83e0a1070d5426183fb07b9420636687088beb1b1c37945f38bea13dc2f9507f898211cc09b907d821a41ee3a088310e5141e637d82d18e921f9c41c42cf85a212b4167507781fe045c0a650758a3a1612839c4c1022241aa838c5bd0b8a141a837c11b028d41b6239869aa0d70bbc09a5069897611842684b2d897612f459644cd88da1332833c07d010212ba280c50109de01040c5506581b609ba831c15902dd) (ReplayFast.packedGroup 6 0x3b962aa85ad1dc9486e88f8312a433130c86252178ac2204a908c411066a108a4f4c9e9055545e64188776a1cb040403d801e93d343943bb49e7a30220423e5c8310f9611024f1c6910d26141a4f0d14f0629276e247917893b31bbc4adc63b0d3521f6261840708f613623c8c7930f211ee641b874990021ee2214c42913ce21f44ed814f12b648444f1874913b227a423a89e121f703ac4f5c6432311276621489e72422278c08884c10d061d244f490fb102e1d1490447498852279c239868309661d244f586c113b2042439887e7103641b431d91ce8e9310a44f384730222130417e81350e821d2441887e70e5220e408491790d6e276290ac6c10e0d276607480eb13b227848aac66f13bb12d437749db8852279c4ed868313ba256c83982ef0e821d14418881710221ca43bd82ab04c6449416d89d90852279c34182c308e6042483680e30c760a7a4eec87d13ba455287dc42913ce11cc40a872d0d36042431d864321f6105c4f051d385da0c424eec9db05da10a44f389db23fa27ac18382c31ff921f621489e710fa256c4ee921513c611d44f080eb231218ec32191d2a42b117c906c11109824832909c0eb0211277690889e3098644a44ee51c589820bf48e252118222130421489e7241f11ac906c4d10fba20c43a0920985f204d2903c3030641279623584d093bb27a4261842913ce138420684090b9627942c689dd240316b42aa905890fb21f422591e72401461637d918509a1431620684de90fb480490389eb060a132443e86cd023647a40a491b1218a0b52903c4c92402481c4f1912913d21ae4904920b906220bc8b652098e52204421489e70d06479c228847320da042431d90faa40f12fc21489e708d613443ee88310eee20bc17d84bf0852279c34186fb0d6e046c180920585a6480e13182aaa40310a48ffc2c31d7d47f617884bf0d0611ac26887dd0fca20c43f38777105e1e3c37f91c1a3820c528fdc4c9060e41ba8fcc46f23ef155434f51f58b963ab28b3c4bf05fe459a8f9c41b095d470e20283e0a2a310fc1bd487f8d7245e2214c429238621fc8a850fb81c603ac87d89e0a3e303a4172812a90ff21fc4f584bf23e6256c8b7811110fe27ac25f91f0a3e710a40a791c2a3e31f74418874122ed45b625f868722d947be22591e6a3db16e436286eaa3d714840c251e78992479a8e2c6b9238a04d28f4c45508b6479e180906ea22b105c88a51e5896a10ca8f1c831105e45ea88cd1190f0d46d620b90faa28b45148b7474b8f261d2a214c4291d7d45b617d86faa0770a047924429a38646d443f89eb0d0e0ad44ec84bf085245b418c91df13c6054c4ad82fd022240ec809813504ee47863a282ab2347205c3bd516da38646d415a89d910fe27ac25f84291de2304c8ef89e322da44dc8d189e0a3bf11b48b791dd8212476e3f091d9902e1cb28ebc5ad20bd4756347868b0a0d47161689178a247448c09a51c3a38647144ed91d502ad470e8e189e313b6475643f89eb085247548b486b70d72464c4f451d585c2474e4f491d18966473e36386eea39b110439488310f95472e16d91c985ea46ba8e1c9db10fe27ac25f868705e246bc8b782e10fba1f944f488310fce046c3638777105e1e3c15591c304c60b4a8e3c27710621ddc15551c593b621fc4f591c512b60bdc08884bf026a1d04418878706220b844f487dd182644dc8b789e2a2d30bc48b4917aa23f447c4174809901e20228d7c4bf235d471626489db10fe27ac8e289e3226e27a41708ec6a38b12fc23684d10fba1f9441887e70eee20bc3c791c305e23b428e1c4bf05d60c5434386ff238308b415751bf8bce0f6a8dec4c7060a051c2568706a30f461c3a051bb8d961b2428351b9807603d48dbc0150135464620d86c90c7121fe43f9190a36b0ad407489d8a19b105c866514d8e92453418951b3847a3f128d8c4c70d9a0c1c38651ad815a0f728d0c417086545d62d686e4a27f105c21749df8fce1f9243fc87f10fa10a434691a10d5645d44ad91b1227e27848d682eb0222130426386cd0e0a174483587410e8e20c440087870f720c3412b89e50afa179c4ee89df069a028c1ce83d0a363131c17089e90d9a1bb438290e98b2e1854874517588521a348d086ab10fa21fc8ba89e1060e46b28d7c46d22fe13428d6c417098e1c1c38584990d961b2429a842f0a3e141a8bac68d08ce03ac8ba91ab8e6e209c3958108a347192c4f45175898e468c4f486c122e9468622f847908fa11fc8d051a98212469e09591a5a2561caa8a0c111228141ee83d8108a347131c17080eb025604444ad86cd22e946864f189e113ba12ec20880eb07e60cd421285630999465e080835908b9464e25986eea2eb0c1c38351318ae244c2406c5350a362032214d19313b610a44f584c7232e278c23e917513d2466c4f086690962276426c82dd081a279412b8fc8a33703ac8cd519f881a13628cdc63b231145d621489eb232e278c23e91930d1a131c43e887f0cc61b0425986f10e0a165c897853522e9465e23684bb09a21f743f288310fce1d043c79197085227ac8c989db0d9a131c34689e523361c1a8cec6570cce141a8cdc2eb2333095c18a5197897610a44f5868d098e1b34383870505d6179c4ef830712b6028c09b518f8d1a131c329865f0d82463a8cac6570cce)) (q (ReplayFast.packedGroup 6 0x48a4129907f0dde1bc431d865b0cda4a8c9568705058618547da855b113e22748c6507f85e61b1c9549089148e28e438280690bce41fc0518a3aa1130444260911921114ab69128a78a55703a43239188a4531d740ec84b3254a11d421482a90d8e48a491a92a2a553290c953c2db25414a96261919ea547489453a52a189824a7e0749140a53b44ac3c4477b8e8a205c3bd9250a537165c4f152798aae3f824ecc33520850aa63ae84b309860764363842913b2294c23e84d9081210345248a5108e2156494492750551276608884c108e60aa4394872f0e6220c440087e70e821ea440d813505d611cc93c84b309864a24224870713b2295a944c4c309b20f9420484031492292c034913d869a0dea3aec1d90d8e1d74944913d20e61d0441887292536119c53889dd8cc2277294dd213021229c407191e588f2479289ec46d22794a661779144a1d343a4376529784be0c5294ac6630cc228f289ec1d9227a4a22949c161053944f6088913ca5234a04355528f8d1a1aba89ec4c1227a41aa944c75d03b2044426086c7149e45bc3ee88310e8249fe2609177026a295c175911ca4bf0a7493f829ea4ab09f413b812a8ebb0764214875d24be29f417981110d064a22914c2f70d021304239925524514a26260906b0e821d1441888170f0e1ca43bd8315055e06a4887525f83b21d74214925f25122a0c12f928d85e64a2a38ac0010fb61c52945c111224313048905289a4be07643ae811109821b1c21492891516131c83582ef0e821d1441888170fba1dec0c782af0cfe10ec38284cf0bce0fa4535528983b21d74943c2f7228b04442609144a187059486152858a36141a92fc1d90eba497c2145283811a032292fc2f324bd4a0630a86eca2ef13048bb527f8082061a93ec6830d3d483e08884c1241d48263ee91bf90621d043e3c4c124111cce1aa91be83b310a40ec84c309661ccc3e3847d24e613644b883e5081a100c204897d12ee25d4074834d00d211c42ac810524f70dec93ad0a50e5d1f1e0ec873312fe12cc239897308521b1c93a897d04be155c7dc82c50dde18ec33786a112f2206c20880eb0f8d49d623984b309861b1c43e840d12ea1364034847512f2104407581050e56209c3e09235084d1ece394877790621eca399c4c30eee1cca939c6c70cc61bba399c7330586054421482531d4144de25f868124e51dbe0b2876e8e67130c3998a530eef054489b4733823612cc26186c7085211cc3bb927514ae1c1c384844908b6113c2e884d9029a12bc1f283d3013a0e6c1548a4b0e6612f41e687930f7949d693c84730d0249d434f52798966155c2ad8a5110fa292293bc2fb24a149d640d87e70e620aa24ecc681096627623bbc47305d60c1c52b8681031e0abc3bb88310e520aa2939c5d50c221bfc938d1810ff549be3559191226149b6247812aa4d70424934d1d90f15479620b91e4a4cf10ec1575265882211940778647084d498e3c88316a4c312ec4f2914fa29e48aa92fc25324991ffe40087fea4bb1a3c2b286aaa4a71174355857d06bd3d6e25d80e923bd07660ec8f5b02ae494a92cc5570d3d494e4b9842904a63ac2926c4bb2499437e0d28d009eb7437c3638307223a046c169816705aa0b0c21484c705da063c7ad89ad2101437e3638307223a1d765278a53097610a423582a90e5a205c3f0916e8553042408680e301d203ac0348a37149a2924123c417096a19bc86f41d98552260c52b84291502046c363925305a60b5413181d908da12ec12982ed031e0a9c3bb877b1062205c39487dd0eba04342668247049201a41f2809d0ba20f1c532909d14dd494e52b8429097645bc8a7925285534964154525b84a60bd418a51e58cc2479292cc429210b0bc4842511588ce484a6f3c2431bcd4216343924a85530aa45298429149e1a1c17d818f08da0abc3bb88310e52042407180e901d628dc526866322290aa63638429210a295c54089830976279408d87e50fce1e3c92982a905a5495e1298316855311ac25d89e50fba20c43bb87e50fce1e3c40d82ed04c60c5434182a8a4a70bac924508588524214929925705ea12fc4bd89e50fca1f9c3c79248a4af1b1c08d82d304c60bd4214868108e60aac3bb925590621e1c4088729062a1a7c0da810c85531a7c0d582a8a4a70bac21486812497492c418877724a3063c157524f87fa4272926c9e113c9492e3c3924984a60c52923c8370ebf20043af5085949e42144b95245855a06b40865085823611ac25f86c709a21f744188777210a0b4c1318681031e0bec15450858fca1f9c40d87dd106220bc3bb811b0992225c34084bf05d61bfc2e885dd0baa063c5258a510d3e0aa42ad826314920b5c1fe908506aa020c1ed83a503c1490e0ec82d6a48303ac09551238982448a91fc69b105720ac412523da2c21e228d5c0e9235647c283cc4bf20f148ee0748645244f11cc913523988e610440758643084e48de90b869aa2d712fc8b552358c761bba90fc41101d6487a919c0f301e2007a918c4b50de548be31d86eca45b1964283522b85b60c428c2c4bb0d724612914c741105e04d424786faa44f0424882869a9057209c409473d8e7a1f9c415522581d6462283cd079026948562639214a447126424d82d2a443104490fc643084d487620b866f0865448609a91210629) (q (ReplayFast.packedGroup 6 0x5942d25081898e42020c5c161031506260b0818886830cb41a04347865a0d1a31cc41b0c71038620e80e0830b05840c2418782c2061a0c1c1610305067e0b1819e89bf130c26f44dd8986137226dc4c309b5136626184d88337058c0cd419982c606620cbc163032d10de20b84368863105c2184435882e10d21d4c33107510d0e1968342868b0cb41a243dd898a0f72270c4c309c10d7e197835e83c305940f043df898a0f7a1edc4c507b50f8626283e087c713141f1470d898e1c32382c4c70e091c26263870884df059c137506582ce41920a5c4c9029505162648144a0df132483741478992051a0a4c4c902911c1e26387068e17131c38552d58d8244728c8c691232141de2649076829b13240a64ebd8b9616b475e52d386ae11728cac68d0d5646543824d2b94a229542e585ad1a554b462d69050a42f4b3c52583950666485a967c35507fe0e5a966c5cb259716b477652178b5a0e741dd44cd88da12ec08691db0999477e23f919f8afa1aaa8b7c9e70d3544ce031810aa2371a4c8994eb98cd619648c64e1f831e3d72414c5b913c51bd62df866d0de91d06262835508b91cde1428f268233132408c4135949a03ac23381210e6e20a4261847f1c3e0544204897309b2126408881090e5220c43a0813498cf1084633442f8c9610ba09ac4c122ee04d452b82eb2235387e09087371052130c23f840909c120a65268a4f104b03ac3e0c4bb23bd1cde5268a49085203ac398c33500d2118c212c411084a1cb63e088270e560412217c41105ca10ba219c463086513462908588886712ec26887df104e1f04908442f8dbe03bc41442a98f4a0dd2090c1d914aa10a452981210552293423a8477149e29241e0c4bb22de1f8440b872d25110aa690f87c1104e1f7c1548a4908f6293c1bcc4bb22dd0aa60348c228243294c21481d914aa04841548a510aae0de42178a4d0f520f040a88972878310bc52684b1082e11cc2608111078218ec21980e302121ca439587311062209c3f387410faa1cdc40d813302561a7c04e86d7087a12441cd839d2106292a1e0c42f149a105c23986a11026206c41387e70f5a2094398810901c610c419985ad0dba1b94245812707811ea625890a2885f11cc321921f242e1a821bcca5308520aa4528855703b229540908a4900d2308c52684b1082e01a423992c5087e0434397873110021f9c3d4881b06f21a84199863b085d308e23980eb243e1fc63e088270e56042a154c12114a6076452a82a910fa12c487d8a4c8553294c3418121055210a426381d914aa29242ad87f1149a12c48cf47f188e6190c90f87e5a42e1a72090ca5308e610a452784bb22de1f943f3881b024229442a9c55724f9153e2d690268243293c75c81570852294c0ec8a55097645bc3f287e710361f8440b872d2512292420587df104e1f0490f8a4d082e1eb43ee88310faa11cc44a88992596153c2a992cd0d3618ec322863d015210cc21a84970666431c8d68a4b09760e741f483bd0776024c36a85ab09d61fc43c2875702e6308c70f8121092102a625d80e323bd029605280a9003d4b363418a529d73076452a8a53097645bc3ef88270f82487c52684290fca1f9c40d87e1102e1cb49448a490552477c071840b082e10a45299289149211cc341869b0c7610cc26384970e66292c1f482c31d714b2e25d916f0fca1f9c40d92c988e649f290fc473243d4a262398069021949e625d84d0a47304443e348198d061a6a154ca5303b229542148a57097e1a042399239149a0aa423a8477149e292493c916e8553294c52b82a9259220628d3d1a7020920665298a570d02076452a84292472293415484b108e629442ab869f103220043d49288a593076452a8681257e1ae40a8897302224b1e17f9078a58b11cc034855b25870434417d1050d3d0aa62148a5303b2295452b86b9097e1a04527916f0fba20c441786f90ba211cc3f287e710361a7c2ab82a914a14b0608891c4a47f1a0435c82e50c8a48fc36f41238d021ae425f841108ca190c34d8811102620c441387d50f82209421384230dbe1b7409183ad09214afe261840d09c14af617d9184a577130409a51eb82c247aa95cc0e302094ade88f8314a56b038c8d052b38d8a1b0c28352b1831e3d323d3c8170f4d4a0694086aca55b16fc95652af88e204323c9c72d102e1e2c188473f8f261cfa862c4b321894ab62dc8506a55312cc43e52a38d3e204494fc831097e20bc37d5295898644a293cc55b24511db6407876ca453449c34f515ba2b610ec83c50c58986054486251ad89920d541ff91aca35302341df507f8992179c056870508ae470a3aec41108490aa62a4855b0c4a102c52441d988521b1c0ec81110eba130c25982a920fe11f493984d9254a1024914825324f20bac88e8a4714ca0b6c0748471235149e608884c1026a1d0441887870e520c3416d86ef14724a542389212a45310a408882f72452097c89052298982290416d929ea23310bc19c85c8a11349ac18b507fa0fe10a4154875d0966422493c847b0b1a48a45308a830ab24462914d07f0eba12cc154908924f211ec9145279898610a426e84d9018610242c6922914c22a0c03485591a1548a62c6842924f2297c2ad911985863ed2844c253085141fe21482a903b21d7425984c30d8e21f4952844908ea) (ReplayFast.packedGroup 6 0x4bec4d65305a6022932981c07f01354bce9798698a5f7295409a8a5321f6293497d9301896211d426c52ff8b5a182a97dc121026a29540318a5321f6293452792df0fba1f7c3d687e10fa24bec0ab928314924bfc04692df0fc21f443ef87ad0fba12ec23986830d3e0dc41b587cb090a0ef297fc777019202740568a4b069a4bf61ce83caa5071f7c3d687dd0eee11dc2c092cf072e0e4c525834b06660e741e583bd013a4a0a97dca5514a6293c25d847314a23274341869f0f9615242aa834b149211dc90b52778c764b6a350c7d124ee1a84199863b086d4be632192daa5ef0114296818aa5eb449c26752f3887e0dd2350c5550d4149fe86087dd099d49de3d387d10aaa0dd421f869e9d7311cc26748978d821c12212ceb90e090df61ce83c8826b04842128135112e49fc1be8a4f09620544204927712e6292497a811108e219a43308107146e29543958ce9a25647c21bed27f112e030c09a842508da4b7c3f087a723b2041c23c812101c603a451b8669086a0ccc6748a4921a20df42a481d6a4ff225c09a8121056e28dc074810523b21f8496f8a4f02a210244b98a4908e249fa84bc4570d61225e212813508f2133484b4135884a048409a80c1112e4bcc52784b102a21024206897314922944238927f25ea19a43308a3714aa172c172854ea5eb11e4356913f234215e44f2527f8222048415b8109146e1ca48d590c114aa49fc8bb86c114ad4bce21281350182225c978c46d23ba4b7a8cad13f234203cc1a24ce98b061ab244bc06308f2048407180e924ee479451b84b10cd20adc527843525be0ccc3ef87ad22c2225c2bf840b19d1225e52a8a510b9616b46c783bb024e122c3704135826a293c2368896826b04d421249e580860d1244bc4250996055c26492df0fba1ddc44b91dc91374764084489780c611e409088971136038c074927723ca28dc24c8669056e10d4978857f232a075c52b89e521a14bc652a8a510b9616b48025097a12e293a975c6610d594b9e2ea82fb0dfd49de23c80e301d249dc8d04425949a119c07592f125ce4bac2678a4f08121092973d2f1149a03ac233812125ce01dc212ca49066a1092978ca4d01d6119c03192e725d6133c527840914924bbe19a92ed8eba1f2438e9114a5d72934974c7e123b24452973c0eb08ce0484973875d0f7e158486087df099e293c0a8923912e54b9e199833525c62922972c5d307914b8e2c18392a573147c1a050af903e1892674d0d103ad1c4603587110e4104d623c9096824310a48578a4900d204d41f28ce90241450625884dc824304840ec8d2ba282295209ac121215e292409a85cf149e0fcc09081350b9e293c21490af14920dee03484cc824342bc524842900d204841f2837b19d310344d6c4cd149d0dee09080c3215e2924214806903b234aa090d0af149204d4090847906f6425c1f98a4e86f726b48578a4908e210a403481d9026a048423c8ce9016e425c52792df0fc21e9c8ec92b90a920dec1be834b069a0ccc52592e3092e0f7295cca4900d211e431386250b2e4b842e68523257210d2971c479257210c2970c03925a314941a252778cd228da674c0691a4d26b68578a4914a20fd48578429149201a44d680bd026a048423c9097149e36bc6749020a38700d401c8430a32f016422e51438cd244fa4d6ca4914a20fd452889ad085145069668a50a23306c4758510787ee2942857c1d914aa04d40908479215e0f9420583ff081229445258a4f073a16b496f87df22561eb48b083bb077e0ccc67486e10dca49b431d90e381c610d2857c135024211e40ec90af0afa189431385970b9a148c29286ab08ae0e3a857c135024211e484b8a4f03b2295452883f70b964b4284bc4b109b1424634386f899d3049c3e049e5872e4b3c1a58a4b073a0fa42ee83c8935b0954684483187d616b4413c3bb07921ddc3d54821882e446240fc597215d205e2609140902b132484b480f88224242403c68724ed200617091428feb059c883473785061cda399c3fd0e651fbe26291c282df14640b747ed897627923f5c4c9232d1f9e0b290e28b6f142c2db47db82ca26b2133c1a919d1076e0af826682bb05740ed4337864e0cda0b6c15902d905ce0ac8172879712f41e544278822109a211c41108451bee25f86fa8273130409c4133898204ca09bc4c1026d1bf625f86fc8df312fc37c4701897e1c021e8c4bd07a10f3e25e83ce879312f41e443cd897a0f320b8c15902e105ae0ac816a8f3f1f9c3cf4723901e1c8a388c8210e211f6641088068f2f20843cb474f90421d3a3d7c8010f5d1e8e40b87a28eb3205c3ac47d1902e20523e7c8270f9d1eb641387ac8eeb209c3ba478590621f4238bc7850e2d1f5e3c287f48f3b1e143ce47a18fb61e82392c7db0e491f5640f87d486a7207c1a9470f903e1c3a275c7ed09d51f563f584ea8fa71fbc27544918fb212423e8c7d509211f3e3eb849088831f3c22047cd8fa611023d1c7cd08811e7e3e8844086a71e7c1a947a18f420d4a38bc7a306a5000638b8000a5bf11b4267c4bb099d4b76146863301ba09ba37fc4bf0dfd4b6e341906ca0d71304835511b898e446a96cc155243144a62639128a193058c86450f982ca43e286cc16321b1442e0b2910aa16f14ac85b50d38522434a1ccc16307314b5e2a0909a8b4b)))) (q (q (ReplayFast.packedGroup 6 0x4ece32580ef05ca39629d8c79f10354ebe2599272a75b13e433a53ab8a520d029d4c74b10394e9e3188674a74b0d541ed53a38fbe1b7e89591610dbd4e8624583bea73f277c96f48298b7e20a29cec39d0f094e6e3458638a73300fc1a15397807e14a41a35395869a0df22c8c46107e60cd42c853938156007a695cd2b084d4e4602d819ea71f156c93e538d8d1a1aca9c5c0b307b94e2636093878d1a1c129c2c3350eb94e0e34392f0a70315e4283467d869a19f29bfc52d06914df614d90b105454dee3a487e2a6f30fa41be53778a924b3a9bac5970b91450623a9140a6e711ec20384e0a6e344ac094536f8e9220dc37f536d8a6a17c28acc33522b21d729b5d237084d4da601f8344a6cf18dc8325365897e1a1c3cf88390df14d8e1e487b90df120b638e882ca6c3116c0a3535f87fa29329aec57f26b70adc35647f18fe2109a9acc6c10ddd1cee3d7873aa65b4cb488a53578b0615e41a253458d721a049a25355860e4d329a9c00f01e94d4633482b70d5d4d3e3d18834a69b1b34383534b8e921d1a9a4c6c7095d4d1e35c86f8a68b174c37c5343896613629a0c77723020f2424586f8a67f123c37d533da18246044edc9db22ed4cee32380ed244d4ce62839337874a17841ed523f88e648fa99ac6b926671a0437c5105821a441493e533185f61bea997c01501e94cb638e883aa60b13e433947a58f4a108a95ac0832185295688292da94a71a0437d4a518bba1bfa527c63b25690f5e2cf83d7075129361aa83dc9497497495986ee94931a048c24973869a0f2a09ac0390685048609a83e5149e4c1493d813502420f949828a51149e173c5268a55265629241f38a4b21ae294c90f87bf218225cc066806318454cae03b8581019e03341c9803f1c1b01ec04d4a5194aa293c09a83e5260a173c526812114a2172c1fa83eb0b5a2924525847b00ee0d5496783910af60d2407580431c194c16527813507ca4c128dfd1bf02114ca641c9327a25a04da991c47d09b1441e22384d8949f04d41f28121149e441c1f983e91492292c03b8581259e0e4c23b9323019e033401f80ab069213b42969325833e074a991c135149e0fcc52483e5024201dc883858107260fa45258157235a02b41d380c9007e026a990c2ff228925ce04e80ad12e64c7e0888132a62b046c0a65107949e441c09a52cba4f204443ee90c102653ae603b847f0b064b3a695c5610fbe49e252bc7b9079126b619a875d07761e9e3d787c48b6f06340e945918eba15843ef84ce826b04d42c889ad081229242068a510806292c23885b714a615546958a570f4e0422154c33505521d7252bc34d073a1ca43978777214a0f241ba85d3066a295c5268475225134ae4d685910b6e103452884091492294c2aa840314960d341ce8a550b5a175c51bc3c90c16200e38d88028f4f103469580e3096603ac0748a4d262a28da2dbc9ad0b22103409a91650b9629448b292cb14a916462c88a4f0f4e3ae423691dc8b231e9c2c88063149e11b475c87e123b204322c8c0e301ce03940758a4d149e26b43d38eb90fc247643e887df0f5a1f7423684bb021a16dc2c88a54a63b03fc00f531b8d024bc635c86fa8f4f293c3d392f0a633046c0a246dfa4da1b7a84bd0c124713af623f8583212e0e523d3ca53149e038c23689ad026a048496f80eb01d21f845268a370f4e11e48f282b70cd210d475e83330afe102c2028a4921a2292c0eb834d00c60dda75eca511d7a2952985c66f086d4bbe29483449cc30cd4730527b8966137a33ec5d7079d19de33e84f10ced435e23e84e09bef418c86b8260935b04d47714895899e158c21344d581fe0382209c541033d04d626a8413026a294c23989ad081210342018a4914a2292c2aa834d24f604323fbc43709af434415144d5882602ec09a8a5308e61fdc26a81510812103420184d712e629245288a4b02220e741a68895113229346fb81090e5243043bb92bb07920bac2e885d314ae485e36087089bef038c07491a10cde28da44cc0eb25dd22565288a550b9616b40518df68fef104c09a8a53149e485c2dbc6d325be1f848ec87a70fbe1eb43ee877708e6226444a91150212293407180e901ce039498584b5146e2944337840b080a10dc5248a4b066601941a687bb073a02441ba83bb07921c543fb85b6a42f04d45298a5521f6293452792df0fc247643e887df0f5a1f7425d8413018611cc08480e301ce03942c8c77708e6226444a868325b61a7c31d86410c7a152490b8a4900ca15541b583710a9a29443e58405090a292c1de83bb079202442c893178e2a1f4a90bc477081610d4528837f242d4c5623a921c88274c54209813514a605444b98473237e043298aca4f099a104e209930582a24c144b95313a57644b441c930f8baa1bfa982d2fb26094c263d087d2a5f746fc88a528388f613628dfc111237e1ca2209c121261e17e497d9309149a293c96f87e123b21f443ee84bb00c61b4c09a8a5308e6068408480e92506104c5244c5b86d61f2a209c68308e64b6c34f850d06d61f2c2098c5b0ca2098435a8768a61f4c245268a4f25f604d4529930f14a14c4628f8344a61f4b7c3f091d908e64c2c084530d8bf60f22985c4b508e6038c07486a1146e2924337847723414c265279307a5d24b7a97dca55026a294c87d8a4d2602) (q (ReplayFast.packedGroup 6 0x170c37686790aea14ac31380c128e552a60748e5aa4cb0e741e64e5f9cbe51ec15c82b308e6191c077936b1cd619fc90a86769cbf21fca3d847327961cac2b0926501d21f0472f82fb1679529e31d9226a92b170c3785491822211cc07482f920f521fe0aa887ea7b7174c37f51c7a38e1ca298ed2150d821a4437793db0de14c36080931ca5cb0fd41ce834d25c926b61fa839d261a26b243fc2b3057251ec43f9491292a2adaa52c0eb08ce528e088907aa943100c26f53b5869a0be49da549f8bae2ca2a4ed36109ba11248dec44b23794ec69d8869e90ff525c43f549b88f610241cb536189361264182936129330c143835497a8f652560748e12a927112438352378c8648da43fc87f292351ec8f4548f881201dc23d8396a91b190c77854899592155455251e981d6384a43fc2b310fe2ad48f487d108e6522493e487fa3d24764159847325b2103425984e11572112c8f3898b0222043403180cd013a04cc3a5883b06420c0c43f8abaa3d30acc3a291e915760c8418093bf1315522e1808320a913155454e948788f6102427051e986061b3438391e92472262aa42c7d10d3d520e2e186eca9030cd476c5237a46e108aa1fc0ed287d51fe1d484aea76b028c9da53b7866a4edaa3ece0704e637f2a3dc2b301f151e633b8ef0a2bb457421346cb8d961c32a3bc5b50dc151d62c0840b072551ce2e1821ea8db51b4a3a94731ef208146b3547583ca07ec0fc8d68a8e707b40f78d78a8db51b47888d5303e63c02a36d46d1aa207fc781547183ca07f40fc8f90a8df07b40f88fc2a8db07a40f38d54a8d7035c08154698082519e295818aa26f155489b5445a88a0422a32c0770725518e2e18216a0f741ec95d546180860d22a2fc6ff13ce1a7aa2ec5390a6e1172a2dc5b7055d51661fa9158a8af11b459c54558f5a0efaa19c3bf0f4e109a81dc51d28653fd60f681f91f053d167a28ff520763fc27fac27704f63cea7a2cf451fea40aaa29c5270426062aa28c2fd1575513e2aa927ca2df1ae48b786fa913711cc44d53d588e64f522d2c2d30b4a0b3aa26c00503c1512e20084dea89308443b753df80fe4f7a636cc2b191609cc6364ff584e63fd2a23c1df0a0d1dfe3bf883aa8870dc476c542f81221c52a10c35507fa0e5a9eac64527aa49e24edc12113b60554a10542b8afa0ad48a586ad08ae199c1cb940ba8160e3aa10d421285d50a638387090d2220a48c694198cda1bb29e5c0e90211276e090815513b5158e2b1926493b74f2c4ed515fa256457a07ec0eb1ca503e607e800701f14f2e0908825222a1ca486093bf28514626180831c93b750ac9e589db0242510ca0c80eb104a229c4528a7d15021a0c88a86c123121ca431d91790dda16fc41492150e0a0bac8c682ab04c64642a22d1d90fc241a2a0cc12113b64f2ca159443104a229c45294191501510e0758a7b222a1cac8ec912b0ac21f843ae84cf076a04a40a7811112f9510623f857d071d50fe3259188a87b0c0417d8ffca87714ec0cf542d8d02507617f931293b704840aa89daa7ff4efc896883905fa1a1c98753eb88c626b292cc4b324b14f7636384b308ce03ac341923526d5496623e93fea2ef04a49f5873493b70484a0e89db279629c48bb8a7524f21f843e892db0d0649f43e0863b0a92155c0748429147a49649e7517794e24f2c2fc92790fba43048c0913b27ba45dc7ad8a3ca2ef198c15a942d0d59276e8bb93cb2792276aa1cc083003d4f260a781208fcf020c3f349db824220944bd8a7d222a1a0c3949103267643048c0881b147e276c93e8a810aae4f24a1b525985664962a1bc303063950d633186aca85b50b4a19c51b0dd945de09093cb029e45daa18c0eb084d50b6363811b06020b5486586eca2ef20944bd80eb022241ec8bb913b15015096122860ca83b0484a0e942d284a50be0a78978a85b0484a158a7114ee4f2c89d92bd14f110be35c842ea857507409088252853053c4bd54278faa1e52a0ed41d284a5086088942114e15096075882514fe27ac53e541d82425074538914522760bfc53c541d824244eca0e80eb0f822a02a11c11128431f1ca0fd0c10fba0de2a0ec111238a0bf48a28a7ea837125c26c54198d82463c34692d50e0a0c649405417831a0752a0ac0ed0211504e31d87d125b5504603f81e0a81f4cf43ee540d855645e4394540b80720d22a04c331095d501e322869aa80b0acc0ea54038bce0f6aa00c2d10dfd4ffe360868d25aa1c1418c928f0d661bc432f86530a6a4f5a9fec5790d594af634392bca7f70cd480a53f98a6a46ea8b6c6b922d94fde22d814ca7eb14d428e8506a7e746ec38253f1a1824aea92cd25908514fbe2d3808903c14fb683487e10fa24be29f5d0c122ed4fa63be91a3225a4f9e41a89daa7cb0bec15553e38a4e4f8601e818aa7bf13bc0f0457b8ade15ec28340018e2e00029eeca7913b625e29edc5230cf14f6629193d78b2e141a9ead12725b54f4e36682d2a7a3160c35953cf8fc247643ee9179021204340718063053e0754131818d05594f360d78fb8a797119c2368a70a7930acc21453c78f3a1d5a9e2cfd7084239029e1c5eb0bd2141a9e0c7050e0e174417593b5a76a0f3a9dfc11122ed4ef608892baa7770d7c22e53b981de396a9dbc4230f4e0f0a3f2c7e508454ed63de874b0271) (ReplayFast.packedGroup 6 0x2cc6fa40a188ee0e5a010c2b305722afc23980210142053c4c682f9022241ec18c814b9af6049c7dd40a1819e0284754402180020acc46488c500420bac17c898d029e52dc8f390e50f29008615982b9157e1a0c23981a100420c6475840a197ca2fa4341847300c6073403b810d1d562a7c39483670f95008646388c318a23f347528c53029e02f4059898d1a0a379408880a1013e41ec95d80e701ca1d1438787a30e3e0da4035400185660ae455f868308e6231c461802102960c640a7898d09820be4088907b257603943a291d923460434157819103260d8c6288fbb0f46049c6bd80b3007e03046f28fcb1f9a028c04f836f00010d8e15982b9157e1a0c0a5814f131a0be408892bb0e8a468c157847320f60c64116822104560d8c5b280bb16cf34c40938dee96cb052c18c82b3029e263417c82b9157e11cc088907b0d064aec3a291a3055e0884116822b06c62d943e8800516ce05dca3e85490d3d2d9e51f895b04a22af25b2cd6b024e3e224adc1e10b4616743114363800a02cc04c8df32186377a0a5c0730042001415982b9157e1a0c2398415083e06840a5803d013200fc51f895b019a02746628251157a39c454f8dc707ce2aa40568363131a2ffc66a8bfb05f20da485d43638d0611cc1b78363021a2d9c5b291cc9b8f39ec0fe81e51dba512474c4cc599a23aa47378ea706de146419b93c702e1256e04c8a3f007e00f401d8073000a000c05a895b198a11dc2058431157a12d42d8825123e9331651f8a9f081e371c0e9819f0a82372427b81e1198a373c66883711d4d331666283711b99373e11282331d3937266e78eab04663b9a6e3c1c30c3618646e48e851b8e07f46e84e85846608ac7474dc99b923a141218eae92b728fc55f83ff080a2a7c55e85550b6209447568eab0a361724372c4f70b09052e00280030d0611cc06280cf013a052c4c680af05f20ffc2028137153e2af43a285552909052e062809d019e1a0c23980ad15520e749b387b70fa2476408480e3029611dc19d895b0869052e54f868308e60f940a58aa9097a0d341ce86e5018a02741e587b70f46121ca178ac3060a0c82a17c2fb14ad1b96341803b013200fc51f91ef086212d456082e70dc9052e202942f060a02b40a58149018a112c24d944f807600fc218542fa996279c239944f1579295e2ee834d073a295c38054278aaa416a9b3c3e5079a0f2c2eb834d157a102c54f40a5a97a029284ad2b30de1397e2a49474884b1b044148424953b17742028aa8917f08dc6f148bb85aa4d9c167487f8a36074a052c0a50f291b9621a84310c7612d43728ac08fa74d84a4c921508624684364833f0ce91e56a5e814b0292040484a46bb80e601b400f4485807a514a20ace5f10fe0acc20a82b9157e2acc45e90fb1581105672f82b3082a0ae4a624415904a11b493c82b31cbe1a0c45e8ab9117e22ec20a846d0fba1f7c3f087d123b247dc96d927d0c7a19042a5810d021200948b087ad097616b41fb854d073e0eec19b87950faa1aec09386e0873f12141ce839f0f961f4c02787a08a9b0efc1e1839f284e0cda20ac46d06f21f843e892db24fa209420a8e5f05662a7455a846d24f21f743f090c123b20434031854d285e102c0a780c91316027498f542f80c652e22a6c2b31cbe2ad42a48e5f05662a74738840b007e0d242928626882b397c15988bd104a2ae4320863d0d0622fc45d846d0a9a0fcc26787dd0fbe1f843d691d907e611b425d84cd021200941b5806506e21f2c2428415077a0eec2d5942f0fa544e63669138a95701dc066547b82220bf48c5532ba96a4caa976c5810c4922f672f82b310fe22f455992ed131a4cb4a3d52eda5da397c159887f117a2acca5282fd29562b0aa3dc87f1cbe0acc45e8ab328f6531e3949114a8f70acc43f88bd1cbe2acc07582b9157e1a0ca3d917929a22b0c17d82ab055e098c1808e3b045a1c0435b94c6a9a352ac97654cf8602531e08d82d2a5db21fc72f82b3117a2acc07582b9157e11cca63833325d9533608d8148a9972af434192e71585531e15988bd10fe397c55980eb05722afc239911511321ca454f9097131a053c03b82b310fe397c55e947b23ce112c22c839107fe2aa42eb94c6a993112c22c8394a98f39a419083050be522f672f82b9056622f4a62c825156d22f645e94978c76449e96d912706f122f61598e5f104a1a0c23694c506f21f743f091790fa247640868063117a2aec18091cf292e488a45ec69f0a9222f446086c1060a526437687090892115c4148597156a278c8fb8525072a2a72a62c2b31cbe2094a11898aa9870d7405583dca9830fa44c4547da3b2468c08682af28eb018c2db4eb3855e15242db4e7180ee51d2701ce0328fa09e413a8e749c07380c759827f1ce152fe3439184a97b045c07f8146a2a7192c8a954bb84ee0aaa372c5b50dc952e620580ce89ab045c26a54b781fe479a372c69b10561b9252ac47314aa0422a5ac5c30c4d397ea5a94911cbd52ae18186c10e12177c383869105720acc903931d2956126c91182d504de00540f054b59eb60ae472f887f25f62ce272fc2b91cbe03a443f94b30f82271aa59c14f2915525e13193e49cbf397c18c9496a963157c03594af8e4a1fcaa56c40b2655397e43f8e5f292e3d6c0a789baa9570ae415992150d22))) (q (ReplayFast.packedGroup 6 0x1a4436092d51dce1bc437785c30c7619bc7e590bb22023b2c0b2821120e20c7414b8753054a368472e9225111139760d381ab1e25368672e9011024e36823a9d2150d221a4c3608ee70de22fa485d90bd25aa170c88086ef1f96171433787090b2e235c1a481e304e21b4c18587531eda3d9477e80310a323f3417447538d823b9c3778be90de23b2c18e8297242a1a4c3488211217642f47e581e304e21b4c1858eff21861d4c3c182e91ecd430e287817302da00b401581b11a6942f60b1819b002641c285dc2b306393f363c0875102e53f2e14a831c9dcf098c911489588c222525f4c26324462fa2766c8bd06392fa6360870925aa4c7437885971d9605945f492149d97098c1674ec98a560612757d03b0b0d3a9e1048f029d4b10541604e9da42a1124360870925aa4c743788e8f25353a6600082c097d3112436084b51d1e2fa274bc0eb1c6d3a3e25a866b217a44fa629d12b025d2fa6629801917d13a2e846812c9d0f3c746af82031e853a166a68eed03ee3a7a73bd2f50d3d37960c78f6098a712d436089e30cd6314c3754ddf836606d46e7c1ad1de9373623585571b9748a493c4dc7831e3a1a5f4c44911ae2fa44f180130fe536967f68e43050a3c7a629c44913ce44fc2928be9803600744f14ab18a4e061246bc0090016278a425c54127211fce07a801f065a10c23ecc4b50b7e19ac37547d38e121c2c34991ba8b6f0fdc267455f8fe6157a1a9c16302c2074a000cbe9000211b4629841505720acc1a987d30632053c4c888d7224e0de43e0863b0fba1f8407191790fa2476434f810d00c61f642a482b30572314c46b884b109e105436682d321020b54a49870704c6168c21a89e3055a14b42db47d99322126c2569493149d1f4e1a98c5317d2000420a82b905661f6433f88d7060a2ac446688cb0fa52ac634187d88fa702943e080e3237a1f4a46bc68313211f665f4800108da314c25d841505720acc3ec8991224e0de43e0863b0fbe1f8407187ad0fa2476434f810d0a92018c46b8477259e10d44c494c106661eec0938ec691af261c1b588d68fb30d4c5f48001082a0ae41598305297a479c225845b020248546d28dc715621f640398dc903a6067c29784ed274e4684021913e9b93010402284309b8f4d841a94da586a64d841a98305242a52f45f48001082a0ae41598ab10fb2369428e833f227d369620a8305242a0ae41598da5008644fc9d394989b4b0c143e94ab189ea002428280f50cea4682469c4ef0be11f66a5e80a501ea0cb44669497086d14be0cf86930a821c321a9cc5317d2000415c82b306a62644566814f06f21a1c3ee917923020c0417d82af0dfe08b475243a380e6074c01e80ce86a72fa4000846d082a068446987c106a604348ec87e106f10d4e20f80250d0611b425d912706f203943ee87df0fc245e48c087d102b61a7c2868ab10f460ca4297804f06d601ac38f87210e4e0d4c38787d90fae04541d1855f0f9e4d1435e86509563121c99848d38d062fa4000846d18a612ec20a82b3034226540a791270f820de4072863b01c6039c3ef87e10f5a1f448ec869f021a234c46bcc110f45234e031854911a6235c1a5804f06d62a940358477259e1c7c21a839715621c3c19983e501221eea6b5c0a3026d34c62358d05a81e49e2212c6f1084a1bba669c2eb2289293e3e891d9149d057e23583f925ea47da0adc15b02be0ab2662d4550fbd314e08882f9257643043ee8be906f20002628c2cf05a6047c0f04be982aa2fa25ffd3a925b52fee0b38165059d2fe69b8874297ef11cc0844be9a2821052527c473149e4b6a5f2c48b0791293e527810896cb11d42588a9d0c6641945b249e7a27e279c8d04b67a0e21bc25b2c6750a5210c254ed1a1227e036c4f3c04301e9205624c849b05a91c5e17e9401277d18a62058581072d15ee35c869b13ce1be21b4d2b3274d0d9e83b8363029a2054255835d07b90d8e22c810107ba01461d3801e80430f841ef845909560532000c2b311922314000836300420be44c6814f014900861b1802100020acc15c8abf0d0611cc46388c9118a06841b380a51d4a2fdc5fc898d06d20abc745877d0376070c0e0912d0f3e39dc7658cd3026e0144013850f02e214bc1b580a30e2e1d5a1b4c22d04563b346e5813707a61d1c5548749073a4d9a1b3c14f018202ec4c6811120f64aec0a5874523460abc1158b6686c7008415982b9157e1054180836306062b0a1b1c98d09820bac34184730dee0d8c24784870d724aec56087450e9612d48e787d123b21e8c41d863b021a532c34e840b06d62a7a1b1c6f706c620e489693be86c72b0c34194cb153a1c02010c2b306ce0084180898c80430d9c175836300420ae41598abf0d0611cc1b480cd038e0734a3e874527790da61758683013a04dc3a2874b234620ec157822d0d060bac18186ff15850d9e1b180010566232446280a5131a0be401082b305722afc341847306ce042439490c122f204dc11582ae86cf0acc15c8abf08e61a0c0108363082a2fe45fb8ec9119223140d0811101ca039c95d874523b2468c3d1810d055e0aac1a5804f06d2018c1168221153e01ac7668e9708ee0e5c38f85a30af61dac31481da86c7008415982b9157e1a0c2398319029e263417c811120f64aec3a291a3055e08ac80981271b4a) (q (ReplayFast.packedGroup 6 0x31742ff8b0b078e2caa50dc517182505ae0b58a1a84832ef45dc81d082d705ac118824082d705ac62a4a1b977e32341178c648a2f130c26481568a13175450d44b988d23412122c6b922b505b618482d282d708cc1168bb728fa30d2016c1e318d6091401682711776009c0b5874f0ec212e40b68063098a131c2648509177217cc50b85f903a6098418585170612323a5b0c6811fe5145e26384c905ea0bcc4b74509848a32ca0b6c217042a1314264816d00f602bc02d80b317c208845f1402d848a31ac25c84c5099200b410b821502da01ec05880af16de016c1108b6c82db1314263816d215a14245d88221175d142611294b482db31041128bbe805b0914635802d04222e8c5b084c5098e13248568b9104562dfc041816c805b09146358bbb0972078c138821f00fe00b43a787610a122de46538347177e08bc646851704c2181c05f8c9a8a2f131c264830b0611142603f8bb90a122db41158b6301662da2284c4c5098e17cc2fc8bb9068e30e41158229176e131c2648309061609821a3c4c5099205b602980ae805b05b40168513190509166358bbb048a142428b402d82b205bc0b5816d21de00b42878513068d142610882710a12078c116823304622f2c5e180b516ee09825e5c4c709920c2c5e58309176d2f2e059947d17c12dde30185fd1931145e6358245098a1324113822d046630b45d8805b00f602ba284c15903c61d8c3a8816f02d605b4013802d0a12143c28b8513068e08441138c3f1796310c2169460868f0d1c64f424598d612e410a822d04662e44a3e8b7e84830904618947d048a2ed21a3cb7717aa32ac649842d068d2ef626284c70c2a17ca5ddc4b918552ee626284c717512eae60a822b18352ea62d194b8942f131426385a30a6a17da25cc4b9041a2ea225ccba90972285c250849f05ad285e1448c4a8973084c5d58175188e285c25c4b5f85220b5a50bd21d1772131422984451a622d7c50c80bd018202cc5de8bbb0c0e0fcc50b8a0d0afa0e5a90ec4c5098e2d7c50d4bb9898a13244b18b5f818202cc1f48bba8973311c1098bab02ea06040bf84b9098e130c2648493088a28ac4b380c101662ef45af8bbb07660eac0888bb906920bf495d874322561f3c09486b901c6487451454c18d661abc2b2919ca97b11842674c47844a311aa5cc5410bed52d61158c2c98171c8c3b14bab82ea2e241068be317d6089c6058beb044a08845d58be12933150486c5493805605aaa3ec4c5099251d6041805b015d51560139062a8a700ac8315401a1a20d1401c81d6a76f0e1c8684e43a76e390c13f8f1ea76f09d41398e18a753177437e53a7869a0fb41e553918bae0fc41e6537188b6104c38253678c6609ba585c3e907e62c2a9b0c5970b8d4d0623c84b50cc244fa998c5e506b60f6a1a3c3890a3e00e41a3531d88c64eda97ac51b0a461aaa94dc23304863d528fac469099d42f620286209fe711a41a683ed0bba133c9a087dc9f97016c2974faf8872133c8c392ba9d9b1a0c2ad869c9d5f0fc42e989df0df210ec21f84cf26f60f224efc83710721d244ef83c90872133a753c5d325ca1a1c9b74c519af23c441048fc291af15e435848bd8072147c1c4834491131674293820f0b912216106803d01351fd61078ab08ea71b0490a869317f6235c3a986f10dda0c7427984ff0fea488a3a9c753096a2fec46b800b09fe0064279830b0642221404d89db1d9a07840c3946c910b1d4c25a8bfb11ae12cc00992150d2619fc360870925aa170c18e88bd03363c4c3f988851272222c2ab8255031e3d5a442c885104a248a442cdcd104a22223f9c927129e42f449e475397f6235c005801d0032004c90a84490d821d4c8aa87f28ea71b0437788850c762fec46b875323ed22165fd88d709fe13cc90a86930d82170c62887f506391d4e96a931d17f6235c90a86c10dde18ec3a986930e1217e47e590bb1d5e47d418e85f90c760cb427f84f30cfe1fd419085f102aa3a9c914815f1e4a3fcc7d781b1110948a69128920a3ef4894491514988e603ac8a451f5a44a249a8dec7ff0fc53f3625a83489d97002400b809a9d3b115c2248d549b9f149429486ec9aab0e54061838e99db27d42aa89ee99bf33b40d881ab036a337a676cdcf0366069c67648d78d82355427792d50e1248543488693063a3a7420a88d708ae46f437786ed092e41c441485f11d963f348858d5f9abe47d47e44dcf9b9e338a6b1c205034e358a8facf1d040a361a6afcd5f1e7607ec6cf4d5f83f207fc6af51bd863a105496a866d0581235e34986911e6a1bb42cb907111ad3cd629582950cf13c267848f8f1e6a07947e04f09a37a079c0fc8f08a37b3c640f68f7e9ab7356c79a8d9903f63f026add1bd1b0207e46ad51bd840a07fc78c4e9d8d8212d48aa8e9ca1cb00d403c4ea788ae11241ff838e9aab4854360870921ca278a0f8d1bd1d4e35a40f88d549d4f07dc75351bd9b363cdc0f78f909abb35740f982051e1535766b881ed1ab943962cb85a3102a1bc2861c5270dd942f61fb93069f9b0c84a3680c127153db6001800f01ed3d960d381ab1e213c4e30a91009dcf0064005809a9d970c2c4ed83208ea7098c36087531cbb488c37847538d821c242cb82630ea631426d0c93d0aaa241a46bc52711ae061a5f4c527030d1d4e5f492150d26) (ReplayFast.packedGroup 6 0x2e8e12b86810baa0bd45d153fb8bae499291ed23d0625458e23d83fb22c54fc69a583ca84bb097c12e8428a6a343048c0935099e305d434187d1234633c496d93818556038c31d937184c60a828abc10920f61ca42479156a53f1a0417b831522421e1c247929ea6a30bdc973ca532587123c95d525988e61a7a91bc473258520ae34c882b0db9487678d8ca71f0145768ae86450c862a428aeca990c8e2bc28adc32f083211728acc5b10c1d441604b8099003d43b6880851b0e9d2dee7968fb920162dec6c94d859b0a108469a4fc79f7a3f1c2108e38a01f403c7298421200542b61cb83910a3e0d223d2c4110f9d1c4e93288030c210dd63d2837489d71c4c2754ff390ea21e400f4a4d87fe29327abc69104dd3c662d6855507ea0e741a68a369e2711ec1fd84da9dfb0cd491b4eaf881652aa745c4bf23021f2c2438a529b9b100c26d844708960f746d0c4ab028933c634184730d2e1f448ec91a32592042c157854900c606340e981d502ea0afa66fc6831b9915ee340857a996f118ca2c4cb388e64412042c497010932be23191588553118c154469d88e61a72618c2b91861305e1598c1699571a1c9734b0b87ee2c2a653c1e528dd32962399456993f11e49a847a186521e82400c1111001326e29a8f12993301749b84c9380aa51aa442c07f11091cce23e928e82df131c399415982b205ba647d3f10f7d18de31a84fd09f217c431b870c97c711d45f14c8d82a65272641c29928d131e6259932298d71b1c8aa4c6584d6464262fd25922c901461f083df06ba014262ec6930d2246ec8c6870898b3105c87643d7895e021604283d6904f0e744134831873a20c262ac2a3053618cc339469d8d061a72627c39d274d103e1f1840e987b0cb419784fb09e611dc61e4c4b8cc61bb2623c64b22b922a62d685b51151310e41991610db9310623a84b1227d30ee19884ff065e13ec2018c3a987f0cb419784fb09e611ec2048c3d871e0e4403b8586987717bc1ed4c398bde0f8a61bc09d00c60312256c4ad0de130d62eb85dd12a530866d0893884cf337c61082671dfa06bc6784c318afe07520b4c16903e2081c6ae4c2d859612ba466c6c70de1230619688cd26822302615c3e907e6240a614c3e9073a3314a5e4c25880a3092613c3e727f53096198832f2805308666f8d0b1e3206947ab4c1f865a0cbca204c1b9d1652f260bc17503ad305619a88e49827243c19a8930980f05d414e43a7814e0e9c1ee4bf5a6c2171c2cc87048dc744ac8b0926d0dc526b61a68471066a03ac3ae82a90f7e1ddc4d64be98ba2152430f4be3896210c25f0c56d27010916088824497bf503c96f4bdd8e9620ec5284b9d97ba2e7461e81f9182d2e760f38b9c97bb313c60d81ed18752f5650582fd12bd2f3e01f8bcb8a4a0d225e1cc2b191607e463545178a2e00ac50d812117d62fd45e181e704022f8c5d88c0697930bf45794bc397d62fd40ff8b88977f281c500864314112eee0018005015d2ee658285dd15c92ede0f082d6976b059c0b282d6976301fca244baf8c72141a5d6c847228a229a50dc30b14352eae27b81e097470c5488f86fe973b079460f4b95807a2fa25c8c521171b00f40c34b7f8c5a076a5bccb79172a2e740fc8b8c96f32de460d81ff183d2dee0d881fb08512de60fd8205189d1d5e35a87568e9b1d340b94b778a42072c5b5c037030d0d1e0e2834696c71c943aa474f89ee17223a6c74d0ed6076a1e3c39d0d723aba0b5c99b066a265a015c02b18f20a2426384c902d6128424f82d282d72d8c184402b98d600ac0b583c716d6068c3a74b6b805631ac61c83c7834206640cb853b00ae0f1c61381b516d50f1e0d081b1035e0f1a5b9cb070bba2b9a5b6c5410331285e14482d28f0709ac31c47658a7606623b0c05b032d142602b819a885b015c0cb43c796f6015c0cd853b19490d1e02b82418a76066a0b5c241042e285c5dc816a848313142638bbd215a05ae0b58241182a06c461b42418356068c613416b9836317c0d38c30805b127c24994948057286c120830b03c613142638c8b00561e0c3b283c718d500ae50d802b0616078c138802d051e0a6465b82e90056128424f86db02d632ba016c02d024e2f720b5c20f05ad00ae120816b14360c2c016808d03c6131426384c9042a142404180af068e0b1c015842d078f09842fc85f31966131426383c68e9f30541168c28885b012413887630ea21c8ca498c1f16d6008c035812717be2f2418c80bb1eda0a74612842d06de3082015c04904e2306c6278b730056524c3aa872500d6049c5f58bcf063202ec7b6829d18ba10b41b78c588a1300b404682150482286c18581e304e21314263850916da32cc2f98bb90bf22eaca49874f0ec209846354b6d83c614241198c6a8a130c2c5d68bb529261d3c3b084c5098e09842fc85f3177e0f1e2eb85088483286c016808d03c609c40ba821f056608541208b6d17860f1c1198cb28bff012c03543c79856524c3aa87250056023426284c318ca090c61883c703ae2dcc025806b06c217fc06443c798ca071462f8beb078e2dbe061862496db51f40418347039d17fe30d840e82d7286c016808d16da05d410f82b3042a0c6c12085ff02d52db626384c9191e2da617d82f912dd2d8e18c8c128bff51f405b81ce878f131426180770186))))) (q (q (q (ReplayFast.packedGroup 6 0x1b349b98ee308921c1c38282eb0bce4aec3a18561243e2b4c1f38ade87470444a118473018e46ac3418a9307460f942058ad5258a280c39d81210e7b0be4aa1473b85ce02542da873d145e1cec9d043a3818e508c87d8aeb0222471457d847323562a4c3418dc714060be43e387450fa247648d1869f021a0abc2a48063031a033c06681d3074601ec0ba809a946f115c2248581146d371e20b84c7018e508c341869703424b141618ad508ee0684a848dc6a58f1a04963473d85ce16d4517873d0dc156c617f8adca9df3bb4a778ee8ab5f18ec21a55ad8aaa156c5025221a63644d4910507da0fa04caaafc3f52abd56ae029801ea5e7190c9794efd88de3bf29c7c46f271d569e189929da53a04b2925c111101d031e9258111018e56961779120818f561412782f3018e0c2c34b91411d7e0b0cad395a4ab5355f477655a78222550eaa192baab4b529453b55a3806a03daad0c7730d6a19423eac7d5100928be04a812c84bb097451782591509492ea069585018e449483982df0e8a29fc177830b19e2492aacfc18f1d21567636c87ce89cf038c44d417383b6139c0b9554fa0ce0ea2211c33508464e5236ec3bb2a9e1b72acdc33b2386513c6e48046a29b453495d55998ff2179c200849709320f6c22b8704a72b0f9c9ca55978fba49e2acac07b019d18463088803079d564e179959184ae4482931d2631039563e07689eaab1b0ec409640c7ab0a031a627c0a3189d562e370848b077556262058626a91b3ac466e81af1d05031ea0680c72b0e4504560471b8e361e3a063c0c7281b11ac93c87dd0fd243048bc87912819031eac29589018e1a5c33b948d08ca4aac44c8aa2a5e70fd497940c7818e51e6ac29588818f03e4a3c830b0d2e4aac56080eb02222fdc70287290e560b14860912b026604a404e808d081201dc06355899572561e16d9124ab0b0b8489254798c861a5ca3c540d8d060bbca0652fd87d24bf2ac1c5570aaa27f2211d52d0845560619a8422a5e70cd42aa92f288471194211557faae612baabec52506814bce23792f2aaf70d541ff90ac8cdb19b432d8506aaf3100498047e588ca1f929e0c0a3278155de23d83fb09b146a610b82150b5246a2ab0d0d12ac20d12abac24f061d4bce21187c50ac2429440992f2a15342a434d55738d9a51a4ab8c2d50b4f169c1d4556f857e37b2ab6c555259155ae27685f0a36b11d48da556988f60d541fd8390aacf05d41615565811a0f0aab1c36b0f4555862928216aabf15549c282a90ac210fc40991f8aabb11d4a279506aab70bfc9735485a5665212aacc5d324ca1ef43a4874b106e04cc2479332a8170fec1aa847b2816458aaabc54900c6458a3fecad315be15541ce87fc9dbb1e2c18a4edb9dba53bc76d55558b564c5a99fc4730d020bdc99f4ed39da64ae476d47f98bce1004a2587f909b1554e8c68704aaa3100ca61554f866618ec620554d95c615545684c4781da311aaa5c1e51e75552628d8584aa8f095c1278a7aaa8b094c12b8a24a49728a4341924aaa8733c43a2554186120b52a9fc6930e19503609b82af04560c524f4c2ef2a760c4434189e9050609dca068bf693d31a0c96d89e9244d54f633585c50de54b9e860918125cd478683d92bb04ea4782a9dc68308e61e1c3c591790fa2476415592db04fa042284ec3ff213954e62aa83f50c2154de12b8abcaa6b1b04a4a553387d6028c9fd553186ba0182a97c3eb014604e49a593faa90b1bc4377865920e128de03b83968ffb182c51b87fd087e5212a96c7490f8919d627a85050ce954ae01e94dca75b13b49d655299ff209fc7954e439c863c9c7f582791c95549e27985030ce954962a081d486b313b41ac552389f6140c34a915aaa4313cc27d8584aa3f073c86481d6987313ec19784ff066230e29b5c46526d527a613a89e8aa3b1054192551ba3021bfa9bfc04526fd27662aa89d8aa33185c38255179b9e0d02a8ac4ef09ee161aa89c2932a2301040c4533f8d3620448609181267e4aeaa87c38b0b19543602094e0aa1705d41515509832e066402e8544aa0f11d48da92ef17c554164089503a30232aa7a1c1f91e8554060b08165042953fe33787f69f5b3ec413a8faca9fb075c0e7853b20e951f6181947d09b953ee0ba821ea9f317e42ab8ceca6230e1498854f781b60a2c137522188ca4882a7ac527031153ce2e58eeca9e316742e354ef8a3616141acc4f70b8d01c61ac8071072953b627784fd0ce551660e8945903ad53ae7dc900d0c02402a222c445095d53a62918525086d539e5b68266a9cb11942378b0c93bf0e741f485dd13be1bfaa71c3e9099d5386293818aa2af0bf48ab539381560332053c0a72725537e0ee82d4a9bb14ac0c444eb85560abc0ed853309d54f9e3a293e6a9b71a0c3e891a325b60aac31d94d984c60a7a786cf951f0607e478654d786323b1aa6ac6c10de11e86262835518b1157e3d0855ea9a70c0c84054d1900e25b2a65c24d1f9153161ab85468b7716ec28354b99f4207d482854b583ce3a7aa55c2b3063552761f48ae2a92702b40a4547d88924d32a30c52528c151be1aa83a68d974d8436585c6a8d3131c36690b305a91fde8d084770fed516602b819ea8af058414d544988e6043434f80630a920752410c4771041510617f8b4ea81f175c9fd88030c1d) (ReplayFast.packedGroup 6 0x2ab60518aaca8af4ea4993c83901464c9aa04c35b07b9500e34390788b5f16bc370537b856a0c72973c46b25ce565a9b7c52702ea172234ac53d0d294c4e1ff946ea46f15cc91b526588d6042292ac175053548de2b38506a4131064a0451ff83e63e0a8f9d51b0fb946462aa860aa117059ca2b5069a1161b82350c0010639139e07194a687f311acae683f90fc2139c350454d8b5a0f0c193854c898b13149989068a2a31c1438385d105d649fc09c848d099e4dec1e650698a0e1b448f94edb8a921a72769c405280530de060862697db0d6c3f74bc98222482426745638ac641a245bc5d326de0df2417c2d102711ff602183908f2f550c3ee473b87d24994390d37b099d1c7e8c8918c87471a0c76d43a18012006c07a417182e20e8c1d0879b0966428c38f87210ffa1e5c2aa882f0e764f9a417c3f515e60cd44d68ed308062ba23cbc47315da1e5c58047fd82222b7456b868115ba56c498947c988e6155c41791148e431c841d084750e3e0e8c25990a30f9219bc62085f50a4a46523e4c17107461e6c23985cf080612cc85187c9151e553457480e90d02042445b92368f9313040b883a30f3611cc2e7847509660f941a68bc90aaa1ff43e48a9a8ffb11cc3fe4bc988e604442608b01152a1a040748109244e1ca4395863b0f9644ac54e925517d91ff607481090ffa22de03195d68f931a043db47218742173c20183e50e3e0e8c25990a30f3605c456e8ad715a2028caac471f874612cc851879b022205c436091292b7a450426f844905d6100c38292bb0ba21d0c3a385610e9211cc38f939515be03ac9c2471f95ae54cc5684511909607521d0c17108e6144438f83a10e422bec5758797866a03ac3ae955b0f7d1c860b88379228a1f848ec911517911c7e239811102e20e8c38f8afb18d62a4c07482ff20f51c7e0b891451eb656cc17f8a9a8a2311cc088817107421444a118aeb01d60cd49c2880f0f7e1f2404690c10e3a04cc61b81068a2311cc08881710746144447688e92b662a4c074810920f61cbc38e95d705d6429440e8063077a2bd42aa83f522a247e2387c127078514461d1817106f245147ad87e105d61f44ad988b3116e0ef4ab68a94877b1b043ec8c5c874347fc0b895d907422b54575807701d6575c88a43a1834211cc088817106f21f748608133013a576c75783790fc247643ef87ad104a1f040868aed11be238c07380e500960fdc035871f0e421c3c3cb809107420ef41df8511066d576e1bc87e123b2445456955d988e605c41d1942315aa01dcaed8a9301d25762aedc07708e6091c07195d98212575e08887290e56430489581330252027404680c4875f0ebc3d255d58f461f823dbc3f525ca174c1ce834d0f6e4d8c24387a2aba7468421b847721a1317662e8706aba33a0c0d18e90ab9318ec40c55919b9e4da288dd16b19e327a41884bff808203ea0b8c3a319e22ffc088817105e65644179879b22360444237935120f603a4564511b85e61e6c088846f26a241ec07180eb2b862d0a83ad11b2a9241d43754bff874633c425995bd05d61b0408886ef257618ec5ff4cf1a81a0e8c8ff817105e611bc34b8ebf057e31ac76382df02224aec83d874501d633c4538535188de130434082f726a2486440887290912123cae4869eab9f082475655cd87f2133aae5c44707b957268878a5306d64d3aae3c43125de46828fac34d23ea1f74ab1c77726f1372e3408dcaa5471a049514611869a0fbc308521988de1304340935105ee41e440887292576121c34f910f2ac61d128ffc69723fd3cd606280cf07fe02ba1eac3d5095d27a63c4912b24d91e6e259921882e31a5cae283a30d8e11cc4f484b321461a5c0b882f3022241ec89180e301d60b7cae18b1314b62e8ca4a8b0e82e309c436384b3214656f48a08ebf0dde0b0c17595170cb60a5c79a81a11db2384c741802f0a3205c43aa879b294a0cdaae2c2bf1d7d570e33791b4ab7b44a42249214a65718ec8da528b9096074a4f4d40d13d256f41d182f30d2e4cac9458257254e2af2ae0c11101d241eaadec3a3281a11cc4f486972b7a0bccae0825725155706088907b01c603ac1238b36ab7f180437f55bd881631ac75f82c31ce201dc06795bb807e56e66e78348a657102c75f82c50b024caa918c66f246153fe25a94feab6f0444ac949e988e627a408880eb153f0bcc83d49e9ab6e50344f48a9eab6f0e8c94c8c6b161956d616f8a2eab6731ac1d153a189321c1a93ac5f31ddd494617f8138a27b1c14632918c9db70be49284dc78a4a148c89f477b85f21dec3e347fd821649d489e47bd807603da1d1c3a3018e508c57c87bd15e203ac3fe8aff022211cc88a955f0e522b6c8608777214604cc24b809d210654cc57347bd818e0e8c3fe8aff28462be408885cf08062b9ca9980a30f7a1d2c09947fd8746031ca118af9081a173c57880eb222a0444394872b218244ac0998129013a0234065473b8fa24b221d1d0fb27421cec1d180c71b8e16b4a4384730d2e2b4c2aa83f51db6100c56f85d70ff9550e3bb9532a7430e8c0638dc721f62bb26e3d1410e7520ae35c868110551cf6239868327611cee063942307462bd434b85ad1dda172c088847323562a4c75f82c302221cf21d1c111018e0e8c20685cf0e7643ec8e28af28e7710342e78111257e)) (q (ReplayFast.packedGroup 6 0x434c16b53c79a9a3ac40f48e9e8a331e2c8e9433788f60feca0d93a482b3146419b93c702b159ceb398482acff0bbca52526f8d1a49ba8b7c6430d0245bab3ed26d0df551de1739476aaeb0b7caba567b81d61d72b3cc4b523ca19849a086eb00864b42b3bc15702e156f618395bcaceb47cc1bc56738f7e1ddc9ca567185d659be346934cacdb055484f551982aa45020a4d1fb060e1b3422d9519029159ae1148f66acd3123c096566785c20c5ab32c0eb0251598e2c19650acc311f40a984e0acbf054c94a565d8bba1c02b2dc4b5095d59662ee8eee8e6b044417b82e1025a1cd486093bcacaf125422e565585ea277a2d0c5a107513b768ec8edcaca7147c355474188fe1d02b28c47f072d54fe1e985f2aa2314aca8853a18d1a4e8484f545f82361b3418382d49f331a0437f4cfb9f320dc467d516785ea1774340945e8d9306645b6953e8c3b1b2430e42d185fe459c16893bcac9f18ec8e8564d8cc64d728bfd17f06f156fe8c095beac9712d48e7564981c646d2b23d28d13015916175934cac87059c0b282d8ac8359044e9864b137d59063228647138158fe60a88daaa9f553c257515da2ba2c0c577864b152d58f62ea85dd14d13cde238810889134f2c07482db0e521cac3e5912b091204aa653cf3728e2329c7bc4f379e223cdc0f58f02ac77119c08895e381de41eaa94c479096a14da39bd5e30e6e54a278fc2811e3d3fae13b8fec9e4f3c9c13d8feaa9bf0c0c3a95419803e43aca6f539b8b7e5062790c5070b0e1b4432b826b273520a62598f208deb1b0425995ff0de21bd432d88292aa558e63bb918106fa58de21f86f8a30b11b48c243a3a7d20e8a2d7c2e70b5d58d61fb92deac6703e472d563185ce28bab17c09505ce16d46cd562d8a6a17bc2778586ac570de4a8187dcac530c1c96a56278b86312a524c46b1491388e2368e2324f15896179811105c24532af8c4c1069a028caf88a569e433c8463c561f8c7657faa8cc3d70e1944de12b9136a9d31ae41709168a31f03a47f7c2db1e731a1c178911a80bf017c0cd4f238d1a4d52790c6c10d1a54648c786ea9c8f1a34af546c9a2621b249c34e4581c644ca711c7e91c2f1e448cc4e01a2f20a9a6ffc5d5258514de37786ad0d5e14dc9594dfd93c6225a3a6c4b30b862332274c68d0e15139627284e90e991e66a748437234211dc9b4476d8a7643623adc1e30b91193e21090f10f32193a0b9c75b0ea21db40b94d5d833a066c02e845c9aa304443bd4d418712587a141c20f16ed09d613a8e011bfa068c6ff427584ea39d40938d3e84eb09d40938d450346350213acea303463a22139c2751aa2357414082731c8d09d670b82751e7209f4790427584ea0a0c7914e179c2e386c13b8e229abb3544722827b1cb13546142827f04f23fba0f8c1f11aba082c0fa8d508c6b18bc31a82a096c700a45b1806aac470bdc40b562182a2521ab0fc51f0b154a0e2049282a7e30c143a94117822e05127d7c5ad073a174c35c84bf069a4b949b187b5087a1eb48b087cf077e0494370472d8e5a120a6e6c4031b993c9605182f302723ebc9f841a5834a06bc7ac4e49ac3e392471282751e49392613f82731c91587e79d8e5b04f23fc2b0ecd1d06e2406a294c52926d1586e1d283e2ac331804302905c916f0fac45b5617832e099ab0ac96d0b5a25a2b09c6830ef52d8e5b181589cef11ac73b539387fe4e4ab08d0d5031214841ca560f88d64b2a662c39d07d216b466292de9d0305448514e739d0239cab06c30702364d34840845b256a0532b05d4f50436060ab04c03729f314840c44ced883a105c07d455ba9f233b42ad8aa0a45b12d43ec922d0dd5544614c9510ac0f012cb02c02300d53a1e91991b498a33144743557f860e046c36684c72afd4fde1eb93f6ab3705449b94fcb8a5e3f2c080814c9ff311dcacd4fed9fda3fe41398f2aa657038c9955603831e092ab00c5e72711514e2ce859905a93ca614a94dc9d7706c4a294ea180ae06f403c4e199e1e3ca40d58ef69b23386413e8f2a98a3364462881f903f6366a628cd911b0608146284d91840e08240fe8d789a5f34bc1198d909d033a840d88eba9cf33a046fe84211cf14eee2a293baabff1b048c955fd8d0e0abaafdc4b50d821baaafcc0d901e957de20b841b0cf557d617a930eabe70c2c0b8519985da466274cce99057d37360568dcd02a2125c24d83dd08b20512af8c48f090e42e409c47b98dfe1ee41e855ef8fba46043f4879122f21a0417882af0dfe08b418a55ed879e04da7b4c2fb031e3da2af5c6cd0e0957a610794e0abcf06ec0cb55e585720c92af1ce4b1ca20a0470c55e1896a19848e755df881a435a87cc59d21f157760758816a9cb15dc2b591ba879f1d1c93f874908720f3a752cea5057d4fee1f593fa9b9b05446e64ecd88de3b32042c4ab01094e1623594e48907118c9c2439f89060e7a929d25d24a550ae23f942a9ac707e46b14a5787ce295aa17c687285d0d8e07f83629133119c44c47f188ce1fc28b9cbfb22e526b61f589acabb715ac35555d98522575e319867a946f11fc2be86ab0d5a28dc15d55cd89121f2aad9c57f0d654b0e860918125861bf2aadc68f0d65461e8c392deaab315ac359554d8d8e0b52aa1c6b90dc1546e9908b5c8fab1f54326546f8d1a4a3c355857f0575) (q (ReplayFast.packedGroup 6 0x59fc53c48a184ba12cc9528449114248524bbc2bf14c520a612e84b310524a0c4ba4829950a055412e836112ee260c3608829151225fcb3c8a7e951325f4360836109661a5c34191f90aaa184440d900b22060afc88a915512f120a612e8a8502aa25dc4c18847108612cc41492a52d2625fc22489790d06485499d88a112e125de090897712fa5a4c53fc89912f125de1788a7f12fe31e42018ea712ed2a1612e84b3113a45941b0879b150a25fc4be96bd08de1a0c5448983097e227426f84030f6e25da544d165096618447744a85950a45943cd8a83113a12cc8a084df2d8629d2542c89d02e2450434192c51d7e10542144a6b9d4e29aa53fc68323f220448c095f494ef049c7094a6dacfe29d2308c6c120e90f165438a6f04ae15541e2861094c75a6c07c8e5294b70d341f785d317ca4cca19dc0e90d020cea522cba309664a0c52296930d02296c4bc80eb0d8e48d49b54a5b822259fc90c8a5a948b25f49a88a5e8fab50c4b3d85150fa9260617a913689af17542fc86f709ae048412b81511d61135e259815309be54fc777433b85b6446a12ec4d7148a0cec4c0825d113a2a240b88683258a10a4a8e9141148b0cec4c084d704ba055454481212d2a41cc23a84b1115b293c3a244d7a54e0cee19d8a4509ae29fc12e88ad02420afc96648ad89ae29fc12e8a890d060cec522933b14ee054c8a044d786763d6c522433b867605440a78a7f0242046c26b8a8d0d9a0c1c53188ad0d062a145444a638676053c1768120915b0de43ee88aba2f2481226bc46d06f21f848ec810d0f82038c4128a770fd21e443ee91790d0e57bc17895fd05562a2418a81a904c619a421482b7053d0cee45688ab0676029417584d714fe0de43ee87e922f21e44a9c8121062a0c1c54686872cea08b4afe433baad603cc19d8a7f14da12c43d4955d178a2e140938bf086770cec090846d06f21f743f087e922f21f448ec8791021a018c1768315150a094c54484290d064b240bd8eb2867755ac26b8a7f06f20cec3ee44d7a28255aa19dc0f306f21f843e891d909ae298c23b833b086a18ec33491271511135e23684bb04e20d8426b8a890782316c214800117dd135e15a84d698b71a0c9648c5b221d135e23c866909ad55ae53b841114da209453f5539915a22ac18080a494db373444e8a6d069a12f4a9c44d789ae10d2a9cc25d151211cc34187cd0f961c74408911517ee4b6c9958a76a9e712c4527508da11a04ba966c2db1ff54b0e3439654a54f2604a118a7ea4370d341f382570bae54e4401837ca3df08cc96151c1a7d257f2542ca850d1a5914542868d04ba29fc8a2935513012a16546825d14fe2996178889f8d0e0de4b3a87dd0fd245e43c891c084bb227c12e4a3988fa56ca44fc15508fa28e212ec12114ca097475f81511302044444f94a520f629dc23884b12506298a12ed1ef056e486c54291d90f16227c18a96c704b9486eb4a96472d2609728f7ca4523de260444f92a6a3df291416d81511d8d2a160a88a651e6e2272532c0e301d203ac5228a7714c319a48da489f88fa227c51cd5df290e450427084031509227e0a8815513020bbc090489da90e4b34a438a6114be29948a08a5b113a227c87d92ab14c61bd451c4a65a90e2994a4391ef0242298452f879b29d2298a530d48714c2298c2d685f929e52986a4391ef0242459453084b30bf205c44ba8dcd14b2175c5d18a650d823bbcab586f08dfb486c37e51b7807646dc07b56cf85ee52928f7d48723dd5b360008428ad9303e470951efad9225d4b658a631b9a29646468a6523de13842068a5f0b9617cc2e9905d8b5a4172b65d1ef25295b26b6492cd94c24594aef8a63259a297ab64d6c9096612c453190fb14b55b2696c8a5f285a51f4532542d822250b21e2c3c52c7a175c54356c782a2577ab62c6b914af1a1c17d8a56950b2a1453b8a63135a29b2b61c9ad080629aab60c7cb0f7e5602ab5c5972ad64dd2b5fcdc928cd5af64be897f0aaa25d299cc4570d164ce29ddd0dd27750dd6231833507ce0d341ba56bb80120e84a8356b9a60246d4620804326214f66347868b0c4e4f6431251a5a34a041ab5bc4792a1133966808cef03463392b44c4b5082e4d0433091e50d5a4444196851f00860e8422a868f0d1657e428392b32d115ad68d29114abf719bcafd56b38a9218ec34e56b193b6033a8adc013003a040c8ad56af88f21aca9fccf5f03623d326b5c2f91ad513a634684e927f21c1a957c069255d5ab617c92a0ad573d3c6f182371ef15aa62638b6d2a1212949c3434380860d0ab53c0ed0e595a9623693ca94974d0433084b51b9e292a950c2e525415a8e14a82c0ad4306645b68693112d1e560cc8761032e13ec0018794ad3f1a1c6a843fd87fa4e92657c06901d632bab4ecab11d921bb2b4dc0e92d3552860aa94a0ad3703ac51e5699822246aab4bd60d28bd228e8cd91d09143048418496932d2a474431d92251142228c37a5695930259fc53b5693881a4c02b48c5dd2ce5109625a86c108495a3e2039300ad1b19548c647f98ff2179c24c938694bb0f9c1f48a5cad170d3424456898b361baaa57c41506324502613c3612afa309a271c04b06e201aca5784e2ad0f00fc87b5685ad0a07d476350f1805e43c2b42ce9304023a525bfc0d316fd5a0e2108ed8ad03) (ReplayFast.packedGroup 6 0x255a627c0ed098e1a341f491f510ae11fc8ad4c2b8a9e03b448c8c2b1e4a52f46278e472ad7177443d4c4f81da153c48c8c2b1e4a391c48c956b08d2538c3ee8777189d52f6a5e91f51232391cab5d1f3121d52f648c94bc9e4b246461580ed0ba23c94a5ed1f510ad3c9648c8c2b01da13fc27d8f25227617da792c5d123ea0e7448c8f2511b507c623493950eee07c2a0fc5ad10f14e9e7918900a7230ee46d752c388fe0e528f9c0a30bba0bfcaf651a7873a3c960888f24a1230bc45284e8d8ba64242730c6d724d9382e051925092af1a1c429886d251e0bc42e991f3297925561709542929f53a4497490381d2240c46c490ba83e35aa448cce90fbd153e076839d09f6004c2a7893d07d24b7c3ee90c10eee25546b58871033e224404e94cd06020c1c47a92c312ad224619693a72722242c4a7840b1ce23a340c7889092ab03b42a7893d07d24b7c3ee90c112aa053c6b5887092ab03b42a7893d07d2106447a8157260e249c96189572afe12d490d89548a9f153c47a81551c16253c61f890b135a45044934e0b82aa10349b9914112160f9c730454f865a0cbc2a7894f081a5a4c493846701d6382c1f3890b08f64aa41c8895500c60b84082872b2256158409783b52cf5382eb49892701d6002c00e80f7081a0cb41978e611c16242c0a8847b25520e44438895500c6044417091a69cc30cb4005801d124e03dc0758e608a9f13fc27985f9187e242c4d6892727da25542e382e10a9d37ce2ee82fb1be554e632189209bf3028c6fc53d188ee382625a832d001600749e8843092a303ac70449239246190c4a854458c862432783cf8d1efa07e4783544382ea074a9e8d3d1227d50ee19a8920a7db0cb4005801d17c631049e8c66f01e94e8e0a8914118250f2e7ca8fc903d6409a11ec3e7073a0d349ca83cb048608cc11e8f46a6d710340a885cea6a32f8c6418c40a667132c0ab4e51865a4c0460a8da69b4b11fc15c93d092070cb407180eb120624c26c8c4fb0026067a13dce511b4a09ec6c841f18fba538a0b4c16903e13c7e7f68f1f1e4d49fe93f93bca51f0cb4005801d0032004c42f93411fe5398e19a80eb1cc5497e89595b4a0eb101c60f4f2b896611f495249198816307a48bd4431dd1245615088a702ea222a489c32d12624d044ac4911865a25149a0892091730cb4005801d17c6310433480f481db244c26188b9123203b448a88dd88fa216e346888681db03b442d88b91232244c3668563096612c4795891681db11cc07688dd12260bbc83a94a29173244c94787291172245483a8bf691734ccc42d891324be245c25980ed11ba0cb49a0891124e622e416d80ef2c454cce489925f122e4c2e25992cca51f244c92f891709664a3c42d92cd8d8e158a947d0c101da2374944c2f72779497e07694e911b944de23382dd188d244e4899137122603b446e891724370b84904c2ed22fd031e0ab80c6a26f0cb44128f5b0f82244445c80e3096a4c2a481c4790cd210d2443d35522b5158e264811b241103b60768915110e245c48188b9226e12cc25a89130ac6244289bc0ed110e245c481913712263d6c45c51378d8e0cb40058503003a13cc37780f517c619e2481c903122244dc8cd921aa26f240c4888887122e12cc89b521b910e473c48b5137904a244a481c887122e0cb425a866f086e310407187c11225221e94787e123b21f440768915226e244c235921b1222497c31d864511724b3423b890325121a0c96488870a9200049e752cd865a03b448a8435254f038c5fb528f81da245489b87ed1225497e0768915226e244c2358818a43703b448a913727da244a89bd07501da24541968683226e529c620513781da2454795d0fb122139466d28e5104f23caa85ac2ff2c753ca60e5960881db42d448880ed122611f489b88b9287e245cb2f885b22763ca4b1d40eda16a44dc45c891108c203b4a225137856a42d4488800b003a03dc07e50b5865a4d0423c8917216a0ad43348c41251e244c48c90c388da4af285ad0c312260cb49a0891708f242d2861c32d0016007407a8be2a16b22e4196800b003a03d4ad78a86848b0bfc1225075865a038c0758be312213ca617e89189cbb129424f845c9c2f01d40674bef9d6206ac74844ad893612b25f2c6c71cb92f162eb8ae8970b11ccb4c4a8d896a44fa2ddc5c10b752a2623e86aa90630d3419a8830950f0b941bc80e927452a1629595d8950702dc1924a7f838e3ca2539c0eb101d292e525832d268129be2e1922e94db15fc30f4a4b88f2292a535c2952186061a531d29324bd1e5615a83248b4b10a418085a5029e1e54acf45a5802e059c08d83010b49154ea828552948b073ca1d81d693bf067c85a49819956385c41d46fd84ae1bf24bbc57f0c4d135e34382fb13bd0f1612e882902a2459444e8dcd218a12ccade89772d96048417683c509b60f9426b8981150e486c5374981ac7a26047cc8a690f7320dc3a4939489af2a2c5358a82878b0544b6581212b7a046c3639165113a373486284b30986110c22584af26320e6c04e83c51516135c54143c5878a58f45d18a69069a1ee2520c78b233125de343868315152286363967890532a140aa8829114256dc09048a19052097409088a12cfe29ccac38c6b14812286090825d105212cc952969308fa29b44bb88a1148a)))) (q (q (ReplayFast.packedGroup 6 0x25663418945023623b417094e9129a0c1c36682ed23a622ac3c3457b8c8615ea4a7c44b257d216e26b885b0896054495f84d7129e03b40a884ff09f617b461a8eee8f4b41843d29048929f135c42d88d988b64d52273c68321f623945f184e71881216e26b885b02a247ea42dc4d70236237426480fb0d2e548c22f847510b605448f3906f11fa239448082eb22dd216e26b815101f61a5c26b84c92a4611d423d845f02362374076906f05d6236408d88dd29d2216a46cc4bd125e1a0c4868959082217741a687a3106a3e620a6c4d72966053245cc6830f9521ee89f829908610c6e8f3844b06020cb400e88a306361cea43cc4211a790c6e43c887b0862488c87a831a90f70a5c18d4879865a10d489f922305160c6a39dc32d0016007407a952708690f360758d2a829b135c07d80ed029a21e41e6890111460de43ee91810bba1cea1e6c14d01f621e4076887b0fda228c4ac839d07d20f32451c4b5259921ee07d868101da1fb43ee9181212121e60a680fb08d603b443d8879126121ee07d80ed10f61a04b2a487b88d6239443cd2e929c5216e49890fb12b11e962108e688e771a0499a86ff05ea23f22a7d44512090f363f487910fba1ddc170917f2cce08c411783cc829b1b34183811b01f611ac07693550e12116c2e8814d013a1cea26bc54f01f6135c43380ed0f4a216c43c486d8bba4cd242dc46b07d2133c3f087d125b618ec3e080e308d60fa426787df0ac2487c42f87dd0eee0cb421a8437089211dc24c8857272a17445b0870510f51e9643383e910ce11ac25e885b10f6537c3d2815710ae1a0c3f68c11069a575242dc00b003a216c42b93d110be03dc075840b1ccd216e5b088668a9f135c43380fb0d2e03b443683f10a9e216c42b95210aaa4b7c3ee8ee90eee46040ab8a5b29be21ea42dc54f01da135c433886d07e21e969e8930710bd153e07684d710ce21b41f884ff01f611ac19684f310f2133c3ee87e123021f449a2887b098e1a0c97c92c923f2217c2a488570a9e171ca0f8e9d1dd9153e00e832f0026040c3418c5923f2215a26bc4d710f24fb4451885e89af135c429832d001600742a78be3188203d417082971ff5153e26b885310be03ec170864308ca1b4c281869709e619cc00c84fb0026206440e8791015e067c6fd82ed1eea08ac18744d789ae217c2a793ed10f1153e26b885f09624b6407d80ed10da1e9443d85d30a9e3c6442b47a589fe13ec2f894d289af03ec34b80ed09ae1e941e388568f4b03acb39454f8d2e0f1e1e38c3e89af1744a69956a878f05549b940fb89ae03ec2a783c701da13fc27d87a511b217b443d87a510da174c005801d1172313c42f47a5865a002c00e907510ae1034980885f01ee398a07dc54f078e11f426180fb0f4a253c42d8900929f0f1c2a78957129e30560aa95de92af05548b2494f8a9e44ec3d283c72cda25644a9832d09fe13cc25885c70b5a0554a438c131da9240e0518dd28f4b0f1c2a787a50dee03b427f84fb02aa577c2f696588f870554a4347a5878e03ec2a780ed0f4a0fac1f388f320ea236a3d2c0fb078e240c25888e50822044407684bd096623f435c839d09221f0c3d288330f6a153c4a788f320ea236c60a84632cf5253e2e9837d087e4d1a481c90301f6153c1e3847d01da13644a788e5081a102447989ad11b5253e2a788b9078d240e2a7966d078d23762618331083212cc9a448d98a9e13fc27d868d0be257aa07dc0ed01460bbc185854f022241cc3a1874b225620ec07d82e122fa04ac46e890281f7153c1e3847d0986135c07d885b0032004c05780ed09fe13ec2fb83091be6256207dc01309f6006426b80af078e153c076832d001613fc00e9341096649cc07d88dd0bee0c246f98dc3122603bc46c48dd878e130c46e854e878f135c1e3854f10ce253c4a6913b11da255c1758c2b0da659fc4884c2ba27623b44a2886702220b848914957878e153c4a7966f1299253e1e3894f09ae4b04433494f878e135c2a7891110ce529417f88668f2f5a147564563a65a1bfa26bc3c70a9e03b427f84fb0026135c2b188ed060244ec0a7894d0bee067c2ee8f6911160ae418d45638ac64e9c0a8916509e613fcb6385c701da0cb427d8c8d0bda254c4ac94872746175c2d690448ac75b1c07684ff09f61bdc2f696c70f2e17742b1479787ca0facb3088f28ac705448b284f309fe5b1c2e385630812598482788f30b5a23f22b1c32d05f61e5ca1786b70d72158c47e84b1060224bc19a90308f2f236c484890d060216b481c44d78a9e03b427f84fb09ae1bdc4ab87972d8e17b42ee800b003a22e407b91651c1e03ac4a7479781da153c1e3879709ad255e076854f078e135c0a887978d0e0bc43cb94e912211e5e88a88990e52241c8c0891927b624e226bc4d71e46153a26bc3c70a9e03b427f84fb09e62534b63815112a617b48b289590b8e175c82e43c78a9e03b41e384d70f2e0fa47918919121e11a4267890323b91e5e79187971c46254a3cbcf232966240226bc4d701d90f1e2a78c2b0f2e255c07683e9078e44ec8d388f292af03b41f483c70f2e47cc4a9479781da0fa41e3879725bd0f1e076832d001613fc00e84fb10da255c89d85ed10f60f1c2e98879251e4d04627c0f701d639a24abc86d01da255c43d85d7189d255e43683e9078e) (q (ReplayFast.packedGroup 6 0x10642ce85270a0d3aee2ce92849d4306ec5b64e9d883610649fa4e8b83a20f1c2144e67882e4dfa731c417089a110c73144e589ca2f6a731cbcb2afa00e41cb4e5183a2075c70cc057082513960938c8882e705040ab415d89ca05cc0ae4e11894e129416b4e0f92b21acc33c4dfb839253e25ffc417083a2ffa6fcc0391795370e29a8dc29be7147c1c84dd381d62ad2325c64b0c8a29d26e5ca430c8628f26e1c41b0832146c9eb4d858b2e17c26c1c03b19d935fe20b841d2b4535e60198419083a01ecad54445888611126b3c1e71b3507de6bf81f71ace07d46bc41f7841607dc7bc4d7f9b063e040f98fc29ab34344a88913e9a7b13b427785ee9a6b41c4466446388c64842381c4570e060f6a695c49707b534466888dab20820edc8234d119a2241441da8db69a230ecc9c84d01ab320c22672cd8d19ca363a677cadb066a2bc2616cc2d1e4e3fb2672c3b31b1530b67f58f1e859b0b346164c4f81b603da61dcd851af930e683484ce986b046c9e9434186824eacb294c2b8c865602612c46b1b950f3623083cc983704c4999415980620562609c4672cf530460379392972b07ec75d4b7f82a65b2a544c68d151109f613e8b7e96c3119ca184a9f8a2a43c253fc0371d41296e259944a946f30e40634a2f9876031a042c4a30109256601b8a7e92a7084c5ca45a78112169a1cfcc25018d0cae195839e92a3031c9294931881628da491c6cd22791ede25f87b6922b125cab9490988ca557a482c3eb281d1c4e1f5871292071a0474548dd88e6501a453c11f28d118a603b86288a1312c4aae41c5838a1422445c4ed09f21a3c2b696af0cf5216e02082930305028601f8bcf01424b42414c1fd040634fa3d8c1a919c9193e9e28fe88a9f153c3278f1703563cf2327c1a703463f622a7cf6f1eaa06c477d44e78a2a193a1f8c3f119de3d340da8f5e87e30fc40d481ab1a210fc668081ad1f690f1e1f883c71c310fc69fc8ef6878f068c0d38fb48637144ca2a414d9346266c32189a081f747ec22d91b081db0ee480d40c781da03ec0a6831b01f605341f883c70222031c27388fd0a9e59fc497454f88e60cb45f180e3153d139e07d814d07e20f1c063832d09ce56140a640c78262031c47643c781da03ec0a683f1078e04442a7831b128a47144a6473b85fe515a2a7c0ed01f605341f883c70606153c08886972272112433f873b04e20c6c350877b1115153e2a7831b0c8f54e44a2454fa292153a2f6c17526f9153e8938920878f0fc407d86970a0613cc1e395190ce5135e35c82d0878f03ec34b83c707e203ec076832d1882002c00e80f709ae153c48280eb02aa384226bc34d065a310423984bd07ce135c0aa8c0d1dc2103434188b923ee20448fc44d78016007407b832d09ae0cd40aa895089af0f9c34b84ff09e624bc0aa84d70b8e248ca908ee489af05542068ee28847119420884bd069a5b021f8c6470bda135c1f886c7029a03ec07684ff09f61ec4a6f8829129a229c2e194950dda12d431d89210bee188c2ee840b0846241a414c0ed01f60c6c0a647b1863623b2323c5ed07e2053407d80ed03c63b9c088832d001613cc04a86471ce2102c9e88473030e1ec41f494e31ab21f7c8958a2f03f235fa3d8c00b003a03dc0f18ee712421cfe0758d371a6a07e469946478c8e0fa41f389068c8f02540f18ee70222191c25a93850f621cfc490943b14e51cfe04a839d29c61f7c89587ad145e1cfc1df47b1812a241c4828c1b18521cfe1008d868c8f02541ce86c7239e1bc431d85a9077e1ec43d6873f0fbe28bc1718647120e11aca71464788de4c74a71892122aa23222f6c4d707e21b4c0a6813101da12cc954874d10523b9c96c840d11b602541f38e5089af03ec0a683f109ae237408792a9081a4c042f6864705ee4864a5289048c8f243c44c89308bdb135c1f8840d26861124259814d25521b1c46e86d30262002c00c8013242a02bc165949510523b9c16f80c928da01e40e38fb11b1207a47c244d7829a04c4185967701f50fc626b94df07e205340b880fa89af0fc427f84fb0bda053409880ed0032004c0578c3512050fc607d814d09ae191c1f8891512a62374087906b0e8a1f4442d890908de5724aff495391ba043cac94915ab6e24e2323c64707e224e446e810f09ae03ec4a9814d10b64864484485b927203ec34b8c3e8c8f13fc27d85ed09ae0fc40a680fb0d2e03b432385d3129a30fc07d8697065a5484487855520864fb460946478c8e253434b8c3f0d2e5484a13890e8c8f1a0417b932727b5135e1f884d701f603b44768697097a1a0c61f93ed11b62394239834d0822473488a43f1829a03ec26b83f1281a23ca1f8c14d01f611ac07683f11791135e07d814d09ae11ac07692790fba43046b544d789fe13eca6f85ed0c8e135c0aa894c8c8f055449c44d781da174c1969049029a37e405980bb1b720ed482a431b8146583a0a6c14d10b6135c07d831b12b223b4451892101d6002c00e80f708e648a434181090c76191c39491d9119245e43c582ed055e0aacaba818f04c624524acc0fb029a216c26b831b11462484075811b0d8e0c04169826327e22534340847302121ca48bc93e48637216c0a680fb128a0c6c87d89208637216c0a684d701f6256452d80fb09ae1a5c18d4a5b829a216c26b80fb029e) (ReplayFast.packedGroup 6 0x10142d38b8308da0f9426787e123b21f443ef85610fba52cc46094df02ca386c63a84151dea0c8406180c1109e48a40f0800d000a061cb0b8b689deb07845d88319001a00140418079018931d6860846d09760c7417581e1058e4ef4002801501ee0a7c31d8b61134e31d44df4e1b86163a9419281e11762276c00294e11abd2e0e36388c1096a31ac76d81e08e7f52cc3f8846d1182059439f84b5149631ac8e7863b170649e470d91450fc20bac8ec831d2d4a3a6270dd12712fd334e2b48506970716e44608bb1096a31ac20b86c7147b0784002907529c22de239fd4b311821fc42dc81650616334c9a2884f03c2001400a808301ee032c4ed8b8329c228f439f898a9707078404180cb0632022416394b3053e18ec3748663012a2e0c0758ef497072e0c5c082cc909f1b1c185831d064210544ed8e1b109d1cfe04a873e909f16e42df80f91d4a2ac451e898b109e48948ea88990c76477c4c3534597621fc2669c7f11762334a31ac6c704d6196c31a863899a71b1c46087f129be11b41858cd3063a0c8420a89db13e2386e6af82950512488c3774d579b2a35ec0fc8d5693e3044407c8ab1147a27c404a93d093e351444f84a3d85c603a470d8e3903f634da4f8d3bd29461d14074814b23b2468c55d89f1021a06a4afe47f19182059418587f127ca233437684970c7648949dc86230c4e299c2d192b520764fd433693450a0e18cc0f0910b000a28f29dcc6ed06160f9491482eb17ca0c8486980c1230731444ed4a3da8ce31444ed8e0314791fc69f287f09db700140438f75088a571a3f8c6ed08da18ec3f885a30c46187c1f28549099e1f7c3f085610fa247645b094b327961a744c58c4b137d225620a86a50b151fc60b287f129663b6a3f8c63b01d622541f2862311824ad407587f100c6504406448c182ca170c376863b29661d34a6f88cd03be12d458688c1244a3b6e31d885f224e26fc97886270c3e562420285d1134e07c44d948c188da170c376863b244a3b6c89393bf05fa1d1491491d907ca4f2c3138a672306589c46092f0a307249c3368ab69db7044423682f917921f1c9dc83e50e8a460cac487d11db62d1a586c63b191e18ec586922513752c3631d93bf0e861d142b087d123462d849e988070d0e28749fc840b080a2c3459084712be14fe631389770a921a7459c4c8f93962cf408882f9191e2d829fbd4e70c3d415650e94a512cd3dc623995c09deb449c4df4a678c4614d43134a5d896a1b0c32c86ee94b3031c91b8a591f42415411c8f7094b3297453383f314b13bce7798ef503ce3be27a3cf471e9207947a74f4783f207b47a3481fa7ea101440f83dea7eb0cbc9a480c6a7e33dd400a8005096a279c997847725a14f9625a88cca7b7059c78f8892a117002400d80f721154f5e08893d0a7a70bfc59e53d1ad6a59929e2d3bd02221d0c8959665025203a455953b99626270c9d3c3f3245142be20290ae9f5b15a49594f919f5a38da6b9c0c31e52189a6b8c1f31b0d35866b08d6983d2079c6cf4d6789524cc49594d619ace07fc6b9822d1ac1359e7c9822d1e9107de0fb8d691ae207a46b34d719ad23e440ff8d709ad3080410181eb1ad14cb600a932ca74700cc04d534581f20e849a25393882e596a9c8d48d08514e162148eb11d224d4c0d591eb1dd14d4eae88eb0a69310141ee5345a56648b274dc3f5066a0f0a6a4d6851d3520a69a288291cfe07ec6a453459cde573c6a2533381f247a2546c4b525ee5afc546532f896a10da89fd6bf227d43f62cb861521f94cb6003809aa64f160c0eb531da8ba162a982c03501e94bc62b2912ea5d314ac9f052bf837e47aa953c03703054a3e1ce93eaa51313b498252859eea57e4a3f5271852a3b222c3d13b0606161c40586930e15494ea52896ca47b5424748522988da49fa230c4611791487e2ea8a2aa433046c16a52158be634f4a05521192ce0bfc51551f7a2760b0253bc2f912cd255653b8d4c8e6b0bdc978843d0d7212fc08892890e6a1d0c8b087cf076225528fac2fb149147ce2b08b6098bb1b3462e482f87b60f742e8809d105e1c028e6c003000205ec5224c7598ea316a8d3c3f725fd467e15b80771d7945be0a891648c1749c4305515fa3b24a9ca6d513da4c61a7a878d5f31375423e07c8c4f053941d60f093ef023e12ba834c44f27ed418e23f868d233d167e227859f23a94176180831ea0a331044f291b4a09f100486b50498212411e8ec8a40a08b423c2414c35860e30d2821c29129b940e617a82f3136140c628781b320c5404639196048e9f13b43a74fed8ca618e27f5cee31db20ed46a64fe98d561acc15b95f6975f05941638bae9f870c140a79492994b119c65242878c8a0a1a7ddc47513cd37ce6f9858c9f6b3f246f8822b1ecd3e1600193529f03457c9204f75800a4cba7b7c4791ebe19943554f6987da0dea623c467188d3d7e28f851d227d3d5686095969e7b48f43704f2f82ae3b1a793c68d08fa1ccc28e86b29e4b14fc1af4f1f8742392277dc84b1ecd3bde10a946d04b921fe293887e9a2b3d8c7dd81a3035606a479790111a2a00dc6fd4ee581f24ee246bc2b711ad10662b4841897a72f4c6404ebb824e321a5e9c12717a532461018c80990b2f4c6548421192130ce619822d190910660b2841b08323aea76ac1650836))) (q (ReplayFast.packedGroup 6 0xc943568155029e12040458d910926000c0ca8d3329c1124e13d8413033e18942a184050d8e473c249849509364eec16b89b581ba040a045c3250dda08e40b082cb03aa02dc03994e1053e022c29cc33127e9022e19280b704f609a435d91cf092e126c045423985960c2cb4e90c72736061c0018037008208e44da84290a720fc414a86ed265e185cb5849b584f607dc30b8437136922567bf8d8103e63f0231acfbd1afa07cc7bd4239ad3a4e6c0c38003032e08e229cc30b2bce0c94a7f89da84730b2cb4e939b030e010401b90c7061608e421483f1052a4cbc4ed8bef1dd108e613d84371f0608e46c3434783d207fc7c7423983e63f1411c8f4e859709ec81d8635068e05845bb8539029e0b2c44a873f039203240fb969d030e185415a82950006001400580af1ace1bbc24b9331274a162a44ac635068e058481d827b112a2eb4641828f0dda298c30a8569103e4acc6a9c6ef191f126c16b4bad912a0d1c0b0903b04f62eb45c8803d1dce15a404d807d191e1bb4699c29f04d64ab2647c16125665a025d6c8950c6a0d1c165827b086e53fc9bf89b59f92361c0f98f7d076a3dea44ac347059640ec13d92bf27c207dc30a8d6110b73ddc6b88fc8886f35a47ca81ff1ae90b2e31a83470a72053c0b0903b06161b4c1e289db096a297421b831d05d62eb442d8185059615a495686f090b710dc0b0903b22aa53fc07992b30ad2061a21bc4b503925a7442d90c7052a10da29ccb77064a1cfc067434784f614e4a368c8f08522254647834704f60c644da4ca7856a4f6c52549b58eca26d2647c34704f614e431a81c3039a033c18c89b584463e0c7ac82351f9d088e4da8f6b04463d2a4dac22104523e5a1a3c27b0a7251b436983c506160c9418e814f13b60bac5d684b514ba2c3421489b5016e0d1c7c38ded046e3d82586cf2d147a0d1c7dc81a31ec114e613d830b0a720c9477380bd0fea276c25a8a5d136a10a452ccf2d147b4f3468949b5a07615a40e78163255a4252460cf0703ce3c5a414cf8d03ca3efa29cc27b0a721fd678687f52a963f223facff503ce3c7229cc6350fea18542dc830b105210a429c8a5d13b622569a98347291914e63fa86d3078a18d42dc861510523b2c214881f207609ec28385390a764d4c05987ef14b120a640f903b082a15a452e8ecb0a0d207e197833107b6031a3fac63504f61bb43e686230d4a1ec49f284148f630c2c16084290cde276c5b693528c6b09ec30d8635018202fc192873f0f624e443e6cca70f9a1fd40f382011e151fd678d81f51e011f366539471040e48723d8c63501820c9430d8405018e40ec20a8569096a1bc476592b28e7f07245c846358c361bb420280c7081609ec0fb8635064a1a9439f81c92d451cfe376832520761cfc20a8895085214ec9a9473f8dda1a9481d84b50cde1bc416093db1f5918d630d827b03ee0c2c9f289da88331ec47b042cb82c23eb40c2427b8616230413d82cb0dda233425a89db0c6a31448698be50632106231ac27b05962304060910b0c45106620c86351aee08046c74635841607fc7db44199f6236241018ff6859709ec20c94df29661bb4337879b05962c3220cc3250f3609ec16588c1296623343768493092a12d420a8ea51ae629dcb4e86a50d4e4fdca8480bf0fe109ee41487f5063a055416588c104f6105c25a8c6b147909ee3fa831d058e053c2dc88c103c200540068103010600145d882eb02aa16fc60f82cb02ca0c2c4ed80f70e7e1f3430d86150ad215fc06480510a0e0a0c20c86350c5e09ec4c6809527891f362dc88c10fea0c740f0800517961cfc738801501ee0b1c0a7800d0112020c175815529be16fc16581651a66062c14f863b0cc6196c6478ca5103e354c0ea8063018618942e88687097e0434394871d21824604380848f090e4aec3e689b5069a26a26a9cca5063a0bac0c68687055e1df4881912d021203ac9df89ba9a6729140e880c30fb6189239fcbb111820c2c4ed85b903c200142df873e8feb23042dc85bf05960c2c5d881e10d8e52cc0068005002a021c414815506320b4c87a86ef096a10544ed80f7032e061c53b8d331ab6186c46085b903c200142df86c7002a021c414831905a643d437784b5082a061c18589db17620b2ca59815501ee00340cb8a771a66356c0418c1f02ca032403c87f5246e353e1358ea494ef29dc82a4d339aa6358c6a78d3303fe38526a9cf651aca3d3c0fd8ef89a9f358c0938d530356353a6d2c26921c1307e1978331018e101460f4a3d919a16e43638319058e2ec40f08a3d000a3dd451f95e91c8535ce460830b0c464ad488580c9019635cc8c14c7580fe4e8a60fc3db17074ad49f783dc8feb16e42df81650616292c2be8c1f2856276c31291d51b4a1fd48858d5a93e30ad4a1a484fa89a061a414c321064a23042dc8bb103c2020c04480cb08163bd420a82b3096a4fc43738eda8fe320a49c2473f830e357a20ccb770b72059439f8079083215a4956835f14ba276c2408b7908b91cfe5bb9237071a0e0c20d8a5d08ba2de44ed42cb8fe216e42df81650d8e1cfc202861b018e169c63a91d5109e0c7435986ad05961ba4222484f98ea1fc42dc873f081610142d38b8329662304a6f846d02ca0c2c20a82b51dea0c8406089db13e2213a63ac7f10b7e16e439f840b0c36) (q (ReplayFast.packedGroup 6 0x3ca4628821f057605ea457ca3d06d202b429c88af260a1aec79481cd02ce390c5b148af947a15fc1b4814f1b9a23040b0816516f61f3410b8893115e22948e58120918302b420280c9147a15d429c88c1037e22fc9f04b7b815a2dea325c64b1b9523060568405019228f42bf8369029e28344608b7b8bce1fbc1ae82bf148928360f187cd27de442c1ef48c1947a15d42bf80ad0a7210140648581034215241b4814f1b9a2dec04c910511820d140248a0c96f704845bd8f5b150229f417a833a96f728fc5238c2514852d8e05e86bb18a2087c44948c186d2053c20288c0951b059c0b0827290b702b429c8405043e085c05e816510b622fa16ec2dd2d5528f620286269477347479d81b3204528560ec8a3f148e097417a82e122fd0da60568405142a0da2288d12f0dd90da60568539080a0da42888459269212a42558bb4942b033401980ca941b400c8048d131e5a27be1b78b62918325dc15f48bf815a032404c910506c654c242dcb6d033a1fba414c3b719c91fc64fc89fb29d227b23d8c9f713f627b48fe89f28e3f15fc15f4511815a4c621b4c0ad003e0d8c6d094c285971b1c6a942c98e3e37f213dc9f307e627ba0d3cf07034e07b441441a791823cca0bdcb0d085100c6018827b0b86086c04c86ed095a518c36388cd05ae12d485b90432a3a03044bb408b8b7e4d048ea804323be4b42036c761085a0312018c2cb00da00c401e81432736061c1598325018202f40454143a9c2519c376408b807a189c31284850566026c0ea800d0825015e4a982b3090900c60188143059601b40458057034e18940bd82670a820b220d3c0c11cdd015e13d803102863c04165806d0116015c3e685bf0b523c24046817b19c6069c1f2840b080a185c06080b526d20c846eb8f1505d60dc411b8510834f050c01882cb00da022c02b827b1e02189473780b31bae08dc5b68ef282f702f4737414380620b2c13d806d0116015c0d38143017e02c43128dd516da08ac7794143834e09ec0368031028608ac6ea80b31cd9050e165827b00da022c02b8f09034e00c467081b50f9a16fc0a18ef302f616a404683e50816101430b80c106420bac28841a784f60b2c036808b00ae00c40f382211de605ec0608e7482f72db4312414386c24da40a181e71e620db41b88f33017e339a0a1cf0506da0dc478380bf19c100c613d82cb00da022c02b87cd0b7e3c240a181f903ca00c41b093691f160db41b88f07017e33da018c2cb00da022c02b814303ca07e413d8f090bf200c4205862506d206c4287822b1bba02c467b8027032900c6165827b00da022c02b8f09028606c40f281f90a1e1f342df85f926d23e2c018817b0c4a2db47a3819519ee02c41158ddc82f7030474a4143859609ec036808b00ae3c2428787cd0b7e16a404685f9028605ec06f8027034e0f9420584050c2e03049b4832105d61ec41b881950a211ec67de81ed1ef51446506839d077e1eac8bc82af2bfa19fc44b8a14834f09ec165806d0116015c0bd80df004e3c240a1850f0f9a16fc2fc8625034e06541b4cb6d1e8d0b260cd82398006003404d41a786c20dcc1b893691fa106560268531296105ee13d80bd017e02c43128b6d1e8e3a4c0f688be8287069c0d98f47085a037e68181ed19e9015e21480df02863f840d381b31eb2015c6874143836206bc0d18d2900ae3dca06fcf411e3a06d40d58ceb1dfe015e05f805708261892045c2cb0116105452e82b3000201b48dc8e49265a09ba045c239064901b6165827b00da51b4045817b14ba037c0ca94f705920acc00093db1eea3d14335842b1c12050c37383690a22187c06b85410d76074a0a1c06d04f651b404582cb02f629740ca94f7059200046368f450856382433582b31eea4f6c25a84170de216e485792ad07524a142578003000e01cc0e985450206053c0a183208a231b9c1b4861f0a7e14f472e42c9859601b413d946d032a05ec06f8c6b058106561928e8b04722db42148625018628f47a08ceb036a3c7206fcca725d5022e0ca827b00da51b4165817b14ba31ac04580df16f608e60e881d700ae104c5b740df86323a64724826f01be5532045c06d04f651b4165808b02f631ac9ed8a5d096a06542dc85bf064a0c8474c82c11c9252b413782c9002a001c00e86c72b8e42bc1d4844482f70c2c4ed8325082a05ea0cac27b00da51b4165830b23ca276caf2817b88523a0c88c8ee8811709ec036946d05960c2c376861f0116198462589db2bca2db43f8408b8dda4f9418589db064a10543d8406d84f6022c869806d095a298a036c08b0a5601b40c58037001608e40b082cb0b7205ec19280cf082a06ec30b8a5d151a141c22384490a8d05ee165808b0a5601b40c580370472000c8698c8304f6537c167831903aa104c3128405017605ec7c8885b1476291c2ee8fe682f705ec0ca80f79be2089407b4195824e34ba0bdce69044e38d207bcf9304663772036c08b0a56434c11c8161059609ec18582b302f619bc32d832513b607dc2dc86e701ee075405b806d05ae12ac9fa90ea81ef3644283819521d60b5a045c23905961bb4045804525a24bdc205807725da0acc28880c881171bb413d808b2a1a0a3c0208c6b01ee0364531c6c705ad138e21b8fc923fe361a249c02909c5022e11c8e710dda0584165932f082a) (ReplayFast.packedGroup 6 0x270a2d0c57f02ea5162066d595019909d62d8825c828f09547f040cf8b422c44067811b0602054c4a78146819f2c440188a0f0b422c446b1840d09c2111c96c84971ad24d2404e83db2aa2104c22f9373064a105406780b121ca01e401b827512ca044483e40cf819e334466b8ccd2732088466a8ccf07662ec466d4a0f962216846b19373081a018c067939909c2111c96c84971ad20f6caa88413064a10545074d699ad20bac2d08b111ac61034270845f240e4dcc6b993bd0e8a47640868063019a033c9cc807b015e547402d8a0e9ae727044e189a72d8a26ca507ceb11dc63a4476c836f0352283a6b4c3211ac705542d045738b8215cc3134b11a966168458884b329be0554a5085f31dde344e6b485dd0baa2c8a588cd131ac62c442d04d718be62c4c5a18b291ad210241f58ede96230554a438b11134d359e17f95f09a2716846b1836102aa359c6a693991db2344c20190d71dc60db41d994ee9a2717cc7778d690bba344c59384d7164535a6a4f8b429acf11c41b08155011a359c2018ee31fd60edcad44d678be63bbc7638321024e0baca518d13138535961f58fae9ac716840aa83030d9a51f489c94d30936112434984e10806426c16a4d59882a47da5dfc15506492a1e34692f517e91686a5985a1006235641bc87dd230243042d094df177e32ac5434bbf977e2d0a6accb37137604442d094df167a31b6343941c8b4352cc2d08d5906f21f748608d6321862a1e91c89c294b312a425582d2914f45848959631091e51da2d0cd5906f21f74860913b0b4248e463645a1896e356489d8a870d9a0c0c26383790fc247643e887df22561f748608bfb1ac62964350913929a61b2422785e7114e031c2d08c5d095e043cb189239137e25944bc92c9221e06046ef4d6386f21f748608a3c94b3356437b83790fba430452c4d5993762cec08891c5167a44ec59c86831ac610546ac4d63967604448e28b3d227632948d58ab31aa62ce26b0c49709521bba6adc6ad0d1619ea588cb1325822c426acc77b1439354e17c8d339a5248e2697cdf3072d34a68af87448cfb028c33e4d138baa26f23c7d39f0f1d33de290852b0d61339eac38ab495730b6c1708ab8998f168c29f85f69967357c653cbb10fe931b64e089bf27aa262a612d3d90d5921b65788aef15be21b45794bef9eb62a425f6c99b02e22bba46ac9bf11aa270a3d8cb430f622d22543c379150e03a43f091d90fbe44ac088926523e22d12543c9c12c822a1a5dfd32113792eb617f881696f71a343864b638d9a0de43f091d90fa2046c7918aef2592443c2a4806316c6285e0ea8a1703a52d8e5779127177e0b0c6f24b35938241cc5784b0d86f21f748608a3d2472486c4cd4a8d8d06512252cd23906f21f843e8846d137a270c89d89bf0d06449c66f92c90c7625942a48415279d28f691c89c0942b053ca554a0daa06208a4f7c2fb20252366155826318692356340906c91830bb415548af88a24c52449c2ed1ff922069e5898a90f749cc59f485b85fe37fa3f8c5d50e2d1ec612b96668dbb12dc249467591b247ea249c6cd06d3046c264830726aa41a484042cd8c7615245444285a56e45ea024c13f00910a0610f82151b8e53c213dc5a7059905ee23787b6827f434443d413b8ba61ae42d6839d2c721eac41186dc81eb17542eb8b34809337246ac94dd2ba500ee2eb8f18804317e420280ad0a720da40a7817b0042068401d813f01ea04ec35d80c904f618545d881d70cea078c882804929860d7415f84a90956028434b82d721ea03a41428e6b1c420a046638e1d092636f2142ce590f621fc41128e39050a3c423f8cdd9050a37023d8cf8b1e0633dc4f78f8c8ceb02b429c86bb03a6101406488bf0472067a13dc0ad080a032445f853907be014424b84a9074a026413d85070b9a1bbc3198e4884f713c4291826f04e504ee0b28a8d027602f4a36821527b504ee004840506a603242bf86750b86026a07ac405015a14e40bd8021027e0da40a78dcd01ea231409d80bd06a615242bf8b7b1196309446a413b82ca51b410a889281eb1014056853902f6008409f80f506d222fc0a786bb01920afc2bf81d30276063405688bf0a7210146e684c90bce067c5d880030202530c1ae823906ce125c25184a90956170c2e082eb0b3e066c16b845d04c6117c13d8ac329d22b0213dd2791c021f7209fc161090a1aec06440f5804202b445f817b0a7203d40b186bb03ae185409dc7ef06ba067a07ac1d1039e15242bf80630d7632cc4654021815a22fc0bd8369029e14e42028dcd057600ec01085e70c2a2db442d88af118222043f887b12502194c9564021880a02b401d814f057614e46e68021249e1fbc09d813f033a22bc07a885b118209ec6f58f5d0486401a460c2bb0e6e4d9c72140f5880a02b429c87ef033a22bc22b844707be0e9425484a3249e0aec264851b263a41fc35793671c86230201dc0f5260a00ec06448c185762ed49788b0d0fe122be0b088af29e922fe2f28bec915f2ac401b88be90b70f1c1f8803729e9066e54d8a9321862a620bdc369147a22bc202862302f602b420280c905ba053c29c85e50bc2216c506842922164f6c52c82c50a22066a16ec03d29f1066e2f285e7029e02b42028dcd10b628342148239024209740cd8a1504a60b720bdc14f017a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xd9c31e833b137e41cc3a5883b0e8644ac088803b168e0da439a855116890d9e19d80cf06ce055c31e803b02e226ec3f687e90f222c341769575224e29bc4bc43678c7a0cec01d854d06cd19062e085750c4d1536acc82ed0a9a1904aba88df8da623563a683c48c8311cc2a69575062249241708ab91442270459383c5022241cc051868302ea1d1483e87d12346018c75992c88a9b11cc2fc87870f1643048bc87d123b241cc96488190212443c4d986830a1a039c25e82af031e06542068373193a316a1b3c3670da61d341e282df049e0c5c3c3878b21821f44839964f11a90d9e17686830a9a2d244e0929f0e2e08b48e0433b8c820c1c366833b007618f41b38b39124e24941bc87e123b25a949048ab705c250a45a24641867600ec31e8367167229945a3436786ce21b45a34367a9d243145a2433b82360cec36683072c8600ec1b392170cea4d542f385df0bc6116c34880c713c64c5495680bb2076189a1b3c33b007618f432083070d9a046c17686831f960d9c3f68cd70fb90d9e34182ed16760b8491d831115661e1c3c591790fa2476415792c9221e063c2a48063142e287219dc8e1007618f4320803b05da1a0c19d8b3d0fda48248939261249a1f043ee82df0c762aec12980e322f229e451182ab02ea4dc219dc68305da11cc2fc833b113e2acc490891d11be2c8420280ad11c61e1c408872924b655d434d8109221e2874538863b01c6018c0ba80c90542518c04c82c706cd238e8c089031f320d2c2e887ee91bf1a0c176847311bd238601d863d0c820cac59d8b49125224b436e432b85c24824195464190da43142fc840d02a23734341847305da19045a48b2711bf17748b39091106a20dc3e891d923461d2434d8109221e57f440393950a1a2382320c2ed08e60b8446f831106c21e1c3c591790fa2476415792590d360424887818f0c822386073819491bf11cc17094e906222ca458987870f1612f41a687cb0fa24764600925906e6443a31ec03b019e2bbc31e899b11be23840ab8bec91c3033c088847311ca2384acc8adf1ad6028c17c86830e861d143bd907b20fa44ac3e891a31402038c0748063055e0aac548818d04c6238c09096310dea2bc2471c17503a65acc15048df819e266c23988e511c22bcc34082ff25ce4ef457587450e96130c8ec883b26362bc4363874d09664aa49528ad30886237c54891d10de257c42dc8adf20ea5504255865b255a100499848df81d22fda31ec0cf11ca238401d863d11be2bac366830711c6485c33a934d0bce116c56f931507d202eca148b2491c718f406788df15d60c1c366811b17de3f2c5b148df8c7a21b60a886748c7b033c57788e311be2bcc31e8aeb0dbb0de43f091d90fa21f748c091790d0211cc17d91272d4a4b245fb8a530556240c316850d01ca1afc275463d807643140678af315de2bc491f8a910d7211cc0a88dcd15be21b4419883505f645848d18807254657f45008549031a295ca3b8ad3113a01dca2145518e9a56d453a4369967226fc9438b468077287c31e8551167e11cc01d86dd09660da45a18681168612fc74081511b9a2c3c59185f31a260d348488c09269d0da650f803b06d21b7250fc63d0aa22cfc01d86dd137a0444369868320d60bbcac395a50e8a093c3bd8ab50fa247648d183c5143e496488782af02ea397a2a8c6dd0c7a00ec2a88b1123321e1c8c08cab06d22d1a588c5510c7a56dc4df45518c7a00ec36984730d0615421b4c6c709660da22a8d19904ae0bb43c3878b2a7642a48bc87d123b20aac92c8bf704fa18b42a895a08dbb18f436e8b3f166e0de43ee90c122f21a0c83989bd2bde2d0c455cc3504c6230236ec63d0dba388c59c46dd8c7a388c01d863d0d8e1a0c588811b174646641768b3d0f0e0c1c455463d8c7a033c36e803a964b033c07c82bf152203a472746dd89662bbc341847315da1b745798b2513363a046e68ad30f6e2b7a592c68327ce1c5c3e891d90ba647e4964910f15be555c56946dd89662bbc341847315da4a0c56986110aaa47e41fa8ca31942204482688b908060d3456f463d819e2bbc3418aed00762bac1bc83f719be3d6c2668e770fba280454880630a9245e48c086c7019e2bb457786830c7a1b74482ccab15e51b7608d8307186a098c156818d142d18f606796771335152e1f78ede807700ec2a58b45167e0b84a749125168e26fc31e83070b5a05446e694cd120a2c9231ecb4505c244944df94e90dba2d1a2a5c03b0a962d0417086832b0a53a44de8b4305da336c8e9454b8076152c31e8683174646641768b4919b71e1c66bd17911b118f6adb89c08a97152c01d454d85c24494a7489c28a970b8423986832332095c17687870f1642a489e917923b2155c2aa82af05562fdc887819101ce335a195d4e9167900ee06788df15de2bb457884730d0600ec5758bef06f2449c1fb87c102be16b43ee87df0c8218f466f8e77099a039c3d688a71402152c2a681210656049c0ba83bb02b23cea01dc0cf15de2bc4576803b019e2bbc341847315da266c08882f924721dec83d874501ce1f448ec91a323f24b6c88782af0556064466bc27d0ee23356392806a80773734b108adf00762b4a667c2572c493336a99934b1ad5241604e825712092c460678aeb1672055c8784a0f836a49f24a7c9bd2c56) (ReplayFast.packedGroup 6 0x59340ec82df1d8d164ea748592927f0bc4ad38b47062524c634785a0924f063c51548cfa08a04ba06ac0f52d8e0352463d4e90ac614ce25f84670822489488a868705e227dc394872b23b21f2c193851522f246042b095fd02b614cc15548c381d611f4203857d0d56115c3f9d651071e018c19987f30209035641288cf0dea03d449889270da613f416d88c71186035227ec46709f9249e49380f49263249c49882db05be291c5379224926324c4075911513ee4c1c39583b518a524c649380eb0616489488a863b0e56158424189311631249e18596270cc64d740ec82df01d60254b5a812e91a303ac72d48cf927e1bd44938563143223444678c00943353a4493c92716aa25e67ad8ace924f0b84493897916c5249e5618927226d24fe37a8271127e28645f6493fa9d220944a1893f01a924de16f82e104b903d637a80f5126e31e48b284030be602ec20f93af01f203ac7208dc5046639a249bc8250c1a1bd407a89371941035617a8687222a4894394872b23b227dc8bc91810ac21454afe82ab0326035249bc933126e1b4c6004ca1904a2d3a38bc5d50d0e32ac38b883b12ce1e4450f4c9d8d0e1c5a604c073148914ce29980d4900b0b6c16f8a3e8fab22644d8476ba4be1d0a380c6c70d1609ac7f64595acfe20944e54491894a129c921405f88ba151402f40d58c5a119c25f84110faa193435f88050e021dac2ca81db01aa1242600c4bf0822119c34391150e521f2c17891792bfa14cc91282ab0c5a1cac2b091810ac630048bd4b478f0e123c8f14b339dba445258fc6af21261aca4f4c9cf12da2d1c4d746fd84ae0bd437e89e90625294634384bf21724efa50ec899163d158e0778fee81eb1bd450c8c9d18120bc434380f52cfe44544e787291b9a46045288b3281eb1a1c37a8c0901ea1fc42c940f58d0e0bc46e680f50ac5164e34382f1097e1044439887708ce48949098a1d0e521cac16d917923021f2c2b095fd05561bec37f85330c5a164c3ea4c9d8c1a2d6a604c6f514220b845f6882517dd300635f87d497df26045a64bed904a2d525b1ca1d104a0bc456146fd8baa0bd437e44fd85e213f2493c9270daa48925a3c559196d2cb638382eb2a5d2c462f3924e945b0b7c17083c4943f0bb4924486f8182087a385c65b18c90aa61a683e705511bd637a870b083e03e418582bf01f919f61f7867c8e171c2c5168b112b32031c36680eb08ce1bd4b3f9225021221bc31d872b23b20bb463291d122561e2caba89d312fe0b8450f812f12d602340ba8215081a077c32089e32aa52c4651680eb08ce1bd4b3f8109208e2732586c561090528b6436870a94330b84508c0eb08ce2386176863c8e170c2c37a841f0e1603e415f80eb1c6e0c2c20f80f9057e38140ab86cd060e046c7268fcb045238a2385ca11060e03ac38586f5083e3294366811b2c86238449e82ed0c7a0b84a148b508e171c2c508c6f505da107c65280eb294620944e349f7a22a1fce8a38c128e17046c18386cd161a1bd420f8ca506161fcc15f8fcb145a1c2c07d8b110892115c33f80ad017602dc596839703aa0fc45088a192d1627da516ca2d0dea0c1c5a387f382360c1c3668b0d0dea0c2c7e587f317da2d8c07d8b11016e07541f88825144d2fb616181c7142d2d8ea2f8a2d96264d54056869321351fce183811b0d9a0c2c37a8b0d1f9628b41618a170fe603ec05b8b108fe72c34183811b0d9a0c2c37a8fcb145a0b0c50b945f2c86107c03987f321361a4c9a647f3815a4c54a6680c30fe60d8a516c3c703a228b412b82ed1f652d1e08d86cd1f960c2c15f82231f712d1683b826e96232c448d84b3f8a6a234c4054b3980c24412592cde323663de2586cb0d16470c1c8404b0d961a02b4589d35516230c1c22d9314961f36fc71882371c4d0b66183811b05b12c3629a8ab7a136517a51dca3b085129d610b82dd04351e3610b952b04351bd63c686f50ff20c2c23e919b28dd1fe63fc80c708fa391c36685df0bc64a9424a849b14ea2ed48ce4a758d1a4d543fc80c708fa131c5448c652262004400d810312a121d605183ed22a11bd637a841f01f21a34185935502ae47a237ac6f50d1a4d3417594a48deb1e343468e4726aa179c2ef85e3018e288c37a82e1139226e443a919d260e418c1f689ae9447391c2f380c70d9a1a3433192732736126c5da8922943f04249349256943b119c27ec0eb0c790c3e27c84fc859b095c166830e937f46ec9c3497981de454a496c47f0d5513f627e85f08f1b3c8c3c6492985da0b8447189e90aa1249e17080eb08ce0424912872b2256458473086e0924b12dc1eb48e384ae0bb4189480d85b60b844c9479385b60b84560478d8f261e32375c4b327121b04331873315121bac15b880c8f274b549c484c7083e03acb3f879322ca31e49d784b3080602ec07c8dc51c822f6c112827b1c691e4e075846705d60c2c20f81571c2603e47b6866308261bb474894611db20cd43c988e1a3ba0de2416c3f70c1d1e4e4d4818f233e41523c6d67f0f26273c306c46701d64122166c5ad0f121e348b087ff22ea0b34306479385c21bd623380eb2cde0bac31ec7930211154612b85ad1e79153641686e086d318ec8ba436790461b8219dc03b0c7a0cec1b389bf06d20bcc4938925228a2ce4892958705c22adc37a8b4486d3)) (q (ReplayFast.packedGroup 6 0xfdc397432b84be4b541758ab3166e26ec16d81110d11097e12f832b04be199494c894e8ccb1b048aa830b02ae4b54175825f0a9a45144de896507ee1e3c94b425f8da6244412f86650e020bbc38b81112a8a448238bc701056e0bbc185815706123ada380d1e501e6038c9a084b508f2198c4e2886313963ce416f897b0e0217d483892d10d1e15ac35882b70e2d199612f8b3713764ffc59e425f8d82455436093890d1a1b4c4888663166e26ec48e811120e643043c3825f05be1bb453885c50e024f0c5968b2084bf0c2c0ab92d505d60c3412f9055056e3ad22d9c68d1c8e418c00d968c89130a2c3584093818e101440f401b88f219942b886aa8023024400d8093091200442d9468587ce25ca2d9c5b325320bbc34292a10e3516ce00b880d23920d7e7ad89948037024c048848900364a64008920905c216ca0edc8a70fbd006e04880930912004400b866908f2449417081db16a9005e3ea89ca80230c2c3f58e470bc6179c1cf868d098e11e420b815728de1954332918d0022005c00d80af020611741af914b1d5e0aea3f5c39f0d1a131c23c84170cd21aac2b889230022006c08189510f63179c72347a1a2c2238a397d14f25bd1c6e9608ac28d0b561c56044898122122434292990d0a1c6c7ad898e8e372034463468984ae4532342c6850f264492342c9c5139224a44c645b394ca275a2d5d4e913a1153615b8ebe8913024424492992436388c4e7448989120444ac295931699122604980910616055c4e482e1143611e420b8489056e259ca84818f1d1112264e482e11d690ea67ad898a874f26ecac38ab281270354048830b02ae3b1c170809286ef0fdc8c390728127270494c8b3a80cb11c498083e501d20b8425891ab0212122408a81130e561cbc33f86890d0a44ac8528f6f025e4144049863b0dc616cc2d583b9262e01941bb437b81d20b8419fd1ab0212123c2a640d18bce4e1a052c53f08b9024606a80d1012245bcb63810502a21ea46e6916f2d8e1a1c17894e9014a0cfc16d8ac7155e3a9c551433f86220dec3c380e90eee2b1c55792e5154502960a884c92d8e11f425887a9082e1bdc5178dcd0cd246548da8c4109ea0cfc07180a5223609ecab08a2c820b53a44c08b408123034453280908113228c044409182360354068810508f2105c2648091074e0b6c16f8793118a232451f86c7096a19848f29341095e1bcc4f38f75008617142de80d725a247543d083a889ab15941af43a789aa0412010c3a700411c460748f3886f733c41bd44d58d0e0bc4a74911b01c603a48f28ac081230354068810508f219a404882e1122202240edc2e117de24dc49890851451024613881050d0e0bc4a7491690622446c24786bd0f0e1e2407180e701ca45e489591e52bfa0aac0ad812d1286076c048877103221c521bdd16b062210ec935417f8bba1ee49d4410585e205fc08282db113e2aca082c17f05e246bc082417f82fe0b7c178837b113e0bc43438a712c4e2cdc8cc911f261d05fe1bd866305e246bc48d891f12421a1c363811b176a09c48b483112236123c35e87870f12038c07380e522f244ac15595b5025a098c0ed8a7101220a8426a8a630ee205fc0ee90e70e290dee17894e9113e2cea082d18f156503460688105032705448a0410581a20354791916f2d8e373459481511ae2344c3d8871b2729034606a8f2303260344082832b81524792044c6c702362ed4044410586f21f848ec96a51576388c9048b4305be589c53c40d18da6244c59e91e501c6198425a84791292252c4a380891586279c16d80d105da0c4431e87870f121e2c21d847122f244ac8ec82af025e04140c781910122024c3884089899212d408d84170d8e12bc8f293410086198423c87010bea03c4968859b1b8e475428387eb0ad6007c35880890516298a132c3f306f5064e79180d504ca0cac0c9921b12f1064e5aa8793158603a44a5894705da064a523c0932aa90cae195841708f219a452383790fd21e4490d9209143e24dc4988a34948f13245aa82e105da0c443c488a7150224c45159509124e094c7a749318afe0adc49886b084cb3c8c06a832b148e29bc23c837908da1f7c7ad912b0f5a45845648acf05c20992537cb55169e24a45614a479e46291c90482e11c462d6a523cf2301aa0cac23c841709922d541708ffb056e54244938f6686570cac5a44369831e2892132c36904c9238e170917484cb0b844714193a45618f43c387890f1610ec8bc912b22c21b7c8ec82ab24ce47c4097926d0c9218fc0828265009a064c08a80932aaa1b82494c0e9125128461ee80c691c70fdc2d68c392b1649b419990e286730ce421a48c787ee1e3c471482d8b5a20b237ac6c523ca198423c841713ce0e8406b92b323aa517435544fd85b60b8456740d5918e13f406a86f514220b845168b5d0e9a18345ac456385da2cca299c4bd2739045e08b802089fb158c06a85330dea13f416d8a1994ca2b322b1c0d50a662afc37a856316a5230e6828cab139914ce46184fd05c209c429944fd89fa230e37a80d5104a2d4a3b5c1110ed641ca2cac4831631164e8ea94c081eb1a3c34585ba81ab03ac07a80d50b260c2c7958157083e5b2450c80f48b27035407a86f50b2a5b3c06a85928fab53a44e44595acfe165491287d50c76230a50cc30b2c4e) (q (ReplayFast.packedGroup 6 0x4ae08d814881e70044032812b01e60bcc18596932b0e41cc3a291a3049609645ac8687193a0abc116928c84b30044032812b2b6e03ca125c4750d8244a49809155080602ec556956e81e70c2cb4989cd04ae46643c391811956275407982bf1f7104ae032969302560044088824b05c2564c5ab424b8496333c12c412b80ca00444e689d305da0b840954259802244944e9424b802244944e6412b84ae1544189848f0f1244ac8b0812b265645d2079c66f1882570c07984b32bf64a0c968424988064c0211ec09511a9086608d86cd060e590c45183bc83b30e74342414b844a3e5204fcc6b0675019604f8011029601940ec9287239626420ecc0650296027c0088abf138e0b6c08882f7224505b6363923080cb052c532814b013e0354008833b00ca271c08882f7277a1d0c3a5912b10761cd45a884b50cde17d42e195b514f9052e04f814b0022275494c8b52813f027c264814b00ca046c0b683790fc247640ec96a5002228620ecc6c701aa004419d84b5082e19bc2fa85b90b8641d416a82eb22fe0b7c5328a8a82db0354008833b096a052c0328b53231e0bc455f866f0bea170c53e82df012a45a4188848f2539027e0a5809f00222d4ca748b50829705b4032814b073e0bb48bf80d500220cec16d82e1037231ac0ec414b80ca0bb40b6814b08da278493c414b860e0354008833b073e1b3408d9643077a3f2c129920905c224dc0a58a33036f0c1c366811b2c860e7ca2f8c3503ba077c134826b0d7606da0ecc8cb084906e68a289d2836f590c50b857519a505b6008816d138e035419d9125002224ec49e806505c210945a8416d802224ec49e80d50676019418383bd16a20b8418382ed202505765a989c725822d420a5c01105b60b845654065829601941bc87e90f221f74860801120e646644e6414b80ca00445a595b7138d034e183889280cb034c03280111c463d6c56240d381aa004401d8c6b00ce019404fc01114ca486c5ae4091a0e248c2033d35516262c8c34980ad156d01960088b4b00ca095c176806681171b34183811b0992105c25a866f0bea12bc61a945f27de08447d9814b051638ea033c3071f9d019606a801100762d4ca74918f16a231ac55f401b8d1a006c32a80d280230354048801100ca022c37b830b08fa4a9424d84992d263cac17a80670612027c31d8801147a1a1c3a28105a346481204fc111224a0b8455c935d0d0e1dec510408b88fa4a9424d84991e565a4c045809f05c22ae45da8b49125e199c32b80d3a31a391a045c09f08fa0c2c952849b09323cacb4982e1176a2d24497808a813f4494185847d254a1264b498f2b10be21744e089c305c21a34acc93870e0e26cc2e885df0bc60bac1ce808b233a03e44c580e9013e18ec89586e3025e16a41db840d1c9e1a94313409f8f121cac3da8779061a2204933843904560f42045c68d0d5615c4491946e80cf53a44e040658022019c258830b00ca027c045916518f219848f2934125065a247dd80430576030c007834526ae434427693248117034c04581052b0e2b1a082d0730e9620ec177917d25422b22045c0d320e61d1c3a484b1082e130c346966f0d9a427c7b7930125061c1420180c117ea09ec08280e30116057458d410597c6541c8688003043205a42098a5f047a29a2069c0d32b0a41cc3a5883b2b0e32ac56740d38962105c261868d2cde427c7b7930125060bac20180c120a218ec13d80d3020a05740718be321a23bda0aed0730e8a476479b410582222a8c16d868881a741cc3d08742813f019c069801081170b8488b40658022019c258806525062282032c01100ce12c4048808b013e273c4c7886910d64c0494189ab080626dc25e834d00c9027e045806700220244980810502ba027c4eb415d89624a0c346966f1ede0bac828863b101a05744d7899304ae11c4074908882bb2034188878922c245d2082c80d29d21c444c9409f932a10244d884710b5a0dea045c06700220244045809f0b56273a069c669236a03cc62084b108fa450498092830182030c988813f25a21ab415b821f18a228b451d409f81220044033808b013e0b844c089d6813f022c33491b501c61bf407189d704ae599c3c4912b22c249b42d686e0811719a48da80f318822a24988930080cf0354048801100ce022c259809f10f6339a04fc08b18f2100c9d7912505b63334553408b98f2100c2599283137a269c4d984710116270c34387b68117269c23893890dd6174444087b32729019e008809101aa022c04f806728f1027e89282e1020a2d22033c11108fa130c185868d22b659c489282df05c22d0459a892b2bd61d143a385d10eb247648d1875f04ae019c32b866727863334593406784e22a243998549056e28843bd818f0876092412582a7037206dc084809f01a6019c0ae408b8022024406a89bd13820b84a7489c30d1a59bcaf582eb0ba20b32008c01102da07649a0832d08f2198492e84b523da479463583a101161b1c91641d9802205b404880d503b2096494c83a884b30e9c0ecc30b2c4e59340ec8a230ed6025416f896504b224fc4e1416d8122004406a825f06560ddc8f293410086198423c84b5153a57e4363830b02d90dde33084b526b10cae12f832b074e0ddc4e182f10cc90cae12f92d505d60cac332837786ee339a332c9bd1316) (ReplayFast.packedGroup 6 0x1d5c5a742538d8e035400885f90b8648c419d80eb222a158c18989f70e56094c1998561145639c42ca42db802e0dac18882db0ab61a143f487910fc247643e887dd22f2004418582bf00ca11cc341912723320bb493e910f222a287c31d82af0a92018c19d818d03aa12d43b589f48ab70b6c03280d500221a0c176855b2a6e4a3418a8cdb1319156e185855b0327055c0c9436b80ca0c4416d868300220c2c15f801706d613f603286850fc21f4492c85490fd21e448ec87dd22f22994176910f143e0abc031941713f50dae03282db0d0611cc06a801115860bd45d18313157a0cec25a876b0c764b6c38b875710210c46008830b05e30afc7fd4285850a0684032868300ca11cc06a91d305da1e1c3c5953b062218f48bc91810fa2476456180e7055e32ac93e910f120614341b58194850b482406a806523a60bb43c3953b22f22b0c40389f2802f005c14282e185da1a143f091d900ca443c03184730fa249f42a486830fba45e4008830b055e457c0c694430585005e14280170d0a1f748bc90c100ca1a0c839920911562032142c01701a6019406a8011050a0b8417884fd169a019c12b928d139113f618584fd02ae05c44e444fd8d9a0c1c08d8fcb036d0bc6176830b058628a48af878b143d0a1600b80d300ca004414281750d0611cc8e982ed0f0e0c4431e917927010a1618582c323a60bb48af878a81a703543c9806508e6004489280d301d22382069c30b057e034c4c6401780ca1d6400b84fd0d0605d414280650d0a1f843e8906d0c761f748bc87c101c60bb490182a0850b0194170868305b6068406a81e316aa0bd45d18313050a1d5c3c388110e520bc492c910f106a152403191a328b51d5e8bc9181055e08b47cc428588e60a1438b90ab1e3a1af428790ef0eae194200bd209002d1e868148efb1be1005e06a8065224a005c34191d305da3b1c3c3901322f2050418682ae8eb3004418580d500ca0b0c3d082e109fa1d6434287e100ca0bb48af475996aa28a4129875889fb035427e8a650f251e86185801105863fea3c7c42100751e0e0c681d08ed7170c2fa475f818e02b429c8a368eb30bd418a878723024c6c8bc8807145118360f181e503d239d49f18d468be31ae42d7419183220aba2adc6c10cea2c4ca41811b04320c1c16980b3216e51ca1d4cb1326aa2c8ca2f80ad0d26077c2f841938616571206ac01101aa064cb3f833a859b115c85641938326260416642f78666304a166c0d500220c4c19d423da0824e646d74193847a0b340c9801101aa00ecb0f9224859b0b3406a8011047a00ec4e882f7136210240328683222a1c744fb87c9103a0ccc4b7855b25910bde03280eb12110b360a881932b7a064c2598e8101aa004411e803b1132183458e423d81aa00440c9833b081a4d0c22490c5096608f43609599073e225c2f185df059a54d451692a90966474433686f110b2309c42a42cdab320354008833b0822064c95482f700ca261c4c484bd069a0ea4a63423d81aa00440c9833b218a17e425982cd01d61d34516823d119d1cd6847950a8e5f23345fd90708e2f1a0c85441938022064c06a833b00ca2e8c189c065222a1ca48ec91810f160bc20c9c1932cfe0c4a177c409071d064e397871705de0c4c88a91d90f1621b40c9472f85de0c4c4eb962114391c5e17783130822019438b959910da26e42b18253222a27dc25e896d0e520ccc1d48e71069a26ba38bc2ef0626158c12989f7146a0ccc7388a1c8ab71524a3242ef85c20bba249c68309250bbe18982ef00c9124e931869a85df190c23282ee86270354008833a85ef0354008833b01de0b6c13880f91d4a392a11ec6d3047a2742079c3130e8d03560798c6b01a90a9ea2382d481e703cc0a4c4b1250503ce03280f317460a9c03280f30e2e5aecb4980d527da11d4258801106160bdc894861109b20afc061900b0292156a17bd5b713290a9e07987172d2601945d184b109260194a4482a7148103ce38b80652d765a4c06a93ed08ea12c4008830b01e6263c08882f7159244a426c80c30962184415f81490d061dec4fa40f380ca5a4c38b84b109262b243408aa11b9a03cc555471785b603a4032847311c11c463a4837c8e0311d4a7943118622429c83646fd94d6060a273c02f09cd0ef625583bc80a3207c02846eb8cce235a16cc6cd05b11b8e01390308d9f1b3c3c1469d8d163fb2344c50f1729127601f9310810b127404246858fda0192008c697002119962f185df0bce031c283461da712177c2f19601018e44ba275c43f09d516ae2398c5a8abf1984a9445518d1e4ce228cc81f0c39109623395e2877b128c48a43a988e622e21d3c4c7110d035606a914086f720d4178d17b090e1a0417886ff062a12fc23992492122176c11695fd0efa45e4881879f1022443c027925920da0dac286855e8657573439442f780ca11cc088933f05ee18ecb24907a86271d240ec40d5ad260352186cdf104563f22177c819103a1e448e942cda50626c2153c7d111364cac34e425f949e290212cd3c32361092e97b935081ab054406a8065096211d452787450f1641cc0c9d199139d035603282e1096211d4527851880cb035400880650675052636684751d1e414432c84b1082e130ca0081d703aa4d4464c85451a6903ce2ee87b921210196079819300c9)))) (q (q (ReplayFast.packedGroup 6 0x1342215c52526d10f260598ec686f708cc814436ba1a25872076d0d101d90d9e81083518766406a1a7d0d120350d16ad88996867f063c501432b87a6426a18bd5451406095457a431595d60cd456a4313ac3a408a17ac4b329a90bb61f583f516110b862ea85d7166101960d581a30352408c0328f3a84eb088411282270f41022e0458af8841316b44d141ef83de09d45a641ef8b6a16b453d4115960605c44d14109873a174c1f584bf0f9e1ed441996370791005e00b81e304a604547ba91b9021104561768253002e396c075811504962b0c72d80eb022a092c0048a9300622af48f28abf0d023b1c0a787f1131904560048115152104260f18d9f03de078c81386ed041204220f7d50d1e7607bc17042f3ad0a3b0a178c1fb1ce9094e1768253022a5464a59821884a70bb400b80091526092c12942ed802e03a472d81e305da46e46af42ed9eea078ca86850103c20f2a170c76f1f29092e0f1824b08ea12c49809141081a030414242df812a366a16dc1a91dfd086610c898c850b078c14242c98d8e0c04a5b91e722e6112c32c89e6854f0bfc5ee8e0a854b172c628428598a251b46e390ca8213320c79d4017802e042413ec2f904b1042600b810900120bc49608bad01c603a40758a9904bf47945484109802e002457d8a9b01d2097c58296ad160e12cc363810884bf0024a488a9a84b33feca6b901284331c6c56040fd85fa500a06ac0ef0905005e06a80fd0432005c4c684c91192045425a8ffb1d324d043308dcf0dea1bba00bc0d501fa086412c897b1396219c43180e90d0e1b1c64580171912396c52e84b52bc23e14a359065292a23348e789c71fe22714838863b08563f242a292db28ba3d9c4089023054a56fa12cc0d501fa03a4363830102360b4c00b8e5b14ba419210cd519022903f606a8009024208645498009153603f4129c0f911a22a4207ed5e100122a5c23a84b300121d3407e421981aa03a47fd82bf2bc258ca0c8c5d50bba2b8a084c6ef1cb6198407c40d581aa04240c88ac1131a2b0c10c800113e6094c4f742578da20a9a10cd43d1585064606a81090322272410c8b548323064406a81092966272c35c8c47019e105c23c8ffb0572259c129896705f631eca848d1484a70bac9c188352346201a127c00302ee302210cc30113dd064606a8109296604be4e489cb247e271a084c1552a32042208ac0cf01f22342089d1811d19042699980ce81ab0bc4084811300122a4c57c8afb0d0e03a400482fb022a035457091a31d72201c50141158d0e03a435c82fb0bba4e0c06a883323b244ac8b093cb025e1b8421c83b70431044e0048a9300122b5457c8afb11ce23ac23880e90d7246ac9e58191022604543958351069e44ac8b086df025e1b8431f8649148d064625f8687032104260048109130a268c4d286b9188e266cb49899f027609244cc419381ae279a084c00902122a6454d86b91b9a5b1c5478a9507d6174c2d6963906cd042608480f929510426084819300121a1c6e681512d8e1ea45738aff15b611c43db42198d724d8c37c848d19d220ca0c9c1090d725b1c0c985ad141a1b8209dc3eb0275064e0048dcd02a21ea45718a5715ad06469e5832b235504260048b07021250fc579410980122c1c00480e92d8e2c042588e8115ba16b4238833e81fb2a5452788351955035639c88352cf9034e074864514a9023e12a9602811716b457a40659e52347200bcee5019d0026004806506160354008c1312ced002607e80d3002e004404586850fba1f843f4917923b21e44047810905be0bb48cc800912f90426904808a811f064c045c0fd002e019423980d512f6218443282df049e1a0c17691d30c7a124c3c3878922f244ac0c882ab01ce039416f827d0ee21c5404781150259004607e801700220bb48bf82df14ca260a008c0fd06160c2406a8157002e25ec04582df1d810026360806508e60044341911502120aac19d80e304c612d43ec866f048e4cbc8f6832d068a002416440fd81fa046c3428a1b03261f848ec87dd22f2019434182188327005c49b920881fb034c07e80172d2d03f608d80fd05be093c18b80fd049e09c40c942198d8e005c008911505da0cec155939304c64fbc16b419380ca1a0c032847305be42243c591d9222a1f4483692590a1a1e1c8bc878905da0aac13e862d0ee61ad4453865081fb019406a86831436005c0088a8105ea53a45d1831304ba0cec363939327de298c13182ab22f2468c3c3837a81a7004406980fd04320354185819284331a143ee917900ca30d4131825881fb034c7ad806500220c2c15f868309f9034e12b825301aa019407e80d3131a474c176953a81fb004418582bf067603e407e40d381a6094c00b806501aa0864aa38c35062e098c3c3917904b31a0c4604257850a094e00b80d51009022e17982f51395005e16d82e1002e0b6c12982ed00ca1a0c1b580d50022022c19d967f222a158c394825722f223644e2408b8e160dac36080d500ca0c2c20b84b5246217142de808b04ae24e449a89e304b2055c0b889c484b30964abf408b896a0bb403280d501164a3418a89c50f16097c3e884772ada26a21b5c6c10022520c8aa863b244a0cea129c2db05c2005c16d80650d06094a188c1750e69094e176806501aa00441298c6b067644542b1872904ae) (q (ReplayFast.packedGroup 6 0x14be7e4802321fa08a428fc30320250f4e011838983c64dd21a9c02310fe3f247da8f6707120d4c18d80230b2e0f4c063953f13c61b3438382eb04b10e267e480230636165c1e9936c846f08dc1c44513841e43e2285c4ed0a15143e29382130b99090612080130a76440428d858908fe058c2cb8dc3177a47546ae450b89ee1732273c59d041e149c4274493888e115c97a448d80122bf21e4cb0b162a0f9c595438d80122bda1c5c68d12590e2680e8d1906e240521b3d2b30c7241c2176c3f705d9062601b818886b7143c249434f865e0cc450842758b3a09d20fdcc1d189a07ec5cd42758d8e41d20ddc485280a254a07bcd371b2e10846ce405b87b61c0c1ad93f28047016c011827503763fea076c2331f91016e076802304ea0d3c02d854101ee442418186cd227242ec18e852f0002003c7c28f571c9103de07b8f3a80b70d3c13a8fc901da008c8148367043e08c411990131be20b1c02d80b3064a547415c82b300024f940cf93ad1e890d9e01180ed1f9240a41198644869f09d479d80ed00460d3c2a080f72212212c5898f2e81ef06848138fc903fa144c00485f91c3203da1a7c0091e76409c7e481fd0242087c8148233069d09d67e4802316da40a4119865881ef124c68e40ed9f2a008c7e482272052052c4258df080cb2db4814402981ee2c92012c6a70dd9008e01281a1204e3d9c13a8fc906ce01946cf80ed2046142c302822b1be20e24014802281db409c7e48d9f045637c41c481c9063a08b48148535060644242c080ec87133f2410f838880cb3f247b38065045637c41c58fc91ece18640e940659f92409c03285f90bfa181c81490210a6a0cac186436b83c60782032cfc9034208ac6f8836b1e76019468e81cd15050dae0e486b486cf156c7e4427580123d9c813802503420d9c811850b1f92181413a8d9f0406048410f8023038e3fea011cd1d00460daa13ac2751f9218647b3427586ce3f247b3802503a609d4106864886d706541b0836a8297052c7e4438b841a0e2695a831a86cf00247e4902706ce367c10180250242087c0e48ffa86cf3f247b3822b069f0f246f842758c7e3f22032c51303fa00242494029838e2a0a012cf670052009481180651f9208ac2468df080cb3f240d590270c0a223c0048a05111a142c68e806504ea10a41169029069e367c10d80230b4608ac0ca8df106e65874810852d2a7e278c89c434f83560d9a13acfc9204e078c1e582031b3e4f7c5c640659a3a409c2858fc90c0a1e82012cf6700523f24813800900ca0d3c0128d1d04ea3ca41c48a05056a2a0c2ca43898c0e17f4810838b205109d60128d1d204e3f243c8802900ca10a430c821e804b00a47e4902704ea0094810822d205208ec1c2901b07120ee46cf43898f2201941b3c7930851009602680650f2200243038a25045a0984814876304761c8c342836100d60094846837884eb409c7e4879100ca10a410b827506c208b4814853521b6147c80d83b320420cac2ca434fa04e16341a78d1d2a1e0e241b3434f8b1a0d848138fc90f22019413a8735063708b48144275809a409c79d8027063633543aa4065834606a40328f3b1a3a3fec138852112b2544c144902b1cb63fc431682750d2e1a8c1b0838909ce406a13ace5b205616341c4838d203610d43c740299f92409c2fc80290d2e0d3c811861f0a62142c0d5822b0aba37c43eb87691f9206ac00482751f2a4ad40f18260869f3f2481380090afa1e443518429069e3474354821f006e08ac6f8805300f11aa67e48619816216521a7c57d0d461e442fc822d2052186481082610ec61d4418d83b3069e3cea351cc8b1912068c0d48f3b1a3a3fec01b86a90d46194603c835180aa465a014c3510c4e00a43288fc880533f241a890230356409c28585f91a3a1eccac490d12036587401447b39a3a409c2858fc90f43002479d81fd0927009c6fb43519f92409c00484930f4234743d986192042409c29a83508f673f2432886228f431e4421485f9009a08b481482610ec61d4418d8f3b0e2a1a146cf8793841a18fa3c8c1e3040607f46cf8b911e75124e7e49027035234742498a6720420d466a083508f1700dca6e4029805206522dad0d50cde4dfa0c2c185030613bca2642df8b6a0b7a3c4c00914091e1e0048af48477148486d4237847608da32bc6570cc908de80b83731a2d08d611a823684770db41b78d1a846b08ec6ed82351bb908ee11f823b1e9108de6f78f63046e3e223b9c199032e13b40018186801b065c0cc800d17551dc68ea84572c351dae060849909b1012623a80488eb353b494485f68e9b186416e874c8b2705848ea8593233a0a2431c4757801a001403c474d9e52032232ac65522211ce626381cf148a326486e47358a42202a395c88b0d591c5e57c8a93287e2baa29ec53d0bed1c5629a85210b1509e66ec8de904f2370237cc44f094a1c1237acaed15ae164457a46e1a6fe0e1498046df990e31f42108bd08d6b02cc192468586c2404232cc7611be1071629a81c4891b02dc763438b87161232328c0b90b2919261169029256a1652322c7e71be118fe1108f948ab7156c7ca463da6fe455497b45b7870a43422cac22b1be1123630c848c8ac702ec763455b84423d9a280d1bd0b6d13f62cb862489a3185c9ba449381863b1a246c5350396) (ReplayFast.packedGroup 6 0x20944038a00809f019400494b302420de43ef804f02020a964538b06820311e433483790fbe44ac3ee918122f2002486182fb100e1a1c37f8a090df617442ee82b7091e2b9c04a812901c610d48d082a3092e0ff4868404f86f21f7c00494b3024214c400494b30242013c2978b06809f0024a5981210a760de43ef85611826145419380eb08221f848ec87dd230211b425d810105ce23dc17d86870dfe18e408387cb0df6176c2ec85dd009e1af4984410181d60de43ef912b24da482c3ee406580ca04043864065ad2e0192080c2a52c5202243318101056e52cc25d800908da0de43ee87df0fc215848ec872516022bb434380eb1826041c31c833300c63af456b472586f21f848ec87df0ac211b433182b7001258ac57980eb1826041c19980631d7a164456e42a59e46019623694b30012019458092bd15fd0196a5980090242019417382a480cb132c0118ec70186019212dd38921d21ab2080c10104b61c361bc87e123b231ac88a803a84b70404b1494b300120de43ee917904b60de43f091d90fba46040809629011252cc00491151209096e58088071409040608080092966096c57f8307054b58ac583425ba96611b4080800902420b9c93c87df22c21c94183825a82030024a5981210e561d5457f8a0904a20b0c080818f1ea20bec58386cd186a517c34682a50e191d5639594b308da002409082e724f21f7c8b0872504b60b0c34691b1186a517c152d10b05120a92395d4b3001204843958aff1412094408092b08e5752cc004872b0241096e5808a0b04b63f22395c4cb05ce404c0118fc91d8e02dc1178df08e4b0b9c00485f129962812391c44f12491c0e15a91888dcb063c17d8f50835b443c96486b5035a3d62370c305029e0c8235aca0f221d1aa61bc846d0d06449c31d86a28d4f18ec07182a28d471f843e892c90a924f3a113c5f9044d167e2b6872a8793113c2cf4363869e0d8a176c2ed0791012625880488d3b1b848684261819e098232ac68b0ca913ae361869c86530ca4275468999da4a12342c5a3175d168615b85a0832b06b40ca459f88863fa222ac4550b3d04ae264812a8cb31b3c5f086b08c930ad407180eb054619a4067464580ee4c9a047d247011d04063b0819702024c5231fc2e71d8d18e620880eb18261f2c1b281068c5b1f743ef9181225659a437d4619801223b230bc0091349180604c860080e709c403991cc8c03102c70b4595801226722c4c009160d158e15b866727f9157671f8fd508423f8a2adc16702ca0b6229dc379079a1f7c298c8a715e114be23681db24f1144e23b85128a3f0634a21451380ee18a42c0839928850ce623b833889df00244cf8261133226b411844db869618a221bc457089234ba110ce9f1d2208847584413a7564ae435641c3a9fa070a1e9ce132d063bc21c2c00916050dee0048ae686b7002457f43538012268a157c111055d0c6e2249138861b119c0758106855f119c92080eb23490986004899a846300244cb422d89de1b92113c191178906ce6688eab036639ba0e1cc4103ae073c1c2853b217d06ee34182ae8353175c418417390064e520a5c7ad22c2562a035c3e107be111c24b84da809b26642ee89a48047008c7e480271a3a0024026806b1ece5264814814b204606d43008a0482970134011806b0eda3d9a035c0270012008c68e8fc90352280c502804d0ac601961fb9020809b008c7e480271a3a00247da804d204606d4502860100c9013601187651f69008e035804d20423f248118609004e002457a8023293a40847e490230c120024056899f18363b1a035c0232192008c7e480271ece08a480981731d8d01362b180239f92009c68e800900460134811806b204218241b98af515ae03241c980a106aa5272035cfc91be20dec7da804d20463f2468e8df10342008c0a592d717621f6c6cf820f1e761a243aa87250826581c00183ff25a25872026c30d1ece070c7fd404b97620322013cd1d00463f240358027036a408c30a902904620962013c1bb009a19640dd806b1f92013468e837b009617e400480230c2e1854810902306e6009c392876704c208940f187db1f2906ee18d90290376068403585f91f9234740048023045a089c811431b8376212c02641bb80d63f240268d1d1be20dec6f88fc90376408c0d085f90012008c30b902106e60c6c7ca8bb11b3e581c392876704c2078c3ed431b9be208947e441bb804618540dd4241829e25a4076c46d259501ae02680ed1a3a01ac8118fc90046212c8148601036a0024113c2271f2a43e428981e306b63cea076cfc91be20dec7e48df1009a008c2cb8541045e147c2f7406b809a14ec03580ed21b208b602681bf0386547a076d02901da37c20ddc0ed205101ae011824103860c7418190fc809b3d9c7e4831b1ece34740358fc9045a408c0d485f9009a0024011861720420dcc1158df10376098411087631f2a1c8c5d88352845b008c30a831a80d73d9c7e4831b1ece08b41868d1d1f9206a40268009004601ac81181bb07a64084304837304c2302c01343d38452147ca9f41bb83c64ad43fa81bb086d01ae011851b0b0e43f2013c0232c0a01ac6cf802712a63cea1a9d6051b3d08b60d08d1d1ece013400480231f9221fc1a99021045a40a41e9852f2046074c3048373037609846cf90110ec5))) (q (ReplayFast.packedGroup 6 0x1fb41e087e113621f448ec81ac8447201c17d91a3106a4c6a0a3c2530446094c6a88147087610fc21e8a5116a90ea696089c686d30b94129418185fe3dc20afca2b12ce4b04514414785ca1c6a097d4b306064d34349845708921b34384814722760414364815f06420b040c0812f06d20ea41338a27284625aa1d4c0b7017a030c10a909b07ba125c140436985260a5414492232341057e08283030d9a057a195c1050581057e36481472276024451383a9138d051e18186cd098e057c0a3811b0e124d343918b128637063c15642419cf206c60d981b1035e33620a3c15f22761b3418181050482060418d8709269a0c8433f832b028e16342c38521167e326c1ff821f017a10da195c091064f35444e2431b812229da120cd5902bf1b840af4223931a0b944e4415fa276041416086cd06061b240c0812f240e088c239815f138a25a41bc818f0fc20c6c7ac415f82be051c4b34223820a44ec16083030d9a1b2411182f91f9e3dac115818f04820da2111c10506064d3434986cd0e1204bc17c8fcf1ed640dc3048223045640d41958df486371f448ec86b482bf1a0c0af87c1224e1fb466f863b0fbe25b44b084772c2a09661fb814a825f44ec18183270b19041620a9519082a04bc25a86c7292a537c18d83fd00020acc15c81050602271c11f8016820b105409784b50d8e5254a6f831b07fa0ae412c8b4b16a6271c655868705f6046c082883484b304bc000868301d2529c1f4423f8d06272c4e282fb195620d43e891a329764b6a097c31b07fa000415c823f06020c0ca57812e847f1054a8c83fd00020acc15c823f04a60b945aa8b510d0603a417d8bf7238e489a11fc43506360ff43668001057208fc4e38b5102363f2c1728fc92cd6096211fc0e901a627245a6811b186a1a0c5fb82630e5245e43bb82ab055a08fc9fd8fc3165d0c6e20a9519082a0c6c25a86c7292a537c08883fd00020ae407483e90c7629545a58c6d16a50c6e1fe800105660ae418d8303295e005c172811108b510d65fd8434863704441fe80010566105415c831b04a60b94a8c845b96aa2d4417e868708e6478218dc3fd0002105415c831b09625244247431b87fa105400082b9063618eca8c845b091f5ab45a8445b81d2295218dc6cd05660c6c20a4435873e317419086410b8205e4437431b86360ef21fecf5b00010fa6b258414877b2a7487089e68753063c17c8f6a83030c0c366839f0d924d34a698bfb1b4a0c8422d84570d261a4433285bb0302087c05980bd167106b60d684772a110e5e5fd9418864f11dc15a82b30b0e13b47af83270516488a193c58721fe0ce2191c215043e077c2e3431f946e02ec0db42a58cba31920a5c7ad01c610d4199870f02950a7e448837884bf4af44e8425199be25ba114d14b0afa30920ebc2eb2315051e2ab8146836f13ec27f85ef103d023e0478caa833759cc5f482a8832b560cad68ad68233059c94941178d1e4b4a086ca8d031a06ea080c25122b1027e9ea825c811317942f08510809f3d6c027809f0012040454b808906f21f843e891d9221e4b240318549057e0c1c08d86cd00123f2c1f881d513d90406791808881232094067408988da0de43f091d92796013c04f846d06f21f848ec80890202002445a88b101221b7454b409181221f02080cf5b009e027c2658009033503fe2be9588813f3d6c027814f0602027c74c831e813f053c8f3845108960c0426483231da23ac415c950904523a42010c405013e116407f8020813f02b408c81168123002407180eb04bd022600493cb1535019634382fb2cb9013e03280892c52013c080870b060e046c3638bb50992228c9c98091077a1a4c2f591b08113013c03280892c4e027a080c8250675022603283790fc247640448c6b01cf445419d408980ca0de43ee918122f252cc26580090112075c3438cab05f6201c57686ff140a03ac0c88eb90de9019603294b302023c8c2fc804f28be077c61a826b04c61b3408d83071f9600242ad83790fc247643e887dd22f211b425d81b7073e0b0c0868a0725922fdc887915f0d06449c28680e7055a06541148c490b550436086806300d20fc42a4923724fa2b62080c04f07520196a59810106f21f848ec87d10fba45e4236804f001201945828683224e4b245fb910f0c761524071806302b6098c92282ad0a3e282a080c04f053e0de43f091d90fba1ddc8bc846d296613240048101082e19a423c89312a120a94505810d04ca018c56e840b0afa50841cb8ae906960fa497e929b26f10a962368807257a2822080c3790fc247643ee917908da00240eb8807257a28240808af0853f11b4a598009054a0a7c47f92bd11f10a7e1bc87dd23020024193829f160d0c9e334875f06f21f8c3ff87dd08da002495e8b01064e02b41fe85d1213a2b741328a0b193e158c3b843fd905a469c12a854926b6282a193c009160212ec2f98ae9044e32c48309029073a331436b81250f090a961bc87dd230211b4a59800903ae4af414fccab15fd075e004832682b70a84ab3829e820315fc15b817501d644cc0eb404fad2e013c00494b30242040404fc825013d04061bc87df00120a94032c46d00ca430c1bc87dd22f21a1c0ad800911f61b72032d2bd0709013e03294b30012013cb26808902020c9e4128af282030de43ee91790012) (q (ReplayFast.packedGroup 6 0xb4435c89c50b5a00a40af817505f632ac343855b106a18ec8d18c0704c60ac40c681d1039e15b405e8322828f04440a3810d034a052c89d802902be48e40ba87430c9244ac094808d06b253ea0a3c10d034a05540a5913b05a2051a12fc3f50ab232ba0a5c14b06f21f748c0825f055232ac4e742a9a642097e086814b2276154a0a5d0c304be0244086866906f21f7c89d942308f227441fb85ad02961f0212fc10d2276097a0ccc9c9169a4ffc5aa415f82aa00ac0af8199082e11e4a8483fd02aa00a41544199819e4bec0cc425f86be508c1bc87dd230211b4655825e8aa7275c17c855285a30da435c898d05a22af21afd42306bd156e62193828aa745144eb432b9632249c5158b4f066a09547a94199833209061fe8966837309049de415d80ee3cd2086c10d064e00a40dc80cf2a32057418e846d05d610bca5f914513a906e60868327083e024410c815c821b086408641aba25a4ef2086c029064e0c7417581b9005206ac086868306561aa44e4432b822245145a6941d16a904360148d33021a0a3635489ca835700a42a981ab02be45144b641ab88e60a348a281ab0655154e2a9815f1492508c4b7455388e600a47dc855314924b041d1455384aa2d3ca1189d08a770ffc61e43c185f234a43e3421980522efa0dcc029063a0c940aa81b9064e0bac10c91450782264a0dcc029063a0bac19281550a76153c0dc8b508a9f00a41728ffa8a7700a419281551eb6034ca4889c88a6312d4a42452fa5662d9a28fc0cf01f23a5a27ccdc9289e087a22dc1750d06542c60380e304c62fdc394871d22f22074156845b2591123e0dd845b8a921e0a1acc359064510ee23186a70b2110d65679321132510bea8d89d287c715b4aad4323a8b215e419143d39ab61aca136ccb5192e10845ed42578da243ac00f82d304da095a086d383106a1f448ec91a302190f064c88a4913290e8615180db05390e5e34187e128261a8a193c30300520c7218cc6550b750b6e347847f2ab10aa64938f60851b2d545a685570baa402cb16900c84d7430417f91ef24a106be0d782fb13a906be17e81ae84831d148ec830c836b0bec0d9c2f91395023e17d85d5011d06c6341831a835f508c5a941ab8aa6273a0d2c0290649066604889ca825f16f483891d52bb5045e4b0858f0552258a082c4730aa5035e20b8479096a19849a091e514ba382437786ed13ce0e840219071093e4b4406b811680d30554190402980d2537c08281a500525784a598957025d00a60d2819900d200c436394df0da604140f1830b058209c4015866f051a0a54a67812f0966055485194a106424a5426f858d0be6110c13d8215017e02d401482e90f021d447748e830dc633720d2c1990c7601a40d295e105b506960cc806900620414160802b052a0694259815521465284190929509be1634221827b042a02fc0d141a580d204141608199051a19bc14a82970cb606aca5980310d8e537c190922314b20b3c6d28be5063e1cbc1088397004e02440d781a516da1d840ce81ad07c60b820d7cb4b0d060c9a0d6cdb9024e39a20d1c1b30362332c0da8e7c833301a4a6f810503320c0418c91cf096612d406781ad056a068c097935321aa03e41e941ad80d206648e784b509661bb418c830129be0414160812f035a0a2410782ca835b033c9a9842d0eca065c0368f6d179e09020d1c6ed00da06bc10882ca833301a419091cf096a05540a794df020a04bc0828069239e488c0d6937b035e12d407c86ed102a083c067819901d638940d18e2e835b01a419086ed239e20541079223096a358401894df063e05540a78bfb0d8e04141608da504d60a2c838812f019e0c7c0aa81ad072f10b406180b7072e16342a7940905d906b60d28765032e000c5e5864f035a0f021cbc07500de0e5a1d1c55313890b6e91280ce84a70a4cae941ab86324d4c216948c834b0e8c12981a505b506661298df90c9d04be067809112ce4844a52410b88ca15ea034c069025e054ca454069825e0414a8c8155019e481c034810b056a2da49298467294a2574217896e821754640678b69086901a609781552a32033c26181050216435c15a847d182a100c20480f90642066417580eb294a10ec0d589af00d227a221dc989130e26b44c741ab85ca4ecc71c8e2b0d4a06ac72a410b825e5464067846702aa481c20880eb0876116c25f843d0d0e201c3bc877d23461584881879f106a304c085834b06ca32ac03189af139e1024300847b2159116e97d89d688770ff421d443d85fe529221dd2fb21f6275221bc2e5002d06660cc87652a1213b434795f70d5510d607594a512d627ac4b643c19a5a34942108cc88747094c67581a319e5094e68781a51e39088e4f1934c835f06640cb84f9001e09ba0d6c1af036a3d02097d4b3025d051e1e08016825f04bc08281ad02be088c15a8146835b04bc08281ad16d245144b790c312d906b60d682b5025e094c1d18f5b1325094e86183a306bd06b6097810504a604bc0d6832b086a274c43988770db910d6698951a86570e8c4eb41ad865600ac048812f020a508c86181ac87fb201c17d877f27050e8e088877b247210ec7aa42238746272c4e3822313910e8e1f492c107462d421f4c1112c262d4a1e0cb5505ca2b0a129d42312d625bc41e883f0db906b620b89d508d6) (ReplayFast.packedGroup 6 0x3ee00481212a3203ea09ac009024244ec04f40fb801209044ed80fb2902227207dc00913b622741b0809f0242104c867813525724e641a182b912aa28ea04fc181047e0024090809f2a32002412e89db0cee192c778409f813e03ec0c0823f04ba29f45c28a3e8303002409094df013e08fc36983c5147e29f407d8181150103ee04f823f0012048412c82c901f60ba453e40fb84b209740048121047e027c16482d10d064aac146897b06060024090830505ca533407d92b501d2237416c881304c61dd414342d1947e32344b842c984ba0da451f82db1485096604f823f0012048436983c514fa28fc4bd92ab04820c0c25a82c8813f08fc0048121009e0244168825912e2027c25a86c7246a449a12cd20f05a108fe11f825914fa0b46027942312fd0966168825885671694004812105663afa181c0092791096611f8259001204844bd81110d0609c41e0877b2d99096613880090242013c04887ed0fbe1f843e8868306320974a11884710864b6c3e092c90c76038c18e898306060964350842918ba4b1419c897484b300240908091009e25f4b5e84770b5a096218ec04f2846210442286dc863300240908c6b01210c2e4bd92c1150108fe11f82db851a0f1432192db00120a3420f89db113a0f144098561185508fe11f82da85d332344bf42db8012276c168897f078a002409092c1240e2a2a168c00902420c0450a85a485530adc32c428d848208fe8a08155047d0906067823f80120482114c3cb03ce08047d34219896a54f20dac04f11d106ce00488f08363002445941af8012220a0d5c165288d06966f38f58821b1e5c0f38d48815302a40fc82071d5902a673782011cfd01ce1058fe4805735146a381f91a7d00a697b913e804302a40398031043200ac010802926f60bac38189c9277a1d148ec89451282069458b92af035628a2014c02b043202a4039803129662724054807300620864015811116a2008401483c0805704340d580210e0602a410c802b25820902015c021005250dc0548703043206ac9bd82eb0056272ca528927019e3d8463b96b6821b02a40108219005250dca5981af075206d408641af93962d4c0d993bd0d0611cc3a294a307d2468c0718a2b0556098c92a410d8d72294c41a88390fa2468c89693bd021a09020d5c02900e6008419281750afe06ac60b410d82ea123c96440a9a96600840398031005202a49bd82eb021a0244334911326ba1ab433f857d035e4e9c132896c835f26bc6a88a12835739445b741a580e600a42058228821b00a4039802101524dec1758091284650dc334911326ba1ab433f857d230a25bc13289b0815300840148073286e02a4018842f0aa611ac3f687dd1a0a0e5c8bc94d0815300a4a1b80a923ea086423681af297d02a601082190052508c4ea87ed051a449c3ee896f0f8218ec8bc80e329b206c2010d4b3064e02a410c8021131a2b0c039803125822b02010c0a9043201cc018810d034a02a4086821900e600c41938b55128a2504010802905fa08fc2cf963b03560c6459d423f81520864039803116aa0bf47b88b50821b02a40398031005250dc1b440a980e600c40148f5b015250dc08640a99eb6013c2368029286e508c05441ab805201cc192857f286e25dc61b861f0186101410d8ba91861019617f9220804308fc0398219006206ac56089f3064e2b0c35c880705f61df48d1912d106a4ef4032898d1552053c01041ab847e01cc10c8031035628a4b5694b312cd06ae11f8073043200c4154832716aa52cc40382fb139206ac3be42a9864e10dc11fc07300620c9c027823f1eb6264c4fc969f159d08fe02783272846153c4ca83fd12b90696a5989c8821b013c21a40a9a57a2652039c10d005208fc16880a90cc6069403983108153043411f80292d12033c18e82eb064a053c10c80a90552005c23382db139626349e58687238e489216dc029063a0bac260963b05d10b46014810d047e0c940a7821901520aa418f95e1019e0b441388c4b13e2422c2e285bd0eca3c8416d8413065612fc17489c512ce097c4d442e9821a00a411f831d05d61a5c36981e3061604449de95dd244a1d0c17485610f02304c40485150c9a18ac0a542d1821a08fc0148325029e0c74af080cf05d6086405494a5138a259c12a851e8553537c086423f821a52cca6f821901520aa411f82d118d60432168d4b3047e0864054802905a2354c4e242d181520434a6f8219005208fca5980cf06463294168824f062218ec8a443238d062d3c3e48a2b244a18ec22d42d18d061fc41d18966847f043410c80a929be52cc11f82a996962d4c9ff89c6847f02a4086821929be005ca5982a9047e2632154c0a9021a0864a6f868305522af43f88ac2855302a408694df043252cc0da8f7084a32c343a141a5805219bc08c84b518964d0423c85c5065a14da054c10d29660244af080a929be069423683790fba460446141a5a8462752054c1a50122043433784b5005202a43fb41a59eb60694a59846b1a0a213442486dc834b0434a5994df012212d47ad80290fda1f840d2920f099627441468250834b2b241fc8a4f08ee2a920ccc11f03ba298a086c029231204320afc3fd1449052e2b0912b2cca0ebc609414782222fe49de410d829606940aa810d227606640d28155021a44ec0a581471396))))) (q (q (q (ReplayFast.packedGroup 6 0xb0600591ba850f002c36841558016426208bc00b20e102e60058506803f002c00f4069a6361dfc0dd4019aa32033c075951902aa0a1c8b28069022e49ec2018bbf082a4a5423d879b0b1a110c25984c30042027c126827b239e0b0400c8295052e099c05c8b0e822f0a1c03482eb2a32055494a847b24f6100c8b28bbf082a1e6c06780eb294a2dfc08b4287aa322efc20a80cf02aa0a1c168832105d65294a59896c85a30a1ca8c80cf02aa0c8417594a5290e03aca598731135d0b26173801685732ec467e42b583ce3382159cfdf1f82082c6c041ef8042357c04f401d84e20072045c1ef00420024045425d8a46575a10bcc5718ce2f320fbc64f03ee07a46dd88791b5507de7d58e3508423e720f0d039068900d601a87fc8363170c04f415382a606c40b081671e3d06de0b281612a0251b404f4183842e1f3404f41538042027c0a7c16502c21fd208cc1190306263c0a78abd02a645045bf814f157a060c4c781530042027c56380f91ba60b9c703418382320444010809f029e2af4a8c87c3156a374c5508467066a0254407416f89da234a0a7c04f2846263a08cc0091529031e0058165287101b65588183007a060200cc197047201b2009c00b0cc6312c4f8851b056a04642af80908017004c00581e102de0cb400c80e3292e4cba049c7d12ad900663e0801382de002c00994df036e0cb44a6801910ce024c3378e09265e117c07191568127002c00994df036e008404f88c9003b0b8c00b401982de228c005401382de002c25a801300124b344294013801607840b793ed0021002e00480130a72027404985d1065e031c1988ed30ebe002c0f088fd1202214c99a82ff2651004e00581e1029e13fc27d84f30b8e004c2c2800911b623f490088f2802705bc0a7853b018d002e0058021013e13fc27985cd1dce004cb178944802705bc196935103ed002e0f0846b0016007400c801304ba013c9068ff284bb00847738021013e0b9c27f84f30b9a0b7a0f0c14f04ba078449e425d84ba54640b741e1829e013ca118870836f4fb40b7c009036e078447e8021013e05bc063800b09fe13cc2018155069e207c70692b50b9a3a120f0c16f03c2053c19d864311ea0a1e010809f02aa18fa0f0c1e102de053c1598c3f050d0ace27981b709fe171c281814f0ce60084454905e850f053c47a88e511b64bcc479421ba66a44d461541e183c2031c0b784010a06053c27981b70ce60cb427f904b20ae0ecc82f85cd004258fa0f0c0c702de100440f834f065a13ccab4940b01621854688416f836e053c063833103c2086c00488fd11ea2394321843311b60acc0b78286856706dc0f0800911fa053c47a88e50c86140c279867309fe171c8eb88f2851b1404416425d829e002447a421b8c320786010809f036e02444a282e7029e24f4323850309e619cc81541b7829e086c00481b7127a024447a41b78012086c0f0825d036e186442989010fda04443ee90c110b64944479809d0a7106de10d825d0042027c0488031036e24e40a780c709fe13ec27983ff0b923b9c2c28c210b6202546d8421b84ba28bc25981e12552002410d41e1851a008400c84ff0d8e0782146c04f2616186212ed4df001223941cf88f3029e23d423280c704ba0a3430c83f70012013c5e48852851b12ccabb425d91e6053c47a832d09f613cc2c289d911b507860f0825b8602486210dc0c708020d3c04e92d911ca236c429931f01d609420a7c25b004200640a784ff09e61724773821a84b7097412d8619029e002447983f7009e214c196934108c22392143c90111fa013c122885284bb096c063825d069e02740568009051a186212ec25d04b618640a780c707ca0ffc143809d015a0024146c0ed10a50a1e30c84f309fe171c00488f311b623f42d68471009e3ab46e88853045e49fa12ec25b0c32013c0ab425b829e11f4517868d074d053e063839f0a7210143af809d029e305463c96930012240442988fd11ca12fc088931f0d7209660a58742829f00241cf814f04ba24020a7c009065e031c1cf875f080a0cc412c886711da0bfc018814f128a1ae4088882e84b30964004839f0ebe096c12ec0210062307c01084ff09e63b9c2e6818084b712e4429425980120e7c3af891911b6241c42b890f00620914486423fac4e027a114c36d1a4108761038f1c843707840c0410d821a0bca0fbc4ff0032078407d418183ee086c04f416984520f2c7c181f51fc9053e343894c826b08449814121ad0a3b0c74a860d1d4503ee10e8169013d03be9ae8e470ac6195a04fc009024203bc8c480fb047e027c0c0814f114a04d407782590616097212cc32d1b9e157a0c0c00913b603bc07d823f026a2a04004812120ba0962077c23f026a027c0048121056a0604af080ee847f0024090809f0122578412e913b047d053e04f8009024244ec0a742418cc6096a0a7c14f050e03be07d8009024202441208a3f01de5b2400489da850f00240a789db029e0024090809101f62a04159825981f60024090897b25821a1c17e93bf04ba1d2c018883b261e29ea0a7c0fb013e4d040a782591502097404f800902420ff4af2842884b3027c9a0825d047f013c12c414f813e4d040048121047e053c12e8259a846430c4c1423f801204840a7809f2682097407d830a8303097407d8369147d) (ReplayFast.packedGroup 6 0xe749f585a90335157e21c95630ff5157621b945e8ab72e9c0ff8c68899f184c8de84ce8aa7013c57545518012013c57c44bb8ad254920f1cec7296a3ac20afcdc704b504be4bb82ba822f1a2c34782e9022e1bca094c12f02520084048804f02be0b9c0f1886910d627444e795e10dba27320f1c12f02524c8409781290042057c171811905ce024425d8b5b06f212d4af0866f0bea1f743f08b590fa247645278bf708ee038c0938b1d0f324e3c2d58a3100022e5a0afc12f0252508c097812906f2013c4e8868702be0bec316415f825e0254010412f8012057c097899f26420072097c04f0039027e097809e830b078c0c2406d83c601b20ccc199013d086610c809e89f313e404f424f849e027a005c00b013d06ae0d5809e8483078c120402983c600a212bc257013d0086010809e82b7056c04f450b83c6142a289c513013d0d9e1b3809e8a9f078c63a427583c609d229dc1e316d500360f1800c8a73078c31e44d183c6134229bc1e3236d0c46188809e8a63510c04f452f8b42027a07ac0f5013d147e0f1876e8a2b078c427451194ea027a286c78d013d141e2b9809e8a07190404f450183c643da27fc1e31c1913ee0f192a68287078c0a144f383c63b2a11cc1e3047113b60f1873e89d3078c5c144c583c61d3a25cc1e325d112b62f6809e868b0d1404f448f83c647aa235c1e321f1116e0f1968688ab46a404f443783c65832219c1e328cd10beab0809e8853078ca70430b8616027a211c1e321d91056a41809e8827078c5bb43c183c62e42016c02d013d0ef60f192b48603078c4ad42f783c6320a142c1e32215045e08b809e850316f404f42138426027a0bbc177013d062e0f1818a841b083404f42118422027a107c20f013d077e0ef809e82eb05d404f418783c6061a13ec1e30b95096e0f185cc8137078c04d421f843e027a126c5c5013d05e60bc809e848f170404f4215842a027a04bc097013d026604c809e83bb077404f41adacae1362097c6c30dce104a072c4b108ea4794330934114ba03948c986ed00861b14968812f104106461e0809e81cb373c3358c4081af0a14140809e80cb0024576401d80ca002409480fd1602039408c801701d20074172809f15fe12cc63c928301ae23341f2840315ae2bb42d4928f15c5039607293af15fd0396960899f1b9a2b8c0a886b907fa295c8b6878915ae20cc3d4840900ee158457682f725c50196032812901fa06440048b01096605444cf848d0d021b1c0d688ef04e203920d6c48d08e6046499d80e92b82489c01d82eb0c7611d41de4191825203f424681710966428c004899f16022b5c6e6868115c6064417d87b90dfd019609480fd06b61234032815f80122c02032c68100ca521c0b8815f0c8606b46e6800915ae108c57141ad9dfa26aa0afd14100750196239868102a2019401d84b126024a0c2018009133e2b5c6b38ae280cb00240758065133d04a600c80fd8f0e008404f8129169a0b9c07e827d138903f63c38129169a06b45a780fd02bd06b6370878682531e1c010809f012a06b44e2811108522d3c9df8743225604a4071812d05c624ccb3280e5166e47945a541ad835a0c043c341ad88522d3c3c38021013e10540d6824704722854512824d032e1b92123c1ad0f0e008404f8095048e096c6ca8d7b1aae08044448da2848f10a417d8b4e835b10a45a789c505fe06b407187870042027c04a89c5022210a48bb8b4e835b10543c38021013e025412382711a7206b4a7f80eb166d06b6010809f000206b46ab4247938a10543c38021013e0254217814701c603ac59b866f265e091cac8442fa88210a6a6f8786882b1e1c010809f02320b8c3a980168827171409743f9988a0fe40f381e518390fe662681ed18310fa61008db085970b2c0ff81e719710b2e65d81f319e906b6165802107d214ac0c38005171a2dac764866f0cc642dc64194df0ee6104c25688cd03020fe425985a3004e00c4a8a83f1012206b490f8a24882700841f4852b030e00145c6809f0ede138a1f4c021218e1bb4293818700824cbc0028953013e033c3b781f687970fa41e58fde87d3079c1008fa281ef03dc1f481ff040236a46da84211a750fe63638021176d0b2e010927105962ac437642cb80421bf40109271000a1bb43b78289004249c416543e98aba082c61d425b8d8e096a1e5c1f51efd03de7e380f70406395c80c8421204906160c2806c878b407c79981fd1f7d0ca60548ec31cea07f475142fd8b4602e207ec021013e0074000918881cb04442398681097e0bf407e933d27ce4fa4a5184870d7e1af440880e50f461a6c34f850d0651002e00585308783002c29741ab801606aa097c00b025d095e00582568447002c111408980160222154c00b05510d9e005836680b7002c02d43b38016164a1d7c00b0fa50ea600589be874f002c2d9401b8016006a07ac00b01e90e8e0058510873f002c9784397801647521afc00b08a90d660058684869f002c62e4345801616ea1a1c00b25590cc600586ba865f002c2a8432d801613a2053c00b014d0cae005866c864f002c9864323801649ba190c00b0abd0c7e0058e86863b002ca72431980161312185c00b22090c160058c5e8607002c87542f380164f0a174c00b25650b7e005919c85b7002c91942d9801644c2168c00b13c5)) (q (ReplayFast.packedGroup 6 0x110c2098dc30b0206fc1c88889016a31140f38c63185e090c5d940cf89a2151a017c0f709ca00bc14a80cf110a2e620c5c61b1111033e25284a701ee2d7c017c02f019e221407b8e11051231ca017c0cf110a0d840c88217179a315c54f802f0f3a1c9c0c585bd12a607a40d08077016a2dc42ff8bb28317008462684a5082e125410986f318c21b6c0c54191819e06440f480c117e507a60b0841d089a110c1c8838f082607a20c8c0cf110a31140b081e703221074226844303d20e4406084508323033c0b084a5092a084c10686f3032235e46228225178107a6037830a8323008420b844d08860e440608009180a1b6c578418b80122bc2067c0f7019e004c25384a5048206440f4818b041e0b5c14484e5173107a624a84a50ddd033e2528417092a1bcc06780210012090411c81e915e20646272819084732f4c5d041e983d20ee464a86db18f907a65cd86db1749033e25284950de6105c12081e9019e062a0f4c6df190a082c0c8cb8108422e7a0c5c4170012025457882e7173503de20b844f088608e45ff8191006e07a42198429031603da0f4c1911e52106c20b844f088607a42958e0e83d3064401b81e900ee53d2120cbd91d762e920f4c4a5092a1bcc11c81810042110c0c88f29006e058420e844f0d5607a4038858e83d3105c0f482c518e50646120802103210906221844d072a14845ff82390836105c24781550b02160c6228679111203da0c8c443089a0e5429081610836105c24a82412bee19e42b58190848308e42218241094a105c2278495001209bc379826d0d5e4572120c24104df083c25384a50836107413782d68483110c2268395047209040c0426d992a2e941dc8ca88483106c29081c9035615ac15e42399b0600f4226844304720e54b0885210b06105c20d8679082e09b419d4239889a110c79481ef817e0e3a0f6c6f12bed07a6004915c83c732b4644820118d106965c98b8f04562df20aac1551736079c5c9415583e607a462640db83fe3ee2018c03103f5009e31a81e903fe3e2a009c0210026009c27140918c6a079c6b640579ade07b46cc4031972607e45c540278b3a009c010875b0062096a013c0130a4e07ba00ec1e30742036c61680008027008400980bd0a9e015c192401380420ad42d88885007a254c27f8bbf002600c42878597004e0c940608625037e00740f381a51fcd00767a58de104863ea2009c021056a16c44a984850a4e09f42628389004213cc1748013177e00f404d807d010213fc4428239064a4554060853707be007444b89df08920b3200ec2e922aa033c0108539012204a417087a505220552009c021177e00f404d808109fe22142798321002627c433182410f2a009c29c80cf0a6e00742c180c107be0b8417690530546108481f45b197621fd4010405780ae1fd215ac02100ae329a06fc0df03f20ad2139c2a104e6000215ac2b519c50a8e71e81e71c65078e1518737000104860f1812088a32ff45e38421181d0186228844d083a01820c3c5270082061a21ac59d0a4e096a164c51b0c4909662598445268507b60f38d8081ef03dc19d41e3821a078c0ff81f903ce39b42428d4283c73a4c0f981ed1a8a121473741db8bce1fd209bc51f000a57a2039cfc900e6361a000c0010012078c4c28137081a4c0497d8a90826f002400081e3130a076c54d8a93026e483c54b413780121ec4b378a8f05d604da0f1c0010012076c54d804f10da2a4a0edc0010012076c54981e3153209644c2936b1b9a5b1c5488a8f152e17740854259801200040f18a990d72076c549840d097e0bfc088824520f22a4434084b126462a5a122c11104b24ef20f1c0090002076c549840d11be431404a898526020bfc2d88a9083b700240008153009e26141228a9903b62a445258d31152d076e0048001009e51ec4c2400183c600640188021086a0614000943703b60b222f3c169090a138a21ac021196600840c1821f018201fc18042c985922b020edc021009e0de40ed843483c70c940008021030a00ac1948bb103c5172e37785cb0dd9146624187a71d35124e0d88a6c80b7034425485e7080a3b4c28c849300b518062059170826f028c21c81368bdb43043ee963489f7141418c418b89f6062a2edd60b04290bf60b282fc8bb3059c31980b887671b0430e93870d1a4a421d7c4f107650d9e126836680b7016c1d745cdaafa4dfc9cc821e842b138c10a40f381e604da2e5c6c30685087e628821e8b93126464745c789622f8c284950721a2314427c45c5861222ea2e1cadd15b62b649108ad28b83002456845bb8b76162225dc4bb0bed037e06f8ce28b7b31142de81e703ea31822decc4d03d63202134c269057d0b8e00482e705c62a622d9c0090b650da60048ad884e309c41b445bb80120da454d406180c2007a2d9c369130916c607581468b57125cae5431985be1b3a181c3030631169620083e085e305dc10f42079fb6081c78b402b8b4a00ac0ff82f08b4b00ac75182051cdd168663c86230c4a167428d825a87c30f841ef84472835167e0278af68b27353477682031d610bf629a82fc89f7071c27d459188d6032221cd0c10fba1d1c3a494e308724bf22c7c1dd003d161e38f82ba8b0b0b44af541c1838254222bdd2df23b650522b9c0091405158ea4e80fc831700dc67b818a8337) (q (ReplayFast.packedGroup 6 0x2be457882cd15cd0486009868d2bd6177c2f1934d1e4600640a9861d082a0e8c0ab834302420b1c275442181ea031c1cb43f9a0c6178c2ef82de878b004c5b942e380260b8a1dcc18d0a610ed62ad8c8885a3131c37c87050b360b4214dcb23060e0a6ca2f431182224c7c3a1912b0ac259941da81270eb9097e009837715d6312c33185a901d6097c28c8573012a0adc1278310872b004c183815681f73ffc80283b919c9008684d80fa80270f14010888500260e52010c021043b32cc0fec3f9043a07f479d421d843a3d0a1fccfc9043a3f921f6c3c100e508161028d8687c7044415343c580260f120e0c6cd038107f60fe902687a3090c68643c580e600821cac16900410876100821c871f167c2aa8361809e2b521acc009009e2b82120c47f0ad643ca0b3c16704810d1e004804f15250d06187832d86420dbc67f81e71a1d0c96187832106da3f840f38fa486433f5c0f38f9c861f3f740f38fa0860b14742ec4301817e4edc10f42c984fa096c20682c885ef136406084dc85e3087c0c0840d0c46189c1de841301910b7617b82dd1abd0bb6b4980f885c3106c1fc81650b3a02e216ec2f7194d00a625a9393088a145c0148b9c84d306c401e8013090a145c4a981610b7e00bc2c08e7100ee102c7e680a108b60d5c174401d84d2007216cc2e70aa105f6616817c85af101418041ed896e07b2166c3ed0af50b06193931883cb3a7c74181e51d6106260e38188857b013c07e42998c3e0a6409442b58c0e3ac214cc29920b641642fe8fe08547073403c42a18c4e188c28182fc8537168c1114299ac323f942fd86051fcd0a5e018827485270d4c2c48009216a2bc2063c0c703010a4623e83e285131b3c05c4073840a01ca13cc74109462932114c2291a4e40b41b89032845308a468f8373205d08a61b7822884df071c29d426d83fe3302121c201041632ea02bc057068e2252120c2a102a508ee5c38be703fe2fca11cc1ff17d508ae01b8428844b33941da88292001063e0c7812e842f0fdc2ca420d80122bba103c09905e104660008118840b0814101c20303fe409a102cdb70402367a0fdc019070a07ec578869715322d9461a949106a507ee9558a9883f30a6c7218118810f021c85940a58b4606ac1cb80a4813f1bb404f86ee83df05840b2818283db55c425741e9878a081c10081f91e7d078e1a593b083834204383859705a1024630586fe804f009c04841bf8c4e1c5431141bd88fe1aaca6282de834b1acc14b86aa82fb0a74000412f809e280a074c40d0c4d01c614a8070819f3c3c86f8f4c806300c40fd81ff040a306200cc0cf003204ba067c47d01d206f454380cf098e12c49808669250605f420186cd0496171c0c0938709f2168c344412f9e4604ba0bec47d213e030426c412f825e05f423e840309b212649c385eb019e17a416f84972aa2435c07481bd150e1a340cf81bf0d4a0aec75c834103822a140d285c88383087c05e81d2837f04bc0be847d0806136424c93870bd6033c2f482df092a435c07481bd150e1a3479395d70b9206fc10f80bd01661ce48438b1e837f06f40be847d080603a4543937f034b2214688417d8d9a002423e80e9037a2a1c067863b270e0c3c0b7867b02fa267c4cc8261041213bc1ce83eb01d6119ca1984091cca023414c821e82fb59bc17581a501d205f20d2c0092cde0bac0d241bd819e18ec09780e9060a039496a8c7922de0bac2018009030e00249128261034b52946668ade83231d241e840cf8d1a033caf54187933e05f6a528064819f04bc544873308fa03a4aff8a8702fa061c0c181810476033c94182890b91061e5448535025e1ccc23e80e92bfe2a1c0be868d030e08ec290831d06b20cb20c3c47d01d257fc543821f030e4e843b5911c830f2a24097847d01d257fc543821f030e15dc04680190e6605f4b5c82eb058e0c1c15d82a101c600240c88147133d06460a3823104c2097c4af41878a6a1a3419682c106b105f634681c90ada15e4366966f03060d641d441558b46165c0c1412f81d211f40b0816502a604bc33195fe825f2a1c0c140f7801223e2074d13b0ff2391c2ef847d02a60ecc00080f72b321a34263840d2bbe4a94b49849501f204bc2e4815512ee15fc51c92f504b62ec4107817d04f203240e080e91c7208ac715417d816e4a2a0aacf2300020aec9c68e430e9a2eeca7c412f8ff211f4a37840d1c8e177c2f181530766176412e812f1e4d03de346847d0d9a391c2f185df01ee59bc175913b1e46002423e815300020ecc172835302225a4c2128af081ef13ec952849b176a0b7c16c8a88819f54ac16e8a88818f168c30f4071894a125429581ec805f399c0174061a91e055a017c0f7005e0a4c147806100e231bc2488c45041a0ee45cc407181ee00bc14784a7094a0b5c07b8061005e0a4c1078c7080c301840178071030e06fc5cd8ba104022e4a038c44f088603dc0178191089a0e3c1ca806102aa3114020841d02fa01c40de80c7034a06fc0678ed4837f06fc6488c4c837f07fc1058c60832301840aa8c45089a110c20983910316078a030c02f008205842268443032216f403f81e9016a02fc0308395037e0f020c8c02f030e05840c88c4d03de370c0df8c3283df113422181ef07290646017844d088606446bf8394832300bc0c38161089a) (ReplayFast.packedGroup 6 0x10242068109017612345828bb9272a069e3a48837195504ce009822f03c2028c07983e50266175c246840d0816069c08484690e420762099c22f03c2028c08880f307ca04cc0d38409044504ce08883cf026503ce009822f03c206a45828bb901e6167c0c889a081e7004c11781a9177203cc0f084b3041a26840a890c51d0212342f9854b02110836009822f03522ee458281e103230444051873b1c160a9c2458747087e06420d4c01301e608bc0f086c1046212cc9a184df250611240a88109025e26841a6848d02220fbc9e04195819251d410a40f380260e1411880f3134205442e7820d290e06a2079c013070a08c411781e101460be4666819501e61234106968f021108c6009822f03c2069c2cf890b134106a6009822f03c204240d4848d025e5b14582422f802609242018231045e09144d081110982408491c87430ac2052c5b086b70dae18ec8c98b028493004c11781a70462091423089a08463004c12289a104920424118848d04f6069c09dc2f9027509ee009824902120ffc980820c84a3004c03b842d00920b0c70f4249802608340098471045e09144d082491792069a117c013045e042413d82512b320fd42464251802609144d08b0505fe09ec117810907ca004c980820d01d609449de427b845e04240d384690026091490689a0845f004c12289a10462123411783f7034d097612e80b72af508be009847b07ca09144d09301041a08bcabb8497149a55ec04e8063055e119c188422f80260f94980820d08f609144d08231091a0d540888075259e0e442a4833301d6119c609880f0f7e1f141db90c10ffe4c7c9de822f2849097623d835500ea0e44022803f067a125c25993a526c2087a125c0351ff109160098dcd0b3d08c611881a70026566458292a925820e12118c23116220274076423180264c845824223a76a04220f0c01300122b920d3c013071905c619585ca827704442f692ba825f5a4c00c810911320cea095c01302e104962588475021217e4ab6881b22062fdc0718be30a12434406b412383764b2472f910e8243013c18a411380260d6205dcf231626019c1838bfb0cea157414d80b30176091c28181bf043d04260048013024204bc56d81a7132e05446e6812302122b4c20b84b126d62b5c09d812b15b904260098121034e265c6e68123073a05440978adb0822107c07581e115ba1ae417d85c32bbe2b5c2d683eb0212044c3d58823077e0494aa141e1802603ac090812f15b600644f58368834f004c0978adb034e2b5c0f0819515a50786b498120834f004c0978adb0242069c56984b108ea135c56e801906d206be17c88ad2779069e009812f032a2b6a0bdc0eb09824ef440b817b048906560758467098248e417c8743102e09142b086d7084d05ee3a186d723e504be0098121025e2b4c8a0930102a21034201823115ae3334091412f8026048436391930c762d843df90c1025e2b6400c916f03c24ef4118412fa7ba048600981210462508c097413f88ea12c4b49813f0495022620281b10112188a097c01300122b52091c0130b810126004801302460124097895f022215cc0d787c705f2462c8608a010fba49e43f68469140e27f41d396350f11048e009812314160124097895f022215cc0d78bd525822f7c8c58a091402292c1fb87888247004c024812f12be15cc5058d31140d01260098009024612cc0bd895f0222012450292a9081a4a944fe930108be28040758335101e025446f40498026002409184b3035e17e40248a0718f203949418403140227f44d689fe8093004c024800902f650b44af417b8026002409184b3009245bc8628dcd1d02281c3c489ff13fa1a040bd4123802600245048049034e065411190d7002600245008a090246281a111c013001206545008a0900921ae437b84bf02a2257c5ea8244832b004c0048a09034e12c40ca85ce834f004c02480090812100c20689fd13fe35943c44195802601240048a090d7205444af811126464b1c5034049802609740048a0b034e1e2400c8a07032a163416680490446092e23a84b105ee035a111c013034e0024505825d0f12006450381950b1a0b3402484750962105c26181af0d820bd48aa8e8f26860bdc12584030502085413d8222859b004c4fe83f50032281c50092f3066a2824aff95170c7640f41ba840313fd097600980091416069c4fe959913fe0f9c2069301140203ac0cd41a7802600240d38a09044312cc94141a7834e004c0048a0b096211ec00c8a07149e1d1491c8e8112bd069e00980091416006450390fb140101b630d806c83133efc681836f1f79061600985508243004c1b040df834e3c241b980df046d0346794818907a501b680d8d1d06de408200dc15301a20ecc3468019098e00043d88e472cde178c2ef806d271a1abc2bf8615060a3a7400d80f91c86061428884b704f501b6b378e4701a21a340a981210d560c8c2bf8615058e060c03685108243004c00c81211e463cba0bcc01305750486009800102a603441d9801b0d4a59bc72387b100320b8c09082bb01f20e5470181791d420f241ca84c7096e09ec1104121858e2a1412e818281a3002423f847908be1a3400c80011e461b340688121002610941668ad3287e2b6a166c3430599109600987168687004c366943f15be21d44cd42cd8026)))) (q (q (ReplayFast.packedGroup 6 0x74abc803700120054002959908020384223845f08fa13a4079833b11be087c046804b0a92373416b8285054e0a6c0888a7285af0afc075833524950a16321868100b9038616b840109b2126424d80050802189c01b801d002a087c14285e106ba11642f281652b32373418580e1019e3692070c00105da038417183050e6d0b5e00a80050802087c26c84e1092e4e2a0dfd579002a0014200835508f655a4856803f043d05de19d80f30d06017619a87e4808f0c7c02e8695214100de00a80050305005601b8177008e12c42598005080237340df89770302032404182d7002906fe02384970802530c6e68037062a05dc9988499092a058400284c30302189c31181bf0192148417e85e107b211f419783af08ba53e4081c0070205072e181843d054d00de02384970802072c1ee835d006d072e0298037806e0c54002840100f2072c3134315808e12c49bf8497080211ec9af9569016e13820bbc885008e373424d84992b3205da10dcdcd0b9e3c4c0958109057e0a9c10d826085b344d499a401380260b62188c013071d0c2600983468053004c01442178026085a0fdc01303f5063e009818e830f004c0c340618026018207bc01301ed0c0e009858885c7004c2c342d580261712167c0130b650b3600985ba8597004c2a942c580261652032c01300c906ce00981b28587004c2b1415b8026056a15fc0130c2d0aee009835a855f004c1bd401180260042153c01306a50a6e0098cee844f004c113404d80260132149c0130919045600981148413004c104428d80260c5a145c013067d05ae009816a829b004c0a642878026145a140c013140509ee009885084cf004c47441578026055a12ec013057d095e0098a8e8493004c571424780262ba2122c013133108fe0098ae08463004c579420780262baa0fbc01315f107860098af083a7004c16241a380262a4a0b3c01311fd054e009899c8283004c4cf411d8026261206fc0130585033e00983088157004c54d408580262bea023c047009700142008626802b05d400a4047808e012c25584a910fa148420093232b32373445f858b0396032444281768097100488383dc808f21f4290840126460584002801d0bc21c5404284df015602cc0c083bd040e0c0a00ec401000a188a00ac01301e60004acc82932b1e0cea002c013000a100400a861500960f840a08d00800b00140a9811d003a033c00a86150802125c1ed835d266212cc24d8495066e4c04abe83e10a36514c40a825b176208c40234005823a007406780150c2a100424b83db06ba4cc4259849b09320cdc980957d07c2146c06f857f02ce068c0e482d517620014023c083008e095a0d1c01501be15fc08e801d0966126c24c84012602146c62a84ad086a0b5206fc01d002a1854200849726620cdc28d858b003a125c5fd8815002a185420083db08ae4cc428d859d05be037a08ec015080218541f0804b016606dc00e849707b6115c998849b09324c0428d80f905aa167406f85d92445037e00286cf0355033e00a86150802012c05b83e0803b100400a861500960f8405b8013002a185420084d9088e0f6c25584a9266e110c9918337260255f41f0851b17f60b541698bb1045e08c4858801d01be029c02382ed051643240e780cf0091037e20080150c2a0cdc980957d07c2029c02382ed051643240e784190091012e27084df088e34aa00ac013002a56646e68308802b100431285e50b2e00548b193012afa012c08e84d9088e2fec1a280b909d2149c06f411d8966126c24c804b080218942f28bb5102a0d1421a8cb28097005420086250b2e13c420d804b102a2ec411881a30191012e20084d9088e4c8c26f841b0a0a13c400a9163260255f431285e509860cec143804b095604741ee80a70166074c10a82cf216e01046a781f71096093c0f041d3883613c42cb82310347212c068404b87ae012c16a417780265502068c26703a60122063c2cb06e2009a035c1a30091014605880bd00d5005606380d0800b16741b5846b000a005402840d181a2149c659824681a310042d4817702c200dc31285970bca02e411f84010c4a17942e88dcd01a108fe0b081b102861b0c259832b0ddd03460b080b908024c04031959903724c8c23e8499075e0342118c20f045e096a0bbc01308024c04a0581091b9a37e403185a92b3205dc05b85a5117e06dc10a85d10b2e02e420d822f04b606e407a847d0d560b7c0008293046211c4b4c4231ad4e0982117c4c3036212cc13a41b980260cec07981b90c2e08bc1a941b981b60bfc0dc422f8d02190c0d4c6b918864d1a06dc01301b505de20080d881b7308c2c440d983520422063c401016202f427085ab09bd01c606c87bc805b364c06d8ffa804b06c4376823f043e00943c581c712ee030c75f4025802606c40c0821f0dda08fc0a980890cbe006c016822f0afe124c0bb8421018e0e8c25d853f004a01c422e92dd119a07749118327061108be0d88181047e054c376865f0ca6012411782310aca06aa118c0c70c3e0fc42a083a2845f004c11f82ba8243004c09041b5802606d2111c2550bae0a342af882c841b004c0278afa83c30fc402440df81be07661c9810882cf13d40b085050ce6059a0d4cee91dc60db476c40f3801203ca099c25d210d03ce009822f03c203cc09989a10b3e) (q (ReplayFast.packedGroup 6 0x87c05e813f029a0714007807700e1003e09f814d0306087c03f80bd03de0714007833100e34d4c024400f83de060c10f807f03fa026405e80b1029a0b0409f8155029602fc143800f083a01e415182a10742196c31786310cba4df424084b7192601c422e83d52a9d053610f80bf0c45052e09f821f017e060c0f786230aca15c40aa82fd072e0c6209fc21f017e189a099c01d0256085a096c44d005e103a08fc37306da348c0fa8cf8821f08a40ec4103a55e0422076c2e7054d037e7e883711fb101b6064846b09c500a6076811f00da00fc2158525179e11dc279809b026a01f4040802901be043c2298357070203ec9c98102805309f426282e90051043e076811f00da10ac5e7847701be18a405083c11965037e076811f00da102c215406d80da037c01140f987ee0fac074c009047d037e036811f04fa01b408f84c501d231e408f806d021e037c941954881d303a4036801d023e03b4060840904fa4594262810901e655242aa8bb11e1103a6261806d023e03b40b0803d0a4e03a4060840904fa4594262875b0136042408782e9045a03e483340e981da047c4a9806d003a037c096856f0a6a04240748188825b037c036811f025a11ec23e9548825b047c036934304f901b608f80ed00da0424205812d043904c68138fbf03d207ac4428f8c825b037c73883c0823f03b408ac21d110a05a2076c0ed00e5043e2598022820713f412d40fb89321664174815e81db03b427140f996ea31f41b88c7e81db03b44448d5e81db03b407a840b02120874868806c81eb03241de862481db146c2ce846b0192186c3ad40e9a042180c81440e1852a094a036c06d0625037e1c982370211036e941840908f6001409940cb86e20422057c21516f20a5a051c0df02ea0972041c21f29e20852032c0090489014e05d830700a5017e2be90630d1a11fcb5483f90cce06f427b83a880a72fec00e840b28be0d3c21b8506806f09740ea401d806e007407e82bd00a6017c907829280bf04a436089dd25aa017c032405180a6061c7b8866f02310076094803709664a0c08495ff0c760064149801d10221ca43df8ecd17ee443c231804901c6018c03295c308ea4c04218825d21a2070a00ec129006e12cc00e805305f20064149868305ea57fc29186c1036643048bc92bb1ad60aac087805104c60b4420185e90bd6298c1c493010656083c12e80f903f100de01b805300ce04a2035d6130091017e094801901fa04440eb4037857604a4088803702322e140798019053e03f201bc08300ca01ac01b805f0526032c008405f8222130409882bb0252006433480af01fa055c813837917e23b1436a805e806f01ac041806502220aec09482eb277a1d0c860912b0fba04b4b18808d014603cc00c803708da03f2051d6130fda012407e8175096211d406b406b81060194035829301460bac9de874521821f743f6870101f9028e09480a32101032e2588475035d028e09481b305760b9408c808300ca0a94065867105e601440518d6b0872016407e40cb810601940358293019611cc088813105f241ec76780e3236a055a065c4730c7600448da80e3237d01ae094808300ca0aec1728119054a1b3408884c1026206cc00c866908f203f40ab8379228a03b43ee87df0fc20bac04e91d916f602bc03586d70db6300c299878500a20e6c526803102124abc024406b85ca04640d98129181a3bac36c959d0a660eac1d683b100a23b8476b8d4b00620bcc24e83010a5a01aa057c4790cd21a343658dc70a4a146c91184892199020e08884c1057604a423390fb01e6006401b80fd0fbe3e041e686d70295017e3ee87df0f0a44acac6405989624a0c09f405380120502028c009049100de93c80fc80631a342f485eb05be0aa200ece8101750056002840d002a111c02c84e1017a00dc018801d1e4a0e0c0744037881a001400c8cc70c4a180426a401d881a005422384e1017a0164226845708b2001426180311e4a185403b804900be139c06f83c6802b103400e80151762188a00ac01d006e0052025c009048d005620686230f361674164840d09c2112ca43810921ae173c002820f0196189402980830a9202bc8378015058e05f431d8176806f007420681650986054401b932308fa18042d084950c46189407a857f01c20d440818650806f0074018c151081a018c0b293010c4618942d4859d0a92146c141803103621614079800500120cec0dc80370c860f1201bc00501e60cec0dc846501b620ac1e24031881a188c2ce82c9006208ba00ec40d000a169c00e804b006e0bc428f811f0d9a096421a8d5e806f012c00c8037003a04bc206930108f601dc03a850701be0d246aa8615044a03ea025c0050b4617dc29e803702a2174420685a714ce16a4025836b11be033c02840e1898606b2028c151081a018c2618051092a134c911845d06a226d2028d301264606e2025c1dd023e142c3638258806f103486b85cf0f3600742d18063000a521c27081090896032c0298083077a02bc8fd906f0bee1d641638a67041e09cc071872d067500762d1840d000a2ec405e948714ce04bc2fb4015839a037a002c4012b32001400a801d0012087c0588051017a17448278a5b01e600dc1ee8497043500de07985cf1b9a0d54084811502560afc130814d05b2118a00ec1bf0212) (ReplayFast.packedGroup 6 0x14940508e6308a60d5c2798477005a03ec2804027803e009405e80290182009c0f3839302120164015803300ae0dbc5d88f9e80af2ec47cd4033817a00a40f382b8805702f401481e701820e4c084802b06da0dcc5d88cf8805702f40608bb119f5009e1c98109004e00ac06f8d0880570db41b98d06804f0e4c0158108804b009401680af00b1009602c8527004a02cc012805909c6009c2058888804f01b402c4025821200cc0398029004e103407a90d1004a015a013c07300b22224013805680e700cc2618059003e00b406184d90886023a019c059003e055c26480a8804f00a408490d11112031a012c02506da009a015cfd91a160dbc7e9401f803e043400f802b110a0ca200fc02b003e02fc01981350fea149c4a980770826052ca0080d8803f00ac279807f003d00f601e821c803f007c015809b007a079200fc7f50056007c26280cd00fa01ec040802d12a61214293828726de1344174859b088a0bdc096401f819a00ac039842b003e0422039c02d00562ec436381e5005e01ca015c593005600b404493c7047609d2059c0770a7502a601683b5011f09d42714089850e08ac0148239171101fe03f851e80e700f424282870a0100960148073004a07cc67d4073a03a36b40f98f9e80b300b4466405587d60b0a016c02d096a08749bf805500e602a4047810901660db402c808904063ef2059c2b304060fa46cc408f80aa087425a937f005a01cc0478497096602a42c980b707ca293407c8627003902a60168055043a12d49bf8073011e221405e810c811f0f9401483930212023c442811f079501ce01684b5043a4dfc02a841300e6042408a808f805202241b783d1048609b2044c0590406082c7ea4073843a104c01684b526fe01541f284b3092e01cc73892e3003a03cc07c93a5149a46b41de80b3026501ce10e83ed005b087402a80730112023c0e3802c811f138c1f2859081130874039807989ce138a039c21d0a4e12d49bf80550966125c01e888512a613fc039826902120f9403c8413038e0c947fd4079865a00a2039c3e5003a0e241ef80f880e30fd4084405580aa01c4046807280e30154046807900e2357c293826f005901e602a808d096a4dfc6af407180aa02346af8055005207fc038808d1fae01e40c584e280f3015401481ff00e202342718d0f1fc222241b8840b021101c602a902103fe3f7202ac00900aa01c403c84b3096a126c06080bf016a051404486e917622f3c29b802906421fd40ed812112a6467ca64833b09da403a044c089110a0432044c0a9005101c602a800900e201e406080bf022a0224442821c811300a425a939906421fd40ed816b12a604ac2a680f280f340841878bb1026207a444294b880e3015403c8071017e153c187902080f312d4add40718052015400484b3096a087401e88850136050c0b4830f262616a437489530182467c079812b02a60984614824480ab015410240599afa36a41008d9680ab12d46d784e31abe062c9bf88890a4e36cc6d5840b0212364c1b8826f198500966d38cbf1b5a0e4c065401f8c3601c200dc00900b20224012801f05760abc2f983eb0606174c00d84091dbe06440a882a6803f006c19b801b07f6022403c847d004a03dc69e808f221a420c24b84a3095212ac1d2835f0bde1d042b590f300aa48548e18363003e033c06e82d2811f0094044801b07f6023c90a9163016e173a047c09d0112006c15d8079004a0c0c2c1808f009102ce0598180803703441578dcd054e036c9de874b1076022415d80250035036e06882af1b9a0a9c01282ff060503460848089057600941818095834e4b92044c005055e0224004810907ce1034980809520420784093819a8113002403c8025080e4c040f096c7039501e60048025060603cc340807903ee02240948005055e03441f182a681a3009418182fb004a0c0c004807903ee0224094936b03c2001415780f30d0203acb488109078a1bfc41988350ac2468c60983331ce2201c0244095a6020a6c11e4089804a17e4004807903ee03cc18185d5285a0a9c0a88dcd24e901e6012830301e61a0402782a70fda04443ee807905fe09ac7e74079a302430400480250606013c153811105d61bfc09c85d1078a08cc04e885b02524274202810907e63f72012c025001201660c282a7284607da012c00903f601640128109001222640f040258112102423d801901e6002404a81511b9a1ea415781e1097a0fac2eb868308e61044128802500f20ccc1a58c13293615842a488132591025600482a7011207ec02c948701b6333415740898812002407b801d2b365a3c15381e127ae529404a82eb0a0e0d3a03cc4bd0e221102012c393072215241a5873c803732ac181400d8112009403c800d0cc203fc0849397003615fc4bb8c37017e01c200dc0250cc6006c286408980f20034331821d097201ca03cc00d0cc606c403c821d026e138a03cc1b100f232ca006c6ed0362087403c84e3026e1bb42dc85bf02c20e5c8ef800c80f31214b268952803707bc0448c4b00361bb4329865f03be22140d5839f14ce187c05f8ba901a10036b2685bf0b7206c428a851f00f21d5c00680d08297071c4a9413f80360fe430040b19ed2042203cc51b0aca0b7c1cb828880e3245c66e400f843e02f405f800f003a3b8c15a8eec801f))) (q (ReplayFast.packedGroup 6 0x20d441b87d10ffe001c0848071062211bc8c886990b5248bc0454007801200941068cab106a468c3e8800301e6041402482fb01e61a0c02781bb25b64b24155818d0a92001c1848277002d001e2fc8077004614c400f80128007009402780090006083465588352346001c4038280800f00940048003041a32ac41b87ff106a468c41991610ac20bec2ea8687000e01c4005810100e20024084820d00420adc00782cb09061a9c231400f856e1a1c334829d04c60ac40c681d1039e152400785a9012100860048109009e0c2400b82e500361b1c06a82072682479410c89e480170024084820d009e4344005801f268205d416580d50611002e004801b0be209c40ba81a2800f1eb4004820d009e3ae407480770b0617e41f588b7073a0d2c96183330f760eec04685a90116002c10f4003804a009c02780090bf2000c1bb800705020a3402780e90bae17e407c808b0c1e1fec61a91790eee098c1be843f0635001e1bb801b082e009401380bb08fe1a3400481b5099217e403b85830052046c1838c3528be46c43668fcb0c6e285c8b9816f014a04f45a24003804a013c004802701d2175c05d820700060f9400380770b060084961834b06fa1ed42b08b610c760e2a010c39d06664dfc60987c50f5e1eec1dd808d0b52087a003c025009e002410380eb01d2175c05d847f0992001c5b681972a123db45eb4007804a00240da804f01d2175c0c78007040e03ac05d847f0d1a4e3471781a502f1001e2fc828d01d202ec2648549063a1c4c08d9629060e517c04e84b7115e021c0f64003804a013c004820701d6009c07485d70176000c003818f005a00bc3b28020805f11fc3f9402d8012063c027820701d60674010ce2f189e30d2003c025009e002410380bb00ee4b8c19989f68007013c004820701d6009c07480bb0bf201d4016834b00064b8c19980f9182654b41be4003800602ec120819f000e013c004820701d606d40c78e2f00861ef40208393063a4e1c6c28020805b000c120819f009e03a423f80092cc600d40c780551c59009e05d847f0d1a013c00481b5015a0ffc1aa91ad1d72427413c8497031e2db41b1824b006a081c0758e2e804b009c09d80250bf20024016828d051600bcb508f58805f009c0888009005a0a04b0980f3004a00bc004828b05f2131c23f8157294a081c20b923c805f17e40458009005a0a341408027021201c42ac8613212e1fea016c02702220be4004952f01d20094008923901e61d143468eb923b2042423893cb034600b400d817b193e081a016c00904bd00a617380288057007c0768028804f0b1400496350fc247643e887df0ac21f748bc821704f600940ab96a5023a00ac00d8209114e00b40248175004e03cc97c8bf72ada4b6c0918eed04c2038c084863b05d60ce40e0402782ea17e434682b7049e191408480270876019413084790cd21bac01883a10552020c053830b06ba586a016c46d04ca337c2668255044604240798063099e019423f9376805700ac0248cdf0f8203cc075837704c100ae360801f001258d43f091d92d4a04743e887df0f5a1f743bb81750056042403b802d00ca0e749fd8455013a03141089231104a0982016c10903423ae498983ff182203cc0ae8ea91cf64454964808d0c0a05641e1402b803e05d4b1a87e10fa21f7c2b0956d01e60adc1bb843b04c1009e2eb81f0804b0094162962b057d009600493ff02760212005d37f008a14b47e6800b01c200ac33091e506ee007c2fa820f004a132425082d4804b007c022852d1f9a4dfc01586610bea002c0708dfb02c2045c8f290d108ee0094016837f004e3162015c00b003e028a005d37f005e434401585b50a5a058400f800a805f00ac29690d126fe058400f802f21aa002e2b7800a805f007c0ba937f21a211dc01585b7008a14b47e68161013e1a743778d61082a1cd43608129274a03e4804402ba6fe434423b80450a5a3f340b08025003e00ac005802f0dda1bbc0d8849f0d8200cc0ba812901e601242ab900a80674dfc86884771cce43540ea80270a8900be296937f02c2007c00580250b6a07542a18541112e00bc0d894eb025100be44b8298805b007c23b816121e60d9c1478a9c8057007c33081170d61009601c95b9005a00ac01288bd005e012401980bd0dda19840e98e7280670094015821e805f12d4015803900ee4bbc2fa402d807256e40b6802b9bf231ac97083870072007c1268fcd1bf2009445e802b0e3200b47fd90091e5a402c729827f023218247dc402d8cc20972015c02b00ee05e2015c4772342038c54e8c2d00121f0494181a2804f064cae94025803e0094107821321a24dfc01c852d1f9a058403b806f0b6a176cae9828f03320b6a012d0d100ee16d4376401f805a0164012851b003e06dc01385b90c3600cc2c08569005e042405c85cb0002297431982dd275600fc014802b03923e440ff803c807f104c0e68e42807b36346c5836f197900ce02c801f00f20872013c01f09c600ac4448058803f0164013842b0212007c05e80c117620d04014402f8b7215a40b8402b99660162013c059004a009c2b5856f0ace108a013c059004a146c017802b004e0a1c2428bc2805f00bc1704027807a009a015c059004a146c0a782e8804f00b4280402580b2007c01280c1017a009c2158bcf007e) (q (ReplayFast.packedGroup 5 0x4600380030022006c0018009002603f4133815325825ab491c808500021d1407791d90502017c08140138036000c1bc87dd0fc243048ec801d247211b4004827b257a5a9415f800100b603bc09f806501620122008c00d0039001e0098007002203ca003c013000e007c07980030012050416281b1245e449a009c007003e000c004801311be0502009c007003e000c17c88df01e6002409480512bfd001e00d80f300060074003801101a60b1423687c100021a0c1bc912701c61f743f0863b22f21f448ec92c9221e1524031802b02b6098c92282ad07720122003c003003a006c079800721f65a4c130400781e6044403580f30256000c00e84cb0036001c084812f08de1a0c1388001002615242ba909710221a6431d864320a20cea009c003003a006c003812f019e00142068015002600a40ba8017032a17340b18005081a026421593690a52025c217862109e2331c023401785f2043a009ca7f0025005600b82e7005202dc00a8234802f05d42988013817a005410a40078b0201dc0308029073214c401b40038bf2000c0038013002e03cc01d802121f6006a010c5f9007603cc34182210212155401095ff0c760172010c02501e5005e00180190026001c00b8261057e104423384bf0d0e32ac41988350ac247648d187a31826201c1a58049004204241b2830c804320cc2b08c13066611f42c182ee802f001c00180190026003c00493bd0e9620ec65594a50461004e0038003002e042401080f300460064007800908e24ef400987470e9647643a4883b279619f465580ab048e059c3348a6108063104071804301e2051c08380a7011a018c0644023803211d425884cb0bf2002413d82bf01ca32ac00d8833059e0ff435c87ad22c219a402485af188205d419980228043005c0848007004200960129239057e5414ab6402581261d12010c0170212155400185f900420492011c5f90012082406b83f52ac9008634b84b10d8218448aa825d2015005e0a4800280271d1441a923919560afa007c2fb05f20afa003c0032c42000c6e681510996002408480bb044e001c079916508fa006c00785490ab20124009834d07de025416685ad1062209c11883330962450a009c0030996006c138847d0012089c0258257002632ac15b863b10661ac48b0868f0be205d4a2c400f80360024113800f00961a1c17d83f50b5a0242007c173001d004e00d804b0b5a1a1c0d4400f80360fbc97f40078006373408480bb0012001c2aa88112591001e1138777230232ac9ca8246800700940038002801749dc37640078bf2019a001c00301e61a0c012804f0bf200241068cab0baa) (ReplayFast.packedGroup 4 0x8003000a0074862800f00350006000800500060024029820c8003001400184bf0dee04a4003800b02261a1c17d80ad0002006c00f800d036203cc2398011106a1bfc37d85d1090e42f43f7854903c5004607980030dee04a400f81b10fa2476496d863b0bea12d40734001800a001c0058113015a000c37b8129117e0bec343804f0da609c435c938307fa00044198835009245843e891d9234651dc29780f300d211cc96d92c90556063431d854904c614c4722815a8017000c37b81290022002c00d401180061bdc09482fb000a013c36982710d724e0c1fe8001106620d402491610fa24764a3b8011056e0a44297401181e6039c96d932b17ed003eb63936b01e643ec19d400b803e237a003c5dd00061bdc094868705f61bfc41a87d1000e006c00f81b1001a002c079400785f6177434386ff106e1d2400393950211001e00280030dee04a400386d3009e09c400086b905f6177434386ff106a468c403804910664584a3b8512800f013c17d85dd0d0e1bfc41a91a3100e012441985610012001cb63820701d6304c19985dd2ce639c4084400781e6042c19d4005800600240038011003211f409480052d264a94259801b00260afc026806504c2003c35c83fd02fe104423393650092136c084401380120be4960817b0461)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38799 : (runProg 6 (evenMask 217) (s38799,get4 s38799 0) p38799).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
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
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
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
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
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
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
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
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1257 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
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
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1533 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1535 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1536 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1538 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1539 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1541 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1581 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1589 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1590 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1591 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1592 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1657 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1676 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1697 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1773 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1777 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1792 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1793 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1807 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1838 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1843 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1844 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1861 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1883 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1898 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1899 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1905 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1946 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1953 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1968 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2034 := (m.upC 38 1 [36, 34, 54] (by decide))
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
  have Z2060 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2061 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2063 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2066 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2083 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2084 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2085 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2092 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2093 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2094 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2095 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2114 := (m.upC 40 0 [42, 44, 56] (by decide))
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
  have Z2180 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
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
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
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
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2327 := (m.upC 44 1 [60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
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
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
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
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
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
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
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
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2636 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2637 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2643 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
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
  have Z2692 := (m.upC 52 0 [54, 48, 60] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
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
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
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
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2898 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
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
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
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
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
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
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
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
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4189 := (m.poolC true [14, 19] [16] 0 0 (by decide))
  have Z4191 := (m.poolC true [14, 19] [32] 0 0 (by decide))
  have Z4193 := (m.poolC true [14, 21] [16] 0 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4201 := (m.poolC true [14, 25] [16] 0 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4233 := (m.poolC true [14, 47] [16] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4237 := (m.poolC true [14, 55] [16] 0 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4245 := (m.poolC true [14, 61] [16] 0 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4329 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4330 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4331 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4429 := (m.poolC true [25, 31] [16] 0 0 (by decide))
  have Z4430 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4431 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4432 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4445 := (m.poolC true [25, 41] [16] 0 0 (by decide))
  have Z4446 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4447 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4448 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4449 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4461 := (m.poolC true [25, 61] [16] 0 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4465 := (m.poolC true [25, 62] [16] 0 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4565 := (m.poolC true [31, 41] [16] 0 0 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4567 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4569 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4571 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4573 := (m.poolC true [31, 55] [16] 0 0 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4581 := (m.poolC true [31, 61] [16] 0 0 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4583 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4673 := (m.poolC true [41, 47] [16] 0 0 (by decide))
  have Z4674 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4675 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4685 := (m.poolC true [41, 61] [16] 0 0 (by decide))
  have Z4686 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4687 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4693 := (m.poolC true [47, 55] [16] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4701 := (m.poolC true [47, 61] [16] 0 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4705 := (m.poolC true [47, 62] [16] 0 0 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5882 := (m.poolC false [6] [40, 46] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [46] 0 1 (by decide))
  have Z5965 := (m.poolC false [3, 15] [40] 0 0 (by decide))
  have Z5967 := (m.poolC false [3, 15] [46] 0 0 (by decide))
  have Z5968 := (m.poolC false [3, 15] [46] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [40] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 54] [46] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [40] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6037 := (m.poolC false [5, 15] [40] 0 0 (by decide))
  have Z6038 := (m.poolC false [5, 15] [40] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 15] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 17] [40] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 18] [40] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6061 := (m.poolC false [5, 27] [40] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [40] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 33] [40] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 54] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [40] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 15] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [6, 17] [46] 0 1 (by decide))
  have Z6116 := (m.poolC false [6, 18] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 20] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [40] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 30] [46] 0 1 (by decide))
  have Z6144 := (m.poolC false [6, 33] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 39] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 53] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 54] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 63] [40] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [46] 0 1 (by decide))
  have Z6169 := (m.poolC false [9, 15] [40] 0 0 (by decide))
  have Z6170 := (m.poolC false [9, 15] [40] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 54] [40] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 57] [40] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 63] [40] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6240 := (m.poolC false [15, 18] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6245 := (m.poolC false [15, 23] [40] 0 0 (by decide))
  have Z6246 := (m.poolC false [15, 23] [40] 1 0 (by decide))
  have Z6247 := (m.poolC false [15, 23] [46] 0 0 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6249 := (m.poolC false [15, 24] [40] 0 0 (by decide))
  have Z6253 := (m.poolC false [15, 27] [40] 0 0 (by decide))
  have Z6257 := (m.poolC false [15, 29] [40] 0 0 (by decide))
  have Z6258 := (m.poolC false [15, 29] [40] 1 0 (by decide))
  have Z6260 := (m.poolC false [15, 29] [46] 0 1 (by decide))
  have Z6261 := (m.poolC false [15, 30] [40] 0 0 (by decide))
  have Z6263 := (m.poolC false [15, 30] [46] 0 0 (by decide))
  have Z6265 := (m.poolC false [15, 33] [40] 0 0 (by decide))
  have Z6266 := (m.poolC false [15, 33] [40] 1 0 (by decide))
  have Z6267 := (m.poolC false [15, 33] [46] 0 0 (by decide))
  have Z6269 := (m.poolC false [15, 39] [40] 0 0 (by decide))
  have Z6277 := (m.poolC false [15, 53] [40] 0 0 (by decide))
  have Z6278 := (m.poolC false [15, 53] [40] 1 0 (by decide))
  have Z6280 := (m.poolC false [15, 53] [46] 0 1 (by decide))
  have Z6281 := (m.poolC false [15, 54] [40] 0 0 (by decide))
  have Z6284 := (m.poolC false [15, 54] [46] 0 1 (by decide))
  have Z6285 := (m.poolC false [15, 57] [40] 0 0 (by decide))
  have Z6286 := (m.poolC false [15, 57] [40] 1 0 (by decide))
  have Z6289 := (m.poolC false [15, 63] [40] 0 0 (by decide))
  have Z6292 := (m.poolC false [15, 63] [46] 0 1 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6324 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6325 := (m.poolC false [17, 39] [40] 0 0 (by decide))
  have Z6328 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6340 := (m.poolC false [17, 54] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6352 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6354 := (m.poolC false [18, 23] [40] 1 0 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6372 := (m.poolC false [18, 30] [46] 0 1 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6400 := (m.poolC false [18, 63] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6424 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6440 := (m.poolC false [20, 54] [46] 0 1 (by decide))
  have Z6444 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6448 := (m.poolC false [20, 63] [46] 0 1 (by decide))
  have Z6453 := (m.poolC false [23, 27] [40] 0 0 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6461 := (m.poolC false [23, 30] [40] 0 0 (by decide))
  have Z6463 := (m.poolC false [23, 30] [46] 0 0 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6469 := (m.poolC false [23, 39] [40] 0 0 (by decide))
  have Z6472 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 54] [40] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 54] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6532 := (m.poolC false [24, 63] [46] 0 1 (by decide))
  have Z6542 := (m.poolC false [27, 33] [40] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 57] [40] 1 0 (by decide))
  have Z6565 := (m.poolC false [27, 63] [40] 0 0 (by decide))
  have Z6566 := (m.poolC false [27, 63] [40] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 63] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [29, 30] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [29, 54] [40] 1 0 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6620 := (m.poolC false [30, 54] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [30, 63] [46] 0 1 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6640 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6646 := (m.poolC false [33, 57] [40] 1 0 (by decide))
  have Z6650 := (m.poolC false [33, 63] [40] 1 0 (by decide))
  have Z6660 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6664 := (m.poolC false [39, 54] [46] 0 1 (by decide))
  have Z6669 := (m.poolC false [39, 63] [40] 0 0 (by decide))
  have Z6676 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6685 := (m.poolC false [51, 63] [40] 0 0 (by decide))
  have Z6687 := (m.poolC false [51, 63] [46] 0 0 (by decide))
  have Z6688 := (m.poolC false [51, 63] [46] 0 1 (by decide))
  have Z6692 := (m.poolC false [53, 54] [46] 0 1 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6696 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6698 := (m.poolC false [53, 63] [40] 1 0 (by decide))
  have Z6700 := (m.poolC false [53, 63] [46] 0 1 (by decide))
  have Z6705 := (m.poolC false [54, 63] [40] 0 0 (by decide))
  have Z6708 := (m.poolC false [54, 63] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [57, 63] [40] 1 0 (by decide))
  have Z6712 := (m.poolC false [57, 63] [46] 0 1 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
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
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 20, 30] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 20, 63] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 29] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 30, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [15, 30, 57] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [18, 20, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 54, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 24, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 51, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [30, 53, 54] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [30, 57, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [39, 54, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  intro h12 h14 h16 h23 h27 h28 h38 h64 h72 h76 h78 h87 h88 h93 h94 h102 h128
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u91 := (R u27 Z1360 27)
  have u29 := (R u93 Z1466 93)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u46 := (R u45 (R u38 (R u14 Z2338 14) 38) 45)
  have u49 := Z2488
  have u113 := Z2489
  have u11 := (R u43 (R u27 (R u12 Z522 12) 27) 43)
  have good : Claims4 f s38799 := ⟨⟨⟨⟨⟨⟨(R u1 Z18 1),Z3830,(R Z7750 u28 28),(R u1 Z18 1)⟩,⟨Z1110,Z5376,Z1110,Z1110⟩,⟨Z2083,(R Z6269 u16 16),Z2083,Z2083⟩,⟨Z2847,(R (R Z7176 u16 16) u88 88),Z2847,Z2847⟩⟩,⟨⟨(R u65 Z227 65),Z4262,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1325,Z5502,Z1325,Z1325⟩,⟨(R Z2294 u76 76),(R Z6586 u94 94),(R Z2294 u76 76),(R Z2294 u76 76)⟩,⟨(R u43 Z3005 43),(R Z7305 u16 16),(R u43 Z3005 43),(R u43 Z3005 43)⟩⟩,⟨⟨(R u107 Z556 107),Z4588,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R u93 Z1601 93),Z5785,(R u93 Z1601 93),(R u93 Z1601 93)⟩,⟨(R u113 Z2517 113),(R (R Z6819 u28 28) u88 88),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3237,(R Z7411 u88 88),Z3237,Z3237⟩⟩,⟨⟨Z927,Z5220,Z927,Z927⟩,⟨Z1866,Z6034,Z1866,Z1866⟩,⟨Z2673,(R Z6977 u88 88),Z2673,Z2673⟩,⟨Z3601,(R Z7574 u88 88),Z3601,Z3601⟩⟩⟩,⟨⟨⟨Z35,Z3868,(R (R (R Z7786 u64 64) u94 94) u128 128),Z35⟩,⟨(R u23 Z1149 23),Z5406,(R u23 Z1149 23),(R u23 Z1149 23)⟩,⟨Z2175,Z6324,Z2175,Z2175⟩,⟨(R Z2889 u88 88),Z7197,(R Z2889 u88 88),(R Z2889 u88 88)⟩⟩,⟨⟨(R u23 Z317 23),Z4346,(R u23 Z317 23),(R u23 Z317 23)⟩,⟨(R Z1358 u94 94),Z5621,(R Z1358 u94 94),(R Z1358 u94 94)⟩,⟨(R u109 Z2321 109),(R (R Z6685 u64 64) u128 128),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R (R Z3078 u28 28) u64 64),(R (R (R Z7333 u16 16) u28 28) u88 88),(R (R Z3078 u28 28) u64 64),(R (R Z3078 u28 28) u64 64)⟩⟩,⟨⟨(R u14 Z676 14),Z4676,(R u14 Z676 14),(R u14 Z676 14)⟩,⟨(R (R (R Z1675 u88 88) u94 94) u128 128),Z5838,(R (R (R Z1675 u88 88) u94 94) u128 128),(R (R (R Z1675 u88 88) u94 94) u128 128)⟩,⟨(R u113 Z2552 113),Z6858,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3352,(R Z7435 u94 94),Z3352,Z3352⟩⟩,⟨⟨Z989,Z5274,Z989,Z989⟩,⟨(R u45 (R u38 Z1899 38) 45),Z6086,(R u45 (R u38 Z1899 38) 45),(R u45 (R u38 Z1899 38) 45)⟩,⟨(R u113 Z2719 113),Z7011,(R u113 Z2719 113),(R u113 Z2719 113)⟩,⟨Z3649,(R (R Z7622 u64 64) u128 128),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4193,(R (R Z7822 u64 64) u128 128),(R u65 Z69 65)⟩,⟨(R u23 Z1166 23),Z5439,(R u23 Z1166 23),(R u23 Z1166 23)⟩,⟨(R u43 (R Z2225 u11 11) 43),Z6440,(R u43 (R Z2225 u11 11) 43),(R u43 (R Z2225 u11 11) 43)⟩,⟨Z2957,(R (R (R Z7237 u64 64) u88 88) u128 128),Z2957,Z2957⟩⟩,⟨⟨(R u72 Z394 72),Z4448,(R u72 Z394 72),(R u72 Z394 72)⟩,⟨(R (R Z1463 u76 76) u91 91),Z5645,(R (R Z1463 u76 76) u91 91),(R (R Z1463 u76 76) u91 91)⟩,⟨(R u45 (R u43 Z2395 43) 45),Z6727,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,⟨(R u109 Z3134 109),(R (R Z7362 u16 16) u94 94),(R u109 Z3134 109),(R u109 Z3134 109)⟩⟩,⟨⟨Z758,Z4702,Z758,Z758⟩,⟨(R Z1778 u102 102),Z5858,(R Z1778 u102 102),(R Z1778 u102 102)⟩,⟨(R u113 Z2614 113),(R Z6918 u16 16),(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3460,(R (R Z7482 u64 64) u128 128),Z3460,Z3460⟩⟩,⟨⟨Z1023,Z5301,Z1023,Z1023⟩,⟨(R (R u38 Z1968 38) u46 46),(R (R Z6166 u64 64) u128 128),(R (R u38 Z1968 38) u46 46),(R (R u38 Z1968 38) u46 46)⟩,⟨Z2773,(R Z7044 u94 94),Z2773,Z2773⟩,⟨Z3708,(R (R Z7655 u88 88) u94 94),Z3708,Z3708⟩⟩⟩,⟨⟨⟨Z139,Z4233,(R (R Z7852 u64 64) u128 128),Z139⟩,⟨(R Z1227 u8 8),Z5478,(R Z1227 u8 8),(R Z1227 u8 8)⟩,⟨(R u43 Z2243 43),(R Z6478 u88 88),(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨Z2984,Z7272,Z2984,Z2984⟩⟩,⟨⟨Z455,Z4566,Z455,Z455⟩,⟨(R u14 Z1535 14),Z5769,(R u14 Z1535 14),(R u14 Z1535 14)⟩,⟨(R Z2486 u128 128),Z6780,(R Z2486 u128 128),(R Z2486 u128 128)⟩,⟨(R (R Z3182 u46 46) u64 64),(R Z7386 u16 16),(R (R Z3182 u46 46) u64 64),(R (R Z3182 u46 46) u64 64)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z5199,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1837,Z5956,Z1837,Z1837⟩,⟨Z2653,Z6946,Z2653,Z2653⟩,⟨Z3546,(R (R (R Z7530 u28 28) u64 64) u128 128),Z3546,Z3546⟩⟩,⟨⟨(R Z1091 u87 87),Z5321,(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨Z2047,(R Z6240 u16 16),Z2047,Z2047⟩,⟨Z2816,(R (R Z7106 u64 64) u128 128),Z2816,Z2816⟩,⟨Z3760,(R (R (R Z7681 u64 64) u88 88) u128 128),Z3760,Z3760⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3845,(R (R (R Z7758 u28 28) u64 64) u128 128),(R u65 Z22 65)⟩,⟨Z1114,Z5380,Z1114,Z1114⟩,⟨(R u72 Z2093 72),(R Z6281 u16 16),(R u72 Z2093 72),(R u72 Z2093 72)⟩,⟨Z2859,(R Z7181 u16 16),Z2859,Z2859⟩⟩,⟨⟨(R u65 Z239 65),Z4292,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1335,Z5506,Z1335,Z1335⟩,⟨(R u45 Z2308 45),(R (R (R Z6598 u64 64) u94 94) u128 128),(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨(R u43 (R u27 Z3019 27) 43),(R (R Z7311 u16 16) u94 94),(R u43 (R u27 Z3019 27) 43),(R u43 (R u27 Z3019 27) 43)⟩⟩,⟨⟨(R (R (R u12 (R Z588 u11 11) 12) u16 16) u28 28),Z4608,(R (R (R u12 (R Z588 u11 11) 12) u16 16) u28 28),(R (R (R u12 (R Z588 u11 11) 12) u16 16) u28 28)⟩,⟨(R (R Z1623 u87 87) u91 91),Z5797,(R (R Z1623 u87 87) u91 91),(R (R Z1623 u87 87) u91 91)⟩,⟨Z2522,(R Z6823 u88 88),Z2522,Z2522⟩,⟨(R Z3261 u128 128),Z7418,(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩,⟨⟨Z933,Z5240,Z933,Z933⟩,⟨Z1879,(R Z6040 u16 16),Z1879,Z1879⟩,⟨Z2677,(R (R Z6992 u28 28) u94 94),Z2677,Z2677⟩,⟨Z3615,(R Z7597 u94 94),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3876,(R (R (R Z7795 u64 64) u94 94) u128 128),(R u1 Z39 1)⟩,⟨(R u23 Z1153 23),Z5410,(R u23 Z1153 23),(R u23 Z1153 23)⟩,⟨(R Z2180 u46 46),Z6340,(R Z2180 u46 46),(R Z2180 u46 46)⟩,⟨Z2893,(R Z7205 u28 28),Z2893,Z2893⟩⟩,⟨⟨(R u72 Z331 72),Z4356,(R u72 Z331 72),(R u72 Z331 72)⟩,⟨(R (R u27 Z1382 27) u28 28),Z5633,(R (R u27 Z1382 27) u28 28),(R (R u27 Z1382 27) u28 28)⟩,⟨(R u109 Z2325 109),Z6694,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3098,(R (R Z7337 u16 16) u88 88),Z3098,Z3098⟩⟩,⟨⟨(R (R (R u14 Z693 14) u16 16) u46 46),Z4685,(R (R (R u14 Z693 14) u16 16) u46 46),(R (R (R u14 Z693 14) u16 16) u46 46)⟩,⟨(R u49 (R u1 Z1694 1) 49),Z5842,(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨(R u113 Z2556 113),(R (R Z6877 u64 64) u128 128),(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3432,(R Z7448 u28 28),Z3432,Z3432⟩⟩,⟨⟨Z995,Z5280,Z995,Z995⟩,⟨(R Z1939 u102 102),(R (R Z6100 u64 64) u128 128),(R Z1939 u102 102),(R Z1939 u102 102)⟩,⟨Z2734,Z7018,Z2734,Z2734⟩,⟨Z3656,(R (R Z7631 u64 64) u128 128),Z3656,Z3656⟩⟩⟩,⟨⟨⟨Z88,Z4201,(R (R Z7831 u64 64) u128 128),Z88⟩,⟨(R u23 Z1170 23),Z5464,(R u23 Z1170 23),(R u23 Z1170 23)⟩,⟨(R u107 Z2229 107),(R (R Z6453 u28 28) u88 88),(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨Z2964,(R (R Z7247 u64 64) u128 128),Z2964,Z2964⟩⟩,⟨⟨(R (R u72 Z402 72) u88 88),Z4452,(R (R u72 Z402 72) u88 88),(R (R u72 Z402 72) u88 88)⟩,⟨(R u93 Z1504 93),Z5649,(R u93 Z1504 93),(R u93 Z1504 93)⟩,⟨(R u109 (R u107 Z2421 107) 109),(R (R Z6763 u64 64) u128 128),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,⟨(R u109 Z3143 109),(R Z7371 u16 16),(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩,⟨⟨Z774,Z4706,Z774,Z774⟩,⟨(R Z1782 u102 102),Z5862,(R Z1782 u102 102),(R Z1782 u102 102)⟩,⟨Z2628,(R Z6928 u16 16),Z2628,Z2628⟩,⟨Z3465,(R Z7492 u94 94),Z3465,Z3465⟩⟩,⟨⟨Z1030,Z5305,Z1030,Z1030⟩,⟨Z2017,Z6176,Z2017,Z2017⟩,⟨(R Z2783 u102 102),(R (R Z7056 u16 16) u88 88),(R Z2783 u102 102),(R Z2783 u102 102)⟩,⟨Z3715,(R (R (R (R Z7659 u64 64) u88 88) u94 94) u128 128),Z3715,Z3715⟩⟩⟩,⟨⟨⟨(R u12 Z161 12),Z4237,(R u12 Z161 12),(R u12 Z161 12)⟩,⟨(R u93 Z1286 93),Z5490,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u43 Z2247 43),(R (R (R Z6490 u64 64) u88 88) u128 128),(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨Z2988,(R (R Z7291 u64 64) u128 128),Z2988,Z2988⟩⟩,⟨⟨(R u14 (R u12 Z471 12) 14),Z4570,(R u14 (R u12 Z471 12) 14),(R u14 (R u12 Z471 12) 14)⟩,⟨(R Z1541 u29 29),Z5773,(R Z1541 u29 29),(R Z1541 u29 29)⟩,⟨(R u49 Z2499 49),Z6788,(R u49 Z2499 49),(R u49 Z2499 49)⟩,⟨Z3201,(R (R (R Z7391 u16 16) u64 64) u128 128),Z3201,Z3201⟩⟩,⟨⟨Z883,Z5204,Z883,Z883⟩,⟨Z1844,(R Z5968 u16 16),Z1844,Z1844⟩,⟨Z2661,(R Z6962 u94 94),Z2661,Z2661⟩,⟨Z3551,Z7543,Z3551,Z3551⟩⟩,⟨⟨Z1098,Z5325,Z1098,Z1098⟩,⟨(R u38 Z2051 38),(R (R Z6247 u16 16) u88 88),(R u38 Z2051 38),(R u38 Z2051 38)⟩,⟨Z2827,(R Z7119 u94 94),Z2827,Z2827⟩,⟨Z3764,(R (R (R Z7687 u64 64) u88 88) u128 128),Z3764,Z3764⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3858,(R Z7771 u94 94),(R u65 Z26 65)⟩,⟨Z1131,Z5387,Z1131,Z1131⟩,⟨(R u45 (R u43 Z2103 43) 45),(R (R (R Z6289 u16 16) u64 64) u128 128),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨(R Z2865 u64 64),(R Z7186 u16 16),(R Z2865 u64 64),(R Z2865 u64 64)⟩⟩,⟨⟨(R u38 (R u14 Z256 14) 38),Z4304,(R u38 (R u14 Z256 14) 38),(R u38 (R u14 Z256 14) 38)⟩,⟨Z1342,Z5611,Z1342,Z1342⟩,⟨(R (R u45 Z2312 45) u46 46),Z6638,(R (R u45 Z2312 45) u46 46),(R (R u45 Z2312 45) u46 46)⟩,⟨(R u107 Z3037 107),(R (R (R Z7319 u16 16) u64 64) u128 128),(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨(R u45 (R u14 Z622 14) 45),Z4652,(R u45 (R u14 Z622 14) 45),(R u45 (R u14 Z622 14) 45)⟩,⟨(R (R (R Z1648 u16 16) u28 28) u64 64),Z5805,(R (R (R Z1648 u16 16) u28 28) u64 64),(R (R (R Z1648 u16 16) u28 28) u64 64)⟩,⟨(R u49 Z2528 49),(R Z6843 u28 28),(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3319,(R (R Z7425 u88 88) u94 94),Z3319,Z3319⟩⟩,⟨⟨(R u27 (R u23 Z953 23) 27),Z5244,(R u27 (R u23 Z953 23) 27),(R u27 (R u23 Z953 23) 27)⟩,⟨Z1885,Z6048,Z1885,Z1885⟩,⟨(R u49 Z2682 49),(R Z6998 u28 28),(R u49 Z2682 49),(R u49 Z2682 49)⟩,⟨Z3619,(R Z7601 u94 94),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3881,Z7800,(R u1 Z45 1)⟩,⟨(R u23 Z1157 23),Z5414,(R u23 Z1157 23),(R u23 Z1157 23)⟩,⟨Z2203,(R Z6356 u88 88),Z2203,Z2203⟩,⟨(R u113 Z2924 113),(R Z7215 u88 88),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨(R u72 Z380 72),Z4429,(R u72 Z380 72),(R u72 Z380 72)⟩,⟨(R u27 (R Z1386 u11 11) 27),Z5637,(R u27 (R Z1386 u11 11) 27),(R u27 (R Z1386 u11 11) 27)⟩,⟨(R u109 Z2356 109),(R (R Z6705 u64 64) u128 128),(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3102,(R (R (R (R Z7342 u16 16) u64 64) u88 88) u128 128),Z3102,Z3102⟩⟩,⟨⟨Z724,Z4692,Z724,Z724⟩,⟨(R u113 (R u65 Z1723 65) 113),Z5846,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u49 Z2579 49),Z6893,(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3437,(R Z7454 u94 94),Z3437,Z3437⟩⟩,⟨⟨Z1002,Z5284,Z1002,Z1002⟩,⟨(R u38 Z1953 38),Z6120,(R u38 Z1953 38),(R u38 Z1953 38)⟩,⟨(R u38 Z2750 38),Z7027,(R u38 Z2750 38),(R u38 Z2750 38)⟩,⟨Z3679,(R (R (R Z7643 u28 28) u88 88) u94 94),Z3679,Z3679⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4214,(R (R Z7839 u64 64) u128 128),(R u1 Z101 1)⟩,⟨(R u23 Z1205 23),Z5469,(R u23 Z1205 23),(R u23 Z1205 23)⟩,⟨(R u107 Z2234 107),(R Z6461 u88 88),(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨Z2971,(R Z7255 u28 28),Z2971,Z2971⟩⟩,⟨⟨Z406,Z4463,Z406,Z406⟩,⟨(R (R u93 Z1514 93) u94 94),Z5754,(R (R u93 Z1514 93) u94 94),(R (R u93 Z1514 93) u94 94)⟩,⟨(R (R (R Z2458 u16 16) u46 46) u64 64),(R (R Z6767 u16 16) u88 88),(R (R (R Z2458 u16 16) u46 46) u64 64),(R (R (R Z2458 u16 16) u46 46) u64 64)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R (R (R Z7376 u16 16) u64 64) u128 128),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R u72 Z812 72),Z4716,(R u72 Z812 72),(R u72 Z812 72)⟩,⟨(R u43 Z1793 43),Z5866,(R u43 Z1793 43),(R u43 Z1793 43)⟩,⟨Z2639,Z6933,Z2639,Z2639⟩,⟨Z3491,(R Z7504 u88 88),Z3491,Z3491⟩⟩,⟨⟨(R Z1037 u88 88),Z5309,(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨Z2022,(R Z6198 u94 94),Z2022,Z2022⟩,⟨Z2787,(R Z7064 u16 16),Z2787,Z2787⟩,⟨Z3722,(R Z7667 u88 88),Z3722,Z3722⟩⟩⟩,⟨⟨⟨Z177,Z4244,Z177,Z177⟩,⟨Z1307,Z5494,Z1307,Z1307⟩,⟨(R u43 (R u12 Z2251 12) 43),(R Z6554 u28 28),(R u43 (R u12 Z2251 12) 43),(R u43 (R u12 Z2251 12) 43)⟩,⟨Z2992,(R Z7296 u16 16),Z2992,Z2992⟩⟩,⟨⟨Z495,Z4574,Z495,Z495⟩,⟨(R u27 Z1579 27),Z5777,(R u27 Z1579 27),(R u27 Z1579 27)⟩,⟨(R u113 Z2508 113),Z6801,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨(R (R Z3208 u94 94) u128 128),(R (R (R Z7397 u16 16) u64 64) u128 128),(R (R Z3208 u94 94) u128 128),(R (R Z3208 u94 94) u128 128)⟩⟩,⟨⟨Z907,Z5209,Z907,Z907⟩,⟨Z1853,(R Z5982 u88 88),Z1853,Z1853⟩,⟨Z2665,Z6967,Z2665,Z2665⟩,⟨Z3560,(R (R Z7556 u64 64) u128 128),Z3560,Z3560⟩⟩,⟨⟨Z1102,Z5346,Z1102,Z1102⟩,⟨Z2057,(R (R Z6257 u16 16) u94 94),Z2057,Z2057⟩,⟨(R Z2836 u87 87),(R (R (R Z7144 u64 64) u94 94) u128 128),(R Z2836 u87 87),(R Z2836 u87 87)⟩,⟨Z3774,(R (R (R Z7704 u64 64) u94 94) u128 128),Z3774,Z3774⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3862,(R Z7778 u94 94),(R u65 Z30 65)⟩,⟨(R Z1144 u88 88),Z5400,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R u109 (R u107 Z2139 107) 109),(R Z6302 u88 88),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨Z2872,(R Z7192 u28 28),Z2872,Z2872⟩⟩,⟨⟨(R u72 Z285 72),Z4331,(R u72 Z285 72),(R u72 Z285 72)⟩,⟨Z1353,Z5615,Z1353,Z1353⟩,⟨(R u109 Z2316 109),Z6660,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R Z3073 u64 64),(R Z7326 u16 16),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R u109 Z659 109),Z4672,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1657,Z5810,Z1657,Z1657⟩,⟨(R u49 Z2532 49),(R Z6850 u94 94),(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3328,(R Z7429 u88 88),Z3328,Z3328⟩⟩,⟨⟨(R (R Z984 u87 87) u91 91),Z5270,(R (R Z984 u87 87) u91 91),(R (R Z984 u87 87) u91 91)⟩,⟨Z1889,(R Z6062 u28 28),Z1889,Z1889⟩,⟨(R u113 Z2712 113),(R Z7004 u94 94),(R u113 Z2712 113),(R u113 Z2712 113)⟩,⟨Z3637,Z7612,Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3885,Z7812,(R u65 Z65 65)⟩,⟨(R u23 Z1161 23),Z5434,(R u23 Z1161 23),(R u23 Z1161 23)⟩,⟨(R u43 Z2212 43),(R (R Z6400 u64 64) u128 128),(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨Z2942,(R (R Z7229 u88 88) u94 94),Z2942,Z2942⟩⟩,⟨⟨(R u72 Z386 72),Z4444,(R u72 Z386 72),(R u72 Z386 72)⟩,⟨Z1457,Z5641,Z1457,Z1457⟩,⟨Z2382,Z6718,Z2382,Z2382⟩,⟨(R u45 Z3108 45),(R (R Z7356 u16 16) u28 28),(R u45 Z3108 45),(R u45 Z3108 45)⟩⟩,⟨⟨(R Z750 u11 11),Z4696,(R Z750 u11 11),(R Z750 u11 11)⟩,⟨Z1771,Z5854,Z1771,Z1771⟩,⟨(R u113 Z2604 113),Z6909,(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3454,(R Z7459 u94 94),Z3454,Z3454⟩⟩,⟨⟨(R Z1014 u28 28),Z5296,(R Z1014 u28 28),(R Z1014 u28 28)⟩,⟨(R u38 Z1962 38),Z6144,(R u38 Z1962 38),(R u38 Z1962 38)⟩,⟨Z2762,(R (R Z7035 u64 64) u128 128),Z2762,Z2762⟩,⟨Z3684,(R (R (R (R Z7651 u28 28) u64 64) u88 88) u128 128),Z3684,Z3684⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4226,(R (R Z7845 u64 64) u128 128),(R u65 Z118 65)⟩,⟨Z1212,Z5474,Z1212,Z1212⟩,⟨(R u107 Z2239 107),(R Z6468 u88 88),(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨Z2978,(R Z7263 u94 94),Z2978,Z2978⟩⟩,⟨⟨(R u65 Z437 65),Z4468,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u93 Z1518 93),Z5758,(R u93 Z1518 93),(R u93 Z1518 93)⟩,⟨(R Z2482 u128 128),(R Z6774 u16 16),(R Z2482 u128 128),(R Z2482 u128 128)⟩,⟨Z3167,(R (R (R Z7382 u16 16) u64 64) u128 128),Z3167,Z3167⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4732,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u107 Z1819 107),Z5870,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨Z2647,Z6940,Z2647,Z2647⟩,⟨Z3510,(R (R (R Z7511 u64 64) u88 88) u128 128),Z3510,Z3510⟩⟩,⟨⟨Z1042,Z5314,Z1042,Z1042⟩,⟨Z2041,Z6226,Z2041,Z2041⟩,⟨(R u23 Z2802 23),(R Z7073 u94 94),(R u23 Z2802 23),(R u23 Z2802 23)⟩,⟨Z3737,(R Z7673 u88 88),Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R Z191 u76 76),Z4248,(R Z191 u76 76),(R Z191 u76 76)⟩,⟨Z1315,Z5498,Z1315,Z1315⟩,⟨(R u107 Z2271 107),(R (R (R Z6568 u28 28) u64 64) u128 128),(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨Z2996,(R Z7300 u16 16),Z2996,Z2996⟩⟩,⟨⟨(R (R Z508 u76 76) u78 78),Z4582,(R (R Z508 u76 76) u78 78),(R (R Z508 u76 76) u78 78)⟩,⟨(R u27 (R u23 Z1589 23) 27),Z5781,(R u27 (R u23 Z1589 23) 27),(R u27 (R u23 Z1589 23) 27)⟩,⟨(R u113 Z2512 113),Z6811,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨(R Z3232 u64 64),(R Z7402 u94 94),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨Z922,Z5216,Z922,Z922⟩,⟨Z1861,Z6020,Z1861,Z1861⟩,⟨Z2669,(R (R Z6973 u88 88) u94 94),Z2669,Z2669⟩,⟨Z3574,(R (R Z7569 u88 88) u94 94),Z3574,Z3574⟩⟩,⟨⟨Z1106,Z5350,Z1106,Z1106⟩,⟨Z2066,(R Z6263 u16 16),Z2066,Z2066⟩,⟨Z2840,(R (R Z7171 u64 64) u128 128),Z2840,Z2840⟩,⟨Z3823,(R (R Z7739 u28 28) u94 94),Z3823,Z3823⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3831,(R (R (R Z7753 u28 28) u64 64) u128 128),(R u65 Z19 65)⟩,⟨Z1111,Z5377,Z1111,Z1111⟩,⟨(R u72 Z2084 72),(R Z6277 u16 16),(R u72 Z2084 72),(R u72 Z2084 72)⟩,⟨Z2850,(R Z7177 u16 16),Z2850,Z2850⟩⟩,⟨⟨(R u65 Z232 65),Z4274,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1326,Z5503,Z1326,Z1326⟩,⟨(R u45 Z2303 45),(R Z6588 u94 94),(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨(R u43 (R u27 Z3009 27) 43),(R (R (R Z7306 u16 16) u64 64) u128 128),(R u43 (R u27 Z3009 27) 43),(R u43 (R u27 Z3009 27) 43)⟩⟩,⟨⟨(R (R Z559 u76 76) u91 91),Z4596,(R (R Z559 u76 76) u91 91),(R (R Z559 u76 76) u91 91)⟩,⟨(R u93 Z1602 93),Z5786,(R u93 Z1602 93),(R u93 Z1602 93)⟩,⟨(R u113 Z2518 113),(R (R Z6820 u88 88) u94 94),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3255,(R Z7414 u94 94),Z3255,Z3255⟩⟩,⟨⟨Z930,Z5221,Z930,Z930⟩,⟨Z1873,Z6036,Z1873,Z1873⟩,⟨Z2674,(R Z6978 u88 88),Z2674,Z2674⟩,⟨Z3602,(R (R (R Z7577 u64 64) u88 88) u128 128),Z3602,Z3602⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3873,(R (R (R Z7790 u64 64) u94 94) u128 128),(R u1 Z36 1)⟩,⟨(R u23 Z1150 23),Z5407,(R u23 Z1150 23),(R u23 Z1150 23)⟩,⟨(R Z2176 u46 46),Z6325,(R Z2176 u46 46),(R Z2176 u46 46)⟩,⟨(R (R Z2890 u88 88) u128 128),Z7200,(R (R Z2890 u88 88) u128 128),(R (R Z2890 u88 88) u128 128)⟩⟩,⟨⟨(R u23 Z320 23),Z4348,(R u23 Z320 23),(R u23 Z320 23)⟩,⟨(R Z1359 u94 94),Z5623,(R Z1359 u94 94),(R Z1359 u94 94)⟩,⟨(R u109 Z2322 109),(R (R Z6687 u64 64) u128 128),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3087,(R (R (R Z7334 u16 16) u88 88) u94 94),Z3087,Z3087⟩⟩,⟨⟨(R u14 Z677 14),Z4680,(R u14 Z677 14),(R u14 Z677 14)⟩,⟨(R (R Z1676 u88 88) u128 128),Z5839,(R (R Z1676 u88 88) u128 128),(R (R Z1676 u88 88) u128 128)⟩,⟨(R u113 Z2553 113),Z6865,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3353,Z7442,Z3353,Z3353⟩⟩,⟨⟨Z990,Z5275,Z990,Z990⟩,⟨(R u45 Z1905 45),Z6092,(R u45 Z1905 45),(R u45 Z1905 45)⟩,⟨(R u113 Z2720 113),Z7012,(R u113 Z2720 113),(R u113 Z2720 113)⟩,⟨Z3651,Z7623,Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4194,(R (R Z7826 u64 64) u128 128),(R u65 Z70 65)⟩,⟨(R u23 Z1167 23),Z5440,(R u23 Z1167 23),(R u23 Z1167 23)⟩,⟨(R u107 Z2226 107),Z6444,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z2958,(R Z7238 u28 28),Z2958,Z2958⟩⟩,⟨⟨(R u72 Z397 72),Z4449,(R u72 Z397 72),(R u72 Z397 72)⟩,⟨(R (R Z1464 u76 76) u91 91),Z5646,(R (R Z1464 u76 76) u91 91),(R (R Z1464 u76 76) u91 91)⟩,⟨(R u109 (R u107 Z2409 107) 109),(R (R Z6730 u64 64) u128 128),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,⟨(R u109 Z3137 109),(R (R Z7366 u16 16) u94 94),(R u109 Z3137 109),(R u109 Z3137 109)⟩⟩,⟨⟨Z762,Z4703,Z762,Z762⟩,⟨(R Z1779 u102 102),Z5859,(R Z1779 u102 102),(R Z1779 u102 102)⟩,⟨(R u113 Z2616 113),(R Z6919 u16 16),(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3462,(R (R Z7485 u64 64) u128 128),Z3462,Z3462⟩⟩,⟨⟨Z1024,Z5302,Z1024,Z1024⟩,⟨(R (R u38 Z1969 38) u46 46),(R (R Z6168 u64 64) u128 128),(R (R u38 Z1969 38) u46 46),(R (R u38 Z1969 38) u46 46)⟩,⟨Z2775,Z7045,Z2775,Z2775⟩,⟨Z3710,(R (R Z7656 u88 88) u94 94),Z3710,Z3710⟩⟩⟩,⟨⟨⟨Z141,Z4234,Z141,Z141⟩,⟨Z1254,Z5479,Z1254,Z1254⟩,⟨(R u43 Z2244 43),(R Z6482 u88 88),(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨Z2985,(R (R Z7277 u64 64) u128 128),Z2985,Z2985⟩⟩,⟨⟨Z459,Z4567,Z459,Z459⟩,⟨(R u14 Z1536 14),Z5770,(R u14 Z1536 14),(R u14 Z1536 14)⟩,⟨(R u49 Z2490 49),(R Z6781 u88 88),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨(R Z3183 u46 46),(R (R (R Z7387 u16 16) u64 64) u128 128),(R Z3183 u46 46),(R Z3183 u46 46)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z5201,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1838,Z5960,Z1838,Z1838⟩,⟨Z2654,(R Z6947 u88 88),Z2654,Z2654⟩,⟨Z3547,(R Z7531 u94 94),Z3547,Z3547⟩⟩,⟨⟨Z1095,Z5322,Z1095,Z1095⟩,⟨Z2048,(R Z6244 u16 16),Z2048,Z2048⟩,⟨Z2818,(R (R Z7109 u88 88) u94 94),Z2818,Z2818⟩,⟨Z3761,(R Z7683 u88 88),Z3761,Z3761⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3847,(R (R (R Z7762 u28 28) u64 64) u128 128),(R u65 Z23 65)⟩,⟨Z1115,Z5381,Z1115,Z1115⟩,⟨(R u72 Z2094 72),(R Z6284 u16 16),(R u72 Z2094 72),(R u72 Z2094 72)⟩,⟨(R Z2861 u64 64),(R Z7182 u16 16),(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩,⟨⟨Z244,Z4296,Z244,Z244⟩,⟨Z1336,Z5507,Z1336,Z1336⟩,⟨(R u45 Z2309 45),(R (R (R Z6600 u64 64) u94 94) u128 128),(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨(R u107 Z3028 107),(R Z7312 u16 16),(R u107 Z3028 107),(R u107 Z3028 107)⟩⟩,⟨⟨(R (R u12 (R Z589 u11 11) 12) u28 28),Z4612,(R (R u12 (R Z589 u11 11) 12) u28 28),(R (R u12 (R Z589 u11 11) 12) u28 28)⟩,⟨Z1625,Z5798,Z1625,Z1625⟩,⟨(R u49 Z2523 49),(R Z6824 u88 88),(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨(R Z3262 u128 128),Z7419,(R Z3262 u128 128),(R Z3262 u128 128)⟩⟩,⟨⟨Z934,Z5241,Z934,Z934⟩,⟨Z1882,Z6042,Z1882,Z1882⟩,⟨Z2678,(R Z6994 u28 28),Z2678,Z2678⟩,⟨Z3616,(R Z7598 u94 94),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3878,(R (R (R Z7796 u64 64) u94 94) u128 128),(R u1 Z41 1)⟩,⟨(R u23 Z1154 23),Z5411,(R u23 Z1154 23),(R u23 Z1154 23)⟩,⟨Z2197,(R (R Z6348 u64 64) u128 128),Z2197,Z2197⟩,⟨(R u49 Z2898 49),(R Z7206 u94 94),(R u49 Z2898 49),(R u49 Z2898 49)⟩⟩,⟨⟨(R u72 Z333 72),Z4362,(R u72 Z333 72),(R u72 Z333 72)⟩,⟨(R (R u27 (R Z1383 u11 11) 27) u28 28),Z5634,(R (R u27 (R Z1383 u11 11) 27) u28 28),(R (R u27 (R Z1383 u11 11) 27) u28 28)⟩,⟨(R u109 Z2326 109),Z6696,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R Z3099 u128 128),(R (R Z7338 u16 16) u88 88),(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩,⟨⟨(R (R (R u14 Z694 14) u16 16) u46 46),Z4686,(R (R (R u14 Z694 14) u16 16) u46 46),(R (R (R u14 Z694 14) u16 16) u46 46)⟩,⟨(R u49 (R u1 Z1697 1) 49),Z5843,(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,⟨(R u113 Z2557 113),(R (R Z6880 u64 64) u128 128),(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3433,(R Z7451 u28 28),Z3433,Z3433⟩⟩,⟨⟨Z996,Z5281,Z996,Z996⟩,⟨(R u38 Z1946 38),(R Z6108 u16 16),(R u38 Z1946 38),(R u38 Z1946 38)⟩,⟨(R u38 Z2742 38),(R (R Z7021 u64 64) u128 128),(R u38 Z2742 38),(R u38 Z2742 38)⟩,⟨Z3671,(R (R Z7632 u64 64) u128 128),Z3671,Z3671⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4202,(R (R Z7832 u64 64) u128 128),(R u1 Z89 1)⟩,⟨(R u23 Z1173 23),Z5466,(R u23 Z1173 23),(R u23 Z1173 23)⟩,⟨(R u107 Z2230 107),(R (R Z6456 u28 28) u88 88),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z2965,(R (R Z7248 u28 28) u94 94),Z2965,Z2965⟩⟩,⟨⟨(R (R u72 Z403 72) u88 88),Z4458,(R (R u72 Z403 72) u88 88),(R (R u72 Z403 72) u88 88)⟩,⟨(R u93 Z1506 93),Z5650,(R u93 Z1506 93),(R u93 Z1506 93)⟩,⟨Z2435,(R Z6764 u16 16),Z2435,Z2435⟩,⟨(R u109 Z3145 109),(R Z7372 u16 16),(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩,⟨⟨Z775,Z4707,Z775,Z775⟩,⟨Z1784,Z5863,Z1784,Z1784⟩,⟨Z2633,(R Z6930 u16 16),Z2633,Z2633⟩,⟨Z3467,(R (R Z7500 u64 64) u128 128),Z3467,Z3467⟩⟩,⟨⟨Z1031,Z5306,Z1031,Z1031⟩,⟨Z2018,Z6184,Z2018,Z2018⟩,⟨(R Z2784 u102 102),(R Z7060 u16 16),(R Z2784 u102 102),(R Z2784 u102 102)⟩,⟨Z3716,(R Z7660 u88 88),Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R Z164 u8 8),Z4239,(R Z164 u8 8),(R Z164 u8 8)⟩,⟨(R u93 Z1287 93),Z5491,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u43 Z2248 43),(R (R (R Z6492 u64 64) u88 88) u128 128),(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨Z2989,(R (R Z7292 u64 64) u128 128),Z2989,Z2989⟩⟩,⟨⟨(R u14 (R u12 Z472 12) 14),Z4571,(R u14 (R u12 Z472 12) 14),(R u14 (R u12 Z472 12) 14)⟩,⟨Z1572,Z5774,Z1572,Z1572⟩,⟨(R u49 Z2505 49),(R (R Z6792 u64 64) u128 128),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨(R Z3205 u128 128),(R Z7393 u16 16),(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩,⟨⟨Z904,Z5205,Z904,Z904⟩,⟨Z1847,Z5972,Z1847,Z1847⟩,⟨Z2662,Z6963,Z2662,Z2662⟩,⟨Z3553,(R (R Z7545 u64 64) u128 128),Z3553,Z3553⟩⟩,⟨⟨Z1099,Z5326,Z1099,Z1099⟩,⟨(R u38 Z2052 38),(R (R Z6248 u16 16) u88 88),(R u38 Z2052 38),(R u38 Z2052 38)⟩,⟨Z2830,(R Z7131 u28 28),Z2830,Z2830⟩,⟨Z3765,(R (R Z7688 u28 28) u94 94),Z3765,Z3765⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3859,(R (R (R Z7775 u64 64) u94 94) u128 128),(R u65 Z27 65)⟩,⟨Z1140,Z5388,Z1140,Z1140⟩,⟨(R u45 (R u43 Z2114 43) 45),(R (R (R Z6292 u16 16) u64 64) u128 128),(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩,⟨(R Z2866 u64 64),(R (R (R Z7187 u16 16) u64 64) u128 128),(R Z2866 u64 64),(R Z2866 u64 64)⟩⟩,⟨⟨(R u38 (R u14 Z265 14) 38),Z4318,(R u38 (R u14 Z265 14) 38),(R u38 (R u14 Z265 14) 38)⟩,⟨Z1347,Z5612,Z1347,Z1347⟩,⟨(R u109 Z2313 109),Z6640,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R u107 Z3042 107),(R (R Z7320 u16 16) u88 88),(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨(R u45 (R u14 Z625 14) 45),Z4656,(R u45 (R u14 Z625 14) 45),(R u45 (R u14 Z625 14) 45)⟩,⟨(R (R Z1649 u16 16) u64 64),Z5806,(R (R Z1649 u16 16) u64 64),(R (R Z1649 u16 16) u64 64)⟩,⟨(R u49 Z2529 49),(R (R (R Z6847 u28 28) u64 64) u128 128),(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3324,(R Z7426 u88 88),Z3324,Z3324⟩⟩,⟨⟨(R u27 (R u23 Z954 23) 27),Z5245,(R u27 (R u23 Z954 23) 27),(R u27 (R u23 Z954 23) 27)⟩,⟨Z1886,(R Z6054 u88 88),Z1886,Z1886⟩,⟨(R u49 Z2692 49),(R (R (R Z7000 u28 28) u64 64) u128 128),(R u49 Z2692 49),(R u49 Z2692 49)⟩,⟨Z3620,(R Z7602 u94 94),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3882,Z7803,(R u65 Z62 65)⟩,⟨(R u23 Z1158 23),Z5415,(R u23 Z1158 23),(R u23 Z1158 23)⟩,⟨Z2204,(R Z6366 u94 94),Z2204,Z2204⟩,⟨(R u113 Z2928 113),Z7221,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u72 Z381 72),Z4430,(R u72 Z381 72),(R u72 Z381 72)⟩,⟨Z1450,Z5638,Z1450,Z1450⟩,⟨(R u109 Z2358 109),(R (R Z6708 u64 64) u128 128),(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨(R Z3103 u128 128),(R (R Z7344 u16 16) u94 94),(R Z3103 u128 128),(R Z3103 u128 128)⟩⟩,⟨⟨(R (R Z746 u11 11) u16 16),Z4693,(R (R Z746 u11 11) u16 16),(R (R Z746 u11 11) u16 16)⟩,⟨Z1731,Z5848,Z1731,Z1731⟩,⟨(R u49 Z2591 49),Z6902,(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3439,(R Z7455 u94 94),Z3439,Z3439⟩⟩,⟨⟨Z1005,Z5292,Z1005,Z1005⟩,⟨(R u38 Z1955 38),(R Z6122 u88 88),(R u38 Z1955 38),(R u38 Z1955 38)⟩,⟨(R u38 Z2751 38),(R (R Z7030 u64 64) u128 128),(R u38 Z2751 38),(R u38 Z2751 38)⟩,⟨Z3680,(R (R Z7644 u28 28) u88 88),Z3680,Z3680⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4216,Z7840,(R u65 Z115 65)⟩,⟨(R u23 Z1206 23),Z5470,(R u23 Z1206 23),(R u23 Z1206 23)⟩,⟨(R u107 Z2235 107),(R Z6463 u88 88),(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨Z2973,(R (R (R Z7256 u28 28) u64 64) u128 128),Z2973,Z2973⟩⟩,⟨⟨(R u1 Z414 1),Z4465,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R (R u93 Z1515 93) u94 94),Z5755,(R (R u93 Z1515 93) u94 94),(R (R u93 Z1515 93) u94 94)⟩,⟨Z2474,(R Z6771 u16 16),Z2474,Z2474⟩,⟨Z3158,(R Z7377 u16 16),Z3158,Z3158⟩⟩,⟨⟨Z813,Z4720,Z813,Z813⟩,⟨Z1807,Z5867,Z1807,Z1807⟩,⟨Z2643,(R Z6934 u88 88),Z2643,Z2643⟩,⟨Z3493,(R Z7505 u88 88),Z3493,Z3493⟩⟩,⟨⟨(R Z1038 u88 88),Z5310,(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z2032,Z6218,Z2032,Z2032⟩,⟨Z2795,(R Z7065 u16 16),Z2795,Z2795⟩,⟨Z3724,(R Z7668 u88 88),Z3724,Z3724⟩⟩⟩,⟨⟨⟨(R u72 Z179 72),Z4245,(R u72 Z179 72),(R u72 Z179 72)⟩,⟨Z1312,Z5495,Z1312,Z1312⟩,⟨(R u43 (R u12 Z2252 12) 43),(R Z6562 u28 28),(R u43 (R u12 Z2252 12) 43),(R u43 (R u12 Z2252 12) 43)⟩,⟨Z2993,(R (R Z7297 u16 16) u28 28),Z2993,Z2993⟩⟩,⟨⟨Z505,Z4576,Z505,Z505⟩,⟨(R u23 Z1580 23),Z5778,(R u23 Z1580 23),(R u23 Z1580 23)⟩,⟨(R u113 Z2509 113),(R (R Z6805 u64 64) u128 128),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨(R Z3209 u94 94),Z7398,(R Z3209 u94 94),(R Z3209 u94 94)⟩⟩,⟨⟨Z908,Z5212,Z908,Z908⟩,⟨Z1856,(R Z5984 u88 88),Z1856,Z1856⟩,⟨Z2666,Z6968,Z2666,Z2666⟩,⟨Z3561,(R (R Z7560 u64 64) u128 128),Z3561,Z3561⟩⟩,⟨⟨Z1103,Z5347,Z1103,Z1103⟩,⟨(R u38 Z2060 38),(R (R Z6258 u16 16) u94 94),(R u38 Z2060 38),(R u38 Z2060 38)⟩,⟨(R Z2837 u87 87),Z7149,(R Z2837 u87 87),(R Z2837 u87 87)⟩,⟨Z3799,(R (R Z7726 u64 64) u128 128),Z3799,Z3799⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3863,(R (R (R Z7781 u64 64) u94 94) u128 128),(R u65 Z31 65)⟩,⟨(R (R Z1145 u88 88) u94 94),Z5402,(R (R Z1145 u88 88) u94 94),(R (R Z1145 u88 88) u94 94)⟩,⟨(R u109 (R u107 Z2140 107) 109),(R Z6304 u88 88),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨Z2878,(R Z7193 u94 94),Z2878,Z2878⟩⟩,⟨⟨(R (R Z298 u78 78) u102 102),Z4332,(R (R Z298 u78 78) u102 102),(R (R Z298 u78 78) u102 102)⟩,⟨(R Z1354 u94 94),Z5616,(R Z1354 u94 94),(R Z1354 u94 94)⟩,⟨(R u109 Z2317 109),Z6664,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R (R Z3075 u28 28) u64 64),(R Z7328 u16 16),(R (R Z3075 u28 28) u64 64),(R (R Z3075 u28 28) u64 64)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4673,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R (R Z1672 u88 88) u94 94),Z5812,(R (R Z1672 u88 88) u94 94),(R (R Z1672 u88 88) u94 94)⟩,⟨(R u113 Z2549 113),(R Z6851 u94 94),(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3337,(R Z7430 u88 88),Z3337,Z3337⟩⟩,⟨⟨(R Z985 u87 87),Z5271,(R Z985 u87 87),(R Z985 u87 87)⟩,⟨Z1890,(R Z6066 u94 94),Z1890,Z1890⟩,⟨(R u113 Z2713 113),(R Z7005 u94 94),(R u113 Z2713 113),(R u113 Z2713 113)⟩,⟨Z3639,Z7613,Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3886,(R (R Z7817 u64 64) u128 128),(R u65 Z66 65)⟩,⟨(R u23 Z1162 23),Z5436,(R u23 Z1162 23),(R u23 Z1162 23)⟩,⟨(R u43 Z2213 43),(R Z6404 u88 88),(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨Z2946,(R Z7230 u88 88),Z2946,Z2946⟩⟩,⟨⟨(R u72 Z388 72),Z4445,(R u72 Z388 72),(R u72 Z388 72)⟩,⟨(R (R Z1460 u76 76) u91 91),Z5642,(R (R Z1460 u76 76) u91 91),(R (R Z1460 u76 76) u91 91)⟩,⟨(R u45 (R u43 Z2383 43) 45),(R Z6719 u88 88),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨(R u45 Z3113 45),(R (R Z7357 u16 16) u28 28),(R u45 Z3113 45),(R u45 Z3113 45)⟩⟩,⟨⟨Z753,Z4698,Z753,Z753⟩,⟨Z1772,Z5855,Z1772,Z1772⟩,⟨(R u113 Z2605 113),Z6913,(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3455,(R (R (R Z7460 u64 64) u94 94) u128 128),Z3455,Z3455⟩⟩,⟨⟨Z1017,Z5298,Z1017,Z1017⟩,⟨(R (R u38 Z1964 38) u46 46),Z6148,(R (R u38 Z1964 38) u46 46),(R (R u38 Z1964 38) u46 46)⟩,⟨Z2764,(R (R Z7036 u64 64) u128 128),Z2764,Z2764⟩,⟨Z3686,(R (R Z7652 u88 88) u94 94),Z3686,Z3686⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4228,(R (R Z7847 u64 64) u128 128),(R u65 Z126 65)⟩,⟨Z1214,Z5475,Z1214,Z1214⟩,⟨(R u107 Z2240 107),(R Z6469 u88 88),(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨Z2979,(R (R (R Z7264 u64 64) u94 94) u128 128),Z2979,Z2979⟩⟩,⟨⟨(R u65 Z440 65),Z4556,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u14 Z1531 14),Z5759,(R u14 Z1531 14),(R u14 Z1531 14)⟩,⟨Z2483,(R Z6775 u16 16),Z2483,Z2483⟩,⟨Z3176,(R Z7383 u16 16),Z3176,Z3176⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z5193,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u107 Z1827 107),Z5871,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨Z2648,Z6941,Z2648,Z2648⟩,⟨Z3521,(R Z7523 u28 28),Z3521,Z3521⟩⟩,⟨⟨(R Z1067 u29 29),Z5317,(R Z1067 u29 29),(R Z1067 u29 29)⟩,⟨Z2043,(R (R Z6230 u64 64) u128 128),Z2043,Z2043⟩,⟨(R u23 Z2805 23),(R Z7086 u94 94),(R u23 Z2805 23),(R u23 Z2805 23)⟩,⟨Z3756,(R Z7674 u88 88),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4252,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1316,Z5499,Z1316,Z1316⟩,⟨(R u107 Z2273 107),(R Z6572 u94 94),(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨Z2997,(R Z7301 u16 16),Z2997,Z2997⟩⟩,⟨⟨(R Z510 u78 78),Z4583,(R Z510 u78 78),(R Z510 u78 78)⟩,⟨(R u27 (R u23 Z1590 23) 27),Z5782,(R u27 (R u23 Z1590 23) 27),(R u27 (R u23 Z1590 23) 27)⟩,⟨(R u113 Z2513 113),Z6812,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨(R Z3234 u64 64),Z7405,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z923,Z5217,Z923,Z923⟩,⟨Z1862,(R (R Z6028 u64 64) u128 128),Z1862,Z1862⟩,⟨Z2670,(R Z6974 u88 88),Z2670,Z2670⟩,⟨Z3575,(R Z7571 u88 88),Z3575,Z3575⟩⟩,⟨⟨Z1107,Z5351,Z1107,Z1107⟩,⟨Z2080,(R Z6265 u16 16),Z2080,Z2080⟩,⟨Z2841,(R (R Z7172 u64 64) u128 128),Z2841,Z2841⟩,⟨Z3826,(R (R (R (R Z7740 u28 28) u64 64) u94 94) u128 128),Z3826,Z3826⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z3842,(R Z7755 u28 28),(R u65 Z20 65)⟩,⟨Z1112,Z5378,Z1112,Z1112⟩,⟨(R u72 Z2085 72),(R Z6278 u16 16),(R u72 Z2085 72),(R u72 Z2085 72)⟩,⟨Z2853,(R (R Z7178 u16 16) u28 28),Z2853,Z2853⟩⟩,⟨⟨(R u65 Z233 65),Z4280,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1327,Z5504,Z1327,Z1327⟩,⟨(R u45 Z2306 45),(R Z6590 u94 94),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R u43 (R u27 Z3015 27) 43),(R (R Z7308 u16 16) u88 88),(R u43 (R u27 Z3015 27) 43),(R u43 (R u27 Z3015 27) 43)⟩⟩,⟨⟨(R (R (R u12 (R Z586 u11 11) 12) u16 16) u28 28),Z4600,(R (R (R u12 (R Z586 u11 11) 12) u16 16) u28 28),(R (R (R u12 (R Z586 u11 11) 12) u16 16) u28 28)⟩,⟨Z1608,Z5787,Z1608,Z1608⟩,⟨(R u113 Z2519 113),(R Z6821 u88 88),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨(R Z3258 u128 128),Z7416,(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨Z931,Z5237,Z931,Z931⟩,⟨Z1875,(R Z6037 u16 16),Z1875,Z1875⟩,⟨Z2675,(R Z6980 u88 88),Z2675,Z2675⟩,⟨Z3613,(R (R Z7588 u28 28) u94 94),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3874,(R Z7792 u94 94),(R u1 Z37 1)⟩,⟨(R u23 Z1151 23),Z5408,(R u23 Z1151 23),(R u23 Z1151 23)⟩,⟨(R Z2177 u46 46),Z6328,(R Z2177 u46 46),(R Z2177 u46 46)⟩,⟨(R (R Z2891 u88 88) u128 128),(R (R Z7201 u64 64) u128 128),(R (R Z2891 u88 88) u128 128),(R (R Z2891 u88 88) u128 128)⟩⟩,⟨⟨(R u72 Z328 72),Z4350,(R u72 Z328 72),(R u72 Z328 72)⟩,⟨(R u27 Z1371 27),Z5624,(R u27 Z1371 27),(R u27 Z1371 27)⟩,⟨(R u109 Z2323 109),(R (R Z6688 u64 64) u128 128),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3093,(R (R Z7335 u16 16) u88 88),Z3093,Z3093⟩⟩,⟨⟨(R u14 Z679 14),Z4682,(R u14 Z679 14),(R u14 Z679 14)⟩,⟨(R (R (R Z1677 u88 88) u94 94) u128 128),Z5840,(R (R (R Z1677 u88 88) u94 94) u128 128),(R (R (R Z1677 u88 88) u94 94) u128 128)⟩,⟨(R u113 Z2554 113),(R (R Z6868 u64 64) u128 128),(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3357,(R (R Z7443 u64 64) u128 128),Z3357,Z3357⟩⟩,⟨⟨Z992,Z5276,Z992,Z992⟩,⟨(R u109 Z1930 109),Z6094,(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R u113 Z2725 113),(R (R Z7015 u64 64) u128 128),(R u113 Z2725 113),(R u113 Z2725 113)⟩,⟨Z3653,(R (R Z7626 u64 64) u128 128),Z3653,Z3653⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4195,Z7827,(R u65 Z71 65)⟩,⟨(R u23 Z1168 23),Z5441,(R u23 Z1168 23),(R u23 Z1168 23)⟩,⟨(R u107 Z2227 107),(R (R Z6446 u64 64) u128 128),(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨Z2959,(R Z7239 u94 94),Z2959,Z2959⟩⟩,⟨⟨(R (R u72 Z400 72) u88 88),Z4450,(R (R u72 Z400 72) u88 88),(R (R u72 Z400 72) u88 88)⟩,⟨(R Z1465 u76 76),Z5647,(R Z1465 u76 76),(R Z1465 u76 76)⟩,⟨(R u109 (R u107 Z2419 107) 109),(R Z6732 u16 16),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨(R u109 Z3139 109),(R (R Z7368 u16 16) u94 94),(R u109 Z3139 109),(R u109 Z3139 109)⟩⟩,⟨⟨Z772,Z4704,Z772,Z772⟩,⟨(R Z1780 u102 102),Z5860,(R Z1780 u102 102),(R Z1780 u102 102)⟩,⟨(R u113 Z2617 113),(R (R Z6920 u16 16) u88 88),(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3463,(R (R Z7488 u64 64) u128 128),Z3463,Z3463⟩⟩,⟨⟨Z1025,Z5303,Z1025,Z1025⟩,⟨Z1996,(R Z6169 u16 16),Z1996,Z1996⟩,⟨Z2778,(R (R Z7052 u64 64) u128 128),Z2778,Z2778⟩,⟨Z3712,(R (R Z7657 u88 88) u94 94),Z3712,Z3712⟩⟩⟩,⟨⟨⟨(R u12 Z150 12),Z4235,(R u12 Z150 12),(R u12 Z150 12)⟩,⟨(R u27 Z1257 27),Z5480,(R u27 Z1257 27),(R u27 Z1257 27)⟩,⟨(R u43 Z2245 43),(R Z6484 u88 88),(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨Z2986,Z7279,Z2986,Z2986⟩⟩,⟨⟨(R u14 (R u12 Z460 12) 14),Z4568,(R u14 (R u12 Z460 12) 14),(R u14 (R u12 Z460 12) 14)⟩,⟨(R u14 Z1538 14),Z5771,(R u14 Z1538 14),(R u14 Z1538 14)⟩,⟨(R u49 Z2491 49),(R Z6783 u28 28),(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨(R (R Z3184 u46 46) u64 64),(R Z7388 u16 16),(R (R Z3184 u46 46) u64 64),(R (R Z3184 u46 46) u64 64)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z5202,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1841,(R Z5965 u16 16),Z1841,Z1841⟩,⟨Z2659,(R Z6950 u94 94),Z2659,Z2659⟩,⟨Z3548,(R Z7534 u94 94),Z3548,Z3548⟩⟩,⟨⟨Z1096,Z5323,Z1096,Z1096⟩,⟨Z2049,(R (R Z6245 u16 16) u88 88),Z2049,Z2049⟩,⟨Z2819,(R Z7110 u88 88),Z2819,Z2819⟩,⟨Z3762,(R (R (R Z7684 u64 64) u88 88) u128 128),Z3762,Z3762⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3849,(R (R (R Z7767 u28 28) u64 64) u128 128),(R u65 Z24 65)⟩,⟨Z1127,Z5383,Z1127,Z1127⟩,⟨(R u72 Z2095 72),(R Z6285 u16 16),(R u72 Z2095 72),(R u72 Z2095 72)⟩,⟨(R Z2862 u64 64),(R Z7184 u16 16),(R Z2862 u64 64),(R Z2862 u64 64)⟩⟩,⟨⟨Z247,Z4298,Z247,Z247⟩,⟨Z1337,Z5508,Z1337,Z1337⟩,⟨(R u45 Z2310 45),Z6620,(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨(R u107 Z3031 107),(R Z7314 u16 16),(R u107 Z3031 107),(R u107 Z3031 107)⟩⟩,⟨⟨(R (R (R u12 (R Z590 u11 11) 12) u16 16) u28 28),Z4616,(R (R (R u12 (R Z590 u11 11) 12) u16 16) u28 28),(R (R (R u12 (R Z590 u11 11) 12) u16 16) u28 28)⟩,⟨(R (R Z1646 u16 16) u28 28),Z5802,(R (R Z1646 u16 16) u28 28),(R (R Z1646 u16 16) u28 28)⟩,⟨(R u49 Z2524 49),(R Z6825 u88 88),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3263,(R (R Z7422 u64 64) u128 128),Z3263,Z3263⟩⟩,⟨⟨Z936,Z5242,Z936,Z936⟩,⟨Z1883,Z6044,Z1883,Z1883⟩,⟨Z2679,(R Z6995 u28 28),Z2679,Z2679⟩,⟨Z3617,(R Z7599 u94 94),Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3879,Z7797,(R u1 Z43 1)⟩,⟨(R u23 Z1155 23),Z5412,(R u23 Z1155 23),(R u23 Z1155 23)⟩,⟨Z2201,Z6352,Z2201,Z2201⟩,⟨(R u49 Z2902 49),Z7209,(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R u72 Z335 72),Z4364,(R u72 Z335 72),(R u72 Z335 72)⟩,⟨(R (R u27 (R Z1384 u11 11) 27) u28 28),Z5635,(R (R u27 (R Z1384 u11 11) 27) u28 28),(R (R u27 (R Z1384 u11 11) 27) u28 28)⟩,⟨(R u109 Z2327 109),(R (R Z6698 u64 64) u128 128),(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨(R Z3100 u128 128),(R (R Z7339 u16 16) u88 88),(R Z3100 u128 128),(R Z3100 u128 128)⟩⟩,⟨⟨(R (R (R u14 Z695 14) u16 16) u46 46),Z4687,(R (R (R u14 Z695 14) u16 16) u46 46),(R (R (R u14 Z695 14) u16 16) u46 46)⟩,⟨(R u113 (R u65 Z1714 65) 113),Z5844,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u113 Z2558 113),(R (R Z6883 u64 64) u128 128),(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3434,(R (R (R Z7452 u28 28) u64 64) u128 128),Z3434,Z3434⟩⟩,⟨⟨Z999,Z5282,Z999,Z999⟩,⟨(R u38 Z1949 38),Z6112,(R u38 Z1949 38),(R u38 Z1949 38)⟩,⟨(R u38 Z2748 38),Z7022,(R u38 Z2748 38),(R u38 Z2748 38)⟩,⟨Z3672,(R (R Z7633 u28 28) u88 88),Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4203,(R (R Z7836 u64 64) u128 128),(R u1 Z91 1)⟩,⟨(R u23 Z1202 23),Z5467,(R u23 Z1202 23),(R u23 Z1202 23)⟩,⟨(R u107 Z2232 107),(R (R Z6458 u88 88) u94 94),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨Z2968,(R Z7249 u28 28),Z2968,Z2968⟩⟩,⟨⟨(R (R u72 Z404 72) u88 88),Z4460,(R (R u72 Z404 72) u88 88),(R (R u72 Z404 72) u88 88)⟩,⟨(R u93 Z1507 93),Z5651,(R u93 Z1507 93),(R u93 Z1507 93)⟩,⟨(R (R Z2456 u46 46) u64 64),(R Z6765 u16 16),(R (R Z2456 u46 46) u64 64),(R (R Z2456 u46 46) u64 64)⟩,⟨(R u109 (R u93 Z3147 93) 109),(R Z7374 u16 16),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨Z776,Z4708,Z776,Z776⟩,⟨(R u43 Z1789 43),Z5864,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨Z2636,(R (R (R Z6931 u16 16) u64 64) u128 128),Z2636,Z2636⟩,⟨Z3488,(R (R Z7502 u28 28) u88 88),Z3488,Z3488⟩⟩,⟨⟨Z1035,Z5307,Z1035,Z1035⟩,⟨Z2020,(R Z6186 u88 88),Z2020,Z2020⟩,⟨(R Z2785 u102 102),(R Z7061 u16 16),(R Z2785 u102 102),(R Z2785 u102 102)⟩,⟨Z3719,(R Z7661 u88 88),Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u72 Z173 72),Z4240,(R u72 Z173 72),(R u72 Z173 72)⟩,⟨(R u93 Z1299 93),Z5492,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u43 (R u12 Z2249 12) 43),(R (R Z6532 u64 64) u128 128),(R u43 (R u12 Z2249 12) 43),(R u43 (R u12 Z2249 12) 43)⟩,⟨Z2990,(R Z7294 u16 16),Z2990,Z2990⟩⟩,⟨⟨(R u12 Z475 12),Z4572,(R u12 Z475 12),(R u12 Z475 12)⟩,⟨(R u27 (R u23 Z1577 23) 27),Z5775,(R u27 (R u23 Z1577 23) 27),(R u27 (R u23 Z1577 23) 27)⟩,⟨(R u113 Z2506 113),(R Z6794 u88 88),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨(R (R Z3206 u94 94) u128 128),(R (R (R Z7394 u16 16) u64 64) u128 128),(R (R Z3206 u94 94) u128 128),(R (R Z3206 u94 94) u128 128)⟩⟩,⟨⟨Z905,Z5206,Z905,Z905⟩,⟨Z1849,Z5976,Z1849,Z1849⟩,⟨Z2663,Z6964,Z2663,Z2663⟩,⟨Z3557,Z7547,Z3557,Z3557⟩⟩,⟨⟨Z1100,Z5342,Z1100,Z1100⟩,⟨Z2054,(R Z6249 u16 16),Z2054,Z2054⟩,⟨Z2834,(R (R (R Z7136 u28 28) u64 64) u128 128),Z2834,Z2834⟩,⟨Z3771,(R Z7695 u28 28),Z3771,Z3771⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3860,(R Z7776 u94 94),(R u65 Z28 65)⟩,⟨(R (R Z1142 u88 88) u94 94),Z5389,(R (R Z1142 u88 88) u94 94),(R (R Z1142 u88 88) u94 94)⟩,⟨(R u45 (R u43 Z2115 43) 45),Z6296,(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,⟨Z2867,(R Z7190 u88 88),Z2867,Z2867⟩⟩,⟨⟨(R u38 (R u14 Z267 14) 38),Z4329,(R u38 (R u14 Z267 14) 38),(R u38 (R u14 Z267 14) 38)⟩,⟨Z1348,Z5613,Z1348,Z1348⟩,⟨(R u109 Z2314 109),Z6646,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R Z3047 u91 91),(R (R Z7323 u16 16) u94 94),(R Z3047 u91 91),(R Z3047 u91 91)⟩⟩,⟨⟨(R u45 (R u14 Z627 14) 45),Z4664,(R u45 (R u14 Z627 14) 45),(R u45 (R u14 Z627 14) 45)⟩,⟨(R (R (R Z1650 u16 16) u28 28) u64 64),Z5807,(R (R (R Z1650 u16 16) u28 28) u64 64),(R (R (R Z1650 u16 16) u28 28) u64 64)⟩,⟨(R u49 Z2530 49),(R Z6848 u94 94),(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3325,(R Z7427 u88 88),Z3325,Z3325⟩⟩,⟨⟨Z972,Z5246,Z972,Z972⟩,⟨Z1887,(R Z6056 u88 88),Z1887,Z1887⟩,⟨(R u49 Z2693 49),(R Z7001 u94 94),(R u49 Z2693 49),(R u49 Z2693 49)⟩,⟨Z3632,(R (R (R Z7604 u64 64) u94 94) u128 128),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3883,(R (R Z7807 u64 64) u128 128),(R u65 Z63 65)⟩,⟨(R u23 Z1159 23),Z5417,(R u23 Z1159 23),(R u23 Z1159 23)⟩,⟨Z2205,Z6372,Z2205,Z2205⟩,⟨(R u113 Z2934 113),(R (R Z7226 u64 64) u128 128),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u72 Z383 72),Z4431,(R u72 Z383 72),(R u72 Z383 72)⟩,⟨Z1452,Z5639,Z1452,Z1452⟩,⟨(R u109 Z2361 109),(R (R Z6710 u64 64) u128 128),(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨(R Z3104 u128 128),(R (R (R Z7353 u16 16) u28 28) u94 94),(R Z3104 u128 128),(R Z3104 u128 128)⟩⟩,⟨⟨(R (R Z747 u11 11) u16 16),Z4694,(R (R Z747 u11 11) u16 16),(R (R Z747 u11 11) u16 16)⟩,⟨(R u38 Z1742 38),Z5852,(R u38 Z1742 38),(R u38 Z1742 38)⟩,⟨(R u113 Z2602 113),(R Z6905 u88 88),(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3451,(R Z7456 u94 94),Z3451,Z3451⟩⟩,⟨⟨Z1008,Z5293,Z1008,Z1008⟩,⟨(R u38 Z1956 38),(R Z6124 u88 88),(R u38 Z1956 38),(R u38 Z1956 38)⟩,⟨(R u38 Z2754 38),Z7032,(R u38 Z2754 38),(R u38 Z2754 38)⟩,⟨Z3682,(R (R Z7647 u28 28) u88 88),Z3682,Z3682⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4218,(R (R Z7841 u64 64) u128 128),(R u65 Z116 65)⟩,⟨(R u23 Z1208 23),Z5471,(R u23 Z1208 23),(R u23 Z1208 23)⟩,⟨(R u107 Z2236 107),(R Z6464 u88 88),(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨Z2975,(R Z7260 u94 94),Z2975,Z2975⟩⟩,⟨⟨(R u1 Z423 1),Z4466,(R u1 Z423 1),(R u1 Z423 1)⟩,⟨(R (R u93 Z1516 93) u94 94),Z5756,(R (R u93 Z1516 93) u94 94),(R (R u93 Z1516 93) u94 94)⟩,⟨Z2476,(R Z6772 u16 16),Z2476,Z2476⟩,⟨Z3163,(R Z7379 u16 16),Z3163,Z3163⟩⟩,⟨⟨(R u72 Z823 72),Z4724,(R u72 Z823 72),(R u72 Z823 72)⟩,⟨(R u107 Z1815 107),Z5868,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨Z2645,(R Z6937 u94 94),Z2645,Z2645⟩,⟨Z3495,(R Z7506 u88 88),Z3495,Z3495⟩⟩,⟨⟨(R Z1040 u88 88),Z5311,(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨Z2034,Z6220,Z2034,Z2034⟩,⟨(R u23 Z2796 23),Z7069,(R u23 Z2796 23),(R u23 Z2796 23)⟩,⟨Z3733,(R Z7669 u88 88),Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u72 Z180 72),Z4246,(R u72 Z180 72),(R u72 Z180 72)⟩,⟨Z1313,Z5496,Z1313,Z1313⟩,⟨(R u107 Z2269 107),(R (R (R Z6565 u28 28) u64 64) u128 128),(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨Z2994,(R (R Z7298 u16 16) u94 94),Z2994,Z2994⟩⟩,⟨⟨(R (R Z506 u76 76) u78 78),Z4580,(R (R Z506 u76 76) u78 78),(R (R Z506 u76 76) u78 78)⟩,⟨(R u23 Z1581 23),Z5779,(R u23 Z1581 23),(R u23 Z1581 23)⟩,⟨(R u113 Z2510 113),(R Z6806 u88 88),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨(R (R Z3210 u94 94) u128 128),(R Z7399 u88 88),(R (R Z3210 u94 94) u128 128),(R (R Z3210 u94 94) u128 128)⟩⟩,⟨⟨Z920,Z5213,Z920,Z920⟩,⟨Z1858,(R Z5994 u94 94),Z1858,Z1858⟩,⟨Z2667,(R (R Z6970 u64 64) u128 128),Z2667,Z2667⟩,⟨Z3564,(R (R Z7566 u64 64) u128 128),Z3564,Z3564⟩⟩,⟨⟨Z1104,Z5348,Z1104,Z1104⟩,⟨(R u38 Z2061 38),(R (R Z6260 u16 16) u94 94),(R u38 Z2061 38),(R u38 Z2061 38)⟩,⟨(R Z2838 u87 87),(R (R Z7151 u64 64) u128 128),(R Z2838 u87 87),(R Z2838 u87 87)⟩,⟨Z3800,(R (R Z7732 u64 64) u128 128),Z3800,Z3800⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3864,(R Z7782 u94 94),(R u65 Z32 65)⟩,⟨(R Z1146 u94 94),Z5403,(R Z1146 u94 94),(R Z1146 u94 94)⟩,⟨(R u109 (R u107 Z2141 107) 109),(R Z6314 u94 94),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨(R Z2887 u128 128),Z7195,(R Z2887 u128 128),(R Z2887 u128 128)⟩⟩,⟨⟨Z300,Z4334,Z300,Z300⟩,⟨(R Z1355 u94 94),Z5619,(R Z1355 u94 94),(R Z1355 u94 94)⟩,⟨(R u109 Z2319 109),(R (R Z6669 u64 64) u128 128),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R Z3076 u28 28),(R Z7329 u16 16),(R Z3076 u28 28),(R Z3076 u28 28)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4674,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R (R (R Z1673 u88 88) u94 94) u128 128),Z5813,(R (R (R Z1673 u88 88) u94 94) u128 128),(R (R (R Z1673 u88 88) u94 94) u128 128)⟩,⟨(R u113 Z2550 113),(R (R (R Z6855 u64 64) u94 94) u128 128),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3339,(R (R (R Z7433 u64 64) u88 88) u128 128),Z3339,Z3339⟩⟩,⟨⟨(R Z986 u91 91),Z5272,(R Z986 u91 91),(R Z986 u91 91)⟩,⟨(R u45 (R u38 Z1892 38) 45),(R Z6068 u94 94),(R u45 (R u38 Z1892 38) 45),(R u45 (R u38 Z1892 38) 45)⟩,⟨(R u113 Z2714 113),(R Z7007 u94 94),(R u113 Z2714 113),(R u113 Z2714 113)⟩,⟨Z3641,(R (R Z7617 u64 64) u128 128),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4189,Z7818,(R u65 Z67 65)⟩,⟨(R u23 Z1164 23),Z5437,(R u23 Z1164 23),(R u23 Z1164 23)⟩,⟨(R u43 Z2217 43),(R Z6416 u94 94),(R u43 Z2217 43),(R u43 Z2217 43)⟩,⟨Z2947,(R Z7232 u88 88),Z2947,Z2947⟩⟩,⟨⟨(R u72 Z390 72),Z4446,(R u72 Z390 72),(R u72 Z390 72)⟩,⟨(R Z1461 u91 91),Z5643,(R Z1461 u91 91),(R Z1461 u91 91)⟩,⟨(R u45 (R u43 Z2393 43) 45),(R Z6721 u28 28),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨(R u45 Z3117 45),(R (R Z7358 u16 16) u28 28),(R u45 Z3117 45),(R u45 Z3117 45)⟩⟩,⟨⟨Z755,Z4700,Z755,Z755⟩,⟨Z1773,Z5856,Z1773,Z1773⟩,⟨(R u113 Z2612 113),(R (R Z6916 u64 64) u128 128),(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3456,Z7474,Z3456,Z3456⟩⟩,⟨⟨Z1018,Z5299,Z1018,Z1018⟩,⟨(R (R u38 Z1965 38) u46 46),Z6156,(R (R u38 Z1965 38) u46 46),(R (R u38 Z1965 38) u46 46)⟩,⟨Z2769,Z7038,Z2769,Z2769⟩,⟨Z3688,(R (R Z7653 u88 88) u94 94),Z3688,Z3688⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4230,(R (R Z7850 u64 64) u128 128),(R u65 Z128 65)⟩,⟨Z1216,Z5476,Z1216,Z1216⟩,⟨(R u107 Z2241 107),(R Z6472 u88 88),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z2982,Z7267,Z2982,Z2982⟩⟩,⟨⟨(R u65 Z446 65),Z4564,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1532,Z5760,Z1532,Z1532⟩,⟨(R Z2484 u128 128),(R (R (R Z6778 u16 16) u64 64) u128 128),(R Z2484 u128 128),(R Z2484 u128 128)⟩,⟨(R (R Z3179 u46 46) u64 64),(R Z7384 u16 16),(R (R Z3179 u46 46) u64 64),(R (R Z3179 u46 46) u64 64)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z5195,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u107 Z1828 107),Z5872,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨Z2650,Z6942,Z2650,Z2650⟩,⟨Z3539,(R Z7525 u28 28),Z3539,Z3539⟩⟩,⟨⟨(R u93 Z1076 93),Z5318,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z2044,(R (R Z6232 u64 64) u128 128),Z2044,Z2044⟩,⟨(R u23 Z2807 23),(R Z7098 u94 94),(R u23 Z2807 23),(R u23 Z2807 23)⟩,⟨Z3758,(R (R (R Z7677 u64 64) u88 88) u128 128),Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4254,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1317,Z5500,Z1317,Z1317⟩,⟨(R u107 Z2274 107),(R Z6574 u94 94),(R u107 Z2274 107),(R u107 Z2274 107)⟩,⟨Z2998,(R Z7302 u16 16),Z2998,Z2998⟩⟩,⟨⟨(R (R Z511 u76 76) u78 78),Z4584,(R (R Z511 u76 76) u78 78),(R (R Z511 u76 76) u78 78)⟩,⟨(R u27 Z1591 27),Z5783,(R u27 Z1591 27),(R u27 Z1591 27)⟩,⟨(R u113 Z2515 113),Z6813,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨(R Z3235 u64 64),Z7406,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨Z924,Z5218,Z924,Z924⟩,⟨Z1863,Z6030,Z1863,Z1863⟩,⟨Z2671,(R Z6975 u88 88),Z2671,Z2671⟩,⟨Z3578,(R Z7572 u88 88),Z3578,Z3578⟩⟩,⟨⟨Z1108,Z5373,Z1108,Z1108⟩,⟨Z2081,(R Z6266 u16 16),Z2081,Z2081⟩,⟨Z2844,(R Z7173 u16 16),Z2844,Z2844⟩,⟨Z3828,(R (R (R Z7747 u28 28) u64 64) u128 128),Z3828,Z3828⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3843,(R Z7756 u28 28),(R u65 Z21 65)⟩,⟨Z1113,Z5379,Z1113,Z1113⟩,⟨Z2092,(R Z6280 u16 16),Z2092,Z2092⟩,⟨Z2856,(R (R Z7179 u16 16) u94 94),Z2856,Z2856⟩⟩,⟨⟨(R u65 Z237 65),Z4288,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R Z1330 u28 28),Z5505,(R Z1330 u28 28),(R Z1330 u28 28)⟩,⟨(R u45 Z2307 45),(R Z6594 u94 94),(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨(R u43 (R u27 Z3018 27) 43),(R (R Z7310 u16 16) u28 28),(R u43 (R u27 Z3018 27) 43),(R u43 (R u27 Z3018 27) 43)⟩⟩,⟨⟨(R (R u12 (R Z587 u11 11) 12) u16 16),Z4604,(R (R u12 (R Z587 u11 11) 12) u16 16),(R (R u12 (R Z587 u11 11) 12) u16 16)⟩,⟨(R u93 Z1614 93),Z5788,(R u93 Z1614 93),(R u93 Z1614 93)⟩,⟨(R u113 Z2521 113),(R Z6822 u88 88),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨(R Z3260 u128 128),Z7417,(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩,⟨⟨Z932,Z5238,Z932,Z932⟩,⟨Z1876,(R Z6038 u16 16),Z1876,Z1876⟩,⟨Z2676,(R (R (R Z6981 u64 64) u88 88) u128 128),Z2676,Z2676⟩,⟨Z3614,(R (R (R Z7596 u28 28) u64 64) u128 128),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3875,(R (R (R Z7793 u64 64) u94 94) u128 128),(R u1 Z38 1)⟩,⟨(R u23 Z1152 23),Z5409,(R u23 Z1152 23),(R u23 Z1152 23)⟩,⟨(R Z2178 u46 46),Z6332,(R Z2178 u46 46),(R Z2178 u46 46)⟩,⟨(R (R Z2892 u88 88) u128 128),(R Z7203 u88 88),(R (R Z2892 u88 88) u128 128),(R (R Z2892 u88 88) u128 128)⟩⟩,⟨⟨(R u72 Z330 72),Z4352,(R u72 Z330 72),(R u72 Z330 72)⟩,⟨(R (R u27 (R Z1381 u11 11) 27) u28 28),Z5632,(R (R u27 (R Z1381 u11 11) 27) u28 28),(R (R u27 (R Z1381 u11 11) 27) u28 28)⟩,⟨(R u109 Z2324 109),Z6692,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3094,(R (R Z7336 u16 16) u88 88),Z3094,Z3094⟩⟩,⟨⟨(R u14 Z688 14),Z4684,(R u14 Z688 14),(R u14 Z688 14)⟩,⟨(R u49 (R u1 Z1688 1) 49),Z5841,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u113 Z2555 113),(R (R Z6873 u64 64) u128 128),(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3359,(R (R Z7444 u28 28) u94 94),Z3359,Z3359⟩⟩,⟨⟨Z993,Z5279,Z993,Z993⟩,⟨(R u109 Z1931 109),(R (R Z6098 u64 64) u128 128),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R u113 Z2726 113),Z7016,(R u113 Z2726 113),(R u113 Z2726 113)⟩,⟨Z3654,(R (R Z7629 u64 64) u128 128),Z3654,Z3654⟩⟩⟩,⟨⟨⟨Z87,Z4196,(R (R Z7829 u64 64) u128 128),Z87⟩,⟨(R u23 Z1169 23),Z5442,(R u23 Z1169 23),(R u23 Z1169 23)⟩,⟨(R u107 Z2228 107),(R (R Z6448 u64 64) u128 128),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z2962,Z7246,Z2962,Z2962⟩⟩,⟨⟨(R u72 Z401 72),Z4451,(R u72 Z401 72),(R u72 Z401 72)⟩,⟨(R u93 Z1503 93),Z5648,(R u93 Z1503 93),(R u93 Z1503 93)⟩,⟨(R u109 (R u107 Z2420 107) 109),Z6749,(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,⟨(R u109 (R u93 Z3141 93) 109),(R (R (R (R Z7369 u16 16) u64 64) u94 94) u128 128),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨Z773,Z4705,Z773,Z773⟩,⟨Z1781,Z5861,Z1781,Z1781⟩,⟨Z2626,(R (R Z6923 u16 16) u94 94),Z2626,Z2626⟩,⟨Z3464,(R Z7489 u88 88),Z3464,Z3464⟩⟩,⟨⟨Z1029,Z5304,Z1029,Z1029⟩,⟨Z2006,(R Z6170 u16 16),Z2006,Z2006⟩,⟨(R Z2781 u102 102),(R Z7053 u16 16),(R Z2781 u102 102),(R Z2781 u102 102)⟩,⟨Z3713,(R (R Z7658 u88 88) u94 94),Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u12 Z155 12),Z4236,(R u12 Z155 12),(R u12 Z155 12)⟩,⟨(R Z1279 u29 29),Z5489,(R Z1279 u29 29),(R Z1279 u29 29)⟩,⟨(R u43 (R u12 Z2246 12) 43),(R Z6486 u88 88),(R u43 (R u12 Z2246 12) 43),(R u43 (R u12 Z2246 12) 43)⟩,⟨Z2987,(R (R Z7282 u64 64) u128 128),Z2987,Z2987⟩⟩,⟨⟨(R u14 (R u12 Z470 12) 14),Z4569,(R u14 (R u12 Z470 12) 14),(R u14 (R u12 Z470 12) 14)⟩,⟨(R u14 Z1539 14),Z5772,(R u14 Z1539 14),(R u14 Z1539 14)⟩,⟨(R u49 Z2492 49),(R Z6784 u94 94),(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3189,(R Z7389 u16 16),Z3189,Z3189⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z5203,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1843,(R Z5967 u16 16),Z1843,Z1843⟩,⟨Z2660,(R Z6959 u88 88),Z2660,Z2660⟩,⟨Z3550,(R (R (R Z7538 u64 64) u94 94) u128 128),Z3550,Z3550⟩⟩,⟨⟨Z1097,Z5324,Z1097,Z1097⟩,⟨(R u38 Z2050 38),(R (R Z6246 u16 16) u88 88),(R u38 Z2050 38),(R u38 Z2050 38)⟩,⟨Z2821,(R (R (R Z7117 u64 64) u88 88) u128 128),Z2821,Z2821⟩,⟨Z3763,(R (R (R Z7686 u64 64) u88 88) u128 128),Z3763,Z3763⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3854,(R (R (R Z7768 u28 28) u64 64) u128 128),(R u65 Z25 65)⟩,⟨Z1128,Z5384,Z1128,Z1128⟩,⟨(R Z2096 u102 102),(R Z6286 u16 16),(R Z2096 u102 102),(R Z2096 u102 102)⟩,⟨(R Z2864 u64 64),(R Z7185 u16 16),(R Z2864 u64 64),(R Z2864 u64 64)⟩⟩,⟨⟨(R u14 Z255 14),Z4300,(R u14 Z255 14),(R u14 Z255 14)⟩,⟨Z1341,Z5610,Z1341,Z1341⟩,⟨(R u45 Z2311 45),(R (R Z6628 u64 64) u128 128),(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨(R u107 Z3033 107),(R Z7317 u16 16),(R u107 Z3033 107),(R u107 Z3033 107)⟩⟩,⟨⟨Z618,Z4620,Z618,Z618⟩,⟨(R (R Z1647 u28 28) u64 64),Z5803,(R (R Z1647 u28 28) u64 64),(R (R Z1647 u28 28) u64 64)⟩,⟨(R u49 Z2526 49),(R (R (R Z6828 u64 64) u88 88) u128 128),(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3317,(R (R Z7424 u28 28) u88 88),Z3317,Z3317⟩⟩,⟨⟨(R u27 (R u23 Z941 23) 27),Z5243,(R u27 (R u23 Z941 23) 27),(R u27 (R u23 Z941 23) 27)⟩,⟨Z1884,Z6046,Z1884,Z1884⟩,⟨Z2680,(R Z6997 u28 28),Z2680,Z2680⟩,⟨Z3618,(R Z7600 u94 94),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3880,Z7798,(R u1 Z44 1)⟩,⟨(R u23 Z1156 23),Z5413,(R u23 Z1156 23),(R u23 Z1156 23)⟩,⟨Z2202,(R Z6354 u88 88),Z2202,Z2202⟩,⟨(R u113 Z2921 113),(R (R Z7214 u64 64) u128 128),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R Z352 u87 87),Z4366,(R Z352 u87 87),(R Z352 u87 87)⟩,⟨(R (R u27 (R Z1385 u11 11) 27) u28 28),Z5636,(R (R u27 (R Z1385 u11 11) 27) u28 28),(R (R u27 (R Z1385 u11 11) 27) u28 28)⟩,⟨(R u109 Z2328 109),(R (R Z6700 u64 64) u128 128),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R Z3101 u128 128),(R (R Z7340 u16 16) u88 88),(R Z3101 u128 128),(R Z3101 u128 128)⟩⟩,⟨⟨(R (R (R u14 Z697 14) u16 16) u46 46),Z4688,(R (R (R u14 Z697 14) u16 16) u46 46),(R (R (R u14 Z697 14) u16 16) u46 46)⟩,⟨(R u113 (R u65 Z1720 65) 113),Z5845,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u49 Z2578 49),(R Z6891 u28 28),(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3436,(R Z7453 u94 94),Z3436,Z3436⟩⟩,⟨⟨Z1001,Z5283,Z1001,Z1001⟩,⟨(R u38 Z1950 38),Z6116,(R u38 Z1950 38),(R u38 Z1950 38)⟩,⟨Z2749,(R (R Z7026 u64 64) u128 128),Z2749,Z2749⟩,⟨Z3675,(R (R (R Z7642 u64 64) u88 88) u128 128),Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4204,Z7837,(R u1 Z92 1)⟩,⟨(R u23 Z1203 23),Z5468,(R u23 Z1203 23),(R u23 Z1203 23)⟩,⟨(R u107 Z2233 107),(R (R Z6460 u88 88) u94 94),(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z2970,(R Z7251 u28 28),Z2970,Z2970⟩⟩,⟨⟨(R (R u72 Z405 72) u88 88),Z4461,(R (R u72 Z405 72) u88 88),(R (R u72 Z405 72) u88 88)⟩,⟨(R (R u93 Z1513 93) u94 94),Z5652,(R (R u93 Z1513 93) u94 94),(R (R u93 Z1513 93) u94 94)⟩,⟨(R (R Z2457 u16 16) u46 46),(R Z6766 u16 16),(R (R Z2457 u16 16) u46 46),(R (R Z2457 u16 16) u46 46)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R Z7375 u16 16),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R u72 Z811 72),Z4712,(R u72 Z811 72),(R u72 Z811 72)⟩,⟨(R u43 Z1792 43),Z5865,(R u43 Z1792 43),(R u43 Z1792 43)⟩,⟨Z2637,Z6932,Z2637,Z2637⟩,⟨Z3489,(R (R Z7503 u88 88) u94 94),Z3489,Z3489⟩⟩,⟨⟨(R Z1036 u88 88),Z5308,(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨Z2021,(R Z6188 u88 88),Z2021,Z2021⟩,⟨(R Z2786 u102 102),(R Z7063 u16 16),(R Z2786 u102 102),(R Z2786 u102 102)⟩,⟨Z3721,(R (R (R Z7666 u64 64) u88 88) u128 128),Z3721,Z3721⟩⟩⟩,⟨⟨⟨(R u72 Z174 72),Z4242,(R u72 Z174 72),(R u72 Z174 72)⟩,⟨(R Z1304 u91 91),Z5493,(R Z1304 u91 91),(R Z1304 u91 91)⟩,⟨(R u43 Z2250 43),(R Z6542 u28 28),(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨Z2991,(R (R Z7295 u16 16) u88 88),Z2991,Z2991⟩⟩,⟨⟨(R u14 Z478 14),Z4573,(R u14 Z478 14),(R u14 Z478 14)⟩,⟨(R u27 Z1578 27),Z5776,(R u27 Z1578 27),(R u27 Z1578 27)⟩,⟨(R u113 Z2507 113),(R Z6796 u28 28),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨(R (R Z3207 u94 94) u128 128),(R (R (R Z7396 u16 16) u64 64) u128 128),(R (R Z3207 u94 94) u128 128),(R (R Z3207 u94 94) u128 128)⟩⟩,⟨⟨Z906,Z5207,Z906,Z906⟩,⟨Z1850,Z5980,Z1850,Z1850⟩,⟨Z2664,Z6966,Z2664,Z2664⟩,⟨Z3559,Z7552,Z3559,Z3559⟩⟩,⟨⟨Z1101,Z5343,Z1101,Z1101⟩,⟨Z2055,(R (R Z6253 u16 16) u28 28),Z2055,Z2055⟩,⟨(R Z2835 u87 87),(R Z7137 u94 94),(R Z2835 u87 87),(R Z2835 u87 87)⟩,⟨Z3773,(R Z7703 u94 94),Z3773,Z3773⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3861,(R Z7777 u94 94),(R u65 Z29 65)⟩,⟨(R (R Z1143 u88 88) u94 94),Z5399,(R (R Z1143 u88 88) u94 94),(R (R Z1143 u88 88) u94 94)⟩,⟨(R u109 (R u107 Z2129 107) 109),Z6300,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨Z2869,Z7191,Z2869,Z2869⟩⟩,⟨⟨(R u72 Z276 72),Z4330,(R u72 Z276 72),(R u72 Z276 72)⟩,⟨Z1349,Z5614,Z1349,Z1349⟩,⟨(R u109 Z2315 109),(R (R Z6650 u64 64) u128 128),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3052,(R Z7324 u16 16),Z3052,Z3052⟩⟩,⟨⟨(R u109 Z657 109),Z4668,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨(R (R (R Z1651 u16 16) u28 28) u64 64),Z5809,(R (R (R Z1651 u16 16) u28 28) u64 64),(R (R (R Z1651 u16 16) u28 28) u64 64)⟩,⟨(R u49 Z2531 49),(R Z6849 u94 94),(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3327,(R Z7428 u88 88),Z3327,Z3327⟩⟩,⟨⟨(R (R Z983 u87 87) u91 91),Z5268,(R (R Z983 u87 87) u91 91),(R (R Z983 u87 87) u91 91)⟩,⟨Z1888,(R Z6061 u28 28),Z1888,Z1888⟩,⟨(R u113 Z2708 113),(R Z7002 u94 94),(R u113 Z2708 113),(R u113 Z2708 113)⟩,⟨Z3633,(R (R Z7611 u64 64) u128 128),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3884,(R (R Z7811 u64 64) u128 128),(R u65 Z64 65)⟩,⟨(R u23 Z1160 23),Z5433,(R u23 Z1160 23),(R u23 Z1160 23)⟩,⟨Z2206,Z6384,Z2206,Z2206⟩,⟨(R u113 Z2937 113),(R (R Z7228 u28 28) u88 88),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R u72 Z384 72),Z4432,(R u72 Z384 72),(R u72 Z384 72)⟩,⟨Z1454,Z5640,Z1454,Z1454⟩,⟨(R (R Z2381 u78 78) u102 102),(R (R Z6712 u64 64) u128 128),(R (R Z2381 u78 78) u102 102),(R (R Z2381 u78 78) u102 102)⟩,⟨Z3105,(R (R Z7354 u16 16) u28 28),Z3105,Z3105⟩⟩,⟨⟨(R (R Z749 u11 11) u16 16),Z4695,(R (R Z749 u11 11) u16 16),(R (R Z749 u11 11) u16 16)⟩,⟨Z1755,Z5853,Z1755,Z1755⟩,⟨(R u113 Z2603 113),(R Z6908 u94 94),(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3452,(R Z7457 u94 94),Z3452,Z3452⟩⟩,⟨⟨(R Z1011 u28 28),Z5294,(R Z1011 u28 28),(R Z1011 u28 28)⟩,⟨(R u38 Z1959 38),Z6140,(R u38 Z1959 38),(R u38 Z1959 38)⟩,⟨Z2756,(R (R Z7033 u64 64) u128 128),Z2756,Z2756⟩,⟨Z3683,(R (R Z7648 u28 28) u88 88),Z3683,Z3683⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4220,(R (R Z7842 u64 64) u128 128),(R u65 Z117 65)⟩,⟨(R u23 Z1210 23),Z5472,(R u23 Z1210 23),(R u23 Z1210 23)⟩,⟨(R u107 Z2238 107),(R Z6466 u88 88),(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨Z2976,(R Z7261 u94 94),Z2976,Z2976⟩⟩,⟨⟨(R u65 Z434 65),Z4467,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R (R u93 Z1517 93) u94 94),Z5757,(R (R u93 Z1517 93) u94 94),(R (R u93 Z1517 93) u94 94)⟩,⟨Z2479,(R Z6773 u16 16),Z2479,Z2479⟩,⟨Z3165,(R Z7381 u16 16),Z3165,Z3165⟩⟩,⟨⟨(R (R Z826 u76 76) u78 78),Z4728,(R (R Z826 u76 76) u78 78),(R (R Z826 u76 76) u78 78)⟩,⟨(R u107 Z1818 107),Z5869,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨Z2646,Z6938,Z2646,Z2646⟩,⟨Z3496,(R Z7507 u88 88),Z3496,Z3496⟩⟩,⟨⟨(R Z1041 u88 88),Z5312,(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨Z2038,Z6222,Z2038,Z2038⟩,⟨(R u23 Z2797 23),(R Z7070 u88 88),(R u23 Z2797 23),(R u23 Z2797 23)⟩,⟨Z3735,(R (R (R Z7672 u64 64) u88 88) u128 128),Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u72 Z186 72),Z4247,(R u72 Z186 72),(R u72 Z186 72)⟩,⟨Z1314,Z5497,Z1314,Z1314⟩,⟨(R u107 Z2270 107),(R (R (R Z6566 u28 28) u64 64) u128 128),(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨Z2995,(R Z7299 u16 16),Z2995,Z2995⟩⟩,⟨⟨(R (R Z507 u76 76) u78 78),Z4581,(R (R Z507 u76 76) u78 78),(R (R Z507 u76 76) u78 78)⟩,⟨Z1582,Z5780,Z1582,Z1582⟩,⟨(R u113 Z2511 113),(R Z6809 u94 94),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3211,(R Z7401 u28 28),Z3211,Z3211⟩⟩,⟨⟨Z921,Z5215,Z921,Z921⟩,⟨Z1859,Z6016,Z1859,Z1859⟩,⟨Z2668,(R (R Z6972 u28 28) u88 88),Z2668,Z2668⟩,⟨Z3572,(R (R Z7568 u28 28) u88 88),Z3572,Z3572⟩⟩,⟨⟨Z1105,Z5349,Z1105,Z1105⟩,⟨(R u38 Z2063 38),(R Z6261 u16 16),(R u38 Z2063 38),(R u38 Z2063 38)⟩,⟨(R Z2839 u87 87),(R (R Z7169 u64 64) u128 128),(R Z2839 u87 87),(R Z2839 u87 87)⟩,⟨Z3816,(R (R Z7737 u28 28) u94 94),Z3816,Z3816⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),Z3866,(R Z7783 u94 94),(R u65 Z34 65)⟩,⟨(R (R Z1147 u88 88) u94 94),Z5404,(R (R Z1147 u88 88) u94 94),(R (R Z1147 u88 88) u94 94)⟩,⟨Z2155,(R Z6316 u94 94),Z2155,Z2155⟩,⟨(R (R Z2888 u88 88) u128 128),Z7196,(R (R Z2888 u88 88) u128 128),(R (R Z2888 u88 88) u128 128)⟩⟩,⟨⟨(R u23 Z314 23),Z4336,(R u23 Z314 23),(R u23 Z314 23)⟩,⟨(R Z1356 u94 94),Z5620,(R Z1356 u94 94),(R Z1356 u94 94)⟩,⟨(R u109 Z2320 109),Z6676,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R (R Z3077 u28 28) u64 64),(R (R (R Z7331 u16 16) u64 64) u128 128),(R (R Z3077 u28 28) u64 64),(R (R Z3077 u28 28) u64 64)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4675,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R (R Z1674 u94 94) u128 128),Z5816,(R (R Z1674 u94 94) u128 128),(R (R Z1674 u94 94) u128 128)⟩,⟨(R u113 Z2551 113),Z6856,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3351,(R Z7434 u28 28),Z3351,Z3351⟩⟩,⟨⟨(R (R Z988 u87 87) u91 91),Z5273,(R (R Z988 u87 87) u91 91),(R (R Z988 u87 87) u91 91)⟩,⟨(R u45 (R u38 Z1898 38) 45),Z6074,(R u45 (R u38 Z1898 38) 45),(R u45 (R u38 Z1898 38) 45)⟩,⟨(R u113 Z2718 113),(R (R (R Z7008 u64 64) u94 94) u128 128),(R u113 Z2718 113),(R u113 Z2718 113)⟩,⟨Z3642,Z7618,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4191,Z7820,(R u65 Z68 65)⟩,⟨(R u23 Z1165 23),Z5438,(R u23 Z1165 23),(R u23 Z1165 23)⟩,⟨(R u43 Z2222 43),Z6424,(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨Z2953,(R Z7234 u88 88),Z2953,Z2953⟩⟩,⟨⟨(R u72 Z392 72),Z4447,(R u72 Z392 72),(R u72 Z392 72)⟩,⟨(R (R Z1462 u76 76) u91 91),Z5644,(R (R Z1462 u76 76) u91 91),(R (R Z1462 u76 76) u91 91)⟩,⟨(R u45 (R u43 Z2394 43) 45),Z6725,(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,⟨(R u45 Z3119 45),(R (R (R (R Z7361 u16 16) u28 28) u64 64) u128 128),(R u45 Z3119 45),(R u45 Z3119 45)⟩⟩,⟨⟨Z756,Z4701,Z756,Z756⟩,⟨Z1777,Z5857,Z1777,Z1777⟩,⟨(R u113 Z2613 113),(R Z6917 u16 16),(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3458,Z7475,Z3458,Z3458⟩⟩,⟨⟨Z1019,Z5300,Z1019,Z1019⟩,⟨(R (R u38 Z1967 38) u46 46),Z6160,(R (R u38 Z1967 38) u46 46),(R (R u38 Z1967 38) u46 46)⟩,⟨Z2771,(R Z7041 u88 88),Z2771,Z2771⟩,⟨Z3707,(R (R Z7654 u88 88) u94 94),Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4232,(R (R Z7851 u64 64) u128 128),(R u65 Z130 65)⟩,⟨Z1219,Z5477,Z1219,Z1219⟩,⟨Z2242,(R Z6476 u88 88),Z2242,Z2242⟩,⟨Z2983,(R (R Z7271 u64 64) u128 128),Z2983,Z2983⟩⟩,⟨⟨(R u65 Z449 65),Z4565,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u14 Z1533 14),Z5768,(R u14 Z1533 14),(R u14 Z1533 14)⟩,⟨(R Z2485 u128 128),Z6779,(R Z2485 u128 128),(R Z2485 u128 128)⟩,⟨(R (R Z3181 u46 46) u64 64),(R Z7385 u16 16),(R (R Z3181 u46 46) u64 64),(R (R Z3181 u46 46) u64 64)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z5198,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1833,Z5882,Z1833,Z1833⟩,⟨Z2651,(R (R Z6945 u64 64) u128 128),Z2651,Z2651⟩,⟨Z3540,(R Z7526 u28 28),Z3540,Z3540⟩⟩,⟨⟨(R u93 Z1077 93),Z5320,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z2046,(R Z6236 u16 16),Z2046,Z2046⟩,⟨Z2815,Z7099,Z2815,Z2815⟩,⟨Z3759,(R Z7678 u88 88),Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4256,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1324,Z5501,Z1324,Z1324⟩,⟨(R u107 Z2276 107),(R Z6582 u94 94),(R u107 Z2276 107),(R u107 Z2276 107)⟩,⟨Z2999,(R Z7303 u16 16),Z2999,Z2999⟩⟩,⟨⟨(R u107 Z551 107),Z4586,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R u23 Z1592 23),Z5784,(R u23 Z1592 23),(R u23 Z1592 23)⟩,⟨(R u113 Z2516 113),(R (R Z6817 u64 64) u128 128),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨(R Z3236 u64 64),(R (R Z7410 u64 64) u128 128),(R Z3236 u64 64),(R Z3236 u64 64)⟩⟩,⟨⟨Z926,Z5219,Z926,Z926⟩,⟨Z1864,Z6032,Z1864,Z1864⟩,⟨Z2672,(R Z6976 u88 88),Z2672,Z2672⟩,⟨Z3579,(R Z7573 u88 88),Z3579,Z3579⟩⟩,⟨⟨Z1109,Z5375,Z1109,Z1109⟩,⟨(R u72 Z2082 72),(R Z6267 u16 16),(R u72 Z2082 72),(R u72 Z2082 72)⟩,⟨Z2846,(R Z7174 u16 16),Z2846,Z2846⟩,⟨Z3829,(R Z7748 u28 28),Z3829,Z3829⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38799 ok38799)
