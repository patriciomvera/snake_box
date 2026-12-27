import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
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
private def s35788 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3195205) (lf 57349) (lf 57349)) (node (lf 10671579283) (lf 9371864802941729341456) (lf 10671579283) (lf 10671579283)) (node (lf 140200686117023) (lf 15973638254) (lf 140200686117023) (lf 140200686117023)) (node (lf 942183) (lf 104465416306736) (lf 942183) (lf 942183))) (node (node (lf 110511187370119) (lf 3539321) (lf 110511187370119) (lf 110511187370119)) (node (lf 3288653833) (lf 918821190502694940) (lf 3288653833) (lf 3288653833)) (node (lf 13490512007) (lf 936836692819181580) (lf 13490512007) (lf 13490512007)) (node (lf 16040943819) (lf 1099005866386817104) (lf 16040943819) (lf 16040943819))) (node (node (lf 10671497359) (lf 113262784528412) (lf 10671497359) (lf 10671497359)) (node (lf 16040419471) (lf 7527172388865490616350) (lf 16040419471) (lf 16040419471)) (node (lf 130306155323533) (lf 1153018271562596372) (lf 130306155323533) (lf 130306155323533)) (lf 17114783987)) (node (node (lf 83418980732527781374738436) (lf 1144026463994478659) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 1098977826827436180) (lf 9371873833230728282170) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 729111) (lf 1044926384021225508) (lf 729111) (lf 729111)) (lf 3293453))) (node (node (node (lf 1335443) (lf 3457357) (lf 1335443) (lf 1335443)) (node (lf 10551960982613777367054) (lf 6862900447727854010392) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 1441187619047669808) (lf 78074452492296) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 1990819) (lf 101167015591986) (lf 1990819) (lf 1990819))) (node (node (lf 9597722763) (lf 878288798419763216) (lf 9597722763) (lf 9597722763)) (node (lf 15772000427) (lf 927840484519739420) (lf 15772000427) (lf 15772000427)) (node (lf 128107132035271) (lf 7231916387398939181068) (lf 128107132035271) (lf 128107132035271)) (lf 1957999)) (node (node (lf 44531361898505) (lf 918823944785068062) (lf 44531361898505) (lf 44531361898505)) (node (lf 4362477613) (lf 7379535393577343860780) (lf 4362477613) (lf 4362477613)) (node (lf 131405532717199) (lf 140753058824212) (lf 131405532717199) (lf 131405532717199)) (lf 2056427)) (node (node (lf 1677910035) (lf 9371630615761105649680) (lf 1677910035) (lf 1677910035)) (node (lf 855785096216887446) (lf 9371900862525073948744) (lf 855785096216887446) (lf 855785096216887446)) (node (lf 1630359) (lf 129753378816036) (lf 1630359) (lf 1630359)) (lf 3408153))) (node (node (node (lf 13221568645) (lf 3359063) (lf 13221568645) (lf 13221568645)) (node (lf 12953329817) (lf 7084360455804573614104) (lf 12953329817) (lf 12953329817)) (node (lf 565315) (lf 6789194527430081380360) (lf 565315) (lf 565315)) (node (lf 16443547845) (lf 140753059119160) (lf 16443547845) (lf 16443547845))) (node (node (lf 42334217805837) (lf 954870333050617872) (lf 42334217805837) (lf 42334217805837)) (node (lf 59926403915789) (lf 927853678659469340) (lf 59926403915789) (lf 59926403915789)) (node (lf 8560262142083443753096) (lf 1153025967607234572) (lf 8560262142083443753096) (lf 8560262142083443753096)) (lf 7449747505)) (node (node (lf 97317584773263) (lf 864793393975787578) (lf 97317584773263) (lf 97317584773263)) (node (lf 12148170899) (lf 9371873825534146887724) (lf 12148170899) (lf 12148170899)) (node (lf 5436416017) (lf 936845490254381104) (lf 5436416017) (lf 5436416017)) (lf 2089087)) (node (node (lf 31337759285257) (lf 7822131135164449013776) (lf 31337759285257) (lf 31337759285257)) (node (lf 466969) (lf 14161133582) (lf 466969) (lf 466969)) (node (lf 761931) (lf 101166210285606) (lf 761931) (lf 761931)) (lf 3522847))) (node (node (node (lf 10134610055) (lf 3375473) (lf 10134610055) (lf 10134610055)) (node (lf 125906229502117) (lf 9371810764144247308312) (lf 125906229502117) (lf 125906229502117)) (node (lf 125907571875973) (lf 1044949471886704648) (lf 125907571875973) (lf 125907571875973)) (node (lf 128108541542600) (lf 17181573200) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 918828891648401546) (lf 927848735823216664) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 1062944631225090188) (lf 7379508364282998194206) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 44535388872717) (lf 114358739402766) (lf 44535388872717) (lf 44535388872717)) (lf 7852679253)) (node (node (lf 7674638256168252850312) (lf 918841539252813888) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 64325255864357) (lf 7822347327737772490804) (lf 64325255864357) (lf 64325255864357)) (node (lf 1728707) (lf 16375873652) (lf 1728707) (lf 1728707)) (lf 2105537)) (node (node (lf 119309428007061) (lf 7084387473004291375120) (lf 119309428007061) (lf 119309428007061)) (node (lf 1126004372998078634) (lf 14161330214) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 6241820749) (lf 97867943788586) (lf 6241820749) (lf 6241820749)) (lf 3309875)))) (node (node (node (node (lf 1106053) (lf 3342661) (lf 1106053) (lf 1106053)) (node (lf 12550627467) (lf 711652306021744664) (lf 12550627467) (lf 12550627467)) (node (lf 12819325087) (lf 1062965523690389572) (lf 12819325087) (lf 12819325087)) (node (lf 1925349) (lf 129754184122416) (lf 1925349) (lf 1925349))) (node (node (lf 110511187435657) (lf 3359103) (lf 110511187435657) (lf 110511187435657)) (node (lf 3825508361) (lf 810742494416699420) (lf 3825508361) (lf 3825508361)) (node (lf 8486430125394151096454) (lf 6272631652368769122316) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 9224444023324234301610) (lf 140753864818804) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 113810124955787) (lf 139651063988252) (lf 113810124955787) (lf 113810124955787)) (node (lf 16040583311) (lf 7600977379558972555294) (lf 16040583311) (lf 16040583311)) (node (lf 1062963875027697804) (lf 104463537258516) (lf 1062963875027697804) (lf 1062963875027697804)) (lf 2023655)) (node (node (lf 117108257235091) (lf 1144030864524427348) (lf 117108257235091) (lf 117108257235091)) (node (lf 12416606359) (lf 7822320312737077985344) (lf 12416606359) (lf 12416606359)) (node (lf 974919) (lf 8707628904894762926116) (lf 974919) (lf 974919)) (lf 3293455))) (node (node (node (lf 872488965) (lf 3408207) (lf 872488965) (lf 872488965)) (node (lf 105014166282383) (lf 7600770210677578252312) (lf 105014166282383) (lf 105014166282383)) (node (lf 141300197744825) (lf 792721504474628104) (lf 141300197744825) (lf 141300197744825)) (node (lf 7315693637) (lf 134152364916786) (lf 7315693637) (lf 7315693637))) (node (node (lf 10403045515) (lf 878300893047848976) (lf 10403045515) (lf 10403045515)) (node (lf 15772115115) (lf 918836583665713180) (lf 15772115115) (lf 15772115115)) (node (lf 114912455598217) (lf 9002803818478277361676) (lf 114912455598217) (lf 114912455598217)) (lf 7449927759)) (node (node (lf 44533509398541) (lf 954870333990141982) (lf 44533509398541) (lf 44533509398541)) (node (lf 401425) (lf 9371783753541599313964) (lf 401425) (lf 401425)) (node (lf 1071971074416623758) (lf 792723705108496420) (lf 1071971074416623758) (lf 1071971074416623758)) (lf 17114816699)) (node (node (lf 2080563207) (lf 837748699420655632) (lf 2080563207) (lf 2080563207)) (node (lf 1107989974287171734) (lf 9371900865823608832078) (lf 1107989974287171734) (lf 1107989974287171734)) (node (lf 5973385289) (lf 1153029267752779812) (lf 5973385289) (lf 5973385289)) (lf 3522841))) (node (node (node (lf 11074183301) (lf 3359067) (lf 11074183301) (lf 11074183301)) (node (lf 319523) (lf 7822230218754297856024) (lf 319523) (lf 319523)) (node (lf 1663171) (lf 97865662087176) (lf 1663171) (lf 1663171)) (node (lf 1892455) (lf 129755123646526) (lf 1892455) (lf 1892455))) (node (node (lf 81000834017453136398098442) (lf 89620398440472) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 130304007577771) (lf 1144027563506122780) (lf 130304007577771) (lf 130304007577771)) (node (lf 5302214667) (lf 792721504877281294) (lf 5302214667) (lf 5302214667)) (lf 1657385143260282928)) (node (node (lf 97316510998665) (lf 918836589504331834) (lf 97316510998665) (lf 97316510998665)) (node (lf 12550824083) (lf 7527109350565335220276) (lf 12550824083) (lf 12550824083)) (node (lf 114912858316945) (lf 11946688562) (lf 114912858316945) (lf 114912858316945)) (lf 14093884494345342271550)) (node (node (lf 84628054252196339615170568) (lf 7084324422609508073488) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 105565532881048) (lf 950373880517230612) (lf 105565532881048) (lf 105565532881048)) (node (lf 1007699) (lf 114360350015526) (lf 1007699) (lf 1007699)) (lf 3227943))) (node (node (node (lf 1122313) (lf 3482023) (lf 1122313) (lf 1122313)) (node (lf 1026919682161262724) (lf 9371846792941266337816) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 125908377182341) (lf 720654015100207116) (lf 125908377182341) (lf 125908377182341)) (node (lf 15638249672) (lf 2097384) (lf 15638249672) (lf 15638249672))) (node (node (lf 17043571204107) (lf 89620801110044) (lf 17043571204107) (lf 17043571204107)) (node (lf 11879669903) (lf 9371756724247253647390) (lf 11879669903) (lf 11879669903)) (node (lf 100344237589254090412032012) (lf 1044949472289357838) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (lf 7852433461)) (node (node (lf 10403094675) (lf 927848738507571264) (lf 10403094675) (lf 10403094675)) (node (lf 101716973740197) (lf 7527136375461634375738) (lf 101716973740197) (lf 101716973740197)) (node (lf 51132995510293) (lf 1062963872007028816) (lf 51132995510293) (lf 51132995510293)) (lf 3252619)) (node (node (lf 119309428007049) (lf 7822257235954015617040) (lf 119309428007049) (lf 119309428007049)) (node (lf 9224227823600260169882) (lf 14161412144) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1040479) (lf 15570649130) (lf 1040479) (lf 1040479)) (lf 3522869)))) (node (node (node (node (lf 1597573) (lf 3424585) (lf 1597573) (lf 1597573)) (node (lf 1279072873654468628) (lf 864774695634042904) (lf 1279072873654468628) (lf 1279072873654468628)) (node (lf 2089151) (lf 140753327775852) (lf 2089151) (lf 2089151)) (node (lf 1925351) (lf 7674701315354766327856) (lf 1925351) (lf 1925351))) (node (node (lf 900803497552822404) (lf 3473791) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 1400875) (lf 918828887084204060) (lf 1400875) (lf 1400875)) (node (lf 12101460473106039095364) (lf 7674584201973245181964) (lf 12101460473106039095364) (lf 12101460473106039095364)) (lf 15906726093)) (node (node (lf 13892706439) (lf 878296495940796446) (lf 13892706439) (lf 13892706439)) (node (lf 1071961176731369614) (lf 9371873817837565493278) (lf 1071961176731369614) (lf 1071961176731369614)) (node (lf 61028331806735) (lf 129752305074196) (lf 61028331806735) (lf 61028331806735)) (lf 1693418338862694456)) (node (node (lf 117110136316053) (lf 6346364587667236257808) (lf 117110136316053) (lf 117110136316053)) (node (lf 16577454265) (lf 9371864829330008408128) (lf 16577454265) (lf 16577454265)) (node (lf 1777875) (lf 97867541135396) (lf 1777875) (lf 1777875)) (lf 3440913))) (node (node (node (lf 2483134469) (lf 3539279) (lf 2483134469) (lf 2483134469)) (node (lf 855771900802154638) (lf 6862963498122637312024) (lf 855771900802154638) (lf 855771900802154638)) (node (lf 141300197695665) (lf 1062937482117349384) (lf 141300197695665) (lf 141300197695665)) (node (lf 6778560549) (lf 15570763832) (lf 6778560549) (lf 6778560549))) (node (node (lf 13624500363) (lf 864780748316999696) (lf 13624500363) (lf 13624500363)) (node (lf 26941055131661) (lf 900825483422728220) (lf 26941055131661) (lf 26941055131661)) (node (lf 128107668971721) (lf 104463000387596) (lf 128107668971721) (lf 128107668971721)) (lf 16040943823)) (node (node (lf 10035389090457605750792) (lf 837768497676632116) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 12953460881) (lf 7822284272944942678060) (lf 12953460881) (lf 12953460881)) (node (lf 5436465229) (lf 11141382182) (lf 5436465229) (lf 5436465229)) (lf 17249034477)) (node (node (lf 1253527) (lf 1143993478645252112) (lf 1253527) (lf 1253527)) (node (lf 35737953542169) (lf 116009215295500) (lf 35737953542169) (lf 35737953542169)) (node (lf 5973286937) (lf 1071984265669754916) (lf 5973286937) (lf 5973286937)) (lf 3473693))) (node (node (node (lf 1105927) (lf 3514795) (lf 1105927) (lf 1105927)) (node (lf 1368227) (lf 7527109335172172431384) (lf 1368227) (lf 1368227)) (node (lf 97926681079912863791333380) (lf 107761266884616) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15638257863) (lf 15570862148) (lf 15638257863) (lf 15638257863))) (node (node (lf 112711552835723) (lf 878296495538143256) (lf 112711552835723) (lf 112711552835723)) (node (lf 97318390243469) (lf 7084324430306089467934) (lf 97318390243469) (lf 97318390243469)) (node (lf 13758980235) (lf 1071944681774759950) (lf 13758980235) (lf 13758980235)) (lf 111830139851395719213236274)) (node (node (lf 114910844559501) (lf 954870335869190202) (lf 114910844559501) (lf 114910844559501)) (node (lf 1482805) (lf 7379562419573154644020) (lf 1482805) (lf 1482805)) (node (lf 14027432137) (lf 1071957877122252856) (lf 14027432137) (lf 14027432137)) (lf 1153061709118619886)) (node (node (lf 84122774184073) (lf 9371720687753653223440) (lf 84122774184073) (lf 84122774184073)) (node (lf 11585104751532957843482) (lf 1728672) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 104576584825608356753915930) (lf 17181229094) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 3522857))) (node (node (node (lf 40133852209157) (lf 3277173) (lf 40133852209157) (lf 40133852209157)) (node (lf 1368199) (lf 7822347312344609701912) (lf 1368199) (lf 1368199)) (node (lf 8412670170696942895236) (lf 1152999579327774732) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7315742763) (lf 134156391448686) (lf 7315742763) (lf 7315742763))) (node (node (lf 9961593089371192508422) (lf 102258473984028) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 16040468647) (lf 7600896314765679738910) (lf 16040468647) (lf 16040468647)) (node (lf 114912724082885) (lf 936836693356052500) (lf 114912724082885) (lf 114912724082885)) (lf 134706483601589)) (node (node (lf 1220629) (lf 1144021520621748288) (lf 1220629) (lf 1220629)) (node (lf 134702322573461) (lf 7527172404258653405242) (lf 134702322573461) (lf 134702322573461)) (node (lf 102762974726248130400632852) (lf 130857454272622) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 3350935)) (node (node (lf 7969822186296669536392) (lf 7600923328666862616592) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 69823350956063) (lf 140751649767472) (lf 69823350956063) (lf 69823350956063)) (node (lf 17248755873) (lf 17181261866) (lf 17248755873) (lf 17248755873)) (lf 3375425)))) (node (node (node (node (lf 1597575) (lf 3342667) (lf 1597575) (lf 1597575)) (node (lf 1302559) (lf 954846689523630104) (lf 1302559) (lf 1302559)) (node (lf 1441187619047669808) (lf 76974940848136) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 1990891) (lf 1044949474571059248) (lf 1990891) (lf 1990891))) (node (node (lf 2885787659) (lf 89619861569552) (lf 2885787659) (lf 2885787659)) (node (lf 10994736873683535806474) (lf 837768490630152220) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 12101460473106039078920) (lf 6494019602851450667020) (lf 12101460473106039078920) (lf 12101460473106039078920)) (lf 15906676909)) (node (node (lf 9346855575561) (lf 864780749256523806) (lf 9346855575561) (lf 9346855575561)) (node (lf 4362477613) (lf 7527082324569524437036) (lf 4362477613) (lf 4362477613)) (node (lf 100949364644900102929432590) (lf 7674728321559367811092) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 8523833459)) (node (node (lf 954862087250813074) (lf 7379382255796850196496) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 16577454259) (lf 7600977402648716738632) (lf 16577454259) (lf 16577454259)) (node (lf 1728711) (lf 104464611000356) (lf 1728711) (lf 1728711)) (lf 3227925))) (node (node (node (lf 4630814725) (lf 3424597) (lf 4630814725) (lf 4630814725)) (node (lf 106113677910161) (lf 7600833261072361553944) (lf 106113677910161) (lf 106113677910161)) (node (lf 1153027620231119024) (lf 1044925282630533128) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 15638241445) (lf 17181376568) (lf 15638241445) (lf 15638241445))) (node (node (lf 15944059559941) (lf 918813493921603600) (lf 15944059559941) (lf 15944059559941)) (node (lf 59926403964941) (lf 1144019866924613660) (lf 59926403964941) (lf 59926403964941)) (node (lf 7969930299079227113608) (lf 129751768203276) (lf 7969930299079227113608) (lf 7969930299079227113608)) (lf 17114718415)) (node (node (lf 97316511015053) (lf 927848737702264884) (lf 97316511015053) (lf 97316511015053)) (node (lf 11289668610479358230546) (lf 7822320301741961707564) (lf 11289668610479358230546) (lf 11289668610479358230546)) (node (lf 5436465169) (lf 11409817642) (lf 5436465169) (lf 5436465169)) (lf 17181917428)) (node (node (lf 1302679) (lf 7084261372214724771856) (lf 1302679) (lf 1302679)) (node (lf 3825639449) (lf 950373879980359692) (lf 3825639449) (lf 3825639449)) (node (lf 14564368537) (lf 96768163708966) (lf 14564368537) (lf 14564368537)) (lf 3408159))) (node (node (node (lf 9597689991) (lf 3342691) (lf 9597689991) (lf 9597689991)) (node (lf 3557138469) (lf 7379562404179991855128) (lf 3557138469) (lf 3557138469)) (node (lf 125907840344261) (lf 130851011411976) (lf 125907840344261) (lf 125907840344261)) (node (lf 16040911015) (lf 15570960464) (lf 16040911015) (lf 16040911015))) (node (node (lf 112711552835717) (lf 864780748853870616) (lf 112711552835717) (lf 112711552835717)) (node (lf 792728653582860428) (lf 7822194193255813709854) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 1679437) (lf 91268994875406) (lf 1679437) (lf 1679437)) (lf 16577880243)) (node (node (lf 114910844690577) (lf 900825489529700416) (lf 114910844690577) (lf 114910844690577)) (node (lf 29140480991253) (lf 9371810779537410097204) (lf 29140480991253) (lf 29140480991253)) (node (lf 941365585509941392) (lf 13959954512) (lf 941365585509941392) (lf 941365585509941392)) (lf 1148555360443678910)) (node (node (lf 101715094462601) (lf 7527082309176361648144) (lf 101715094462601) (lf 101715094462601)) (node (lf 138001528610987) (lf 14161313828) (lf 138001528610987) (lf 138001528610987)) (node (lf 2056395) (lf 1071984265803972646) (lf 2056395) (lf 2056395)) (lf 3309867))) (node (node (node (lf 4899151881) (lf 3424633) (lf 4899151881) (lf 4899151881)) (node (lf 3288653861) (lf 810734797835190300) (lf 3288653861) (lf 3288653861)) (node (lf 4899528711) (lf 1153002877862707212) (lf 4899528711) (lf 4899528711)) (node (lf 16846266603) (lf 1044949475913236548) (lf 16846266603) (lf 16846266603))) (node (node (lf 113809185431691) (lf 107215269134364) (lf 113809185431691) (lf 113809185431691)) (node (lf 12819194023) (lf 7527136360068471586846) (lf 12819194023) (lf 12819194023)) (node (lf 112713566560397) (lf 91269397528596) (lf 112713566560397) (lf 112713566560397)) (lf 134705544077493)) (node (node (lf 46732801155093) (lf 954875282128011340) (lf 46732801155093) (lf 46732801155093)) (node (lf 134702322458773) (lf 7600977394952135344186) (lf 134702322458773) (lf 134702322458773)) (node (lf 1098997070630109332) (lf 140753327358060) (lf 1098997070630109332) (lf 1098997070630109332)) (lf 3227913)) (node (node (lf 2080612379) (lf 7600959357463881646096) (lf 2080612379) (lf 2080612379)) (node (lf 1581247) (lf 14161576004) (lf 1581247) (lf 1581247)) (node (lf 17181638816) (lf 1044936280431329328) (lf 17181638816) (lf 17181638816)) (lf 3506497))))) (node (node (node (node (node (lf 90117) (lf 3227973) (lf 90117) (lf 90117)) (node (lf 10671579275) (lf 7822347307946563190800) (lf 10671579275) (lf 10671579275)) (node (lf 1564859) (lf 16376291444) (lf 1564859) (lf 1564859)) (node (lf 876611) (lf 107763951239216) (lf 876611) (lf 876611))) (node (node (lf 84122371432581) (lf 3187075) (lf 84122371432581) (lf 84122371432581)) (node (lf 3825524745) (lf 927828389891653660) (lf 3825524745) (lf 3825524745)) (node (lf 15503843527) (lf 127554087387148) (lf 15503843527) (lf 15503843527)) (node (lf 16040943787) (lf 140753059315792) (lf 16040943787) (lf 16040943787))) (node (node (lf 113810124972175) (lf 116559171977244) (lf 113810124972175) (lf 113810124972175)) (node (lf 12819161231) (lf 7600959365160463040542) (lf 12819161231) (lf 12819161231)) (node (lf 130305886822541) (lf 97866467393556) (lf 130305886822541) (lf 130305886822541)) (lf 2023667)) (node (node (lf 83418980840614172431630340) (lf 1144026468625399884) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 1098979476296204436) (lf 9371900854828492554298) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 680007) (lf 6494019616045590200356) (lf 680007) (lf 680007)) (lf 3162383))) (node (node (node (lf 1597587) (lf 3490125) (lf 1597587) (lf 1597587)) (node (lf 88521357615247) (lf 7084261376612771282968) (lf 88521357615247) (lf 88521357615247)) (node (lf 175926222979120) (lf 81372987424776) (lf 175926222979120) (lf 175926222979120)) (node (lf 1597603) (lf 104465550524466) (lf 1597603) (lf 1597603))) (node (node (lf 10403029131) (lf 774708755769425936) (lf 10403029131) (lf 10403029131)) (node (lf 102815948431499) (lf 1144013269854748700) (lf 102815948431499) (lf 102815948431499)) (node (lf 128106595147913) (lf 7674638245168773726220) (lf 128106595147913) (lf 128106595147913)) (lf 8523735147)) (node (node (lf 44533509398543) (lf 918841536971112478) (lf 44533509398543) (lf 44533509398543)) (node (lf 3288702993) (lf 7527109346167288709164) (lf 3288702993) (lf 3288702993)) (node (lf 1071971074416656582) (lf 1153052356423565332) (lf 1071971074416656582) (lf 1071971074416656582)) (lf 2056379)) (node (node (lf 2080579607) (lf 711647907975233552) (lf 2080579607) (lf 2080579607)) (node (lf 1107989974287270054) (lf 7822347340931912024140) (lf 1107989974287270054) (lf 1107989974287270054)) (node (lf 2023575) (lf 130852890460196) (lf 2023575) (lf 2023575)) (lf 3424537))) (node (node (node (lf 10000375941) (lf 3408215) (lf 10000375941) (lf 10000375941)) (node (lf 12953329809) (lf 7379508360984463310872) (lf 12953329809) (lf 12953329809)) (node (lf 581699) (lf 96766150443016) (lf 581699) (lf 581699)) (node (lf 16443547813) (lf 8781713129760258621496) (lf 16443547813) (lf 16443547813))) (node (node (lf 80999653353768227677749252) (lf 1144003925214478352) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 11068532859376786292772) (lf 954875276826345500) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 1663051) (lf 1044949472155140108) (lf 1663051) (lf 1663051)) (lf 7315529777)) (node (node (lf 114909770817679) (lf 878307492936286266) (lf 114909770817679) (lf 114909770817679)) (node (lf 16308936883) (lf 9371900847131911159852) (lf 16308936883) (lf 16308936883)) (node (lf 12396576851988690042896) (lf 127555161292848) (lf 12396576851988690042896) (lf 12396576851988690042896)) (lf 14093884496544902529118)) (node (node (lf 10330428896601853558792) (lf 9371657637358869921808) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 12953526453) (lf 950356288330924052) (lf 12953526453) (lf 12953526453)) (node (lf 1007709) (lf 7674674288259443916838) (lf 1007709) (lf 1007709)) (lf 3178789))) (node (node (node (lf 11208351879) (lf 3408241) (lf 11208351879) (lf 11208351879)) (node (lf 810742502000967812) (lf 7527172385566955733016) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 125908377247941) (lf 1062977064535949320) (lf 125908377247941) (lf 125908377247941)) (node (lf 15638249700) (lf 15839592556) (lf 15638249700) (lf 15638249700))) (node (node (lf 918828891447050372) (lf 954870333587488792) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 1062946280693858444) (lf 7527082316872943042590) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 59928820162573) (lf 15570419726) (lf 59928820162573) (lf 59928820162573)) (lf 7852679221)) (node (node (lf 7674638256168252833928) (lf 927847081589604387) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 64325255864341) (lf 9371873829932193398836) (lf 64325255864341) (lf 64325255864341)) (node (lf 1990867) (lf 2097312) (lf 1990867) (lf 1990867)) (lf 3162371)) (node (node (lf 101715631349897) (lf 7379535378184181071888) (lf 101715631349897) (lf 101715631349897)) (node (lf 1126004372998078618) (lf 950373881725190182) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 6241820701) (lf 101166478721066) (lf 6241820701) (lf 6241820701)) (lf 3391797)))) (node (node (node (node (lf 1138821) (lf 3293511) (lf 1138821) (lf 1138821)) (node (lf 837756402512576650) (lf 774702701744455704) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 17114325179) (lf 140751649931332) (lf 17114325179) (lf 17114325179)) (node (lf 1990885) (lf 130853695766576) (lf 1990885) (lf 1990885))) (node (node (lf 684626317392527492) (lf 3383707) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 3825606665) (lf 837764092583575580) (lf 3825606665) (lf 3825606665)) (node (lf 1646665) (lf 6493992581253686394892) (lf 1646665) (lf 1646665)) (lf 1941613)) (node (node (lf 13892706443) (lf 774706000279396382) (lf 13892706443) (lf 13892706443)) (node (lf 855780697633505422) (lf 7822338308443889827870) (lf 855780697633505422) (lf 855780697633505422)) (node (lf 1062962225558880396) (lf 107762072190996) (lf 1062962225558880396) (lf 1062962225558880396)) (lf 206716105818200)) (node (node (lf 117110136283283) (lf 1144030866671910996) (lf 117110136283283) (lf 117110136283283)) (node (lf 16577405107) (lf 9371846814931498893376) (lf 16577405107) (lf 16577405107)) (node (lf 581655) (lf 96768029491236) (lf 581655) (lf 581655)) (lf 3326223))) (node (node (node (lf 2483101701) (lf 3440975) (lf 2483101701) (lf 2483101701)) (node (lf 720663361889681550) (lf 7822131139562495524888) (lf 720663361889681550) (lf 720663361889681550)) (node (lf 106115691323553) (lf 10738532360) (lf 106115691323553) (lf 106115691323553)) (node (lf 7315693605) (lf 17181327410) (lf 7315693605) (lf 7315693605))) (node (node (lf 11476787339) (lf 837759150552727568) (lf 11476787339) (lf 11476787339)) (node (lf 8633913990596238000266) (lf 927843783054671900) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 128107668906181) (lf 1153018271025725452) (lf 128107668906181) (lf 128107668906181)) (lf 8523735119)) (node (node (lf 44533509398537) (lf 1144003926154002462) (lf 44533509398537) (lf 44533509398537)) (node (lf 4362477585) (lf 7379562415175108132908) (lf 4362477585) (lf 4362477585)) (node (lf 1071970524325265550) (lf 11007164452) (lf 1071970524325265550) (lf 1071970524325265550)) (lf 16846315707)) (node (node (lf 10268893331) (lf 864770297587531792) (lf 10268893331) (lf 10268893331)) (node (lf 1107989973884518550) (lf 950356287525617672) (lf 1107989973884518550) (lf 1107989973884518550)) (node (lf 729173) (lf 1044949473765752868) (lf 729173) (lf 729173)) (lf 3375389))) (node (node (node (lf 13221666949) (lf 3391835) (lf 13221666949) (lf 13221666949)) (node (lf 352291) (lf 9371756720948718764056) (lf 352291) (lf 352291)) (node (lf 1613893) (lf 1044932979212042248) (lf 1613893) (lf 1613893)) (node (lf 7449927719) (lf 134153170223166) (lf 7449927719) (lf 7449927719))) (node (node (lf 81000834017453136398098436) (lf 107212584484888) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 95119232770189) (lf 1144030862041055260) (lf 95119232770189) (lf 95119232770189)) (node (lf 99740291179273090748661770) (lf 10738581518) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 202317522141232)) (node (node (lf 114908697043081) (lf 918841538850160698) (lf 114908697043081) (lf 114908697043081)) (node (lf 16308986035) (lf 7600896326860307644468) (lf 16308986035) (lf 16308986035)) (node (lf 14027448521) (lf 12349341752) (lf 14027448521) (lf 14027448521)) (lf 115457101795695841518534718)) (node (node (lf 10330573028832560988168) (lf 7379472327789397770256) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 1531963) (lf 116009618112550) (lf 1531963) (lf 1531963)) (node (lf 1007691) (lf 15570616358) (lf 1007691) (lf 1007691)) (lf 3309863))) (node (node (node (lf 13745036271623) (lf 3506545) (lf 13745036271623) (lf 13745036271623)) (node (lf 8412526040113556504708) (lf 7600977376260437671960) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 8412670172896167502018) (lf 6493893502061884063756) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 15638233288) (lf 130857722298476) (lf 15638233288) (lf 15638233288))) (node (node (lf 17043571204103) (lf 107212987154460) (lf 17043571204103) (lf 17043571204103)) (node (lf 16040468651) (lf 7084387480700872769566) (lf 16040468651) (lf 16040468651)) (node (lf 100344827885064449117683724) (lf 1071984264193359886) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (lf 13724904574675183108148)) (node (node (lf 12013707411) (lf 954868685058244672) (lf 12013707411) (lf 12013707411)) (node (lf 134702591025331) (lf 7600923351756606799930) (lf 134702591025331) (lf 134702591025331)) (node (lf 64327135043605) (lf 1071971071261786192) (lf 64327135043605) (lf 64327135043605)) (lf 3285391)) (node (node (lf 6789122479188201341064) (lf 9371783738148436525072) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 1564735) (lf 950373882396278832) (lf 1564735) (lf 1564735)) (node (lf 778271) (lf 129753781469226) (lf 778271) (lf 778271)) (lf 3391803)))) (node (node (node (node (lf 1138823) (lf 3457353) (lf 1138823) (lf 1138823)) (node (lf 1279072873654468620) (lf 900803493189877784) (lf 1279072873654468620) (lf 1279072873654468620)) (node (lf 17114325151) (lf 5239505895649074839560) (lf 17114325151) (lf 17114325151)) (node (lf 1990887) (lf 1044939578966261808) (lf 1990887) (lf 1990887))) (node (node (lf 900803498022609030) (lf 3506559) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 58827831877675) (lf 927836086473162780) (lf 58827831877675) (lf 58827831877675)) (node (lf 99135164195684672269221896) (lf 8707601870102859120652) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (lf 15906726061)) (node (node (lf 13892837519) (lf 810737553727979550) (lf 13892837519) (lf 13892837519)) (node (lf 1071961176731336846) (lf 9371900839435329765406) (lf 1071961176731336846) (lf 1071961176731336846)) (node (lf 100949364644900102929465414) (lf 130851816718356) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (lf 206716105588792)) (node (node (lf 117110136283269) (lf 6641512492847125954576) (lf 117110136283269) (lf 117110136283269)) (node (lf 12416508055) (lf 7822347334334842257472) (lf 12416508055) (lf 12416508055)) (node (lf 1777863) (lf 8781451909986754379812) (lf 1777863) (lf 1777863)) (lf 3457297))) (node (node (node (lf 4630618117) (lf 3342673) (lf 4630618117) (lf 4630618117)) (node (lf 855771350710796430) (lf 7084324427007554584600) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 141300197695649) (lf 140748226887688) (lf 141300197695649) (lf 141300197695649)) (node (lf 15906709733) (lf 129754720993336) (lf 15906709733) (lf 15906709733))) (node (node (lf 7453250302387237781643) (lf 864770297789153296) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 59926672416811) (lf 918839882200645660) (lf 59926672416811) (lf 59926672416811)) (node (lf 128107132035209) (lf 107761535320076) (lf 128107132035209) (lf 128107132035209)) (lf 140203773452495)) (node (node (lf 10035389090457605734408) (lf 878304193998700596) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 106114751766673) (lf 9371810775139363586092) (lf 106114751766673) (lf 106114751766673)) (node (lf 44535523155985) (lf 936839992696242214) (lf 44535523155985) (lf 44535523155985)) (lf 16846332141)) (node (node (lf 10671546515) (lf 6346391609265000529936) (lf 10671546515) (lf 10671546515)) (node (lf 4362543157) (lf 950356287794053132) (lf 4362543157) (lf 4362543157)) (node (lf 729113) (lf 140753058955300) (lf 729113) (lf 729113)) (lf 3490077))) (node (node (node (lf 1006706695) (lf 3162467) (lf 1006706695) (lf 1006706695)) (node (lf 1400995) (lf 7600896311467144855576) (lf 1400995) (lf 1400995)) (node (lf 97926681115941660810297348) (lf 114358336749576) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 15638257831) (lf 129755526299716) (lf 15638257831) (lf 15638257831))) (node (node (lf 95117487743109) (lf 810737553325326360) (lf 95117487743109) (lf 95117487743109)) (node (lf 130304007577765) (lf 7379472335485979164702) (lf 130304007577765) (lf 130304007577765)) (node (lf 15772278987) (lf 90169483231246) (lf 15772278987) (lf 15772278987)) (lf 16577896691)) (node (node (lf 97317584773257) (lf 1144016570873266234) (lf 97317584773257) (lf 97317584773257)) (node (lf 31339638579237) (lf 7527136372163099492404) (lf 31339638579237) (lf 31339638579237)) (node (lf 114912724066449) (lf 140749837697080) (lf 114912724066449) (lf 114912724066449)) (lf 1153061709118619838)) (node (node (lf 101715094462613) (lf 6862999522521609830416) (lf 101715094462613) (lf 101715094462613)) (node (lf 94905178124557991190806554) (lf 15570567251) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 1728715) (lf 1044949473899970598) (lf 1728715) (lf 1728715)) (lf 3162411))) (node (node (node (lf 1677860873) (lf 3252619) (lf 1677860873) (lf 1677860873)) (node (lf 1892519) (lf 9371873814539030609944) (lf 1892519) (lf 1892519)) (node (lf 8412670172895966150788) (lf 6493920523659648335884) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 7449960491) (lf 17181818990) (lf 7449960491) (lf 7449960491))) (node (node (lf 9961593097067773902854) (lf 102265520603164) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 12819243151) (lf 7822257243650597011486) (lf 12819243151) (lf 12819243151)) (node (lf 130306155323595) (lf 1071944682177413140) (lf 130306155323595) (lf 130306155323595)) (lf 16443547861)) (node (node (lf 46731190509587) (lf 918844288233209928) (lf 46731190509587) (lf 46731190509587)) (node (lf 101716973625493) (lf 7600959380553625829434) (lf 101716973625493) (lf 101716973625493)) (node (lf 134704470204565) (lf 134155989155956) (lf 134704470204565) (lf 134704470204565)) (lf 3482023)) (node (node (lf 7969822190145161576584) (lf 7822284257551779889168) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 69823216705567) (lf 14161428530) (lf 69823216705567) (lf 69823216705567)) (node (lf 17248690337) (lf 1044949474168406058) (lf 17248690337) (lf 17248690337)) (lf 3408193)))) (node (node (node (node (lf 1204363) (lf 3375437) (lf 1204363) (lf 1204363)) (node (lf 10551960965571011592206) (lf 1143997876691763224) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 1441187619047669808) (lf 7231754255613330292744) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 1925315) (lf 1062977067220303920) (lf 1925315) (lf 1925315))) (node (node (lf 5033271307) (lf 79169333723152) (lf 5033271307) (lf 5033271307)) (node (lf 10994736881380117200906) (lf 864790088797028380) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 114912455614661) (lf 93467883945996) (lf 114912455614661) (lf 114912455614661)) (lf 130307497500845)) (node (node (lf 26939175854093) (lf 878307491057238046) (lf 26939175854093) (lf 26939175854093)) (node (lf 3288702993) (lf 7600869300864496861228) (lf 3288702993) (lf 3288702993)) (node (lf 100949364644899552838074382) (lf 1044949472692011028) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (lf 8523833403)) (node (node (lf 954862087049461892) (lf 7526956208386795044880) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 12013854871) (lf 7822338331533634011208) (lf 12013854871) (lf 12013854871)) (node (lf 2023635) (lf 107763145932836) (lf 2023635) (lf 2023635)) (lf 3277077))) (node (node (node (lf 9463472261) (lf 3473749) (lf 9463472261) (lf 9463472261)) (node (lf 10805829777) (lf 7822194189957278826520) (lf 10805829777) (lf 10805829777)) (node (lf 1153027620231119008) (lf 91268592222216) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 16443613413) (lf 1044949475107930168) (lf 16443613413) (lf 16443613413))) (node (node (lf 24740957921293) (lf 918841536031588368) (lf 24740957921293) (lf 24740957921293)) (node (lf 26941055082509) (lf 927851479636181020) (lf 26941055082509) (lf 26941055082509)) (node (lf 8560226109437932765320) (lf 130851279847436) (lf 8560226109437932765320) (lf 8560226109437932765320)) (lf 1144045712696983758)) (node (node (lf 88520417992841) (lf 1144013272338382900) (lf 88520417992841) (lf 88520417992841)) (node (lf 11289920812058490978322) (lf 9371846803936382615596) (lf 11289920812058490978322) (lf 11289920812058490978322)) (node (lf 5436448841) (lf 882798996190953514) (lf 5436448841) (lf 5436448841)) (lf 17181917420)) (node (node (lf 1237127) (lf 7379409277394614468624) (lf 1237127) (lf 1237127)) (node (lf 4362543129) (lf 1062965519932293132) (lf 4362543129) (lf 4362543129)) (node (lf 1777865) (lf 7674638259462424887334) (lf 1777865) (lf 1777865)) (lf 3440927))) (node (node (node (lf 10134560903) (lf 3178861) (lf 10134560903) (lf 10134560903)) (node (lf 6778363941) (lf 7527136356769936703512) (lf 6778363941) (lf 6778363941)) (node (lf 112713432342661) (lf 134149546344456) (lf 112713432342661) (lf 112713432342661)) (node (lf 16577781927) (lf 129756331606096) (lf 16577781927) (lf 16577781927))) (node (node (lf 774698310208405636) (lf 878307490654584856) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 1062946280693907620) (lf 9371720695450234617886) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 44535388921869) (lf 7674593210272011567118) (lf 44535388921869) (lf 44535388921869)) (lf 16846315699)) (node (node (lf 6493974569610265067656) (lf 900825483422752832) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 64324987412517) (lf 9371846808334429126708) (lf 64324987412517) (lf 64324987412517)) (node (lf 696403) (lf 1900704) (lf 696403) (lf 696403)) (lf 2105599)) (node (node (lf 88520954912905) (lf 7600869285471334072336) (lf 88520954912905) (lf 88520954912905)) (node (lf 102816351084699) (lf 950363985986175012) (lf 102816351084699) (lf 102816351084699)) (node (lf 1663131) (lf 140753058971686) (lf 1663131) (lf 1663131)) (lf 3391789))) (node (node (node (lf 79791760533807327459983364) (lf 3449251) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 3825524773) (lf 837756396002066460) (lf 3825524773) (lf 3825524773)) (node (lf 98531217785703672605851654) (lf 792721504743063564) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 15906726091) (lf 140753059217476) (lf 15906726091) (lf 15906726091))) (node (node (lf 87420906365063) (lf 109964249595932) (lf 87420906365063) (lf 87420906365063)) (node (lf 11476983951) (lf 7600923336363444011038) (lf 11476983951) (lf 11476983951)) (node (lf 130305886871693) (lf 93468420816916) (lf 130305886871693) (lf 130305886871693)) (lf 1103514964915290292)) (node (node (lf 46731190509573) (lf 954875284275494988) (lf 46731190509573) (lf 46731190509573)) (node (lf 828761849185206420) (lf 7822338323837052616762) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 1098995421161226388) (lf 140753461575790) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 3178765)) (node (node (lf 1946378251) (lf 7822320286348798918672) (lf 1946378251) (lf 1946378251)) (node (lf 12953575583) (lf 14161674320) (lf 12953575583) (lf 12953575583)) (node (lf 17181573280) (lf 8707691961886615994416) (lf 17181573280) (lf 17181573280)) (lf 3522881))))) (node (node (node (node (node (lf 155655) (lf 3260741) (lf 155655) (lf 155655)) (node (lf 12550660251) (lf 9371873810140984098832) (lf 12550660251) (lf 12550660251)) (node (lf 12819325087) (lf 2097363) (lf 12819325087) (lf 12819325087)) (node (lf 106994141370981130044981282) (lf 114361021104176) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 110510650499205) (lf 3219847) (lf 110510650499205) (lf 110510650499205)) (node (lf 3825606693) (lf 954849988058529820) (lf 3825606693) (lf 3825606693)) (node (lf 13893165191) (lf 1071944681640542220) (lf 13893165191) (lf 13893165191)) (node (lf 16846250155) (lf 1071986469256413292) (lf 16846250155) (lf 16846250155))) (node (node (lf 13892722831) (lf 116561319460892) (lf 13892722831) (lf 13892722831)) (node (lf 16040583335) (lf 7822320294045380313118) (lf 16040583335) (lf 16040583335)) (node (lf 1062963875027697860) (lf 101165002326036) (lf 1062963875027697860) (lf 1062963875027697860)) (lf 17114783975)) (node (node (lf 83418980840616371454885892) (lf 954876383787122766) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 12819308723) (lf 7527172407557188288576) (lf 12819308723) (lf 12819308723)) (node (lf 679959) (lf 93469494558756) (lf 679959) (lf 679959)) (lf 3211535))) (node (node (node (lf 7158066364012550996100) (lf 3539277) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 105014166282395) (lf 7379409281792660979736) (lf 105014166282395) (lf 105014166282395)) (node (lf 106115691389105) (lf 738678308946083848) (lf 106115691389105) (lf 106115691389105)) (node (lf 8929278100447367282850) (lf 114361155321906) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 11476770955) (lf 878296495001272336) (lf 11476770955) (lf 11476770955)) (node (lf 129205167038635) (lf 864793387331960860) (lf 129205167038635) (lf 129205167038635)) (node (lf 119311039013061) (lf 1044931879968833548) (lf 119311039013061) (lf 119311039013061)) (lf 7449960527)) (node (node (lf 26939175837705) (lf 927848736225869854) (lf 26939175837705) (lf 26939175837705)) (node (lf 4362477585) (lf 7600896322462261133356) (lf 4362477585) (lf 4362477585)) (node (lf 936862535504150670) (lf 1153055654958497812) (lf 936862535504150670) (lf 936862535504150670)) (lf 17114816755)) (node (node (lf 1677910023) (lf 774698303697944592) (lf 1677910023) (lf 1677910023)) (node (lf 1107989974287270038) (lf 9371873843126332932172) (lf 1107989974287270038) (lf 1107989974287270038)) (node (lf 1108004269683425430) (lf 134151425392676) (lf 1108004269683425430) (lf 1108004269683425430)) (lf 3473689))) (node (node (node (lf 11074117765) (lf 3424599) (lf 11074117765) (lf 11074117765)) (node (lf 864779649745617040) (lf 7527082313574408159256) (lf 864779649745617040) (lf 864779649745617040)) (node (lf 1614019) (lf 1044931879700398088) (lf 1614019) (lf 1614019)) (node (lf 15369543845) (lf 114361960628286) (lf 15369543845) (lf 15369543845))) (node (node (lf 81000833945388945089052676) (lf 1143993478645571600) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 97318390292645) (lf 1144026463994478620) (lf 97318390292645) (lf 97318390292645)) (node (lf 5302231115) (lf 140753058758668) (lf 5302231115) (lf 5302231115)) (lf 202317522370640)) (node (node (lf 114910844559503) (lf 900822190994817082) (lf 114910844559503) (lf 114910844559503)) (node (lf 102816485367955) (lf 7084387492795500675124) (lf 102816485367955) (lf 102816485367955)) (node (lf 114912858317001) (lf 1062946279820984368) (lf 114912858317001) (lf 114912858317001)) (lf 14093884496544902398014)) (node (node (lf 10330573011789929414664) (lf 6641602564839673528336) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 12416622745) (lf 950360686377500692) (lf 12416622745) (lf 12416622745)) (node (lf 761883) (lf 1044936279760240678) (lf 761883) (lf 761883)) (lf 3227941))) (node (node (node (lf 13355835527) (lf 3441009) (lf 13355835527) (lf 13355835527)) (node (lf 1026919682631049378) (lf 7600959361861928157208) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 117111747289221) (lf 1071984263790706696) (lf 117111747289221) (lf 117111747289221)) (node (lf 128108541542600) (lf 15973810286) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 918828891648401540) (lf 1144003925751349272) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 11879669927) (lf 7600869293167915466782) (lf 11879669927) (lf 11879669927)) (node (lf 59928551661581) (lf 129751902421006) (lf 59928551661581) (lf 59928551661581)) (lf 7852564565)) (node (node (lf 3422724115) (lf 927847087293972544) (lf 3422724115) (lf 3422724115)) (node (lf 64324987297813) (lf 9371900851529957670964) (lf 64324987297813) (lf 64324987297813)) (node (lf 1728659) (lf 1071961175657136190) (lf 1728659) (lf 1728659)) (lf 3195139)) (node (node (lf 119307817394313) (lf 7527109330774125920272) (lf 119307817394313) (lf 119307817394313)) (node (lf 1126004372998013082) (lf 14161362986) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 6241755165) (lf 107763548586026) (lf 6241755165) (lf 6241755165)) (lf 3424565)))) (node (node (node (node (lf 1204357) (lf 3375433) (lf 1204357) (lf 1204357)) (node (lf 1279038238836817932) (lf 810731499300290584) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 140200551866527) (lf 1062965524495695952) (lf 140200551866527) (lf 140200551866527)) (node (lf 1876163) (lf 134152230699056) (lf 1876163) (lf 1876163))) (node (node (lf 7379382255801213173892) (lf 3408255) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 1333096279248781320) (lf 864785690750451740) (lf 1333096279248781320) (lf 1333096279248781320)) (node (lf 40136939708425) (lf 90169349013516) (lf 40136939708425) (lf 40136939708425)) (lf 7315497005)) (node (node (lf 10671480967) (lf 774708756708950046) (lf 10671480967) (lf 10671480967)) (node (lf 1071961176731369638) (lf 9371864810638310735902) (lf 1071961176731369638) (lf 1071961176731369638)) (node (lf 1062963875027648652) (lf 114359142055956) (lf 1062963875027648652) (lf 1062963875027648652)) (lf 206716105818168)) (node (node (lf 99516071190661) (lf 684626310076760080) (lf 99516071190661) (lf 99516071190661)) (node (lf 12819308711) (lf 7600977398250670227520) (lf 12819308711) (lf 12819308711)) (node (lf 974871) (lf 1044931881579446308) (lf 974871) (lf 974871)) (lf 3375377))) (node (node (node (lf 4630585349) (lf 3457359) (lf 4630585349) (lf 4630585349)) (node (lf 855771900802187414) (lf 9371657641756916432920) (lf 855771900802187414) (lf 855771900802187414)) (node (lf 141300197744817) (lf 936836692550746120) (lf 141300197744817) (lf 141300197744817)) (node (lf 7852564549) (lf 104465953177656) (lf 7852564549) (lf 7852564549))) (node (node (lf 13624270987) (lf 878304191582781456) (lf 13624270987) (lf 13624270987)) (node (lf 1417261) (lf 954865381221548060) (lf 1417261) (lf 1417261)) (node (lf 119310502109321) (lf 97865930522636) (lf 119310502109321) (lf 119310502109321)) (lf 140203773485263)) (node (node (lf 10035389073414974177288) (lf 1144021518340046878) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 12953460909) (lf 7527136367765052981292) (lf 12953460909) (lf 12953460909)) (node (lf 1712209) (lf 127554355986468) (lf 1712209) (lf 1712209)) (lf 16846250171)) (node (node (lf 10671562903) (lf 900799095143366672) (lf 10671562903) (lf 10671562903)) (node (lf 1515577) (lf 950360685572194312) (lf 1515577) (lf 1515577)) (node (lf 5973385241) (lf 8781587017975575740452) (lf 5973385241) (lf 5973385241)) (lf 3391773))) (node (node (node (lf 13221798021) (lf 3490139) (lf 13221798021) (lf 13221798021)) (node (lf 417827) (lf 7084387477402337886232) (lf 417827) (lf 417827)) (node (lf 46734412161093) (lf 101164197019656) (lf 46734412161093) (lf 46734412161093)) (node (lf 16040927463) (lf 17181425726) (lf 16040927463) (lf 16040927463))) (node (node (lf 95117487743115) (lf 734173610880778264) (lf 95117487743115) (lf 95117487743115)) (node (lf 130303739125925) (lf 6641602572536254922782) (lf 130303739125925) (lf 130303739125925)) (node (lf 13893214411) (lf 936836692953399310) (lf 13893214411) (lf 13893214411)) (lf 202317387923504)) (node (node (lf 97317584773261) (lf 927848738104918074) (lf 97317584773261) (lf 97317584773261)) (node (lf 16308920467) (lf 7822257255745224917044) (lf 16308920467) (lf 16308920467)) (node (lf 114912858284177) (lf 936849888300892216) (lf 114912858284177) (lf 114912858284177)) (lf 141304358953199)) (node (node (lf 10330573028832560971784) (lf 7600833256674315042832) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 34638576115755) (lf 116010289201200) (lf 34638576115755) (lf 34638576115755)) (node (lf 614427) (lf 129753513033766) (lf 614427) (lf 614427)) (lf 3326247))) (node (node (node (lf 4899020807) (lf 3539313) (lf 4899020807) (lf 4899020807)) (node (lf 1368103) (lf 7822338305145354944536) (lf 1368103) (lf 1368103)) (node (lf 7822338331541218279556) (lf 78074720927756) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1925227) (lf 134156257230956) (lf 1925227) (lf 1925227))) (node (node (lf 43432789811215) (lf 98966985670684) (lf 43432789811215) (lf 43432789811215)) (node (lf 12819243175) (lf 7379535385880762466334) (lf 12819243175) (lf 12819243175)) (node (lf 100344827939109294114947084) (lf 140753058775054) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 16443662549)) (node (node (lf 12013756563) (lf 954870336271843392) (lf 12013756563) (lf 12013756563)) (node (lf 99517816152213) (lf 7822284280641524072506) (lf 99517816152213) (lf 99517816152213)) (node (lf 102762974726248130400632900) (lf 140751448309840) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 3293443)) (node (node (lf 7969714099905612644488) (lf 7379562399781945344016) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 35738356244511) (lf 1062965522348212272) (lf 35738356244511) (lf 35738356244511)) (node (lf 17248755921) (lf 130853293113386) (lf 17248755921) (lf 17248755921)) (lf 3506491)))) (node (node (node (node (lf 1204359) (lf 3539273) (lf 1204359) (lf 1204359)) (node (lf 10478164980977407000588) (lf 918817891967795224) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 17114325151) (lf 720652915320127496) (lf 17114325151) (lf 17114325151)) (node (lf 1892547) (lf 1153025970023153712) (lf 1892547) (lf 1892547))) (node (node (lf 900803498022609028) (lf 3539327) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 10994520700901422022666) (lf 954857684640038940) (lf 10994520700901422022666) (lf 10994520700901422022666)) (node (lf 12101460469257547055112) (lf 91268860657676) (lf 12101460469257547055112) (lf 12101460469257547055112)) (lf 130307900154029)) (node (node (lf 7600770206283894702214) (lf 878300893987373086) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 1071961176328683662) (lf 7084360466799689891884) (lf 1071961176328683662) (lf 1071961176328683662)) (node (lf 100948774286038799349235726) (lf 134150351650836) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (lf 206715971371064)) (node (node (lf 810731505810817156) (lf 6862873421732043227152) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 16577405095) (lf 9371873836529263165504) (lf 16577405095) (lf 16577405095)) (node (lf 2023641) (lf 101166076067876) (lf 2023641) (lf 2023641)) (lf 3522833))) (node (node (node (lf 2483200005) (lf 3375445) (lf 2483200005) (lf 2483200005)) (node (lf 88521357598865) (lf 7379472332187444281368) (lf 88521357598865) (lf 88521357598865)) (node (lf 141300197630113) (lf 90169080578056) (lf 141300197630113) (lf 141300197630113)) (node (lf 16443580645) (lf 130854232637496) (lf 16443580645) (lf 16443580645))) (node (node (lf 1155085) (lf 878307490117713936) (lf 1155085) (lf 1155085)) (node (lf 24741897609229) (lf 927847081589604380) (lf 24741897609229) (lf 24741897609229)) (node (lf 128107668906121) (lf 114358605185036) (lf 128107668906121) (lf 128107668906121)) (lf 17114718439)) (node (node (lf 79724190736521) (lf 864790095440904244) (lf 79724190736521) (lf 79724190736521)) (node (lf 105564995944592) (lf 7527172396562072010796) (lf 105564995944592) (lf 105564995944592)) (node (lf 5436465225) (lf 127554490204198) (lf 5436465225) (lf 5436465225)) (lf 17248985325)) (node (node (lf 1237139) (lf 6641539514444890226704) (lf 1237139) (lf 1237139)) (node (lf 3825639449) (lf 14161117196) (lf 3825639449) (lf 3825639449)) (node (lf 1777877) (lf 1153051257985663012) (lf 1777877) (lf 1777877)) (lf 3522845))) (node (node (node (lf 2617319431) (lf 3228003) (lf 2617319431) (lf 2617319431)) (node (lf 1466531) (lf 7822257240352062128152) (lf 1466531) (lf 1466531)) (node (lf 97926681115943859833552900) (lf 15570370568) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 16577847527) (lf 130855037943876) (lf 16577847527) (lf 16577847527))) (node (node (lf 112709673787525) (lf 837759151089598488) (lf 112709673787525) (lf 112709673787525)) (node (lf 130304007577741) (lf 7527046288075924013086) (lf 130304007577741) (lf 130304007577741)) (node (lf 13893197963) (lf 7674584203072756809742) (lf 13893197963) (lf 13893197963)) (lf 16846332147)) (node (node (lf 114909770817673) (lf 1144021520219095098) (lf 114909770817673) (lf 114909770817673)) (node (lf 31339638579221) (lf 7600923348458071916596) (lf 31339638579221) (lf 31339638579221)) (node (lf 14027432081) (lf 12751994942) (lf 14027432081) (lf 14027432081)) (lf 1153061709118554302)) (node (node (lf 88520954929289) (lf 7084360451406527102992) (lf 88520954929289) (lf 88520954929289)) (node (lf 105015911276699) (lf 15570985120) (lf 105015911276699) (lf 105015911276699)) (node (lf 2056403) (lf 8781587019075087368230) (lf 2056403) (lf 2056403)) (lf 3244331))) (node (node (node (lf 40133852274697) (lf 3375481) (lf 40133852274697) (lf 40133852274697)) (node (lf 15503515783) (lf 9371900836136794882072) (lf 15503515783) (lf 15503515783)) (node (lf 1630279) (lf 81373255860236) (lf 1630279) (lf 1630279)) (node (lf 7181262891) (lf 8781587032269226901566) (lf 7181262891) (lf 7181262891))) (node (node (lf 87420906365067) (lf 107214866432028) (lf 87420906365067) (lf 87420906365067)) (node (lf 16040583345) (lf 9371783745845017919518) (lf 16040583345) (lf 16040583345)) (node (lf 114912724082829) (lf 140748226986004) (lf 114912724082829) (lf 114912724082829)) (lf 16443547829)) (node (node (lf 29139004497941) (lf 1144024267454660680) (lf 29139004497941) (lf 29139004497941)) (node (lf 134702591025317) (lf 7822320309438543102010) (lf 134702591025317) (lf 134702591025317)) (node (lf 1098997070630109380) (lf 17181769888) (lf 1098997070630109380) (lf 1098997070630109380)) (lf 3514795)) (node (node (lf 7969822190145161560200) (lf 9371810759746200797200) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 12953575611) (lf 14161477688) (lf 12953575611) (lf 12953575611)) (node (lf 17181638864) (lf 101166881374256) (lf 17181638864) (lf 17181638864)) (lf 3440961)))) (node (node (node (node (lf 1335435) (lf 3391821) (lf 1335435) (lf 1335435)) (node (lf 10551960982613777399830) (lf 6346391613663047041048) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 175926223028280) (lf 720654014831771656) (lf 175926223028280) (lf 175926223028280)) (node (lf 1925283) (lf 1071984266475061296) (lf 1925283) (lf 1925283))) (node (node (lf 2885804043) (lf 107212047613968) (lf 2885804043) (lf 2885804043)) (node (lf 12550774955) (lf 900818886352863260) (lf 12550774955) (lf 12550774955)) (node (lf 128106595147973) (lf 8707628891700623392780) (lf 128106595147973) (lf 128106595147973)) (lf 15906480301)) (node (node (lf 44531361898509) (lf 900809546275553310) (lf 44531361898509) (lf 44531361898509)) (node (lf 401453) (lf 9371756731943835041836) (lf 401453) (lf 401453)) (node (lf 131405666967695) (lf 8781587009179482718228) (lf 131405666967695) (lf 131405666967695)) (lf 2089211)) (node (node (lf 954862087250813060) (lf 7600743184681767469072) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 16577355943) (lf 9371864833728054919240) (lf 16577355943) (lf 16577355943)) (node (lf 1728663) (lf 114360215797796) (lf 1728663) (lf 1728663)) (lf 3326229))) (node (node (node (lf 10000343173) (lf 3490133) (lf 10000343173) (lf 10000343173)) (node (lf 12953329823) (lf 9371720692151699734552) (lf 12953329823) (lf 12953329823)) (node (lf 1153027620231053472) (lf 1044926382142177288) (lf 1153027620231053472) (lf 1153027620231053472)) (node (lf 15906676933) (lf 8707800052675719594040) (lf 15906676933) (lf 15906676933))) (node (node (lf 42333143965709) (lf 927820693310562320) (lf 42333143965709) (lf 42333143965709)) (node (lf 59926672416805) (lf 954873077803057180) (lf 59926672416805) (lf 59926672416805)) (node (lf 8560262138234951729288) (lf 134149814779916) (lf 8560262138234951729288) (lf 8560262138234951729288)) (lf 7449976913)) (node (node (lf 97316511015049) (lf 1144021519816441908) (lf 97316511015049) (lf 97316511015049)) (node (lf 92487031319405306755432466) (lf 7822338316140471222316) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 44535388905489) (lf 828759099197292592) (lf 44535388905489) (lf 44535388905489)) (lf 16779215084)) (node (node (lf 1253401) (lf 7526983229984559317008) (lf 1253401) (lf 1253401)) (node (lf 532537) (lf 1071933684510777356) (lf 532537) (lf 532537)) (node (lf 1777817) (lf 1044931881713664038) (lf 1777817) (lf 1777817)) (lf 3473695))) (node (node (node (lf 11208302727) (lf 3244397) (lf 11208302727) (lf 11208302727)) (node (lf 88255274414894044026257412) (lf 7600923333064909127704) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 125908377215173) (lf 17180983304) (lf 125908377215173) (lf 125908377215173)) (node (lf 15503777959) (lf 130855843250256) (lf 15503777959) (lf 15503777959))) (node (node (lf 918813498284261508) (lf 900827138058944536) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 8707655931444491223180) (lf 6862999530218191224862) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 42336231399437) (lf 96766553096206) (lf 42336231399437) (lf 42336231399437)) (lf 9224480056519836713138)) (node (node (lf 7674638247921714299016) (lf 900827140743299136) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 64324987412501) (lf 7822338320538517733428) (lf 64324987412501) (lf 64324987412501)) (node (lf 942163) (lf 15839002732) (lf 942163) (lf 942163)) (lf 17249067201)) (node (node (lf 101715631349909) (lf 7822230214356251344912) (lf 101715631349909) (lf 101715631349909)) (node (lf 138001260109995) (lf 1062965521542905892) (lf 138001260109995) (lf 138001260109995)) (node (lf 2056347) (lf 96768432144426) (lf 2056347) (lf 2056347)) (lf 3227955))) (node (node (node (lf 84122371432583) (lf 3473785) (lf 84122371432583) (lf 84122371432583)) (node (lf 2617548809) (lf 864777994168942620) (lf 2617548809) (lf 2617548809)) (node (lf 13893181639) (lf 10738565132) (lf 13893181639) (lf 13893181639)) (node (lf 15906726059) (lf 1062977069367787600) (lf 15906726059) (lf 15906726059))) (node (node (lf 9731956871) (lf 112161125400604) (lf 9731956871) (lf 9731956871)) (node (lf 16040419495) (lf 7822284265248361283614) (lf 16040419495) (lf 16040419495)) (node (lf 130306155323589) (lf 6789194534027151147028) (lf 130306155323589) (lf 130306155323589)) (lf 2023543)) (node (node (lf 46732801187861) (lf 1144026463994478627) (lf 46732801187861) (lf 46732801187861)) (node (lf 1098979476296319140) (lf 9371864826031473524794) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 729159) (lf 91270471270436) (lf 729159) (lf 729159)) (lf 3195149)) (node (node (lf 3959660571) (lf 9371846788543219826704) (lf 3959660571) (lf 3959660571)) (node (lf 17114341567) (lf 1900755) (lf 17114341567) (lf 17114341567)) (node (lf 140751985574048) (lf 8781478938181588418608) (lf 140751985574048) (lf 140751985574048)) (lf 3547567))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3293509) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 12550627475) (lf 9371900831738748370960) (lf 12550627475) (lf 12550627475)) (node (lf 17114325179) (lf 950373883738456132) (lf 17114325179) (lf 17114325179)) (node (lf 1892581) (lf 15570698288) (lf 1892581) (lf 1892581))) (node (node (lf 110511187370117) (lf 3416479) (lf 110511187370117) (lf 110511187370117)) (node (lf 3288637449) (lf 1144001175226662940) (lf 3288637449) (lf 3288637449)) (node (lf 15503777927) (lf 140748226920460) (lf 15503777927) (lf 15503777927)) (node (lf 15772246187) (lf 140753462165614) (lf 15772246187) (lf 15772246187))) (node (node (lf 10671480971) (lf 139648916504604) (lf 10671480971) (lf 10671480971)) (node (lf 16040386703) (lf 9371846796239801221150) (lf 16040386703) (lf 16040386703)) (node (lf 936861435992506508) (lf 7674674278363839266836) (lf 936861435992506508) (lf 936861435992506508)) (lf 2089207)) (node (node (lf 99516071190675) (lf 1144027568137027662) (lf 99516071190675) (lf 99516071190675)) (node (lf 12416606375) (lf 7600959383852160712768) (lf 12416606375) (lf 12416606375)) (node (lf 778263) (lf 7674611236765148987428) (lf 778263) (lf 778263)) (lf 3244303))) (node (node (node (lf 1089541) (lf 3359055) (lf 1089541) (lf 1089541)) (node (lf 88521357582479) (lf 7526983234382605828120) (lf 88521357582479) (lf 88521357582479)) (node (lf 106115691389089) (lf 765699906710355976) (lf 106115691389089) (lf 106115691389089)) (node (lf 7852630117) (lf 129754318340146) (lf 7852630117) (lf 7852630117))) (node (node (lf 13624254603) (lf 810737552788455440) (lf 13624254603) (lf 13624254603)) (node (lf 12550758539) (lf 900822184887795740) (lf 12550758539) (lf 12550758539)) (node (lf 128107132035269) (lf 8707655913298387664908) (lf 128107132035269) (lf 128107132035269)) (lf 8523735143)) (node (node (lf 44531361882121) (lf 954852741804097566) (lf 44531361882121) (lf 44531361882121)) (node (lf 532529) (lf 7822257251347178405932) (lf 532529) (lf 532529)) (node (lf 1071971074416656526) (lf 747687708834709540) (lf 1071971074416656526) (lf 1071971074416656526)) (lf 17114816747)) (node (node (lf 2080563219) (lf 810727101253779472) (lf 2080563219) (lf 2080563219)) (node (lf 1107986675349635222) (lf 9371900864724097204300) (lf 1107986675349635222) (lf 1107986675349635222)) (node (lf 1777753) (lf 17181212708) (lf 1777753) (lf 1777753)) (lf 3490073))) (node (node (node (lf 13221601413) (lf 3473751) (lf 13221601413) (lf 13221601413)) (node (lf 303139) (lf 7600869289869380583448) (lf 303139) (lf 303139)) (node (lf 1630403) (lf 1153018270757289992) (lf 1630403) (lf 1630403)) (node (lf 9003074085041038983332) (lf 15570812990) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 81000834017446539126980612) (lf 1144021517400522768) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 97318390292621) (lf 954876376337989660) (lf 97318390292621) (lf 97318390292621)) (node (lf 7181295691) (lf 1153052355886694412) (lf 7181295691) (lf 7181295691)) (lf 202317522370608)) (node (node (lf 88520417976457) (lf 900827140340645946) (lf 88520417976457) (lf 88520417976457)) (node (lf 133603213615283) (lf 7379535397975390371892) (lf 133603213615283) (lf 133603213615283)) (node (lf 14027448525) (lf 1071953479075741744) (lf 14027448525) (lf 14027448525)) (lf 14093884496544365527102)) (node (node (lf 10330573028832560988180) (lf 6862963493724590800912) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 12953526425) (lf 14161182740) (lf 12953526425) (lf 12953526425)) (node (lf 680011) (lf 107763280150566) (lf 680011) (lf 680011)) (lf 3326245))) (node (node (node (lf 7305658333200028598407) (lf 3457393) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 1026915284114751620) (lf 7822320290746845429784) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 125907840311429) (lf 140753058725896) (lf 125907840311429) (lf 125907840311429)) (node (lf 128108541542600) (lf 16376463476) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 1171471) (lf 1144021517937393688) (lf 1171471) (lf 1171471)) (node (lf 12819243179) (lf 7822230222052832739358) (lf 12819243179) (lf 12819243179)) (node (lf 100344827939109294114947140) (lf 17181032462) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 7852564533)) (node (node (lf 10134659219) (lf 927847081589628992) (lf 10134659219) (lf 10134659219)) (node (lf 11363716797751741530132) (lf 7379562422871689527354) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 1744981) (lf 127556503470148) (lf 1744981) (lf 1744981)) (lf 3227907)) (node (node (lf 119309428072601) (lf 7600896307069098344464) (lf 119309428072601) (lf 119309428072601)) (node (lf 1126002723126591642) (lf 950360688256548912) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 778319) (lf 114360618450986) (lf 778319) (lf 778319)) (lf 3506485)))) (node (node (node (node (lf 1335429) (lf 3408201) (lf 1335429) (lf 1335429)) (node (lf 10478164980977407000588) (lf 837753097467166744) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 1564831) (lf 130857453862995) (lf 1564831) (lf 1564831)) (node (lf 1876131) (lf 17181311024) (lf 1876131) (lf 1876131))) (node (node (lf 900799099506311300) (lf 3441023) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 1333096279248764936) (lf 900814488306286620) (lf 1333096279248764936) (lf 1333096279248764936)) (node (lf 44535120437257) (lf 7231862344203410636812) (lf 44535120437257) (lf 44535120437257)) (lf 13429720636300764741676)) (node (node (lf 113810124955783) (lf 774706001822973982) (lf 113810124955783) (lf 113810124955783)) (node (lf 1071953479747289230) (lf 7822347315643144585246) (lf 1071953479747289230) (lf 1071953479747289230)) (node (lf 1695823) (lf 15570468884) (lf 1695823) (lf 1695823)) (lf 1693418338862694456)) (node (node (lf 117108257235077) (lf 5829855753602429288464) (lf 117108257235077) (lf 117108257235077)) (node (lf 12819308695) (lf 7822338327135587500096) (lf 12819308695) (lf 12819308695)) (node (lf 103367511432038938879508502) (lf 8707655926492527198244) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (lf 3408145))) (node (node (node (lf 1409392645) (lf 3490127) (lf 1409392645) (lf 1409392645)) (node (lf 855771900802187406) (lf 6641602569237720039448) (lf 855771900802187406) (lf 855771900802187406)) (node (lf 106115288670369) (lf 127554087354376) (lf 106115288670369) (lf 106115288670369)) (node (lf 7852564517) (lf 114361557975096) (lf 7852564517) (lf 7852564517))) (node (node (lf 11476885643) (lf 864770297587589136) (lf 11476885643) (lf 11476885643)) (node (lf 26941055131685) (lf 1144016568389681180) (lf 26941055131685) (lf 26941055131685)) (node (lf 128106595131529) (lf 101164465455116) (lf 128106595131529) (lf 128106595131529)) (lf 17114718443)) (node (node (lf 10035389090457605750796) (lf 864785697394393132) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 11879686289) (lf 7600923344060025405484) (lf 11879686289) (lf 11879686289)) (node (lf 44535523156041) (lf 792724804620124198) (lf 44535523156041) (lf 44535523156041)) (lf 17249034485)) (node (node (lf 10268893319) (lf 954842291477118992) (lf 10268893319) (lf 10268893319)) (node (lf 4362543157) (lf 14161084424) (lf 4362543157) (lf 4362543157)) (node (lf 729161) (lf 1153035864822644772) (lf 729161) (lf 729161)) (lf 3440925))) (node (node (node (lf 7231862348606289805445) (lf 3318163) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 1351843) (lf 7379535382582227583000) (lf 1351843) (lf 1351843)) (node (lf 97926090784102505085681668) (lf 1044936277746974728) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 16577798375) (lf 114362363281476) (lf 16577798375) (lf 16577798375))) (node (node (lf 112709673787531) (lf 774708756306296856) (lf 112709673787531) (lf 112709673787531)) (node (lf 130303739125901) (lf 6862963501421172195358) (lf 130303739125901) (lf 130303739125901)) (node (lf 15772262603) (lf 127554087403534) (lf 15772262603) (lf 15772262603)) (lf 7852679219)) (node (node (lf 114909770817677) (lf 954865386523361338) (lf 114909770817677) (lf 114909770817677)) (node (lf 8929061900174174208146) (lf 9371783757939645825076) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 14027448465) (lf 127555698163768) (lf 14027448465) (lf 14027448465)) (lf 140204310388927)) (node (node (lf 88520954929301) (lf 7822194185559232315408) (lf 88520954929301) (lf 88520954929301)) (node (lf 11585104751532957909018) (lf 116010826072120) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 1007643) (lf 130853024677926) (lf 1007643) (lf 1007643)) (lf 3457321))) (node (node (node (lf 13745036271621) (lf 3359091) (lf 13745036271621) (lf 13745036271621)) (node (lf 1324114368157466630) (lf 9371864807339775852568) (lf 1324114368157466630) (lf 1324114368157466630)) (node (lf 8412634141899923931268) (lf 7674485122781442850828) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7449976939) (lf 17181802604) (lf 7449976939) (lf 7449976939))) (node (node (lf 9961376916589078724614) (lf 107214463729692) (lf 9961376916589078724614) (lf 9961376916589078724614)) (node (lf 11879637135) (lf 7527109338470707314718) (lf 11879637135) (lf 11879637135)) (node (lf 100344827939109294114897932) (lf 10738630676) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (lf 16443662517)) (node (node (lf 7748434236364146507923) (lf 1144019869408149568) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 134702322573477) (lf 9371810782835944980538) (lf 134702322573477) (lf 134702322573477)) (node (lf 102762089264516544363790356) (lf 129757942644844) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 3326211)) (node (node (lf 7969822190145161576596) (lf 7527136352371890192400) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 69823350956091) (lf 1071972721602969648) (lf 69823350956091) (lf 69823350956091)) (node (lf 14564335777) (lf 134151828045866) (lf 14564335777) (lf 14564335777)) (lf 3350935)))) (node (node (node (node (lf 1335431) (lf 3244363) (lf 1335431) (lf 1335431)) (node (lf 1279072873654419468) (lf 927825091356753944) (lf 1279072873654419468) (lf 1279072873654419468)) (node (lf 1581121) (lf 6493884492663606050824) (lf 1581121) (lf 1581121)) (node (lf 1892515) (lf 1044942877501194288) (lf 1892515) (lf 1892515))) (node (node (lf 1006739467) (lf 878285499884830736) (lf 1006739467) (lf 1006739467)) (node (lf 10994736881380184383522) (lf 1144008871808172060) (lf 10994736881380184383522) (lf 10994736881380184383522)) (node (lf 12101460473106039095304) (lf 7674593209172499939340) (lf 12101460473106039095304) (lf 12101460473106039095304)) (lf 15906676941)) (node (node (lf 1187857) (lf 878304192522305566) (lf 1187857) (lf 1187857)) (node (lf 1450033) (lf 7379508371979579588652) (lf 1450033) (lf 1450033)) (node (lf 100949364644900102929465358) (lf 17181081620) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 2056315)) (node (node (lf 954846693886673028) (lf 7084234350616960499728) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 12819259543) (lf 9371900858127027437632) (lf 12819259543) (lf 12819259543)) (node (lf 1777815) (lf 1044936279626022948) (lf 1777815) (lf 1777815)) (lf 3178773))) (node (node (node (lf 4630683653) (lf 3391829) (lf 4630683653) (lf 4630683653)) (node (lf 10805829785) (lf 7527046284777389129752) (lf 10805829785) (lf 10805829785)) (node (lf 869299194036617376) (lf 7231862342004387381256) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 15638241477) (lf 134152767569976) (lf 15638241477) (lf 15638241477))) (node (node (lf 15944059559947) (lf 900827137522073616) (lf 15944059559947) (lf 15944059559947)) (node (lf 59926403964965) (lf 954868679756480540) (lf 59926403964965) (lf 59926403964965)) (node (lf 8560262142083443769540) (lf 15570403340) (lf 8560262142083443769540) (lf 8560262142083443769540)) (lf 16040911055)) (node (node (lf 88520417992845) (lf 878307492533633076) (lf 88520417992845) (lf 88520417992845)) (node (lf 1466419) (lf 7600959372857044434988) (lf 1466419) (lf 1466419)) (node (lf 44535523123217) (lf 1071947981517602854) (lf 44535523123217) (lf 44535523123217)) (lf 140754267570412)) (node (node (lf 10671546503) (lf 6862900443329807499280) (lf 10671546503) (lf 10671546503)) (node (lf 466997) (lf 950367282910494732) (lf 466997) (lf 466997)) (node (lf 14564368585) (lf 93469628776486) (lf 14564368585) (lf 14564368585)) (lf 3359007))) (node (node (node (lf 2617368583) (lf 3309923) (lf 2617368583) (lf 2617368583)) (node (lf 1351717) (lf 9371783742546483036184) (lf 1351717) (lf 1351717)) (node (lf 117111747322053) (lf 129751499767816) (lf 117111747322053) (lf 117111747322053)) (node (lf 16040911047) (lf 17181474884) (lf 16040911047) (lf 16040911047))) (node (node (lf 112711552868493) (lf 878304192119652376) (lf 112711552868493) (lf 112711552868493)) (node (lf 130303739076749) (lf 7600833264370896437278) (lf 130303739076749) (lf 130303739076749)) (node (lf 8634004080183119200394) (lf 1153011674090078222) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 16443662515)) (node (node (lf 114910844559497) (lf 900825483422728227) (lf 114910844559497) (lf 114910844559497)) (node (lf 64325255864371) (lf 7822284277342989189172) (lf 64325255864371) (lf 64325255864371)) (node (lf 14027399313) (lf 13154648132) (lf 14027399313) (lf 14027399313)) (lf 1153061708850118846)) (node (node (lf 101715631349911) (lf 7379508356586416799760) (lf 101715631349911) (lf 101715631349911)) (node (lf 105015911211163) (lf 950360687451242532) (lf 105015911211163) (lf 105015911211163)) (node (lf 1728667) (lf 1153035864956862502) (lf 1728667) (lf 1728667)) (lf 3260715))) (node (node (node (lf 4899086345) (lf 3408249) (lf 4899086345) (lf 4899086345)) (node (lf 15503515783) (lf 774706000279355420) (lf 15503515783) (lf 15503515783)) (node (lf 5302198343) (lf 7674512144379207122956) (lf 5302198343) (lf 5302198343)) (node (lf 16040960235) (lf 1153052359242137662) (lf 16040960235) (lf 16040960235))) (node (node (lf 9731956875) (lf 105564055535644) (lf 9731956875) (lf 9731956875)) (node (lf 16040468623) (lf 7379562407478526738462) (lf 16040468623) (lf 16040468623)) (node (lf 130305886871749) (lf 90169885884436) (lf 130305886871749) (lf 130305886871749)) (lf 16443416757)) (node (node (lf 46731190542357) (lf 1144024269602144328) (lf 46731190542357) (lf 46731190542357)) (node (lf 134702591025301) (lf 9371846811632964010042) (lf 134702591025301) (lf 134702591025301)) (node (lf 972894631594852500) (lf 1071986464424575084) (lf 972894631594852500) (lf 972894631594852500)) (lf 3547567)) (node (node (lf 1269787) (lf 7527172381168909221904) (lf 1269787) (lf 1269787)) (node (lf 12953575611) (lf 14161526846) (lf 12953575611) (lf 12953575611)) (node (lf 14497218720) (lf 7674674293757002055728) (lf 14497218720) (lf 14497218720)) (lf 3473729)))) (node (node (node (node (lf 1597579) (lf 3440973) (lf 1597579) (lf 1597579)) (node (lf 10551960982613777399822) (lf 6641539518842936737816) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 175926223028272) (lf 6493893499862860808200) (lf 175926223028272) (lf 175926223028272)) (node (lf 1990851) (lf 140753059053616) (lf 1990851) (lf 1990851))) (node (node (lf 5033287691) (lf 734173610343907344) (lf 5033287691) (lf 5033287691)) (node (lf 11611234443) (lf 918833285130780700) (lf 11611234443) (lf 11611234443)) (node (lf 110514274869385) (lf 96766418878476) (lf 110514274869385) (lf 110514274869385)) (lf 1067481769849749676)) (node (node (lf 26939175854089) (lf 900827138461597726) (lf 26939175854089) (lf 26939175854089)) (node (lf 35737416605713) (lf 7084387488397454164012) (lf 35737416605713) (lf 35737416605713)) (node (lf 131405532717255) (lf 1153035863748902932) (lf 131405532717255) (lf 131405532717255)) (lf 2056435)) (node (node (lf 1237015) (lf 7822104113566684741648) (lf 1237015) (lf 1237015)) (node (lf 16577454247) (lf 9371873840927309676616) (lf 16577454247) (lf 16577454247)) (node (lf 2023623) (lf 15570599972) (lf 2023623) (lf 2023623)) (lf 3375385))) (node (node (node (lf 11074084997) (lf 3539285) (lf 11074084997) (lf 11074084997)) (node (lf 10805780625) (lf 6862999526919656341528) (lf 10805780625) (lf 10805780625)) (node (lf 9445602264933327044768) (lf 93467615510536) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 15906676901) (lf 1071984267011932216) (lf 15906676901) (lf 15906676901))) (node (node (lf 42334217707533) (lf 954852740864573456) (lf 42334217707533) (lf 42334217707533)) (node (lf 59926672416781) (lf 1144024264971190300) (lf 59926672416781) (lf 59926672416781)) (node (lf 8560262142083443769480) (lf 17181016076) (lf 8560262142083443769480) (lf 8560262142083443769480)) (lf 7449976881)) (node (node (lf 114908697059465) (lf 864793387331960867) (lf 114908697059465) (lf 114908697059465)) (node (lf 12550840499) (lf 9371864818334892130348) (lf 12550840499) (lf 12550840499)) (node (lf 5436448785) (lf 11812470832) (lf 5436448785) (lf 5436448785)) (lf 17181868268)) (node (node (lf 31337759301641) (lf 7600770206279531741200) (lf 31337759301641) (lf 31337759301641)) (node (lf 4362543129) (lf 140751649472524) (lf 4362543129) (lf 4362543129)) (node (lf 14564270233) (lf 1044932981225308198) (lf 14564270233) (lf 14564270233)) (lf 3490079))) (node (node (node (lf 13355786375) (lf 3285391) (lf 13355786375) (lf 13355786375)) (node (lf 99517413499013) (lf 7822284261949826400280) (lf 99517413499013) (lf 99517413499013)) (node (lf 117111478853765) (lf 1153025967338799112) (lf 117111478853765) (lf 117111478853765)) (node (lf 9076870068535266164902) (lf 134154378182736) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 7527046280383705464964) (lf 918841536568459288) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 1062946280693907596) (lf 7084360459103108497438) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 59928820162629) (lf 7674638246268285353998) (lf 59928820162629) (lf 59928820162629)) (lf 2007157)) (node (node (lf 7674638256168252850316) (lf 918839888039215168) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 31339638464533) (lf 9371864822732938641460) (lf 31339638464533) (lf 31339638464533)) (node (lf 1745107) (lf 15973220462) (lf 1745107) (lf 1745107)) (lf 17249067201)) (node (node (lf 101715094446217) (lf 9371756716550672252944) (lf 101715094446217) (lf 101715094446217)) (node (lf 855786745484361882) (lf 1071972720797663268) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 137453047988378) (lf 8707655929791062081578) (lf 137453047988378) (lf 137453047988378)) (lf 3277107))) (node (node (node (lf 110510650499207) (lf 3506553) (lf 110510650499207) (lf 110510650499207)) (node (lf 3825606695) (lf 900806791724777500) (lf 3825606695) (lf 3825606695)) (node (lf 15503794375) (lf 882793497290637324) (lf 15503794375) (lf 15503794375)) (node (lf 16846282987) (lf 1071984268622544976) (lf 16846282987) (lf 16846282987))) (node (node (lf 113809185431687) (lf 112163272884252) (lf 113809185431687) (lf 113809185431687)) (node (lf 12819193999) (lf 9371810767442782191646) (lf 12819193999) (lf 12819193999)) (node (lf 114912724033677) (lf 96766955749396) (lf 114912724033677) (lf 114912724033677)) (lf 1040503)) (node (node (lf 83417800140907063963435012) (lf 1144026466477916236) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 1098979476296319124) (lf 7822347331036307374138) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 974937) (lf 7674593222366639472676) (lf 974937) (lf 974937)) (lf 3244301)) (node (node (lf 3959676955) (lf 7600977371862391160848) (lf 3959676955) (lf 3959676955)) (node (lf 12953575583) (lf 15839420524) (lf 12953575583) (lf 12953575583)) (node (lf 942181) (lf 1153022671488221232) (lf 942181) (lf 942181)) (lf 3178821))))))
set_option maxRecDepth 524288 in
private def p35788 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xe92816c0bd041d40ae44488270d5603b43a185cb0a2d40a626685dea04f062401250258616408e1c18387070140863768624a03f1edc444821d0b9e1d1280ec1c71ea21c3a80dc17d0bc61ba47b950198d56357a80bc7611ac540561ef83a385ca0e861d085a3074540362f1817703463dea7ebcfd70e153a6e74d821c87fb1c1c1fe900ca02719a46ad50118362403e2dc81eea01b1d747f7500b880e3d5a804c6ff07de3e12803c21d200b3d942104fb7834607e41df85b30bc605dc7db50039ec6107a800d001067e00fc1bd5001867e0dfc1bd86f504cd3ffe05e821281073b1443b407d810601f401247eb910e1faa357c6af1ff13ff67c988749ff7222c420858e9ff31c0438286249fef16e42bc4ff58b7617d23fdc7fd0ff53fce4488ff190d220b27f7c71d0ea53fb603a81ca9fd71bdc39c4fe98656108a7f3c177038d3f963b085f89fc71d6c2fc4fe1832215e27efc5af0e253f6e7698fda9fbb158c2ef4fdb88060f8c1f2834b1f15199632986649fb3306c0124fd78b12125a7eac17504213f4e31c82649ebf0fec7af805904613d7e1fd8f991ebe08040124fd1820a3aca3e0c7fd0f813f3e2aa85f69f9b177439c4fcb90f61e8a7e4c7230e713d9e7b3821c9d6f11dc2628eb69ec73d8c4444fc78fe2106a7b0c4091ec11006200822d0bba1d4a7e2c7270e4a18927e1c043032a006c0714fc18ac61c9436e4fbf8abe15e27dec4570ae93eee2af85749f7307f41084fb7838e08447dacf690f413ece74f81c6812b068c7c040938126002404a4fb1882a1d4a7d7c7b71f5b222c7d5c7f1083d3ea631986649f4f1a843654fa59c56369c68b835303ba38e27d1c6af0d6a18927d0c4110ea53e7e0bb8f738ab63dca7cec33f07bd3e6e19f83e29f330fec0dc822c907b214441e85709f2f21443d982109f2b080c07a822a9ef716b42ad8f7a9f27222c4444f91867e0e927c7c119041d3e262028f889f1b09cc7c5c2a90c493e260dc8e8c9f0f09cc1d54f858e8a222444587f108393e0e23e84be9f0317ac1f681ff04393dfe24c8f7d906e221c407483990f620e27bdc571038e3de641b88870f413dde20387529eeb20dc44387b89ee715c441c887b1ee31ebc1084f6f8c9a1d427b6c1b103dd3dae07681308f7f21443df4f69910e1eb27b3c41d1ecb1edc7b1c88b0fe13d860d68e8c9ebf080c1164f5d88ae15da7adc4d51d513d6632e865b0b493d5e3948f558e0e1d4a7a9c2a10c493d4643f8f4f90a21e9a7a6c0a501b53d2e319869e9e9319f405282cf0555039605785de81c3038400580e49e8f18cc7a2c6530cc53d0e30486110cc53cfe12a8f3e9e7b19cc79e4f4180c2169279fc16b06e23bfa79ec09d05313cee32884b89e73110427284548f871f4c3e14807909e201a79bc0e31e6b13ec2ef4f3388fe12fa798c16b1e5f010c0ca4f2d8ce21a3a795c64f0c493ca624080249e4f11042b584529e4b025c08d80c29e4719443314f218b6e169278fc6330cc53c76025857303353c6e31a86629d9f012c7674f198412081c0124f1787ee0f7a3bec8850ef91d8e3b180069e2b081c1f147658eca001a789c87310b911ce222850308e53c46220862d0ad61152787c5b70af13c3627b85de8f53072c3bbc7770f513c2e2ec850890e301942d24859888a11ca375c44108aa1bac402885f10e11f26127804d0c8a09a23b8c64d0cc51da63b487c88cf718143b88858852f19c414b46798cf219ec2ef47df8c4a009413b8625004a1c240dd83a88673059419c476b8ed61f7a784c445009a19142374f07888a013432284708fa7220c3e94f058cfa1a7a002c24d000a0cea781c5bf097d1e0642787809e0321cc4014eff8dae0d3a137c24904dd3bf6127804d0c8a099a77dc56b14751f1643987c49df31a1c05882aa90ab1da442a86049def16d42fb4ef58f1a3bce44587b6973318f439b49f98dae0dbc37d49f793f2150429d89f693f32e644fb853113f12e6629f853917313bc629d8e7c93ef27fc29a89f69ddf367c1b28d0e9ddb18e43304eeb8162177a774c6ff0e261dd6210877390f221ec3fa41c990fa21fc3b9877510261e9c24b858b03913b9e2af85790aee1b7c225871509323b9643e8ee390d2204a770c5bb0aae17da335c0190012190423846698cd6181c3344edf8abe16d42d24edd84f230e276dc547099a149276cc0a5058e036a76bc4ab093a169276acecd0d753b4e396872b0c493b4674b82330983080c01244bb8982164c25d4ecf888a15cc32084729d9b1a0433f85de9d97134c2ef867f0a553b262df81f09d8f16fc0f94ec5910e20da761c20301653b062f1856f1d7f083c75ec83910f61eba75dc4c509d13ae626a852a9d6f1aac4498513105f1dd44174eb5848229f22c3c58d0b0e1d12759c47d099a15142924eb18e463abe14e83e49d5b152c755c47d0a513aa623e854b0a493a9e39487549d4b15442fa4ea38e461cf2750c7070e521d6418083e49d3f1edc445879e9d3b17ac0ff871b043e3a6e3a28e998f7e214444943e18e1218920fac6870bbd07ae0fa859703d50f7e1f085dd07bd3a5e0d9820104653a5631a86609d270ecc20e4e918d221a5c3124e8f8d261a643124e8d840a08b2647c6bd1cc530de11682010329306e05180a70bbd00ae61b80310056306a61bcc8f005230da745c04301b9) (ReplayFast.packedGroup 6 0x55e2de883d0af207e42f5900b0eb6407c1de832702ae0cd44e8907d214617dc85085810afe16ac5a1855f08461fc43fa888b10f61edc43c821b0e1a03b436f8b410aea11f422e9098a00f17ac80350a38be61544070907f18f542861de832703f2427c44587b7036241f42de85eb08461fd443d88790e261bf42c6821b01ce03b45a0847d0a4a174c2d2509f8fe2108a84ec5eb08421fc43fa888b10f61edc43c821d21371634389507d8cd22cec83e8d4282af0c9c1de85bd03f208fc77385f70cd215546a18b3f02ae17940d881ed02e2108c108902b9ed21fca80fc83d0af23eb62f583f1064e40ac2c0857f1f5a407a821c8610d95402e2de85f9047e0cd42bc8327107a07e4821900b0b0217ac1f8821d0f6e222c3f88327077a1082821c5bd0bf208fc82183350af20c9c805d09b1d4a402c070907f1955426e19390978cd2387a83ec0771bf2078c6225051a0be04c4408887b0f21410e41e857920570fc419383bd1dd140062268e7a8af320f42bc8bd3946607e410c85b3078241443d087a50f4e221c43488510f5a204c43f8bd30eb61c4c37f8b3297a728cc2d98bd30b6a2cc42f1904297a728cc2fc85f5048a14b42ab854f16562cbc497c079121b11dc24b4841901a1e3424b8131026611d423b80e7017a2cbc76d8b2c906f209c3c64579908220f441b85af16563b9c4e485ab166215fc2c081f9066a0ca42bc86f7121a0edc58a45799dce27242de81f91f7a15e459680e10f5602f429f888b212e328a486cee713920ca419a855f0b7a17ac36f86f30e1a21d444587b7212e086c77b80ed213211f45974837906e210681f8b32906f16f449787230dfe06c44208b15078a0cfc48686df0dee1c2c59888770ab6178c44388370ae205c480081f0921b1cf41be837f009241f2420c6ff107a16f40fc85eb076e40ac389887510ee21f4445888710d221043d6883710262434598855f0aea112c2bc8b2b17a6162c24a849100ee14b44e4823f1ded15e62de855f0af205c47de8ee7165a2724816c5e520594256366909390f221ec432502b876e20f42de86ff0bd61b7c388887510ee222c4438837121a2cc42af86f32126425477389c9066a0ca484b8ef7213211f45978539205542660d885a50e12198c6fc81e3097d425e2f5852d0a9640ac5975095965619a46ad823f0be6272419a854106523862849c6ff0b7a17ac2fc85f5047e14b44e4833520560ca45978e1f0a9619a2773c23f1dc12f4e2de8b2b0cd22f4c4e483350a820ca403b8df91a8607747734bd38b7a08fc2fb8bd30a9e163c23b8b2e921b178c4865091849e0df2847c44d092142360248196a0eb0df483a837e9ee705f47b9508b90f621e4389504b87e21bfc1de85eb034616cc825901e8edb001c427876ca1131bdc7f050878346071a7fbc55f1fed42160d18175038d420e10484d10bbd420603981caa0ff274405e8b3ea0fb18fc133507b8e4641b438550798e161b7c39e50758092099a828c1a307824142839c1b10b49416e04485bf139b06c40f6490d8ab605f43748570907b273456883bd107a1d6c56d86ff064e243450e85b30e26416643c905390f64152488c1051d5124364e6883d15a20c9c3ad8adb0dfe0ef4488890d0e4616f482d89b3066a41cc2f981b120ea416456683c517ce37e46fb85390a7e2b5c56a847d0b4a1c0c3848e9120a6198a82cc4230fe61fd4443887b0f5a21e438686df0dd22b642af8fbd0af22b540b885e520b141d656986690a823862839c9b30bee350c334855115aa038405e8c7aa0b716f437f823f1dc217dc569852d0a9e16bc56b8e8d8e261aac620d05b10f920f64e68ad11882287441e8245136617e419280730b76024c19a8c28907b27346208a1d0b662b441de872319fa0c9c74683c90e721b7c37b871515b221fc2ad85e302ee20f2746cdff1c8205647fa866899fb3b843348d7498832b442de85f9047e26cc19283351c3e19a47528ad501c202f465547958ffa1e52413c88b104d273674683bd1d1a081483584091f1208ec8198f9b0792043408989cd064a41cc2f983351bee14e451c8b1b00e605d46208cfd007a022a839c33520e527367cd83c9139a41d43ad89d1066a0c9c3558df917ce37f476690778c9a1aea83ac335064e37fa7cdc7231f3541ce1928dfea0e301cc03b8a349eaf00ec06d41cd8f2204c20e1c1cd0b02070a746c4091d1a3d5c5994e8d881241ac51983c10b66081439183e320de21fc42887a720a2067c746823b067e272458a807302ea0732837c6ff0e2541b636f8738a0d708dc7b045c38b9e170c108506986ba0842833c1c720cb3f2c3fa50638ab616ac0be86e90bc615c27dec55f1f79418605e8533025d3d762af8f5ca0bf16bc03b84770a6e125a82ec3270845416e365886790d2219a82cc0bd042d415e22e8574a0ab1fd421150538dea1cf2828c1c7039605c40ba817700f22c545988b2b1e1f157c37b8f0ea09f07dc108504d8b5a3f9a825c88b209321d43895047876e1c4a822c113165d410e0bb82109ecf17ac7b34fe18abe3f82820c3ed034610747b28f80a07f101c7abc75b1ead3a8620382051d4240ca81ec71b20770fcc74dc5e91d3540762d9901ca073020c3874f858bd23e1281bc6f5031a0dfa81ac19303160092819c1b9206308141194fd583fa3f52817c5a10b3e)) (q (ReplayFast.packedGroup 6 0x97228ac5e70a2915c62ad85708adb156c2b647458bd21d1210dc5eb043508862f582208e8f17a43a347438bd21d0a3a5c5e90e95146e2f3851a8a33179c28c45138bce144a28bc5e70a2d1f463fe87d08fd31ff43f445d190a217423d9c8510f651d9e43987668f3321cc3cc477990e61de23b2c8850ec920064428800904321a4410479390d21e4a3e7c8690f9d205e43d8816908721ec43c47e590f61f9240cc88710312076443881c8fc7221c3f147db910e1f6a368c88b0da11fbe44588428edf1fbc3b748338fde20ca404c7ef101111ee427847a8f13213c3c4479b90be1e6a302c8830c091d8e44187628f07220c3c146d190de1b42302c8530c09211642b86048ba321342e848439092174240cc84b0ba1163e423858e902f21142c7480b9086163a265c81709951dbe40c84ca88f7202c23d40078ede001a3b3c767000d432637f90c78e3640ee0ff903a843b17ac10e50c580360d3a7dec5b71f79430e0d6822c8e9317a43a44f11806e3c4279ec24b1e7927e632189f89dff095477f426b849e09aa134c24f04d111ae222846a88e3111423846dd8ac61b720b7c56502dd0996127826484cf093c1334263849e098a2bdc55f0af515de2af857689af112426b446d888a11b2860c0a31d1511be222846e8913111c24442ab84a60aaa1a7c255069d3dde2dd8f76a06710148194fc18e023f027a4c2531e913be61298ef89d4b16ec75250bf835607b285ec0410a0d42ee020808aa17306e42078232a16f11fc2d250b58436173428a50b3899a1422858c03b011542be39a850ca15b184c33150578abe1bcc82b4f6f8e0a3dba83ec17920f942ae23e85a4a1530d8c1b28d94a14707bc0f9818900f9404625185a49eef15442fb4f1386521b2a401cf131005208e428882290271ca47bb47a79efa12422bac55f00f216cc1e090110b1a16240e587a50f4e21a4428881310fe125438a844b0dbe15d2844c8690b12204c24b40f581ea03ec0124a338b660f0403c8a329e4712ec25c86351e4540462af85b307824024389858b10fa21fc434885110261e9c24a81c3089605c42bb50098b660f0403c8fff83963f9e7a887129fa702f463e4fa1899a3d8e2a38504994b0cfc1bd4b29878a06448084b1f8bd6068c10e4b158bc605dc7dc49c99eaa0912416c3bd08451ede1278fd282af055c3d1c71d0eb63e820abc82d02ae1edc3d189c90b762c7a4e4c5bb16291e8e1de8b29139228f419385b308461fd443d88790f461c4c38a858d0dbe3f9c0e38b4302e23efa594c3bd14620c9c2d99059165d1ede2de882d077a20b459481fd0f6e22241938ee7066a329411b8adb1d6f0fb47b38581213932962fc90a30bed1ede334888916760c9c2d784230fe21fd4445887b0f6e21e4389858d1f022b6c11b8d5a97a73d8c20d4b29905a055c59483bd064e17a45e98ee7066a271c6fa84231c1e34fc3f882370be6078c4458acf1c0a310c3db81f907e2048410f4bd3864e0ef459086690b5e3ba41f583f1159e06b411b85f71a8608c40a2833496671c8438f8624966315242824b2fa0de2ca2596c5dd0e792cae3fa881190f620423d6c88702e21eb47dc47b58ffa1ed258fc5b5077a222451e8b3b168601e42f1817703863ed47dc4b15877a169c5948a3116421bfc03c85b50e262c9c43f817710a21e9c0e14ad180f2272a519d09b039527261de88898bd21c6c80448418e2621d441ec88b0bd222243a247dd90e61f72416c157163e20b451985b307822104599871d0eb620f2420c5e90e361bfc3898875111622243a2874307d60fcc35086ab15a22cbc0dc81131d6e08cc11d85db194a149a41ecbd31eaa2b42416c157163e07f441e8ad10bd63ffc2de875b16661c6c1f986ff0e8a222444688911116221c4348875109620b459689c906523a7474d80e701da16042c28b2f0e260edc58a90891662178c2e884c31d522cac03b854110812cb62de823f1dce17dc595852d0a9e15545978b2d0d5611dc26285129fff20f45688157163e07f42de85f90bea08fc29689c90652329459780ed20a22cac7528b2d0bca41843c788870f5a3ffa828c07720a132964e48329066a152c2a38669165a038405e8ca49f431c1c7d0483d907a2ccc853c75b2019429638e8f54a12f113424c50538b7242227aac4131ea9411620a822c907b06b40ab8b1f0dfe16f411b85f70a5a20f44e483291d6e222444588610d961aac597854b165616bc03b88409d6f1c6c2f487450e860fac3559045046120f611b85bd0bee14b438d85e91dce20f42a7855516561d145978eb71659407e06a80248adf156c2b7500d8b7a08dc2fc483d835a08d41f58579820208c20abc157107a15e40fc8723077a407c3ad9097147a068c2d98327213a0fac8298b3b21422c7419f8f9b07be175c154900d0dee1cf42dd845d8aea3ef422e869ea01b28f40d181f90bd62d0c8068fe70dbe1e7c3d1873d111621ec34587b710ca1b34363821b0a221a840738ead168142860ba9067a0ce108a829c5b3064e068c03c81cb20a61e8a84bc3bd07e20c9c803906d8b023ba280fc83d043215e40ab901f0e460c9c84b85b50b2a0ef47bb906d2019407e1de8219064e42842d3901ea1430c9c84bc5f90bea09140ac8557212d403651e900d168542660ba85e320fb1ba47bd501f87e23ba2805c0770265) (q (ReplayFast.packedGroup 6 0x228e37f85ab07fa07e40d1903d2202228c7bc86df1f920f048408f51165d228e45188a5138e11ec4e2480987fa08f41218a3d13a22b6c0bb85ad1ef21ba458e83c30dbe1d8439c87210e7e08f41fe8adb048627447fd8ea510122cec2ca85970bde150474183f923760ea27fdd07f01c21a7c3198cc49f1f0ca47034f8d87ea0f0c80a4f79834607e42d681770bc63de42b88835107e3bcc3da8f8f0435202675285f5167614b42a38075168211dc439447b87ea0f0c19f908d07420f7c37786f51f1902de0fe85e90bc615bc4278835107e02e43da91be80d705dc05b871b0ab60714035807508f61eac404447b8bd23e4c7fd87430d561a9c23d480983fa178c108476f80e6070a05bc71b03fa17a42f1855b0f3e1e847c987ef1ed21d0c05b820e800f202400346a3808a036a04dc4411f26178c2ad81fd0e36083c3f787430066026c26e876e899702ac01240b7817a02dc35586a70d46215426551bf9f26178c2ad81fd0e36083c3f78743017a02dc3b7c6ab0d461dba8dec6330e7d46ee3298fa90e7d46e618b86cc87a70f4c33a8298a36f056428351b5a23e1462840c3c1210142c602e90b0a367010442c503b8892177a7c8c07702613df61fb8438952b221c121823d134a29dc5058a95034616b43b091b3151e150403a83fd152e1bfc8808a89078640ec36f870b10ea21f443f8ef31dc63d3c8a28499038a2a2c2b48f911ef940ee39c8fc90e2e40ec54551b38ec208f453b81a3048626942dd8ea50bea2a44296854b152603b426283fd152e1bfc355884b2202145c5458a8910620fd43e08f9b03ee086a7bec5ad0346150403a8f7d089a2a442fa854722722a4a8d8c5a3046546be13880249f23165c2ca83f51f2146b61028f9aa11b0cfc7cd837f06fa05a484651ab808a09aa8d4c6ff0e1d469e33b8624a02b0cfc80a8438a34b01cc8d283c110fe3d3c0e551a587821c528acc0ed22b2145a8d1c2a907c904b6076812ca34303b410d519f9e0211428a2c1ff22891f1e1fc84388d67097440487c68d5b1acc3568624a33b18f4237420384060424115519b8b5e1bfc2f484c508ee1aac289882b1fe2460444885c90e8546660fc821ca32f1244772870a891312242d2519582fa345a8c9c823112546462b6918f81061c2a63fc0bd089a31fa8c0c8431022205c3898497033e0eb48c0518d8f563bcc413915da2ba086a8c5c48502223b6a8c4d0610d7e13b28c3c1af011d461605080daa3071ca43ac518180d207ca8bfc1b103e545f623e8522a2f70edc38a5179908620447cf51778bb614228bac04722e71904238517188ee3d7a8b7c4710c7a14228b6c23322d7041c0868024a09f044c8278232a2d314648b3c11f0d9545961a586dca2c7164c2d081f08edf1dbc0034fa781ce047c7d3852aa2c3191442c515f835a07ca8aec58b0a29456e35585190a2e162c8acc5cd0435455e33b869ea2ab112c36f8fbaa14b1d6c85251538b3e14aa8a8c0bd2225453e2ec873ca29b112c274514b9fe222443a44f7f889a17847bf856ea29303b44255039a07215c28a3c6a10e8545161f98b1ea287011c2375141890e3b7a89fc5131fe61d0a439c1a301da07147e58872a27b028406f513b837244da89cc47701da44e44394f799ef215c289cc811092d44de207822ca26b112c0b88576a26716c436f857b08961262898c58b039544be2ec850aa25b1c2432f44138e0e104c3ac512b90421ec2894c5cf041d3ec638e8fb0a24f016404651198dfe4462892c08d224700540ca5121882a1ca43a9511f9fe21ef288ecb330bbd446e2c6870ea2331aac3a151178a124456282804708e1444e2f28f69103a083c888c5cd09d1443e02180daa21b133c312510ba0c61ba481c5109899e1412883c70306861b72882c5cb0e85440e2e78744854f0a9c1f2510187721ba40bc901ca1ff16d42fa50fd8dfe1d0a87dc03d011943e600d8194a1ef1ae42934f7d89323df42b650df836a437a439c7bb105621ca87ac81d10c61b22879c013011943c638d8ecd8dfe1d12290cecd0a42135a877c4d10a0d43b623b8514a1d7010423650e9899e177a43dc1bb10f542be7de8457215d439e0d181f904354396410883a8f4f178422687a70add17462e88892a1c7144c362882f905e21aa870c1b30049437e1a0816ea1bb190423750db810615b286cc4cd0a45435e23b8518a1ab173428a50d3836605ba868c71d0ea9433e3b6884488f71a8c23d8844a0a31d6c82850cd8c6e11ba865cfcb108616cc84d904c9ef33de40e250b5814a038a7cfcf9f0e15428e3b18796a1430134322826aa0a31c1c7f74f9f8b1212427b9c71d0ea13d7e26285129e730cfc1d04edd904e144a760cfbb1f7e064c2374eb5809611ba74ec10120652a3628985cd0421222e3558512910f055c5464885807a01042bb48838376017c2d2487b836a009243cc4e70a26209c40d48738bce42d2437c5b9214511762af845c90d30ec4850485f8a6e414242bc5e31ee5214e0dc8f5e90a3178c7cf46eb8c5a1baa0e4c5b10391213e2ad8ec0909b0c9c70f484b87e63a72424c6291e71211e1408edc8673093419c429784960a5a3fec2371d69087e2f5821e8677093419d433d849a0cf214cc24b05310a5612582948537092c14d445188821142229c44108a5113e220844e88ab110422a425d848e) (ReplayFast.packedGroup 6 0x16ec2ab8663096d39f673e8e190d7e39fa675c6ab01da33aa6ecc5dd0e7536c66328dd904fa36c2423d2c1108e36041438c3ca48349046f352d3865a1f1a968c1ff259f0fcc3a292cd8b1a0872965c3d70bbd4b261fc843ca58f1c8c39d52c58ac2111c839c70720e54b0e39185dea58331146c6827d1b794afe0fe8850a57b0b2434f52bb92c211344b652b9930625dc226898aa56f0efc0e340f981f2135429252b588ee16c40bb87a6a5670a7416d836f07bd4ac62b98470a55f0a7413082d890a316b442852ad8c9a19fc31252ab8b7a3f8a954c3c3086d11ce023863d08e54a9e3558afaa54b095412983e6a5471a2431250b1829242c2950c05d01154a7e12982ab0c36009294ec00f01c548c60229230a53718e494cc04504cd0cf6367833ca39700c40ab91caa52f18e494ac03f04cd4a4e308869ea52312cc04751cba3960972947c61504ea00928d7c29f235d4a364e183ed13d54a2e3ea864b00ae4a263b4826e8bff1f143ee825d0bfe0cea3e1c7c304b94a1e3388298a50b20444864fff83463ffa941c18721bd4a0601e808ea397472c061427784ee0e9a93fc09d053149f63398298a4f7045c06e527980ba009293bc3c503e549d634a8624a4e71bfc425527180b20452937c5bd0bf149b61af8da4a4d70df42b9837aa4d312a478452678b7a08fc7e752658b7a09040f75263822640ca908c03b026a4842930c4af0c6e0104238412d8a6604b292fc169015200928bcc5af22f1497664f8d8b0582382292dc0410c6e12bc23752598cfa18fc166869ea4af0b2c02280e2a4ab0b3490b4ffd8dfe3ff2929d2531b2e36041418c38a4a7494c13d82891879494e627827d1b8949462458660a49f003c00e80daa49b18f4320873ea497383c6d382bb197d492632183750df5491e6f48d9f055e381a922cd9f196e0aec7034dbf985e34d413e8d2c989736fc13e8c4aa48736446f082b51959489e9138da6a483367415a8cb4a437490490d8c9b056e323290dc2b92435490665c8da1056a37aa91fc2b91cb548f631f873ea477002c00d8196a473002400a81969647271c54580bd164548de37a837ca46b076c0455233807e48c631f8266a45f0f346f8522d9c8e0f346f4522b817a04ca914c5470be9489e65f82b51be148961208fe4a447190c132521fa43e030405d89e4a44340f4331521f935202fc554521d9b3a32d415d8e04a4370b046c24cb1879a32c27cbcc1b221d2e663798b991f751f9e36f83671f2e1f9a90ccc1b0982036a90bc63f04c94856021819a8b8b17940608214842f16d42fc420d841a171410b4109821e04240125213808e484605080dc88a7029406e4007800e114a907c0e1197d4836024804d0aed071e2d981c6a417172c289520990863f7a8c9c4c50d5613b48c98742a40f16d4900cfbb24023efa902ce8f0e75480e7df8fbb02d648060258194a3ff0a7416d4ffd8e1e3ff43a141b79d2e06dc1198ed10bb6121429241b78b4206dc29291fd89aa00928fdc5290a4e16848fcc5db04653d762db8f5ca3ef14fc05e8ca28983010c023857681eb06cc07a822f836608c411781b7098147d67fc87568d5f03dc07e80248af31d4c3578754847308e42bc51f38bb214128f8c205045d200622888010f0903fe24280ff0a49186630c86faa02b109c80a51ef9a9233bc1ac8d2a836708040d9822ca1a7080486951ed853a0b7a8f5c69d0e7547a601d80dca3cf131428b510b8b56442a8f2c5ab2035478e05e8a6ea3c30a741ef51df8e460f8a8eec5d90ea9476e3558748a3b305d467750e1836e43828ebc0750385222e29d84c508ee222a8eac54f0bf510063af84008af30ffc2bc44018bf216542cb84008fd31fa41b345fd8b76155c2fe51d383f22c7a8e8c5550bf5473e05e85e50425473626b85de90e711dc43951cb8f8a1dfa8e4c5970bf1470e8e191cb239237728e5c2af0576326a8e4c2b5193d470e6c591c31b09471e15782bd1bd5471615b8e08a3870ac464651c1a07a198430986faa37f01248dec64304d53ece0d18fb3163d46ee38f873aa373012c42c487380ea21ca8d9c4b1094216928c7c6510c9e1692880d1010a493dfe29d8f7ea2030c2429150e58c861bea83fc5e109da43942b8503d8c6a46f256bcad71ac140562148d629ff71ba42f09038965f11342b74b278b66210c7e587130b1a071a56bcd4906b634aa568c29d05b12b3e15286248fd31fa44404a958b7617e2487cc69183a0494664490ba36612da468c1fd0425202637f81a303f240f20cec3c10edd06660ce800d033111ee0398ad0816f044c759406b952a221c121823d00d62b641fe8b430ec228ec0d181f9139e16cc37f903d164e3f2436f91a480d7221c11e8243152a20242d586ff00d6264450e80b7114611ec51888cf8e360fcc3a2888f114b210c38548a38b56178c04d447b91a2233c0be847b145d02de37f87610dbe1ba47e48a2f14620f0c38d83f310961cfc39c874501ce03b434585d9112228e44338ea907f228d421c8541237101ae4048243047a1bfc2d587610bc605dc45189b300d6026e8c7857080d7243c48581770dfe16ac36f86e91f922b3456783c30e7e1ce434585d900d606840d280b701360fe421c83170d8e1b3435086ab0a5a150456b917d15a5026e2f4886110c63da404d406b8dca1bfc37085ab00d5)))) (q (q (ReplayFast.packedGroup 6 0x11aa41dc5af1075500e37a86ef0c494fd61d981ff07da4fd42c08f66a7eb0fb40ff83b31d263d9c9fa87f4a73b1bfc8a4490b88fa152c2dd890b096e19049f2873ca32316ac8c84ecd8dfe07fc1f9871b273a3b34446888f0fd6210c3858357079d50061d98888a7ff1aac8a5888aa11f14ec84753eb8a7e02fc9f593daa00b07fc1f69005043d4fb62dd854b0be93e7e78493ed08dd20ee2b6883b1d8a3b8c43b8f9ea7fb1dd438753fb87ca4fe634384d69d7714cc75d53f7902212429fac84322354fce2da8fbea7e316ec23e854b09713ca62238f28a7df100c1f253ed8c7a0b6a9f5c12f0f2a20929f4c78d02614f9e3c6812ea68f16d4260938a9f074d1c211490b8a9611f42dd890b1f054f9631e8633096d455626986b105421a2238ac84310221c548aa8490a7c717649f0c70708221d629efc8390ad94f763c98130a2070efc2d986ff07e2440a75cc47d1d714f6e29f80bf0d1a13b29eccef5025d4f5e7ff9089a1121e9288fc5eb223d160e2c18818a7ab1c1c3a8511f898a03b4299911f0436160c40c87b881ff153c07f4f5181ce3aa20e5c5b300ea072c7a8857ea7a7153c77b53d1855e369a9e7cb4521922d629e6c4c524ed4f2e18c8422a7931bd43778fa2a78f1bcc7df53c58de61a6439e53c388060c4a99acef31f264cd2845c6c521c621942c4908aa78315fc84986c4a77f160c7af53bd88ee1a3487153bb808a4dba9dcc3bf20814ede6ca8e2106b234129acc24f26b14ed62eb85a4a767183c30b8660a763183430a8660a75f463c3304437878e10da9d6c60f0c2e198a81cc5ab20714eae0d883a8a75306ac01253a787520e84381834ea4d7093c93553a580ee267a993c323264d45860269160a747024c61953a1898a49dc446539fa49a11aa9cec6ff0e360fcc420539b86e64e660248268a72f1a3436651038e1e21d47798f9322062c7a9cac0731ffd4e4e259866884d70124135539182d60d3a9c7c7090e063a3a9c6c60f0c3a1a7a250c4a10cd14e2e2da93899f7e4374975538789522214237538590f616929c1c4811e41433633e82aa8ebb093c12982d889df1d7439d44eb89d617042774e43865a387a71ec4a7219937ee6fd8e430d8238f29c0c63f04d14dfe37f937d834640229bdc1a320394de60d183b90dfe40729bbc05901154dd61d083a9036a0d3a9b9c1a323410e5e1cc83970b4909ae31f826aa6e30a8c1f2536f8c8609a29b6c7bb1f9642029b5c71d0e754da61fc8e4ca6cf1bfc9a1536588fa3c827fdc3b91ff54d8e14e830ca6c31bfc8044eb99d7214a49afc11100494d762ed8524a6b70e148f7535984a60b6a9abc25f05c54d561f990f0886f0fe421b51af862646bc18851b98c7a46e207cc47d01f14d4e02e808ea6a30f7c1c3830ca6830ee49a046198c1218629a7c24f06f54d3639e845d8b6e11729a5c6430e794d2644281eca68f219c3fb534587660efc52153438346431a9a0cffb0b1a41f27c1c5bb0a963e0a722cd550be63912836c3f120da20f275bc1ff1d6d447e26280ed0436447c28a5095a12a1c4a994d3291a954cde7798f93266d4cfe18f8422a67b0fc47b385cf1f09401e0ff83ed200d37fe6ff8d5ca6770d3c1d5507d8bc241f299cc70909063b7a41ec6ff07e2108480387f10b9e20f299bc3f1266b3b342e78b1ea6670fbc5e9cbd325d14cc669f932f9c1e17cc7024dff9cde17cc72d4df79bee17cc6ff532d88063ce2995c5b3077e1c4a7ffc5b31ffd4ca671785f31c714c9e29f80bf0d1a13bc3669325904621aa991c5af0bc2113437491909fdf1d6c7f75321898a11dc97e531f9c9237ac1e68e26a63b0aac304826aa637111c2b085a4a6331a343645317819a034c01250bf8b72062485f50db8b56436a98acf1f0c664a4a989c2f105da1d62988c0fd04e24c0a987c345261932a62c8859d03d931ce654856b18e54c360d5816ea61716442ce81eea61306bc033530784aa09441d353059c0638342b58cfea607120403353018c6e216297fc0590076023a93bc55b0bc2206276ec903120a00922bec6ab1d1a1b2c2be8edd10c120be41786ca9d1b1bfc746470d836249da2bfc70d0afe1c528bdc6ab0e923fcc8f34c418dd216ac1938c4122f5436e86d87149d73042c75c51f1881247c27d8c5f90b2a3ec28e4d1c904614bf637f871b0d5644fa97dc5bb0a9617da7fdc5b302f23fea97cc1b9081e08c297bc5930bed4bd635585310d914bce2a785f70b26165c29285db04552cbe2f08b2ea43f185c12882530c3a1aec1864b23a43e2c8a840c5b321013dfe2d48f7e8f4f16a43d352bd8cfa4af2947c251251d4bc631a8770a46b00f491a526d86c649b28e2c2af23891b462ae86d0a563190495852ef8c9a3c7a92bc0a524ad4bb601f8262a08b06e482251ad880a46b2424c03310914bae2da8576a44b16f49124401847a10028dfc379237d415e2db9056a5d31c6c1f78ecca4cb0f1c0d89264a5a31aac90587468fdb0f3c3f687eb0f7e223496852e79f5e087a8fec5290a4e12148fe52e58482085a790c55f1e4114862ef80ad0a4121e62628878a5c7081496152e1840a08aa96fc235035a07cc7ca807ca5bb1d8410b52db9c6639b41b08da0a5b318543068662a32714c48c94f63888a11247b152d78b6a3eea96ac449088e153c0828524a583111422386150c1a) (ReplayFast.packedGroup 6 0x4d229ccc379273154960f1808aa9f740d49f9525da0c605f441f87b5041946c692e94fa8a4314848d855238b02162c24b55218b62162c0df84969fc316e47f0445f8b6e117a342c6850555547e7148da506a638da709c669066a384aa8ec8271f26145aa8dc5b3077e1c3aa3fc17128fd0fee1fd9519878610eaa8bc75f042d54561ba936eaa27025c063551180ba024292ed51124ba0aec65c551185820af464f54fb9b4253ec92e550f9a860a146a752f39eb21222851c71d0eb61ce20c0d0a3030145764138ef322b920de41b9060a3131c7439b510582d206523a5c7070eb1145e28c85170b12441228dc10325e50886110821f0b1616342e685cf0a363fcc3a54831898a14cc07685e5017a07e410d88310f721ef440e8793231154360d682370461542e0be8c74aa1354241f983ed172954265b583f11701541e3558b6ea2b3209c7799158aa0b0c947c854dd876241027d8c75b1f614bce11d92f2a5ff081ca6e51658e064592597c5a9165d4ad609a92fea30316bc8c0519b8a62466a8b4c53922d148662af9218a34b16cc8d251538a624ad23abd1530ead540e0498c52aa03133c344514788ea16248a3852aa59f07fc7c98ef30e364b3a418c0ed1062145aa7fc3af08454b367798f930e8e1d242e792cca9fb0b7c9c082d8a9f70afc64654f980ee319aa7bd1bf04d61cf266fc29d065e0b7a637cc6f024a337aa7ac6390cc94b463a4858925a153ce75982f70a8943564138ef301da088410f858b21a953c63fa93caa9df3c4c4f954298e0e1044a479428a9db0ecc1df8a4aa9d716841d440f98a9a03e2a74c5970755539e1d683a4a933526437786250dea526281dc5612075401e0d183bf200d53961de857ea9c70ee480e54e18c1a187c37d54df8ac61beaa6ec3492619536e138932ca69f09549a754d9a0a627ca764c0811d911526082854929af133429352b78d3a1cf22b9c50d0a1215cc8a7480583464ada3cdc79b1009535638b873ca9a711942bb515b81da456a9afc10b26bd45660769158a72f0c8c9cb531986464c627d3cfa709313f5e03a8fd6a2b345642c58518a9a301dc24b4545899a15148be54cf881615e2a66c3b9210d3f763128ed31fb9532e262915d81da4572a64c4590a0941f61dc907c81071ba483180830afd31866308dab04fa374aa63c31d110d52a6a54888ca98b3db423b81710f4d3f662ce81af1fb147fe19791fea987120c2d2514b8d56452c7af54c1a31e198a153cf19054e0092a5fc6ab156952f6389870b06c60842a5dc4031f0d15c60bb8570a97302d4106509983460ee484c546182ee178c0fc83c128c152de0078021032952d63458717108641e27f3c5b307823f9aa59c5b50ae952c660d80e2a95f1b7c8d444dd89ba49daa56c53b11161aac2628477105644fc2e48816a9573efc2bd85b71e1152a63f583d0a94f18f442c54a5863a4e5aa51c3c1076e2902a50c2b71a7152361e08a109f0b3e14a46841c9edf01240cd4e959ede3ea474a8736a563012c958549f964e1fd2a4ec5930a49526e0b88fb8a46f3c2491b846a90831bfc420543b87da0fc4557533781ae1a74a1d5049877e16bc37f93372091526688394979d221cf2a4ac4d30c494c3e0c3930ea9270cbc14e830aa92316fc0c7845e95a30cbc568548f84aa09441d5548d8fe6522e7b485c2a9130bdc9f054878ca23c7aa42c3ed07e22ddaa41c88914d151de1f894769ecf07e47b354818dee4fcaa16c33f28593fbe2058feea0273b848094fef9fc616547f7547f8dbe4fcaa3ec1f902ea3ecaa3dc17b219d35363608d4ca8f31bb48b2547788063552a3ac3270d954c4603f81bb262151ce12a825307bd51c69268858a8df1bdc39e4fe79fce4132a36c33f070151ae034817103d551a61d68712a8cf020ca0754658c6e198a9e0c6a12781518e31e863b1f7551868658f70a8bf010c0cb483190621f0410d545d80d22432a2dcfb5210d51667ae83771f794536262914ca8af119428354558aa6115c2834f4180ca3d02378c6f1220d514e02c8024a8a3107c8158212a89f02f4226884ea89b0fc4a25d00325d14c3e103930ea2df45bc28354498b82084aa23d18f1d29510e8159442a88b155477b54438bca030410953d9a7b2087aa20c1ff0fd950fe42186df223550f637c84630af550ee26685490a1150e60b88f6d878a3db2935c25524d550de15183e6a86b139450a54338c620972a18cf69285f02ec109542d88064782a15c4c101b9117e22f8885098248340274faf9f5e08728b8c52f22e150a67d193e0a25744ac274542788ae16dc794807f09711dd63ba857ea84b0efc7d952f78a8e4bdc86c5423865603b497354218a8e17daa0fc5571ded50762de85f6a837118c96b53dda7ba21f2940c271250150661d9940f20b30c9c82c4a65a83214e42a08a64a833266429a899ca237160488d50558e2a0cac82a54178d724f823f2c7e50f5d463607684c5231a084a38ac5af10861c542c48fdea82b3da43f98fe8907714ec41d48578b561ba442b4f839f061b1a42bc1f910ad504e1f68e92a8230ef41928420a81f0edc2bf457d864e15f29fec3f127f920ee2f0844d10754e0e0d79382a7fb1bfc41e858127f942de38490b6a81b11f4a05c5630e061692a04c88503e1501e3839183880e460a75bc327077a3adaa02ce790c7a)) (q (ReplayFast.packedGroup 6 0x2d7c19b885706ce2e9c36f920281f7391407d8a009c8b08ecace40fb81f629bc1df8fe901f629bc562897f077e527a4bfc1771f0123467228e4c8dcf548c7f646a9a2d63b42352c0b511a103ee2de82370bee03ec1de870d078a4e4c6a740fb846e16f407d8a0106562b142fb852d12fa26045af83b31fd21fcc3fa87f71ed23b14421886720c62e9c38a8605973a152c5d2857f0d961b3436f86e30dce1aa435293f30c0a05c442d820d01761a3a07dcac5046e16f42fb81ad130625fc7ca954325be0eb4ad28b5f01062e9c9a490bf004a03ec97c55a5846e16f42fb897f13060f1496f55a3846a5672ad0cb5f1e1e2e9aacfc4230ff62204a724f81974e05c40ba948116bd1ef63e088950f7a3fc407686ab0a2d161e44687b90e36161c7c054b9877e4cca822c1712971104e82285dd0825567608092f88a6f43842d2451988ee14dc28c4faf83f23ebc20f858d0fe21fcc7c98f690b861d12acdc71f220d566634e92c6ab2f05dc2b74e9b834607e41f88e9a8ae3178c2b8559582ea0ec4aca820d0f5e3da47e587f3038604ac21155958252049c832c42320ca070a7b2c87710fe22047b48f4f0ff605d41d8820d1eca070a83fc5cd20fd477608986a123f51d5e8ee8756825b02f4a65878d0259564e0b8845eab2300ec046801301b9563e2f18177041d56363b085faaa4308f47f24ebb8bca02f475d5133a26605c40e195210389402e18d900aaa8706b411a8f952a8601f28c6c1f9017a14cc8c6558ba9961eaa7b2c1250845106620c8f65012951560bc8fb2907b068c1df883ca3e304048f85427866210f2877d5890bb6154c7ae945521de05a488280cf284e40d2ac4c5db0aa6116c06a8506940706b450154c18c7253029ccc643273120de12a8251074100b626288370a2900ae016802aab0f115c282558587661bfc3749038ab070f046fa4ad583ba4fca566d1c305b2221a4d9c6e9077240e23b7ca1d14ee1d8487f9581042e14b456683fd048605d456d89b30b661bfc1dc876f0f421ddc440870f1fbe1b7c56992d71f7a112c8a88ad481cb3be433e80e50555560637b876121fe4b5c39f87390c7a13f4390869eaaff0ee4593557d8a723a32abdc17127e5531e05180dca72b095412983e8a6e3158c1a752e19dca417a8e3c1ad0455471619394c6a15331ec08c8c289b070ae46c1508d84a2094c1874fd983563f62842c3c1272940de3278ed70cd1323e7328c8f1cb13e2e7c591c7238a37727c5cd8b1b420acc6c248cf8dfe233a71bc289050635f24f9c9f31a093886710835706c23642710cd9506b638824f9d0a91c6d27a60b583f5069d27760408087139f009478c9370938314e48ac41e783ce075c2d2413d83be00f409e9376935f06b411b92e0933f209c7c98f5f118316243a148bf93d255f44e789f313d20fd445f89dd118254fc4cf83b90b661bfc3918fc90e761b7c31d870f0df621fc36b8f4f07c608144d790851381281e0ba819907723412460c9cf0ec227ca45fc9cf13e627a41fa88c1117e0f0c19f8f3907be281c0d883a50e121c0c7cd82a904e2189481b8f18940f27a44e789f307ea0f0c84689e9139e27cc1fa83c31e7209cc4f4833f139e27cc1fa83df118222fc37786f51f1513be38e90a31ee613bc37a915693d327a44e789f32af608f412089c1133e068c8648a06aaf7273c80b89f2940f0ff450347ed8e3607fc1f987ecaaf30814abc49cfaaf6273c75b89c0aaf727a4abd957da07e281aabdc9cf1f5a2702874d0e90c4955e62048eb0aaef151ca6b49cf8372230445f89cf0b7a08dc83589e91fc6281c97483ef112a1fecab883ad081e280aab8c3270835280e11b85bd2ae254324e7c99f077e273c4f48889214a281a4e7c405040a26bc4cf83bf207e46b450389dd02ea498c7588a03139e1aac9e587f10fe63e4c7b485c321f955d619f83c8aae7039c97c5571aa5e08b21d7c3af20b955be20483e29d8f06bc0408ec6aadb39bc6d382b71be155ae2ce85650ba608cc2828509008e45aa966c3bf11113eae1f892cd1f5555a605286a2a74b22149c452a381a203640124a678ac2158c2e985d5254527ee533807900e627ea533d3a514cd49fe338927eaacf19a431a838906d61b5c331918f0b6e1beaab2c2ad0d3d558e8d98668aac335541e68d38aabf18e47a2555d8026002c047555b859a4a5aaaccd2b1a7e09e46984e299c5233dc6d2835d1b2138a67148d0306b63452714c36506b238a2aabc11d18f55556009800b01151e6e01b879a83d307a425a8092830705940c144b1896219a219dc6cf0675554e04e8f3d2aa303c43c487d8aa9f002c14f82669ceb484c90884b89acb39d46b285f31ced553620a86b92a97044c8fd55498aae3fd2aa3c23f24dd3fb62d88fecaa8b16fc7948025010212e29d1c11700ea4e8a96fc1ad03e64b7caa1c13f040208aaaa0c0ed22b24f9aa9fc24124dd532e4138ef303f2532a877c0890b7e115c7ae8553292212e40c48f29019e43ba8c3c1ef230e07aa8bdc53122f554f615b8f2c8f37060c3cd845482ff05940bf553b89a614aa8a5c531229554e63e482d8aa6f05a410555358d565472a99c23b1dc1543ea878d2c8c03180419d5531a7020b7c131552f83e607bc02c803d24bd54b601f952b8c7209a2a94c5650abe066aa93ce1f0d823a0a9a4c5b9031e) (q (ReplayFast.packedGroup 6 0x29dc12281a326861d845458fc90dbe46924e3c43f138a272c2dd848b09de28e44e38a8907722694a90888706565004545926320662a4c0738a2e938f26944e39521235a221c5458b19877e0cac9994a399c8a090c53b904b110d271624584ef138a090c0ab49c5938a122c27785bb1396271ca908156938f0914ac095be938b122c27785bb0dfe10fc2d989cb146e221c03587612b56090c75285f503464d0c296854b147227141dc817526f6421c36f879f1f92209c4e3915b164927164e28b1910622c6a51cc6ff0f76210c7e5907d077227143de8b1a946f105c0ab4a35912243f24d9c1750bc626ca518c32b145f1aac29c951d213d287636f868b1d45282e0ba92d0887f272c505843f02ad264638a882a887f272c505876107f210fc4c88a31143a1dbc0dc918d22f654840d98217145e06642ca8a3b02fa1ba469286ff0bc640e477f94e6887f0fe41989549048628d410b843f23a228ec1e18a370dfe4c8c5174a3184321d844e58117146217ec87f95be9463272c505811707f21d8451c8a3701c202f466083f314621c8c39d9315198928e637f87611d4a151c51a8a390b5e03b4355884b138228c443a907aaa970d241f1551784f637e2a20c6ef2b35384e38d9440939748944e58fad110d272ea8b8117244a221caa58a7720d608dc2078a8b13960fbc1938e12aa9748940ab551792fe48940ab89a4a5a31bfc1d98f84a2f71dbc1fd507d8b66421ca3f870ea0071c6c8014f618bb6141259dc70306960e92192c32529fd2cde1e3917e966b14e459a4b2182264be2548c40f2a951d7e7c988270d5614e496844ef89de48943af412d8a6604b23afc75f09de2cdc0ab8b211dce26947bb8a91110e0fc429f822125f62a4a590c15713972c847bb8a910e82272a59bc4ef0b7a3f8c0ab8a96805b03b419588310b1600b259ac3f104412c867b08a76962f206c2764ad38d56160c87e49cb9516221c97d8a97152629dc37f83ef2ae645ea2c1d2fd0b0622323afcad30ebe13bc4bf8b35110e2a3c4e580e1162d2b4e83e8b3b0ebe221c54784ef0b7a499c2fb89cb0a5a151c1958b3725522c847b08ad303f20fc407687bd043d4aa61f7944aa0fb4aac2774c7b86563fa420f83ad07d6280a3afd22509dd088635587bd01da0882277cc7b146a13bc443901313960cac3af8ad320fa20f459d507d98f628d43af8ad309de221c80989cb0656401c7f78b208ebf3ec4277888718f6404c4e58a3516760cac1df93330ebd41c6355951d0fe1104e35c841298f713bc44385bb1eee41c451b8a0b1fc64bec7708a3d147203844c886ab065602f463d8c8505ee31a407692f91439400e8018746a0e316ec2778ee11fc6221c0ab89a5152e0cac1df9333107a2a2c7c48a76962f02f419a832718f513be27785bb1fc913be51a8a8f09de272c7f287610b6a2ce40bb8cf5247243ec8388c328ebf3e2459044ef89de2b4c7f282398b2e08e2277c1a325522cec3af95170bf2474459c8595166a41f42778b16a5532a3c0d190c916420cc41fb92a9162e426496e8b38ab87068c41851b588ee1aac07691b5234157060fc958bab1640b2adfc245082e01aaadec0bd18d146f690691bca27316c403a91389f6b08447da8804ab770fac828485183f22142adcc00f296e4e2a0fac1f507d156de15483e8a24b00f489255b581423a2a826cfb52099462637b9188ab6738dc61d55b19ed2473aad7c1ff1f650786025846c83a707840e985a4ab5b007c011820b20751c4690b92230e7d07260e48710ab572a543b7c41700d608f43b755a987260e544be51d5848647529f4c0ed22b24fa28c6c23d1f112d062f2918c967f421c3cf87a11de63da48d0902d168248a459f55a783f23ecaad2cf69162955462ef871d1da90a6e04e85112aa20a6aad0c15109fe0382aa1c3950b4952ce2458668a9430ab494d549f8b723eeaa24c68b294234ac7c082ad2536356a793c0371e4d50961568efca833016c0ec808a867b059419e4f819f0231f29ebd4a11ab94bce0ef83c8a5bf01048ce509b9a720ad4695500586ea485a7f6cfed017e03044c64fed933602ec50a4f819aba0ae469c4ba59a7e31f41588d38973b0ab40704b0d8ad600dc367835d0dd52b160d185b3077e150403a93d71fd91f8e07d8ac48c0b03b40fc80bb063e04bc3c6878f22ba3da4a2440fb877a1f8c53780fb161a18145d3885716be25fc500832b078a178c0fc8fe90fe63da410980bb167e50b49948b7d023a4012302c7e314de414c5af83b312fe28047f487f31ed23e040b887e314de414c5af83b301f62c344bf8a011fd21fd43f885b903f2084410685c10c0a3bdc296871522ba2e742a58ba49f031f8c537905316be4fcc4c0c6df283118163f18a6f20a62d7c1d9897f14023fa43fa88430c0a160484d460581f62c343f18a6f12fe280430285f320a62d7c1d98fe90fe23bcc0fc821b0232047462981e3265125fe11f901292fb09c497946058fc629bc8298b5f076616e44be89812a8e43fc500852d1fd20cac3f987f50fee3da4421871510ce18123f1c0fb161a07e41df85b30fc62e744bf8805284a3f2c1f687f516fa3e045af885729662e9a7c0d42d27962cfa3f1c7e302e205d40bb95a08fc716cc1df81bd01f62c340fc8805284a1e847e583eb07da1f8c3fa8b7d0b764f2c59f942d23c2) (ReplayFast.packedGroup 6 0x348a471c0d70d3a337a10fc3f3043d237e2df8445088e4b623b7c71b223115a6470876f0ad2489446f861b0c2a238c35d892513161d8437f86ab268635ec11e8928924b1dbc480d2252331238e3b783cb12d1237e8cc88e28ad32b4c3b788e10ad2240244bc5f31a3915a60fe80110ace008c56981970ede0f2c470861b0c2a1d844b486bb0ad224942dd8ea52a42237c44b8922924b4ec46908177182a239a2b4c3cb12d200442b38023032e15a42628531151624e449288e692d3100483e4939879616ec96095212b5a272438b871d1272239a480c0110ace008c0cb85690796232c3b08b3f11fe2ef42dd92c12a4222744b488eb2b5a1c5c4804bbd888a4ec480088fa967f232c00880191d4a4ec447d85351d0615548a9889c8ad311142f085e311fe1d8475293b11a4215a473d4ad3a44a1dba545c5e70e362b4a4e4d07d1259241622280110046482c2bb489791fe20244c1476f95164b045458b3f11c21dbc48281fd139216ec5de92c5112e0efc58a8177164e1eba5dec5e7118e2ca438d92e9274222ea4e4c90526ea0cac95485bb177a239c7f1875b0e3a27225dec011003e0cac9b080dd25520f2c5de913901f608dc7e95375877e505458a4905913a14e419583cb120a232c5de890907de1d7c35592e590c23c4a482c3bf277223ac99990a512111dbe59f88e125ca241444e832b088a4b5c1e591990dee2ef4477890907660fbc3b752e595162cfc0fe92e5117e0cac954898b26c225ec9b9c5e5017a56eca2853618b761114223855125b34b6425b52e595162cfc47080110b6e11142bb80231f761bdc0ca801f25ca4b1489c88c701f62ca411b80bd01ba31f2972c3ef2802512c19588a881f72ca407d520ba2f63eea82ecb270fea4172744c0ed19d130563558e86951730545454d739d123a042f98d72982b0f2c60a5199888a00440119198982b1c743ad8c14a3334bac96b917b8dee06528b4c40f2a192a2e30d86150d764ec459f88e1151644e43558e64a27325a449683ed2772508c473897f118d2a2e59f861b0c2a1aec9d888e122721aac545823b1abd44e69d88011003225dc89c900d11ce35d411d88c722a7023403a8c66a27325dc470853527623964607c5f31ab52a2e974889110ce3fc444788110d561bfc2f392cd227211dc29a8a8b1d0e39fc60788970bda17cc8c0513987de22dc88fc32b2895427e6b88ccf0d5603b4463507d8e3a56b283dc23b23a138862b084470b7241ca59fcb3f20f6388445a4b3fa0f62cfc45a507ba0f641f4960895ca0fb25fc46d80110c2a183400c848b00f2199c048875b18cd41ee4b88e450dfe246c4bf934311b5419611d9444a0774bac8df92d69c431c743ad8b3f079630567aa95ac977b1c743ad900d2b592cfe47089710d561c6c87e888f102222447f8886715162574446861b0c2a1aec08b85e70022007c47c81fd1652258406e84c5017a17945de8818965311140088449003e154428385050d3a036a545c5390b5e11dc545498783fe4dca4c2ce212a3d25a60ff81fd11d5253607695bc927313140ff85e70bc249dc48087b9228a231a492c9091316454c4bb49018346447a3a3c71b0d561d1a1ddc3bb20b92386480892511c242944c34901843223844c3871d2b5a238481f898691c324e44708c1512d22ca43cf894d124a201459f8900929b3f1c4a68b290f5621d449c88e1182a25a422283bf0dfe16cc38786df25ae2612594cc1512d23e4c59489251f8e4ba44a64fc78e463f1a594cef31272238460a896903460fc48cc8900930b261458a8900927340ec4c38c1512d224e47d68924927324042de8b29130a40ec4c38c1512d208dc7c4894d25d222347628f690bc6418c49c949b1ed92ca681d8987182a25a411b8f89129a4ba444a87fb07de2ca47498938a07716f4962501b8b7215da7e3c2052075305660a922511c1305660a8fc7037a403e39184450022187c011860d0ec21ce40ca92eb0df53f1e60a8f998ec23e3260ad22511c2305449c894d12020ff43b089871012249474ac23d07f535f637b92d6982b1114008802306a235f44c28761182935f61a8856729c21ba400880231202066c0be8d149a4b4f5c6954c15a5d64b940ca4b3f888a05c40bb92eb13092c962ea85a4963b03b43c690609637516c1064adb834644e21f0c6d71dfe4dd401183e0952f0b1494a4a938f56473a545d169121929de08d8c14947b06448074a398d5635ea51bc375247a099a517d09120e919ee124864b0cf5274661a82811af9267e355899e847308e4a90476f8ebe3f1a21fc43f0edd272e38e8e94938f05d483249a5897e12ec22d8f288edf1e8c54b8a370f46221c3b0922507f228f42d9876f15b6068c0fc89a500d6090c2da958113a22c741dc8175167d26969128a3d0ec2085c5a190992a322c723b7d225147a16cc3b09521047a3e641fd85b503ee2c7480d8b4288f7220c442808a887f10fc1e0847a89df1b7c0ba937a88f72694443876109de1bfc21f89cb0cd235d4121876f08f63ffa4d2ca371349271623b85350d56482c87e46e780ea15047ef887d10fe3b8c7a786e6934b13bc21f85b313962a3c4e28e45134a271c44383bf0a820cac9998e8d1516498c54949c7951e1d8411e93a2938b29dc21f81a309de4d8454744ef8dfe10fc4e5848b09de271451c89a5138e))))) (q (q (q (ReplayFast.packedGroup 6 0x16740f8855f17ce2f0c8238efaa5370b4c5f4523197ea2154918527f97ea48c61458bae90ab2f941279297055a48c4856885524fe13849c98bfaa4ff026478887ff0fa649f46004855a46218b4220927f09c24a5c1568be50132092c94d867324fa1f545e38bfb06da12cc5f98fa90d9e192442a4303860602ca94dc24f215a300293fd231252e00cc5f28099049e42b4156862d088218e41258bc718020db43398bf305321b3c3ea8f0110aa11443249250a4634a5c156920b97ca166c2ce9231178e0db4905526d83b62f42918cbff0ad6026442487ff0fa64a1a905c3a70c72093c2cd859d0ca6299c18283a4a35f04ec9bb51658abe15947b7515b8082529a8a9c48b012542b632690aca27318dc25c4b3d8ad6139459e433d87960cf289bc5630abe3d8a856c5630ac218cc8d3509f8916023a84bc3f116c941f601d85610aca0284a2950498abe1594a2f41c1978e07045d75047978607045d54ddd8b22177a6c4c51101e2327694487869927382464f82b91bb9322664482bb057e0ac46c44c899912324c1578c9c99130acc15e8c88a0333c249cc8fbaa01f09841be4c098fc62e42603c4e5180d138e2718c08a00309841704397872e3fce2e985229faf38a41c289f393e649b467b83611a293d8e31a86fa87b30f649654f2b8e063caa650c16b032d31ce6398ca091af0c8c46b4f278e52533a676c53b19d93a6e2d695969d13054ca924e838c5654f222ac63108a939de159927e867b0d7419e402b80d200aa2b8c5ad0ae137163168f269b7b00fca884b298e562ca26d5d2d501f5360601f95149af70b4494d4d7185ae48c2058c0b127f135b67b180fa9acb16bc7eb4d21a11a46ba3efc8370fbd33ce2f494ac99db16ac84b4cd18a72456a04dc5ab0135333e19193ea998f100c9a84c718a624c8261ec5af208d305629f9318967f14fc9cb4b298e0651e258fc709297528e61de94a288ab00e422a45198e863fcc28c49c99d1e4e3c4c1c273075125a63959164929b01241b9826284bb216c42e87d30f8a4a1c001825c9287374c6d582791c31249649289431b7a0a2c61e49439b8a249649289430502313a4a1cdf9124b09fc1418c44922f249448b8d9704fe3632492cd811b8a0a146de491784f2545a473c59529d123866b88d430d7e35ba46ecd7b1ada1af46bc417b8c1642b205cc5e3017205ec107489787ee509a439cc850dfe22922b4c5fb0bea16f412240fb90e6238430d861511ba1aec07d856911f224243b08a388ad315a444b821911c2007c00c88e7244a25c43559013022a22d40768cd091cf00440119199032e239c7cc900e91cf25c446d896d0d5605dc67940fb912e238407d890920262cd444e40fb912e186c30a86bb0ad208644708011003e0064809811511ce16ec59485f701ba14b448b88c7129a03ea48bc6ab07e2100c6b248e7a0264ec484f48dd90e63fbc2b448b78b2a3dca439c569207e186c30a86bb122e21cc2b4889711c222dc355890911ba14b42f988e71d4a4b044c1802d118d239e44b821911c2111400f8019276239ec4738115118e03b467648e792fe15548cc92b891bb238444b856910e6245c30d86150d7622dc3558909043200440118969276225dc29a88dd12fe46644738197131605dc68d48dd912e0864470801f0032045474488c6916f086445b890911ba17cc4a1896912ed237610c89251d4a4b044b48983118e14b401648b78dfe0fc459a91db11261efc45b84031ced22de37f82190be62cfc4a181f7043a2c7c2c5914b12d2237445b926712e5245e4398569112e0864470861b0c2a40fc4b886bb0d56245c2f9894312ba25a696088df0489250e2458535276239fa48bc917124b4ec4743491791f2004400f8ea52582258406e88b5017a331a46bc0bb025d21ce3b0861b0c2a15a41fe86bb0e46225c43992250486242439c919911ce231c36f8f79131521ce47086ab1ce515a62b4876110e515a64398897043215a44a1892512fe235c47a95ad0e2e245c37f8e9a924b15a4439889711c222b44a18b35122f1d6c4aa48738ad221cc44b8917112e15a410c88e1003e006408a88ad01da249475293b119d924964568011003e03744e48c70922f250c4bf88d72582251c82487a312a921ce44b82190ad2238400f8019122e05c460a8947276216bc29a8969022a22b40768873124a333a4b4c24312d130562b488f5122e05c444b856911c207e475292c1129622b4299958a922f15a448b88f492d34ec46ba49258482235a48bc01f0046225c10c820b0ad21114975895111c211242b08615244a25a4aa888d7124a255244bcc150ad2348446b88f5233225440bb80110046065c4708917214a255430d86150d761aac679823b112e14e44564d219f8e245a66fd2eb06ee4b5a60ac91720d6245c0d685bd26361c1c470856912aa1aac30d86150d7616f49128943046e111466f8c1511ea4bac7b689511266178c0be958499bf06b411b9136982b30549d88d70990b20ac44789c4982b54cc7bb88ad218227246424bbd9f760de42bb491791c2186c30a8917125a2ef435d9018977b245c49688e10c36185435d86ab177a39cc2f98e5c977b14e429a88a12582247a48bc569207e245a59fc4490ac24b0a110c53904412b4e29c87bc912f225c69149c991ea02f44a5493990c24bd2492c1770d56) (ReplayFast.packedGroup 6 0x4f3669593b19a720abc69f53a39be24f4470753a1888e112429180faa72f37d465782bf1c650d161a28f14a6e302947a493618d0a1cea9a8c0a505554cee6ca8de3055e37d2990c71f26371bb439c429b8ce60a6a98ccc010036002c900857b0b6e467297ac0c1163541360fc81a3209a563a94ec01d25394b662f393cca5ab383465e82b11bdd4b2e1588cbe9927324c96592d5056232e296acdeb25970afc1598c9aa58b157c2ef52c18c421c0c9608024a5870d341d552c1869a1b7295fc6130e124cea75ec00f0042066a2e2c17d20c63af42e24ebf9d7e418a95cd16b045d4a6e374809aa52716e464c4c899bba3f92411cc89104546f608980fa8a331aac28c4d838ec2474264cd0a1237a3eea645c16d0415208e4118c8b0582360a645cc8b056e326279bc00d02da3cda862c71f218a1a12943c01b001a036a93fc1db007a065292ec6432355473605d925c96370ee40ba85b31635460e18b812b023e31ba470c6bb11c1353e87f85b50abe2214046855127da12a49758c01220a473269ac37524451c1635a8705230522de69a8d4f04f634b23acc8b70bf11c9639286d30eb1498610b819aa46717748f551119a9634ac1af8cee9c971c8c95b4e2d9c5a3664888836106be392c79f8d08a22338b46cc83531c453b260d78ec8a0170cfc13883a09b2f1c8c1534d8d9b2e0a241458d8c9b2f37e41438d969bbf1a748594d8f8176402a598c4cd1661329ea358cec98531ca41f448239912363c6ef82b5194d1ece05e87b3104644448e748038c5230a4401868e9a8b1af43608d44a4630664650837c8a43166c290522f8d2e142a544c157151144c60dc840f22d93ad696b8eb527e5124e2d888111f9644c4249520b86de4dba614c6290066114260ecc29024604ac60e4c299852048466451f59dee10cc87f51cb93fa2e7c0768b06a36f0b4c77e5195856a2f6289cc6072525448e1c785a4a22b18e433147278e4a1c9c7d191f4a1f327cc9c88984a15b024c4fd8c5ca08f44e43344d49aac235227d2ce4d245e38aa77dc0092245303613e8c54980f05f40ba8a5e9803002c87c4be7836225f41d54bdf9eb20eaa5e1cbc313092f7685b862497b719a47344bd782e23e925e1c1dd1c5105e60bc8ab6975b18dc31a8fba967b0ee40e34a67801a023a51dc07d03d921560ba8d03079a33ea424c1ad046e08b2422d5490489201e2b293708fbb151c266911521651f5e2078a028f8706648ca4305860a301c606476b878a07c2317d2bf117d189e39a83828bff13945fc44e383c6024a181c4a921d50a5635f8c00800b00145f2830305020a5427182cd0d29138e2718302852b0c0c13c82950c5e0c0c13f8249052a02d45e38bf517fe30045fe836906ea19bc32585ff17e6300c5fc86cf0c4e15ac2208845100e212234ad233175d0c0e1818be08c5f2f7c35f8bdc86071f740028be505f60c0c811869506a20f0c5ec862f050e2eba317c2530ac615842af8bd917820aec04b811b17fa498431a8bf90c4a18c415091ca86072f1c0028be504a602d42e9855f0fba0c0c3b5862f053e553c77e86430a162ffc6018bf9057e2cf23b5cbaf0ed600145f287dd06062f1c145802f016a2ffc6018bf517fa0da417d85ff17e62f045fc824d02ca025c02984410ad61d8c3ff88488ed70dd493f462f8ac2159401f92788bff174c2af91611e0e129c284430384a6158c2b0867d0c7e189214ac00517ca0a5418184e384f22f62181c00517ca094c3418bfd0ac6158432686390c490a5617e8be0800b0a542ff800506de0a541d683030522300c2718bf910aa2ff2271c55f1e0e129c5fe4295800a0a5412a85d517ea0dac5fe90ad0e790c0e1818bfb0d862ffa182c4e109c50c0e0028255052a42b45fe4005800a2fca14ac00517e60a54181836917c209fc5fa429597b20a54181cbc7000a0ac404c8351005e2fcc181836906d630045ec8c0324fa18bc3e14303800a2fcc18183050d2b2fd42ffc28517b10c161b78c028607094414885630ac2157c1818bfd0ca618e49188a670c4a2fe48b086951df90c0e36f8382800b2f1c0028031056202641a88165060649f42ff87d48607001451d829584f22f82002cbd9052a0f3400283050ed50016002830304fe2f82181c099056249f43ec86a1052a0f343eb826104be0c0c3eec65317f90c0e12780990522092c05a85d70ba6158c2b0855f0aca18945338695294e2f1c5fb8bf9005e0594220876d00a20c0c01247d785162ff494b8bae800b0ac404c876b0fae28ec93e87d50fb22fd43c082b101320a441258317016a0d442af8375178e300c0178165000a2fe48b08efd09b20b7c06384fd02522fea002c6cf0fba1104002876c94770a541e6830597ee0c1460046038c060a623ebc76b052a0f345eb838d17b51dae5ec8337056202641a8833906ea2f1c601816506761dac3eb928724fa2ffc60092ef17f90ce62cd859d074d0a56158809906a22f1c19c876b0fae0a5242ad23110aa28ec5f485910b3a18e41568267009207c422580b50ba6157c5d6856b17ea070450c80bb01822f4445f91b714d92eb631c826700922f1a51dd23110aa112c31c920b2536099c0248bc314762ce62b58bc6947716442ce81f10abe166451d8be7175a01e40398b39179e22fc0ac84b897cf16442ce81f10abe0f0451d4bc38b22)) (q (ReplayFast.packedGroup 6 0x3f7c385890d092215741dc80710dd524be0358b6d03fa297c3d18b970dfe4d0c57e89fb0f7a179450c88bf0a7e2a2c5c981b90dfe103c08982330bb63aa44974a198a3654cc5c98c71171127ee0358a5f172e1bfc9a18afd1c8a01ac52f83c1117e01ac52f86ff26862bf43738b8913f602dc5c949fb80d622fc29c876f0d56224443394ee92f314c48f34939a85a2d0a497d4e9171117f62a08c85102217f2439c3c9075120c6ac48f188f5342042c6932a8bfb16cc03a890c8b4f24bc03c87a91029114e38183a488032dec751423988a60b6a0e5ced32b6e1892035d2250472072c2008acb047a01ac3de918d0ec22ab454a8abd18e227ec56341cb8ec208e41fe8acb00d61ef42d388bf0a7e2a1450c80730652072c9f693e88397169c45f823914321d842fe8aad1f921b7c54281a3157a0f040e545fd847250ba2d3c7610472090c2fe91d51fca2af456385a710622ab41fe8fc915961b7c439483180d61ef46388b4c847308e462f88311455225e05e85e5098a532c58b483180d61ef4418876112f2225c45f83290a7e1c8c39d868b215a4fb453894cb1271317e4188c5f10621d8403587bd117e02f4391873b0d161ce436f83fd0bca14fc85693ed190e2c4c58784c50d560ca487a84ec990f068c8d24c5f8ec2225e1218896906308e441849fb847a0ffc08991c884731d8411e8a9500d61ef411c88bf017a321cac889fb186520c6a818c5f14aa2bcc0d1876100d61ef44188b7f23aa22fc1fe94cf170520c63b08831117e090c2fe8fe516ea169c6ba89cb17061bfc6794a93a59e2a4a62fc76100d61ef42f28e011456390c53891d527da22fc05e83fd14ea0fcc1fc8cc12b2227ec62f4e438bd6131429883fd14ea1c6c355946b111a224440c8ff1277d380667e95510ec201ac721953d27da3804a8f93671609380645f876126ce2c1437f8e010dce10fc1d692d29c870ff445f876100d62ea49f68ba12a3e380421f83290cd2390aaa8c06b0f7a33f445f85e52ac20ff4aa855618a662a2e2628a8aaaa3570c589553da6ce2c3a67ec2430ec233f2a92c53d18a5547e3de88bf017a01d464395911865540e0fc81fd15e5533ea8c8af29f1b17642ed83e29b07176439c4adb8f5e3f2c0ce406b95b63e34035918d0e461d846c1958d150a1cecacc88bf0a02533c56c4adb9f1a3ddc0358219244a1c8c3b08d832b1a1cecacc88bf0a5a151c280843f190e02ec56d53e9958e46d635593e89f1b01ac12087611d4a090c39187391f1a47044fd809318cd01ae912806b14aa46d47bb8b750b661d846c1958d117e14b42a3807516fe35d448689cb102232145c151b580d629545568243047a22fc57981f903461d847528b7500ea15041fe8b83236a2dfc2a39502aa331bfc842551183622e8aa70d047097d533e05d8c86886f4a14642406ba44a405c21b841700d6380612188bf064638043b08e0f085e0ff4a888a749c03090c45f83231c020fcc12188bf0646533c3b08e0f085e5442700c3f91c02393221bc43729c154461e09511086a38e2a8bc76125a54da61f99368aa230ca4ac154e987821b9a56dca19150a2af456d8ac6a9c35384a73c2431b0542b63b090aca9c31d8475290aca99f08f451554bd865620b2a17ca851432068c1fe90c915954dfe0d9916b04614d5e05d831f28a14cfe2c694bca4cb2c4c9668afca0e307f4a17501f88663552700c4351c012d361fe8aca864b0f141928b4c9eab1fec1d74e9581b24d5a5d3c6df1c952e8e3918403067e2c7c1ef82a929312e6e06c8f18971f14ac07d4b7b93f20b6a5aec329117d2c2e067901e958716848184a6d82ea2b9a4bdc0bb041925e61fe8a7490a71ca4290443784820cb421b47bd90a62c2c4bc8b8f0ec23d5453681a312f62e9c2f487bd117e47541219549174617e45cd86ab0a6a11dc2d386ff190a205c2e3c5c90b8d1ef64298b0b1eaa29b44bd8ba70f7a4dfc5cd47bd9eaa29b44298b0b12f22e3c3b081a312f62e9c2dd93ed0bea2b0c5d1852d03f21ef48d0485390a63d5453683bf07722e3c5ae87611d29214e4bd8ba70dfe214c5bd88be90a725ec5d386ff1eaa29b43738b9b0b7654844294f5592f62e9c912885390a62e3a5bdc51b2a662e8c5cd9209190925ee1fe871d0eb62e3c4bc8f5516151486102840d22421484753497992f21e8c5d34979a09625ea429c853117e25e45bd8a6c92f308fc4bc4b7b90a622fc8258e451615214e4298b0b06564992429c85314da06e41df832b2666103c5bd8ac3206246b4abc926301ce2d7421f8ba32b2a41c499f5265907a25ee53688531f5a2c2a4bcc853161616f47f18fad174d214e4bd897920d6214c5bd8b8f24ca0eb411b85bd1fc622245d3526592f225ec3eb4853846e16f459b8853007a4992a56ce45117d04ce2a384cd026602d48b785070082314a80cd4ad203152ee12192dca95b3c245de45c78b8e44fa452c5af1149528e37f8a6b14c651e62d788a5190951ae1f98746925f16c44975019a41a40649b794aa8b0717a438d85e50ede13142c1545b8b7a08dc0d681eca8a7008400781dd03293c5e12982551e2d512e97584ff21fd3836022952a980f09541278e2882f3301c0bc8a109bdf38341578deea84f16e40ef93a4a82b157c26094b0a7f3195459253eb8e460f9a9e8c2b11bd14b2e70792cb1be1) (q (ReplayFast.packedGroup 6 0x1a745384277854a0a8c31280250e1209da62fc6f5201d30560c6825f06f52f261608c7c978b175c119453d8a7a01dc9154ba9a16e3a3a5d0c6571da92c560fe8b15239e29ba46bc53911ae1aaca8e878c9707113472b43a5881e0e941d4834104e21aa25bfc64d061d2dee1f88fae96eb08dca104b65838a049cac74b618a1a142422c910c969b4d5c21f4b438a8e436258bc5390b5201dca8292850f2125ee4bd843e9627034406c90e122d92c3e170850b0a12154478340b78a8214e453480b714e52c1610284091d5d2bce0dd887b1e3250da332c6330cc92b9e68f8d230d823402233ce9108ce141256cc5a9289d29d634d92748f4f11dc29787a6881b1d6c2064a718a8e42ca206c40d05ee262a52ac3211a7d28ae6778d570ad635824e3cf730d263fe2206c40d1d4d262e890840d0b4640c24c4d3df0f5d225e299889692a313d42ef494f85b6383416f4489802a06ac244493985b64eec16f49298d7203ec7d149278512362a3c7c5550be9043e101810f004910861d8947c864b0ec44e34133875a1f5a038c071064a41ac2de878f0362100c4bf88bf065604cc4948927077a1e8c58986ff08421fcc3fa87f71ed2210c4338fdf160a145c587854b0a8a1ef48e78b3f03ee3ac456c45178a721aaca3a4421a9fe4f2c573942d15b104ce45f83bd1f5a0cac3d184210fe63da40fc85171312262c3fb8793065606c42de893916ca253c5d485470a8a2e842a080770265253e3fa88430fe63da43f88ef303f214e48ae91a10b82160499f49399312262ca88442188424f2c4a783f11271253ea7f909708410c963c7807112fe22fc1958a2b14aa253c4a88af3046e103c3eb950d064a039c08987f50fee2dfc408879320c2417c3de8f7716e9295619592a90f462c4c1de8237081e54347f480e702261fd43fb8ba910221e4c830905f0f7a3ddc5d04a49a91234fa515ceb71f5a1e8c5c149fb83f20fb4a28496b9ed21fcca5e478f80e216f403587a3172e1e3c57e82370bee14b411b8e4525f222fc07381131726205e19486ab2a3a410a3c7c06b00e21e8c5cb896b0f7a17944fd8b6d12fe22fc0fc840314562e4c3c7854b102e3ab48be80e70986176c6678a32902f152c23e84030f7a179445f85bd0d42205c29282f71cea0ca48fb478f917e2e2429f832900ee48acad8878e902f130c2ed881714673ac421f4a2b917e14fc35594cb145525ae4fd8b6d12fe22fc2de86ff12da25ac0d8951116ae28cc5c985471492039c2a28b890a820ca461e807727b9151626685450d621adca0686251d225322524c547117e535c75986a117121504a779093187928ce45f86ab0a722704515c86129dd27ee4bf88bf03f21bfc86392cf2292212c40687ab10c22e4c28b80e70a8e535c75986a1171215048b39522908b1a84abb4737a0560832290c8451529145e8e787bc825f08143918409272a3f1c3ad85211e4e1a5c39b407180e204bc200c40114aa40fc53a89fb14563a748d69033117e2924073832b29fe1fc44138f9324c629c435585390a2d27ee81f8fad14e9100675b8a2b214a29d4954832b295904be03889fb08020efc74e88bf065640cc07391ad24c655e421f93cb01761fcc3fb8f690f26083409781750a722d82200c9fb00e201ac81f8401117e09141958a331eee1ef481f83bf162e2d0c41e819923b22b9a519c32b077e28cc37f883d0dce2c12519cb13158a2e82200cdab14661ef481f83bf08062c5c5a18b4d0b764c442ab8b7b23c23ac414e832f28e60d241a584011e324c5c747808515a211fc8b084b896f70efc21f83212796030441e87f315ce3da40ba820c969b0efc51987bd168640fc58b8403169a10fc8f0829d065e51cc1a584011d1e09cc9b1864d079238c25a6c6ff077e0c849e5883d0fea48245824b43880650b47cd843f03ee29b258bc5e5077e2c4c0fc8a6d087e50b45b281751f6929b6a2193ca946740fc2d983bf0806238c21f832127961fc43f987f51f263da44218fcb14663f449888b17107a249c587883122323e6c53685c2962f2c4c4c481a3106221a47cd8b6494670efc51986ff107a3f7c5824a3394662e824fdc07113f6391449788be9433044c8fc8ea8925f0efc49749fb80e201ac1df87a313f62bcc8258b8293f74104932492f9fd21fd43d4c8431f961ea2488c7a50f2648aa40bcc15264a4f6a038c06b14be24bc81f8b970dfe01c445f83c10dce2e242dd88170f7a02f429f891117264bec23e854b048a40cc8d68e7503322d5c0bc8c76922301ac2f28a5f098a570c57e903301ce333c486d579087d205e0358817172613347bb8245235a4b8c0cc8b5702f20f245e24817917e01ac81f8b9714be143c29c86ab0bfa2e242dd8f770aa209140dc91ad040a06645ab81791a3a2f2485b8ed480e301ac81f8b970dfe297c74e8afd080601c440b8b93121a2e2448885db1f363ac45ab92f5110d2436035937d14bd205e0358a5f1d3a2bf437f83c1034616cc3558cf31712155c298806b14be16cc40b819916ae05e41e48d06902f14c4262942d110e1a34845407180d6297c74e8afd207e2e5c37f81a30f7a01c45c98fd120122e22038c06b14be1ef420181a30b6625b44b5807117124c444188f9b16ae05e4a6686eb8f3e1e847c98f690abb170c88c40718dfe17a42d9853508ee32144218811102e) (ReplayFast.packedGroup 6 0x266419290a513410c9637f8fdf10ea210c7c98c8525d22674561899480cb46642da855f082e045c0328f771d4a154482b8f5d1f7a115c12290af180252dc37687350a0a130426790e10387189423f918f096d019608b85b5082e01941228e3d2842070c1d983bf23920c94a7641c38b6a105c08b8065048a508471e81c3092613c456286e70dfe2ba2278cae11f662d6a249c5b5082e045c03282451dee46642af8a651f763efca0d920709e252dc0da8169223a1c247ac83c91a39070e0e19274864b2cd452341c3882e045c1228ef70a5a469468f87e514d101968528065077e21cc0e187e504032d1c4448b5a838716d410085f50a5a48a4032817510e60efc0dc90a52332157c19286df1f7e506c39c9203296e2ccc3848f590b4a0eac23a83eb14163a4c3f887f30fea209c7b48fcb041a070c08c80750a290c967b285b3077e25ea100c06502ea21cc2d983bf0372429408b91990b6a157caca8a651f763efca0d92070896119489294b704022f7c249832b1fd20c9483387f10fe6162c4138f931ed208342e181190a2a222488c8b728a2b2ddc5cf85151fa92f7e2668d752239124e03a84930fea10741f58c370be6314a532cf650b660efc36f897ba2364992439c1b9233216d42af8417040a1c8c2028b2925c64e5482a84cf0de618943848f5910e501961de90a500ca0d9c3f2c54117cd0d9ea418a4e80cb06e408b91990b6a157c10287232066101459492e3272a40a482a84cf14ca1b7c379862517be1c2419b83490b4a0194354957929a605c490983670fca25ea93aca1f148e2cd45255265865621a2909cbe7148547f64d08889132947e63f1888914a11dce20e87732a352806500888913c947de2da84c101ba30049a3425d856e097251bc5332b81098e51b8262a18b4e848fe43dd87ba4312899c53329951d663ad8758a00b0b4c8024e9b8bc63a6a55bc06b156d32762dc8c9ca15316bc89949dda8e62772153d473054d35962a08d64805b14c40164eb98b5a515253bd3a11d71243e48790a9023e29da8ecc5b505c60b6c052942aa3af15d457651c987660efc50f51a597ce28928c4c0ed27b145c660d942aa2cf16cc4218fcb235251fc0ce5141877e108c3f987f51ed2210c4bd947f2a353e161f886ff267a3e1420e81710fea50fc9f95135a3ae2dda890c7092281443690682d88e5750c43f946f1840a16d42af833f03721014a398bdf0e561bc287acb4f27722ba2876ca5707da28b27d9c5b303f2440c1f886df2af63eca82ac5b50abe480c90389692836081c0da8bdf83ea1c245ef4d39a40e081c0da8d388ed706c43b54d1f87e20ecc9688e931ece05c43fa858127e6210ca574be78b6a415224ac5af09292b5660d850692fb347c73444898abe16d4839870708224f843a986570d7217cc2448f5d08ae3ef40ed8f22891306c42da855f12fa2f9c24493a71dfe2b52874c36b07bd42b65d693aea0c327ac4f1906113cd42860398c52a12f504c9fa87f30dbe3da4a4d93f287770efc1dd87f5164f210c593947f0afd422e20b87b31811418682f8c84a077428481d505f8b6a14d438a505da79610fa822c3bf20b9264629885b5132245c2818c6f72145403e20a8578a0171d6c87f86f7231213f496b50038e46157c37b946f1e1a4b5a37cc6f928353d6e97585b528564d1c9098f5a9fc30fac3f34fd1975a1982757cea50aa23aba7dac4c128964a1c0ca4d398b6a157ca0d92031a713ebe39194731f47157c7528457292215448578c1b2a893e562f98cb49d5f3d7482290ae8b0f3a64a3543d187da1c6c2c3944d0fd60c5c19083d1087e0a4434e80d705bd241680685b5120a103c0dc811314324ce474b8eaf2b72481c77f86f30dda1894358953b079240ba759c11325f2103c0dc8a1929023abc0c985f3036d3abe2da86f729023b040c9818b0c1e2e643fcc5dd22611ece05e853f0bca3fa43f987f91ed21ecc89a820c9117062497f482f8d5620bc4454e578fce1cde21f80c10e6e4f2a3f3d1e11d620cdc90181f70fcd390e20186f72902062c0c98d9725ae3a8c988919c81ff15542af84cd205203fc1038b0b28ae3c6271ecfe30eb61e3c1224ba98dee4b5ca4081930eb64624290919c95e71c8c5798ba89c0316d4773823f14774e944e645158b821452437c18f0362103c9bf81ad031e06240ee86a904e24e9a11ac235035a3e5443785b903223f8451d836b21a535d638494c285bb130490682dc8a5f13142974a3b835a08d47ca8a3a9ac30caca264b8f888e11245c74d578e3a4f542dc8b9926361ab2393c4fd1cdd15e639385789aab3a3ca374d3992d2100c58f81f49a470ebc52541cb880620dc0e541f59da607d43124d1f8be6396268ed3f3240e480c0b383a6839725a4201932d201609cc78c81ca9a0f462c78c9028951b1fc43f988271ed22a32665c23f27a5238696b854f0aae155475a919d1c7a181c30488e083970cfc996840304a2072a297c52f21d932760c794d281e70fbc6aa832b200634fc35586a705e60bb41738ccb1a6234e404e8057193a03ca23dc55f08f5340678482e09587151c266840902262b0c2924ccf9da643a2660c52501f52e6e2cb822a961f176c14e869d23162e6c5874c878b7a06b411b83c5081e44ec97c8837022603eca974c7781ce14a23ebc3c50fad2e0e9cf8b8298e3)))) (q (q (ReplayFast.packedGroup 6 0x268475d8a7288bf019481886f71f7a419453489a1077a1f9222ec97d1ab5107603281c38b6a1bdc7dd94810326157c10287231d46070c33c919d160a1172100d441067e2bca0fad00b1751070e102900280cb46642da841700ca070c0fa82010a4210741df84f10aba4b347d98add12262b8c988840308be05c439b82dd865e0a7416e455d89e210741df841703860804290875b03ea01948cc85b521ea2ba45af893b03f229b421f8515a622100c197829d08be0b768f08eb12406441439a82dc89e310742d983bf082e070c10085210eb607d4032824512f63bdc97d832b0a5a10847d98e8d15c910865748b5f005a2d8a20ec41703860804290875b03ea20bc50f420183ea070c03285b52a6608041df85b3083a429435692cd1692274c195853f0372103c50c8e8d16951076a99841d0dfe10842c485e50dfe0efcabc843f018229b434685cf2326498c4ed44218b12276220ec41d077e54cc2da86ac87a32b3c1f24201838654cc0fa80650b6a264c522832b040228fc3d992a9214a53b2100c1f50386234c82b91990b6a157c10287230842177a0fac3bb082e070c0fa85210eb60ecc032820123f217941e88d1f280228821e8ca2d212e295a100c1c300ca07d420b85210eb608041d991990b6a0f4468f88cd144e1794201931108be05c472b445f88061c8c22f8f192a960a9a1e8c723038601940fa84170a421d6c10083b3233216d451688e50fc607e42f28a6d087e0a74201931107ca1f9cac98f1884030ecc2da851504021ecc68f8a2683eb0ecc0e180652a660f440ba81f509e21bfc9668a0b07d615744f281b91432279c26286ab0a621bac0e3858b1ebe44fca4588288abb282c1f592cd02ea16cc1d985b506561ecc7f488690fe21fcc0cf8a191f263da42ae8b7889e307d41e881c32a6613c485285b507661ecc2f2817513d61dce7dc8687964e1eba278c065214a1f8a0fac3d102ea16cc0e183b320ae01948cc85b50abe081439181f50abe1c8c10285df083a54cc1d990570b6a1f8c3d988c3084306e485b84051652189434383e487a3070ca9980650b6a0f4485283b323fa1ecc8fc43d1838654cc03285b5083a080437f83b307a217943d99579087e3fb4536868d0b9e464c931899c87a3266cabc843f2066498c07388d714d508061d987e30f6626820faca0b07d64e540dc90b7165207d419b92030dbe1fa48d441c383860efc1e88201084213c49668fb315b913c60e183d1040210843d190f4884308041e881c3077e16d421087410aea13c2210c3d1038640fc2da857516b508061e881c3077e10843b987410dfe4b3410086e71fbe274c421851b190a2d2a3b9ce4500ca070c1e883bf0b6a4294356cb5f0f66277a2c4c32b2af24502210c3bf164e1fd49e5890c883b1d6c42943d1838616d41e8841d20964b348eb81c3083a282c1f5904b07a205d41df80650b6a108458085e51cad108620e86ff038605d42d983bf00ca56e48cc85b50abe3f7c593887d10fe1fd43d7888f1dc63d3c9e594ff0b862cf421f8743033e162c36086bf092237fc225869328c63eec59486250e6a463c734441d87a2070c0ba83bf00ca16d443989e30eb61c742fa8b990d5a14b42a78eb50dbe40fc53185e50e3a1d6c0ba85b3077e4f5482886a107d610843b9841d160616245464a6396e24ee458049e387a2070c0ba83bf00ca1f8c2f28b270f5e278c7ea821103f22bd24f1c0650fc617940ba83bf0b6a1fd49e58e931fc210fa439c5b5082e091477b8fe30a5a1f8c2f287b3138627f40fc87151ee10f4672281c3077e01942da90a510e64b341e88a6313c61ecc5b84a6383860efc03290a510e64b341e88a0b07d605d43f28b27140241843d781b90bca413a1e8c06523ee0f42439c3bf0b6a1f8c2f287b3164e1fd43d793cb1faa10fcabc89ea87a3157c39182050bbe16d4931957913ee1564058843f193249020e1c1c307a2287c3d1882f9f5a292a1e8c1c307a21bfc1d98d1f144a124e7ef8f5511010f460e180652b7246642da83d10eb61c745cc8eb50dbe124c3568a2527ea293a356c5b50eb617d429683b30e2a1fd4add8e9289271d6c79343d1876601942da87e314d214ec38a87f51a45070e03285b503862914521853b07a2146c11d8a471fc611dc2628a4b25fa47c451f43d18386290c0328a450a7647dc4c9832b017a0f4452592a9105e28fc9318a4687a31d6c4e58cc4838739140e142299fe23d7a0e1c0652b7246642da855f03861d6c38e8fe30bea2e642ac8eb50dda1ab43a887550b3e3fe411282291d95070e03283b30b6a070c4cd899923fa14ecabc871529e210fa0e1c3b30b6a1f943d98a6280cb46642da855f00ca3a942a890571eba3ef422b90af18023beca5b86ed0e6a14142608025099e059c0e1406580ca16d420b84931c7a21cc1d983bf23924d14a76899303f229941e88a3e94cb1bfc2d788d323321c8c07f8a47190a210c38586df1a7125ee4da8fb313bd21ce1dd84170b6a124c71e806510e6287c7c28a4a90e7105c2da8e3d0a2a21cc5348f85144921ce43986ff1f0a22247ef8a211102238c3fd905c90e7105c2da8e3d0b5e466451688e503f221cc5399337087e0c8484e90ed0e4603fa439d05f0fea504c9e58a5711c610fa28ac98f1a3e2682249c06520ca124c1d983bf1325124e03290650776) (ReplayFast.packedGroup 6 0xeeca488fe90f661fc43f98f931ed23abc577894b129206b411b937f25f60fac8ed8b7887770d9ca0083b3039601942da8fe90f661f943f8894715da25145b881ad046e3274a10937f16e60fac3af43678f4601941dd897f0766072c20d836713d6425c9fa85e50dbe3ef4500436788360ecc2da8fe90f661fcc1b387e2883701941dd897f0766072c20d89fd13d60fb4a098f670fea1634904441b87760ecc0e587e51d6e2dda1ddc1cb00ca16d42af83bb08363b9c24489b7138607f43ad85f51d4a26f42f2907320a2126c1f5857702e2124a244cee7292240340d682370eb6230c46381f488370eec0e580650b6a1224302841b0eb61c742fa95472b5a227c6ab855888370ecc2da892d13861f8c5838ccb047e14ec38a8b110fea20ac43289910a5e1a8407381b11c024d240c48327294a106c21f83eb065e3482302c3b300ca16d480681ad046e1d6c77b93490a5a4e2c0c486050a36230c4fe88c70e2a043c3fa950d07d655c2302c06509e308dc77b8e450ab1124e108902b1d2512261dd806524ce12243d189c2891313ac0328c9d24ce40340d682370eb6230c0fa43bb876616d47f487f31ed20eec75787a321150eee2da83b30f661f941dd81cb00ca414c5808b070e3a12247f143bb80ca40340d682370eb63bdc9a487e309d615444ba81f4875f45c463e41f5881e4dfa0e5c06520a616d42af872303962ca40d8888b075e1bfc1dd81f529223b9c82b90b70926229c45489b51f4607e44ec84f10b12276a278c3f123b6452c449858b0f7e0872249c3af1a3e01940d885b50abe07d485b90571dce52441dd888b1652072c44f88a10b1226fc1dd806503ea3b9c0e5889f0e46222c4508fa3137a0ecc30283ae83eb0eec1d780650396414c0fa8fad083b16d44da8ae124ce332c11f841d15c507d61d78d1f00ca072c1d783bb076613c42498ccb137626f429d81f489270ecc2498b031602181626285310af9124e1d986ff092513c637f87230abe499c64e84eb113e26ec7ef8843190a341c4df43bb875e3eb41dd44eb8b6a111407d8d6d1f761cd491443bb877a01942da905303960eec44583af09d61ecc57144eba0a62454489832b0e46157c64e8fa315c215046838ae508bf1aac3658861104e3e4c4e243bb86560ebc032888b03622ca40e585b50abe0ecc68f94ff0fca1ecc3fb88670776248c58089212922415c85b86250a2e2c242a584f087770caca7f87f31ed23abc0328c9d075e0ecc3f28d1f03961c8c2af891f123a341c581853903e90ebe81f806520a60eec1d7897f13bd0ebe1dd806503622ca481f81cb0b6a157c1d9845f03f225fc46188c709d61f8c536843f075e27f485b8e8f13023a8a1d7c3b3207e13ac3f185b50a761c541d744eb877640fc03283b312fe231c461888b0e46157c64e8fa313fa341c502905f075f1fd41d7445fa07e16d44e18ee724ce2c1c3f190190a761c5419388650d9a529434591ff087d0eee032888b03622ca481f81cb20a616d42af83bb127624f422f84211aea13aca4890570b13152c31284f18d6229da275c06520a60eec81f845f16be14fc19585b516b613ac1de871489d71e4429e445f877a40fc1dd806520a624f4391888b12763e8c3f28b5a87770cac81f85b5076653fc3d987f30fc63da47578065207e16d41d987b30fc6327419594ff0fea210c3f88ef307761f940fc811703961c8c2af897512ee341c8e58b9f043614e4302911b174e10fa1ddd03f0396019482985b515d20ecc1dd908a883b466c57243bb8656072c032905315d253fc3f287f3160e0d9e7b48eae864b45349754201ab0e176c95241f58cd211720e5d06b00c903ce5998d5480cb0eec0e581f500ca0ef44448fad1441019607981cb03ea1bfc3a080652902064c37b91990b6a080428d953304763b0477b860f11c203d418b83eb2552294452993ff149d080607981cb03ea16d403286f71f76112ca408171040210fc1908fed2552083452889950f621a3429f882109d5080607981cb03ea16d403286f71f76112ca4081712332157c1009057064a51bc345869306ce0eb40dc9441216e49ac31243678e8247e48fe832b0a7e454443186cc864b415c0c581930abe0c941d681b9216e49ac59943258bba222446a91308403019407994810316064c2da86f71f764664760919d0c1e1fe4a3740f3839607d4032948102e20804192869d01e6155406b8572864b10fc1908b7b25522882079c1f50396080403280f3290205c41938b7a81e7105c1228a2101e6263a100c0650dee3ef40e581f52902062c0c9919920ca0ef43a0888906ce0c9446a85af06563ba4abe916b07d6294c2a381b6839716d403286f71f763a8c31e94810326466410083ad039508060fa8f8500ca0cfca20948103261bdc75185b51f7608048ce841d2332157c20b88cd15e6390c21f8335048a2952100c41d03ea0194a4081710dee4664725843f06422dec46684f083eb019420b845f03ea28b42ae83bd00ca52040c985890b6a1bdc7dd8ea3233a105c22f81f50fc628b40fc88e52332157c5368201087d162620b806508be07d451688e5233213c42aeceb714ad13c6a20948103261bdc2da855f1d46400c74882091e321c24243938488bf019481888e50b6a1bdc7dd844b290205c48cc841d14ae117c3f185e51f721ec44108e451d66)) (q (ReplayFast.packedGroup 6 0x1084380843f064200b403885e303f20cfc2018f9d077a122414893cb0dbe1fcc7518f690fb61a2c10882c302e2095c1c044218842428c36f84888843108403280b712fe1572380c7a314951086a1680b712fe04cc210452f805a01947db8070884340fc52540b780ca3eb405b441d8bc617943de40b78f4602dc20e852f00c902de3d180b700ca1f8c0fc896b239d02de20e80b70a8e1544032802d00e23adc5c08b7701da2c5a05bc421005a01c42f18065016e122c2a08701099a1a7472c85050c6e1f7205bc421065600b403885e3083a01940fc872b169a0fb4a42895512a602dc2dd81b10a891cae2f180650d3a35b453880b501a203644fd8953016e2ddc43d85bd0a891086210841d00ca1cac75b8b808e570cac016807100ca07e429c942307da02dc1e283bd1c5d1086195802d00e2178c20e806503f204cc5a783ed13f6508c5a680b51bbe2d8a20ec065043204cc20b8421207e277ca1691c5066a10fc52a83bd083a0912382c3bd2139108601680710bc601942108701887e0ef43824421a85a0ef481f8133127a24ec195802d00e21c8c03282190e02292c20185bd03624784758834b0bae1cac21087e31aea3a3c75186df0df620ec31a890b16b51cae2ed893d1276392c34e8b0f0df62d8c32080ed0a0a154442f8b5a8e0b07e439593ca8e0301948268f79017a1b7c72587e280cb0ef4032802d00e216ac37f90590e251b9e988840312d247847588ea306923c647479317010a11fc568804d09711a961de92e9111e210c2d5906e881b0eb41ddc40f106e10321b3c53508bd043e4218c8480cb04cc016806500e2043c2de8ee724ce08fc2fb92ab0a5a153c3f195a315d22c1ca628b1083c343ac0f0945a821f043c032875b2a92272c734431f8dbe428a087c10f005a01c418f8a2c821f3914032c7a30266019408789c31186277c46387d6821f019408783bb06cd1036a8691bd14050eee1dd802d00e2178c2de81b1078a0ef42448fe917ea38c436f87f329821eb41c143bb83fa00b403885e30b5616f4099893b127a2ba463d82370fe61fd42fb8f69102214b48e78fb916be05c42a8942128b62d6ca2e8b6286cf04cc1dd895312aa1f5c57a4065805a01c403289a1063f05dc8224065805a01c40878065087e0c7c05b802d00e2178c8388f690fe60ef49e540b786ce295a032c02d00e2043c032832b016e4dd451640b7805a01c405b8b151ed21fcc41640b7805a01c49ba8133081a1b9c2a885bb0d3a35b401680710bc6239405b8bfb077a3fa43f99441037242dc7b486a516c11b9e016807106ce29a404986690d5b01dc62a440d86561ab2032c02d00e216ac52b8af5065605dc1df840d0dbe019437387e30a7e01cc488819c8dcf16ec4aa89530d3a4adc2ea85d90e3e1c842a885050a12116c22c80d121c22f72032ca5716ee019403a854121121b9a20ec3c51be910362f1841c821f40fc087412fa58e51cc747410f821e41ac099841715d2270c496892b025e10fc18f80bb2a220cd43d9412f821e41ac09987be821f1c8c0168417021e1d6c20587051fde204c3aa82450b2a166c3808fc7025e08142068853131655e42fa85df06024e546148e91087e13d44fc8822821f1f3421f83210f9a043c39b8133087e46b44ef831f0d591f3609995790f7f50b457447b381c2327a39bc36714591ab61b38a4a8c0b19ec3e6452f9d6e27aa244c327091113c6268916e892717cc25c441d82ee0efc20e4489877a567a20ecf7b0b1a40e21b3c3bf0846432c3fa41cb90ae01c2099c3b3005a020c038410f805a01c2032d13514ad00b60168065077a3e12032c489005a0d9c0e5806520a604cc24981fd021e3b9c4da89d9046e179477b92fb0a5a2a2c4ed410f805a019482981cb06ce1224099841d035a08dc9a4938b031213c428d88a71152043c8b444f180ca414c244802d06ce10740e5813309e1124e2da8add13a62d2411b8ee719962d1c8cd8b4a8267414c2da926709d6274c45389b525d208dc4478ef71eee14b44eb81330e2912260168fad005a0d9c0e5806520a60cac9548add126624c40d6823708374d240fa402d86ce0194829897f005a1e8c4ef402d86ce0194829802d09d612247528f5d1f7a1d6c0c4872f12763e8a016c32b083607e41b3806520a600b41f6841f0fe63da48e787a316bd00b620d8367039601948298b4f126624c45a4875b1aae00b45a5448988360cac0fc836700ca414c24483ed25ce508c20f80e70fee219c3d18b5b16c6150442286ca89130d9c0e5806520a61e8c5a7441b86ce072c0329053077607f420d8ee709122ba44da875b06563a949b98ae289130194829836708363b9c0e583bb03fa403411b875b1eee24ec49e89df16be473c8158c7a88370194829836708361e8c574441b86ce0194829900d046e1d6c5ad841b2b3a277a20dc065046e414c1b3900d0eb624f449d81ad039616d43f283ad10de07ba1ddcadd214e2d3a1b3c3671a3e0d9ca0083ba83eb06b40fa43bb80ca106c77394910776072c45689b7115606b411b81f48837106c1b383bb039601942da9401091226dc5778aed199608fc8cd8af089130d9ca0081cb00ca06b411b9349271605c496883eb1c8a22b4455937e88370d9c1d983bb0e82072c032940124ce16d44db8b7520c10eee1b386ff0766072c03285b52802) (q (ReplayFast.packedGroup 6 0x42ac59987030fcb4e3c8aa86248ee730242de8705876e1c122e0c02d03f22d648f28b970abe06c42de897112de17045c58573a0ae15cc2fe45c1805a25fc5ac81f913ea47944168b96892300b45b7855f036216f44b8896f04323fdca4f941b02e2112c2488b9517be29c40519536892307e423b8491101a203c8ae8f690b823ee232cc02d03f225fc4fa91e5172e157c0d885bd0e4619643b987230abe16f44b8896f0bfa392c3d9d4471ab5196601681f923ca2e5c39183b70cb11dce60483af817a0eba32cc02d12fe27d44b8896f0ff22e2c2fe8c090a7e2d0405e9329172a07742a58f5b196917f67d181891eb914f6194853c877725fc45f439b8d5625e216ec3bb07360b722b9d0b716650e6e3b0843f0736173c2da94bb25ba43fca9089b50a5a2ba42fe8add03fa4b4c1d6857322ce2b8c3d791ce8bfb26d460287232b322b8c05e9171197d173e0de87e487371d840de843f0eaa05d468b8efb18020e6c3b090ff0a5a4b742da9521297605d468b83b9065a383c91a8c5d0ae650ac65f8125137a26dc2f287728ae73a94334897c873752dc77d8c01087e1d84a5d91990e460fd496385730d2621ec6a7804918ba369c13e8dd107260e6c21c82c907bd15ce3b090ff0a5a16d4a5b932125ba466460292c71d1e463c4be42dd877600b444382dd15be39140168b590ae62d5c0bb85e313aa55e45a281fd15b608422b9c02d13aa1bfcabc8b4503fa1c6c0dc85cf16a6473c3d58f9321e21d0c1f586a10ae62d540898905046217cc8fd457383fa00b42b98b528b9f06e42da855f005a24d449b81bd0b9e2d542fe8b51216e196216ec2dd07751a1e9fb8c8485bb06f41e482dc8cb3415c8cc869d1eba3ef432c94b72041196622b85512211173e2da855f03721a742a384cd2166508428284c108c62f7c1118225036d1616039807913d915ce2f284db8a622a2a16ec02d110e05d40de857315fe17a42d983b90f6621a471c8d0515fa30042da82dd15d654dc38d85cf266e153c57c85f71c5e179429d858515ee130c26d8ea9026e32ba2e7c02d0b6a2fd457f8afb0d5638d47fe8ed50dbe1c2432c8d1c85bb16d420182dc8ae706f45038573077238e22b9c02d110e06f40ba85cf2af20ee46828c011df639141dc85e902ea00b4443868713c21c6c01683b90b6a05d46a593290be615cc4f7942b0bca32bc26d85848d0f34142da802d110e352c99485f30ae650ac6578127246a31322b9cd050d3a15cc05a86870419173e0dc802d0772173c01685b51a964ca42f988230a7e14e45c58b91172a1a7426695868b0b07f40ba8fd50f561ebc3f78fcb0b0a071a434c1bd048a352a42fc02d0f3e1e847c98f690b8608343a180b5017a2da434e8a7110a7541c5b5482fa03e39321e8ced307a11f96035819902ee345a3d9c6ff1365173e72289f48b074b84a07451f8a3e16921ddc43f005a1ecc91283bb15be2bfc2e78aeb03fa160c8f28afc8b0748940168aeb03fa16f43f285f70a5a20bc57b92fb1eee2bec2c18af8905f16f42fb852d03624d240168aeb03fa1bfc56f848b0b8e2beca10854f15f24e2c4dc85e5017a05c410a882b90561eba3f2c02d244a1bfc57581fd0abe06c438d8919123616f411f89b9105e2bdc82b90b70fca1eac7c9876f0e862bec350854b08fa4d942918703292920be912802d047e26e4416c1b10b7a208a415c843187914662d785410dfe1464642847708be204408f84968b9f00b491286ff15be173c3df8afc8b9f00b4912891912362b7c21f882b080606c48f08eb126923c642e78af71d8e0e2c9c145cf876e16f42fb852d24de00b4912829d091616bc2e3871515f61ebca10854f15f226e42f280bd0b9e08540b88ff725d63d6c39a8d008b9f07dc2e78eb107d62102415c55f005a489448d85bd047e26e420181b111162ca4758882315ee524485b8faf025e2be4a6385f30a7e02f465a48238abe122c2a08813a15a25f23fcc55f0b7a122c2a0932912fa075c85643bb8fc601c4ad18237244a00b42d587f10dfe4be408983bb075a442c4ea8b550fe70ca4abe47f1805a2d643f4d0630dd2519a3f1c237035a4d24912802d0fce1f8c11b81ad269216f42fb852d005a143c07d86ab046e391497c81f501ce22c4a8e92e48fc7103c97c81b30226043407d89650d51171e37f86ab0fc611dc2e347e7846e00b44b7897108351f9601691cf1d5e2be23f1c6ff0bd2321423b91808f671ecc3b0832d1c1e0ffc1fc843d04860ca44c743ff87fe08f421e47b3805a29045308a232af229340fe87b323ca297a3d9c02d1c8a55e4526840f03721eca3eec2a105c11ece01689970e3607f43d98a59143229743b7888d1ed2473c7578a5a8f6716d437f802d0b5e1ecc74b92010dbe1c2c43a887710863e4c7b48c850e86473c52e86a12aee296a3d9c0e702261eca3e6c23d1ac50d5e2d78fdf06ae1c2a3e1c53f14b51efe1db910a883706b420d47b38a3229723d6c429085a37d23aac7c300d51cde6578df505763652395c403053a4784758834b1d1e24e459647058a761c52380c14d029207b22aec259191914be943921909821fe2278d19d05c510865d686628267002c27840b78e6a0b82032c32b149100b629780651f5a1e8c05b8133084210fc190802d00ca25fc03885ab03f208648768704826704cc03280b712fe) (ReplayFast.packedGroup 6 0x56645cc90c1075d0f460e380b7079e1d842e7832d1c1e52ec19489de879f0b7405b81c7079e426403543cf82ea06f42da94bb0ec24b7468b8efb065a383c91a8c5d050239a46e8865308410ebe9cd82d8838f0b7405b83af034606f410c802d038e24dc49a93cf0dfe0f3c038819902ee214468b8cef0dbe17c42f982451c961b9c6868b530a762d421e7c40323c20d240168935126e16d41e7901307a204dc357920d15a10f461978403292609cc39543cf805a42144ea41c7838e426403841c7879e0f440ba81a303f200b41dc9367038e1e843758f6916d6084499b85e516d10f460ba81a3005a0ee49b386ff038e217c4f043cf837a16d40ba840323c2480c36f9378875f02dc16e802d16b205d40d181f9005a16cc1dc90991636071c5cb80b50f423da410885e517221a745388eaf172a2e2c29a85a686c7329c5974201a02a20ba05bc2dd087e02dc3b0922506c608041d7875526d228fa1d7c761244a52ec1d783bba6d226521d7d4bb0ec248941d7936914a202f45a08cbf0776294a1d7c76121fe48942a8854723d61c5c9b48a4f0a32294a100c761244a292c3aa94bb21fe26841d78a6f04022d0465f8a7307774fb48fb43af8ec2489434e85510a8e1cfc5348a730dbe160a1b1c76107ea4b1c7e4869906c61bec36b91e086c71d84acc87230b6a52ec28a832d053a4434a7e4201a3c62682097cb6d273a2e4a05bc43f092200b41d780b7025e0a94100885707750a964bf89d4840308040fc802d12fe27844f793550e360fcc2f2888d0fd60f3c9aa888f108622347b481f9219241a41e88fb88403157c0d885bd03f200b4933869d1ada22c44f086ff26aa1c6c1f9888d111e1fac42183cf06ae15cc4f6412f83f200b409781cb168a2d5c37f92cf0bc645243d5821316aa473c05a8c7116a504be0d885bd03f200b40978b450dfe4b3c8a487ab16aa473c5a98eaf2842208c5a8412f854a1bfc09783630a4104be0d8812f04024ce40fc802d20ae152c9b288df0e0616248e787ab259e250459987e48b13257c5b486251096134c7a8452183f200b45c28a9316cd0d8e37f81f9005a16bc7668b691056473a152c69d1ada157c0d885bd005a0a941b194210a8e133453895870a0a02d4231882316ce25641f990c9259e384c5ef88750f562cb410686df07a30d5488d43638dfe00b45b59509259e384c43a87ab06ae3abc5c342a58dfe07e40168ad30d5645248d08cd1138216047f888750f562244757911916ce170c7ef83630e1508060fc802d16d62a4c5c6412f805a2d048a48b68816f06c42de843f03f200b405b897f13aa08045ab83d116a6392c15286df0bee5084296812f16a90f460168b570b561bfc49a89370e4607e45a091cf16aa1ebc421840323c23ac41a585d71aea3a3c83c42a58b56178c01681f90d3a566472585f30dbe14845aa84cd14e2141405a844b1312084a100c02d13aa10fc39181b10b7a0a941008b530a2a3f4a152cb290abe00b44ea8935126e1c8c0d885bd10462d442fe90b70b822d4a05bc43f03f202dc1e88589054a06c49a485bd0bee2ca4016872312fe22c445a89ef0a2a1dcc2ac93391d1e3f4439e8cb71cc643742728e508ee72ca42af81b120ae1dca152c58916521c8c0d885bd005a08fc45888b513de14543d993391d1e1cf43798625054a0b8490682688f6708fc45a88b11652157c0d885bd13e214c432c89ed20ae52443b9d0b71d1e1894152826905c119662af848b102516262af8723005a499c34e8d6d1c96327445886df0dfe17f44f685af0e16210c6428d0713e102de0fc80b707a3479403840b7887e06c42de80b70bee08041e892fb26723f446ad45158abe45c21e8c55f022e06c42ac90b70842356a100c55f087e392c7bb86f3275e356a097c6ff15a61aac28a91a0816f06c42de88230402222c08b81b10b7a04bc1e893390cb252442a593ed11be162412a801d049e094ca1580b71785162682b8b290b11196659481170e4600b44ae8959170a170674780bd0a7e4b1c39e85f30de63f6c65a820928550f46594855f022e06c42de802d01f625945c68b87017a14fc82b9491216e3a3c7ed92c7298e3e52097cb290abe06c42de802d0a1e2d04110853901f6257c5c283eb20ae42dc09783d11d1e17cc2e08b2c84031a74acc8e4b0be608022e0c0ed0d56338472e82f7060224e2100c2010dbe32746b6855f0e4606c42de81f9005a208c4ac85c10a431bfc0768ad30a721aac10d8515a2b2160443a870a875f12440168a41075e293486485811d990ebe016821903f2290424883af132e479452f85b511b2236c471865914b21454290465994b616d42af90130dfe122c2d7853b12fa2eb43308eb5231e194432686df033e1c2c679887514ba3bcc2a78c7704350ebe37f81f9043200b408b824523ca297c1d78a4d07e645249678e1314ba21d497d835714b10ebe77b85b50abe045c01687230cb20ebc52d46598dfe392c2a885470dbe2964a3c8a5c840335b439182010bf917066838b86892300b453085bd005a2d640fc897f13ea47945cb86590b8212446048b41239e2e543d792fb0e0a2e2a248c5bd0bee14b401681f923ca2e5c2af81b10d3a3ddc5c585af0f6612422e0c02d16b207e44bf89f523ca2e5c2af81b10b7a25c44b785c118122d048e78b950f5e4ce43b98b8b20ae)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x33ea2aec7350dd234522a2c175037a0ab481d83cf081a0f4422f91b0892335745e48d2a87a316d42af87310e6a518c96b920702d23c341e8445f8ec210861568334881b4fcc39a82a4876b00ec87980da875f0ab481d8da721fe4bac1d78cbf289603821d7c0bb01820b0439389d885bb0ab481d82dc86af0ab412c83b51b4e253471c42dd8b6a43fc10b878f029e05640f042a599ee34441608c74842b2b7c109c1a31fcd0786156858883971c244c141c7838e02dc15681cb03c248943b0821504260a94522806b018232fc07095491706290a109c2150ec248940fc82ad29ce3a944c98a43017632fc16e806b0bc6084c2a087ab1cc23bcc413854719a2291a10ac761244a07e41ab82a500d606640be82152a9247542e286e929450d5e3b092250eaa1d8475294e7244a0ab42da903b2452369c16e8cbf01760aec4cc836713390b762da8fb483c31d8491281e10f9a287a0f0c761244a07843aa82a58ec2489415694bb1fda483a0f0c761244a1d543b08ea529ce48942da90ff2a4248a4296898f0646078210ac2ad1fda038463c41e1944a117c51441cb838e02dc0f081f90396085420e807105ba25fc0fc802d054a14bc0fc817d1d7d0b760168a410b8a296a10ac21512fe0ab42da855f03f200b452d868d0bca030410987ab259e29343919415197e32e439a94630d3e19e41039206842b07e4016821505ba0a961528b53239e1ec44338b3e85bb14bc15680e12076157210ac52f055a038410c824518f9072e10a81f900e2178c01682dd0b7a072c1528937126a02ec10987ab0f623bcc413879319a22d540d885470a8a2d442a08d8e85bb07e401691e514810856156802d207608549338a4105ba03540678357149a1c8c1d743578dfe00b41f992cf1c2621d43d583571d5e29621d7c5b51f9e00b493388d909d6157c07f8a5d165221ec1d78a5920ae43bc85b8cce875f16d429a865885bb499c46c85550b6a1e3c27590af14b216bc7668a4d0e4603fc52e83670a6a32d415d8d9c842b0ab481d85b5043200b410a8c9d05ba0a9405d8323075e3bdc6958c7d1a7e140476c93d6875f00b42da836124321c8c5a293cf259e067c3d588231d5e2d421b0ccbf0be642bc65a854116a10b7610c85b5042a00b416e83611eee508477b852d0a410d8610c85b5042a0ab481d8421043200b42da8215055a40ec0d883610ad23a94296865913d90d860d885b50abe17cc85783af0e6a1a5c9f993af03ba399c6cf83611c610b762da82ad017610342fc8ef718fa13fc16e9218881b02ec156903b0b6a1034210d2872432108438f872328960d3c5eb440d997e32341d7873527e632f40ee8361195d0ebe1568335236108560168245132e0c8c10a435b82d648520f0c1c7016e00b41ad85bd075e15cc2fb80710a5a12440f08adf15f205f42d586e901821714346907e83c302dc0e3835b09220ebc2b995a300e2178c01681e125f641ac2068b5316aa2d140fe84da83c30ab4070852f005a0784659840d0b872d4c2268b508a5f00b429744918b7a0ebc2b985f70a5a01c40168f77284212442de9421005a17dc2968f77081a2d542e38b50881b1bfc206910a8ae700b411b823f15be26e48e68afc8a5f02ec06089ee875f16f401683af1dee14b42b98ccb283e14ba2e0cda319760ad46f645738b7a0ebc1568217005a15cc07087e313722be405d868d19721cd4a3191571d6a32ec97d92a68b1346c48e194631e0915ce2de83af1dee14b40168f77284214be3f184908a4327c42e389ec89232bec2e38af6875f16f4156802d046e08fc4dc80bb075e483c01689b91d4a48a457b8afb06460d9a1d7c5bd046e00b411f89b915be17cc2108cb5075e14fc57c442199324a1c90c871f0e461cbc1a78bc2875f32d4857854115ed0d6e0168a2314821bfc1ad8a5f02f2178c94d435b805a0ebc77b852d06b6146c832953314ba296c52c86ab098a4ef21adc02d0b6a17e41568c991482265c1e780bb0646323464f821514b61a3465c873528c64af49018cbd06b6490a10acf772842085452c43af855a16d401688d911b608ec4cb80bb075e14bc65f43d18cf21a7a1d7c02d0476265c05d82ad0be60f3c65a83af0f850f3e2da928724321cbc90343af996a42bc2a08a58842b0d9c52e41c7816e071c10a9225149608543b087550ec20ab42da94bb134202ec65f8fb501c108560168a610b7a00b45ac81f9055a25fc4fa80bb23ca2e5c1918215042e3bdc63e8d3f2432568416ec72f25ad08560d8802d0b7a25fc0fc89f523ca2e5c2af897112de208c5c59057216e2ccc90c85fd197e2e4429f8f94838f071c525802d244a2d620e3c1c7016d08068df8da6838f08040e382dd00d648940be85e314ae418c0fe883f0b8a1ed4537821529ce02ec4d042dd838e48940e385b52a4228b2100c1c7244a463451641c7805a29840168aff0fce1fc403840b7887e0f3c16e80b7038e0f440de83af0ec210842e78d631a2e52ec77d92d3040248d41f98c5d00e6274a210c761037a05c40bb806b0b6a52ec9f992eb0bea0cb470787c90842369c1438c5c88431904222855f110a12a49c3808d23d6005c441870916650ebe1d787610b9d0ebe21085b529760eba210c17102ee01ac2da94bb25d60cb414e87610e46566428a9538875f0cb41fb829d0ec21c8c7588f7d1a2e) (ReplayFast.packedGroup 6 0x7fc08749c18d724f8c29149bd937a265a4dfc3eb23b926f61dc89d493770ee456f412f825e2e5a4dbc1f915d526d62de915e93672fac5d581271765267638d94a8933725a44fa4999917e1ba44ea496992d226e24cac539156926462d788409073084422587af107215ba4c5c1b32571161e2c3914493131aac50b42a587e20a924c1c2f50741260629c90d492f714e4a9a49798722448a4bbc8650d9925d60c8876a92d705c43b5496987e627824aac1230252304a4a9c12718d5252e0388ab69293252466a429b80a60a6a4a4c1191921038628080e090af215c72c49478726550a4a2c18b1e1d24ce4998c18927b30d46118359189124ee943820a926f2ccc36e8e8e926730fc15a8c34925b37a415a8d9e925700fc1344923856232d2490c4470892330215dcbd917d20aec5da491f9b06141a48ec7c317d1245663a8cb30ad632f2489c3cb069d24462ce81f092172f948ca8bb4920b367c65b82b51bd1228684d8c7c90270664450472b90261cac6dc48e58d32271a407c2c1197d1e3e3c78e068eab1d5470346eb8dd6203c62148e38012004c06d48e1828e47a246bc0a505961a8a407c80f1c09234e6f3923f1969233638e91ea918f05046ae48c3829a3572460c1e92832463a456c03f26dd204e39588131b1522a61798ce6914328ac035489f992a32bc1418c1891271f2437b916082f305e45204887987e315c15c8c18838307045fa487f829200ec9a948739bc638cc15b8d9490e321c4ad98dc090e321c413e8e371b2921c661a827b189921a630b8655164a016c9d4808a90bf372c718827b1b3d215e728848f18a920b64168e6286bf0d7c6c8835519ed0d7e1a9835f1a050f8612a83e0907f367c718828918a920be6728c6d0582334a416cd9f056e37a2415cd9f18aa09f46e548299cb636741608cb4904700446d580dc902709f4621480f824233720f2c1e503aa16923fcc3690db91fc6009800b01211f9e7128d9d06b234323f2d0e104651bae3758c53024630823f1c03f25411f3643d83a68197139452d40c9808a013428540038192000c06547a1822a1e8443847c3800a2ed23d9d161094e43fa3d0c06102291e4e6018b3917f11e3e62a828b1c611dce15e8e628eab367c1438c548e572744143827918751c9e245846e8dd704ac08f8ce08dcf094c76986848d5f053c6ae465980760524a0c45fd80a6048407845f989163ea22e7c2ad04cd171625786688b8712cc22f457380ba15721e7c6390ee103860a882d501c10e261c483ce8ae3129c784455d8076052c94845138c7e0b4c94a445f8c9a3bb21e8c63d22850f3e1c585a4875f00ec9bb4367a97e2ae21b0c99700ee29621abd43b154a0fcc55c42dd848a358a152c3ef136d08061008b9107da2df2106d28b1e7908061f883f316d1071e96b84fd1ded03fe26286ab0a6203fa087c71b25b22234a3540ff8bd22064414888d1182144a05bc0b7038e06f407f810f04020b740cc4201821e080407f81c7016e345c0bb82dd0419085619893a2841b00b42e78b56821f080407f81c7037a02dc156820d033230048878cbf0176030408789df13b209ac87f8ea51b4e151c4eb82bb06ce276a106cd1702ee08341d785ce841b00b41d78b56840302dc07f81c702ea0d5c68b410f855a39bc39f82c1040103fe0e380b7054a08340de82ad005a1d845ac8937126a03fc0cc8c0107a2157c2da903b06c213047e18195220a5114832816702d6053456f845f03461bcc37693cf163e333a07fc02d0ec22d6437f82ad01fe1cc439a93f316ae05dc5e3810f08e6342c10a8b532962170c01d855727e234342988b54842b00b42aa8d0d042a0c7467f4215829a05247708c23091e2d42087c17718ea05dc5e382ad021e33ec15a921719ed043e01680e51d3a085207fc02d0ec22d6437f8935126e03fc5ab85e302ee2f1c688868d16a6155468686bd0136343c68986df0c9a2cb439e8b331daa18dc59840ff805a1d845ac86ff0b6624d449b82ad0b6a4fcc36f872f06c250548328f5d15be2d440d193cf01fe1c2c0878b5486c30ab481d8761005a46c418b836116a603043468cb886c31d842aa8a71215e2d541b38b50841b0a940e380b7037a0ab4016876116b208340cc83d106c10836016876113aa02ec156820d0e621cd49f98b5702ee2f1c6778c750be611cc60d8d0d01b6150429c803b16a24fc45aa420d805a1d844ea80bb037a0d845ab8177041a33bc68887ab0f5e17cc7c988391a1a15c435e86df29aa43f21b0c02d0ec2275405d82ad079e31f465c83610d1a2d4a22fc2ad1d461cf43428f8a854b02dc0e382a508bd1036a248d5c854b06f41568761054a066460083d1081a15cc05a8175041a55fc3d7440d837a0664206814d02a23bda206c40d037a0ee41e48cae881b06f40cc82ad20760ee420682c107923652206c3c91c650a960ba82a519fe1034038855d055a344415e82bf056633dca858cfb008a49740528ea326391036156903b27e633dc39a82bd1a210a960ba840d00e217142ae82a48b8b05d40a68cee854b0ab415287b71a1d1036156903b25d61034ad0814d1ded117e0e3845f016d162669f8c7d057634aa2b9c2ad192646c4a7b87230d0915166578d95056a378a22fc175037a15140cc807108be33fc2b9855d1a2115ce15682bd057e0acc67b950b2ad2)) (q (ReplayFast.packedGroup 6 0x27a605881570e12184c0f081b10b72414c1e38a89085627a459b8ac5230d2a261e381b1039527a621589e9230d29ce95182e0945b16e4234869d0ab217d2058c0b12a8d12566ed8db304fa319a058c157065e02c2234c7350d3a11bca4f40b18162499c89c40b182ae414c52b860703c210fc11f94451dee3ad40a8872f0162486a1e8d5271d0d055e0d885b90abe11a4516815704e6463c48b415784e60f1c2348a2d0e1206c42dc90530abe42dc8c785a508ea29cc36f83d1151646c40ab884700d2077c2bb844b15122a3ca078ee509292a2e234855f0b7206c48c78a73145a2a2c3978db31c3e09e46ed4a8b87a20784234855f0b7206c438485a5090e28b430b86150c22306c012888b0556282e7c5843e87a30784234855f0b7206c485b918f0e1216942438a730c2e18543998a0b07a2306c81385769417078423483c70abe16e40d890b7231e1c242d2848714e61ccc39a8a2d1416509c4234a0b945a185c30a85b90abe282c2bb8f0d1e3203944268acc94e728b47fb8a0b83be211a4fbc273074d11a60f0855f0b7206c485b87090b4a121c7ac918f08d2185c30a888505c60b6c052802503124e2406b808f108d22168298a568fbb1f7470c8e1b0d7a38723eece7d0d821b0c7424469a0a6295c34e81e1036216e42af8469059e1f74a4f90b71f3d1f76234869d0e12185c30a81e1036216e42af8733183642dc2d29389090e062498b8e8a88d31a7416c84690d3a06c42dc855f1fee527c85b8a7288d3078439980b18b72157c0d88d7501621c2430b8615216e16942ef9389090e02bc81341e18b72063c7fb81e1151611a450587350be911a63ee81b10abe16e46ba8a8b20a6003c00884c1241a063c2348ff70dda07845618c9d292222140068ae313ee314c57082e10e6a36bc13e8dd695c30a745704ae3865e07823eec5b9001e0044260920d031e11a47fb86ed0fba0782545c1e1031e3fdc376846903624d24008800f15c617cc5454ae38abe16e40d89349292232746ba823f0ab12b8617392be95873d643eec6251d1e1f720f0c1b10b722b0c1e39349241a130464e85b9087e08fc19a81e089af18446ba84d695bb0edc9db4adb9b1a313a561c5b915852b4e8d88f4d1f152b4677e8bbc959f0bac1748b8e901f39bc4078da6958b4a041d34ac3831e5022151ca7f111d082610482a327d513767628f692b1e137474d43338666474a55bcab715262a2a55bc69d26b22a2a549c01d001e03743ae4a8d816e2632121c2432a2d2a2e5999204950f0d041d04a7f908626a2536cf1b222a0e0a52bc5b90f9248349b7949e9417483426082e284ef06c459d833f1f3a4c3c62f8c1504ed26a62d98a0a93473c4c1db8a6c8f4305d42d983b90f41261e1c1816b06f9147619f8f9d1e7240bc17d82fd0a5110f60bb8adb2b1d0ffe0b8809a87eb36cc720828918cd0cce0d187bb1f960712196c54114ad090e196833307f2090a196c3c3065a0fd41fe80b687eb0f1c1fe83f50ec20ffc1d6851d13462a14213843d130e01cc2d993671352311c049957d27da2a0a4c3ca0914fe0fcc70a443d943610f45438073130e311c56493ed01252a163b092c89347269c4c689b1134616cc76647a58f9e1e9253fc329131926a619489a28a3b283c4d48aaf2a3229ea21ec32913610fd628e833307ea090e3b08243087929de0bd8f6294e7012c278451d87861472537c3732955147619683f5053a47841c3830b0716331c75895790e46004c1e387610a3a3f3436b89f90df640f434c8847075e0b8a3d0d0871d3e439a28ec55f0b6a47d428e87a094db424c389419d82ee0672009c01f0026002c00d89ce94d70d647114a69a4063c5490049cfa8e6273a533cf3f1dfe298c0f84a6585c60b7c1308f5294c700545334a5786523e4252ac1770f721eec7b48fcb16c91eb63d68e3894a7154c3344a51973a32aa527c40528e51d3e0b9947a8a5712142d2874f0a55292e12a9090847308e41714a49975a211a523c6690b7e5302522c4c30a0d290e0168961205a22d2278cf0909e1114e1a1845293cf05c41c1499f8a62267a4b4c5b913cd0a9615289689277028c49d4823803e208a2d4c5a9211d28fe9c38302836f24840db429b82420a6a3d9c7b31e110976315825c88d31bcc23449b5846e26d24ebc06b13ad0ebe09a83ae945b414c94943d18a060f4213bc25304ed272641b89c890df064443744678c0e119a1d2d307074928a600d8f368ac31584ab54803971e348230fc61f258113962728802944f044c07d916a8e5b1cb48d14a25a38643348d84a218226451a500c5bf140111a6234857a943f2a1c0168afe943300b45574a0b87821c4a3e8c7d11101281e03a90a8940b51246bc45a78b660f042d34757882a1ae4089875688330fb420c4a038a76501477845958b3e1654a704a01878a06c40c6808703e127f6039807714250fa620183e893f7302c60884e5177d05e62b3802d02ee05e24f5c5b302ea0ee4ad349e783b64e924f2c5bd0ed5108e595842293c707fc55249df8a7246d24c3c9871dea1fb24edd30724f21f3221bc535086d07162d68177038927661de8f828fdb14e47b54337866e1fb247ec95f005a23f24ebcafd005a2a124e9c02d14f527464f0802d1351272e4dc802d1345271e57b802d14fd27164f6802d1359270e2d78496821f) (q (ReplayFast.packedGroup 6 0x7610a89350042003c12c8237032a007212cc21706a5007647b824f001e095400b823b046e22c446c8175003a3a944ac808d056d0076007801d11fa037405e8c7482df08541fc842904b205bc016844711d2132c82588c8899700b4474821508d20c5c127825507664ff436f89ce88330ec420c4447842a11a40168317149e23cc222c3b317a50d4e1278021001e09540cd83531c5110a610a842884b3085412c842992de1096016890684b3085412c83f9816e23da12cc25304aa0fac1ef802d07de23ca0b7c259042a1884129824f0c1e095423482db02de38a439a83cd0df60d7e1e3800f003a512c212416f878e093c12982db0c3a0084007860f28a6498475e94b71dee140434f816f152509661e3824f04a60b6c12a842904b2261439a873306be3af4a5b85b52a8e0fe490c435f849e09541af4429842a11a41278253267610fc12a8985276e0fe4a5b4425a1fe038c0a78a9287f30044127825305b6188430b860f0e6a551c55b43c784a6093c3ae91c3087d0b6e16d8a0a86a7188430786fa84b311a410ac259042a0f1c2168352879b188430782170df50f1e121843f04a6093c7c593a3049e095421484ca86a7090c21f8253049e09546d38e2b1be24e8c1a982af084a1eb215bc0751279096610a82b704a60ff4121843f049e003c1288259243e0c2c8e18105088e44f212cc25304aa0f7c121843f049e003c00b83311156096441b83c711aa022c0398c34856f0854121843f04a6093c12a83f9088a0f346c882b7263e3e9421884cb8e6a2612223c243001e0074a7380da879b111410a825304aa0f7c12783cd1c5a10c47264445842a094c12782551bc236141a98de308623e921fcc243087e094c1278f8b271a094c121843f049e470c7c58503042a09547d28735180e52dca4f8ebc842b1d841fc8243087e094c127821487f30fe478b8931114e090c21f8253049e0954476924f088a02ec6589242888b229c121843f04a623b492780bb19350786725843e81f7004412984ca81bf3cfc9c886db0e79006691285bd047e4aac93385f71dce14b42a781e1005a2a8c54e8aa123362a7a008c0190021008e82980b680230044222802301be00b448d92eb233208dc9558191016d037e01188eb01be08dc008802311d63f1c47a88f920a623bca0092ab1211037e8cc80108047236c06f80231f5a23e2011c0df0dfe08640fc8dab113a008c016801101f6185430684eb10464bec4b08661017a320a011c02d002203ec2228023048a414ca4f92eb09d649fc36f817127e2290c4ae88a50f5d037e4b8802d1211007e28088a080332404008c0fb088a0044011801f0c2a183400c84470a8e152c33080df1dba23fc47d844d0891037e30d80fb088e151c6d5889d01be22ea30dc02d01f6111c2a585470c3625744b980df8ec2037a30dc02d0c1a185407d84470a9619842a38823088a112495d8243087e1d8405d8cc48893359c2f98e7a888f36ac30d892127420c0417b8a05088e246c01688ea888f236c6d5892127420bdc07d8449088e440445a802d1196242245acdab2742186c490830105ee2814008802312da237c2d5819711692816008801f048610fc3b080db259522d649080e711f2227412288b521ce07e40bb81a314aa33c246fcdab12424e8417b84450c2a183491288df113a19844ae85411c3239e456192bb087e1a746b648cb882e00b41f8889d151e20f470888cb0a82237c47d4623aada3e2c21a8d248c37188c121843f01f6004430d8023003e183400c8761047a46342fd929f0a8e1a7c502462391b603ec28d8fc7113a188c48488f911ea0fbc88f46238c4603ec28d889d0022008c016896d158a065c56688b48c4703ec00884490046188c567ca271d512b360bb802d002200644ae808d00ea308a562c02d01f6146c44e84450022007c2de823728424bec06e896118fe257246dc71d282e03ea06fc0fb09b2004430d801f0c1a090c8ea869f01be099c562432f865e10fa45ac8db005a232a44ec89d005a22d2562c43f05c22b3c8d842df99260b7c21f4ac386460c8445a4a8f91f20cac44e4a8b859e42d2544c5010be90b86170921b087d29ce2018f9c94cf100c0e58fda900b1adc5a1479fa66a1e7c402499d8a8253423abc3f3133a43c2209d54d082617cc3ab4a2d8dfe53a2159c2b31bd127de24f84ad0b49273e5e18ad6911738840d8871d1116273a4f4c02d1581273e38385b91c4202c438e875b0e764c845cc91a71ee5118e3798bad08c6191a46ed333120d222e310860f285115a64b786ab12c911a649a802d11d90cd61c8838b07bd07865a88b590b8e2d520b7cee708d102c60d885b90abe42dc058415787ca0e149f540b18b72157c0d887090c26078482980b114ae05bc0ab833527220d3c7fb938914c642fc533869d070e3b7c8c7865715121252243ceb7143d0cd60ab81e1036216e42af888b08061c8c3848615139e121c2d2415793d202c419a815682df06c43848f8713d202c40ab833513ee0e344f4905314ae02c40ab85b90abe06c46ba87090c2e185430381e105ea103c17386690cbe121c047816f0ad215645168a728ad32374234856891bb00948298a570b72157c1708c1b254611bc9c4949f03ba1cbc46e416f8cd207840d885b9031205bc85f93890d3a48cc544c5f3191d27de38481b113ed) (ReplayFast.packedGroup 6 0x9de13b843e95cb0ab464c4ad3855a2b4a484c909087d2b8e74a843e847308e421f4013802610fa121c243087d13c6278843e876b0ab41da4ae1855a3d5a47fc8ff087d238e15688e295af0ab494c493b855a24ea466c8cd087d2b36156910e8dcf0ab43734ac5855a4862561c2ad20752ade60a843e91f723ec21f40f381e610fa549d1d9087d23e647c843e91eb23d421f4a8f98be10fa540cb05087d2396472843e929f253c21f4939927210fa53ad1eb087d299e15694b094cb0ab494e4a55855a4dc2521c2ad22710f7615683dc945f0ab47cb46a3855a1a8a515c2ad250d28a61568a2881cb0ab40724695855a1a52505d001087d281615691c493f30ab486649eba3da10fa4a6c2ad1299232e465843e93bb0ab47a549db855a455a4e7c2ad25292726156907493170ab4ac04973ab3210fa3dbc2ad0f6d25c615691aa915722ac21f4685855a1a124b6c2ad269925868f0843e84d70ab41354803900610fa3efc7df087d1eb63d6843e92bb0ab498a493da56610fa490d2af087d247e1569296922b0ab48c2478f855a4bb234fc2ad242d1a7615691be8d370ab477c4429885210fa349c693087d0b5e16b843e85a70b4c21f425f84be10fa165c2cb087d0b46168843e85ab0b5421f42cf859e10fa06cc0d9087d0b36166843e858b0b1421f42c9859210fa163c2c7087d0a86150843e853f0a7c21f40d181a210fa132c2ad04c9038e15680e285570ab415542e385c610fa34cc69b087d10e634c843e84c3098421f42d985b210fa066c0cd087d034e069843e886b2cb439f85f3227510ce95b843e88631a7421f442d837242da1fbd24d0de64b5a06bc0d7087d0e8e490843e86633f241b58438855f50b421f40db91c6036c30e80a507c9099e5f28be9055e2f62131c33f06f907de121843f04c607dc32192952532099c39a8331272e0e8c1fb82bf0516315a1fbc243087e4e5c62182831b72557c3c743a384c607dc13387350486190c94c843f06624e5c94a8c9f05163062198c1f704ce1cd412186432532488c37b89f904c610fc21a842d07463e02133c24303ee190c94c8267244610c437b89f904860cc45ed8a951d4a10ac1ef8cbf1f4a2c8a133c24303ee190c133800b2532488c37b89f904c63bf421992c70cfa0fdc34f8f8d087615ec28387118a5a25f2219d0cd26c110c6218824303ee190c133800b253210fc21990cd259515ee3348ea5262910ce218824303ee190c133800b25324d8416f443184c63df20fbc1f704863bf4219863f04ce01242bd800b04c610c45178d71087e01ac48a833f219907de1218efd086635c431f82670092002c38890cd0af601ac515842b19fa24f4127861b0baa10d40049139123e07dc734493d886618fc1218efd04ce01242bd806b145610d439c471184863bf4219863f04ce01242bd806b1f9210d451542b39c0e0acc73144338ec21cfa218c2430ec21c42131c243129a3bf469a857b04c601ac7e484331455098e121894d1dfa34d42bd843f04c6002c0228431219a01ac48a842f1455245696a9305122a0ac467d856b1bc910c62bd8243087e1cfc218893c84c7090c4a68efd1a6a15ec21f826704c6182431f8431086610349a8893d926a01aa49bce3b0506374a49ad305122a0afc6888e530ad639b23abc1ff0ead24c66ae8d2b057a34fa008c01114cd09de008827692430044532491b80224d7a484c0112545241e00894968213004408449038022276a480c011131523fe008893690d3004443446e780221b9a3e6c0110f9914de00885368fcb00443f2441b8022106a47ec011201d23ee0088d5481e7004407941f5802207d2378c0110de121be008886e846b004411a44678022119a354c0110d5123e60088a7491eb004458943a580220e923ebc0110fad239600888e49063004441848ef80222c2a476c0112a2123ae0088ba291d3004489848df8022365a46dc01122d915e6008857891ab004479548cb8022272245dc011280522d600890e0915700444ee48a780223f62153c011054d22960089544913b0044a7d487b802250a242ac011293120de00893c8904700447ee47df80224e3a3d6c011262d1dce008887a8ebb0044956462580224472310c01124bd18760088f1881eb004407a422f802208ba30dc011166501f6008807c8c2b004481a460f80223fe2306c0111f8913ae00887de89970044769446980223b42223c0111d2110a60088e8e883300443124025802200921fcc5910b3a07ca1e6c63723e50ec66cf87731c0d0a7614e843e86bf0d4405b42b785c20bac8d8425995f200b454042158022169429b82271d8507de1e78f471e3e19a418a864f29e60454113956282df00b4479401d8042003c00e802d042a11a412c88c90762095412781951c5205bc38e875b214a0f3481f905111d223cc1f581f71d721064481831706bd09660b7875b02de0854234824f04aa096415b8bc283ef094c12a81f703fe0f9c47942b78c42183c1fc401d82de0854310824f0c1e095449a82b7003a1d6c12c8bc307f3222c37d4353a46610fa00ec215126a093c010800f04aa06548f7801d04890ade10a816f056e246400ec75b00390ade10a816f04a609541fc82b706a60fac1ef894087f316f411f8fe286a7085449a88f704a60084007825511b2065442a82b7842a236449a89eb11ed)))) (q (q (ReplayFast.packedGroup 6 0x142c013818101962ed20c0c2e5004e00dc5b28dbd02a64c2a065c2430abe00dc783891101962fe40e094348197157c01b8f07005a24445fc81c1019501b619c8027804e01ae6bd8bfc804f009c2af856500da3dbc035406d8ac6157c872406b804e0de434f82d2804f157c01b8f0706a20dcc1b4837506f20b4c0368be5004e00b46018bf90f262ed45f98bc70d2a18b403580c102ca2e2403c879a80db18fc16985cf0016175c2ea89f905ce0f8a013c63f0b9e009c2af80371e0e092c5fc8793176a2fcc5e3869508822af404c816500da01e40c043798abe00dc78385d30a1617fa14acbff05722ed201bc4e50b220de401b84a70abe458421886710529164627287c3006e01342af91610ba615942cc859b0b3a164448e84bf06f210c428480d12416240a48ec0370abe15448b047c38abe158c92446718abe45842e991b705a21422272c037284a157c01b91610baa10ca25ec27112110de6a1280378ce200dc1b6837306721754338803709ca0de439e82cd05ae093c2b18429009216642c88653097a12dc5cf926d0fc51396338803706e60de41b68bfd0c72272201bc0370b22166425c8bd10be6301201bc03709ca144c5f444e596ba190c4e7803716ba190c2458bf917d22ffc1688a97176a13945f240378916093c56b891d17ca1f0c83e8d7117fa12cc5e38bf917822ffc5fd80370c5239dc26f919f0fa91f0e3e18670923b19c418b8ba912392b5e3388b5d0b22166425e80050c862ed456b8005176a0c5c16b8295a5e20a525aecb5d17462e4c2cc85911af60b4425e814917392d765f48ba30f262d745d3814f17a12e9e12785650b32164425c84b7123e2e9a5aec55f16b92ea65c99256974f01fc3d64ba38ce224742c88599174612f45c985d50e7a25741694ba38ce22e8c289891c97472e4c2ffc55f0f261ef45ff85ff17692e7e2eb85d30aca01fc09f80b3004919c62b1855f21ca19c401f9381173119c65d182430b22166425e86390ac6157c37d91650ce232a41e48ca9173d2e8e2c885990f6e12f25cfc55f0f26070420046718b22166425c84bd0baa44dc2f9873889cb19c42724b998baa1cf214acbff052a2fa221dc76108752e4e2a885d30b3216442828507097212dc48f82d6880301ac2008a5e971f157ca6f4b818e8e290250dc2431702286c33e82432aca2e0e31987611cd1248e6f389231c09286e3b081f7244d26264c48a1a9703090c67e8b9c96fb1c24a75865e96f724ec79a4b798cf255943988f3496ef0f0c1c14b7587aa3cd25b9c1b3021208ba5b8c56502d23c32242c485022214925b6c88301152cce34285de8b2716742cc85651665019e2c9859700cd2d9643f935316c700fc1704b618c7e01242e74b5f981a367a597d22704852a8e6ee85f495371d1c54d4a9f953e19a221dc2e708752a860358b56953f3b842dd8fe508412a762808b9c94f302945704a558e8e28c605b8a9a941b090c9638a5505c5269e17e82da91fb19f4ab247478f4601960168aa300ca3eb453c44178c7623f2032c02d00ca105c8358a0c882f00b420b8aa300ca40cc0738e45134e0efc9318a311541105e7508065a14a00b40328237141a105c54c8aa31c8a2c644d34065805a39144d3840f0372105c7c482311532039c0898aa10a72019455183ef0e8e1aac4488ff121ae479c54e8f77153d01960dc840f045a1774118802d1c8a01944d346058c0a09ba4c3c987165d1896304862484ef0f1413b44d78ba6135a0abc72302ad2d6e1a890f8969f54c45a4444587de1112568cad115c9118e34b846288cf182c2334b4d803a186a5a5c1372b6900e601c943280c70944031498b9316090a5a4d1c305b1292e525801c968f4d3c00e472d880651cc26583e30e5a0d2c20c4a0384aa1b5c20c48698916280a32bc65710d123fe21c88fe8afb0ef42be4a298aca28a24e4ca4b139115862eb856088cf003c23343a583720e925a2c61b0e750b8e8d882e2967b463c7994abb970e00b455d4b39832e0e02556c071155927f608b8361005a27f259bc2df0d460b6a57ecafd0d352cd62d791969667019c012426b86da09aa2c2c9f3130a06640b5920686c316141b04b3194e60f2215ecbd917fe0af45f440fb80b203ea584cb09166231a40948cc89663048caab411f983a3504666811f18592c4e7558a6321892bf619f8f8c92ab01dca92495392a6314c5898955183d254e57e8952965f43e41a689849657315c62182bd18692c9e055825301f61dcc9614b2388621432031c0a100c600921f3c61d07cd24462c8891092ab460c4aa4b1b867e0f141bd40918916024258bc8bf13da11344f74b15850a3112589c123023a305a57ec12115f9254e637812b12a52c4612183c8960b2c141884b0f8e0e0eaa585c56500492c266a08c8102363332583c02d13192c161c6830e960706240124b01805a286a54cca99005a2d1257ed18318de04646514af58c523cb2202c40507c91026102840923bd2bce55f86ab1575189630884cf0c492bc6a1285cf23e64d2a577c24f004a23bc02685068d530a7c05942ad850636e20dbc1b90abe103c48088db144e1aa42ee8fcd165a09c42f981b7055a19dc89086ba855b0c4c18a80e50591036e15680da8af70ab42bd4aed855a34d221fc2ad26a10826104843e95d34f1421f4a25855a2892568c2ad15a1) (ReplayFast.packedGroup 6 0x1b7c37086e50986027c2c581a9101a1eac2d489ef02fa080c21884470c9208443ab82930e9d080e39f85f3222d05f634b873f0be6119c8b78505016a3c1c4f3820e8137071c4d589f50dfe026c1e2833f02fa1bd45478ea304c62d841bf417d93ea071c0d889ab0dfe026c19f8b1f261e1c8c0df88b102fa11c43308209089217cc1018b1684131984104417d878a063455b837b139e279204dc8bf0bc627544cc817d0135082639189ed117e16ac4fa86ff11621064104870b0dbe3a8c483868b13de2c5c4344023838e008c4d5420993ea22c44218c8513e21ac43a841c7836e070412289b90f6222fc2da855f13ea1bfc4d5934313c21c8c2018209040e13bca4086f71d463e741578a2f038e518c5b092bd0b1113be0db89b9135607044ea89bd09de481a104c4031f3613da0dfc521135627d42de941d0a5a06fc4f785e50dfe06dc4dc81f9116214ac4ea870d078a3db40348171030e06347bf89c525f602044f8802509b6278404d833f0dbe08241be8b611d4514ae3df89aa8a4326aca6c80b6837f16f4a108f770a4106de0db87a313ea26ac3dd88b10fad06de0df89e10f4606da0dfc7a3135646b427b41b7837e26ac0e089f50e864d9c4dc87bb036e22fc3e1852a837f26ac0e089f510162a5410b88bf02ee1bfc3dd862f19ea569491c887721f61fbc61981bf1aa5202e4fa81c1048a1bfc4d587bb036e22fcad288770fde0f0471c47ef838216cca344743848a1fbc0e085f313ea26ac3dd871b0dfe06dc45f95a5111a43c44df87428fdf07044f889f513561eec3b7888d2b4a06dc45f47b1935627d437f82128c5f070431789f526ce26e40db87b1117d1f0ead2888c836f1bdc0db47b18c5e27d40e081770bc6156c9b389b90dfe1c6c2f481fd0b665694108888d10161eac88c87ef13e2130c510462f83821d6c38e90a31fd61b7c31741b793561d040db84f786be27520dbc9ab09ee1ec42af81b713a20814391867912da24320dbd3f3031622c496b804b0e820f2c0db47b19f7a27bc2f288b127e64b5c0258ea30e7a27842ec81fd0f76136c0c58acf13e113de4d584f70f621eee3a080b68f633a8c45893f325ae012c3a085ca89ef22c49f992d70096157c3a0919d09ee4b8c1af89d50b97062c0db452b9f1227843b78b2113e11466a208428835b0aac1974019953606b45aa80191dce275429c851916a60c9456f82370f851466a4885b50abe00747bb85511eba115c7de818903b6073c25d88a5167a18d42688b4d15a90c962f280bd146e44cc0b8881b0649006629581ad16aa2d4423b853500321d6c4ea8b590b5e1bfc64286ab0a32210c2e5871b0e16438c50e8a988a5706b400e85b50bea551c2ac83f7264202c410dc61b0407111c39d41ad9536332c4ea81ad15be07e443c8b530a7e179405e87b104064bac7fb844b0dbe14ac5a885af22f22cd438587bb103e219423a858b10fa13a410d8ee309863e9a295c87916a6080c975844b1996275454d85e5264e3fdc2da93c7017a14fc2a593ed0e6a1cbc28a8cc31996295c3b88a9305c20ba47564203953606b456f81f910f22d4c66589d502e240b43d788430a56076c3d882030dbe3b3c38593f10b5e2d423d8c6ff11162d62101c189003a063c66589d5153621e45a980bd035a2b7c29f81f902e240b43d8891b104217942da92d72146112c5ac84e90406130c7548f0890f32a6c2da92290eb602da295cccb13aa2a6c2da942116a64bec10b81ad15be07e43ad8a5716b2080c81681711475080e5a989d50abe00743d587b1259e219c54c8b3f03622ca46ba8723053a10a428a82e0835b00742da855f046e06b497d94212692080c9c48b730312042401291c70bb614ac51847c3953600644ea82170eb62d6426c8ef70a5a2d542ac86ab20ae1f0c0b88a3715be4b947c9897b0ede039c4d78a988f87131454d80bd0bca136429685b525d6112c51f84e928b6206c8998ade8b231d6c9b5452f8a5e16423cdcc5d0f2727f40e0807913891d4648d90c4854b0a94946899a8d2b0e141c383148d1b1b543388b4c8d0b17fc39d467181621bea2ffc7230d0917465c680ed15f116464d580bf1565144e1e2837c887f10fcab6422b835a08ac17990c289cb183c3a844df84a24a3c41143fb80ee314a1f1c2e905c10eee0228af086c3024c1b08c5286f30bac17043738a02492a19cd56d04850c16512826716f50ab60398a0e852b310c1568df48383070414a83fd13410a564c6802d132e0a544c7876107761d044c6802d132e0d7c7cc8992852b1d045838997047a1d841fd8a8c83832c1c4cb418180b20092036c1ff0e3617449aa406b80d622cc016889a80d71d841fe806b0ec22f6a035c8c51136090c22084431d4a4fb445c88bd0d1a1794355853110f1009e3588418802301ac01380110abe00dc78385d30a161ef40368181038217cc5ea41c18abe174c28589fb0f79060601b866880db0c145db8bbb09be2ee2013c2d316c2144c01381c100d9032e48d852480db009c28989110022157c2004011802201b42af80371e0e1e4c39a8c0480db00445b082d28023157c2b2806d019601b42af80371e0e00441b78792802301b440380270abe00dc783824f0bae16743c986430021032e024836d033501b65ff806b0baa01b406593990e79032e1728be5052a174c2af80371e0e)) (q (ReplayFast.packedGroup 6 0x32e404b84f300a600a47318639018e37ac16282e505d650943db85cf1b9a39ac729800b00920924141864b088234447198aed06d239b4713862d02ca1b3c867876d0cda1f8419e82aa818f398c31c8597197200a409b8ce500a6025c08b955f1b9a0a0c719939b1a22060c2b386031cda15ac72987c922c20da426c8e2702ca509412580c68c070dd453b418383060cbc27941839cc618e4aaf8dcd050638cc9cd8d110496165c65c8029026e33940298097284a1edc5768e5306a20da473684411c4e05943b187970ffe060c03c8dc4818f031c3bf877b0ece1f4c3014597918613ce2798e6b1c12165c17186c10d5e396a2cbce0909e639ac2cb8dcd0502315c73186c12726396a29ed4a1059513ce2798dcd0a7a165eaaf8e628a7b13cc4d38dcc89e7357473184f3079e0b8a279ce09028e0a0462b44798c6a280a09bc479026d0cb672d86c11c1104de4638d5d026e0b7c72d8e0906020cb223cc1431ab9110e0a5926905c510fe0a98d5c87ef0a041fb44238ec239ba1fbc2fb1b990cb63608e6a851b08dc19392ab005a26c41de906b13a20fbc38d844510821d1c2d59053117d010e34e80430e6a492a021c69d0c76010c399832d14860a34533432d8e661a74196835915990f761338a2e86b3029405182671e690cb63998735065a15940b48f34865b551c7978feb28bd0a362b1826704a619f420c4067827205240334083810619a41978317065a090c1978fad051a272a196c02d0362090c1d68a1f1362150403b8eb7155e0a7419a81570bae16f42d284750846270a041c243065e0c5c1d6802306b201dc57f85411572020c03885b90e2a1e4443287ed065a14f47898b9501ce211460443598cd20cbc1218023051b01dc2a08351062e0eb437f85af1fbe268c84a887510fa19bc35387cf1dc60a3414789c304ae18ac22184790c0a1c6437186d106b22d7c9798d0e845f0b4416a8c8f05e220aa099c24302662e7207ac0f5045d0f5e2078900832b0654a4f819a830300ec0508180876b052421043738c4a0c8219cc6130c16186c21942639e3e0b82120cc6318a61af4632420993e62952070c64304860994131824101c21d8410b864304860ce45c786fb076a3f94ac6871f04121b5c2798c89244e03941eb82e511cd0ce607087610672286c2fd84fd2a7e085c409433981c2090c248826381c21d84321824312e2098c1b98338876b03843b082170c86007437d861316890dce070826304861d84052868484c71d8450d85010bf5090654280e18486038456187610482492c217842b04861d8400e80e107ee098c1208ac30af62cbc17582e516f9098e07087610482090c56185b519fa0dcc39d82e1085610bc1ee424181c2090467e82431456098c5ce437395a6130417140e18c86090c132876101c21cfc50d81339d4a2f6a070c133085e10ac3b0823d0c8633f41218373173a0ed439980e1151213ec55185970df62cec49d43b586e61d84121873b258e1c8421f43738ec2090c1b98ea51436203a1b9c133085e1d841208cfd04864704049890505ca494a099c7610486492c1b98a1b0ec23a94099824119fa090c1da91c10ea90dce3b08a0d05b504ce3b0873f0ec2090c50d837314363a9412193a31436090c7e48f49026627e2321c7610d62190c91e46b197061d84121880f0c12090c963843e87bb0b941ee83a087ef1d8499083f70c361cec2238a1a80331d1c00c44c7898e383a34dc93718a51a460eb918e8cc3189474543d987b22cca324c6ed0de61062317cf8d0d35186672c86c31c0d183e65b93d11c0d16a61c0801c845f2454117456d881a4ec46b88d2a8a67357469f82bf18f914ae8b08f771e0d148639a82e28a3f1cc42ef43db8bba175c1ed80e486cb0d9467f451d86ca3682289d18f1e3513de27b81fd136d13de4f18a7c89df063c58143b987660ee450844c98d76147c2ef44c7997e0afc73743258a660c92233cb550a722752224c8b511b50cde9cc82e0815f02bc77543218de61bb40588418854f1e94147429394ea10c4897400f84aa003c0108b3884c73cbca2542119d4a3e842a390ff22e9082630c86fb2aca46ea101c3230642008a0dfc3270652008a0d4c24f04a60b6a0bed3fb0bbd043e5598531156903fe52e853114b5032e29c8a82813f14e42a08b8681373a9c3a986770c1d008e04d8023117d026e0e389ab0136027c27b409b8ace032ca20809a819702dc4d5409f878a027c01188bf0b5603fc4f8847d0a9606dc4dc8a0113ea22c406586df119e2784201851c81971cf459685d92506032a07fc1b7137227d44d581f9004622fc2f185ab0ab628041e285e9116222bc03580ff13de154404f88ed13c201b486492cf0986131c26481a9106a141422584590ada15bc36f86e10dca1cf43a786490c35027e04f86f70e6a071c45f900d27da3a944d589b913e227bc0fc8a0101fd027e2dd809f038e27bca6c9053135606dc4dc81f91402529c07f89f10a9611f40be93e50ee212da07fc55b0bc227d408780ff13c21c5c987840329b60a9a0bec1b10b76152c23e8ead22fa4f9425b80ad09ae198a04fc1b71372071c2dd8ea50d221cc44fa88b10362215485b803704c6144c19b89e08137071c1e289ab036e26e40fc88bf0bc606fc2d5855b13ea17a445888af00d627b404d89e1119e01b48649273259e) (q (ReplayFast.packedGroup 6 0x3641e28194809307cc1fc81af0bbe24243978a4a808b10c417082430042035c12281cf03ba076c2de804504aa3cfc484873f086617cc2ea827123e6012422c90b70c3501263349252808b008421882e101a254dc06b8243048a011490a81db03ba0364547837d0dde0124334805188620b8406c80d105b60fd4929872f04a20bc49479501083101262de85511d4a3c8c39784f90bbe166c2cc8f031e36194c9d687cc808b16f40ed81dd039e090c21880d101ae157c8298019003a037c4c289090cc2192413a918f24a500e677b941d28bd00860b480210aca189412184310b2205ac9f58167002a0b6c17080d7007248d40228245030e06240ee8a55130e29dc41f4045846e103c85c82ef05ee0e8447383ab0b3e1c0c38483c9083222ec21a90470b2a1e4c1204039807210c4170856502d2254427f80d70862090c7bb81670042298c33480450e5e49bc3c98c32808b1cfc32385ed0c363d646df403988620b8406b8f770486005406c84d91dee5074046819906a21e4c6138c31184a0974741403594ee323a018d17b032d00be2a384cd25ee508417b949c800300c4121802f000239ac02480350046398c3268f1b214500d6193800113b100c6024831d03063822017c0c7000239ac0178e091cb604a465c812319ca04ac62b8d5d061201249088e630062088c42483ae8063028493883011f420b6c257845e805f108c0008e6b006200bc65c80011cd6047408c8e5b18ae00d42e18e62806b00041bc8e6a80630bdc672402f8062315c0178dcd009204dc21082d0806339bc6ae802f1b9a00c4168803b000239ac0248bff05ee00d474484e30072398c32681e911063d0c3a686bb229e3aa201cc0011cd64bc473140359b4209ec719403180921082017c00105e239aa000c02f006a3394018803904f232e4000811d1bfd0006024802f0846108401a8ce500620b146f580012aa614446ff4001806a3394018802f009200e42118421058a37ac79e87d90f0209e465c80970d42000402b80c31b9a00b417680230eb6434201cc02f006200e402282c51bd50116018802f006a339402280390486315c65c80290232014c024809d1e7a554c3ea87d90a1e14443bc87810f12396ca8980ef09b208642ac848b00f606f4124404580920372017c031005e012446b80451c6600d43508b04808b00c401780451c1200d4350804917fe0a2c13f8e6318ae373429e87e326a60c442df81b109460e7c2d2402f9c1200c4127804905be015462b802f1c6609fc7318dcd2a5a247c3f1865305f206c422983a2805f00c402a8c57007e00d46728e091972046c0248063048604f4495939b06a20da46888e27005e00b40db8d5d03c60912017c165049a00bc08d806b012e3c943bf87990ece05fc02881bd011504f601886391cc5018e6c08cb91c1201244e7894d284a0c643c78935117e50f4211852e80ab00d46728e091972046c16f80310d420124029828b050200a47198e631b9a18e432982f92a9e4e6c02a826506321b9c1e1874b078a071a02acd11006a339465c80970062093c3508243053a0a8420c83871c9201240358e27049a05943b2878501de086415287251f8100d6018803518ae018c02a8e0907ee0b7a02ac031006a315c03180490846108462b82ef1b9a015409e8cb905d237ac339809905324a243ea40638092018c70480dd83060b42031c045014201245ff828b050238cc7318dcd0c723834031865327360e541c990df0cce46cc76b8f6101b900d6018804900b200fc0478e63096600c401a8e630a7a00c4024803f26ee093c0c081ab00b2023c2df86a117fe18e470684a3095e463c0c385a51cea3d848f9930d2a021b6420c427988460ed41684035997200c401a82790092108c21082c51bd6026472d803f26ee016404785bf09162ffc93e87d51e02398c2578e5300661384228862d1aba39b40ea851284f3012401f8bff1c120b7c17d8dcd04fe398c71988c1222900d60248031007e016404784b31cc500c66d08031006a09e462b805905360f8c171429b8aba398a13cc28704fa0a6a09ec64b04f1031e2968dfe806b00c435080c718ae0aac1968c8f1b4204f468880350092108c2108bff0b8a394c31882e905c200ec95a88c109163c6c736851d0d663712155c0311b4238cc142827b0537382413cc2ef1b99031e0638e090062368417782aa807301240c14031807238240188c57050e3682018c0391c1200c4063c6c11cb500c601c8e091b4200c413c8dcc806300c42b98e628073031c62b803105360b1c6f58ce51e7a398c3ea87c5007636840248bff067a194c9a984a3096a12bc4a38e531e364b6c01c433d8d4201245ff8dcd062a09ec719865903d219a41c890108537031c62b8423076a00c2063c03119ca368402484230842031a123c5110bf9031e1638e63051238cc13e8dcd072637ac5ff8395071a0e1c98f829b2ac6396a018cda105c60b840188247018e315a155c27d1b9909261228d5c848f4e4c731418388461082018c6a1191e031c62b804919ca32e472d811d00d614441298031012e091c35082e51b9a015c07887870f0a3c043b3877d0b8a394c28684e113fe11540628b1302e600f468840c784fa0b946e6404989e6031c2cb804905c213cc1728dcd026f09f46d0404989e60124063c43f18ad012609b8ce50b2e) (ReplayFast.packedGroup 6 0x195c35d408d80920084121843105b60b8405a80d7008a014406c8035013a240402a8f770cd202341e28092811b408c415402f88620b6c028802e80ab0c5c1c189f300ca2a6456f8b5907e600bc02a405180420124218803505c2035c1218051011a0824121843105c2035c0688021008a00d402484330e3e014404680c70186037652a8e29069e1a5400a8114818f10c417080d70486008401a804900a209140eb85bd08661c842ea8b2d01861aec5d093f8818710c417080d704860b6c010803500d60124028824503c617cca798669045d02360468244813b09542d4405188622cb49f9884900a2020e007801c80a3212412188f521a601441c1858514a901461a083c8809310c417080d70486030c02482451eee19a43c98093185d0126041805104860dac1d6806b0dee10c417082db006a011401080d921a60274063802f1eee240497c82ef0cd2012417b85691b61031e21885f3018e09449d6882a818f06e406c8a2711d224247b08271260619aa04ec08300a2090c06181b906d60eb437b843105c2035c16d86df006a0c5c06c80d12162022c9bb80930756005c8c587e50aa21bf47b0844b0912008c4a5809d15722ad42d5957c818701441e2808280a30084041837b00a20e742d1803503963c6c42f409d8bc64642047c3bd29190146041843105c203641d2802101060dec035843105c200d40288b470e5e036406b8243048a229c1d4834109790146010808306f61bbc37a843105c2035c16d8f770cd222dc5b2834100a1020e121806b010610c4170872f006a0114010808f1c5a2952047c0d1003a03643b9824308620f242de807b1e3634246cc80b7013a29ac54d4083803a090c21882e105b601ac3978035008a008406c80b715360d5c04783c900f63c6c041941d03c608ba041c2430be615440fa8083138d027600e88071dfe05b41c589510c4a1324647408f81a2007406c87730862072c56e8f1b100e3bfc0b6902912a23b54647407b8c0e184c338406b88621cfc1708211086200d41a982e101b2035c1218ea500d601ec0dc8233224e1e6a03dc24305b901ae75284310e7617542de926f00d656a40f18669092901ae010900d0b7a10c475282e1119a1cec2ea8353006a034406b82db036207c4938887f27561c2476a8314806b10c401a82e10e7e3a94010944b22ea136416d82f51be239cc03580011d06216c3e98f3d115101ae6d48db515ea216c3e98f3d05e6335a01ac40f08620b6c01a854705e60bd4a6b4035848610c40108045006a0fac16d831705c2035c05a806b09ee1044011948100f62bec57f85390ebe1aac821407b825e01ec5ca8b6b0b5654644678a5d0dbe02361e2838280d70b6c121831705c202d4016806b14f64aa43ad8a1e80d700b41f5831704863adc035407b8a724622035c9d1155614e4076898127cd00d61f5802108620b6c18b82e101ae02d4121801d081e01ac17982450be60bd4abb80551fae1cbca808321006901ae06b83eb062e02d4121802f00aa3ddc33482ed26b622da022c04500d600841218b1b166101ae022802119490116391843105c2036400e8045002a0d241f3405595361d1c4ea8adf16aa119c0fc9188808b078436f802108620b8406b8243008a015403582451622444454d8b810e8e275456f8f7916ad01ae02a81e108620b8400e890912e6008406c80d100d645cc2de872327de06bc2eb8f610be607bc0f68335110501ae0d78ec90b7e3ca40ab83352769015621882e1003a24240dd81e100423d742af804501ae090c02a901b0b72222c27f9447003250748c5827105b6217c0f18c610486020c4e285391575015606b8243048a4bac27f8ef6808b1c8c018c2050809008621882e101b200840228031003a066c797952900aa0784102837280ab00c4022843105c20364010819b003a21bc7974031808a008421882e101b2034416d8055116a24240188377165a0ce402f807b032d00c648480d101b222d40358031032e0ce403dc6f9224203ca035c909046e26d47bb805d0cd222da031c8a300e10156218804500420b8406c80d705b6005c02a8a4b006208dc4da8f77011d0156527824308620eb41bb8b2d00920154a2f805f846e08aa02ad05319be16d422b88d90aea2562024c4310b220c5c01688dd11e50116010843105c2036402281e1006216f402484ff1e3a4ac4a0e837706e2073c0ed93eb0bae2cf402a82511e36494a02ac0d11e362692024c43105c20364010804503c200c43918973009217cc2828f61099e4fac95283710642066a024c43105c20364010804503c200c47bb8049242a0ddc02a890904a24ecc929843105c2036406b808e80ab005c476404988620b8406c8021008a078401885bd1eee118c2af872320a6007445393af0796414c00e856708621364190866d1ade34b4315868f10b621743e98f01052e115469d4045804210c417080d9008a00e427f804900624b5c0cb404988620b840108045007213fc7bb866901b2034406b85bd0092074404781df002e017c02a819508660df432383390e422c941cc84ea80ab012421882e101b201140ef81d124de008401c80d12a6e3cfc39789510b36240a024c04524de16f421882e1004200e427a80d12a6e0364024805506ee1cbc962819a80ab10c4170802101a254dc022803909ea16f4937804909fe))))) (q (q (q (ReplayFast.packedGroup 6 0x45c05d89c707e2088406c832b1f5609142f88403036223445fb86bd1aea00047d48e468177027c01680bf01762a9a05fc021017e08dc11f89c50042027c6b089c6817f027c0168a130042027c01694b926ce0cac4e3823b135902ee010809f138a0cac39182050e82027c01690b924c600c4174830115e6382a05cc75b1199027e0108ab10f4602dc0108ab1013e27b405f89c701ba25648298b8901722d9c010930f20a60abc19f8a7308060f140d888eb0176108491b82a90396536c5ce831b1176237c0c68c728173008405f89c701ba414c5c485ab1562178c2ad8351013e27b40fc87a317161bfc2f4895b12ae0fcc967884b218e4d5438d806d0f5603a407581a7111a02e4838876d0fd61f643f088cf06760f4a05fc02112b2037c3eb80be81bf00843d180b7156102fe01080bf235a2d9a05fc0210f462e2c38d80df2232036408980bf25f1037e01087a301c22e2a04fc021156203b457b823b1d3a146c06f8fb116ce03645c581fd01e6027c83d821701dd03ce0108ab101da2bdc74e8b6703fa08ec7d88b8b0a36036406f895924ce08d4077cb85083a136a076c97f01b9037e0108ab104763ec405b40bf80422ac452c80dd15ee39144f681b9013e256406f85ef01c21dbc06c8113245242e45c285d71aea51046ec8429140a02fa070c0210dfe0a8c52c40df80421c6c2f48e4513da103c0fe90ff01c22e2444685e31ed23b1426e958f20e23a6c5c280b508960a4a04fc02101ba2bdc52c8ab101be08ec2f989ed013e2e242ad85e30eb62e2c2f491ad16ce07f438d840f01c222347b4881909ba563c83884c3170a02d4218850881c31c6c3b790fd23ba036204fc02101ba2bdc06f823b0be217cc04f8b6700420abc53990330de22b44049842105f6292204fc02112b20f2c06a802113da104c04f836081bf008406e8af72b3a1d6c0108a5901ba2bdc0108b8b13da16cc97c811301b20f040df957c81bb008406e8b6714b2068c5588959006a2e2c37f80df1fce2e2206fc0210e462ac452c8959006a2e2c37f80df0e7a157c2da8fbb27e6012c8ce8b712106481c3b988ea81bf00840d186df10a22e2437b8b5102ea538a01ac40b0eb61644851863b006903760108a5926ce1e8c5c540db87e21e7a06cc0211575035637b94810326172a063c75b0be9030e29a8e58817f008408b84d9084202fc528409b9c0a310c2478e02811b00ec01f82e280d700844ca4067853e2d2202ac483100901460d5818703e1010e290924a801f00841278253001d008667e87610266405c010842f00a1008609980430f8e286c0fb801f087610ac34b80e104a6008475282eb05ca19a45be405183ee492c1214045896a2db2021c24303ee203a01cc6550d7500d6394809a805f000465b82bf1c0d008630d821b0dde1ce200fc00f202e003c010801f0ec2489a00fc00f005e1d8401a8fc9003e109c874401f801e00bc00f8761006a3f2439180210072010c1338b750661010e00f800f005e1d8401a8fc9004200e412a87230856053406d803b0af60fd201cc37b07be10ac0214035805e003c010801f09f64894a73898b0ec208f45448a2b12763774a2f873316ed007e033800f803e011406780d5006a140c27d850100a21cc439a8697005e008493392d7001e053411d826716f20154105945f28d9003e00785f71bba015401c8627070255d4105838501e9011602289050041011601a92ef006a3c7c0468051003e00d401780210c2e19a40618045004200bc01a801f00a2023430b86690186242c39a8fbd0aa6193c3288f470e623ddc0a0806b018e0c542ed85071dae06c491d838f0c4d031e010802f006a007c028808d0cd2030c48585530e6201ac2ed85071dae56243b9406b92163c3403540c38aa63d1c34b80d5019e052409c80c30b262de2046c03500a21cc400f802f00422d24133808d06b23cd433480c38e6a03549d6873100aa23bc2818f2900fe01ae2dd84b880ab05a4514838080a300849d1801f004247440a69226803f007c01084212745007e01a8021003e00840288021006a1cc402a8735005e28ac061806b1e6a10849e6822504464092061ca2f007208dc824405580420144010805500d710841334055804200bc01a84fb0e6228ac2ef8c1b14e6082a028c421169100d616d82e100aa0534010842105b500be028802f00d6038401a802124ce0d7c1dc80c310e61cd42c240c3805e499c04ec0e1079101460178021244e4e8c0a691d0805f00bc028806b01c200d4010809d0e6a1cc401780c30406362c1b28dee805f038401740c387ba2d2204ec02105b60384210401f8be6007a046cb490a020b6a035c0e1006a2952033c623004101566928020806b0ff401a4051a746008201ad0a5006a01445a4802105b61c741ac903f0609014600e80351692008416d871d06b203543b990a50d2e099c79a8051080e501c1ef834b088e1934923405185b61c7464593a30e6a3f0443d40498eb617ea022c153114100d638e802127c21ad401a8263120900d620887070e3a4c4c010802f006a06c4587801d029a222c1ad870120b6019c33488ef145220b201ac01d079228e41d48545037606d4477402f88420086035875b006a0114010843105c2036406880d7016a0b6c121804908661c8438f809d00a2240402a802f011a0f242de80dd139a) (ReplayFast.packedGroup 6 0x2ae17580aa81475094051800101360adc05586bd105203d60ac8490815732ec1608da2814703d40518163284a290c05540f582c603d431e84650b9e007a111c2090135058e07a863d01364af422b809b05ca50940b140f58c7a026c07a8f0708d6007c17281638cd220aa0a8cdb7056a325207ac0a30c7a03d427e84a722c2026c95e89048257051410440f5813604ac7fa873102a203d40b182e506223c320b1c0f5003d054604d820902a2175c0958ff50e62026c0b18735003e094c1ed80e510620b94240930924720e0404e887082c70ba400f41518c7a04ac22d85ce8243048408c8cb48257028c31e809b14864af48b080ab9e3e241204dc0ab0256026c051c0470a0618f42398a6501c6028c0538a430c364b1204dc0ab02a202ac0b180ed11c62e74095863300421bac050826501362fa469f80651d4a4fc45bc82230229058e0958a9d015504ae13280ab02565284703412b8762058c3958b2b057a04ac010831900ee0e4c0328395236504ae0b1802101561bac05086a302562cda0e0c61b0e79058e0a880ab82c602ac0e0832d098d058e05582df000207040ae8301038502ae055860f02c607042ab816301560704158814317490ac60558b4929ea117c187416381562d24a1281c101560ac4032831d2a92058c191911516910c8e32883308563248c04d8323091e30641588c3e864732cc1588de4863b03b40559425169102ae0e0867d063a0c8c076815d0c7a0bec05580fd2aca27e42ff8339006e0aea19cc3c71e1a211c026861c86470704191832d8be6404a191c1c10aaa4964925431d8cfa07041e394b300ca0c8c0ae82fb015627e417f80fd065a20c48ef81c102c608fc14d831d05290c8e31985532ac9070601081250a5a0084191933082570bec39541298e3a1cf2093c1c11cc9049609481251c0a049c64f41258256049465a41299886314c0948c18866b0dd4537415f82be2c24010428b8516319a0adc15b121e0082121c24307050cce1d68383052d0cc62f88492808b193c32881e500890cb631988fc86373814629828b1c5d070e19986c3065905460a48151028e0c6c000814f0c320cc40a48151028e0c6c0a7955f079e0004199833518b2070c70543358d7a0002199c3331c090cc60a48151028e0c6c000814f05b61cac17e83310d860cce35f8e5c866305440a4814706360b6c39582fd0002053c702832d8d7a382a18dcd710e563d1c3aa431986320c6c4938c4286370a2c1428c34863331346ca82871be905460a481511ae2356c7a3955882a3052469f800102a230ac0a586c31ab105460a4814d9a7e0a1c1408d2b1ab6557c6984149829a05246158319000205446ac86bd1abe0bac206832e863335c4695827d1ab63d1c698431197b22ebc13e8be0848b308466c827d19a5090e1c5838083870a046e741c18d7e381a05dcef70a5500c6169850c804711f4032402180421e8c01140218042090c0e18eb70489008601888bf017600840e085ad0386091401689b10e360fbc1df88408177070c122802d11320c440e093b90176090a188c1c3048a4aac11b8eb70485070e0168899038600d44d841c38dfe00b418881c313610c46188831920d626a40e043199f5a090a188c3bd20b1070e0168899006900c60188245062200840e040318e4641ac10285b52ade2a040188ac50386480c8198ae505d2010a188c3bf06224104121802d113202ea188c02d111226c2182c5bb00c90be60eb802d15050bd650a802d036d0bce564802d03bd0b7616d814905c10a3611b941c80430084146408f8042023a00cc02100310afe01084f6855700841dc41bf804206fa087c021021d03fe01080fe855300845c042a580421742011c02100450a8e0108a9a85370084aba4297804228e212cc02104b109e60108a9884cb00845024263804215a212ec021090d09560108a1e849b00841b34179804205e2124c0211375091601089d0848700844e542018042080211ec02106ad08d6010885284670084604422f80424bca115c02112cd08960108962843f00844b2421b804223da108c0211231082601084208407008412241ff804223620fbc021172107d60108b8c83e700845a941f180422be20f7c02112bd07a60108ab483c300845aa41df80422e520eec02114b9075e0108afa838f00845cb41bb8042297a0dbc02114b5069e0108a60832f00845524195804224fa0c4c02116d1060e0108a4c82ff00844a0417580422aca0b6c021142105ae0108ab882d300845204157804225ba09ec02114f904e60108aea826f008457f413380422b7a097c0211445048e0108b58823b00845b7411b84a2093c42340f59e1a00de2af80371e0d03ce36a86db06fd03be141828b1b7503b642b80eb89760192074c021155600b45b540e183fe087a06fcf7700c903768e983330f72123c7628e9a81b3428c2c8875b0c7615e205fc5f318cd027e8998b1c80cb019404f802d0f462afa05dd0a30eb6105c2c8406580ca02ec8094065813e019405f802d154e1a9455e4065804202fc04f802d00ca414c55389c51632284a032c0bf013e00b4553809f28021d04032809e817f008405d809f1f1251dc4e340bb8042027c01680bb135a08ec11f89c72096284a05dc021013e00b405f8aa7022e02ec4e383f101b2100c72640d98042027c01680bf154e)) (q (ReplayFast.packedGroup 6 0x804922802b272600a2015c00b040200a448f80430056002c1008029123e2d2433e86332aca487400480210a8201947bb8045007a021c101833308120a6c39b404580160804014891f057600240228f1e8057002c1008029123e0aec015924a801700a40048a790456002a006c7311e15002e5ce800980fa052c100800902e62d22004c07d019e080400482bb00160394398924a8017002c0678201029618cc33186530c9a4f0a005c057027600a2004c0cf029618cc33e9565040201f402b891f0b9e50943db800900160034331865102ca050c17f8aef0c5e0dbc6c183310cd10596529815c8297015c0b2814a81c712ec0718064829708040a5924481c738640718c448297089406740e3891e385a067c20100fa00bc100807d02e60b8a03ec16500af01f4206807d0446015c10092571261015e014807d0402015c111814b077501f6111802901c6033c11f89f90bfe35c4122807d0aca081c79a407d819e08a4477807d00fe017404e82010cd2245a122c223045200a4071823f019e17fc4fc84fb048a23bc02d88ea848b159410383d9068908fe0718223045735c400f40e3844600a401d80e3151635c4100826718361cc49d14229801e2992111c2010a66088c112c1630051088e1008588841316745e2420184020822105c9e903e908060148153202506160a98ee0818b14e429f80c5005a07d20b9c91f005105960a3802882c718fc4e7415185d6323a0a4c5e70452163a0a2c54b00c904ae11f802081830a8406041278e0600fc00a801b069a1f346c0892b2736187c2ee90de81eb16fc03240ed8b6a1452062c53f0a722b02060c61105b61a4c78f924681572b6c6c68b151871028e328864d0a51026e0168a08813335a46b586bf1a81015e17182db01322cac052805715c10266034802880af051c4984033824e0002015cb4905c61cc40724029813608240148149013500a605180330052026402b80c50182366c669802b01ea03b4920863301561704270848f012e046428882470f1620cc2a140f5818200a40158057006603146698119004203d404d402b8182026c04c802b0d160c5c14882c30fb6218c0b2402b8132015c01980c50052030466981190042025c0518d9b0056026c6ce848f09c2019417595491b461cd41238da50f0e18b48cf40c1813204ac33e80c500ae00cc05180290056026c13e825b04120b94175882b048a371c6e789dd012e136452980c11b9104ae02b8099005200cc13e892d1e8e054207ac1592135031604d812b0052026404d82e9014603b400f895c80af026c02b8117041102ae00f89da80af026c0108057006600a464680a3013203b413e8f4719290266014809b013220a400082e10d7a02aa04cc0290066026c04c80f505c2008408c82e9105d026601480330136323417082e504fa325202bc15918f900a604c80570146026c0148cb30446031407687b716c231d444f900506d232f44ae8cad09b22c32062c0990052031465b40298136028c014814502c608220a2c0a3013603b4104814519c500a601980a3013604640108029040203b2014c0330232008404c8029018b294c4ae40298132257404c8033030a015c062809b01ce0c541f587b716c21a2c05183170052393c6e48d0d0d9a0a0c4368e2f0ff640143349459083e05cc72f40298136039c18a83eb16c21a2c051831700521b1c43687fb1caa373c689848f0506107c0328e351eba401473881738ad6252a062c0990c7e1dc2014c4d90232008404b805300521a8412385110a921e1c3c287691e021df4062802d045608943b381730c9609ba0b9cdc719f2123c0b9844e830b026431f868b04ae028c04d831705224af416187db10c60b9c92a816515fa141a0b2c52d0d99026601980a302ca026c04c80ed0402061465b420182b2356a0c2c02102320ba467141658136082405181638cd244542ab85bb1e75026604d8163041202640ac8a9e8133058c051803300020264469848f00ca16ec25c847f2229058e0b18000813332cc15c8de480af026c172820900ae02640ac840c82c737a415c8cb68283080412c40c1891e2004123405782c6028c02b809b05ca0bb41ef863f0b9e003400582ef041200440ac80c12aca050433c40c1841205642a980c082c7026c31f85cf001a002c34f8209002202640ac855501360bbcab28679067e050697c820a818319946ad40998146015a019c0a30136058c4998223006630ec615815900af557c07640338446058c61f8887126630641328c4900ae00cc5b08c228067316c36780a318a218b431f8441006605941ae82b10ad61364060818513b61e7462c86730cf5015e1328c49044630640b18c3f0132092c499888701463144220803301361a748028c23189a05941aa826b00ae30840a08c2a84d71db43e587e10c0209ba132c22302c624cc051809b04d60dbc3db826484d7058c499888704d6308c13682230c7e30fc0518c5118322ebc04d82b109b213844ed8c5302b20514ab28679062a173c1ea800b25f2322a158c0a318a2316c08b809901363c443ff8783185605640a080ed18a6308402b80f10a220f3c62c41638136082404d82e918420b9461d805705d631643258c19012e045c0b18d8918a5058e0b1809a84cb03b40b1c1591855028e04d80a304110486629812119c1028e04d81490145) (q (ReplayFast.packedGroup 6 0x8c2924117822e427a045c1170115045608b81148407045c8a94161822e080a010c1610041091612280208487090c0104085810a008203fc07f0041035e06b802086030cbc01042ff8aaa008216ec54f0041050e0a18020829f053c010415982b200820a9c153004104fe09f802082ab05540104105820a0082080c101004108ee11d8020826b04d401040fd81fa0082081c10300410336066802081a7034c0104147828e008207bc0f7004101b62f5806c85b3003c42a42c380121462160c56d1749070614581c084ef002413b42bd8012239215dc00913d50a4e00482928573002459142b78516142215ac00912c10ace0048a328563002421442ab8c724e6a154c00912190a6e0048432852f0024574429180121a4a145c009086109be004843884db122c235426b891611c2133c48b08d9019625f806484cb12dc032425d8972019212dc4a700c9092e25480648493115c032424788b60192122c55300c9090e2a68064847f12ac0324085810a019211cc49f00c908ae24e80648453126c032422588b20192111c46100c908562518064840312d403241d1895e01920dfc4b300c906b62528064833712b4032407f80fe0192040c08100c9021e0438064832b16dc0324189890201920c2c47f00c9060e00e84188137026c097417f831200b45544173830600b4507413993a604e20b7c1dd005a285a0b3cb01034d047650c811c82cb065401688f082c707fc01688c882bb05bc0bf4157884a055a0a5c25d02d504ee3818b26825b06a41d141298a6a171a07fc009119503e641b80ef801223949b540ed853a0fa2072c00911f5033e0329533004102e67628e9b08963da42f485e30ab607f438d958f103202d452240af80ca155c01040a78dfe11dc2d78c85227e52d487140a5801202e2049c31f1075022636f807d801210c409440678aa20192030c009055d010e004861b0085006600c9161066a1f22021c4290e7900f630c8000805f00b4557910314f500664498018803700ac154874704f2048c9b3824880331f248b0804d2956010c2b8803d1e1216dc01b800b0012006c39e82d700be093ca6080610032185200dc0671e12010c2b8803d00361914127800b0bb21c7c30d87310eba194c8be80bb005e37ec03e86c30d7a37f203ecc531b860a046fb402f805e03bc62940678f66010e01e800b008639041458e1e8087224c1278645007a002c02180670e7a186c32d892480cf093c022c0090fbd010e8b0804d0c8a52ac1278f09007a006c005800900860b5c398806709363c840b385f3008a056a033c0090b6e093c79988ff06da480a02fc95300af0574010404580c200640124043849e16dc39e871d0c363ccc2ab85f3037e350a01ec009058a0b44169801b22c23c242db804d0c8a00dc127889304d252ac596873d06da25142ec861b08fe00f42b8864f017608541978202807b11fc01e8983225900f617780b3251d00ae05b82aa8033188405692c48017002c00c801b910a458200cc00b0082002400d8ecf0c82437442c84a920a6007401580190d260c82015d0530d19006600480890472414c0448009283a03b400c81e305c22b7415082e505ce0a741f0401b8016006c829915b1732002c00d802b0082414c181846d13ee50740ed8242805707640e883828037002c00d915b25be3fdc25480428037002c92d8041001200ac00d803d011208e48f4815105c100f6015800b21d616e44b485f68057002c02084a9060611bca13860b1d462d6c00c401b801200acaae80410036002c01e819b0087076c77b403d893e0024020823900163fdc42c860b0042006c596806900120a7c1709211014e1494062803d13e61f9c1a783850e4622aa01ec2a30e8e07cc0f0812d00be04ca015c29f05b9002e00b80430016496c004802b05ba00f40a382c7013a543a01ec00b008600ac004832f05c500ae00b800b24b642ec02e809d10bd005e021800b0082002400b846f21d62ba4391804108de182487587f101260b740d684f10886051c77b40178082002c02184ad093e005c42c802b0dea1cf42ea8389070200f491c90ba807b061403e82e280571bd41be8ca10705005e021946f1e1e415c2af84ad0016002400b807f05ba094c01e40178082005c0154043801601048ad92df095201140214017802e42ea022cf0f0b6e25142af80092882015c03f80a508521eb430a842d008a019a052c32f04a60b6403ec1471dc1015e004847b0116005c3ef4045830a080c2fb4043a5be127c020915b00861cd404e82971c71010e00e80090fbe3c8498c87728017002412791611e1249a424f800b00861f7c79081b904063bda021c00900160b3416b82d31e1245840209269049e496c03f8893169e52ac19a861501f23964718802f87820ef407f400b9e124584322824f00820024005802f008601fc13489450f59010e005802f24d202ecaaa88e080173c248b085b70082191401b824f11261cf430d8185001500be784916100821914127800905be00bc03f889304d252ac01ec29f0c2900be78480410c8a49a48b08037049e496c017803d0e5e43fa01ec2df0b6e02bc3b990b70c921a0c3ee402f8b6e093c39e802b8c36002e3848b6c8013002c100800900520b8c48f802e801300ac052802900122b82015c0290016080416d891f0565002e01481630016) (ReplayFast.packedGroup 6 0xaa400381fd0f4600b40b381b709b601fc0ee814d8046040209fc5f71ab2150418241358aca174c2eb86a90049047e39a833681f706bc19940e98552001a04cc0090516035c18082ba80ff08ec11b820312a9016e0c280648043193492840059a7e001401082811a61001602d800505b630ac6ad83cf272602646a28d470d8635da002cd5b2966001402d82c101f60ca40668c2b0076356c03f93ad16160ca431980e90cc503ee0028d7101f630ac01d8d5b0c66016c1608bcd1a7a4e4c6a0811f0402198c327918f01d2220c0ec808a81d301fc100861701d2463a08fc0051ab618cc615805b00421504928813516fd001669f8d5b1856016c5a4952d078e18cc002813f0c9a19dc20c8343023e047209fc021065204fc0a6827f1a6e1b04699414d9a9a354209fcc2b00b6008409f830e800b356c615805b169254b41558369000a0474a598201042a25e208fc5c30612057a02dc05b029a30aa02dc05b0042556207dc02101f634bc1428d2681f709fc13d8d2880b7008408f80fb00b62f2c5e6827f179d03ee6ad94b30401016e6ad803f0c7203ec02d81b1024d016e6ad809100b6049e8c7925081f7356c01f853d037e057c07d955b04a606d46ad952d123e18e4010918f024e04b2002cbcd000a2ec208fcd5b2726356ca9683c5007e14f40af805901f602442b281b504025302010cd5b2abe008207ec2af000d03a601d81b10ee6022c06640219a7e356c0108f4705b500866ad865305f600840ad815f01fa06fa010c00905fa0b3c6ad80210ae6026436186c11aed00866ad82fb00420c6425884a101d1008608f80208273100c003411d9a920f7c00340fd8bf20b8a074cbd1128d036e1c4836b173102fe132800b00c901460118145138100be19587a912ed006e2668302800f006c05f811d0dfe001c028802f01b603a401180fd02023ffc09c41018646044c9ae40fd8782014206dc0bf00360c1401785f7023a1bfc02885b3000e0f047ff81390fe608ea017c0bf023a1bfc028802f019f21d44d4402f817e047400d80af028a03a4033817f0d5614b4182815d104e1d7c4bd91591ebe0fac073813908ea4be485c8209037217cc6ec80450b49006e05f811d0dfe014401780cf02fe14ec4d4887d1dc6006a067c0cf017e047400380510b6610dc19c80e88037001c02885b30932112c06780bf023a1bfc0de80db02fe33b45568ef725ae4bac37b823b0dbe05c400d81c881b7002406b82b8819f02fc08e852d05fe0b740bf80e90d561314053402f817e047437f94e900a1001e00380cf0271001e05f811d0dfe001c5568051005e084c0cb40cf82e601ba017c173017e0474028904b00f2033c09c402b847617da006c3050659001e034802900a2001c0bf807306020bfc06b90ff0202015c2188139005e039c006946f032e1e8413c4007800e065c015806f005f02fc08e8051027200bca3f80da80df08ec19f402b80a206f41564007817e047437f80510b6616d42b38165037a179407e92eb1f7605c436f86f704f200ac80e937b0e1e067c0d281a1027221dc7b4881d081e063429f807500de02f481685cd03f6001a0c6c23b066103f626c80190bca00b405f811d0dfe01a4014815d00a205cc18080c101fa03a416e81051dee015c11d80b501a6033415f8773267219249f98171041e29fc3d740fd89b200640b9844b017e047402885b30a6203f405783c11d1a0a1c6ce417380e6014207cc75b01f2428a05fc15d08220362028c051023a057405f80e901df1d6c35c80ee817f05cc1108139031a05fc05f8051023a057419d875b01b2164407783eb0d161a844c0889710c2065c19586c8844305cc02890a70239063602880a5023902fe0b9853f067501461a281970e82014405b406380ee150405f8c5280a305cc1e28345069a08dc15f8139032e1bfc0ae85bd06760884014834100a22794556817100c61b7c11a85f3031a14fc29c817f01d2133415b918b121108d60b981b102ba16f419d87390e7e17541458045058605fc2d28ad9030906360b98341155a16ac4f2818d078a16f4028833b06521d040ae8c5300ee0bc47a18307046a246c0118edb062108d63a080e9046a41dc74682831ba90c1e0b9833b18a601dc4f2818d078a16f402880290652057413882731e8e0094331829f208e282c01180b501d208d4aa042f182e60cec6298077065216f40328e190d36008c17782f119d603a2110c17306760ca41a68237027216f4034834f0be608844ef80e906a225f40b9833b0a7e15040bf80231db60c1c5a14351801205cc1e2815d067625f429f854102fe020401184cd056e4404543890884430d340b985bd067608dc09c81db069e17cc1e281b114da194c32686510e12072c1d383eb072e0884074434f8bea14b49c9897c869b05cc2de834d0e1a50749c98d5a869b0d143dd8196868b05cc0ae833b1f5a04e411b8b210fae106c0748279155a14e43558c408487008c121852881fb11dc29a85af0d0d03de07b80fd0c29040611d810102b50d062dc8974867f040497c433b82560cec057941c867b04ac17f941c867704ac2de8fe3023a17dc09482dd01d10ce626683358012035c15b433383121692198c1010461001e27684e90c521104003432f804614a2196c0af0bed0c8e08990b8863b0654124857686230194980825c8607)))) (q (q (ReplayFast.packedGroup 6 0x1860a2853f1ab1015e1828015002206f40b0802d0bee051410f80f900c1011600a8011037a05840168045060a037c02b81f500db05142fb4057802a00440de8161008a00b406f81f1034607e49b691a0808b005403a81bd0022058400bc20318550056004802d01060054022812b05ea00440f88085015e0c14157800726ce031c11940018386000200ac5e500da002404180150122005c35586f729024b5c0b8844b0032015c05a80790d16024e18082e280f314c426284e7103a218c36240578a6213142f2911309d2223441291190f6a44a200bc0150a6213142f2806d001202140578083008a04ac008825502ae0c040fc86f729024b5c0b880f70896005c02b80b52256083a036c00901060054022812b002200b420e80710ab6024403c84c5012604bc0b3806d01f9024e00a80790122020c20e8009002200b40498137055e001c15f84da8127518403840798122011409580090106004401681f105ea01e40fb4091810a02360578090810b0114a5980150a6a25f2041c01501060bfca5980c28107002406b82ff002a01140958011011a024c04c80070602015c0738083078e02e4042844b057102e607b831c810700b4097816701063a640704085805a021409b89d70d5602e438d888d21f902162c390e71eea0212049c2ff01230c14063408d8012035c17f804502a60a2c28681d10079021601681a71d36071a041c02d025e51ac0b340158012020c022812b005a00540ee810505ba0c04042801b01ae015c26690b30d32141c020826a810b0114095802d002a077404181bb010a059c2f1810505ba004409781b701fa16ac2ad92cf00da432440684c30b1614948478022810b00b408282dd21ee1ae42668243012606da041c045025600b400a81dd00120b740ff808c802b004401687a3002a021416e800901060844046c08d012203342da84c10dee520444e818b090a1d442ec86b7220e0392048c301020a0b7402b86f700164b5a046c2dd01ae10c4859408385ba002437b94810316064c041815706021d4435b9441058604b48a780cd090a2272042c7a3002200b40eb82f30107002403cd36701f900563d18011005a00540eb806185e620240308006802b1e8c00882dd020a0054014830100ae035c069807f00f2314c1578082802b041416e804502a6051c00a8305010a006c19780230d6e02341329161294e0b8a046cf1f222a0b8a00ac04502a6051c1e38069020a0b74095801101b600240468091002a121486285d90bb61a0435086b701ba020c06a868b05c60984928897c81bb0f1c49080ed068e106206ac02d000e020c06a86c50346218443592cf1e9e038a046c0090b6201a4008802d04be02345a4829d000e020c06a81a301ba14a423a8497101a2054967877701c707140e340dd8d6e0bf42fc894281b7462c26690bd0121035601689d703e205dc7bf4083805a14ec0f887bd0282037203fc30500460c42031c6ab014d011600480438602001201fc109003500ee040802480730a74003401180de321c008803904060c142fa81bf1cd100e6008806f03720ca401c8bf11c3e52cc9108305231d00e600882a9000e5104207806f037200e439f8dd90e7644ec85c83230e4200fc17b82ef05d20c14021403980de0ca4004840f03721a2c148826f01fe0b4c1d6803b060a17d429686cd10ca210c2bf86df0e723f342ea90b905de12549d688d52ac5004615494410f4601bc6438011008a018c01d803901aa058c9d6807318a9018e02281b900220aa43d1806f00fe185c38480d5000a17cc19485f1007e018c0c285a508e626ca03fc2c31e3e046a031c0e3290e0972022d441081e06e400880ff05160aa400381fd0f4601bc64382030016337c038841d007200142f9807f087a067405e87770466220437f89a880730c1439a826f05220a2c004806f03720b4c0418045083206142d285d722760c8c2f980c517f500461548007081e01bc64381b9007200442f985ed086a08b41188b210e5e176c08682f705de0ba43448043075e2d8c04540438dea1e8c016803b01b63c6c45d8a03245a093c1318c4b1b2500eea5986ac802300e4207806f190e06e400885f704620c1417b94b3040601dc12040118072103c03781b90be2004401f80db00760974a328064807706e420785f100de00e4008803f01b6510415487a3190e167ca4780d5007601c201fd4b300c500ee2f1840f0372167ca47806f004600ec0758f1b229e141403f80c5214100ee2f187a300de00b4225803b0dbe2cb402190b904460894322810705d249ec170403ba322436c37f83c1034d0046004840f00de321c0dc820301b6040485c85dd165a1b7c78d946f00e2178c008859f0312523c23488bb007e00ec15082e08023004437e826508964642080c2e9235e0ebc5b14011881e06e4a4785a50aca0044104818107c5036e3848185039609cc06d83aa80731e8c004840f00de321c0d4815b011a080c04583d7060a00540c4805900ba17cc08082090616200c44182a10071056e0378c87001206a4194840f037200b40ad8ae307ae17c42f9856102ba057c70c918f1e86059633183cd05b1057e29c854103ba044c00d415d80e6310a0adcc8705521e8c0d480d500e2178c03780090652001c0fe9441037200142f885f300fe10f403980b5175631148c7812c80ff) (q (ReplayFast.packedGroup 6 0x322a013c329049e1b4c47c8419099e031c284809105960b44954950100c2009c008405b8c8a013402b833d065202f406180c900ce016c032859f016e02e48b140b7849e02dc47c8419099e14241688e0681931914026834104d5030e322804d00ae1dac01b8191019a14aa05ec33d0c8a013402b8037049e02f416b82d109fe030c06580c8819b073c52340cb8c8a093c0bd875d000103262ee805b00ca1f7430680231741030e2a083fa817b191402680570ed60cf4322804d032209ac0338f0b05a6049205cd399053502dea8a87f8816b058406f408baa2a4e6c7df406b80ba022a008c01100d5023e008808e814b0044087409f8022262204cc0110195024e00882a2812300440a5408780220932042c0110479020e00887fc8103004410d40038022000a03fc01103d101f60088ac680f300445654071802205d2034c01102d90156008816a808b004409e403f860a16d4135401da1a600fa00dc01b0516007401082b9056e453c022828b0036007401082b90f92054400f4021801201a200ec01b05160074010829b23e601c402a81c10c6e00f2038c01b05160a6c03e8721007a41dc000402180220a8c00d828b0012007449c83b7054200f431a8a770ee200840e18dfa808b29dca59824880430c8404e401b80360024022807105961f2414988ad2732008403340718516002403880d7012501c600880450dbe0a8c00d80110a8e019c05283290012160c17981e9088a00e202bc0f50b7209aa022c0110036002417f806729660a8c1db8077065231547038e311cce0b141178eee80370a2c022914f05361c8403e854700350116033801f27324eec45687c90526008600885f30bda2734a59808f013a38c200dc28b003e032400482692a561f24303922f0d760b44019401788060aca008c011002e029405b4017802e004400d86ed0de6008405b402d8e6a047c170801925d50086008801d0eb6164449482bc8037004485180b6802f005c3f48070802f004400e80b701b200b40f98017003610540f08b410265006e008801d01dd005e0168011002e16f40958fe30bee003409182dd0252078200bc02d00222a840f98009060206640bc8169002e006c3ad81230dfe0084006823b042604ca010c53b089a346c68c863704d9006e2fa8ae7060a14ec68d903d0041005e008802d015e0b743d381e0802b04ac9374011801201fc00d80a500ae019c00a801101be058400b830503623d0c0228329030a193486c828b20ee01148c78beb17da1af45f7404585160592013c3051aea3e8411280268077021c01d40258b420754032401b802e001400d852d002a0ca400b932e8037015c03c80230036005c002804503aa076c012830500fe29b43268ff3231d01fe00a80171f1d01865f5806080f3005c00a8329018a3812030ce19231e29b2022c015004a005c0228057060a008c032825d0c6e198c02b83050046019401280150652005c3298294808b031418d401b802e0054008801a804b005c00a8011078a006e0b08004802f005c1e28017008a01e4012916100ae0c14005801b04b6018476781eb0be60fd200bc025062e005c0168083036d018600591610706012c91894710be645fa00dc045004a002c03c801b0896015c182806102e246e4767841d002a004401680c71d4601c415f80c50b56314c2b7884f106a02f408c81f512f607da030d161002a00441c1864110b201042fb876b02c100960228057002a004406f8067048e0584030808103b6078c5a3807f05a60b44284917709a20094986836f229d01fe02b80df002a00440b0806103c6076c1c1837b0dae2d1c02281d1044a007c15082eb05ce0b945be841880c30054008801b062e00b403081d70a720212030c0150022015c06f8161060a01e40fc807112d616ac2f188390089006e02b801b008a01e48b0805700460514182806100fe01940238223009602443b8832e8123005400882f705d2148c17085d30bee17d40b086630d22189a030d16122b6018490883e280c3008c0a283050a4a0cbc26a82eb0bee2384170404580ae0c1400b802d00c201140a2802304ba099400d82f503de021c04c80a3283a076c0484099923615940d58187231e5074048c1e314d9006e011814500360bdc5a1404580c2015c00a8011005a011407c809103ea0a94062881703ed024603382b900d30b1c168801e80c30c5c008802d00c201a40eb80150a7e0216008802d042203e409b86ab0d9621847c982af0ede001a034c0150a7e0c5c0418057060a0514011825d04ca01a4048941c80c30c5c0418057060a00540308085028a008c12e82650a7e01a4048c1d524561e5443680150a7e008c0a284d9062e1b34365868b0d420cbc291921105d2174c52382e0810b0c5c00a809f03f2020c016821f0a7e03e40ef80850f1a1eac915902d00d205c44f24061862e005404f81f90106015c182802d00c2087c07c81df010a1eaca1c902c810b4b3c07e408380ae005c00a8011005a0584097809f00c205ba03ccd7d00ae005c00a8011005a09248298161025e0bd477b8325028a05ba02bc0152966150422e4045801e07ba00bc015002206f40b0804500ea005a022c305008a015c03c80152b86179400881bd02c200b47f1813709b603f203cc011005a0abc15f4057802a00440de8161008a0184016805703ad) (ReplayFast.packedGroup 6 0x6c000864d00223d0c45d40118516003c001873d079a0702000c00305160002001c0110042000a012c3cb0049001e02d8006802f005c003408b81da001a01ac035000d02261e582be810b05f400340779502001a035c277000d019e4b0800680cb29a400340138026001a030cea3000d017615a800680b340fc0034057927a001a029d1ad000d0136835800680970acc00340478e46001a020c207000d00fe102800680670f940034031868e001a014c34b000d009e1a480068007000c03394b300520012008c00900221a64013801d225e00c432386f5003500c631a829a804f009c00886390e2100a619485f31c3d009e00886391ab50046033800300ee0044a5994f90be630ba008c28b00224e4c607401180ce00442de8009003a142c2e9926f03aa049c734401180ce080c001c003004e356a001c0310052004400e814f02b2050c0aa8027048a14b426c8e0718aa32dc6718e51091a000c04b80530ef61f4c3c1803305be37a43458f3d01e20a6433a90e280670b3401982fd0502372a018c01102b205540138754805300440aa8028804f0044a59824480330064018401f80120c02008c0090516035c180850d00320b8a005c00b009a00441748019003d002e026801105d2009c00e801900161c9c133863d0c823bdc1708b4b27e5002e026801105d201040138301003a006401f80c500160c1431b93010abe3bdc87f86630c9e40dc7a08227022a028405680a90a3e0b8201fc305009a004417480270602007400c810b0222044c01185f50bee49ec0b082e1294e1cd405f93ad09de4fca005c00b18c100460088041009a0c0400e8019007e0c5416482c7191e1714629804704fa2522023ccdb0232325a01fc04d05ce0044020801d003200fc6d68cd51afe08346c3403f80220104013801d008e18dca59822b007e0744629827d05122f8c4bc8dc2808f01341738041003a004473f8dd319d208346f9401180820134180801d0a820cbc0088047062a103c02b4047803a01341808541065e009c129829f05920b9c16380471d2e11248bb80c4808f013400883010a82007419780568023007402683010a820cbc0208011051a0264023829d1d6e001a023c31500b204e2020c04d0602007417782ed008215041978047000e012ca86805980223adc04c404b84e60134177801d060201042a0832f05da009c02586630a820c14138806b04a2007403285a108d2015e2a080b50189012e02682ef003a0c040208541065e0162023c04d05de007418080410a820cbc17282ed04a2009c02586070c22194c32e82750cb6015c30e806b03360f942ec8b25008e06ac48480c48097013417682e505de007418080410a820cbc12880270096017402b863709960f94138861c80bb150412881890c3a1cb402cc2250189012e1ef825100ba01ac0cd82390c3a06c41ce8b2507c90106026804105aa00746478637003a013402082d51e8a323a023c251026a187441180b309be06ac7ac4041809a00740208019009a0b9403082e080830bbc0908300804f0134180801d0032011c020802705de0b9417080590096314a02cc541048e0cbc062404b9e8e33a408c8cc2804f007402c804d296608fc06382470602009c29f8233018a0cbc08980711f5a0962013c01d00b20134a59823f0bea17dc31b86630c9e08ac02580470602006404282e905c21cd40138bfb231e079c1138160810b0134180801d0082011c090405f877a4ccc0484059809a0c0400e8019008231842a08247018a008c02bc30500c9013600e801900be01340208057108d013602f805904e61c2402640618516002a026c01d0fba013432f818505161c9a02cc01900be018448b8847003a013406080850ac6022c5a480890626016409d40898032017c48b8847003a1f74026843110b21c9c044408b8032017c48b8847003a1f74026850308e60b3c393830d0113065411c8978810b10640c183c7211a0f141d74061803a013400c80c104a210643818019003a017c02680c104a210643ee83d10862186c39a800b0dba0e1c055405f803a0134a598f45003207443954057808e01045a482fb00bd013631e86370fb9007600e804d0be6096c12580191b7e01342f98bd100ad016e30e82b280af006400e825b0452092c0d68947107d013600e825b1cd100de7c48006804f27cc1c18092804b0214022401d8a5a52cc22e40198f9200640268645006e0abc0038025007e016c9cd808b04d614ac033805700ce0da4a8a8007049e095c0b08329003a06e401394c100d205bc954853902ce0224740405b8c8a013401f8025055e001c02d806700c2015e02b808f0516031c19a8091229e1b7c2bf88751f264b3c974804480c3016c06f8645009a00fc0128037049e018416880d102c2023c19488b5298237e2030c067018e0a2c06f824f04ae0adc53884cf09a2453c45d818502c2023c29b80270c9e195404f8e3e804f01cc19483c10b6601842c6802680c301cc19483c1054e420202dd4b3004a023c718405785fe08ec05d4027851e1f44389402580b619140268057067a009413581170a82022c0d794b312fa28f2012c33d00b619140268057055e00dc127824b01be08e40e8828d004a078c0f281db0e12009c07988f908323c2c33f82d10fb9009e003824f004e0dfc36c88f90832133c2ef850901a2))) (q (ReplayFast.packedGroup 6 0x1c0018019078200cc12a81a31ab20b742d382f28017001c0374005837a000e00a80030136001c002823b001a059c0058019002d005600180070256001419f80070256507416e800d0b7a095409482f88003007c0004003800e000c2de80290055000e00a800700060b74015812b0012001c021402b802a0064002802a800700640028007000617dc095802b82ce005e0b7801f00c500560028007001a04ac0138166800b001c04680070eb600540b1859105221c7413784e50d421a2c85186df00320014362840110ca16d437b801680530b7400140018afa0002013cfad0001001641d8004804b53740004023a6820012010c84d0001007e2628004803b0fb4000401b8a62001200cc53b0009004e1f88000800700040018013003e003a00bc0930e0a0012009c1050606090c01780a325de3c6c8a74011800e007a007d4b3000a000429d83271c31001e001800180021e8c02a4001800a00043a0801700d2001c11b80250112020c007821d0b1a162c2c0819f00360384073939d00fe16f4040871b0bd24b3c3a2880d111a26740a280230606502c26185d909a6135404c927708320a5c4a5400f8002001c00b806901061f0444a9354800f001400d853f0e82001c430800f010e3c4a007c005000e20d440688750012005c03485bd0bee007437f81451fbe16bc1d6870b06c61b7ca4f894a800f0014000871b1f26267c9aa801900fd000600880210056003c0048d59003a527c023901b031e157c01c801b042e001c000400f802200844a586ff010216f400285e1008e00240d8813900d6003c0098093004e4c8c01d86e907fe07b2010c01700d1004600b8069000a002401c812b0a7e16f40d8813900d6003c00880930052008403d80b1231e35cc374894a80430014023853f01020ac439e8f1b12f9006e00b80690b7a04ac00685f702520b7403f4017800a1d040168017010e01fc262801b08ea16647af8ff1112200242d986ff25fa43f48a580470b920fac0a480130346021401f804480370014010802d0e82005c043807f006a00dc37f84c5037a029c0578161003600c201bc005098a17d40538304806b00142d9801700fe13143a08087005a00842f985f1014e028401a8037052241dc72e40378e361c5c00486ff0e7a1b7c385887510fa3e4c43387490d960fac18b80570072253a01ac0050dfe00c64cf80ce802f005c16e8a2d0289005e0188021037a005c5488160802f00c4010823b020a011400b852680631a84002802d004200c4022823b003643f4447884310223f2c01a814500ea35945038ced129500d60188045003643f444788110226008411d802d006a176c19140358606149403a8475138500c637f8021037a08640d18161020a0b7400b90090605005e2ed81a32192005a016c005010200840de852d0a7e14ec04f823b060a008c02281a3001200bc37f90c9008e00b42ed84d3020a14a405180310126022c7fd84792406252a018c0470012193445d8061011600c4158402d800a14ec29f852d020a0c0a015c0050a76027c182806c8043008402281a32192001409c81bd0012017401c80fd0dfe024c7fd894b042e16d477b9203003a000479892ea80432c84010400b8206002c2ed82dd293a00aa010c0370e361d04043807f000a4be4073839b1fe228d2005c2dd02062e6c015400580e2001401a802d0016025c1df800d0066016c37f8fdf10ea3e4c0104035800a00b411d4005800a00f2019c591214601243ac868b0dbe14b49e040058006002c04b800500b2412c02d400b825650742de800d25560b7402d8129011d001604a87c1112a0fb487880a880070ef40198005000600cc19594110fea1fdc421886729ca1b3436f868b2146017c030400798360292001c003077a16f4004832b046e01347d8828d000e055c00e800b00f21dd437487d7012500be182814500a1000e4978033005e058c01a8033005e00240018167006600bc0238009065601dc1d9906d013500be19592a9077a0014a0887f510861ea4a72831f02cd002e96b86df0ee9001e00492e90e3617dc44788911322210400e884310ce05142d594e50a2e1b7c96b807c800b117499483eb275a001404e800702c206e4a598305275a0fac19580d900a64aa40b38073005e1ea434587910262039c85c82090a262cb2003c09d00120cac07e92a901b2017c0b392f900e61ea407381cc800b4ca419593ad07d603640bd8009000e017c0dc83c5046e08c40d9800505d2244c08e4007a75a52cc1828067008e00e4025838b0026004402080fb0076559c003873d1e8e4bbc78f800b061a194416a82d303a6013a028c023014100b60288097005a02a63d1805a805b0cac0168fad007900b602690a52552016a000c00100590296000927a8143000405f40858002021204fc0010149026600084d6812f000417a408f8002082a038c00100e1016e000823280a3000402d90a500a208ca02dc32b007a000441e900700b208ca028c32b297220f4074803d80020962019c0010a8214b401e803302c20534062403d800214fc019823704b200f411980011f5a01c201ec0010a82014406240338a5a04fa010d2e901d1006e38d80e880332c8402240118baa175c019400f8272019a001c0fd0125000614580030002008415c800900320b84175800a80030a2c001803d001e) (q (ReplayFast.packedGroup 2 0x440498025008e00e409c80650e6a24e2007c0010f46002c12a40018016003c01382f90036000200ac5b3000500361e08002800f001c00985f4800f003400380ae80270c14006c00f0016000c00686ff135221d44218c8505f2004c99a400f800e00a2006c00700120034180800f296617cc010400d8016) (ReplayFast.packedGroup 1 0x1e8c0008003000a01e401180930012002c3d18001012203f2002c015001a003c0018009000a03f4a40801d02e256ba002c003001e001400980070012)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35788 : (runProg 6 (evenMask 217) (s35788,get4 s35788 0) p35788).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H3 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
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
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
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
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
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
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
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
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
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
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z994 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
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
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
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
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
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
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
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
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1492 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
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
  have Z1572 := (m.sepC 30 (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1588 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1609 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1611 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1612 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1613 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1615 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1616 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1618 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1656 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1657 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1658 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1659 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1660 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1668 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1669 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1670 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1671 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1676 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1753 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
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
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1776 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1777 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1793 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1807 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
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
  have Z1874 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1878 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1880 := (m.upC 35 1 [39, 43, 51] (by decide))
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
  have Z1904 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1905 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1913 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1947 := (m.upC 37 0 [36, 39, 5] (by decide))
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
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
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
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2034 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2038 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
  have Z2050 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2052 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2053 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2055 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2056 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2059 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2061 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2062 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2065 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2068 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2071 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2077 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2084 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2086 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2088 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2090 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2093 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2114 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2173 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2218 := (m.upC 42 0 [40, 10] (by decide))
  have Z2221 := (m.upC 42 0 [46, 10] (by decide))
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
  have Z2242 := (m.sepC 43 (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2327 := (m.upC 44 1 [60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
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
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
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
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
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
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2700 := (m.upC 52 0 [48, 36, 20] (by decide))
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
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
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
  have Z3185 := (m.upC 61 1 [60, 63, 57] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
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
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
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
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4009 := (m.poolC true [7, 31] [16] 0 0 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4011 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4019 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4023 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4026 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4145 := (m.poolC true [13, 28] [16] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4193 := (m.poolC true [14, 21] [16] 0 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4513 := (m.poolC true [28, 31] [16] 0 0 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4553 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4555 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4561 := (m.poolC true [31, 38] [16] 0 0 (by decide))
  have Z4562 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4563 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4645 := (m.poolC true [37, 62] [16] 0 0 (by decide))
  have Z4646 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4647 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [40] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [40] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 15] [40] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 33] [40] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 39] [40] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6089 := (m.poolC false [5, 54] [40] 0 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [40] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 27] [40] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 39] [40] 1 0 (by decide))
  have Z6238 := (m.poolC false [15, 18] [40] 1 0 (by decide))
  have Z6246 := (m.poolC false [15, 23] [40] 1 0 (by decide))
  have Z6254 := (m.poolC false [15, 27] [40] 1 0 (by decide))
  have Z6258 := (m.poolC false [15, 29] [40] 1 0 (by decide))
  have Z6273 := (m.poolC false [15, 51] [40] 0 0 (by decide))
  have Z6274 := (m.poolC false [15, 51] [40] 1 0 (by decide))
  have Z6310 := (m.poolC false [17, 27] [40] 1 0 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6318 := (m.poolC false [17, 30] [40] 1 0 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6338 := (m.poolC false [17, 54] [40] 1 0 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6378 := (m.poolC false [18, 39] [40] 1 0 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 54] [40] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6570 := (m.poolC false [29, 30] [40] 1 0 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6590 := (m.poolC false [29, 54] [40] 1 0 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6630 := (m.poolC false [33, 39] [40] 1 0 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6650 := (m.poolC false [33, 63] [40] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 53] [40] 1 0 (by decide))
  have Z6677 := (m.poolC false [51, 54] [40] 0 0 (by decide))
  have Z6698 := (m.poolC false [53, 63] [40] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [29, 30, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [29, 54, 57] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [30, 54, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  intro h16 h20 h30 h56 h60 h64 h78 h84 h87 h91 h94 h112 h120 h124 h126
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
  have u23 := (R u87 Z1148 87)
  have u27 := (R u91 Z1360 91)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u110 := (R u126 (R u112 (R u109 Z2358 109) 112) 126)
  have u111 := (R u112 (R u109 (R u107 Z2409 107) 109) 112)
  have u48 := (R u112 Z2435 112)
  have u49 := Z2488
  have u113 := Z2489
  have u52 := (R u60 (R u56 (R u20 Z2646 20) 56) 60)
  have u62 := (R u126 Z3158 126)
  have good : Claims4 f s35788 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3633,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u109 Z657 109),Z4882,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1608,(R (R Z6590 u30 30) u94 94),Z1608,Z1608⟩,⟨(R u49 Z2496 49),(R (R Z7652 u30 30) u94 94),(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨Z176,Z3864,Z176,Z176⟩,⟨(R u20 Z995 20),(R Z5065 u78 78),(R u20 Z995 20),(R u20 Z995 20)⟩,⟨(R u107 Z1819 107),(R Z6926 u16 16),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u113 Z2719 113),(R Z7835 u52 52),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u87 Z334 87),(R Z4164 u78 78),(R u87 Z334 87),(R u87 Z334 87)⟩,⟨(R u87 Z1190 87),Z5277,(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨Z1985,(R Z7237 u64 64),Z1985,Z1985⟩,(R u107 Z3037 107)⟩,⟨⟨Z481,Z4647,Z481,Z481⟩,⟨(R Z1358 u94 94),Z5737,(R Z1358 u94 94),(R Z1358 u94 94)⟩,⟨(R u43 Z2214 43),(R Z7406 u52 52),(R u43 Z2214 43),(R u43 Z2214 43)⟩,Z3378⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3675,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z749 u16 16),Z4926,(R Z749 u16 16),(R Z749 u16 16)⟩,⟨(R (R Z1650 u16 16) u64 64),(R (R Z6739 u30 30) u94 94),(R (R Z1650 u16 16) u64 64),(R (R Z1650 u16 16) u64 64)⟩,⟨(R u113 Z2519 113),(R (R Z7688 u30 30) u94 94),(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3984,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u87 Z1072 87),(R Z5120 u78 78),(R u87 Z1072 87),(R u87 Z1072 87)⟩,⟨Z1869,Z6975,Z1869,Z1869⟩,Z2787⟩,⟨⟨Z360,Z4222,Z360,Z360⟩,⟨(R u56 Z1216 56),Z5455,(R u56 Z1216 56),(R u56 Z1216 56)⟩,⟨Z2038,(R (R Z7286 u52 52) u64 64),Z2038,Z2038⟩,(R u126 (R u109 Z3139 109) 126)⟩,⟨⟨(R u43 Z516 43),Z4750,(R u43 Z516 43),(R u43 Z516 43)⟩,⟨(R u91 Z1407 91),Z5806,(R u91 Z1407 91),(R u91 Z1407 91)⟩,⟨(R u107 Z2239 107),(R (R Z7457 u30 30) u94 94),(R u107 Z2239 107),(R u107 Z2239 107)⟩,Z3433⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3716,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u112 Z822 112),Z4981,(R u112 Z822 112),(R u112 Z822 112)⟩,⟨(R u49 (R u1 Z1688 1) 49),Z6819,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u113 Z2556 113),(R (R Z7762 u52 52) u64 64),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z267,Z4028,Z267,Z267⟩,⟨Z1114,(R Z5165 u78 78),Z1114,Z1114⟩,⟨Z1889,(R Z7015 u64 64),Z1889,Z1889⟩,(R u56 Z2850 56)⟩,⟨⟨Z387,Z4514,Z387,Z387⟩,⟨(R u91 Z1283 91),Z5493,(R u91 Z1283 91),(R u91 Z1283 91)⟩,⟨(R u56 Z2068 56),(R Z7337 u16 16),(R u56 Z2068 56),(R u56 Z2068 56)⟩,Z3211⟩,⟨⟨Z579,Z4778,Z579,Z579⟩,⟨(R u60 (R u20 Z1433 20) 60),(R (R Z6134 u30 30) u94 94),(R u60 (R u20 Z1433 20) 60),(R u60 (R u20 Z1433 20) 60)⟩,⟨(R u45 Z2299 45),(R (R Z7522 u30 30) u94 94),(R u45 Z2299 45),(R u45 Z2299 45)⟩,Z3467⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3826,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z927,Z5020,Z927,Z927⟩,⟨Z1773,(R Z6869 u52 52),Z1773,Z1773⟩,⟨(R (R Z2675 u120 120) u124 124),(R (R (R Z7786 u30 30) u64 64) u94 94),(R (R Z2675 u120 120) u124 124),(R (R Z2675 u120 120) u124 124)⟩⟩,⟨⟨(R Z297 u78 78),Z4096,(R Z297 u78 78),(R Z297 u78 78)⟩,⟨(R Z1146 u94 94),Z5238,(R Z1146 u94 94),(R Z1146 u94 94)⟩,⟨Z1956,(R (R Z7139 u30 30) u94 94),Z1956,Z1956⟩,(R u60 Z2949 60)⟩,⟨⟨Z404,Z4560,Z404,Z404⟩,⟨Z1322,Z5632,Z1322,Z1322⟩,⟨(R u109 (R u107 Z2139 107) 109),(R (R (R Z7368 u16 16) u30 30) u94 94),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,(R u126 (R u112 Z3306 112) 126)⟩,⟨⟨Z607,Z4849,Z607,Z607⟩,⟨(R Z1514 u94 94),(R (R Z6366 u30 30) u94 94),(R Z1514 u94 94),(R Z1514 u94 94)⟩,⟨(R u45 Z2334 45),(R (R Z7579 u30 30) u94 94),(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3560⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3641,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u109 Z664 109),(R Z4904 u78 78),(R u109 Z664 109),(R u109 Z664 109)⟩,⟨(R u87 Z1612 87),Z6638,(R u87 Z1612 87),(R u87 Z1612 87)⟩,⟨(R u113 Z2507 113),(R (R Z7656 u30 30) u94 94),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z185,Z3880,Z185,Z185⟩,⟨(R u20 Z1003 20),(R Z5089 u78 78),(R u20 Z1003 20),(R u20 Z1003 20)⟩,⟨Z1833,Z6933,Z1833,Z1833⟩,⟨Z2731,(R (R Z7848 u52 52) u64 64),Z2731,Z2731⟩⟩,⟨⟨Z341,(R Z4188 u78 78),Z341,Z341⟩,⟨(R u87 Z1194 87),Z5285,(R u87 Z1194 87),(R u87 Z1194 87)⟩,⟨(R Z1993 u110 110),(R (R Z7257 u30 30) u94 94),(R Z1993 u110 110),(R Z1993 u110 110)⟩,(R u107 (R u91 Z3045 91) 107)⟩,⟨⟨Z489,Z4690,Z489,Z489⟩,⟨(R u91 Z1389 91),Z5755,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R u43 Z2222 43),Z7419,(R u43 Z2222 43),(R u43 Z2222 43)⟩,Z3388⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3682,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z758,Z4930,Z758,Z758⟩,⟨Z1658,(R Z6767 u16 16),Z1658,Z1658⟩,⟨(R u49 Z2528 49),(R (R Z7703 u30 30) u94 94),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R u65 Z231 65),Z4000,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R u87 Z1083 87),(R Z5140 u78 78),(R u87 Z1083 87),(R u87 Z1083 87)⟩,⟨Z1876,Z6980,Z1876,Z1876⟩,(R u56 Z2793 56)⟩,⟨⟨Z369,Z4232,Z369,Z369⟩,⟨(R u56 (R u20 Z1220 20) 56),Z5463,(R u56 (R u20 Z1220 20) 56),(R u56 (R u20 Z1220 20) 56)⟩,⟨(R Z2047 u111 111),(R Z7295 u16 16),(R Z2047 u111 111),(R Z2047 u111 111)⟩,(R u109 Z3147 109)⟩,⟨⟨(R u43 Z530 43),(R Z4757 u78 78),(R u43 Z530 43),(R u43 Z530 43)⟩,⟨(R u91 Z1411 91),Z5842,(R u91 Z1411 91),(R u91 Z1411 91)⟩,⟨(R u43 Z2244 43),(R Z7473 u64 64),(R u43 Z2244 43),(R u43 Z2244 43)⟩,Z3439⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3733,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u49 (R u1 Z846 1) 49),Z4985,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u113 (R u65 Z1723 65) 113),(R (R Z6830 u30 30) u94 94),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨Z2575,(R (R Z7772 u30 30) u94 94),Z2575,Z2575⟩⟩,⟨⟨Z271,(R Z4050 u78 78),Z271,Z271⟩,⟨Z1125,(R Z5177 u78 78),Z1125,Z1125⟩,⟨(R u45 Z1905 45),(R Z7056 u16 16),(R u45 Z1905 45),(R u45 Z1905 45)⟩,(R (R u56 Z2864 56) u64 64)⟩,⟨⟨Z391,Z4522,Z391,Z391⟩,⟨(R u91 Z1292 91),Z5600,(R u91 Z1292 91),(R u91 Z1292 91)⟩,⟨Z2079,(R (R (R Z7344 u16 16) u30 30) u94 94),Z2079,Z2079⟩,(R Z3236 u64 64)⟩,⟨⟨Z589,Z4803,Z589,Z589⟩,⟨(R (R Z1465 u84 84) u124 124),Z6210,(R (R Z1465 u84 84) u124 124),(R (R Z1465 u84 84) u124 124)⟩,⟨(R u45 Z2307 45),(R (R Z7533 u30 30) u94 94),(R u45 Z2307 45),(R u45 Z2307 45)⟩,Z3501⟩⟩,⟨⟨⟨Z141,Z3830,Z141,Z141⟩,⟨(R Z933 u84 84),Z5028,(R Z933 u84 84),(R Z933 u84 84)⟩,⟨Z1777,(R Z6885 u16 16),Z1777,Z1777⟩,⟨(R (R (R Z2679 u84 84) u120 120) u124 124),(R (R (R (R Z7790 u30 30) u52 52) u64 64) u94 94),(R (R (R Z2679 u84 84) u120 120) u124 124),(R (R (R Z2679 u84 84) u120 120) u124 124)⟩⟩,⟨⟨Z302,(R Z4122 u78 78),Z302,Z302⟩,⟨(R u87 Z1177 87),Z5246,(R u87 Z1177 87),(R u87 Z1177 87)⟩,⟨Z1965,(R Z7158 u52 52),Z1965,Z1965⟩,(R u60 Z2962 60)⟩,⟨⟨(R u65 Z437 65),Z4564,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1335,Z5709,Z1335,Z1335⟩,⟨Z2173,(R Z7384 u16 16),Z2173,Z2173⟩,Z3322⟩,⟨⟨Z611,Z4853,Z611,Z611⟩,⟨Z1518,(R (R Z6458 u30 30) u94 94),Z1518,Z1518⟩,⟨(R u45 (R u43 Z2394 43) 45),(R (R (R Z7600 u30 30) u52 52) u94 94),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,Z3570⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3654,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R (R Z694 u16 16) u30 30),(R Z4911 u78 78),(R (R Z694 u16 16) u30 30),(R (R Z694 u16 16) u30 30)⟩,⟨(R u91 (R u87 Z1616 87) 91),(R Z6698 u64 64),(R u91 (R u87 Z1616 87) 91),(R u91 (R u87 Z1616 87) 91)⟩,⟨(R u113 Z2511 113),Z7661,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R Z191 u84 84),Z3884,(R Z191 u84 84),(R Z191 u84 84)⟩,⟨Z1042,(R Z5094 u78 78),Z1042,Z1042⟩,⟨(R Z1858 u52 52),Z6940,(R Z1858 u52 52),(R Z1858 u52 52)⟩,(R u126 Z2768 126)⟩,⟨⟨(R u87 Z345 87),Z4196,(R u87 Z345 87),(R u87 Z345 87)⟩,⟨(R u87 Z1198 87),Z5297,(R u87 Z1198 87),(R u87 Z1198 87)⟩,⟨Z2006,(R (R Z7261 u30 30) u94 94),Z2006,Z2006⟩,(R u60 (R Z3076 u52 52) 60)⟩,⟨⟨Z501,Z4736,Z501,Z501⟩,⟨(R u91 Z1393 91),Z5767,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R u107 Z2226 107),(R (R Z7435 u30 30) u94 94),(R u107 Z2226 107),(R u107 Z2226 107)⟩,Z3394⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3688,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z775 u111 111),Z4955,(R Z775 u111 111),(R Z775 u111 111)⟩,⟨Z1669,(R Z6775 u16 16),Z1669,Z1669⟩,⟨(R u49 Z2532 49),(R (R (R Z7736 u30 30) u52 52) u94 94),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R u65 Z239 65),Z4010,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1098,(R Z5148 u78 78),Z1098,Z1098⟩,⟨Z1880,(R (R Z7001 u30 30) u94 94),Z1880,Z1880⟩,(R u87 Z2829 87)⟩,⟨⟨(R Z378 u16 16),Z4426,(R Z378 u16 16),(R Z378 u16 16)⟩,⟨(R u87 Z1235 87),Z5467,(R u87 Z1235 87),(R u87 Z1235 87)⟩,⟨(R u56 Z2052 56),(R (R (R Z7311 u16 16) u30 30) u94 94),(R u56 Z2052 56),(R u56 Z2052 56)⟩,(R u126 Z3186 126)⟩,⟨⟨(R u107 (R u91 Z548 91) 107),(R Z4767 u78 78),(R u107 (R u91 Z548 91) 107),(R u107 (R u91 Z548 91) 107)⟩,⟨Z1425,(R Z6038 u16 16),Z1425,Z1425⟩,⟨(R u43 Z2251 43),(R Z7480 u52 52),(R u43 Z2251 43),(R u43 Z2251 43)⟩,Z3455⟩⟩,⟨⟨⟨Z88,Z3763,Z88,Z88⟩,⟨(R u113 (R u65 Z872 65) 113),Z5004,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1754,(R (R Z6849 u30 30) u94 94),Z1754,Z1754⟩,⟨(R u113 Z2604 113),(R (R (R Z7777 u30 30) u52 52) u94 94),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z283,Z4064,Z283,Z283⟩,⟨Z1133,Z5212,Z1133,Z1133⟩,⟨(R u109 Z1925 109),(R Z7065 u16 16),(R u109 Z1925 109),(R u109 Z1925 109)⟩,Z2916⟩,⟨⟨Z395,Z4532,Z395,Z395⟩,⟨Z1307,Z5608,Z1307,Z1307⟩,⟨(R u112 Z2086 112),(R Z7359 u16 16),(R u112 Z2086 112),(R u112 Z2086 112)⟩,(R Z3258 u111 111)⟩,⟨⟨Z593,Z4812,Z593,Z593⟩,⟨(R Z1490 u30 30),(R (R (R Z6258 u16 16) u30 30) u94 94),(R Z1490 u30 30),(R Z1490 u30 30)⟩,⟨(R u45 Z2312 45),(R (R (R Z7538 u30 30) u64 64) u94 94),(R u45 Z2312 45),(R u45 Z2312 45)⟩,Z3515⟩⟩,⟨⟨⟨Z156,Z3847,Z156,Z156⟩,⟨(R u91 (R u87 Z979 87) 91),Z5036,(R u91 (R u87 Z979 87) 91),(R u91 (R u87 Z979 87) 91)⟩,⟨Z1781,(R Z6900 u64 64),Z1781,Z1781⟩,⟨(R u49 Z2688 49),(R (R Z7794 u30 30) u94 94),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨(R Z323 u23 23),(R Z4145 u78 78),(R Z323 u23 23),(R Z323 u23 23)⟩,⟨(R u87 Z1181 87),Z5261,(R u87 Z1181 87),(R u87 Z1181 87)⟩,⟨Z1970,(R Z7182 u16 16),Z1970,Z1970⟩,Z2982⟩,⟨⟨Z459,Z4588,Z459,Z459⟩,⟨Z1343,Z5717,Z1343,Z1343⟩,⟨Z2178,(R (R Z7389 u16 16) u52 52),Z2178,Z2178⟩,Z3328⟩,⟨⟨Z615,Z4861,Z615,Z615⟩,⟨Z1582,(R Z6490 u64 64),Z1582,Z1582⟩,⟨(R u112 Z2480 112),(R (R (R Z7604 u30 30) u64 64) u94 94),(R u112 Z2480 112),(R u112 Z2480 112)⟩,Z3614⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3670,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z724,(R Z4915 u78 78),Z724,Z724⟩,⟨(R (R Z1646 u16 16) u30 30),(R (R Z6722 u30 30) u94 94),(R (R Z1646 u16 16) u30 30),(R (R Z1646 u16 16) u30 30)⟩,⟨(R u113 Z2515 113),(R Z7673 u52 52),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R u1 Z200 1),(R Z3978 u78 78),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R Z1065 u23 23),(R Z5116 u78 78),(R Z1065 u23 23),(R Z1065 u23 23)⟩,⟨(R Z1863 u52 52),Z6959,(R Z1863 u52 52),(R Z1863 u52 52)⟩,(R u126 Z2778 126)⟩,⟨⟨Z354,Z4214,Z354,Z354⟩,⟨(R u20 Z1212 20),Z5435,(R u20 Z1212 20),(R u20 Z1212 20)⟩,⟨Z2021,Z7272,Z2021,Z2021⟩,(R u45 Z3117 45)⟩,⟨⟨(R Z508 u78 78),Z4742,(R Z508 u78 78),(R Z508 u78 78)⟩,⟨(R u91 Z1399 91),Z5789,(R u91 Z1399 91),(R u91 Z1399 91)⟩,⟨(R u107 Z2232 107),(R (R Z7453 u30 30) u94 94),(R u107 Z2232 107),(R u107 Z2232 107)⟩,Z3415⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3710,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z811,Z4959,Z811,Z811⟩,⟨(R Z1673 u94 94),(R Z6788 u52 52),(R Z1673 u94 94),(R Z1673 u94 94)⟩,⟨(R u113 Z2552 113),(R (R (R Z7740 u30 30) u64 64) u94 94),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z258,Z4019,Z258,Z258⟩,⟨Z1105,(R Z5156 u78 78),Z1105,Z1105⟩,⟨Z1885,(R (R Z7005 u30 30) u94 94),Z1885,Z1885⟩,(R u87 Z2833 87)⟩,⟨⟨Z382,Z4444,Z382,Z382⟩,⟨(R Z1275 u27 27),Z5475,(R Z1275 u27 27),(R Z1275 u27 27)⟩,⟨(R u56 Z2059 56),(R (R (R Z7323 u16 16) u30 30) u94 94),(R u56 Z2059 56),(R u56 Z2059 56)⟩,(R u126 (R (R Z3207 u94 94) u110 110) 126)⟩,⟨⟨(R u107 (R u91 Z557 91) 107),Z4774,(R u107 (R u91 Z557 91) 107),(R u107 (R u91 Z557 91) 107)⟩,⟨(R u60 Z1429 60),Z6078,(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨(R u107 Z2272 107),(R (R Z7503 u30 30) u94 94),(R u107 Z2272 107),(R u107 Z2272 107)⟩,Z3462⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3774,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u20 Z894 20),Z5012,(R u20 Z894 20),(R u20 Z894 20)⟩,⟨Z1769,(R (R Z6853 u30 30) u94 94),Z1769,Z1769⟩,⟨(R u113 Z2614 113),(R (R (R Z7782 u30 30) u52 52) u94 94),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z292,Z4082,Z292,Z292⟩,⟨(R Z1142 u94 94),Z5216,(R Z1142 u94 94),(R Z1142 u94 94)⟩,⟨Z1943,(R (R Z7086 u30 30) u94 94),Z1943,Z1943⟩,(R u113 Z2934 113)⟩,⟨⟨Z399,Z4554,Z399,Z399⟩,⟨Z1315,Z5616,Z1315,Z1315⟩,⟨(R Z2098 u120 120),(R (R (R Z7364 u16 16) u30 30) u94 94),(R Z2098 u120 120),(R Z2098 u120 120)⟩,(R Z3263 u111 111)⟩,⟨⟨Z599,Z4830,Z599,Z599⟩,⟨Z1507,(R (R Z6314 u30 30) u94 94),Z1507,Z1507⟩,⟨(R u109 Z2325 109),(R Z7558 u52 52),(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3524⟩⟩,⟨⟨⟨(R u20 Z161 20),Z3860,(R u20 Z161 20),(R u20 Z161 20)⟩,⟨(R u20 Z990 20),(R Z5060 u78 78),(R u20 Z990 20),(R u20 Z990 20)⟩,⟨(R u43 Z1793 43),(R Z6916 u64 64),(R u43 Z1793 43),(R u43 Z1793 43)⟩,⟨(R u113 Z2712 113),(R Z7818 u52 52),(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨Z330,(R Z4152 u78 78),Z330,Z330⟩,⟨(R u87 Z1185 87),Z5269,(R u87 Z1185 87),(R u87 Z1185 87)⟩,⟨Z1976,(R (R Z7206 u30 30) u94 94),Z1976,Z1976⟩,Z2992⟩,⟨⟨Z475,Z4626,Z475,Z475⟩,⟨Z1353,Z5725,Z1353,Z1353⟩,⟨(R Z2204 u110 110),(R (R Z7394 u16 16) u64 64),(R Z2204 u110 110),(R Z2204 u110 110)⟩,Z3353⟩,⟨⟨(R u45 Z622 45),Z4869,(R u45 Z622 45),(R u45 Z622 45)⟩,⟨(R u91 (R u87 Z1603 87) 91),(R (R Z6574 u30 30) u94 94),(R u91 (R u87 Z1603 87) 91),(R u91 (R u87 Z1603 87) 91)⟩,⟨(R u112 (R (R Z2484 u110 110) u111 111) 112),(R Z7647 u52 52),(R u112 (R (R Z2484 u110 110) u111 111) 112),(R u112 (R (R Z2484 u110 110) u111 111) 112)⟩,Z3618⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3635,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u109 Z659 109),Z4883,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨(R u91 (R u87 Z1609 87) 91),(R (R Z6594 u30 30) u94 94),(R u91 (R u87 Z1609 87) 91),(R u91 (R u87 Z1609 87) 91)⟩,⟨(R u49 Z2500 49),(R (R Z7653 u30 30) u94 94),(R u49 Z2500 49),(R u49 Z2500 49)⟩⟩,⟨⟨Z178,Z3866,Z178,Z178⟩,⟨(R u20 Z997 20),(R Z5066 u78 78),(R u20 Z997 20),(R u20 Z997 20)⟩,⟨(R u107 Z1827 107),(R (R Z6927 u16 16) u52 52),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u113 Z2720 113),(R (R Z7836 u52 52) u64 64),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z335,(R Z4166 u78 78),Z335,Z335⟩,⟨(R u87 Z1191 87),Z5278,(R u87 Z1191 87),(R u87 Z1191 87)⟩,⟨Z1988,(R (R Z7239 u30 30) u94 94),Z1988,Z1988⟩,(R u107 (R u91 Z3041 91) 107)⟩,⟨⟨Z483,Z4648,Z483,Z483⟩,⟨(R Z1359 u94 94),Z5742,(R Z1359 u94 94),(R Z1359 u94 94)⟩,⟨(R u43 Z2216 43),Z7411,(R u43 Z2216 43),(R u43 Z2216 43)⟩,Z3382⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3677,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z752,Z4927,Z752,Z752⟩,⟨(R (R (R Z1651 u16 16) u30 30) u64 64),(R (R Z6755 u30 30) u94 94),(R (R (R Z1651 u16 16) u30 30) u64 64),(R (R (R Z1651 u16 16) u30 30) u64 64)⟩,⟨(R u113 Z2520 113),(R (R Z7697 u30 30) u94 94),(R u113 Z2520 113),(R u113 Z2520 113)⟩⟩,⟨⟨(R u65 Z225 65),Z3990,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1076,(R Z5126 u78 78),Z1076,Z1076⟩,⟨Z1873,Z6976,Z1873,Z1873⟩,(R u56 Z2789 56)⟩,⟨⟨Z363,Z4224,Z363,Z363⟩,⟨(R u56 Z1217 56),Z5456,(R u56 Z1217 56),(R u56 Z1217 56)⟩,⟨(R Z2043 u111 111),(R Z7291 u64 64),(R Z2043 u111 111),(R Z2043 u111 111)⟩,(R u126 (R u109 Z3141 109) 126)⟩,⟨⟨(R u43 Z519 43),(R Z4751 u78 78),(R u43 Z519 43),(R u43 Z519 43)⟩,⟨(R u91 Z1408 91),Z5817,(R u91 Z1408 91),(R u91 Z1408 91)⟩,⟨(R u107 Z2240 107),(R (R Z7458 u30 30) u94 94),(R u107 Z2240 107),(R u107 Z2240 107)⟩,Z3434⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3718,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u112 Z823 112),Z4982,(R u112 Z823 112),(R u112 Z823 112)⟩,⟨(R u49 (R u1 Z1694 1) 49),(R (R Z6820 u30 30) u94 94),(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨(R u113 Z2557 113),Z7763,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z268,Z4046,Z268,Z268⟩,⟨(R Z1117 u30 30),(R Z5166 u78 78),(R Z1117 u30 30),(R Z1117 u30 30)⟩,⟨Z1890,(R Z7022 u52 52),Z1890,Z1890⟩,(R u56 Z2856 56)⟩,⟨⟨Z388,Z4516,Z388,Z388⟩,⟨(R u91 Z1284 91),Z5498,(R u91 Z1284 91),(R u91 Z1284 91)⟩,⟨(R Z2071 u48 48),(R (R Z7338 u16 16) u52 52),(R Z2071 u48 48),(R Z2071 u48 48)⟩,(R Z3232 u64 64)⟩,⟨⟨(R Z586 u16 16),Z4783,(R Z586 u16 16),(R Z586 u16 16)⟩,⟨(R u91 Z1440 91),Z6186,(R u91 Z1440 91),(R u91 Z1440 91)⟩,⟨(R u45 Z2300 45),Z7525,(R u45 Z2300 45),(R u45 Z2300 45)⟩,Z3488⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3827,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z930 u84 84),Z5021,(R Z930 u84 84),(R Z930 u84 84)⟩,⟨Z1774,(R Z6874 u52 52),Z1774,Z1774⟩,⟨(R (R (R Z2676 u84 84) u120 120) u124 124),(R (R (R Z7787 u30 30) u52 52) u94 94),(R (R (R Z2676 u84 84) u120 120) u124 124),(R (R (R Z2676 u84 84) u120 120) u124 124)⟩⟩,⟨⟨(R Z298 u78 78),Z4100,(R Z298 u78 78),(R Z298 u78 78)⟩,⟨(R Z1147 u94 94),Z5239,(R Z1147 u94 94),(R Z1147 u94 94)⟩,⟨Z1959,(R (R (R Z7140 u30 30) u52 52) u94 94),Z1959,Z1959⟩,(R u60 Z2950 60)⟩,⟨⟨Z405,Z4561,Z405,Z405⟩,⟨Z1323,Z5637,Z1323,Z1323⟩,⟨(R u109 (R u107 Z2140 107) 109),(R (R (R (R Z7369 u16 16) u30 30) u64 64) u94 94),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,Z3317⟩,⟨⟨Z608,Z4850,Z608,Z608⟩,⟨(R Z1515 u94 94),Z6378,(R Z1515 u94 94),(R Z1515 u94 94)⟩,⟨(R u45 Z2336 45),(R (R Z7588 u30 30) u94 94),(R u45 Z2336 45),(R u45 Z2336 45)⟩,Z3564⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3649,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z665 u78 78),(R Z4906 u78 78),(R Z665 u78 78),(R Z665 u78 78)⟩,⟨(R u87 Z1613 87),(R Z6650 u64 64),(R u87 Z1613 87),(R u87 Z1613 87)⟩,⟨(R u113 Z2508 113),(R (R Z7657 u30 30) u94 94),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨(R Z188 u84 84),Z3881,(R Z188 u84 84),(R Z188 u84 84)⟩,⟨(R u20 Z1006 20),(R Z5091 u78 78),(R u20 Z1006 20),(R u20 Z1006 20)⟩,⟨Z1837,Z6934,Z1837,Z1837⟩,Z2734⟩,⟨⟨(R u87 Z342 87),Z4193,(R u87 Z342 87),(R u87 Z342 87)⟩,⟨(R u87 Z1195 87),Z5286,(R u87 Z1195 87),(R u87 Z1195 87)⟩,⟨(R Z1994 u110 110),(R (R Z7258 u30 30) u94 94),(R Z1994 u110 110),(R Z1994 u110 110)⟩,(R (R u60 (R Z3073 u52 52) 60) u64 64)⟩,⟨⟨Z495,Z4692,Z495,Z495⟩,⟨(R u91 Z1390 91),Z5760,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u43 Z2223 43),(R (R Z7425 u30 30) u94 94),(R u43 Z2223 43),(R u43 Z2223 43)⟩,Z3390⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3683,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z772 u111 111),Z4931,(R Z772 u111 111),(R Z772 u111 111)⟩,⟨Z1659,(R (R (R Z6770 u16 16) u30 30) u94 94),Z1659,Z1659⟩,⟨(R u49 Z2529 49),(R (R (R Z7704 u30 30) u64 64) u94 94),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R u65 Z232 65),Z4006,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1093,(R Z5141 u78 78),Z1093,Z1093⟩,⟨Z1877,(R Z6981 u64 64),Z1877,Z1877⟩,(R u56 Z2795 56)⟩,⟨⟨Z372,Z4250,Z372,Z372⟩,⟨(R u56 Z1221 56),Z5464,(R u56 Z1221 56),(R u56 Z1221 56)⟩,⟨(R Z2048 u111 111),(R (R (R Z7298 u16 16) u30 30) u94 94),(R Z2048 u111 111),(R Z2048 u111 111)⟩,(R u109 Z3150 109)⟩,⟨⟨(R u107 Z542 107),(R Z4758 u78 78),(R u107 Z542 107),(R u107 Z542 107)⟩,⟨(R u91 Z1412 91),Z5982,(R u91 Z1412 91),(R u91 Z1412 91)⟩,⟨(R u60 (R u43 Z2245 43) 60),(R Z7474 u52 52),(R u60 (R u43 Z2245 43) 60),(R u60 (R u43 Z2245 43) 60)⟩,Z3451⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3735,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u49 (R u1 Z849 1) 49),Z4990,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1731,(R Z6834 u52 52),Z1731,Z1731⟩,⟨(R u49 Z2588 49),(R (R Z7774 u30 30) u94 94),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z273,(R Z4052 u78 78),Z273,Z273⟩,⟨Z1127,(R Z5182 u78 78),Z1127,Z1127⟩,⟨Z1913,(R (R (R Z7059 u16 16) u30 30) u94 94),Z1913,Z1913⟩,(R (R u56 (R Z2865 u52 52) 56) u64 64)⟩,⟨⟨Z392,Z4524,Z392,Z392⟩,⟨(R u91 Z1293 91),Z5601,(R u91 Z1293 91),(R u91 Z1293 91)⟩,⟨(R u112 Z2080 112),(R (R (R Z7353 u16 16) u30 30) u94 94),(R u112 Z2080 112),(R u112 Z2080 112)⟩,Z3237⟩,⟨⟨(R Z590 u16 16),Z4804,(R Z590 u16 16),(R Z590 u16 16)⟩,⟨Z1466,(R Z6238 u16 16),Z1466,Z1466⟩,⟨(R u45 Z2309 45),(R (R (R Z7534 u30 30) u52 52) u94 94),(R u45 Z2309 45),(R u45 Z2309 45)⟩,Z3505⟩⟩,⟨⟨⟨Z146,Z3831,Z146,Z146⟩,⟨Z934,Z5029,Z934,Z934⟩,⟨Z1778,Z6889,Z1778,Z1778⟩,⟨(R (R (R Z2680 u84 84) u120 120) u124 124),(R (R Z7791 u30 30) u94 94),(R (R (R Z2680 u84 84) u120 120) u124 124),(R (R (R Z2680 u84 84) u120 120) u124 124)⟩⟩,⟨⟨Z305,(R Z4124 u78 78),Z305,Z305⟩,⟨(R u87 Z1178 87),Z5258,(R u87 Z1178 87),(R u87 Z1178 87)⟩,⟨Z1966,(R Z7164 u52 52),Z1966,Z1966⟩,(R Z2971 u62 62)⟩,⟨⟨(R u65 Z440 65),Z4566,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1337,Z5710,Z1337,Z1337⟩,⟨Z2175,(R Z7385 u16 16),Z2175,Z2175⟩,Z3324⟩,⟨⟨Z612,Z4858,Z612,Z612⟩,⟨Z1572,Z6470,Z1572,Z1572⟩,⟨(R u45 (R u43 Z2395 43) 45),(R (R Z7601 u30 30) u94 94),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,Z3591⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3656,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R (R Z695 u16 16) u30 30),(R Z4912 u78 78),(R (R Z695 u16 16) u30 30),(R (R Z695 u16 16) u30 30)⟩,⟨(R u91 Z1617 91),Z6713,(R u91 Z1617 91),(R u91 Z1617 91)⟩,⟨(R u113 Z2512 113),(R Z7662 u52 52),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R Z192 u84 84),Z3885,(R Z192 u84 84),(R Z192 u84 84)⟩,⟨Z1051,(R Z5095 u78 78),Z1051,Z1051⟩,⟨Z1859,Z6942,Z1859,Z1859⟩,(R u126 Z2769 126)⟩,⟨⟨(R u87 Z346 87),Z4202,(R u87 Z346 87),(R u87 Z346 87)⟩,⟨(R u87 Z1199 87),Z5302,(R u87 Z1199 87),(R u87 Z1199 87)⟩,⟨Z2017,(R (R Z7262 u30 30) u94 94),Z2017,Z2017⟩,(R (R u60 (R Z3077 u52 52) 60) u64 64)⟩,⟨⟨Z505,Z4738,Z505,Z505⟩,⟨(R u91 Z1394 91),Z5768,(R u91 Z1394 91),(R u91 Z1394 91)⟩,⟨(R u107 Z2228 107),Z7441,(R u107 Z2228 107),(R u107 Z2228 107)⟩,Z3395⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3696,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z776 u111 111),Z4956,(R Z776 u111 111),(R Z776 u111 111)⟩,⟨Z1670,(R (R Z6778 u16 16) u64 64),Z1670,Z1670⟩,⟨(R u113 Z2549 113),(R (R Z7737 u30 30) u94 94),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z244,Z4011,Z244,Z244⟩,⟨Z1099,(R Z5149 u78 78),Z1099,Z1099⟩,⟨Z1882,(R (R Z7002 u30 30) u94 94),Z1882,Z1882⟩,Z2830⟩,⟨⟨(R Z379 u16 16),Z4428,(R Z379 u16 16),(R Z379 u16 16)⟩,⟨Z1241,Z5472,Z1241,Z1241⟩,⟨Z2053,(R Z7314 u16 16),Z2053,Z2053⟩,(R u126 Z3189 126)⟩,⟨⟨(R u107 Z551 107),Z4769,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R u60 Z1426 60),Z6054,(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R u60 (R u43 Z2252 43) 60),(R (R Z7482 u52 52) u64 64),(R u60 (R u43 Z2252 43) 60),(R u60 (R u43 Z2252 43) 60)⟩,Z3456⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3765,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u113 (R u65 Z875 65) 113),Z5005,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1755,(R (R Z6850 u30 30) u94 94),Z1755,Z1755⟩,⟨(R u113 Z2605 113),(R (R Z7778 u30 30) u94 94),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z285,Z4070,Z285,Z285⟩,⟨Z1134,Z5213,Z1134,Z1134⟩,⟨(R u109 Z1930 109),(R (R Z7073 u30 30) u94 94),(R u109 Z1930 109),(R u109 Z1930 109)⟩,(R u113 Z2921 113)⟩,⟨⟨Z396,Z4550,Z396,Z396⟩,⟨Z1309,Z5609,Z1309,Z1309⟩,⟨Z2088,(R (R Z7361 u16 16) u64 64),Z2088,Z2088⟩,(R Z3260 u111 111)⟩,⟨⟨Z594,Z4827,Z594,Z594⟩,⟨Z1492,(R (R Z6273 u16 16) u52 52),Z1492,Z1492⟩,⟨(R u109 Z2322 109),(R Z7552 u52 52),(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3517⟩⟩,⟨⟨⟨(R u20 Z158 20),Z3854,(R u20 Z158 20),(R u20 Z158 20)⟩,⟨(R u91 (R u87 Z980 87) 91),Z5041,(R u91 (R u87 Z980 87) 91),(R u91 (R u87 Z980 87) 91)⟩,⟨Z1782,Z6905,Z1782,Z1782⟩,⟨(R u49 Z2694 49),(R (R (R Z7795 u30 30) u64 64) u94 94),(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨(R Z326 u23 23),(R Z4146 u78 78),(R Z326 u23 23),(R Z326 u23 23)⟩,⟨(R u87 Z1182 87),Z5262,(R u87 Z1182 87),(R u87 Z1182 87)⟩,⟨Z1972,(R Z7185 u16 16),Z1972,Z1972⟩,(R u126 Z2989 126)⟩,⟨⟨Z466,Z4592,Z466,Z466⟩,⟨Z1347,Z5718,Z1347,Z1347⟩,⟨Z2201,(R (R Z7390 u16 16) u52 52),Z2201,Z2201⟩,Z3335⟩,⟨⟨Z616,Z4862,Z616,Z616⟩,⟨Z1588,(R (R Z6498 u30 30) u94 94),Z1588,Z1588⟩,⟨(R u112 Z2481 112),(R Z7618 u52 52),(R u112 Z2481 112),(R u112 Z2481 112)⟩,Z3615⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3671,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z746 u16 16),(R Z4920 u78 78),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R (R Z1647 u30 30) u64 64),Z6724,(R (R Z1647 u30 30) u64 64),(R (R Z1647 u30 30) u64 64)⟩,⟨(R u113 Z2516 113),(R Z7678 u52 52),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R u1 Z201 1),(R Z3979 u78 78),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R Z1068 u23 23),(R Z5117 u78 78),(R Z1068 u23 23),(R Z1068 u23 23)⟩,⟨Z1864,(R (R Z6962 u30 30) u94 94),Z1864,Z1864⟩,Z2779⟩,⟨⟨Z356,Z4216,Z356,Z356⟩,⟨(R u20 Z1213 20),Z5436,(R u20 Z1213 20),(R u20 Z1213 20)⟩,⟨Z2022,(R Z7278 u52 52),Z2022,Z2022⟩,(R u45 Z3121 45)⟩,⟨⟨(R Z510 u78 78),Z4743,(R Z510 u78 78),(R Z510 u78 78)⟩,⟨(R u91 Z1400 91),Z5790,(R u91 Z1400 91),(R u91 Z1400 91)⟩,⟨(R u107 Z2233 107),(R (R Z7454 u30 30) u94 94),(R u107 Z2233 107),(R u107 Z2233 107)⟩,Z3417⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3712,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u112 Z812 112),Z4960,(R u112 Z812 112),(R u112 Z812 112)⟩,⟨(R Z1674 u94 94),(R (R Z6797 u30 30) u94 94),(R Z1674 u94 94),(R Z1674 u94 94)⟩,⟨(R u113 Z2553 113),(R Z7754 u52 52),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z261,Z4020,Z261,Z261⟩,⟨Z1107,(R Z5158 u78 78),Z1107,Z1107⟩,⟨Z1886,(R (R Z7006 u30 30) u94 94),Z1886,Z1886⟩,(R Z2834 u120 120)⟩,⟨⟨Z384,Z4466,Z384,Z384⟩,⟨(R Z1278 u27 27),Z5480,(R Z1278 u27 27),(R Z1278 u27 27)⟩,⟨(R u56 Z2061 56),(R Z7325 u16 16),(R u56 Z2061 56),(R u56 Z2061 56)⟩,(R u126 (R (R Z3208 u94 94) u110 110) 126)⟩,⟨⟨(R u107 (R u91 Z558 91) 107),Z4775,(R u107 (R u91 Z558 91) 107),(R u107 (R u91 Z558 91) 107)⟩,⟨(R u20 Z1430 20),Z6086,(R u20 Z1430 20),(R u20 Z1430 20)⟩,⟨(R u112 (R u107 Z2273 107) 112),Z7506,(R u112 (R u107 Z2273 107) 112),(R u112 (R u107 Z2273 107) 112)⟩,Z3463⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3810,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u20 Z896 20),Z5013,(R u20 Z896 20),(R u20 Z896 20)⟩,⟨Z1770,(R (R Z6854 u30 30) u94 94),Z1770,Z1770⟩,⟨(R u113 Z2616 113),(R (R Z7783 u30 30) u94 94),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R Z294 u78 78),Z4084,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R Z1143 u94 94),Z5221,(R Z1143 u94 94),(R Z1143 u94 94)⟩,⟨Z1947,Z7089,Z1947,Z1947⟩,(R u113 Z2937 113)⟩,⟨⟨Z400,Z4555,Z400,Z400⟩,⟨Z1316,Z5624,Z1316,Z1316⟩,⟨(R u45 (R u43 Z2103 43) 45),(R (R (R (R Z7365 u16 16) u30 30) u52 52) u94 94),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,(R u126 (R u112 Z3293 112) 126)⟩,⟨⟨Z602,Z4831,Z602,Z602⟩,⟨Z1509,Z6318,Z1509,Z1509⟩,⟨(R u109 Z2326 109),(R (R Z7560 u52 52) u64 64),(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3528⟩⟩,⟨⟨⟨Z163,Z3861,Z163,Z163⟩,⟨(R u20 Z991 20),(R Z5062 u78 78),(R u20 Z991 20),(R u20 Z991 20)⟩,⟨Z1807,(R Z6920 u16 16),Z1807,Z1807⟩,⟨(R u113 Z2713 113),(R (R Z7826 u52 52) u64 64),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z331,(R Z4156 u78 78),Z331,Z331⟩,⟨(R u87 Z1186 87),Z5270,(R u87 Z1186 87),(R u87 Z1186 87)⟩,⟨Z1979,(R (R Z7218 u30 30) u94 94),Z1979,Z1979⟩,(R Z2996 u124 124)⟩,⟨⟨Z477,Z4628,Z477,Z477⟩,⟨(R Z1354 u94 94),Z5726,(R Z1354 u94 94),(R Z1354 u94 94)⟩,⟨(R Z2206 u110 110),(R (R Z7396 u16 16) u64 64),(R Z2206 u110 110),(R Z2206 u110 110)⟩,Z3372⟩,⟨⟨(R u45 Z627 45),Z4870,(R u45 Z627 45),(R u45 Z627 45)⟩,⟨(R u91 Z1604 91),(R (R Z6578 u30 30) u94 94),(R u91 Z1604 91),(R u91 Z1604 91)⟩,⟨(R u112 (R (R Z2485 u110 110) u111 111) 112),Z7648,(R u112 (R (R Z2485 u110 110) u111 111) 112),(R u112 (R (R Z2485 u110 110) u111 111) 112)⟩,Z3619⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3637,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u109 Z660 109),Z4888,(R u109 Z660 109),(R u109 Z660 109)⟩,⟨(R u91 Z1610 91),(R (R (R Z6598 u30 30) u64 64) u94 94),(R u91 Z1610 91),(R u91 Z1610 91)⟩,⟨(R u49 Z2505 49),(R (R Z7654 u30 30) u94 94),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z180,Z3868,Z180,Z180⟩,⟨(R u20 Z1000 20),(R Z5067 u78 78),(R u20 Z1000 20),(R u20 Z1000 20)⟩,⟨(R u107 Z1828 107),(R Z6929 u16 16),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u113 Z2725 113),(R Z7843 u52 52),(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨(R u87 Z336 87),(R Z4168 u78 78),(R u87 Z336 87),(R u87 Z336 87)⟩,⟨(R u87 Z1192 87),Z5279,(R u87 Z1192 87),(R u87 Z1192 87)⟩,⟨(R Z1990 u110 110),(R (R Z7248 u30 30) u94 94),(R Z1990 u110 110),(R Z1990 u110 110)⟩,(R u107 Z3042 107)⟩,⟨⟨Z484,Z4652,Z484,Z484⟩,⟨(R u91 Z1387 91),Z5753,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u43 Z2218 43),(R (R Z7414 u30 30) u94 94),(R u43 Z2218 43),(R u43 Z2218 43)⟩,Z3384⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3679,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z753,Z4928,Z753,Z753⟩,⟨Z1656,(R Z6764 u16 16),Z1656,Z1656⟩,⟨(R u113 Z2521 113),(R (R Z7699 u30 30) u94 94),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3992,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1077,(R Z5138 u78 78),Z1077,Z1077⟩,⟨Z1874,(R Z6977 u52 52),Z1874,Z1874⟩,(R u56 Z2790 56)⟩,⟨⟨Z365,Z4228,Z365,Z365⟩,⟨(R u20 Z1218 20),Z5457,(R u20 Z1218 20),(R u20 Z1218 20)⟩,⟨(R Z2044 u111 111),(R Z7292 u64 64),(R Z2044 u111 111),(R Z2044 u111 111)⟩,(R u109 Z3143 109)⟩,⟨⟨(R u43 Z521 43),(R Z4753 u78 78),(R u43 Z521 43),(R u43 Z521 43)⟩,⟨(R u91 Z1409 91),Z5822,(R u91 Z1409 91),(R u91 Z1409 91)⟩,⟨(R (R u107 Z2241 107) u111 111),(R (R Z7459 u30 30) u94 94),(R (R u107 Z2241 107) u111 111),(R (R u107 Z2241 107) u111 111)⟩,Z3436⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3719,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z824 u78 78),Z4983,(R Z824 u78 78),(R Z824 u78 78)⟩,⟨(R u113 (R u65 Z1714 65) 113),(R Z6824 u52 52),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u113 Z2558 113),(R (R Z7770 u30 30) u94 94),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z269,Z4047,Z269,Z269⟩,⟨Z1122,(R Z5171 u78 78),Z1122,Z1122⟩,⟨(R u45 Z1892 45),(R (R Z7030 u52 52) u64 64),(R u45 Z1892 45),(R u45 Z1892 45)⟩,(R (R u56 (R Z2861 u52 52) 56) u64 64)⟩,⟨⟨Z389,Z4518,Z389,Z389⟩,⟨Z1286,Z5598,Z1286,Z1286⟩,⟨Z2076,(R Z7339 u16 16),Z2076,Z2076⟩,(R Z3234 u64 64)⟩,⟨⟨(R Z587 u16 16),Z4800,(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R u91 Z1442 91),Z6194,(R u91 Z1442 91),(R u91 Z1442 91)⟩,⟨(R u45 Z2301 45),(R Z7526 u52 52),(R u45 Z2301 45),(R u45 Z2301 45)⟩,Z3491⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3828,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R Z931 u84 84),Z5022,(R Z931 u84 84),(R Z931 u84 84)⟩,⟨Z1775,(R Z6875 u52 52),Z1775,Z1775⟩,⟨(R (R Z2677 u84 84) u120 120),(R (R (R Z7788 u30 30) u52 52) u94 94),(R (R Z2677 u84 84) u120 120),(R (R Z2677 u84 84) u120 120)⟩⟩,⟨⟨(R Z299 u78 78),Z4118,(R Z299 u78 78),(R Z299 u78 78)⟩,⟨(R u87 Z1175 87),Z5240,(R u87 Z1175 87),(R u87 Z1175 87)⟩,⟨Z1962,(R (R Z7141 u30 30) u94 94),Z1962,Z1962⟩,(R u60 Z2960 60)⟩,⟨⟨(R u1 Z414 1),Z4562,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1327,Z5642,Z1327,Z1327⟩,⟨(R u109 (R u107 Z2141 107) 109),(R Z7374 u16 16),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,Z3319⟩,⟨⟨Z609,Z4851,Z609,Z609⟩,⟨(R Z1516 u94 94),(R (R Z6414 u30 30) u94 94),(R Z1516 u94 94),(R Z1516 u94 94)⟩,⟨(R u45 Z2338 45),(R (R Z7598 u30 30) u94 94),(R u45 Z2338 45),(R u45 Z2338 45)⟩,Z3566⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3652,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R Z692 u16 16) u30 30),(R Z4908 u78 78),(R (R Z692 u16 16) u30 30),(R (R Z692 u16 16) u30 30)⟩,⟨Z1614,Z6658,Z1614,Z1614⟩,⟨(R u113 Z2509 113),(R (R Z7658 u30 30) u94 94),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z189,Z3882,Z189,Z189⟩,⟨(R (R u20 Z1014 20) u52 52),(R Z5092 u78 78),(R (R u20 Z1014 20) u52 52),(R (R u20 Z1014 20) u52 52)⟩,⟨Z1841,(R (R Z6937 u30 30) u94 94),Z1841,Z1841⟩,(R u56 Z2750 56)⟩,⟨⟨(R u87 Z343 87),Z4194,(R u87 Z343 87),(R u87 Z343 87)⟩,⟨(R u87 Z1196 87),Z5291,(R u87 Z1196 87),(R u87 Z1196 87)⟩,⟨(R Z1995 u110 110),(R (R Z7259 u30 30) u94 94),(R Z1995 u110 110),(R Z1995 u110 110)⟩,(R (R u60 (R Z3074 u52 52) 60) u64 64)⟩,⟨⟨Z499,(R Z4733 u78 78),Z499,Z499⟩,⟨(R u91 Z1391 91),Z5761,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R u43 Z2224 43),(R Z7429 u52 52),(R u43 Z2224 43),(R u43 Z2224 43)⟩,Z3392⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3684,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z773 u111 111),Z4936,(R Z773 u111 111),(R Z773 u111 111)⟩,⟨Z1660,(R Z6773 u16 16),Z1660,Z1660⟩,⟨(R u49 Z2530 49),(R (R Z7733 u30 30) u94 94),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R u65 Z233 65),Z4008,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1095,(R Z5142 u78 78),Z1095,Z1095⟩,⟨Z1878,(R (R Z6983 u30 30) u94 94),Z1878,Z1878⟩,Z2827⟩,⟨⟨(R Z375 u16 16),Z4252,(R Z375 u16 16),(R Z375 u16 16)⟩,⟨(R u87 Z1229 87),Z5465,(R u87 Z1229 87),(R u87 Z1229 87)⟩,⟨Z2049,(R (R Z7302 u16 16) u52 52),Z2049,Z2049⟩,(R u109 Z3151 109)⟩,⟨⟨(R u107 Z545 107),(R Z4759 u78 78),(R u107 Z545 107),(R u107 Z545 107)⟩,⟨Z1413,Z5990,Z1413,Z1413⟩,⟨(R u43 Z2246 43),Z7476,(R u43 Z2246 43),(R u43 Z2246 43)⟩,Z3452⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3739,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u49 (R u1 Z850 1) 49),Z5002,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1742,(R (R Z6839 u30 30) u94 94),Z1742,Z1742⟩,⟨(R u113 Z2602 113),(R (R (R Z7775 u30 30) u64 64) u94 94),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z276,Z4054,Z276,Z276⟩,⟨Z1128,Z5209,Z1128,Z1128⟩,⟨(R u109 Z1918 109),(R Z7062 u16 16),(R u109 Z1918 109),(R u109 Z1918 109)⟩,(R (R u56 (R Z2866 u52 52) 56) u64 64)⟩,⟨⟨Z393,Z4528,Z393,Z393⟩,⟨(R u91 Z1296 91),Z5602,(R u91 Z1296 91),(R u91 Z1296 91)⟩,⟨Z2082,(R Z7356 u16 16),Z2082,Z2082⟩,Z3242⟩,⟨⟨(R Z591 u16 16),Z4806,(R Z591 u16 16),(R Z591 u16 16)⟩,⟨Z1477,(R Z6246 u16 16),Z1477,Z1477⟩,⟨(R u45 Z2310 45),(R (R Z7535 u30 30) u94 94),(R u45 Z2310 45),(R u45 Z2310 45)⟩,Z3506⟩⟩,⟨⟨⟨(R u20 Z151 20),Z3832,(R u20 Z151 20),(R u20 Z151 20)⟩,⟨Z936,Z5030,Z936,Z936⟩,⟨Z1779,(R (R Z6892 u30 30) u94 94),Z1779,Z1779⟩,⟨Z2681,(R (R Z7792 u30 30) u94 94),Z2681,Z2681⟩⟩,⟨⟨Z309,(R Z4138 u78 78),Z309,Z309⟩,⟨(R u87 Z1179 87),Z5259,(R u87 Z1179 87),(R u87 Z1179 87)⟩,⟨Z1967,(R (R Z7166 u52 52) u64 64),Z1967,Z1967⟩,(R u126 Z2978 126)⟩,⟨⟨(R u65 Z449 65),Z4568,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1341,Z5711,Z1341,Z1341⟩,⟨Z2176,(R (R Z7387 u16 16) u64 64),Z2176,Z2176⟩,Z3325⟩,⟨⟨Z613,Z4859,Z613,Z613⟩,⟨Z1575,Z6478,Z1575,Z1575⟩,⟨(R u112 Z2478 112),(R (R Z7602 u30 30) u94 94),(R u112 Z2478 112),(R u112 Z2478 112)⟩,Z3595⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3660,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z696 u30 30),(R Z4913 u78 78),(R Z696 u30 30),(R Z696 u30 30)⟩,⟨(R u87 Z1618 87),(R Z6715 u16 16),(R u87 Z1618 87),(R u87 Z1618 87)⟩,⟨(R u113 Z2513 113),(R Z7666 u64 64),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R Z193 u84 84),Z3886,(R Z193 u84 84),(R Z193 u84 84)⟩,⟨(R Z1063 u23 23),(R Z5096 u78 78),(R Z1063 u23 23),(R Z1063 u23 23)⟩,⟨(R Z1861 u52 52),(R (R Z6950 u30 30) u94 94),(R Z1861 u52 52),(R Z1861 u52 52)⟩,Z2770⟩,⟨⟨Z348,Z4204,Z348,Z348⟩,⟨(R u87 Z1200 87),Z5433,(R u87 Z1200 87),(R u87 Z1200 87)⟩,⟨Z2018,(R (R Z7263 u30 30) u94 94),Z2018,Z2018⟩,(R (R u60 (R Z3078 u52 52) 60) u64 64)⟩,⟨⟨(R Z506 u78 78),Z4740,(R Z506 u78 78),(R Z506 u78 78)⟩,⟨(R u91 Z1395 91),Z5773,(R u91 Z1395 91),(R u91 Z1395 91)⟩,⟨(R u107 Z2229 107),(R (R Z7444 u30 30) u94 94),(R u107 Z2229 107),(R u107 Z2229 107)⟩,Z3399⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3707,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z808,Z4957,Z808,Z808⟩,⟨Z1671,(R (R Z6784 u30 30) u94 94),Z1671,Z1671⟩,⟨(R u113 Z2550 113),(R (R Z7738 u30 30) u94 94),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z247,Z4012,Z247,Z247⟩,⟨Z1101,(R Z5150 u78 78),Z1101,Z1101⟩,⟨Z1883,(R (R Z7003 u30 30) u94 94),Z1883,Z1883⟩,(R u87 Z2831 87)⟩,⟨⟨Z380,Z4430,Z380,Z380⟩,⟨(R (R Z1253 u84 84) u120 120),Z5473,(R (R Z1253 u84 84) u120 120),(R (R Z1253 u84 84) u120 120)⟩,⟨(R u56 Z2055 56),(R (R Z7315 u16 16) u52 52),(R u56 Z2055 56),(R u56 Z2055 56)⟩,(R u126 Z3195 126)⟩,⟨⟨(R u107 (R u91 Z554 91) 107),Z4771,(R u107 (R u91 Z554 91) 107),(R u107 (R u91 Z554 91) 107)⟩,⟨(R u20 Z1427 20),(R (R Z6066 u30 30) u94 94),(R u20 Z1427 20),(R u20 Z1427 20)⟩,⟨(R u112 (R u107 Z2269 107) 112),(R Z7485 u64 64),(R u112 (R u107 Z2269 107) 112),(R u112 (R u107 Z2269 107) 112)⟩,Z3458⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3769,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u113 (R u65 Z876 65) 113),Z5006,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1756,(R (R (R Z6851 u30 30) u52 52) u94 94),Z1756,Z1756⟩,⟨(R u113 Z2612 113),(R (R Z7779 u30 30) u94 94),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z286,Z4078,Z286,Z286⟩,⟨Z1137,Z5214,Z1137,Z1137⟩,⟨(R u109 Z1931 109),Z7076,(R u109 Z1931 109),(R u109 Z1931 109)⟩,(R u113 Z2924 113)⟩,⟨⟨Z397,Z4552,Z397,Z397⟩,⟨Z1310,Z5610,Z1310,Z1310⟩,⟨(R u112 Z2090 112),(R (R (R Z7362 u16 16) u30 30) u94 94),(R u112 Z2090 112),(R u112 Z2090 112)⟩,(R Z3261 u111 111)⟩,⟨⟨Z596,Z4828,Z596,Z596⟩,⟨Z1504,(R (R Z6274 u16 16) u52 52),Z1504,Z1504⟩,⟨(R u109 Z2323 109),Z7554,(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3521⟩⟩,⟨⟨⟨Z159,Z3858,Z159,Z159⟩,⟨(R u87 Z981 87),Z5046,(R u87 Z981 87),(R u87 Z981 87)⟩,⟨Z1784,(R (R Z6908 u30 30) u94 94),Z1784,Z1784⟩,⟨(R u49 Z2700 49),Z7805,(R u49 Z2700 49),(R u49 Z2700 49)⟩⟩,⟨⟨Z328,(R Z4148 u78 78),Z328,Z328⟩,⟨(R u87 Z1183 87),Z5267,(R u87 Z1183 87),(R u87 Z1183 87)⟩,⟨Z1973,(R (R Z7187 u16 16) u64 64),Z1973,Z1973⟩,(R u126 Z2990 126)⟩,⟨⟨Z471,Z4618,Z471,Z471⟩,⟨Z1348,Z5719,Z1348,Z1348⟩,⟨(R Z2202 u110 110),(R (R (R Z7391 u16 16) u52 52) u64 64),(R Z2202 u110 110),(R Z2202 u110 110)⟩,Z3337⟩,⟨⟨Z617,Z4867,Z617,Z617⟩,⟨(R u91 Z1599 91),(R (R Z6534 u30 30) u94 94),(R u91 Z1599 91),(R u91 Z1599 91)⟩,⟨(R u112 (R (R Z2482 u110 110) u111 111) 112),(R (R Z7643 u30 30) u94 94),(R u112 (R (R Z2482 u110 110) u111 111) 112),(R u112 (R (R Z2482 u110 110) u111 111) 112)⟩,Z3616⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3672,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z747 u16 16),Z4922,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R (R (R Z1648 u16 16) u30 30) u64 64),(R Z6732 u16 16),(R (R (R Z1648 u16 16) u30 30) u64 64),(R (R (R Z1648 u16 16) u30 30) u64 64)⟩,⟨(R u113 Z2517 113),(R Z7679 u52 52),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R u1 Z206 1),(R Z3980 u78 78),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u87 Z1070 87),(R Z5118 u78 78),(R u87 Z1070 87),(R u87 Z1070 87)⟩,⟨Z1866,Z6967,Z1866,Z1866⟩,(R u126 Z2780 126)⟩,⟨⟨Z357,Z4218,Z357,Z357⟩,⟨(R u56 (R u20 Z1214 20) 56),Z5442,(R u56 (R u20 Z1214 20) 56),(R u56 (R u20 Z1214 20) 56)⟩,⟨Z2032,Z7280,Z2032,Z2032⟩,(R u126 (R u109 Z3134 109) 126)⟩,⟨⟨(R Z511 u78 78),Z4744,(R Z511 u78 78),(R Z511 u78 78)⟩,⟨(R u91 Z1401 91),Z5795,(R u91 Z1401 91),(R u91 Z1401 91)⟩,⟨(R u107 Z2234 107),(R (R Z7455 u30 30) u94 94),(R u107 Z2234 107),(R u107 Z2234 107)⟩,Z3420⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3713,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u112 Z813 112),Z4965,(R u112 Z813 112),(R u112 Z813 112)⟩,⟨(R Z1675 u94 94),(R Z6801 u52 52),(R Z1675 u94 94),(R Z1675 u94 94)⟩,⟨(R u113 Z2554 113),Z7755,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z262,Z4023,Z262,Z262⟩,⟨Z1108,(R Z5159 u78 78),Z1108,Z1108⟩,⟨Z1887,(R (R Z7007 u30 30) u94 94),Z1887,Z1887⟩,(R u56 Z2843 56)⟩,⟨⟨Z385,Z4468,Z385,Z385⟩,⟨Z1279,Z5482,Z1279,Z1279⟩,⟨Z2062,(R Z7333 u16 16),Z2062,Z2062⟩,(R u126 (R (R Z3209 u94 94) u110 110) 126)⟩,⟨⟨Z565,Z4776,Z565,Z565⟩,⟨(R u60 (R u20 Z1431 20) 60),Z6089,(R u60 (R u20 Z1431 20) 60),(R u60 (R u20 Z1431 20) 60)⟩,⟨(R u112 (R u107 Z2275 107) 112),(R Z7507 u52 52),(R u112 (R u107 Z2275 107) 112),(R u112 (R u107 Z2275 107) 112)⟩,Z3464⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3813,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z908,Z5014,Z908,Z908⟩,⟨Z1771,(R (R (R Z6855 u30 30) u64 64) u94 94),Z1771,Z1771⟩,⟨(R u113 Z2617 113),(R (R Z7784 u30 30) u94 94),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R Z295 u78 78),Z4088,(R Z295 u78 78),(R Z295 u78 78)⟩,⟨Z1144,Z5236,Z1144,Z1144⟩,⟨Z1950,(R (R Z7109 u30 30) u94 94),Z1950,Z1950⟩,Z2942⟩,⟨⟨Z402,Z4556,Z402,Z402⟩,⟨Z1317,Z5626,Z1317,Z1317⟩,⟨(R u45 (R u43 Z2114 43) 45),(R (R (R Z7366 u16 16) u30 30) u94 94),(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩,(R u126 Z3294 126)⟩,⟨⟨Z603,Z4832,Z603,Z603⟩,⟨Z1510,Z6334,Z1510,Z1510⟩,⟨(R u109 Z2327 109),(R (R Z7569 u30 30) u94 94),(R u109 Z2327 109),(R u109 Z2327 109)⟩,Z3557⟩⟩,⟨⟨⟨Z172,Z3862,Z172,Z172⟩,⟨(R u20 Z992 20),(R Z5063 u78 78),(R u20 Z992 20),(R u20 Z992 20)⟩,⟨(R u107 Z1815 107),(R (R (R Z6923 u16 16) u30 30) u94 94),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u113 Z2714 113),(R Z7833 u52 52),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u87 Z332 87),(R Z4158 u78 78),(R u87 Z332 87),(R u87 Z332 87)⟩,⟨(R u87 Z1187 87),Z5271,(R u87 Z1187 87),(R u87 Z1187 87)⟩,⟨Z1981,Z7228,Z1981,Z1981⟩,Z2999⟩,⟨⟨Z478,Z4645,Z478,Z478⟩,⟨(R Z1355 u94 94),Z5731,(R Z1355 u94 94),(R Z1355 u94 94)⟩,⟨(R u43 Z2212 43),(R (R Z7402 u30 30) u94 94),(R u43 Z2212 43),(R u43 Z2212 43)⟩,Z3373⟩,⟨⟨(R u45 Z628 45),Z4875,(R u45 Z628 45),(R u45 Z628 45)⟩,⟨(R u91 Z1605 91),(R (R (R Z6582 u30 30) u52 52) u94 94),(R u91 Z1605 91),(R u91 Z1605 91)⟩,⟨(R u112 (R Z2486 u111 111) 112),Z7649,(R u112 (R Z2486 u111 111) 112),(R u112 (R Z2486 u111 111) 112)⟩,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3639,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u109 Z663 109),Z4893,(R u109 Z663 109),(R u109 Z663 109)⟩,⟨(R u91 Z1611 91),Z6630,(R u91 Z1611 91),(R u91 Z1611 91)⟩,⟨(R u113 Z2506 113),(R (R (R Z7655 u30 30) u52 52) u94 94),(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z182,Z3875,Z182,Z182⟩,⟨(R u20 Z1001 20),(R Z5072 u78 78),(R u20 Z1001 20),(R u20 Z1001 20)⟩,⟨(R u107 Z1830 107),(R (R Z6931 u16 16) u64 64),(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨(R u113 Z2726 113),(R (R Z7847 u52 52) u64 64),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R u87 Z340 87),(R Z4186 u78 78),(R u87 Z340 87),(R u87 Z340 87)⟩,⟨(R u87 Z1193 87),Z5284,(R u87 Z1193 87),(R u87 Z1193 87)⟩,⟨(R Z1991 u110 110),Z7251,(R Z1991 u110 110),(R Z1991 u110 110)⟩,(R u107 (R u91 Z3044 91) 107)⟩,⟨⟨Z488,Z4672,Z488,Z488⟩,⟨(R u91 Z1388 91),Z5754,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u43 Z2221 43),Z7417,(R u43 Z2221 43),(R u43 Z2221 43)⟩,Z3385⟩⟩,⟨⟨⟨Z35,Z3680,Z35,Z35⟩,⟨Z755,Z4929,Z755,Z755⟩,⟨Z1657,(R Z6766 u16 16),Z1657,Z1657⟩,⟨(R u49 Z2527 49),(R (R Z7701 u30 30) u94 94),(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨(R u65 Z227 65),Z3998,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u87 Z1082 87),(R Z5139 u78 78),(R u87 Z1082 87),(R u87 Z1082 87)⟩,⟨Z1875,Z6978,Z1875,Z1875⟩,(R u56 Z2792 56)⟩,⟨⟨Z366,Z4230,Z366,Z366⟩,⟨(R u56 (R u20 Z1219 20) 56),Z5458,(R u56 (R u20 Z1219 20) 56),(R u56 (R u20 Z1219 20) 56)⟩,⟨(R Z2046 u111 111),(R Z7293 u16 16),(R Z2046 u111 111),(R Z2046 u111 111)⟩,(R u109 Z3145 109)⟩,⟨⟨(R u43 Z525 43),(R Z4755 u78 78),(R u43 Z525 43),(R u43 Z525 43)⟩,⟨(R u91 Z1410 91),Z5827,(R u91 Z1410 91),(R u91 Z1410 91)⟩,⟨Z2242,(R (R (R Z7460 u30 30) u64 64) u94 94),Z2242,Z2242⟩,Z3437⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3721,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u49 (R u1 Z840 1) 49),Z4984,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u113 (R u65 Z1720 65) 113),(R Z6828 u64 64),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨Z2574,(R (R (R Z7771 u30 30) u52 52) u94 94),Z2574,Z2574⟩⟩,⟨⟨Z270,Z4048,Z270,Z270⟩,⟨Z1124,(R Z5172 u78 78),Z1124,Z1124⟩,⟨(R u45 Z1904 45),(R Z7035 u64 64),(R u45 Z1904 45),(R u45 Z1904 45)⟩,(R (R u56 (R Z2862 u52 52) 56) u64 64)⟩,⟨⟨Z390,Z4520,Z390,Z390⟩,⟨Z1287,Z5599,Z1287,Z1287⟩,⟨(R u112 Z2077 112),(R Z7340 u16 16),(R u112 Z2077 112),(R u112 Z2077 112)⟩,(R Z3235 u64 64)⟩,⟨⟨(R Z588 u16 16),Z4802,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R u91 Z1445 91),(R (R Z6198 u30 30) u94 94),(R u91 Z1445 91),(R u91 Z1445 91)⟩,⟨(R u45 Z2306 45),(R (R Z7532 u30 30) u94 94),(R u45 Z2306 45),(R u45 Z2306 45)⟩,Z3496⟩⟩,⟨⟨⟨Z139,Z3829,Z139,Z139⟩,⟨(R Z932 u84 84),Z5023,(R Z932 u84 84),(R Z932 u84 84)⟩,⟨Z1776,(R (R Z6877 u52 52) u64 64),Z1776,Z1776⟩,⟨(R (R Z2678 u84 84) u124 124),(R (R (R Z7789 u30 30) u52 52) u94 94),(R (R Z2678 u84 84) u124 124),(R (R Z2678 u84 84) u124 124)⟩⟩,⟨⟨Z300,Z4120,Z300,Z300⟩,⟨(R u87 Z1176 87),Z5241,(R u87 Z1176 87),(R u87 Z1176 87)⟩,⟨Z1964,(R (R (R Z7144 u30 30) u64 64) u94 94),Z1964,Z1964⟩,(R u60 Z2961 60)⟩,⟨⟨(R u65 Z434 65),Z4563,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R Z1330 u30 30),Z5708,(R Z1330 u30 30),(R Z1330 u30 30)⟩,⟨Z2155,(R (R Z7378 u16 16) u52 52),Z2155,Z2155⟩,Z3321⟩,⟨⟨Z610,Z4852,Z610,Z610⟩,⟨(R Z1517 u94 94),Z6454,(R Z1517 u94 94),(R Z1517 u94 94)⟩,⟨(R u45 (R u43 Z2393 43) 45),(R (R Z7599 u30 30) u94 94),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,Z3569⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3653,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z693 u16 16),(R Z4910 u78 78),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u91 (R u87 Z1615 87) 91),(R Z6677 u52 52),(R u91 (R u87 Z1615 87) 91),(R u91 (R u87 Z1615 87) 91)⟩,⟨(R u113 Z2510 113),(R (R (R Z7659 u30 30) u64 64) u94 94),(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨(R Z190 u84 84),Z3883,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R (R u20 Z1015 20) u52 52),(R Z5093 u78 78),(R (R u20 Z1015 20) u52 52),(R (R u20 Z1015 20) u52 52)⟩,⟨Z1850,Z6939,Z1850,Z1850⟩,(R Z2759 u62 62)⟩,⟨⟨Z344,Z4195,Z344,Z344⟩,⟨(R u87 Z1197 87),Z5292,(R u87 Z1197 87),(R u87 Z1197 87)⟩,⟨Z1996,(R (R (R Z7260 u30 30) u52 52) u94 94),Z1996,Z1996⟩,(R (R u60 Z3075 60) u64 64)⟩,⟨⟨Z500,Z4734,Z500,Z500⟩,⟨(R u91 Z1392 91),Z5762,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R u43 Z2225 43),Z7430,(R u43 Z2225 43),(R u43 Z2225 43)⟩,Z3393⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3686,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z774 u111 111),Z4953,(R Z774 u111 111),(R Z774 u111 111)⟩,⟨Z1668,(R (R Z6774 u16 16) u52 52),Z1668,Z1668⟩,⟨(R u49 Z2531 49),(R (R Z7735 u30 30) u94 94),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R u65 Z237 65),Z4009,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1096,(R Z5147 u78 78),Z1096,Z1096⟩,⟨Z1879,(R (R Z6992 u30 30) u94 94),Z1879,Z1879⟩,(R u87 Z2828 87)⟩,⟨⟨(R Z377 u16 16),Z4330,(R Z377 u16 16),(R Z377 u16 16)⟩,⟨(R u87 Z1230 87),Z5466,(R u87 Z1230 87),(R u87 Z1230 87)⟩,⟨Z2050,(R Z7308 u16 16),Z2050,Z2050⟩,(R u126 Z3185 126)⟩,⟨⟨(R u107 Z547 107),(R Z4762 u78 78),(R u107 Z547 107),(R u107 Z547 107)⟩,⟨(R u20 Z1424 20),(R (R Z5994 u30 30) u94 94),(R u20 Z1424 20),(R u20 Z1424 20)⟩,⟨(R u60 (R u43 Z2250 43) 60),(R Z7478 u64 64),(R u60 (R u43 Z2250 43) 60),(R u60 (R u43 Z2250 43) 60)⟩,Z3454⟩⟩,⟨⟨⟨Z87,Z3756,Z87,Z87⟩,⟨(R u113 (R u65 Z866 65) 113),Z5003,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1753,(R Z6843 u52 52),Z1753,Z1753⟩,⟨(R u113 Z2603 113),(R (R Z7776 u30 30) u94 94),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z277,Z4062,Z277,Z277⟩,⟨Z1131,Z5211,Z1131,Z1131⟩,⟨(R u109 Z1924 109),(R (R Z7063 u16 16) u52 52),(R u109 Z1924 109),(R u109 Z1924 109)⟩,(R u49 Z2902 49)⟩,⟨⟨Z394,Z4530,Z394,Z394⟩,⟨Z1305,Z5607,Z1305,Z1305⟩,⟨(R u112 Z2084 112),(R (R Z7357 u16 16) u52 52),(R u112 Z2084 112),(R u112 Z2084 112)⟩,Z3255⟩,⟨⟨Z592,Z4807,Z592,Z592⟩,⟨(R Z1489 u30 30),(R Z6254 u16 16),(R Z1489 u30 30),(R Z1489 u30 30)⟩,⟨(R u45 Z2311 45),(R (R Z7536 u30 30) u94 94),(R u45 Z2311 45),(R u45 Z2311 45)⟩,Z3512⟩⟩,⟨⟨⟨Z152,Z3833,Z152,Z152⟩,⟨(R (R Z962 u23 23) u27 27),Z5035,(R (R Z962 u23 23) u27 27),(R (R Z962 u23 23) u27 27)⟩,⟨Z1780,Z6895,Z1780,Z1780⟩,⟨(R u49 Z2682 49),(R (R (R Z7793 u30 30) u64 64) u94 94),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R Z321 u23 23),(R Z4140 u78 78),(R Z321 u23 23),(R Z321 u23 23)⟩,⟨(R u87 Z1180 87),Z5260,(R u87 Z1180 87),(R u87 Z1180 87)⟩,⟨Z1969,(R (R (R Z7179 u16 16) u30 30) u94 94),Z1969,Z1969⟩,(R u126 Z2979 126)⟩,⟨⟨Z455,Z4586,Z455,Z455⟩,⟨Z1342,Z5716,Z1342,Z1342⟩,⟨Z2177,(R (R Z7388 u16 16) u52 52),Z2177,Z2177⟩,Z3327⟩,⟨⟨Z614,Z4860,Z614,Z614⟩,⟨Z1576,Z6482,Z1576,Z1576⟩,⟨(R u112 Z2479 112),(R (R Z7603 u30 30) u94 94),(R u112 Z2479 112),(R u112 Z2479 112)⟩,Z3613⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3665,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R (R Z697 u16 16) u30 30),(R Z4914 u78 78),(R (R Z697 u16 16) u30 30),(R (R Z697 u16 16) u30 30)⟩,⟨Z1625,Z6719,Z1625,Z1625⟩,⟨(R u113 Z2514 113),(R Z7668 u52 52),(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨(R u1 Z195 1),Z3976,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R Z1064 u23 23),(R Z5101 u78 78),(R Z1064 u23 23),(R Z1064 u23 23)⟩,⟨(R Z1862 u52 52),Z6953,(R Z1862 u52 52),(R Z1862 u52 52)⟩,(R u126 Z2777 126)⟩,⟨⟨Z353,Z4212,Z353,Z353⟩,⟨Z1201,Z5434,Z1201,Z1201⟩,⟨Z2020,(R (R (R Z7264 u30 30) u64 64) u94 94),Z2020,Z2020⟩,Z3105⟩,⟨⟨(R Z507 u78 78),Z4741,(R Z507 u78 78),(R Z507 u78 78)⟩,⟨(R u91 Z1398 91),Z5778,(R u91 Z1398 91),(R u91 Z1398 91)⟩,⟨(R u107 Z2230 107),(R Z7448 u52 52),(R u107 Z2230 107),(R u107 Z2230 107)⟩,Z3412⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3708,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u112 Z810 112),Z4958,(R u112 Z810 112),(R u112 Z810 112)⟩,⟨(R Z1672 u94 94),Z6786,(R Z1672 u94 94),(R Z1672 u94 94)⟩,⟨(R u113 Z2551 113),(R (R Z7739 u30 30) u94 94),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z249,Z4016,Z249,Z249⟩,⟨Z1102,(R Z5151 u78 78),Z1102,Z1102⟩,⟨Z1884,(R (R (R Z7004 u30 30) u52 52) u94 94),Z1884,Z1884⟩,(R u87 Z2832 87)⟩,⟨⟨Z381,Z4432,Z381,Z381⟩,⟨Z1254,Z5474,Z1254,Z1254⟩,⟨Z2056,(R Z7317 u16 16),Z2056,Z2056⟩,(R u126 (R Z3205 u110 110) 126)⟩,⟨⟨(R u107 Z556 107),Z4773,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R u60 (R u20 Z1428 20) 60),Z6074,(R u60 (R u20 Z1428 20) 60),(R u60 (R u20 Z1428 20) 60)⟩,⟨(R u107 Z2270 107),(R (R Z7492 u30 30) u94 94),(R u107 Z2270 107),(R u107 Z2270 107)⟩,Z3460⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3773,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z883,Z5011,Z883,Z883⟩,⟨Z1768,(R (R Z6852 u30 30) u94 94),Z1768,Z1768⟩,⟨(R u113 Z2613 113),(R (R (R Z7781 u30 30) u64 64) u94 94),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z289,Z4080,Z289,Z289⟩,⟨Z1140,Z5215,Z1140,Z1140⟩,⟨Z1939,(R Z7081 u64 64),Z1939,Z1939⟩,(R u113 Z2928 113)⟩,⟨⟨Z398,Z4553,Z398,Z398⟩,⟨Z1311,Z5611,Z1311,Z1311⟩,⟨(R u112 Z2093 112),(R (R (R Z7363 u16 16) u30 30) u94 94),(R u112 Z2093 112),(R u112 Z2093 112)⟩,(R Z3262 u111 111)⟩,⟨⟨Z597,Z4829,Z597,Z597⟩,⟨Z1506,Z6310,Z1506,Z1506⟩,⟨(R u109 Z2324 109),(R Z7556 u64 64),(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3522⟩⟩,⟨⟨⟨(R u20 Z160 20),Z3859,(R u20 Z160 20),(R u20 Z160 20)⟩,⟨(R u91 Z982 91),(R Z5058 u78 78),(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R u43 Z1789 43),Z6911,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u113 Z2708 113),(R Z7816 u64 64),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u87 Z329 87),(R Z4150 u78 78),(R u87 Z329 87),(R u87 Z329 87)⟩,⟨(R u87 Z1184 87),Z5268,(R u87 Z1184 87),(R u87 Z1184 87)⟩,⟨Z1975,(R (R Z7193 u30 30) u94 94),Z1975,Z1975⟩,(R u126 Z2991 126)⟩,⟨⟨Z472,Z4620,Z472,Z472⟩,⟨Z1349,Z5724,Z1349,Z1349⟩,⟨(R Z2203 u110 110),(R Z7392 u16 16),(R Z2203 u110 110),(R Z2203 u110 110)⟩,Z3339⟩,⟨⟨Z618,Z4868,Z618,Z618⟩,⟨(R u87 Z1600 87),(R (R Z6570 u30 30) u94 94),(R u87 Z1600 87),(R u87 Z1600 87)⟩,⟨(R u112 (R (R Z2483 u110 110) u111 111) 112),Z7646,(R u112 (R (R Z2483 u110 110) u111 111) 112),(R u112 (R (R Z2483 u110 110) u111 111) 112)⟩,Z3617⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3674,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z748 u16 16),Z4924,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R (R (R Z1649 u16 16) u30 30) u64 64),Z6736,(R (R (R Z1649 u16 16) u30 30) u64 64),(R (R (R Z1649 u16 16) u30 30) u64 64)⟩,⟨(R u113 Z2518 113),(R (R Z7681 u52 52) u64 64),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R u1 Z207 1),Z3982,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R u87 Z1071 87),(R Z5119 u78 78),(R u87 Z1071 87),(R u87 Z1071 87)⟩,⟨Z1867,(R (R Z6973 u30 30) u94 94),Z1867,Z1867⟩,(R Z2783 u120 120)⟩,⟨⟨Z359,Z4220,Z359,Z359⟩,⟨Z1215,Z5454,Z1215,Z1215⟩,⟨Z2034,(R Z7282 u64 64),Z2034,Z2034⟩,(R u126 (R u109 Z3137 109) 126)⟩,⟨⟨Z512,Z4745,Z512,Z512⟩,⟨(R u91 Z1404 91),Z5801,(R u91 Z1404 91),(R u91 Z1404 91)⟩,⟨(R u107 Z2238 107),(R (R (R Z7456 u30 30) u52 52) u94 94),(R u107 Z2238 107),(R u107 Z2238 107)⟩,Z3432⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3715,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u112 Z821 112),Z4980,(R u112 Z821 112),(R u112 Z821 112)⟩,⟨Z1676,(R (R Z6809 u30 30) u94 94),Z1676,Z1676⟩,⟨(R u113 Z2555 113),(R Z7760 u52 52),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z263,Z4026,Z263,Z263⟩,⟨Z1111,(R Z5164 u78 78),Z1111,Z1111⟩,⟨Z1888,(R (R (R Z7008 u30 30) u64 64) u94 94),Z1888,Z1888⟩,(R u56 Z2844 56)⟩,⟨⟨Z386,Z4513,Z386,Z386⟩,⟨(R u91 Z1281 91),Z5487,(R u91 Z1281 91),(R u91 Z1281 91)⟩,⟨(R u56 Z2065 56),(R (R (R Z7334 u16 16) u30 30) u94 94),(R u56 Z2065 56),(R u56 Z2065 56)⟩,(R u126 (R (R Z3210 u94 94) u110 110) 126)⟩,⟨⟨Z573,Z4777,Z573,Z573⟩,⟨(R u60 Z1432 60),(R Z6098 u64 64),(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨(R u107 Z2277 107),(R Z7517 u52 52),(R u107 Z2277 107),(R u107 Z2277 107)⟩,Z3465⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3823,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z926,Z5015,Z926,Z926⟩,⟨Z1772,(R Z6862 u64 64),Z1772,Z1772⟩,⟨Z2626,(R (R Z7785 u30 30) u94 94),Z2626,Z2626⟩⟩,⟨⟨Z296,Z4092,Z296,Z296⟩,⟨(R Z1145 u94 94),Z5237,(R Z1145 u94 94),(R Z1145 u94 94)⟩,⟨Z1955,Z7112,Z1955,Z1955⟩,Z2946⟩,⟨⟨Z403,Z4558,Z403,Z403⟩,⟨Z1321,Z5631,Z1321,Z1321⟩,⟨(R u109 (R u107 Z2129 107) 109),(R (R (R Z7367 u16 16) u30 30) u94 94),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,(R u112 Z3300 112)⟩,⟨⟨Z605,Z4837,Z605,Z605⟩,⟨(R Z1513 u94 94),Z6338,(R Z1513 u94 94),(R Z1513 u94 94)⟩,⟨(R (R (R u109 Z2328 109) u110 110) u111 111),Z7574,(R (R (R u109 Z2328 109) u110 110) u111 111),(R (R (R u109 Z2328 109) u110 110) u111 111)⟩,Z3559⟩⟩,⟨⟨⟨Z174,Z3863,Z174,Z174⟩,⟨(R u20 Z994 20),(R Z5064 u78 78),(R u20 Z994 20),(R u20 Z994 20)⟩,⟨(R u107 Z1818 107),(R Z6925 u16 16),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u113 Z2718 113),(R Z7834 u52 52),(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨Z333,(R Z4160 u78 78),Z333,Z333⟩,⟨(R u87 Z1188 87),Z5276,(R u87 Z1188 87),(R u87 Z1188 87)⟩,⟨Z1982,(R (R Z7229 u30 30) u94 94),Z1982,Z1982⟩,(R u60 (R u43 Z3005 43) 60)⟩,⟨⟨Z480,Z4646,Z480,Z480⟩,⟨(R Z1356 u94 94),Z5732,(R Z1356 u94 94),(R Z1356 u94 94)⟩,⟨(R u43 Z2213 43),Z7405,(R u43 Z2213 43),(R u43 Z2213 43)⟩,Z3375⟩,⟨⟨(R u45 Z634 45),Z4876,(R u45 Z634 45),(R u45 Z634 45)⟩,⟨(R u87 Z1606 87),(R (R Z6586 u30 30) u94 94),(R u87 Z1606 87),(R u87 Z1606 87)⟩,⟨(R u49 Z2492 49),(R Z7651 u64 64),(R u49 Z2492 49),(R u49 Z2492 49)⟩,Z3632⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35788 ok35788)
