import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1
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
private def s34358 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 819744752043212816) (lf 107762877497392) (lf 57349)) (node (lf 105563922088080) (lf 900803493189877784) (lf 105563922088080) (lf 105563922088080)) (node (lf 139650796011678) (lf 1144027566593130540) (lf 139650796011678) (lf 139650796011678)) (node (lf 7449960491) (lf 116011630624816) (lf 7449960491) (lf 7449960491))) (node (node (lf 84122371432583) (lf 810737553727979550) (lf 8560136018197622521894) (lf 84122371432583)) (node (lf 128104447385737) (lf 7822338305145354944536) (lf 128104447385737) (lf 128104447385737)) (node (lf 1495237412451287052) (lf 136353669611578) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 16712130743) (lf 6124958618387998687240) (lf 16712130743) (lf 16712130743))) (node (node (lf 711647915559436422) (lf 139650057658420) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 4228210727) (lf 927851479636181020) (lf 4228210727) (lf 4228210727)) (node (lf 1827015) (lf 1004407179904008204) (lf 1827015) (lf 1827015)) (node (lf 3424537) (lf 1062937482385784844) (lf 3424537) (lf 3424537))) (node (node (lf 10671546503) (lf 1116976280135467024) (lf 10671546503) (lf 10671546503)) (node (lf 1098977826827436180) (lf 1144008874626744360) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 1597603) (lf 950350791846445092) (lf 1597603) (lf 1597603)) (node (lf 3457357) (lf 8707709957593427836942) (lf 3457357) (lf 3457357)))) (node (node (node (lf 1597579) (lf 756694357796782104) (lf 7010510435711887654948) (lf 1597579)) (node (lf 88255274414894044026257412) (lf 6715371531134182948888) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 97926681079912863791333380) (lf 139650863104052) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15906676941) (lf 1098994319501459506) (lf 15906676941) (lf 15906676941))) (node (node (lf 1006739467) (lf 136352529367070) (lf 7010609518202224869418) (lf 1006739467)) (node (lf 128654337392778) (lf 918821190502694940) (lf 128654337392778) (lf 128654337392778)) (node (lf 131405532717199) (lf 1117009269511323724) (lf 131405532717199) (lf 131405532717199)) (node (lf 17114816755) (lf 1044923083607834632) (lf 17114816755) (lf 17114816755))) (node (node (lf 88520417992845) (lf 12886237242) (lf 88520417992845) (lf 88520417992845)) (node (lf 32439284441139) (lf 7527028273677414498334) (lf 32439284441139) (lf 32439284441139)) (node (lf 14564368537) (lf 116008006647822) (lf 14564368537) (lf 14564368537)) (node (lf 3227941) (lf 7231889365801174908940) (lf 3227941) (lf 3227941))) (node (node (lf 88520954929289) (lf 864777999537651728) (lf 88520954929289) (lf 88520954929289)) (node (lf 1107986125593821334) (lf 954855485616898088) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 15638241445) (lf 1071972720797663268) (lf 15638241445) (lf 15638241445)) (node (lf 3490139) (lf 6936723450620822208532) (lf 3490139) (lf 3490139)))) (node (node (node (lf 10000343173) (lf 136350381834264) (lf 6936777502612443775012) (lf 10000343173)) (node (lf 100616656707719) (lf 1116987275788779544) (lf 100616656707719) (lf 100616656707719)) (node (lf 4899528711) (lf 136351656132662) (lf 4899528711) (lf 4899528711)) (node (lf 1958121) (lf 1044951124644003900) (lf 1958121) (lf 1958121))) (node (node (lf 15944059559941) (lf 954870334661230632) (lf 855787287454646320) (lf 15944059559941)) (node (lf 59927477755949) (lf 94561892663324) (lf 59927477755949) (lf 59927477755949)) (node (lf 1728659) (lf 1004396184519131144) (lf 1728659) (lf 1728659)) (node (lf 1148553160883421374) (lf 7010528434717234380808) (lf 1148553160883421374) (lf 1148553160883421374))) (node (node (lf 46730922074131) (lf 112163273834572) (lf 46730922074131) (lf 46730922074131)) (node (lf 33538930286643) (lf 1144013272002232350) (lf 33538930286643) (lf 33538930286643)) (node (lf 2056403) (lf 116009215361044) (lf 2056403) (lf 2056403)) (node (lf 3277107) (lf 7010609501709550452748) (lf 3277107) (lf 3277107))) (node (node (lf 10671579283) (lf 864790094165737488) (lf 10671579283) (lf 10671579283)) (node (lf 94905178124558541550665770) (lf 1117005968560472104) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 15638257863) (lf 1044951123167608870) (lf 15638257863) (lf 15638257863)) (node (lf 3228009) (lf 8707709960891962720276) (lf 3228009) (lf 3228009)))) (node (node (node (lf 11208302727) (lf 12885188636) (lf 6936741474914936373286) (lf 11208302727)) (node (lf 31338833174537) (lf 105563317288984) (lf 31338833174537) (lf 31338833174537)) (node (lf 13490495625) (lf 1144030865799151670) (lf 13490495625) (lf 13490495625)) (node (lf 136905641205973) (lf 1071979320014913604) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 918813498284261508) (lf 136350985117740) (lf 1044938474622779448) (lf 918813498284261508)) (node (lf 130304812884109) (lf 105565330522140) (lf 130304812884109) (lf 130304812884109)) (node (lf 729171) (lf 1071979315988381704) (lf 729171) (lf 729171)) (node (lf 3326217) (lf 8781496930589865377800) (lf 3326217) (lf 3326217))) (node (node (lf 117110136316053) (lf 954875284275494988) (lf 117110136316053) (lf 117110136316053)) (node (lf 64325524299813) (lf 1117002669354450974) (lf 64325524299813) (lf 64325524299813)) (node (lf 942187) (lf 1071972719723921428) (lf 942187) (lf 942187)) (node (lf 3309885) (lf 747675606690611214) (lf 3309885) (lf 3309885))) (node (node (lf 88521357582479) (lf 139650862809104) (lf 88521357582479) (lf 88521357582479)) (node (lf 12886450356) (lf 954857684640153644) (lf 12886450356) (lf 12886450356)) (node (lf 136904835915945) (lf 950367284923760682) (lf 136904835915945) (lf 136904835915945)) (node (lf 3449251) (lf 801732003874881574) (lf 3449251) (lf 3449251))))) (node (node (node (node (lf 77978150488493595035746308) (lf 107215269789712) (lf 134151156957232) (lf 77978150488493595035746308)) (node (lf 319523) (lf 136349642620952) (lf 319523) (lf 319523)) (node (lf 106115624304800) (lf 819754092120686644) (lf 106115624304800) (lf 106115624304800)) (node (lf 16846282987) (lf 129757338239024) (lf 16846282987) (lf 16846282987))) (node (node (lf 92918464454789) (lf 89620801339422) (lf 801734195516145706) (lf 92918464454789)) (node (lf 1044928033423917192) (lf 1117005967486730264) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 13758931085) (lf 136352865189960) (lf 13758931085) (lf 13758931085)) (node (lf 17114783927) (lf 639585917635510280) (lf 17114783927) (lf 17114783927))) (node (node (lf 927828394321764486) (lf 105565331415094) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 7449600043) (lf 136353132675100) (lf 7449600043) (lf 7449600043)) (node (lf 1630359) (lf 1099000914021089292) (lf 1630359) (lf 1630359)) (node (lf 3391773) (lf 6936714439023520940044) (lf 3391773) (lf 3391773))) (node (node (lf 1253401) (lf 774698303697944592) (lf 1253401) (lf 1253401)) (node (lf 31339772796967) (lf 7600869298665473605672) (lf 31339772796967) (lf 31339772796967)) (node (lf 7852597349) (lf 122606552743972) (lf 7852597349) (lf 7852597349)) (node (lf 3539279) (lf 738678309751390228) (lf 3539279) (lf 3539279)))) (node (node (node (lf 1089541) (lf 878296495538143256) (lf 6936741473815424745508) (lf 1089541)) (node (lf 99517145063557) (lf 7527028270378879615000) (lf 99517145063557) (lf 99517145063557)) (node (lf 125908377215173) (lf 1144024268595068980) (lf 125908377215173) (lf 125908377215173)) (node (lf 1067481769849749676) (lf 116011630624824) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 9597722763) (lf 810740302842593320) (lf 8781496949281563050026) (lf 9597722763)) (node (lf 26941055131661) (lf 774711497837576220) (lf 26941055131661) (lf 26941055131661)) (node (lf 1695945) (lf 139654621462612) (lf 1695945) (lf 1695945)) (node (lf 958573) (lf 738665108900970504) (lf 958573) (lf 958573))) (node (node (lf 10805715087) (lf 112163272884282) (lf 10805715087) (lf 10805715087)) (node (lf 92487031319406406334308386) (lf 1144006674932367390) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 1117012018828214424) (lf 950363984509779982) (lf 1117012018828214424) (lf 1117012018828214424)) (node (lf 3162407) (lf 9002776796880513089548) (lf 3162407) (lf 3162407))) (node (node (lf 720660063086346376) (lf 6641584550441164013584) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 31339772813337) (lf 918839888374759464) (lf 31339772813337) (lf 31339772813337)) (node (lf 16443547845) (lf 1004396186532397094) (lf 16443547845) (lf 16443547845)) (node (lf 3408225) (lf 7010528441314304147476) (lf 3408225) (lf 3408225)))) (node (node (node (lf 11074117765) (lf 107212987154460) (lf 846766893926121508) (lf 11074117765)) (node (lf 1035927981128999074) (lf 864790094702608408) (lf 1035927981128999074) (lf 1035927981128999074)) (node (lf 1646665) (lf 136352328237110) (lf 1646665) (lf 1646665)) (node (lf 7852679219) (lf 1071972722408276028) (lf 7852679219) (lf 7852679219))) (node (node (lf 42334217805837) (lf 878300894926897196) (lf 1071960072789655600) (lf 42334217805837)) (node (lf 59926403915789) (lf 927836086473162780) (lf 59926403915789) (lf 59926403915789)) (node (lf 12544182333624451366932) (lf 116007603994632) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 3252619) (lf 855758700152225800) (lf 3252619) (lf 3252619))) (node (node (lf 46730922074117) (lf 116561320345684) (lf 46730922074117) (lf 46730922074117)) (node (lf 33538661834789) (lf 1144014371513876510) (lf 33538661834789) (lf 33538661834789)) (node (lf 9224371956932425629850) (lf 1004396185324437524) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3408183) (lf 8781496932788888633356) (lf 3408183) (lf 3408183))) (node (node (lf 33537050976269) (lf 864791193677381648) (lf 33537050976269) (lf 33537050976269)) (node (lf 94905178124557991190806554) (lf 139654621102120) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 15503777959) (lf 1071972720931880998) (lf 15503777959) (lf 15503777959)) (node (lf 3178861) (lf 8707718968091217477652) (lf 3178861) (lf 3178861)))) (node (node (node (lf 13356032135) (lf 109964249595932) (lf 855775192826642470) (lf 13356032135)) (node (lf 26940786647049) (lf 954846689523875864) (lf 26940786647049) (lf 26940786647049)) (node (lf 8560262138234951729288) (lf 116561118134330) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 1117027414004498644) (lf 1071984268823871592) (lf 1117027414004498644) (lf 1117027414004498644))) (node (node (lf 918828891648401540) (lf 819754099167117364) (lf 8560145037491505184828) (lf 918828891648401540)) (node (lf 1062952877763674252) (lf 12885377052) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 679959) (lf 1004384090159480844) (lf 679959) (lf 679959)) (node (lf 3326221) (lf 6124958620587021942796) (lf 3326221) (lf 3326221))) (node (node (lf 954862087049461892) (lf 139651802751054) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 103915996995733) (lf 1144026466141962270) (lf 103915996995733) (lf 103915996995733)) (node (lf 1892581) (lf 122606687879206) (lf 1892581) (lf 1892581)) (node (lf 3227973) (lf 765690005200125966) (lf 3227973) (lf 3227973))) (node (node (lf 105014031999119) (lf 1144026465202438160) (lf 105014031999119) (lf 105014031999119)) (node (lf 4228341815) (lf 918839888643194924) (lf 4228341815) (lf 4228341815)) (node (lf 136904835899593) (lf 1062972119015325738) (lf 136904835899593) (lf 136904835899593)) (node (lf 3391869) (lf 93469226172458) (lf 3391869) (lf 3391869))))) (node (node (node (node (lf 1335429) (lf 954870333050617872) (lf 130852622024760) (lf 1335429)) (node (lf 1368227) (lf 6641539518842936737816) (lf 1368227) (lf 1368227)) (node (lf 565315) (lf 105565196337204) (lf 565315) (lf 565315)) (node (lf 15772246187) (lf 116010422566962) (lf 15772246187) (lf 15772246187))) (node (node (lf 110512261243017) (lf 900809546275553310) (lf 882798990016774186) (lf 110512261243017)) (node (lf 3959791659) (lf 139654620971032) (lf 3959791659) (lf 3959791659)) (node (lf 130305886822541) (lf 139651668508748) (lf 130305886822541) (lf 130305886822541)) (node (lf 1121531563521933528) (lf 666607515399782408) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 26939175854093) (lf 918841538581725238) (lf 26939175854093) (lf 26939175854093)) (node (lf 7449600015) (lf 136353669611548) (lf 7449600015) (lf 7449600015)) (node (lf 729173) (lf 950349690858405902) (lf 729173) (lf 729173)) (node (lf 3522845) (lf 747674507178983436) (lf 3522845) (lf 3522845))) (node (node (lf 48932092846101) (lf 105562780172304) (lf 48932092846101) (lf 48932092846101)) (node (lf 93694038668630720082395158) (lf 819747495050919976) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 7315693637) (lf 950362886474530852) (lf 7315693637) (lf 7315693637)) (node (lf 3473749) (lf 846764700808478740) (lf 3473749) (lf 3473749)))) (node (node (node (lf 4630585349) (lf 89620398686232) (lf 90163711967268) (lf 4630585349)) (node (lf 6641602578041397330052) (lf 6641602569237720039448) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 125908377182341) (lf 7822347327737772490804) (lf 125908377182341) (lf 125908377182341)) (node (lf 17114718439) (lf 129757338239032) (lf 17114718439) (lf 17114718439))) (node (node (lf 10403045515) (lf 878301994170105896) (lf 855781789896425520) (lf 10403045515)) (node (lf 59926403964965) (lf 105564390883356) (lf 59926403964965) (lf 59926403964965)) (node (lf 1679505) (lf 1004380791356112904) (lf 1679505) (lf 1679505)) (node (lf 1711434936395595836) (lf 6272640657369000624136) (lf 1711434936395595836) (lf 1711434936395595836))) (node (node (lf 10805715081) (lf 116561319460922) (lf 10805715081) (lf 10805715081)) (node (lf 133602945179827) (lf 7822194193255813709854) (lf 133602945179827) (lf 133602945179827)) (node (lf 1827037) (lf 1044951121556996110) (lf 1827037) (lf 1827037)) (node (lf 3260715) (lf 855760899175481356) (lf 3260715) (lf 3260715))) (node (node (lf 972865490711117960) (lf 7822176171160722800656) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 1405154423445291048) (lf 139650863005736) (lf 1405154423445291048) (lf 1405154423445291048)) (node (lf 1892455) (lf 116009617260582) (lf 1892455) (lf 1892455)) (node (lf 3514795) (lf 855765297221992468) (lf 3514795) (lf 3514795)))) (node (node (node (lf 13221798021) (lf 107213926793244) (lf 7010609514903689986084) (lf 13221798021)) (node (lf 1384489) (lf 7822230218754297856024) (lf 1384489) (lf 1384489)) (node (lf 12101532535098123534404) (lf 1144024268729286710) (lf 12101532535098123534404) (lf 12101532535098123534404)) (node (lf 16846315699) (lf 1062972120357503038) (lf 16846315699) (lf 16846315699))) (node (node (lf 81000834017453136196747268) (lf 107213926907948) (lf 1098976173398360114) (lf 81000834017453136196747268)) (node (lf 95119232770189) (lf 819754091852234780) (lf 95119232770189) (lf 95119232770189)) (node (lf 134705007206597) (lf 950363984107126792) (lf 134705007206597) (lf 134705007206597)) (node (lf 3318163) (lf 1098953083654111240) (lf 3318163) (lf 3318163))) (node (node (lf 83418980840614172431630340) (lf 17047224483) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 64324987412517) (lf 954849988058759198) (lf 64324987412517) (lf 64324987412517)) (node (lf 2089183) (lf 116008409301012) (lf 2089183) (lf 2089183)) (node (lf 3277113) (lf 765699907113009166) (lf 3277113) (lf 3277113))) (node (node (lf 1279055281468375052) (lf 105562780418064) (lf 1279055281468375052) (lf 1279055281468375052)) (node (lf 33539064438813) (lf 1116991675177533484) (lf 33539064438813) (lf 33539064438813)) (node (lf 1621353597059760168) (lf 116009885630506) (lf 1621353597059760168) (lf 1621353597059760168)) (node (lf 3342701) (lf 90170691289124) (lf 3342701) (lf 3342701)))) (node (node (node (lf 40133852274697) (lf 116561319460892) (lf 801731996895559718) (lf 40133852274697)) (node (lf 57727112224777) (lf 918839887301017624) (lf 57727112224777) (lf 57727112224777)) (node (lf 99740291179273090748661770) (lf 136352864206906) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 1103514964915290292) (lf 1099008065611399276) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 43432789811215) (lf 105565197197364) (lf 8560172059089269456956) (lf 43432789811215)) (node (lf 3288686607) (lf 16643473436) (lf 3288686607) (lf 3288686607)) (node (lf 1777875) (lf 950352989259120652) (lf 1777875) (lf 1777875)) (node (lf 3178773) (lf 6272559594774731063308) (lf 3178773) (lf 3178773))) (node (node (lf 3691192343) (lf 139652205404244) (lf 3691192343) (lf 3691192343)) (node (lf 134702322573461) (lf 1144030864188538910) (lf 134702322573461) (lf 134702322573461)) (node (lf 1876131) (lf 14161281080) (lf 1876131) (lf 1876131)) (node (lf 3375433) (lf 6936777490517815869454) (lf 3375433) (lf 3375433))) (node (node (lf 8191210140627843072142) (lf 139654620905488) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 106115691372703) (lf 139650863038508) (lf 106115691372703) (lf 106115691372703)) (node (lf 16712016041) (lf 1099000916034355242) (lf 16712016041) (lf 16712016041)) (node (lf 878285499884830736) (lf 882798996190953514) (lf 878285499884830736) (lf 878285499884830736))))) (node (node (node (node (lf 1335431) (lf 89620398440472) (lf 1098981673909780540) (lf 1335431)) (node (lf 88253503491431971867082756) (lf 1116979579207270424) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 1613893) (lf 139650056798260) (lf 1613893) (lf 1613893)) (node (lf 13429720636300764741676) (lf 950367285460631602) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 7379454317793297612932) (lf 927848736225869854) (lf 7010564482205951082538) (lf 7379454317793297612932)) (node (lf 94569476931722) (lf 819741997224149020) (lf 94569476931722) (lf 94569476931722)) (node (lf 1504262753983479822) (lf 17047683264) (lf 1504262753983479822) (lf 1504262753983479822)) (node (lf 136905708339416) (lf 801728703729385480) (lf 136905708339416) (lf 136905708339416))) (node (node (lf 1225005488064806924) (lf 954870335600754742) (lf 1225005488064806924) (lf 1225005488064806924)) (node (lf 3288702993) (lf 6641584558137745408030) (lf 3288702993) (lf 3288702993)) (node (lf 729113) (lf 950352989393338382) (lf 729113) (lf 729113)) (node (lf 3490079) (lf 6567806579146423091212) (lf 3490079) (lf 3490079))) (node (node (lf 84628054252196339615170568) (lf 139647640633360) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 135802505322663) (lf 1116992774420742184) (lf 135802505322663) (lf 135802505322663)) (node (lf 6778560549) (lf 1044951123033391140) (lf 6778560549) (lf 6778560549)) (node (lf 3490135) (lf 7010501419716539875348) (lf 3490135) (lf 3490135)))) (node (node (node (lf 2483200005) (lf 900827138058944536) (lf 1062939679261065252) (lf 2483200005)) (node (lf 8412526040113556504708) (lf 7379472332187444281368) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 8412670170696942895236) (lf 1144030865664933940) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 140203773452495) (lf 134155384815672) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 13624500363) (lf 107215269986344) (lf 104457765847088) (lf 13624500363)) (node (lf 33538393350181) (lf 136350716461084) (lf 33538393350181) (lf 33538393350181)) (node (lf 696403) (lf 1004392885984198664) (lf 696403) (lf 696403)) (node (lf 140204310388927) (lf 7010510420318724866056) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 10403094675) (lf 17047248954) (lf 10403094675) (lf 10403094675)) (node (lf 8929043885775664726162) (lf 810734798238023710) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 1827019) (lf 1071972719321268238) (lf 1827019) (lf 1827019)) (node (lf 3244337) (lf 1071933684510490636) (lf 3244337) (lf 3244337))) (node (node (lf 1946378251) (lf 864785696119160848) (lf 1946378251) (lf 1946378251)) (node (lf 34638710399019) (lf 1144024267789762600) (lf 34638710399019) (lf 34638710399019)) (node (lf 7986798631) (lf 1004406082137194534) (lf 7986798631) (lf 7986798631)) (node (lf 3228003) (lf 9002812830075578630164) (lf 3228003) (lf 3228003)))) (node (node (node (lf 2617368583) (lf 100066497314844) (lf 8781496945983028166692) (lf 2617368583)) (node (lf 57727112241189) (lf 864791194214252568) (lf 57727112241189) (lf 57727112241189)) (node (lf 13490512009) (lf 7822347328837284118582) (lf 13490512009) (lf 13490512009)) (node (lf 13724904574675183108148) (lf 1044957722250641476) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 95117487743109) (lf 900827139401121836) (lf 7231979458684443410482) (lf 95117487743109)) (node (lf 130303739125901) (lf 954862082686615580) (lf 130303739125901) (lf 130303739125901)) (node (lf 8117540287063797563540) (lf 1044957718224109576) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 3522823) (lf 7010609499510527197192) (lf 3522823) (lf 3522823))) (node (node (lf 117108257235091) (lf 954873085252239432) (lf 117108257235091) (lf 117108257235091)) (node (lf 64325524332597) (lf 954868684722700318) (lf 64325524332597) (lf 64325524332597)) (node (lf 876645) (lf 950367283447365652) (lf 876645) (lf 876645)) (node (lf 3391803) (lf 846764700405825550) (lf 3391803) (lf 3391803))) (node (node (lf 1288063580369010702) (lf 900825488254631952) (lf 1288063580369010702) (lf 1288063580369010702)) (node (lf 4094074909) (lf 7822239236948668891180) (lf 4094074909) (lf 4094074909)) (node (lf 1621353596925313064) (lf 950362886877184042) (lf 1621353596925313064) (lf 1621353596925313064)) (node (lf 3277173) (lf 1044925284241702948) (lf 3277173) (lf 3277173)))) (node (node (node (lf 79791760605864921497911300) (lf 756694358199435294) (lf 855775192826708006) (lf 79791760605864921497911300)) (node (lf 57728185999369) (lf 139650862874648) (lf 57728185999369) (lf 57728185999369)) (node (lf 1679437) (lf 139651667558458) (lf 1679437) (lf 1679437)) (node (lf 7986798647) (lf 6272523563778688778248) (lf 7986798647) (lf 7986798647))) (node (node (lf 5301723143) (lf 927848737702264884) (lf 8781695117560772362300) (lf 5301723143)) (node (lf 7449485351) (lf 113262583201820) (lf 7449485351) (lf 7449485351)) (node (lf 1777815) (lf 122604942196748) (lf 1777815) (lf 1777815)) (node (lf 3293461) (lf 765699906978791436) (lf 3293461) (lf 3293461))) (node (node (lf 10268893319) (lf 6346364587667236257808) (lf 10268893319) (lf 10268893319)) (node (lf 134702322458773) (lf 774711498777133096) (lf 134702322458773) (lf 134702322458773)) (node (lf 1990891) (lf 127558315409512) (lf 1990891) (lf 1990891)) (node (lf 3539273) (lf 1071934784022183950) (lf 3539273) (lf 3539273))) (node (node (lf 106113677910161) (lf 810731499300290584) (lf 106113677910161) (lf 106113677910161)) (node (lf 105565935550622) (lf 7822338316140471222316) (lf 105565935550622) (lf 105565935550622)) (node (lf 1925227) (lf 14965735472) (lf 1925227) (lf 1925227)) (node (lf 756683904920084496) (lf 1098971778305130538) (lf 756683904920084496) (lf 756683904920084496)))))) (node (node (node (node (node (lf 90119) (lf 878301992559493136) (lf 127554087092272) (lf 90119)) (node (lf 864779649745617040) (lf 918817891967795224) (lf 864779649745617040) (lf 864779649745617040)) (node (lf 106115691421857) (lf 1117009267363840044) (lf 106115691421857) (lf 106115691421857)) (node (lf 16040960235) (lf 122608700391472) (lf 16040960235) (lf 16040960235))) (node (node (lf 92918464454791) (lf 878300893987373086) (lf 8707709970787567370278) (lf 92918464454791)) (node (lf 92919873962120) (lf 1117004867975086104) (lf 92919873962120) (lf 92919873962120)) (node (lf 1495254455082893324) (lf 139652204494906) (lf 1495254455082893324) (lf 1495254455082893324)) (node (lf 17114783987) (lf 6272532570977943535624) (lf 17114783987) (lf 17114783987))) (node (node (lf 7600770206283894702214) (lf 139651064430644) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 2886000655) (lf 136352864206876) (lf 2886000655) (lf 2886000655)) (node (lf 2023647) (lf 1004410478438940684) (lf 2023647) (lf 2023647)) (node (lf 3490073) (lf 1098966279404814348) (lf 3490073) (lf 3490073))) (node (node (lf 12282224791) (lf 1143997877899690000) (lf 12282224791) (lf 12282224791)) (node (lf 1098981675319459988) (lf 6715425583125804515368) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 8929278100447367282850) (lf 1004393987374891044) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3359055) (lf 8781496933888400261134) (lf 3359055) (lf 3359055)))) (node (node (node (lf 1335443) (lf 756688304778575896) (lf 8560036937906308562980) (lf 1335443)) (node (lf 99517413531813) (lf 756688304174596120) (lf 99517413531813) (lf 99517413531813)) (node (lf 97926681115941660810297348) (lf 7600959377255090946100) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 15906676909) (lf 116011093688376) (lf 15906676909) (lf 15906676909))) (node (node (lf 1812045835) (lf 139651064250398) (lf 7231970447087142141994) (lf 1812045835)) (node (lf 1417261) (lf 954849988058529820) (lf 1417261) (lf 1417261)) (node (lf 8781650092016033906830) (lf 1144030867275546700) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 17114816747) (lf 1062937482117349384) (lf 17114816747) (lf 17114816747))) (node (node (lf 9731956877) (lf 13087801402) (lf 9731956877) (lf 9731956877)) (node (lf 32439284424723) (lf 7600815249972386922526) (lf 32439284424723) (lf 32439284424723)) (node (lf 16711885001) (lf 122605076414478) (lf 16711885001) (lf 16711885001)) (node (lf 3260709) (lf 8560054939110678544396) (lf 3260709) (lf 3260709))) (node (node (lf 88520954912905) (lf 7822131135164449013776) (lf 88520954912905) (lf 88520954912905)) (node (lf 1107989974220062870) (lf 136350716608552) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 16443613413) (lf 1071979317867429924) (lf 16443613413) (lf 16443613413)) (node (lf 3539291) (lf 765693303735009300) (lf 3539291) (lf 3539291)))) (node (node (node (lf 11074084997) (lf 136352529317912) (lf 7010564478907416199204) (lf 11074084997)) (node (lf 127005875314855) (lf 1144008873553002520) (lf 127005875314855) (lf 127005875314855)) (node (lf 15503794375) (lf 139650191015990) (lf 15503794375) (lf 15503794375)) (node (lf 1941737) (lf 1044957721713770556) (lf 1941737) (lf 1941737))) (node (node (lf 24740957921293) (lf 139649252352040) (lf 882808885621522480) (lf 24740957921293)) (node (lf 59926672416781) (lf 105564659351580) (lf 59926672416781) (lf 59926672416781)) (node (lf 1744981) (lf 116007603929096) (lf 1744981) (lf 1744981)) (node (lf 9408965512754617893054) (lf 8781415865796572561416) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 46731190509587) (lf 113262583898190) (lf 46731190509587) (lf 46731190509587)) (node (lf 31339638579237) (lf 819741997492781086) (lf 31339638579237) (lf 31339638579237)) (node (lf 1728667) (lf 950349691261059092) (lf 1728667) (lf 1728667)) (node (lf 3309875) (lf 7231970430594467725324) (lf 3309875) (lf 3309875))) (node (node (lf 10671579275) (lf 7822230214356251344912) (lf 10671579275) (lf 10671579275)) (node (lf 94905178124558541550665754) (lf 1144027566324695080) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 15638257831) (lf 1044957720237375526) (lf 15638257831) (lf 15638257831)) (node (lf 3260777) (lf 9002857866071852417044) (lf 3260777) (lf 3260777)))) (node (node (node (lf 13355786375) (lf 12886237212) (lf 801731996492890150) (lf 13355786375)) (node (lf 57728185999399) (lf 900803493190123544) (lf 57728185999399) (lf 57728185999399)) (node (lf 128106595131529) (lf 139654621216822) (lf 128106595131529) (lf 128106595131529)) (node (lf 136905641205941) (lf 1098994320709419076) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 7527046280383705464964) (lf 136352529481772) (lf 1062952873400696888) (lf 7527046280383705464964)) (node (lf 846771849111306380) (lf 954863182198259740) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 729159) (lf 1098994316682887176) (lf 729159) (lf 729159)) (node (lf 3195149) (lf 9002857859474782650376) (lf 3195149) (lf 3195149))) (node (node (lf 810731505810817156) (lf 136353133649996) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 64324987297813) (lf 1144024267118673950) (lf 64324987297813) (lf 64324987297813)) (node (lf 876611) (lf 1098994317488193556) (lf 876611) (lf 876611)) (node (lf 3350935) (lf 6936723447322287325198) (lf 3350935) (lf 3350935))) (node (node (lf 105014166282391) (lf 7822320286348798918672) (lf 105014166282391) (lf 105014166282391)) (node (lf 12886450348) (lf 136350985044012) (lf 12886450348) (lf 12886450348)) (node (lf 128108608430249) (lf 1004410480452206634) (lf 128108608430249) (lf 128108608430249)) (node (lf 3187075) (lf 91270202982438) (lf 3187075) (lf 3187075))))) (node (node (node (node (lf 1106053) (lf 900827137522073616) (lf 97867272749106) (lf 1106053)) (node (lf 352291) (lf 139648177504280) (lf 352291) (lf 352291)) (node (lf 12953567392) (lf 7822239241346715402292) (lf 12953567392) (lf 12953567392)) (node (lf 16040943819) (lf 130856044576816) (lf 16040943819) (lf 16040943819))) (node (node (lf 92919001391241) (lf 107212987383838) (lf 93462246850602) (lf 92919001391241)) (node (lf 127554691580040) (lf 1144027565250953240) (lf 127554691580040) (lf 127554691580040)) (node (lf 14832738445) (lf 139651400073288) (lf 14832738445) (lf 14832738445)) (node (lf 16577781943) (lf 6936615357632695353352) (lf 16577781943) (lf 16577781943))) (node (node (lf 927828394254614662) (lf 107215270101046) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 7449436175) (lf 139651667558428) (lf 7449436175) (lf 7449436175)) (node (lf 2023575) (lf 950340894765252622) (lf 2023575) (lf 2023575)) (node (lf 3440925) (lf 7010501415318493364236) (lf 3440925) (lf 3440925))) (node (node (lf 31337759301653) (lf 810727101253779472) (lf 31337759301653) (lf 31337759301653)) (node (lf 65424767508531) (lf 7822230227550390878248) (lf 65424767508531) (lf 65424767508531)) (node (lf 7047258181) (lf 950357388916310052) (lf 7047258181) (lf 7047258181)) (node (lf 3375445) (lf 765699907515662356) (lf 3375445) (lf 3375445)))) (node (node (node (lf 872488965) (lf 810737553325326360) (lf 7010528450110397169700) (lf 872488965)) (node (lf 125906229469349) (lf 7822176175558769311768) (lf 125906229469349) (lf 125906229469349)) (node (lf 125908377247941) (lf 7822338320538517733428) (lf 125908377247941) (lf 125908377247941)) (node (lf 1957999) (lf 127557509644344) (lf 1957999) (lf 1957999))) (node (node (lf 10403029131) (lf 810740296400142376) (lf 9002857878166480322602) (lf 10403029131)) (node (lf 59926672416811) (lf 810740295393411100) (lf 59926672416811) (lf 59926672416811)) (node (lf 1695889) (lf 14966587475) (lf 1695889) (lf 1695889)) (node (lf 958525) (lf 738665109437841416) (lf 958525) (lf 958525))) (node (node (lf 88520417976457) (lf 113260637044794) (lf 88520417976457) (lf 88520417976457)) (node (lf 92487031301390908245950482) (lf 6641602572536254922782) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 614427) (lf 1004407180038225934) (lf 614427) (lf 614427)) (node (lf 3227943) (lf 801717702841729036) (lf 3227943) (lf 3227943))) (node (node (lf 972865490711134356) (lf 756683906128085008) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 31339772715033) (lf 927847087629516840) (lf 31339772715033) (lf 31339772715033)) (node (lf 16443547813) (lf 116009617195046) (lf 16443547813) (lf 16443547813)) (node (lf 3440993) (lf 801722100888240148) (lf 3440993) (lf 3440993)))) (node (node (node (lf 13221601413) (lf 92369915805724) (lf 855774093315080228) (lf 13221601413)) (node (lf 1035920284480454790) (lf 7379508360984463310872) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 40136939708425) (lf 139650863120438) (lf 40136939708425) (lf 40136939708425)) (node (lf 16846332147) (lf 1099000917242314812) (lf 16846332147) (lf 16846332147))) (node (node (lf 80999653353768227677749252) (lf 819749701120606252) (lf 1098981670956531760) (lf 80999653353768227677749252)) (node (lf 59927477723149) (lf 954857684640038940) (lf 59927477723149) (lf 59927477723149)) (node (lf 12544308436063486623764) (lf 122604673761288) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 3260675) (lf 882780298319101960) (lf 3260675) (lf 3260675))) (node (node (lf 46732801155093) (lf 16644571299) (lf 46732801155093) (lf 46732801155093)) (node (lf 33538661834773) (lf 105563719942174) (lf 33538661834773) (lf 33538661834773)) (node (lf 14832804045) (lf 116008409235476) (lf 14832804045) (lf 14832804045)) (node (lf 3178809) (lf 9002857861673805905932) (lf 3178809) (lf 3178809))) (node (node (lf 1279038238836817932) (lf 7822239221555506102288) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 1548349) (lf 864790096044785708) (lf 1548349) (lf 1548349)) (node (lf 9076870068535266164902) (lf 1071979318001647654) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3195245) (lf 9002866873271107174420) (lf 3195245) (lf 3195245)))) (node (node (node (lf 1122313) (lf 112163272884252) (lf 1044926379994775590) (lf 1122313)) (node (lf 57727649128485) (lf 136349642866712) (lf 57727649128485) (lf 57727649128485)) (node (lf 5302231115) (lf 16644571194) (lf 5302231115) (lf 5302231115)) (node (lf 1117027414004498612) (lf 1099005867393450088) (lf 1117027414004498612) (lf 1117027414004498612))) (node (node (lf 1171471) (lf 878301994975412276) (lf 8707718990081450033212) (lf 1171471)) (node (lf 1062952877763625100) (lf 109955995090972) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 581655) (lf 122606285062156) (lf 581655) (lf 581655)) (node (lf 3375377) (lf 639588116121894924) (lf 3375377) (lf 3375377))) (node (node (lf 954862087250813060) (lf 136353670258772) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 134702859460787) (lf 1117005967889383454) (lf 134702859460787) (lf 134702859460787)) (node (lf 1925349) (lf 116009886548010) (lf 1925349) (lf 1925349)) (node (lf 3260741) (lf 6936741461720796839950) (lf 3260741) (lf 3260741))) (node (node (lf 8191075032088930599054) (lf 1117005966949859344) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 34638576148511) (lf 927847087897952300) (lf 34638576148511) (lf 34638576148511)) (node (lf 136904835899561) (lf 1071972721200316458) (lf 136904835899561) (lf 136904835899561)) (node (lf 3416479) (lf 801734202898137130) (lf 3416479) (lf 3416479))))) (node (node (node (node (lf 1597573) (lf 136350381768720) (lf 1044938478381236284) (lf 1597573)) (node (lf 1400995) (lf 6715326495137909162008) (lf 1400995) (lf 1400995)) (node (lf 1614019) (lf 927840484519788596) (lf 1614019) (lf 1614019)) (node (lf 9224444023324234301610) (lf 1004406082942500914) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 6198790635083801870468) (lf 900827138461597726) (lf 1062942977795948586) (lf 6198790635083801870468)) (node (lf 7181131819) (lf 756691601501437980) (lf 7181131819) (lf 7181131819)) (node (lf 8707854107422429315212) (lf 136353267843150) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 136905708437736) (lf 6936642379230459625480) (lf 136905708437736) (lf 136905708437736))) (node (node (lf 26939175854089) (lf 927841589735833654) (lf 26939175854089) (lf 26939175854089)) (node (lf 11142112670088564097038) (lf 139652204494876) (lf 11142112670088564097038) (lf 11142112670088564097038)) (node (lf 5973385289) (lf 1004392886386851854) (lf 5973385289) (lf 5973385289)) (node (lf 3359007) (lf 6936723446222775697420) (lf 3359007) (lf 3359007))) (node (node (lf 10330428896601853558792) (lf 927820693310242832) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 93696104730989123407855654) (lf 864791195287994408) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 7315693605) (lf 1004406082002976804) (lf 7315693605) (lf 7315693605)) (node (lf 3490133) (lf 855771900063236116) (lf 3490133) (lf 3490133)))) (node (node (node (lf 1409392645) (lf 107212584730648) (lf 846766893926055972) (lf 1409392645)) (node (lf 8412526040113757855906) (lf 6715389545532692463640) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 8412670172896167502018) (lf 1117005969365778484) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 16040911055) (lf 130856044576824) (lf 16040911055) (lf 16040911055))) (node (node (lf 11476787339) (lf 92369915953192) (lf 1062947375842476080) (lf 11476787339)) (node (lf 33538124898317) (lf 900812289282998300) (lf 33538124898317) (lf 33538124898317)) (node (lf 1646737) (lf 950340894362599432) (lf 1646737) (lf 1646737)) (node (lf 140204578889967) (lf 747672308155727880) (lf 140204578889967) (lf 140204578889967))) (node (node (lf 720655664502898824) (lf 16644333626) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 133602810945683) (lf 1116987276191432734) (lf 133602810945683) (lf 133602810945683)) (node (lf 1810643) (lf 1044957718626762766) (lf 1810643) (lf 1810643)) (node (lf 3457325) (lf 882782497342357516) (lf 3457325) (lf 3457325))) (node (node (lf 1269787) (lf 1116985076228620304) (lf 1269787) (lf 1269787)) (node (lf 11511025036863824265240) (lf 7527172394363048755240) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 7449944167) (lf 122606687027238) (lf 7449944167) (lf 7449944167)) (node (lf 3539297) (lf 801722101290909716) (lf 3539297) (lf 3539297)))) (node (node (node (lf 1105927) (lf 98966985670684) (lf 7231970443788607258660) (lf 1105927)) (node (lf 26940786663461) (lf 1116991673835356184) (lf 26940786663461) (lf 26940786663461)) (node (lf 12101460469257547055112) (lf 7822338321638029361206) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 9224480056519836713138) (lf 1071972722542493758) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 81000834017453136398098436) (lf 105564660326444) (lf 7010609522600271380530) (lf 81000834017453136398098436)) (node (lf 130303739125925) (lf 98959939239964) (lf 130303739125925) (lf 130303739125925)) (node (lf 134705007206549) (lf 1004407179635572744) (lf 134705007206549) (lf 134705007206549)) (node (lf 3326211) (lf 6936777487219280986120) (lf 3326211) (lf 3326211))) (node (node (lf 83418980840616371454885892) (lf 17047224387) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 64324987412501) (lf 136350045519902) (lf 64324987412501) (lf 64324987412501)) (node (lf 1826975) (lf 950362885400789012) (lf 1826975) (lf 1826975)) (node (lf 3309881) (lf 87970460073998) (lf 3309881) (lf 3309881))) (node (node (lf 1302559) (lf 954842291477364752) (lf 1302559) (lf 1302559)) (node (lf 4094124077) (lf 1144013272941756460) (lf 4094124077) (lf 4094124077)) (node (lf 13282128667113555558440) (lf 122606955397162) (lf 13282128667113555558440) (lf 13282128667113555558440)) (node (lf 3285391) (lf 801730904363253796) (lf 3285391) (lf 3285391)))) (node (node (node (lf 40134926016521) (lf 16644333596) (lf 6936777503711955402790) (lf 40134926016521)) (node (lf 31339370061833) (lf 927847086555775000) (lf 31339370061833) (lf 31339370061833)) (node (lf 15772262603) (lf 139651399090234) (lf 15772262603) (lf 15772262603)) (node (lf 1117027413064843444) (lf 1099008066416705644) (lf 1117027413064843444) (lf 1117027413064843444))) (node (node (lf 5301739535) (lf 107215270084660) (lf 8707746011679214305340) (lf 5301739535)) (node (lf 7449485355) (lf 17046126620) (lf 7449485355) (lf 7449485355)) (node (lf 1827033) (lf 1004396184787566604) (lf 1827033) (lf 1827033)) (node (lf 3195157) (lf 666609713886167052) (lf 3195157) (lf 3195157))) (node (node (lf 3691241495) (lf 17047683267) (lf 3691241495) (lf 3691241495)) (node (lf 103915996881045) (lf 139654621020190) (lf 103915996881045) (lf 103915996881045)) (node (lf 1925351) (lf 14966587448) (lf 1925351) (lf 1925351)) (node (lf 3408201) (lf 8781451897892126474254) (lf 3408201) (lf 3408201))) (node (node (lf 8191210140077751713934) (lf 711652306021744664) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 140200686117047) (lf 7822320301741961707564) (lf 140200686117047) (lf 140200686117047)) (node (lf 15638012073) (lf 116010422517808) (lf 15638012073) (lf 15638012073)) (node (lf 107212047613968) (lf 1044928582776586282) (lf 107212047613968) (lf 107212047613968))))) (node (node (node (node (lf 1597575) (lf 107212584484888) (lf 747687701318516772) (lf 1597575)) (node (lf 88255274414894044227608610) (lf 1144001176971493400) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 46734412161093) (lf 927847088434823220) (lf 46734412161093) (lf 46734412161093)) (node (lf 15906726093) (lf 1044951123972915250) (lf 15906726093) (lf 15906726093))) (node (node (lf 7379454317793767399558) (lf 954852741804097566) (lf 8707664936990316838954) (lf 7379454317793767399558)) (node (lf 128654404575394) (lf 86865311154204) (lf 128654404575394) (lf 128654404575394)) (node (lf 1504262753983447054) (lf 1117009269242888264) (lf 1504262753983447054) (lf 1504262753983447054)) (node (lf 136905574121688) (lf 87970057486344) (lf 136905574121688) (lf 136905574121688))) (node (node (lf 1225005488064806920) (lf 136352529563702) (lf 1225005488064806920) (lf 1225005488064806920)) (node (lf 3288670225) (lf 6715371534432717832222) (lf 3288670225) (lf 3288670225)) (node (lf 5973286937) (lf 1004396184921784334) (lf 5973286937) (lf 5973286937)) (node (lf 3522847) (lf 765688906225369100) (lf 3522847) (lf 3522847))) (node (node (lf 10330573028832560988168) (lf 6198817656675055681552) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 855784546461073558) (lf 1144014372184965160) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 15906709733) (lf 1044957720103157796) (lf 15906709733) (lf 15906709733)) (node (lf 3539287) (lf 9002749779680795328532) (lf 3539287) (lf 3539287)))) (node (node (node (lf 4630683653) (lf 927848735823216664) (lf 1071946878650023972) (lf 4630683653)) (node (lf 1368103) (lf 7527046284777389129752) (lf 1368103) (lf 1368103)) (node (lf 8412670172895966150788) (lf 139654621200436) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1144045712696983758) (lf 950363987596787772) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 7453250302387237781643) (lf 900827139132686376) (lf 127550328602672) (lf 7453250302387237781643)) (node (lf 26941055082509) (lf 139649251344412) (lf 26941055082509) (lf 26941055082509)) (node (lf 1745107) (lf 950350789967396872) (lf 1745107) (lf 1745107)) (node (lf 1148555360443678942) (lf 8560036922513145774088) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 12013707411) (lf 109964049014856) (lf 12013707411) (lf 12013707411)) (node (lf 1089970077883973778) (lf 864790095105261598) (lf 1089970077883973778) (lf 1089970077883973778)) (node (lf 2056415) (lf 1071979316391034894) (lf 2056415) (lf 2056415)) (node (lf 3309873) (lf 1098955282677366796) (lf 3309873) (lf 3309873))) (node (node (lf 3959660571) (lf 1116987275251908624) (lf 3959660571) (lf 3959660571)) (node (lf 33539064487979) (lf 7822338313941447966760) (lf 33539064487979) (lf 33539064487979)) (node (lf 6912794663) (lf 950363986120392742) (lf 6912794663) (lf 6912794663)) (node (lf 3309923) (lf 846758097833099284) (lf 3309923) (lf 3309923)))) (node (node (node (lf 79187223900077411688054791) (lf 107214597963804) (lf 9002857874867945439268) (lf 79187223900077411688054791)) (node (lf 31339370061863) (lf 7822239225953552613400) (lf 31339370061863) (lf 31339370061863)) (node (lf 128106595147913) (lf 1117005969499996214) (lf 128106595147913) (lf 128106595147913)) (node (lf 136905641320661) (lf 1062965523690389572) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 112711552868493) (lf 954857689941966892) (lf 8707718984583891894322) (lf 112711552868493)) (node (lf 103915460010125) (lf 136351521865756) (lf 103915460010125) (lf 103915460010125)) (node (lf 9003002018649834406036) (lf 1062965519663857672) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 3178761) (lf 7231970428395444469768) (lf 3178761) (lf 3178761))) (node (node (lf 117110136283283) (lf 136352865214536) (lf 117110136283283) (lf 117110136283283)) (node (lf 31339638464533) (lf 136352328040478) (lf 31339638464533) (lf 31339638464533)) (node (lf 942181) (lf 1044951121959649300) (lf 942181) (lf 942181)) (node (lf 3473723) (lf 855771899660582926) (lf 3473723) (lf 3473723))) (node (node (lf 1288063580368977934) (lf 927847086018904080) (lf 1288063580368977934) (lf 1288063580368977934)) (node (lf 4094009373) (lf 1116992774689177644) (lf 4094009373) (lf 4094009373)) (node (lf 16712016103) (lf 1004406082405629994) (lf 16712016103) (lf 16712016103)) (node (lf 3309941) (lf 1062939682751217700) (lf 3309941) (lf 3309941)))) (node (node (node (lf 79791760605869319544422404) (lf 878294296917508126) (lf 1044926379994841126) (lf 79791760605869319544422404)) (node (lf 92919941079177) (lf 7822320290746845429784) (lf 92919941079177) (lf 92919941079177)) (node (lf 59928551710733) (lf 954876376337989690) (lf 59928551710733) (lf 59928551710733)) (node (lf 16712130803) (lf 630578717843881992) (lf 16712130803) (lf 16712130803))) (node (node (lf 5301854223) (lf 954862087988478004) (lf 8781713131959281877052) (lf 5301854223)) (node (lf 4228259855) (lf 116561118134300) (lf 4228259855) (lf 4228259855)) (node (lf 1728711) (lf 950362884863918092) (lf 1728711) (lf 1728711)) (node (lf 3326229) (lf 87970325856268) (lf 3326229) (lf 3326229))) (node (node (lf 12282175639) (lf 6641512492847125954576) (lf 12282175639) (lf 12282175639)) (node (lf 846776247694688404) (lf 864785697729773608) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 1925315) (lf 129757338665068) (lf 1925315) (lf 1925315)) (node (lf 3342667) (lf 7010609502809062080526) (lf 3342667) (lf 3342667))) (node (node (lf 106113677861009) (lf 819738698689249304) (lf 106113677861009) (lf 106113677861009)) (node (lf 139650863194294) (lf 1117004869317263404) (lf 139650863194294) (lf 139650863194294)) (node (lf 7449976939) (lf 116011093688368) (lf 7449976939) (lf 7449976939)) (node (lf 878294295977984016) (lf 97867272699952) (lf 878294295977984016) (lf 878294295977984016)))))) (node (node (node (node (node (lf 155655) (lf 89619861815312) (lf 129753110380592) (lf 155655)) (node (lf 105563922038928) (lf 927825091356753944) (lf 105563922038928) (lf 105563922038928)) (node (lf 106115624304800) (lf 1144030865128063020) (lf 106115624304800) (lf 106115624304800)) (node (lf 16846266603) (lf 127558314950704) (lf 16846266603) (lf 16846266603))) (node (node (lf 92919001325703) (lf 819744752982736926) (lf 8781496947082539794470) (lf 92919001325703)) (node (lf 127554691580068) (lf 1144026465739309080) (lf 127554691580068) (lf 127554691580068)) (node (lf 13758980237) (lf 17047683130) (lf 13758980237) (lf 13758980237)) (node (lf 16577880247) (lf 639585917098639368) (lf 16577880247) (lf 16577880247))) (node (node (lf 927820697673220230) (lf 100066497347638) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 7449436199) (lf 139651399090204) (lf 7449436199) (lf 7449436199)) (node (lf 1826967) (lf 1044957718492545036) (lf 1826967) (lf 1826967)) (node (lf 3522841) (lf 6272631652368769122316) (lf 3522841) (lf 3522841))) (node (node (lf 12282159239) (lf 711647907975233552) (lf 12282159239) (lf 12282159239)) (node (lf 1499191) (lf 810740295796162600) (lf 1499191) (lf 1499191)) (node (lf 1876069) (lf 950352990869733412) (lf 1876069) (lf 1876069)) (node (lf 3408207) (lf 9002857862773317533710) (lf 3408207) (lf 3408207)))) (node (node (node (lf 1597587) (lf 878294296514854936) (lf 765702099828031524) (lf 1597587)) (node (lf 95119098552453) (lf 864783497632743448) (lf 95119098552453) (lf 95119098552453)) (node (lf 97926681115943859833552900) (lf 7822320306140008218676) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 15906480301) (lf 122608163455032) (lf 15906480301) (lf 15906480301))) (node (node (lf 2885787659) (lf 774711505823563816) (lf 8560136020396645777450) (lf 2885787659)) (node (lf 26941055131685) (lf 136350045290524) (lf 26941055131685) (lf 26941055131685)) (node (lf 13893214409) (lf 139654621397068) (lf 13893214409) (lf 13893214409)) (node (lf 139654823035114) (lf 1098966279136378888) (lf 139654823035114) (lf 139654823035114))) (node (node (lf 88520417992841) (lf 109962102112314) (lf 88520417992841) (lf 88520417992841)) (node (lf 63225610002451) (lf 7822176178857304195102) (lf 63225610002451) (lf 63225610002451)) (node (lf 14564270233) (lf 950362884998135822) (lf 14564270233) (lf 14564270233)) (node (lf 3309861) (lf 8707628891700623392780) (lf 3309861) (lf 3309861))) (node (node (lf 119307280490633) (lf 1116979578670399504) (lf 119307280490633) (lf 119307280490633)) (node (lf 9076653868811560468630) (lf 139649251491880) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 15906676933) (lf 1098994318561935396) (lf 15906676933) (lf 15906676933)) (node (lf 3318163) (lf 6567806583544469602324) (lf 3318163) (lf 3318163)))) (node (node (node (lf 13221568645) (lf 139651064201240) (lf 8707664933691781955620) (lf 13221568645)) (node (lf 127005875298439) (lf 6715425574329711493144) (lf 127005875298439) (lf 127005875298439)) (node (lf 15503843527) (lf 900825490804768822) (lf 15503843527) (lf 15503843527)) (node (lf 15973843176) (lf 1062965523153518652) (lf 15973843176) (lf 15973843176))) (node (node (lf 42333143965709) (lf 139651064332328) (lf 1044938474622779440) (lf 42333143965709)) (node (lf 33538124849165) (lf 900814488306286620) (lf 33538124849165) (lf 33538124849165)) (node (lf 64327135043605) (lf 122604673695752) (lf 64327135043605) (lf 64327135043605)) (node (lf 3162371) (lf 74770549178376) (lf 3162371) (lf 3162371))) (node (node (lf 29139004497941) (lf 113262785462350) (lf 29139004497941) (lf 29139004497941)) (node (lf 31339638579221) (lf 7822239229252087496734) (lf 31339638579221) (lf 31339638579221)) (node (lf 2056395) (lf 950350790772703252) (lf 2056395) (lf 2056395)) (node (lf 3326259) (lf 8560136003903971360780) (lf 3326259) (lf 3326259))) (node (node (lf 86871821664394) (lf 1116991673298485264) (lf 86871821664394) (lf 86871821664394)) (node (lf 94905178124558541550600218) (lf 1117009267095404584) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 16040911015) (lf 1062965521677123622) (lf 16040911015) (lf 16040911015)) (node (lf 3309929) (lf 7231979442191768993812) (lf 3309929) (lf 3309929)))) (node (node (node (lf 11208351879) (lf 12885450780) (lf 91263223595046) (lf 11208351879)) (node (lf 57727112241161) (lf 918817891968040984) (lf 57727112241161) (lf 57727112241161)) (node (lf 14564270217) (lf 109964048269370) (lf 14564270217) (lf 14564270217)) (node (lf 136905641074869) (lf 1062977069569114216) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 918828891648401546) (lf 139649520787500) (lf 1071960072789655608) (lf 918828891648401546)) (node (lf 1062952877763674276) (lf 136351656099868) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 729111) (lf 639588118470705164) (lf 729111) (lf 729111)) (node (lf 3244301) (lf 8781505937789120135176) (lf 3244301) (lf 3244301))) (node (node (lf 954846693886673028) (lf 954876383787122766) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 93091568025198314593337364) (lf 7822338308443889827870) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 942147) (lf 122606553661476) (lf 942147) (lf 942147)) (node (lf 3547567) (lf 7010510423617259749390) (lf 3547567) (lf 3547567))) (node (node (lf 105014166282383) (lf 1144024266179149840) (lf 105014166282383) (lf 105014166282383)) (node (lf 12685050028) (lf 139649519927340) (lf 12685050028) (lf 12685050028)) (node (lf 16712016101) (lf 1044951123436044330) (lf 16712016101) (lf 16712016101)) (node (lf 3219847) (lf 846768000148668454) (lf 3219847) (lf 3219847))))) (node (node (node (node (lf 1138821) (lf 927848735286345744) (lf 103364830920760) (lf 1138821)) (node (lf 417827) (lf 6198817661073102192664) (lf 417827) (lf 417827)) (node (lf 12953551008) (lf 1116992775226048564) (lf 12953551008) (lf 12953551008)) (node (lf 16040943787) (lf 130856849883184) (lf 16040943787) (lf 16040943787))) (node (node (lf 110511187435657) (lf 105564056305694) (lf 846770192460939306) (lf 110511187435657)) (node (lf 127554691563656) (lf 1117009266021662744) (lf 127554691563656) (lf 127554691563656)) (node (lf 15906480269) (lf 954875284074168396) (lf 15906480269) (lf 15906480269)) (node (lf 136905775554793) (lf 7010402333927667777544) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 1187857) (lf 900819991971561526) (lf 1187857) (lf 1187857)) (node (lf 7449600039) (lf 136353266909212) (lf 7449600039) (lf 7449600039)) (node (lf 9076798002143725928598) (lf 1004384090293698574) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 3473693) (lf 8707601870102859120652) (lf 3473693) (lf 3473693))) (node (node (lf 31337759301641) (lf 819734300642738192) (lf 31337759301641) (lf 31337759301641)) (node (lf 34638441930791) (lf 1116991674909098024) (lf 34638441930791) (lf 34638441930791)) (node (lf 7047258149) (lf 116009483042852) (lf 7047258149) (lf 7047258149)) (node (lf 3391829) (lf 87970862727188) (lf 3391829) (lf 3391829)))) (node (node (node (lf 1409359877) (lf 819744752580083736) (lf 8707628904894762926116) (lf 1409359877)) (node (lf 99517413499013) (lf 1116985076765491224) (lf 99517413499013) (lf 99517413499013)) (node (lf 117111747289221) (lf 1117004869854134324) (lf 117111747289221) (lf 117111747289221)) (node (lf 17114718443) (lf 127558314950712) (lf 17114718443) (lf 17114718443))) (node (node (lf 11476770955) (lf 878300894658461736) (lf 97860293378096) (lf 11476770955)) (node (lf 33538124898341) (lf 819747494782369820) (lf 33538124898341) (lf 33538124898341)) (node (lf 1679561) (lf 1004379691844468744) (lf 1679561) (lf 1679561)) (node (lf 892989) (lf 6936714436824497684488) (lf 892989) (lf 892989))) (node (node (lf 9731940489) (lf 113262784528442) (lf 9731940489) (lf 9731940489)) (node (lf 92487031319405306755432466) (lf 6715389548831227346974) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 1007643) (lf 950367283044712462) (lf 1007643) (lf 1007643)) (node (lf 3162411) (lf 76969572433932) (lf 3162411) (lf 3162411))) (node (node (lf 972861642219094152) (lf 864783497095872528) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 31339638497305) (lf 954868685393788968) (lf 31339638497305) (lf 31339638497305)) (node (lf 15369543845) (lf 122606686961702) (lf 15369543845) (lf 15369543845)) (node (lf 3473761) (lf 81367618945044) (lf 3473761) (lf 3473761)))) (node (node (node (lf 11074183301) (lf 107213658325020) (lf 1044925280483213348) (lf 11074183301)) (node (lf 8486322021408760414342) (lf 7527082313574408159256) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 48933166948361) (lf 7822320307239519846454) (lf 48933166948361) (lf 48933166948361)) (node (lf 16443662515) (lf 1004410481794383934) (lf 16443662515) (lf 16443662515))) (node (node (lf 81000833945388945089052676) (lf 878301994438541356) (lf 846774590507515954) (lf 81000833945388945089052676)) (node (lf 90673421238059478307651596) (lf 136350984929308) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 134705007239381) (lf 950362884595482632) (lf 134705007239381) (lf 134705007239381)) (node (lf 3285391) (lf 1044909887320358920) (lf 3285391) (lf 3285391))) (node (node (lf 46732801187861) (lf 16644595904) (lf 46732801187861) (lf 46732801187861)) (node (lf 64325524299827) (lf 900806791725006878) (lf 64325524299827) (lf 64325524299827)) (node (lf 14832795852) (lf 122605479002132) (lf 14832795852) (lf 14832795852)) (node (lf 3211577) (lf 6936642382528994508814) (lf 3211577) (lf 3211577))) (node (node (lf 1279055281468424212) (lf 1116992772810129424) (lf 1279055281468424212) (lf 1279055281468424212)) (node (lf 33539064504349) (lf 7379508371979579588652) (lf 33539064504349) (lf 33539064504349)) (node (lf 1908841) (lf 1098994318696153126) (lf 1908841) (lf 1908841)) (node (lf 3244397) (lf 747687708834709540) (lf 3244397) (lf 3244397)))) (node (node (node (lf 40134925950983) (lf 113262784528412) (lf 1062940778772693030) (lf 40134925950983)) (node (lf 31338833158153) (lf 139648177750040) (lf 31338833158153) (lf 31338833158153)) (node (lf 7181295691) (lf 17047224378) (lf 7181295691) (lf 7181295691)) (node (lf 1117027414004367540) (lf 1071986467847127148) (lf 1117027414004367540) (lf 1117027414004367540))) (node (node (lf 43431850270727) (lf 98966985719860) (lf 8781505966376422457404) (lf 43431850270727)) (node (lf 3288686631) (lf 112155286781980) (lf 3288686631) (lf 3288686631)) (node (lf 974871) (lf 1004392886252634124) (lf 974871) (lf 974871)) (node (lf 3457297) (lf 6936615359831718608908) (lf 3457297) (lf 3457297))) (node (node (lf 1237015) (lf 136353670520916) (lf 1237015) (lf 1237015)) (node (lf 99517816152213) (lf 1144027565653606430) (lf 99517816152213) (lf 99517816152213)) (node (lf 1990885) (lf 122606956314666) (lf 1990885) (lf 1990885)) (node (lf 3293509) (lf 7010528438015769264142) (lf 3293509) (lf 3293509))) (node (node (lf 8191210140627843104918) (lf 1117009265484791824) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 4228341791) (lf 954868685662224428) (lf 4228341791) (lf 4228341791)) (node (lf 128108474212521) (lf 1071979318270083114) (lf 128108474212521) (lf 128108474212521)) (node (lf 3506557) (lf 93469226237994) (lf 3506557) (lf 3506557))))) (node (node (node (node (lf 1138823) (lf 136352529252368) (lf 1062952876890751036) (lf 1138823)) (node (lf 1466531) (lf 711652307900809240) (lf 1466531) (lf 1466531)) (node (lf 1630403) (lf 954862082686664756) (lf 1630403) (lf 1630403)) (node (lf 1941613) (lf 855781791305809970) (lf 1941613) (lf 1941613))) (node (node (lf 7379382255801213173892) (lf 918841536971112478) (lf 1098971775351783466) (lf 7379382255801213173892)) (node (lf 90068884532266470469812234) (lf 774706000279355420) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 1504262753983479878) (lf 136353670496340) (lf 1504262753983479878) (lf 1504262753983479878)) (node (lf 136905708437720) (lf 765699906710355976) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 26939175837705) (lf 927848737836482614) (lf 26939175837705) (lf 26939175837705)) (node (lf 11142328850567661928462) (lf 17047683100) (lf 11142328850567661928462) (lf 11142328850567661928462)) (node (lf 5973385241) (lf 950350790370050062) (lf 5973385241) (lf 5973385241)) (node (lf 3408159) (lf 8781397853597086302220) (lf 3408159) (lf 3408159))) (node (node (lf 10330573011789929414664) (lf 954842291477118992) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 105015642841255) (lf 7527091329569755938856) (lf 105015642841255) (lf 105015642841255)) (node (lf 7852564549) (lf 1004407181514620964) (lf 7852564549) (lf 7852564549)) (node (lf 3539285) (lf 6567779561946705330196) (lf 3539285) (lf 3539285)))) (node (node (node (lf 2483134469) (lf 105564056256536) (lf 855774093315014692) (lf 2483134469)) (node (lf 8412490009117514285188) (lf 774702702684110872) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 7822338331541218279556) (lf 1144027567130001460) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 17114718415) (lf 130856849883192) (lf 17114718415) (lf 17114718415))) (node (node (lf 13624270987) (lf 107213658472488) (lf 1098976173398310960) (lf 13624270987)) (node (lf 59927477723179) (lf 918826688060915740) (lf 59927477723179) (lf 59927477723179)) (node (lf 113263389507728) (lf 116009215262728) (lf 113263389507728) (lf 113263389507728)) (node (lf 140204578889919) (lf 747672308692598792) (lf 140204578889919) (lf 140204578889919))) (node (node (lf 3422724115) (lf 16644595770) (lf 3422724115) (lf 3422724115)) (node (lf 819754100241744018) (lf 1144008873955655710) (lf 819754100241744018) (lf 819754100241744018)) (node (lf 1810635) (lf 1062965520066510862) (lf 1810635) (lf 1810635)) (node (lf 3457327) (lf 1044912086343614476) (lf 3457327) (lf 3457327))) (node (node (lf 2080612379) (lf 1144006673992843280) (lf 2080612379) (lf 2080612379)) (node (lf 1405154423445192728) (lf 7822320299542938452008) (lf 1405154423445192728) (lf 1405154423445192728)) (node (lf 7047274535) (lf 846767994981285926) (lf 7047274535) (lf 7047274535)) (node (lf 3162467) (lf 6936777493816350752788) (lf 3162467) (lf 3162467)))) (node (node (node (lf 1006706695) (lf 98960543219740) (lf 8560136017098110894116) (lf 1006706695)) (node (lf 31338833174565) (lf 1144013271599579160) (lf 31338833174565) (lf 31338833174565)) (node (lf 12101532535098123534344) (lf 1117004869988352054) (lf 12101532535098123534344) (lf 12101532535098123534344)) (node (lf 2007157) (lf 1071979319612260414) (lf 2007157) (lf 2007157))) (node (node (lf 95117487743115) (lf 107215270019116) (lf 8781496953679609561138) (lf 95117487743115)) (node (lf 103915460059277) (lf 105565196288028) (lf 103915460059277) (lf 103915460059277)) (node (lf 134704470204565) (lf 950367282642059272) (lf 134704470204565) (lf 134704470204565)) (node (lf 3350935) (lf 846751500763332616) (lf 3350935) (lf 3350935))) (node (node (lf 83418980840616371656237060) (lf 17047249088) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 33538930286629) (lf 139648580403230) (lf 33538930286629) (lf 33538930286629)) (node (lf 2883672) (lf 1004406080929234964) (lf 2883672) (lf 2883672)) (node (lf 3326265) (lf 801728704132038670) (lf 3326265) (lf 3326265))) (node (node (lf 1288046537603203086) (lf 136349105995792) (lf 1288046537603203086) (lf 1288046537603203086)) (node (lf 4094124061) (lf 819749694074175532) (lf 4094124061) (lf 4094124061)) (node (lf 13282128667113555558440) (lf 950357389318963242) (lf 13282128667113555558440) (lf 13282128667113555558440)) (node (lf 3482023) (lf 90170691354660) (lf 3482023) (lf 3482023)))) (node (node (node (lf 40134926082057) (lf 16644595740) (lf 7010564480006927826982) (lf 40134926082057)) (node (lf 57728186064937) (lf 954868684320047128) (lf 57728186064937) (lf 57728186064937)) (node (lf 15772278987) (lf 954875276826345530) (lf 15772278987) (lf 15772278987)) (node (lf 2023543) (lf 1099009165123027054) (lf 2023543) (lf 2023543))) (node (node (lf 5301723147) (lf 900818892459933748) (lf 8781532987974186729532) (lf 5301723147)) (node (lf 4228259879) (lf 109964048269340) (lf 4228259879) (lf 4228259879)) (node (lf 1777863) (lf 122604942131212) (lf 1777863) (lf 1777863)) (node (lf 3227925) (lf 6936642381429482881036) (lf 3227925) (lf 3227925))) (node (node (lf 10268893331) (lf 684626310076760080) (lf 10268893331) (lf 10268893331)) (node (lf 134702859460773) (lf 6641602578033813061672) (lf 134702859460773) (lf 134702859460773)) (node (lf 1990887) (lf 122608164274236) (lf 1990887) (lf 1990887)) (node (lf 3424585) (lf 846754799298215950) (lf 3424585) (lf 3424585))) (node (node (lf 88521357598865) (lf 756688302966538264) (lf 88521357598865) (lf 88521357598865)) (node (lf 140200686117023) (lf 1117002670293975084) (lf 140200686117023) (lf 140200686117023)) (node (lf 136904835670185) (lf 122607492284464) (lf 136904835670185) (lf 136904835670185)) (node (lf 734173610343907344) (lf 1062942981286101034) (lf 734173610343907344) (lf 734173610343907344))))) (node (node (node (node (lf 1204363) (lf 734173610880778264) (lf 747687701855387684) (lf 1204363)) (node (lf 88255274378863047984037892) (lf 6346436649659320827928) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 55530505183301) (lf 954868686199095348) (lf 55530505183301) (lf 55530505183301)) (node (lf 15906726061) (lf 1062965522482430002) (lf 15906726061) (lf 15906726061))) (node (node (lf 7379454317793767399556) (lf 954870333990141982) (lf 846770192461004842) (lf 7379454317793767399556)) (node (lf 1053936882281627786) (lf 105563719712796) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 16040714443) (lf 1144030867007111240) (lf 16040714443) (lf 16040714443)) (node (lf 2056315) (lf 846764700003172360) (lf 2056315) (lf 2056315))) (node (node (lf 1225005488064790536) (lf 139650191876150) (lf 1225005488064790536) (lf 1225005488064790536)) (node (lf 1369121227708629008) (lf 756691602709479454) (lf 1369121227708629008) (lf 1369121227708629008)) (node (lf 14564368585) (lf 122605076348942) (lf 14564368585) (lf 14564368585)) (node (lf 3178789) (lf 6936741460621285212172) (lf 3178789) (lf 3178789))) (node (node (lf 10330573028832560971784) (lf 6641539514444890226704) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 1107989974220161190) (lf 105564391030824) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 16443580645) (lf 1062965521542905892) (lf 16443580645) (lf 16443580645)) (node (lf 3359067) (lf 6272640663966070390804) (lf 3359067) (lf 3359067)))) (node (node (node (lf 4630814725) (lf 954852741401444376) (lf 1098968476816900132) (lf 4630814725)) (node (lf 3691323431) (lf 7600833261072361553944) (lf 3691323431) (lf 3691323431)) (node (lf 1630279) (lf 105565330554934) (lf 1630279) (lf 1630279)) (node (lf 16040960233) (lf 1004407183125233724) (lf 16040960233) (lf 16040960233))) (node (node (lf 1155085) (lf 927848736896958504) (lf 129749620293680) (lf 1155085)) (node (lf 59926672416805) (lf 810742494416699420) (lf 59926672416805) (lf 59926672416805)) (node (lf 1728707) (lf 1004393985495842824) (lf 1728707) (lf 1728707)) (node (lf 1148555360443547838) (lf 765686706665242632) (lf 1148555360443547838) (lf 1148555360443547838))) (node (node (lf 7748434236364146507923) (lf 109964250579016) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1089971177395601554) (lf 7822230222052832739358) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 1826971) (lf 1098994317085540366) (lf 1826971) (lf 1826971)) (node (lf 3162419) (lf 846753699786588172) (lf 3162419) (lf 3162419))) (node (node (lf 3959676955) (lf 1144008873016131600) (lf 3959676955) (lf 3959676955)) (node (lf 34638576115755) (lf 1117004869048827944) (lf 34638576115755) (lf 34638576115755)) (node (lf 16040927463) (lf 1004407181648838694) (lf 16040927463) (lf 16040927463)) (node (lf 3178857) (lf 1098959680723943444) (lf 3178857) (lf 3178857)))) (node (node (node (lf 9597689991) (lf 10939219996) (lf 765703199339659302) (lf 9597689991)) (node (lf 26940786663433) (lf 1116992773347000344) (lf 26940786663433) (lf 26940786663433)) (node (lf 14564270277) (lf 1144027567264219190) (lf 14564270277) (lf 14564270277)) (node (lf 136905641320629) (lf 1062972120760156228) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 112711552835717) (lf 954870334929666092) (lf 9002866889763781591090) (lf 112711552835717)) (node (lf 130304812884133) (lf 139650056749084) (lf 130304812884133) (lf 130304812884133)) (node (lf 9002984002601856041108) (lf 1062972116733624328) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 3227913) (lf 8560136001704948105224) (lf 3227913) (lf 3227913))) (node (node (lf 99516071190661) (lf 139651400097864) (lf 99516071190661) (lf 99516071190661)) (node (lf 64325255864357) (lf 139650862923806) (lf 64325255864357) (lf 64325255864357)) (node (lf 876647) (lf 1062965520469164052) (lf 876647) (lf 876647)) (node (lf 3506491) (lf 738668407435853838) (lf 3506491) (lf 3506491))) (node (node (lf 10551816850382935736334) (lf 954868683783176208) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 11658617006051033448476) (lf 1144014372453400620) (lf 11658617006051033448476) (lf 11658617006051033448476)) (node (lf 15638257833) (lf 950363986388828202) (lf 15638257833) (lf 15638257833)) (node (lf 3342709) (lf 765703206855852070) (lf 3342709) (lf 3342709)))) (node (node (node (lf 79791760605869320014209030) (lf 774708756708950046) (lf 7010609516003201613862) (lf 79791760605869320014209030)) (node (lf 128104447402149) (lf 1117002668951797784) (lf 128104447402149) (lf 128104447402149)) (node (lf 59928551661581) (lf 136353266909242) (lf 59928551661581) (lf 59928551661581)) (node (lf 17114800375) (lf 6936606350433440595976) (lf 17114800375) (lf 17114800375))) (node (node (lf 87420906365067) (lf 136351522775092) (lf 9003083068043453907004) (lf 87420906365067)) (node (lf 7449600049) (lf 16644571164) (lf 7449600049) (lf 7449600049)) (node (lf 2023635) (lf 1004406080392364044) (lf 2023635) (lf 2023635)) (node (lf 3375385) (lf 846764700271607820) (lf 3375385) (lf 3375385))) (node (node (lf 10671546515) (lf 864774701002719248) (lf 10671546515) (lf 10671546515)) (node (lf 1098981675319574692) (lf 7822194198753371848744) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 1990851) (lf 130856044986478) (lf 1990851) (lf 1990851)) (node (lf 3375437) (lf 7231970431693979353102) (lf 3375437) (lf 3375437))) (node (node (lf 88521290481808) (lf 83566776254488) (lf 88521290481808) (lf 88521290481808)) (node (lf 139650863194270) (lf 1144026467081486380) (lf 139650863194270) (lf 139650863194270)) (node (lf 7315742795) (lf 122608163455024) (lf 7315742795) (lf 7315742795)) (node (lf 810737552788455440) (lf 10737877040) (lf 810737552788455440) (lf 810737552788455440)))))) (node (node (node (node (node (lf 155659) (lf 107212047859728) (lf 130852622024752) (lf 155659)) (node (lf 303139) (lf 954846689523630104) (lf 303139) (lf 303139)) (node (lf 12953567420) (lf 139654621134892) (lf 12953567420) (lf 12953567420)) (node (lf 15906726059) (lf 129756532932656) (lf 15906726059) (lf 15906726059))) (node (node (lf 84122371432581) (lf 878301993499017246) (lf 9002857875967457067046) (lf 84122371432581)) (node (lf 1044928033423917192) (lf 7822347312344609701912) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 15906480325) (lf 954873085050912840) (lf 15906480325) (lf 15906480325)) (node (lf 17114783975) (lf 6567680476157833232392) (lf 17114783975) (lf 17114783975))) (node (node (lf 927828394321764490) (lf 107214597996598) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 4228210703) (lf 927853678659469340) (lf 4228210703) (lf 4228210703)) (node (lf 2023623) (lf 1071979316256817164) (lf 2023623) (lf 2023623)) (node (lf 3375389) (lf 738667307924226060) (lf 3375389) (lf 3375389))) (node (node (lf 6715326495144419672198) (lf 756683904920027152) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 34638441930803) (lf 864790095776350248) (lf 34638441930803) (lf 34638441930803)) (node (lf 7315726437) (lf 1004396186398179364) (lf 7315726437) (lf 7315726437)) (node (lf 3457359) (lf 9002866869972572291086) (lf 3457359) (lf 3457359)))) (node (node (node (lf 7158066364012550996100) (lf 774708756306296856) (lf 6567806592340562624548) (lf 7158066364012550996100)) (node (lf 125905692598437) (lf 7379454317788934766616) (lf 125905692598437) (lf 125905692598437)) (node (lf 117111747322053) (lf 1117002670830846004) (lf 117111747322053) (lf 117111747322053)) (node (lf 130307497500845) (lf 122608297689144) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 5033271307) (lf 878296496611885096) (lf 8707709972986590625834) (lf 5033271307)) (node (lf 33538393350187) (lf 139648580173852) (lf 33538393350187) (lf 33538393350187)) (node (lf 1695949) (lf 139654621413454) (lf 1695949) (lf 1695949)) (node (lf 1007725) (lf 6125057697579801018376) (lf 1007725) (lf 1007725))) (node (node (lf 9731956873) (lf 109964249595962) (lf 9731956873) (lf 9731956873)) (node (lf 92484965266054652776169490) (lf 1116985077168144414) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 16711884953) (lf 1004406080526581774) (lf 16711884953) (lf 16711884953)) (node (lf 3326245) (lf 8781415867995595816972) (lf 3326245) (lf 3326245))) (node (node (lf 119307817394313) (lf 1144001176434622480) (lf 119307817394313) (lf 119307817394313)) (node (lf 31339772813353) (lf 900825489865244712) (lf 31339772813353) (lf 31339772813353)) (node (lf 15906676901) (lf 950352991003951142) (lf 15906676901) (lf 15906676901)) (node (lf 3375457) (lf 765693304271880212) (lf 3375457) (lf 3375457)))) (node (node (node (lf 10000375941) (lf 89620801110044) (lf 9002812838871671652388) (lf 10000375941)) (node (lf 819747502366670982) (lf 810731499703140376) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 8486430125394151096454) (lf 954868686333313078) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1990771) (lf 1062972120223285308) (lf 1990771) (lf 1990771))) (node (node (lf 42334217707533) (lf 810742501865848876) (lf 1062952873400696880) (lf 42334217707533)) (node (lf 59927477723173) (lf 918828887084204060) (lf 59927477723173) (lf 59927477723173)) (node (lf 12544308436063486623812) (lf 950357387037261832) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 3227907) (lf 846751500763267080) (lf 3227907) (lf 3227907))) (node (node (lf 46731190542357) (lf 116561118781524) (lf 46731190542357) (lf 46731190542357)) (node (lf 64325255864371) (lf 1116992773749653534) (lf 64325255864371) (lf 64325255864371)) (node (lf 2056347) (lf 950352989795991572) (lf 2056347) (lf 2056347)) (node (lf 3506485) (lf 8707709956493916209164) (lf 3506485) (lf 3506485))) (node (node (lf 15944730714125) (lf 1144013271062708240) (lf 15944730714125) (lf 15944730714125)) (node (lf 94905178115550791936065562) (lf 1144030864859627560) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 16577781927) (lf 1062972118746890278) (lf 16577781927) (lf 16577781927)) (node (lf 3342697) (lf 8560145015501272629268) (lf 3342697) (lf 3342697)))) (node (node (node (lf 11208417415) (lf 13087801372) (lf 846767993437683750) (lf 11208417415)) (node (lf 31339370061861) (lf 927825091356999704) (lf 31339370061861) (lf 31339370061861)) (node (lf 15638012041) (lf 112163071557690) (lf 15638012041) (lf 15638012041)) (node (lf 134705544077493) (lf 1062977070374420584) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 918828891447050372) (lf 139651064365100) (lf 1098981670956531768) (lf 918828891447050372)) (node (lf 1062944631225090188) (lf 139650190983196) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 680007) (lf 1004380791624548364) (lf 680007) (lf 680007)) (node (lf 3293453) (lf 720654015100207116) (lf 3293453) (lf 3293453))) (node (node (lf 954862087250813074) (lf 136353267867726) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 103915996995749) (lf 1117004868377739294) (lf 103915996995749) (lf 103915996995749)) (node (lf 106994141370981130044981282) (lf 116009618112550) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3195205) (lf 8781397854696597929998) (lf 3195205) (lf 3195205))) (node (node (lf 105014032031887) (lf 1117004867438215184) (lf 105014032031887) (lf 105014032031887)) (node (lf 1564735) (lf 900825490133680172) (lf 1564735) (lf 1564735)) (node (lf 15638241449) (lf 1062965521945559082) (lf 15638241449) (lf 15638241449)) (node (lf 3375485) (lf 1071947981517602854) (lf 3375485) (lf 3375485))))) (node (node (node (node (lf 1204357) (lf 954852740864573456) (lf 127554087092280) (lf 1204357)) (node (lf 1351843) (lf 6346391613663047041048) (lf 1351843) (lf 1351843)) (node (lf 1597507) (lf 1144014372990271540) (lf 1597507) (lf 1597507)) (node (lf 16846250155) (lf 134155384815664) (lf 16846250155) (lf 16846250155))) (node (node (lf 110512261177481) (lf 107215269904414) (lf 855777391849898026) (lf 110512261177481)) (node (lf 1400875) (lf 1144030863785885720) (lf 1400875) (lf 1400875)) (node (lf 121509793800333) (lf 136353133625420) (lf 121509793800333) (lf 121509793800333)) (node (lf 136905641238745) (lf 666607514862911496) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 9346855575561) (lf 900827140072210486) (lf 9346855575561) (lf 9346855575561)) (node (lf 7449403407) (lf 139651801792540) (lf 7449403407) (lf 7449403407)) (node (lf 1777753) (lf 122606285078542) (lf 1777753) (lf 1777753)) (node (lf 3490077) (lf 6272640659568023879692) (lf 3490077) (lf 3490077))) (node (node (lf 31337759285257) (lf 79168729743376) (lf 31337759285257) (lf 31337759285257)) (node (lf 65424633258023) (lf 1144013272673321000) (lf 65424633258023) (lf 65424633258023)) (node (lf 7852630117) (lf 122606552809508) (lf 7852630117) (lf 7852630117)) (node (lf 3424597) (lf 801728704534691860) (lf 3424597) (lf 3424597)))) (node (node (node (lf 2483101701) (lf 878301993096364056) (lf 801730896981262372) (lf 2483101701)) (node (lf 125906229502117) (lf 1144006674529714200) (lf 125906229502117) (lf 125906229502117)) (node (lf 125907840311429) (lf 1144026467618357300) (lf 125907840311429) (lf 125907840311429)) (node (lf 16040943823) (lf 129756532932664) (lf 16040943823) (lf 16040943823))) (node (node (lf 13624254603) (lf 819747502097350696) (lf 846774590507466800) (lf 13624254603)) (node (lf 24741897609229) (lf 92362869375004) (lf 24741897609229) (lf 24741897609229)) (node (lf 13758963857) (lf 950337595827666952) (lf 13758963857) (lf 13758963857)) (node (lf 7852630077) (lf 8560027915313891016712) (lf 7852630077) (lf 7852630077))) (node (node (lf 10805715085) (lf 116559171977274) (lf 10805715085) (lf 10805715085)) (node (lf 100617462112403) (lf 774706001218994206) (lf 100617462112403) (lf 100617462112403)) (node (lf 1558312546783019034) (lf 1004410478573158414) (lf 1558312546783019034) (lf 1558312546783019034)) (node (lf 3244331) (lf 846753699786522636) (lf 3244331) (lf 3244331))) (node (node (lf 972865490711134344) (lf 7527028265980833103888) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 11511025036863824265240) (lf 136352328122408) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 9003074085041038983332) (lf 950357389050527782) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3490145) (lf 846758097833033748) (lf 3490145) (lf 3490145)))) (node (node (node (lf 13221666949) (lf 94568939094044) (lf 1098968476816965668) (lf 13221666949)) (node (lf 1035927981061849222) (lf 7600869289869380583448) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 57729259970569) (lf 1117002670965063734) (lf 57729259970569) (lf 57729259970569)) (node (lf 16577880243) (lf 1044957721847988286) (lf 16577880243) (lf 16577880243))) (node (node (lf 81000834017446539126980612) (lf 94568939208748) (lf 855781789896474674) (lf 81000834017446539126980612)) (node (lf 103915460059301) (lf 139649519812636) (lf 103915460059301) (lf 103915460059301)) (node (lf 134704738771093) (lf 1004406080123928584) (lf 134704738771093) (lf 134704738771093)) (node (lf 3293443) (lf 1071931485487235080) (lf 3293443) (lf 3293443))) (node (node (lf 83417800140907063963435012) (lf 17047224355) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 29140480991253) (lf 918821190502924318) (lf 29140480991253) (lf 29140480991253)) (node (lf 1827023) (lf 950357387842568212) (lf 1827023) (lf 1827023)) (node (lf 3227961) (lf 747685508603494414) (lf 3227961) (lf 3227961))) (node (node (lf 1279055281468424204) (lf 1144014370574352400) (lf 1279055281468424204) (lf 1279055281468424204)) (node (lf 4094124085) (lf 7822230229749414133804) (lf 4094124085) (lf 4094124085)) (node (lf 1621353597059760200) (lf 1099000915765919782) (lf 1621353597059760200) (lf 1621353597059760200)) (node (lf 3309933) (lf 765702107344224292) (lf 3309933) (lf 3309933)))) (node (node (node (lf 22541666230281) (lf 116559171977244) (lf 1071947978161651750) (lf 22541666230281)) (node (lf 57728185999397) (lf 900825488791502872) (lf 57728185999397) (lf 57728185999397)) (node (lf 5302214667) (lf 954873077803057210) (lf 5302214667) (lf 5302214667)) (node (lf 9150688575524852891828) (lf 1071986468652433516) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 2080514063) (lf 107214463778868) (lf 9002866895261339729980) (lf 2080514063)) (node (lf 4228259883) (lf 116553870163996) (lf 4228259883) (lf 4228259883)) (node (lf 12618104419557378146326) (lf 1004393985764278284) (lf 12618104419557378146326) (lf 12618104419557378146326)) (node (lf 3522833) (lf 8781289767206029213708) (lf 3522833) (lf 3522833))) (node (node (lf 2080579607) (lf 139652205142100) (lf 2080579607) (lf 2080579607)) (node (lf 134702322573477) (lf 1117009266424315934) (lf 134702322573477) (lf 134702322573477)) (node (lf 1876163) (lf 14966587440) (lf 1876163) (lf 1876163)) (node (lf 3342661) (lf 846754799298150414) (lf 3342661) (lf 3342661))) (node (node (lf 8191210140627843104910) (lf 1144030863249014800) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 4228309023) (lf 136352328155180) (lf 4228309023) (lf 4228309023)) (node (lf 16712016073) (lf 1098994318964588586) (lf 16712016073) (lf 16712016073)) (node (lf 3383707) (lf 846770199171924010) (lf 3383707) (lf 3383707))))) (node (node (node (node (lf 1204359) (lf 139651064135696) (lf 1071960076145508412) (lf 1204359)) (node (lf 1351717) (lf 7822131139562495524888) (lf 1351717) (lf 1351717)) (node (lf 1663171) (lf 136351521914932) (lf 1663171) (lf 1663171)) (node (lf 7315497005) (lf 1004407182454145074) (lf 7315497005) (lf 7315497005))) (node (node (lf 7379454313395251101828) (lf 927831144039825438) (lf 6936777505910978658346) (lf 7379454313395251101828)) (node (lf 129204227498123) (lf 810734797835190300) (lf 129204227498123) (lf 129204227498123)) (node (lf 1504245711217672206) (lf 139652205379668) (lf 1504245711217672206) (lf 1504245711217672206)) (node (lf 1121531563521933528) (lf 87970057420808) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 1224988445433233416) (lf 954863187500105782) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 3288703017) (lf 6346436652957855711262) (lf 3288703017) (lf 3288703017)) (node (lf 729161) (lf 1004393985898496014) (lf 729161) (lf 729161)) (node (lf 3473695) (lf 765688905688498188) (lf 3473695) (lf 3473695))) (node (node (lf 10330573028832560988180) (lf 136349105750032) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 105015642742935) (lf 7822239234749645635624) (lf 105015642742935) (lf 105015642742935)) (node (lf 7852564517) (lf 950367284521107492) (lf 7852564517) (lf 7852564517)) (node (lf 3473751) (lf 738671706507608084) (lf 3473751) (lf 3473751)))) (node (node (node (lf 4630618117) (lf 107215269855256) (lf 1044925280483147812) (lf 4630618117)) (node (lf 8412526037914533249156) (lf 864785696656031768) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 8412634141899923931268) (lf 1117009267900710964) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 140203773485263) (lf 134154579509304) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 11476885643) (lf 105564391890984) (lf 103358120001584) (lf 11476885643)) (node (lf 59926403964941) (lf 954855485616750620) (lf 59926403964941) (lf 59926403964941)) (node (lf 1728595) (lf 950349690455752712) (lf 1728595) (lf 1728595)) (node (lf 140204578824383) (lf 6936723444023752441864) (lf 140204578824383) (lf 140204578824383))) (node (node (lf 10134659219) (lf 17046986810) (lf 10134659219) (lf 10134659219)) (node (lf 1089971177462849698) (lf 6715425577628246376478) (lf 1089971177462849698) (lf 1089971177462849698)) (node (lf 2056413) (lf 1062972117136277518) (lf 2056413) (lf 2056413)) (node (lf 3211569) (lf 1062926485121531916) (lf 3211569) (lf 3211569))) (node (node (lf 1946378259) (lf 6715389541134645952528) (lf 1946378259) (lf 1946378259)) (node (lf 1405154423310975000) (lf 1117002670025539624) (lf 1405154423310975000) (lf 1405154423310975000)) (node (lf 7449927719) (lf 950362886608748582) (lf 7449927719) (lf 7449927719)) (node (lf 3195235) (lf 7010564470111323176980) (lf 3195235) (lf 3195235)))) (node (node (node (lf 2617319431) (lf 107214463729692) (lf 8707709969688055742500) (lf 2617319431)) (node (lf 22542605918217) (lf 819738698957897752) (lf 22542605918217) (lf 22542605918217)) (node (lf 12101532535098123517960) (lf 1144026467752575030) (lf 12101532535098123517960) (lf 12101532535098123517960)) (node (lf 7852433461) (lf 1044951125180874820) (lf 7852433461) (lf 7852433461))) (node (node (lf 112711552835723) (lf 900814494413422636) (lf 9002857882564526833714) (lf 112711552835723)) (node (lf 130304812884139) (lf 927840484519739420) (lf 130304812884139) (lf 130304812884139)) (node (lf 9003002018649834406084) (lf 1044951121154342920) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 3547567) (lf 1044909887320424456) (lf 3547567) (lf 3547567))) (node (node (lf 99516071190675) (lf 927851487487967304) (lf 99516071190675) (lf 99516071190675)) (node (lf 33538930286613) (lf 927847086958428190) (lf 33538930286613) (lf 33538930286613)) (node (lf 843877) (lf 950363984912433172) (lf 843877) (lf 843877)) (node (lf 3359035) (lf 87970460139534) (lf 3359035) (lf 3359035))) (node (node (lf 1288063580369010710) (lf 139647640879120) (lf 1288063580369010710) (lf 1288063580369010710)) (node (lf 4094074925) (lf 864791195556429868) (lf 4094074925) (lf 4094074925)) (node (lf 1621353597059530792) (lf 116009885696042) (lf 1621353597059530792) (lf 1621353597059530792)) (node (lf 3195253) (lf 846766900637040676) (lf 3195253) (lf 3195253)))) (node (node (node (lf 79790579942186610048679940) (lf 17047248924) (lf 846767993437749286) (lf 79790579942186610048679940)) (node (lf 57727649128457) (lf 136352327991320) (lf 57727649128457) (lf 57727649128457)) (node (lf 8634004080183119200394) (lf 136353132675130) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 7986896951) (lf 720652915320127496) (lf 7986896951) (lf 7986896951))) (node (node (lf 43432789794823) (lf 900827139937992756) (lf 8707908141265799938108) (lf 43432789794823)) (node (lf 3288653839) (lf 112163071557660) (lf 3288653839) (lf 3288653839)) (node (lf 2023641) (lf 1004400582834143244) (lf 2023641) (lf 2023641)) (node (lf 3277077) (lf 738678309214519308) (lf 3277077) (lf 3277077))) (node (node (lf 10671562903) (lf 6198790635077291409424) (lf 10671562903) (lf 10671562903)) (node (lf 134702859460757) (lf 6715389554328785485864) (lf 134702859460757) (lf 134702859460757)) (node (lf 1892547) (lf 122608298491966) (lf 1892547) (lf 1892547)) (node (lf 3457353) (lf 855761998687174670) (lf 3457353) (lf 3457353))) (node (node (lf 106113677910169) (lf 774702701744455704) (lf 106113677910169) (lf 106113677910169)) (node (lf 140200551833759) (lf 1144024268058198060) (lf 140200551833759) (lf 140200551833759)) (node (lf 9150634525732254580904) (lf 14160429104) (lf 9150634525732254580904) (lf 9150634525732254580904)) (node (lf 878288798419763216) (lf 1071950180540858410) (lf 878288798419763216) (lf 878288798419763216))))) (node (node (node (node (lf 1335435) (lf 878288798956634136) (lf 6936723459416915230756) (lf 1335435)) (node (lf 88255274414891845003001860) (lf 6641584554839210524696) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 55531042054213) (lf 136352328220724) (lf 55531042054213) (lf 55531042054213)) (node (lf 130307900154029) (lf 1071972721737187378) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 1138699) (lf 136350381883422) (lf 855777391849963562) (lf 1138699)) (node (lf 1053936882281627786) (lf 900806791724777500) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 16040714383) (lf 139654621364296) (lf 16040714383) (lf 16040714383)) (node (lf 1007675) (lf 882793497022201864) (lf 1007675) (lf 1007675))) (node (node (lf 79724190736521) (lf 139651064447030) (lf 79724190736521) (lf 79724190736521)) (node (lf 1466419) (lf 864783498035396638) (lf 1466419) (lf 1466419)) (node (lf 16711885013) (lf 950357387439915022) (lf 16711885013) (lf 16711885013)) (node (lf 3195173) (lf 7010528436916257636364) (lf 3195173) (lf 3195173))) (node (node (lf 88520954929301) (lf 711647909854298128) (lf 88520954929301) (lf 88520954929301)) (node (lf 1107989974220161174) (lf 927833887450021928) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 15638241477) (lf 1062972118612672548) (lf 15638241477) (lf 15638241477)) (node (lf 3391835) (lf 6567788569145960087572) (lf 3391835) (lf 3391835)))) (node (node (node (lf 9463472261) (lf 954870333587488792) (lf 801730897383931940) (lf 9463472261)) (node (lf 88859811120682653817520134) (lf 7822194189957278826520) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 5302198343) (lf 954863182198292534) (lf 5302198343) (lf 5302198343)) (node (lf 1958125) (lf 950367286131720252) (lf 1958125) (lf 1958125))) (node (node (lf 15944059559947) (lf 954855490918711336) (lf 134148203675696) (lf 15944059559947)) (node (lf 33538393350157) (lf 819749693805658140) (lf 33538393350157) (lf 33538393350157)) (node (lf 1990867) (lf 950352988990685192) (lf 1990867) (lf 1990867)) (node (lf 1148555359906676926) (lf 6936741458422261956616) (lf 1148555359906676926) (lf 1148555359906676926))) (node (node (lf 1220629) (lf 112163072270412) (lf 1220629) (lf 1220629)) (node (lf 1482805) (lf 1116991674238009374) (lf 1482805) (lf 1482805)) (node (lf 1728715) (lf 1099000914155307022) (lf 1728715) (lf 1728715)) (node (lf 3227955) (lf 1062926485121597452) (lf 3227955) (lf 3227955))) (node (node (lf 3959644179) (lf 810727101656629264) (lf 3959644179) (lf 3959644179)) (node (lf 94902964506261946789871642) (lf 1144026466813050920) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 16577798375) (lf 950367284655325222) (lf 16577798375) (lf 16577798375)) (node (lf 3211625) (lf 7231970434992514236436) (lf 3211625) (lf 3211625)))) (node (node (node (lf 10134560903) (lf 13086703644) (lf 6567806593440074252326) (lf 10134560903)) (node (lf 57727649128487) (lf 1144014371111223320) (lf 57727649128487) (lf 57727649128487)) (node (lf 15638012101) (lf 1117009268034928694) (lf 15638012101) (lf 15638012101)) (node (lf 134706483601589) (lf 1071972722945146948) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 774698310208405636) (lf 136350985904172) (lf 882808885621522488) (lf 774698310208405636)) (node (lf 130303739076749) (lf 100059450884124) (lf 130303739076749) (lf 130303739076749)) (node (lf 9003002017000365523092) (lf 1071972718918615048) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3293449) (lf 8707709954294892953608) (lf 3293449) (lf 3293449))) (node (node (lf 117108257235077) (lf 954875282128011340) (lf 117108257235077) (lf 117108257235077)) (node (lf 64325255864341) (lf 7822320294045380313118) (lf 64325255864341) (lf 64325255864341)) (node (lf 942183) (lf 1062972117538930708) (lf 942183) (lf 942183)) (node (lf 3522875) (lf 6936714440123032567822) (lf 3522875) (lf 3522875))) (node (node (lf 105014166282395) (lf 136352327925776) (lf 105014166282395) (lf 105014166282395)) (node (lf 106115557138605) (lf 105564659466284) (lf 106115557138605) (lf 106115557138605)) (node (lf 136904835915977) (lf 1004407181917274154) (lf 136904835915977) (lf 136904835915977)) (node (lf 3252619) (lf 91270202916902) (lf 3252619) (lf 3252619)))) (node (node (node (lf 79791760605869320014209028) (lf 878296495940796446) (lf 7231970444888118886438) (lf 79791760605869320014209028)) (node (lf 128104447402121) (lf 1144024266716020760) (lf 128104447402121) (lf 128104447402121)) (node (lf 1495254455082893380) (lf 139651801792570) (lf 1495254455082893380) (lf 1495254455082893380)) (node (lf 16712130791) (lf 720654014831771656) (lf 16712130791) (lf 16712130791))) (node (node (lf 87420906365063) (lf 136352529547316) (lf 87420906365063) (lf 87420906365063)) (node (lf 7449485327) (lf 17047224348) (lf 7449485327) (lf 7449485327)) (node (lf 1728663) (lf 950363984375562252) (lf 1728663) (lf 1728663)) (node (lf 3408153) (lf 1044923083876270092) (lf 3408153) (lf 3408153))) (node (node (lf 12282159251) (lf 7822104113566684741648) (lf 12282159251) (lf 12282159251)) (node (lf 1098981675319574676) (lf 1116987276862521384) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 1990819) (lf 130856850292846) (lf 1990819) (lf 1990819)) (node (lf 3391821) (lf 8560136005003482988558) (lf 3391821) (lf 3391821))) (node (node (lf 105563922088088) (lf 105563317043224) (lf 105563922088088) (lf 105563922088088)) (node (lf 1144019871287656606) (lf 1117005968828907564) (lf 1144019871287656606) (lf 1144019871287656606)) (node (lf 7315742763) (lf 122608297689136) (lf 7315742763) (lf 7315742763)) (node (lf 878300893047848976) (lf 103364830920752) (lf 878300893047848976) (lf 878300893047848976)))))))
set_option maxRecDepth 524288 in
private def p34358 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x6aa3a4c3c30e921d663f58758a3e312e420d84c6a3df1a0c34385828f0f1f543c34b7f828e065a384c70916fd47b619081b089b7058426d51e78d021a528ebc14507b207328ccc07103292e062d0823296fb154c1f88b7d00ba07c25bec55307e2475c8cc81c1004d2de628b85548e131c245c0471b8eca1c6a554c197143b1eac380c7e10e011c6633f867b0b051c2655487190cfa1a542938a1d16f2466c3d487eb0e1206ec5be91e70399476e2a883f503da151c35e51d9837a15543d387ef02de0fb48ec4713a3b61c4a8f5c6a30d42160a8f4c4bf0d42194a8f3c3d516f12df633e87190d2a149c28f8a1d028e2df28f1c30b2191472e25d854b09b5135e25d84da884f109c26b51bf8976135a3d7c7b10f5d46ee09d8334a36b073437fd1ab0dfd2dee0da816f013b46940eb409b8136002c04e4b758bca46d258bc5cd0d31229e1fb839e914b197433185828e332dec5c0867d0aa2229436083f50e322c5a452cb8116f2478c33e85510caa22944538719162e0fd40fb8aa90d7a28740dd83d50c9614648de8b7d0cc2478238ccaa916f206f41ea91bf16ea2df4332871896eb2e045bc83d5037a19542888b77029a051c5ba8a1d0cba198c8dd51bf8caa143c293851f143a2df48dec14716ef12e48de471997022de434f867d0aa246fc45288a716ea1c6435e85370c96479c5bb91cb0d32167433851e7870a0fac8f34719837a0f9c1f98b77220a0c8438c81b10f621d728f3c33f066e0f3c8f2c32121a5478e5bd91bf0819478631691df8c62160a8eec5270355476e3f787a6a3b31c4c0eb51d78aa60fc40c181eca3ab149c8d951d3838603f40f551c38a2a12e48e151d18d02473e29185ef0d314736303829ca37f46fc5be866507c9472e340865b0a3e0fcc34c86bd0d8216f42a391b0a39306f434f817306420fac1e187590fd61c540eb47e98fd61fa21b2c32106c9471e06280711ced1e363c691c58fd61dca8dcc52723711e3e3f0878ea37f46fc5c051c38996065c8e0c78d0fd61bfa8dfcaa916f206ec25c83cb0caa0f9432e86632376287428a8147237b132c3c787e10e1607328ddc67d114a229c29391b50d3146e60fb8177035546de2de86baa36b19f42a885db0b061a8c31686baa36705ec0d551b1897619848958582a35f1ec438c51ada23a07328d5c7eb0e1146a60bd91a78d120e7a8d2c1cd23471c4c3f78706a34319f48cfc665233b147c34a519b8a3215528ccc1c303d9087601e821ca32f152c21384d8a32b17242e3850ca3271a2435e51918b1217423eec2110b921f7214fc213053d463e02380e6a31b164c30c47038f621c0a8c5c7050e390a7e30380ad05b20a7a8a6d14d0e3d46162e19184a31302dc2a4516b86d61a4a074c21522d50396072800d01d1461e29381aca28717143069143049d4616032824ea30711f430c517f842a45fa8c0c5a90cd545fe09d8371227545f6103858d043645ee1d8871f0fca1d328bcc1e507f145de34085230bea1a5a899c215072a0cf48998575002a093a8bac41108fa10928b9c00b02011db63d2876ca2e310442628422a2df08542b98579049e005c19e516d8392459a8b5c015003a093c2ba833ca2d3081c2cb83610435459e05081110195459602784d502d144b630e85828fbb01a412646d5809e44b234dc6d50fb91a4e34984f70d351f063ef87c08dc71f9437146c58d8a00228b1c065053a15cc127516184120e24194515f8c1e15228aec7df0f9910ee20984910875456e2088595098a10928acc20f009a0dcc11c473d854610443148595098a11e43ec84248e0b1f8c39e46d78dae1c128abc41308754556034850c8fb31924366c76b0d9a1f6432c5153841e012416d8230a2a30194125514f8dc645363f28736a297091c12480150ae60a82761c20f1d851f4636a87d08e531f8c394472b841e01442d682368d931b243955149830a0e8a8a3c20f0b56193411c800f06710c9e09a83268e831b343a05145882601442d684368df3104c02885ad08711b4636886f88e5b1f8c396512f841a098c1c4912f000a0caa8a1c015053945063e786e78f4a1b9a89fc6e5227b1f7c3b4513b8c9a0cea89cc20f00a216b411a5137898a28fa772c7cd0e431f7c3904ecf8b2600e411047b98d921ee42b34ec3866a0cdc007856d04713b0623e8c8e82131fbc3894107820e00540844eb9938a294c0388c269d633ac475c8ec906123b3a75cc2f305de3b92758cebd1d860bf47604e8d9d1a3ac475e82f51d813a367468eb905de3aca746c30105da3b22741d1371d063b041788e8c9d070bec1778e82a26f3b2474283071d7944d605986070541380e2e286030c751dde3ea87769c03380c700850c99ff33fc680850ca2670cf42bc82a0a263070c013512f8b6a08fa896c41309aa16a421d512b8c1618242a451298a4a06b2893c525035d44963d485d98fd61e322ebc5d90aae175a891c1c3017544860e5911f8aaa447638487eb0f51446e23584808d6b154428686b50a9144660b081aca22f3b1c75b82f51db14456328833aa2273acc76282631d99444630682a0a21f066c37ec7130fde1bf2886c68907f9442e29381ae836306ec1e683c2835306c427c81a8a213141c27b809108d1441e47f88fd0b0544160b981d6815f02ac0578548a20704ec19c5101840e087287fc04701c1) (ReplayFast.packedGroup 6 0x128689584a108ed1e6e2e8879b0f7d48c602284348fbf06143ef479182de06d40ea47818836132423f87810f210cbe0be8026827b0cbc09e51d98e4e1e7c2e851b18caa45f630a86b08ce710fc24d466d8ce615b43365175a20245368a6831ca2c705f409e514b8e4244023cec6cf0f39452634486bc9dff167c21b4beba38206525f4c24122911256235849497cf0db413e83a097972f2c8df4bd78a0e1a625e5c04f086d2c5e340824e9373148c2fa84690a0e1a5a3f5c6c70dc91f8e8a58709146e2c5c4dc806f15862f2c25d8bef0a3e1fac5f3809b0fc62fa407280c51ced1f8e28d854b094e2fac8cd843f0f561dd4380845308321f8a3f5c9b900de17bc2568be901ca466c8a180c50f662f5c73b8eff19d61bbc3408459023a1fac286514b840a2c5e5618bcb17de147c3848a3709662f9c03a851b09562fac21f919b22861eac5eb87750d022c5c22a51438756494a3f1c51f237e1f8c26c4ecf830a2df6031850c8fdf10ac8df47eb84ea05b492847e595862f2c4698bee8fc704fc332923103251f7e0bf80268e7b0d1c39e47d98cb646c23ebc52124751f56293923c8fa7060c5be47cb868e1f623e3c26f22f91eee28c91d8843b166410e47b78426452a3dac21322c51ec62c891748f4b084c8a14327841a0c9a3d1c2071d9d1d962909118865708341954329841a0ca2196c20d06590a5610582948843104421044238822108a212c4110849086e103821a8443081c11044cb8972132a263c4b9098d087e103821e8433081c10c405b8eca016a3afc7650ebd1e663d887988da71ec4369470f8f621c3a363c7df0d8d1bd63ef86f48dbb1f7c36e474f8fbe1d3a3cdc7e50f351e863f287d68ecf1f943b346f38fca1bca38fc7e50e3d1e5e3f287ca8f031f543c047338faa1cca376c7d50dd91dee3f5877a8eff1fac3bf47638fde1e5a3abc7ef0ead11c63b184708f3f1d8c3e3476f8ec61dba36fc7a50dbd1d463e987508def1f4c37b45678fc6159a362c7e30d89159e3da85668f3b1eec2b3479b8f6e159a297c7a30a5d1e663d0852e8f2f1e74297477b8f3e14ba277c79709dd1b663cd84ee8da71e6427744718ef611c202dc6d900b5002636980088d971b2c00446c78d8e0022934c5b5047f082411f44278a3a152c213526782ee07b28dbc551236d4996293922ea37708548dd515b8076456a8c2c211230945461089150a26b084c89a513b842a44ea8a3c36f228d445610a9114a223084c8884239841e08e211bc20f046d10ce20984328873104c21c4653897e194a09ec4c1027908ce1078232846b083c11a4231841e08c2126c2110499093e108824e8533084c14c424b8422092a124c2110491091e108824689bf12ec26f44d98976136226ec4bb09b911de20b8476886b104c21a5263815643fa21bc413086d111e20a84468543084c150429b84260a6a14ec2130539128e2a784a28d87154436146bb8aa21aea35fc5510d7d0cee10a833a867b085419e4339842a0ce219ac21506690cde10a8336a2070854881510b82f6442a0f8c55303e107ae2a981ea83db154c0f641ef8aa607ba35ec5510d791b062a886c0a3d31a0c8f452618d461a84318925f96ea22943494e8f898a3a3a0f9c55303e549761f3910ea4b7110c28652598cba478292bc1d524ab14ac24b525382e2494628c819b143b28748cd524f8bde1a42926c03f012546de34391b691ab16fc2fb48d38a3e234c46a8bf1249719f434a86992483196c5ba523f8eb21c5291dc1ab035e05648fa51d38aa6474a22dc45b0a1948de0c1839ea2bb0eac0b891c297bf19f434c4bcb97de2fb45e58bde8ed318648ae87689797148c28888d311aa2fc433e923d24762f2c91f923697bf2fb45f7870917ce490427884f70a4e2f7c51b524983760f540e64bdf80ea051c28988d311aa2fc45ef81bb07aa48d48de83ad075619543498bcb17ae176c2f28b7523d60cc43295241a4822fb2923c657246d49163c987eca38b1954349511b887e446c22991c50efd49065f3924117dd490e0bd81aca483234c46a8bf10cfa48ec91e8bcb07b2144c90f923f83762f7a91ec67d0d2a1a6432e8b74a477195434a523981fa03fc013523787b2487a91ad1b5032548ce0b091faa21f05bc0eb4b81841e2e023f0c075221d1dd63f087748e231d94388473f8fbe1cfa918c3ad179548be3408698a45b0c6c915c23d1fbd464e2a983f7232548a63c18770899312e42645227818a073a912c1472385488e2938694a443083c1be521f829a2dda90ec67d0d29486e0a681cca42b0df490a837e8d9f00243d286cea433166c2c15217827e073290ac04d0469484e1f791048f271ec43c946ef8eca1bba3c1c7ef0f05473601f80de833b084c8e64193833a13940c9521180ea3a32907c69123d22dd2906c52d0399046623581190dd61bb43f787d50f061eb424b84e30aa9109e25d84268233031408c51978976465a905c43f08a9482627c850b0d2941be82e8f61061641ba903c5510cfa1af25bfc51516fd480e0bb855303ea07ac0d781ab01fa480a889d06b04f2444a902c23d063641a2901c15723e91cd63ea8734a403051c0e644db8976136a8ffc14523ae47f637f8196873b06ec1e6814503990e6e1cd850b073947ee0bd8521035547e624f8106a3ef023489351f5810e020401351f38a4a)) (q (ReplayFast.packedGroup 6 0x4d0c177830120c54d0e85882ed20e93e569a19345208e0d7c7ca534586ba0d6c7dc5343a1a23ecc1b1903ea683169c119529b8b8a4a6a99fc3191fd14cf635f86c10d0e47aa0c0c3f503014cee02593398152038299bc0ad01c14cd624f8644a667013426f5331809a014426c457f8ae200442bf81630cd6135a997c3db039d48e68df923909ad4cb637f9248a6570cdc328864f0d794ca626b91bf027648e60278162a32f14748cb418182fa0602898d0f7089e43ca0c0d23902fa07c40f7818122614c9e8f786c0810702240418026a57b012495e532581520412991c5d30f3e1c9a284c4f90a1211a28e4c3cf239105f60e0817d03d94c861908b52a5734ae42105163804e07048b1531f8b1a45d298ec5d300f24c6e36f87c4a2970c742c9914b0e7147f60a291fd07394c6601f80e0a62f151435f531582e205bc59b531382962822197c181065d4c4627b84f923b54c3e1fa86bca4a710fc929530d836a443a8e1c14b23854c2e07d92f3a5e60772984c6571f951e4e3c98364a12b42549859309211a0b1478b530b854a0aec15c8f1ca6130ab41578f2ea12b42548198f070566409284ad0951e0a0afc8145307854a0af415c90a6a60b0ab415890c6a12b0aa41538f089e77432c79d82b321294c0e02692ff8b5608e297cc3ef07d22d5297bc04f22ad170603892508b7f17042df850ca5e3146454652bd8b4e0b7c11c4fe185da3f827c3c5530aa21002264c41b09913b9e0778f868f271e4c3a34365879e0d92381c703032d2fce0dd83d5039d26de7738e7f022a3d4a4c4c7e3131226dc5f95261875247fa5f9d26116624af460183f1147e1a048e78bf316f21ea48d58c0511b623744dc8be1073a2f3a95ecc03180a2f6495e88db11ba0fd45f0869f07d215543d3875723da26e45e75261a57a49845ec8c0311b6237460283f313724bae1f28406a5bb05149785261a5d62f828dad1b5032905ae387875c82cf05ac0078166a4bf01ac14651c382e2195c8e149b7a57a26243f189b7148629044148827146a06ec9238a3113720fd4507929907e64b7451949b98cfa1af493086c0936f4af44c487e3136e26e495e814724be447c97b525f8d020fcc35e86c10d461a843188147080e0f9497f925e936f262495e89b71373051c97f8be2936f1f8c4c492bd136e07f40a389b9119623345ee867d07ea2f5435e81bb07aa1a845bb8b75238926e60a3817125f24bdc5f2870b235606ec1ea87010f1e1ea45bb8b7f032a13245bc8655075601ac20c8bf713721c2297cc67d07ea1b0435e86310c5a1a842038171028e0f2c1f2925f037649245bb870b0caa1c043498b7f0be24be292fc8d1119e497a980cb750d252fb62e1824e936f051c08681f9136e2fb459792ffa23e49225f6c1472602232c4668bdd17da4bfa980c14725fe19543558693254e17c438587090e020eac5bf52ff836a051c26591bd0f160f2c084925da4ba101a5f6c67d0caa1aac3498b7b0bb617945f652fd801a02523c0c5130f014b6e96d8706a5f7012406f47b581661ed297cc3ab0e114bde9248be4a5eb0f541f58b7aa5e749bc24d51c38752470a978c3a9032d4bb6056829ca577478435d4ac5882e15224c4d2bd0fc627dc4c48acf159a0fcc34486c110a2213c35e86a123c22b2c5ba86930cc64aec2aa4989a57a2b345678abf0cfa4bb44c48a9507ea1b043158635159203cc2aa91cf0f4e2b14977c7830ce54bb656092eba5324a0a974c7a70aa94b9e07d81d4a5cb0f9c20352e380e6046a970c67d239d4b7e08487a716f117ae2f58692a5bb4a0c51a52db82124a0a96cc681243a0fcc34c86bd0d82198c96bc5bd23d54b5635e86c1243a1a6435186a125a716f42ce8582a5a30fbc07781daa59f47ac35d52cd837a4b2e1f681d88bdb012411c45e38bc617b42c152c98b464b1e3018582a50303c49408498a58b17d434c52c381e2045a960c0f103a94afe1f991eb0d7926264c481f9152926de0b8816f136e07e459652bd8a22146451f52bb8f522af42ec9278a5731dbc393463980de450a31bc6390c6e160a95bc5a5086d1c6e35d86bd0c560f9c38d849aa56b06d40eb52b3888e14323c4c69f0ec51c6e3c4871b03b14ac638381090f064a1694281d4a55f15d433552ad8b5210ca955c179012d4aa605480dea54f06d40e64085810a05e48c352a58c6a1aea951c46b0ec54a86025843497e3149c94f8bef8a1606aa3f2c5a908711f8e3f18bef17e219f494f87e4892b10fc24a529f8a4e4a762f88698a537019412752998e26155294bc08b03514a5633e86ba88e3022c0d7400988e20022949c5eb0b054a462d69156a51f0244894528d8a1606ba945c177035d4a1e94384caa5131324943c5d90f521552942c4eb092d4a0e1f581bd22094a0629581d497db47ac1f386bc9587018414247e38fc62fba469c50709451f8e3f188d317d928de1fb81ec8fc72b0c51b81470a32466c3d485d909961f8c32a8bef24ff17c43494beb97d6132a93ec14b17d649e293dc77508a549e60a586570995229e0c18689114d49de05e84928e771b3c39d527580ba0252939c01702c549c635e86bb07ce18ac0ed849924df1e1c38b526d891a038a5ebcbd708d149ae34283310ca502be05780e2a4a713bc3bb8454a47700740b1478d8aea19a222bc4570f1a131a09ec17f0279) (ReplayFast.packedGroup 6 0x1940908d6905da35b25cfc491271e03dc2a78553173e0b941718531015232b40858cc100ca0bb465e45318a9e15446f18e030a62346c1768d168a630bc42984de39bda0bc469d4d0384fe339e2338096995b153c2a980a91bc52e7e248938f173e0b646838cad0a9e15442a98e0319de0bdc67380b31a052e7e248938f0ff203dc151833f05d602b45cf871f0e6e4bdc6708d491a760bdc6e5854f0aa60c7407780f316464c8e13f8644a5ef02b488851698d5a371a6a4c54f0aa6340e02e810a973f086c68185931c8d12463fc938f173e12446a44d03840e087410c821b22d200e42c685931a05124616c833f09220a8c2a7855305fe34dc083918d821a0c7269bcd370d5a349a6f8c5fb231935269c78d49173d378e08f93989b2b16342d993230435357e2d985d29a93153c2a982f305f20bfc684cda91a36341603280a90215124610382a30e721c8410e8219043600bc01c85850b1a165c2c98d0305b20bcc6f18d491be2124426a92f69a07357c7334b9fa71e1fe4151833f173e4e7a674c2f905fe33bc9c38ce6973f33a410c871f0e6e2e7a674c5971a12163468285991a0600bc01c8cad1b2a33a25cfc54f0aa62e7a9cfc33f0a9e154c10d871f0e6e2e7e18e82ff021a2e7a9cbcda90616345a9cac5510aa60ff29c7c0f70a9e154c67a938f05ca374c31f8e0d06163474054810b00ca0c146d6539180c2009a9c7ccf505b238243568dfc9cbb44641424d5f99ba357c7398e5d1b2b13542314d6587fa36523fcc0f7271e361c676854f0aa635943fc9391020e344c1788d88a723141427981fb025a06ba6b2c553272a35923fcc5530ff235929c7c0f719da0b646cf82d50d5a364a88cc54f0aa237a63068de89aff153c2a8860d0b7a18ea07bc22301ee0b449c785510a9e2f0c2a98b2901f6339c0599387222233bc17c8d0699f302cc8884b9f820e339a07bc0f7173e33cc6bf855319f207f40928cf505e2339a67cc2231afe03dc5cf8cf9223207ec174854f0a06154431284b5239e2f2288cc55319ed33e65cf8d7f0aa60f7c67bc13104012e7e6bf85050aa613cc5cf83df06e6045a5cfc0f704462e7c68486ab19f92e7e67e8cad19e61414279836f06f206b467c8cf719d2063c1dd8a22822f06b40ff40f785be446416d80f71afe088c08b93911bfa37d41dd8b9f025e26aa9c8ce091bfa0dbc3578e0e822f0b6c07b8d7f04464e449cb8551022e2e929cdc7a7274144666bf91192723088c2a8812f136944669c880f705b6088c9cd8117273d384e34c86950bb6229208bc1bd0aa21414279911917364e8c3d387b302121bbc0ec81d5022e0ee41de816f00d6384c517836d03594e8e2a893a1178e155428c8bc9145e4d1e3329346a233154428284f325061c5c08486ed0f4e045c03593a1178e155428c9119145d4e862888554a73f088c9cec55117494e6e1119396a7274e4c9cbc5530aa22ca29c9c54f0aa203c45e14b9f8a9e154c58e80f1173d4e4617880f69bd3171431d499b822626d23fcc12f04011cee55883d5173903de16d82df1afe4e449cb80f71bb637a428284f3272606b207bd397044608b4151854f0aa604ac0d180f701ae1cec9cc8d1a8e7712b404b80610a630bdc6d440f78256038499c8015013e346c04b85531a92140c29884f326ee473c6f184d9082200ec9cd80f31336261c3fc831d136203dc39d539b8a9e2f0239dc1430e754e6602e8102a72f154c9cac12f03f94e4e1bc86af1be14e466e9938f85a233d26bfc22319d60b446b68d6f05e635fc6b782f105da343c6b4938d8b8a45429c5c03504314e1e2a78553270d4e262a7855305de0bec6f68d3b270f02cc032810a89db13b47168df904d6363a984c5270d3113b62768e0504de3622276c26704ea366a184cdff1ba60c247064393829a4c221c8c39309da0e429c2c5230a4e02629c1c0b30539033601b8421227e03329c0c02f22014dee2c9937b26ff3b9430c537d8b661634991937b806a44029bcd145086e0114146537788c245122abc5570aba18629bac76f0dc14dce34f83eb036a441438a91ab0eb21fa40e783c5056e1ac20f4c50b0d761af42e28397049d07860f481e108154ce601f811f2671118e231859f008a10e29a3c52702c2472c9a384dc816304e40588026a6e3138c27585550e26075a9b7cf2f20660b24863536d85360a8405682eaa2c319248b053478d0205ec34b81ad213301142cf8463086d418e168804901cd417e82f83a7075228b282fca5307562e32757d05f209a408c1308eaea0bf417c12a826d1d75417e76b825720f53ace1098211042a418c84c905f05ea4222754c011003e037a753cea904d6097c13b8ea69d533aa413882591d653aa69a38ea8a2e745cc070536b8c1a4bb29b4c63509694d9e09d833ca6cb002c00b8164a6c7068c04953618032006c8f7535f8b4e08d29aec91912624a0c44e52878a224a1a9aad355118d4d6e37787b2a6b307dc0f653578a224a6290fc3cd243d4d564658321119d4d4e2d58232a6a32f441908be2a69f044494c81d4a69b46ac0e8534ba23a073a990c29126414d26306829aa68f099480d5345874e4d0e11e8fe2a6430c5c81251fd95b62bc41908ae4a1672cfc9908b46a13705c4822c51923f9409e813909b21660a94822509b85560ac48175027a136422415e9026a0c7))) (q (q (ReplayFast.packedGroup 6 0x333e69582ef1a352f0e2fd8618827b04f45e18ccf05f60bc46ef4ccf9bfe0c1c6e94cc184ea09dc665453d84a237fc713825b04e609d429e8dbc97871d3c27680f68a63170c29844ed89da33046678bc31bf13306276825119ba362209ec0f704a204f466084ed199e33766c7825b04e6360c6828cb8999f0944129826704d236cc6828cca998304f46fc8d8901ee2f0e12a826d04a213b46d68d0519891fe6030824a8a7b092412385c300c2336229cc061048d04f607b813d052f38946fe8ccf04b636e209ec74f052e2f0c16f813d1ba60c2c706413d827a0bfc71a413d8e9e14f40758539017608b407b825104b609cc13a87f9027a4e5c6e5413d80c204f23fcc2ff19c104f6107853d048e092c2bb85c3004e1fe41bc813c978703dc281850516460dbc7c38bc307411d3e07b82d319821d3c6678bc386fa2f0c128827304ea3374030824b0b861ab47334cdd8d5a3372667c2511bfa38941398275199e390c682c06119e7170c1254b239646392c3548e46998333046fe825b1c4933061be825b17871ab47184b238d5a1aac73947f99c861aac735474fa2d236e216ac74f05ca35fc88c82d48e9f153c2a8863d1c060b5616a874f1b0609ac6e1474f84be094c6cd42d59b12381412c8dac852f03dc14b86ad0c7e09447048e3104e609d412d8cdd1cce371c03085bd04950a5e1288dfd1c4a096c1398db919d2333a07bc0f7052e33cc68282d51786330216ac2d5052e103407b829719e634146838d09024a1fe407b829719e6341468382a31bfa333c18e873916461d3c6864b2399e62c8a686ce25067e140c2798695076e0de40c78d548ff333cc3fc8cf307aa4e72684c5511369341e2a78553021a4e4c0838cc19a4e341c1bc8cc11a19341e69386ab1a7d341614b80f7017a0bac1719135052e03dc05e82eb19e60a8c19f8d051787153c2a88553165203ec5e14d059a264e2c393879f0c8634cc31f8d651a7533ce14b80f7017a0a8c19f822305d60b8c6798d071a124e2c393879f1a0a34ec6b286431a6535962c68d4d8b661742682cd0927161c7c39b8d051a6f044418e4d2f80aa01e2682cd0927161c943738dfd1a0a028401a854f0aa2154c69780cb01de03cc5b64d2f8aa607246b78d4d034604c40fe4d099b12368c17f8d129a0f4e1c0598d4905053416321828c99ff043c02a8076998307243fc4b238aa22f22184c0f301de2c8a180c3010612380c6d647f98aa22aea280c38915590df63568e0885ab0b541be8501052e03dc05e854f0aa60bac1718cff0ff207fc6608cf30116006c01080250506042c899849099ff35bc2a8855307fa44d46bb82fb1a1d330630382150aa61fe40ff808b05060a342cd85c30b060cc407482a0892312446604cf38c7a3972248c49105fa2e7a248c4911bfd330669d8e5505f638321bec551052e140464c837b06fa04fc32a8665250e325a3fcc553040114c6125801b0b050a5e1ef8501052e0f7c2a885531aca0a5c6c482ef05fa0bd46c38da32232360a280c22305ab15445d842978a020a5c15180f7042e0f7c05e82e705aa14c43fc42d580d60cfc9c5871d0e0a14142a984f31ba60b5466081171add140614b833f054603dc9c5871d0e520f7c2808cf299ef0fac6364cf38a9e15442a983fd1bfe4be45cf8e0d0c1a18ec88c85b1195a36b25cfc311061a34749c38dac8a030a5c19f82a301ee4e2c38f8737022a0c72248c2ff05f234ac9c38dbc852f03dc10b83df017a124430a850105ce2e7c14b809f014215442a983fd1a92444469582fd1a752e7e5cf939519a60bf48888ce0973f15442a980b319620ff417d8cd2852f03dc05e8217092218541ef8035067e0a8c9c587250dce0b9c28085510aa62e7c05983fd19e611e423e8cf705f6393423085530aa20f7c1fe82fb1c9a426414b4cf7816634bc84c8461052d33ce2a980cf021a04441008d0e973f0cfc9c587250dce00d42a78553173e033c086811104024e646874b9f867e4e2c38f873708fa11e45cf844908ce118472c937d222239825cfc54f231a12d2280c0f707be00d419f82a327161c9437384910a9e1404281850509e633146798b9f08f211f47008461096a04c46b742978a9e15440068297086e15a431d8644973f154c5cf80ce99e7027c0508d491a3933be05e828f05cd33a603085c50495124624883df0aa6331467b8d6e99830cfc1bb83691bf2383c6fa83bd070e19241944b9f821a08046b7449181ee085c1ef80bd0a621fe417384911cde15442a983fd2232394417a8dc6892315442a982fd09211fe62a8855305ae1fe46f682fd07fa377a3fcc54f0aa2154c1fe8e031bbe0bd46d4453181ee14c417780bd042e0a3c17382f30a9e154472a82ed1c0636f2298c3df272912461fe8e5085ab4e546ff40f7892233d424880f707be153c2a982d51ba64e546ff8307060234746828dac892303dc1ef84910a62153c2a8855307fa1fe417782fb05ea34223fcc54f0aa6377c17882ed1a5634146de45318a02140c2a885050aa613cc67982ef07fa33fa248c2d5092233a468344918aa2154c88c83fd19de0bd468040f781ee124429882eb0c7e341a298c0f7271e12445cf85310a9e154c16c87f9021a044c0838d36995b015c11f47f985464e3c5cf833f0ff200bc8a682188a630b94171854f0aa614c4054810b020e) (ReplayFast.packedGroup 6 0x184423b53ad89fa1aea9d5c6eb02354ea634486baa74f11ac7134db38706168c6d953a59bf615223a3c28f05c51c0e3818746a74715ac31182a105cd4e7e31185ab05cd4e76024914ca55f15a495753998ade15f43354445849e11142e284a2a72f0a0c8c2828ca72b02a49c9c05d02014e3e515807312fd4e26230845f051a4e1e0289290a6f7181c1504435886a10cc8a280450b3e0a329b4c63f0d753a1618d8e84a6c7013411b43c9841608341e4535f815204022b6c56b0ada1a929acc13b06754c16123824900ce4652981c0b905414be6107821305c50d2e85b834b21590f1e18f83c6a5ef088c1754eff88be3bfa96ec5a7046d4b4627b84f9073d4a4e32586a4a51315ac2bc866aa4fb0174049527987e64522937c56b0af219a2928c395067946f61cd83a302fe0cea8c6c5a90096455a8c5c6890d8113ce2798548a2db193473051698b4e08e28b0c0ad01c545362d58236a267195418f837ea23b0c5c7fe42418482009a561cac30519418e1f68cc49f370fcc2034eaf8eae0f12753cceb04462b0e56180949ce74da43224e6f8c2e031c2414e6b80c2025a733c63d1b0d39862d5866a9cbb083c1bd4e5985220f1272ac00b001a0402728c46b01e2075493784969c9f17742f391ea9c9b40e46f190929c970a742b582389c87105425e850c81ab035406c80269c7b15ac2b985f697df13dc5f74e39842a08441d04e3589fa12fc19d83a09c63430c86584c51f5d38b602e803f012d389e25c877a9c1f21bc438802680ff216c42c802680fb01f4000807e8f1306f43c44e0d82f611c2704c38306f6193419e4e05910a221c0134531842214c26cac26b1b29380e164937a9c03145493e4dff82e24b726fcc04126c537d61ef84069bdb0d1c8b04de3854a4c126efc17325a136a62a88da8878316a41e04dd382ee4d620f4c06703d1373e0569062946f060c51b4dcb8a2a49e210ec20704391ec601b87b09b8f14449444dc386f24c0a250c6870d0647ac8f086be816b152405a84a09b7b05ec04887649b670e0c1bd864d0cd136b60fa8177035e474c8fa4da9897a1054293867d0a19368e8718f3d08fa437a6cfc3df0819366e33e93089b1f104c2be856f0a4213648df81610cd536267ca8fbd06863e6a6c3cea71d5d360e20984150a4a11a26bfc509224d35ee2f8828a9af301bc9284d77a6da0b926bac14b1f7935be2a884bd082a34ee3448d3a9adb430c6b4cf7d05e2428a6b2d34b274135560dd85049a93147c26c4d3f8a4e12f420a86811a7705ec2864d33879a06ec0e64d2ba33644741ce4d1d829605144384d07a6ae075a680c183074533b61f991a899d7088c1464cd38a464b12660c527243914b61d3823d20e10f0626a8438877f0f0429683be9647178494945058a2a46f2281c5bd0c12160a21dc0b30c1a0a721bec13105190ab602585a50875045e07b87e3022e334c1be8dfd1b120ab41638dd3053e38221bec0f70fc6045c669837d1b260a9c1608d87053e367a1bec0f70fc6045c66982b9054a341c14f8dda822f3474675837d1982045a1bec36d164603dc3f185030a0a33b49ca839f06fa38f46808dde96470de407b8b231a47181c14d4ceb81ee1f8c6b78d7519d60a9c1608d6d053e35ea676c0f70fc64e542818505073e0df46ff8ced1c79347607b87e31a3a08d4024804d0086045c675cd6f1aea0afc6754d1d8b4e16ac5914d018566340268dc7a92741345e30985829a27462c1964d0f80c2024a686c57305393426109829d0af6009a683ce471bfa0af46c94cfd80924d7a676c2c1054e33b267bc0ad053133d62d08049046933b6728829f1bbd3386141870899bb170c1244cd98c920cb2669ccd319ea33f415c8cec99a7334c6c482bf1b25334e15d82c51bf9332e1bb8694998b06f48874cc18aa6080404581fe997b168465e41178a0a154c2798116997b0a0465cc043046904f613f813c99631c9436f8076973f00cc8b647618ec22e7c6c4826d19892e7e139826719711d866fc8d8f04d2332a3a7c5c3049914f62a88954892303c4687437d8aa2154c1be83b999ee2d721bec551189504f62e18061049903de07b85510aa604f41ef83fd06fa140c28284ed0a7a0d9c1cf437d8aa2154c5ae83ed18d90c062e28248852f1b9c3b0413d827a0a5c07b42d580ca091a09ec13d01ee0c041dc82d51a2e096c69142d58aa6153c08382d506fa0ee407b813d05aa0c0465e80f7027a0c0428185510a0a154c20386ab09220dbc1d08400892338e412d8dce877303dc09e82d5060236b41dc8cc504c237e21dcc5530a9e04f468e810706fb0494206430184a2153c2a983011a3a041c8a885c31c0a37e413c8cc5024a35ba180c25106020df469985c304960184691827319610df613a8d22860309442a78553020e45442e18301024a35e413a8d7286030ee46608cd885ab03dc1288cdd09224e5416a837d0e9e0c048a885c30b8a049c5cf82fd27112e7e66982771c9d1d3e17a82ed1bbd0ee613b82731c590c066d483011b790df616a849101ee4e1c0598d490e9e32f2180c3b90aa231b216ad3951bfe153c2a8837d05aa0c046e942d581ee1d3c5cf82d51c1932f665e825304ba32e265eccbd04d2360a248c13d272a124266ec0f7027a154c2a781071a3a1544667c31b13c1124668e8d2b199e0bd424891191a2d)) (q (ReplayFast.packedGroup 6 0x14a44dc83f50f76268a4e1d46d03e126564e589ed13ba274ca5e89a307e22654a5d897f1a56270aa5ec9ed13961a044e189d307da0f3ca5e897f02f6149c9119309253e176c2f286710c9a0e84125800b002e01840b481aca97b511c4ca54bb8d0205ec9119309253e0e8c1cf85db0496005c89d49cb93da272c4ee89b113dd272e4e5897f1386274c4ca904582e20ea48224e5983760f4472c54b98d3e0f4c72c54b78d3e0f540dd83c2a96b0ba41b982e6a96701a412554b196ea1a8494a49b18a4e20444078d9b198216744d889cb25b24afc2ba867093630e146cd8cc10b3a274c2938811101e19f42a887d5286a2dd42ed89c3288a26c43ee864d28a552be27f84f1035952b63108582a4f7145c21f927b0aa94e3e2cd8692a02319f43604f5791be238c99e8c069a2715642b08d130441345e17682f305e23f8c808938d1ead2ed62e1915094f712f425f853f0a82345a4f1ca7b176a01d403789e294f74e3c53d54ab8b3e10e2a54c45f08651b3626286cd22e1156e39787210e7e156aa53c17b0a4a1a2aa52c5ff05291f763ee824d00ce1432a51c23d1e9d5286a5082ff061e3f7aa50cf5305f23d3aa4fc0df015607aaa4ec015001a025aa4dc015001a024aa4cc03b27fd525e09a8150a92b192419554938b2e0d8c01c821ea9230054125548f8b1a087aa38c38928e1523612a821e8d87060c361948b8a8e07caa44c0fb02e6076aa43c63523de4b3aa42c59f0bed520e02e93249b5b05dc0d78dad2903049c0e0c1c103d54a163c18109036a4a12955c1ab255606a2a3fc2db19e94ffe0a893ff0849053e09a814ea2070dc4881447588ea128aa3ec017003a0412a3dc1fb081551e61078211050551de42f885b07d6212262dcc5b18fa4724619547581660a82a39c28d050a403e030824e9fab403c7ea54718e521c14656855f06554dd62c5844f00fa4dd4210546fa5ba0ba411851db83ee05dc33e91daa8d7476c27b946aa8db149ca35c1af0356017402080b0a8d3010ca33c5a1046d51960fb840aa8c702cc14c5461847a0c5c832545f898212ec0b4545d83ee5162a2dc64d066d51661f8840a83bb06f40b983eb03b9515e062911f17e54d8e1bc9362a8270154015810f00f14dbe08a8e9ca0b7017404a800d0209411e9b7941289b71394275845486ab148426d43498692411c86b835521a10d261a4905b0686439a1a4c3410692413aa2ac321074e41c2a29c3a7047a0c8483852d587e61a2428f92d4a8a312a4a284315847a0c52a28c67d17ed50ee3388d490cd5392e1b382cf28760cec00e8e4aa89f00cc0e480caa89b11f4a25c0a1019d4136030827b01313f66818904d04be40727eacfd11faa09d47ec4f979f2e0d4c827536fa8964dbc15c82bb1e8d4dbea258f37058a4dbaa25c2c705920af47975413a896504c78382cb26dd504e1609412a89740e478682bf20ad403ea25826b04ce403aa25d00304de3ff2a24d19525650a6e307829aa88f05145bd5445897612fc3385443a532377a361c6890d85510634482a10c1e1aeaa1fd255093650f63d3942aa877003c00682cf053a15e419d54398056161c23e9437889e108290fc1bb243d480e90181c11b5950d633e929ea86707ec7065431a22a1af2a17c185073d50b60a38b7a921324242f4c17b0d0238e22efc5e90bbe47aaa15c1db285313942aa53fb8f0604249fd5427802a0a8224dc71725321e1c271849aa50303c4084878324aa0f9c360862b2501509600c801f02011fbe330851f0fdd508e28884caa607144426344c98a261322716c11f1c5945be308930281d30e54074916f05411cf601b873c8aff008c2bf537387b64dca930c17124c1115e2898456a57f1a2495f4beb8a2a2faa469c8d30d8135e61d68d78a843121c322447388e6184aa0fc5f508d150761b7941b8c9a19c29cdd255273550662f28696a82f052c943525781e2145c5bc843f0f4e4a643c19256a82b0254145541385863c225dac9b100e22ed2215d2ff085608e2a08c4170826124aa07c4c1097e0ce2a06c5db0b052c8e591828c833701bc0cd540b8a3e472a8a1c0752285066e1d5819aa813179434952558f06042407881db03b213ac92a45098122149428481aca80f2ff41118bbea80b0c6c08d525b8446024492d54038c2e120a562c4bd158950060d1828a9cbb085472e53ff8dee1daa216c42d09b14ff63b387bea7f703c4940d28109d6126a965c1bd25954fe60398454a7ef01c408d53f58d120fcc360528588d603c494252cb81de4b2a9f9c3ef036a44129f8c3cb254d4fbe8f491e0a51b13dc94653ed828e132a9f5cc6907d6311a9f4c0110046058a9f3c3d127814f9626b84df0a3a45129f1c4a10d794f860178593043d4f7e0268168a7bb035409943c1809e0f029edc2c920094f662d68438a7af085410883a4a7ab0ae46ca53d38c6e1b0a9e8c13f24914f3e31282ea88a710fc22953cd8b4a168c8df53cb808e05929e4c3f90d794f1e1f9840aa78b48fc1e24eaf9d5e1e9a9e1c05d004d4a8624492a0a78303240e75141819e450430c53bf8cce10ae21584dea77b197c32953bb8f321d722adc32d0ab608829dcc9f7044627d29dbc0c3039d4ed60328100a4f749ec3d5518189b2460426b52b181e211ac95881cea4b717cc146468b8d16496a9d9c2d122c14ec60bd928ea75f) (q (ReplayFast.packedGroup 6 0xad47ff442b807616447f586cd0eda157c3e285ce84671644018827927fa185c21042319fda1dbc7f8859108561124a7f8fcf0c2a0a8c24790051ff21bec34d82310466013402185a11f163a546bf8ff306be09e40c78a1ea00b0a8ca7a85ab0d3608d402494ec891f1beca7f8fcf0ede3fc42c8842b08921a6c128861505464014a73804929d23fe42f685a11fe6175c3df87671fd63e2c2478e95011e0244a75842702cd3fae01d91708d371a6c1b9803b1f151dbe215844929fe3f3c15185ad00a244e411c8251067e3fb43b78e95197a09ec7f98fe91fba161c2da82c10ba63fbc3de94e906ce1ca43828ff91fd61924897476f9fda53fc7e78051054616b489c82510856112430a876f1fba09f48028fe91fe6539c1608fef0bae45643e28f8b0dbe00b40c794f68edf53fc7e78051054616b411c833f22720944215844900ae1dbc7c5802d031e01ec36d8a271fd60d9c37d4a27826a51c23b7d4ff1f9e0a8c2d691590df73fbc1608fe88dc31d9c247469b86e60dd47c58ff922e20dd47fc84c506ce3fac3e58fec8857540c74a94ff1f9e185415190051fd2539c16080491fde10aca3f913904623fcc7f88373089e09dc7c58fed0352063c513442b854653fc7e78615200a539c0248fe905823fbca748ff90b1e540c74a8251085645641b985a10b5a3fcc7f8844f27fa123e018844f084650dc261847902d200748c7442b854653fc7e78615200a539c0248fe905823fbca748ff90b1e540c74a8f8b005a1b847f8914527b2123c261842b067e0d9c7f58fed026a19240c781510df61a6c32c46e1805a094415194ff1f9e185480294e700923fa41608fef29d23fe42c784c52a0e1dbc3708fed031e1f2ca7b8feb089e0d9c7f985a10bd9541e15194ff1f9e185480294e700923fa41608fef29d23fe430b915aaa0753fc7e786150546010c65e8ff30b0e40147f494e705823fbca81827b1fba0bdc7a89505823e4aa2a81c2a3008653a47fc900529ce44e41188ff106ce0dcc7f58f8b1fda1314a80c7cb22b611e409694eaa9ff0af41588fe8a9fb005406f54fb870a0cf2a7cc47901c9336609a8cd8a9ef01ec03e8055021a4aa47a854f5854616ac2f6900529cd53b6a768efd1df20ad478054f3898a1f2c3d854f1808a4adaa77c47d098a2a02803d0070186031c58454eda9da3fd41599014a9db0b2c15b8feea00f53cc4f347a18f423be41528ef68f430aec1548fce8ed753b4a7582a31fd23bec15982af1ffe3f442d391591f1a00cc3148603200e53bc804876b228a44e40289291089217cc12891690986400c19f83670b1216cc7fd85d30c921efc3d086588ed70a8c1598fff055e3f442d391591f1a00cc31494ef201215cc80084c529e2203c06180c722b61dac37b94f518560d7c7fe54f5867e0d9c0a981351ff553c680490010b2a0abc7e882b31ffe0a8c2d391591f1a131401984dd0a3a147ca78916906ce3fec7fe87cb22b6031ca79c0c9132d53c62ca85a722b23e3426280431d2e0f941b382291ff63ff42fb87cb2006113c8b854ef8af20dd49a994e9251219c41288051008617c426190011d2e400c2c5844f08464ff69fe85d6a9db0a8c07254eb8546401407294e6a9d30dd497f5005a00a0b0c15b8fe8a00b3fd41549004a9cf3bec78082ab1df1539689c84dc97af148c5eb52c58a461a0496254e39fbe3f4412b8e96a9bb5374264533380a24ccaa70c6890745537e2a09294a41f19f49074dab9bee37cc1c48daa823b0c6408e54dd8f161e0c24a53178cca135a469d31711a54b0e06292850dd64b0aa6dc665281510161ef8404a9b3005407041cb828e072aa6bc109256953562939202a90319941aa51f582ee07d48e9948123e94ac60da80c52561534e96591a317e54cbe061932ea9a30b0c76f411d8186047291fd23f297149762918698a0f306d492e504ba09641e412990b8a677122499d53638b564d8aa67c21504220e6aa1bc58b286d506e003800307120cac2af823e88630dac1b3836909be10a42cf843115854bae340852724ca1a542ce941aa24f0244893431586360c520abc17502ae4772598cda912a9194e975887f10fa2cd4599867d165e48f44dc81bb07aa147c1f38b31028e141492486550e0e1a4c3ab94b116ea52dc35b831f0ca54bae3f18b2b25d6146459a83f3165e2cb40dd9260a99b043c0ca509f9eee427c1819078a99702ac07054c98032007c08254c7967e531632b8b6ea9873bec0878e96a7a747ac9e94d3b8aa234ea5bec17916f9033623e80cca97f52fc7e854c1856e4092a5fcfe9055e3beaa5ecc950cae307a22cc45900c6111aa5dc635252951b6340929ea0af1a048cf46d98e221b62814c29b26921aea6f1d029260e378c8465029a066415c1559028a8d7026c74d436186c240fa1a6c34d06914106a35834706ba4102a35d04906a24332a18c3f30d1250c48d4530ba612167466049ef8c8252c24f6c02d0b12113c262842327fa17524eec681073d274e8ea910b008205a24e5c5690b8619c434b49b187b64f023a3c1bb07aa2fcc1e280bd0e8d268e5f983c5017a0a3c1744995887e4c2a4bfc3ed20c648fc72c481187ea07dc0bb8dd328d607c2407c9ef13ba203c4d889ec901f27bc4ca8811101e25fc91e89ec92ff13dc4bf91cf13d925fe4bf89ef132a274c4ee8811101e) (ReplayFast.packedGroup 6 0x467443f4a0f87e2101a4ddce9b0a723f8a46fc33b073d23660fc840a8ca7194c50748d783f61032467cee50439232e205947b131121fe4c4840a90fb0ea48054851836a4a64909482783be1ad2238c031286d10c60fd847086ab022c10041e183c22f8c0f0835511c6237c52084310f762cca250c3f3231618c495f44318fc60fd42058407131207e44dd88270862214434384a10bce51cc11583e490a30fd4203930f0d820f943508e4f0c624784115947288631a248c98183073e462c1f285370d4210c48f048278e1218e45ed86892326060c1d1918b0a8e4e340f947db87e626e20f0c7e30cfa0d540f086990a3e2624988840d08160f9c1f9882710a228d451f87db037a341a428c3cb10a22f84a168ac090a33314414c1090f4e466a413ca0f0ca62a520f0c7e30cfa0d54428868f104e232c41481e110fe00641088011042621f48e785f107ea235c04c92110e1121fe2ce868f1dfe0fd45978b2d0be248f45ba87091656193424c41e18cfa154400d8021002621fc7218299239e17c41fa81e111b2026438480751d05232e2ce868f0fc619f41f994cf0d7a3bfc2058537004a004c2098989118f1364332816290530d5442881d30d1e19f42a888290cca196c19b85f10e12213c5ba88cf11961264463484f803600940c38e4290530d5441387e31312103420583e7109d209e414882713dd21463f1867d06aa467490e89890a464c4420583e707e621444148827146a283c3ed8a39296206f43158635132a28f2428c7e306aa19f48ce898908160fcc90e9311081a0f9c2f88cdd0e12213c4288b2c909f17c466e8709109e2f64428c3ab2685213e1e5942d0be21c24428884f157e52c41d593491ffa345c7f647938cae052c6e583a90f252f461f983a291b7147c34c45df8cfa148c2ef869891a3147c464cb750d31197e83d826b20c912661c2823d074e0c8451b907086ab1f8c1b188e311be2044599835517a212644dd947b07e62f6c8e48be289330d8c1aa8bd111be1f8c471881116662f8c1f6869f037a4b2c1e791c90e2a2f6c3ac83f307860c7c8d443558cbe1f8c1b188df11c62044599835518064e843d3810909322ffc07d92cd17c512660848be3259612ac4dd43558fc614841aa816123961374566853717f612645ff863509524a9435f914517de100c1c14499836a1f8c07d846b119218ac24c849b0f0623360ea87a72851232635d8be317de0f540fd92b11375197e3f1836311be238c4088b331192199c0b0865f23c23d5c5f183e707e61a7c0de8bdb220a1c5408487a70aaa138428b877b17ea465c2548bfb08d62ffa464c36311be238c6018be30fc6204459983ed037a341c9d081730f4e2f6c08483f32316076431a80fb17fd14b60fd93c686c71f8c33e922323b60d8c7c588cf10fa50d41f681bd0e12232429686651a0e236a296c02304220854a1888c726aa14b446548c982da05cc71c88ca86c71f8c33e91db2446149c00d85771ade36a443f88d107da093c466816d286a06f4384823d06c6199468388dc86c7233446888c907ca0d8a7c5c9ef1b353bfe33e901125ae1af2761c67d29624c226ffd0671aff3dbc181908c957b106c88d4a378aa20c04a6f930486c70c841e79073066e46ec761864d1f42407c1b190868d3708f451b448f8d36123c55e4d2f8a3237fa0cdc17103351d261ec944687231d241c84bcfa35e4a0a565c1f103de142c2a3930e946f0fa483a49ed804200940e28ac48fb728cc0b98a0e8edf167433485750bed1dae03792348d37051434d46fb828a06ec1e69234833347040cc46e183f228da366c51900de0c6c079811b0dda1eb42aa469b828e2f3a32cc1b502de47fa2c7c65b23c1123e0a58145159510ae02a844f00f24c6c2eb4231868e5252028d4ff04620aac0288fd08467122477f4051846608c41559001091e08c415b82ab054616b40289159047253a41b38efb1ffa40247c68ffb0b1e192402882a30b5a08e419f913904a212248a2929126ee1dac22484c31d2e043432c818f00fa1b7c3ed423384620aaca7f8fd1046608c415590030856123c11882b705561854a7382a30b4245640188591009217b4a74833f06ce3ff47c690091ff6063c26281350c2e4ffa215c23304620aac2158e97054632f4801442ba9fe08c41558fd08467123c20c8231056e0aaca7f82a304661124227842b1fa201346e183731df63a5c09680e501be122c00a801d012a05a40d291be885708c41558f8d04620aaca7f8fd10466113c247859104620adc1558615085653d48048efb1d2e454c096825104f653ac7ef84790b6a456c3b687c50ba110ae247823105560dd4804823105563ff42478367085517563e594f9084910ae2628233089e164411882b70556185477d8e972a023fea119c48f04620adc15594ff054608cc7e88efb0092454ca74833f06e640242158f8c8b9f05ec8f94233846253fc1198031056e0aac7e88e9704f61a6c1818fde846708c415594ff0b9e16d47e88fdf04f63ff41198e968b9f0944247859104620adc15594ff0546173c7e88efb0d36012474b94e9201227b42ea8f8d0f7e0dcc37045cf8b2208c418185cf0f7e1f143b386df084211e41288231055653fc7e88fdf0ed609ec0868d2f1d2d173e12885ce8d370a8c7e88efb1ea6010ca8245cf8b22174a247c2310556))))) (q (q (q (ReplayFast.packedGroup 6 0x476c449810b01f6528a02dc4c3064607ec206806b0b9a0f9c00980251e62016c3b8816d0eae36a48ee887702d20f7c0ed869f1cb10c8e0fd8013004a4c24349840d17de0ddc0b4405b887e0e142bb801b011609340358511097207ec2078f3124a61dc43b987790cea17649118655081a508c22b83cb0076107c34f87570cf219dc3b183c9078a0f0c236846f06460e2c1c7879d20ca0bc402d453d8a4e1a048ea86530df6479a218c527253e142c21844c7837a06ec42444af898e2504257893d0a2e219c3be888f0a7a4a642aa92830f52242c8d593d123a9131e4a284c70a7b07d42aa888f0f4e0424941890b0a7a34fa4a2c517096624f2263c4c70f13223c3bec1771661131e23585550f4e04243c49283195634fc485447f8972106c28987890efa1e2c23f86a9098d24b60bb8da8922b0c847da48c78826004c012851f0a96231c8df48f98a3e199426e41d783ae251244cc6650be920ee1ef92f68beb14845fa41d783ae259a1b1cf951b120d141a7904e83af075c1b18013004a05a41b181d70ade15f433885f5122a1a0444c9223107522f61409468913317d448a81d70ade15f41b1867111f2259432b814b1f7a0eb445e917712ae372c2ec886d8f522de2406c671241117d67f881d790da24b42fa889903ae0f541b1896512d2154469f883b07da50b20ebc5f5113224b448a83eb10da0d8c0b981bb03ae04243d38fce8beb21b449681bb06c62594009857d004a15bc801880d1c86245419e83d5207e20ec0b2814702e2141492486550e161a4c1bf83810e020f7c11a8bd30bea255a81fd1db12d1390e2a9892d06c6259443686811a7e390c41d8523028e255c804cb79200b1ea48d59248a00723641fa8968a00307e4a2c4ff980ea3a421b1c51f06c6199490e896886c724b41b189689fe71a047214363804a15f419d88f9079e0d8c7cd891506423fcc44c83f507d2434a7f9d1c912290d8e28f8ff1122a1a04721836311313fc649688f91fe225a48ed91c911313fc643688f910760ea484d892c9c87154c0c18e4286c724b41b187bb10750d8e49689690aa215f40128cc10a4e50d469f8655117a245419e849911f20f7c1b1937310d93f3e9d089648a77150429d850c9e63145c9054f1f9e3e0aec157908e9e3f3cc41528f1e9f1b181c9c14f8b87a24eda7abd35b27ed3b961ef81da9d574cc4a334ea3825e0392737c0c7274235943d4852b0efe39ba74cc62322593a562d5941c9cef101c20681251ccf07949c94bdda3561d1a264c46b0ec62f720ccc51303321322728ce6705c935ce0888e769a2f3a5474c83bb1d39114e289843f083611ac2299229092d301e75186a91d49301634991b10c8930060fc840c97ff488490a49bb874e26ea5f6c28317da0a325fec255217502be2a48485015d2fde30a927697eb058426e4be382c2536a5f0c7eb01952f763be848297b31a0494e4bd38a36466259ac3f7231528e62359285018a4ac43be8a38966708441078284965f07940834b2d83d22cae8aa9448959f0314a694a958c824a52521c6410d3128e63568482937b06d428249bba07e094c85648e7829a4a1a04ec1b50139239613f8d0490ff100420547d3a03a0d3c83846fb82f645fc1d046d58c9a440a329c17b0ff206ba26dc0f125be4954a1e443d8cfe176c34c41e186ea4d4a0edc1e10ca6301c47388e50df610f494f927f0be21a0433f867b17ba076c32285a30b06186c26d8bf70fa62de226dc50b2212024436a912883b707846038653087a4a7c340867f0be249fc0ed84d58b5651ca0edc62b03c2239c472843d180e194c94f867f0cf61bec59a868117ba05cc2c1862f18020fbc07d849b03b510f60f086fb166a1f8c3298c070a4e1c2426a926523ce173432a91d117ee145c2aa87a70f5604243ba843d03f62b3c4de81b500e6136c07781d4887b145c340817b0a4e4754885813f00d64a1c9058455180a300421e84bb0a9e143226ac1e117ba21fc56789bb027e078437d8b35036a19540b987e3180e194c9438c050cca13545e983d9254e1c1c8d581090f52075c2aa83e70a2e102c5fb81a30bde2f5a4ddc1e10df62cd40b98c070fa606d49d08555180a138c28b8bf7239e465ca288bfd0966300472889bc8fa707843e98b3490ff078460386930bde2fdc28b8bdd0df62cd42aa87d38f4e04249418be48df7078447288e70fc6194c603852702ee07dc5f291dd035e01043e98bdd0df61c2429c823d10fe488c33d936728aa2f4ca6a89bd06363f7a43fc13f17ca19548bf945517a605845678c0503760f542888b768df74a7c93f85f10cfe370ca39465383c2301c37d8a4317a626ec34091d117ee28e43848075233e30145678519028e4a1c32a86ab10fe194c0b792a7147b1bfc0ca4a398d021f8c93f919f0caa2b3c4c48c05081a2f941e58d5493771f8c5ee8171159e26ec1d5870924fe17c432a866513123014206814706ea497c5f549bb959e2f740b889bb0e1249fc32a8665244a30124ddcbdd147226244dd4a398cca1a4c2f7914317ed26ee5ee823d04a235cc4dd8d711fc601d4982852317ed1bee0f08a43180e28e43848a3d075a47445fb8075159e1bec5f24a3d875a2f74567909b17c928e62f88a430a322b3c51c81bb17c928e69239261180a2f7428f922e946b3b1475a82531d5521fe3f1868107e2) (ReplayFast.packedGroup 6 0xfd40c34197a5c2040a085c1bb2336030c1e8934a8207016c081407f80b601fc081c84510ee466c69587a9120646ac9248413027e051c47c897080ff040c02d8013004a008400d824d070e042c40d8871032e01fc0b884d9098e2124a3b8d06832f040c085805b1036093480087bb1091042e02d8103070e15f4012819702160cec248410b8206075c02d824d070e065c1f990010376004c01281650042006c085840707960f7c46584af09b60fb408c889c89b715ec01082a10f7622740a382911f5112be2bd80210542207c237c3ed01f60a447b64387802600941b191a102c5065e0dd805b020609340cb883f09b220bc40f817307d6341a0cbc05b020609340cb814709b220a49ae419780b6040c126846f002600940b285190afa0cf40dd81971f1e07e41ea81cd0e0e0424329867526b9065e02d8103049a004c01281650a3212bc924891902e21c1c38581090e024d740cb83f503f20e1c7c944af80b6040c126846f002600940b285190af6008426d82a10cee23ac1f48171095e027444183f503f23e4a257c3bb095d19de012857d067a06ec1ea8675802615bc5bb865507021a4c1bf83df0be208d2329c8eb25ea220a26dc5770036093a26cc3f511b112be7ce83891f4d11be02d810308de0cfc012857d0676004c0b18363092215ec0108577003620bc41f881b06420534150824f1f563e941768f9e88df040c19f80250afa0cec02d801302c60d8c2488d1d1a5611ba248c67d0afa15bc1f9880d073d11be012857d067e0cec0098021003601fc22bc3a906423eca1b1c67d0aa2104c28f84d90a6e1af498783f3109d093633e8413002600943f887f30a3206ec1b1930f0a6e09343ff8163248e3524407424da3420934407440fa3561ea48cd43638fe21eec3fb432386c63e541a383511f2d040e02d883710ce104c191919b1a56147c3d488f3235619940814323929209360a39005233504660a391ad2741040e9e884dc80b7016c191810323b6205c191810303ee476c012857d02320e1419e805b03ae15ec010857700360a8412781050c7603cc1268f51060a3d3a126cf731ef20e247b341038232040c1268323070a0f2620084068207016c12684c70036008408183230232149c0eb8d9b0cfa36a40b694350bde101c20683e7033e0f243fb884910f60f54079831b1edd0f2694183c9081e202c218c51710a1103e20980f124ae341c9b8871b08ae25621e4d2df10d1093602d80130792103c6cd8431049a0f941bb8527286a17bc955424d80260f2421894e900b6008406f840f1b520c8c6cd801b0206046420181a1202218f42bd8021053a00942be8385067a006c5f683e9049910c62078da90cfa0c8c1e48527082615f42b783df0ce210c4201819f0d7a115e29b84d888630c8c00d805b0042040c08c81d707be00942be8385067a10c43fb8883064203cc7aa4431803615dc1c2824f250647243ff80f12942126a207c3c9064604641c2805b03ae103c43f441f8bde025a207c57d0af61a9434f840f0796008401281c5098e0e1419e856f0806107c1ef867112060c8470b83c31c2a2b143ae87990a9646bc23592831129107e009857b00420a7406f94e903b63c7c81a902b05523c2a1e4c32324121a4c02d841f08060f2220fc32319821a7c08c840f0796131c012857d070a0cf420f83df12060c841e190cf21ba1d741af870f235e07349418848883f330401080250d260464207801b00b6040c2be8385067a004c2bd829d01be17c4321824d870a15dc00d824d002615bc11a909f03b6409c009856f046a0e142bb801b049a0e240ed8f1f20410d861a4841f06c2410220fc34906b24102207c3eb11450f262938013003617c42f78097035d0c8e0eb811900b620243c48527082610541f584db127a17bc25684691282219c03592c28233016c29381d70042006c08c8809121634fc7f9888f020608042484119823251b4a1a891e8233016c29380130afa009400d811907920c8c0bd868123a2479c1cf809706760dc40d643238aee006c458824d06450f26010801b03ee05dc08281f08647200c0eb8013004a008400d81031c0a0fb40788f771eca4954130825b2755046602d81d700260094010801b07ce0c8c40181190a1605dc8e78e0509b6243a08cc05b0646200c45883e703ae004c012802100360f2404b84ad122203cc18d811900fd0f262938013004a008400d81af03ee381426d890f0bde360a191c527002615dc00d817b0d0247448f3809704961bec0d6405b83ae12bc02d843128f60f9c0fd8013004a00842bb801b096614f4487807f0a2e0c8c0b681771c0a0e3e94c92b4864736a448f405b83ae12bc0fd840b03ae12bc0fd841300260094010801b00b612cc21883231b3e226446e89711c1e33048ed865526e62272191c0130ade08dc191890310ae23dc8ed851710a2220a191c40d07960e142bb801b049a00942be833d06420c8c46289bb28a90c8e19083e7004a15f41c2833d0a4e476c6d4816d06460e3c24c884c871f02747e9835b20150c8e012857d070a0cf424c887a80b7075c257805b0376131c8ed887680b70f9c0eb84af03f6149c02d928b035e06a40b6813f064621dc45183d501390c8e2618013004a07ec0d4816919820ddc206405b83ae12bc1c281fb004215dc00d808b011a093402d88bb12ba)) (q (ReplayFast.packedGroup 6 0x1140278cbf1a8e015c12b882f822a374203dc7270f3e1c9436f82550976012c6c48de508c652ac65f8449005e015c03d882f031232c46a34d898b6a17426c1cd8304aa12ec2cc85931bc2379c1568cf127160aec6e84d83a91a00a40178039197e351c68eccd91ad533fe19f8343281e375267ecddd05ea3742672c03f097a130405493c299b312ec2608cd183460592658c4bb09824f2a655cd57031e33425fecd53031e33325fbccbb031e35125facd4b031e330a279c4f109e5095e12b802f06b6063c658948c97a70a9c7a34b7796ee2f4c78b82b51e5d2f4e16582b721192dde79b90930566431a152c2a505760b0c154902c854b2ddc78682a51e492dde15582bd1e092cc615d82c31b392b2e2d19444958b006c01081008a27144c8f847138e264b2a1a6c65716210d261a6904106910d8600b801d02010d361a683609487167433743fd87f24ea41fe4a35a21a0fe240fc21d103e43ca412c47d10491e863d094be937702a4091849f00ca04120c0c1f9030125ce0189374904b00f4412496d805633fa4b4c3f51595259e0bd94e092cb1a2481449638cfa4c2a078c0f1287d24462608910884b1664212435386a633624aec1232675256e08f939492b314549f649578b2a3faa4a2c043209924f616f8cfc817302e49d747ef8a961fba494c4ab00b5249e18c87e2923745442b9938292334e2421a491189fe38d2487c0db279d241e1b9804d02c5109601e842491f319046cd48f79f0e093c033915491d709fc3fc48e38cfe170c98448dd8ad215d433f85e1119b236c33848cb837a4b2c462c3ed247d22ee37586ed02121eb4a1548a3836a4cba44ac03f255121fe14883171fd121a652a814715b9213e823884585d6076a41cc03f015a04b406f482f831e01ea0f0c1e129c920962cc92b90439207e2c99100902f0af41618ef68cbf538c40b865f1f99205e12e825b146910b62a5842c8cbf099c7f1426584ca197c889827504e63aea32fc2651d6a419413b907a84cb197c132825d04be3b5a132c65f1d8a099485d465f84b6098c1308ecc84b3197c12c8fd904b6098c81b465f902e197c133826f20d5205e80e901b04ea408a12cc25304b22ff2406c5932701202e24984b4900f201c17c82f71ddd201e78a82ff1dd1200e80d903b061e3d723ffc7ff1fce0bcc7ee47ff85f20bb47fb47fb86863f423f9cfe51ffe0be480b479d8116461a3c4c52703ee4a2a34dc169004e05e43eb44dd879a0faca2344c784921a6a257c0130036025401080e1106e25044338809238e24f2241d39902c6137a240c413002600940b1939909b9071e24a87850efe11ac20d94dd1c4e071c24041d9895e1fea0ebc1b503b1016e24181d700b624e426c8922811b023489441d780b6222c0eb805b098e1e24241879d124612cc49c901127ea249c1f389070a2e4a64a44479d8966016c0eb862b0f391fc60a293f120f11e7649489270d87145c24a878325d1120e263805b03ae1e74241888b127219f494087a723362de441989270bde4c22241c4c70f12120c02d89228907075c3ce805b1252217c36181f7106614648cd87a923561dfc2ec848312620e1c49c46c380b61b0c49c448388d603140a393ed09061abc0e8479d80b6201a3c4c789098d1e662f891c48f1312c402d81d7095a249c42f880716f21eac3ba87a90fd246ac28b843f0826105c3c488330f3219543ce813f250e24c444c854b11de0f6490681d117ee1ac23cecb790f561dd428b879d241617346cd89388f3b149c0358073035a22d4285929e8f331a4c93f85cd27f222d23c4cb790f561dd428b818900e2231c90589310b9a051c8e292868efb0f9c95a47798f52051c9a647738a96352233ac16f036a4b9a263c05b1269040e0da80f109364fec466405b80b621d408187730cea210c263881512e613643dd88a0898f104c20b85190216466ca2b88e30f52258c31291ab0a96131c24946758ee6016c43a83d503761a7c08181d70026008400d867512c625cc3bc881501c2041491380c501e6339495187068ef312cc26c895b1142145c3bc477380b621d41ea81bb0206075c4b6851112e61dcc3bc88a103ee0fd4a3d86c28ef315543d381092506246c2968689250220523b9c96d10ea0464421447f88d611fa3b8c3f508151b0e010801b0d851bee1fa8dd28d870fd40828aca8cf308f418b905c8cef149469d44af895e209233ac54b1b1d136e25e84150a4234ea263c0bd17e5065e1fb86c28207016c4a6407f87ee464c0c1948a80b7004c2bd80210036016c03f810d020619f40cb8837098e0a8408287bb111e136c33a92c507ee025474146758aee006c127867489b701c426d8523127919d62f8810d0026006c8e7941489b7104c20a806b00e2507c49e44c7906e075c8cd87b30dde22e4037824d81e650120cbc1d700fe043402d80130042006c0cb8095098e20e4126882500e604140798e84849b093403f810d00b6004c00d8197012a136c08144c780b601fc0818197049a131c08680130036025426dc57709b6194e1278d7a89b719f42be802507e60e7c19d840706d649fa263c67d021a004c00d809503ae008425781050aee006c125857d004a2f4419e80f31d123a0474383890d9a22c2126c05b020619f427c8a43049912be038806f1175124697787a6849b009400d93f50d82) (ReplayFast.packedGroup 6 0x99c0028dd90572085c25d806b051a1c2405182e3089e0ab46f04007889e3222002cd6b1ba20014003812b00720a8c15e80e5091a379a01cc2571a8e00e4095807b1b4e00fc030826703160864393879f01a203b46818de481db099c2eb40d184ae351c01c818b04ce0864391875100f6369c030803f0256013e224809503120eda003c0051ba2085c25d8cbf009e001c6f2828d0146032e224844f25423782051c02f0316099c10c87250dbe01ec6d38d95014637ac9c68d18809f0af40278de6814701540898078800f03b40038d4706ee37bc02786a91bcd001e65f807b1b4e170c076821109fe13c409f818f035a001c0898d191376013c6f38a7b0b3a1aa46f7404f85c212347514007825e25e41ef8204800b374413380ed031601ec6d384bb19e200d415d82190e3a1c9438286e70dbe03441b88cbf022a0ecc22480051bc2167ca558433009e11e46a380cf031e000c03b4005806a062c10c87250dbe1db437387230dee1c7438280ed000e063c03b8003000a033c20d8150800f0f2c25b8d4701960ddc1b48def1baa001c3d886431bcd001e225844d0836033c0018007014601dca4a81cd031a0e2c36c43b3822a504c03e80791a32063c0028d4706ee0da46f78dd5292a0e148c243718b86374467882bb0422085c25f84bd04fe1c2474c82e681a333c401a818b1ba2099c15d82190e461d4406883b6840f011425d9231087211e42d28de70aae1742068cde51ba2099c07682170976130427d84fd09e206240688cbf051a063c6a3837702ca1a5c0278de108d206fe2278bb681a30624678807b1b4e08442a1853f097a130403080d1037e37840228027017604942309274837f163467880350316099c15d82190e4e1e7c392876d0f62379c31f820681a3095c6a381890b1a00d40c5826705760864393879f0e4a1b9c076807b1b4e051c8b38d19024a03440228de1098a37bc1b581bf040f35346f541bf89fa13fc94d839f02ab079472a40d1806a062c13382bb04321c9437391671a3201ec6d38061042212f4260802724ea027c22480d11b2a37ac230863f1bc211f46f340ed831601ec6d384bb09fa13c41b88d4702aa32fc0df8dd104ce0ecc0768697186e051c56d40ed86e2351c01c81bf1ad63744133818b042e01ec6d38155197e0ecc6f2948f0e4a1db438e858d086a06240308211040e12f425d84c11596379c15e85bb007e3394095802715863464247809f0892035c076918d08463782076c1470282262c2548ad701da215436245bb9596165a1d9c4bb04fe2e2c0a38aaa837f055465f83711a8e00e40c5807b1b4e12ec6e88267037e118c09e8de1070a166410f87230ea20eca0dfc3711ba2099c6a38039031637940df948e886b0dc46a380391ba2099c0c58de5291e1c7403d8da702aa32fc0308211042e081c25e84bb098222ac5c585b91596379c15e870905ce035401f8ce51352009c04b8d191556027c2548143086a2e222dcc4fd09e21a5c5c6443581da1b120aac3711a8e062c03d8da7042212fc25e84bb09fe13c4035826d031e06b450f8a5102aa37bca4984c50e4a378436f85b90b86167c6e882330b0616ec6788115057601f451884490c3e10d22ddcdd1042e379c15e82e7146108ce02582328b7313f4278869714a505560c584f106e213fc03581ad1a8e063c1368a1f007201ec6d382171596379c9f087250dbe16e467885bb1a3201540aa80768b7701ac10885410a7e26ec30984bf097a12ec1468b23148516e65658de7042e02f4164859785ce076a1b8c18b0976059c0c484c102d2010465f826d009e37842cc823b19e200d410f81bf8e461d441db418b867e0d6c1ae83431a8e37bc6ea818b1bca09bc11d8cf1098245941b88de1037e32fa11dc04728bd06fe5658de70316379422782c91049062e2ce944480f708ec03d833f122233fa03dc2550976360c39286df00f616642c985970b1a37846f38def1bca0ab42318cf1197e00d402b882f00f201dc224818f0782351a03dc07b0712375425f838509820cf20aac1131ba101ee03d8cf11b061c743948cfd04aa06fc65f8cad0b6e37ac0c581551a31062e091818b23f106fe6e882f71a32256c0c5c1e51ad5055617b8dd080f7085c12a8cfd1b061c7439487050e4a01ec6f0803d037e081c39186f702aa062c6ea84bf098253ec12a917b1b050dc625d84c100820dc40b4418b847612ec26084fd09fe0c7c1c483a10316351c020851b82ca13be0d18d6a83230104a2f418b8796130409f81c91c122b420aacdd91ad601ac208876d097e12dc260840304ae351c369851b067a37bc1c2915b098a0b14062815502a6062c0c88005047e49a42dd85b909de1ddc22a89568da708ec27e84ff07423754a0d81350d9e01648bc8d188a3712fc260836b06750b1625d84c50262203a12bc4bb0982010466841bf9b0601ec6f0803d0e4a1b7c38e87050e5233f41f38255047612dc25d8cbf00ae20bc12b807700f2351c0c4851b031a112c16283cb02ce0ddc1b48def1baa0e241188ded047e06fc2dc86d30eba1a7c1e242c5817a085c6ec82c505c63382065c4bb0196034c05080a708fa1e0468c8129101d01ee39286df00f633c46c487270f3e095425d8d8f197e118c2308de50fca16d48c88dee9b1f00d412a84bb0982015c417825700ee351c0c481649b13))) (q (q (ReplayFast.packedGroup 6 0x37bc6eb86971baa131413a87cb178a456c11180c7180500ee6f280cb1bc2162c0028d85009e010c00082db29d237bc11d837306ce06446eb8d471baa0434262803b0ba908ee0028d85009e010c00082db29d237bc0658de1097613f4278823b1a8e375c34b84c504370d7c61b4191800a3614027804300020b6ca748def0196378425d83731a8e1314096880e819700146c2804f0976118437c404f809e375a051c47d12e5013e65f8001000a361427f84f10322351c0d6818f01463794065821b19e2012416d818b009e53a4525835f1bdd086e0028d850976086c15cd387095a1be210dcdd1197e045406580a31bca00146c280010322351c0c784f109fe06b413984fb1bc211a44b9844f08fa292c6f3835f159637ba065c0a3197e00146c280010322351c0c784f109fe06b46e88273097613f41ba8def0d2e2a3451684c50446378452093870df2062c67884870586379a051ccbf000a361400081911a8e063c27884ff035a374413984bb014633c4065827d1456086c1ba8def098a3784156c45f0df1086e6788001000a361429f853317021cac16e8de10926379c23e8a28832312ec260804d06e605a2065cda700ae00ac6e8811504e6063c03b86db019606346ea8345144d063625f84c10675032e6e88273000200146c2833f06ce289c6ea40a3800a36142d08cbf1ba209cc000804905b651fc11c915904fa0cfc1b38d471b4e37540c78a2707121d2c1d74001800a3614051800106f2032a0a8c38917a903b623c9386800300146c280a300020dbc065cdef0d563762016c3db03b500066a3818d0002375c0658dd1000a3614107818f197e339413d81511a3100060c6825101da351c6ea81351bae028c19f802d1b4e0e241d7874b0e9a1ca438286f30656053c2af8001047d00b60c6825101da37546a38dd701460cfc0028d8504f632fc016814f0da21d4c1db418d9bb200146c2818d019503b60658dd9000a3614076818d927a0642076c0051b0a028c1118d471bb237546eb80cb09fe13c40ed83d101da0e246d3827b04fa32fc0d68de50316063c0278a6281db028c1288dd7067e0c9c382874b0761032e0c680051b0a032c6e88dd919e20afc10784bf097a375c10d82e9055a0ae412d80ec8573032c25d82ad08c637846eb818d19e2028c6ec80051b0a13f427f83711a8e072455b84c51bde0dbc15c8dd486e300146c280cb0086347215cc8e51b4e0e8428042ad800a361406580430976130428d8dd11bae379413a818d19e2376427e84f11a8e072434c8ab8843737440028d85197a1c2413a8de4831b032c6e88dd919e20afc05180051b0a13f4278822304f60a040c68d470392086c1b786971599086e6d38dd709fa13fc6ea83a107122afa0c6cda71bae00146c284fd09fe13c41bc836d0d2e37541d0838917b5032e6e88dd919e20afc05180051b0a032c068c22303b5032e6788cbf1ba204540658dd9057e028c0028d850976130427e84f1031a0ba41168dd704e6086c1bc80d10d2e35ac4d981fb02c9086e65f8dd11bae09cc6ec8cf1057e028c0028d8509fe13c46a381ad0392063c9dc40d19ba200146c2820f0c7a03446f582f91b4d034625f84bd01a106366e8870904e6375a065cdd11bb233c415f80a3000a3614065822d0fc5032e25d84c1019605940c64207824a49f20c6c0cb1ba2376467882bf014600146c2820f0a8614fc25e84c11a8e07246eb87e313fe088c0c78ab1197e35ac12d8da700c2009c04981250175032e6ec8cf10196351c0e48dd1057e028c0028d85041e12fc25e8dd70fc60ba41118ab104ea096c6f280ed9b4e03462e18e98819733c427780051b0a028c6e88dd9057e375c3f18223197e09cc39d40a3897e130419d80d10146375c6788dd51bb200146c284fd09fe0d041d080cb197e010c13d946e814737546ec80051b0a13f427f80490146375c1d0834101da09f4a3340ed800a3614024818d01d903460688cf11bb200146c292bd03231ab46f3418d997e37440028d85257a379c1608de5009e062c5e68227288a1abc6f7418b897613ec278846909124e1a051cdd11bb200146c28049041e22f46728d190146375c076827b02a30bdc6d340ed9ba2379413a80051b0a45342dc40d1897e130419d8dd51bb200146c280bd01a232fc021946f04f6369c6eb8389068237640c88d4703922b42068c4bf09820cec6ea8dd90146032e0358dd9000a361427f84f11bae032c6a381ad0392063c4fc40cb897613049ef40a38682375a03dc5bd01d9013e25d80ca8073131423e8bf8800b375c10b807b1b4e08440c580051bb2374415c82670072170c02787230ea2034468c82ff1bd6028c076c4bf097a166c96340d18b8612ec8c29151070a09fc1d78cbf0312063c6a38d6b19620b8c4c4404f9ba2099c0028dd90572062c10c821b009e164c6f340399ba200146ec82b9042e00e4051c2e503b500e601c8d6a809f12ec01e80351bc20ab46784039807232fc6e88267031600146ec82b91bca163410d87270f3e1f440278461040d013e01c8cbf1ba200146ec82b91bca085c6f0804f05c6076a027c07b1b4e01846e88267031600146ec82b90b1a086c3918751007e04ac66c8d47009e3744133818b000a376415c858d04361c943b6807b1b4e084425f84bd27aa255c6f58def0b8a4b2201ccde51ba2) (ReplayFast.packedGroup 6 0x4e32051c20f097e12f425d837f1c9234942d585c5271a160c128827d044609ec3018e41295e33345fe8e45022a028c4bc8e3f09661be2193c329064e392494d8d24865334a494d8e52864f0c9c94d82571af90c9e69c80d106010a5610383bd063e13f427f83a105da0bc46db82939b7634546b38257880645e2076c2571b1a084410382a9067e12fc25e84bb05e60a4c1788d511c4638cc690813506ea17149c6929b1c6e08ac13e822304f60e142c18e2b295e3324a4a86030b121d1471781510fa218640768e28843715049d64207840e086c12bc2ed1b61086e10382a9014a0cfc10d8d511b1a00cc09a8d130ab60a5210dc2071aa2085c103831f05520294019813504360bcc1948e32843704d401982a9014a082c19f8353065a0c9c2b28561052a1cbc363821b044608a471194e91c6d086e1c28053048d081e18f82a9014a082c19f820704361c740278257006604d41948353065a0c9c2b28561070a0e2414a872f0d8e014c01d833b8b8a093a194c20b0e861d0439894a5052a17e42b182ed0d9e014c1628db71b02371416e81da858b12fc25e82110b8a092c2c1822b0702168c6ce4257867e0aa4052820704361c7402784bf097a354c6a1820f06ea095c3a08731294a0a546ae85f905da169c6a285c50b05095e6b18649067e37b41948d45070a4a6c1788d0a84371cb4382829505e215841768329065a0e1409a8d0b25363512103c2f30552029419f8d611c9204d41038da1009e1c743968705052a158419642078552029425f84bd041e0dd473a83530e8a1d043cf8731294a0a5473685f90ab2157417685a70b0637242e18e6900db09d42e8404f806a099c10c403b9b6e37341ba8d80800b168400084fd09fe00ec002804f04fa088c036915917ce0db46fd8df31b560acc1dd8bd480db37dc25d84fd09fe13c40d6821b1a962fd41b384c51b560e8452d404f800a00ec00080a50b42082c02782a3046a013427884ff035a165401b8411067e12ec6618df70436352c0c78367098a28ac6f981350f96525c4ab86f100da1b12027c005007600042d08207009e08d402684f109fe06b425d8df71a962fd489b404f841e01ec2ca8411014a082c25f84bd05ba37ec705860104360db46f983bb0c92013c14a421b9bee37ec25d84ff09e206b46a58bf5098a072450342078076001405e8533083214fc24984bb09fe13c410381ad1a9637dc7038bf529dd081e01d8005040e02f4a5a42078b4213fc2788235009a06b401c8d4b02a302f429984190a7e124c25d84c5147e2fe40c7847d1c5d00e605e8533083214fc24984bb19b600e465940058076106405e85a1000214fc25d85330552054424982070436336c23e8005046a2fe402684c51965001666d847d017a14cc20c853f09260ba4a5a83df000a32ca10dc0bd00020aa42ca84bb09fe13c408a821b05d252d41ef81ad04ae09cc1628d5d098a063c51542c5855200dc052847d0bfe450212bc0bd0a66106429f84931c5e354423e8005898a001210dc0bd0a66106429f8493097608d4384804d04e6354401c8e2e840f000411181918552076a0a8c001055200ec10784bb09fe13c403d819104fa088c1038151027e13140d68a3f05da2fda0a8c27d000205441b98d61060a35120a8c00105520bcc111827d000213f427f8d611c9237245f3836d1c3e0eec0a842079c660c146d84191841e01ec000821b00760004107807b0322081c1b6823b85e63582103c03b041e01ec00081910552081c11d8595082202942d0820f097e12f427e84ff05e6392470f83bb0c92095c2fc85830b860e846e483891721095e179820b052a0bc439782ed1a721ee46e485b122a108ee10785a1097e12f4139825b196632ec02685c31d3208d2103c37305ba354465982730e1106461548655097613fc278813f098a06b40c882dd0e12086c13989891969064627884ff027e06b425d837f032207241778ab7140e081c10dc2f31c65081e25d82731956096c1d58cbb072a2b8a0c8c4f109fe06b425d8e23199a2ff41398a2a831b0624103403b8c8600ea065c10d0222025c02e8d0a809f1cbc3dc85b11d3100ee01d8cbd017a0ba201dc281197a106405e853f097614cc1b9836705ba0f7c249803b009e384470e8d4f1b5e37cc23e84c504b62eea027c4fd09fe00ec1d080bd0a66106429f84930502013c2628d511a96357423e8d4504b60e245ca404f817a14cc20c853f092612ec6468281097613f427f847d1c0e38bc01d83a11b8a096c1c48b9680770a04682400589763232000c4bb000a3614000804f007632f445e846305b60b741ba837306ce37846788de71bde375c6a38dd50b2a53ca01dc0051b0a0004027821b1bde06440658de1007606341b98d47058a35aa01dc0051b0a000410d8de51bae374413a84f109fa1a5c01d8cf10196378429f85330b4e379c24982c308fa2ef41138bfa831b00146c28001009e086c6f78dd709e213f434b803b19e2032c6f080430a7e14cc11c82dd1bce124c0c6847d1baa0d1c616421b897e12ec27e84f10b560dd411d4191800a361425f84bb09fa13c40c8821b1bde16ac11dc6990cdd086e0658de1009e35ac12b8d47098a19540c884bb09fa13c46eb86970435064602780011ba200ec6788d6b04ae351c0658de11bca162c0028d85097613f4278837506ce)) (q (ReplayFast.packedGroup 6 0x456c0678da51662168c3038582848311f43218d9c84631b9c08880a1042612fc25e84bb0b3e160c3038b31019e11e4a5440a3807208c40518d988463099c1358e2a844303a41bd4151996e09cc6c640ed9b22099c711403981da02ec1108005000203b40c88251046205446668cdb19c60b3c1619139007233520a8c2210462001400080ed0322027c12884ff09e209cc71182cf227238dc0d68e2f1c520b0c0a8423186ea33341398e228443001400080ed013e09440278213044252441188cdf199209d466b8bb505fe32ba118c4bd0982010c9c842218322094413982770442072415f803306de3844715820d026a2ed41058d21046238a2110c2211c6d08c6050805522ce10443f542218d5e38ba105c4bb0559064610984bf097a181c2d3858281db170c076827304ee38aa076c5c301da335c13a8cc881db00140008043097a13041098061004e02cc2e180ed1a6209d469040ed8b86013c07682ff1cd103b6027827505fe38ca04fc09f0b86356c13a8d50813f0cfc0028001013e02ec65982731aa1027e1288213097e12f425d80a51a860aec13582691ab632cc5da85c308c6342c6ac80a10222166411087250dce033c14a807b8c0e4862027c07b009e354203dc005000233e40c883cb0392082c120809f000a000405e807b05d603b203dc21300f60e0c11885c51b0209ac6e04241857e027c052804f067e34848b386e50e424e2c6c6420b809e082a0c8c04f0322082e17b8d20832303b4151809f014a013c0028001067e12ec71182d71b1a34846d88e2f014204442e287a322221c9400a86e70496033c23c847d123238a204fc0050002084c306809f009e38ac6a884bf097a13040c88e2303924d24111822f045a160c2e28db104be0bdc69080b3004e01746648115130e04a46b84191859e4d2204fc4bf097a16f42d08582809f0014000804f05464d22027c04f000a000404f82cf03b5027e02780050002183410984bf097a027c2e28583045e4d2204fc04f000a00043068213097e12f40c88583045608bc2d0809f0e1106462de809f009e001400084fd09fe33e49a482230322090419381c905ee34c4149836f0742082a193c2f71a49090617b8d0a84172ab41c482f71a3d064604f8db71a8a345401981c922ce453c69b409f84b609d46e0407d9c76355c5cf8d28809f001400082130c1a027c1c1807d01da02f417582310b8a0a8c052833f098233e470483850482013c39286e703220bdc8b38db7039235120c8c7c71a61027e04f825104b609cc1338d8119d232da04fc005000203b41ef809f032212fc3068213097a082c14285bd064d082e076800500020b5c1ef809f070206443068213097e12f42e2820b0b060ca42d78541097613f435e863b094e2462194c60d042612f425f85c5064f179c2c142ef8b8a0b161258297802a44420c8c4fd09e21a545d7409f800a00040768cf907be0b5c15180a50c1a084c19f836b00fa027c14282590322090668882f71b01064627e84ff0742000467c804f0e4a1b9c0c880a10222033c5c9824105ee36ba120c47909760e246e2847d1b7e44442d4800d22ad064627e84ff0742347c68a83891725027e0028001042618341b580ed19f20b5c15180a5067e12fc25e85c50b0644442c285a9002a027c125824f04a20e140c8804f0e3a1c141208d1f1a1634d4696813508fa0cac2b08e02852b357423e8d5884830444000860d042612f425f85830b0a45d20c8c0a51a8634446ce8d8b1b2e044409a847d019e1b94374873f0fa20cac2b0861881db00149a4800080fb12fc25e92d2800b02f400280ed051e09040c84005800a03b41b382a9051e01f2149c4f109fa1a5c13a8ab8848318fc17440a5806a00cc6a140a384ea3632002c0a31a9e03b400282a9051e02f431f8206800b0a3c05282a9000a01f605e863f0b2d001625d84fd09e20dd47088e2100fa386400284c50d2e386c13a8bc50446300a03ec03309764e1c37c84790892090406786e50f821b741498cc704e6063c03e4293889212ec2318e1b04ea175a120c11508c2331a11dce37098a38a2076c0ed05e60bb46e4420b897e1304928406d8b6601b2076c0a305de12fc26082f31c3e494472940a381460eec076823b01460eec05e83cb051e0c7c0768e5d06fe0aa410585c505da3512105c231040f0ba40ed40ed87960aa4052828f017a0cfc0e48ac105c6088c557831b289e0a5c1ee40a3840e0ef40518217063e0dec07682f309fa13fc178820b073e0ca2105c207077a028c10b831f06f60e0415480ed04220bcc14780bd041609046be420b85e2081c1de80a3042e0c7c1bd8381055203b410882f3051e02f41058d39048317142cb8231897e12f4964420b8146085c18f837b080615040f283fd025207948fc40ed863e13f427f83a105da0bc414940a3814603b41768d8081db028c18f80ed05e63682076c21105520a3c05e80ed041601842cb86150c060b12105c28d271a0bc468840ed80f6165a051c0ed05e6028c14a40bb84f61fe2051c20f040e0ef418f82a9014a0a3c10580bd0a8614fc25e84c105e20c9c1c280a306ea0cb405d8d0b1a7234f401981350b8a08c43a08353045209021a9cd0b09fe13c412587f900a606b465786cb04e6063c411432d863e13f427f839f0a820cb46be840303ca0ff2196c2a901a2) (q (ReplayFast.packedGroup 6 0x2b6c57291fd069a0ea4868432995b60fcc344866d0312059c35086a309de21d4578887316220d3425e83cf075a0ca48de8ab907ca090c2f192bf044e0a3474c84610b5d13be1f986890cda06240b386a1237a062429483f30d1215042a88af116220d340a58fcb07da4fd4552863503062caa25ecb11069a35d225bc3ad1ff10cb619691e6892713e41969208890f4784330920e88d31a848088d9b12c6140a226c3ed1dcd028e86a90af05e60bfc051444ba79a191421ac59f0b3a46fa214c6230c8901f61f5807d23d9108e2a385370a3e467434c85bd0fb1067e2098da9033e35221eec6b708150ef62b485410a6e48e48df8017026e10a495943bb9eae2de21d9c00f012d0ec60fd817b23ed0e7615186188717465447b437186a617c441043538d422dd2196c59d0d310cae8ef93268653130c0b38fc3029a4c4a193d24902d652da15cc17b055b4d641cf42958a424602149c65718bd09060dd921b073a296a11dc0250026104c0b18d4884631cac2d5943a8443149c10ccb7517bd085e833820d861e4322105c2e3212a076a0e4c75f0f6506461728de303b5053e11382e305ca189c07040cb8306469a052c30f060a028e7b89475212d01f65e7875c80f7149c8f3404f8642433201dc69f03764eec1e24039801a4e8a019c1e502520802002c033014602f401d884500760cfc00280010072028c01980a500f6086438f8737226a34dc01980a5067e00e4051807b04321c94373804f000a000469c82fd00fa08840a7403b81460014000803b0196013c2a084fd0d76028c32281db07be06362f88c988197013c051807b067e00e401980a504321c9c3e8800500021c2416b86450e3e1cdc10980cb1cda0be46e28bb505fe34d2065c4bf097a12ec2c9818d019618642fc86a91cea1674a068668819712ec23c847d0196397a0c6c70907be17ec7018ab1018a0c72065c59f295101ee051804f000a000403d81db01960b5c32240cb814600cc0ed804f1b42001400080bd05d60bfc89a8d1080f700cc051807b009e032c01c8d9d03b606341ef854109fa1aec25f84bb0b3a19a42f88bb0831b1aa46d240cb817a211203dc033009e0014000807b0b86360417c8da0814700cc0028001166201b61518d228067013c002800100da00cc11180a3057e032c7248f8d05fe3492051c0d10067013c01c80a300da001400080330e120b4c322403389f613f415182bf019644e46a98e410b4e064471f8033046a172c021891b199a349408a842a829f0be417f8d1481970afc1618e4480db032c27880a306ea13f434b800500020b3c01c84bb00da44e45e2814f02a3169c11a800d0339053e6ae8e71098a396a036c0cb06ea12fc00280011c960b3c0518039009e0cfc0a78e651aba39b470e8e711c5e04d4324858900da1ef43e287290e0a1b7ca4a912f070a37143da827b1a6a336c0c7896c829f001400082cf1a45032e25d82b90586185427880a306ea13f434b84bf000a000472582cf0072013c05e853f0a66124c065847d1cbe395c70c8e630bf616cc2c3820d0c9223843cd40cb89e213f434b8bfa814700e40278005000202f419f853f097e13fc29984f10c86082c24980cb059e392c1ba8cbd035a053c161870904fa028c6b08cb31ab20a542fd818d0525028e27e84ff0742054466a8e191c52028c6df4151897611f45fc8a3b098a08ec0c78ce2829f13c427f81ad041612ec6ae8cdb1cb638747388e2f006613140c7949714561bc413e8a271b89032e05e85330c8614fc10584930072013c0a78cbd0546032c7228e3f08fa150427e86bb280d032e0a782810c86082c01c80cb052a072412084bb156e106c2338ab2819732f41518281008602f429986430a7e082c2498039009e05440e48d611aba35646a08591013e00dc3e687cf227a1b9c2108449019626bc06781250142342a0a7c0bd0a66190c29f820b092600e4027814f057e085c6598cd519b6072423e8150842f0afc321820b0072045410b8295039208c4120c6ad1cb508c625d81db04462adc4c3841b09662aca10bc2bf017a14cc321853f0416124c01c804f02a207246b08d5d031a35642c8809e831b00ac08a87cf0dce0be40678d45014209f42e191511a15054655a8223158d053e7228ccd1aa6392471f82c3022a00ac2c8847d013e1f343e7913d0dba1b9c3d880cf01a6000c0a380768147063c1c48a3280770b5c0ed40398072096c02782f91c6500e601c8251000a000425f8d450146085c0a782a3057e0b0c89c8db7007637146df8e4b0c0e169c6d7873d1b61053e05180390976053c37c820b1b82118413b8cba829f00e40a88dc50146085c6a28033009e372412880bd067e14fc2998dbf0926164423e809f0f9a1f3c89e86f50dce456c01d8dcd03920dbc8b380d3158e36bc68a8115045a053c65d818d1acd0546051800500020b4c0ed40a3807236041338db0813f17ec8c1403984a2013c0028001067e12ec04f80330072028c5da85c300f62cc40a8826704d233242318e2f0f4608c43928d391cbe1b9c050811108fa033a118c4bb08c60cfc2c987a30bf61c9c3e8861908fa38a20a8c5c300f62cc41288bb50976368468882310f9e36742fd82411b2e118c0a8424184820a4e2c8861880f7084c25f84bd00f508c608880a10066084c25f84bd0dce1db41188d970482) (ReplayFast.packedGroup 6 0x1a841c283370642151c80890d303e64a6c839838d219913be01c835303da0ae48e486a10cfa223444784ee84634d8c11841ef8aa234fc0f7435385720d4c0f644ef96ea4c220f7c1ef1d861adc8d443538d4223c4479822083db07b415c819f007206ec35086a3089a20dc41a84b709de29d41a9858289df113415c867d033e00e40dd8537096e032c53a44b78a22491a226c19f1a5600e21a9c51f087907b635082b90cfa067c01c83d503761a8c29b8a4911e623c408c8c1d0a3e07b421e8582869b46ac68d4349801a48ea15cc19f00720ae460f8d2b14ed0ae60cf803906921a8429b82950a424d6415c4349a97a307c64a8511243d0ae60cf803907c2252c29b86a1183e1a741a983490cd614dc35082950d120ae435b844a869335bc0bd86890d42150429b8551237e0d348ca83490b5a47aa1a9c33706a60f54a5e866d21ae307c1908c4886a70f540dd8295027e07343838757183e31241f491ec869b05ec14a9359074100e601c8c6b0072248c350892116ea19f460893090d321a4c530851f0caa505c63440cb8a3e07b201cc19f069a0f641a984b700721a8429b844d14d606d414a813f02b24a9ca188707188204249094039896e0d4c01c851d18e2062427f8c4107e64fd420584bd0c5618d40fe8c7d09621b0c63b4039896e0d4c35085372302067c1a684b70d424d6427789351266062427f8c410d120fcc25080cb073e101c5f4840b026e0f940fe8163120e035401c44ff869a0df40cf44fd9a5e1c043d5855489df14645d183ad0cb22d4c1fa80cb188205c446c8d7913a912de1a9819f069a0f64350867d0a3e13bc0c48145070e23240c4851f27d21a640088019031217c42f788b3013212dc49244ef8a6e19f428f81ed0d421a8c2a284fd09de13fc6cd929f0a623aac2808b75042a17a44598905047a0e9c0b983ef0fa60272280c41500b624a45628635094513fe33e851f0d4220c441988c889fb1a841fa91db1066404441891e089df1a84445888904422852226c54714d61bec5a94353869a067c1a9844d09f63202226c19f069a0d4c0a283d909f611345a8816f254e027438383e70212404433a863518f511361a6819f097a30fc1beca1d1a5d0d4e1a983658cae239a1a9c6a1190224c4497822114d10d3660b867d11da1a844778b752612291c0cf834d182a051c1a98b3907ea060480889bf0c6a304c3668b850f324a1a1a9c67d11da1a844778b752612291c0da816f06a640441f38d0686a718ac31a8c1301f6126c33a434d8cfa23b435088ef11a107b621a86610d21067e0f6819f13fa217c42e86a104422bc20cfc3650d42151c1a6837d066e067c37d844d084619f4293835310b24a7c24c884a889b216c8e4884888472b948e48aa4833f0d940f6834d06fa27ec504819f20220fd48e489f287bb1f9c602419f86ca067c1ee437d86ca0fcc0cf840a869b2b6c0f689f910ae214c1a9419f8d420df40cf885310ae088456d819f88460df41b291c9033e2b941f9868906fa0d940bd839f222a007400b84232392067c29b86a105720a5433681fb0a8e1bec4cb834d02021132234ce4f0495067e35085371982366c2ce8671033e13bc23485e910b113be29b836519821a846cd859d0ce2067c1f986b710b23b0a211c54706ca0df437d86a1108e21241108aa486fb07b41be89f303da27e4504842313f60c84350833706ca0fd480883cf1032206c5ba91e10c620fa486790d3074e0f944fa8493844e51ca211c4bd06c90df61b281ed13f2282433e881910361a8435181d3239207f44fd83f327ea46f42e285830926277488a8b75002e1a4c12585ab06f90d9657e81ed13fe219c43183538d4208820f7c67d0d42154419b92eb08463b0a0f6c36503da07bc33e83530d321a4c28f8655282e2bea1a9c36503da219c4318352809f0ea40274487952647245564365890e07b40f784ef15be470c577851f10be21741b244ef890e217c42e81ed03de4b5427d8aee890f07b40f7867d0d42121c1f993f5237a171427784bd07e6533c9fa867d0d4215444248b7508461a4c5518655282d13be0de83f3299e0f3c33e81890d3a0fb483187150eb217641e18dcb063e13f44ee849323d5121e0f781ed0d420cdc277848706420ea41fa83e9219d13f61c38870890f07b41fa90110d420cdc0f78859090e13ee32b941689df13bc6e5878b02121e4c8318a9889df13ec33e81890d4213bc1c388d0890f2b8c42d851f090d13ee42391c910b113be55191c915c507be56981ef0f762a5a0f7c1ed15aa214c42b85df0cfa0624350854707ea40448f08635030212f42498ad7131607cc366929b20b635ec55541818d4212f419b83f520224784351854703f206040f79311081251d490783e501b24e7a1b2c67d0d4223220f6cafd03da2b6a065c3f3019507b657881ed07522b949fa863506ca0ca225ed3f50c6a0d961f986890a8e1b840c19237097a07ca0f6c1ed07e61a242a383650dc2060c0f993f50c6a48dc25ed47d22290d9657883298f762a920f6caf10652146435085470a6e2b940b891c9154a0fd425e865509de07b427c836489df472455281710a3207e44cb85c1160614741b2d181027e1c0c1b244bd8a32062429b84bd03f2265c2e08b030a3a460409f8aa9233512f62a3853703da05f427c923886531a843368329066e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1552149c5450a0206ec350888106462cf209bc17f014600e40cf813702ce0a4a11dca112506291209bc04502fe0294051819f007206ec350813704760d4c14a91d70e0e042483c4295968e0d4c19b83d5009d08ee59f8c0d03760fac94187150eb252dca5c9350826f028c11d8a5304762cfc0528045014605fc29b82950476101c1f3819f00720f540dd86a10d3a2dec8878349027e1c54335813709be46ac3ac83dd0a3a1d1c3129333256d08ee052804502fe028c01c819f06a610949728748808b05fc0518039033e08ec0228353085210968228b4686a728648e48a5c808b14dc051835304760a540228a52852b009400984130905011611d817f06a60f940cf803907aa1a8429b829509ea13dc28e8b3f069219ac1f68b7b07ba04fc16e862509be10dc0058011008a47848f58bed048e190c2e543dd83761a8434e853716f6331409f871509be46ac3ac81cf078a02f414782e7041e4f9439591e11c9e50821a4c3d50692188c1f681bb0d3a14dc5bd8cc5027e1c5426f91ab0eb216b41dec1cf19de0f121a4c5690d4239842ce9473049209645c64295814608ec1a983e50072067c35086a30d3a14dc2a8918106920a8409b844b0d6618d41de86551cc20f7459f41378a6e1a848c080a30afe1a8c2a385450a8215448f7866b23c247ac91c91bf0d82003c09b86b50b7e110ca10843684770d4c1f286a102fe0cdc0518039033e1a7429b823b0a3e0a5410c8023041e084c41592390caa22041eec3d503760fb4662871523561fa40e786b1017a1854173429587aa06ec14a842906e10a5633e86a10d322dd42f8829511090dc61b88bde86a70f94350817f066e028c0cf803907aa06ec2a2869d02ce0a4c2808353084a10d450b8a1306e2053419083e923da3edc3ab86b707b910d61ea81bb028a115c217cb450cae1412212c42907aa06ec1b883ed05461a841ea86930ce2161431185a90b56191435b91c914b605340f68fb11f8e3f147cc826b007a45d21b8c6a10d3a2dd41b8882d07270e9c190839086a7151428081bb0d420d4c1f68393105629145ba869302e61a8433886230c8a18ac31a8a4f01f64bcc271885087270fb42a285010d4206ec34e8cc5285a1c5447d91ab0eb22dd40e783c5017a0a3c349939f0ce10d4e2a2850103761a844408b3d14220c8e5ba86930caa1412149c293167e0f545298c0d186e0ae61f5942c85271a8419b866d05720c8c1ea81bb09ba317c1498504864729745468321029a195c7dc42b98cda531450c814521663ee2110c32311f905fe05283f3299e02949fa86310a8a14041f986890d4214dc8f0822109f20614196817f230219b415c80a527ea1a848f083f30146101c727840b07ca188c11385af051a2464217813108c202520bfc0a527ea1a842a2850123c21a2411084f9065a05fc31a80a30a6e15440b383bd02c610d47308041051a02949fa86a10d1208840c2863107e60ae612591bc855b002c93942218a8a140415c822100720fb405293f50c6a151428082b904420d4c156862b072612c42124393833e1d240518a7d15121b0c54142ad814a0fcc34480a3033e00e43508537055a059c336839308530fb43a44393951a0fb41c942ad8a3a0ab48c043538572028c1a98038884b02941f986890d42237c34480a507e61a848de93f523c218c40518017001e092c23484071586089c1f243538f76294a110c221167d0ae605293f50d42478431883f30d12028c3518537019647444ee8b75222a46f43498017001e3a541258b23158604c42054231828a0eb43b542218072067c0518d2b1431028e05285470a8a1bec051868907e605ec9eb850106a5028e0cf803903761a741ea82b9014a088419086a1066e08c427f85470df60fa41e187570fce1d7438785030d46109435b8645014618541f286b105ba195490b8322884b067c01c81bb0d3a0f5415c80a504420c843508337046213fc2a386fb07d20f0c3af8503113e228435190d31c2a0f9429782a30852478431a85850c462dac86d846d08d61aa430c90dd0f9a19b473085a9227a130c821842521b110a621493268a07227c450832103761a747278b27074e0e461f4823d072113fe2a386fb0d42151433e8d9b0a4e4a7c2808b75052b126443c42218462151c37d86a1110a221c1108b468463151c37d83d503761a842a2869d0a6e01f425b85010462317c14a813f254e1c1c08481ed259a273407d838b8956316a118c69d00fa1a8419b85370cfa33046cd929f239e08c45ba890d09de20040fd82130cfa4a7c2938a3707161adc3ff8ffd0ff63fea277c71316f10e2e808947b0c5618d4400810312250ae605285470df600e40cf82b9004a220ca18838a8573067c01c80a50a8e1bec15c88fd06a62cfc1c5c2b907aa06ec3508537181a0fac0b9809d027e0a546838c3686a702942a085510d120fcc0bd93f5286212842058967235218c431a8017027611a4125840727620f945958227034e0a3215cc5470df61a842a2867d1b36473c2808b750bd2220447a88e907da145c0f7c173071d07b60dd91a5259502961a982b903da19f40cf803903761a843518537014a24240f7890b096e311c06585830a4e10f2052c353057207b4293867d07c2067c01c83d50d421a8c2a08551070a0c8419b84ef02ee13fc35b90d50716029483944ff82ee) (ReplayFast.packedGroup 6 0xb2614c9463016e07aa158c043197a4bfc349429385260ac416494c085633c1c1588f16890f16fc2fb4483a32a16fc12c446da23e4f02234d1cf0135115e0bd89dc889b06f49e292828897106c6e344438ad21e32202c40506e110d61f98966885f19f492e442182de14641c7439b835605d47044295a5061c543ac91ab07ce0f7c92494b7052a04fc899438d873617141c643dda6c622f4349438d8492092c344942e8147028c8a443718cfa00e435e408783f6021c0d4435d8a8a1adc251434983ee05dc4e1926683c307841a4435387d252e21a8c75f0f290d2658e8a9316360c8e1918a0d164e149c59481bb10f621e46cd8349243a2c6425b924116490d2643d88790fa90c8e1ea81bb208a2c645938b290a3219f48cf8b25223e48020f0c1e117460d241f581bd02e607841918d0717890c8e1f5869f02e6074c19192830e2a1fa455c83d5175e0d4432a917d06e10d461ea809d027e06f434f838f0a1e138428b91cb0ef62edc5de84a908d62f021a4cb9903c3078455688b1115e2e440da8b9b0cfa0d445c18039096e4a5435e8b9707ce1d241a48a2086a32e6c1ea88af116246844dc87d5172e0f9ca168a2083c3074c1a881b503c222d44598ba506a646845d089b90faa0f9c5119213285a1c5435585d912b10d4e0da8ba50cfa22cc45a8b85007212dc94a86bd17420f9c3a48a23069333044b1858e83c3074c1a8834903c20d4c1ae869f00fa2e3a1b8c3d507d61a7c0da928326e61c5438491ab0eb20f7c4d1435d87aa0fac0da8173013a04fc1ae8d07178d0d8e349920906fe0e042f2918707be32e21aec8990cca536c34992092132461a1a9c3d507d61a7c0da817319821954941807d26e61c5438491ab0eb21fa45f983c50d6202f4147861506a60f7c1744353915a0d746838b8a852b1a7c0da83d507d60f1414792830e2a46ac3f48bf30d6202f430a82e883c307841a9870907aa0fac34f81b502e64a0c03e809d0e2a04fc8d587590fd20a5450f91a11a0e28aa14ad4b7063e0f5434f942d06c62e2c46088bf07be1d1c1bf8295045e49621b1c36306bb147c33e921d23421a6432d88a916e907861ea83eb0d3e05cc941807d013a1c545c7813f145e1d64a1694b7178e0c7c28f866506fe0e041ef81e086a70fac0da923f25050d4655783eb06a227d48e48cc51556042455d91a10f4e4e8455b4351909621342438aab0faa2aea1a4cb9306922ac45ce817307d60f5404e813f117222dc5d8867d27921f5429b8a25285a2eb428f931686932e1c5c991c917390d1e6cd924119810cae8d192b486472c9c5c68ba323922e6215bc33728b6193c9114229801608a45f64295a96230120eac6eb0dda04243d6942903a90a4e152903921260abc79b424196560e8211dc23b048242d41a1903c84830d741a3902e847742fc8188351215908c6291867d249d088602e849f024e041210cc591006e1082103c38d071242c2082c0b30209067e2c682712201061628f850c82ff144497840cb875a1962052c3e907da2cda051c6a10d1246f49fa85c50496005c0c288de809f40543549018808b3b8c3548ede8073013c052804507ea028c0cf803907aa1a8425e8337019605fc103884314ba060419083e921a60c9c86783e520be0d6c1139042840f11340bfc0cb014a011425e804f07ea028c01c819f11b205fc103813f249246ac3d4919b14a5081e1ea81bb181a294c4e2851907d2515c6168621040e30dc0a385050d523f22103c6a10d46151c29b9181094e465c27b84f91d721b040f994752536416c746417f809e029402283f502fd060635086a3065505fe35086a3220e23fc318932681971a840528045097a0cdc02780a30ae2083c9f4866b0441013e052804507ea028c0cf8039097a013c0658d2b105a0c8475940cb8a6e19f4052804507ea4044350863500b64784065818116ea013c31884bd0146067c01c83d503761a74103817f23ae1c2c3c78dcb101e08c48228b96840f135493f417f87aa06ec25b8a5b072628aa027c0a5008a0fd4808863500b618ac33e80a3033e00e41ea81bb0d4214dc027882b149e47840c080cb12f629440798d65274203143d38a4d0f0612b43398a4a809f029402283f5009e101a09bd2a900164c92027c0a30a6e19f4052804507ea4044350863500b6013c8f080cb03022dd425e8631033e00e41ea81bb07ca124c18091cf0d26026c32a82650a0a2e2a027c0a5008a0fd48088631097a00e4108820f11d2013c45485f128e5013e1f483ab20950116051819f00721a842a2817f008a04dc280823b0a3e013c1209315040e220410c420787aa06ec34e853707da4ad45bd8715027e46ac3ac87e909ae073c1e28655017a0a3c3588615056e081a120c5450a021a844158218809f04dc11d851f0a8a14040bf80a3033e00e41ea81bb06e204dc11d80450d4205fc19b819f00720f54214804f0a3e151428086a1110a086211dc0450d4205fc19b80a3033e00e41ea81bb02ce08ec12081451f6a0c84214842e84830f541208a171426053448a424187aa06ec8e48a5b0482491c1f6870709ca535a11dc17f014600e41498a5126ae08ea149c545026e140433e8045033e00e41ea81bb0d421a7414983ed285a2dec88788fb0e2a04245ba91ab0eb21e9c0e783c5297202f4147848f05d2188c33886910a1e)) (q (ReplayFast.packedGroup 6 0x2c4a35acb110482186e5898ae310de21c46608d9b286a1f54a2d8cdd156e514c56c424190de21c41208b130cd22c42120cae304822c44437887116260d8e1fa858e8483281c5518829250508ae30d822b06c6325c1208c94892312445bc461b8b520d8c11583d5188e06ec64b8c95286a25244a38bad0faa1a7c1c98c1c84831a240bd85510a4e17a469f92651d8648748e7923d0bca18d4a2292eb0481178e00682a086c708ac2d483630b2916ee4b8896f004d12668e886c686c71af41b1849912d6129c02d881089330d8c35e849916de16ec1f9852d1bea203c0ed80c329a516ee5b781bb0d6a1c548d587590962203c35981db0c4a0f7c2dd869f07aa268a24cc6bd007249e41b186bd16de0f5401c81bb0d6a1c548d592a7039e04fc05e84b1101e1acc0ed86250bc613dc2858bef035a129c30d840309321afa30dc40705d61ae445e86448bc74a9435d84998c56040c62d43638d7a476c1b185bf0932178a2dfc5270bd235bc30d44998cfa473c258880f093213bc6264499a5061c548d586b3052b076c14a8df486c71af48ed867d286a258c660852700720dc43389295254a0fcc326862b03c212c440782af020616fc24c8b44855f316424c8c3085534a0c38a875923560fac0dd840d1b3e0f2c0ed844d254e073c1e186b3055e0aa409f831f101e3f442b1837506c51af635e8ca88927076c164829109251af635e81f702ee46e43c4853d027e010434f8c6102fa1b444078d9f03b60b2415280c305223be2368c1bb11ae367c1e581db039a1b3e0b585a482fb1a7c09f8c3902d234cc0be870707ce1b2e3ab91ec8d7b32a435e91d10a7a07ec4078b710d8f13bc64e453da4ca17c4293843d0a791af6200869f18c22dc403e928318721c546fa87590b4a076a35acc5f25062dba359c1bb1f151abe6958c388d3b2dc434ac3eb08411a460fe840c86a737d41b8422b86a616a411585948c030fdc0c0919289ab07f46cf422b84563254340822b192e13548e78949190e12c440784ef16b2060c1fb8e391371135653a8167007230748c983cd028a07fc1f08f9084571a4434a869d0d120fcc8c5896b0d7a18d4318862d0a8e1a8401c805b257e18043dd8b6f09b2060c5e881f322a251d40328df504564c9426a469d99521a5634a83f323160dc4a67863500b626e234ad1d1193a34ac61c869516e20fc446c8df5101e042c0ed469589de12c44074691951a20fc41e8a8f0cd30fcc2c745bf807219a21a9c5a90b2a0d4c64a8c47192e19f453a9045183a252434f86910b4a16fc3f146918eba1ebc5bc91cf190d16fe312894707d252dc18f85bf0ceb47a498045bf928e198c32e8b7523c219122d2c3e91cb10d4e2d4859506a616942588ca918be2a340b8880f03760fa434f85bf03b639640b5932e8b7f0f7c2df867387ea101a2dfc3d502fe203c0dd8b6f03fa534c9a78ffe8b4b317c5469045186d0d4e2ca85a90962203c0dd85a50b7e19f48e7867303b60f4406181cf0e0e46ac3ab87a916f20d4c62646739bea367c337c3f503f916fe630880f037616fc0ed83d10186073c383875706a516fe54783df095a19bc4f1809b07aa16fc76a466f8c4a12b42f8883b01ba3a9a2d2c4b1101e19cc337867d00724a9435d930f0c561694822850f020630c2339ca5b1a56302a337ca8f0cd7411461c4669a61e2cf2327c75d0c931ebc8cd45a98b522bba313c6552445187e01c92948b5316a4634832d99020cb45a891db19050cb61968c688c370fcc29392d906e10cb630d8c81126224bc2938681087a0cb495f8c828c37320461f83ef02e606d4498892f0a4e10f46418d9b12c619f476185ef23d64a943158c6f132a31ea300c61b2959178e44d889d0fa9177e251805a8b770fbc62f45a998d216a46408931125e16ec3ed8c828b77167c64145a998d216ec2d4892f190624c464085d587ea26e22dfc3ab178d16ee6418c810b3f16bc2cf45b98e32473a2d7c3f506e116a661f8aef16a229a428c88508b4b281c50b8103150d167e1b883e715de2d4453487491829166e5478c6116e22c4c61c85978a3206d49304595994631d42ca8b65191a32842cb8a811b3625844af89631dfe0fcc62991c90faa30aa2cbc5950f762d922cacca1191a0fd44b0895f0b1f26e41b84589872e0e64595458592420f54431457f84a641da2b8c04928cd159660883d515a9158e0fd92968ac30b5429c81328abf04bc7eb455d80160054073455b80ae16d498e4559825610322a1c4f509ee172a299d0a905fe3daa298cef31cf6063c796442b806210aa294d0c31e660acc84842c785f24182160c12f08190ad60ed8de3058e0ad415382c120590ad681c82b520490b1e6f19307058e3932271c4e303b50b2e29482cb1e5a0b0479f42cb85960afc85e4529a16e3cf416190e28a370c8443e450f968a2cf48228b508a0705bc4ac878b080e04243be44ff8022008c0b28e5c89cb2a343dd8b6e86af3cec1ab8f4b055242aa1abc2bf054e3ca21a5c34b06ae3eb21a5c34b06af13941ab8345215d13967d783411f55138e5bb84e309ca0aa45e944e589c6429c15f8f2489c70b0416182ab1e39137617b906089ab0a4c0ed44bd8022008c0b4449f8a4e383429e449380a23fd2247ccf70577123c40b8fdb05763c02247cfd127b63bea152c03f112a527a149c2a50525) (ReplayFast.packedGroup 6 0xbfc7b146df8f9e0a8c36f47658d52432a36fc5c3049608cc36f876500161f6e99b81908fb306445da9067210a0bf483e8fe50fa7048c05681e522e51f1603582830be208cc3e283fd87fa1f3e81990590f970bfc7af43fd85461b7c1fe8765821a04bc3ec8ffe8e4b044c3ec46df805e43cc8618f7d0b261f2a1fec02f054606442cc82a907fa101c07487250f9637f48638dfb0d521b7c86547259a4e34947c086a91f0a1b7e937928906f6498c269876a87fb064430782a3043a1c9436f8599005e02b43e980550f9e0ff43b280770fb242dc0c790ff1f5d1f662cc802f22e91d960358113218e3ffc0f186a9219649bc3b292888f9f00bc3e747d38322183c0358f6f1f063e0417e86a91ef63e147ac83fd24de4a240f187658eca08123e7c3110f97044c8ba4311a1920c4486047c58be20644056812300ca46140809441141e32623cdc05d0f351eb6030827f0f591ee63b484708f6b117c8a247ad807e04b467347a3806e0b0c23e8219227e034a3cdc127012d1e6658380fb15411e3e14889f68f1b03cc58380c715910d7631a835c8f07183ca3a478192fa29bc0398a248efb1df407780fb13b51df64d080f316ad1dee07780fb13251dde585841b16091db68c482a08ed70b946bb916f22bd1d7e01f8ac28eb30a8c1f244ed89da19aa3a9d36f1df91d363a589ad00ea27623a5c07100de2e9a3a4c9e100de2ec23a3c13f028e502c0ab459b801608942cd47458d3e3212157c3f1299e154c157474387f630846258c6d07d247923a0c2270b750d56290835523f51cfe763810f1edd070e0e181f28e7b1cb405492fb05051cc632086ba8da702f414786d28dc307d43704703868a1c0a397c3692375067e017819e843311f410c472d823e22521b7c36f22d91c6e0ab8afa82bf14840af47138c6218b431a805b0b051c2e2ba89ca8e1302cc73b470583ea36b2381c261144d1bee4db94c3022635ca37ad19706ee109a175c68327910b8e17582e30c3a0a82379c0f316d51bc63ae87af16f11bb632a93728dd747bc9b4449788d610fc18584968dcf188c37345df882a105c2ef46618cfa1984332865b0cfa00e495d46d385d20dd417346978a4e19940b08be3113206a45f786968c2704c413245358c2611cc29a8bcb09ad198628f8661283110b633286d282bf057c21646d3a4121b4a373c22f05cd1b96452927e8da719943694697a1321a5a369cbe302c222648c390990d2505ae72c816b0da51b86045928a8db711f44f346c7836a06ec5a9435586aa490a35ec7191c251abe33f867b1d3110ce956940908651a7623e907e865f37dc98290648383005412741af8cd60e82040c179010206ba041c13322460224041832f038119ae2869195296519a60a688688c3712a461345d5818a35922ddc5690bce51ca2d7c29d001a08d22d4c68907ee34021aec35d0d75167e7b791e32119085e10b8f6e8b3702245f64595802e05d4959450f85ca4e74174450184024aaa15ac2e5056913ae2a885e91a7e1f52272c32d0861126620b850088631a4c2ed85e516ea47ac93543498cfa060c1fb93d7166a163c31a805a865b08540088023041e05941c042cd8132197a154d36d03210a568f59294848311ac07d871b09d649c20bec157192905a618382cc82af055c1208aef02d2186c0ab81690d7a09020b4c157162105762f8822328e5055e0ab832d0481055e0dd8241052a07dc2d4859505520d240ae91b90f1204fc0208157101e0314890851718c23274206817d0bde0ddc3494157848246e43c480410a4e07dc0ab8169004600946d6415783ee46e43c48041010205dc8e981570b7505761208295055232a2043c15d010d0d2612082950552154c1f894cf19520abe69f83488553476c37d83f50a8e1afc31a805b12d6204214ac295126224bc12085a90b2a3204641867d1d86473c315863518de1b0c63d42958b521654154880f055e03145f9870702122dc4654849905290abe154880f0b521654062824117e646ac3d48b79055e2dbc5af85ef1b350abe2d48acf0b290aa612081fb055e1a7c5b88ca90a7a318403e82a918710abe12089290a5a0abc44d8b4516de149ca1a87d5146e078459e82b728a50abe34f824103f624a429685a90b2a10c4a1a867d081607848e783e7055e05cc03e82a9071e145c61242afa86a149c48b8c4d1d861f543158635056e1b0c1574431848214b42598c5f0862326a1b1c1fb1b3d0c8e00594d8852b2dc49418c6084830a541208aee852b139414a8a690a3224c44978c830cd2167c61f85d510a22d4214ac4e5064620fc41e8a8f0cd20d8c52d83e90d3e0f5450b844d23920a4414a8a5086471394191850f0d3a16bc3358c608a1f14642d4859523361ea48d586d303b6367c0fc9457101d0c8e27283230d3a143c2cd837107ce108234ec6d90d5d0c8e36383230d3a3182191c6c70b52165420781db07be0d4c1f386db0cfa473c34f842116be466c8a187a70f520c8c3ab822317b91b6e2108b448d8f16a42ca86c716e2466c21087a907ce46ac6fa86d303b51b1e2d485950d8e076c207c40f0da51b6601c92788da706ec9f344e582fe16a42ca8c811622515c4078ca91902136427245a988f216a2368c291089906060c093e28d6b0a6c94a45a98b5208ac35a46c787e60d4a35acafb0d6a090458886bd8b7e))) (q (q (ReplayFast.packedGroup 6 0x1a76597824282cb33d416881648b9709f48338b1507ea041c12144c1808a00a432287b52186431c2608afd081a011401490c90092373c09780e1211a1656054830b1edd1306797847d1611090e1878f6e82cb0c148464045808a12c43228029041e129c02d81652962176c4cc8aff0be212b4206840704862cbc4038043197a22f404d805f012e11640d181a701ee005c243868d000a1432243d22300f60dfc33d833c84871914014820f008a129c02d8165296216842ed8aff080e10342f884b1095a01242b88cf501ee035c1688a7b059607f429382430d1a4d8c2ca802702f22df48c342438052191402284a702ca083c02d94b115fe101c20685f119ea0b4416584b103fa01ec2004165805219142d08045096212b42538afd080e090c2fb85c302c90b2e0f282fc848709f40b2cb1507ea041c10c41398d4647ac993824307f10116022864480f300ac03c40d38d321a4c28f85ab06f219c204fc4f509ee172c967406981664ed202fc05f0126068420640458052011465e88bd01ee0a0402185a1041e01a404f81311b3d027e233879b0bbe025c04d840d00c6017c0d384b508ea128c29f8b7d0e32121a034c029008a0a0402184670f36177c069404d9e261a748414045808a0b2c01487d30b4201a4107892905d212cc8a286e929622c2c46b8a0b095602e4086809f080e10340fc87fb009a519c11a80f7101a15340b2801d098204e42a4860f0541203682b84008fa31684a48824b0016005ca338235038a0a8407b860f0a9200160028cfa8dd316842fb8e3d0b8651d410c42cb8052011449480d3841e2bf4a588afe813f3cf41658ed521ca438c6d190df0056034c2c886e90fa2027a3fdc7fb031e20ca3fdcfc11dea11f47df4069805209f402280690f4710340948219901a1fec84240698be22bf2022c06908be01a422480450fa6086441887a304e6261a034c029228a01143e9882f096a1f4c17480451062176c4108bb5049601a48b784a29063201c5da8768905f45142d085f70b861da4410c987104209cc41e4769905e3b8417c8eb6843339f476f8ee110623b6c10c85fb08fa16443b447a39e7a438c3d190de907b41dc6d1825d135d01162f88044906739f476f847d1db5011601487d3008a0ba2417c11510533d2417c8f12900f20bc73e81111d15011613e80451052088c4cb9463100d20a69449475100e265a271c4cd0a1901164148045132d0ba617484e29063534473e482f822604547764807900e2034415c1151dc120a687e82f9210d011602286a9022a3d1a412c693252a19f435088cc9047025c04d852716f91f4e3e980291b9e048c17e48219d6e207e12d8ed4903709cc83b420383ca080a40bca2f00e22ee23edc1131d3909de13b8edd04e6438213bc27704ea3b523e9c02900924ecc07080a905f9157e87786a921d514ce75f82f11d1512967ba82f121390bf629982f305e23e0a134d0a505e23dfa014c02904d240cc25282fd20ce095485b44a58abe09a43ed884e85fb157c03082fd109e00fc1348dfb1bfa00a41288191015a084c04980970a4a129402d802702ea46543fc42fd8abe09a442787db109e0bf42af47cda18a09bc85b455f84d240cc0148ec704da42da134c029109e09a43e9855f203e15fe12d90488abf099c2bf4269805209a47568273209109a6014826904ce3b52014c55f00523b1c3e682a3109e20e40c847db82563ffa3e6c84f0abe00a4763803f218e43242fd9033032202b409680e10e4f164c23c84890c32233c86142fd807e1f6a0f3c2fd20f900a62af884f005211e424481e721f6416440b8ee121ea164c0ed821d0e4e1f443cf8557020a3e0c02585d121f104164278191094e04120f3c84f0abe06440f382a30f9a20e475647cd8546213c0c882bd10723b7a0f3c84f0052122c2af8191015a076c06d87cd1b26364475682fd20a2079c7af830f203e1f4e3d6864483cf079c9c947cd8052157c0a946f79be21f34390821d05f241fa0a9c479109e12240a981db0322191425387ad101a041606d805d0209054e76f8edb119e37c2014c55f0322213c05680291dc200fc09680e080971eb417b90848053157c4278029025e04b474e40298abe064442780ad10360a8c0708029008e00fc0258ead1dbe3a4c76d881f0b261c8c39386f70fa21e7c6f882fd1db20be475b80e91da60d3c09a81530836357c76e87e70fa63a7240dc1db22c200fc40ccead057a3b7a406c2f90f9d1f9e3d6876b85fe3a2a2afc191109e157c3b584792066431c86485fb0f960a8c67b47cb8b264dfc406476b8ed6076c40b88190f96076c17f87e69033518c0c8476b8abe213c245848908f2064405682a301b6166487d90590b26203439387d10c3217e415047258e4a3e0a2ccc191109e02b42cc8d931b220be417f82fd203e3d7c3b590508b330a8c0c8884f015a00bc40f87270fa20be417f82fd0b3237c47228e47210643ac3b5d3b503cf079c3b5455f8c8a157c4274817a1f60af482c455f8abe06443e290c9061e3dbc18690c10fa63ffa3e2c7c505f21fee17b8f828f8b064417c82f521da1f4c80b46df8f8a407a2afc6df0ff6157c07247fb8dbe1fac0ed82bd01ca04bc80a47eb9d463ffa3f3cf6f057a3e023e2d067057a420a36fc7c50fb21b7c3f245999efa3e0c7c0859917851f9683390850f9f) (ReplayFast.packedGroup 6 0x1346fd8dfd031600a42ca849d0ca2176c154834a8bb718c4316863500b61034372927f080e00e43308225025e1db4174449d809a00a4352849d15760aa486290b704c609e483388211d8d12763528595019a0134863818b0052103493f84070b56127479782e90c1a1e6431991450bb62c2a319c4b1094e192a24ec6a5019a165493f85ab080e10340268dfb1bfa062c0148049025e192c319862f094e127401080e08c9726645978f6f01e62c3a24ec7190c76160c253849d0c96196c2a694cb0a91165657f82a90d4a21641a5c04d218a033401486310c5a062c31a805b0cfa42dc34993090666198445293631d2a16541a58aaa90b31a940268aff019a00a4318862d031618d402d86e5286a49fc3308e9502ce0d2c56a484383fe3ffa418c859095218ea3ccccd30952016c38c473f90624b143af43078e7e3cba066c6a5019a2bf402690c7031600a458a863500b62ae426884a106020c1a3c6c63500b618c431691ef23d612849878301020e37fa2d6d0c504c642da183d067047a2b92066c029162a1a9457e804d1bf6431c6fe818b060e3cbc174887b019a0ab4268c5ab0ec90ab631a805b0c6218b48f584a1054245bc9a4801d016e088c19a854927de152c33640cd8c6a33e47b78641218a161c05084b508920ab42d6822721861e3406642ad8c6a016c318862d1bf637f48f791eb09424c3c15682a126921e642a6801d044611f419a90c309a24fba183c2c1107a423431a805b0c62210c24584ad090a21ac7b78dff060e43047cd83f50d6e21c2435c0490c6a016c8fc92a907ea089c0c04843809203940708227002a02a4250824f1bfd0d3e1a78fae850f213c09682868a1f45342f1850e8fbf282c0388b048a13069c0d0850c8317083c109819081e333e441e880681ab04bc6cf404d8a1203c40c580290d4a01341548332809b1a9407880d50a1200a425984ab0962451402682c105d1013655d883d1bd20132154c641005101362588b0b1b46096c02640d58a1203c40c5802915fe0aa406a8333841e24a431886350c5a15443498bdf1086229433084f105d200e43b640d5841e24a431886350cfa18b42a885e516ea06048f584bf01aa196c3b640d5841e24a431885e523d62dd431682e9108615c467a93ef24d60ccc18083f901aa03fc26e476d89621534156465b8cb64672154caff005218b4154450981e2062c255805b0be200a4284840d24fe2ccc09781310ca20ba46bd85ab0c1a17146f484a1284e093a337c2e902461372156c0b90ed903c6078866f00520ab40c58407081a0fd447c81fc8cdf266418d8aba855b21ac078c18b0a12101c20680f1044b50d433740f1831617c4284840d110e00a4203865124fe266418c81db044a088c43480f105d2183431d84a709524cd45859145100e212413d87de81e316ac1f3840d0be218ac41e888f095a129c244848b0c762cbc2bc84dd1ada50ec13d824f04d214cc156844f03ee2c040788a9e911f03840e0887c910f283c441d26503f921f6024883d01c2184e05484dc8a131a94107818b00522bfc31686350c62016c372943524fe195433089ff15aa505c38d418b8a12062c57e8029162a2ae42068f9b06021904309450983162ae418d899683172bf4352802903160ba42848b1510f712cc271c9290c6218d42a8860d041e1364203840d1f361ae435b81fb054245bc9a48015003a02dc1118227030e111c19a871327de12fc33684e30a9114260148b150c6a016c352818b05d218342a88afd041e3e6c203840d054245bc9a486b707ea07f400e80b70446089c19a871327de12fc33685490a96134c26886410a1212d20c5cafd05821a9457e8b15081a101c1fa81fd00521ae47cd86310c8221ec04885250516062c47b487b80521904206840707ea18d459786b71f3620f4739848b090a1374438c631107a0124107824f002a005c97d814f038a13cc417486f841e1e94113882e90d72ac418d89908d4b00a4328c1910bdb1834154456d8516101c733840c86ff1a94949856d0ca20dfc2f6486991ba1a4a42dcfe505ee3d623efc7df1f0211f477647fb8ff6368a42cc5230879215e645841b192d21567be82f720fd21362d587189097213c8a282e90c1a324425a93350c66083c4aa86930b56160c32d8c8b192e278420d88499e8604447be48458efa3d62421c20f114a4e7241fc8a50a1d20f6168936a90631a8c932875e8f4b25943d2482f8c6a016c318862d0aa21c4c8f791eb097e2cb2410c5c50175137626e8f6b05da3d8a406ce470556376a3efc11105ee3c4a26ec2f109b91f6e72282ab00011f4e13b8bae8b7b16f42d085f68f373d7c7b8834f1e991d7e14285c528e51ba63ed8f588d471d7c14645db88fa430a2cac27904c63b1c83384c18086343a243c7df0741011623e87b5218500a602290c90052083c32284c10b2a129c258805b2962266457f85db1e5e17bc2f88dfb1bfa10342038b2f1ede043c7638043117a026c04b81a70346005c5be868d090d176e2ed85f119ea0b44846830b1ede45440b290668b2b00a402284c1218e19143da90c3041e1654797847d10d652c458545958052011426090c90c8a083c0248dcf211a172ca588aff081a04bc2ca80e08b97008449480e08983130425884ad094e00a432285a1008a432457e840d080e172c2fb85c320ce)) (q (ReplayFast.packedGroup 6 0x13686390671d8e43142da85870ba21efc3cb82bd009a20f4797810f1ffe3dbc0aa8406809b431c862858720ce0ba48468dff009a17fc99a813708f20e7215ec84f032240cc9b582a3033d09be18481131ebe3dfc7c082bd04dd0c2617b8e8a81e30174023862b176218d45d580f1135a12cc2588ba70d862ea2078c05d0052011c0ba8bb10c6a2eac318862d117218ac0c5810301e62c7c1a48b93173a19441f481bf124e03c426e883f0abe079402742cb9fde00cc85041bf9ffe3dbc01990c082eb009c023805d175e2f240ba84b3096219448a282cb20fe3adc0df90808597043413082f705ea054c20481291ef5054e1f9815284c3431c76390c52186087e2c3844f0062156a0bac04700ba2f2431a8027175e26cc0ba90671d6e420408981151ec63c4c4ae932520fe0c8c22784ad176d05d6328817505da0bd40bcc1792142445c41e81151e8105e61fa91f901e213720bac18b218e134431a805b03021e341fa8cf906123dba0b2c80702ab4cd4597413599f21ba2023c645004f1904013402fa0ce420c36f802f203d009e023906702aa1e8c02e804720ce0594013805d008e3adc0b2906706b6419c841805d20ee1aa4843836f26c641cc7d08345031e26cc9b18fa106de41cc09a8113022a3d8c78980a912ba012483f80e10b2211e4256949909861dba0b2d0852106419c42786df203e08cc3f286f708f21f620aac05d0316097402e8bae808f1904023415387ea078206ec7d503f9011e06e805d0316011c0a98929096252c45d888d7145e1e8c01490c71d8e432418690b7081a0c440c781f91e5e2dec0228b2082a7011c06e805d02a6009e02e8029031609742038155136a1da4203840d017a012467a857105a20b2c0fe842d02ae009c09f834d03a1009e8c3817902ea184c01380e1094e016a0a9c18b04ba3b1c864830d2182055418690c1005210340b281531e5d05564f783f50931054e4da810f018a030c7b781e5165e3954253940728cd011e06e805d0316213c0238929025e52c42068bb0808f017406e818b04ba011c206840702a6087c2ef81552962266a10fc84f04c21f120aac2f91f05054e4278191015a20640a9815501c1011e4278ec70486431c81985930322213c85b821f008e1d9212ec8b929622ec206ec0dd04ba19041adc05d0f462eba06ec64104ba017406e87691365037612e80dd00ba012467a82d1175e101c20684dd01520384130c4a7165d097613080dd218e0174258831104ba3cba188c1231b9e35fa130c0dd00ba1904864830d21822ebc20681651e5e0984253869c84c3431c12ec0451779096e42784b10f89090e86481230485037602e884f175e103409780dc805f00bc8a540dd84ba064412d85ed109e064405680dd01ca0a742568e3c82ab0bdc0aa8e8a84b709745d7884f032202b407080df04c2096c131c2a308f21034203884f0466122c2538599165e416439290f484c3213c0c880ad01be0a8c070825d04b6054e75681531dc1037642780dd0f8909760c8884f218e3b1c85b8baf081a1d9486390330b26011c097821e84b718349b6421f815a038406f847905461f2c2fd91112191011e017800f008e3ebc0c7835b043e1c7439187030ea242bc1d7864d29f5094e346868f08b6208a02ec05d04a6096c0988fe484b7094c833881b1d6d094e12e805d04a6096c098900c84bf04c4206425382623ffa02ec25300ba097c75b80431b7236dc833908320ee09d484082610bde208c346826284c3094c02e825f1d6e41dc833827504c24202131c6a9210d09862d080431b7236dc233809b012e23547f280630a11097e02e881b20cd0176129805d04c20974131825f04b6010c2068e231c4a438445e85ef0136208c21681a30d1a055c2318fbb21ce131486f42639bf637f412e8043081a42dc13190c5117a17bc04d8823085a068c346815708c638c2130c05d04a60974130857f04b60c4417445ad9e9604447c243118e120bdc7ba426184a6098412f825b21c233d416882ed21390176129818b103e097442c831104be096c8708043117a17bc04d80970a4e006c02e8f3d247a3dd408889e086230ba412e818b0b5a37ec6fe80430b4217bc04b882300360174340867d0e323dbc30683fb0621216640f825304ba216412f825b21c233d42f782d11c5a137242cc5ad19ea17bc1688e2d1bfd207e129825d103e097c12d90e10086168465e88bd08ce03dc04d809711aa018c71185092019207e12e857f8b5a37ec6fe80430b42119c04d809711aa018c133c5091ffd098685b8263218a19040b290c884bb098412e881e84c33b1c13090b684a7094c833901f04ce41da129c2530afe40ca129c25504a642da03cc05700f1208633e8d9b0c951e0e2d586928df32efc11e8c568d83147c29186f888d34c242344289812a0a22352c467293907062e381c10531192e34c8523013509c687c830b1efd09be2da819e84db09b482a8ead04f24122136c27104da09bc76e4271a1c209c476a46338492091c2b4800b046916563c192948b1b091c12480151a190a6e14d86ba893b0a6c35f44758a0e11d2222c43d049d0d2e222824f0a8a171c35d419f8b1a09c48ec819e86073afc770830b1d15061625d81848553086c2a8918b0d8213dc98240cd9c5a12a4a41404d8092373c070908d01520c0c7b74029819a) (q (ReplayFast.packedGroup 6 0x94486390b7218a3dbc2da858700b217443de872924d20e141c490af222200749a4883b0669039e0228266814302ac17480450c8a009c05080d784420a2a050c0450156213c03c8029004e0944145937701420a1c06b8849018a04440618f7f1f02076c2da85871076174461687bf0ece1ec435488e681af0bdc059cf810db63df2050c20904a2431c8628f2f1ede430c2da858700b20284208803708fa401c2e881db0f7a1efc41d86c50ece30b40db84b70f61014e4038306808b01e4203840d01ae2cbc25380ab05d2035c0598079109e009c206840703ca040402983610be60a040149145008a039c17c8641105243ec36d90f481cf19043b440458be6213c8a28281041209448638ec71e5e430c022802b0822164432090c90b6e17ec4f380bf0186076c30c883b0f921ca43628567195a191c1928385067242ba06bc02700f202ac42785a105020ba40c580d701ce201c4f8855104320bdc69282ac81cf062c42785a105020ba46fe8dfb1d8e3cbc7b7810f13e20ab410640d781ae02ac013884f0502201c2f985dd0b42062c32084b50bbe27c4727948708ea4a9206bcf6f0c820832057c5f1050902ae03c81130ab2044c013825b050a02ac1688838815701e4013811304b60a1407380ab01ae15b407840ab891612b4013840d0c8a00fc0ed872d25f637fc00a80ab0fb6203404a80af2256500420386450d6e0dfa12dc03f00f2009c1288281032202b4384931901be0a8c320821902cb431c81990c90bf61c9a089c02705160594258811304b6098605682d125f5096e320821f05f2090e17690a8843f423418290c882cb01e4206812f02c905e628b838e82cb044c6e7804902f20382082ce4f0d7502de2a480b72221039e6e7933901e101e6013825101ce0ba44278105096605942f886450962451403c8131024e216c7ff4079821a098410f8243025210ec151831d0e721f0489e86dd04b601e4898830921e216d42c385d0861350e4809425b9dba3b6c2da858b0ba1059608280e7109e05942588131024e4ddc42d825a82cb009c0b2828a8487087c1218855063a00dc39c87370dba1b8c1848079089e43dca268f7e84870b0c17b8f80843f3d147a38e7d043e3d0a0b2c10509620414320816502521fca0b2c0e7020a12cc42791450c82086412d410581ce213c174818b0052009c08286450c1a090c110830d24fe19542d58165094e016c38c8699253e147c1028fff050e0c441a4c1111eb10c464be880f028e4a1a0b2c84f061a49fc2d5864505d20884306802903164ddc188828702ca1c6440480c5128105968e781648623431c79790c308fa250438c8fff253e0812186c64505d20884315830d095a129c18889df050e0444644849119250c467b789df01e6324a186c84f00524ddc12d89df050e0314647428785ee3bb212dd0c71e5e3b048614243820a099a0dfc9c112fa0df44e441658c8a39cc425410581ce009c2f8884f05021904082876913bd0416864830d061e06fa073c10501ce0594168812301e105960828027050e0414320825b0485039e0b2810501ce0bd62588dce81cf0594024810502f212c40734179815203c20b2c105032212c49b5825b0fd50416082823f02ca0a8c168817904df03c499a948282f301240bc80f1015225740708479057a0bd4176826e857b431c84690c52186161c2ff87b882cb041411f804901be4aa40b242678516009a11fc285004d04160c580270bce17c4082804902ea0b440cf80a901c2253464c8e4f0c82085e35d847323dd067e013804902ea0b4407841799d8e0bb475f41758e7a037c0b2c0ad01e104160c880ad022600fc98c80df0c8204140a98f8105ee431a0a9c0270be225340c58c991c9e0a8c2f38251020a1aec8f785f904321c9c4014135a15e0d3c81941138506009a069c6e91ffd01762859308808f113c9fe8470804f009c02e825f01a6011c013882101a6191402380270316044c02181350c1a20c404d80972612006c4268692826b0ba406680f0822719144278191015a4c6430684ad094e026c31d867f261101760698645008e009c02e8bb10cfa11a40968333109d034e32080d281e313746ff40d3808e009c02e818b04ba097c2f786a5013610340fb939300af086410b4047808e01745d78153080d0136021914c808f01745e4402f9bfa37ec1334027808e009c02e8175009a043425984b10226034c02b866f21063adc840802f107a4514789907f089e11f45d940d38666194202bc05d004e011c0ba804d021a12cc258811301e2235c2558a2f05da0bdc09a914502ca015c337860d107a18ec2b485750b6219fc2d780d305460c7439c86c9047e0e143fd86f882cb3afc67c8e8a826b213c091812f1eb1044e8338ec7218a09842da914505790136078805d004e011c0ba818b0052044c6cd86350ca2016c09a804d02ca420c75b908120fe113c2eb87bf0ece11c4a1c847910fa3c4a0b2c2ed05ea05e409bc9ab12ee466c0dd869f1d5d0136833804d04c104d639586c12479044e078805d004e011c0ba89b5009a04d475b811502263c4c7b19335020e4c943c48323095a205a09ac2ed05ea04dc0cf811504de20f409a81651e8109be26e8fef02aa42820cfc2f705da445c75f8e8b02aa04d209bc2f506320644137860d026a4cd40aa863b222e414487485b1033d) (ReplayFast.packedGroup 6 0x1a0450781fd0a4e0164042c0a104c6059202cc4ed01da37ea027c1911c7a4db2003c0030422013c2e28059010a154431a862d00b602ac25984b1000e1e9405c80a710de089c27891eb030203a405b93ef099a1db2053c0ad01560164427812d0519001e05680ab096212cc086804f010a18d402d862d00b2094400185c504220644174827b009245144dd80d304d2001c372927f25fe0a8c053831d0e721f042eb844f1ad1001e0038d6c81a7034c763400784d2001c29940d39ede430c21590c48157013c0428635000617140698cf9015601fc078c297049d034e02780850c6a016c02c80030b8a00a4108819105d209ec02489bb015601fc1278015004e0c8c0a78223095a121424591eb030220bc27981df01a6277ca1a81be810b01640568003009e021425584b3096237a40c882e904f645144dd812f193232446b688570a3e2f6434c850b251a0fec0f88f5910860bc47f7408580b202b40278003010a33e464c89e101e209ec130805281e31cfc427408580b202b4027800303220ba413d89bb1932278493f80d3040a499401e808506f21b543a14059815a000c02785c504224e3402c863500b61fe4125824905de002c00a801700fe064417480ab096612c4097855d01e208bc19987d310861a6c0d440f18b8a092c00a86350c5a11dc00b938d049201fc0e286890016016c10882370b0647ac417833109e64ef42a640ab8402211202cc003009e4e342e2805905d237a43fc84ab01550166001804f0b8a01646f4824b094e12ac19140598006013c9c685c50322012402c84ab096612c48a282490c7615ac11b8c991922415c42b8d6c81cf430c22790c480b3000c027938d0b8a1fe4125832300b2029a056c641009f000c10886450b86013c427827d0b42035c05684b3096217dc3da825d01b633cc66e800b28ce415c64888571b4620cc13990c281b709f42e185a10bee04f445e8131128a47541bc807a815b000c427827d176a01e4055c05313c101e613e8467008639aa027c0030c8a084411987ad00f202ac49484b10246373c05689ef009e094472793a917da1574067c3fd0141013e0558645000602b406b859d025e013a056c645031a191406780ab024604bc25980030f5a170c10885f704ba33748858c8b14f201d4763876b1dc102ae03c80ad000619143d682610156036c0739441272d039e001864501b601e413087ad0bce17c4055821b0422177c7278181275207a435d84f70a0e47bc5f68611064628d44ef848b104e034a06dc0ab000619143d68211176a177c4f789df01a6080403f8cdc81af2ed42ef85c3042247ac9d48cdc815719140c68645000602ac02c832319e5033e2f28c9880b312b45d8805913c102ae5da80a18f5a3b1c3f38ee080f3000c32287ad0b8608440c8827d00921684a338a7b022e01e449484b3025e048c2fb94b104ba322c0508a7900ea029e2998ec68143442c293928d0fb901e63228003032209f402485a100f2028402d84a70b9502862e1821123d6085c9d483230e9d01e63228191000609f43d685c319e6454419189e1095a2ec46458073060501660398c8a8097499432540458086018426094a7012d00fe9c28698807b4994471824e804f002ca7e4003804e0944022908320ce00f4001908105160a1402582e91e261c241618f63007e34da025c2850516012c206403d808a420c833802704a200f4174884f1e260b0c0019081007e34dc18e8f63022a3adc7f282210066079c842403f8b0e01e201ec03d000604b402c823e807b099c001c0030be2009a001c0452106419c0138251007a00fc174884f1e260b0c00190810b0e02843848f631a6e01e639c87370f821e5c2eb85d1089201e42ab40a1808a009c01f828b0007420c8338f130586213c6da802904a20a0475b9077022a0c7439c87370dba1b8c001847d00f2117c83f40038056033c00181b9014e1a9c03b852f031e1c440e6404b8256098407880a90ad900fe01e8027007e012c096828500b30984137404b808a419c013828103221c247b186410f9e012a01fc027051600f40138283081a04bc022906704c2418432082f3210900f602290672106009c02c803d05d2213c78982810c8a08847b1811113be12cc2588079191d00f602c80452106419c013803d025a08fc050907720c20aac0ed82231fca307c10294011f420d7c1a2908706de41ca01ec059007e01148419067004e094414085e70be6407c36f859303b602ac08680db22ea10dc01e907e81570114013805905021b7c0ed8191015a00fc84180e10c82054a02cc02700b20a2a050cdcf0962098202cc0451d6e420c833802700b2213c78981150be601e464784b113bd01e623c847d228a41fa02cc0270bce062c141804900b202a4320812304c203840ba84a70446016c64c8039042d016602290671ec6067c17882f520c10116022807904be009c1458079081a01140948641043208347b7404580f2009c02280ab109e0ba40c5805900860a0434985ab081a221c20382250c8a18343cc840103ee0a5c04a4059804e35ec022c04501560ba4013864501ae011405084a701560ba4322860d109e01e40c58029004e039c206840700b20a1c08081110186349c7c08d2503b6089c41d82ad0c764abc35485ac820327c42a8863107ea1ae417b845903fa3494284405985d2))))) (q (q (q (ReplayFast.packedGroup 6 0xc13d827f00c202ac1058037162e00c2055c06104fe00f410886070156026606b82a080ab061c232853a80a703b4001812b000600d40768099025e014c02b805513bd04be09589f0814315a4050409981da000c09580ed00ae08442ef8003006a014c04c94b105520f9c023828f01b61edc1369265026e261a02ac055008d026609589b5008e181c06d826d284e33ca029c003013200d402b800300a603b409e89df13e24fd4023812f00ce0b4c146413d81da000c2f88047051a0b4c6914135939a26944ea869f0da104be2e1827d049e082c00a937a8257023c029412182223d7a087cf4502223dfa080c6230c3a02ce10881390dd502ae03c85b880634a7c0184035800600d404cc0ed011f0a7c023403581da00d402b80030962023c04c80ab041625942c640ab8b4e18cc314860527510266076803500ae023c154821b000608442ef85510c8612ac25980b30c4618748f786bb23d602ac10587b705421624122800d02022ebc13680990a4206946d98038820303b40018057006a190c25884b30c3a023c10885df0c4647bc055820b0542003435d91eb0f6e09142a882a90956086c2c4839701d217240598825030a4e141bd826d027e2ea45d3844b175902ae00180ed05a6011a050c5730c51023e05980350006023c05584b10202082c30380a11931040600185a7046a010c072c0291761023e05980ed0bbe00d402b82110006189464c8bb119221abc8e780ab261200a434c894529e2147c42b808f218502ce076803500ae000c32180b327ea14e42b08029020102ce01a8003080e10341f3864303f207ec0988029145e2ca42108aba811f43c41359052806b00d4096808e806b00d40ed80ed00ae000c059808f04f6425430384b10c5201e464c89650b75023e00180ed006a023a059c40d0262023e2588643051a169c3148607008d00d6076892904a2043402b821100060a8c311861d0c4a02cc13d827f011e53c409681310416103401a80d323de1aec8f58139054216c48e9803909f248f46478c89006a10740728739063a3ffa072c7210f82174407240d38c4a326464886af11b6215a01acf4320a643c401a90c28167000c076805701660b6402340b38c4a0a8c321828d05a60944086820b04fa12cc8a280d3063a1ce43e086dd01660c0c08781130b16113c6af94131f05044e87a82f32145043e13890a4806b00d498f410580f20a52080c1f91f360782078c11f2905015e02b80ed8c7e000a072d055043a43c203bcf09043a3d0a02bc077000644d402b40db85a6054206bc01525f903561a48ffe807f010c01f40cf8be2107a05cc223007102de4158f4881673d2478e830b1dd902b6254805a80ef01dc0568243210902b617982c68093012416f80a924d9018e25a809511a6018c9b0835c8157190c00140a7a3de0412050c62900f3168c9c74077843e419a015c1210055019e0e0829a80b304d417f879a80ab0bbc9fa87b6809f1d4c7ff404785fa167a01bc5c30b8e238c018ccd30d4500ae03281e526bd00a613b90c5216e09e476340078f9a40ca001c0030422001c027802900560ba4427911905de12cc25593491bd2089c41784e309e2176a015c007058200a6001804f0b8a001c108805900f21034203802905d244643069349044e00ac253805b1bd2160c11284bf055900ae02c80790006001c027840700520ba49a4822700ce1714108802b08264de448c845d095212ec6f484a10d7223da015c003000e013c02c8079080e00a41749349054609ec033840d02aa014c12880d3063a1cdc371802b1cfa3a2c76d8833006e512a015c07904a20164001827b00ce001c203804f081a0554014805305d24d2415180d3063a1ce436e85c501e200ac2068a0f110e07f40c4807700aa02cc776402b806200ac7a14029800e016403c840d008e283c0fe8189080e019c4438f9b070a098405e815504a200a44f88085094a09a41da86c70eaa073c3cf91ab10da175a042cf6f01de2dca023c05904c2019c003800300f2101c027840d02aa09ec12885c5049e009c19182a308f2122404282690a66011c6b44085857a3b1a03cc003009e171403c82c505d101e60338003009e171412583230916129c0138017002a092402c80bb0092001c2068f9b141e221c31d81c50ad608dc07b8bc9225609dc6fd406780b2000c02785c504fa0b141748059000609f467a857101ee013c003840d080e0c0447283f307e20e641cb839503fa019c8c393632445019e2de8bc913e2149418d8dfb035d0166328804f800e000c32285c3009e09f42d0806700b212ac25984b101b617dc46b807905d204cc05c81f9000609f42d085c32922101c6798cdd0016005c1cc9467046a0714150919f01ee183c2a693650fa24e9203cccf501aa15c2033c27d176901660018645009e01e42d0827d000e016406b826100a6168413e85c3081a33cc66e8067141e07f404285f700f64d8c8c340858bde27c202cc04f0c8a000c13e82e919ea15c407b85a10422170c53d8007081a101c6798cdd00ce0c8c5078399072a06bc25681fd0a4e17da027c007109e0b040c880070006013c206840700b201a60f2806880b3213c0c88cf704a2016442786450546021202cc6450be209444278233019e0392027c64500062ed4427800719e63374033802706460a8c256804f081a) (ReplayFast.packedGroup 6 0x20445a986c7265e1c1c8d581090f522de46388091188205cc9608099895231f2048c5250aa233b4344843502f649e41b48541251e19aa034c04b07be0f2c04884d90a5a51ec1f380990d3e01a204cc69f0da21a7c0b584b118a9024634f81bb011e024404c89a5168e1b3c99740998796232c4e683eb026902461f993f512ca18d40838091134a1bcc14883191ed10246465846f13d5023e1fa946480cf1b3c359406585220c5c990908b04aa417202bd2db1145012e1ef81db00ce015c55284d9132e0c64578829107be0fd4025887510e6060484783e915ca229c2d4807f166a0d9c0328635264a0a4c78b8621200d019e02b8067141102161f694b880cf015c578805f837a2314831405787be076c02f805700ce136450c406794d61a7c1f6816b09622a0a02fc0570a32019c02f840b07e60fd4620885116a501de18b922a80bf0f2c0fc8b53096231dc30b805e80cf015c34f806708160f9c1fa842100d305ac2588b6680cf1a7c0dd83cb00ae14640fc897f096211b45b340638232055a02fc0c9036a4f04383870d02121ccc986879105f605a202bc3df03b6015c064805f14d62604a2b81bb0d3e185c2708517099229f42548a8880bf015c02f840f13a9017e06483cb23361ea48d5877f244e14aca01405787be076c02b898100ae0f2c0618a8314d606ec99791ab0f522de453e86f51aca08aa02bc3cb00ae279c4ea805f07ce0fcc1fa813480bf06ec40a88130a3206042aa87a923564924900813f02ae01662a593be80af015c256805916f201c43d986ef023901660858c7080af042c63b4055a392313a029c9d523922732027c38d27e9012e9a4849c80932bc44658996807f282c8e18e01007e2b9a023c6cb0f15011634f81bb0ec500fe50587df00de4b1455d403d8272027a018c1b502de00c201ac515028e28f40e840338a2a051c0ca40318a2a48040a38a3c805f0ee4625402b828e4cb45bf402986620e7a003d1c918ad001692285128007015c0038003005600a4002802f024e033401a402fa2a2171c0328cf305aa4e34021803f25ba045c64c821b024e0112002d15105aa019420681251bf2011c2e385c90ad224f40218cb909824b74735805f034e00bc07b80050d1500a602b800700564e3403282110062454416a8cf30ad215dc014826d175e2ec42ca86010416048c9af402980ae001c015938d00ca33cc8a885770ad20b5401882110006021401e82a90c020f9c0148baf24ca00cc421804f059500f602b80070056019467980e50063101c02b8007005610349c6806519e604a416a93f500d22cbc01484a9136a2f24932881700a500ae02b8007000600ac13d9135041603c42539338805700c402b800700ca0844001803d0096012489a820b26be4c9464c894d0c6a2cd41278569267a00ac7f78fff009f0bcc80b4049809600f402b800700ca013c024935e809f00f400380350005012e01e8007000644d4091820a8093283c9cb403d800e000c01e82df0152048c97d403d8006169c0188057000e0194108803d0096277c64c894d009e060431f81e5016604e42b98048809700f40018057000e021413e85a7006201942068407165e18fc25484a7228a012c7cd824f0ae6171c31480b926d1012e4f8805300aa039c64f403d80ae000c2d38031000e01940258c99129a03b4258803d0c5215cc3028049a752093a01ec2110b4e187411191ef00724da2018c057000e01942f8803104f600f403185230092047c35140498006015c003803104f600d689a820a806301642f88057000e0194001828d010a018c360803101da019c024803480c72f6422240358be200c493f865500ae001c032803d00b2080c01a806280cf2f5c02b800700ca00f48088c8b1d6227840388a788063000c02b80070be20a34042807900b2019410880ed125212c425993790062019c03b86290a3e15cc5ec824e810b0b4c7c6407780f2019c3148573020a215c648406780f217c4111882501a5018e0278311132101662f88057000e0194206803d080e079402581fc80ab02dc08a82f31e39014e7638ebf05e63b82025c00702521032023c4070e121034015820a806b1a4c28f8665245e21a412740318226430a003c053006a015c01887f90a7217142e4800700963264023821b2882526c33b949c8097015c02980310ff2171c0308cf30a7200d4025400780ae014c01887f90b8a01846798539006a000c9fa8037179227c4023831b01b6001a01bc7f90b8e0184679803d0c9500c6029803500ae000c07685df006201544ef8c99008e00dc4b28197020100de001829f0c0e086c2a8827f0bbe09ec1288061042251cc1a585bb0b6217242e3818101660a6c1518625096a112423284610a1a00dc0f180d51e5d01560768003011e014c02b840d080e09fc076827b00c200d4001820b0c0e01642a8821b1f360fd4a3985bb00ce0a842e485c70c4a003400e850926d20154031405980a6015c203827b041603a4001840d006209fc076803513e2348c1518077070a283c042810f03fa068c04882ff00b23d7c3e38f7481233e0c0888f4880ef189413d827f04a251cc2d885c900ee02440d081a7096a153c251853f232901de30382a301321124230803721924314819937d1e5d00de08788490b16174c3df871f00ee0874090403181da177c0298057006a)) (q (ReplayFast.packedGroup 6 0x55c66083750b7e476c1ef851109321f54027888910ba2144482404f814e366c2df867d253e33748ed81db00ca0782025c0050796025c2758c6b15fa02445ad804b13be080427781ed191204fc2e7404b800a025c2758c6b15fa013c002809709d631ac0488b5b02f61a242a8808d01520d540258bae8153322464a84b1191e11fc2558c928123001404b84eb01221f8c4a6817b0d1238e4054409781560014a1a85270cfa473c9118377012e02dc28089290faa02cc49040b78022004c3ea40b3800a19f49118377012e473c2168929096212ac3ea893f128622344a3847f1275025e33e91cf286a149c0bb892d035606b43ea81f50032004404b40ab989231ac57e80ab16b605cc94183eb0e2a04248d587a715fa2d6c0dd83cb0166489c5bc8c8f095a3222059c9df02f212cc64440ab98d602443f18c49000a0f2c0bb83e9009e02ac05989df01ae2ebc11e831b016e14e412481ad0a42110a06bc1bb0d3e4a3c644851716f2515c3d387a9191e1d5c8d58625078a1b4c0e740ab98920fa40bb80ab0166277c5d7831b189208f405b85390492091c0d691290ad2002c2908c89087232540398ecb1d1e3b4205bcc4907d23f7c83482571ec203cc64984a9094e3224647851728ad02ce4a6894b03ea47d40d440ab82ee088c947838119120c7c04fcb79039252da027c13f02c249241a68c94809748cc04f820080771a7c31386b0800b001401d804b01561264059807f07e60dac02740b38076012c05591a102ae14441ef8005016e076c05989fd142a214452b40b3893246840ab83cb03c202cc4dc83e708060394a1680d715bd03965a180d787564472059c889120a02cc42e40b78076012c05583df000a076c05b804b07be0f2c0f0869f01ae1e3c4fd89f307d6113206bc49923420f7c05380d71372100c43f40d7903a0cb4376882c816f012c24c91a102ae0f7c05383cb03c202dc4dc83e70806034c02f8a9907560a447f640d39aaa051c06940b7865a19546aa805f108d02ae1ef80a7234219f498783f509b2151c808863500b626e410794c91d5225a40f9898909f20a4c31e8bde80ff1a2421892091c7100ee01d8689000a0f2c0558c6b239e415c03f8ae914c22e745a58c6901ae3192055c03b000a0f8c0558a77106e20d451280e5247a02a41ba868f03fe3f52055c03b000a0f2c05b905700fe02ac3dd8a9c815702ac8cd40e5a0ae1392055c7a70f5204248d580ab20c62d6205bc0b7129a252c1f180a90075035e03a803080ff01fc2d440cd8976147c335407f966a4e3403f40a7a6921ad201dc0a70cfa00140668a592342473c53a8511097229bc4ff83cb14c21a7c0dd83e901ae29c4a2b897d095629cc0e3846b274e00ec3c2849681af29bc51284b112fa2de403987b30dde129c1268a72819b029c33e80052342473c28c83e30546033457a886110ca2b84558871b00ea05c41d585c1132212ac57c84b115ee114c0cc8abd01f203d40a4814117c103360668c65187a450c5ce40cd879606ec06b80cd188e311490091ab10d903360b883ab0056033206bc1bb07962eb445c8b93116e0fa40a3850501a70c9c32a831f0ce903368a18c86814f001453b8c49175e450c64486390966277a002c005019a012c05383f30d121a4c34c836b25a1029e05380cc810b06f404240cd81a6033406b803da4fe2ccc5ef865d0cc61264389803c81af0334069800522d6229a06ac0ab0455034e2f880cd800a02444a58a77129a31ac3f180a9016f1eec5ad40a78be2012a01ec03d2529001600283df0096076c33e8cd30be249fc599865d0cc60dd405b871328e626e435a86450ae6100c314848d0f41001600280a7234231a45308c3d02e217c493f865506ea2ba41468147017301ac5f54005800a0f8a05bc01b0aee004c494824f05110016053867d0446001405b8837106a17c493f89b927920a1433186b7027102de11191a10cfa0f2c93f86550cba198c05b8d5510c6219c38985f1279204e414240b78e362d649f58420800b088c05391a10cfa0f2c05b8a750d3e17c493f91cf0ebe191432a8a6f0c2a1894358800514e102de11191a10cfa0f2c93f86550cba198c05b88630e361a7c38985f1239e191457a86150c4a1ac40028af6816f14641e581bb0a0a251c4a4822b0e26515c2f89295101e0a343228545025a04c409382d70105029e1e58a7715fa31ac05b817d01221f8c635869f04462bf462483cb014e19541f480b90c2a1ac4064c6490fd902e60dd869f23361e9c3d4875723560ef205bc34d0155029e0488afd0fc631ac0dd869f044631240b8851907960fa42dd80a70ebe0a3414294730c8a01ac2e38625236a1aec09f853709ae137c28e94f0814f06ec4a6894b0c9e0f0c1e2831f051e47a49f785dd1c9e17cc0538e990d7613dc29a40b387de50b2055c1bb240102a62d48b3500fe18044dd8cf90dcd027e0bd84bb0a42058433581af011a0dac1b385f50906521412c409d96fe1bfc9004091854601241f1405982c20162024c3df0092076a034c1fb07be158c0458373272e2fb409980150962463a024c04b00d221cc43a8af110222a940de80490a5a51ec57283e729721d748d781dd01f612ac586406980960f2c0348933126a20445a9809113aa07ec296947b18820f9c0b9809d027e4a5c0d48ba30a7201da048c933126a) (q (ReplayFast.packedGroup 6 0xd40318c970cca415c93f8bb10966322c8a18c4a80c7051c2588c910896018a061c001000600d4060c3d514c102fe000802c8173000460040ab860233743224035800219cc05f80010156000c01686ab141e0f546428223188649fc2f8803502e2199467580b902ad02fe00080c107ea02fa060c0010aa602ac0608003005a0f546cf8ba5188632140fc8171075608f44eb85c1063631cc291832e818300041f880bf9bea00b2059c001014d02ae00080a714d900b601680028153195409f8068814f0f5400140a38bc221a204ec00117fd025e00087588123000427f408d80023e6a044c001080d021613d84c080ef19ec32d406980020e0a033c00107c9019600083e080bf000472e4057a3660e6a028c251098d013e0fd849e80970fcc051403b8cfe1c2a01ac001027e051c1c1866502ad00c60008a0e805f0f6c001401587a2000a004c1fb0a7a1004a3d40058136301a000c0050002013c636800500022f946428005000200245aa8af3036a00541e5842d190600bc04b89d6805f0054017800903f60192017c08d0a790056000800514da00140008c85000a00240008b5518da00141e58af3036a0054621802f02ae199493f8693174a17bc8a18c72802b415c8e88c8318e626f4018865500ea0052004c005000200d45368009009e31b45f281f70096321201ac001000a00244eb8001000a0f2c0278c6d17ca321457980c30076310c0b8803502ae199493f8693174a17bc1d585c118e500d60618e6f006a31e403884ad18e500ee8e8905718e6320c3bc8b788013001400089371272002453694d5190900260028001190a0014636804f03f22f942a99459188600240ab84bb0a3e199493f8ba5260a01da004c00518da07e4a2c8c4315e60f2c0a3802f036600240f584f90a16482434c86550be245745d2400981fa0022017c1710a0a027432a83ab002b49fc5d24009800a31b40fc9459009e2f9449b893901fe002493f801506ee0dac8b1400998862e9416a83ab28c100060028051193200ec0008051000a0f2c5ae8aff00ae278410080090d2e312c0178c9702e614441c7405780a2001457f803b16ba000402b9347189600bc259817302f2322a02bc03b000a01445ae8aff0002325c2888057189600bc0f7405782f6024201dc00500a20f2c0008aff0a4e25544a8920313c2002462583e307d20fec21e815d049248145d840098376253c4a98681268e325c25c85110baa4c242e685f10bde2ec46458b7900e61e9c3d487ab1aca01148d587e90eea02fc06081cd00763cc422a81430bfa11040044001800a014464c8001000a014453c851915fe015c4f094571922189410283cb00be49fc3a48c07095a026a02bc051000a3264002805114f22bfc1e580571896017c93f8bb12286018e2598c8a80bf19543328d55192d015e0028aff20ae474464b84b11916051c2258c90800300040ed405180023b9200ac0890451000615183e3002a000400281f703f6018c0008015000a10b4046815703ee07ec34f93a10f4e1ea408487572356014455392cb1331014604286b32506273a000c015000a017c000806700962dcc58a89f100ae318a025c2a3009601442f885ef197a52748e682a30f42067415d4067802a05dc15182c9000200141488067267e27c2033c01502ee0a8c16480010f1246e415283730f41000602f8005081600042004065881600142004001802a017c151800502ee0b24034800110fe2f22000c291000224a42a9852723725354982837300ca230a02fc015000a14f4a2c805f00c72dcc46589f080bf005429e869f000a102c1f380a9162900a6342802880a34c24349837717dd012e293928d199606a200ac2a307c60f2c002801500ce1a7c02881bb00be012c03180a70e0e49244d8874712fe2da2053c75712fe02162d28b4880bf017c5b9406380a206ec82b806280cf001400a8a0b14361a7c1f6808502d61d7454291af259a03ec2538a8a80a3017c5534027895a2a1200ac2a307c6005434f8005014e01440138b1513e2019c631402785220a8c00283cb0156100c013837706d6012c573899907d20c647d890b9211e081c1d5818f1a464d248348abb26463b22013c2a324fe1a4c90485ef19ba009c04d8e8d016601bc40b40b3939e19e44da40ab85220a8c00283cb01560dd4025899906320a8c7f48d23091d02ae93f86932412337416484930c7a1ffc7f440518d3e00140288b1518c60fa4054c16b09623292028c00503f20a8c34f83cb08160f9c06480a9015619541ba86b10c2a123c02840ab854649fc9048abb059221fa054c2a30d3e00141e58e59009605ac3ae927f24121c3c164924910fe1d1c5df40a78d3e001452f8a0b07d216940b5875d150a1c3c35984b11305009ea3181c30531005615183e303061a7c00283f1014e2364054875d015600540858b14802b0fc446c818305461a044ee83a306d60d9c93f869319e6005401382990c860a4a055c3cb133227c40dd8291078e2772054c0050f5e1c3c05486b316f22c548e88b04815300141e5899913e206ec4d8905701a9029e1e5800507e2282c0dd8a9111b2415c4c18157012f030c6b2409180f64994340837706d6461c1d088e311d50236201807b06d6115a027c3df18d9012e32a86651aaa055a024c6630bd500f62f8803c800b012c0248005085a) (ReplayFast.packedGroup 6 0x2de000801d021a00142938d9b087a12640ae80b70faa078466e8019041e084ca128905063608f40678e5120dd039600e8001005a000c1ea8005010e06d406981570a22310c0b98df507ce0e3a069c0d307e637d2069cc850d024744077929f18e62e94039831b03aa046a043cb5516a6222444587d480c7021c00e81570a22018c069919a80c7018c043815714aa291c0738a5281bb019c01640d38f561c043d491ab0f4e04240da814702de1e44a6681ca810f00740868157000a018c5088b39167e021c01a4063803a0004002810d0d2100760ab801d00c6037406981b5096e305a069c0e901ba055c00e806300720dc493c815701a606d425b80e5148e0f2c355850281bb055c00e806301ba275400088d700061aac2818a6a81bb03a40ab801d00c6001424c80ed100a037403840ed8cfa473c000815711ae000c35584b10a0629940238a6281d303a40ab801d00c606d40ab84b7183103a60ab801d00c6275c00088d700061aac2818a6c80c700144cf8b5500c62ce401c814d0cae49e4a118b430f2a1b5c6978a1501a62d4a031c00516a600145aa888b11121f5433e8a15239e051c5a6844b09622d3a00ec063016600740ab80e9007249e40dd8511096e214460640e9837612dc61d4063816600740ab8005298e018c01c9279000a2cfc5a390b3029a0fa4a5b83512845018e0028b72803b02cc03180d30039011e9d091250a25007603180b3008e06ec0ab801d096e14444e3947b07ce07bc607401d82ae144403d801d0caa487c4e340638166011c0ab806301cf0dc401c9279037612dc1ea80e587ce1444a1688511489018e059804702ae039403181bb07aa12dc52a82b9181d03960dd84b7138d018e8e88157016606ec25b86691852112c2588c2e808f055c0598063008e034e47c861e808f018c002851101a61444002869f134e2d045a4814d0cae51ec26583e7008d034e29e807b03f6195490f899c80c7018c043c37107ce001424c81bb07aa12dc508888101a5018e0dd8005096e2d0202bd363009a06a201dc005167e109450c402b8002021c0fd83630ac608d402b401d8a4e07ec04094330bd2274c34091d5003a003c012813b090e00ec1254005800a00ac00a8c6a800b00ac00a8c6d1246248400287d500c5025e2168c98805700540598062802b00140fb8771000a07dc04b8015190a149c3c4843d201e039c60c8c43126e24e49a28ba500560392073c1f70002103204bc00503ee025c00a817701da102c1f380f118c6039c190912701d252da078c00503ee03b41e6840b07ce025c00a852723721e2415b843d027e403c699870723561d5c3d480f116f203cc19083bf1fc23fea079c789237207dc48f891d18a2009c2f783dd1faa2e6a078c0ed000a46e409f8d330e0e1d5c0fb840b07ce025c00a892900561a7c8f6891c81db00140fb8097002a30ec48085270f1210f48078903181e00ac4e38027245a2e3a015d1b903ee05dc8e987d70055025e6cf809681d31bc464f40e7837630ec6318bc90e8a0f641c940e58be22ccc01340718002367c016402b8a4e12f4382402782ee07dc89391b9081a028c2f8929f24fe019ca39867b078216ac35782db0b0619c4322860b09a618bc4054015a8ba0016072800500e20fd41b88039004e00ac93c930f0d7e1a1c34180150a3234ac27e8c4081ab275482289cc802b00e493c89c50c6a18b460b8c33220e005436681db0e822e3204bc1db002b025c00a40c9a4fe17c4a3985ab04720ac4005865280e3009c28c802b000a00d406a8071019103566958c8480e3033427d8156806b146461d8c19138e515c1ea8c2f095a30a40388b790f5246ac92480d5027e1dcc253841924f630d2013c005004e0fd41b88a6b004e001401c930f09ee0fd41b880e7079a000c033803509024c3c34383f524f24cac4208a5d03020c840288741145900d60ab817f0cae487a013ca6d01ce03b40748a5f0d3e009c3d38757006a47b2013c02b130606ec5bc8a7f01e21c1c2548a8b0aaa1384951802681e30f340dd8d33244e04fc8cb8a8481db03a454880cd83060fc42a9851f0d022f6406683a281d329b40738157037612da073c00514aa0fd41b88a528057039426c802b01cb0014031c06500060f642b2402ba00200ac0318519019313f4062cd2b1885018e548802b200200142558a6d00c62a2c001806700c6000c0dd869f14be0fa41c991ed145e1d6c2f880a30f0e51cc16e84b30c8a29fc31584b1092a2a12015c00514aa30ec80084ab00b6306461a83d50006019c4808c19181e00ac0ab851f00ee10f474c84b31852450c5c785f10c8a12c431586c3185d00ae1ea8171005635541d5865524fe2e3a05fd305049212ec01d406387b2295201ac3e914d9001601a80bf00c603a40628001000600148d080e6800b000400180c1018a051c07280c90c4a001432a9286800b000400180c1040a49fc118874d0009031664c820514f227840768c91233603143d485d901e2256464b866524fe3c0c5d88323249a01bc75240f180021aac00140ed94f22784102862501da325c332927f084e1d2c00240ed828e000400186ab250d018e031803501d3000400180c387aa31aa031c0c30002000c01a80630cfa12c406480e5233e039e1ea8c6881cb19f40a3844b239e035e1ea8c6481930f5463340638186)))) (q (q (ReplayFast.packedGroup 6 0xa600c8007005200d48e4807c806b006400480070052303434a8a528053006400480070db22a446958c3a803300240da80070056321460b8c770db20f6462083ef02e64fcc0bc871518e246ac259922713a9002600080a70012006400080070056235c63b89d500c628e428b803480130004053801d003200240b08521248605ec25d855109b61a241f984351d9e00a48ca824b017636f4034866700a5006600080a7000e00645358519019d00d604c8c708033023400080a700133214003c01d000e468401c9279000a00240dd83d50d3e006401a8499068e50d44408885072621e200cc007003a468401c851f0cfa0dc40048699236e03741f392950aa2001401a8499254a0d1c8e7863d0032083c109844705ce061405e816d06562fca01ac01d0976001c8d0803924f219f41b8851f00120f540018699236e23dc90e8403000a0e1c8e786610be20064008820f059a0782004c01d000e147c015800500122224445924a801300748d0837107ce00e494a867d036a4a9421088f914ca09045334007800e00145aa802b000e002401a8037036a306463c8c4307b205cc02289d71472489c63f91ab09521ea45bc8c72808b12cca3d8c7307ce05e201bc00518322d545368597188500d60008009000a0f22004c007003a147c25d8681006a00240bd91d117b210f429e91e703f6005c22b83a1006e06bc3fc840326c61d8400183d91709005e8bf913b002e06b2004c035000e002400e851f17b229b460c805f174900d682b801c801300145aa4007837600ac1ea80030002013c01a80070012489ca2b92b10e0e145c084928318ba12a46284009809e00d41ea80030002011402b800500ba472400489ce808b00ac02783d50006000401a80070a32515c02c8045138d016601a804f23920312022c3d5000600d4000804f096605bc6958c0f18520fac0bc403587aa000c000801d0a3e479c03b8045021a00d48e8853d00b2100c007913b08ad00d6022810d009e0f54001800123a2027c01a4045803a147c34086990b9a479c32a804f005601c48e8853d03f627a402289e480e3007428f86810d3217348f3865507aa000c00091d117b201c40228c2914fe017c5dc40458d3e0f5428b85550f4e1ea43d591ab0fd21dd45f986b108fa11ec22884e7008901c66178a85177e017e28c80ca809f0f5400180010d3e06ec015801d000a2da45a0804f1692411450d805f134e489ca2b870709c2145c951809d09522db202fc00516822d2482280091435013e00e851f000a474421e8b630a2e515c69589a7009e286a02ec9c7181e0fac0b984b302f230a202bca5f23922952003c007185d00ae052805f0072021c02b805d005649e403840a5810e015c642408780ae017402f802b003a00140438039252a18ac081854b0aa200e44f6867d014a4a944958346810f007428f805700ba017c015810d18320f64256800318e62de43d387a9021246ac3f88a6d02be129c03b8c7f00b2495c0b98c4280af017402f802b00ae021c01c9279095a13bc02a4087895a13bc64f407d8852297202bc3d500ba017c015810d003a12ec002851f000612b4043815f087a01dc02c807d0aa20dc433e8cc1286a100c47b882300ae197c0f0407d8d3e02dc03e84ef18a1021e02f802b00ba12b400e8005014a021c04fc005021a07f41ea840b07ce511c2778a7e810f017c015810d006b00d452a405d800a01745a9800500ba222c444805f003a2d541a380a480bb017c002808701ba01745b9803924f212b48598b4716c20fa404f405d803a14842a580050c4a12b404e8b790f521eac8d5877517e6492405e813f2822129c3b9841900ba2db444b834680bb145c21f927b08a201ac2e6805d035902764498891068e2d8a043c05f000a021c01dcb730db200ea043c01d000a029450d8d2b1681017e01580010006001400e810d00be0f546428b53011a01c662084ad1bbe4b7c638405f8a960274a4084d480a7154402f83f30d1234ec21a92431d9e17249e98446805712c40158071003a152c00280870aa200e493c89ed017e0d1c4e28053134902fe00287fd0fea20048e48804810f00ac258801d00e2057c290800513e2271c4d389d7095a0f348e480770006273c02cc17b0d02479c5ec853d0806115c8de917f1cd606b2015c01d00e214840008be300b20584001802b07aa2752038c0710962021c4e2898113e21b6406a4087810e01c4258801d000a029405f89d6814b231c01c867d24f24a9405240bf87aa271c4c183ed288d01c600284b103fa01c204ec7ef20ae1994a6d927f013a01dc0ad833c810f00742a58005096226943fa87f7134e1fbc8d08086814b187c318867d0fde15442a580870032008c9f48187232e111c0c240878c3e147c330932927dd015602a8c2680c7510c62040378a4e4744340807b02f62f640d68037074244ec00bc017076500760ab8365010e018c00e81570a22034c01c9279017e02944288c08814b0074031808701a602fc002803924f2055c052939b01ca316c277861a81cb00e46cd867d0bde4a942778c22817f00e493c8551000a2ce459f8b3707aa149c1b894350006100c58c80bf2459034e043801d02ae14440028c191682515c61784ad016f13bc614408780c60004001801d02ae1444002802d07aa021c0da80d301ca02dc067c8511881) (ReplayFast.packedGroup 6 0x55c25880268033001c00a80890802005400080030d56002400b88d7234219f40ab91cf0962006400f8aa1008e2a7a00fc01f008e1eec576401f8f762baa00cca01008e280a00bc017000e2bc41948a08802f00241b18015800e005456e8015002e27e400484d9152e1eec5694015800e005c00a801924fe195400f802b17b2147c0ab9417141500ae00f8015001200642f88b330146001c02e81f90956103402d9473059e0b7416d86450c76182c0418127253635ea00fc015001200642f88b3324fe001c00b84d9125200dc3308157003e27cc02b8a9a803f002400a80190be2187c2588b33125249fc33081570c6a10bc32a8007002e505c4fe8a05140211fc5014019800e2c54004800709b200dc02f40178012001c00a81fb01164a3494f8b15002a00240fd808b251a4a7ca3c84b10ac6154426c84990a5a00e420686bb0e82166c397945f27de19b426984cf02b202049ee80b101690056003801915ba006455d8009002e00c40fc840d11b20fc400f80190056282c5798ae7002a1e4c020403180322b7400c802b14162aec1d680170062474400c802b154e282c28c816f15e62c143f090628063017400cc009002e187c26c804b03c20c0432080188057002400b81fb0a4e10f4003853d049201f415b801900e2005200fc0ab05c2158200bc007162a002426c804b03c2007c1e5801715e1007e00484d90006017c0228ad2802f005c55291fd15ca1a7c0de8390802f2b941d38ada802b2b9c579945315b9003e28980a9089500260038009002a003c0008223002e17c493f840d009233ac142866500c2055c00f833b0062220a00fd27f0caa17c400f86450c4a18743cc8027a7421ea42ec87772605003e004802b002e17c493f802703060fc48e882af019a277489d8e95001e2b0a013c02b002e002493f945b0be22ccc00a887715ba2b9c5798027079e0c8450580030752146c201803b219d00ae00480170be200540158bd924ca147c0ab8999154e2b74505816f007d00ae00a805c802f2c5400ac009006e005c0008d9f1bea19cc0fe8225132e496c5528b0325be005200bc037002e074c1fa8353081600ac5728af107ea4cac1f491fd15b60ea48674017807200dc0048499002e50d42f8867d24fe028c0fe8b3328e64a94330945b081a0b3c16d810702ae015402c86fb010a01340778f531ea20bb47a7404d95322a5c28d89f2802f2a945728af123922b6a00acddf00d100260038017001200dc55d4009802e00240268015002e0782026cabb1572078402886728083055c03b833680331a4c132804d04b1005e003804f008200244cc80530002100c56e8019002e47440fe8a0b0136033403783ad02ae059c0a58e90803301740fb801880a7013c020840707ce014c50791d113320c6c5538b0501de01cc45d811a80a7013c00c8041009e149c21e801f0006266412486ad06362b9c11e805300f241b2029c87720ca41b41d3861d0d7a2b72027c0090082013c028c00108060dc2027c009009e19cc0fe404f808200240fb8cc11b36007c24c8b7529621f542bc863d0a1e35da020cb15001200dc020800108060142020c037001219cc203899703fa0f9c2a88ae5154a377c18d823d01de1c5c08487350f4e0c541898b790c560a3c581821b0a4a12a49828b2f20dd005e293817b08ae01ec8e8801680572a940fb8a0880130024015840b07e6001c55d402b800e0104004802b081a00044cc8b1514162b7403783ad23a251aa020d3c7001100de04686d88013001c01b8009157500de004877103c100260048037000e2b9a01bc0090056001c4cc8a0b0756018a004c009080a0fd4020802b000e27ec4c68a9900de00da020c009080a001c6cf804e8013014c3b8802b000e0024572402b805614f4020802b000e01f60f091db15750106015853d000e010202ec05d15e5010603e802b0a4e1034000899915ba0adc21e840b049210047c3817723721e2418d804128be0f7412c8253047501f60158d9b081a0004038c039152900ae015840b07e6014a015c00700562c540478aa48057074c0f08007132e00ac5724069a5962b7a031c31b1ff9017e2118af0801b0004006822d01b20b8a00fc01f0022083c10992f901c21894172405d954e2b748e48ae680b327f456f91c315a501564c7805512e9015e3c98a9880ab26343c9898a80a7001c58a4051962a00e499586bf0c622b9457891fd00a1013e128867d0c3e0fd401c92a5060248ac083823d06363d3c3bd89848013265c5048009154901161e78ada80770fa45794037863603bc74b8f5329364e4a015c0ef245a0c6c16a8f528033282c55d8ae70c722662004c5191bbe1bf40cd4007806a006434f83d503760024003802b000a2d9c59f803716e600e493c8b4721660fa41c981b1064e2c9c3ae813f0e1e158c91389a4806f00d400c8009000e001401d403581660062014c001000500660028009000e2d4a004c0070056002400c8029006a00dc8e48045159e2732022c0190052001c00483ed005600d434f81b50966015428b81790aaa13a43d392a3071500de015800700120064014803507aa06d460683eb250605cc38a81792356015491384b3138900d661691c918a900a600c8009000e00a401586d9194a00d44f88a3928ae329c28b84a9193d00d600e81fb076247ec64f813f2011)) (q (ReplayFast.packedGroup 6 0x4b8a019c00f24fe4a7c32a850b250e04fc5f8879d006301340028040805f145c007802f006a0134002919b00aa1ea442885d900b22f6493f851f0caa2564025402f801e450c02c807523361eac017802720ae012c380804d000a00cc0b78054805f1c0403a83ad03260514026402d80aa016401783ef1eb5007e01684a2802300c400f800a8007000c00840598006312a00fc003003d015e001807880ab000c5ae40538006333a028c00300dd00660018018809f000c04b403d800600f2026c00315fd012e0018c968093000c2c24043800629e2020c003040100de00181fe8063000c4c8402f80060ffa015c00307f100760018068802f000c648401580062bf4061800a801f000c64c40098006001457e8003000a218c00e8073001200e401d8029228600aa004c003002e000c00580690b0a002401b80d1002a001401d802b005e466c3d485d9006219f48cf800f0e3500de06886e1011613dc14680370e610026001800b000a01a4068858515fa00a42f886a3158600242f180808063000c03b401d800600740188076807f000c086809b040a3a82018c01b07ee00c201dc00315ea035c00540298052006a01cc00b00061cea01ac003176100260298008805f000c0028af68037000c00bc01b001500260328008802b019402f400780ca345a001c065000e000a008c6a105d5002e03280028013002c174400180ca000400185850081000600b92070d420024000803f004201c43c180148003005c10780110002005200bd2070d424044032801700ca000c00485850c6200ea00bc371000602240344015a40e404430482b500ce213a003c00907b60f4c5788065002e101c001840d24fe17c4004885d002a2bcc024865d044a1c4c2588006802f005c56f800910ba2abc0328003002a2bcc33e8029239e27f48a18aea805700144ff401f87aa274200dc027079e0f64574400b8c1a1912003c645000e002c036801b00c20024000820b0b4e00ac0288605005e007c01a8039252a000c505864302621a4c02c804c807300d4000800900060f4c578402f800200248039295005e2c2c06389988057018403680010416169c015800880170024042800b0057180c028400b8056005c004806100da015400d8083001601fc12884070006190c01c85b3009e012c021937704f604c402e805b00c60cfc2c585d10f861d4418783b7031207f40f282f91dd5013e004807f00d6015c02783410d560d5c02c804d076e1d543cf85d70892113c8a2805a80af002402b835723220d643e180270ea20db402683b680c7023c787405b8a520a9c7904055810e3c9a01ccf2300723d12005c0850012020c02a805b0002018c03680610012002c125808d010e0c14047cf11054e3c4a043c0871e7102367938f1705f23c3a043c2a71e9102162d3808380da0184040c065041501b6036800880c300240328061081901fe78d8f2d054e3cf201cc2a71e69009e00380271676001456a4027800e2b540038c2100fe001c01c80270c3e481c60d862b07ce03ec24d81d680ff001c60f407d8122004203cc09b020e1df473f874d0f01008e011869280ef001457e4073800a2b82038c00106e10196015806480df03044ff406987b60f4c574406785464bb2006c00d03b5002600481da80c70a8c050403b8076076a030c2a31d45017e48781da80bb0a8c8b4405b85464d0202cc2a31b85015e151914680ab0a8c11a40538c3a076a028c2a30c51013e0278f2b054e3c62027c2bf05664222026c04d0097012c15f82a71cf1013602782bf05660132027c531054e3c6c0c78ef0809b422c0c78fa2809739ec1598ebc8027004c03f404580260a52020c0130b1d00fe00981808077004c74c40378026393a018c013137100b600986368053004c3ea4025802648f2011c013114900860098b74803f07ec00dc00900ce103200ac3db0029004600d801f106a1464478820f0046004410a886302c600140a2888d03fe3e247c783430cb1007e00d801f0036223400d894b121205cc1078211015e22dc12c85ef1276006c4a8894b10c6009c30f8371036a250c31583e71329007e0028862803b1a24108821507ee060c1d2401b8056006c00481db07ae000a00dc009005a214a009c01d00b6004c2bd8025004215bc00d894d001212ac25380e30c523424014401d925200744aa801f015a007402d857d0b0215bc25387130bbe404410184ae803b0024009802101be016c20b857b082a0a7400e8ac50062128a00ec57b0012008414e801301be0074014857b0012008414e801f002615dc2b78089047200dc2f880c9258a2b0a01bc01f00b6004c2bb801b0126092c74684a90c86361c0ec401d8aee006c1f8824f003900c631f8028803b0024009802101be007c02d856f003612a425380951af608d42bd856f00ce18a400e40298012076c009856f05d20a4c0008238803f007c00481db00520f6c001801f0057002403340298052007c00481db07a6217a014c02900b6009c43b401f803e0cfc02d8955004f00e4a5d401f80b6104c404886711e622644a48511003e129c4a0401fa8ae248a00ed04703b500666348c650836319a00bc00903b600dc0038001005a000c1e98af2800f00240ed800700ce000c00ac3d707a62b4a004c015001202e400a80010012005c00186ab003200dc82b91d1003a) (q (ReplayFast.packedGroup 3 0x14007867d239e00ec00d91a10002002c00e807d001200dc0288025007a13d401c807500061a4c32e866300261c4c2a192950a8a00ac1ca8245000e004402b809b007e007c74d80eb04ea0eea003c4b1001a19147ea8433270a036c74f80070031004e00d86930cc6008c31680448007006c34780210026000a007c005001601240144005802e00ec007804d000a01540138011006203bc8e8802d0952041a013c017096600ea00bc02f0086005c027802700160f640264017802e0154002804c802f00bc021804b006600d49d087b30dde1e9c084800f008201349f9805900f6195402384b1002d0106008805301de) (ReplayFast.packedGroup 0 0x2a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34358 : (runProg 6 (evenMask 217) (s34358,get4 s34358 0) p34358).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.H3 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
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
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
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
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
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
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1078 := (m.upC 20 1 [21, 4, 52] (by decide))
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
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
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
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1270 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1290 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1308 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1319 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1320 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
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
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1491 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1492 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1525 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1526 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1527 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1528 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1529 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1538 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1539 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1540 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1568 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1569 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1570 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1583 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1584 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1586 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1589 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1654 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1676 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1678 := (m.sepC 32 (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1743 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1745 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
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
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1874 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1881 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1904 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1905 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1913 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1953 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1984 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1987 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2038 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2078 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2085 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2087 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2088 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2091 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2094 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2102 := (m.sepC 40 (by decide))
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
  have Z2193 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2197 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2198 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2200 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2205 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2210 := (m.upC 42 0 [43, 40] (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2218 := (m.upC 42 0 [40, 10] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
  have Z2224 := (m.upC 42 0 [58, 10] (by decide))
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
  have Z2237 := (m.upC 42 1 [46, 10] (by decide))
  have Z2238 := (m.upC 42 1 [34, 58] (by decide))
  have Z2239 := (m.upC 42 1 [34, 10] (by decide))
  have Z2240 := (m.upC 42 1 [58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2327 := (m.upC 44 1 [60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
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
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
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
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3160 := (m.upC 61 0 [60, 63, 53] (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3171 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3349 := (m.bitC 2 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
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
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3985 := (m.poolC true [7, 19] [16] 0 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4059 := (m.poolC true [11, 19] [32] 0 0 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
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
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4263 := (m.poolC true [19, 25] [32] 0 0 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4359 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4436 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4488 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4528 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4585 := (m.poolC true [31, 62] [16] 0 0 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4587 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5890 := (m.poolC false [15] [40, 46] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [40] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [40] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 15] [40] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 17] [40] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 18] [40] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [40] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 24] [40] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [40] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 30] [40] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 30] [46] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 33] [40] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 51] [40] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 53] [40] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 54] [40] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 54] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 57] [40] 1 0 (by decide))
  have Z6029 := (m.poolC false [5, 6] [40] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [46] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 15] [46] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 30] [40] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 30] [46] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 54] [46] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [40] 1 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 15] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 17] [40] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 17] [46] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 18] [40] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 18] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 20] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 24] [40] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 27] [40] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 27] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 29] [46] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 30] [40] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 30] [46] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 33] [40] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 33] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 51] [40] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 51] [46] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 53] [40] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 53] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 54] [40] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 54] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 57] [40] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 15] [40] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 18] [40] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 24] [40] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 27] [40] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 30] [40] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 33] [40] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 51] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 54] [40] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 57] [40] 1 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6238 := (m.poolC false [15, 18] [40] 1 0 (by decide))
  have Z6240 := (m.poolC false [15, 18] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [15, 27] [40] 1 0 (by decide))
  have Z6256 := (m.poolC false [15, 27] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [15, 29] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [15, 30] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [15, 51] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [15, 53] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [15, 54] [40] 1 0 (by decide))
  have Z6284 := (m.poolC false [15, 54] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [17, 18] [40] 1 0 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6310 := (m.poolC false [17, 27] [40] 1 0 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6322 := (m.poolC false [17, 33] [40] 1 0 (by decide))
  have Z6330 := (m.poolC false [17, 51] [40] 1 0 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [17, 54] [40] 1 0 (by decide))
  have Z6340 := (m.poolC false [17, 54] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [17, 57] [40] 1 0 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6352 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6354 := (m.poolC false [18, 23] [40] 1 0 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6358 := (m.poolC false [18, 24] [40] 1 0 (by decide))
  have Z6362 := (m.poolC false [18, 27] [40] 1 0 (by decide))
  have Z6364 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6365 := (m.poolC false [18, 29] [40] 0 0 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6368 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6370 := (m.poolC false [18, 30] [40] 1 0 (by decide))
  have Z6372 := (m.poolC false [18, 30] [46] 0 1 (by decide))
  have Z6374 := (m.poolC false [18, 33] [40] 1 0 (by decide))
  have Z6382 := (m.poolC false [18, 51] [40] 1 0 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [18, 53] [40] 1 0 (by decide))
  have Z6388 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6390 := (m.poolC false [18, 54] [40] 1 0 (by decide))
  have Z6392 := (m.poolC false [18, 54] [46] 0 1 (by decide))
  have Z6394 := (m.poolC false [18, 57] [40] 1 0 (by decide))
  have Z6396 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [20, 30] [40] 1 0 (by decide))
  have Z6420 := (m.poolC false [20, 30] [46] 0 1 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6424 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6436 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6440 := (m.poolC false [20, 54] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6444 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 24] [40] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 54] [40] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 54] [46] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [24, 27] [40] 1 0 (by decide))
  have Z6500 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6501 := (m.poolC false [24, 30] [40] 0 0 (by decide))
  have Z6504 := (m.poolC false [24, 30] [46] 0 1 (by decide))
  have Z6506 := (m.poolC false [24, 33] [40] 1 0 (by decide))
  have Z6514 := (m.poolC false [24, 51] [40] 1 0 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6522 := (m.poolC false [24, 54] [40] 1 0 (by decide))
  have Z6526 := (m.poolC false [24, 57] [40] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [27, 30] [46] 0 1 (by decide))
  have Z6542 := (m.poolC false [27, 33] [40] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 51] [40] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [27, 54] [40] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 54] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 57] [40] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [29, 30] [40] 1 0 (by decide))
  have Z6572 := (m.poolC false [29, 30] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6584 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [29, 54] [40] 1 0 (by decide))
  have Z6596 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6604 := (m.poolC false [30, 33] [46] 0 1 (by decide))
  have Z6612 := (m.poolC false [30, 51] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [30, 53] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [30, 54] [40] 1 0 (by decide))
  have Z6620 := (m.poolC false [30, 54] [46] 0 1 (by decide))
  have Z6634 := (m.poolC false [33, 51] [40] 1 0 (by decide))
  have Z6636 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6640 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6642 := (m.poolC false [33, 54] [40] 1 0 (by decide))
  have Z6644 := (m.poolC false [33, 54] [46] 0 1 (by decide))
  have Z6646 := (m.poolC false [33, 57] [40] 1 0 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6676 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6678 := (m.poolC false [51, 54] [40] 1 0 (by decide))
  have Z6684 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [53, 54] [40] 1 0 (by decide))
  have Z6692 := (m.poolC false [53, 54] [46] 0 1 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6696 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [54, 57] [40] 1 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 30] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 15, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 15, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 18, 30] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 20, 23] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 20, 30] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 29] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 29, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 30, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 20, 30] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 30] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 30, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 30, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [15, 18, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [15, 23, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [17, 24, 30] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [18, 24, 30] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [20, 24, 30] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 24, 30] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 27, 30] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 29, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 30, 33] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 30, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [29, 30, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [29, 30, 57] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [29, 54, 57] [] 0 0 (by decide))
  intro h16 h23 h48 h62 h64 h78 h87 h88 h92 h93 h104 h112 h120 h126
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u40 := (R u104 Z2049 104)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u46 := (R u62 (R u48 (R u45 Z2332 45) 48) 62)
  have u47 := (R u48 (R u45 (R u43 Z2383 43) 45) 48)
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have u128 := (R u64 Z3264 64)
  have u63 := (R u64 (R u62 (R u48 Z3267 48) 62) 64)
  have u60 := (R u64 (R u62 (R u48 Z3276 48) 62) 64)
  have u32 := (R u64 (R u62 (R u48 Z3280 48) 62) 64)
  have good : Claims4 f s34358 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4002,(R (R Z7336 u16 16) u88 88),(R u1 Z3 1)⟩,⟨(R (R Z827 u78 78) u112 112),(R Z4912 u78 78),(R (R Z827 u78 78) u112 112),(R (R Z827 u78 78) u112 112)⟩,⟨(R (R Z1624 u87 87) u93 93),(R Z5493 u63 63),(R (R Z1624 u87 87) u93 93),(R (R Z1624 u87 87) u93 93)⟩,⟨(R u49 Z2694 49),(R Z6466 u88 88),(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨Z172,Z4202,Z7534,Z172⟩,⟨Z1031,Z5030,Z1031,Z1031⟩,⟨(R (R Z1965 u40 40) u46 46),(R (R Z5740 u60 60) u93 93),(R (R Z1965 u40 40) u46 46),(R (R Z1965 u40 40) u46 46)⟩,⟨(R u107 Z3035 107),Z6734,(R u107 Z3035 107),(R u107 Z3035 107)⟩⟩,⟨⟨(R Z347 u87 87),(R Z4466 u63 63),(R Z347 u87 87),(R Z347 u87 87)⟩,⟨(R u23 Z1159 23),(R Z5158 u78 78),(R u23 Z1159 23),(R u23 Z1159 23)⟩,⟨(R u107 Z2235 107),Z6072,(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨Z3434,(R Z6928 u16 16),Z3434,Z3434⟩⟩,⟨⟨(R u107 Z556 107),(R Z4748 u60 60),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R Z1357 u92 92),(R Z5326 u63 63),(R Z1357 u92 92),(R Z1357 u92 92)⟩,⟨(R u113 Z2520 113),Z6294,(R u113 Z2520 113),(R u113 Z2520 113)⟩,⟨Z3675,Z7141,Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4058,Z7403,(R u65 Z30 65)⟩,⟨Z908,Z4940,Z908,Z908⟩,⟨Z1754,(R (R Z5616 u32 32) u63 63),Z1754,Z1754⟩,⟨(R u120 Z2772 120),Z6526,(R u120 Z2772 120),(R u120 Z2772 120)⟩⟩,⟨⟨(R u1 Z195 1),(R Z4244 u60 60),Z7597,(R u1 Z195 1)⟩,⟨(R (R Z1094 u87 87) u93 93),(R Z5065 u78 78),(R (R Z1094 u87 87) u93 93),(R (R Z1094 u87 87) u93 93)⟩,⟨Z2038,(R Z5825 u60 60),Z2038,Z2038⟩,⟨(R u109 Z3143 109),(R Z6774 u16 16),(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩,⟨⟨Z381,(R (R Z4514 u32 32) u93 93),Z381,Z381⟩,⟨Z1255,Z5200,Z1255,Z1255⟩,⟨(R u107 Z2272 107),(R Z6130 u92 92),(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨Z3491,Z6964,Z3491,Z3491⟩⟩,⟨⟨Z596,(R Z4774 u32 32),Z596,Z596⟩,⟨(R Z1410 u92 92),(R Z5367 u93 93),(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨(R u113 Z2552 113),Z6338,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3739,Z7206,Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4110 u60 60),Z7435,(R u65 Z63 65)⟩,⟨Z970,(R Z4963 u60 60),Z970,Z970⟩,⟨(R u43 Z1793 43),(R (R Z5660 u60 60) u93 93),(R u43 Z1793 43),(R u43 Z1793 43)⟩,⟨(R u120 (R u104 Z2872 104) 120),Z6582,(R u120 (R u104 Z2872 104) 120),(R u120 (R u104 Z2872 104) 120)⟩⟩,⟨⟨Z258,Z4292,(R Z7652 u88 88),Z258⟩,⟨Z1110,(R (R Z5091 u78 78) u93 93),Z1110,Z1110⟩,⟨(R u109 (R u107 Z2141 107) 109),Z5980,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨(R Z3262 u128 128),Z6810,(R Z3262 u128 128),(R Z3262 u128 128)⟩⟩,⟨⟨Z463,(R Z4560 u32 32),Z463,Z463⟩,⟨Z1308,(R Z5246 u63 63),Z1308,Z1308⟩,⟨(R u109 Z2323 109),(R Z6170 u16 16),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3559,Z7001,Z3559,Z3559⟩⟩,⟨⟨(R u109 Z657 109),(R Z4828 u32 32),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1488,(R Z5400 u60 60),Z1488,Z1488⟩,⟨(R u113 Z2604 113),Z6382,(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3795,Z7261,Z3795,Z3795⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z4149 u32 32) u78 78),Z7492,(R u65 Z117 65)⟩,⟨Z997,(R (R Z5002 u32 32) u93 93),Z997,Z997⟩,⟨(R u104 Z1876 104),(R Z5697 u63 63),(R u104 Z1876 104),(R u104 Z1876 104)⟩,⟨Z2986,Z6644,Z2986,Z2986⟩⟩,⟨⟨(R Z295 u78 78),(R Z4359 u60 60),(R Z7736 u92 92),(R Z295 u78 78)⟩,⟨Z1141,(R (R Z5128 u32 32) u78 78),Z1141,Z1141⟩,⟨(R u43 Z2210 43),Z6020,(R u43 Z2210 43),(R u43 Z2210 43)⟩,⟨Z3359,Z6853,Z3359,Z3359⟩⟩,⟨⟨Z501,Z4628,Z501,Z501⟩,⟨Z1325,(R Z5282 u60 60),Z1325,Z1325⟩,⟨(R u49 Z2499 49),Z6222,(R u49 Z2499 49),(R u49 Z2499 49)⟩,⟨Z3603,(R Z7083 u88 88),Z3603,Z3603⟩⟩,⟨⟨Z755,(R (R Z4867 u32 32) u63 63),Z755,Z755⟩,⟨(R (R (R Z1568 u78 78) u93 93) u126 126),(R Z5458 u93 93),(R (R (R Z1568 u78 78) u93 93) u126 126),(R (R (R Z1568 u78 78) u93 93) u126 126)⟩,⟨Z2663,Z6422,Z2663,Z2663⟩,⟨Z3861,(R Z7309 u16 16),Z3861,Z3861⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4012 u32 32),(R (R Z7341 u16 16) u88 88),(R u1 Z18 1)⟩,⟨(R u49 (R u1 Z846 1) 49),(R (R Z4918 u60 60) u78 78),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R (R Z1675 u88 88) u128 128),(R Z5587 u93 93),(R (R Z1675 u88 88) u128 128),(R (R Z1675 u88 88) u128 128)⟩,⟨(R u113 Z2718 113),(R Z6480 u88 88),(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨Z179,(R Z4210 u93 93),(R Z7567 u88 88),Z179⟩,⟨(R Z1039 u92 92),(R Z5039 u60 60),(R Z1039 u92 92),(R Z1039 u92 92)⟩,⟨(R u104 Z1982 104),(R (R Z5758 u32 32) u60 60),(R u104 Z1982 104),(R u104 Z1982 104)⟩,⟨(R u107 Z3044 107),(R Z6738 u92 92),(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩,⟨⟨(R Z351 u87 87),(R Z4474 u32 32),(R Z351 u87 87),(R Z351 u87 87)⟩,⟨(R u23 Z1163 23),(R (R Z5169 u60 60) u78 78),(R u23 Z1163 23),(R u23 Z1163 23)⟩,⟨(R u107 Z2239 107),Z6096,(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨Z3452,Z6937,Z3452,Z3452⟩⟩,⟨⟨Z565,(R Z4753 u78 78),Z565,Z565⟩,⟨Z1362,Z5345,Z1362,Z1362⟩,⟨(R u49 Z2524 49),(R Z6304 u88 88),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3688,(R Z7173 u16 16),Z3688,Z3688⟩⟩⟩,⟨⟨⟨Z35,Z4064,Z7414,Z35⟩,⟨Z923,Z4944,Z923,Z923⟩,⟨Z1771,(R Z5624 u63 63),Z1771,Z1771⟩,⟨(R Z2785 u126 126),(R Z6542 u92 92),(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩,⟨⟨(R u65 Z221 65),Z4262,Z7602,(R u65 Z221 65)⟩,⟨Z1098,(R Z5073 u78 78),Z1098,Z1098⟩,⟨(R u120 (R u104 Z2081 104) 120),(R (R Z5861 u60 60) u63 63),(R u120 (R u104 Z2081 104) 120),(R u120 (R u104 Z2081 104) 120)⟩,⟨(R u64 (R u62 Z3169 62) 64),(R Z6781 u88 88),(R u64 (R u62 Z3169 62) 64),(R u64 (R u62 Z3169 62) 64)⟩⟩,⟨⟨(R u104 Z388 104),(R Z4524 u93 93),(R u104 Z388 104),(R u104 Z388 104)⟩,⟨Z1276,(R Z5207 u63 63),Z1276,Z1276⟩,⟨(R Z2294 u112 112),Z6138,(R Z2294 u112 112),(R Z2294 u112 112)⟩,⟨Z3498,Z6969,Z3498,Z3498⟩⟩,⟨⟨(R Z612 u92 92),Z4786,(R Z612 u92 92),(R Z612 u92 92)⟩,⟨Z1416,(R Z5374 u32 32),Z1416,Z1416⟩,⟨(R u113 Z2556 113),Z6352,(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3759,Z7219,Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4124 u78 78),(R Z7444 u92 92),(R u65 Z67 65)⟩,⟨(R Z984 u87 87),(R Z4981 u32 32),(R Z984 u87 87),(R Z984 u87 87)⟩,⟨Z1837,(R (R Z5669 u32 32) u60 60),Z1837,Z1837⟩,⟨(R u49 Z2902 49),Z6590,(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨Z267,Z4320,(R Z7657 u88 88),Z267⟩,⟨Z1114,(R Z5095 u78 78),Z1114,Z1114⟩,⟨(R Z2177 u46 46),(R Z5990 u92 92),(R Z2177 u46 46),(R Z2177 u46 46)⟩,⟨Z3322,(R Z6821 u88 88),Z3322,Z3322⟩⟩,⟨⟨Z474,(R Z4568 u32 32),Z474,Z474⟩,⟨Z1312,(R Z5257 u63 63),Z1312,Z1312⟩,⟨(R u109 Z2328 109),Z6184,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3574,Z7006,Z3574,Z3574⟩⟩,⟨⟨Z688,(R Z4839 u32 32),Z688,Z688⟩,⟨Z1492,(R (R Z5416 u60 60) u63 63),Z1492,Z1492⟩,⟨(R u113 Z2617 113),Z6390,(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3810,Z7268,Z3810,Z3810⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4156 u78 78),(R Z7504 u88 88),(R u65 Z130 65)⟩,⟨Z1001,(R Z5006 u93 93),Z1001,Z1001⟩,⟨Z1887,(R (R Z5711 u32 32) u93 93),Z1887,Z1887⟩,⟨(R Z2993 u126 126),Z6678,(R Z2993 u126 126),(R Z2993 u126 126)⟩⟩,⟨⟨(R Z299 u78 78),Z4422,Z7771,(R Z299 u78 78)⟩,⟨(R Z1145 u88 88),(R (R (R Z5138 u32 32) u78 78) u93 93),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R u43 Z2218 43),Z6036,(R u43 Z2218 43),(R u43 Z2218 43)⟩,⟨Z3380,Z6887,Z3380,Z3380⟩⟩,⟨⟨(R Z510 u78 78),(R Z4672 u63 63),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨Z1339,(R Z5291 u63 63),Z1339,Z1339⟩,⟨(R u113 Z2506 113),(R Z6240 u16 16),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3635,(R Z7095 u88 88),Z3635,Z3635⟩⟩,⟨⟨Z767,(R Z4882 u63 63),Z767,Z767⟩,⟨(R u23 Z1583 23),(R Z5465 u32 32),(R u23 Z1583 23),(R u23 Z1583 23)⟩,⟨Z2668,Z6436,Z2668,Z2668⟩,⟨Z3874,(R (R Z7320 u16 16) u88 88),Z3874,Z3874⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4028,(R (R Z7359 u16 16) u92 92),(R u65 Z22 65)⟩,⟨(R u113 (R u65 Z872 65) 113),Z4924,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u49 (R u1 Z1688 1) 49),(R (R Z5598 u32 32) u93 93),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u113 Z2726 113),(R Z6494 u92 92),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z187,Z4218,(R Z7571 u88 88),Z187⟩,⟨(R u23 Z1044 23),(R (R Z5055 u60 60) u63 63),(R u23 Z1044 23),(R u23 Z1044 23)⟩,⟨Z1988,(R (R Z5767 u32 32) u63 63),Z1988,Z1988⟩,⟨(R Z3099 u128 128),(R Z6754 u92 92),(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩,⟨⟨Z356,Z4484,Z356,Z356⟩,⟨(R u23 Z1168 23),(R (R Z5180 u60 60) u78 78),(R u23 Z1168 23),(R u23 Z1168 23)⟩,⟨(R u48 (R u43 Z2243 43) 48),Z6110,(R u48 (R u43 Z2243 43) 48),(R u48 (R u43 Z2243 43) 48)⟩,⟨Z3458,(R Z6947 u88 88),Z3458,Z3458⟩⟩,⟨⟨Z581,(R (R Z4758 u32 32) u78 78),Z581,Z581⟩,⟨Z1381,(R Z5352 u93 93),Z1381,Z1381⟩,⟨(R u49 Z2528 49),Z6314,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3712,(R Z7179 u16 16),Z3712,Z3712⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4078 u93 93),(R (R Z7424 u88 88) u92 92),(R u1 Z39 1)⟩,⟨Z930,Z4953,Z930,Z930⟩,⟨Z1777,Z5632,Z1777,Z1777⟩,⟨(R u120 Z2818 120),(R Z6556 u92 92),(R u120 Z2818 120),(R u120 Z2818 120)⟩⟩,⟨⟨(R u65 Z231 65),Z4268,(R Z7635 u88 88),(R u65 Z231 65)⟩,⟨Z1102,(R (R Z5078 u32 32) u78 78),Z1102,Z1102⟩,⟨(R u120 (R u104 Z2091 104) 120),Z5960,(R u120 (R u104 Z2091 104) 120),(R u120 (R u104 Z2091 104) 120)⟩,⟨(R u62 (R Z3183 u46 46) 62),Z6793,(R u62 (R Z3183 u46 46) 62),(R u62 (R Z3183 u46 46) 62)⟩⟩,⟨⟨(R u104 Z397 104),(R Z4532 u93 93),(R u104 Z397 104),(R u104 Z397 104)⟩,⟨Z1284,Z5216,Z1284,Z1284⟩,⟨(R u109 Z2313 109),Z6150,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3522,(R Z6974 u88 88),Z3522,Z3522⟩⟩,⟨⟨(R Z617 u92 92),Z4793,(R Z617 u92 92),(R Z617 u92 92)⟩,⟨(R (R Z1435 u32 32) u60 60),(R (R Z5381 u32 32) u63 63),(R (R Z1435 u32 32) u60 60),(R (R Z1435 u32 32) u60 60)⟩,⟨Z2575,(R Z6362 u92 92),Z2575,Z2575⟩,⟨Z3763,(R Z7230 u88 88),Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4132 u78 78),Z7453,(R u65 Z71 65)⟩,⟨Z989,Z4985,Z989,Z989⟩,⟨(R Z1858 u40 40),(R Z5679 u63 63),(R Z1858 u40 40),(R Z1858 u40 40)⟩,⟨(R u113 Z2937 113),Z6616,(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨Z272,(R Z4328 u93 93),(R Z7695 u92 92),Z272⟩,⟨Z1127,(R Z5115 u78 78),Z1127,Z1127⟩,⟨Z2198,Z5998,Z2198,Z2198⟩,⟨Z3326,(R Z6827 u88 88),Z3326,Z3326⟩⟩,⟨⟨Z483,(R (R Z4586 u32 32) u63 63),Z483,Z483⟩,⟨Z1316,(R Z5262 u93 93),Z1316,Z1316⟩,⟨(R u109 (R u107 Z2420 107) 109),(R Z6194 u92 92),(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,⟨Z3585,(R Z7055 u16 16),Z3585,Z3585⟩⟩,⟨⟨(R (R Z697 u16 16) u46 46),(R (R Z4849 u32 32) u93 93),(R (R Z697 u16 16) u46 46),(R (R Z697 u16 16) u46 46)⟩,⟨Z1527,(R Z5440 u60 60),Z1527,Z1527⟩,⟨(R (R Z2650 u56 56) u60 60),(R Z6402 u88 88),(R (R Z2650 u56 56) u60 60),(R (R Z2650 u56 56) u60 60)⟩,⟨Z3817,(R (R Z7295 u16 16) u88 88),Z3817,Z3817⟩⟩⟩,⟨⟨⟨Z159,(R Z4168 u78 78),(R Z7512 u92 92),Z159⟩,⟨Z1005,(R Z5013 u32 32),Z1005,Z1005⟩,⟨Z1913,(R (R Z5722 u60 60) u93 93),Z1913,Z1913⟩,⟨(R Z2997 u126 126),Z6694,(R Z2997 u126 126),(R Z2997 u126 126)⟩⟩,⟨⟨Z309,(R Z4430 u32 32),Z7777,Z309⟩,⟨(R u23 Z1151 23),(R (R (R Z5145 u60 60) u78 78) u93 93),(R u23 Z1151 23),(R u23 Z1151 23)⟩,⟨(R u107 Z2226 107),Z6050,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z3412,Z6904,Z3412,Z3412⟩⟩,⟨⟨(R u43 Z522 43),(R Z4692 u63 63),(R u43 Z522 43),(R u43 Z522 43)⟩,⟨Z1343,(R Z5302 u63 63),Z1343,Z1343⟩,⟨(R u113 Z2510 113),(R (R Z6254 u16 16) u92 92),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3652,Z7119,Z3652,Z3652⟩⟩,⟨⟨Z775,(R (R Z4902 u60 60) u63 63),Z775,Z775⟩,⟨Z1604,(R (R Z5472 u32 32) u63 63),Z1604,Z1604⟩,⟨(R u120 Z2672 120),Z6444,(R u120 Z2672 120),(R u120 Z2672 120)⟩,⟨Z3976,(R Z7325 u16 16),Z3976,Z3976⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4050 u78 78),(R Z7368 u16 16),(R u65 Z26 65)⟩,⟨Z904,(R Z4934 u60 60),Z904,Z904⟩,⟨Z1731,(R (R Z5607 u63 63) u93 93),Z1731,Z1731⟩,⟨(R Z2757 u56 56),Z6506,(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨Z191,Z4228,Z7580,Z191⟩,⟨(R (R Z1089 u87 87) u93 93),(R Z5061 u78 78),(R (R Z1089 u87 87) u93 93),(R (R Z1089 u87 87) u93 93)⟩,⟨(R (R Z2020 u40 40) u47 47),(R (R (R Z5787 u32 32) u60 60) u63 63),(R (R Z2020 u40 40) u47 47),(R (R Z2020 u40 40) u47 47)⟩,⟨(R (R Z3103 u92 92) u128 128),(R Z6768 u16 16),(R (R Z3103 u92 92) u128 128),(R (R Z3103 u92 92) u128 128)⟩⟩,⟨⟨(R (R Z377 u16 16) u40 40),Z4492,(R (R Z377 u16 16) u40 40),(R (R Z377 u16 16) u40 40)⟩,⟨(R u23 Z1204 23),Z5195,(R u23 Z1204 23),(R u23 Z1204 23)⟩,⟨(R u48 (R u43 Z2249 43) 48),Z6118,(R u48 (R u43 Z2249 43) 48),(R u48 (R u43 Z2249 43) 48)⟩,⟨Z3465,Z6960,Z3465,Z3465⟩⟩,⟨⟨Z589,(R (R Z4767 u63 63) u78 78),Z589,Z589⟩,⟨Z1404,(R Z5360 u60 60),Z1404,Z1404⟩,⟨(R u49 Z2532 49),Z6330,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3722,Z7194,Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4088,(R Z7430 u88 88),(R u1 Z43 1)⟩,⟨Z934,Z4957,Z934,Z934⟩,⟨Z1781,(R Z5642 u63 63),Z1781,Z1781⟩,⟨Z2830,(R Z6564 u92 92),Z2830,Z2830⟩⟩,⟨⟨(R u65 Z239 65),(R Z4276 u32 32),(R (R Z7644 u88 88) u92 92),(R u65 Z239 65)⟩,⟨Z1106,(R (R Z5085 u60 60) u78 78),Z1106,Z1106⟩,⟨(R u45 (R u43 Z2103 43) 45),Z5972,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨Z3255,Z6798,Z3255,Z3255⟩⟩,⟨⟨(R u65 Z437 65),(R (R Z4552 u63 63) u93 93),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1304,(R Z5236 u93 93),Z1304,Z1304⟩,⟨(R u109 Z2319 109),Z6158,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3547,(R Z6979 u88 88),Z3547,Z3547⟩⟩,⟨⟨(R u45 Z627 45),(R Z4803 u32 32),(R u45 Z627 45),(R u45 Z627 45)⟩,⟨Z1468,(R Z5389 u63 63),Z1468,Z1468⟩,⟨(R u49 Z2590 49),Z6368,(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3769,Z7246,Z3769,Z3769⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z4142 u78 78),Z7458,(R u1 Z100 1)⟩,⟨Z993,(R Z4992 u32 32),Z993,Z993⟩,⟨(R u104 Z1870 104),Z5687,(R u104 Z1870 104),(R u104 Z1870 104)⟩,⟨(R Z2970 u60 60),Z6636,(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨Z285,Z4336,Z7705,Z285⟩,⟨Z1131,(R Z5121 u78 78),Z1131,Z1131⟩,⟨Z2203,Z6012,Z2203,Z2203⟩,⟨Z3349,Z6848,Z3349,Z3349⟩⟩,⟨⟨Z489,Z4600,Z489,Z489⟩,⟨Z1320,(R Z5271 u32 32),Z1320,Z1320⟩,⟨(R u49 Z2491 49),Z6206,(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3591,(R Z7059 u16 16),Z3591,Z3591⟩⟩,⟨⟨(R (R Z748 u16 16) u47 47),(R Z4859 u32 32),(R (R Z748 u16 16) u47 47),(R (R Z748 u16 16) u47 47)⟩,⟨(R u62 Z1538 62),Z5448,(R u62 Z1538 62),(R u62 Z1538 62)⟩,⟨(R (R Z2654 u56 56) u60 60),Z6414,(R (R Z2654 u56 56) u60 60),(R (R Z2654 u56 56) u60 60)⟩,⟨Z3847,(R Z7302 u16 16),Z3847,Z3847⟩⟩⟩,⟨⟨⟨Z164,Z4190,(R Z7523 u92 92),Z164⟩,⟨Z1009,(R (R Z5020 u32 32) u63 63),Z1009,Z1009⟩,⟨Z1943,(R (R Z5731 u63 63) u93 93),Z1943,Z1943⟩,⟨(R u43 Z3019 43),Z6718,(R u43 Z3019 43),(R u43 Z3019 43)⟩⟩,⟨⟨(R u23 Z319 23),Z4444,Z7788,(R u23 Z319 23)⟩,⟨(R u23 Z1155 23),(R (R Z5150 u32 32) u78 78),(R u23 Z1155 23),(R u23 Z1155 23)⟩,⟨(R u107 Z2230 107),(R Z6064 u92 92),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z3418,(R Z6919 u16 16),Z3418,Z3418⟩⟩,⟨⟨(R u107 Z547 107),Z4736,(R u107 Z547 107),(R u107 Z547 107)⟩,⟨Z1353,(R Z5316 u93 93),Z1353,Z1353⟩,⟨(R u113 Z2515 113),(R Z6276 u16 16),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3660,(R Z7134 u92 92),Z3660,Z3660⟩⟩,⟨⟨Z811,(R Z4908 u78 78),Z811,Z811⟩,⟨(R (R Z1619 u87 87) u93 93),Z5482,(R (R Z1619 u87 87) u93 93),(R (R Z1619 u87 87) u93 93)⟩,⟨Z2681,(R (R Z6456 u88 88) u92 92),Z2681,Z2681⟩,⟨Z3985,(R Z7330 u16 16),Z3985,Z3985⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z4004,(R (R Z7338 u16 16) u88 88),(R u1 Z8 1)⟩,⟨(R Z828 u112 112),(R Z4913 u78 78),(R Z828 u112 112),(R Z828 u112 112)⟩,⟨Z1654,(R Z5496 u60 60),Z1654,Z1654⟩,⟨(R u113 Z2708 113),(R Z6468 u88 88),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z173,Z4204,Z7535,Z173⟩,⟨(R (R Z1036 u88 88) u92 92),(R Z5033 u60 60),(R (R Z1036 u88 88) u92 92),(R (R Z1036 u88 88) u92 92)⟩,⟨(R (R Z1967 u40 40) u46 46),(R (R Z5742 u63 63) u93 93),(R (R Z1967 u40 40) u46 46),(R (R Z1967 u40 40) u46 46)⟩,⟨(R u107 Z3037 107),Z6735,(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨Z348,(R Z4468 u63 63),Z348,Z348⟩,⟨(R u23 Z1160 23),(R (R Z5162 u60 60) u78 78),(R u23 Z1160 23),(R u23 Z1160 23)⟩,⟨(R u107 Z2236 107),Z6076,(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨Z3437,(R Z6930 u16 16),Z3437,Z3437⟩⟩,⟨⟨(R u107 Z557 107),(R Z4750 u63 63),(R u107 Z557 107),(R u107 Z557 107)⟩,⟨(R Z1359 u92 92),Z5340,(R Z1359 u92 92),(R Z1359 u92 92)⟩,⟨(R u113 Z2521 113),Z6296,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3680,Z7142,Z3680,Z3680⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4059,Z7406,(R u65 Z31 65)⟩,⟨Z920,(R Z4941 u93 93),Z920,Z920⟩,⟨Z1755,Z5618,Z1755,Z1755⟩,⟨(R u120 Z2773 120),(R Z6534 u92 92),(R u120 Z2773 120),(R u120 Z2773 120)⟩⟩,⟨⟨(R u1 Z199 1),(R Z4252 u63 63),Z7598,(R u1 Z199 1)⟩,⟨Z1095,(R Z5067 u78 78),Z1095,Z1095⟩,⟨Z2048,(R Z5827 u63 63),Z2048,Z2048⟩,⟨(R u109 Z3145 109),(R Z6775 u16 16),(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩,⟨⟨(R u104 Z383 104),(R (R Z4516 u32 32) u93 93),(R u104 Z383 104),(R u104 Z383 104)⟩,⟨Z1266,Z5201,Z1266,Z1266⟩,⟨(R u107 Z2276 107),(R Z6132 u92 92),(R u107 Z2276 107),(R u107 Z2276 107)⟩,⟨Z3493,Z6966,Z3493,Z3493⟩⟩,⟨⟨Z602,Z4778,Z602,Z602⟩,⟨(R Z1411 u92 92),(R (R Z5370 u60 60) u93 93),(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨(R u113 Z2553 113),Z6340,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3741,(R Z7215 u88 88),Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4112 u60 60),Z7436,(R u65 Z64 65)⟩,⟨Z971,(R Z4965 u63 63),Z971,Z971⟩,⟨(R u107 Z1818 107),(R (R Z5662 u63 63) u93 93),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u120 (R u104 Z2878 104) 120),Z6584,(R u120 (R u104 Z2878 104) 120),(R u120 (R u104 Z2878 104) 120)⟩⟩,⟨⟨Z261,(R Z4310 u63 63),(R Z7653 u88 88),Z261⟩,⟨Z1111,(R (R Z5092 u32 32) u78 78),Z1111,Z1111⟩,⟨Z2155,(R Z5982 u88 88),Z2155,Z2155⟩,⟨Z3263,Z6815,Z3263,Z3263⟩⟩,⟨⟨Z466,(R Z4562 u32 32),Z466,Z466⟩,⟨Z1309,(R Z5247 u93 93),Z1309,Z1309⟩,⟨(R u109 Z2324 109),Z6174,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3560,Z7002,Z3560,Z3560⟩⟩,⟨⟨(R u109 Z659 109),Z4832,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1489,(R Z5402 u63 63),Z1489,Z1489⟩,⟨(R u113 Z2605 113),Z6384,(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3797,Z7263,Z3797,Z3797⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z4150 u32 32) u78 78),(R Z7501 u88 88),(R u65 Z118 65)⟩,⟨Z998,(R Z5003 u93 93),Z998,Z998⟩,⟨Z1879,(R (R Z5706 u60 60) u63 63),Z1879,Z1879⟩,⟨Z2987,Z6646,Z2987,Z2987⟩⟩,⟨⟨Z296,(R Z4360 u60 60),(R Z7737 u92 92),Z296⟩,⟨(R Z1142 u88 88),(R Z5132 u78 78),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R u43 Z2212 43),Z6022,(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨Z3373,Z6854,Z3373,Z3373⟩⟩,⟨⟨(R Z506 u78 78),(R Z4640 u60 60),(R Z506 u78 78),(R Z506 u78 78)⟩,⟨Z1327,(R Z5284 u63 63),Z1327,Z1327⟩,⟨(R u49 Z2500 49),Z6226,(R u49 Z2500 49),(R u49 Z2500 49)⟩,⟨Z3613,Z7086,Z3613,Z3613⟩⟩,⟨⟨Z756,Z4870,Z756,Z756⟩,⟨(R (R (R Z1569 u78 78) u93 93) u126 126),(R (R Z5461 u60 60) u93 93),(R (R (R Z1569 u78 78) u93 93) u126 126),(R (R (R Z1569 u78 78) u93 93) u126 126)⟩,⟨Z2664,Z6424,Z2664,Z2664⟩,⟨Z3866,(R (R Z7310 u16 16) u92 92),Z3866,Z3866⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4016,(R (R Z7343 u16 16) u92 92),(R u65 Z19 65)⟩,⟨(R u49 (R u1 Z849 1) 49),(R (R Z4920 u63 63) u78 78),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R (R (R Z1676 u88 88) u92 92) u128 128),Z5592,(R (R (R Z1676 u88 88) u92 92) u128 128),(R (R (R Z1676 u88 88) u92 92) u128 128)⟩,⟨(R u113 Z2719 113),(R Z6482 u88 88),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z184,(R Z4212 u93 93),(R (R Z7568 u88 88) u92 92),Z184⟩,⟨(R (R Z1040 u88 88) u92 92),(R Z5041 u63 63),(R (R Z1040 u88 88) u92 92),(R (R Z1040 u88 88) u92 92)⟩,⟨(R u104 Z1984 104),(R (R Z5760 u32 32) u63 63),(R u104 Z1984 104),(R u104 Z1984 104)⟩,⟨(R u107 Z3045 107),Z6739,(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨(R Z352 u87 87),(R Z4476 u32 32),(R Z352 u87 87),(R Z352 u87 87)⟩,⟨(R u23 Z1164 23),(R (R Z5171 u63 63) u78 78),(R u23 Z1164 23),(R u23 Z1164 23)⟩,⟨(R u107 Z2240 107),Z6102,(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨Z3454,Z6938,Z3454,Z3454⟩⟩,⟨⟨Z568,(R Z4755 u78 78),Z568,Z568⟩,⟨Z1364,Z5346,Z1364,Z1364⟩,⟨(R u49 Z2525 49),Z6306,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3707,(R Z7175 u16 16),Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4070,Z7415,(R u1 Z36 1)⟩,⟨Z924,Z4946,Z924,Z924⟩,⟨Z1774,Z5626,Z1774,Z1774⟩,⟨Z2787,(R Z6550 u92 92),Z2787,Z2787⟩⟩,⟨⟨(R u65 Z225 65),Z4263,Z7603,(R u65 Z225 65)⟩,⟨Z1099,(R Z5075 u78 78),Z1099,Z1099⟩,⟨(R u120 (R u104 Z2085 104) 120),(R Z5890 u16 16),(R u120 (R u104 Z2085 104) 120),(R u120 (R u104 Z2085 104) 120)⟩,⟨(R u64 (R u62 Z3171 62) 64),(R Z6783 u92 92),(R u64 (R u62 Z3171 62) 64),(R u64 (R u62 Z3171 62) 64)⟩⟩,⟨⟨Z390,(R Z4526 u93 93),Z390,Z390⟩,⟨Z1278,Z5209,Z1278,Z1278⟩,⟨(R u45 Z2310 45),Z6140,(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨Z3501,(R Z6971 u88 88),Z3501,Z3501⟩⟩,⟨⟨(R Z614 u92 92),(R Z4788 u93 93),(R Z614 u92 92),(R Z614 u92 92)⟩,⟨Z1421,(R Z5375 u32 32),Z1421,Z1421⟩,⟨(R u113 Z2557 113),(R Z6354 u88 88),(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3760,(R Z7227 u88 88),Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4126 u78 78),(R Z7445 u92 92),(R u65 Z68 65)⟩,⟨(R Z985 u87 87),Z4982,(R Z985 u87 87),(R Z985 u87 87)⟩,⟨Z1841,(R (R Z5671 u32 32) u63 63),Z1841,Z1841⟩,⟨(R u113 Z2924 113),Z6596,(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨Z268,Z4322,(R Z7658 u88 88),Z268⟩,⟨Z1115,(R Z5096 u78 78),Z1115,Z1115⟩,⟨(R Z2178 u46 46),(R Z5992 u92 92),(R Z2178 u46 46),(R Z2178 u46 46)⟩,⟨Z3323,(R Z6822 u88 88),Z3323,Z3323⟩⟩,⟨⟨Z475,(R (R Z4578 u32 32) u60 60),Z475,Z475⟩,⟨Z1313,(R (R Z5258 u32 32) u93 93),Z1313,Z1313⟩,⟨(R u109 Z2360 109),(R Z6186 u88 88),(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3581,Z7007,Z3581,Z3581⟩⟩,⟨⟨(R (R Z693 u16 16) u46 46),Z4843,(R (R Z693 u16 16) u46 46),(R (R Z693 u16 16) u46 46)⟩,⟨Z1519,(R Z5433 u32 32),Z1519,Z1519⟩,⟨Z2626,Z6392,Z2626,Z2626⟩,⟨Z3811,Z7270,Z3811,Z3811⟩⟩⟩,⟨⟨⟨Z141,(R Z4160 u78 78),(R Z7507 u88 88),Z141⟩,⟨Z1002,(R (R Z5009 u60 60) u93 93),Z1002,Z1002⟩,⟨(R u45 Z1892 45),(R (R (R Z5714 u32 32) u60 60) u93 93),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R Z2994 u126 126),Z6684,(R Z2994 u126 126),(R Z2994 u126 126)⟩⟩,⟨⟨Z300,Z4424,Z7772,Z300⟩,⟨(R Z1147 u88 88),(R (R Z5139 u78 78) u93 93),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R u43 Z2223 43),(R Z6040 u16 16),(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨Z3392,(R Z6889 u88 88),Z3392,Z3392⟩⟩,⟨⟨(R Z511 u78 78),(R Z4682 u60 60),(R Z511 u78 78),(R Z511 u78 78)⟩,⟨Z1340,(R Z5295 u60 60),Z1340,Z1340⟩,⟨(R u113 Z2507 113),(R Z6242 u16 16),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3637,Z7098,Z3637,Z3637⟩⟩,⟨⟨Z772,(R Z4886 u60 60),Z772,Z772⟩,⟨Z1584,(R Z5466 u32 32),Z1584,Z1584⟩,⟨Z2669,Z6438,Z2669,Z2669⟩,⟨Z3875,(R Z7321 u16 16),Z3875,Z3875⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4038 u60 60),(R Z7365 u16 16),(R u65 Z23 65)⟩,⟨(R u113 (R u65 Z875 65) 113),Z4925,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u113 (R u65 Z1714 65) 113),(R Z5601 u93 93),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨Z2731,Z6500,Z2731,Z2731⟩⟩,⟨⟨Z188,Z4220,(R Z7574 u88 88),Z188⟩,⟨(R u23 Z1057 23),(R Z5057 u78 78),(R u23 Z1057 23),(R u23 Z1057 23)⟩,⟨Z1994,(R (R Z5771 u32 32) u60 60),Z1994,Z1994⟩,⟨(R (R Z3100 u92 92) u128 128),Z6755,(R (R Z3100 u92 92) u128 128),(R (R Z3100 u92 92) u128 128)⟩⟩,⟨⟨Z359,Z4486,Z359,Z359⟩,⟨(R u23 Z1169 23),(R (R Z5182 u63 63) u78 78),(R u23 Z1169 23),(R u23 Z1169 23)⟩,⟨(R u43 Z2244 43),Z6112,(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨Z3460,Z6950,Z3460,Z3460⟩⟩,⟨⟨(R Z586 u16 16),(R Z4761 u78 78),(R Z586 u16 16),(R Z586 u16 16)⟩,⟨Z1382,(R Z5353 u32 32),Z1382,Z1382⟩,⟨(R u49 Z2529 49),Z6316,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3713,(R Z7180 u16 16),Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4080 u93 93),(R Z7425 u88 88),(R u1 Z40 1)⟩,⟨Z931,Z4954,Z931,Z931⟩,⟨Z1778,(R Z5635 u60 60),Z1778,Z1778⟩,⟨(R u120 Z2819 120),(R Z6558 u92 92),(R u120 Z2819 120),(R u120 Z2819 120)⟩⟩,⟨⟨(R u65 Z232 65),(R Z4270 u93 93),(R Z7639 u88 88),(R u65 Z232 65)⟩,⟨Z1103,(R Z5079 u78 78),Z1103,Z1103⟩,⟨(R u120 (R u104 Z2094 104) 120),Z5962,(R u120 (R u104 Z2094 104) 120),(R u120 (R u104 Z2094 104) 120)⟩,⟨Z3248,(R Z6794 u88 88),Z3248,Z3248⟩⟩,⟨⟨(R Z400 u88 88),(R (R Z4542 u60 60) u93 93),(R Z400 u88 88),(R Z400 u88 88)⟩,⟨Z1290,(R Z5219 u60 60),Z1290,Z1290⟩,⟨(R u109 Z2314 109),Z6152,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3531,(R Z6975 u88 88),Z3531,Z3531⟩⟩,⟨⟨Z618,(R Z4796 u60 60),Z618,Z618⟩,⟨(R Z1437 u60 60),Z5382,(R Z1437 u60 60),(R Z1437 u60 60)⟩,⟨(R u49 Z2576 49),(R Z6364 u92 92),(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3764,(R Z7238 u92 92),Z3764,Z3764⟩⟩⟩,⟨⟨⟨Z88,(R Z4138 u78 78),Z7454,Z88⟩,⟨Z990,(R Z4988 u60 60),Z990,Z990⟩,⟨(R Z1859 u40 40),Z5681,(R Z1859 u40 40),(R Z1859 u40 40)⟩,⟨Z2942,Z6618,Z2942,Z2942⟩⟩,⟨⟨Z273,(R Z4330 u32 32),Z7697,Z273⟩,⟨Z1128,(R (R Z5116 u78 78) u93 93),Z1128,Z1128⟩,⟨Z2200,Z6000,Z2200,Z2200⟩,⟨Z3327,Z6830,Z3327,Z3327⟩⟩,⟨⟨Z484,(R (R Z4587 u32 32) u63 63),Z484,Z484⟩,⟨Z1317,(R (R Z5265 u60 60) u93 93),Z1317,Z1317⟩,⟨(R u109 (R u107 Z2421 107) 109),Z6198,(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,⟨Z3586,(R (R Z7056 u16 16) u88 88),Z3586,Z3586⟩⟩,⟨⟨Z724,(R Z4853 u93 93),Z724,Z724⟩,⟨(R u62 Z1528 62),(R Z5442 u63 63),(R u62 Z1528 62),(R u62 Z1528 62)⟩,⟨(R Z2651 u56 56),(R Z6404 u88 88),(R Z2651 u56 56),(R Z2651 u56 56)⟩,⟨Z3823,(R Z7296 u16 16),Z3823,Z3823⟩⟩⟩,⟨⟨⟨Z160,(R (R Z4178 u60 60) u78 78),Z7513,Z160⟩,⟨Z1006,(R Z5014 u32 32),Z1006,Z1006⟩,⟨(R u109 Z1924 109),(R (R Z5724 u63 63) u93 93),(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R Z2998 u126 126),Z6696,(R Z2998 u126 126),(R Z2998 u126 126)⟩⟩,⟨⟨(R u23 Z310 23),(R Z4432 u32 32),Z7778,(R u23 Z310 23)⟩,⟨(R u23 Z1152 23),(R (R (R Z5147 u63 63) u78 78) u93 93),(R u23 Z1152 23),(R u23 Z1152 23)⟩,⟨(R u107 Z2227 107),Z6052,(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨Z3413,(R Z6905 u88 88),Z3413,Z3413⟩⟩,⟨⟨(R u43 Z531 43),(R (R Z4728 u60 60) u63 63),(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1350,(R (R Z5311 u60 60) u63 63),Z1350,Z1350⟩,⟨(R u113 Z2511 113),(R (R Z6256 u16 16) u92 92),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3653,Z7125,Z3653,Z3653⟩⟩,⟨⟨Z776,(R Z4904 u78 78),Z776,Z776⟩,⟨Z1605,Z5475,Z1605,Z1605⟩,⟨(R u120 Z2673 120),(R Z6450 u88 88),(R u120 Z2673 120),(R u120 Z2673 120)⟩,⟨(R Z3980 u78 78),(R Z7327 u16 16),(R Z3980 u78 78),(R Z3980 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4052 u78 78),(R Z7399 u88 88),(R u65 Z27 65)⟩,⟨Z905,(R Z4936 u63 63),Z905,Z905⟩,⟨Z1742,(R Z5610 u32 32),Z1742,Z1742⟩,⟨(R u120 Z2763 120),Z6514,(R u120 Z2763 120),(R u120 Z2763 120)⟩⟩,⟨⟨Z192,Z4230,Z7584,Z192⟩,⟨(R (R Z1090 u87 87) u93 93),(R (R Z5062 u78 78) u93 93),(R (R Z1090 u87 87) u93 93),(R (R Z1090 u87 87) u93 93)⟩,⟨(R (R Z2021 u40 40) u47 47),(R Z5804 u60 60),(R (R Z2021 u40 40) u47 47),(R (R Z2021 u40 40) u47 47)⟩,⟨(R (R Z3104 u92 92) u128 128),(R (R Z6769 u16 16) u92 92),(R (R Z3104 u92 92) u128 128),(R (R Z3104 u92 92) u128 128)⟩⟩,⟨⟨(R (R Z378 u16 16) u40 40),(R Z4504 u60 60),(R (R Z378 u16 16) u40 40),(R (R Z378 u16 16) u40 40)⟩,⟨(R u23 Z1207 23),Z5196,(R u23 Z1207 23),(R u23 Z1207 23)⟩,⟨(R u43 Z2251 43),Z6120,(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨Z3467,(R Z6961 u92 92),Z3467,Z3467⟩⟩,⟨⟨(R Z590 u16 16),Z4768,(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R Z1407 u92 92),(R Z5362 u63 63),(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨(R u113 Z2549 113),Z6332,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3724,Z7200,Z3724,Z3724⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4096,(R Z7431 u88 88),(R u1 Z44 1)⟩,⟨Z936,Z4958,Z936,Z936⟩,⟨Z1782,(R (R Z5651 u60 60) u63 63),Z1782,Z1782⟩,⟨(R Z2839 u87 87),Z6570,(R Z2839 u87 87),(R Z2839 u87 87)⟩⟩,⟨⟨Z244,Z4280,(R (R Z7647 u88 88) u92 92),Z244⟩,⟨Z1107,(R (R Z5087 u63 63) u78 78),Z1107,Z1107⟩,⟨(R u109 (R u107 Z2129 107) 109),Z5974,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨(R Z3258 u128 128),Z6801,(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4554 u32 32),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R Z1305 u93 93),(R Z5237 u32 32),(R Z1305 u93 93),(R Z1305 u93 93)⟩,⟨(R u109 Z2320 109),Z6160,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3550,(R Z6980 u88 88),Z3550,Z3550⟩⟩,⟨⟨(R u45 Z628 45),(R Z4810 u60 60),(R u45 Z628 45),(R u45 Z628 45)⟩,⟨Z1471,Z5391,Z1471,Z1471⟩,⟨(R u49 Z2591 49),Z6370,(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3773,(R Z7248 u92 92),Z3773,Z3773⟩⟩⟩,⟨⟨⟨Z113,(R Z4144 u78 78),Z7459,Z113⟩,⟨Z994,Z4996,Z994,Z994⟩,⟨Z1873,(R Z5690 u60 60),Z1873,Z1873⟩,⟨Z2975,Z6638,Z2975,Z2975⟩⟩,⟨⟨Z289,Z4346,Z7708,Z289⟩,⟨Z1138,(R (R Z5124 u60 60) u78 78),Z1138,Z1138⟩,⟨Z2204,Z6014,Z2204,Z2204⟩,⟨Z3351,Z6849,Z3351,Z3351⟩⟩,⟨⟨Z495,(R Z4612 u60 60),Z495,Z495⟩,⟨Z1321,(R (R Z5274 u32 32) u60 60),Z1321,Z1321⟩,⟨(R u49 Z2492 49),Z6214,(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3594,(R Z7060 u16 16),Z3594,Z3594⟩⟩,⟨⟨(R (R Z749 u16 16) u47 47),(R Z4861 u32 32),(R (R Z749 u16 16) u47 47),(R (R Z749 u16 16) u47 47)⟩,⟨(R u62 Z1539 62),(R Z5451 u60 60),(R u62 Z1539 62),(R u62 Z1539 62)⟩,⟨(R u120 Z2659 120),Z6416,(R u120 Z2659 120),(R u120 Z2659 120)⟩,⟨Z3848,(R Z7303 u16 16),Z3848,Z3848⟩⟩⟩,⟨⟨⟨Z165,Z4192,(R Z7526 u92 92),Z165⟩,⟨Z1018,Z5023,Z1018,Z1018⟩,⟨Z1953,(R Z5732 u93 93),Z1953,Z1953⟩,⟨(R u107 Z3028 107),(R Z6719 u88 88),(R u107 Z3028 107),(R u107 Z3028 107)⟩⟩,⟨⟨(R u23 Z320 23),Z4446,Z7791,(R u23 Z320 23)⟩,⟨(R u23 Z1156 23),(R (R Z5151 u32 32) u78 78),(R u23 Z1156 23),(R u23 Z1156 23)⟩,⟨(R u107 Z2232 107),Z6066,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨Z3420,(R (R Z6920 u16 16) u88 88),Z3420,Z3420⟩⟩,⟨⟨(R u107 Z548 107),Z4738,(R u107 Z548 107),(R u107 Z548 107)⟩,⟨(R Z1354 u92 92),(R Z5317 u32 32),(R Z1354 u92 92),(R Z1354 u92 92)⟩,⟨(R u113 Z2516 113),(R Z6280 u16 16),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3670,Z7137,Z3670,Z3670⟩⟩,⟨⟨Z820,(R Z4909 u78 78),Z820,Z820⟩,⟨(R (R Z1620 u87 87) u93 93),(R Z5485 u60 60),(R (R Z1620 u87 87) u93 93),(R (R Z1620 u87 87) u93 93)⟩,⟨(R u49 Z2682 49),(R Z6458 u88 88),(R u49 Z2682 49),(R u49 Z2682 49)⟩,⟨Z3988,(R (R Z7332 u16 16) u88 88),Z3988,Z3988⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z4006 u93 93),(R (R Z7339 u16 16) u88 88),(R u1 Z9 1)⟩,⟨(R (R Z829 u78 78) u112 112),(R Z4914 u78 78),(R (R Z829 u78 78) u112 112),(R (R Z829 u78 78) u112 112)⟩,⟨(R (R Z1672 u88 88) u92 92),(R Z5498 u63 63),(R (R Z1672 u88 88) u92 92),(R (R Z1672 u88 88) u92 92)⟩,⟨(R u113 Z2712 113),(R Z6476 u88 88),(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨Z175,Z4206,Z7536,Z175⟩,⟨(R (R Z1037 u88 88) u92 92),(R Z5035 u63 63),(R (R Z1037 u88 88) u92 92),(R (R Z1037 u88 88) u92 92)⟩,⟨(R u104 Z1973 104),(R (R (R Z5751 u60 60) u63 63) u93 93),(R u104 Z1973 104),(R u104 Z1973 104)⟩,⟨(R u107 Z3041 107),(R Z6736 u88 88),(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨(R Z349 u87 87),(R Z4470 u93 93),(R Z349 u87 87),(R Z349 u87 87)⟩,⟨(R u23 Z1161 23),(R (R Z5164 u63 63) u78 78),(R u23 Z1161 23),(R u23 Z1161 23)⟩,⟨(R u107 Z2237 107),Z6084,(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨Z3439,Z6933,Z3439,Z3439⟩⟩,⟨⟨(R u107 Z558 107),(R Z4751 u78 78),(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1360,(R Z5341 u93 93),Z1360,Z1360⟩,⟨Z2522,Z6298,Z2522,Z2522⟩,⟨Z3682,Z7143,Z3682,Z3682⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4060,(R Z7411 u88 88),(R u65 Z32 65)⟩,⟨Z921,(R Z4942 u32 32),Z921,Z921⟩,⟨Z1756,Z5619,Z1756,Z1756⟩,⟨(R u120 Z2776 120),(R Z6536 u92 92),(R u120 Z2776 120),(R u120 Z2776 120)⟩⟩,⟨⟨(R u1 Z200 1),Z4254,Z7600,(R u1 Z200 1)⟩,⟨Z1096,(R (R Z5070 u60 60) u78 78),Z1096,Z1096⟩,⟨(R u104 Z2076 104),(R (R Z5836 u60 60) u63 63),(R u104 Z2076 104),(R u104 Z2076 104)⟩,⟨(R (R Z3153 u93 93) u126 126),(R Z6777 u16 16),(R (R Z3153 u93 93) u126 126),(R (R Z3153 u93 93) u126 126)⟩⟩,⟨⟨Z384,(R Z4518 u93 93),Z384,Z384⟩,⟨Z1270,Z5202,Z1270,Z1270⟩,⟨(R u107 Z2277 107),Z6134,(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨Z3495,Z6967,Z3495,Z3495⟩⟩,⟨⟨Z606,(R Z4781 u60 60),Z606,Z606⟩,⟨Z1412,(R (R Z5372 u63 63) u93 93),Z1412,Z1412⟩,⟨(R u113 Z2554 113),Z6342,(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3756,Z7216,Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4120 u63 63),Z7440,(R u65 Z65 65)⟩,⟨Z982,Z4979,Z982,Z982⟩,⟨(R u107 Z1827 107),(R Z5663 u32 32),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R (R u120 (R Z2888 u88 88) 120) u128 128),Z6586,(R (R u120 (R Z2888 u88 88) 120) u128 128),(R (R u120 (R Z2888 u88 88) 120) u128 128)⟩⟩,⟨⟨Z262,(R Z4312 u63 63),(R Z7655 u88 88),Z262⟩,⟨Z1112,(R Z5093 u78 78),Z1112,Z1112⟩,⟨Z2175,(R Z5984 u88 88),Z2175,Z2175⟩,⟨Z3317,(R (R Z6819 u88 88) u92 92),Z3317,Z3317⟩⟩,⟨⟨Z471,(R Z4564 u32 32),Z471,Z471⟩,⟨Z1310,Z5252,Z1310,Z1310⟩,⟨(R u109 Z2325 109),Z6178,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3561,Z7004,Z3561,Z3561⟩⟩,⟨⟨(R (R Z665 u78 78) u93 93),(R Z4835 u60 60),(R (R Z665 u78 78) u93 93),(R (R Z665 u78 78) u93 93)⟩,⟨Z1490,(R Z5405 u60 60),Z1490,Z1490⟩,⟨(R u113 Z2614 113),Z6386,(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3799,Z7265,Z3799,Z3799⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z4151 u32 32) u78 78),(R (R Z7502 u88 88) u92 92),(R u65 Z126 65)⟩,⟨Z999,(R Z5004 u93 93),Z999,Z999⟩,⟨(R u104 Z1881 104),(R (R Z5708 u32 32) u93 93),(R u104 Z1881 104),(R u104 Z1881 104)⟩,⟨Z2988,Z6674,Z2988,Z2988⟩⟩,⟨⟨(R Z297 u78 78),(R Z4366 u63 63),(R Z7738 u92 92),(R Z297 u78 78)⟩,⟨(R Z1143 u88 88),(R (R Z5135 u60 60) u78 78),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R u43 Z2214 43),Z6029,(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨Z3375,Z6860,Z3375,Z3375⟩⟩,⟨⟨(R Z507 u78 78),Z4652,(R Z507 u78 78),(R Z507 u78 78)⟩,⟨Z1330,Z5286,Z1330,Z1330⟩,⟨(R u49 Z2502 49),(R Z6236 u16 16),(R u49 Z2502 49),(R u49 Z2502 49)⟩,⟨Z3620,Z7087,Z3620,Z3620⟩⟩,⟨⟨Z758,(R Z4875 u63 63),Z758,Z758⟩,⟨(R (R (R Z1570 u78 78) u93 93) u126 126),(R (R Z5463 u63 63) u93 93),(R (R (R Z1570 u78 78) u93 93) u126 126),(R (R (R Z1570 u78 78) u93 93) u126 126)⟩,⟨(R u120 Z2665 120),Z6430,(R u120 Z2665 120),(R u120 Z2665 120)⟩,⟨Z3868,(R Z7311 u16 16),Z3868,Z3868⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4024,(R (R Z7353 u16 16) u92 92),(R u65 Z20 65)⟩,⟨(R u49 (R u1 Z850 1) 49),Z4921,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R (R (R Z1677 u88 88) u92 92) u128 128),(R Z5595 u60 60),(R (R (R Z1677 u88 88) u92 92) u128 128),(R (R (R Z1677 u88 88) u92 92) u128 128)⟩,⟨(R u113 Z2720 113),(R Z6484 u88 88),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z185,(R Z4214 u32 32),(R Z7569 u88 88),Z185⟩,⟨(R (R Z1041 u88 88) u92 92),(R Z5044 u60 60),(R (R Z1041 u88 88) u92 92),(R (R Z1041 u88 88) u92 92)⟩,⟨(R u104 Z1985 104),(R Z5762 u32 32),(R u104 Z1985 104),(R u104 Z1985 104)⟩,⟨Z3080,Z6740,Z3080,Z3080⟩⟩,⟨⟨Z353,Z4478,Z353,Z353⟩,⟨(R u23 Z1166 23),(R (R Z5175 u60 60) u78 78),(R u23 Z1166 23),(R u23 Z1166 23)⟩,⟨(R u107 Z2241 107),Z6104,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z3455,Z6942,Z3455,Z3455⟩⟩,⟨⟨Z573,(R Z4756 u78 78),Z573,Z573⟩,⟨Z1365,(R Z5349 u60 60),Z1365,Z1365⟩,⟨(R u49 Z2526 49),(R Z6310 u92 92),(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3708,(R (R Z7176 u16 16) u88 88),Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4074,Z7419,(R u1 Z37 1)⟩,⟨Z926,(R Z4949 u60 60),Z926,Z926⟩,⟨Z1775,(R Z5629 u60 60),Z1775,Z1775⟩,⟨(R u120 Z2815 120),(R Z6552 u92 92),(R u120 Z2815 120),(R u120 Z2815 120)⟩⟩,⟨⟨(R u65 Z226 65),Z4264,(R (R Z7633 u88 88) u92 92),(R u65 Z226 65)⟩,⟨Z1100,(R Z5076 u78 78),Z1100,Z1100⟩,⟨(R u120 (R u104 Z2087 104) 120),Z5956,(R u120 (R u104 Z2087 104) 120),(R u120 (R u104 Z2087 104) 120)⟩,⟨(R u64 (R u62 Z3173 62) 64),Z6784,(R u64 (R u62 Z3173 62) 64),(R u64 (R u62 Z3173 62) 64)⟩⟩,⟨⟨(R u104 Z392 104),(R Z4528 u93 93),(R u104 Z392 104),(R u104 Z392 104)⟩,⟨Z1279,Z5210,Z1279,Z1279⟩,⟨(R u45 Z2311 45),Z6142,(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨Z3517,(R (R Z6972 u88 88) u92 92),Z3517,Z3517⟩⟩,⟨⟨(R Z615 u92 92),(R Z4789 u32 32),(R Z615 u92 92),(R Z615 u92 92)⟩,⟨Z1427,(R Z5376 u32 32),Z1427,Z1427⟩,⟨(R u113 Z2558 113),(R Z6356 u88 88),(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3761,(R (R Z7228 u88 88) u92 92),Z3761,Z3761⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4128 u78 78),(R Z7448 u92 92),(R u65 Z69 65)⟩,⟨Z986,Z4983,Z986,Z986⟩,⟨Z1852,Z5674,Z1852,Z1852⟩,⟨(R u113 Z2928 113),Z6604,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z269,Z4324,(R Z7688 u92 92),Z269⟩,⟨Z1119,(R (R Z5099 u60 60) u78 78),Z1119,Z1119⟩,⟨Z2193,Z5994,Z2193,Z2193⟩,⟨Z3324,(R Z6824 u88 88),Z3324,Z3324⟩⟩,⟨⟨Z478,(R (R Z4580 u32 32) u60 60),Z478,Z478⟩,⟨Z1314,(R Z5259 u93 93),Z1314,Z1314⟩,⟨(R (R (R Z2381 u78 78) u112 112) u126 126),(R Z6188 u88 88),(R (R (R Z2381 u78 78) u112 112) u126 126),(R (R (R Z2381 u78 78) u112 112) u126 126)⟩,⟨Z3582,Z7044,Z3582,Z3582⟩⟩,⟨⟨(R (R Z694 u16 16) u46 46),(R Z4846 u60 60),(R (R Z694 u16 16) u46 46),(R (R Z694 u16 16) u46 46)⟩,⟨Z1525,Z5434,Z1525,Z1525⟩,⟨Z2628,Z6394,Z2628,Z2628⟩,⟨Z3813,(R Z7293 u16 16),Z3813,Z3813⟩⟩⟩,⟨⟨⟨Z151,(R Z4164 u78 78),(R Z7508 u88 88),Z151⟩,⟨Z1003,(R (R Z5011 u63 63) u93 93),Z1003,Z1003⟩,⟨(R u45 Z1904 45),(R (R (R Z5716 u32 32) u63 63) u93 93),(R u45 Z1904 45),(R u45 Z1904 45)⟩,⟨(R Z2995 u126 126),Z6690,(R Z2995 u126 126),(R Z2995 u126 126)⟩⟩,⟨⟨Z307,(R Z4426 u93 93),Z7773,Z307⟩,⟨(R u23 Z1149 23),(R (R Z5140 u78 78) u93 93),(R u23 Z1149 23),(R u23 Z1149 23)⟩,⟨(R u43 Z2224 43),Z6044,(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨Z3395,Z6892,Z3395,Z3395⟩⟩,⟨⟨Z512,(R Z4684 u60 60),Z512,Z512⟩,⟨Z1341,(R Z5297 u63 63),Z1341,Z1341⟩,⟨(R u113 Z2508 113),(R Z6244 u16 16),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3639,Z7099,Z3639,Z3639⟩⟩,⟨⟨Z773,(R Z4891 u60 60),Z773,Z773⟩,⟨(R u23 Z1586 23),(R Z5467 u32 32),(R u23 Z1586 23),(R u23 Z1586 23)⟩,⟨Z2670,Z6440,Z2670,Z2670⟩,⟨Z3878,(R (R Z7322 u16 16) u92 92),Z3878,Z3878⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4040 u60 60),(R Z7366 u16 16),(R u65 Z24 65)⟩,⟨(R u113 (R u65 Z876 65) 113),(R Z4926 u93 93),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u113 (R u65 Z1720 65) 113),(R Z5602 u93 93),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨Z2734,Z6501,Z2734,Z2734⟩⟩,⟨⟨Z189,Z4224,(R Z7576 u88 88),Z189⟩,⟨Z1067,(R Z5058 u78 78),Z1067,Z1067⟩,⟨(R (R Z2017 u40 40) u47 47),(R (R Z5776 u32 32) u60 60),(R (R Z2017 u40 40) u47 47),(R (R Z2017 u40 40) u47 47)⟩,⟨(R (R Z3101 u92 92) u128 128),(R Z6766 u16 16),(R (R Z3101 u92 92) u128 128),(R (R Z3101 u92 92) u128 128)⟩⟩,⟨⟨Z365,Z4488,Z365,Z365⟩,⟨(R u23 Z1173 23),(R (R (R Z5191 u60 60) u63 63) u78 78),(R u23 Z1173 23),(R u23 Z1173 23)⟩,⟨(R u43 Z2246 43),Z6114,(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨Z3462,Z6956,Z3462,Z3462⟩⟩,⟨⟨(R Z587 u16 16),(R Z4762 u78 78),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1397,Z5355,Z1397,Z1397⟩,⟨(R u49 Z2530 49),Z6320,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3715,Z7191,Z3715,Z3715⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4082 u32 32),(R Z7426 u88 88),(R u1 Z41 1)⟩,⟨Z932,(R Z4955 u93 93),Z932,Z932⟩,⟨Z1779,(R Z5637 u63 63),Z1779,Z1779⟩,⟨(R u120 Z2821 120),(R Z6560 u92 92),(R u120 Z2821 120),(R u120 Z2821 120)⟩⟩,⟨⟨(R u65 Z233 65),(R Z4272 u93 93),(R Z7641 u88 88),(R u65 Z233 65)⟩,⟨Z1104,(R Z5080 u78 78),Z1104,Z1104⟩,⟨(R (R u104 Z2097 104) u112 112),(R Z5966 u16 16),(R (R u104 Z2097 104) u112 112),(R (R u104 Z2097 104) u112 112)⟩,⟨Z3250,(R Z6796 u92 92),Z3250,Z3250⟩⟩,⟨⟨(R u1 Z414 1),(R (R Z4544 u60 60) u93 93),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R Z1301 u93 93),(R Z5221 u63 63),(R Z1301 u93 93),(R Z1301 u93 93)⟩,⟨(R u109 Z2315 109),Z6154,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3540,(R Z6977 u88 88),Z3540,Z3540⟩⟩,⟨⟨(R u45 Z622 45),(R Z4798 u63 63),(R u45 Z622 45),(R u45 Z622 45)⟩,⟨(R (R Z1438 u32 32) u60 60),Z5384,(R (R Z1438 u32 32) u60 60),(R (R Z1438 u32 32) u60 60)⟩,⟨(R u49 Z2579 49),Z6365,(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3765,Z7239,Z3765,Z3765⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z4139 u78 78),Z7456,(R u1 Z89 1)⟩,⟨Z991,(R Z4990 u63 63),Z991,Z991⟩,⟨(R Z1862 u40 40),(R Z5684 u60 60),(R Z1862 u40 40),(R Z1862 u40 40)⟩,⟨Z2946,Z6620,Z2946,Z2946⟩⟩,⟨⟨Z276,(R Z4332 u32 32),Z7702,Z276⟩,⟨Z1129,(R (R Z5117 u32 32) u78 78),Z1129,Z1129⟩,⟨Z2201,Z6002,Z2201,Z2201⟩,⟨Z3328,(R Z6839 u92 92),Z3328,Z3328⟩⟩,⟨⟨Z485,(R (R Z4588 u32 32) u63 63),Z485,Z485⟩,⟨Z1318,(R (R Z5267 u63 63) u93 93),Z1318,Z1318⟩,⟨(R u48 (R (R (R (R Z2457 u16 16) u40 40) u46 46) u47 47) 48),Z6200,(R u48 (R (R (R (R Z2457 u16 16) u40 40) u46 46) u47 47) 48),(R u48 (R (R (R (R Z2457 u16 16) u40 40) u46 46) u47 47) 48)⟩,⟨Z3587,(R Z7057 u16 16),Z3587,Z3587⟩⟩,⟨⟨(R (R Z746 u16 16) u47 47),(R (R Z4856 u60 60) u93 93),(R (R Z746 u16 16) u47 47),(R (R Z746 u16 16) u47 47)⟩,⟨(R u62 Z1529 62),(R Z5443 u93 93),(R u62 Z1529 62),(R u62 Z1529 62)⟩,⟨(R Z2652 u60 60),Z6406,(R Z2652 u60 60),(R Z2652 u60 60)⟩,⟨Z3830,(R (R Z7297 u16 16) u92 92),Z3830,Z3830⟩⟩⟩,⟨⟨⟨Z161,(R (R Z4180 u60 60) u78 78),Z7514,Z161⟩,⟨Z1007,(R Z5015 u32 32),Z1007,Z1007⟩,⟨(R u109 Z1930 109),(R Z5726 u93 93),(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨Z2999,Z6702,Z2999,Z2999⟩⟩,⟨⟨(R u23 Z316 23),Z4434,Z7779,(R u23 Z316 23)⟩,⟨(R u23 Z1153 23),(R (R Z5148 u32 32) u78 78),(R u23 Z1153 23),(R u23 Z1153 23)⟩,⟨(R u107 Z2228 107),(R Z6056 u88 88),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z3415,Z6908,Z3415,Z3415⟩⟩,⟨⟨(R u107 Z542 107),(R Z4733 u78 78),(R u107 Z542 107),(R u107 Z542 107)⟩,⟨Z1351,Z5314,Z1351,Z1351⟩,⟨(R u113 Z2512 113),(R Z6260 u16 16),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3654,(R Z7128 u92 92),Z3654,Z3654⟩⟩,⟨⟨Z808,(R Z4905 u78 78),Z808,Z808⟩,⟨Z1608,(R Z5478 u60 60),Z1608,Z1608⟩,⟨Z2674,(R Z6452 u88 88),Z2674,Z2674⟩,⟨Z3982,(R Z7328 u16 16),Z3982,Z3982⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4054,(R Z7401 u92 92),(R u65 Z28 65)⟩,⟨Z906,Z4937,Z906,Z906⟩,⟨Z1743,(R Z5611 u32 32),Z1743,Z1743⟩,⟨(R u120 Z2764 120),Z6518,(R u120 Z2764 120),(R u120 Z2764 120)⟩⟩,⟨⟨Z193,Z4232,(R Z7588 u92 92),Z193⟩,⟨(R Z1091 u87 87),(R (R Z5063 u32 32) u78 78),(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨(R u104 Z2025 104),(R Z5806 u63 63),(R u104 Z2025 104),(R u104 Z2025 104)⟩,⟨Z3105,(R Z6770 u16 16),Z3105,Z3105⟩⟩,⟨⟨(R (R Z379 u16 16) u40 40),(R Z4510 u63 63),(R (R Z379 u16 16) u40 40),(R (R Z379 u16 16) u40 40)⟩,⟨(R (R Z1227 u32 32) u56 56),(R Z5197 u93 93),(R (R Z1227 u32 32) u56 56),(R (R Z1227 u32 32) u56 56)⟩,⟨(R u107 Z2270 107),(R Z6124 u88 88),(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨Z3488,Z6962,Z3488,Z3488⟩⟩,⟨⟨(R Z591 u16 16),Z4771,(R Z591 u16 16),(R Z591 u16 16)⟩,⟨(R Z1408 u92 92),(R (R Z5363 u32 32) u93 93),(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R u113 Z2550 113),Z6334,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3733,Z7202,Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4098,(R Z7432 u88 88),(R u1 Z45 1)⟩,⟨(R u23 Z941 23),Z4959,(R u23 Z941 23),(R u23 Z941 23)⟩,⟨Z1784,(R (R Z5653 u32 32) u93 93),Z1784,Z1784⟩,⟨(R u120 Z2867 120),Z6572,(R u120 Z2867 120),(R u120 Z2867 120)⟩⟩,⟨⟨Z247,Z4288,(R (R Z7648 u88 88) u92 92),Z247⟩,⟨Z1108,(R Z5089 u78 78),Z1108,Z1108⟩,⟨(R u109 (R u107 Z2139 107) 109),Z5976,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨(R Z3260 u128 128),(R Z6806 u88 88),(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩,⟨⟨Z455,(R Z4556 u32 32),Z455,Z455⟩,⟨(R Z1306 u93 93),Z5241,(R Z1306 u93 93),(R Z1306 u93 93)⟩,⟨(R u109 Z2321 109),Z6162,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3553,(R Z6992 u92 92),Z3553,Z3553⟩⟩,⟨⟨(R u45 Z634 45),(R Z4812 u63 63),(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1477,(R Z5394 u60 60),Z1477,Z1477⟩,⟨(R u113 Z2602 113),Z6372,(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3793,(R Z7255 u92 92),Z3793,Z3793⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z4146 u78 78) u93 93),(R Z7489 u88 88),(R u65 Z115 65)⟩,⟨Z995,(R Z4999 u60 60),Z995,Z995⟩,⟨(R u104 Z1874 104),(R Z5692 u63 63),(R u104 Z1874 104),(R u104 Z1874 104)⟩,⟨Z2976,Z6640,Z2976,Z2976⟩⟩,⟨⟨Z292,Z4348,Z7710,Z292⟩,⟨Z1139,(R (R Z5126 u63 63) u78 78),Z1139,Z1139⟩,⟨Z2205,Z6016,Z2205,Z2205⟩,⟨Z3353,Z6851,Z3353,Z3353⟩⟩,⟨⟨Z499,(R Z4620 u63 63),Z499,Z499⟩,⟨Z1322,(R (R Z5276 u32 32) u63 63),Z1322,Z1322⟩,⟨(R u49 Z2495 49),Z6218,(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3595,(R Z7070 u88 88),Z3595,Z3595⟩⟩,⟨⟨(R Z750 u47 47),(R Z4862 u32 32),(R Z750 u47 47),(R Z750 u47 47)⟩,⟨(R Z1540 u32 32),(R Z5453 u63 63),(R Z1540 u32 32),(R Z1540 u32 32)⟩,⟨(R u120 Z2661 120),Z6418,(R u120 Z2661 120),(R u120 Z2661 120)⟩,⟨Z3849,(R Z7307 u16 16),Z3849,Z3849⟩⟩⟩,⟨⟨⟨Z166,Z4194,Z7531,Z166⟩,⟨Z1019,(R Z5026 u60 60),Z1019,Z1019⟩,⟨Z1962,(R (R Z5735 u60 60) u93 93),Z1962,Z1962⟩,⟨(R u107 Z3031 107),Z6722,(R u107 Z3031 107),(R u107 Z3031 107)⟩⟩,⟨⟨Z328,(R Z4458 u60 60),Z7794,Z328⟩,⟨(R u23 Z1157 23),(R (R (R Z5154 u32 32) u60 60) u78 78),(R u23 Z1157 23),(R u23 Z1157 23)⟩,⟨(R u107 Z2233 107),Z6068,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z3432,(R Z6923 u16 16),Z3432,Z3432⟩⟩,⟨⟨(R u107 Z551 107),(R Z4741 u32 32),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R Z1355 u92 92),Z5321,(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨(R u113 Z2518 113),(R Z6282 u16 16),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3671,Z7138,Z3671,Z3671⟩⟩,⟨⟨(R (R Z825 u78 78) u112 112),(R (R Z4910 u78 78) u93 93),(R (R Z825 u78 78) u112 112),(R (R Z825 u78 78) u112 112)⟩,⟨(R (R Z1622 u87 87) u93 93),(R Z5487 u63 63),(R (R Z1622 u87 87) u93 93),(R (R Z1622 u87 87) u93 93)⟩,⟨(R u49 Z2687 49),(R Z6460 u88 88),(R u49 Z2687 49),(R u49 Z2687 49)⟩,⟨Z3998,(R (R (R Z7333 u16 16) u88 88) u92 92),Z3998,Z3998⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R Z4008 u93 93),(R (R Z7340 u16 16) u88 88),(R u1 Z12 1)⟩,⟨(R u49 (R u1 Z840 1) 49),(R Z4915 u78 78),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R (R (R Z1673 u88 88) u92 92) u128 128),(R (R Z5507 u60 60) u63 63),(R (R (R Z1673 u88 88) u92 92) u128 128),(R (R (R Z1673 u88 88) u92 92) u128 128)⟩,⟨(R u113 Z2714 113),(R Z6478 u88 88),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z178,Z4208,Z7537,Z178⟩,⟨(R Z1038 u88 88),Z5036,(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨(R u104 Z1981 104),(R Z5755 u32 32),(R u104 Z1981 104),(R u104 Z1981 104)⟩,⟨(R u107 Z3042 107),Z6737,(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨(R Z350 u87 87),(R Z4472 u93 93),(R Z350 u87 87),(R Z350 u87 87)⟩,⟨(R u23 Z1162 23),(R Z5165 u78 78),(R u23 Z1162 23),(R u23 Z1162 23)⟩,⟨(R u107 Z2238 107),Z6092,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨Z3451,(R Z6934 u88 88),Z3451,Z3451⟩⟩,⟨⟨Z559,(R Z4752 u78 78),Z559,Z559⟩,⟨Z1361,(R Z5342 u32 32),Z1361,Z1361⟩,⟨(R u49 Z2523 49),Z6300,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3684,Z7150,Z3684,Z3684⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4062,Z7412,(R u65 Z34 65)⟩,⟨Z922,Z4943,Z922,Z922⟩,⟨Z1768,(R Z5622 u60 60),Z1768,Z1768⟩,⟨Z2779,(R Z6540 u92 92),Z2779,Z2779⟩⟩,⟨⟨(R u1 Z201 1),Z4256,Z7601,(R u1 Z201 1)⟩,⟨Z1097,(R (R Z5072 u63 63) u78 78),Z1097,Z1097⟩,⟨(R u120 (R u104 Z2078 104) 120),(R (R Z5851 u60 60) u63 63),(R u120 (R u104 Z2078 104) 120),(R u120 (R u104 Z2078 104) 120)⟩,⟨(R u64 (R u62 Z3160 62) 64),Z6779,(R u64 (R u62 Z3160 62) 64),(R u64 (R u62 Z3160 62) 64)⟩⟩,⟨⟨(R u104 Z386 104),(R Z4520 u93 93),(R u104 Z386 104),(R u104 Z386 104)⟩,⟨Z1275,(R Z5205 u60 60),Z1275,Z1275⟩,⟨(R u107 Z2278 107),Z6136,(R u107 Z2278 107),(R u107 Z2278 107)⟩,⟨Z3496,Z6968,Z3496,Z3496⟩⟩,⟨⟨Z609,(R Z4783 u63 63),Z609,Z609⟩,⟨Z1415,(R Z5373 u32 32),Z1415,Z1415⟩,⟨(R u113 Z2555 113),Z6350,(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3758,(R Z7217 u92 92),Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4122 u78 78),Z7442,(R u65 Z66 65)⟩,⟨(R Z983 u87 87),(R Z4980 u93 93),(R Z983 u87 87),(R Z983 u87 87)⟩,⟨Z1833,(R Z5666 u32 32),Z1833,Z1833⟩,⟨Z2893,Z6588,Z2893,Z2893⟩⟩,⟨⟨Z263,Z4318,(R Z7656 u88 88),Z263⟩,⟨Z1113,(R Z5094 u78 78),Z1113,Z1113⟩,⟨(R Z2176 u46 46),Z5986,(R Z2176 u46 46),(R Z2176 u46 46)⟩,⟨Z3321,(R Z6820 u88 88),Z3321,Z3321⟩⟩,⟨⟨Z472,(R Z4566 u32 32),Z472,Z472⟩,⟨Z1311,(R Z5255 u60 60),Z1311,Z1311⟩,⟨(R u109 Z2327 109),Z6182,(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨Z3569,Z7005,Z3569,Z3569⟩⟩,⟨⟨Z676,(R Z4837 u63 63),Z676,Z676⟩,⟨Z1491,(R Z5407 u63 63),Z1491,Z1491⟩,⟨(R u113 Z2616 113),Z6388,(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3800,Z7267,Z3800,Z3800⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z4152 u32 32) u78 78),(R Z7503 u88 88),(R u65 Z128 65)⟩,⟨Z1000,(R Z5005 u93 93),Z1000,Z1000⟩,⟨(R u104 Z1882 104),(R (R Z5709 u32 32) u93 93),(R u104 Z1882 104),(R u104 Z1882 104)⟩,⟨Z2992,Z6676,Z2992,Z2992⟩⟩,⟨⟨(R Z298 u78 78),(R Z4368 u63 63),(R Z7739 u92 92),(R Z298 u78 78)⟩,⟨(R Z1144 u88 88),(R (R Z5137 u63 63) u78 78),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R u43 Z2216 43),Z6032,(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨Z3378,(R Z6885 u16 16),Z3378,Z3378⟩⟩,⟨⟨(R Z508 u78 78),(R Z4664 u60 60),(R Z508 u78 78),(R Z508 u78 78)⟩,⟨Z1338,(R Z5289 u60 60),Z1338,Z1338⟩,⟨(R u49 Z2505 49),(R Z6238 u16 16),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3633,Z7092,Z3633,Z3633⟩⟩,⟨⟨Z764,(R Z4880 u60 60),Z764,Z764⟩,⟨Z1572,(R Z5464 u32 32),Z1572,Z1572⟩,⟨(R u120 Z2667 120),Z6434,(R u120 Z2667 120),(R u120 Z2667 120)⟩,⟨Z3873,(R Z7317 u16 16),Z3873,Z3873⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4026,(R (R Z7357 u16 16) u92 92),(R u65 Z21 65)⟩,⟨(R u113 (R u65 Z866 65) 113),Z4922,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1678,(R Z5597 u63 63),Z1678,Z1678⟩,⟨(R u113 Z2725 113),(R Z6488 u88 88),(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨Z186,(R Z4216 u32 32),(R Z7570 u88 88),Z186⟩,⟨Z1042,(R Z5046 u63 63),Z1042,Z1042⟩,⟨Z1987,(R (R Z5765 u32 32) u60 60),Z1987,Z1987⟩,⟨Z3092,(R Z6752 u88 88),Z3092,Z3092⟩⟩,⟨⟨Z354,Z4480,Z354,Z354⟩,⟨(R u23 Z1167 23),(R (R Z5177 u63 63) u78 78),(R u23 Z1167 23),(R u23 Z1167 23)⟩,⟨Z2242,(R Z6108 u16 16),Z2242,Z2242⟩,⟨Z3456,Z6946,Z3456,Z3456⟩⟩,⟨⟨Z579,(R (R Z4757 u78 78) u93 93),Z579,Z579⟩,⟨Z1375,(R Z5351 u63 63),Z1375,Z1375⟩,⟨(R u49 Z2527 49),(R Z6312 u92 92),(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3710,(R Z7177 u16 16),Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4076,(R Z7423 u88 88),(R u1 Z38 1)⟩,⟨Z927,(R Z4951 u63 63),Z927,Z927⟩,⟨Z1776,(R Z5631 u63 63),Z1776,Z1776⟩,⟨(R u120 Z2816 120),(R Z6554 u92 92),(R u120 Z2816 120),(R u120 Z2816 120)⟩⟩,⟨⟨(R u65 Z227 65),Z4266,(R Z7634 u88 88),(R u65 Z227 65)⟩,⟨Z1101,(R (R Z5077 u78 78) u93 93),Z1101,Z1101⟩,⟨(R u104 Z2088 104),Z5958,(R u104 Z2088 104),(R u104 Z2088 104)⟩,⟨(R u62 Z3176 62),Z6788,(R u62 Z3176 62),(R u62 Z3176 62)⟩⟩,⟨⟨(R u104 Z394 104),(R Z4530 u93 93),(R u104 Z394 104),(R u104 Z394 104)⟩,⟨Z1283,(R Z5211 u93 93),Z1283,Z1283⟩,⟨(R (R (R u45 Z2312 45) u46 46) u47 47),Z6144,(R (R (R u45 Z2312 45) u46 46) u47 47),(R (R (R u45 Z2312 45) u46 46) u47 47)⟩,⟨Z3521,(R Z6973 u88 88),Z3521,Z3521⟩⟩,⟨⟨(R Z616 u92 92),Z4791,(R Z616 u92 92),(R Z616 u92 92)⟩,⟨(R Z1434 u32 32),(R (R Z5379 u32 32) u60 60),(R Z1434 u32 32),(R Z1434 u32 32)⟩,⟨Z2574,Z6358,Z2574,Z2574⟩,⟨Z3762,(R Z7229 u88 88),Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4130 u78 78),(R Z7451 u92 92),(R u65 Z70 65)⟩,⟨(R Z988 u87 87),Z4984,(R Z988 u87 87),(R Z988 u87 87)⟩,⟨Z1853,(R Z5677 u60 60),Z1853,Z1853⟩,⟨(R u113 Z2934 113),Z6612,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z270,(R Z4326 u93 93),(R Z7689 u92 92),Z270⟩,⟨Z1126,(R (R Z5101 u63 63) u78 78),Z1126,Z1126⟩,⟨Z2197,Z5996,Z2197,Z2197⟩,⟨Z3325,(R Z6826 u88 88),Z3325,Z3325⟩⟩,⟨⟨Z480,(R (R Z4585 u32 32) u63 63),Z480,Z480⟩,⟨Z1315,(R Z5260 u93 93),Z1315,Z1315⟩,⟨(R u109 (R u107 Z2419 107) 109),Z6190,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨Z3583,(R Z7054 u16 16),Z3583,Z3583⟩⟩,⟨⟨(R (R Z695 u16 16) u46 46),(R Z4848 u63 63),(R (R Z695 u16 16) u46 46),(R (R Z695 u16 16) u46 46)⟩,⟨(R u62 Z1526 62),Z5437,(R u62 Z1526 62),(R u62 Z1526 62)⟩,⟨(R (R Z2649 u56 56) u60 60),Z6396,(R (R Z2649 u56 56) u60 60),(R (R Z2649 u56 56) u60 60)⟩,⟨Z3816,(R Z7294 u16 16),Z3816,Z3816⟩⟩⟩,⟨⟨⟨Z158,(R Z4166 u78 78),(R Z7509 u88 88),Z158⟩,⟨Z1004,(R Z5012 u32 32),Z1004,Z1004⟩,⟨(R u45 Z1905 45),(R Z5719 u93 93),(R u45 Z1905 45),(R u45 Z1905 45)⟩,⟨Z2996,Z6692,Z2996,Z2996⟩⟩,⟨⟨(R u23 Z308 23),(R Z4428 u93 93),Z7774,(R u23 Z308 23)⟩,⟨(R u23 Z1150 23),(R (R Z5142 u78 78) u93 93),(R u23 Z1150 23),(R u23 Z1150 23)⟩,⟨(R (R u43 Z2225 43) u47 47),Z6048,(R (R u43 Z2225 43) u47 47),(R (R u43 Z2225 43) u47 47)⟩,⟨Z3399,Z6898,Z3399,Z3399⟩⟩,⟨⟨(R u43 Z519 43),(R Z4690 u63 63),(R u43 Z519 43),(R u43 Z519 43)⟩,⟨Z1342,(R Z5300 u60 60),Z1342,Z1342⟩,⟨(R u113 Z2509 113),(R (R Z6248 u16 16) u88 88),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3641,(R Z7109 u88 88),Z3641,Z3641⟩⟩,⟨⟨Z774,(R Z4893 u63 63),Z774,Z774⟩,⟨(R u23 Z1589 23),(R (R Z5470 u32 32) u60 60),(R u23 Z1589 23),(R u23 Z1589 23)⟩,⟨(R u120 Z2671 120),Z6442,(R u120 Z2671 120),(R u120 Z2671 120)⟩,⟨Z3881,(R Z7323 u16 16),Z3881,Z3881⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4048 u63 63),(R Z7367 u16 16),(R u65 Z25 65)⟩,⟨Z883,Z4931,Z883,Z883⟩,⟨(R u113 (R u65 Z1723 65) 113),(R (R Z5605 u60 60) u93 93),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u62 Z2754 62),Z6504,(R u62 Z2754 62),(R u62 Z2754 62)⟩⟩,⟨⟨Z190,Z4226,Z7579,Z190⟩,⟨Z1078,(R Z5060 u78 78),Z1078,Z1078⟩,⟨(R (R Z2018 u40 40) u47 47),(R (R Z5778 u32 32) u63 63),(R (R Z2018 u40 40) u47 47),(R (R Z2018 u40 40) u47 47)⟩,⟨(R Z3102 u92 92),(R (R Z6767 u16 16) u88 88),(R Z3102 u92 92),(R Z3102 u92 92)⟩⟩,⟨⟨(R (R Z375 u16 16) u40 40),Z4490,(R (R Z375 u16 16) u40 40),(R (R Z375 u16 16) u40 40)⟩,⟨(R u23 Z1202 23),Z5193,(R u23 Z1202 23),(R u23 Z1202 23)⟩,⟨(R u48 (R u43 Z2247 43) 48),Z6116,(R u48 (R u43 Z2247 43) 48),(R u48 (R u43 Z2247 43) 48)⟩,⟨Z3464,(R Z6959 u88 88),Z3464,Z3464⟩⟩,⟨⟨(R Z588 u16 16),(R (R Z4765 u60 60) u78 78),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨Z1403,Z5357,Z1403,Z1403⟩,⟨(R u49 Z2531 49),Z6322,(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3721,(R Z7192 u92 92),Z3721,Z3721⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4084 u32 32),(R Z7429 u88 88),(R u1 Z42 1)⟩,⟨Z933,(R Z4956 u32 32),Z933,Z933⟩,⟨Z1780,(R Z5640 u60 60),Z1780,Z1780⟩,⟨Z2827,(R Z6562 u92 92),Z2827,Z2827⟩⟩,⟨⟨(R u65 Z237 65),(R Z4274 u32 32),(R (R Z7643 u88 88) u92 92),(R u65 Z237 65)⟩,⟨Z1105,(R Z5082 u78 78),Z1105,Z1105⟩,⟨Z2102,Z5970,Z2102,Z2102⟩,⟨Z3252,Z6797,Z3252,Z3252⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4550 u63 63) u93 93),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R Z1302 u93 93),Z5235,(R Z1302 u93 93),(R Z1302 u93 93)⟩,⟨(R u109 Z2316 109),Z6156,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3546,(R Z6978 u88 88),Z3546,Z3546⟩⟩,⟨⟨(R u45 Z625 45),Z4801,(R u45 Z625 45),(R u45 Z625 45)⟩,⟨(R (R Z1439 u32 32) u60 60),(R Z5387 u60 60),(R (R Z1439 u32 32) u60 60),(R (R Z1439 u32 32) u60 60)⟩,⟨(R u49 Z2588 49),Z6366,(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3767,Z7240,Z3767,Z3767⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4140 u78 78),Z7457,(R u1 Z91 1)⟩,⟨Z992,(R Z4991 u93 93),Z992,Z992⟩,⟨(R Z1863 u40 40),(R Z5686 u63 63),(R Z1863 u40 40),(R Z1863 u40 40)⟩,⟨(R u62 Z2965 62),Z6634,(R u62 Z2965 62),(R u62 Z2965 62)⟩⟩,⟨⟨Z283,Z4334,Z7703,Z283⟩,⟨Z1130,(R Z5120 u78 78),Z1130,Z1130⟩,⟨Z2202,Z6010,Z2202,Z2202⟩,⟨Z3339,(R Z6843 u92 92),Z3339,Z3339⟩⟩,⟨⟨Z488,Z4596,Z488,Z488⟩,⟨Z1319,(R Z5270 u32 32),Z1319,Z1319⟩,⟨(R u49 Z2490 49),Z6202,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3589,(R (R Z7058 u16 16) u92 92),Z3589,Z3589⟩⟩,⟨⟨(R (R Z747 u16 16) u47 47),(R (R Z4858 u63 63) u93 93),(R (R Z747 u16 16) u47 47),(R (R Z747 u16 16) u47 47)⟩,⟨(R u62 Z1537 62),(R Z5444 u32 32),(R u62 Z1537 62),(R u62 Z1537 62)⟩,⟨(R (R Z2653 u56 56) u60 60),(R Z6410 u92 92),(R (R Z2653 u56 56) u60 60),(R (R Z2653 u56 56) u60 60)⟩,⟨Z3843,(R Z7298 u16 16),Z3843,Z3843⟩⟩⟩,⟨⟨⟨Z162,(R (R Z4188 u63 63) u78 78),(R Z7522 u92 92),Z162⟩,⟨Z1008,(R (R Z5018 u32 32) u60 60),Z1008,Z1008⟩,⟨Z1939,(R (R Z5729 u60 60) u93 93),Z1939,Z1939⟩,⟨(R u43 Z3015 43),(R Z6715 u16 16),(R u43 Z3015 43),(R u43 Z3015 43)⟩⟩,⟨⟨Z318,Z4436,Z7787,Z318⟩,⟨(R u23 Z1154 23),(R (R Z5149 u32 32) u78 78),(R u23 Z1154 23),(R u23 Z1154 23)⟩,⟨(R u107 Z2229 107),Z6060,(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨Z3417,(R Z6917 u16 16),Z3417,Z3417⟩⟩,⟨⟨(R u107 Z545 107),Z4735,(R u107 Z545 107),(R u107 Z545 107)⟩,⟨Z1352,Z5315,Z1352,Z1352⟩,⟨(R u113 Z2513 113),(R Z6264 u16 16),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3656,(R Z7129 u92 92),Z3656,Z3656⟩⟩,⟨⟨Z809,(R Z4906 u78 78),Z809,Z809⟩,⟨Z1617,(R Z5480 u63 63),Z1617,Z1617⟩,⟨Z2678,(R (R Z6454 u88 88) u92 92),Z2678,Z2678⟩,⟨Z3984,(R Z7329 u16 16),Z3984,Z3984⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4056,Z7402,(R u65 Z29 65)⟩,⟨Z907,Z4939,Z907,Z907⟩,⟨Z1745,(R (R Z5614 u32 32) u60 60),Z1745,Z1745⟩,⟨Z2770,Z6522,Z2770,Z2770⟩⟩,⟨⟨Z194,(R Z4242 u60 60),(R Z7589 u92 92),Z194⟩,⟨(R Z1093 u93 93),(R Z5064 u78 78),(R Z1093 u93 93),(R Z1093 u93 93)⟩,⟨(R u104 Z2032 104),(R (R Z5815 u60 60) u63 63),(R u104 Z2032 104),(R u104 Z2032 104)⟩,⟨(R u62 (R u45 Z3115 45) 62),(R Z6772 u16 16),(R u62 (R u45 Z3115 45) 62),(R u62 (R u45 Z3115 45) 62)⟩⟩,⟨⟨Z380,(R Z4512 u63 63),Z380,Z380⟩,⟨Z1254,(R Z5198 u32 32),Z1254,Z1254⟩,⟨(R u107 Z2271 107),Z6126,(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨Z3489,Z6963,Z3489,Z3489⟩⟩,⟨⟨Z592,(R Z4773 u93 93),Z592,Z592⟩,⟨(R Z1409 u92 92),(R Z5366 u93 93),(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨(R u113 Z2551 113),Z6336,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3735,Z7204,Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4100,(R Z7434 u92 92),(R u65 Z62 65)⟩,⟨Z960,Z4960,Z960,Z960⟩,⟨(R u43 Z1789 43),(R Z5657 u93 93),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u120 (R u104 Z2869 104) 120),Z6574,(R u120 (R u104 Z2869 104) 120),(R u120 (R u104 Z2869 104) 120)⟩⟩,⟨⟨Z249,Z4290,(R (R Z7650 u88 88) u92 92),Z249⟩,⟨Z1109,(R Z5090 u78 78),Z1109,Z1109⟩,⟨(R u109 (R u107 Z2140 107) 109),Z5978,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨(R Z3261 u128 128),Z6809,(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩,⟨⟨Z459,(R Z4558 u32 32),Z459,Z459⟩,⟨Z1307,(R Z5244 u60 60),Z1307,Z1307⟩,⟨(R u109 Z2322 109),Z6164,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3557,(R Z6997 u92 92),Z3557,Z3557⟩⟩,⟨⟨(R u45 Z637 45),(R Z4827 u93 93),(R u45 Z637 45),(R u45 Z637 45)⟩,⟨Z1487,(R Z5396 u63 63),Z1487,Z1487⟩,⟨(R u113 Z2603 113),Z6374,(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3794,Z7258,Z3794,Z3794⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z4148 u78 78) u93 93),Z7490,(R u65 Z116 65)⟩,⟨Z996,(R Z5001 u63 63),Z996,Z996⟩,⟨(R u104 Z1875 104),(R Z5695 u60 60),(R u104 Z1875 104),(R u104 Z1875 104)⟩,⟨Z2982,Z6642,Z2982,Z2982⟩⟩,⟨⟨(R Z294 u78 78),(R Z4358 u60 60),(R Z7734 u92 92),(R Z294 u78 78)⟩,⟨Z1140,(R (R Z5127 u78 78) u93 93),Z1140,Z1140⟩,⟨Z2206,Z6018,Z2206,Z2206⟩,⟨Z3357,Z6852,Z3357,Z3357⟩⟩,⟨⟨Z500,Z4626,Z500,Z500⟩,⟨Z1323,Z5279,Z1323,Z1323⟩,⟨(R u49 Z2496 49),Z6220,(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3596,Z7073,Z3596,Z3596⟩⟩,⟨⟨Z753,(R (R Z4865 u32 32) u60 60),Z753,Z753⟩,⟨Z1556,(R (R Z5454 u32 32) u93 93),Z1556,Z1556⟩,⟨Z2662,Z6420,Z2662,Z2662⟩,⟨Z3854,(R (R Z7308 u16 16) u88 88),Z3854,Z3854⟩⟩⟩,⟨⟨⟨Z167,Z4196,Z7532,Z167⟩,⟨Z1025,(R Z5028 u63 63),Z1025,Z1025⟩,⟨(R (R Z1964 u40 40) u46 46),(R (R Z5737 u63 63) u93 93),(R (R Z1964 u40 40) u46 46),(R (R Z1964 u40 40) u46 46)⟩,⟨(R u107 Z3033 107),(R Z6732 u16 16),(R u107 Z3033 107),(R u107 Z3033 107)⟩⟩,⟨⟨Z331,(R Z4460 u60 60),Z331,Z331⟩,⟨(R u23 Z1158 23),(R (R (R Z5156 u32 32) u63 63) u78 78),(R u23 Z1158 23),(R u23 Z1158 23)⟩,⟨(R u107 Z2234 107),Z6070,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨Z3433,(R Z6927 u16 16),Z3433,Z3433⟩⟩,⟨⟨(R u107 Z554 107),Z4745,(R u107 Z554 107),(R u107 Z554 107)⟩,⟨(R Z1356 u92 92),(R Z5324 u60 60),(R Z1356 u92 92),(R Z1356 u92 92)⟩,⟨(R u113 Z2519 113),(R Z6284 u16 16),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3672,Z7140,Z3672,Z3672⟩⟩,⟨⟨(R (R Z826 u78 78) u112 112),(R (R Z4911 u32 32) u78 78),(R (R Z826 u78 78) u112 112),(R (R Z826 u78 78) u112 112)⟩,⟨(R Z1623 u87 87),(R Z5491 u60 60),(R Z1623 u87 87),(R Z1623 u87 87)⟩,⟨(R u49 Z2688 49),(R Z6464 u88 88),(R u49 Z2688 49),(R u49 Z2688 49)⟩,⟨Z4000,(R (R Z7334 u16 16) u88 88),Z4000,Z4000⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34358 ok34358)
