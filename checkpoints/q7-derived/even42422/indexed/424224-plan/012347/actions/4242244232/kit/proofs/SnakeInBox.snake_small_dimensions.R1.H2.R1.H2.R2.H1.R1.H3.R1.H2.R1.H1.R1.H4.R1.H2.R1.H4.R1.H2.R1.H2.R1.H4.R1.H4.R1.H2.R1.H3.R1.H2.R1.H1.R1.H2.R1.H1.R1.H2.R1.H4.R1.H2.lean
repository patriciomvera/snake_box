import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H4_R1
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
  | n + 1, v => if v == 0 then 0 else (1 <<< (v &&& 511)) ||| mkLits n (v >>> 9)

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
  let st := stepTok depth mask st (w &&& 16383)
  let w := w >>> 14
  let st := stepTok depth mask st (w &&& 16383)
  let w := w >>> 14
  let st := stepTok depth mask st (w &&& 16383)
  stepTok depth mask st (w >>> 14)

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
  have h1 := stepTok_sound depth n hs ha (w &&& 16383)
  have h2 := stepTok_sound depth n h1.1 h1.2 ((w >>> 14) &&& 16383)
  have h3 := stepTok_sound depth n h2.1 h2.2 (((w >>> 14) >>> 14) &&& 16383)
  exact stepTok_sound depth n h3.1 h3.2 (((w >>> 14) >>> 14) >>> 14)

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
    let mask : Nat := 72057594037927935
    .w4 (x &&& mask) ((x >>> 56) &&& mask)
      ((x >>> 112) &&& mask) (x >>> 168)
  | d + 1, x =>
    let n := 224 * 2 ^ d
    .seq (packedGroup d (x &&& ((1 <<< n) - 1))) (packedGroup d (x >>> n))

end ReplayFast

open ReplayFast ReplayFast.Store4
private abbrev w := ReplayFast.Prog.w4
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 524288 in
private def s32052 : Store4 := (node (node (node (node (node (node (lf 3589) (lf 212315) (lf 3589) (lf 3589)) (node (lf 26147) (lf 7260370577680408) (lf 26147) (lf 26147)) (node (lf 35395) (lf 7895893671979072) (lf 35395) (lf 35395)) (node (lf 64342725) (lf 6626363069977612) (lf 64342725) (lf 64342725))) (node (node (lf 9293625257364484) (lf 14594741413912) (lf 9293625257364484) (lf 9293625257364484)) (node (lf 31855040165) (lf 17478939338780) (lf 31855040165) (lf 31855040165)) (node (lf 31867640517) (lf 15350786721804) (lf 31867640517) (lf 31867640517)) (node (lf 12886153764588590) (lf 12253580518420) (lf 12886153764588590) (lf 12886153764588590))) (node (node (lf 14175577117830) (lf 52528712) (lf 14175577117830) (lf 14175577117830)) (node (lf 8202250773) (lf 30106239006) (lf 8202250773) (lf 8202250773)) (node (lf 36375) (lf 16385209588774) (lf 36375) (lf 36375)) (node (lf 17144231350488) (lf 25274906680) (lf 17144231350488) (lf 17144231350488))) (node (node (lf 9857674860046344) (lf 6767788291024912) (lf 9857674860046344) (lf 9857674860046344)) (node (lf 49632923) (lf 58769454) (lf 49632923) (lf 49632923)) (node (lf 25475669) (lf 11703821554696) (lf 25475669) (lf 25475669)) (node (lf 198949) (lf 8597241703982122) (lf 198949) (lf 198949)))) (node (node (node (lf 75403) (lf 209257) (lf 75403) (lf 75403)) (node (lf 30783396517) (lf 25809682456) (lf 30783396517) (lf 30783396517)) (node (lf 8036632798268098) (lf 8951014136257612) (lf 8036632798268098) (lf 8036632798268098)) (node (lf 8671741968485542) (lf 16236615331852) (lf 8671741968485542) (lf 8671741968485542))) (node (node (lf 11278859) (lf 17948) (lf 11278859) (lf 11278859)) (node (lf 29122091) (lf 17069842143260) (lf 29122091) (lf 29122091)) (node (lf 32132404879) (lf 15349713500174) (lf 32132404879) (lf 32132404879)) (node (lf 65923827) (lf 11702189970452) (lf 65923827) (lf 65923827))) (node (node (lf 21647137417) (lf 17484863044704) (lf 21647137417) (lf 21647137417)) (node (lf 32930883221) (lf 7471616935095340) (lf 32930883221) (lf 32930883221)) (node (lf 8670640303869078) (lf 16797527500842) (lf 8670640303869078) (lf 8670640303869078)) (node (lf 17557085609182) (lf 8596416264948772) (lf 17557085609182) (lf 17557085609182))) (node (node (lf 7616019) (lf 8950044010512400) (lf 7616019) (lf 7616019)) (node (lf 8740166173) (lf 25817022516) (lf 8740166173) (lf 8740166173)) (node (lf 114383) (lf 8316449356544008) (lf 114383) (lf 114383)) (node (lf 203057) (lf 8601364872617002) (lf 203057) (lf 203057)))) (node (node (node (lf 18106885) (lf 209269) (lf 18106885) (lf 18106885)) (node (lf 43600008) (lf 12390725860380) (lf 43600008) (lf 43600008)) (node (lf 11547632701049864) (lf 34150087776) (lf 11547632701049864) (lf 11547632701049864)) (node (lf 65393353) (lf 6624851509913614) (lf 65393353) (lf 65393353))) (node (node (lf 10342375949) (lf 26222821422) (lf 10342375949) (lf 10342375949)) (node (lf 17063441) (lf 8948671500015646) (lf 17063441) (lf 17063441)) (node (lf 115401) (lf 28364587050) (lf 115401) (lf 115401)) (node (lf 17075377129684) (lf 16787446984724) (lf 17075377129684) (lf 17075377129684))) (node (node (lf 11422415381) (lf 13213483677712) (lf 11422415381) (lf 11422415381)) (node (lf 15986880039) (lf 7895890987624492) (lf 15986880039) (lf 15986880039)) (node (lf 59093705) (lf 15350799304764) (lf 59093705) (lf 59093705)) (node (lf 209815) (lf 12941289091108) (lf 209815) (lf 209815))) (node (node (lf 10069198377858070) (lf 10878086297624) (lf 10069198377858070) (lf 10069198377858070)) (node (lf 8470158879) (lf 7050093003833398) (lf 8470158879) (lf 8470158879)) (node (lf 120549) (lf 10189287729164) (lf 120549) (lf 120549)) (node (lf 209815) (lf 16380497262648) (lf 209815) (lf 209815)))) (node (node (node (lf 10235399) (lf 13426105548816) (lf 10235399) (lf 10235399)) (node (lf 11818509) (lf 17065547159580) (lf 11818509) (lf 11818509)) (node (lf 8247326714725514) (lf 16385201724424) (lf 8247326714725514) (lf 8247326714725514)) (node (lf 121453) (lf 8174475721856014) (lf 121453) (lf 121453))) (node (node (lf 7189451020506244) (lf 15419383005238) (lf 7189451020506244) (lf 7189451020506244)) (node (lf 63793843) (lf 8949358694788126) (lf 63793843) (lf 63793843)) (node (lf 6128983214411523140) (lf 29973573668) (lf 6128983214411523140) (lf 6128983214411523140)) (node (lf 66973415) (lf 11704633152550) (lf 66973415) (lf 66973415))) (node (node (lf 77335) (lf 11839089432592) (lf 77335) (lf 77335)) (node (lf 8739122713) (lf 17479207775278) (lf 8739122713) (lf 8739122713)) (node (lf 6237280849675981850) (lf 11013942417416) (lf 6237280849675981850) (lf 6237280849675981850)) (node (lf 208149) (lf 6626366559638566) (lf 208149) (lf 208149))) (node (node (lf 25946308241) (lf 7189452077160472) (lf 25946308241) (lf 25946308241)) (node (lf 17071677) (lf 8952248134058038) (lf 17071677) (lf 17071677)) (node (lf 30724709) (lf 16239308101644) (lf 30724709) (lf 30724709)) (node (lf 210255) (lf 8601367556971582) (lf 210255) (lf 210255))))) (node (node (node (node (lf 9735) (lf 213345) (lf 9735) (lf 9735)) (node (lf 91811) (lf 24199063576) (lf 91811) (lf 91811)) (node (lf 100933) (lf 30115151936) (lf 100933) (lf 100933)) (node (lf 29151847) (lf 8315212942824460) (lf 29151847) (lf 29151847))) (node (node (lf 38081159) (lf 17480959458328) (lf 38081159) (lf 38081159)) (node (lf 25412586125) (lf 13769684058140) (lf 25412586125) (lf 25412586125)) (node (lf 8318657665534092) (lf 16247763818508) (lf 8318657665534092) (lf 8318657665534092)) (node (lf 66969319) (lf 15964432289812) (lf 66969319) (lf 66969319))) (node (node (lf 74257) (lf 17482160576547) (lf 74257) (lf 74257)) (node (lf 15718443541) (lf 12530044394540) (lf 15718443541) (lf 15718443541)) (node (lf 114393) (lf 14525087119402) (lf 114393) (lf 114393)) (node (lf 66975475) (lf 31717382200) (lf 66975475) (lf 66975475))) (node (node (lf 21649239701) (lf 8949219376785424) (lf 21649239701) (lf 21649239701)) (node (lf 65896115) (lf 6767930561817652) (lf 65896115) (lf 65896115)) (node (lf 24422941) (lf 6625950216243208) (lf 24422941) (lf 24422941)) (node (lf 207141) (lf 16790399774762) (lf 207141) (lf 207141)))) (node (node (node (lf 99987) (lf 204141) (lf 99987) (lf 99987)) (node (lf 10347922430116870) (lf 27420301336) (lf 10347922430116870) (lf 10347922430116870)) (node (lf 8036632797480068) (lf 34144844876) (lf 8036632797480068) (lf 8036632797480068)) (node (lf 12674634408839240) (lf 8175712404011020) (lf 12674634408839240) (lf 12674634408839240))) (node (node (lf 40704651) (lf 34142485532) (lf 40704651) (lf 40704651)) (node (lf 16539151) (lf 55617564) (lf 16539151) (lf 16539151)) (node (lf 59088585) (lf 16385203297294) (lf 59088585) (lf 59088585)) (node (lf 16271059509) (lf 8315214016566292) (lf 16271059509) (lf 16271059509))) (node (node (lf 11014615144584) (lf 66684542) (lf 11014615144584) (lf 11014615144584)) (node (lf 32930876053) (lf 7191378906877996) (lf 32930876053) (lf 32930876053)) (node (lf 31765077) (lf 16247773780018) (lf 31765077) (lf 31765077)) (node (lf 8989227831901374) (lf 6696735035905060) (lf 8989227831901374) (lf 8989227831901374))) (node (node (lf 81563) (lf 7895337473710096) (lf 81563) (lf 81563)) (node (lf 50690741) (lf 8739767241971764) (lf 50690741) (lf 50690741)) (node (lf 24202299619416) (lf 11014211902476) (lf 24202299619416) (lf 24202299619416)) (node (lf 197939) (lf 8597929972496434) (lf 197939) (lf 197939)))) (node (node (node (lf 51712645) (lf 199555) (lf 51712645) (lf 51712645)) (node (lf 60901512) (lf 14039999593500) (lf 60901512) (lf 60901512)) (node (lf 61182661) (lf 9639002118152) (lf 61182661) (lf 61182661)) (node (lf 29152843) (lf 11703823127566) (lf 29152843) (lf 29152843))) (node (node (lf 4830535838627795972) (lf 30115938350) (lf 4830535838627795972) (lf 4830535838627795972)) (node (lf 40814270480) (lf 15414394379294) (lf 40814270480) (lf 40814270480)) (node (lf 15420865220752) (lf 58540088) (lf 15420865220752) (lf 15420865220752)) (node (lf 16868812368052) (lf 8597925945964564) (lf 16868812368052) (lf 16868812368052))) (node (node (lf 28628560531) (lf 15412515321872) (lf 28628560531) (lf 28628560531)) (node (lf 24608853655) (lf 30109909036) (lf 24608853655) (lf 24608853655)) (node (lf 56988313) (lf 16383604743228) (lf 56988313) (lf 56988313)) (node (lf 201993) (lf 16789594468388) (lf 201993) (lf 201993))) (node (node (lf 25677872795) (lf 14039194286104) (lf 25677872795) (lf 25677872795)) (node (lf 50691767) (lf 7894517940256822) (lf 50691767) (lf 50691767)) (node (lf 120551) (lf 8172963624921100) (lf 120551) (lf 120551)) (node (lf 202053) (lf 16798721298488) (lf 202053) (lf 202053)))) (node (node (node (lf 43848327) (lf 42803216) (lf 43848327) (lf 43848327)) (node (lf 8199099917) (lf 25786604572) (lf 8199099917) (lf 8199099917)) (node (lf 11688645605233732) (lf 29972568076) (lf 11688645605233732) (lf 11688645605233732)) (node (lf 25028545517612) (lf 8597237945885710) (lf 25028545517612) (lf 25028545517612))) (node (node (lf 73231) (lf 13770118172736) (lf 73231) (lf 73231)) (node (lf 92725) (lf 7472302250819614) (lf 92725) (lf 92725)) (node (lf 32940337861) (lf 16246159497252) (lf 32940337861) (lf 32940337861)) (node (lf 127609) (lf 16377557605414) (lf 127609) (lf 127609))) (node (node (lf 40185491) (lf 7259819748120592) (lf 40185491) (lf 40185491)) (node (lf 16257413685) (lf 17480549957678) (lf 16257413685) (lf 16257413685)) (node (lf 128733) (lf 6624300948789256) (lf 128733) (lf 128733)) (node (lf 217369) (lf 6697972254930982) (lf 217369) (lf 217369))) (node (node (lf 30241272465) (lf 8737564460603416) (lf 30241272465) (lf 30241272465)) (node (lf 33343) (lf 7261750335934528) (lf 33343) (lf 33343)) (node (lf 28625477) (lf 6274107029604364) (lf 28625477) (lf 28625477)) (lf 221519)))) (node (node (node (node (lf 71301) (lf 221537) (lf 71301) (lf 71301)) (node (lf 10280714512909316) (lf 7471614250740760) (lf 10280714512909316) (lf 10280714512909316)) (node (lf 5840188786643076100) (lf 27701320776) (lf 5840188786643076100) (lf 5840188786643076100)) (node (lf 62771943) (lf 6626912825795596) (lf 62771943) (lf 62771943))) (node (node (lf 40178309) (lf 24470383644) (lf 40178309) (lf 40178309)) (node (lf 12942525941900) (lf 15418957791260) (lf 12942525941900) (lf 12942525941900)) (node (lf 11759152057324558) (lf 29972569102) (lf 11759152057324558) (lf 11759152057324558)) (node (lf 62773993) (lf 6274108103346196) (lf 62773993) (lf 62773993))) (node (node (lf 4463113) (lf 54101582) (lf 4463113) (lf 4463113)) (node (lf 15717386773) (lf 17477865593900) (lf 15717386773) (lf 15717386773)) (node (lf 108231) (lf 15350794586154) (lf 108231) (lf 108231)) (node (lf 128747) (lf 15968193531964) (lf 128747) (lf 128747))) (node (node (lf 11015690987656) (lf 24465402896) (lf 11015690987656) (lf 11015690987656)) (node (lf 17205419926698) (lf 8738255413472308) (lf 17205419926698) (lf 17205419926698)) (node (lf 58043085) (lf 6696731277808648) (lf 58043085) (lf 58043085)) (node (lf 202023) (lf 8316453919946794) (lf 202023) (lf 202023)))) (node (node (node (lf 5509637) (lf 203119) (lf 5509637) (lf 5509637)) (node (lf 48057991) (lf 8740313239693336) (lf 48057991) (lf 48057991)) (node (lf 60661447) (lf 34145369166) (lf 60661447) (lf 60661447)) (node (lf 119527) (lf 6909212438330380) (lf 119527) (lf 119527))) (node (node (lf 44899979) (lf 14044987168798) (lf 44899979) (lf 44899979)) (node (lf 6319525391) (lf 65073180) (lf 6319525391) (lf 6319525391)) (node (lf 59088529) (lf 15347299144724) (lf 59088529) (lf 59088529)) (node (lf 13096848483985460) (lf 6908388878345236) (lf 13096848483985460) (lf 13096848483985460))) (node (node (lf 40708755) (lf 7188076613873680) (lf 40708755) (lf 40708755)) (node (lf 16791892478100) (lf 7262022529488940) (lf 16791892478100) (lf 16791892478100)) (node (lf 25473561) (lf 29979867192) (lf 25473561) (lf 25473561)) (node (lf 31769153) (lf 12254093272100) (lf 31769153) (lf 31769153))) (node (node (lf 9996488740972556) (lf 8739899849088016) (lf 9996488740972556) (lf 9996488740972556)) (node (lf 25819441324) (lf 27696077876) (lf 25819441324) (lf 25819441324)) (node (lf 52837) (lf 6905913903422476) (lf 52837) (lf 52837)) (node (lf 220469) (lf 8319478650687538) (lf 220469) (lf 220469)))) (node (node (node (lf 43330181) (lf 211867) (lf 43330181) (lf 43330181)) (node (lf 10492233063875594) (lf 17063668104220) (lf 10492233063875594) (lf 10492233063875594)) (node (lf 8177644761352328) (lf 29972566024) (lf 8177644761352328) (lf 8177644761352328)) (node (lf 62248651) (lf 13490529536014) (lf 62248651) (lf 62248651))) (node (node (lf 27552717451) (lf 47269428) (lf 27552717451) (lf 27552717451)) (node (lf 91699) (lf 6415946446563358) (lf 91699) (lf 91699)) (node (lf 42515) (lf 29980442686) (lf 42515) (lf 42515)) (node (lf 31780407) (lf 11704364717092) (lf 31780407) (lf 31780407))) (node (node (lf 28635902613) (lf 6062589015505936) (lf 28635902613) (lf 28635902613)) (node (lf 16930540709030) (lf 14042952394798) (lf 16930540709030) (lf 16930540709030)) (node (lf 47691) (lf 16247778498628) (lf 47691) (lf 47691)) (node (lf 203021) (lf 8316453114640420) (lf 203021) (lf 203021))) (node (node (lf 7821947101064334) (lf 6344065068055576) (lf 7821947101064334) (lf 7821947101064334)) (node (lf 34276212407) (lf 8739767510407222) (lf 34276212407) (lf 34276212407)) (node (lf 120515) (lf 11291505739788) (lf 120515) (lf 120515)) (node (lf 211273) (lf 8176268602279996) (lf 211273) (lf 211273)))) (node (node (node (lf 52240007) (lf 11222520970264) (lf 52240007) (lf 52240007)) (node (lf 28596773) (lf 33317477404) (lf 28596773) (lf 28596773)) (node (lf 53843597) (lf 14522663326732) (lf 53843597) (lf 53843597)) (node (lf 62245581) (lf 6909075267811342) (lf 62245581) (lf 62245581))) (node (node (lf 10611335695) (lf 15419385626688) (lf 10611335695) (lf 10611335695)) (node (lf 15718443571) (lf 26885001246) (lf 15718443571) (lf 15718443571)) (node (lf 8600134121530564) (lf 16797525927972) (lf 8600134121530564) (lf 8600134121530564)) (node (lf 16271069753) (lf 13079559568426) (lf 16271069753) (lf 16271069753))) (node (node (lf 41758355) (lf 8948669620967440) (lf 41758355) (lf 41758355)) (node (lf 10985779033828404) (lf 17482160576558) (lf 10985779033828404) (lf 10985779033828404)) (node (lf 108235) (lf 11014210853896) (lf 108235) (lf 108235)) (node (lf 215325) (lf 8386822127777830) (lf 215325) (lf 215325))) (node (node (lf 15414813339792) (lf 12527360039960) (lf 15414813339792) (lf 15414813339792)) (node (lf 33337) (lf 26893914176) (lf 33337) (lf 33337)) (node (lf 26511909) (lf 8174063136557068) (lf 26511909) (lf 26511909)) (lf 217429)))) (node (node (node (node (lf 71303) (lf 201065) (lf 71303) (lf 71303)) (node (lf 60119717) (lf 7190826466705432) (lf 60119717) (lf 60119717)) (node (lf 30791799493) (lf 30117249096) (lf 30791799493) (lf 30791799493)) (node (lf 62770887) (lf 8597237677450252) (lf 62770887) (lf 62770887))) (node (node (lf 7047339141565572) (lf 27431573532) (lf 7047339141565572) (lf 7047339141565572)) (node (lf 16243074877580) (lf 15420031537180) (lf 16243074877580) (lf 16243074877580)) (node (lf 62758599) (lf 15347297571854) (lf 62758599) (lf 62758599)) (node (lf 62511336) (lf 8314801699702804) (lf 62511336) (lf 62511336))) (node (node (lf 38084237) (lf 58769443) (lf 38084237) (lf 38084237)) (node (lf 25414690453) (lf 24204306476) (lf 25414690453) (lf 25414690453)) (node (lf 114327) (lf 16247771682858) (lf 114327) (lf 114327)) (node (lf 33349183) (lf 16380778830910) (lf 33349183) (lf 33349183))) (node (node (lf 14864921996424) (lf 7261194137665552) (lf 14864921996424) (lf 14864921996424)) (node (lf 17205417301146) (lf 7261198969503796) (lf 17205417301146) (lf 17205417301146)) (node (lf 48719) (lf 8597237140579336) (lf 48719) (lf 48719)) (node (lf 203051) (lf 8316591358901290) (lf 203051) (lf 203051)))) (node (node (node (lf 9705989) (lf 199029) (lf 9705989) (lf 9705989)) (node (lf 43862665) (lf 8952244107526168) (lf 43862665) (lf 43862665)) (node (lf 11964549641) (lf 33341632596) (lf 11964549641) (lf 11964549641)) (node (lf 65393381) (lf 8600948529221644) (lf 65393381) (lf 65393381))) (node (node (lf 7118946179815563) (lf 45172268) (lf 7118946179815563) (lf 7118946179815563)) (node (lf 14914706983) (lf 7189452882466846) (lf 14914706983) (lf 14914706983)) (node (lf 53842577) (lf 16247765915668) (lf 53842577) (lf 53842577)) (node (lf 33484557013) (lf 13076581085204) (lf 33484557013) (lf 33484557013))) (node (node (lf 11415071251) (lf 11839088900112) (lf 11415071251) (lf 11415071251)) (node (lf 8470687283) (lf 8950872402335788) (lf 8470687283) (lf 8470687283)) (node (lf 59093717) (lf 32002333752) (lf 59093717) (lf 59093717)) (node (lf 203659) (lf 8175028430464036) (lf 203659) (lf 203659))) (node (node (lf 5119330265992800268) (lf 30102568976) (lf 5119330265992800268) (lf 5119330265992800268)) (node (lf 17062723127) (lf 8951423231895604) (lf 17062723127) (lf 17062723127)) (node (lf 58983) (lf 11015017211916) (lf 58983) (lf 58983)) (node (lf 201017) (lf 8601228507404338) (lf 201017) (lf 201017)))) (node (node (node (lf 69127) (lf 26210220048) (lf 69127) (lf 69127)) (node (lf 16103487915146) (lf 13766999693340) (lf 16103487915146) (lf 16103487915146)) (node (lf 53843595) (lf 15348369744904) (lf 53843595) (lf 53843595)) (node (lf 62772907) (lf 11426506755086) (lf 62772907) (lf 62772907))) (node (node (lf 27560059533) (lf 14044993460278) (lf 27560059533) (lf 27560059533)) (node (lf 10774258872239122) (lf 8949221255833630) (lf 10774258872239122) (lf 10774258872239122)) (node (lf 108179) (lf 14522669618212) (lf 108179) (lf 108179)) (node (lf 65400551) (lf 13078754262052) (lf 65400551) (lf 65400551))) (node (node (lf 14592728181394) (lf 7188488930737168) (lf 14592728181394) (lf 14592728181394)) (node (lf 8668436843023510) (lf 17478939338798) (lf 8668436843023510) (lf 8668436843023510)) (node (lf 42523) (lf 16798746208360) (lf 42523) (lf 42523)) (node (lf 220433) (lf 8389845516341284) (lf 220433) (lf 220433))) (node (node (lf 7824008685366414) (lf 21246262296) (lf 7824008685366414) (lf 7824008685366414)) (node (lf 66944671) (lf 8951011183467574) (lf 66944671) (lf 66944671)) (node (lf 100003) (lf 12940773193740) (lf 100003) (lf 100003)) (node (lf 221513) (lf 8389848737566780) (lf 221513) (lf 221513)))) (node (node (node (lf 9802355207) (lf 13426107645976) (lf 9802355207) (lf 9802355207)) (node (lf 8199096845) (lf 14042952394780) (lf 8199096845) (lf 8199096845)) (node (lf 53840525) (lf 12938073896972) (lf 53840525) (lf 53840525)) (node (lf 16317982808236) (lf 8175850111400974) (lf 16317982808236) (lf 16317982808236))) (node (node (lf 21378702983) (lf 17480969944128) (lf 21378702983) (lf 21378702983)) (node (lf 7126927893) (lf 8739901728136222) (lf 7126927893) (lf 7126927893)) (node (lf 8600133718083732) (lf 14525086070822) (lf 8600133718083732) (lf 8600133718083732)) (node (lf 33485089513) (lf 16378094476330) (lf 33485089513) (lf 33485089513))) (node (node (lf 78361) (lf 15412515331088) (lf 78361) (lf 78361)) (node (lf 50166427) (lf 17482429013038) (lf 50166427) (lf 50166427)) (node (lf 104091) (lf 6694807132445704) (lf 104091) (lf 104091)) (node (lf 213279) (lf 6626916852327466) (lf 213279) (lf 213279))) (node (node (lf 15418974875792) (lf 6415945641256984) (lf 15418974875792) (lf 15418974875792)) (node (lf 25953925280) (lf 7473268886903872) (lf 25953925280) (lf 25953925280)) (node (lf 61196965) (lf 6626088192068620) (lf 61196965) (lf 61196965)) (lf 214359))))) (node (node (node (node (node (lf 5637) (lf 215387) (lf 5637) (lf 5637)) (node (lf 84643) (lf 7471476811786264) (lf 84643) (lf 84643)) (node (lf 101059) (lf 8740318608402496) (lf 101059) (lf 101059)) (node (lf 64342693) (lf 6696731814679564) (lf 64342693) (lf 64342693))) (node (node (lf 9293625259201030) (lf 15419375140888) (lf 9293625259201030) (lf 9293625259201030)) (node (lf 25412589197) (lf 14043220831260) (lf 25412589197) (lf 25412589197)) (node (lf 29715958413) (lf 15971275296780) (lf 29715958413) (lf 29715958413)) (node (lf 12885122300288046) (lf 21513662484) (lf 12885122300288046) (lf 12885122300288046))) (node (node (lf 14177456430730) (lf 17481641819208) (lf 14177456430730) (lf 14177456430730)) (node (lf 15719494197) (lf 8952244912832542) (lf 15719494197) (lf 15719494197)) (node (lf 60951) (lf 14523744937002) (lf 60951) (lf 60951)) (node (lf 33484820696) (lf 25543343160) (lf 33484820696) (lf 33484820696))) (node (node (lf 9857679021583380) (lf 7190000759236624) (lf 9857679021583380) (lf 9857679021583380)) (node (lf 65895083) (lf 17484844941358) (lf 65895083) (lf 65895083)) (node (lf 25475661) (lf 21510516744) (lf 25475661) (lf 25475661)) (node (lf 199973) (lf 12942094397482) (lf 199973) (lf 199973)))) (node (node (node (lf 83595) (lf 199021) (lf 83595) (lf 83595)) (node (lf 8034429470852228) (lf 7472851201331224) (lf 8034429470852228) (lf 8034429470852228)) (node (lf 7473132551373956) (lf 28507678796) (lf 7473132551373956) (lf 7473132551373956)) (node (lf 119401) (lf 16374054809612) (lf 119401) (lf 119401))) (node (node (lf 19667467) (lf 83484) (lf 19667467) (lf 19667467)) (node (lf 16539175) (lf 53516316) (lf 16539175) (lf 16539175)) (node (lf 8389164117101710) (lf 15349981936654) (lf 8389164117101710) (lf 8389164117101710)) (node (lf 64349875) (lf 6626364143719444) (lf 64349875) (lf 64349875))) (node (node (lf 38083209) (lf 65111672) (lf 38083209) (lf 38083209)) (node (lf 25414683285) (lf 24472742956) (lf 25414683285) (lf 25414683285)) (node (lf 111193) (lf 29977243698) (lf 111193) (lf 111193)) (node (lf 17557085600958) (lf 6274522567693348) (lf 17557085600958) (lf 17557085600958))) (node (node (lf 7616011) (lf 7191375148781584) (lf 7616011) (lf 7616011)) (node (lf 8201198109) (lf 7191379980619828) (lf 8201198109) (lf 8201198109)) (node (lf 130783) (lf 8386818101245960) (lf 130783) (lf 130783)) (node (lf 204081) (lf 12943168139314) (lf 204081) (lf 204081)))) (node (node (node (lf 37032581) (lf 203659) (lf 37032581) (lf 37032581)) (node (lf 60902564) (lf 12528165338140) (lf 60902564) (lf 60902564)) (node (lf 11547632701048840) (lf 34156379256) (lf 11547632701048840) (lf 11547632701048840)) (node (lf 120427) (lf 8313701382760462) (lf 120427) (lf 120427))) (node (node (lf 10346570253) (lf 26894700590) (lf 10346570253) (lf 10346570253)) (node (lf 17062417) (lf 12528165346334) (lf 17062417) (lf 17062417)) (node (lf 59085457) (lf 29975199786) (lf 59085457) (lf 59085457)) (node (lf 17075377129652) (lf 6909076073117716) (lf 17075377129652) (lf 17075377129652))) (node (node (lf 4974933052512019460) (lf 13763241588752) (lf 4974933052512019460) (lf 4974933052512019460)) (node (lf 5588619561984091158) (lf 8740315924047916) (lf 5588619561984091158) (lf 5588619561984091158)) (node (lf 65389273) (lf 15971287879740) (lf 65389273) (lf 65389273)) (node (lf 222127) (lf 15964957601828) (lf 222127) (lf 222127))) (node (node (lf 10069198377858062) (lf 11840162641944) (lf 10069198377858062) (lf 10069198377858062)) (node (lf 17062194735) (lf 7190830493237302) (lf 17062194735) (lf 17062194735)) (node (lf 124645) (lf 6624851241478156) (lf 124645) (lf 124645)) (node (lf 222127) (lf 16792815695928) (lf 222127) (lf 222127)))) (node (node (node (lf 18632199) (lf 13770105589776) (lf 18632199) (lf 18632199)) (node (lf 28596779) (lf 45111324) (lf 28596779) (lf 28596779)) (node (lf 105037) (lf 16797518587912) (lf 105037) (lf 105037)) (node (lf 25028547102764) (lf 8315213211259918) (lf 25028547102764) (lf 25028547102764))) (node (node (lf 14041896524426) (lf 47793718) (lf 14041896524426) (lf 14041896524426)) (node (lf 48064147) (lf 7050089782607902) (lf 48064147) (lf 48064147)) (node (lf 6128138514200037396) (lf 14525085546532) (lf 6128138514200037396) (lf 6128138514200037396)) (node (lf 66973367) (lf 22322114598) (lf 66973367) (lf 66973367))) (node (node (lf 8139287) (lf 6415394811697168) (lf 8139287) (lf 8139287)) (node (lf 16257413687) (lf 14182002491438) (lf 16257413687) (lf 16257413687)) (node (lf 114397) (lf 5990982246471688) (lf 114397) (lf 114397)) (node (lf 211225) (lf 8596691411293222) (lf 211225) (lf 211225))) (node (node (lf 30241275537) (lf 7259820821862424) (lf 30241275537) (lf 30241275537)) (node (lf 17071677) (lf 33333768246) (lf 17071677) (lf 17071677)) (node (lf 27576901) (lf 16376747056140) (lf 27576901) (lf 27576901)) (lf 213327)))) (node (node (node (node (lf 9739) (lf 215393) (lf 9739) (lf 9739)) (node (lf 84517) (lf 8949220450527256) (lf 84517) (lf 84517)) (node (lf 11428729413) (lf 33336389696) (lf 11428729413) (lf 11428729413)) (node (lf 27577895) (lf 8385581687526412) (lf 27577895) (lf 27577895))) (node (node (lf 40178311) (lf 26213891100) (lf 40178311) (lf 40178311)) (node (lf 31859235493) (lf 14044563013660) (lf 31859235493) (lf 31859235493)) (node (lf 106063) (lf 16385202773004) (lf 106063) (lf 106063)) (node (lf 62770895) (lf 16239310198804) (lf 62770895) (lf 62770895))) (node (node (lf 2285640201) (lf 17482160576579) (lf 2285640201) (lf 2285640201)) (node (lf 8201194005) (lf 14179318127660) (lf 8201194005) (lf 8201194005)) (node (lf 111303) (lf 15349720840234) (lf 111303) (lf 111303)) (node (lf 66975467) (lf 32791128120) (lf 66975467) (lf 66975467))) (node (node (lf 21649239689) (lf 6767925729979408) (lf 21649239689) (lf 21649239689)) (node (lf 50157211) (lf 7190143030029364) (lf 50157211) (lf 50157211)) (node (lf 24418845) (lf 6626087655197704) (lf 24418845) (lf 24418845)) (node (lf 208165) (lf 6697972791801898) (lf 208165) (lf 208165)))) (node (node (node (lf 6836920372497540) (lf 209261) (lf 6836920372497540) (lf 6836920372497540)) (node (lf 10351222040579618) (lf 7473263518194712) (lf 10351222040579618) (lf 10351222040579618)) (node (lf 101959) (lf 28508203086) (lf 101959) (lf 101959)) (node (lf 24755145329736) (lf 8316449893414924) (lf 24755145329736) (lf 24755145329736))) (node (node (lf 44898955) (lf 26213899294) (lf 44898955) (lf 44898955)) (node (lf 29130287) (lf 17483234322460) (lf 29130287) (lf 29130287)) (node (lf 106185) (lf 28361959444) (lf 106185) (lf 106185)) (node (lf 13096848487663668) (lf 8596688995374100) (lf 13096848487663668) (lf 13096848487663668))) (node (node (lf 13380115) (lf 10464695169040) (lf 13380115) (lf 13380115)) (node (lf 12943601780884) (lf 7261747651579948) (lf 12943601780884) (lf 12943601780884)) (node (lf 23374361) (lf 16795918985266) (lf 23374361) (lf 23374361)) (node (lf 33354337) (lf 8174478674646052) (lf 33354337) (lf 33354337))) (node (node (lf 79507) (lf 8739762410133520) (lf 79507) (lf 79507)) (node (lf 50690733) (lf 27427641396) (lf 50690733) (lf 50690733)) (node (lf 59095713) (lf 5850382732893196) (lf 59095713) (lf 59095713)) (node (lf 202035) (lf 8598067411450930) (lf 202035) (lf 202035)))) (node (node (node (lf 39131781) (lf 201607) (lf 39131781) (lf 39131781)) (node (lf 10488109895271434) (lf 14177439071260) (lf 10488109895271434) (lf 10488109895271434)) (node (lf 52791945) (lf 15343269451784) (lf 52791945) (lf 52791945)) (node (lf 29152811) (lf 21512089614) (lf 29152811) (lf 29152811))) (node (node (lf 4830535840238408708) (lf 83502) (lf 4830535840238408708) (lf 4830535840238408708)) (node (lf 20899322943504) (lf 17063668112414) (lf 20899322943504) (lf 20899322943504)) (node (lf 108115) (lf 28369305660) (lf 108115) (lf 108115)) (node (lf 17075373451444) (lf 8317000722974740) (lf 17075373451444) (lf 17075373451444))) (node (node (lf 28635900563) (lf 17061789054992) (lf 28635900563) (lf 28635900563)) (node (lf 25683644055) (lf 33331146796) (lf 25683644055) (lf 25683644055)) (node (lf 65385113) (lf 16385215355964) (lf 65385113) (lf 65385113)) (node (lf 206089) (lf 6697971986495524) (lf 206089) (lf 206089))) (node (node (lf 25677872791) (lf 14588952197144) (lf 25677872791) (lf 25677872791)) (node (lf 50691743) (lf 8738942876680246) (lf 50691743) (lf 50691743)) (node (lf 124647) (lf 8313701114325004) (lf 124647) (lf 124647)) (node (lf 204101) (lf 16799258171448) (lf 204101) (lf 204101)))) (node (node (node (lf 52236935) (lf 51191824) (lf 52236935) (lf 52236935)) (node (lf 14641550861) (lf 26862443548) (lf 14641550861) (lf 14641550861)) (node (lf 11687544079550476) (lf 14521858017292) (lf 11687544079550476) (lf 11687544079550476)) (node (lf 62248653) (lf 12938336301070) (lf 62248653) (lf 62248653))) (node (node (lf 10607664651) (lf 14044996081728) (lf 10607664651) (lf 10607664651)) (node (lf 8202250803) (lf 7894514719031326) (lf 8202250803) (lf 8202250803)) (node (lf 32940337813) (lf 16247770109988) (lf 32940337813) (lf 32940337813)) (node (lf 31779433) (lf 12254925841450) (lf 31779433) (lf 31779433))) (node (node (lf 41759383) (lf 7893138450438160) (lf 41759383) (lf 41759383)) (node (lf 16255314457) (lf 14183076237358) (lf 16255314457) (lf 16255314457)) (node (lf 113307) (lf 6694669693491208) (lf 113307) (lf 113307)) (node (lf 220441) (lf 6909078489036838) (lf 220441) (lf 220441))) (node (node (lf 30249665177) (lf 23125317656) (lf 30249665177) (lf 30249665177)) (node (lf 17070649) (lf 7472856570040384) (lf 17070649) (lf 17070649)) (node (lf 28625445) (lf 11288799365132) (lf 28625445) (lf 28625445)) (lf 211285)))) (node (node (node (node (lf 75397) (lf 197987) (lf 75397) (lf 75397)) (node (lf 10280715586651140) (lf 8738251655375896) (lf 10280715586651140) (lf 10280715586651140)) (node (lf 5840189336398889988) (lf 8951013599386696) (lf 5840189336398889988) (lf 5840189336398889988)) (node (lf 61198023) (lf 6908387804603404) (lf 61198023) (lf 61198023))) (node (node (lf 40182409) (lf 26220194844) (lf 40182409) (lf 40182409)) (node (lf 16243074880676) (lf 50364444) (lf 16243074880676) (lf 16243074880676)) (node (lf 11759152057322510) (lf 15346492262414) (lf 11759152057322510) (lf 11759152057322510)) (node (lf 122605) (lf 11289873106964) (lf 122605) (lf 122605))) (node (node (lf 18693983049736) (lf 15421668114516) (lf 18693983049736) (lf 18693983049736)) (node (lf 5552520258781471764) (lf 7190004517333036) (lf 5552520258781471764) (lf 5552520258781471764)) (node (lf 126675) (lf 15971283161130) (lf 126675) (lf 126675)) (node (lf 130687) (lf 16243071440956) (lf 130687) (lf 130687))) (node (node (lf 7610840062175368) (lf 8949356815739920) (lf 7610840062175368) (lf 7610840062175368)) (node (lf 17205419926682) (lf 24474840116) (lf 17205419926682) (lf 17205419926682)) (node (lf 30122813644) (lf 8385581150655496) (lf 30122813644) (lf 30122813644)) (node (lf 208167) (lf 8386822664648746) (lf 208167) (lf 208167)))) (node (node (node (lf 9703941) (lf 205711) (lf 9703941) (lf 9703941)) (node (lf 60649127) (lf 28494047256) (lf 60649127) (lf 60649127)) (node (lf 8106588688450694) (lf 8741145926484052) (lf 8106588688450694) (lf 8106588688450694)) (node (lf 65393383) (lf 8316587332369420) (lf 65393383) (lf 65393383))) (node (node (lf 53288587) (lf 14594742986782) (lf 53288587) (lf 53288587)) (node (lf 14910510631) (lf 66649116) (lf 14910510631) (lf 14910510631)) (node (lf 106129) (lf 14525081352212) (lf 106129) (lf 106129)) (node (lf 33484564181) (lf 8315763772384276) (lf 33484564181) (lf 33484564181))) (node (node (lf 47000211) (lf 20438855696) (lf 47000211) (lf 47000211)) (node (lf 8597930391455892) (lf 7473128763594796) (lf 8597930391455892) (lf 8597930391455892)) (node (lf 31765065) (lf 29980392504) (lf 31765065) (lf 31765065)) (node (lf 51571114048) (lf 6626916047021092) (lf 51571114048) (lf 51571114048))) (node (node (lf 9998687764228108) (lf 27686640656) (lf 9998687764228108) (lf 9998687764228108)) (node (lf 97855) (lf 8951010915032116) (lf 97855) (lf 97855)) (node (lf 54885) (lf 8172551308057612) (lf 54885) (lf 54885)) (node (lf 210231) (lf 8389847395389490) (lf 210231) (lf 210231)))) (node (node (node (lf 51718789) (lf 217471) (lf 51718789) (lf 51718789)) (node (lf 45438603) (lf 41434140) (lf 45438603) (lf 45438603)) (node (lf 20748875) (lf 15346490689544) (lf 20748875) (lf 20748875)) (node (lf 62248619) (lf 16376747580430) (lf 62248619) (lf 62248619))) (node (node (lf 27560057483) (lf 51210292) (lf 27560057483) (lf 27560057483)) (node (lf 10770135703634962) (lf 6767790170073118) (lf 10770135703634962) (lf 10770135703634962)) (node (lf 109267) (lf 31733923948) (lf 109267) (lf 109267)) (node (lf 33353271) (lf 12254120535076) (lf 33353271) (lf 33353271))) (node (node (lf 28635900549) (lf 10877016751120) (lf 28635900549) (lf 28635900549)) (node (lf 16930540709014) (lf 14180391872558) (lf 16930540709014) (lf 16930540709014)) (node (lf 63069) (lf 16797534316612) (lf 63069) (lf 63069)) (node (lf 206093) (lf 8386821859342372) (lf 206093) (lf 206093))) (node (node (lf 7824008820896918) (lf 6414433812757528) (lf 7824008820896918) (lf 7824008820896918)) (node (lf 34276212383) (lf 27428165686) (lf 34276212383) (lf 34276212383)) (node (lf 120483) (lf 11703822603276) (lf 120483) (lf 120483)) (node (lf 213321) (lf 8317006091683900) (lf 213321) (lf 213321)))) (node (node (node (lf 43855495) (lf 26212326424) (lf 43855495) (lf 43855495)) (node (lf 16013837) (lf 23580) (lf 16013837) (lf 16013837)) (node (lf 31863445189) (lf 15347297047564) (lf 31863445189) (lf 31863445189)) (node (lf 62245549) (lf 8175712672446478) (lf 62245549) (lf 62245549))) (node (node (lf 10615529999) (lf 50415168) (lf 10615529999) (lf 10615529999)) (node (lf 8201201189) (lf 8950595645378590) (lf 8201201189) (lf 8201201189)) (node (lf 7755433910044820) (lf 14522670142502) (lf 7755433910044820) (lf 7755433910044820)) (node (lf 31773241) (lf 13491876431914) (lf 31773241) (lf 31773241))) (node (node (lf 41758343) (lf 12526286298128) (lf 41758343) (lf 41758343)) (node (lf 10985779033827352) (lf 14596199980078) (lf 10985779033827352) (lf 10985779033827352)) (node (lf 128723) (lf 5991119685426184) (lf 128723) (lf 128723)) (node (lf 217373) (lf 8597928361883686) (lf 217373) (lf 217373))) (node (node (lf 15418974878872) (lf 13214557428760) (lf 15418974878872) (lf 15418974878872)) (node (lf 25954187937) (lf 7262025213843520) (lf 25954187937) (lf 25954187937)) (node (lf 62247653) (lf 8314800625960972) (lf 62247653) (lf 62247653)) (lf 218453)))) (node (node (node (node (lf 75399) (lf 202089) (lf 75399) (lf 75399)) (node (lf 47532677) (lf 7261195211407384) (lf 47532677) (lf 47532677)) (node (lf 30791801541) (lf 33338486856) (lf 30791801541) (lf 30791801541)) (node (lf 62770855) (lf 12938067865612) (lf 62770855) (lf 62770855))) (node (node (lf 71179) (lf 28496930844) (lf 71179) (lf 71179)) (node (lf 12342823) (lf 52465692) (lf 12342823) (lf 12342823)) (node (lf 54365839) (lf 15348371317774) (lf 54365839) (lf 54365839)) (node (lf 30729779) (lf 8596276678510612) (lf 30729779) (lf 30729779))) (node (node (lf 21647138441) (lf 58803808) (lf 21647138441) (lf 21647138441)) (node (lf 32932981427) (lf 7049404466883628) (lf 32932981427) (lf 32932981427)) (node (lf 126663) (lf 16383600024618) (lf 126663) (lf 126663)) (node (lf 6885977045520137278) (lf 16798732839016) (lf 6885977045520137278) (lf 6885977045520137278))) (node (node (lf 14864921995400) (lf 7894512839983120) (lf 14864921995400) (lf 14864921995400)) (node (lf 96829) (lf 7472305203609652) (lf 96829) (lf 96829)) (node (lf 65119) (lf 12937530994696) (lf 65119) (lf 65119)) (node (lf 208171) (lf 8598066337709098) (lf 208171) (lf 208171)))) (node (node (node (lf 18094597) (lf 200053) (lf 18094597) (lf 18094597)) (node (lf 61165221) (lf 33325903896) (lf 61165221) (lf 61165221)) (node (lf 14112033289) (lf 34146942036) (lf 14112033289) (lf 14112033289)) (node (lf 65393353) (lf 8601223407130636) (lf 65393353) (lf 65393353))) (node (node (lf 72205) (lf 51206188) (lf 72205) (lf 72205)) (node (lf 14910508559) (lf 7259821627168798) (lf 14910508559) (lf 14910508559)) (node (lf 115405) (lf 16797521733652) (lf 115405) (lf 115405)) (node (lf 33484556981) (lf 13488899518484) (lf 33484556981) (lf 33484556981))) (node (node (lf 7121154581) (lf 19339425808) (lf 7121154581) (lf 7121154581)) (node (lf 7664854567) (lf 7473266202549292) (lf 7664854567) (lf 7664854567)) (node (lf 56994505) (lf 32807643192) (lf 56994505) (lf 56994505)) (node (lf 205711) (lf 8315765919867940) (lf 205711) (lf 205711))) (node (node (lf 9998691925764108) (lf 8952243033784336) (lf 9998691925764108) (lf 9998691925764108)) (node (lf 8740691487) (lf 30112006196) (lf 8740691487) (lf 8740691487)) (node (lf 58987) (lf 5780426305054732) (lf 58987) (lf 58987)) (node (lf 205113) (lf 13081949796408) (lf 205113) (lf 205113)))) (node (node (node (lf 3936775) (lf 13421542128656) (lf 3936775) (lf 3936775)) (node (lf 88621) (lf 14041878648860) (lf 88621) (lf 88621)) (node (lf 61710027) (lf 14525078206472) (lf 61710027) (lf 61710027)) (node (lf 65918635) (lf 6626088460504078) (lf 65918635) (lf 65918635))) (node (node (lf 27560057477) (lf 14592999467062) (lf 27560057477) (lf 27560057477)) (node (lf 48065203) (lf 7260508821941278) (lf 48065203) (lf 48065203)) (node (lf 109141) (lf 15347303339044) (lf 109141) (lf 109141)) (node (lf 65400503) (lf 15964972306468) (lf 65400503) (lf 65400503))) (node (node (lf 7471476828873860) (lf 8736601314180112) (lf 7471476828873860) (lf 7471476828873860)) (node (lf 8739122741) (lf 13218583964718) (lf 8739122741) (lf 8739122741)) (node (lf 63051) (lf 16798749354088) (lf 63051) (lf 63051)) (node (lf 198933) (lf 8600951750447140) (lf 198933) (lf 198933))) (node (node (lf 21650813585) (lf 8947708622027800) (lf 21650813585) (lf 21650813585)) (node (lf 34275683999) (lf 28501911606) (lf 34275683999) (lf 34275683999)) (node (lf 8530729332999330) (lf 13078212148236) (lf 8530729332999330) (lf 8530729332999330)) (node (lf 211277) (lf 8390123615475772) (lf 211277) (lf 211277)))) (node (node (node (lf 9804456457) (lf 13770107686936) (lf 9804456457) (lf 9804456457)) (node (lf 14641547789) (lf 14180391872540) (lf 14641547789) (lf 14641547789)) (node (lf 62241485) (lf 14525079255052) (lf 62241485) (lf 62241485)) (node (lf 122479) (lf 8598062579612686) (lf 122479) (lf 122479))) (node (node (lf 27824824975) (lf 14045667956808) (lf 27824824975) (lf 27824824975)) (node (lf 15717393957) (lf 27690310686) (lf 15717393957) (lf 15717393957)) (node (lf 45639) (lf 15349719791654) (lf 45639) (lf 45639)) (node (lf 17144231350488) (lf 16790411339818) (lf 17144231350488) (lf 17144231350488))) (node (node (lf 7656975881) (lf 17061789064208) (lf 7656975881) (lf 7656975881)) (node (lf 49637035) (lf 55617582) (lf 49637035) (lf 49637035)) (node (lf 128667) (lf 11015016163336) (lf 128667) (lf 128667)) (node (lf 215327) (lf 6908391831135274) (lf 215327) (lf 215327))) (node (node (lf 18979) (lf 6767789364766744) (lf 18979) (lf 18979)) (node (lf 25953925280) (lf 7895481355115584) (lf 25953925280) (lf 25953925280)) (node (lf 64346853) (lf 8385306809617420) (lf 64346853) (lf 64346853)) (lf 217431))))) (node (node (node (node (node (lf 9733) (lf 207763) (lf 9733) (lf 9733)) (node (lf 85667) (lf 7893689279997976) (lf 85667) (lf 85667)) (node (lf 102083) (lf 28504533056) (lf 102083) (lf 102083)) (node (lf 60132005) (lf 6907838048785420) (lf 60132005) (lf 60132005))) (node (node (lf 9293625259201028) (lf 42807320) (lf 9293625259201028) (lf 9293625259201028)) (node (lf 31859235499) (lf 15417615608860) (lf 31859235499) (lf 31859235499)) (node (lf 31863442061) (lf 15972885909516) (lf 31863442061) (lf 31863442061)) (node (lf 66969323) (lf 13078214245396) (lf 66969323) (lf 66969323))) (node (node (lf 14177456430726) (lf 14595960645708) (lf 14177456430726) (lf 14177456430726)) (node (lf 7664323093) (lf 33327476766) (lf 7664323093) (lf 7664323093)) (node (lf 6165082517612825622) (lf 28364533802) (lf 6165082517612825622) (lf 6165082517612825622)) (node (lf 33484296408) (lf 26348652600) (lf 33484296408) (lf 33484296408))) (node (node (lf 9857679021583368) (lf 8738113142679568) (lf 9857679021583368) (lf 9857679021583368)) (node (lf 50161323) (lf 65073198) (lf 50161323) (lf 50161323)) (node (lf 25475613) (lf 12940772145160) (lf 25475613) (lf 25475613)) (node (lf 202021) (lf 15965762908202) (lf 202021) (lf 202021)))) (node (node (node (lf 99979) (lf 200045) (lf 99979) (lf 99979)) (node (lf 85543) (lf 7895063669542936) (lf 85543) (lf 85543)) (node (lf 8036082504795268) (lf 30118297676) (lf 8036082504795268) (lf 8036082504795268)) (node (lf 24755145329764) (lf 16786373242892) (lf 24755145329764) (lf 24755145329764))) (node (node (lf 11279883) (lf 34332) (lf 11279883) (lf 11279883)) (node (lf 12340751) (lf 54041628) (lf 12340751) (lf 12340751)) (node (lf 59088589) (lf 15972886433806) (lf 59088589) (lf 59088589)) (node (lf 8813030826419378) (lf 6907839122527252) (lf 8813030826419378) (lf 8813030826419378))) (node (node (lf 42279565) (lf 17488075881592) (lf 42279565) (lf 42279565)) (node (lf 32932981413) (lf 8949360573836332) (lf 32932981413) (lf 32932981413)) (node (lf 25473621) (lf 15349722937394) (lf 25473621) (lf 25473621)) (node (lf 17557083503806) (lf 11704337454116) (lf 17557083503806) (lf 17557083503806))) (node (node (lf 41760403) (lf 26881331216) (lf 41760403) (lf 41760403)) (node (lf 11122667827517468) (lf 7472854959427636) (lf 11122667827517468) (lf 11122667827517468)) (node (lf 114335) (lf 8597924335351816) (lf 114335) (lf 114335)) (node (lf 207153) (lf 16241715605554) (lf 207153) (lf 207153)))) (node (node (node (lf 39129733) (lf 214393) (lf 39129733) (lf 39129733)) (node (lf 31182112904) (lf 13215362726940) (lf 31182112904) (lf 31182112904)) (node (lf 27030030985) (lf 28364553770) (lf 27030030985) (lf 27030030985)) (node (lf 29153899) (lf 11291506264078) (lf 29153899) (lf 29153899))) (node (node (lf 10346576397) (lf 27431573550) (lf 10346576397) (lf 10346576397)) (node (lf 20899322943504) (lf 13215362735134) (lf 20899322943504) (lf 20899322943504)) (node (lf 103057) (lf 29977296946) (lf 103057) (lf 103057)) (node (lf 17075377121460) (lf 8316450967156756) (lf 17075377121460) (lf 17075377121460))) (node (node (lf 4974933053048890372) (lf 14038120544272) (lf 4974933053048890372) (lf 4974933053048890372)) (node (lf 5588619561984085014) (lf 28499290156) (lf 5588619561984085014) (lf 5588619561984085014)) (node (lf 59093657) (lf 16246165788732) (lf 59093657) (lf 59093657)) (node (lf 198921) (lf 16239836557348) (lf 198921) (lf 198921))) (node (node (lf 10069198377856014) (lf 20413167640) (lf 10069198377856014) (lf 10069198377856014)) (node (lf 17062194719) (lf 7261199237939254) (lf 17062194719) (lf 17062194719)) (node (lf 117443) (lf 6695219986180108) (lf 117443) (lf 117443)) (node (lf 198981) (lf 15969252575288) (lf 198981) (lf 198981)))) (node (node (node (lf 37556871) (lf 14044983498768) (lf 37556871) (lf 37556871)) (node (lf 6051088909) (lf 17477865592860) (lf 6051088909) (lf 6051088909)) (node (lf 10354461197) (lf 15343538936844) (lf 10354461197) (lf 10354461197)) (node (lf 12814616116631596) (lf 6626913094231054) (lf 12814616116631596) (lf 12814616116631596))) (node (node (lf 14041895736452) (lf 51211318) (lf 14041895736452) (lf 14041895736452)) (node (lf 63794867) (lf 7190827272011806) (lf 63794867) (lf 63794867)) (node (lf 6128983214411523092) (lf 15349719267364) (lf 6128983214411523092) (lf 6128983214411523092)) (node (lf 64868023) (lf 12941583743014) (lf 64868023) (lf 64868023))) (node (node (lf 14430743) (lf 7048713514014736) (lf 14430743) (lf 14430743)) (node (lf 16255315481) (lf 17068231524398) (lf 16255315481) (lf 16255315481)) (node (lf 113363) (lf 6272457225279496) (lf 113363) (lf 113363)) (node (lf 213273) (lf 6626916315456550) (lf 213273) (lf 213273))) (node (node (lf 30249665183) (lf 7470927055968280) (lf 30249665183) (lf 30249665183)) (node (lf 17071673) (lf 34139077686) (lf 17071673) (lf 17071673)) (node (lf 27576869) (lf 16789063919628) (lf 27576869) (lf 27576869)) (lf 215375)))) (node (node (node (node (lf 4650039322884967428) (lf 217441) (lf 4650039322884967428) (lf 4650039322884967428)) (node (lf 10277415978025988) (lf 6767926803721240) (lf 10277415978025988) (lf 10277415978025988)) (node (lf 13576213061) (lf 34141699136) (lf 13576213061) (lf 13576213061)) (node (lf 29150759) (lf 8596687921632268) (lf 29150759) (lf 29150759))) (node (node (lf 20573393541) (lf 51141660) (lf 20573393541) (lf 20573393541)) (node (lf 31855037069) (lf 14182002491420) (lf 31855037069) (lf 31855037069)) (node (lf 11759152057324614) (lf 16795909023756) (lf 11759152057324614) (lf 11759152057324614)) (node (lf 66969295) (lf 16789066016788) (lf 66969295) (lf 66969295))) (node (node (lf 4464141) (lf 17482178690124) (lf 4464141) (lf 4464141)) (node (lf 15719492133) (lf 17065547160620) (lf 15719492133) (lf 15719492133)) (node (lf 126681) (lf 14525355555882) (lf 126681) (lf 126681)) (node (lf 130811) (lf 13081975487548) (lf 130811) (lf 130811))) (node (node (lf 21649238665) (lf 7190138198191120) (lf 21649238665) (lf 21649238665)) (node (lf 65896107) (lf 7260511774731316) (lf 65896107) (lf 65896107)) (node (lf 59095765) (lf 6274518809596936) (lf 59095765) (lf 59095765)) (node (lf 197927) (lf 6909079025907754) (lf 197927) (lf 197927)))) (node (node (node (lf 68101) (lf 197999) (lf 68101) (lf 68101)) (node (lf 10351220965000198) (lf 27688737816) (lf 10351220965000198) (lf 10351220965000198)) (node (lf 20746823) (lf 30118821966) (lf 20746823) (lf 20746823)) (node (lf 24755145328712) (lf 8386818638116876) (lf 24755145328712) (lf 24755145328712))) (node (node (lf 53287563) (lf 13216058474526) (lf 53287563) (lf 53287563)) (node (lf 29122063) (lf 58769436) (lf 29122063) (lf 29122063)) (node (lf 54366865) (lf 29972572180) (lf 54366865) (lf 54366865)) (node (lf 6705586425683814452) (lf 12251945788436) (lf 6705586425683814452) (lf 6705586425683814452))) (node (node (lf 13383187) (lf 6062176698642448) (lf 13383187) (lf 13383187)) (node (lf 16792832795812) (lf 8739491290320940) (lf 16792832795812) (lf 16792832795812)) (node (lf 25473609) (lf 16797529598002) (lf 25473609) (lf 25473609)) (node (lf 33354305) (lf 8315216164049956) (lf 33354305) (lf 33354305))) (node (node (lf 79499) (lf 27418204176) (lf 79499) (lf 79499)) (node (lf 49638061) (lf 8950873476077620) (lf 49638061) (lf 49638061)) (node (lf 59093665) (lf 9776970865676) (lf 59093665) (lf 59093665)) (node (lf 214325) (lf 8176267260102706) (lf 214325) (lf 214325)))) (node (node (node (lf 43326085) (lf 213919) (lf 43326085) (lf 43326085)) (node (lf 10492233332577826) (lf 14589757504540) (lf 10492233332577826) (lf 10492233332577826)) (node (lf 29178038921) (lf 15343537888264) (lf 29178038921) (lf 29178038921)) (node (lf 62773995) (lf 12940773718030) (lf 62773995) (lf 62773995))) (node (node (lf 4830535840239196676) (lf 99886) (lf 4830535840239196676) (lf 4830535840239196676)) (node (lf 40818990096) (lf 41442334) (lf 40818990096) (lf 40818990096)) (node (lf 43603) (lf 29979918396) (lf 43603) (lf 43603)) (node (lf 126583) (lf 8319474624155668) (lf 126583) (lf 126583))) (node (node (lf 24333593221) (lf 37763088) (lf 24333593221) (lf 24333593221)) (node (lf 33201942183) (lf 34136456236) (lf 33201942183) (lf 33201942183)) (node (lf 8741146621743256) (lf 16795921606716) (lf 8741146621743256) (lf 8741146621743256)) (node (lf 208137) (lf 6909078220601380) (lf 208137) (lf 208137))) (node (node (lf 25677872783) (lf 39860248) (lf 25677872783) (lf 25677872783)) (node (lf 66945727) (lf 25817546806) (lf 66945727) (lf 66945727)) (node (lf 118467) (lf 8384069859026956) (lf 118467) (lf 118467)) (node (lf 206149) (lf 8316593774820412) (lf 206149) (lf 206149)))) (node (node (node (lf 39657095) (lf 17480957361168) (lf 39657095) (lf 39657095)) (node (lf 16013861) (lf 27400363036) (lf 16013861) (lf 16013861)) (node (lf 11688645605230604) (lf 15346491738124) (lf 11688645605230604) (lf 11688645605230604)) (node (lf 62248621) (lf 13075775778830) (lf 62248621) (lf 62248621))) (node (node (lf 10607664647) (lf 14594341644352) (lf 10607664647) (lf 10607664647)) (node (lf 7664330277) (lf 8738939655454750) (lf 7664330277) (lf 7664330277)) (node (lf 32941386389) (lf 16385209064484) (lf 32941386389) (lf 32941386389)) (node (lf 31779417) (lf 22858985514) (lf 31779417) (lf 31779417))) (node (node (lf 40185479) (lf 8737563386861584) (lf 40185479) (lf 40185479)) (node (lf 16257413657) (lf 52465710) (lf 16257413657) (lf 16257413657)) (node (lf 128735) (lf 6905775927597064) (lf 128735) (lf 128735)) (node (lf 211229) (lf 8175715893671974) (lf 211229) (lf 211229))) (node (node (lf 30249665169) (lf 8948670694709272) (lf 30249665169) (lf 30249665169)) (node (lf 17070649) (lf 7895069038252096) (lf 17070649) (lf 17070649)) (node (lf 30722629) (lf 6625950753114124) (lf 30722629) (lf 30722629)) (lf 212309)))) (node (node (node (node (lf 83589) (lf 207203) (lf 83589) (lf 83589)) (node (lf 47536805) (lf 24467500056) (lf 47536805) (lf 47536805)) (node (lf 5840189336935760900) (lf 7895894745720904) (lf 5840189336935760900) (lf 5840189336935760900)) (node (lf 61197991) (lf 8175025209238540) (lf 61197991) (lf 61197991))) (node (node (lf 52765321) (lf 26222821404) (lf 52765321) (lf 52765321)) (node (lf 16241060825228) (lf 14045636759580) (lf 16241060825228) (lf 16241060825228)) (node (lf 6020685853350202382) (lf 15346760698894) (lf 6020685853350202382) (lf 6020685853350202382)) (node (lf 122601) (lf 6625951826855956) (lf 122601) (lf 122601))) (node (node (lf 19499129481) (lf 55674452) (lf 19499129481) (lf 19499129481)) (node (lf 5552520258781464596) (lf 7260373262034988) (lf 5552520258781464596) (lf 5552520258781464596)) (node (lf 108183) (lf 15972893773866) (lf 108183) (lf 108183)) (node (lf 33355375) (lf 16380510395452) (lf 33355375) (lf 33355375))) (node (node (lf 14864921996436) (lf 7050087903559696) (lf 14864921996436) (lf 14864921996436)) (node (lf 17205419922586) (lf 7050092735397940) (lf 17205419922586) (lf 17205419922586)) (node (lf 114271) (lf 6626912288924680) (lf 114271) (lf 114271)) (node (lf 197931) (lf 8597928898754602) (lf 197931) (lf 197931)))) (node (node (node (lf 18092549) (lf 209263) (lf 18092549) (lf 18092549)) (node (lf 60640903) (lf 8951419473799192) (lf 60640903) (lf 60640903)) (node (lf 102985) (lf 30120394836) (lf 102985) (lf 102985)) (node (lf 65393381) (lf 8316999649232908) (lf 65393381) (lf 65393381))) (node (node (lf 44906123) (lf 42810398) (lf 44906123) (lf 44906123)) (node (lf 14914706987) (lf 11840968480798) (lf 14914706987) (lf 14914706987)) (node (lf 59087561) (lf 15350788818964) (lf 59087561) (lf 59087561)) (node (lf 33484564149) (lf 8597238751192084) (lf 33484564149) (lf 33484564149))) (node (node (lf 7400970914441363) (lf 8947295231422480) (lf 7400970914441363) (lf 7400970914441363)) (node (lf 16792832788628) (lf 8739766168229932) (lf 16792832788628) (lf 16792832788628)) (node (lf 23368217) (lf 31193878584) (lf 23368217) (lf 23368217)) (node (lf 197891) (lf 6697284791723044) (lf 197891) (lf 197891))) (node (node (lf 9998691925767188) (lf 8951006083193872) (lf 9998691925767188) (lf 9998691925767188)) (node (lf 8740695599) (lf 8740316997789748) (lf 8740695599) (lf 8740695599)) (node (lf 58981) (lf 8313288797461516) (lf 58981) (lf 58981)) (node (lf 214327) (lf 8600953629495346) (lf 214327) (lf 214327)))) (node (node (node (lf 51726981) (lf 205185) (lf 51726981) (lf 51726981)) (node (lf 61692587) (lf 12392604915740) (lf 61692587) (lf 61692587)) (node (lf 54368971) (lf 15346759126024) (lf 54368971) (lf 54368971)) (node (lf 65920747) (lf 6274107298039822) (lf 65920747) (lf 65920747))) (node (node (lf 23257750149) (lf 17480966798388) (lf 23257750149) (lf 23257750149)) (node (lf 10774259140945442) (lf 7260371382986782) (lf 10774259140945442) (lf 10774259140945442)) (node (lf 108227) (lf 32002359406) (lf 108227) (lf 108227)) (node (lf 65400563) (lf 22053679140) (lf 65400563) (lf 65400563))) (node (node (lf 12389946041476) (lf 6414432739015696) (lf 12389946041476) (lf 12389946041476)) (node (lf 16929599868054) (lf 17066620905518) (lf 16929599868054) (lf 16929599868054)) (node (lf 47643) (lf 16248993536104) (lf 47643) (lf 47643)) (node (lf 211217) (lf 8597928093448228) (lf 211217) (lf 211217))) (node (node (lf 7824008820896910) (lf 6766277536267288) (lf 7824008820896910) (lf 7824008820896910)) (node (lf 50163359) (lf 8739904949361718) (lf 50163359) (lf 50163359)) (node (lf 124611) (lf 12253578421260) (lf 124611) (lf 124611)) (node (lf 214345) (lf 8387374836385852) (lf 214345) (lf 214345)))) (node (node (node (lf 52252295) (lf 12528862129176) (lf 52252295) (lf 52252295)) (node (lf 28604973) (lf 34124356636) (lf 28604973) (lf 28604973)) (node (lf 31863445133) (lf 18812268556) (lf 31863445133) (lf 31863445133)) (node (lf 62233261) (lf 8316450161850382) (lf 62233261) (lf 62233261))) (node (node (lf 10615537167) (lf 51216448) (lf 10615537167) (lf 10615537167)) (node (lf 8201201173) (lf 27421874206) (lf 8201201173) (lf 8201201173)) (node (lf 8600134121530516) (lf 15347303863334) (lf 8600134121530516) (lf 8600134121530516)) (node (lf 31765049) (lf 15965777612842) (lf 31765049) (lf 31765049))) (node (node (lf 48053911) (lf 13213483686928) (lf 48053911) (lf 48053911)) (node (lf 50166451) (lf 17070110579758) (lf 50166451) (lf 50166451)) (node (lf 108187) (lf 9776433994760) (lf 108187) (lf 108187)) (node (lf 220445) (lf 8601364335746086) (lf 220445) (lf 220445))) (node (node (lf 15418974878864) (lf 14588952206360) (lf 15418974878864) (lf 15418974878864)) (node (lf 25953925280) (lf 8739768852584512) (lf 25953925280) (lf 25953925280)) (node (lf 64344805) (lf 8385169370662924) (lf 64344805) (lf 64344805)) (lf 221525)))) (node (node (node (node (lf 83591) (lf 204137) (lf 83591) (lf 83591)) (node (lf 60123813) (lf 7472301445513240) (lf 60123813) (lf 60123813)) (node (lf 28642216581) (lf 34143796296) (lf 28642216581) (lf 28642216581)) (node (lf 64868007) (lf 13487825776652) (lf 64868007) (lf 64868007))) (node (node (lf 3938827) (lf 28505319452) (lf 3938827) (lf 3938827)) (node (lf 16539179) (lf 14183613110300) (lf 16539179) (lf 16539179)) (node (lf 62758543) (lf 29967806478) (lf 62758543) (lf 62758543)) (node (lf 32302643) (lf 6626089265810452) (lf 32302643) (lf 32302643))) (node (node (lf 38084233) (lf 58769475) (lf 38084233) (lf 38084233)) (node (lf 24340417173) (lf 7190141956287532) (lf 24340417173) (lf 24340417173)) (node (lf 102039) (lf 16385210637354) (lf 102039) (lf 102039)) (node (lf 34291441343) (lf 6274247689784356) (lf 34291441343) (lf 34291441343))) (node (node (lf 79387) (lf 8738937776406544) (lf 79387) (lf 79387)) (node (lf 8740170285) (lf 7894517671821364) (lf 8740170285) (lf 8740170285)) (node (lf 48671) (lf 6909074462504968) (lf 48671) (lf 48671)) (node (lf 198961) (lf 8319477576945706) (lf 198961) (lf 198961)))) (node (node (node (lf 9710085) (lf 205173) (lf 9710085) (lf 9710085)) (node (lf 61165193) (lf 34131213336) (lf 61165193) (lf 61165193)) (node (lf 11547632701049924) (lf 33344778336) (lf 11547632701049924) (lf 11547632701049924)) (node (lf 127721) (lf 11015017736206) (lf 127721) (lf 127721))) (node (node (lf 3896777221) (lf 26219669550) (lf 3896777221) (lf 3896777221)) (node (lf 17063469) (lf 8737565265909790) (lf 17063469) (lf 17063469)) (node (lf 59087505) (lf 29973626916) (lf 59087505) (lf 59087505)) (node (lf 33484548789) (lf 15962810118164) (lf 33484548789) (lf 33484548789))) (node (node (lf 11416121877) (lf 12388846811152) (lf 11416121877) (lf 11416121877)) (node (lf 15986880051) (lf 8739903607184428) (lf 15986880051) (lf 15986880051)) (node (lf 65385173) (lf 15349993995324) (lf 65385173) (lf 65385173)) (node (lf 206083) (lf 8386134664569892) (lf 206083) (lf 206083))) (node (node (lf 81439) (lf 33323806736) (lf 81439) (lf 81439)) (node (lf 17062723119) (lf 33333243956) (lf 17062723119) (lf 17062723119)) (node (lf 6381115388755739682) (lf 5991532539160588) (lf 6381115388755739682) (lf 6381115388755739682)) (node (lf 208185) (lf 13494268229688) (lf 208185) (lf 208185)))) (node (node (node (lf 10228231) (lf 26210229264) (lf 10228231) (lf 10228231)) (node (lf 11818533) (lf 14179318126620) (lf 11818533) (lf 11818533)) (node (lf 54367883) (lf 15349711927304) (lf 54367883) (lf 54367883)) (node (lf 61707947) (lf 11701384664078) (lf 61707947) (lf 61707947))) (node (node (lf 11839114384516) (lf 14594749278262) (lf 11839114384516) (lf 11839114384516)) (node (lf 32662973107) (lf 7471615056047134) (lf 32662973107) (lf 32662973107)) (node (lf 15727897157) (lf 14523743364132) (lf 15727897157) (lf 15727897157)) (node (lf 66973427) (lf 16239850215460) (lf 66973427) (lf 66973427))) (node (node (lf 14592727393412) (lf 21244165136) (lf 14592727393412) (lf 14592727393412)) (node (lf 7664855577) (lf 15417615608878) (lf 7664855577) (lf 7664855577)) (node (lf 38427) (lf 16799286225004) (lf 38427) (lf 38427)) (node (lf 205077) (lf 8601226628356132) (lf 205077) (lf 205077))) (node (node (lf 25946308249) (lf 6345027140737048) (lf 25946308249) (lf 25946308249)) (node (lf 17480567057566) (lf 8951423500331062) (lf 17480567057566) (lf 17480567057566)) (node (lf 117349) (lf 13490529011724) (lf 117349) (lf 117349)) (node (lf 212301) (lf 8601229849581628) (lf 212301) (lf 212301)))) (node (node (node (lf 9290325648739332) (lf 14044985595928) (lf 9290325648739332) (lf 9290325648739332)) (node (lf 25412589221) (lf 17066620905500) (lf 25412589221) (lf 25412589221)) (node (lf 58038925) (lf 12938077042700) (lf 58038925) (lf 58038925)) (node (lf 17074804303) (lf 11291507836948) (lf 17074804303) (lf 17074804303))) (node (node (lf 10877042234502) (lf 14595423774792) (lf 10877042234502) (lf 10877042234502)) (node (lf 15717393941) (lf 8951007962242078) (lf 15717393941) (lf 15717393941)) (node (lf 45591) (lf 15349988228134) (lf 45591) (lf 45591)) (node (lf 33484826856) (lf 23932727346) (lf 33484826856) (lf 33484826856))) (node (node (lf 7656974857) (lf 37772304) (lf 7656974857) (lf 7656974857)) (node (lf 49637019) (lf 17483234322478) (lf 49637019) (lf 49637019)) (node (lf 8811378329097370) (lf 5991532002289672) (lf 8811378329097370) (lf 8811378329097370)) (node (lf 217375) (lf 8175029235770410) (lf 217375) (lf 217375))) (node (node (lf 20003) (lf 7049264343574552) (lf 20003) (lf 20003)) (node (lf 50691232) (lf 8739906291539008) (lf 50691232) (lf 50691232)) (node (lf 62245573) (lf 6274519346467852) (lf 62245573) (lf 62245573)) (lf 221527))))) (node (node (node (node (node (lf 5639) (lf 211297) (lf 5639) (lf 5639)) (node (lf 87715) (lf 8738114216421400) (lf 87715) (lf 87715)) (node (lf 104131) (lf 8741143242129472) (lf 104131) (lf 104131)) (node (lf 118375) (lf 8174475453420556) (lf 118375) (lf 118375))) (node (node (lf 20573393543) (lf 51195928) (lf 20573393543) (lf 20573393543)) (node (lf 31855040141) (lf 47737884) (lf 31855040141) (lf 31855040141)) (node (lf 31867640461) (lf 16246153205772) (lf 31867640461) (lf 31867640461)) (node (lf 62772943) (lf 13490531108884) (lf 62772943) (lf 62772943))) (node (node (lf 14177456166022) (lf 53577292) (lf 14177456166022) (lf 14177456166022)) (node (lf 15718443557) (lf 34132786206) (lf 15718443557) (lf 15718443557)) (node (lf 111315) (lf 29975146538) (lf 111315) (lf 111315)) (node (lf 33355371) (lf 31180509240) (lf 33355371) (lf 33355371))) (node (node (lf 9857679021582344) (lf 24196966416) (lf 9857679021582344) (lf 9857679021582344)) (node (lf 50161307) (lf 66649134) (lf 50161307) (lf 50161307)) (node (lf 24422989) (lf 6274106492733448) (lf 24422989) (lf 24422989)) (node (lf 204069) (lf 16240641863722) (lf 204069) (lf 204069)))) (node (node (node (lf 83603) (lf 203117) (lf 83603) (lf 83603)) (node (lf 13838868007) (lf 26883428376) (lf 13838868007) (lf 13838868007)) (node (lf 8036632260609156) (lf 33339535436) (lf 8036632260609156) (lf 8036632260609156)) (node (lf 24753131276360) (lf 6909074999375884) (lf 24753131276360) (lf 24753131276360))) (node (node (lf 37558923) (lf 99868) (lf 37558923) (lf 37558923)) (node (lf 29122087) (lf 17070915889180) (lf 29122087) (lf 29122087)) (node (lf 106189) (lf 16247764342798) (lf 106189) (lf 106189)) (node (lf 125557) (lf 8174476527162388) (lf 125557) (lf 125557))) (node (node (lf 42279561) (lf 66668158) (lf 42279561) (lf 42279561)) (node (lf 32932981397) (lf 25814925356) (lf 32932981397) (lf 32932981397)) (node (lf 23374409) (lf 15350796683314) (lf 23374409) (lf 23374409)) (node (lf 17556546632894) (lf 6626366291203108) (lf 17556546632894) (lf 17556546632894))) (node (node (lf 41760395) (lf 8950593766330384) (lf 41760395) (lf 41760395)) (node (lf 21723960600620) (lf 26890768436) (lf 21723960600620) (lf 21723960600620)) (node (lf 115297) (lf 8386955540200456) (lf 115297) (lf 115297)) (node (lf 208177) (lf 16791473516594) (lf 208177) (lf 208177)))) (node (node (node (lf 43324037) (lf 215971) (lf 43324037) (lf 43324037)) (node (lf 60902536) (lf 13765120637980) (lf 60902536) (lf 60902536)) (node (lf 52792969) (lf 29979878972) (lf 52792969) (lf 52792969)) (node (lf 28628523) (lf 11428945218574) (lf 28628523) (lf 28628523))) (node (node (lf 4829408839209325572) (lf 28496930862) (lf 4829408839209325572) (lf 4829408839209325572)) (node (lf 40818990124) (lf 14589757512734) (lf 40818990124) (lf 40818990124)) (node (lf 115345) (lf 55394360) (lf 115345) (lf 115345)) (node (lf 8742593090398388) (lf 8386819711858708) (lf 8742593090398388) (lf 8742593090398388))) (node (node (lf 24333593235) (lf 14175560022032) (lf 24333593235) (lf 24333593235)) (node (lf 25683650215) (lf 8951422158153772) (lf 25683650215) (lf 25683650215)) (node (lf 65385161) (lf 16247776401468) (lf 65385161) (lf 65385161)) (node (lf 200969) (lf 16377276035108) (lf 200969) (lf 200969))) (node (node (lf 5155429569463331854) (lf 13214557419544) (lf 5155429569463331854) (lf 5155429569463331854)) (node (lf 17062190623) (lf 7472305472045110) (lf 17062190623) (lf 17062190623)) (node (lf 117411) (lf 6906326220285964) (lf 117411) (lf 117411)) (node (lf 200005) (lf 16386402865208) (lf 200005) (lf 200005)))) (node (node (node (lf 39654023) (lf 15419373043728) (lf 39654023) (lf 39654023)) (node (lf 14641550885) (lf 24441805852) (lf 14641550885) (lf 14641550885)) (node (lf 14649952781) (lf 15344344246284) (lf 14649952781) (lf 14649952781)) (node (lf 25028547090476) (lf 8315762967077902) (lf 25028547090476) (lf 25028547090476))) (node (node (lf 14041896524420) (lf 17480967322678) (lf 14041896524420) (lf 14041896524420)) (node (lf 8527149196461202) (lf 7261196016713758) (lf 8527149196461202) (lf 8527149196461202)) (node (lf 32941388501) (lf 15972892200996) (lf 32941388501) (lf 32941388501)) (node (lf 8953906156129462) (lf 13079022697510) (lf 8953906156129462) (lf 8953906156129462))) (node (node (lf 14433815) (lf 7189451003418640) (lf 14433815) (lf 14433815)) (node (lf 8739121689) (lf 50364462) (lf 8739121689) (lf 8739121689)) (node (lf 113355) (lf 9638995040264) (lf 113355) (lf 113355)) (node (lf 214297) (lf 12941557526566) (lf 214297) (lf 214297))) (node (node (lf 25946305169) (lf 7893139524179992) (lf 25946305169) (lf 25946305169)) (node (lf 17071673) (lf 7191381591232576) (lf 17071673) (lf 17071673)) (node (lf 30726757) (lf 5992632050796556) (lf 30726757) (lf 30726757)) (lf 216399)))) (node (node (node (node (lf 69253) (lf 220075) (lf 69253) (lf 69253)) (node (lf 10280715588487714) (lf 7260508016634904) (lf 10280715588487714) (lf 10280715588487714)) (node (lf 10353936901) (lf 27432884296) (lf 10353936901) (lf 10353936901)) (node (lf 27037223) (lf 12250872046604) (lf 27037223) (lf 27037223))) (node (node (lf 38081157) (lf 24176781340) (lf 38081157) (lf 38081157)) (node (lf 31859235469) (lf 14594320924700) (lf 31859235469) (lf 31859235469)) (node (lf 11758050531118094) (lf 16797519636492) (lf 11758050531118094) (lf 11758050531118094)) (node (lf 17486886587598) (lf 5992633124538388) (lf 17486886587598) (lf 17486886587598))) (node (node (lf 4464137) (lf 14596220692558) (lf 4464137) (lf 4464137)) (node (lf 15719492117) (lf 45112364) (lf 15719492117) (lf 15719492117)) (node (lf 111255) (lf 14526160865322) (lf 111255) (lf 111255)) (node (lf 128755) (lf 13494292351036) (lf 128755) (lf 128755))) (node (node (lf 29167530633) (lf 8738250581634064) (lf 29167530633) (lf 29167530633)) (node (lf 13081980261530) (lf 7893830477048884) (lf 13081980261530) (lf 13081980261530)) (node (lf 59095757) (lf 6626362533106696) (lf 59095757) (lf 59095757)) (node (lf 200999) (lf 8175716430542890) (lf 200999) (lf 200999)))) (node (node (node (lf 3412485) (lf 201071) (lf 3412485) (lf 3412485)) (node (lf 10351222038742022) (lf 8951007156935704) (lf 10351222038742022) (lf 10351222038742022)) (node (lf 60658375) (lf 33340059726) (lf 60658375) (lf 60658375)) (node (lf 65393383) (lf 8597924872222732) (lf 65393383) (lf 65393383))) (node (node (lf 40705675) (lf 13770109259806) (lf 40705675) (lf 40705675)) (node (lf 8468059687) (lf 17484844941340) (lf 8468059687) (lf 8468059687)) (node (lf 115407) (lf 14522665423892) (lf 115407) (lf 115407)) (node (lf 13096641922902068) (lf 6626913899537428) (lf 13096641922902068) (lf 13096641922902068))) (node (node (lf 39660179) (lf 6765864145661968) (lf 39660179) (lf 39660179)) (node (lf 16792832795796) (lf 26888671276) (lf 16792832795796) (lf 16792832795796)) (node (lf 31769177) (lf 28369254456) (lf 31769177) (lf 31769177)) (node (lf 33342017) (lf 8596691142857764) (lf 33342017) (lf 33342017))) (node (node (lf 8194894349) (lf 8950868644239376) (lf 8194894349) (lf 8194894349)) (node (lf 25953659565) (lf 7473267276291124) (lf 25953659565) (lf 25953659565)) (node (lf 15491736383648) (lf 6624438924614668) (lf 15491736383648) (lf 15491736383648)) (node (lf 219445) (lf 8317004749506610) (lf 219445) (lf 219445)))) (node (node (node (lf 51714693) (lf 210303) (lf 51714693) (lf 51714693)) (node (lf 5372023466279846922) (lf 15414394371100) (lf 5372023466279846922) (lf 5372023466279846922)) (node (lf 31325522569) (lf 15344343197704) (lf 31325522569) (lf 31325522569)) (node (lf 65919723) (lf 13078212672526) (lf 65919723) (lf 65919723))) (node (node (lf 23257750155) (lf 34142485550) (lf 23257750155) (lf 23257750155)) (node (lf 40818989072) (lf 17475986545694) (lf 40818989072) (lf 40818989072)) (node (lf 58963) (lf 28369829950) (lf 58963) (lf 58963)) (node (lf 33354359) (lf 8601224480872468) (lf 33354359) (lf 33354359))) (node (node (lf 28628560517) (lf 17474107488272) (lf 28628560517) (lf 28628560517)) (node (lf 13081309170838) (lf 12531118139438) (lf 13081309170838) (lf 13081309170838)) (node (lf 47699) (lf 16385215880254) (lf 47699) (lf 47699)) (node (lf 199949) (lf 8175715625236516) (lf 199949) (lf 199949))) (node (node (lf 25677344399) (lf 6062590089247768) (lf 25677344399) (lf 25677344399)) (node (lf 25954184863) (lf 26891292726) (lf 25954184863) (lf 25954184863)) (node (lf 124651) (lf 8595176093132812) (lf 124651) (lf 124651)) (node (lf 209221) (lf 8386962519522364) (lf 209221) (lf 209221)))) (node (node (node (lf 43851399) (lf 26212317208) (lf 43851399) (lf 43851399)) (node (lf 11815437) (lf 27669322780) (lf 11815437) (lf 11815437)) (node (lf 62233291) (lf 15346760174604) (lf 62233291) (lf 62233291)) (node (lf 31871310509) (lf 16236883767310) (lf 31871310509) (lf 31871310509))) (node (node (lf 6316368399) (lf 14594751899712) (lf 6316368399) (lf 6316368399)) (node (lf 7664330261) (lf 25811255326) (lf 7664330261) (lf 7664330261)) (node (lf 32939281045) (lf 16795915315236) (lf 32939281045) (lf 32939281045)) (node (lf 31779385) (lf 12942120613930) (lf 31779385) (lf 31779385))) (node (node (lf 48050839) (lf 23123220496) (lf 48050839) (lf 48050839)) (node (lf 10981929802819608) (lf 53516334) (lf 10981929802819608) (lf 10981929802819608)) (node (lf 114331) (lf 8383519566338056) (lf 114331) (lf 114331)) (node (lf 212253) (lf 8316453383075878) (lf 212253) (lf 212253))) (node (node (lf 13215790084240) (lf 12389920562200) (lf 13215790084240) (lf 13215790084240)) (node (lf 33341) (lf 8739493974675520) (lf 33341) (lf 33341)) (node (lf 30722597) (lf 6696319497816076) (lf 30722597) (lf 30722597)) (lf 214357)))) (node (node (node (node (lf 99973) (lf 199017) (lf 99973) (lf 99973)) (node (lf 45435525) (lf 7050088977301528) (lf 45435525) (lf 45435525)) (node (lf 28642218693) (lf 28506630216) (lf 28642218693) (lf 28642218693)) (node (lf 64872167) (lf 8315762698642444) (lf 64872167) (lf 64872167))) (node (node (lf 52769417) (lf 26894700572) (lf 52769417) (lf 52769417)) (node (lf 16243074880652) (lf 14183076237340) (lf 16243074880652) (lf 16243074880652)) (node (lf 54367887) (lf 14522663851022) (lf 54367887) (lf 54367887)) (node (lf 121577) (lf 6907426805663764) (lf 121577) (lf 121577))) (node (node (lf 21647138445) (lf 17483252431956) (lf 21647138445) (lf 21647138445)) (node (lf 25414690469) (lf 7471479496140844) (lf 25414690469) (lf 25414690469)) (node (lf 126687) (lf 16246161070122) (lf 126687) (lf 126687)) (node (lf 33353279) (lf 16243339876414) (lf 33353279) (lf 33353279))) (node (node (lf 14863981684872) (lf 7190825392963600) (lf 14863981684872) (lf 14863981684872)) (node (lf 17205148865690) (lf 7190830224801844) (lf 17205148865690) (lf 17205148865690)) (node (lf 49759) (lf 8315762161771528) (lf 49759) (lf 49759)) (node (lf 199979) (lf 8175853869497386) (lf 199979) (lf 199979)))) (node (node (node (lf 5511685) (lf 218023) (lf 5511685) (lf 5511685)) (node (lf 15829951136902) (lf 30104666136) (lf 15829951136902) (lf 15829951136902)) (node (lf 9816541705) (lf 8952252160589908) (lf 9816541705) (lf 9816541705)) (node (lf 119525) (lf 8387368393934860) (lf 119525) (lf 119525))) (node (node (lf 53302923) (lf 51199006) (lf 53302923) (lf 53302923)) (node (lf 14910510607) (lf 6415396690745374) (lf 14910510607) (lf 14910510607)) (node (lf 105161) (lf 15972888006676) (lf 105161) (lf 105161)) (node (lf 32947153589) (lf 12939141607444) (lf 32947153589) (lf 32947153589))) (node (node (lf 76309) (lf 10877012555792) (lf 76309) (lf 76309)) (node (lf 93751) (lf 27425544236) (lf 93751) (lf 93751)) (node (lf 31765017) (lf 31733897272) (lf 31765017) (lf 31765017)) (node (lf 199555) (lf 6908391025828900) (lf 199555) (lf 199555))) (node (node (lf 9998691925767180) (lf 28491950096) (lf 9998691925767180) (lf 9998691925767180)) (node (lf 8740695583) (lf 28501387316) (lf 8740695583) (lf 8740695583)) (node (lf 54887) (lf 8383657542163468) (lf 54887) (lf 54887)) (node (lf 198969) (lf 8390122273298482) (lf 198969) (lf 198969)))) (node (node (node (lf 6907426824589445) (lf 13420736819216) (lf 6907426824589445) (lf 6907426824589445)) (node (lf 61691531) (lf 12530044393500) (lf 61691531) (lf 61691531)) (node (lf 61709003) (lf 14522662278152) (lf 61709003) (lf 61709003)) (node (lf 62772939) (lf 6625951021549582) (lf 62772939) (lf 62772939))) (node (node (lf 27552717445) (lf 13770115551286) (lf 27552717445) (lf 27552717445)) (node (lf 5516420680164066322) (lf 24200636446) (lf 5516420680164066322) (lf 5516420680164066322)) (node (lf 124627) (lf 15346766466084) (lf 124627) (lf 124627)) (node (lf 66974455) (lf 12941315307556) (lf 66974455) (lf 66974455))) (node (node (lf 14588969297028) (lf 6766276462525456) (lf 14588969297028) (lf 14588969297028)) (node (lf 16930540702870) (lf 47212590) (lf 16930540702870) (lf 16930540702870)) (node (lf 42571) (lf 16386432490600) (lf 42571) (lf 42571)) (node (lf 216337) (lf 8316590553594916) (lf 216337) (lf 216337))) (node (node (lf 7824008820894862) (lf 8736602387921944) (lf 7824008820894862) (lf 7824008820894862)) (node (lf 66944695) (lf 27696602166) (lf 66944695) (lf 66944695)) (node (lf 124579) (lf 21511565324) (lf 124579) (lf 124579)) (node (lf 216393) (lf 8319479992864828) (lf 216393) (lf 216393)))) (node (node (node (lf 70153) (lf 13216056901656) (lf 70153) (lf 70153)) (node (lf 28596749) (lf 13218315528220) (lf 28596749) (lf 28596749)) (node (lf 62233285) (lf 28356669452) (lf 62233285) (lf 62233285)) (node (lf 31869737645) (lf 8386818906552334) (lf 31869737645) (lf 31869737645))) (node (node (lf 21378702987) (lf 17480559688768) (lf 21378702987) (lf 21378702987)) (node (lf 15719492147) (lf 7895476791712798) (lf 15719492147) (lf 15719492147)) (node (lf 8599858840176788) (lf 15348377609254) (lf 8599858840176788) (lf 8599858840176788)) (node (lf 6777679273082794040) (lf 16240655521834) (lf 6777679273082794040) (lf 6777679273082794040))) (node (node (lf 6414433838244998) (lf 14038120553488) (lf 6414433838244998) (lf 6414433838244998)) (node (lf 50166443) (lf 54041646) (lf 50166443) (lf 50166443)) (node (lf 128715) (lf 6624438387743752) (lf 128715) (lf 128715)) (node (lf 210207) (lf 12254898578474) (lf 210207) (lf 210207))) (node (node (lf 7894515137982608) (lf 39869464) (lf 7894515137982608) (lf 7894515137982608)) (node (lf 50691260) (lf 27430787136) (lf 50691260) (lf 50691260)) (node (lf 61196997) (lf 8596275604768780) (lf 61196997) (lf 61196997)) (lf 210263)))) (node (node (node (node (lf 99975) (lf 207209) (lf 99975) (lf 99975)) (node (lf 24338844293) (lf 8738938850148376) (lf 24338844293) (lf 24338844293)) (node (lf 30791797381) (lf 27702369356) (lf 30791797381) (lf 30791797381)) (node (lf 60657319) (lf 15961736376332) (lf 60657319) (lf 60657319))) (node (node (lf 7084555) (lf 30115938332) (lf 7084555) (lf 7084555)) (node (lf 12342799) (lf 15420568410140) (lf 12342799) (lf 12342799)) (node (lf 27836386959) (lf 14525079779342) (lf 27836386959) (lf 27836386959)) (node (lf 64875251) (lf 6274520420209684) (lf 64875251) (lf 64875251))) (node (node (lf 42279567) (lf 58820192) (lf 42279567) (lf 42279567)) (node (lf 32930883237) (lf 7260510700989484) (lf 32930883237) (lf 32930883237)) (node (lf 126615) (lf 16795916888106) (lf 126615) (lf 126615)) (node (lf 34290392767) (lf 6626091413294116) (lf 34290392767) (lf 34290392767))) (node (node (lf 8141339) (lf 25807585296) (lf 8141339) (lf 8141339)) (node (lf 8740170269) (lf 8738942608244788) (lf 8740170269) (lf 8740170269)) (node (lf 115423) (lf 8175711867140104) (lf 115423) (lf 115423)) (node (lf 201009) (lf 8601227433662506) (lf 201009) (lf 201009)))) (node (node (node (lf 18098693) (lf 207221) (lf 18098693) (lf 18098693)) (node (lf 61164169) (lf 21218475036) (lf 61164169) (lf 61164169)) (node (lf 11546531175368712) (lf 8953903038656608) (lf 11546531175368712) (lf 11546531175368712)) (node (lf 119497) (lf 5780426573490190) (lf 119497) (lf 119497))) (node (node (lf 6047408653) (lf 26220194862) (lf 6047408653) (lf 6047408653)) (node (lf 12343825) (lf 23126890526) (lf 12343825) (lf 12343825)) (node (lf 105105) (lf 29974151206) (lf 105105) (lf 105105)) (node (lf 32943483573) (lf 16237689073684) (lf 32943483573) (lf 32943483573))) (node (node (lf 11422413333) (lf 12526286288912) (lf 11422413333) (lf 11422413333)) (node (lf 8470687271) (lf 27693980716) (lf 8470687271) (lf 8470687271)) (node (lf 56994457) (lf 14526165583932) (lf 56994457) (lf 56994457)) (node (lf 207763) (lf 8597240898675748) (lf 207763) (lf 207763))) (node (node (lf 10069194215795726) (lf 34129116176) (lf 10069194215795726) (lf 10069194215795726)) (node (lf 17062723103) (lf 34138553396) (lf 17062723103) (lf 17062723103)) (node (lf 118501) (lf 6273007517968396) (lf 118501) (lf 118501)) (node (lf 205117) (lf 16243057784888) (lf 205117) (lf 205117)))) (node (node (node (lf 10231303) (lf 13424763366416) (lf 10231303) (lf 10231303)) (node (lf 16013867) (lf 14591636559900) (lf 16013867) (lf 16013867)) (node (lf 61707915) (lf 16247762769928) (lf 61707915) (lf 61707915)) (node (lf 8812479994762410) (lf 6626363338413070) (lf 8812479994762410) (lf 8812479994762410))) (node (node (lf 14038137640068) (lf 15417633194038) (lf 14038137640068) (lf 14038137640068)) (node (lf 47539859) (lf 24469072926) (lf 47539859) (lf 47539859)) (node (lf 15725791765) (lf 15348377084964) (lf 15725791765) (lf 15725791765)) (node (lf 64874167) (lf 16789606033444) (lf 64874167) (lf 64874167))) (node (node (lf 14592728181380) (lf 8947707548285968) (lf 14592728181380) (lf 14592728181380)) (node (lf 16255315509) (lf 47737902) (lf 16255315509) (lf 16255315509)) (node (lf 63003) (lf 5216926054750216) (lf 63003) (lf 63003)) (node (lf 206101) (lf 8601364067310628) (lf 206101) (lf 206101))) (node (node (lf 30241275545) (lf 6415395885439000) (lf 30241275545) (lf 30241275545)) (node (lf 98881) (lf 30112530486) (lf 98881) (lf 98881)) (node (lf 28627557) (lf 15964430192652) (lf 28627557) (lf 28627557)) (node (lf 216397) (lf 8601367288536124) (lf 216397) (lf 216397)))) (node (node (node (lf 9293624183622660) (lf 14590446446616) (lf 9293624183622660) (lf 9293624183622660)) (node (lf 23264578189) (lf 47212572) (lf 23264578189) (lf 23264578189)) (node (lf 62233229) (lf 15349712975884) (lf 62233229) (lf 62233229)) (node (lf 17074789935) (lf 11703824700436) (lf 17074789935) (lf 17074789935))) (node (node (lf 7258857692533894) (lf 15420057501768) (lf 7258857692533894) (lf 7258857692533894)) (node (lf 8202250789) (lf 28495620126) (lf 8202250789) (lf 8202250789)) (node (lf 42567) (lf 16247770634278) (lf 42567) (lf 42567)) (node (lf 33484826840) (lf 16791485081650) (lf 33484826840) (lf 33484826840))) (node (node (lf 9855475836790792) (lf 17474107497488) (lf 9855475836790792) (lf 9855475836790792)) (node (lf 65895091) (lf 17072526508078) (lf 65895091) (lf 65895091)) (node (lf 113245) (lf 8313700577454088) (lf 113245) (lf 113245)) (node (lf 220447) (lf 8315766725174314) (lf 220447) (lf 220447))) (node (node (lf 22051) (lf 7190001832978456) (lf 22051) (lf 22051)) (node (lf 50690208) (lf 27699223616) (lf 50690208) (lf 50690208)) (node (lf 62245541) (lf 11701116228620) (lf 62245541) (lf 62245541)) (lf 210267))))))
set_option maxRecDepth 524288 in
private def part0 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x37f625736c8c5e37d62532908df631d886584fc5b684f6043371a0428776217295a215893c2d62d283b60e883320ca81ee0a3810d892c27a0da49eb26989e9810ce1a1eb8352891a0421ca42970a9829601562472d282ea0d483b1890c1820d948ab22a8af988fc29201561130a08b12354a1551a8c7922cfa1111a7c69e28f86a188ecb1209e82c685a62372b48ad61c9617b2d2a17988ccb3e889622f24e8205865cad62b1a195043c11a043805588ac99a20589c13d9d0a23d962272a28b5d3fbd0a23fb8a09888cdba3708bb5429d0a63f3d06e3f3621f03d8309886c18203d9acd885c27a0c162071e98b4a386a2063915fe32d287b27f849eb0a889e9884c9ae2be620f36d8dfd882c0f60c062032d2a2012d4ca5a2d4620728b8a3e880c7967f860ef269a0ed3bfcf863bf61ff3bd86863dad08e3da61fb4058ecf4238ecd87dcdb236a8bb5624c18229a80f621698920c2a1f32828ec64288fed867cb461e983a62bd8e453bbe19e3bb61ef3858e122ed61eb02582aa01081c9879c9ae3848d49878cb2e2d461df2d18e1a1ec8e51876c9a62c889e9875c9a627a49e320b89e1874c7d678161cf26989e1872c36a871cede3b261c30cf82c684d838186fdfee0c1614731aa14586ecc4638161b735a8d762ed61b309ea157266a15586bc5b61c761ab16d8725869cd0a3448bb5868ca960ca619f428900d866cb4a1e7a1970ba83a5864ca96850434f0d381ee0e8616b295899a85a618f36da18b2a3a18731d8e05427d0a2427618336d82ea85fc5b61a9617b1ea82ea7f861771eba11185cc18203d9ac1221c8863f6cfda85bd09a3e9614f2a5a14d3f7d08e3f7616b2728306859cfda4268ec9858ce1a36ba15f2d1879a391615b3f6909a3bc6157272a1533f7908e3b88369853c3ba0b58329852cc22390614736b8b463178bb63858d0a39061430b783293b7d09a3b7613f0b78dc61a9613b0cf9fe684dc36a84cceee4288ed984bc2d67f848bf22f8af984acdae849cd7a848ca7a37f611f0d383a5108c082108611b2c8882e279603f055a03d845cc3e30e8a41844ce1a843cdc6391610b2f08dd6312610702581c9840cbd63324f2f05581b9165cf2e4258f3e16560ff1478761822e08a3c160e719f8c1a83960af30aa0ad83ecbf633c41cf3798c49071c1c600881cd83dca960cb604f30d8cb2813846d837ca3e0cb4f1b2338cc915bcc9615b814a127456302f85620fd8f1a1168b622db841e837a0f13c6c3f63c68f1e42490963c08f2e1078b6683c4f7f4198f7d3dcc3f62f28de610786e23c190963dc60f3052856212760ef2c689e983acc8238060e70fd857211560e320088ce20a60df8158f01836c01e07e4f9b4028f99835e0863c048eb23a890e2be60d3099a0cf02582a9832c80226f8825125c53e0528495831c3f62f7861a10760c33228cc582fc13a086818d125c3f612e8495803c0a627782b9420ccda2ed4e83029a00d382ce824204dfb37e8a1a38260bb1638c4a82dcf4240dd08640d60b30d6835601560af037846d3a7d0963a74e6b39a801982ac21a16260a7155858d2ddcb76331439f0e781f9828cca612c4cb732d8af9827e0761664853201890a214507f2008bda26f8829240c406028864611148e724088e62be4f534248f513b5c30a3a1ce863b54e7f39f907d826c806214609703a8a4141ecdde3554f973e5906641e6093163a08f822904939dcca633c4e6f0958d361008f8a3e58e6e39d8f523ae907a16b8d5a1b28285822d0963cf50573a09055821d0923c64f2305088ce80e84a139cce723c8608332384993cacf2a39b8f3a163607f3278ca22be607b163a0773c690923ce60733ce859181bc4063018d461118026173606b3518d85819c7de16360634258f2d817c256169605b20180aa30288493afc80602a8c0a2134e7f39f8ebd815d0923ca6013100867680460533c68e6e40b8c49804e01200485ad813c03212c604b28786ad3a9d00a3a94f934218f91811d04e3c2d0863c26043058a03f32c84b180eccca80dcf2a424904580ccc123125b4f0ff80be1588459082d0a23bb420708180320825b2702e8c161165b236c8854214e9b4d6c8db261559b216bccd462fa8d816b9dae66c8853e6bc5ae7154853a6b9602f30d8c9a3474faf41b8fad80acb3e2698a7229060272cf8a862d7602332d84b1807c72e806ce223878bb5805dfea0ec834e0156013305845d803c8062778c022144caf32b8caa2be600b2a4832d801d012316d09a3f64c573168b6231560032c489c60d99fff3f7908e3b85ffb22988d522ec8ba2515ff73868e497fcc30a7fbceee4288ec51c8ca960cc433732e8af90c8c33628783211c7c7222bd871d7fac2e20d283b17f9cb3a0cf97217f8c3520e95fdf28d8a1a5e5c12e22857231db9fd9509d4265c897961ae973d509d43e50986b650357231b386c25c85fdb0b383817f5c1520568af97f4cba62e080a21115fcf09985cd7f2c3f61085fc702581bd) (ReplayFast.packedGroup 6 0x912cc0221064473508d85910c14e06e643f0b7833190ec33e0da643704582da83d6433027884590bca96908a42b28f8329909cc0221362ff216a2fd908ca96907cc7a381641b037846d8e8c85a8e8641728f8e05904ceee878640f0498321902cdae39064070498331900c5ca35263ff31c8bb58fecc0a8265af31959af219a63f728f8331406cfce40663f30b583318fae3ea27263ef271a3eb316901287863e7280891d8f8caba0df608329ca0818f7c0d212163db3b783658f5cb1e80963d387ea2f98dfc1828df63cf0b286ca88563cb20488d5221c8162c3888627163c702788498f0c2c607883028efcece8d663bb05381c18edca3e0e963b331e8df987cc85a078a1f28d6630f8c389c987ccfaa2204a832a08b5d63ac2ca1b28da20c298ea87c63af02481318eacfbe3b963078c182fd8e9c0ca04c63a307890a98e7c7b28e3639b04ca39700d82a98e4cd7a37f638f3868e458e2cfce3be638723f81c1828cd4e82863838b188a18dfcb163b78fba0d98aba235637b02581b98dde1660bf45bb36f85ba35263737f581c18dbca0a3eb88818dac3520ec636702281318d8c0420aa635f2e58d813f6cfda270635b3bd8fca42a6357280887d8d4c086070803204c494332b8942230430b0b286ca0c2634f216891d8d2c092211634722b8af98d0c2c60cf837d246d0a6246633f20589c6234a33b3ef8fe18accb0e205a2b227142e30b880558cdc3520e863333118e018cbc41e3c5900a3124d973008849362cd962e18d898cadfca822859d8c9c8a624763232ae891d8c7cfda21f631b30d846d86cc9f28168669400cb1609ea216205a1b1006c01a40063173718e458c4cbee212630f85983018c2c156072630737789c98c0c0aa30284458bfc8a624662fb2c2a2ed8b6c5b61a762d33208df989ce27287362c728d8e0589cc0a621261c336d846d86ce16627160f32378af9838ccc234c60832c68b5d817cece405a2ed813c08a02489e5805c0d6290600320da1cd42acb328b650a329fa2c53c8cbd23c8509b2c4a271425cb3a87050932c4a1b139bc5e239b508f2d2a015422c99a8005087187a2d12d4cb2e2d444232f8842141dcbbe830506f0fea0f141acbd28385067103a04d416c4028174f870ffa0810e1cb3a0e144530fe845116bc40216b45ab10085a916cc40216c45a710085a5116c3fa11644570fe8455127c3fe12744a30ff84a1126c3fe12648232008821209c802209482b2008829107c3f6107491f2cc891d272c99a27249c326689c10e3cb3a0e3437f2ce837d0e2cb3a0e24e372cd8e3524acb3224a49272cc8925246cb3224649232cc8921109c3f6109441b0fd84193d8cf863d84e934218e91412d09641d4f8f4258f8d3c1d0963c1504342590493efd06e3ef4eaf41b8ead3fcd08e3fc502b42390893d6d08e3d64ff74268ff53eed09a3ee4fff4288ffd3e0cf8241a500b3e090413e7cf823e74e974028e95409d06642a4f774198f753aed0663ae4b7b4248b7939ad09239a500742490592ded0262de500340a8b792b0d0062b04fff3ff8ac13fdd0022b04a0b3fd8a093fecffa2824ff33fc8a098bdcc16117c3fa11762f30b383832ce83818bbca6287849e329d8b2227857232ce9721852cb4685262eb2a5a291847cb4a847507f01f907d82bc40a82b456f0ff856d80fc40e80f606f18fa06d808c40e8085ff72d19ff522ecb4222e44471018445210c806210484f201884d352c9ae352426b26c826911bc40a11b4b5f2cf8b5d27cc9a627c49e726989e527bc9a627b48c320388c1211c806211484b2018849219c80a21944b310384b1251cb422514e532d18e51390cb463904e4b2d18e49173c4121735fcf1049fcd8b9c2de1c843af2d283ad0e8cb4a0e843a72d283a50eacb4a0ea4e472d18e45393cb4639362471eaa245879cdba8795feb2d29fe98b8cc4637e43b32d283b18b7c7668a662db0df8aba24762d700d82b5852cdc285262d318486227a062cf36ba2cb37f8e06359a1458b1c32a0cc8292043434f2d2834d8b0c7aa0ba86a58afcdae381616f2169ffa21fa16e3ee62bb0b7832d8adcdae37f8e0635aa1458accfda21e62af0b59fe18aae1ca0bf62a70ef83298a8c3be85e612f2cf83be84b629f25e83dd8a6cb3a0b183813ead08e3ea4eeb3e18ee93d5d0863d562973b88ece0bf629336d8e05843cb4a1eda10d8a3cfc23e841af06b8055271c99a271628b060836d8a1c2762c48d5285a62832cf8b5e89fc98e0f7627b09ea169890cb1689061572c4a15589dca9637f4c273818c2629062730a0a15589bcdae37f626b0a0836939ecef63da8689006c01a4028e7984fc7ae84f62670b183057f6cb3a1e29fd985dcb4685d60a3266826e272501f2ce87827f64fe74078fe53accf863ac4fc34288fc10c3c40e82842ff0c389fa0bf62272cf83be8894df737da1e68514aa72af8aa60da62632668a520a08d522c489c9278c9a6278611b269a119897c85a220625b2878a3e)) (q (ReplayFast.packedGroup 6 0x9aecade2b6a6b99b0cb06229a1e227d891d9afce0637f8c5e86d64a3292a4a19aec5b61cb66b730d8d1d9acc24a0fa66af03281fd9aac24a0f866a7052853e99fe67e16266a301c84199a7cb422d28162037820d9a6ca963815fc3180860a7aa5f379a69fc21509f359a6c53a1559f419a5c16212c66930199fc99a0c1429a0668f01c9fc99a2e05a21280921246687225a0599a0cc96150859299fe062127667b02f8c1699dc54a81dc59281d845999ccb622db8cc999bcf9e3a6666b05085361275d5b99a9d5a1859e6199ac5ea1799d25999ca8a0f58329998ca3e3908e4630d869611b665f35185cd97bc08608aa5ed996e65a18285de79d665b7a285f27d266572278bee024884d236ca4e236415f098815e01566530378e51993c9f6280a1e23bb8381046ca7e046829e0c9664b31c8e01991c0922fb889e212664313f809a07260db83681bd98fe63e7a784de714663f13984da6f8663b346899198dc02201082ad98cc01e00d82ad8faca4a8fa662f3799c3598acde67c143a70ee83a50afca4a0af4f633548f614c6c18a05f93194f3d3ce3bc65ff3268bfe97f8445989c4ba13184c27989f4a9489c1d988dfd68de661f3b28ede0d84f6389882823fa8f6218a5ebb79784c67ae661b6fb84ee7ae66170488116015660f98384c612e9e75984c0420ae660f7bf84e2791569f7f5a5aa06e53e34f886ca1af93dd4f8d3e21b5969d75ae60e75a9e7e1849d2175ac60e1829d69983df4e7568622798660b13084ba6f46113294a111981dbfa1379e45980c0960ae65ff00a802e888641b2c5818a0dc437730da4190d8c3622aa837597ec9222a8caa287865f73928e4e370a1ed2abcaae3fc65f3027a5ef05381bd97ac992979c93a34c65e302889f1977c0a202a89e5394c46e3708c3639465db7f581bd975cefa3f38ef62ce81e22168ff2974caae24763db8f68ef1973cef20608b168f665b729c8b1a96d8d467f3a5b9972cd46971cbf636165c32c889f196fc3520f865bb3618c0227965b7875a1ce09980a60aa65b33ce859996be11611b611b29da119774c54a774491b1e1891996ac09602789e5246ccfe21688a62468e35047dfae21d9fa5044c11e0448055948c09a9485cf71e09cf5969c14e08065a38f4a215967cc6231b8a36924615f386a15d966cc4e4028f150eac3520ea63cf298a3ce3b3901692865971389e51964c7661fd658f17b8685962e47620865871128689960c7960ea657f1538e3595ecbca8ca657731380fe95cce9640f656f02181bd95acfc2959c8a6248656306088166e3655f10ca2210b8c2e60b8655b0609b7186fc27a295833e86f65570b3885a1e0a5458ede3b62d78a1a287a19d8edcad62b487a68eda5531e98e458dbcb32216a36d89ecb120b2a279953c33e8a6654b29b80f60c2654707aa4c7931838d236cb0e20588d986fc2ce86fa2f13d7c85a8f046272728f5e1894d9f3688d9e5f2653f94f84ba13784da700653f94f9bce1399e4d950c4ba13884da7c8653f13084be6f6653b12e84de70662d7007a2d594dc0a294ccc06111652f0b1a1be8a6652b029a0998f0c0f68f065272c089c9512ca4a2958a4e51265232ff851a11143070b28305947d7b657f878a61d651b621878a582651720589c5944cd524c3650f3678da25f0650b4df8e564dc6507143830d3f9c4aa2ed4f5f3f98f5d938cd5251960638188f3d6b8db520889ae11a8c6a25a264bf09da4bd1a8c6a24f564d71e4875216da2354f3cede0db46a359393ce0f283da531964e1a8957e0b1833e295827a2c492de938a29a3bc8ef63b78ece0d9830206080f693564e31e3961d584c78a1e396111a8e4e21a89699938e5069389695941d57e59182c68f38ec608292de925961d0afceee92842b30af80260ac64f31b2956d92cc20a91a53cf531a4f24f593ce92c6503353a3b192cd69292c827a2c48c7a37e8d4e8fa64ff1e4a4e993ec7961fb64f34f5a4f285d969993cd4c64f38b1293c96925a596468f3a4f73b3901687864f3938964d93be14637e64eb1d487ed939cc2a11b64e385896998b7e2de1fb64df17285b636464db00881318cfca4e8cf615b0e0a15a27264d759b896a5975fef7fba4693ffc09a06e48cb2328ffd934c7921fb64cf32c84b1932c7361fb64c78e28925930c27e92fc6ba0c164b792d969192ecc0636064b75a6a4b3395969592bc1ea0df64ab1d987ed929c85a0798925928cb02878649f082900e2d4649b28f83b1925c7820778389924e1ee390648f2878a1a1e4a17d85ac2c609f86ba0c1a16a3b18aaa0829fd9922c09a11164872fda4833268bb591fce1a1c963e3078a3e2248647b07882255a0c1e20df53cf4f393ca29896814f3ca5629293cd91dcf9e3c564732fe884991bc8160a09089915ce423918cf61d9a456249646b0cf9fd9919c33e0e064632198a41917c1e28d348db270a33a236645b2c39ffa8ce89c1915cfd23bf8385914ceda0828fc28f9e3e60df644f2e58d85) (ReplayFast.packedGroup 6 0x284a41d16ac75a2b78ada16a989a1c948cb1d68b7516ac8ca28b8a3216a86a5232c75a69287da69145ab1d69aba19b96f210a800a12d85d22ca8a2e28c865619686aa09ba69e62882121f799ca623994201ca6a204e8f023c48f523a985aa16981920638d3a09688c62c5836a3a08eda2329a81628cb3e2d283e95bcc75a5bc589b2d18b4a1ee56f366687d666450631f89a61308c0ba629489f156854e651a69e67e45632cf8b4a08483ea628449b2cf8b4a084821a0fa9921002c75a418856217484b6019841a3c18f3e3c38f7e2d08b4a633800a084858208782061d39941002c4b600285621749062019841a3c0a0863c18f3e10aa05612680ee22796f23088489625c0ba11750772d18b3e3968f5739898812ddc7de69e489f12d800a15885d241880661068f063cf9a96626859d126c3f612d85261488b7641d889e1268d223d58592087994a6c999293d5c4b63d5449b68080ba1168b6e126489f2d08b4a2278d26125995141dcb422d19a3a3489a2a6c9a02e67a4b772d08b4a41d814e0838206037822e65f85366614563002906210a85d22dd8526158852141dcb422d1907680b989664c853664a589714f854a67a507768e853e65445633499a3a63084b641d99521589a0211e9aae2f2841e3c0a05612550772d08b4a6a84f572d08b4a16482120814b77002906212d85d22dd850e6459896348990a2f2841e3c0a0863d590765bc98dd41dcb422d28c1611680b202f98ca058820d3d5cb422d18b4a80b98de15298ca05898bd2ddc00a418842a12d85d214c815641d8f023c38f163c1a0863d48f7e4158f3e3d598ba2dd98c264099521529a0211e8d31626c7d669c4b770558b422d296f22dd98aa152989a081822e6284b7732c8b422d18d1e30396f2174990264d992a67f85522f599fa1c299ee6538b7616a594f2d18b4a19b87ba1ef874d64dc5d21528546651870a64d994e1178012169594f19d9939640cb422d298bd62ecb422d29a9662e96f267d854a65098bf032820d41dc41e62f8bd66a34f5712d858e12d85d22d08b462d287be6838f566a39a9669e8bd632c96f234787ba10799f6303866e3c0a0861154f572d287be28b8b4628c87d669987ba1c29a725bc86a9002c4b641890761749902002850e658994e3d59a4162fc3f6108841a107a0c601e8bca2f598bd690c4b641890761749902002850e658994e1638b3e2d287be69087d60fa9991690cb3e2d283ea6665a0f1f087ca698594f174854e1569a0e6538bd6322841e688cf164158cc5683cb422d282069a7822a62a596314385d264084b62d08b4a658854e1569a0e6888206084859d688c0661068f16415a0666535a0f68399421f59939683cb422d2820608ba69e65f596317484b664098cf3d58b422d2858e164821e1f782066504b6b322a101002c5d2418907610a84b6149800a3c0a0562da58c7325849d2dac4b66408b6a6318c9612658c7685858e1f59a0d002c5d2106800a1074f5708485913cccbca304a59a1074bbb3048c4d2dacb422d28542153855a67a9932227c0de053820d002cbde2f28be22da8b662ee85d20168006002806601e98ce150849e3cc8f56227996a6a9864216c9a4d227c90a212889e3a09ab699198c5227d89e227996d640c3f612d8f423ce8f0a8158422106841e001806601e8bba2d98bca2f78bd662f850e633854212758cf6889962690890a277a52962fd8be6aa507741884b663f85d29aa90761068f063cf87de83050772f7991e2f2990a2f89902019807a625907663360c32d08b4a83066ab63f85d22d08b4a1078f063cf87de830c58e167855a084a6d515dc0be15d98a5819cbd68305abb2d18b4a9ae87b96a8c22a08159735bc848562fd8be65c9aba6a89077277a655418c42a418a06641d607781e8455819c75a34b8525629cc1a116507710a99ce41899b663684b61748b422d298a60bca0661ef99c281d8206649853e41d607728c8a120f382460cc60672cf8b4a9ac997941dcde641d86e5629cb3e2d2a6aa65e50771638f763d1506310a98da4188506672815612d8b422d2907630899da62999ae1538c1a8199926081820e08480b281d606702f845a8218f3a81958a730899da9a799261568b3e11e98a6087a6da4bc8c7a39592f541dc50e675850667284b667384869a799265bc99da156a6b608485923cf904241d66b767399da304855a6758c8a2ef8b422cf99c21f5858e3d08f3e40d90423138cca21a88c626456f32d08b4681c506310a98da14399d605584b62d08b46418a69e649a6e267396f2676a07332ca6b55bccb422d18b4a322855a304959e5bc8d02078900681c66e39a799262d1847a30898a6676821e156a6da4bf506366b848630899da322854e4184c232d08b4632c8c2234766df3048d01418cb422d28c1a34090624018e723ce845a16480b202f821207f99259b6c24a65e6677306a6759b5c20663266d30cf8b0a0d966cf2cf8b4a09383e99b2c32e0f966c7403a4a1))) (q (q (ReplayFast.packedGroup 6 0x8c5c7a28c566ab2e08b9e360669f300809e82666839969d7e74ca6771769d6599acdc639366632848af9990cd4686c582b2948a6660a656733f81e6959652b129a52998ecbfe11141c305581c1966c96661665370829aa594ac46201560e3311a0e1945c79a7fd63df8f78491942d79e03d9321941cd8a76064bf1e887ed812ca1a8126497634842a8f7e3de04c643b98e8d3190ac79a1fc63ff1e687ed86ccc063614a778758a7686c63ef10186558fac01e00881f98edc8a6078837e8e4e38a24762b33188c6e87b628b5d08d5260261d310a848186adf0e3789f3d06ac80a26a8a41067c19e06a8055856c5be09a5ebb7ae84e212e9f3d09ac2d209a61032838a2a0ca60c7286a429830db961389b7544dc41210286a9448d13644e80553f6d1264488055042cfda21e4107041800204260ab0b7a405819d16a45b805580bcdc636e85cd7f6cb0e9455fc32c5a2896c9c2ca92f488729388856aeca4e8ac5a2b29b9a292cac78e2ca5ab7130a6696abcb028fa5aab1849fc16a9c2ce925430b29b83096a8cb0a90e59fb2d199f90e9c2d60e95a9f039a6616a0c1569905a7b2a1a26d108c3f6108506b01d906969ccfd6082a299699ca4a2c0a3ed690c2d669052c329c92c1698c3ca8ed4653194a535170c5c28795a4f0b7a665692c3d68205a430eea20168ecdc236ea1ee8698e49250cafa059894168cc66a1958d463605a2b36886ca37b5a0f0ed82d60cc834e0435a03229a34d67fd1ea398924567ec9aa2028a9636b8a411f0c7c287459f77df9c362339f7967bd1a6354922967aca722c6a1cd676c75e1ff59cf06290c966bcb1e2d759ab2018baa2e28a7e279a1ce0a88d85669dd6a76085da74d599b31e848d661c7162be579712e84e27c343733ba83712a4ca92201880a31f9795644cb1264459730609b8d658dce214f9f19654dc421319bfd653ca7a279594b2a589aa2028db60b78a41649c2d686842bf0af8381644c2820cfa159585c73e58558d310a8491592c2ee29056170a08b1284e561374085f673e51df475881647752d74869206205922d4b4e01a1c952cb1d6842a19652c32c689e54a8cc668ff5093295909141dd07658581de4b4507707a81e24b04a33058a4cd126cb4a126821241d87fe2cf83e2002964a634449b418800a592849a5848a3149cc24e1244a331ff9075126c00a59290762cf849a4b583ce652449b002964a41d8a32284849a0cc83ce4b7449b002964a41d8b422d18b4a03b812e04992ca4b892d24a8885a29687fe0c692721958b0a0cfa1e240390160828faa7f688824b18c46121868e12692c207a8385634cb465a68a2e2cf9692395a4225a5561328b8a121a8a392584489f087889d592d9221339942588d62268584da66d562312f9911584cb462cfa4b555bc01e00c81c1133c4ce13684ea67548530278bfa214507700290625939076648956e67284be13a99b665099d555bc00a418964e41d992213684ba1339942685507755b90769b3992541dc65228b8a1241d556f0029062593999a55b84be13a998665099a555bd99a13998d155ac01e008820d465d1964668bb5126c00a2d18b4a55b956a588849a584556f002964a126956d592c00a2d1878e1e0849a592556f2d18b4a560956a1e1956d652ca32284a405651c1e657d5943055a50564ec412103872d64dccbe2ed43fb0fe9b25644c4ba67244cf6a384e267244cb13298e61339911132c4ca13d9a3164cd8da66d84d6675592b13b9a6d648d92263f84da636592313784e6672590b5a48e5e5a6506364290621ef8a2e2cf8a322d28a120f9a6ce648832d649cb3e28c8b4a284a6c9648c64e41d5917130a681642c7e266459033959565637d2964a78e564a458cf4948e5648f50631f7906141dcdfe41d58cb323849d630d5625598e5655658bf942937941dcb462cf98be41d9886397987962fcb462cf981a6048e5660558bb5c3970262ace565c258a35f197be39597c9626c78a5af588f3df874d5adc5c235251835b181e24ba4b773228cc92cac77e1e296b5126cade2b6a1a9002c49a1d6800a05d84b6174842a14c85222ca91822dda6a23c5900a623995264e989a34b9949626cbca30481cd623cb769a88f063cf87be5bcc21a1674b7767699261568b75460e69e05899021204b7767687be82a821a3d08e7215d99ae65e8b7634ecd2e1244b776708a2e284847a6738e06379824e4bd48cb085889f02d80f916ac0be99d45631d687ed126c5aa1d6800a05d842a148870a1269a0e232449b16a842a1d6800a05d8b422d28532148849a2278b762ca803e012820e1c28561227c5b61c299a2227854615499aa65f8376648449b1d6800a05d842a148853216a84b617491822dd84a61264b7732984122cf8b4a62883e604984821248be630a85c22ed456322785612cacd2265c489f155889d158d9521549a9d126cb422d2997a9a88f063cf858a0848222126a6ae15845ab16a8b3e60485aa2d1981a16a8e566058a2e) (ReplayFast.packedGroup 6 0x26fa0ca3e58d61a3fc5f217e9dbd667d9a26678a41a3ed9fe48f68f75c2970239896cd774e3361ee5c8f7239dd27295c8f156854e72367db9f69475a3ce8f201e808276168f374a807e7a668ef34d85ada3acbde188807a10968e72f28425867c6768674f273c98f36a38c45a003849da37caf60ec43071b08305a36c1ea0b38389a35cd1a888a491a34c3d288c621f29aa21da33cb068bb68cb09ba46da31c0ca96968c30f5a2318dde3767f668bf3f0820a0cfa3e5235cb1683b99ea09b88122358361993c1ea1dd8386993a39139fc2da0ed81f20e84d5f09589be34d828639f8d5da2ec6427f368b72fa8df236168b322d8945a2bc03601082010dcc3723fa68ab0f387f9a29c4061028481a28cb16612689f1248486a26c0d211b666f1ec83528e39ff628f8a320ec619f8218f526258b7216b48232f18876041a66e208415f8678a1a0cc832a032808a057689790381262408481a24c9b226982b96acce565df5a6b69a8dde6ac688f1e787f9a22c0b6017821603f68872f183fa2088f8e3c768730889b09a05e2620a08fea3ba8361994c0ca04ca49b00882017e1e872a055f53250a4997d3ce5299482e60ec49eb29f89e9179c5e679f9f5217f9f4d179c5e67aa85da7e145e717585e67a465bb29f8b2296ea1d9a20cd926538d85a1fc8cea1ec13a064687702f854a1165d2774985fa7a4687313884da1379c55a05e87213aa815a1cdbe61399ea1918e11691867171efa716509686f3698689a1ac276425686709882a9a18c9a626b8d91429c3be0b5a3352afcab20e34a070e283862808a062ae8abe24a90a638d685f8c8a526a16d00e97e68573868e41a14c05e2ef88cea13c876208624f140a63975bdd6e760861a7495a0f0a087466e1434b893834a683684b36ba42132eccba12c684709ea52d82ac3ce82a64bb92e865da10c27a42551370b78db644d67cb6028e5e61d65fb0e2838627ea7c98f8cfc2082a3e1949cefa97e8fce27d8925800cd7229ea00191bca4a949640336fa40160aca5e60a5fdb2939fd9894e25689458eb29b98e95a7c9a65a7491b3698919400ca56400616b295a1698c3ca4e91b4f23295a30d0ffc3fe3c8683f23b8d312a8ca5a0788aa1a0ec8ae32f683718fa7773518d918b1ca168b156eb07881de5ba66c78c8a6c5248c1e29dd8921a0cce1a9024aa32168aa1a0bc1ea2aa682b09f9aada09d7e23979839a08c6ce1ae9799a07d816397988542ac1e22968b52216900e2a88fc242a681b3018d91a05c4ee6f668132fca80f0288445a02c6ea1ab68072fd8d9120de53220d8445a00cc7a12467ff26c89ae17367fb9d68d559fdd01a24767f34a884919fbca7a8764c6b31a8df98c8cfc208281e20e28386280a3215c4d7124fd86be506673710a812e9cd67eb0c6848d92ee4ba19567e77ee84c67ca67e326b8d8d8fbc4128fb48ab2d088a920ec83a27967df07a93659f6ce5651e67d73e390318f8c1e28f88a0224967d303ba2b92a8cefa0828fce4038aa22474aab3908e4633d876697e83862aa8aba878901a24867cf2c1a1e1884cbb6806a2119f2caaa87847a337187a239363e722981e28f967c703d822597ecefa0828fce403a5f99f0c74690667bf1e0833e8bc67bb1cd9aa19ede1e686963f7286a3f5272c27a27262870b186d68a167b37f581c99ebda3a39167ab2fea0999e9c0662f584259e8c0a20ae679f302884d9e6cf823c9615b1eea235365c9e6365a1d5417d042417428f0a3a1599e5c2ce1db83899e4c4da3cc678f0cf827694b678b1d0a7559e1c85a21f678339085c2869677f2fe8bf6873677b02582ad9ddcfd23bf837d9dce1c689963cb229a3c99dbccc213b99517fcc2c67fc837d16ecd6e16e676b03280559d9c2c60b394299d8d55254d8816551675f4db934a2059359856c356856643323ca4319d6cb7a41c67572c5818a0db67535bb81e24be483720d89f19d3c17e0db487b21688799d2c0de07e49c320589c28bf63ab96a81bd235c8a68ea88d59d1c6da94b674320d99e99cfc7761db96bd24cc9322906723204a721914c1e2229a4520db61572948d520cf82821cfa1559c5c6c61b486da4fc49c39c589c19cec816270ca522c389c19cdcc7e124672f9cb97759cac1e2229a7299ccc4fe07047af37187ae393672f35498693a8ce723a8672b8e48389230ccba230645f229a45d9c9ca2639060ef29ca0ed5c4c6d61b297119c8c26e4b0671f29ca5aa9b3671b3718e415aec7761db96b99c5cfce3f867132e38bae361644f2dfa44d185df861859e91756dd5a7a09f4617c9d6d9c3cb8a2ea8d85218c46e2188c36251670b30d848d9c1cb9a2ea8dce06a6703120a0ae12466ff053a6fb03281f99bdc0aa8fe66f3211884281680922fb84919bbcd2639066eb1b586ca5c966e7028a6399b8c42a19a66db05381f99b5cb7e37366cf29ca0ee36592c19b2c89681388499aec40610385219adca122796313224a3119acca1a28786a59abcb822e78d85)) (q (ReplayFast.packedGroup 6 0x409df6a778e09040c4e276880aa12d8c0a20d886a33081027708476a759dea6f084ea3789dde315890240f9cfe3a580620be9e0d040c4e276880aa12d8c0a11185d220d886a02e8e9a73f80620be81023a28256775862e3824257095a19d3a6c4e276884b63028902382c4ea7774d5f82190712dec6461929cfe77d8b7a8324d5b2c8a5e12dec64a77d89be18b9dd639b9dd920dc4b61389da2330a9d66f0809a13a9ddea779df62f39c926c0883624086462fc8c0a77a9de621d89063e6903e2de8c55241c06a21d8826a1389b623182ba010a10520dc4b61389da2330a9d66f0809a13a9ddea779df62f39c926c09cfe0188d5e779a05a9e7890626d8836174862e7759dda0958d360be82863ad8ec28678e0a7708d5a11d9bc5357c06212d84e27688cc2a759bc202684ea777a9de77d8bce26f8d5e3e78e9a77682fa39b9e0e775887618b9dea2fca489357c06212d84e27688cc2a759bc202684ea777a9de77d8bce832887677a8bf21119dda174862e0be8d5e7755c931389da233084b6023847e77a8bbea759bc213a9ddea779df611c9dc27768c163788c4a40ba086a1d9c9208aa4418fec03206e5e3723181c5783c10204180b6084a4427245df3024a4716f2cb9e36452576f2818606292556f2d26205f93916efe6ae33c4c53314817e06195412decde277644031009e163799e35100cdde3759e0d01be9e6100880201b808e2de84c26c082226ef5bc73789de96efd29a6e9c18a4d64c534d5818a4a54b7ba798802100806e02380aa016a9e22ff84b66ee9ac22de9bca1928cf22e7a6ae3648dd231e89b6a7b9bbd2dee9e6200840201b808e6b080aa6ee84b6a788bfe2409b723498d2e6f19bbe3048dd631448032009ba612e9ba1200c4de1309da1100c40213984c277744036ec84be6e9406f12da9e298e85d2a79a9de18b806e6eb9bca6ea8d36100a05a8fe886a26d8c7e6ef8bc2378a9f231544036f2862e6ea8d361008bfe12d89026eb8cf26f29bba2f69b7226f88023269bc632185d234b9bbe3778c129d6406fa7884b698e8bfe240a9de1309df673f828a3269df201b89b626fa9d90a2c4b62ff8cf101bc4c2776862e775a9e22ff84b62409cfe77d85d20958d36100806e2ff84b633c8c86a7da05a77988022f68e6e41f818a0a28eb634b8b7a3049de9a7dc86a31f9dea2f08c123788c4ea7cd0324128d59a7bcbc621d88269f5e7d631569eb2e78cf1274c902192a9de364a882274a5dda79c4b607169e312da9d60719bc1a77c64a94c69db8fe9de5a75c4ee1309ded6f0dbc21319ba51c8c1261c869d30f1a179a73c3d6a5f63832a3a38191dcbe2209a47610869bfa6f9fd9978c0aa97869cb0fc83ea0b5a36986fc76e1b0a1bda55c2ce369878aa5569c7216892537dcdae37d69c309e89c5a6fcfd6a6ecfc28bf69b736ba38da69c3da809647b2c489c90a9c2a6a69629709da2960d84eab060a8be3aaa4793e2ce6a3e28829a6ccd7a9fb69af0218132a6ac03206f43672c4827a0d969a78c48df9a68cb160609ff9a67cdae8e7699b082a46589dca960d2488737ea2763118885a65c1220cb6993077a98f1e38385a62c26e890698703ba0f5914c33e060a451a60e8be3b6697f1d4a429a5ec4ee6d06977049832da5cca8e38162df0cfa2dd97cc8f297c68e3104840a1a7684f2f1a84d6d3c35238687b21ca506f3068c96159a8e12dbe0868159b4e2db906d814e0521164aaf3be8fce3bd8b3a21681ea2ab8929221e0c68fd826e03b88851fac7921fa696f0858301a5ac7668e3696705481bda58c5da7dc695f94495ada56c4121038731a55e5d60e341670598201944d60a35495fd8a2d37a944936d223e28a60540d722380d621967d309ba7d1a54cd1a90261831eaa1818cccdb68494d9b2168b3229a899a09e8b123c883023538ec63b48fee3eb8d9a8cca25d2a7c2ca6c982761cf8ec63b28fee3b78ab22a78369a53ceea3fe694b060a16da51cdb690869438bf8a5aa49cb06a495e4f9509ea21319e4d75bca560b1833e0a0a86a94b8606644508784ca269185dd6e4218615186c61a798693f17b85e57d1df46178860e7995f477a085f67d14e530348e51a4ec85a078a4c589acb1289a69370eda2ad861ca9686165831cf8b0a84e648f34aa91d314c0622f0887626f88269f58c51341c54e341636f0f2a5818b9c85a29ba36e3fe8de63a1a21d4b4cdb61a947f31e4a17e0b7a2da36d85b6923875288387f23818d7696f8c2a4b46193864a2e602282b9a4ccdb61e482de1a98a96883a2ea2faa4dda4bcd923806547216a5450ebcabe247415f1e983ba0b583a605783ada4ac2ba0cb6927406a1e19d6e75a3564abf2ce8fca3f48ff23bf8abda48e3462ed617f36da17da47e146384a409a46c5b61cc69173388bb5a44e04e365690f2c6a04e9b3690b2f98df906dc1a606d8055a41c58e3d08e7215d4e4f36b8e4d64dc9aa26b8ae22b999353e5cbda3e569032fb884d3e1e0563e14f97) (ReplayFast.packedGroup 6 0x29da0ee35e895e58a4a7709e82f205794ae58b96429358b5d27fc1822318ede7f0a2420d9873609b8276057968a58c8b1a35e8a75248cb160cf8b36229a3b65a0892227f8ef238a8ff54f1c15e26093c5730c33e596e98289054af0f787be1a853c7597821223194ae07194c606093c65965677770815d4f1c8c605793c60f59a4a2119bba257881659d53c7057895e4f154af9178fd23bf9cc25938fc63b78fca078885a52b833e7f083861cda4a952bc15e45c8b364e19a4aa4c94be52b899a2939cdf36982ce3fc5cc307891720578a861dfa7960e1833e52b9b6736da41d6baca6a8824deb0578dea26392dd37acdea596d64e160961d55ec7b699a557706083623b88ece1f882fd37acdea41de9ee4b74deb55e8dea0579a62084965a2609b6659e8a66945961e081957641d9aea4f180f67fc833e52e5aeb084965a6d9a5160579a6237a898259e957a299961e0819cc255dccf6084815e55d939e21681e603d89266ba8fca25d8d268d48faa55c9cde6d688ce9e15cc3596967a37a93d6728c1e221682c68efa21d59ec15e260965d596cdea0579a620f5895e55f8212977557b0579a62389917255ea9ee4b6967a0f59a4a25d89825a1895e59a884659688165ba8206728567b3899172a7b92da0579a6255e8dea26093d259682c68878ec60828fc28e89b6659e4847211a34a0c85b67257815d37acdea94554c30b3a4c54b1c1826d44deb0578dea0f5a93937ae9ee0579a623468206389917237a939e4f4925a41d8de634a897607193866d981824f04deb05789823469a62389917237a92da55e965a59e80f625d9e365304deb05789826988d1a38991723798dea1b2a1764b14553730853e1549f2d730dcf214e9cc14b1d2c693c69ef263815d977c20641d9c9558fe5de94c563729aa9ed4b1c2c658d963e4b1a9ef03da1f193cd57a93c939da78c40a10184855c8cb1289253cf2c581820cf93ce5c854ab52a87da77d569b0e6820545dc97659b51735a6815e2a1917645c8dae9238e05918da9e825e096918410b29388162168109a75cd4e89ec6c289e68bb0cf9091a16e0ee67a80a625da3119b4c2d656064b70cf9aa284c83815a4c33e0608da691a82ce1e28ef23bd8ede3daa6d27f085ea18086850cdc3361cc415f057969192ccd46a2e4aa30788aa28c8a859591cdb23178e05057c15e92da9d6908a3b231e9646642c96e8025647a75815e92d990a593a42236d96465a6965ea78a4b22c294c5a78e42228f8db6a78a1a192cc3ba2d494c655fa4b2403600b28f9fde04b8e8280269e3908a3b231e8db2194a89da75c15e642964e92da9d6a7896318e6c7968e669e31d487fe1a8a9db35ea3b1871e1c60c069d7057969292d990a4f5964e31e94c68f4964636d8e0629e86a2a36c7921fe63d38f4a011a13c7521ff68431e787ed8e6c3c21fe62cb022a3996c0c14e7f15a3b0f387fd370e046108415f5a48dc2057964e6c09a3a45c91769238df968ed692370815e5939b0245c91769239692370815e5939b0236ba69a4f58d4e6ab827a531415f1ef89b605786a268ea20655f5a3b68e92de85da2ca5915a3b1ef89b605786a24f58b0268e87fe1d987a61cd957ea1094c5057e176591917245d815e55fa2ca4b7a8471e6a8a98b2c2129458cf6346961e41d967e1e0a85d68ec7be1fea8aa1a84dc385da2ca593969245c9176a11957e1e9a84e8578dc268e8c6e10ea89d8b2d68a45c91766c08dae29ea2c9a13d63259194c62c2917245d815e4f58a6293de4f6804684759194c6a11a84e58ca8daa4ec79a1fe68db59387621ad873e780684f53196925a2a12aa1368475a29646a118a7e45c91768b394c65a4a84f5a58a5e9e7961da11c37a5a494c62c293d60f9a3fe58787361d48782a1a96319e7cb0a0cfa412407675b01aa84d901c3ce90165e33428cbd68acc463539a29960c9e6956cd7a0aa654700f80520bb81a994bca7a381647325f8cf1914c782a36627f0df900e27ea1e1867c81685b48470298845832c27695654ab0cf8a56a11507b58b907a52a60132989b2578dceaa59a562f09d962d783d69a396969577dcb12a105deb0cfa939779cb16914562f09e962d775c2ca03d8d99770c95e59f5da303d8ea9724c33e94b5bc789fa0816f0ca669755b035a48e625a55663359a1a541ec27e09d94bd412e1fa0c1503f0cfa5452a7ca6a2168a9d3e7c95e5984ec309da5813adc0b621d80fe95c8c5502ac4c602a4e9b23ca311382cde63154907026a9de1918905302d04a41e490707181ba23e80420ae82aa20dca7e873410339b9e3620a40ab7768e0a1389da202a9de62f4883621a810233084b6a759bc2026a9de77da48a2fc9dea3788c5640c8f8e2de9cfe2419b0204a812ea7889e20ac4b7b01fa0c9040cb7a191807e73f40ab20d886a1389da212d8c0a02a84461749dda0409b0211f847277a9dc22ef8c1613a8c4e777902ea77862e8218f5277d9dd634da011040ddda1389da202a84b6)))) (q (q (q (ReplayFast.packedGroup 6 0x3d827a6bd63a328fa4218dfc766919637707aa98d8dccb22653430709e830548bd1ea397925146ac27648b91a98cec7521fd631f0b1833e92b63070d4a36d8a3c79693a627f2c2833e078a5268f8a27d892c5ce1cc62430f6a081882cb0a89261f32169201838c27a74351570799155490ce5a49060471b0a21d810ce5a4945f2f4b0865267a5eb71eda10e0baa8dd7a4c46e6665d6b4038fc2a715d27a0b918959bd10e03d920148bc80609b827a59b922d595d65675a85e217d9d25794ca5a9e7563358c9e521309bdd7a1ca2e37f461b1799e361869f4578dc5e61819f45783e4129195dd71829df9770c98a4805da300b8052012803e8195cf32a5a42228fa405701d23e2c2914d4b1c1e24b15ac380983da4355abb25d920d693c98e43547230ed8721669c2d667e58ab3b7901292856973b7a7893f6c02e014804a00f8fda44890b244c912e0b286c2295a21e03d88163b4968f3eba7855a2c80600b805229e8b22960a1cd59fc976432491f03d891d59ec80600b80524b0a55a67a56770cfa1ca899567336d81a959bca7a35e89ed3fdcd7a3fd49c70f5802e0149a4e27182b9599cb1a66a565f05f9bb13fdca7e3fd565775a99a617785f27a441ab2cf8a8606a56530f587fd590cdb62d282ea06a563b0cfa5ce91956373228bd6331a0469a4563313784ba701562f329a69558ac75e0574f573d5a81e61f561f9dc83613d5cf5660655830b1963555fdc4a3799c7155cc24a07154cb5328dd63779e861379c3d532d4ca3799e921379c49532deb61379c71420cce642054c7301a83552fc7ee1ff823652ec39a9be54b70869ac152ccd3e9b58d8152bc2ba007a4994f6dbd612e9bfd4f5ca4e247c85a20588a69e1a28e24753cb25b806d4f1c6ba09d9d054f0d8aa5c3539f9969d7d4e1c48293984911c8c2d61c852e33f3a2fd4b7cafa238a3714b3e47aa708bda9fe517736d8de945ce2460d487ae386a04228ca91a1d8507736f85ca1a94ff70a889ed3e9c0a68c44f9f0a8a9b137aca8690749cb35ea0ed271c7521fa415f05796790dfc1c66ee415f057837e770492703d8a660b1a1f23799ca10dfc85a0df8a6637a815e27289c63e780f621f8fa23f0897658781e6249891e33f88a659c4f9f37a8fa6271837e0578e5a59394c64b783da8208f9e5a28b16229885a09ea9be6aea33e33da0e1271c9c641d4fa7057898e4b849c73fd89ca0df8a6637a815e271826e3e98a8a45c94ca2c58182a68a16e3ed80ee3f0832e917a6d145cc9ca0df8a660578e5a593a8c20f58afe0c894c603ba9493e9cff622989ca216837e29993862c58182a68a16e3ed8fc2087891d271c37e37a815e3e989c682091724f6939e39683ca5935173057a0820df8dea69283be5938e5a56049c73fd89ca216837e2998dea45d89c653291725a349c70df815e396964ea308afe531968a271a33aa6851773fd89ca216837e29993ca4e191736ae8182375a4593fdcff60574fa7272815e3e991763fdd1723fd51779178fc63ee8c5aa689fda52f4fa737a8fa653293da0cf965a45c4fa7057a0822c689ca0df8e5a45d964e917a8c23f1a37e4e149cb0df815e20489ca8208b1a4b0826e4b38fa6396964e0f6a8c24f093c64e19cc249653c705789ca820837e3e98e5a59393c20f688124b0826e2998f5e4b753c30f2957d3e9d2ce05789ca8208b1a37a94ca26392e23e9964e0f2a8c25609da24f652cf057881227292c209ba08237a917625d967145dd172216837e299815e396964e0f283da25d93c255ca3c24b349cb057917627294be205897652d517745c88165a25173057837e37a91720f5964e39689766145173057a2322c7966d272c15e27293ca2058ff725d93c1272d68a20589ca03d8f9d3e9c37e3748dea78349cb272837d3e7c15e4b7897a59b49cb09e8b122998f9e8978de637582fe85989c93e7cfa63ec8c5a3a1a305221cb1229aa31ea70437f0df9696057898e3e78ff6057a08225d898259b94c659792de5a296764f5888606091713fdc15e2638f9e0ef93d53e7d1760bc815e2a1897626093c65938ff61a88ad6257a19a52b94c60578a8625d898252c8f9e59492ce5999dd658e54b3057898259782f2057897626093c61a894b203d92dd52cc1c66b081824b754af9948c7a90583a14f1d66e531965e4b7968a03d827a1f8a37545dc15e25d898282083ca0f1895e59381c659b94c659792de59f8b160608a6a03da16e20499ea35e96321d8873e1b39c3545ccd4e2058a4e916437f5a5837e55f4ff7593815e2d7a8c21a8437f057837e45d4c03078a95529de5d63fc8ab25a0437f0df907527fcd7aa168df90dfd1722cd815e4f182c60df89fe078898252c8a6a216a72a8eda35a38b8ab23fc49ff057895e52e437f45c93c60b18922060833e23189fe3bc8eca91a837e91991721df964e0b18a7609b9aea0578982257965529dc21207182f20578a8629d9b722d594ae4b0a0ee300a6ca0879abd29dc15e2a18276) (ReplayFast.packedGroup 6 0x3609666247914e48888064b0826e25d89822718a6e43288a673090c642e885a07aa3928c749c70cf90ae59690f9221c98220199ea48a880667a914e48881aa24788862718b322668a52480885a4728da20b38fee3fc8fd63bda26291a91a6a739251221d2026ae880667a88c600b80520ab880648a8816221910e0f6a0e1432d0ca43e8f5e47d50b305f99cd40fc4c27c14a932a491fd0ebc2ce22981ea2168a660eb4d9b1b2a239247cd9a247923d221d10e435914e48a920e480966e21688162214d9b26381aa45b8d9a0d4903e28790b243799ae012803e26090e6080a36d439c02e00f813201281be43c91d644a90c285c91d1437c1aa810916e40f90db28fa39d42cca3e0e590b28e3a04140fd16e012803e40f87b27f8a36a0f1820140fd16e40f90b288091e942cc3ca47a503f81081a9366d16e2d281aa37482d6366903e2a2a2a29c1503f366916e690891e06a92424784d9b45b891e1eca12e48f491f247916d2c7cda20b28fed2c1c63a18f89f12a8c80600b80520aaa70e27b43aba7283a9247c1aa37499fe06a8e5649487960d4804a00fa2068e783c228f82020ec41ff16da4b906acaa276892462c1922236681fe24791f236ba9b6a1581aa1d98cf626082c2263912a4749dea430491f07f8b06491922285891520cf891e25d89824869206216a3b6436491f0b082ce59c91cd07fc91e07f8b562c141ff2c1891e00b804a2c790e606f803e2a881fe389922242c8cfe40f90ba4b1911942cd22242c9ca607881ea42e50b32e88b9a347491f36691ea4918b06488a9a6a30967a247936e44082c625d913a2489209247d2462c1a8c2a69922244190de42c8a5607890f644c8982247912d441cb064919ac20cf8b06a30922243d920ea2f81823b6836644350f725d8b05366d2462c1917636650db26390d940fc9764624d9b4918b064888d9a26091ae43d91ce36ba96aa1581aa33d917e0b0903e44950f725d91b226091ae26390be1df81e29178fd23bf91263f6c33e0e14d9b2c192224539fe63be8fce693898225d920e91792012a8caa248f8d9a4399246488802e0148a8659091160ef967a0ab915643d91062a19642488802e012897626081be3f6a99e201921a4b591aa65c5107a67911143dca8659083be455967a44190de44089762608b1243e90f60608816293966e85b510759e8a86590915e25d9105457ca86590915600b805259e82ae201804a45791ba25d898209e81be46ca56246b515f2a1964245582ca1b08da659e8b3200b804a00f897626081be04c915e482989247e515f0b286c23698b322668a568858ec687c8fed455d67a42f936e42b90b259f86c20b2898240090c5445cd9a43992462a196424889156472910e25d898280986c20b2a0824839202445900248a51172c78b1a43791072608fd9366d0e64918d9a201802e012803e25d898206f910643091d6474912a06091160ef90f259e813203d91de6b6511743091d6060880682091de6ee5107012803e080a305366caa2478879669090e6445a36a28f82c22878aa244f91064339246488a18a47f80f62648d9a5a29225445d0e6012803e08050e72638b0748f8aa349192222e88b9a2a89116439915e4589166a678d1e2c1904b85e823e8914b072c1a99e26292062968b9a00f91ce11b917a0eda1e2444904a454517ba678b062629206296919e878900e3f09a020749c8d412d1aa4125167a67a39a47c516344590e6389a39a48b515f457a99e486515f4888ba22e68e2639791d6347918a33f83c21e5a17a78c918a1e191b1439dda248892462a8911645790e6a0c922d439e162262916229691669f3900e404820a3f08ede68081ea45e919e44690e691aa8aa1e4917d45ec2c64469682919917a1d9a4e9459d21a2819189458d2062819185457c98a4888cf64599162a50915d459c98a45991f629692222e88b9a67e8e2634759fb4868dae3869d25459d166488568309da7ba8b7516733da9427705117491922243591164598cf6488a33676851672e88baa2e68b8a45ba8324948a0646551172a891664839a4244387962c1a2ee4058ece44591ca93a91a6804914d459d246a67922d455c2d6012803e5a051232a388a1445c04a00f916542ac7561fb4a0707a8cfe1e3a5262814aa325f90d6488924625f8b4e445912245599fa6bd9c062a8896e48190aa0b3a9464734aa36bd922225b8aa28cde27e4534aa338c8aa24805af74489da167ee1620fa51578e89222448915600f897e01281fe2e68ba267e8d1e729925233f9199455c1e24555683080a335448d9a6690922d445d10e491896e25f803e445804a4489167080a245448d2225a291164728a622d39c0687890163b39012316900e2cc802e014804a00f82ca459912244b899a216a99e3fb8da64545167298916609e9229459c2ca6ba91fa940a479445c97e2d39222701968a25b8a62878900e082802e01482ae2d383e200f813244582c65a090aa0cf912d445d15e4459166)) (q (ReplayFast.packedGroup 6 0x68fa8ea26f8f126878e961b88c2a2fb889e2ed852a638822213781064ee886a337a6f114ac41668b84e214a93b9227c09e3a646e368f8a262839a263808de250345af051842665782fa01e800267984166249a2e9e98f123a585ae63886e21d2c89e64b46e303b840a2b98ae24828cbe26b89aa26984929fc964116bd89268b841605d84f613cc52a057442726989b211782ba02984f2624842668f44f3687814663884162b88aca68b891213d88ce14a9625109c14626982b20bc8a2a28389b20ae808a0cc98ae0299a1e2f8845e63880721098f0e3dd85ae3c48e963a984f21d845af1ef8dde1b944f3232992e26984b608880fa041800e06488162d84147174860a18385da6579a3e681845e63889b28039ada687814662b445f025a891051d89268b8146689887613d93d9051cbeaa184003000814617f85da68486ea681414713c98e216b867668184121179aba051445f117992e00085ae19d9a061ba9a123c18f3e1f584da152858d16bc4f2638845e3c08f52821800216b98ae02e98961148c1a68d86e2152992d1b8c2321b8a22d16bc74a11584522dc801202f85ae64b9a061049ab91d2c54a64b91d21b8c39a66044f31178f0e3dd8f023d48002051905a13c9a3e1d2866e1f68dde1b8474b6608146000845e3c08f52416873610584f226c89ae6b09a06173866a02289a669344f3000845e3c08f520518f0e41684f26b09a063df9ada657835e1f687496b6c9a626c808a19082b96b0c7362ba8ae6168872d416da12660918a65786ea68186764165a1b26989be093936d462c9a626c808a69341471128416120413b269818e066813a05188ce462992e2d8c23e4db467f67e995d117c45e2698b61000c44a2698a2628a86ae6b680023c78f0619f8b632f88bd66879a2e21498e2137a6a119fc0023c78f062898a2a11286ae6b6845f109805a019807a62b995e6aa9981000ca2628a844a1ab9ada686867e2699ac23d48f02000a2f61179a262d884260208066687a65662b4003269800202e8426a3998ae2f89a269959a1d6b6c5d2176a7fe6815ac3686867e6b085461155ac36b09a12686867e2dc9ada68185ae0049af16b6cc166899a1a8399a3619f8a2628a844a1ab89ae26c8412173863218d995e68f8d22a3a9a2e3c48f9a6b69af315184516b6c9a602f80ba64b98ae9959aba68798e2233907d6b0caea2b987361ca5abb02189aa26c814e9da5aab26989b2693c31a0ab59fb26989b29de58b765982fa62d59ef283a661674c4be71559cf12d84ea1319c022409b79654e76e65484c27c359af66b84de13b84c279659af66a9be612e9c1166ac4c61389bcd661c4de13b99d165cc60ea5858932fda8615a2c03e01281f93d5cdd23d5966e39598115a0c6161ba965559fca4e88a567359b98154b5d2d6381493f2d08a2224f8af959bcf56599ce5e3969879540d77a396977d185c6165409aaa74a860e764565b5f88816602461b3969565179c61a7d185e5186e93e18656432fa8d8d540c6166aa85fe1819d35505c42243e9fa54f6c8ce44052d736d8dae1ee52c71c69985490d3da13784c2792522776c87ca76a52230d4a47d486e752077a7dd483c876209520b053823224e80de0804f9701f8f95481cb1275b51ff01aa885208c06a20851030209101232c05e232410b2c381093d7ca6a3d74e17385a5e147ec08291d51f7295a9c147cca72a4344d7078a85d0ffc4d60ff414b1318149477c23297c51d308aa6fd473ca5691e4b7b2f68b79470cd3ea2d48c32c2a8a105bc16e2304cbb05b8cb946ecb2280051af25981a946ac58215f964d467c1aa8945197386a781464ca6e9d1518b2c3a33d0ffcc8e0ff51872c6a71d45fc64602882a945ee1327f0516736c8c2a9a651632df8b9636c8c66457e52e36451572e4846d44ecb0a78351331d0a74d44bc0869105127505827a540511b387a401445df8614c815d444c086055824606e51071f4a0a5440cbe2962842143ecbd67f2414b14f814a632483b2c8883943dde8a13b9bd543ccca683e50e72e09bc9437db7674c84ee05750cb6e09b9e1789b7d42ecbd69a450af28a8af9428d0a2153854a6db50a36fd855a6d54ff317c9dd5366c4fa1944d83772854e78a4aa37f88a3e877491f049a0f507fc2ba01582da42841ab06a8dd207f99fe2474a9307a87760e1491f48f81fe26391ea435888716091991c7c7522e88baa0128b8a1e4a4d616d99aa1c78d8216d92ca12c41ff06a8886633a51633da17607f891e453833e4888aa2470919207a901e3be8fcea718a912a8c1aa22198ce9458cf61e6a17607f914e247837a4888ba22ea804a2e68b8a00fa27e4729196435820e07a87820f39c9d07fc886247914e06a8dd207f98ce8578a1a2a887528ff98cd07fc1fe3fc8d9a4434ff385d98cd366d22a36691c907fc02e01482ae3748baa67b910e48f81fe48aa3ce47241ff1d481fd271c42a6bc488706a8dd22ea8b8a2218d828908baa2e281aa3748886) (ReplayFast.packedGroup 6 0x18d8ae00099b2064825665780626388476065425726989b202886460ae419767980ba017822206482fa03e8e8a065827268185de095427326b89b22898a2aa0285cd065c19200099b2174862e0959a05018c00266c8bf262b81922898a2a283809a14484462408476174862e657832e67986aa68180620be825602e86763a28f6e4ef80fa16186dd064c00266c8192065863a0a141970bd8192684800266c819668b84ea68287d610a964d065c00266c82f60649a122898a2a68287d6065863e681827211c99e61aa86765e6427365782f66849a0a1f58a2a28398ae0cb82fa51041976849a0a1f58272269885268782f66578a2a2839a3e06589be2f6943a0cb827206485d200099b21019aba11f847264b9a266798de204f8d5e35842f7657800266c81920a1863e68f87be06582f668789be09c84062698a2a28394660cba1020ee83ce6ae95fe4db992e07796f50bdc00266c819218f9a3e09c85d268489a69bd88522319a2e13a8bce334988e4144197682800266c89a60be98ae0659a1e0adc8963af419768f800266c819268482b668b84ea06542b700099b209c82fa62b998209082f206485d214688fe11fa352689886a3788f950a1cae62ba872d09cda1263884e6064800266c819710a815d064c00266c89a626ca7a268489b226b8ae62ba872e173866e1ca87921a399e606498e268287d665786020d794ed064da0a1f5800266c84069489a2e13a819211f9aba689992e305854a81d419300099b20269a0a1f589a626c98ae06482b665782fa18093f5064c9a626c8a2a283a929051c9a62888a0e22888f29bd413f305a875024c0929ea413b1538c21029c9a604e407b3d59671004c87647f4003682841600099e610281460049a121f584da01e8c2a0298f0e3c18f763cf8192162819664b855a68d813e26b89aa2f9a481065da121f589a682b866e11e86de62b82f20be995e66099fa14886a1064c19664b80de68487d60644197087847a62b419330a846e11e866e62b86de08882f20be867e63840a70049a121368146106841e0298bd668b407b0049a12136841601e813f149815d01ec07a66040a7269808201c9a1e21498e101ec07a62b81460049a121369a262f2841e3c5900a41580a62258195029c07a62b801268484da689841668780a6148815d029c00267980d2051801268484da2f2841e3c38f7602182426aa995e029886a04c82f216b40a7051801268484da2f2841e3c48f9a00099e610289ae26aa7922de9a3668f8c36921407b10580ee124401721d97dd004d9820048016090807a12d84e207188fe68b407b462995e01e800267981461068f1640280a6382847a68940a7462995e01e81461068f0e3dd800267980d2021824221a813211e82f21b8401700484160298016124413b21a887690c9a1d029c4e20299a2d005d8ae019814600099e61068f123e68e96005813664b89aa26c840a037814e01580966578c2a0299a2e2f591de4829a1e64d88262fa89be68f413702d821e03f401762b8066051841a3c48e9600099e6005995e67e82f20299a2e58d9a364828749005d8ae00099e60fd8a2a283826e0be832e2279a1e005821e64b920a68d80a658d9a2d029c51e23f9571005c24a269936e49688161d7926225d83f1004c3f6051800267989a66388072137841a3c08f123d48ea63a5813611e98ae088827221a80126878beea40884202988c665781920be800e03e401301c81461068f123a58f9a3a98f0e3ae8f023d483f600582fa03e800e00481922058285005c7366228996657813a193863268f9a06005906a34b9a2d005c86e21c89ba2058192003801604f80faa3b836a0bd867aa534273088a88a04180fe64b82fa004995e193863268f9a06a3b866e82b4137638807205184de1068f0e3dd9a2604d85ad065c092269a4268d2884e68f88c62fe8de268ba6723124137689841612482f26388002679840a2ba8ae226a89b203481360659a1e024805605c8236225a3a5065cbca638807205184de1068f123e689a647e882a21a88c6093936e060a76104dd18a65782f22f2807205184de1068f164028f123a98f023d483f600099e609e827282f992e08d81360249a1e26f9a3e18d9a060659a363048c4a1b285a5065ca2628a83761a9839a8fa413701c8146137841a3c48ea682f992e00099e6034840a26a89b2015a3a604d886a0658f3268d88963499a1e2339a2d0fdc14600099e62698a262838426657852a62b88ca11e9a260fd9a3e3808de25da827a53e43f7109995e01e88ca66081461058002679852a62b847a689a8e63c48f9a3c08bca0bc80d210283f626a89a626c989268b84e22d880866ae8242015a3de64b907a04d886a0698b729a788266874b7309e827249e895653d81da4478e692d8d89213c48cb14a98ae00099e611e8426657807a0519a26a398f0e3dd86e368985af37987e21b9452b109995e0518002679840a26b89aa2698a2a28380ee0be832e50185ae))) (q (q (ReplayFast.packedGroup 6 0x68dc5da178a619477d1de6dd5a2f6f484ee79d5a1b686a60d689c3ce9035a1f982a605681deba681a60d686d3fa1779069684d24217685e25015a0b17793f9681c5e24fe59fb71d85fa70b59e70929dad072c01e00c81c9674c0ba305a57566ec2421ff59b32f08dd61b759837c9855a72f4eb701a8eb5657e0b616659376c79f2664bc13a7b0592b6b49c5a04e9bf1649c24a1ff58ff05798e3793a54212f84ea79657975e5815d5f0d7c213984ea71057c370d84ee7df570734c906612156073188bb5557c2c64738fd61fb820a8df54735f09706581986e51c955e0cf878269c91cd59fcb0e59f58c729ba78d62bd8ae7a084ba7c158af12f84da792589700a804e0aba3ed3bbceee3f6588f6239c5e1309f29623c4e612f9c19622d88a68584e6639588b13084be63f57975e5988a13099d1622d7967c884e6704579713a84ee1319c01094e522094a6394f4c04200981c941ad06a12e93d15dac54a7b05753200815d094c08e094568700d801e0ae43730a08b120dca26159cde621389f4959ac0960269655590c0aa59080aa77b564312e9db9589c08e11fa53237e561f5879d427c485fa7bb561f5879d561779f01587c6121789d3d53ec5e253ddc1a13b9f3d52bc4c21319b95518e63a654540f286a1cd4fed7964fe54076fb84c279753fb79284c67a253d341a84c674c44f713d93d2636539f138a65a99d939d4f6c4e270b85da71053d31389a521769a6d13dd92a13d84ee67544f717684f669453bf04b8c8212453bb2a58d4e88353af010802606e52a3008a61149ec156841526317899b9496c31a488c08a0aa51ff13b9e89477c4c2747518b18884ba750517b2fc8901447d11e7ab84ba7cc511f131a59541fcc06922507b2059a6541add521389d1d416c6d609d8a6e587505371984e26f74f9b2dfa35d3e5c75605744d3134875690a44d3057879a38684b63e59e2e3e684062ff84d2329a7ae01284b1134cf9a1e68f9678b84b677890526ed84d2786a15e945875297f50531e6a33a9484f9b1e69db23e684ba7784f9b1e69db23e59e2e65084de6ed4f971e680aa12d84e213b84ea76c9bb678681561d484b22e0a4893e0cdaea5c4f6f45ea4693d5ce1a9eb4f370f38126a2584822fc848d3cce8ae52b4f1b0b391393c3e6160c843a71e583a53aec4b232e835a2be4e9b0cfa1113a2ca267d44e6f2a38dae83a4e6b2898cae87d4e0b1e5a339363d2a237e4d630ef9925357c73e0a0a26a33bdffe7f64cdf1ec9221308c0ca24e823a2fbc16208048ab2c888a90e7ca7a29040db036839d145cbfe14589012dec4c6087853e0528b7381885912d8c6be4eb4acb910801e96949fb3b689faa664a2b007a39526eca9659149ab11986ad265c28209d9439244c0228d846b384586b1232c80a06a91ae5a28d1a25148a39409aad21cc27e54748531b5827e3549d81213cbee2faa1cd0e1e5260e1482b89f88273469855208e8e247147d70b18a6244e474b2c28b511b8c3da1ff46df02f8c16152a0511a3cc0687b467f77997ad19ec2764644647148862f94f815d169c526793815d162c432148852633b81bd14aca9688344570e6823e0fa41931538191109c55a164441f13984ee6a241971538195106cbd20d743f7142815d0d7cc8a3c642f73799a690adc75201e428713e815d09cc21a99e42571d6815d01fcc122f0807d065c676064cc1a115414732580623048f363e08d01040cae69c940a7145815d01fcde2312406315098c5000c00266c806211f800266c8192018814668f81020299a1e01f8196191995e686998101fc00266c81920519a3e6899a0a3788a0e2898e0201f98e20299a1e2b88aca2ff9a2e24484ee233843259a419700099b206480620519a3e6899a0a3788a0e2898e0201f98e20299a1e0238ae22b28446145847268b891209c88ce68185e25d4414726b89a62898a0e301864a065410300099b226b89a62898a0e040814668f8c06065ce0636341470299a1e0189982462995e26f8d4e0409a262698a262839a0a3808195040c062064807e6389982462995e0299a1e01d9a262f1800266c89a62898a0e192862e68f9a0a3809a0626f8de239b907e10a81865a1407f68980a66878bc600099b2018808e0648512a779a3e095864618b8146682995e681821226f807e040425700099b2018808e0648512a779a3e0299a1e68989a62898a0e117995e6828e0226f81971848de25da414700099b2018808e0648512a779a3e0299a1e269864665789be091936d029c00266c806226982b5018da0a62b819200099b228a8a0e095995e0cb82fa0189a260658286638809a1448146029a9de4fe861268f428700099b226982869bd896e3af428762b82220658062689800266c8192095995e0be8a0e28a832e2889a1e228882221d88ce4fe9a2e184989268f41970189a2662b800266c8192095995e0be8a0e28a832e2698a261929a3e3808de251889be10a9a1e4f4a6f63af814663888ee13b9a2d) (ReplayFast.packedGroup 6 0xb286c240042bf0af873e5ea96e65db931e170895e25da1764c29616271530b4ad858256542bf5ea82be170930a16096a95eac98e5dbd76e5ea85c21ef97a3160a8f55dbc2be17087be77a976e582977aa3d833e1cfa26a2598eda08297a177ac2be1709dea582977a58597c577ae9365b95dd7229a64d0afd6e684f82bd770c96661757ab17093795e8ca9261751330cf9fe684c91310afc2be1709db10afc98e0af531f0efa2ad271d7aa4c79de65e842bf77085c227197c6582833e0b3876e0af49c717089b65b98e1a8aba9361ec83527d389c5770c5c261e561b5f1876a5c252db2df8c6ea2749c727192da160858658652db4bd857a4b65d930a6a9955b9e17617094761709d9217096e643683c676cd70a1609379764d60a86f97c55b9c5c251d96e61709d921d994aa5825d931ef83e61f89d915b9cb461ef8e1a0d4a39e6db90da63f8a260fc89b625f96e5764c7d27815d6f2c4a21685991f575ac0ca2fb5d270fc90d9704c75a6d35b6f1ec9ff563fe39e1ec8a3e8da58571ec83521cc55a32f186dd170e84a170544b23888fa2be540b1f89e014fcc52663f53df66b84f1170c5c24e9ce1a9028a8634aa2bd1edcc0e8cb45c317087b685da9b61d994aa36ba18a51293de1cf93a54f7d40a4f7a79e4fc53a736ba18a512a9b61d994aa0cfa3b2353909a50447b7170a9b64e987b61ef83e64ec89b60ac827a1f89d054e9c5c2a67866326d82b21ef83e619893a64e882821ad9d05198c27a74186ce1b095a1170d8561708d4e0de89b6a0c8d0a3449a2a86d98961cda8ba44245c30de89b61709a2a198a4ed68ac80e232587309e9aad198c41200a804e10182ae1985857a0c8d1a06a8dae8e78d123428c7a37e916a86d49fb0cfa26a27e909960bd30e5859321600e1ee902576f386a10d5b9cb2625055bb1cf977519ee1b6446a64a2ed41af61c946620a96e66009b6e60b895e5bda17656e8a6e1b695fe61597b60cf81ae0b1919219e81ea3688ef609b976e7fc902a3da80ee1a1868a15e85a21129a2a0575bbb263936d56ec76a1dd95b96dbd872600882a5b9982e43683c66d4d36e619c5825bd5557555986568ac75a10a848a68a86656bccb3229ba54a2168ec63f0a5d22c75adb1b3a78d60bce5a61d580320a98095b9d55661a558f55598013ecc7b20ea47431d0815d3b5ced63ec482b20a9551248c8b632f482b20a9ada69095fd20ad58e6b69c12611982e20a9af24dba1625ed82ce0cf98462c5987624896f66159bce5b95af360b97b60cf83ce1ff87fa1cd87561d9815e8bca1329d5482b6b6958e60b9af29459b6e33d84d20f3882960be9326ee558f6b69a4261a83d6257898e57f87fe4db9ada6908206704984606087361d5958e07181de6d4433331e842aa2742db0b683315b9c95660b558f5639de65b95adb55494666b69d2674cc7960f287f9749dd326b68982704936e611982e03d895e7495d332639ad9749d8563aa95fd72cc01ea6a54c321681ea5305ca72579de66155adb554946670498462c9986a6b687963a2a39a4db8182a3390164088ece3ac9ca65eda01293a976d729daf2891a18e074a7c660b5adb61a9ada29895fe0b19b6e44e5adb6b69869723ce1a8c55c6737e8daa3645c1b078885a9155c1325d88c61a89869701dd6a1d2482b20a936d6fdc3e21ff5be71e983e11a8c6a25545bcf927a991382ccd6a4549c71d6842a87484860c689c51a8c6a23829bce5555bdf1cf976d6f3e84a9f25bcb07aa5256edc94606a4e0b61186a26ed8e0a6eee1766bc5bb7a4c8e0b6908e0a6bca51633d8d1a57f9b6e13483ce4db84d66155b6f5ed87825bd4e0b85898766908b0a5ed95fe91a820a4038b5225b982d1a8d5521a88e0a6d5db56389a7c96bdc2761b39d711a8ce0a1a89af56d5e17661d46a385e83c24db87be93487561a8857e5bd5af738294666b6c79293a9ad96bcd87639598716b6e1761e498762c295fe5db96f61e3a4caa1a4e0b382984506bc2c61dda465068c1a206b57bb57fa7be5bd4e0b2d38e0a5ee83e69f2a99e5555ac31d5a66d5eece0a5ed9552519a3d25db875293e8b4e25f83e15dce66e6d353c73b3a0113b0e1f68624e0b3b08e0a436a7c9382cec23828ec25dc82b288193c55dcd7b61e58e0a55494660ac976e09d9d0a1e196f551ac17e0d84ec33b0946651a955761c8e62602546b9f2a9b61d995fe1f595513b0dac23b0a97e61d4ec361da93a519980a57f97b65548ec25db53c751a97ba55593c65dc5ac338995fe9d9a7ca94797b655494669198ef63b3a012a13976d436d0da7f84e8b3868e893d7c2763d75abb7fb83093a2c3522d287b28e78e8a7fd5aab2a1a2b51a6c16e4b146971a5869a8254a2300889129b3499705b8af924fca8a0ef82d60c941670388a222be893e059487326588724e35a7337e807969bce5e5df5a6b9f29801694c53614f9cb1693cc7a01e5a3f68f84da1379c5d68fdeaa1399bed373cd3e3735a3768d9a2e1389971)) (q (ReplayFast.packedGroup 6 0x4c8930e4d9934a3698a9d21fc5824fb4347a2b9fe90d0e99e0d083be820936e16096f90d0e99e51e8d5624aa99e25d898225798520d0983a2c5977e1cf827605e434335ea0ee0a999e905ec0f655d8a6a03d975a485921261086ce21682fe8aa8ec63b28ed22ae83460d08fc23b78fae8d3836221f8882076817a2f18f89357d85260e98622c5818203d8a6a85b4d57a679875059c3522d28165256c95a07d96e52a9cd7a2a94ab79918e01059cdb60594aa73e782a23fda0f69918df927ee11627dc9a646e8b22806a921256c1f624aa99e48e492ba67937d215cdb287da01a8d141f7263885607d8e5e1c8946d246c97e23041f72158e5e096885627e95ba2718b4a24682ea89181f207d8a7a2698db6290a18e3098865246ce263d482ca1b087725dd970209d897e612891a2ad8e2a2a98eda3b88f663f08ecea1b9b2615289f629a892a60c895a616491b2629832246a59927ec25a215a9da271ce261ef89639f29869215c98ea67897e09687be2588722620985229e89a62d2947a29889c636d82ea8918a4207481f62159862a49a325271d88251ea9da69ba3d23d4426b09a8055258e7ca61b426b0a4826924fc73e5df42bf2c49309096c2be0969db11f0c95260d43d333a815d0afc98e0af429b060a30d043c1f20f482d60d3896206a810e015829a24f44672339355118c7e27dd42bf0af825a113c7be59b425b113825a11984621f0897626389c61df8d561cf89fa353852a1cf833e89a8eda3f0820a585982e5e9a3e635797ae254979d355c9c635591765c94d572638da67f982ce4c389825d38a4e975895e5d849c756b873e0a0898e25d95ea4ae818233b898257847c3119844e09684621de8e5e1df95ba1f08d565dd47c36e69775118c25a119844e11887c245d8b122a5964625d898e0cc815e271932241cc5825af49c70cf9fe644c8ef25a593591f0c976260898e26d92ba57a95e2060881645d95be1dc8a965918976260898e1ef8c7a8ec92d691283320719c61118c25a418844e1ef87c2652846110fc29a10f86551f0c4660af844e096907227187be0fa87be1ee87c1271c25a113846641c89c61d050731de8b1239787be5ef8c6b84e826e41c49c731e89c5119c25a0af844e11946a71bb86f61a9446744991761199126583833e620977e292873e4ee909919ec1268ae44674499176449906265287be118c2de36d85b61aa828e44d8a9631e9d92118846631a8e0282c805619e864e35d84ae8075127449898e4b2526b87da6bd324cc921db96c1449d60e1ef98825f29fe63bc8c5a908a3b228f8d4ea328c6941ce3a231aca96a5d83ea86849c704998d1210cdb236a90811f1e44a31a88411dece5e580466309e87c5096c44e0af8662271825a3978779096c2be11386622718e5e0af844e19889c609682be113866251c89c71ef82120f789b641c935e2719881198c44e0af866239787be2d383e626d907341c82b2449947a74186ce69b507341c926a51e94aa58345b31d685b149ac5b636d8c7a1d9a6b238150732d3a3b251ea9d63d4466311382be49a95921de825b26d82b211382be1ef87ba2ca825a260a3b2353907289e9af65c9425b198825a6e6d6165ef55930af844e49a94721ded1761dea50251b91ce3f5820a95396011dec77a1df959151cc5d2113825a2a189828ec964635383321d09072a2ea27a56f4b2b1de8b29096c25a5ef526b49a935f45d988149ac9b68ec8d4e51c85c325d8982263926a170935d642c18233b523331e9909358c18a4d4444f11389b648c8d620b583be8898ad60e8895e26397ab3cca42d358c3bea518a9635896468ec864e50283321d0576f616894e612523348c82be4b296e739795874dc92cf16097014b2d37e48ec5825c352331c8844d427d8523979849041cc5695c8105383ce326e649c725d8982271444f383909e1134cef33b8361427c98241cc98e25da3b23539452499944e0608a4e205a45a2579459383c44e45d827a113898e25d8b128ec8d4e89e91ce3f88fae5e98982295a50a5e78f22205a355271c9c65f245c34c985c24d3444f0af90721138e0e38d89b60ac827a3d48e5e1ea97765c086ce1de9d71383c9b60ac947a5f2977e1ea8e0d113d0720af909e397946e5dd844e5c0509f2c4947a29583063b39016878988141ce1820af8f520af85d241c8e5e096d702096946d41cd47a940a279096d23a48c82593d4d7ca39797bd38dce5e51b4bdb23881c5059e2460598a41113c6ce1cf827a1de8da60c182ca3b18eca3d9909e3b7a86e2a9a57d096c77a36983061b0a27a0b28ec63b28ece75b8f664278c5a2f6a86e1a1844e0964e0f1f49af5355d3ba27e4c931dd876a5704b2b1ef87722ca95851f3c03211b47c752a87c60cf8b120da8ee23b38a5642587ce89945b310a92ca8288655096cd362958b362c4899a4b38d56383907238d8f5232485b20968ac1449c282449530b8549fd9400c46612149c7614947a17098390c1ca560c145c3) (ReplayFast.packedGroup 6 0x8ea417b0468e5a1f7863205e83be58388264df8976257985277998610b9dfd68ea417b0468e5a1ef9bc619f86322c68a7204683c64df817a36797ca0b28976260895e614983a357986203da54a2048b328b98eca2798ab23b7a98905ec6320f1937e494867e05e85ba35f82e667a881220c895e357467f04686321ac45bb0d48b1a29c8b3e26985b60ba87aaa38867e38785b91acce5a51e417b1ef9bc60f1897618c89b60468dd25408e5a260873e51e937e614895e60e82762c5817919fc86637286b118ccb1a29c8976257898206a867e18c89ea0a88d7e35ba912365802a869a0dea15467f2638982257897618c83be85d811a24688829cf921a19f8fda1cf8efa5d397625d58fce680467f046867e36893ce7f982ce60f9bc2607467f56f867e5e9491b4ae93224d693664d2a73e4868da20b3885a2998abe680463325789760468dd21ef86326f147af396811918cc9a62cf8b1a1eb83523868afa1ec816e18ca5b661548d38c09f2d1ebc352386a24625087ad1cac2ce87f9fe518ccb1a2698b3e2be816e1cc86321ca48cb5ba959607995f11a8ce8a6f1463318c863683b42e735fa741046c03a5c2811a160898e0b9434f33fa4a50b9c03a4de411b00e87be046825b85d807907dcd0e12a8921046c11a00e9665046c11a00e87be232411b0b9825a00e86a204681f60d3803a0cf8b0a1efa8f67759dc10d3c03a2c297c661389727f9a49e60d41f700e9609046ca7e2d282d60d483b6a4d834e07da70639f811a492a23d096c03a09687be55548cb5e893790b9c2e600e844d0b9e1760b9803a1a8961a23242e723483aa1ef803a58682e50ead0da08f98fd0b9c3f238687b20d483aa2a89fe27d38d1a0b99dce2fb853677848d300e87bea3d48cb58287d651d476fa56848e31b96051c9e2229bb46a300e98790cac80a2039bb507dc2d60ed8329038cdae2a98d661a8403b09680e207d8a8600e87266d9876e232877e257898e2a187be31e92d6081921a1f89cd9232c98e4ae888316095991deccc2234476f1db895e0d0898e25d87bea12893e32482061ee877a22093ce77997b1220c5825b8477b4c993124bf936a1ad81ea736476f257834226382061efa84a57092be56c95fa1ee959e1da86b60799cd91c9c98e6d4403b2a19b6600e8e261ef8a868a08ad62b49bc62ca95fe1ee97b6519a7665ee8da61b08ef63da8686168876e1cd87251dbc33e25d98463db9bb900ec7be2a1a2822b58ad26f1891a1db9b6600e476f1cd9bde64e987648a8d7635a86a3869a83100ec7be6f1987624688821ef8a868a08ad22b39bc61db8976611895e1a888ca9028cf63428d1200e89820cf877a50894464fa94c2515403b86d803a102804610391b643f921e463820e1b081ea6949cb9246ca861ef9bc689b9875220c7be6f195fd219e01a0cd8bb5209cb1aa34477b0cfa29aa1a8efa5d292e25d7476f2bf8b162d7a29e61146a31d9a9b507dc25a07d8a221a887be6d546a328898690bfce5e4df41f707d80e2096877a21995862c282fe1cf9bde46991a25c99fe6082900e2d4974e69b8daea0c882639b42ff5618b0a21982fe1efa84a31a8f510bfc6a221982fe2c28e5e22097ca24f9a6e51e876ea1a4883a6d891a1d991a222091090bfd3720bf8f5246f89190bfd5ba7f98ef23bd8ede3b3946e1b0977609d836208882fd246ca7a2d18daea0ca26e9518825219c6a25808a7a397960e768916a8b348272a996611a8dbde1a895fd1dec0e21ef81f60fa825a1de86ce6d4477b1de886638988262718a7a35e8e5e9d9833e1df83823bd8f6a3b38e261cd87be4dc946e5ef86c2369a21e1a1983216889e2612963a09ba15a8754867219a7666d4a12a51e97ca6208a621db91391dec77aa7686a11dec77a21986a22468b0a25697ca4dfa13a4f3826ea6c9851256cd7a29e89a64188dae9518aa6465803a01382ee4678d1a9028e4e2b48766875826e425a13a43a491b84a98811a8d36e61a86a24f397b5219d5fe5838d7a29e906236ba5462a9916a46546cf2a58d7a0a88f9e3fd83228318ab507dc1f62888a9e03881f625686ce2198f8a28f891e09b8d562464f8b03881f6256a4221b34e7b1128e79246cf52246a139355c73e69b95b932fccbea0e8ace89ca1d52a9ca7a35ca6492a7c0e207d88665808e5e038960d1b3c8662a78aa63978aa624f947a2989a6e09d86ce9dc9aa12a9d88251b877e56e9776a1a9ada2308a6a25b98312a7c8662094a2329e9b65209c826580434335e8341256e9da07d486785da84aa0c8d1234691ae36b8b4629e89a689b8d6635ca1a600e804e0bb8a42862886524ac29e20e48831cfa86921fc766a1a4827397960d0d0e25a2a941f7038825a1ef986a2c2a7ca1a8a83257f96f607d8825080e1b68ec41f70cf9dd5038c25a07d895a6d48b1a8899b520d089fe25d8982257887e36d82ea891a02a0388a22080487f220907224a887e3698b3616096ee2a796d924ac5825ab48832cd9266))))) (q (q (ReplayFast.packedGroup 5 0xc185b20e0836a341830604396ba043811a56e87424dc97be10a812636886c60b39fe639e848116cc10e84f95b90dac36a11385b284f830516cc36a3418306043811a0e096ba4dc97025ef857a36886c60b39fe60578ef610a81263daa586120436b341810e16c83824dc833e0c1810e5dd9702271986a29f867a09b897e230836a3b689660828a9261645b30c18382046810e16c803a1ef96ba5ef8da20b39fe63bda8f64dc8f6a1a2844a15389666168aae358c1261234aaf3bd902a31f8d5e60c8dda2ab4d5f3118c7e37b8a6660c438304383825804d0704392cd340cc9602e8c1a1598b33116a79a340488398b9c5120cc9ea0538ffe12047af05f8d611b4c1c62c8969d0e0c95a0e0466310a8485189c10e62045c3043803a1ef825916cc6d21b1971d0e0c30616c810ea4d838116cc10e561444f043838300e844d0c1c10e0468e6251b42bf2c48b16611417b09e82bd043c11a396898e04688820c1810e357817a2c48a52189930e4bea13e1dd932236886c67f9872a3bc85a2316857a16c815d043c6260c18882043931e367410f4df960e493977e04390a50c1c11a05e8a5226683062ce833e198947a85d895e9cfa76650a945a0e08da23bf8ffa21689825134307220817a266811a34185c225787ae0f193b256f95f60c18b323b18832216898a57847af1eb92b9170c8821708179341cd0685da9d258343c70f190d9043c28e043488322085821f7895e5bb897677996dd220d23a1eb888133fce1a8e79b6e63fa1761ec83527048dba3428376308876d1ebd0da25d8b563a2473f1d6908210a84a6149417b05e9bba05e9865189c17a18989c6263936e05e8626271873e25d9ca661146271eb8cfe1898d9633f8d9f26392b9365d31e357c98e4df4d570aca505341e1764df4cff0468e5a25d86261cf811a33fa81606098524c795e933fc17a57f817a4c79875189c11a1b4873e05e803a06b8a522c482823548f6218985a210585d20ac8d8a5954c938f292c131ae2ca47c4b5f29c8b1a96a81be24491852cac33e8ed4b1f3068d052adc4ee66a4ab32f1920d2a9ce1a6154aa314192792a7ce1e5ad49eb08a912d142c50a43c49e718fa641274cb1247d49c7855811925cc82a547492b29f8929256ce62046403b374803924fcd123428d1a06a8bb51eac7aa45c491b05894bd241c54aa41483329b8b1d209cc0627446b3144890519fcbf66ef417b05ea08118cdae208794b514ccb1a29c85321498156) (ReplayFast.packedGroup 2 0x46810e00e87be1138e62a3ea8f616c875a0c1810e5ef82ca0468da21da86da10a8cfe580833e7f9872a4648ef6168826e40a8ece3da86660c2868a35380ee1128d5e12245b304397be1da92360c1811a29b97766b696021ec8f560e0c4324b6436b1da86850c1c95a0468e5a189836a)) (ReplayFast.packedGroup 1 0x113c756934436b36f85ca8b0411b3549885043c4de7a0403b046815e043803a1ef857aa3d430b37289a90c1cda20b28369046c5c2)))
set_option maxRecDepth 524288 in
private def tab0 : List (Nat × Nat) := [(0,55399466),(2,58550957),(4,3699591022661129),(5,2291005908501770043401),(6,276136600307031751799606276),(14,33309),(24,20493313791498),(27,14041632284717),(30,34156429504),(31,24754744250937),(36,16315023723145),(41,31859231276),(42,22859012653),(53,30924181129),(54,13145724755594),(56,8989158971638946),(64,66968787),(65,4229349865693193),(66,4088545417140809),(67,6625940014651917),(68,6836920374334601),(70,8953889882942005),(71,2180902050222632630281),(77,18151609471492),(78,39489129993),(79,39487557135),(81,2273726899227219466),(82,40025478671),(87,88108),(89,1182892211136540293541008),(91,27702433451),(94,1533938094539289625),(100,39489137703),(101,20218439296551),(103,3500891359399975558),(104,3699788614818142854),(106,105667),(107,17070924277789),(109,3699789372880132742),(112,7189454645172868),(113,27425579149),(114,27425577607),(115,24753131276345),(125,17211606277805),(127,469914741051359855680754820),(128,8777019928701602),(129,27690344591),(130,211743),(148,4275757475661161102),(149,49637932),(150,33344815287),(154,1007656607299790594182276),(156,7221460868621),(161,25412061740),(162,16317976496685),(163,47526547),(165,3843905110712587398),(166,1533938093599765521),(169,4494184880331385493),(172,28501422229),(173,17488091904693),(175,28507683357),(182,14864921989255),(184,6836922120737924),(185,1182643180091755008696461),(189,16798746210873),(191,17474099905040),(193,2861427364484499398169),(194,31054196374),(195,31854777994),(200,21515020424),(202,62490254),(204,17142067587757),(205,2310084218940546442394),(208,33476143769),(209,14181755332240),(210,3897948306243662481),(211,11760318273576465),(215,6561154026616150029),(216,19524392069132),(217,9998206727893516),(218,63794847),(220,2182737021564630028),(221,32125832847),(223,3681845274126354444),(224,60124333),(225,1985002157303936014),(226,19662099983374),(227,10066995192540174),(231,4494255868762229910),(232,11016497343630),(233,25945781401),(234,66928273),(235,572496128179279692062239),(236,13078081645710),(241,34284584593),(244,62233132),(253,31859234348),(254,20217631100425),(255,14647842317),(256,32810025081),(262,12814753950095373),(263,16246165756429),(264,39209687077),(265,20905630638095),(271,6627124114174597),(273,15692245060228),(275,50687661),(276,20210785996294),(277,15418982744719),(278,20217228447238),(279,28367202957),(280,13081950583868),(281,2291076277246484553741),(283,30917873286),(293,40008174095),(294,29979929252),(295,10492233332577802),(296,20492642702858),(300,31452124810),(306,8318859110013477),(307,16247776430125),(308,34276196414),(309,3876957338484241),(316,16240656586796),(317,4259256417328851501),(322,16868134976171),(325,31859231381),(330,33484271257),(332,2180776548677667080336),(340,8175853879480367),(344,25953921709),(347,20493313791503),(349,39489129999),(354,4131923831948383364),(357,20555725559824),(361,16243074091068),(362,7633777729551),(363,21454584571928),(366,4115214007216728735),(371,16654588274322),(377,16792832002101),(389,16792828323893),(390,34123055644),(395,12942391724172),(396,11014211964945),(401,25277581452),(404,32928516757),(408,31186049702),(415,8742592413001900),(419,4602519764505021090),(421,2051487105161052909223),(422,4006951489757085355),(423,25549431974),(424,4601603250564726936),(425,16930406487702),(428,6909147095572621),(435,17139785613465),(436,4511425430014730381),(439,8260456304143),(440,30249678993),(455,8739150528080537),(456,33461973649),(457,4602484030922917026),(463,4367590200792401035),(466,47270105629),(475,2310210740153180828808),(478,11697510417732676),(488,34288009911),(490,8985233629201567),(491,4042412786531449357),(493,4165555409321482277),(496,17072683544648),(497,17139657445573),(499,30917873291),(501,6674118883865),(506,25953398432),(508,2300661701498616759440),(512,11704364767277),(520,49890870),(521,8636830852667557),(522,55673428),(524,11842067963533),(525,16797136160921),(526,14872049166469),(528,8777914221419170),(529,7473132551356569),(530,15695473642116),(531,16042431721685),(532,8595173534886425),(533,603213589625130023880574106),(536,7297070828166278),(537,300138674135202012154173146266),(540,7472301440264725),(542,11547632702624324),(543,3443991207833516569),(544,8175712408467468),(545,51151377),(547,8740318624148032),(551,61180557),(552,33445685780),(554,8810758510844570),(558,16383070510219),(559,4511883240118236299),(560,30118296093),(562,8739901728104975),(564,15490517915813),(565,2254563516367642835468),(566,4088820294521356),(569,4511953607518947994),(570,4511953607518925965),(576,15693453019797),(577,7636463406607),(580,24199113355),(582,13288136842889),(583,17131724417169),(584,8812479994764970),(585,4262747667444241),(586,28642194053),(588,4439966383031819926),(591,17556010027170),(592,2310156276534588028047),(593,16383071587470),(600,17484867534932),(604,28476211228),(613,2309849960703451027098),(622,65392281),(624,2183831177381321289),(626,17141404625556),(628,23376048437785),(632,32805067465),(633,33350313637),(634,23123008137),(635,16796599290004),(636,16797136160916),(637,1178105461404713112650906),(638,158122619002985060201749444899990),(639,33479305909),(641,8740413398559),(642,7642263195390348310),(648,65383095),(650,24199113351),(652,32123213455),(669,1018473647945519507741355025),(672,30256763552),(679,33081648821),(680,14044185307789),(681,34272269471),(682,2356472131058493308430),(684,11406963394220548),(685,11704359508525),(687,3091958432413905595406),(688,7570346339377648666),(690,14179335478925),(705,7755225462302373),(711,25166254480423),(714,1425851493431651345),(716,2273726975463411206),(724,47270115401),(727,2079102966554844799117),(728,2290247892053446114328),(730,12814753951930405),(731,26737793322511),(732,40143181840),(733,12814753958238252),(734,14641012233),(750,24753937369160),(758,27291361421),(763,14179201261190),(768,1172956300338697876497),(770,13835513736753716),(776,32122936969),(777,4494256488447059094),(788,8739762410117645),(789,48349893192),(790,213845),(794,2079102966554844799113),(804,3066220260354525272588),(811,8425243860378778),(813,4241209726855632538),(814,53303467),(815,605617366651361624988160170),(823,34274895007),(827,1533938094539286540),(832,8673563528713),(846,62212232),(850,17212950832818),(853,4475042307171708948),(854,16796194523781),(855,3472193130340377739320),(856,31182107281),(864,8386822140885039),(866,33350330548),(867,8777708744574114),(870,16861683862165),(880,49007581221),(883,8953906156915894),(890,65400033),(893,4602449325162325154),(894,65399016),(898,8530935485400226),(899,4292643770114779148),(901,17555203658922),(909,15413597209112),(912,34291182830),(913,34291182782),(914,34291178686),(915,34290916542),(916,8989220301000329),(922,1178151740606210692957338),(924,203559),(925,16317171194027),(928,32936921749),(929,221977),(932,203529),(933,207625),(934,4263158245244445),(935,201485),(936,151309),(937,207629),(938,2784860963086856),(939,217873),(940,221969),(941,4229349460942345),(942,4511848055746156715),(943,28506688165),(944,8777019662107810),(947,215833),(949,11581713253936136),(951,213789),(954,221981),(955,24266304928270),(961,201509),(962,203557),(963,3500504194808358026),(966,3418939742502429),(968,2092913033848825864),(969,7317582353863300647),(970,40147901484),(971,11842739051140),(972,7473267293364367),(973,6803594923291281),(980,17484859605558),(981,17554119163042),(982,215861),(983,1425709587712193041),(984,2182737021973579805),(985,211767),(986,215863),(987,1172757472211851555857),(988,1893767567580878885),(989,204601),(991,204605),(992,34290913481),(993,26746518263851),(995,201541),(996,203589),(997,50690604),(998,33350340308),(1001,31326309013),(1002,215881),(1003,217929),(1004,8987433856999566),(1006,213837),(1007,217933),(1008,211791),(1011,217935),(1014,19662099986958),(1015,215893),(1017,4367592538999445154),(1019,7444104811786046486),(1020,12253555608085),(1021,17139789556377),(1023,11841933744778),(1024,31199162020),(1025,199535),(1026,208745),(1030,181071),(1031,19661164658202),(1033,204673),(1034,215929),(1037,203625),(1039,6626352331512333),(1040,201581),(1042,48053905),(1044,4258094367735568908),(1045,208749),(1046,2181856928273281548),(1047,188269),(1049,16448427742887),(1050,8315216174537236),(1051,10505161318356519),(1053,32664809110),(1054,6677217972756),(1055,16860476164749),(1056,8530935482505890),(1057,10103764011989530),(1058,1588262417285523468),(1059,1792762621681473227908),(1060,4087236378506265),(1062,2092772301066222106),(1063,17484865378369),(1064,8385307085921804),(1065,30240748174),(1066,50691245),(1067,8811378326975639),(1068,7191031543249421),(1070,20080728492553),(1074,4401786243832358924),(1078,66928799),(1079,4257461050132154388),(1081,32945055924),(1085,8314800612334116),(1086,20080728492548),(1088,5232362018853),(1089,40831319596),(1092,23130348169),(1093,31724750988),(1094,64087735),(1095,8316591373581357),(1096,8776878598490248),(1102,3418939736209942),(1109,31588961926),(1111,4494257453208291508),(1112,33484558004),(1113,33480855193),(1117,65389239),(1118,16037050403477),(1119,13010166950546),(1120,3717731396601003535),(1122,3067663081389972005),(1130,25814916625),(1131,99985),(1136,33216123572),(1139,23380213643801),(1140,21243959945),(1143,3068228172919359508),(1150,5782117832741),(1151,8314789335156749),(1153,2994939356789273),(1154,32121888397),(1158,27686616591),(1160,12389946041481),(1161,13078754263588),(1163,34142519393),(1164,17144365814425),(1168,11704359481389),(1173,7188076605747213),(1174,12391154001033),(1176,3807312189445138980),(1178,4493834069012474530),(1180,31181587089),(1192,28501420683),(1201,7826077127376555),(1204,17136699139222),(1206,60124324),(1207,1182643179877823745694340),(1222,3681350754518710797),(1223,34284584601),(1249,24470687878),(1255,4257672156341885477),(1257,66974433),(1259,23124058253),(1263,33472989337),(1264,34156364334),(1265,14819293834525209),(1266,13835473854509),(1268,27425580685),(1269,2996110820121608),(1270,4257670494321658380),(1271,31720032396),(1272,6415945658823214),(1276,31724754084),(1278,16240656543789),(1281,4401505868383803940),(1282,25274909244),(1283,17006517660356),(1285,2697482941874087938564),(1289,4474338760936452153),(1298,8811376985584781),(1304,1663311435878284423213),(1306,9996490889242641),(1323,8313701097821716),(1324,8953906156906678),(1326,6731298269631625),(1329,32939009701),(1330,8600951756747309),(1341,4403828449258527274),(1342,1154437204998374000712234),(1367,3483401557158672921),(1370,27690344069),(1371,14041896524423),(1372,27425587853),(1374,34288004767),(1375,8600948530538508),(1376,3664613341934097),(1379,8741145945352256),(1384,8260448177679),(1412,3212344186721561108),(1415,8597241712372266),(1416,15349720893485),(1417,17135354071689),(1418,25953659436),(1419,31854777999),(1420,6696735056362541),(1421,7642503203337),(1422,1389292250501490705),(1423,4421283068725254309),(1424,16240656597037),(1425,65392344),(1426,595841864647957296680346758),(1428,30249679001),(1429,16791486146613),(1430,7472856568203840),(1431,3392346048108444177),(1434,16791480109621),(1436,8315765906236461),(1437,850137609374258180628),(1438,17141404632728),(1439,23380213668425),(1440,16793230977077),(1441,28501420679),(1442,26213949583),(1443,14959416074078216),(1444,1173118358319320021521),(1446,14181890072719),(1468,20899322404365),(1473,8319479204370084),(1476,3465180459479367737),(1480,9998210889430041),(1492,11842610086028),(1498,3392699678536258575),(1499,30089976908),(1500,34274891935),(1509,16243074618508),(1512,17072545366545),(1514,2300445950032520487055),(1520,16243066171437),(1536,4602448914733434018),(1546,15421669438041),(1564,7984500718105),(1570,15349720881197),(1571,8597928905074733),(1572,32945579700),(1573,14593809532568),(1574,12524006956063),(1576,17488091900982),(1577,20218436406790),(1578,74760789),(1579,12942121660461),(1581,3807662936205324825),(1582,34156429358),(1583,17488091881488),(1584,34156429340),(1585,2181927506129205785),(1586,10492439491008010),(1587,34150123129),(1591,8953903043328016),(1592,16243074091053),(1594,1293455139528044189704),(1599,66928270),(1600,34123072028),(1602,1533938094539286545),(1604,1071499418283345197590),(1605,14909448205),(1608,15349719308333),(1609,25953378957),(1610,2715965431768772802572),(1611,2715064078520688858121),(1612,4259255867573033508),(1613,2715965432047140370474),(1616,62215821),(1617,7258844643729935),(1618,17140997254809),(1619,17140733544596),(1620,16240650252333),(1623,48469400592),(1624,3537448471198988335),(1628,4403828994703911461),(1632,4294053208595127850),(1633,16246159464973),(1638,65358984),(1639,4439155489703537726),(1641,17556937981593),(1643,16240656586797),(1644,15731019279),(1646,13288130026121),(1651,2105997087206263760908),(1652,1895035233745506820),(1654,25951558304),(1657,6625951445448740),(1658,32808217284),(1659,17209454072986),(1661,4258307123239483448),(1662,2254760447494271019532),(1663,33337213025),(1664,22962928652814),(1665,4403829003053460013),(1666,4257390668613966357),(1667,1736665005568474495500),(1668,4401505868367291949),(1670,4257672570831137325),(1671,6274522591290413),(1672,20149464254508),(1673,25944205457),(1674,66946718),(1675,4257672155267357220),(1676,4475607460997318804),(1677,2254760449147834493485),(1678,25953383057),(1679,8597928099768365),(1680,50675353),(1682,30254924441),(1683,34152497344),(1688,34284602015),(1689,13041436692),(1690,8952252177885248),(1692,17487557148864),(1694,34290919649),(1696,27425327757),(1703,34291142295),(1704,9999035523676692),(1705,19661164658193),(1706,8989156282296994),(1707,15594727956),(1708,17478938051124),(1709,20492642438669),(1710,2292089703466545672),(1712,17549420222111),(1721,6696732102516232),(1722,9856644067895313),(1724,2182526808952676878),(1728,14038809517709),(1736,8386960110411272),(1737,9857678894709273),(1747,34274890911),(1753,65384631),(1755,66968735),(1769,7187513558179853),(1773,16382399448718),(1777,15490521054360),(1778,10105486971788831),(1779,1173118887321046627345),(1785,4601566207802683536),(1789,7894587481338000),(1793,3876957341366798),(1798,2356472129819516875793),(1817,8777913559263412),(1827,66945719),(1828,1587452352362983956),(1832,2784589441151505),(1836,27418237575),(1840,2784860963088401),(1847,3885330769515879362079),(1852,33470886545),(1853,2253930516869057101326),(1865,8987433857003664),(1868,59081375),(1878,6626916070092853),(1882,14179201261193),(1908,4582425770739182734),(1913,2784864855931409),(1916,16313948932745),(1917,2994940296313369),(1933,8597929985077813),(1940,3417908008730141),(1953,33484291800),(1956,17142067564678),(1965,34273574542),(1966,8601227446249517),(1995,15490522110117),(1997,8601367571130415),(2003,4602480794112179866),(2017,16243072505901),(2032,9997661133616145),(2033,14038809516682),(2034,20079520532996),(2035,16654588274325),(2036,16173281397397),(2037,8811378329066123),(2038,23376050819604),(2039,17004902058137),(2042,25543124622),(2044,1587239527471389704),(2045,66968766),(2046,11687544348772364),(2047,174877),(2049,181077),(2050,8707407369835161),(2051,16862759955090),(2052,9858297369999897),(2053,4439367835568378503),(2054,17279518606498),(2055,2125489690048142591130),(2056,33733826186),(2058,16935246204054),(2059,17556665624210),(2060,24755146904164),(2061,187179),(2062,10527631930857516),(2063,32123213453),(2065,5046604515971968017),(2066,29175148198),(2067,15147331818117),(2069,199467),(2070,27432946341),(2071,37740656665),(2073,5569182390880286),(2074,17075373435059),(2075,16860746438821),(2076,17486879217319),(2078,39611030572),(2079,8354875116201114),(2080,59091616),(2081,199463),(2082,156453),(2083,187185),(2084,49006271532),(2085,2272956331818542517910),(2086,15696548432516),(2087,39611030544),(2090,14869359047313),(2091,31320526479),(2092,13353362459780),(2094,2165429203032366124),(2095,9432439138818564),(2096,4257178474545162252),(2098,1478410587986780762641),(2099,12389946041485),(2100,12393570708109),(2101,151333),(2102,7188488948357770),(2108,4511953608862440090),(2109,17131724417160),(2110,16868142848172),(2111,16312335427725),(2113,14041897835146),(2114,48349106790),(2115,34291150495),(2116,4263158245243418),(2117,8142874722520726),(2118,28642218644),(2119,13078217174155),(2120,33484826837),(2121,33484810933),(2122,34290903733),(2124,147229),(2125,10104245042033684),(2128,14868010840724),(2129,8989158574228642),(2130,34291176167),(2131,17137095488148),(2135,66972865),(2136,66974401),(2138,2291915846417923609),(2141,130743),(2142,48054431),(2143,17136699140758),(2144,33468279455),(2145,33484804761),(2146,65400009),(2147,65376951),(2148,4493056915609301650),(2149,15212553781407),(2150,13287462878874),(2151,850138490570293909512),(2152,17132664728724),(2154,4403828446706324010),(2155,13081981577898),(2156,17075377105061),(2157,4494221511301360290),(2158,33484812393),(2160,17144361864838),(2161,10033596720490504),(2162,9893138809500692),(2164,24338844808),(2166,16796599294612),(2168,47270115416),(2169,34289608370),(2170,7190004537305741),(2171,8989294401258658),(2173,8777913827689634),(2174,181017),(2178,5119507910001701913),(2180,1107159247668909791855770),(2181,9857472864203286),(2182,1293724757577654612497),(2183,9856648229432337),(2184,8989020060222626),(2185,30256742041),(2187,32119529615),(2188,30256742553),(2189,29712021682),(2192,30254924433),(2193,48053902),(2194,2310209191214834070674),(2195,16310720088708),(2197,33484295896),(2199,11547632702624264),(2200,23380884744733),(2202,9998210895723034),(2203,34290919640),(2205,4492423457056567953),(2207,3876957330356753),(2209,4263157299952153),(2210,8740317004098064),(2211,50686623),(2212,33481142455),(2213,1082837881437034504),(2214,19662099985433),(2217,7931348507765908),(2218,849633063622406318088),(2220,17557216396450),(2223,34290913496),(2224,33065624735),(2225,65392839),(2226,7049264363806857),(2228,65398985),(2229,14592728181383),(2230,25549433510),(2232,65398889),(2234,33481125529),(2235,47270115353),(2236,19662106279450),(2238,47270083097),(2239,22967089928777),(2240,26488166565),(2242,14041903602308),(2243,1533938093599765516),(2244,31326308996),(2245,34291155639),(2246,32125832838),(2247,10068165572442649),(2248,28391763361297),(2250,3522841170681860),(2252,33476144821),(2256,19657938711054),(2259,22962927866382),(2262,14782874519350286),(2265,7047339814490758),(2268,17139791923348),(2269,10071468406488602),(2270,11839786261130),(2272,17142341011592),(2273,8350535299437700),(2274,171807),(2275,66972862),(2278,50675345),(2279,66972831),(2280,65352343),(2281,7047339143139972),(2283,7050432593597062),(2284,127732),(2286,7189451021032068),(2289,15695473642125),(2292,6673185126937),(2293,33479301792),(2294,10104240880494604),(2295,8176540271583364),(2296,28395928567313),(2300,14864923570824),(2301,33193800328),(2302,11839114382980),(2303,66945724),(2306,34291184366),(2310,5118802502559740948),(2311,65400024),(2312,65399961),(2315,33462235796),(2317,33460398215),(2318,4601991104767824016),(2319,14868010840712),(2320,11839114910340),(2321,17281938999476),(2323,33350340276),(2324,19664387989023),(2326,2092772303622670348),(2327,11757019470249489),(2328,1206513735508808806535335),(2329,19662099986966),(2330,19670830431773),(2331,23380216818196),(2332,16317982791825),(2338,15692245060237),(2339,17556947960994),(2340,4602343361617167522),(2341,4186389790102462596),(2344,92324437),(2346,50690111),(2348,32931145365),(2349,1749582213826227220),(2351,34276210871),(2352,5047133655950176790),(2354,50691133),(2355,32123213450),(2356,50690231),(2358,7047339142091398),(2359,16866929110707),(2360,7469548514339352),(2362,50691253),(2365,1750639672361761305),(2366,50690207),(2367,50687669),(2368,127605),(2371,8952248132759136),(2372,8740314044197406),(2373,66968769),(2374,8953894178684471),(2376,31856872077),(2378,1792636908746920502404),(2379,33484820693),(2380,16860476164740),(2381,28388538203665),(2382,8596687921633829),(2383,12942121703469),(2387,19662099986969),(2388,17557085586079),(2389,1984368425354149402),(2391,4602378266265078434),(2393,11760318274625041),(2394,28395928590862),(2395,14038137640073),(2396,185097),(2398,3698763031126020),(2403,1465024077460194977409558),(2404,25953386559),(2407,8988401443112098),(2408,3418732771947030),(2409,14175577119366),(2411,4006810749037784198),(2412,52093279248),(2414,4476100113207472788),(2415,15414812553360),(2416,16796194539668),(2417,17075377134260),(2418,17075375794355),(2422,2309849960703166847620),(2425,31736307343),(2426,4259576243158065295),(2427,27417975433),(2429,8988400770710690),(2430,12404565781003790),(2432,14592727393421),(2435,8315766739854381),(2439,19318233638924),(2440,2309849960698873192589),(2441,6345426572171819),(2442,6626360531646506),(2443,6624298947344396),(2444,28494080647),(2445,28494080651),(2446,16310720350852),(2447,8175715634696237),(2455,16860746704530),(2457,15487826472084),(2459,34270697119),(2460,25028546304044),(2462,7221460869135),(2463,1911781208831565834),(2464,8315765930383413),(2465,27432143497),(2466,15973573824709),(2467,20079520533005),(2469,31452124815),(2470,33484820633),(2473,3733947404787727),(2474,33350342356),(2475,33350342324),(2476,29175148210),(2477,15354027149460),(2478,25278367372),(2480,12407864320367118),(2481,3418735867608593),(2486,10877042236038),(2487,12886153764590126),(2488,16792832793236),(2489,16310720350869),(2490,12531135705625),(2491,34291182829),(2496,24470691464),(2497,4584398230452530326),(2498,32138972808),(2499,33350321844),(2500,33350314147),(2501,8738255421866553),(2502,34291178679),(2504,30254860821),(2506,1425851497592925201),(2507,7895892067936864),(2508,7189385120389764),(2509,27025300121),(2510,11971017158466121),(2514,11497396838026),(2517,9997661137811994),(2518,22279223282185),(2519,7473132537416208),(2520,14595961948700),(2521,24467488279),(2525,16866929109171),(2526,14588969297037),(2527,16317309628629),(2529,11546531981461512),(2531,1587452355316300313),(2534,188199),(2535,3418938800881181),(2540,2309849960703174187652),(2541,4602273061315110050),(2543,19661164658205),(2544,5118802021523403796),(2545,9575169089870860),(2546,17483251630676),(2547,47270113357),(2548,14868008937993),(2549,43652272712),(2550,17488072983064),(2552,8742591207155380),(2553,4403829690235648045),(2554,15965241029269),(2555,17143954774676),(2557,24268597922830),(2559,28367743155),(2560,65357960),(2561,16868814727348),(2563,15692245060245),(2564,16035842443925),(2565,4263158245243404),(2566,16868808157349),(2568,13218582129177),(2569,17481641017928),(2570,7984500730393),(2572,66974446),(2574,8812479994763946),(2575,32004741829),(2576,25953398431),(2577,34276192913),(2578,66974361),(2580,11407241090701833),(2581,66972910),(2584,32943220404),(2585,12390349482628),(2586,1659510224232135193),(2588,6625675338326541),(2590,4830535838628321796),(2591,2473829706062095981060),(2592,4422057950488651924),(2594,18151609473545),(2595,25952075935),(2596,28367202948),(2598,30917873289),(2599,31198899364),(2601,83592),(2602,25953907345),(2604,16386830994574),(2606,4087236379032089),(2607,14536584854256145),(2608,30256759449),(2609,14175577119369),(2611,47270107673),(2613,4601920599122347170),(2614,50687648),(2616,49901219),(2620,6909078241572869),(2621,33344815150),(2622,33344816832),(2623,8596278272615957),(2626,33484298981),(2631,8989158037357730),(2635,2301059709801794218164),(2636,17139654553241),(2637,34267280017),(2638,66945696),(2640,7572182309449),(2641,65367705),(2644,34291184335),(2647,8740317007768094),(2649,14039614823044),(2651,2584130318511991168525),(2654,4258022064104151560),(2657,17131724417033),(2660,10071464107324433),(2663,66974367),(2664,11686650724760081),(2667,7191376240384649),(2668,17139791915668),(2669,66974398),(2670,28395928590921),(2676,30247042705),(2678,65383093),(2679,16861684124292),(2680,118947),(2681,27418237485),(2682,16730702321836)]
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check0 : fits4 (runProg 6 (evenMask 217) (s32052,get4 s32052 0) part0).1 tab0 = true := by rfl
set_option maxRecDepth 524288 in
private def after0 : Store4 := carry4 6 s32052 tab0
set_option maxRecDepth 524288 in
private def part1 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x5f09f8267d9ece017813a3a881990d7c7d26b49b426d190626ce9b163228bd22c7905e0d750a34a592823989291036cc7a0364f1f6b49b422339b3924bc7e267d40db01680f244d91f21fb80da1ff47d30889c5a7158f1e6fc40db036895e5a6929a065d0a26b4821a6bb40db31fa05a45787e231884762fc840626489161f489e6036842a4a6815e15f879a62e40db9c3a6ae4708d8aa18a8d603698de428906206540db2d0816224d892e03689ce29047d31f48dde55851f303c805a31fa05a45791bf1f89525457dc366cd99f6088928944dc52e5e55063a5e9ad1065d0621638f4239c8196428c21e0889b5d418d0a24618e130889b4524bcb4224b92c51f4dfba7ef8c8a6d29fbe4189ee5118c7d211840f303c8d31285ce062858c4115dcdfa9028dae384915d03cc0f211f805903cc0f20169a82092823215d4cc7502952515dcdc21ff940a53440f3016809a9cc913607181be12d814e370927634c8c7e5358cc63c9858e08780f23d09cee72d8e7215d51bb0e683ed41bda9a69f89be6594f276c79b466c585361638f423ce8e72815906d065db466cd9b160659b29331c7e27e09f7e7b39f06322854e3068f264158cc62f4a3127de51b704e854e81e519f0879b09465d37a3989371463dfa6738814a7c65137016847634c51276c79b420529aed442c54244c51076cd9cd67df8b7a7c14dc3660854214f9ced07edf1e6cf9fae2de9ce5070d1067b4405b07e911601688c623c81c27ed9ea644d9b467ea8bd605784223c59056402a6722da9cee0279fb23128de67e04b6b44585a62538dc1070d11607e85a607084b62da91126c44b6b12d911616984e24449b41070d11601688fa23888f223185a6463805a07e81c115dc54e62941c3231911623c81c205785a634c894e11e8dc2440910a2f58b6a32d9046108a08615d9ce1370c1b275a41c36d09b3a3708b69016c1fa1699116055805a6d1808609181bd027c89e11e9faa7b884221528f063cf9126163405b07e9116016824a0919b09016c1fa169911605581c212d81be01680860279b126d094163228bd668841c305781c202191936c484e26d05187153855a72d51833048c1a7b651333048de61f8a0b9442dcea7e985768358421440ded672d84221568f063cf858e1f89ecd42ec89e11e9b3a6bb84221568f063cf858e1f89b3532dcc8a68844cf2029bb507ed10a44588fa23888f207e8cb605784ce44d90ba7a79e9a04d9cad42ec4e24609fae04d9fa532dd11623e88e223c88c612d80667ec9ea67ea887644041fb442911623e88e207e815e44d84ce32d9cae0879cae156897e49d4cb70579182445815e1389186156821e49d44cf05784ce1699116055823244c99c632d90ba78f513305784ce169911605584e26a28cb67b790bb44c89162b24cb79a5a74a0d48cb507ed10a44588fa23888f223185a612d80667ed9ea67ea90ba3c18f3e4649ee207e912f44b9ced464da926a591924b19f9d07ec1fa445406712d85a6019918f67299c67a89e9a3228bd233290563d391064b19e95019c4b616980665058f163c190563cf91062da9a8a6a392c67e6413721d8135442cd32442911544ddfb61389ea5109c426463815e138919544cc15e16991327ed906232184b144cc4e27a98f1f3229061109c89e12d919e44c842673b9ea61529136019a08a505442704e8f1e8218f063ce90ba1099cad467dfb67a8813a019a0d6505513312d91327a69ea62f48c8a04e8f1e4108cc544cc4b616980665058f023c1a0863cf813a4649f9e44c9e29464c7d2151858d45cd17278f510b4429192465d9e60715193442815e138918f07191870929e25460c4e273a51731389edd44dc21e164513308c81560e6a0d9442c0ee12084b622785a605581fa43fd0fe7a69ea67a09cae087806a10980b63d08e9203e82fa74a9dae025824a06f50ff12d910a0199fa67de9ce22f587e243f510b12d910a44bc21e1088f063cf8be201984268ca91271f89f81442c4b673b963673a50ff087a329307c95e30741fb31e85a60558232037a0ae96981fa85d895ea10807924ecc3632c893a0dda17634750f3146824607150eb8158061224c892816509701880067f2413701a8bc604da5722ee507308ca5e9418c13a9e68b1d109c21e1094ffb82181953e7c1420184f8b2fea3c53bfd4da54e81ea5244c1f2d58699031cc1e03184593a2d4d24a081e65464e7f39f918207781ea4cc4e7f4ab95ce079958939ece6e4a381ea49d4e6f07781e25374def538938a1b294cd376d5e220595fd372c17e6e94dbf4eba779367ca8a0b5a2a5365c03a4ab818257240ab02a9e2522bc8ae12c4d071379dad33fc0868f741672a182eaa7481652abc4de47f4a932e1a9e927eca7e8c0963e20d49c7938947526adde65fc495b099a6011fac03a05f818a4cb476b84da3411d0c8ce7e842e726982e51cac7561fa46c74cf990a5f8467b77997f9199e8726ec462709e8829170c9a627e45b309e9909) (ReplayFast.packedGroup 6 0x51cd4b6121809a07181ba910896e00c815646f848e51c813152dc6e231b8c7a52d809a52f84fe533814e06fa8fa01ea2b234a94d7390a83a88854cf02694be13f8c7a52e54c36d09b1e14d858e3d08f3a3cf8e72815904244998ca053800e06f845a231a67152fcc7a20c81ba05594bb46fa8f552dc5a60558482021a56e06e8b6b34a8c7a2da8b1ea3d4cb72f58d2a2279b466ce8cb61084acb31e81c6465807a2538aca42797720fa54ab21da7d69d6547315aa84aa3d5467087a6a5515c0ce805544746f9dde4fd9f15508cbbe21d806a67453f797996994fae07a0fe53cf06f912f25381a9109d11625f8425019c4b623187fe1fb911622788e223e894e019969a7a9912e7ea53bb12d81b94e2c24e1ff40ff02e80fd3afca7a2a38ebd4d7c8724fd531362d9a5d1a3c4061a3530b2898e0502fc0be03652d77ec856e739457315c9b451edcbca37485d21eda1b54b3d27a79985de74a527b176860a75745677169bf21599c011a3cdae9028dfa8b18c421a3521f863a2c62518991485d21a56651ff591846d15cdb1e15b9aed15ad6ce5c08e5e5c3439f269839d157c57215a9ee21579f2515cdf167e785667b4456b15c856a7b051f720589613e6e6aa3e68d1d186c61a55851c34cf937a396937d2cccb321fb5153862895606aa1f544ae82660c5107485a18e428506f34681aa342a2228574e8b44582461224e6f4548e5e44a4cc707e8de64414c2f1e583e1307c31e0c58a411b8c40610385a51a5c97e2c98699135cd66848405b1358696259805a1b887fe092824e44d999a858a0711b8c4d61a5898e16a805a344896606a8d0a31e898a25f86e21018202a6da05a2d194e68ec80e2301a8622c9869a44d824a08c8246502919e65881fa21d95111b8cdae2d185a6445816e0928246a6d8e1a1229a9e66592c68258a7a2c944d71a5805a31e86e21fb8b3230786961b887ee1ff84d61f3e84a6f944d71a58c7a1b887fe32a805a1fb8b328ec929a539857e057842e10a92c2135913632c8d1e253895697995468168196492847247044d730187661ff8c7a33d921e1f3896e25388f223e8d1e5a68b9e46f9962a20847211b81fa4678a2a21d83ba54b948e13595311f3c1be1f38c2d32ae8428ba83e12ccc79242846e31b886960168c1e2cc4c2f026921e06f814e46f4c1f31e895e06a897637aa3b249e8a2636a8c0632c8caa44d809a071931210aa0823644b331b884061a5805a16a8d0a3468d1206a8202a1283f28ec940a35380e2548938e53ba82a25c46e31699116055805a1a58c7a1b8897645d81be00780868c684891b8c5aa36ba84a346a99e47d83de7268b323a285824a6469730786968ff86e26304697307a3fe3318c1e1ff83ca0f5869644d92ce0168b3e32c8d2a25789822d6a22e81c8d1e1238c2e30c808e04c803203384b280a8a4210a8d8a39b4cc7630a3fe3074697307992630786968ff98c11a5c05a4b38c1e1fb87fe0f58b3e0268d2a257898225d95722d6a49681681bea6b8b5e00c8912123882a362a31a41b8695307d2e2263805a4b592ce342935e44d8d1a47f94e606a92e24c28cc62608b5a4da8c1e64f854a67c4c1f25d8b3e307536b101921210c920d4d7d2e2263805a4b58d1a06a92e24b3930a331805a38e8d1a5a6809a1018d2a260897655c8b5a4c4842a10c920ea188e6d4c4cb3e2d58976976530b1018f56118843253491aa4a052d74b895264c2858226392d54b3d3128ff92cd213cb22213531301692ce63085a644586e2055897625781be81c8086120530b5388e5a53a52cf4b89116169815601692ce25d898e25781be00780861228c3681ca17611b52e3549956239895594b5d2964a78e5a4a052cf34a80594b2c48e1fb94ba1ff52c34588df94a3de22772a67a72651c34709cea2339b5d1f4c7d22059a694a2dfa2738a67a7b5527b1018dfa37a8c0687d492f445a05a44d8cb230689929798d16101922a37e8c062ed8d6624b87d269a933e205924b713821a73842ff4cf82fe4dc523b39f9c9948ad22e48f521f13fa03d0b8c2e20ec521733fa2ea42840ab08b80a9465d1964cf521385d9065483cd1a06a8d123428b4624fa22287b89ae91851ff06a840628ca55e47de39e08151bf46f9cbe14d9cb547cda8e1319a15470c21a1529bf146fc53e5da519f6bb853e6c751876a284c600045f372b9cca17c9c81428c48630da89d427d19e7264e6f6a199f264f99b26a64cff33f8491306d09e5fb4b3351f8e6e49d40db3068b31016cd3231e805a34c80da25f894e25d90a21fb847663087a60818b1e53950a3036897625f90a25e89525457d60a395960d036c0da34c40ff01780fd417dc5a1539bf13a8cc429244def058a749036c05a11f80d91f4e8265f645ab549819b5568e5e55940f37139faa7e99ce213b85a9036cc7e0168476036821203ca05a06687d21ff8c7a0f383da08f98c21e88dee2c7d1867b8854a73b47d303c80da084805a11da05a46f819b6cd9c36)) (q (ReplayFast.packedGroup 6 0x4459bf211f9eda34c9ece3088de672d821a4ce898a25f80d65fa408302a80127b7805a00e80827b68246121813a7b39ec237984c6057842a772973e0fca7ea74e86121779ee62799ec9020c0aa02180127b7805a00e847e31b8c7e78f91722f5815e04f821206ca32a21280827b5413f00480aa11f917205785a605580862da81bd02ac0aa123413b6a0897e12240ab0049b167b7805a00e80aa4459bf208884ee03fcc7e1678f3e41080f2035c8c6233a05a7b540ab31b80126c586e2120809a02a814e34a823212281be25381aa01e8e1a53540ab0049ede72d94ce2de91927b0401303580124e280aa12340f33338b6633440ab00480aa44587fe035805a00e823e084897e34a88920448b1e03c87421668f3e3a780fe6bb91b673b40ff01d8906a1e88ce7ed40d700480d602a911644d86e203f847e2468dfa30186de1ff8caa24687ee01687ce34c8cb245487960f8831e908870a591a1f6347919a253813a15281827359cca19d91b104ed0be43390b679490c503fd99a035c0fe02a913634c846603f813e25388c602a8d32004805a13f87fe1fb86de04e98be4be8b4634487a638f854a03583e264f8c1d13fc0fe123413f02a913603f8d3204f8467308848d04fc0fe02a9116004805a123a6861b7813e060813b086817e7399cea7358c163798bbe04e413f1fb87fe0d7854a1e5813e0f8812e90e435f7399cea7359ce2379846504fd2f64bc8e564bf413b31290324108cd103fc0121fb87fe03f969a25380aa03f801244587fe1fb839a5a689160748c7e1d9847e016a05a0d7813a1538d2a016803a0449fb67ea88ce04f435f34a835d04ed2ee4bd92f24a98b16297813904fd3564d492b22978b0a04eceee87840ff00480aa4458bf211f86e206598be4be906e2c740ab04e84fe11f80121ff82421fb93f6016803a04e84fe11f801203f87fe09080aa25381aa23e8d3237e8c0612287ee1b8813e12d91f21e58ffe0f8815239aa42113fc0fe069cc7a121413b66680ff00480fe66e80fe04e848606984fe44441a700480fe016803a04e848602a883212d81a64b2813d20cc8fa021815e27a8ffe46f815246191f24b787ee34c8e3a62e413b0218012016803a11f85a61ff87ee055891a06e84b634a889e2c7879616383e23d0831a3c2a8f25059cae2419ea503fc48e03f897e120813a122c15613f8ffd04ec48202680fe231805a00e813a12d94c222784b6016803a34a91b67ed9faa7c98bd214d8c8e163a08e332413b1b88ffe20c804a46f8d2a31b98ba8ac94d503fc05a00e80fe1229a8204e821208c91be16681fa3d08f3a39ca0560fe912504eda8202681c606f84b605394bd03fc0121ff824a03f411f296913903fc4826a0809a31f86e206f804a05391be34a899222ea59e62e40db8ac8e4102ac1c66a0a5ee12d813d004c05a02a913644580da084898a04e8dd231e8d3225fa05a004824e08e86de03f9fae73a95a27e940ff13b928d004c21200e8b6e004823e28c84b61678f4240d8f923a48e8a03f811e4179fa23058bbe312505fa149e213a2db3e6ce8d8330582732f18c4904ec0da08480aa445805a04e847e25f824e08e86de4a3803a5f084ee0628e8a7eb413b04e848d004cb6e00e80124a2859e01d8f423cf8e923a7827203f88767eba87e73942736cf82726bb401341884ee0629fae73a9fa615280112dbdc527159ad25089c4d04ec0da25f80da34a813a08f8d82a3d474313b87427eda086153a5b1044d05e827811104ec0aa036898a445a05a34a8212016803a03c8b1e1668f4239c81125fb8f1e23381391d0c11241884ee04ec13a7ed41136b4813a71640db02a911644d86e201680da34c8cb22db8c221d0a3b23538c06044894e06aa1f6381a42229e83f21b790720869c9941cc03a4cd925e61c936d044d1161d0a3b23018d3244d8c2232c805a00e86e21b7811287d90c206091d5044e18a044474334c91363088cf6016803a1d0896e25391961b7821a7399cd6379980e5f79c065fe46df7149c566d7a62e2ef86dd1d0d116016803a9a187424928cb608681827399cd63a2cde65fa4cb77149b5e98b95a11d0d32e4ce99f63799fae1d09c512dbc0da123492f00e93364c0925e8f49315044cd3290e892d036c0aa4458c7a11f8d2a465a8f6417854e38440bb02e80d902ac05a00e8b6e084898a02a84b606c811213f8cb641c824646f81fa4faa67a6bb4cb72db80aa04484fe31e842708c94b9044cb6e3a28b6e02a84b60918d2a1099b4232d9b1102acb6e02a824612340ab0448b6e02a919325f9a8102acc7a0578b6e02a94b9044cb6e3a28b6e16991ae05586e225f93d280f811205784264644b6f016803a52d848651c84b613f944604f845b979a8c504fd1be1638f423ce8e72815813e2db9cea73998ca305800e116413f7c7813e72f5447026805a00e94c252f814e06f88c6537854614d9445537c0ba1638f423cf8e7241083fa116a6727eb54bf02694c246f93eb4fa81f9) (ReplayFast.packedGroup 6 0xd781c208c823a044813e1678f263d08e720e49ee27c99fb214d83f9109db8671389be7174393645992d04fc45a1668f4239c992a1309935030c0ba1ef81fa0048426070858a02387fe1fb98be0d7839a03084b610a8cea9a18566169813e0818b4225589368e98c1e0c6831e02098c20e489ee06098460a09755169c58e3d08f3a40da0561699ee27e09fb27ea8de636045a716b8f9e7c685a67c145af7c79eda3259ab5159dc5a1599c4e7149c36169cbc644c40c300481fa02e8426070858a0d781d262f808e03b87be2ff815e111845a1748596a0f81ce40b903a8218f7640998c205f80c1165c1fa02380122ff8446174815e11680ba03b87be9a181ce40b903a8218f7640980c213081867c79f06379984d064d8be031c17e63040c363e9c5a6fc98f20899c5270d98a603181923aba62e16b80c21a08e662988a09073c2721309f267c69f1e7c191822f181cd09cdc5a7139c52460a62e09c458b070848d12ac8fe43c442700481fa146809a910835d02ec01207e8bfe101807a38994ba12a91ae109823a25f80ba336854b888a85502ec4fe0578cf211684c23219ec27c980ba6c744ff7169bf27008d026b4442710984ab52e807a00481fa2ff8406119a8fa4658f5634b81ca05792e2115965d072cbfe1018cea336a2220728e4224da1ee2178991119c09a146814e8e1445b15984c211641130449bf1116dec21539f250e4dd3a1539d8d0d7d1be62e41fb0708485072e2223a841c334b8011036e222036413f67c854e6a4413b2fda909005c22e00540f3150858e3d08f3a3c2a05642540b70018061020cd3e86c407715685f1019cc2a30e9166016e18a33f4017037839a9b640130048016019805a01d9136259a3fe81c40770059926016c0120198016102813a1fb808244d80d610c805a253906e81c405b04e801200580661fb808244d80d610c80f2016a68a255879a81c405b0048016019813a1fb808244d80d612d847203c87fe4fd8196016803a1678f3e3a780b66b49aee6ce8f1e01da87902dc05a00e813a004847203c80161fb80661ff93f6020819644d80d612d859e3d08e9230d813e02d846e02c80fa06cc7960bc83e102dc13e1ffa84232a83e20bc80fa02d835e6d7413f01a805e71340d71e49065020c016934813a12280f200580121fb80661ff93f611c8c36016803a11b808272c84b6231894e23c879a07e8d1e32180d6374813e52a9ce25199f1904fdb424499b3a2f4a039035d8ba65880d607e8cc652a40f303c813b019801634a8b31019cd3201980f311d8011035db42449a03603c4067005911664985a600580121ff87ee019839a37b406734c8c2a44587ee04e8066035413b02080ff1e4846d019d11634c84b601940d734c85a6445815622781c2071406701981b1005c01210280fe0728b4634681aa04f898a25f8016484816e035936a10c8a0e3d5870a4b1a7b62738695035c13a04f91160918491005c13a04f897e262821203f81ca34681aa342801230d805a00e840a169913611c809a816920a07e8cc600582028eca53212d80d61678f423ce90368158c5621d918d005e8f665881fa3318016467413f03f81ca3468012016803a0e4893a63f813d0e4c0fe0728d1a06a801230d805a00e840a169913611c809a482813e7ad846e00c808272c858a10a896e23888fa87b8f5648399ee0e4909e465a84a24b41cb00480fe072896681c9136482824a15a9c9a14f9ddd072c13a03f805a00e8012072893a01e933e11684721228195116d10644541cb04e80fe016803a004840a169913611c920a01e922a4cfa3b24278c060fc83ea0278a969a68b4a72c930a87d88fa0d48cad04fc3ea48e413b34a80ff0048d3203f847644540ff0048d32102889e11e80fe055813e46b897e08c9a8204ea2b29c6938607281c312d90fe06cc47a6c490ba6d1413f03f801234c847a122813a04fa1769c0413f0048d3203f847a2b28c6e04e840a0caa2b239084aa888413b6938d3103fc01234c847616940d7467859644940ab85d8375027e2ea459846d020c01e8fe4013016803a0049ede0208dd203f809e7b6848e12180aa44d9bf224684ee72d80d65bc40ab121848e02a87fd03fc08237480127b7805a00e80fe44d91166fc84ee0279eda03596f21679cb60889b167728c2211581c27b840d72ef80d503fc0fe02780127b7805a00e813d03fc48e027cc7a020c0127b7805a00e808202791364459bf213b80fe7b68bbe04e9ece2468de672d96f2035cf423cf90364108c56312886a035a67104ec012027848e03fdede6fc84ee445805a00e847e6c5822203f40ab090848a04e814e4b2409f02080127b7805a00e80aa027813f0918486122845a04edec21319cb646f8f2a052409f004847e1699e3e45c891a72d889e34a910202740ab12380126c5808212087fe092809a0049ede016803a1229ec21318b7a72d814e06f88c62278d2a7b59ee22f48b76150a091020c0127b7805a00e80aa0209136))) (q (q (ReplayFast.packedGroup 6 0x480ba0168c7a124827204e8102037840a084835e46b897e262823e9a2940a03682020868cf229e8b926d9846d09cc50258b421b04e820233c8b9212a87d2306420304e8c7a10a857615b41c3199940a41c9281040cc7a02e805a03787fe02787ee0e680fe0f840bf02f82227009c52713810270d41976cf9b1e6d19b366ce81032f1910903fc05a08f87fd030c7ee24687fe005864501dcdfa29e8d7a8a492c211b406701ea8fa3d5405b06580ba0d7805a019a8f601e8dc285d8012329832a11c92da159406701680ba065847a0d7847203080121fb87fe019994237098ba1e58b46040a4bea278c3e30e8391019e3fe06580ba1fb8472191870a00487fe1ef805a11e835e03098ba62f80fe12d806619ba84215c83e20c681c2156807672b8f7273541c373b821a716406733a870a11c847a034a89e4b68b963038c3e30e806604b83160c789922d089462b8a11503fc1ce057406712d8cea019886a22585724928bc631390323c182021088589019c1328d9a3ae26480261958b422518d861e58ace2b889f2116405b0d7832a06580ba11c847a030801201980fe370864615a8dae01640ff00480ba03081960d7832a01980d211e809e04e840a329827287da3ae04f8e060c38a7aa158cea258856a44a8c1a2059ce21569fa9019c47211e80d21fb80fe1918066870805903fc0d211e809e11c840a329870a09ca36619592c203f412b2df8129065c0c202e801206599420d78dc207098baa3d87a234b88fe124851a0bf956e45541c300481960d780c202e8c7a23f849214682fe55b8b92328921e11b419703081960d781c2465a51662f41c30d7a8320d7832a06580c202e840a00492fa31e8dc20708ca604e87ee124a1f61408e0632e8cf22838a1223d92c5162c21a72b4573714821a7394567102855f38687250bfcbfe1468cf109cc13a3b041c306582fd016e422016419b47d912904acb9233c40c700e8199030c0c609180c200481c2124897e2ff8e7600480ba10291ae0d780c20318176070849225f898a948824a1ff812a0848bfe9a2940a370859a3ce900601e8cf23898c8609c9e2a7269e2204d9b0909cdfaa9b79fa104acbfe330a3b235e8cf23538b9212a8c1a44a88da25840c7030815e0d780ba0048272031847294f8ca625f8cf204e807a85d92d9031c0120d780c2057821225f8d2e26284928168bfe39d8dc203180da1578de61f8995e04a42731ff824e1ef815e084897e34b898a124a05a2ff8cf23298dc2031859a3d09036036812a98b8de640f412b2f18c5631288763049b45036c56671340c30d791ae08480ba102801212d8ce63368cea030847211e812a77c824609387fe50280da15ba222390a1ee30397ee5f880da20682723d0859d09ccf0a40d820209ca68e3128de67a0456f33a807a306884294b87d1036dc4e7a684fe7e840c30048cda339835e46b80ba10280c2146850e12480da31e8dc262e40c333a84b60848d2e124850203087e2157df8270d99167c140c3084864611d898a816859e3d08f3a40d8e9281580c215c855e1598bc621d8bbaa229ced159dfaa6459f19157d2d67c7454b01a8ab113fc07295e44cf008804235e82ad12ac13a600445b2a696490fec22aa31439330783e102ec0ba0d7cd2600442737a784227e842036f6842271341fb060a295073d8be058c57e62e40c77c784c271440bb031a51602e80120588bfe05180c5058c0c602e801207381620518ce60c341cf00480ba031840e329832a12181cb2f980d9051c146a0ca8f9051cca61038549031c01202e8ca607e8bfe140a47207080ba00481fa1408bfe329840e33c894e06a8146070801202e8ca607e85022ff81ce33c88fea0f815e62f848e24680c607241cf07080ba00481fa1408bfe329840e01e922a051e1f6123808e0518445072dbf232d9c4d051ca16080413f00ca4d9044d9c613798f5033e69a862813102ec1c207e801204f808e04480ba2ff84061ff87ee8b1824e0518cea336842a45489922d080ce30ba4228538842203968a13340cf9fa813200f80ce8b588420e7414704f81fa00480ba070a3b2057962635e84aa05188ee024414718f81ca13081ce7b09f267c181467bc41cb7169bf270d827270881473fe902d04fd99a02e411307e858a02e8406044813e46ba91e1a3413f9028aee023847ea12868e3e0a3a6133411307e858a02e8012044813e08e922a02384060518842862a4228e941470238c7a37e815e194845690b93ca8e9413f1578569044d1be15a40bf3849c5902ec0ba02f938a16240c37169c0215b9b5d02fc01207e80ba0308e26044813e34b87fe1fb87a668a80be07481ca5a6815e253845a16592f902fd1be4be80be0869ce673b9cbe05084c205140bf7169bf27009b5e32580bd04fc11202e80c238987be13f813e0889b1e1308f2504fc0c202e801207e8112070835e1ef92fa04f855e05787a668a81c90d7d1be06592f9044c01207e84aa16240c302e87be0308212) (ReplayFast.packedGroup 6 0x9e144631188fa29e145834a6952616094e5059cdb62a1a2c23818dfe1bf8c72937a8622c6816502fcd9e193a3b101dc98e02f80764de41c326d803a09e935d02fc98e02f40c33ed9ff902fc0764df807616b80be25d87364d68b16030936e8209a4a0f292664ae8a6e1d4930e09d86d659d40c302f807625d935a2c58b3616b899a26d89824d28752362a28a9ce8fde070895e03093664ae88a6270833e38a8ac1070d30e26d81c249945af01d898e47045970ac8d8a21440bf01d809f263929901dc97601d80be82083ca1f9809e16587562c68a7208481c6234815e31485ae58298861e3970916ec95e5d9421f29b82761b59c91027c09e165807602fa0821f983ca2c68a7269289a608489761d581c6234815e05f85ae1cd815e05f897616e821e779895e5d8905a516421f05f873625d8b3e56b93b258386d638ca2964909bd6711821e1c1870213889423499b6916ed4525d5905a57a45af58c90529df8e75027d56201d80be1659a4a4e694fe1b5809d042cef63b389828879535027c9762c689a60848b3e1d581c6234815e4908702257809d02fc0be01d89761cd956220a810a61387525de85ae690960916bc182779833e8c387c2617410b01d80be55889761cd859620a9476613977a09e8a5606083626428ee260d8ece3f79b2647397c6042a95e0f2879e8658a81042c27a6429836779895261740c342982d63cca66502fc0c21cd859601d80be20a810a084859a42982d6999895e3cc459b0608a52260895e0e99de6a0597610e9e95e376a45a57d410ba308ad625d98521d49756898895e3f5983e0e9846257a40c301d80be20aa8c22bf897655180c253f8d52260895e54da762552a73a229810a2708fe23118cf63ef877a34c40c325d95460f5882a29482121d781c60578186260895e9d888465529c3a377a45902fc0be030818206b873616582b216685a706ba816504459b060873609e8362a05990a3b8974e3f791ce3758dde31f9d79165c75201d40c301d882a02f80760308a521d7939a0578186260846754d80f6024833b257954902fc59625d984601d873602f833e84487525d540bf25d859661180761ef82121cd945257a827a0f2898260780f6119833a86697a61d586ca02f815d165c976551435f0608eda3ed83629c8a9a109cd8465cb8e9a57240770e4827225d873601da0820ef95260d797ed01dc9820e4827225d873654997ee01d835f5779de625797fd01dc976429807625781d203b835d119c05a0af827a4248dde8aa42730e498160e494420e489761cd827254997ee5d081821b584668a5427309c858b257851909cc3926068b3625d97ee5498182084875a07191ea1cd9de6140827201688d62608d7e5f885ba21680f663a979909cd5260608271119c0f6260846515cc34e8e2a37515bc85a2998b3a0b38da229da359159c1ae553455f558855b00e9815146d54a00e97fd140d5de00e94a512ae1ba56044675f8983a3969835118e3e238ca321116c17e3e543fb56ba6ea02e423b0cf82c608e40c336282b2030439300e86190d7d80a5f897fe4f597ed0cac7ba1cc431f4ae95fe57895ea57d8a5206180910bfd4624904273510952609e8cee26097e108eca565c8827a8714233574803a526422b4ab803a49b421b571803a52342034ca803a4a141979ba8195070c2b2214419b5d0a822510419750486be50a414f5c49425040d4fe0409561051d4821af9485040c6be54340ffa3f9dfe1889da503cdb060889bad037c88e35540c353f88524e640bf0bc817e6eb8dbe74140bb0b1833e2c4827a872a21502ac27a987a215027c70626540770ef8075024cb0e86740772a2a3f1016c1ae25c401302e805a0048076024847203080aa19183fa253a5ed024c07602e805a037840a004809202f809e02a86469b6a5a601ea8fa3468956253957a3e2846e2df8b9297d8cf200584b64b8803a76b9dde78a9e1e2f880f1027c092027805902fc09201d805a02e801202780aa08c864502ad62e339807a02a8145027e4d29c040930168012024851a05382323ff40930048bfe01d80ba01680de024807aa3e8d261598e1a2e48101024c09e00480ba016827211d807603787fe1fb969a3498956253a05a02fa4be11b8c3a02440bf62e98be15f80be065409f02e80122ff807601680de03f807aa3e835e25f809e33c8b9232781039c6846d027c40a2ff8cda1574093386a6ed01dc0ba01680de31e807611c809e0708a8e024822a33f409300480ba01680768ec80de0708a7a2a38a1a3538c7a0278472030840a1918ca658b84b633a8092040a3a68d98dee00ba39e306912a25880da59f9fa27de9e9a7618c5a1f887b61829012510a8ce5ce410308e8059036c19a30640770408c7a02e805a037801212482720708ebe036835e080846601d40db016823203641c36d991fd01dcc7a036a3b235380ba01680de027810246e807607042038e080ba01680de0278e4e15a912a6c884624cf80f651040db)) (q (ReplayFast.packedGroup 6 0xa05882a2c6a24223489822d7a77e160417b3428e1a12d8b3e0bc85b20bc818a69884b626d817a09e8d8aa5782b226181c66e7446325d8462613807602480aa386831e8c5895e25d8736857a5162898cf61199452692898e20a898260f833e16e83725a897164c1974607a856d16ec33e05f931a4bba5564d144673428e1a12d8b3e0bc846616cc82a165cb1a89088d22608b5e34985833ae99ad119e2865d5446301d831e698897657a43230bc89b6165431f02a84b61d8419b257803a066898e4c041fb263985e779937905ecb16257827a07e817a186982207a96d902ac75202a41fb698895e26389b60bc8dd207e40ab02a80920c880761cd85820c7931e1188465161c03a19e93390c7c09200e90ee0c7943d160c0aa024803a01d89760bc833a1608566476831d160c07602a8322257809200e873609e837e119833ea2ea41a3538eda69e820a5fea31e5b24467024803a456831e576437fa67855d059c16608c40ab02483221cd846202a416700e816502ac0aa01d809200e837d118c95e00e851a779898e4cf437f140931e51040ab0bc8dd20c8809200e807625d87360ce805a062a17600e979a0b286ca02a433b2c686a10c8c7520a6431f01d895e06a9aa90a6c09200e89765fb40932638091080e17654340931608f9602480760a6a16255841478c6848d024d29a01d829a257879a85d87fa080818601d9a62081897612d81c602483d60518e7a6d6857e4f84147525947e05181e66d6429b12d80921d8423b1e08abd080c97612d809201d8202550a9b61e68761080c076257897602494f238682025459a628c5949254194da3bf82061af87821e69cd9080c09212d87be1d841fb4ec92ba578960a03d831d02fc1864a64093263875a1d4929a05785865494077263823a25d80be02480760c881fa614a08220a82020cf937e0a6977d080c202024960d0c8c0920c8898660e407708e8092080807602f89761cd83da0ce81fa4df83d6614837e7798462257945d118c1822c5833e0db8ee23b39de60b19aea09d85b90dfc1820f58a864ed95b203da2961ae9b66570433b02f83da0c8c23a02482021cd846226095e64d39de6257982508ed566024c33a08e80be0c8a08220a837e119833e07e8092263930e0a09fda3fa8eea9f08f95119c09226084650c8c33a0c880be0f683d607e823a2c580921cd92664c3a86a12ac78e4be432302f83da0c8417b0cf8179119c98e4d2437f263832308080924ae423b02489762639359024c2120ce898201d80be1cd823a060846612aa082257882a20585b2024833e7798f6e8c3837e5c6a94650040931cd833a08e846602f84aa820882a16c8816293895e06082122608202642826e0a0837e4e895aa0c880ee024437f820807602f89761d787c60df44ab0ce823a01d80be2a187360f584aa0cf9de63db86222579b6650746230ce84aa0cf823a1cd9fc23b6820aa648ee23b39de602f846601d85b20b1882a6ba89fe09d895e5a944ab02f83d608093b202f87e60f584660ce823a0608212260820201d8a8625d873603d85b220a89fe31a8b5e2579ad66b38e326b78d2a3818db612a95aa1ae95b512ae9ba0d7446708e833a2608736119833e7799fc23b6820aa64895e5b544672608202578423b0ce846202f8076119a08220a823a293897612a833e257983e5148c02a5197a512ac97608095e9119c0be25d83d651480be01d8462119882a25789fe0ce820225d983e57a8f5e5d5446702f83d60ce8976514823b08089761cd80f608e95e9118c98225d981d0cec09e11880be01d833a820882a260820225d8466257899a2cd95364e694a65528a4ea51885a917950e7378fc9119c95e4e4952a524953aa518a4e078885a5418da60b3878a3008abe2aea34d118c46625d80be260833a820882a295895e54da76255280f6118446708094a50cec98201d953608094a61888a8611994fe0ce84aa7288db61ae950d119c07602f953629a8976551875e27f815e20a8186119462302f83d64e6461b0cf8769080dd3202f41fb1d480bd066c03a5cc9de656940bf186803a60680be186807626389761cd868245d86e1059c9aa4db40bf02f80762638166429a2260ef895e2c697a9059c0be059898e18689761cd89821a0862225d86821d884b600e873625781fa4cf803a510818203d803a5d0819a8a541fb07e803a080942e5ca97825f4818209d86ba0d888d63b88ee63538f5a3ef862a47ea9a107ec03a5e3973650e936e5f586ba03d81f9188c1c21a34167059807502fc61a18886c602f89761cd898e1a086e31b8833e00e933e3db97991b8c03a57740bf02f80751b7c78a77d46c725d861a00e807626389fe26086c650b943a49794322058a4e060a3b2353a45a25794351b1c9fe263803a60289768ec8d4e4738fea3ba827a00e87360d887ea1a5c75a593468f00e86c51a0c03a5fb466f11e86a9199c03aa2e95dd188d17601d461b263858117ce72a0b39b6654345af29a8ed6) (ReplayFast.packedGroup 6 0x1a38a6207c8b4e1e5845a09d82ea16f98be07e836a6c941fb07e97c916fc2ea1e580ae1b1436b3b28ede16f42eb1a3845a09d81f202b87420ba86824f042eb0ba868e09d879602b836a36d92d228882b28ec87ee531a8061c947430ba87962d398be0da8a222d398be36da18e4d292d243590d220a82b241e935a0c2a3b21fb8e0a53187271d586a641a815d116c7961a381f202b930e06b845a1b1e3b20fe87ee1d586a1116cb0a891a18e074974e03d8b524088eb2a10845a08946a38ec8c7aa278c0611196260079e9110cc4322ed44a3323a03a12845bf16f874651a46978c5a5523928dba34683461738aa66b08cdd1a3c1f249993ee1a0c79615f85bf42a815d110c9a622a429729e84d659189f508de05e298803a5d09b265e641f300e80ae8e69742510904a2988b0a00ea4f65e641ef1d1801106bdab25de40af8a380ae2d383f24368b4e01e803a1a5944102bc6c61a886821a38b4e8a3872606b91ae03787b23379b4e8e798fe43684a609c85be28f81f208b82363d581ee0a5844220f80ad1c9c03a25f97ee09e907a26286e11a8c6828a38b4e01e46831a3a28e1a88dae25f86821c9a12600e98091c9cdae09e907a86286e300e97e11a8c68e8a386a22d3827a25f8c1a41e898a44a46c703797728a38b4e01ea28e1a386971a586a3a76a7c91a5c27a228468f00ea28e510467f8d9938519ec8b222b466f31992c119ac9b6271457b13b8579199c0de83f414f9c5814d17fc5fe49e41f738881f510fc0de10f465f037a6e1196c0de625441b13b8419195c0de19f464f01d87fd08cc82a08c44d736a84d5192c0de86b4637037865d18ac0de19a46230378659186c0de19545bb037876116cc90a3e245a70379891117c0de117449b037849907fc1fe0aa459b2898855165cb8232f43373888335161ca2e39a4583183918915ed9ce2ad456736c8c25119c0de68c446394e94050fed162913435f037a8410c0ca6a5c88eda3b88ece3f7899a09e89d23fb886e0c040df01d80de1d48199071c07601e40df03781c61d482e7606803a55942b725f9851071ce5e1d480de01d807a1d495260ad95de5b381c60d082e6602979a292a79d0adc0de01d82b6071875a1d491ea479a276057933e15f96cd071ce5e07141fb39597c5071c1c61d495262c280de01d807a510979a0b28c7a8ec8d4e35e864a07e9809095c07663041c70718e561d4855d071c2561cda1821d494425b39526577833e071878e0d743a7529827a4ec438f44f803a47843735e4803a542436301d85a90d7e1328a642e70b782e50cec2de85f431f575803a52742e714aa2ea36d864e18d866e83d40df037803a1d6815e15e94e50a6c03a1ef816509cc4121038aa507bd08e01581ee0fca11d037c752037422b1f99641037c0de36b8c7a8ec8d6a35da9e224fa85507ec49209e80ee3c840df0379815071c33e6a8a20a9d5826e602a9b25fb40df37480de095419b0669811070c076604419b00e9559037c0de1d4803a05940df1d491ea479807612d8e1a06687aa1ec835203784b64cf91aaa3d419b1d4952601d98125778a5e85d96ce05ee79e5e6416701d92e1037df4e0d487b238690da8e798fe6db8dba08d8d0a1db40bb25f95e9024c09202e40ab2b49c1901dc07602a8f95024e2860fe4077024807605e895e1cd80de26381c2071829a066816608aa84a161419b066898e257803a07e8586a6d876639f823b0cfa26a84c8fd907ec03aa1295d9071c0de0708076263809225789761cd81c607e8166260822a257803a85d8e7e09c93324ca93164ba8a662169a020b38da208e42730cf803a7799fc25e296c694d8ed908ac982257803a573822a086835e3f08e7e68041fb386895e00e97e64cb95ca078833e26097ce706856e3719785071c17a03781c2263809225d873626d81c606682828988fea3ba8e9a3658361071c03a09c41c34c78075037c17a024803a01d87360a68b1607080de6f181c6159943a08c973621fa9b5071c0920379bc6070829a05e8076257803a1cd81c62a1a9b61d9a17689b8d4e19993aa066943650693e60cf82ce07a90860e341c700e95da50f888ea2e40df070829a024803a01d817a38689762cfa10e071943e037814e1598a722c6898226382e65f7933a31aa219071e99e01d41c3024803a01d897637481c20ce8059070cdd20a6809205e80761cd80de070833e8448199070c076024817a00e8dd203795a607193a9037c9b60708e1a00ea10e05380dd071cdd20c8417b02a962a024803a1a580ab01d831e858831e02a8076257809225d8736118817a07181f902ec0ba77d97c61e086ba5aa41c70cf818a69881c6692898e20a837220a859a4c341c70cf818a386a31669881c620a83720fe85a5071e516342a15e2898e1a12d8b3e165417b01d831e698960a024846206280760c79a6202a895e25d8736857879a9458a1a289817a0719a4a20a898229483a5071cd0a0628e1a69884b625781aa2cf90e24e88f56)))) (q (q (q (ReplayFast.packedGroup 6 0x55694a6539a42231e8daaa2784322819549046c7561fb87661ff9a4213e98c204697765ef92364dc923e61e9602004a50e1af82ce0cfa2f23bc8ef6316902a3daa2621a1868a20a85ea17b844a29f963a0e08d5e612848e121a7ea24a811609aa1d9046da4213e98c21d587ee1d9915e62f81fa06b833e8bc820a403874a046988660d969225b984d046ca5e0464743556920651b47272e58c6636ca92d14cc42a01d8976260853234ba4951c8dc66381467f119a63219f414734c852ea6b9cb2051426b9138d8a27982690b6c1160b6426b82ca01e129826912ac076594433b0cea1820f8433312a92a61e183311b7d3264af87824bf46c71218e5212446971d5a4f91a3d7ca5af9bce5e7466b2a1964659e856f135908113ec7568ff44d31e0878a5c344ab1e28331116d60202494a50e9c04600a8406103a6ba06f8cea14943671e39899078c1e215b434b888a38d0ccd2e61e392a90c0c78e9e342b7640956108ed47a4fb9266513857251642372989c91046cf1a07e40bb76985de76a409302b882a02480ba174828204682b6362821208e82361e6a51633d8d1a89f8206486985e5bb97ae3549cf508dca4a2d3823607e423b02b882a02480ba174828204682b60cf8b4e1e4a17662e81de932a11208e878e62142b7a579aad07fcd1a57d411b20a80ba0a088a102ec82a29280ae02e811a56b834a85da93206b411b037a3fe032c0ba024882a2c2a4fe032833e07f811908de79e62e41ff20a8a4a07fa79e5c341ff0b3882a2928459046d7ca5af878e6f3a6c65e789565eb40cb02480ae457959a2a5964615f833205740bb024882a29280ca02e94128be90163b390123b7900e082833e09e82c68d0a96e0d940cb02b95ae02ec0920378b4e02b82126fd4093032809207f882a2d3a28a02e833e046828291b98be3f5a176082932240792f9046c1fe024930d032c0ca858809207f882a292930e0a0937e046a9320c09321046d37e49984aa48140cb02480bb02b92b9024c82a02480ba08d833e0ad80ca0f3a8da046879a13487f61cda1125f187825c2411b0cf8a4a04681fa42682ce1cda59264440cb20a809202e82360ad833e0e9a1761e680ca5f1a28650a43a7621a2869f642b70a08a4a38982b69f683cea3681fa0c0e46a1e28da60b38ef6644869692d42b7389920609ccb4e1e398b908dc0ba02b915ea11882a024828202b80ba944a46e3fa8e86457a17607f8d8a0ac84fa8048b6276040bb20a80920a0a16202e827208d97ca0b382b651e9a3aa2a87361d9a4b50adc2ce0c0423720a809209ca162863983a08d82b509cc0ba0cf882a02481fe292866a0e98282292a7661a3827291a878a3698ef664486973da860696342731cd827250a8606557468f62a9aa119ac82a1e487ee1cda50242640bb02481fe20a80ae02e95be0e980ae4ec82ca0c0c6ba96840bb20a809202ba18e02e95e1032c82a9328a4a89a909a3b893c619a409307f80ae56b80ca85d80920f384d25c987825ab4093858a17602b81fe56b882a8ff87360249411032c0ca07f977d032c1fe20a8e2606b830250480ca0e9da3a2a5875659186a10c0ce2606b80ae56b8b2e0c097261b78736940955d0c0c2c60cf8792863974e1fb873677d8e2e0c041ff2d380de0e981fe8ff98bd156c78e1f544fb02b95bd0e9c82a85881fe4df80ae4ae8a4a2d383a64c882ce116c78a44e43a71e4a8e243587f107fc0de93a87920e9882a68e876629281fd0e9c0ae0379a3a20a83a625f898a6998dda57a433b1e483390d2d7269e796ad09ce7669689429089e4a2801967d07fe76644e40bb08d80b9032ca9682a40af2d3803a02b81fe08980ca11682120d4834a09c87b23ec8e1a85da39e6db99fe7d38f560748dba33d8d1a0d1868e1738cde2a985ba13e86965fb855a297a7ce5ffa56a403469729f884e12140cb02b82d607f8b4e11682120d287b23eca1768e79b6e2868dba34683461a38f321738aa62fb80ca0cb468f0d29b6e34681fe2d3845a0848fb285d8e1a0d487b27d380de6d38bee99b80ca874455b07f8226156445b08981fe02b8b4e0d2a936465443342081f610c422711681fe00ea99e47b822516fd232861445b389834b07f803a479822508dc28241e42272d381fe01e81fe00e845a4cf8b4e08d85be258868e07f8b4e0d2922e0d4894e306818226980ae0b58b4a1d290223ac8c7a8ec866e8b184d635ca01a2ed8d0e22da8b22be81d2276a98608945bf00e834a07f97422d3828216f868f255912916fcb4e41e85bd08dc1fe00e80ae116933e08d868331d896e861a00a8ec42372d3803a44a82364068749116c72202b434b07fa18202b8b4e2a596460d2856a0cc845916fc94e306445b07f91a90dad6460cc434b00e80ae07f933e2a591ae0d242eb0d0807908dd81a5f897fe0d396cd07fda4202b41f3007803607f40af0ba80ae07c836a2c282350dac03a0ba944107ccb4e07c82ea0fca1790bac1f202b82ea38687a61a542eb) (ReplayFast.packedGroup 6 0x13da12687402b013802a479404f00e9145011c1464b3403f10384069ae862d00ad1a20b3803e0028406013802a011840a10484860bf81ba3cd82aa31e83210bfc4061028486002815e2eb840e00a8b8e1049a1e0bf85da19d85e231e8d8679042cf2088792471403f468803e002815e0048746451403f002815e2e9840e101802a0118b8e94f98e200f8cf106ac3ce0029a26049805201281aa4e141f35d0803a53f41aba038b7e11b405300b803207c404b123a812120402f134802d00fc97a06e402f00ba8fa2ea802e2e28bb249198ce24fa51500bd1ae435802e22191e900bc00a00b804a06e81aa2038ba220284b200f968a014894500fc796002803e00b8b9a2e2a4ea1118c7a1a8a18e8f74053349800a057802e2e2913666b80de111403f13483ba002815e0e384ca06a8b42652802e2ea8052012803e453923e43591ca02480ae858817e1b3a0664949bae17391a60b3878a6ea8746177a4b50efce1aa5443bb47a803a453438f13e99a60ef83ba0e380ae39b44fb68a850e0f584ca06a8b42652852644b84f9149c8063fd923e024914d13ecb8a0028ba233c815e00b844613e87e645390b241491ca494802e014804a00f878a81945231f78011143c4d20fa44fb7e1815d134c95e06a44cb00b804a4f34467143a309113c2ca93042a72728d7a0a9444b222889a29041ff07f8d1a48541ff11292ba07981fd112cd1a486443f1038fe50e9c6ae1ba86a90d3c4ca64c430312f9b7a26f9c0909ce1762d382720c083a60d398bd0e9c00a85d8302057857e4f04303a5182730c080ae1e487ee037873685d8b0a0248a2245781ae9f6a86a298827659d86d609c98850c0cb4e0c087921fe9c8e6308db690883a60da83e10c0cb4ea2383020ee939a1e787ee6d9a3b20378a7a35394fea0a882910cc5f676a442b13684ea76e43a76d9a3b229e94c69ac436b1e482361fe435f6ec84da6e8434f0f3a8d90cedf863cb98e1087cb4a29e8352170400b0ce800a08780de174821212d87be004874e3df8f46167430372398c108dcc7a49c421f08d833a5dd82360ce836a11382360ce84fa620923e48d955a5ef878a087866e0c087420e9856e61a430373c8009087c2360ce800a620878a61e821e0d3946d08dc35e08d94fe50487568ff977e0c0844e5c9430302b95ae0adc78a1f542370d787568ffa4fa0ad8c7a8ec866e42a83a6113a9e235387660c08092135908244391ca08d916d0c0d39a559914e529950e420a16a13588290adc75693ea3fe0ad915e1d5a3fe93e842a9f68e5611381fa298970a1ae830110ad886583947a1b5a4aa63142b71d5a3fe0ad43a71d5800a1ff8c7a8ff824a34c824e259852e81c99990dac75693e96010d7c00a0d3c75668e433b00283330f6864d08dc2761ae82350c8c4069c496550c5cb2220d426b0cfa3da953423b3599119051dd5a17f86021759d2104bc3321b7411b4a780924dd410b9cb9879002c00a0429176042800a09a8119042c00a046810a2a18369042c12e051800b113810a002811a10a8382260867e29c8b1a14c801e8139385042c11a0c8800b046800a08e800a046828e1e485b6192871ea38a2da10fa529002c12e04685621d999da0ee810a10a85d213e98be9cd838200280ca116846661e97be62098320cf82ce09b982a300963a5db400b03783a610a800a2698a7e0a8865e1868d6e1c285261488cea72c93860c5a56e9c1a5ae1cf8c6219843230f599d908ed9da0d783e1042c11a042823a2a1844e0da423b042811a08e826b0ce872908ec10a04b81470468a960da410b113823a4e6814674c94a60b195624a6950e1b2810a539423b12a814713e98c1046c11a01da3fe74c834e11381465c9977e4c395ae91a8efa3f38976260895e5d5974e9179761051c11a09a80761fb844e19383d674c8b3e08e916e45aa3b225d898237a8c7a0e0895ea1888422d5814508ec11a01d826a1fb8766113864e0f5834e8ff8b3e08e920620a89a62c6897626083a631e866a25781471a6814508ec33e08e426b113834e0469d3201da3fe09a8432112832250497265de95ae6ae80f6260974d0c8c11a01da3fe74c834e09a84320c897c6582947694682ce1ae82769e3963a29a984e25a98350c8c43206584d24ec832220a89762608b5e57a8c6a88695e1134c19601d833e1fb8766631823b260895e08e444b5f298865df947a58386be29b84d29e344334de92664df92ba4c8930e0658a6e1e2a78d0d3c11a74c929a53f94a619383d6113939a9d9950e53986ba042c10a6a9426b12a811b113811a04bc7561a59bf5046c4fa690811a19b826a04b92364dc923e62096025c0833e908a3b20e0884287d85be07d983215c985904bc26a1d587ee1d99a420248b0a135812e31e83a6a27834e0cf844a1a393210d3d16e4ae960e56695e210c874a57d900e3f0834d112c2ce919820a403874a5b6983a4808432281982104bcc82861812e7f78dfa28f89de83d426b69091464539566)) (q (ReplayFast.packedGroup 6 0x24e40ff029804a01d800a0f980fe5849d1910cde1610c9df925ccd3e971444f8bba1fa11349332d0893125ac8f683c4953351a881251c7de00aa776351a06a057ca7a057494300a86ce3908576911493f3908079072cd22037802a01d8c7a07280791ead51a0a694951d0c07657b97f60a6c29a00e87be01d85aa00e82010a6c29a1a1c03a1ef83610dbcc7a35842b70a480550a6c29a386803a1efa40a33d82b6a5494e61469bca91442b700e807655641fb32987e9012c07601280de5dd417f0388741012c0de251974203794fe05f895224f80de9458cf6346804a4c3a27e5d8404b05fa15e9458d121e6809285882723498a1a25f81aa00280de07e886602089ee1ea8a2a11b804905fc2720379726037977e254893e25080de05f81aa0ad941105fc0de53f8686037930e254893e0cf8b0a00280de1cd817e0db8eda082a7be91a96b11a1c2721a1495303780ae53f466f19b86a1251c03a250c0de53f493f03795ad0edc3b68fc439f1d6839d24ec0c616a893702b981124bcc629c2491b12f9a5d1f5c07603180de1cd85aa604974202b8282577a46e7ff9aa112dc4b61f5453312d853115cc4b62a4415f15c815d012c4b6012443f10f815d0cec4b60ce43830e0815d06dc1b6057400b002815d04ac4b604a491712da3b91a8c4b61a840d712d80d519ec4b619e490712d9211240c4b62f648ef12da80d236c4b627e48d712da3791b4c4b61b441f707d815d234c4b6234476f1db815d0c3c4b60c348cf12da7b122ec4b64f448b712d9705094c4b609448b312da62122bc4b67cb48ab12d9179228c4b641f489f12d8ffd226c4b63ae489712d9625222c4b64eb474b1d2815d221c4b655c487f12da9dd209c4b6209465712d865521bc4b683e486712da301217c4b6922485712d8cb9214c4b698e484f12da6e5067c19e057484b12da695211c4b628c484312da4cd194c4b6194483f12da1e920cc4b6240482312da105203c4b6419480b12da06d201c4b680847f712d9fd110bc42e057444712d8445147c51e0574513144815d141c50605747f3336815d1fac4b633c44b312d84b11f7cce605745bb12d85b9129c4a605744af12b80551f5e37a11792a22c89fd51f4c63e18e83011f3c00212f84ba67147c313984be6fe442b10a87b713984be6b1442b13984be6ff82fa6de442710a84e613a9c6a71d89be6e54303623830210984c275189be7c64303139830115ec57a7919e5e1789e4910ac42613b9d8a7e989be7ee42cf10a9e261389dad07ec1fa002815e08a800a05781fa01d80de66b93d20b387b606b87fa090a8011edc00a0579c8e1e6a15e447a02e4fea60e19c97250b3c00a05781fa66b93d208780de0b3a15e80b9a0a98347a720a827e0a093990b3c00a05781fa66b93d208780de4fe85de184a60e7aea65e09c80760da82ce630468703797250cdd8c209d82ff9f6946d087c00a05781aa037821e07ec3361a186f61bb80de01d81aa002815e1fe824a63081ae1e982fe09ca7da43d86ba07e47ab09387f91a1c00a1a147a700282ce1a1cc7a0da97050b3c0de01d81aa06b82ce51b43371bb80de00a9c8e4b6874d0b3c00a05781aa037827608786f60bf87061c086ee01d87fa09284f61a182ce43783ba0cd8eb9087d9ae87a906900bc02e087443f00b843d06dc02e06d429700b8295072c02e07247a300b94d51e7c02e97d42e300b82e11e1c02e49a477b00b8865038c02e038476f00b8841166c02e166476b00b89f5068c02e068476300ba7b51d7c02e382475b00ba1f51d5c02e363475300b8f0d161c02e161474f00b8f551d2c02e420474300b8df51cfc02e923473b00ba211067c02e067472b00ba0b11c7c02e86d46df00ba1451b3c02e88846af00ba1ed1aac02e806469b00ba01d1a5c02e2ed405700b80550f3d8520cc8e5661241ab049a8a60f387fe03781a91a3c6ee1ba9a191a1d9ae1bd9a3643d467f1bb87f919dc00a5d4466b1ce9525198c00a33c40bb1988ff202e46637409d061769cf9197cbf69dd464b1929262677464b176860e69545eb13098d9170ca9638045bf58785ea170410b03780760424533490846201386121839fce14c85bd18bc62e71285f6707462f176860e70c45ff2c8a37297189f117bda1e49085da17791dd17ac61217ea625170c4c243245bf7f385ce7509d56009860e98e9d1d16dca127a1457b15e9f121769f0115ec60e17d9eed15cc02e591908106bc1ae5dd456f63984de66d4563118858218491dd14cc4c26dd452f13185261778579149c4ee6fe450f13b9b810d2c02e00a879aa6da6ae0d244fb1439951132d95213e85de132441310485267d285fa7e5452710486121779f71143c4fa1789c761309f3d13edc2e1309efd134c5de70b44cb52b9d51104dd9e75985e275f440b68b84de70b41aba3681a90eec9da2c9438f41a9eba18493f90c8d9b613199d50bfd39e2a884de4f642cf66198d506eda3659c8aae71285f66f54147002815e595a1ea) (ReplayFast.packedGroup 6 0x69d85f66704087137862d01ac20a4038efa3f3a6c1017c08610b8c061448286002806a31e805e35380fe01280de0349b6629e82b20418076012803a0a6831e4e0a82a08c40d3021842e30185120a1800a01a8c7a01780fe037802a01280d203882b2049810721c810673f412700e829a52941077449d166dc8bbe05083fe1289d0e231a099034c0de0218c06a18800a03f805e01a8c7a34c842e0a18076353804a1ee85aa031856a041944229e8276034812673f40d329e8c06037802a45fa86627685860344127037853614e9d0a6689dce45f8a2a097a5ad041c04a01d80c625888726ab9811034c9b2009804200d807600280de00a82660aca8660978d660388d7224c820e774a31a0348c32290999e65f854615a40d31aa843e1cc408701a8c7a017804a0378492034922202ea65e36d8085034cc7a03f8d32121804200981062628f8225b895606fa07213c4087002849212180d203f80de00a804a48880ba99786f61ba86fe1a484f2474819e06d808633f81be255815a049995a1829991049c04a057886a01d844a7f5812626d8b25057d98e1829955056dc8a4898e7d049d1fa743860a782410731e806a009a3de049848612480fe3818d320918a1e30d8105049cdb636ca89d01ac05e3538076002a84a01a82d286882921f58961041c0fe13c86a6a2740b365e9992176998901ac05e31e8106049806a2a582da03f80de00a80b1049c0de00a89662d08a960b680fe01d851206d81a6124a5ee048a56ea59815a21881f6850a19240083ba35c8739041c05e2a582da037802a01d8106144819e06d93be26441070178a960b68c7a03f80de00a806a02cc49213c8122129805501ac05e2a5842e01a8db60b7a43e11c83a501ac0de997805e2a582da037802a015800a129872aa1283821ee87320fe86a9017cc7a00280760f9a2ea00280760f9a3a2037800a01d83e60fa812631e849210ba0f6a24a4b214482860dba84a0848a960bc80fe057a00e0ae89b60728d320dd87ba96b80b201a805e15a40fb21d8105017c00a1ee80766b9805e03e8e963d280c6167406b15a9ae60ca806a03e8e8e3e3854a154432b71a9b622de9c09072cada2b78329057c0de0498c7a124a0f6301836e2a580360a4872611b40ff01880fe037894503fc0de00a87de03f874e05780760029a71063dec61539f4103fc6ea01840db01d80a70028079018c7de1fc80de00a80fe03686ce0188d2230a86ae3904063036800a02983f601887de1fc818e07241ff6f485e26fb41cb01280de01d8576250857aa3d854279e9e8e1789ebd063c0da02980fe07fa1768c640db34980de01280a60fd818e15e87c603687f201d800a072418f01880da1fc80a601280de01d800a0639e7a7a385e27af87c6072c07a0728e06275893d063c076002818d0e7c31a0fc418f150856903fc0fe01880a60638d2e76d43971b3a855063c0a6036818e0c68481063c00a03687de0fd80de00a80760ac83f20f982120d48aa60e7818e28e83961cc86aa3498d2e310439f037802a01d800a1db8079063c3f62a98b4a03f8062029851e0378076002807a1f787f200a839e063874a3598979063cc5e30c9be279599167ac40ff31180fd02dc20618c406302d80622f283f6029851e012862e15e80729a381423c48ea60f482128ca803a06343d302d8062037802a01d800a8b883d2303874a87980790f4c0da02980623118492022851e02d804a18b8bca9a38f164028c4a313886a8f7831a10040b726580da0f48e820188bca0fd851e037842213f8c0e9138c363748c4a40b90328158f069a39fca70280b671b44ff03787c600a874a13f8d6624fc0da037a4220ac44ff037802a1d28d421f1807600284fd108c99603787c603687de00a80760028422374a44636289b627591fa24f886a26644231088f16402899603787c603680622f287de00a80760028c4a3158c0e21a874a350897236289d624f899b483807924fc07624f497303787c69088971265c0a60188c46121497337480de00a8c4a303874a35982b1018c15e0128062265897217d9f9125cc06205783f61479f6a70a9efa2f7807205089727f24997176860e7da406305780da0f483f6147804a3a080621769c2a7d69efa050842225ccd263c090ea7d940637e29c3e7c284220508f028158d260189f8d1f1c02a1db897107fc0d2124415f1fc800a07240ff0298485036c1fe265a99e03780fe00a89961db83d2029800a012807686280da1f185aa258828275d9d2e1769d6103fc996037802a03f8d66057499707f83f60028076261caa601e41ff01d800a07f80fe037a5c634f87de91184ff9bb807907fc0de00a8076002876e07fa4220f941ff34980de00a876ea0c8d2e90883d2029851e012807600285aa0318c1a510a0ca09d9cfa74484fe6dc41c707f8d1d03fc0de00a87de1fc800a03f81c61b38762a1540ff03f8a96037802a1dba25625e40ff00280fe24ee99e24e497b1f7874a1aa8d4924ec076))) (q (q (ReplayFast.packedGroup 6 0xe4803a55487be1628a4e205809e8ec8d4e59f8fe25a38fe23ef8fd63f088162c39ffa0859a0106dc8ca4d892b607a92f5069c6aa22f8695068c1a219a94fd068c03a1d19741067c6e254d41770848176485419744d884e94f41774869945027c03a027415f002855d056c71e37e413700e929903ec71e2a7408b00e954501fc35e1398d05018c92a36240531ca872d013c65230180de21f88a20238062a18808a057a81a35080520139afe62781a205d404f01480de057a81a2e794c601c8dd2018804e21988a2012865231e80fa231857201f84ca7659d9a088884a3ad9c8503ec07231e80523748062037886619480fa76594aa76640fb01c8c7a01480de057a81a350808a301a8623748866228865203e94aa65a9b8e13081a275240fb01480de057a81a350808a301a8622288652056996e068405319480de219806201c815e531a81a012804e17781a60be8dd22288c7a014857201f9f627d7822203e405321f808e013807231e80de219806205794c6a06804a17781a63508b9e0228dd200888a230188c606784c20658702210884a04d805267b8721069c1a6057c0720378866194994e0148a7a018887e0238022228804a31e848e6d9880a05784c9069c08a0378c06a18806221f808e22894c6a069b2e62c9aca35084c26c681a31c080522be408b2b3882602288de15c419f70a94aa70941977be94aa7bd41776be84c26af415b75384c26e4408b2b38c0619480de219895201c806221f808e00888a2012808a13241377d89b2e7d79f6e04d9ccd022c15e6664073018804e03788a221f86522798d8a020a6ae16e808a195892a20ea15e01c87929ac408b008804a12c84c901cc04a01d807101fc4d26e540630188c06013804a03788a214b880a2798a229dd406321f808e018999a21f8022330815d018c87e00880de018407301c82fd013c5ba0378c060d280de228804e194808a21f8022654807e056815f11d884234c415b052808e666414b01280760cd407f037807e2a58a7e362408b1439d7d01fc0de228804e21f8022654808e194832e28fa422018e6ae12c404f0138062014c87e023801e01f404f0138052022882615c8d4203788660528c06194895221f80220c3873201d87e6261897e0fb414b0138052022882635085a615c8d3e049cc7a3818a1225a408b01d8ad216e87e623d86561428b261cc8a22202405321f808e007805201fc8f6037865615c812a666a806288846d014c0de228804e19485ba21f808e209857225f8d422e58c06219895201d834a01487321e480f21a898bd014c67e16e404f21f808e009802203788a21948ad62bd804e1c0882634f85729bb897e018807e16e80de219840601487f901fc07696f40632098d3e03788da9088d89014c04a01d87e603c875249998be653936e09f9b821309d41013c70203788a2654401736d85c1003c4b6a79400701496561748016013922209780060ac8a7a78d800e022a866018826e192802a13585661da821e051813a07e406301380065958016174a2d28b2404f005800e5959e3606a831a59585d2018867e01340070058006595807e0c69da501fc016003800679f9e3601d96561749da61f9891201f81260f88242013830e68b412717496560229e36a1989120ac87e6496802a0f082e2222a3a603889e2314407f1748196378869e11e9e7101cc6ba6284063235a9e64a8891205589e20c585b298340171749e36192965600380160018d3a68b4053049800d005c02a005824a01480622a8883e98381aa199406323e88e223f81a298382621c18af9005c8d6a7992a224488f20c5400f01c80e20019e36141857a79f806279d8bce595800e78e807e14f853a0059ca901fc06279d807e41190568158f4e052858e72a87ca005dda60059e69003c06279d8c8e14d807e4119056821a0563d3849e163800e1ad845101fc06279d807e08485923e18f3901fc06279d8c8e002807633288c66c09caa2de815d01cde36018817613c800678d806279d800a79f8076595807279e807e79c87e205690563d3859e0848222057dda60e79b0d056cc8a79f8bce5958cca10688c63e99e6d01fc07e4028f4e05687ca1bb9e69056c58e16796f2155854e0849caa79a9e3a37b839a76940730018d2a79f9e72378800a37e87e2605400700180e278d815a0189972176860e59580722f5800a9a38f123a9815e069a32a067803a82f9cd1069c0760889dfe0e79b31067cbd601c800a01da32a1f29dfe1159f55057cbd69a38f123a98072084a32a00ea0be77f823e734400778d815a018997200285da183807659585d2141966a15e800605782120679cd208b9dfd067c53e2dc8495057db027f1a9660579cd224482d62de83a20c69b31001c15a78d88c60189972141857a3238bd633284a241380063c290f9057c3ea77f415b176860e1929e36021966a13884ba7dc9f0211987021c188e9049c5ba78d4107041860e1769a59041d9e217899bd038c62e07f40d3) (ReplayFast.packedGroup 6 0x1b83da04e8086051800a061857297181ae05a853285d98c105ac06e05a87e604e81860f6802a2ff874e630416b01b816a009418701b813a0218146002818608d822f013a3b1061c3da06a800a1918196225801210a939905ac3da05a413b01b802604e83da037816b00284e6004413b02f8009015c7ae54f81864a4403703787d21914027002813a0098c9a1fa402705a813a021806e051800a00d80761f9804e08ba3b20099bfe711854262e402705a800a04e80360378446009806e013a3b215c87e608b851601280760218146015805a06c85ce09c987e5bf9f361848e0e6e241b316f90ca1779c31015c16a002813a00d80de111802601b804e8ec85721f9822e145804a01d8086051847601585ce16f9f3662e405701b8036002816a013a3b204e87ea037886614587e601d814609ca04a1a789ee1be810a2c9991a647a07d00de4d20028146021823201b816a01587be1fb825e0948d2e00d8246304827e1ed808e9a1824e21482621748bc6312903a3dd81b21b9427f00280561ef80ee09f87c2175828a623865210a86e63de900a315886a21da05a098428b1758bc28428d36302903109fc00a1ef880a623a10a181903a06b8f7618e842a1b942530078b4e0978146021800a08c816a1ef8d2e26082468168c120988bc6094426312f9c0908cc23270542530948c49097c146021800a05a87be71680122d3801e34b8982091a05a7138bc680c825340e9026399424770384be714423312f9c5904bd2764bc827202b812d08bc79e2e987e905ac146021813a002864604a857205a81ca19180de3648a7a31ea8021219b66a26416b04e800a01b814602186461fa8c9a037802a1f9874e58c85720128076490846203885321838dde1be827263598da6faa07e38c8b26288987d04ecbf62f98bfe2e1808601b814600292421918462037804a18480e214c860e1719b764968491038c0e218b9bd502fc0be3729545021c086002806e0f58ca61fa8bf62fe99ea2ff807605aa63608a40873298146002822e08c804a14286f61fa8bfe2f9813a532808631480e26f54233329800a0a28231090c57e5bf42330028ca621b823108fc4da63542331fb800a05180120439a3e18181ae1c2862108bcca608b8661043c232139810d08cdc361369bd508bc06e2f98bfe49c407f79899be001406f01b867e01b8ca600287ea2ff814601f406f1ff806e051867501bc0de002885208b806e094896655a422f00280de21480262ff85721fa8c9e1e5835285ea249051c00a05188861ff41bf0f3984d05dc00a00487466304147037a52203f804aa7981aa20f81461bd850a595414703780fea7981aa20f88ba15ca522012807606f81465a085ce1fea17608b836a05298ba05d9c7e14f9d1d06fc0fe15ca9e603781aa20fa52201281be2fd8c9e26285b2a208ad608c87321f980b908cc0fe1ba88861fe417703f804a15ca9e622e80de06a883e948858205c81be9ab84ba75085da74f836a173417312e9d5505bcbf6971a44623a857105ac62a18581ad04cc7121c388e903ac17648692b902fcdca02f40e721592c5007c01e193405b0169c723779c3d016cdd655f40576ff84be70d403701584e600d405722084c298a9f1d007c0760f68976002a9e60f587ee374816a2d589822578d2e05b86461e4801e2b98aea000872e246880a0bd401f01d87ee1e4a3fe0f58dd21ef83da25d800aa79816a2d589822578d2e05b864681688ae016969a2d683ca2cf801e0238132515a63252c830100dc03612f9bfd00dc4be08c401f2cf800a25da9e601d86461fb879205ca3fe1efa05a22b805a00d801e00982ee96b848d00dc48e015803604a846d015c07619188ae00f8b3e01582ae03a80e611a83023738a4105cc032010835a04f82ee05c848e2b8a5ad05be9e601d8b3e05b830e04f92c6269a63608f84e663b8de6641423fa7998f64c4925505ac0760f68976002a9e60f587be44d9116257816a34c8cb226080f68168022010a3fe22b82ae3e68426016416b0f587be0f68976002a9e601d911622488ae0169136257816e1fb803e2cf8b5605aa6aa109a63298d80a201589b24b1416b2fc80f605a8c621ce42333799c0d08acca603d422323b8b867f341f30c3802289341af07c800a06b857e5ab41af07c930e0cc81ae012a3fd06bc00a06b977609c866d087c04a1ff414f85d814d085c976a79406b229877607a806a0e2a5fa280a7f5083c7da00440fb2eb80f905fca7a05f420b1168501032c5d203241ff08a800907ec74619a41f719e8009076c7f207d40d70358009075c65a00a41cb19580fd06fc86e03f40f712c8009022ca2e166401b2608e260e4897600e81be54d895e29c8b1a0278b361ef808a450914a552885a0728502889939a29a80f607e950e1dc8da60b286c216ba21e206881e3b18ed23d98fc23fb8fae1a2a2fe680899e268a25e3058cfa07681d600641fb06f8a726d941cb216803a1df85f106fc03a54d89760228e26)) (q (ReplayFast.packedGroup 6 0xb8828a0ac89a613589da29e8d725918779034c6ee01c802e1c087fa31e870601d824a34ca9e60f8884624088fa2d290ae0ec407f457960101cc04a03786f61c18056362a6ae01c89a601f828a13d89da226407f05580560378d8a1c187021bb87fa09289a64eea9e6235883a2849449015c0561bd804a06e80561bd804a595815620880de23581aa0ac8b2202582aa11780561bd804a01f829d015c0de096800a21982861bd86ee01280761fe829603488aa34c88460d383569fa8842241880e0bc827206d8056016c05a090435701d917e7fa83e10d3c00a06a8912210429709284890a1c25a0a1829600286f60128dfa22a80d10a5c00a037818e37e428700b825a00287021bd80de00a804a16d965606e82b20a58aa1096c6ee0d4825a16e8285096c07609685ba0d34067037802a01d80650d4e9b6072434f0d3800a01d81061bb87061b180790d3c00a07286eea6d434b3d49799072c0761a181ca24d8361072c07600b81c9032c0ca4df41b306c9135085c216002429f010885620183562be4293002822a10941cb031829251041a703195dd065cd2aa1541231d78025046c19604641171cfa2bd00be3b200b8a9601280de9088c7a6d98a3e36a891e045800a01381caa0188b64f793fa41a888a17785ce983411700ba42228f891e36a8a2e2a59b661a0a42e26e80de00a80760fa85ba0d481160e08759045c0de00a807643981da1da899100be42236a80de36d8a2e28989ba00a802e0c68122045872a8ec8df2a27a81a30189da069829d00be3b2908a3f636a8a3628b8a2628f89ba2a580de00a807637ca7ea1248516366a81a1948c0627789da017875a1aa91220d483b600b8cae24889910cdc0ae549432f9f984ea12f9f3d00dc00a0cb803620a432f2c88b050bcc9120c592a10b6c2f21044017013804a03486f6005429f0a78a7e0b642fb6dc9d160ff9d0d0bcc4c658742ef037895a20da0d10b8c04a13d86f60d342b7269a7e1041c00a01d810601e429f0a782b5041c0de00a81062fa82e1041c2ee0378e1a0bea14a03f802a87982f231b8c7e1d881061a58e4228685950cac6ee037802a1d882461e8a31220d42f301d800a0bb80de38682faa3d82a6852a17600a968611b888e0bc86ee31b876205042f3037802a0bc42fb03782661baa02e39142f701d82a656342ef0bb80da01280de00a96820bccc6e1d342ef002807601e8bea037802a0b8e6ae34a8395063c09a2fc8445050c18e15085367ba400f01280de0e3800e4f7410710f86f687940f30f99e126eb9dda03c9dc63238142041427b01d803a0a694a2398831d041c53699f40d310484ee09e90c901fc106034400710c807e76f85da04180050b5d54e00e9805034c0d269142d300e87be16a801a55942a701d803a0a692e2a6794a50a4d81254982e6140855a5b3428b0a2a68243d9a2e13b85de830428b13784e271085da102407f18385e201f410b012882a0428d52024956109fd95213e84c653e852509ec27a70c85de712427b18485fa7074017013804a005827e52b84c609e9c7509fc04e005804a53d9b7a09ec612654401701284c213b85d27cf827a75488ee2e188aa7ce995286a85e27bf9fce09988aa028886645f82ba005831631481aa16e427b1849f0d000c00212e84c263542775918695098dff63918c9a1b3425f2c58182730a8be09b8fb63244253011861a06b42472b38ad285286ae38586ce39042332a58785087c62206b41bf67e9b9502fc0be4d041b701d80be4dd41130cc8976002a9e6698895e08193a600781b625d80260028076314800a6da84ea6d740470119d59023c08e139811104bd33a00e929502fc0ca02f803a3979291032c09e02fd33e38980ca02f81be62f40cb065926502fc12e03280be0f2821d02fc0ca04b929a4c392ba02fa33235e932267a8dfa91a88120a9882e3118ef6252934a3ea936629a887902fc9764a6936e09e8a560cf800a02f908a260a75d032c12e389929a06b9372a7680c904bc12e08c812e01d92ba0f287fd08cd29a4ae80ae4dc412f00282c608c812e8f5929a1d1827609193221e2a4b64dc424709c937104bc232065800a38982464a688c21d1a86a1e3812d091c5d201da0824db82b2a79929a02f9a0d08cc1960de83e2002917625d8026a798076174800a1fb91165f0876623486ba4db920649f41b332c8d31065c1b20658a7e6d9823108fc026a7993dd08cc19606c81cb26e800a0d086a106cc19669281b106fc01e4de41b338998bd065c19612a9371065c0924a641871c287ed05ac41e63d84ea643414700084c212f98f504ec82a50e803a4e5408f08f8111021d61e13085be06c9c4901bc56e12e85e9009c02600280be04e8026021806e051800a06a83da05a818a06186462ff8446023800a065801207b842a4ff4187009800a05a818a01b813a00a87e60618bfe08b874e06f418701b818608d81c9061c00a051808601b8572012802605a818a0f6813a14c8272612416b) (ReplayFast.packedGroup 6 0x26b87ce1038ca61a5405b23f8129015c0021fb404f00085e6087404b1d1955900bc0020b340170008011003c002445400744d8003003800200180fe01380de214884e94880560128016009a3b23568256042882a0a09d561309b9d005c00e01d81ca01e400f00080062ff80de00a874e03f804e213a522015804a1ba8085001c00e005802e001824e436402f0188066005c076005800a00b831e0a6981100bc0160028076016802e09e805e01ba8f6157850285d8a5e05e406f0028165017c01601d805a00b80a5016c0160028076016807a01d8016002805a09e8002003847e34c80ee34692e2a3d855e140851a51080e2297833e07a9ff1016c076005800a0f980de000800e11f8d3201281ca0ef8d12342805a25f896e081a2ca07182a6017a7ee21c9c79016c016002835207280760f980de000800e144805600a804a9a186ea0a9817e21c82b20be9cfd003c016002805a0a685020038067005800a24e405b003801600281ca0d487b2003801600281ca0ef8dae00b805a06e80160028002144800e00b81ca36b83be0d48766386a40a33d805a01d83e6019806e08186324ab406f005800a00381ca0ef802e0d48766386a40a33d8dae0168066573898a25f821aa5095c9019cb0a002804a1cd833ea1a93e650d81ea0e1405b01d8e1a548948a53487aa4e381ea2988aa9003c06200383aa001400f01680160028076018a176a3d82a64b88d3234680021448066262897e00397ed019c0760fa80b64cf406301d8016029405b0008476005800a01d807a00080de0168082065405b005800a01d805a019807a01880e1019c016002807601e80022fc80de00a874e005800a01580760a9888e1ba8762050a8f5016c002005800a105804a01d873601680da4b882f63d8815d016c016002805a09e8002144805601d80f201e806303780020188d5a2fc802a386874e1ba8329018c0022fc80160028056037802a01d807a01986ea1d8a8560918892503405b0008bf2005800a01d807a1ec8065005c002013805601280de018806e01680160b6818e34c80de000885e2e08b7e028a9e62538d1d028c24a1ba87f9016c06e01880de000886601686b206a897e20f405b000804e22a8dfa20c8b8602880de2198056012807609f82667f382aa064827263081aa1eb805a06d406f018800201380768ec8079018c5ba000804e015804a037806220c8b8601b827e85d9fcd01bc00201880de21986b2092a939018c002013805601280160b69c8e03780022178b862d1a7fe1be85ce386944a22e400701580de8e79b6e0018aa5003c55e0038a5e5e6a79e577400f01d831e0dc87425f68da21e083ad001c7b280b8d1a0d140030038002001810600080fe34ca176428400f00180020364007037800200281ca0d4802e00a804a01d86ea1ec83e602e817e0ac4003001800201585ba06a823d001c00200b80560378006003a5c63628d8696e8bea590831a124400f000805601285ba06a80624fe9a067ae86fe1838322003406316e800200b8006015804a03780763388156630806214c8792037802a00185ba00081220b78309018c5ba06a802e015804a037890a222890e20d882a042a6020a0817274d400716e8e1e2e789ae2e1800200b805601d81aa05580062b58ade1be86f20d687fa01880d201b831241d98a1018c02e01280de22c93ba018965501bd242687867258c40072e1800200b81566908e1e26b805601d80061ba8d4617298a202c93de01b8462239812502cc02e01d98c206a804a02c8ac6052890a20d82ee20a810a0a09975052c05601293fa44786be94640b301588ea0034007000802e38789ae015804a03787321f981fe200800602c816d000c14a00080de20fa0ce25f8889052c5ba000814a053c8fe009414b16e8002015804a03793fa1a3906a1fe85de983814e052a15e092888a80b414f16e804a1e985ba01593fa01285de98386fe1fe800201d8a7a05382360f8414f2d283c21b440e303780760538079034c05649093de01285ee0348561000c5ba01593de0098ce2335806e000804a03885ee1bf86fa03488e6118a3b29708109038c5ba01593de0098ce20558cd6490804a03780760ac80e20bf86d61ae98a209c987906ec03a07041930aa83160ae4157037802a1e6874d049c31604240d3037a5ca038a775015c0560028259015c05616e40735108e3651e4057015994201580de07c805600980de03481261bd804a5958d8a33882b601c87061c08d2e1108b22121a072a0fa6b625a4127015802633886f61c1870232980de00a804a08b875a59585a604940e3037802a03840d3015802632980de00a80d2338802e0ac80e31358a7a09d40d301587060098ca603489a62c880e22d28899038c05603780e206a89120c340e301586ee1fe80de21380760f8831a34e40d31bd8056037884e01c804a01d82b236281aa06480e101cc70600980de00a86ee3388261015c05601380d201c802e037802a01286f61bb8702))))) (q (q (ReplayFast.packedGroup 6 0x1ee405700096d1014c0025fb404f0008501012c00215a4047000803a4b8403f000807900dc002157401f0008022577800200d898e007897600993a6003804609797ea078a1765e14037000895e0098022003803e26383de010851a0008a8a00789760af93a600d82d661181e23aa9cc29f4978d00dc002007897600d97ed011c002162403f263803d010c002577403f00080225778002257851a000801e00989760af93a6003803e60180365fa403f003885a009801e0cf89760af8022078892600f8eaa2ca9cc200d80ee0b0826e018813900fc002007895e25d93a6003805e5e1a23237180a900dc182a2f8816030402f0008199008c03e00d802200e800e55683c64a6820200e931e4e680be168802e3b18f6653986da0c1403f00d8e62008403700080364cf83c600f403700380364c7803f000833660440370008212749800200da17625798fe07494425e69af21464037000837d00cc002510402300e8032008956100ccb4e038402f0b2a04500ac00603140270009525003c002067400700a8116001800e008c03a4e99559001c3bea678e1a001800e29e803a5544007000800e2a593a6001897e0fb820603a80fe72540079028cf60038a8e2a58a4606b93a685d8016008800660796da608806a57840072c080061139451008d7ae5e9a9425e7400f2a58a7a29193a606ba17600340130009811003c0025109812602979a2c0844d002c0020684007089861e41e40030158022001871a1c5803600c80261e6800e00b8012002808200098c2a768b264b199ee28ba41d000c00200c802600880561e487961d9800e00b801206a800a23080d200f984a580946e01d818aa76862609a403f002800200b80320098056008879600380d21e4879a1d9801206a8092a7682fe01f98a20b186ca262811e60d400700c802600b800500dc022003802e00d800a2bb8af221580b100cc97e000402f000824a027400f00380230cc8001003c02e003800a0158032126802665080f204c8066188400f0158032126800206a800a02e808e003870a08a80e600980220108b220ab861900cc00206a800a015879206b80da4e6950e1ae802e032800a1c2804500bc002002800e092802d000c03e000805a000800a00c805500fc14e000800a01580ba00cc70a041804e00f800e02580dd000c09e00c800a0008152227400300c848a015804a1e4879a002800202c880a8ec81cd000c04a101800a0158052005806e00086aa1e580320218089000c01610e8c0606b8606000408b00280163188d3234584be13a80ea7314087026969a2538915014c032009890e01599422ffa52201287961e6840600283e22278152073808a26e8a9637f863e02d404b0858033015879a00c8976015879a00c80121e5804a02180a2014820a0d0807d014c01200d80a6014833e0248b0a0d082a25c298868469bce60d405310d843a101800a5588052194a3b1029c00a3748161028c04a002857e5c0405318d828e26ea4361aa871e12b8051021c09e30b8055012c01202780561e5879a0f898be0d0811900cc0260018406012801210e803262fa3b231e8d6a0438d321a580f608c915204f892d00cc04a00280560018032058999a31e80d634c4033012800a004843610e8006101847e04380f600c81621d680cd012c00a00180820158b3e0398b56027403700d80561c2800500dc012009800a015870a1c3871204281022398035004c00a004882a06b80a6005804a09c808613a80d2028860617586527dc4003000832d043c00206c410b0008145041c002094408f000808d040c00262240ff000820d014c00201440f300087cd038c00214840df0008339036c00207b40d300097c1032c00262b40bf0008cdd02ec00219140b7000869902cc0021cb40a7000882a93480a5021c0a6002886621388520088086a018d8a2e586a1021c002002829202140a7000800a21994c6088830207c8425004c0a600481ad029c002029818644d4013000800a0298012012827213a874610180b202d87f623b8b861d581025f040b713981bd02cc00200280a6004865202897c1012c04a5dd40a7000800a219802621385fe2c8994e27c8d3e06ba15e05d40a318085d61399b7d027c0021ff4083000816901bc4be01b40775ef946e1b29879011c002011803e179406f13a9f0d019c03e18640632a28325007c01e0188112032406301893a604b406302780bd007c136007933d017d7e64cb97ea57297ce2499431016c0024fc403f0008bf6194805a19199220238ca61fa806207d803e4b1805500fc002019805e00fa235017c642197403f000865201680621918ca62fd87ea019897600f80f61e692a298d805e06a81cd019c002194805a1918ca62fd87ea01888de276808e64892c61fb4063000865201686463298bf61fa8976004803e07e81ae043830e017807a15783963798d2298f405f08c84cd016c00202586522fd805a01788fe65087ea5888c9e233a9e626383b9017c002) (ReplayFast.packedGroup 4 0x19800600e80162638011006c00600e80160048976014895e023804ea2f825e3eda9a22608089002c002001803a260801d001c00a013800602580222608001002c0260b4801a543801655693a6257898200d808e00381e200240070018025006c02685d82d1005cb4e000400b2638065001c01a000c0060388036021802e02b8042297800601e800285da79e01a4007000800a001a12a075a8323448dae0018d0a03e86de056400ba12800300b8002003804a00f808203180ae026800a019806e077a18e0118956081400b000898a0034003296805a01c807601f809a024802a015804a00f8016020800a9e78002025852a8ba823a2818d723178696076806101fc0ae0204077016807201f803e8eca4223538a3e6ab826e90b891e01bc08202b806d016ca5a012803e02080c602ba2fa01090129e78c5a0009b668ec8a7a35391ce01f405701d8e5e493404701080020169c9e1e08366015402b00a8045019c13601940030008349026c002069409700082e5024c0020ba408f0008519022c002596408700092e1020c00216a407f000896101cc00201c407b000a8f501dc002479406f00083e901ac0025e64067000933d018c0025ff405f00096cd016c002)) (q (ReplayFast.packedGroup 1 0x600e80020028012025895e023805e00e8976014898e0198182079a5663f18fd23ee8eb2a688982003808a2c6a2269f18031004c01a) (ReplayFast.packedGroup 0 0x0))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check1 : (runProg 6 (evenMask 217) (after0,get4 after0 0) part1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H4_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  have zu := m.upC
  have zp := m.poolC
  have zl := m.lowC
  have zb := m.bitC
  let f := assign z
  dsimp only
  have Z18:=zl 0 0 [1,2,4,8,16,32] (by decide)
  have Z34:=zl 0 1 [1,2,4,8,16,32] (by decide)
  have Z35:=m.sepC 1 (by decide)
  have Z87:=zl 1 1 [3,5,9,17,33] (by decide)
  have Z88:=m.sepC 2 (by decide)
  have Z141:=m.sepC 3 (by decide)
  have Z148:=zu 3 0 [2,7,35] (by decide)
  have Z159:=zu 3 0 [7,11,35] (by decide)
  have Z162:=zl 3 0 [2,1,7,11,19] (by decide)
  have Z164:=zl 3 0 [2,1,7,19,35] (by decide)
  have Z165:=zl 3 0 [2,1,11,19,35] (by decide)
  have Z166:=zl 3 0 [2,7,11,19,35] (by decide)
  have Z167:=zl 3 0 [1,7,11,19,35] (by decide)
  have Z172:=zu 3 1 [2,7,11] (by decide)
  have Z173:=zu 3 1 [2,7,19] (by decide)
  have Z175:=zu 3 1 [2,11,19] (by decide)
  have Z178:=zu 3 1 [1,7,11] (by decide)
  have Z179:=zu 3 1 [1,7,19] (by decide)
  have Z181:=zu 3 1 [1,11,19] (by decide)
  have Z184:=zu 3 1 [7,11,19] (by decide)
  have Z186:=zu 3 1 [7,19,35] (by decide)
  have Z187:=zu 3 1 [11,19,35] (by decide)
  have Z189:=zl 3 1 [2,1,7,11,35] (by decide)
  have Z194:=m.sepC 4 (by decide)
  have Z244:=zl 4 1 [5,6,12,20,36] (by decide)
  have Z247:=m.sepC 5 (by decide)
  have Z258:=zu 5 0 [7,1,13] (by decide)
  have Z261:=zu 5 0 [7,13,21] (by decide)
  have Z262:=zu 5 0 [7,13,37] (by decide)
  have Z263:=zu 5 0 [7,21,37] (by decide)
  have Z267:=zu 5 0 [13,21,37] (by decide)
  have Z268:=zl 5 0 [4,7,1,13,21] (by decide)
  have Z270:=zl 5 0 [4,7,1,21,37] (by decide)
  have Z272:=zl 5 0 [4,1,13,21,37] (by decide)
  have Z273:=zl 5 0 [7,1,13,21,37] (by decide)
  have Z276:=zu 5 1 [4,7,21] (by decide)
  have Z277:=zu 5 1 [4,7,37] (by decide)
  have Z283:=zu 5 1 [4,21,37] (by decide)
  have Z285:=zu 5 1 [7,1,21] (by decide)
  have Z286:=zu 5 1 [7,1,37] (by decide)
  have Z289:=zu 5 1 [7,21,37] (by decide)
  have Z292:=zu 5 1 [1,21,37] (by decide)
  have Z294:=zl 5 1 [4,7,1,13,21] (by decide)
  have Z295:=zl 5 1 [4,7,1,13,37] (by decide)
  have Z296:=zl 5 1 [4,7,1,21,37] (by decide)
  have Z297:=zl 5 1 [4,7,13,21,37] (by decide)
  have Z298:=zl 5 1 [4,1,13,21,37] (by decide)
  have Z299:=zl 5 1 [7,1,13,21,37] (by decide)
  have Z300:=m.sepC 6 (by decide)
  have Z304:=zu 6 0 [7,4,38] (by decide)
  have Z307:=zu 6 0 [7,2,38] (by decide)
  have Z308:=zu 6 0 [7,14,22] (by decide)
  have Z309:=zu 6 0 [7,14,38] (by decide)
  have Z310:=zu 6 0 [7,22,38] (by decide)
  have Z320:=zu 6 0 [14,22,38] (by decide)
  have Z328:=zu 6 1 [7,4,14] (by decide)
  have Z331:=zu 6 1 [7,2,14] (by decide)
  have Z335:=zu 6 1 [7,14,38] (by decide)
  have Z347:=zl 6 1 [7,4,2,14,22] (by decide)
  have Z348:=zl 6 1 [7,4,2,14,38] (by decide)
  have Z349:=zl 6 1 [7,4,2,22,38] (by decide)
  have Z350:=zl 6 1 [7,4,14,22,38] (by decide)
  have Z351:=zl 6 1 [7,2,14,22,38] (by decide)
  have Z352:=zl 6 1 [4,2,14,22,38] (by decide)
  have Z353:=m.sepC 7 (by decide)
  have Z354:=zu 7 0 [6,5,3] (by decide)
  have Z356:=zu 7 0 [6,5,23] (by decide)
  have Z359:=zu 7 0 [6,3,23] (by decide)
  have Z365:=zu 7 0 [5,3,23] (by decide)
  have Z375:=zl 7 0 [6,5,3,15,39] (by decide)
  have Z380:=zu 7 1 [6,5,3] (by decide)
  have Z381:=zu 7 1 [6,5,15] (by decide)
  have Z383:=zu 7 1 [6,5,39] (by decide)
  have Z384:=zu 7 1 [6,3,15] (by decide)
  have Z386:=zu 7 1 [6,3,39] (by decide)
  have Z388:=zu 7 1 [6,15,39] (by decide)
  have Z390:=zu 7 1 [5,3,15] (by decide)
  have Z392:=zu 7 1 [5,3,39] (by decide)
  have Z394:=zu 7 1 [5,15,39] (by decide)
  have Z397:=zu 7 1 [3,15,39] (by decide)
  have Z400:=zl 7 1 [6,5,3,15,23] (by decide)
  have Z455:=zl 8 1 [9,10,12,24,40] (by decide)
  have Z459:=m.sepC 9 (by decide)
  have Z463:=zu 9 0 [8,11,41] (by decide)
  have Z471:=zu 9 0 [11,13,25] (by decide)
  have Z472:=zu 9 0 [11,13,41] (by decide)
  have Z475:=zu 9 0 [11,25,41] (by decide)
  have Z478:=zu 9 0 [13,25,41] (by decide)
  have Z483:=zl 9 0 [8,11,1,25,41] (by decide)
  have Z484:=zl 9 0 [8,13,1,25,41] (by decide)
  have Z488:=zu 9 1 [8,11,25] (by decide)
  have Z489:=zu 9 1 [8,11,41] (by decide)
  have Z495:=zu 9 1 [8,25,41] (by decide)
  have Z499:=zu 9 1 [11,1,25] (by decide)
  have Z500:=zu 9 1 [11,1,41] (by decide)
  have Z501:=zu 9 1 [11,25,41] (by decide)
  have Z505:=zu 9 1 [1,25,41] (by decide)
  have Z506:=zl 9 1 [8,11,13,1,25] (by decide)
  have Z507:=zl 9 1 [8,11,13,1,41] (by decide)
  have Z508:=zl 9 1 [8,11,13,25,41] (by decide)
  have Z509:=zl 9 1 [8,11,1,25,41] (by decide)
  have Z510:=zl 9 1 [8,13,1,25,41] (by decide)
  have Z511:=zl 9 1 [11,13,1,25,41] (by decide)
  have Z512:=m.sepC 10 (by decide)
  have Z559:=zl 10 1 [11,8,14,2,26] (by decide)
  have Z565:=m.sepC 11 (by decide)
  have Z573:=zu 11 0 [10,3,27] (by decide)
  have Z579:=zu 11 0 [9,3,27] (by decide)
  have Z586:=zl 11 0 [10,9,15,3,27] (by decide)
  have Z587:=zl 11 0 [10,9,15,3,43] (by decide)
  have Z588:=zl 11 0 [10,9,15,27,43] (by decide)
  have Z590:=zl 11 0 [10,15,3,27,43] (by decide)
  have Z591:=zl 11 0 [9,15,3,27,43] (by decide)
  have Z592:=zu 11 1 [10,9,15] (by decide)
  have Z596:=zu 11 1 [10,15,3] (by decide)
  have Z602:=zu 11 1 [9,15,3] (by decide)
  have Z609:=zu 11 1 [15,3,43] (by decide)
  have Z612:=zl 11 1 [10,9,15,3,27] (by decide)
  have Z613:=zl 11 1 [10,9,15,3,43] (by decide)
  have Z614:=zl 11 1 [10,9,15,27,43] (by decide)
  have Z615:=zl 11 1 [10,9,3,27,43] (by decide)
  have Z616:=zl 11 1 [10,15,3,27,43] (by decide)
  have Z617:=zl 11 1 [9,15,3,27,43] (by decide)
  have Z618:=m.sepC 12 (by decide)
  have Z660:=zu 12 1 [14,28,44] (by decide)
  have Z663:=zu 12 1 [8,28,44] (by decide)
  have Z664:=zu 12 1 [4,28,44] (by decide)
  have Z688:=zu 13 0 [9,5,29] (by decide)
  have Z692:=zl 13 0 [12,15,9,5,29] (by decide)
  have Z693:=zl 13 0 [12,15,9,5,45] (by decide)
  have Z694:=zl 13 0 [12,15,9,29,45] (by decide)
  have Z695:=zl 13 0 [12,15,5,29,45] (by decide)
  have Z696:=zl 13 0 [12,9,5,29,45] (by decide)
  have Z697:=zl 13 0 [15,9,5,29,45] (by decide)
  have Z724:=m.sepC 14 (by decide)
  have Z746:=zl 14 0 [15,12,10,6,46] (by decide)
  have Z747:=zl 14 0 [15,12,10,30,46] (by decide)
  have Z748:=zl 14 0 [15,12,6,30,46] (by decide)
  have Z749:=zl 14 0 [15,10,6,30,46] (by decide)
  have Z750:=zl 14 0 [12,10,6,30,46] (by decide)
  have Z753:=zu 14 1 [15,12,30] (by decide)
  have Z756:=zu 14 1 [15,10,30] (by decide)
  have Z758:=zu 14 1 [15,6,30] (by decide)
  have Z767:=zu 14 1 [10,6,30] (by decide)
  have Z772:=zl 14 1 [15,12,10,6,46] (by decide)
  have Z773:=zl 14 1 [15,12,10,30,46] (by decide)
  have Z774:=zl 14 1 [15,12,6,30,46] (by decide)
  have Z775:=zl 14 1 [15,10,6,30,46] (by decide)
  have Z776:=zl 14 1 [12,10,6,30,46] (by decide)
  have Z808:=zu 15 1 [14,11,7] (by decide)
  have Z809:=zu 15 1 [14,11,31] (by decide)
  have Z810:=zu 15 1 [14,11,47] (by decide)
  have Z811:=zu 15 1 [14,7,31] (by decide)
  have Z812:=zu 15 1 [14,7,47] (by decide)
  have Z813:=zu 15 1 [14,31,47] (by decide)
  have Z820:=zu 15 1 [11,7,31] (by decide)
  have Z821:=zu 15 1 [11,7,47] (by decide)
  have Z822:=zu 15 1 [11,31,47] (by decide)
  have Z823:=zu 15 1 [7,31,47] (by decide)
  have Z824:=zl 15 1 [14,13,11,7,31] (by decide)
  have Z825:=zl 15 1 [14,13,11,7,47] (by decide)
  have Z826:=zl 15 1 [14,13,11,31,47] (by decide)
  have Z827:=zl 15 1 [14,13,7,31,47] (by decide)
  have Z828:=zl 15 1 [14,11,7,31,47] (by decide)
  have Z829:=zl 15 1 [13,11,7,31,47] (by decide)
  have Z883:=m.sepC 17 (by decide)
  have Z904:=zl 17 0 [16,19,21,25,1] (by decide)
  have Z905:=zl 17 0 [16,19,21,25,49] (by decide)
  have Z906:=zl 17 0 [16,19,21,1,49] (by decide)
  have Z907:=zl 17 0 [16,19,25,1,49] (by decide)
  have Z920:=zu 17 1 [19,21,25] (by decide)
  have Z921:=zu 17 1 [19,21,1] (by decide)
  have Z922:=zu 17 1 [19,21,49] (by decide)
  have Z923:=zu 17 1 [19,25,1] (by decide)
  have Z924:=zu 17 1 [19,25,49] (by decide)
  have Z926:=zu 17 1 [21,25,1] (by decide)
  have Z927:=zu 17 1 [21,25,49] (by decide)
  have Z934:=zl 17 1 [16,21,25,1,49] (by decide)
  have Z936:=m.sepC 18 (by decide)
  have Z954:=zu 18 0 [22,26,50] (by decide)
  have Z957:=zl 18 0 [19,16,22,26,2] (by decide)
  have Z958:=zl 18 0 [19,16,22,26,50] (by decide)
  have Z959:=zl 18 0 [19,16,22,2,50] (by decide)
  have Z960:=zl 18 0 [19,16,26,2,50] (by decide)
  have Z970:=zu 18 1 [19,26,2] (by decide)
  have Z971:=zu 18 1 [19,26,50] (by decide)
  have Z972:=zu 18 1 [19,2,50] (by decide)
  have Z988:=zl 18 1 [16,22,26,2,50] (by decide)
  have Z1018:=zu 19 1 [18,17,3] (by decide)
  have Z1019:=zu 19 1 [18,17,51] (by decide)
  have Z1025:=zu 19 1 [18,3,51] (by decide)
  have Z1031:=zu 19 1 [17,3,51] (by decide)
  have Z1036:=zl 19 1 [18,17,23,27,3] (by decide)
  have Z1037:=zl 19 1 [18,17,23,27,51] (by decide)
  have Z1038:=zl 19 1 [18,17,23,3,51] (by decide)
  have Z1040:=zl 19 1 [18,23,27,3,51] (by decide)
  have Z1041:=zl 19 1 [17,23,27,3,51] (by decide)
  have Z1063:=zl 20 0 [21,22,16,28,4] (by decide)
  have Z1064:=zl 20 0 [21,22,16,28,52] (by decide)
  have Z1065:=zl 20 0 [21,22,16,4,52] (by decide)
  have Z1067:=zl 20 0 [21,16,28,4,52] (by decide)
  have Z1076:=zu 20 1 [21,28,4] (by decide)
  have Z1077:=zu 20 1 [21,28,52] (by decide)
  have Z1088:=zu 20 1 [28,4,52] (by decide)
  have Z1091:=zl 20 1 [21,22,16,4,52] (by decide)
  have Z1095:=m.sepC 21 (by decide)
  have Z1096:=zu 21 0 [20,23,17] (by decide)
  have Z1097:=zu 21 0 [20,23,29] (by decide)
  have Z1098:=zu 21 0 [20,23,5] (by decide)
  have Z1099:=zu 21 0 [20,23,53] (by decide)
  have Z1101:=zu 21 0 [20,17,5] (by decide)
  have Z1102:=zu 21 0 [20,17,53] (by decide)
  have Z1103:=zu 21 0 [20,29,5] (by decide)
  have Z1105:=zu 21 0 [20,5,53] (by decide)
  have Z1106:=zu 21 0 [23,17,29] (by decide)
  have Z1107:=zu 21 0 [23,17,5] (by decide)
  have Z1108:=zu 21 0 [23,17,53] (by decide)
  have Z1109:=zu 21 0 [23,29,5] (by decide)
  have Z1110:=zu 21 0 [23,29,53] (by decide)
  have Z1111:=zu 21 0 [23,5,53] (by decide)
  have Z1112:=zu 21 0 [17,29,5] (by decide)
  have Z1114:=zu 21 0 [17,5,53] (by decide)
  have Z1126:=zu 21 1 [20,17,29] (by decide)
  have Z1127:=zu 21 1 [20,17,5] (by decide)
  have Z1128:=zu 21 1 [20,17,53] (by decide)
  have Z1129:=zu 21 1 [20,29,5] (by decide)
  have Z1130:=zu 21 1 [20,29,53] (by decide)
  have Z1131:=zu 21 1 [20,5,53] (by decide)
  have Z1138:=zu 21 1 [17,29,5] (by decide)
  have Z1139:=zu 21 1 [17,29,53] (by decide)
  have Z1140:=zu 21 1 [17,5,53] (by decide)
  have Z1141:=zu 21 1 [29,5,53] (by decide)
  have Z1142:=zl 21 1 [20,23,17,29,5] (by decide)
  have Z1143:=zl 21 1 [20,23,17,29,53] (by decide)
  have Z1144:=zl 21 1 [20,23,17,5,53] (by decide)
  have Z1145:=zl 21 1 [20,23,29,5,53] (by decide)
  have Z1147:=zl 21 1 [23,17,29,5,53] (by decide)
  have Z1149:=zu 22 0 [23,20,18] (by decide)
  have Z1150:=zu 22 0 [23,20,30] (by decide)
  have Z1151:=zu 22 0 [23,20,6] (by decide)
  have Z1152:=zu 22 0 [23,20,54] (by decide)
  have Z1153:=zu 22 0 [23,18,30] (by decide)
  have Z1154:=zu 22 0 [23,18,6] (by decide)
  have Z1155:=zu 22 0 [23,18,54] (by decide)
  have Z1156:=zu 22 0 [23,30,6] (by decide)
  have Z1157:=zu 22 0 [23,30,54] (by decide)
  have Z1158:=zu 22 0 [23,6,54] (by decide)
  have Z1159:=zu 22 0 [20,18,30] (by decide)
  have Z1160:=zu 22 0 [20,18,6] (by decide)
  have Z1161:=zu 22 0 [20,18,54] (by decide)
  have Z1163:=zu 22 0 [20,30,54] (by decide)
  have Z1164:=zu 22 0 [20,6,54] (by decide)
  have Z1166:=zu 22 0 [18,30,54] (by decide)
  have Z1167:=zu 22 0 [18,6,54] (by decide)
  have Z1203:=zu 23 0 [22,21,31] (by decide)
  have Z1204:=zu 23 0 [22,21,7] (by decide)
  have Z1209:=zu 23 0 [22,31,7] (by decide)
  have Z1215:=zu 23 0 [21,31,7] (by decide)
  have Z1222:=zl 23 0 [22,21,19,31,7] (by decide)
  have Z1223:=zl 23 0 [22,21,19,31,55] (by decide)
  have Z1224:=zl 23 0 [22,21,19,7,55] (by decide)
  have Z1225:=zl 23 0 [22,21,31,7,55] (by decide)
  have Z1226:=zl 23 0 [22,19,31,7,55] (by decide)
  have Z1227:=zl 23 0 [21,19,31,7,55] (by decide)
  have Z1254:=m.sepC 24 (by decide)
  have Z1275:=zl 24 0 [25,26,28,16,8] (by decide)
  have Z1276:=zl 24 0 [25,26,28,16,56] (by decide)
  have Z1278:=zl 24 0 [25,26,16,8,56] (by decide)
  have Z1279:=zl 24 0 [25,28,16,8,56] (by decide)
  have Z1281:=zu 24 1 [25,26,28] (by decide)
  have Z1284:=zu 24 1 [25,26,56] (by decide)
  have Z1286:=zu 24 1 [25,28,8] (by decide)
  have Z1287:=zu 24 1 [25,28,56] (by decide)
  have Z1292:=zu 24 1 [26,28,8] (by decide)
  have Z1293:=zu 24 1 [26,28,56] (by decide)
  have Z1304:=zl 24 1 [25,26,16,8,56] (by decide)
  have Z1307:=m.sepC 25 (by decide)
  have Z1308:=zu 25 0 [24,27,29] (by decide)
  have Z1309:=zu 25 0 [24,27,17] (by decide)
  have Z1310:=zu 25 0 [24,27,9] (by decide)
  have Z1311:=zu 25 0 [24,27,57] (by decide)
  have Z1312:=zu 25 0 [24,29,17] (by decide)
  have Z1313:=zu 25 0 [24,29,9] (by decide)
  have Z1314:=zu 25 0 [24,29,57] (by decide)
  have Z1315:=zu 25 0 [24,17,9] (by decide)
  have Z1316:=zu 25 0 [24,17,57] (by decide)
  have Z1317:=zu 25 0 [24,9,57] (by decide)
  have Z1318:=zu 25 0 [27,29,17] (by decide)
  have Z1319:=zu 25 0 [27,29,9] (by decide)
  have Z1320:=zu 25 0 [27,29,57] (by decide)
  have Z1321:=zu 25 0 [27,17,9] (by decide)
  have Z1322:=zu 25 0 [27,17,57] (by decide)
  have Z1323:=zu 25 0 [27,9,57] (by decide)
  have Z1324:=zu 25 0 [29,17,9] (by decide)
  have Z1325:=zu 25 0 [29,17,57] (by decide)
  have Z1326:=zu 25 0 [29,9,57] (by decide)
  have Z1327:=zu 25 0 [17,9,57] (by decide)
  have Z1330:=zl 25 0 [24,27,29,9,57] (by decide)
  have Z1333:=zl 25 0 [27,29,17,9,57] (by decide)
  have Z1338:=zu 25 1 [24,29,17] (by decide)
  have Z1339:=zu 25 1 [24,29,9] (by decide)
  have Z1340:=zu 25 1 [24,29,57] (by decide)
  have Z1341:=zu 25 1 [24,17,9] (by decide)
  have Z1342:=zu 25 1 [24,17,57] (by decide)
  have Z1343:=zu 25 1 [24,9,57] (by decide)
  have Z1350:=zu 25 1 [29,17,9] (by decide)
  have Z1351:=zu 25 1 [29,17,57] (by decide)
  have Z1352:=zu 25 1 [29,9,57] (by decide)
  have Z1353:=zu 25 1 [17,9,57] (by decide)
  have Z1354:=zl 25 1 [24,27,29,17,9] (by decide)
  have Z1355:=zl 25 1 [24,27,29,17,57] (by decide)
  have Z1356:=zl 25 1 [24,27,29,9,57] (by decide)
  have Z1357:=zl 25 1 [24,27,17,9,57] (by decide)
  have Z1358:=zl 25 1 [24,29,17,9,57] (by decide)
  have Z1359:=zl 25 1 [27,29,17,9,57] (by decide)
  have Z1360:=m.sepC 26 (by decide)
  have Z1361:=zu 26 0 [27,24,30] (by decide)
  have Z1362:=zu 26 0 [27,24,18] (by decide)
  have Z1364:=zu 26 0 [27,24,58] (by decide)
  have Z1365:=zu 26 0 [27,30,18] (by decide)
  have Z1369:=zu 26 0 [27,18,58] (by decide)
  have Z1383:=zl 26 0 [27,24,30,10,58] (by decide)
  have Z1385:=zl 26 0 [27,30,18,10,58] (by decide)
  have Z1397:=zu 26 1 [24,30,18] (by decide)
  have Z1400:=zu 26 1 [24,18,10] (by decide)
  have Z1403:=zu 26 1 [30,18,10] (by decide)
  have Z1404:=zu 26 1 [30,18,58] (by decide)
  have Z1407:=zl 26 1 [27,24,30,18,10] (by decide)
  have Z1408:=zl 26 1 [27,24,30,18,58] (by decide)
  have Z1409:=zl 26 1 [27,24,30,10,58] (by decide)
  have Z1410:=zl 26 1 [27,24,18,10,58] (by decide)
  have Z1411:=zl 26 1 [27,30,18,10,58] (by decide)
  have Z1412:=zl 26 1 [24,30,18,10,58] (by decide)
  have Z1414:=zu 27 0 [26,25,31] (by decide)
  have Z1416:=zu 27 0 [26,25,11] (by decide)
  have Z1417:=zu 27 0 [26,25,59] (by decide)
  have Z1419:=zu 27 0 [26,31,11] (by decide)
  have Z1420:=zu 27 0 [26,31,59] (by decide)
  have Z1423:=zu 27 0 [26,11,59] (by decide)
  have Z1425:=zu 27 0 [25,31,11] (by decide)
  have Z1426:=zu 27 0 [25,31,59] (by decide)
  have Z1429:=zu 27 0 [25,11,59] (by decide)
  have Z1432:=zu 27 0 [31,11,59] (by decide)
  have Z1434:=zl 27 0 [26,25,31,19,11] (by decide)
  have Z1435:=zl 27 0 [26,25,31,19,59] (by decide)
  have Z1439:=zl 27 0 [25,31,19,11,59] (by decide)
  have Z1493:=zu 28 1 [29,30,24] (by decide)
  have Z1494:=zu 28 1 [29,30,20] (by decide)
  have Z1495:=zu 28 1 [29,30,12] (by decide)
  have Z1497:=zu 28 1 [29,24,20] (by decide)
  have Z1498:=zu 28 1 [29,24,12] (by decide)
  have Z1499:=zu 28 1 [29,24,60] (by decide)
  have Z1500:=zu 28 1 [29,20,12] (by decide)
  have Z1501:=zu 28 1 [29,20,60] (by decide)
  have Z1503:=zu 28 1 [30,24,20] (by decide)
  have Z1504:=zu 28 1 [30,24,12] (by decide)
  have Z1505:=zu 28 1 [30,24,60] (by decide)
  have Z1506:=zu 28 1 [30,20,12] (by decide)
  have Z1507:=zu 28 1 [30,20,60] (by decide)
  have Z1513:=zl 28 1 [29,30,24,20,12] (by decide)
  have Z1514:=zl 28 1 [29,30,24,20,60] (by decide)
  have Z1515:=zl 28 1 [29,30,24,12,60] (by decide)
  have Z1516:=zl 28 1 [29,30,20,12,60] (by decide)
  have Z1517:=zl 28 1 [29,24,20,12,60] (by decide)
  have Z1518:=zl 28 1 [30,24,20,12,60] (by decide)
  have Z1519:=m.sepC 29 (by decide)
  have Z1530:=zu 29 0 [31,25,21] (by decide)
  have Z1531:=zu 29 0 [31,25,13] (by decide)
  have Z1533:=zu 29 0 [31,21,13] (by decide)
  have Z1536:=zu 29 0 [25,21,13] (by decide)
  have Z1540:=zl 29 0 [28,31,25,21,13] (by decide)
  have Z1541:=zl 29 0 [28,31,25,21,61] (by decide)
  have Z1546:=zu 29 1 [28,31,25] (by decide)
  have Z1547:=zu 29 1 [28,31,21] (by decide)
  have Z1550:=zu 29 1 [28,25,21] (by decide)
  have Z1556:=zu 29 1 [31,25,21] (by decide)
  have Z1571:=zl 29 1 [31,25,21,13,61] (by decide)
  have Z1572:=m.sepC 30 (by decide)
  have Z1577:=zu 30 0 [31,26,22] (by decide)
  have Z1578:=zu 30 0 [31,26,14] (by decide)
  have Z1579:=zu 30 0 [31,26,62] (by decide)
  have Z1580:=zu 30 0 [31,22,14] (by decide)
  have Z1581:=zu 30 0 [31,22,62] (by decide)
  have Z1582:=zu 30 0 [31,14,62] (by decide)
  have Z1589:=zu 30 0 [26,22,14] (by decide)
  have Z1590:=zu 30 0 [26,22,62] (by decide)
  have Z1591:=zu 30 0 [26,14,62] (by decide)
  have Z1592:=zu 30 0 [22,14,62] (by decide)
  have Z1599:=zu 30 1 [31,28,26] (by decide)
  have Z1601:=zu 30 1 [31,28,14] (by decide)
  have Z1602:=zu 30 1 [31,28,62] (by decide)
  have Z1604:=zu 30 1 [31,26,14] (by decide)
  have Z1605:=zu 30 1 [31,26,62] (by decide)
  have Z1608:=zu 30 1 [31,14,62] (by decide)
  have Z1610:=zu 30 1 [28,26,14] (by decide)
  have Z1611:=zu 30 1 [28,26,62] (by decide)
  have Z1614:=zu 30 1 [28,14,62] (by decide)
  have Z1617:=zu 30 1 [26,14,62] (by decide)
  have Z1623:=zl 30 1 [31,26,22,14,62] (by decide)
  have Z1625:=m.sepC 31 (by decide)
  have Z1627:=zu 31 0 [30,29,23] (by decide)
  have Z1629:=zu 31 0 [30,29,63] (by decide)
  have Z1630:=zu 31 0 [30,27,23] (by decide)
  have Z1632:=zu 31 0 [30,27,63] (by decide)
  have Z1634:=zu 31 0 [30,23,63] (by decide)
  have Z1636:=zu 31 0 [29,27,23] (by decide)
  have Z1638:=zu 31 0 [29,27,63] (by decide)
  have Z1640:=zu 31 0 [29,23,63] (by decide)
  have Z1643:=zu 31 0 [27,23,63] (by decide)
  have Z1654:=zu 31 1 [30,29,15] (by decide)
  have Z1672:=zl 31 1 [30,29,27,23,15] (by decide)
  have Z1673:=zl 31 1 [30,29,27,23,63] (by decide)
  have Z1674:=zl 31 1 [30,29,27,15,63] (by decide)
  have Z1675:=zl 31 1 [30,29,23,15,63] (by decide)
  have Z1676:=zl 31 1 [30,27,23,15,63] (by decide)
  have Z1677:=zl 31 1 [29,27,23,15,63] (by decide)
  have Z1731:=m.sepC 33 (by decide)
  have Z1742:=zu 33 0 [35,37,41] (by decide)
  have Z1743:=zu 33 0 [35,37,49] (by decide)
  have Z1744:=zu 33 0 [35,37,1] (by decide)
  have Z1754:=zl 33 0 [32,35,37,49,1] (by decide)
  have Z1755:=zl 33 0 [32,35,41,49,1] (by decide)
  have Z1756:=zl 33 0 [32,37,41,49,1] (by decide)
  have Z1768:=zu 33 1 [35,37,41] (by decide)
  have Z1771:=zu 33 1 [35,41,49] (by decide)
  have Z1774:=zu 33 1 [37,41,49] (by decide)
  have Z1775:=zu 33 1 [37,41,1] (by decide)
  have Z1777:=zu 33 1 [41,49,1] (by decide)
  have Z1778:=zl 33 1 [32,35,37,41,49] (by decide)
  have Z1779:=zl 33 1 [32,35,37,41,1] (by decide)
  have Z1780:=zl 33 1 [32,35,37,49,1] (by decide)
  have Z1781:=zl 33 1 [32,35,41,49,1] (by decide)
  have Z1782:=zl 33 1 [32,37,41,49,1] (by decide)
  have Z1784:=m.sepC 34 (by decide)
  have Z1833:=zl 34 1 [35,32,38,50,2] (by decide)
  have Z1837:=m.sepC 35 (by decide)
  have Z1841:=zu 35 0 [34,33,3] (by decide)
  have Z1852:=zu 35 0 [33,43,3] (by decide)
  have Z1853:=zu 35 0 [33,51,3] (by decide)
  have Z1858:=zl 35 0 [34,33,39,43,51] (by decide)
  have Z1859:=zl 35 0 [34,33,39,43,3] (by decide)
  have Z1862:=zl 35 0 [34,39,43,51,3] (by decide)
  have Z1863:=zl 35 0 [33,39,43,51,3] (by decide)
  have Z1867:=zu 35 1 [34,33,3] (by decide)
  have Z1870:=zu 35 1 [34,39,3] (by decide)
  have Z1875:=zu 35 1 [33,39,51] (by decide)
  have Z1876:=zu 35 1 [33,39,3] (by decide)
  have Z1878:=zu 35 1 [33,43,3] (by decide)
  have Z1879:=zu 35 1 [33,51,3] (by decide)
  have Z1887:=zl 35 1 [34,33,43,51,3] (by decide)
  have Z1939:=zl 36 1 [37,38,32,52,4] (by decide)
  have Z1943:=m.sepC 37 (by decide)
  have Z1950:=zu 37 0 [36,33,5] (by decide)
  have Z1962:=zu 37 0 [33,53,5] (by decide)
  have Z1964:=zl 37 0 [36,39,33,45,53] (by decide)
  have Z1965:=zl 37 0 [36,39,33,45,5] (by decide)
  have Z1969:=zl 37 0 [39,33,45,53,5] (by decide)
  have Z1972:=zu 37 1 [36,39,53] (by decide)
  have Z1973:=zu 37 1 [36,39,5] (by decide)
  have Z1975:=zu 37 1 [36,33,53] (by decide)
  have Z1979:=zu 37 1 [36,53,5] (by decide)
  have Z1981:=zu 37 1 [39,33,53] (by decide)
  have Z1982:=zu 37 1 [39,33,5] (by decide)
  have Z1983:=zu 37 1 [39,45,53] (by decide)
  have Z1984:=zu 37 1 [39,45,5] (by decide)
  have Z1985:=zu 37 1 [39,53,5] (by decide)
  have Z1986:=zu 37 1 [33,45,53] (by decide)
  have Z1987:=zu 37 1 [33,45,5] (by decide)
  have Z1988:=zu 37 1 [33,53,5] (by decide)
  have Z1989:=zu 37 1 [45,53,5] (by decide)
  have Z1994:=zl 37 1 [36,33,45,53,5] (by decide)
  have Z1996:=m.sepC 38 (by decide)
  have Z2017:=zl 38 0 [39,36,34,46,54] (by decide)
  have Z2018:=zl 38 0 [39,36,34,46,6] (by decide)
  have Z2020:=zl 38 0 [39,36,46,54,6] (by decide)
  have Z2021:=zl 38 0 [39,34,46,54,6] (by decide)
  have Z2022:=zl 38 0 [36,34,46,54,6] (by decide)
  have Z2026:=zu 38 1 [39,36,6] (by decide)
  have Z2028:=zu 38 1 [39,34,54] (by decide)
  have Z2029:=zu 38 1 [39,34,6] (by decide)
  have Z2032:=zu 38 1 [39,54,6] (by decide)
  have Z2035:=zu 38 1 [36,34,6] (by decide)
  have Z2038:=zu 38 1 [36,54,6] (by decide)
  have Z2048:=zl 38 1 [36,34,46,54,6] (by decide)
  have Z2077:=zu 39 1 [38,37,47] (by decide)
  have Z2078:=zu 39 1 [38,37,55] (by decide)
  have Z2080:=zu 39 1 [38,35,47] (by decide)
  have Z2081:=zu 39 1 [38,35,55] (by decide)
  have Z2082:=zu 39 1 [38,35,7] (by decide)
  have Z2083:=zu 39 1 [38,47,55] (by decide)
  have Z2084:=zu 39 1 [38,47,7] (by decide)
  have Z2085:=zu 39 1 [38,55,7] (by decide)
  have Z2086:=zu 39 1 [37,35,47] (by decide)
  have Z2087:=zu 39 1 [37,35,55] (by decide)
  have Z2088:=zu 39 1 [37,35,7] (by decide)
  have Z2089:=zu 39 1 [37,47,55] (by decide)
  have Z2090:=zu 39 1 [37,47,7] (by decide)
  have Z2091:=zu 39 1 [37,55,7] (by decide)
  have Z2092:=zu 39 1 [35,47,55] (by decide)
  have Z2093:=zu 39 1 [35,47,7] (by decide)
  have Z2094:=zu 39 1 [35,55,7] (by decide)
  have Z2095:=zu 39 1 [47,55,7] (by decide)
  have Z2097:=zl 39 1 [38,37,35,47,7] (by decide)
  have Z2102:=m.sepC 40 (by decide)
  have Z2155:=m.sepC 41 (by decide)
  have Z2172:=zu 41 0 [45,33,57] (by decide)
  have Z2175:=zu 41 0 [33,57,9] (by decide)
  have Z2176:=zl 41 0 [40,43,45,33,57] (by decide)
  have Z2177:=zl 41 0 [40,43,45,33,9] (by decide)
  have Z2178:=zl 41 0 [40,43,45,57,9] (by decide)
  have Z2193:=zu 41 1 [43,45,57] (by decide)
  have Z2195:=zu 41 1 [43,33,57] (by decide)
  have Z2197:=zu 41 1 [43,57,9] (by decide)
  have Z2200:=zu 41 1 [45,57,9] (by decide)
  have Z2201:=zu 41 1 [33,57,9] (by decide)
  have Z2202:=zl 41 1 [40,43,45,33,57] (by decide)
  have Z2203:=zl 41 1 [40,43,45,33,9] (by decide)
  have Z2204:=zl 41 1 [40,43,45,57,9] (by decide)
  have Z2205:=zl 41 1 [40,43,33,57,9] (by decide)
  have Z2206:=zl 41 1 [40,45,33,57,9] (by decide)
  have Z2225:=zl 42 0 [43,40,46,34,58,10] (by decide)
  have Z2241:=zl 42 1 [43,40,46,34,58,10] (by decide)
  have Z2242:=m.sepC 43 (by decide)
  have Z2294:=zl 43 1 [41,47,35,59,11] (by decide)
  have Z2312:=zl 44 0 [45,46,40,36,60,12] (by decide)
  have Z2328:=zl 44 1 [45,46,40,36,60,12] (by decide)
  have Z2329:=m.sepC 45 (by decide)
  have Z2381:=zl 45 1 [47,41,37,61,13] (by decide)
  have Z2382:=m.sepC 46 (by decide)
  have Z2435:=m.sepC 47 (by decide)
  have Z2457:=zl 47 0 [46,45,43,39,15] (by decide)
  have Z2476:=zu 47 1 [45,39,15] (by decide)
  have Z2479:=zu 47 1 [43,39,15] (by decide)
  have Z2484:=zl 47 1 [46,45,43,63,15] (by decide)
  have Z2505:=zl 48 0 [49,50,52,56,32,16] (by decide)
  have Z2521:=zl 48 1 [49,50,52,56,32,16] (by decide)
  have Z2522:=m.sepC 49 (by decide)
  have Z2575:=m.sepC 50 (by decide)
  have Z2626:=zl 50 1 [51,54,58,34,18] (by decide)
  have Z2628:=m.sepC 51 (by decide)
  have Z2650:=zl 51 0 [50,49,55,59,19] (by decide)
  have Z2651:=zl 51 0 [50,49,55,35,19] (by decide)
  have Z2652:=zl 51 0 [50,49,59,35,19] (by decide)
  have Z2653:=zl 51 0 [50,55,59,35,19] (by decide)
  have Z2654:=zl 51 0 [49,55,59,35,19] (by decide)
  have Z2659:=zu 51 1 [50,55,59] (by decide)
  have Z2661:=zu 51 1 [50,55,19] (by decide)
  have Z2663:=zu 51 1 [50,59,19] (by decide)
  have Z2665:=zu 51 1 [49,55,59] (by decide)
  have Z2667:=zu 51 1 [49,55,19] (by decide)
  have Z2669:=zu 51 1 [49,59,19] (by decide)
  have Z2671:=zu 51 1 [55,59,35] (by decide)
  have Z2672:=zu 51 1 [55,59,19] (by decide)
  have Z2673:=zu 51 1 [55,35,19] (by decide)
  have Z2674:=zu 51 1 [59,35,19] (by decide)
  have Z2681:=m.sepC 52 (by decide)
  have Z2731:=zl 52 1 [53,54,60,36,20] (by decide)
  have Z2734:=m.sepC 53 (by decide)
  have Z2756:=zl 53 0 [52,55,49,61,21] (by decide)
  have Z2757:=zl 53 0 [52,55,49,37,21] (by decide)
  have Z2758:=zl 53 0 [52,55,61,37,21] (by decide)
  have Z2760:=zl 53 0 [55,49,61,37,21] (by decide)
  have Z2763:=zu 53 1 [52,55,37] (by decide)
  have Z2764:=zu 53 1 [52,55,21] (by decide)
  have Z2770:=zu 53 1 [52,37,21] (by decide)
  have Z2772:=zu 53 1 [55,49,37] (by decide)
  have Z2773:=zu 53 1 [55,49,21] (by decide)
  have Z2776:=zu 53 1 [55,37,21] (by decide)
  have Z2779:=zu 53 1 [49,37,21] (by decide)
  have Z2785:=zl 53 1 [52,49,61,37,21] (by decide)
  have Z2787:=m.sepC 54 (by decide)
  have Z2801:=zu 54 0 [52,62,38] (by decide)
  have Z2807:=zu 54 0 [62,38,22] (by decide)
  have Z2809:=zl 54 0 [55,52,50,62,22] (by decide)
  have Z2810:=zl 54 0 [55,52,50,38,22] (by decide)
  have Z2815:=zu 54 1 [55,52,62] (by decide)
  have Z2816:=zu 54 1 [55,52,38] (by decide)
  have Z2818:=zu 54 1 [55,50,62] (by decide)
  have Z2819:=zu 54 1 [55,50,38] (by decide)
  have Z2821:=zu 54 1 [55,62,38] (by decide)
  have Z2839:=zl 54 1 [52,50,62,38,22] (by decide)
  have Z2867:=zu 55 1 [54,53,51] (by decide)
  have Z2869:=zu 55 1 [54,53,39] (by decide)
  have Z2872:=zu 55 1 [54,51,39] (by decide)
  have Z2878:=zu 55 1 [53,51,39] (by decide)
  have Z2888:=zl 55 1 [54,53,51,63,23] (by decide)
  have Z2942:=zl 56 1 [57,58,60,40,24] (by decide)
  have Z2946:=m.sepC 57 (by decide)
  have Z2962:=zu 57 0 [59,41,25] (by decide)
  have Z2968:=zl 57 0 [56,59,61,49,25] (by decide)
  have Z2970:=zl 57 0 [56,59,49,41,25] (by decide)
  have Z2971:=zl 57 0 [56,61,49,41,25] (by decide)
  have Z2972:=zl 57 0 [59,61,49,41,25] (by decide)
  have Z2975:=zu 57 1 [56,59,41] (by decide)
  have Z2976:=zu 57 1 [56,59,25] (by decide)
  have Z2982:=zu 57 1 [56,41,25] (by decide)
  have Z2986:=zu 57 1 [59,49,41] (by decide)
  have Z2987:=zu 57 1 [59,49,25] (by decide)
  have Z2988:=zu 57 1 [59,41,25] (by decide)
  have Z2992:=zu 57 1 [49,41,25] (by decide)
  have Z2993:=zl 57 1 [56,59,61,49,41] (by decide)
  have Z2994:=zl 57 1 [56,59,61,49,25] (by decide)
  have Z2995:=zl 57 1 [56,59,61,41,25] (by decide)
  have Z2996:=zl 57 1 [56,59,49,41,25] (by decide)
  have Z2997:=zl 57 1 [56,61,49,41,25] (by decide)
  have Z2998:=zl 57 1 [59,61,49,41,25] (by decide)
  have Z2999:=m.sepC 58 (by decide)
  have Z3047:=zl 58 1 [59,56,62,50,26] (by decide)
  have Z3052:=m.sepC 59 (by decide)
  have Z3063:=zu 59 0 [57,63,51] (by decide)
  have Z3064:=zu 59 0 [57,63,43] (by decide)
  have Z3065:=zu 59 0 [57,63,27] (by decide)
  have Z3067:=zu 59 0 [57,51,27] (by decide)
  have Z3070:=zu 59 0 [63,51,27] (by decide)
  have Z3071:=zu 59 0 [63,43,27] (by decide)
  have Z3076:=zl 59 0 [58,57,51,43,27] (by decide)
  have Z3080:=zu 59 1 [58,57,51] (by decide)
  have Z3099:=zl 59 1 [58,57,63,51,43] (by decide)
  have Z3100:=zl 59 1 [58,57,63,51,27] (by decide)
  have Z3101:=zl 59 1 [58,57,63,43,27] (by decide)
  have Z3102:=zl 59 1 [58,57,51,43,27] (by decide)
  have Z3103:=zl 59 1 [58,63,51,43,27] (by decide)
  have Z3104:=zl 59 1 [57,63,51,43,27] (by decide)
  have Z3147:=zu 60 1 [62,44,28] (by decide)
  have Z3150:=zu 60 1 [56,44,28] (by decide)
  have Z3151:=zu 60 1 [52,44,28] (by decide)
  have Z3211:=m.sepC 62 (by decide)
  have Z3213:=zu 62 0 [63,60,54] (by decide)
  have Z3218:=zu 62 0 [63,58,30] (by decide)
  have Z3220:=zu 62 0 [63,54,30] (by decide)
  have Z3237:=zl 62 0 [60,58,54,46,30] (by decide)
  have Z3252:=zu 62 1 [60,54,30] (by decide)
  have Z3255:=zu 62 1 [58,54,30] (by decide)
  have Z3258:=zl 62 1 [63,60,58,54,46] (by decide)
  have Z3260:=zl 62 1 [63,60,58,46,30] (by decide)
  have Z3261:=zl 62 1 [63,60,54,46,30] (by decide)
  have Z3262:=zl 62 1 [63,58,54,46,30] (by decide)
  have Z3263:=zl 62 1 [60,58,54,46,30] (by decide)
  have Z3270:=zu 63 0 [62,59,47] (by decide)
  have Z3271:=zu 63 0 [62,59,31] (by decide)
  have Z3274:=zu 63 0 [62,47,31] (by decide)
  have Z3283:=zu 63 0 [59,47,31] (by decide)
  have Z3290:=zl 63 0 [61,59,55,47,31] (by decide)
  have Z3317:=zb 0 0 (by decide)
  have Z3318:=m.conC 0 (by decide)
  have Z3322:=m.conC 2 (by decide)
  have Z3324:=m.conC 3 (by decide)
  have Z3325:=zb 0 4 (by decide)
  have Z3326:=m.conC 4 (by decide)
  have Z3328:=m.conC 5 (by decide)
  have Z3339:=m.conC 11 (by decide)
  have Z3351:=zb 3 0 (by decide)
  have Z3352:=zb 3 1 (by decide)
  have Z3353:=zb 3 2 (by decide)
  have Z3357:=zb 3 4 (by decide)
  have Z3359:=zb 3 5 (by decide)
  have Z3373:=zb 5 1 (by decide)
  have Z3375:=zb 5 2 (by decide)
  have Z3378:=zb 5 4 (by decide)
  have Z3392:=zb 7 0 (by decide)
  have Z3395:=zb 7 3 (by decide)
  have Z3399:=zb 7 5 (by decide)
  have Z3412:=zb 9 0 (by decide)
  have Z3417:=zb 9 3 (by decide)
  have Z3418:=zb 9 4 (by decide)
  have Z3420:=zb 9 5 (by decide)
  have Z3432:=zb 11 0 (by decide)
  have Z3433:=zb 11 1 (by decide)
  have Z3434:=zb 11 2 (by decide)
  have Z3436:=zb 11 3 (by decide)
  have Z3439:=zb 11 5 (by decide)
  have Z3451:=zb 13 0 (by decide)
  have Z3452:=zb 13 1 (by decide)
  have Z3454:=zb 13 2 (by decide)
  have Z3455:=zb 13 3 (by decide)
  have Z3458:=zb 13 5 (by decide)
  have Z3460:=zb 14 0 (by decide)
  have Z3462:=zb 14 1 (by decide)
  have Z3463:=zb 14 2 (by decide)
  have Z3464:=zb 14 3 (by decide)
  have Z3467:=zb 14 5 (by decide)
  have Z3488:=zb 17 0 (by decide)
  have Z3489:=zb 17 1 (by decide)
  have Z3491:=zb 17 2 (by decide)
  have Z3493:=zb 17 3 (by decide)
  have Z3495:=zb 17 4 (by decide)
  have Z3496:=zb 17 5 (by decide)
  have Z3498:=zb 18 0 (by decide)
  have Z3500:=zb 18 1 (by decide)
  have Z3501:=zb 18 2 (by decide)
  have Z3506:=zb 18 5 (by decide)
  have Z3517:=zb 20 0 (by decide)
  have Z3519:=zb 20 1 (by decide)
  have Z3521:=zb 20 2 (by decide)
  have Z3525:=zb 20 5 (by decide)
  have Z3545:=zb 23 0 (by decide)
  have Z3546:=zb 23 1 (by decide)
  have Z3547:=zb 23 2 (by decide)
  have Z3548:=zb 23 3 (by decide)
  have Z3550:=zb 23 4 (by decide)
  have Z3551:=zb 23 5 (by decide)
  have Z3553:=zb 24 0 (by decide)
  have Z3557:=zb 24 2 (by decide)
  have Z3566:=zb 25 2 (by decide)
  have Z3569:=zb 25 4 (by decide)
  have Z3570:=zb 25 5 (by decide)
  have Z3572:=zb 26 0 (by decide)
  have Z3575:=zb 26 2 (by decide)
  have Z3581:=zb 27 0 (by decide)
  have Z3582:=zb 27 1 (by decide)
  have Z3585:=zb 27 3 (by decide)
  have Z3587:=zb 27 5 (by decide)
  have Z3602:=zb 29 3 (by decide)
  have Z3613:=m.conC 5 (by decide)
  have Z3620:=m.conC 11 (by decide)
  have Z3632:=zb 33 0 (by decide)
  have Z3633:=zb 33 1 (by decide)
  have Z3635:=zb 33 2 (by decide)
  have Z3637:=zb 33 3 (by decide)
  have Z3639:=zb 33 4 (by decide)
  have Z3641:=zb 33 5 (by decide)
  have Z3652:=zb 35 0 (by decide)
  have Z3653:=zb 35 1 (by decide)
  have Z3654:=zb 35 2 (by decide)
  have Z3656:=zb 35 3 (by decide)
  have Z3660:=zb 35 5 (by decide)
  have Z3671:=zb 37 0 (by decide)
  have Z3672:=zb 37 1 (by decide)
  have Z3675:=zb 37 3 (by decide)
  have Z3680:=zb 38 0 (by decide)
  intro h16 h24 h62 h64 h78 h84 h87 h88 h92 h93 h104 h120 h126
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := (m.pinC 0 0 (by decide))
  have u65 := (m.pinC 0 1 (by decide))
  have u20 := (R u84 (m.sepC 19 (by decide)) 84)
  have u29 := (R u93 (m.sepC 28 (by decide)) 93)
  have u40 := (R u104 (m.sepC 39 (by decide)) 104)
  have u43 := (m.pinC 42 0 (by decide))
  have u107 := (m.pinC 42 1 (by decide))
  have u45 := (m.pinC 44 0 (by decide))
  have u109 := (m.pinC 44 1 (by decide))
  have u49 := (m.pinC 48 0 (by decide))
  have u113 := (m.pinC 48 1 (by decide))
  have u56 := (R u120 (m.sepC 55 (by decide)) 120)
  have u128 := (R u64 (m.sepC 63 (by decide)) 64)
  have bk1 := C4Bank424224423x1 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u1 (@R f) m.upC
  have bk43 := C4Bank424224423x43 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u43 (@R f) m.upC
  have bk45 := C4Bank424224423x45 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u45 (@R f) m.upC
  have bk49 := C4Bank424224423x49 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u49 (@R f) m.upC
  have bk65 := C4Bank424224423x65 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u65 (@R f) m.upC
  have bk107 := C4Bank424224423x107 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u107 (@R f) m.upC
  have bk109 := C4Bank424224423x109 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u109 (@R f) m.upC
  have bk113 := C4Bank424224423x113 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u113 (@R f) m.upC
  have good : Claims4 f s32052 := ⟨⟨⟨⟨⟨⟨bk1.1.1.1.1.2.1,(zb 44 1 (by decide)),bk1.1.1.1.1.2.1,bk1.1.1.1.1.2.1⟩,⟨(R u49 bk1.2.1.1.1.1 49),(zp true [11,25,38] [] 0 0 (by decide)),(R u49 bk1.2.1.1.1.1 49),(R u49 bk1.2.1.1.1.1 49)⟩,⟨(R u49 bk1.2.1.2.2.1.1 49),(zp true [31,41,47] [] 0 0 (by decide)),(R u49 bk1.2.1.2.2.1.1 49),(R u49 bk1.2.1.2.2.1.1 49)⟩,⟨bk113.2.1.1.1.1,(zp false [5,20,29] [] 0 0 (by decide)),bk113.2.1.1.1.1,bk113.2.1.1.1.1⟩⟩,⟨⟨(R Z165 u20 20),(zp true [11,41] [32] 0 1 (by decide)),(R Z165 u20 20),(R Z165 u20 20)⟩,⟨Z1128,(R (zp true [13,25,62] [] 0 0 (by decide)) u78 78),Z1128,Z1128⟩,⟨Z1986,(zp false [5,33] [46] 0 1 (by decide)),Z1986,Z1986⟩,⟨(R Z2809 u56 56),(R (zp false [9,15,24] [] 0 0 (by decide)) u16 16),(R Z2809 u56 56),(R Z2809 u56 56)⟩⟩,⟨⟨(R Z349 u87 87),(R (R (zp true [35,61] [32] 0 1 (by decide)) u62 62) u126 126),(R Z349 u87 87),(R Z349 u87 87)⟩,⟨Z1319,(R (R (zp true [14,47,61] [] 0 0 (by decide)) u62 62) u126 126),Z1319,Z1319⟩,⟨bk43.1.2.1.2.2.1,(zp false [18,54] [46] 0 1 (by decide)),bk43.1.2.1.2.2.1,bk43.1.2.1.2.2.1⟩,⟨(R Z3102 u92 92),(R (R (zp false [15,27,29] [] 0 0 (by decide)) u16 16) u92 92),(R Z3102 u92 92),(R Z3102 u92 92)⟩⟩,⟨⟨(R Z587 u16 16),(zp true [7,25,31] [] 0 0 (by decide)),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R u93 Z1500 93),(R (R (R (zp true [22,47,61] [] 0 0 (by decide)) u62 62) u87 87) u126 126),(R u93 Z1500 93),(R u93 Z1500 93)⟩,⟨bk45.2.2.1.1.2.1,(R (zp false [3,15,20] [] 0 0 (by decide)) u16 16),bk45.2.2.1.1.2.1,bk45.2.2.1.1.2.1⟩,⟨Z3488,(zp false [20,24,57] [] 0 0 (by decide)),Z3488,Z3488⟩⟩⟩,⟨⟨⟨bk65.1.1.2.2.2.1,(zb 51 5 (by decide)),bk65.1.1.2.2.2.1,bk65.1.1.2.2.2.1⟩,⟨Z927,(R (R (zp true [11,31,61] [] 0 0 (by decide)) u62 62) u126 126),Z927,Z927⟩,⟨Z1778,(zp true [37,38,62] [] 0 0 (by decide)),Z1778,Z1778⟩,⟨Z2626,(R (zp false [5,27,53] [] 0 0 (by decide)) u92 92),Z2626,Z2626⟩⟩,⟨⟨bk1.2.2.1.1.2.2,(R (R (R (zp true [13,61] [16] 0 0 (by decide)) u62 62) u78 78) u126 126),bk1.2.2.1.1.2.2,bk1.2.2.1.1.2.2⟩,⟨(R u24 Z1152 24),(R (zp true [13,37,59] [] 0 0 (by decide)) u78 78),(R u24 Z1152 24),(R u24 Z1152 24)⟩,⟨Z2038,(zp false [6,29] [46] 0 1 (by decide)),Z2038,Z2038⟩,⟨bk113.2.2.2.2.1.1,(R (zp false [9,20,27] [] 0 0 (by decide)) u92 92),bk113.2.2.2.2.1.1,bk113.2.2.2.2.1.1⟩⟩,⟨⟨Z390,(zp true [47,62] [32] 0 1 (by decide)),Z390,Z390⟩,⟨Z1343,(zp true [21,26,41] [] 0 0 (by decide)),Z1343,Z1343⟩,⟨(R u107 Z2241 107),(zp false [20,57] [46] 0 1 (by decide)),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R Z3258 u128 128),(zp false [17,18,57] [] 0 0 (by decide)),(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨bk45.1.1.1.2.1,(zp true [7,31,62] [] 0 0 (by decide)),bk45.1.1.1.2.1,bk45.1.1.1.2.1⟩,⟨Z1533,(R (R (zp true [25,31,61] [] 0 0 (by decide)) u62 62) u126 126),Z1533,Z1533⟩,⟨(R u109 bk107.2.2.1.1.2.2 109),(zp false [3,29,53] [] 0 0 (by decide)),(R u109 bk107.2.2.1.1.2.2 109),(R u109 bk107.2.2.1.1.2.2 109)⟩,⟨Z3547,(zp false [20,54,57] [] 0 0 (by decide)),Z3547,Z3547⟩⟩⟩,⟨⟨⟨bk1.1.2.1.1.2.1,(zb 57 5 (by decide)),bk1.1.2.1.1.2.1,bk1.1.2.1.1.2.1⟩,⟨(R (R (R u84 Z1036 84) u88 88) u92 92),(R (zp true [13,14,25] [] 0 0 (by decide)) u78 78),(R (R (R u84 Z1036 84) u88 88) u92 92),(R (R (R u84 Z1036 84) u88 88) u92 92)⟩,⟨(R Z1862 u40 40),(R (R (zp true [47,61,62] [] 0 0 (by decide)) u62 62) u126 126),(R Z1862 u40 40),(R Z1862 u40 40)⟩,⟨(R u84 Z2674 84),(zp false [6,9,29] [] 0 0 (by decide)),(R u84 Z2674 84),(R u84 Z2674 84)⟩⟩,⟨⟨Z262,(R (zp true [22,31] [32] 0 1 (by decide)) u87 87),Z262,Z262⟩,⟨(R u24 Z1209 24),(zp true [14,21,62] [] 0 0 (by decide)),(R u24 Z1209 24),(R u24 Z1209 24)⟩,⟨(R u120 (R u104 Z2092 104) 120),(R (zp false [15,20] [40] 1 0 (by decide)) u16 16),(R u120 (R u104 Z2092 104) 120),(R u120 (R u104 Z2092 104) 120)⟩,⟨(R Z2993 u126 126),(R (zp false [9,27,57] [] 0 0 (by decide)) u92 92),(R Z2993 u126 126),(R Z2993 u126 126)⟩⟩,⟨⟨Z478,(R (zp true [7,13,31] [] 0 0 (by decide)) u78 78),Z478,Z478⟩,⟨Z1369,(zp true [21,41,47] [] 0 0 (by decide)),Z1369,Z1369⟩,⟨bk107.2.1.2.2.2.1,(zp false [29,33] [46] 0 1 (by decide)),bk107.2.1.2.2.2.1,bk107.2.1.2.2.2.1⟩,⟨Z3328,(R (zp false [17,27,29] [] 0 0 (by decide)) u92 92),Z3328,Z3328⟩⟩,⟨⟨(R Z747 u16 16),(R (zp true [11,13,14] [] 0 0 (by decide)) u78 78),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1589,(zp true [26,31,35] [] 0 0 (by decide)),Z1589,Z1589⟩,⟨bk113.1.1.1.2.2.1,(R (zp false [5,9,27] [] 0 0 (by decide)) u92 92),bk113.1.1.1.2.2.1,bk113.1.1.1.2.2.1⟩,⟨Z3613,(R (zp false [27,29,54] [] 0 0 (by decide)) u92 92),Z3613,Z3613⟩⟩⟩,⟨⟨⟨bk1.2.1.1.1.2.1,(zp true [7,31] [32] 0 1 (by decide)),bk1.2.1.1.1.2.1,bk1.2.1.1.1.2.1⟩,⟨(R u24 Z1098 24),(R (zp true [13,21,59] [] 0 0 (by decide)) u78 78),(R u24 Z1098 24),(R u24 Z1098 24)⟩,⟨Z1939,(zp false [3,54] [46] 0 1 (by decide)),Z1939,Z1939⟩,⟨Z2734,(zp false [6,20,51] [] 0 0 (by decide)),Z2734,Z2734⟩⟩,⟨⟨Z296,(zp true [26,47] [32] 0 1 (by decide)),Z296,Z296⟩,⟨(R u93 Z1287 93),(zp true [14,26,62] [] 0 0 (by decide)),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2176,(R (zp false [17,27] [46] 0 1 (by decide)) u92 92),Z2176,Z2176⟩,⟨bk107.2.2.2.2.2.2,(R (zp false [15,18,20] [] 0 0 (by decide)) u16 16),bk107.2.2.2.2.2.2,bk107.2.2.2.2.2.2⟩⟩,⟨⟨Z512,(R (zp true [7,21,22] [] 0 0 (by decide)) u87 87),Z512,Z512⟩,⟨Z1419,(R (zp true [22,26,62] [] 0 0 (by decide)) u87 87),Z1419,Z1419⟩,⟨(R u45 Z2312 45),(R (zp false [3,5,15] [] 0 0 (by decide)) u16 16),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3420,(zp false [18,20,29] [] 0 0 (by decide)),Z3420,Z3420⟩⟩,⟨⟨Z811,(zp true [11,21,37] [] 0 0 (by decide)),Z811,Z811⟩,⟨(R u24 Z1627 24),(zp true [26,47,62] [] 0 0 (by decide)),(R u24 Z1627 24),(R u24 Z1627 24)⟩,⟨bk49.1.2.2.1.1,(R (zp false [5,15,53] [] 0 0 (by decide)) u16 16),bk49.1.2.2.1.1,bk49.1.2.2.1.1⟩,⟨Z3680,(zp false [30,54,57] [] 0 0 (by decide)),Z3680,Z3680⟩⟩⟩⟩,⟨⟨⟨⟨bk1.1.1.2.1.2.2,(zb 47 1 (by decide)),bk1.1.1.2.1.2.2,bk1.1.1.2.1.2.2⟩,⟨(R u113 bk65.2.1.1.1.1 113),(R (R (zp true [11,25,61] [] 0 0 (by decide)) u62 62) u126 126),(R u113 bk65.2.1.1.1.1 113),(R u113 bk65.2.1.1.1.1 113)⟩,⟨Z1731,(R (R (zp true [31,47,61] [] 0 0 (by decide)) u62 62) u126 126),Z1731,Z1731⟩,⟨bk49.2.1.2.1.2.1,(zp false [5,20,53] [] 0 0 (by decide)),bk49.2.1.2.1.2.1,bk49.2.1.2.1.2.1⟩⟩,⟨⟨(R u84 Z173 84),(zp true [11,62] [32] 0 1 (by decide)),(R u84 Z173 84),(R u84 Z173 84)⟩,⟨Z1138,(R (zp true [13,31,35] [] 0 0 (by decide)) u78 78),Z1138,Z1138⟩,⟨Z1994,(zp false [5,53] [46] 0 1 (by decide)),Z1994,Z1994⟩,⟨(R u120 Z2818 120),(R (zp false [9,15,51] [] 0 0 (by decide)) u16 16),(R u120 Z2818 120),(R u120 Z2818 120)⟩⟩,⟨⟨Z353,(zp true [37,62] [16] 0 0 (by decide)),Z353,Z353⟩,⟨Z1323,(R (zp true [21,22,26] [] 0 0 (by decide)) u87 87),Z1323,Z1323⟩,⟨bk107.1.2.2.2.2.2,(zp false [20,29] [40] 1 0 (by decide)),bk107.1.2.2.2.2.2,bk107.1.2.2.2.2.2⟩,⟨bk109.2.2.2.2.2.2,(R (R (zp false [15,27,53] [] 0 0 (by decide)) u16 16) u92 92),bk109.2.2.2.2.2.2,bk109.2.2.2.2.2.2⟩⟩,⟨⟨Z592,(zp true [7,25,62] [] 0 0 (by decide)),Z592,Z592⟩,⟨(R u93 Z1505 93),(zp true [25,26,31] [] 0 0 (by decide)),(R u93 Z1505 93),(R u93 Z1505 93)⟩,⟨bk45.2.1.2.1.2.2,(zp false [3,17,29] [] 0 0 (by decide)),bk45.2.1.2.1.2.2,bk45.2.1.2.1.2.2⟩,⟨Z3495,(R (zp false [20,27,57] [] 0 0 (by decide)) u92 92),Z3495,Z3495⟩⟩⟩,⟨⟨⟨bk65.1.2.1.1.1,(zb 53 3 (by decide)),bk65.1.2.1.1.1,bk65.1.2.1.1.1⟩,⟨(R Z957 u20 20),(R (R (zp true [11,37,61] [] 0 0 (by decide)) u62 62) u126 126),(R Z957 u20 20),(R Z957 u20 20)⟩,⟨Z1782,(R (R (zp true [37,61,62] [] 0 0 (by decide)) u62 62) u126 126),Z1782,Z1782⟩,⟨(R Z2652 u20 20),(zp false [5,29,51] [] 0 0 (by decide)),(R Z2652 u20 20),(R Z2652 u20 20)⟩⟩,⟨⟨bk65.2.2.1.1.2.1,(R (zp true [13,62] [32] 0 1 (by decide)) u78 78),bk65.2.2.1.1.2.1,bk65.2.2.1.1.2.1⟩,⟨(R u24 Z1156 24),(R (R (R (zp true [13,41,61] [] 0 0 (by decide)) u62 62) u78 78) u126 126),(R u24 Z1156 24),(R u24 Z1156 24)⟩,⟨(R u104 Z2080 104),(zp false [6,54] [46] 0 1 (by decide)),(R u104 Z2080 104),(R u104 Z2080 104)⟩,⟨Z2962,(zp false [9,20,53] [] 0 0 (by decide)),Z2962,Z2962⟩⟩,⟨⟨(R Z400 u88 88),(R (R (zp true [61,62] [32] 0 1 (by decide)) u62 62) u126 126),(R Z400 u88 88),(R Z400 u88 88)⟩,⟨Z1353,(zp true [21,35,37] [] 0 0 (by decide)),Z1353,Z1353⟩,⟨bk43.2.1.2.2.1.1,(zp false [24,53] [46] 0 1 (by decide)),bk43.2.1.2.2.1.1,bk43.2.1.2.2.1.1⟩,⟨Z3263,(zp false [17,20,30] [] 0 0 (by decide)),Z3263,Z3263⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(zp true [7,37,47] [] 0 0 (by decide)),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1546 93),(zp true [25,37,59] [] 0 0 (by decide)),(R u93 Z1546 93),(R u93 Z1546 93)⟩,⟨(R (R Z2457 u16 16) u40 40),(R (zp false [5,6,15] [] 0 0 (by decide)) u16 16),(R (R Z2457 u16 16) u40 40),(R (R Z2457 u16 16) u40 40)⟩,⟨Z3553,(zp false [24,29,57] [] 0 0 (by decide)),Z3553,Z3553⟩⟩⟩,⟨⟨⟨bk65.1.2.1.2.1.1,(m.conC 0 (by decide)),bk65.1.2.1.2.1.1,bk65.1.2.1.2.1.1⟩,⟨(R (R (R u84 Z1041 84) u88 88) u92 92),(R (zp true [13,14,37] [] 0 0 (by decide)) u78 78),(R (R (R u84 Z1041 84) u88 88) u92 92),(R (R (R u84 Z1041 84) u88 88) u92 92)⟩,⟨(R u104 Z1875 104),(zp false [3,5] [40] 0 0 (by decide)),(R u104 Z1875 104),(R u104 Z1875 104)⟩,⟨bk49.2.2.1.2.2.1,(R (zp false [6,15,20] [] 0 0 (by decide)) u16 16),bk49.2.2.1.2.2.1,bk49.2.2.1.2.2.1⟩⟩,⟨⟨Z270,(R (zp true [22,47] [32] 0 1 (by decide)) u87 87),Z270,Z270⟩,⟨(R (R u24 (R Z1224 u20 20) 24) u56 56),(R (zp true [14,22,47] [] 0 0 (by decide)) u87 87),(R (R u24 (R Z1224 u20 20) 24) u56 56),(R (R u24 (R Z1224 u20 20) 24) u56 56)⟩,⟨(R u104 Z2097 104),(R (R (zp false [15,27] [46] 0 1 (by decide)) u16 16) u92 92),(R u104 Z2097 104),(R u104 Z2097 104)⟩,⟨(R Z2997 u126 126),(zp false [9,29,57] [] 0 0 (by decide)),(R Z2997 u126 126),(R Z2997 u126 126)⟩⟩,⟨⟨Z489,(R (zp true [7,13,47] [] 0 0 (by decide)) u78 78),Z489,Z489⟩,⟨Z1400,(R (R (zp true [21,47,61] [] 0 0 (by decide)) u62 62) u126 126),Z1400,Z1400⟩,⟨bk107.2.1.1.2.2.1,(zp false [29,54] [40] 1 0 (by decide)),bk107.2.1.1.2.2.1,bk107.2.1.1.2.2.1⟩,⟨Z3353,(R (zp false [17,27,57] [] 0 0 (by decide)) u92 92),Z3353,Z3353⟩⟩,⟨⟨Z753,(R (zp true [11,13,37] [] 0 0 (by decide)) u78 78),Z753,Z753⟩,⟨(R u93 Z1599 93),(zp true [26,31,47] [] 0 0 (by decide)),(R u93 Z1599 93),(R u93 Z1599 93)⟩,⟨bk113.1.1.2.1.2.2,(zp false [5,9,51] [] 0 0 (by decide)),bk113.1.1.2.1.2.2,bk113.1.1.2.1.2.2⟩,⟨Z3635,(R (zp false [27,51,57] [] 0 0 (by decide)) u92 92),Z3635,Z3635⟩⟩⟩,⟨⟨⟨bk65.2.1.2.1.1,(R (R (zp true [7,61] [16] 1 0 (by decide)) u62 62) u126 126),bk65.2.1.2.1.1,bk65.2.1.2.1.1⟩,⟨Z1103,(R (R (zp true [13,22,31] [] 0 0 (by decide)) u78 78) u87 87),Z1103,Z1103⟩,⟨(R Z1964 u40 40),(R (zp false [5,15] [46] 0 1 (by decide)) u16 16),(R Z1964 u40 40),(R Z1964 u40 40)⟩,⟨(R (R Z2760 u56 56) u62 62),(zp false [6,24,57] [] 0 0 (by decide)),(R (R Z2760 u56 56) u62 62),(R (R Z2760 u56 56) u62 62)⟩⟩,⟨⟨Z300,(zp true [31,35] [32] 0 1 (by decide)),Z300,Z300⟩,⟨Z1307,(zp true [14,31,41] [] 0 0 (by decide)),Z1307,Z1307⟩,⟨Z2195,(zp false [17,53] [40] 1 0 (by decide)),Z2195,Z2195⟩,⟨Z3052,(R (zp false [15,18,54] [] 0 0 (by decide)) u16 16),Z3052,Z3052⟩⟩,⟨⟨bk107.1.1.1.2.1.1,(zp true [7,21,38] [] 0 0 (by decide)),bk107.1.1.1.2.1.1,bk107.1.1.1.2.1.1⟩,⟨Z1426,(R (zp true [22,31,62] [] 0 0 (by decide)) u87 87),Z1426,Z1426⟩,⟨bk109.2.1.1.1.1,(zp false [3,5,29] [] 0 0 (by decide)),bk109.2.1.1.1.1,bk109.2.1.1.1.1⟩,⟨Z3436,(zp false [18,29,30] [] 0 0 (by decide)),Z3436,Z3436⟩⟩,⟨⟨Z821,(zp true [11,21,59] [] 0 0 (by decide)),Z821,Z821⟩,⟨(R u64 (R u24 Z1634 24) 64),(zp true [31,35,38] [] 0 0 (by decide)),(R u64 (R u24 Z1634 24) 64),(R u64 (R u24 Z1634 24) 64)⟩,⟨bk49.1.2.2.1.2.2,(zp false [5,17,24] [] 0 0 (by decide)),bk49.1.2.2.1.2.2,bk49.1.2.2.1.2.2⟩,(zb 38 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.1,(zb 47 5 (by decide)),bk65.1.1.1.2.1,bk65.1.1.1.2.1⟩,⟨(R Z906 u20 20),(zp true [11,26,41] [] 0 0 (by decide)),(R Z906 u20 20),(R Z906 u20 20)⟩,⟨Z1754,(R (R (zp true [35,38,61] [] 0 0 (by decide)) u62 62) u126 126),Z1754,Z1754⟩,⟨bk113.2.1.2.1.2.2,(zp false [5,24,29] [] 0 0 (by decide)),bk113.2.1.2.1.2.2,bk113.2.1.2.1.2.2⟩⟩,⟨⟨(R u84 Z181 84),(R (zp true [13,26] [16] 1 0 (by decide)) u78 78),(R u84 Z181 84),(R u84 Z181 84)⟩,⟨(R Z1142 u88 88),(R (zp true [13,31,47] [] 0 0 (by decide)) u78 78),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R Z2020 u40 40),(R (zp false [6,15] [46] 0 1 (by decide)) u16 16),(R Z2020 u40 40),(R Z2020 u40 40)⟩,⟨(R u120 Z2867 120),(zp false [9,17,24] [] 0 0 (by decide)),(R u120 Z2867 120),(R u120 Z2867 120)⟩⟩,⟨⟨(R u24 Z365 24),(R (R (zp true [38,61] [32] 0 1 (by decide)) u62 62) u126 126),(R u24 Z365 24),(R u24 Z365 24)⟩,⟨Z1327,(R (zp true [21,22,62] [] 0 0 (by decide)) u87 87),Z1327,Z1327⟩,⟨bk107.1.2.2.1.2.1,(zp false [20,33] [46] 0 1 (by decide)),bk107.1.2.2.1.2.1,bk107.1.2.2.1.2.1⟩,⟨(R u109 (R u93 Z3151 93) 109),(R (zp false [15,29,51] [] 0 0 (by decide)) u16 16),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R Z612 u92 92),(R (R (zp true [7,26,61] [] 0 0 (by decide)) u62 62) u126 126),(R Z612 u92 92),(R Z612 u92 92)⟩,⟨(R u93 Z1514 93),(zp true [25,26,59] [] 0 0 (by decide)),(R u93 Z1514 93),(R u93 Z1514 93)⟩,⟨bk109.2.1.2.2.1,(zp false [3,20,30] [] 0 0 (by decide)),bk109.2.1.2.2.1,bk109.2.1.2.2.1⟩,⟨Z3501,(zp false [20,29,53] [] 0 0 (by decide)),Z3501,Z3501⟩⟩⟩,⟨⟨⟨bk1.1.2.1.2.2.1,(zb 54 2 (by decide)),bk1.1.2.1.2.2.1,bk1.1.2.1.2.2.1⟩,⟨(R u84 Z970 84),(zp true [11,41,59] [] 0 0 (by decide)),(R u84 Z970 84),(R u84 Z970 84)⟩,⟨bk107.1.1.2.2.2.2,(R (R (zp true [38,61,62] [] 0 0 (by decide)) u62 62) u126 126),bk107.1.1.2.2.2.2,bk107.1.1.2.2.2.2⟩,⟨(R u120 (R u84 Z2661 84) 120),(zp false [5,30,33] [] 0 0 (by decide)),(R u120 (R u84 Z2661 84) 120),(R u120 (R u84 Z2661 84) 120)⟩⟩,⟨⟨bk65.2.2.1.2.2.2,(zp true [14,37] [32] 0 1 (by decide)),bk65.2.2.1.2.2.2,bk65.2.2.1.2.2.2⟩,⟨Z1160,(R (R (R (zp true [13,59,61] [] 0 0 (by decide)) u62 62) u78 78) u126 126),Z1160,Z1160⟩,⟨(R u104 Z2084 104),(zp false [9,20] [46] 0 1 (by decide)),(R u104 Z2084 104),(R u104 Z2084 104)⟩,⟨(R Z2972 u62 62),(zp false [9,24,33] [] 0 0 (by decide)),(R Z2972 u62 62),(R Z2972 u62 62)⟩⟩,⟨⟨bk65.2.2.2.2.2.2,(zp true [7,11,37] [] 0 0 (by decide)),bk65.2.2.2.2.2.2,bk65.2.2.2.2.2.2⟩,⟨(R Z1357 u92 92),(zp true [21,37,38] [] 0 0 (by decide)),(R Z1357 u92 92),(R Z1357 u92 92)⟩,⟨bk43.2.1.2.2.1.2,(R (zp false [27,29] [46] 0 1 (by decide)) u92 92),bk43.2.1.2.2.1.2,bk43.2.1.2.2.1.2⟩,⟨(R u64 Z3283 64),(R (zp false [17,24,27] [] 0 0 (by decide)) u92 92),(R u64 Z3283 64),(R u64 Z3283 64)⟩⟩,⟨⟨(R Z692 u16 16),(zp true [7,38,59] [] 0 0 (by decide)),(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R (R Z1571 u78 78) u126 126),(R (R (zp true [25,38,61] [] 0 0 (by decide)) u62 62) u126 126),(R (R Z1571 u78 78) u126 126),(R (R Z1571 u78 78) u126 126)⟩,⟨bk49.1.1.1.1.2.2,(zp false [5,6,33] [] 0 0 (by decide)),bk49.1.1.1.1.2.2,bk49.1.1.1.1.2.2⟩,⟨Z3570,(zp false [24,51,53] [] 0 0 (by decide)),Z3570,Z3570⟩⟩⟩,⟨⟨⟨bk65.1.2.2.1.2.2,(m.conC 6 (by decide)),bk65.1.2.2.1.2.2,bk65.1.2.2.1.2.2⟩,⟨(R Z1067 u29 29),(R (zp true [13,14,59] [] 0 0 (by decide)) u78 78),(R Z1067 u29 29),(R Z1067 u29 29)⟩,⟨Z1887,(R (zp false [3,15] [46] 0 1 (by decide)) u16 16),Z1887,Z1887⟩,⟨bk113.2.2.1.1.2.1,(R (zp false [6,15,33] [] 0 0 (by decide)) u16 16),bk113.2.2.1.1.2.1,bk113.2.2.1.1.2.1⟩⟩,⟨⟨Z277,(R (R (zp true [25,61] [16] 1 0 (by decide)) u62 62) u126 126),Z277,Z277⟩,⟨Z1254,(zp true [14,25,26] [] 0 0 (by decide)),Z1254,Z1254⟩,⟨(R u45 bk43.1.2.1.2.1.2 45),(R (zp false [15,30] [46] 0 1 (by decide)) u16 16),(R u45 bk43.1.2.1.2.1.2 45),(R u45 bk43.1.2.1.2.1.2 45)⟩,⟨bk43.2.2.2.1.2.1,(R (zp false [15,17,20] [] 0 0 (by decide)) u16 16),bk43.2.2.2.1.2.1,bk43.2.2.2.1.2.1⟩⟩,⟨⟨Z501,(zp true [7,14,21] [] 0 0 (by decide)),Z501,Z501⟩,⟨(R Z1408 u92 92),(R (zp true [22,25,37] [] 0 0 (by decide)) u87 87),(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨bk45.1.2.2.2.1,(zp false [33,53] [46] 0 1 (by decide)),bk45.1.2.2.2.1,bk45.1.2.2.2.1⟩,⟨Z3375,(zp false [17,29,53] [] 0 0 (by decide)),Z3375,Z3375⟩⟩,⟨⟨Z772,(zp true [11,14,25] [] 0 0 (by decide)),Z772,Z772⟩,⟨Z1605,(zp true [26,37,59] [] 0 0 (by decide)),Z1605,Z1605⟩,⟨bk113.1.1.2.2.2.2,(R (zp false [5,15,17] [] 0 0 (by decide)) u16 16),bk113.1.1.2.2.2.2,bk113.1.1.2.2.2.2⟩,⟨Z3652,(zp false [29,33,51] [] 0 0 (by decide)),Z3652,Z3652⟩⟩⟩,⟨⟨⟨bk65.2.1.1.2.2.1,(zp true [11,14] [16] 1 0 (by decide)),bk65.2.1.1.2.2.1,bk65.2.1.1.2.2.1⟩,⟨(R u24 Z1108 24),(R (R (zp true [13,22,59] [] 0 0 (by decide)) u78 78) u87 87),(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨(R u104 Z1973 104),(zp false [5,20] [40] 1 0 (by decide)),(R u104 Z1973 104),(R u104 Z1973 104)⟩,⟨(R u120 Z2772 120),(zp false [6,29,33] [] 0 0 (by decide)),(R u120 Z2772 120),(R u120 Z2772 120)⟩⟩,⟨⟨Z309,(zp true [31,47] [32] 0 1 (by decide)),Z309,Z309⟩,⟨Z1311,(R (R (zp true [14,35,61] [] 0 0 (by decide)) u62 62) u126 126),Z1311,Z1311⟩,⟨Z2202,(zp false [17,57] [46] 0 1 (by decide)),Z2202,Z2202⟩,⟨Z3067,(R (zp false [15,20,30] [] 0 0 (by decide)) u16 16),Z3067,Z3067⟩⟩,⟨⟨bk107.1.1.2.1.1,(zp true [7,21,62] [] 0 0 (by decide)),bk107.1.1.2.1.1,bk107.1.1.2.1.1⟩,⟨(R Z1435 u20 20),(R (zp true [22,37,62] [] 0 0 (by decide)) u87 87),(R Z1435 u20 20),(R Z1435 u20 20)⟩,⟨bk109.1.2.1.2.2.2,(R (zp false [3,6,15] [] 0 0 (by decide)) u16 16),bk109.1.2.1.2.2.2,bk109.1.2.1.2.2.2⟩,⟨Z3454,(zp false [18,29,54] [] 0 0 (by decide)),Z3454,Z3454⟩⟩,⟨⟨(R Z825 u78 78),(R (zp true [11,22,26] [] 0 0 (by decide)) u87 87),(R Z825 u78 78),(R Z825 u78 78)⟩,⟨(R u64 (R u24 Z1643 24) 64),(R (R (zp true [31,35,61] [] 0 0 (by decide)) u62 62) u126 126),(R u64 (R u24 Z1643 24) 64),(R u64 (R u24 Z1643 24) 64)⟩,⟨bk49.1.2.1.1.2.2,(zp false [5,17,51] [] 0 0 (by decide)),bk49.1.2.1.1.2.2,bk49.1.2.1.1.2.2⟩,(zb 41 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.2.1,(zb 51 1 (by decide)),bk65.1.1.2.1.2.1,bk65.1.1.2.1.2.1⟩,⟨(R u84 Z922 84),(zp true [11,31,37] [] 0 0 (by decide)),(R u84 Z922 84),(R u84 Z922 84)⟩,⟨Z1771,(R (R (zp true [35,47,61] [] 0 0 (by decide)) u62 62) u126 126),Z1771,Z1771⟩,⟨bk113.2.1.1.2.1,(zp false [5,24,57] [] 0 0 (by decide)),bk113.2.1.1.2.1,bk113.2.1.1.2.1⟩⟩,⟨⟨Z189,(R (zp true [13,37] [32] 0 1 (by decide)) u78 78),Z189,Z189⟩,⟨(R Z1147 u88 88),(R (zp true [13,35,47] [] 0 0 (by decide)) u78 78),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R u104 Z2028 104),(zp false [6,20] [46] 0 1 (by decide)),(R u104 Z2028 104),(R u104 Z2028 104)⟩,⟨(R (R u120 (R Z2888 u88 88) 120) u128 128),(zp false [9,17,53] [] 0 0 (by decide)),(R (R u120 (R Z2888 u88 88) 120) u128 128),(R (R u120 (R Z2888 u88 88) 120) u128 128)⟩⟩,⟨⟨(R u104 Z383 104),(R (R (zp true [47,61] [16] 0 0 (by decide)) u62 62) u126 126),(R u104 Z383 104),(R u104 Z383 104)⟩,⟨Z1339,(R (R (zp true [21,25,61] [] 0 0 (by decide)) u62 62) u126 126),Z1339,Z1339⟩,⟨bk107.2.1.1.1.2.1,(zp false [20,53] [46] 0 1 (by decide)),bk107.2.1.1.1.2.1,bk107.2.1.1.1.2.1⟩,⟨(R u64 Z3220 64),(R (zp false [15,30,54] [] 0 0 (by decide)) u16 16),(R u64 Z3220 64),(R u64 Z3220 64)⟩⟩,⟨⟨(R Z616 u92 92),(zp true [7,31,38] [] 0 0 (by decide)),(R Z616 u92 92),(R Z616 u92 92)⟩,⟨(R u93 Z1518 93),(zp true [25,31,38] [] 0 0 (by decide)),(R u93 Z1518 93),(R u93 Z1518 93)⟩,⟨(R u45 bk43.2.2.1.1.2.2 45),(zp false [3,24,57] [] 0 0 (by decide)),(R u45 bk43.2.2.1.1.2.2 45),(R u45 bk43.2.2.1.1.2.2 45)⟩,⟨Z3521,(zp false [20,30,53] [] 0 0 (by decide)),Z3521,Z3521⟩⟩⟩,⟨⟨⟨bk1.1.2.1.2.2.2,(zb 57 0 (by decide)),bk1.1.2.1.2.2.2,bk1.1.2.1.2.2.2⟩,⟨(R u84 Z1018 84),(zp true [11,47,62] [] 0 0 (by decide)),(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨Z1852,(R (R (zp true [41,59,61] [] 0 0 (by decide)) u62 62) u126 126),Z1852,Z1852⟩,⟨(R u84 Z2669 84),(zp false [5,51,57] [] 0 0 (by decide)),(R u84 Z2669 84),(R u84 Z2669 84)⟩⟩,⟨⟨Z244,(R (R (zp true [21,61] [16] 1 0 (by decide)) u62 62) u126 126),Z244,Z244⟩,⟨Z1166,(zp true [14,21,37] [] 0 0 (by decide)),Z1166,Z1166⟩,⟨(R u104 Z2088 104),(zp false [9,53] [46] 0 1 (by decide)),(R u104 Z2088 104),(R u104 Z2088 104)⟩,⟨Z2986,(R (zp false [9,27,30] [] 0 0 (by decide)) u92 92),Z2986,Z2986⟩⟩,⟨⟨Z463,(R (zp true [7,13,21] [] 0 0 (by decide)) u78 78),Z463,Z463⟩,⟨Z1361,(zp true [21,37,62] [] 0 0 (by decide)),Z1361,Z1361⟩,⟨bk107.2.1.2.1.2.2,(R (zp false [27,54] [46] 0 1 (by decide)) u92 92),bk107.2.1.2.1.2.2,bk107.2.1.2.1.2.2⟩,⟨Z3322,(zp false [17,24,51] [] 0 0 (by decide)),Z3322,Z3322⟩⟩,⟨⟨Z696,(R (R (zp true [7,47,61] [] 0 0 (by decide)) u62 62) u126 126),Z696,Z696⟩,⟨Z1579,(zp true [25,41,62] [] 0 0 (by decide)),Z1579,Z1579⟩,⟨bk49.1.1.2.1.2.2,(R (zp false [5,9,15] [] 0 0 (by decide)) u16 16),bk49.1.1.2.1.2.2,bk49.1.1.2.1.2.2⟩,⟨Z3582,(zp false [24,53,57] [] 0 0 (by decide)),Z3582,Z3582⟩⟩⟩,⟨⟨⟨Z88,(R (zp true [7,13] [32] 0 1 (by decide)) u78 78),Z88,Z88⟩,⟨(R Z1091 u87 87),(R (zp true [13,21,35] [] 0 0 (by decide)) u78 78),(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨bk109.1.1.2.1.2,(zp false [3,24] [46] 0 1 (by decide)),bk109.1.1.2.1.2,bk109.1.1.2.1.2⟩,⟨bk113.2.2.1.2.2.1,(R (zp false [6,18,27] [] 0 0 (by decide)) u92 92),bk113.2.2.1.2.2.1,bk113.2.2.1.2.2.1⟩⟩,⟨⟨Z289,(zp true [26,37] [32] 0 1 (by decide)),Z289,Z289⟩,⟨(R Z1279 u29 29),(zp true [14,25,62] [] 0 0 (by decide)),(R Z1279 u29 29),(R Z1279 u29 29)⟩,⟨(R u109 bk107.1.2.1.2.1.2 109),(zp false [17,20] [40] 1 0 (by decide)),(R u109 bk107.1.2.1.2.1.2 109),(R u109 bk107.1.2.1.2.1.2 109)⟩,⟨bk107.2.2.2.1.2.2,(R (zp false [15,17,30] [] 0 0 (by decide)) u16 16),bk107.2.2.2.1.2.2,bk107.2.2.2.1.2.2⟩⟩,⟨⟨(R Z508 u78 78),(zp true [7,14,37] [] 0 0 (by decide)),(R Z508 u78 78),(R Z508 u78 78)⟩,⟨Z1412,(R (zp true [22,25,62] [] 0 0 (by decide)) u87 87),Z1412,Z1412⟩,⟨bk45.1.2.1.2.2.2,(zp false [51,57] [40] 1 0 (by decide)),bk45.1.2.1.2.2.2,bk45.1.2.1.2.2.2⟩,⟨Z3399,(zp false [17,51,54] [] 0 0 (by decide)),Z3399,Z3399⟩⟩,⟨⟨Z776,(R (R (zp true [11,14,61] [] 0 0 (by decide)) u62 62) u126 126),Z776,Z776⟩,⟨(R u93 Z1614 93),(zp true [26,38,62] [] 0 0 (by decide)),(R u93 Z1614 93),(R u93 Z1614 93)⟩,⟨bk113.1.1.1.1.1,(R (zp false [5,15,29] [] 0 0 (by decide)) u16 16),bk113.1.1.1.1.1,bk113.1.1.1.1.1⟩,⟨Z3660,(zp false [29,51,54] [] 0 0 (by decide)),Z3660,Z3660⟩⟩⟩,⟨⟨⟨Z148,(zp true [11,31] [32] 0 1 (by decide)),Z148,Z148⟩,⟨Z1112,(R (zp true [13,25,37] [] 0 0 (by decide)) u78 78),Z1112,Z1112⟩,⟨(R u104 Z1982 104),(zp false [5,29] [40] 0 0 (by decide)),(R u104 Z1982 104),(R u104 Z1982 104)⟩,⟨(R Z2785 u126 126),(zp false [6,30,51] [] 0 0 (by decide)),(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩,⟨⟨Z331,(zp true [31,62] [32] 0 1 (by decide)),Z331,Z331⟩,⟨Z1315,(zp true [14,38,59] [] 0 0 (by decide)),Z1315,Z1315⟩,⟨Z2206,(zp false [18,29] [40] 1 0 (by decide)),Z2206,Z2206⟩,⟨Z3080,(R (zp false [15,20,54] [] 0 0 (by decide)) u16 16),Z3080,Z3080⟩⟩,⟨⟨Z565,(R (zp true [7,22,47] [] 0 0 (by decide)) u87 87),Z565,Z565⟩,⟨(R u93 Z1495 93),(R (zp true [22,38,62] [] 0 0 (by decide)) u87 87),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨bk109.1.2.1.1.2,(zp false [3,6,30] [] 0 0 (by decide)),bk109.1.2.1.1.2,bk109.1.2.1.1.2⟩,⟨Z3462,(zp false [20,24,29] [] 0 0 (by decide)),Z3462,Z3462⟩⟩,⟨⟨(R Z829 u78 78),(zp true [11,25,26] [] 0 0 (by decide)),(R Z829 u78 78),(R Z829 u78 78)⟩,⟨(R (R Z1674 u92 92) u128 128),(zp true [31,38,41] [] 0 0 (by decide)),(R (R Z1674 u92 92) u128 128),(R (R Z1674 u92 92) u128 128)⟩,⟨bk113.1.2.1.2.2.1,(zp false [5,18,29] [] 0 0 (by decide)),bk113.1.2.1.2.2.1,bk113.1.2.1.2.2.1⟩,(zb 42 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.1.2.1,(zb 44 2 (by decide)),bk1.1.1.1.2.1,bk1.1.1.1.2.1⟩,⟨(R u113 bk65.1.2.2.2.1.2 113),(zp true [11,25,41] [] 0 0 (by decide)),(R u113 bk65.1.2.2.2.1.2 113),(R u113 bk65.1.2.2.2.1.2 113)⟩,⟨(R u113 bk65.2.1.2.2.1.1 113),(zp true [31,41,59] [] 0 0 (by decide)),(R u113 bk65.2.1.2.2.1.1 113),(R u113 bk65.2.1.2.2.1.1 113)⟩,⟨bk113.1.2.2.2.2.2,(zp false [5,20,30] [] 0 0 (by decide)),bk113.1.2.2.2.2.2,bk113.1.2.2.2.2.2⟩⟩,⟨⟨(R Z166 u20 20),(zp true [11,47] [32] 0 1 (by decide)),(R Z166 u20 20),(R Z166 u20 20)⟩,⟨Z1129,(R (zp true [13,26,37] [] 0 0 (by decide)) u78 78),Z1129,Z1129⟩,⟨Z1987,(zp false [5,51] [40] 1 0 (by decide)),Z1987,Z1987⟩,⟨(R Z2810 u56 56),(R (R (zp false [9,15,27] [] 0 0 (by decide)) u16 16) u92 92),(R Z2810 u56 56),(R Z2810 u56 56)⟩⟩,⟨⟨(R Z350 u87 87),(zp true [35,62] [32] 0 1 (by decide)),(R Z350 u87 87),(R Z350 u87 87)⟩,⟨Z1320,(zp true [14,47,62] [] 0 0 (by decide)),Z1320,Z1320⟩,⟨bk43.2.1.1.2.1.2,(zp false [20,24] [40] 1 0 (by decide)),bk43.2.1.1.2.1.2,bk43.2.1.1.2.1.2⟩,⟨(R (R Z3103 u92 92) u128 128),(R (R (zp false [15,27,30] [] 0 0 (by decide)) u16 16) u92 92),(R (R Z3103 u92 92) u128 128),(R (R Z3103 u92 92) u128 128)⟩⟩,⟨⟨(R Z588 u16 16),(zp true [7,25,37] [] 0 0 (by decide)),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R u93 Z1501 93),(R (zp true [22,47,62] [] 0 0 (by decide)) u87 87),(R u93 Z1501 93),(R u93 Z1501 93)⟩,⟨bk45.2.2.1.1.1,(R (R (zp false [3,15,27] [] 0 0 (by decide)) u16 16) u92 92),bk45.2.2.1.1.1,bk45.2.2.1.1.1⟩,⟨Z3489,(R (zp false [20,27,29] [] 0 0 (by decide)) u92 92),Z3489,Z3489⟩⟩⟩,⟨⟨⟨bk65.1.1.2.2.1.1,(zb 53 0 (by decide)),bk65.1.1.2.2.1.1,bk65.1.1.2.2.1.1⟩,⟨Z934,(zp true [11,35,41] [] 0 0 (by decide)),Z934,Z934⟩,⟨Z1779,(R (R (zp true [37,41,61] [] 0 0 (by decide)) u62 62) u126 126),Z1779,Z1779⟩,⟨Z2628,(R (zp false [5,27,54] [] 0 0 (by decide)) u92 92),Z2628,Z2628⟩⟩,⟨⟨bk1.2.2.1.2.1.1,(R (R (R (zp true [13,61] [16] 1 0 (by decide)) u62 62) u78 78) u126 126),bk1.2.2.1.2.1.1,bk1.2.2.1.2.1.1⟩,⟨(R u24 Z1153 24),(R (R (R (zp true [13,37,61] [] 0 0 (by decide)) u62 62) u78 78) u126 126),(R u24 Z1153 24),(R u24 Z1153 24)⟩,⟨Z2048,(zp false [6,30] [46] 0 1 (by decide)),Z2048,Z2048⟩,⟨bk113.2.2.2.1.2.1,(zp false [9,20,29] [] 0 0 (by decide)),bk113.2.2.2.1.2.1,bk113.2.2.2.1.2.1⟩⟩,⟨⟨(R u104 Z392 104),(R (R (zp true [59,61] [32] 0 1 (by decide)) u62 62) u126 126),(R u104 Z392 104),(R u104 Z392 104)⟩,⟨Z1350,(R (R (zp true [21,26,61] [] 0 0 (by decide)) u62 62) u126 126),Z1350,Z1350⟩,⟨Z2242,(R (zp false [24,27] [46] 0 1 (by decide)) u92 92),Z2242,Z2242⟩,⟨(R Z3260 u128 128),(zp false [17,20,24] [] 0 0 (by decide)),(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩,⟨⟨bk45.1.1.1.1.2.2,(zp true [7,35,37] [] 0 0 (by decide)),bk45.1.1.1.1.2.2,bk45.1.1.1.1.2.2⟩,⟨Z1536,(zp true [25,35,37] [] 0 0 (by decide)),Z1536,Z1536⟩,⟨(R u109 bk107.2.2.1.2.1.1 109),(zp false [3,29,54] [] 0 0 (by decide)),(R u109 bk107.2.2.1.2.1.1 109),(R u109 bk107.2.2.1.2.1.1 109)⟩,⟨Z3548,(R (zp false [24,27,29] [] 0 0 (by decide)) u92 92),Z3548,Z3548⟩⟩⟩,⟨⟨⟨bk65.1.2.1.2.1.2,(m.conC 2 (by decide)),bk65.1.2.1.2.1.2,bk65.1.2.1.2.1.2⟩,⟨(R (R (R u84 Z1037 84) u88 88) u92 92),(R (zp true [13,14,26] [] 0 0 (by decide)) u78 78),(R (R (R u84 Z1037 84) u88 88) u92 92),(R (R (R u84 Z1037 84) u88 88) u92 92)⟩,⟨(R Z1863 u40 40),(R (R (zp true [59,61,62] [] 0 0 (by decide)) u62 62) u126 126),(R Z1863 u40 40),(R Z1863 u40 40)⟩,⟨Z2681,(zp false [6,9,53] [] 0 0 (by decide)),Z2681,Z2681⟩⟩,⟨⟨Z263,(R (zp true [22,35] [32] 0 1 (by decide)) u87 87),Z263,Z263⟩,⟨(R u24 Z1215 24),(R (zp true [14,22,26] [] 0 0 (by decide)) u87 87),(R u24 Z1215 24),(R u24 Z1215 24)⟩,⟨(R u104 Z2093 104),(R (zp false [15,20] [46] 0 1 (by decide)) u16 16),(R u104 Z2093 104),(R u104 Z2093 104)⟩,⟨(R Z2994 u126 126),(zp false [9,29,33] [] 0 0 (by decide)),(R Z2994 u126 126),(R Z2994 u126 126)⟩⟩,⟨⟨Z483,(R (zp true [7,13,35] [] 0 0 (by decide)) u78 78),Z483,Z483⟩,⟨Z1383,(zp true [21,41,59] [] 0 0 (by decide)),Z1383,Z1383⟩,⟨bk107.2.1.2.2.2.2,(zp false [29,51] [40] 1 0 (by decide)),bk107.2.1.2.2.2.2,bk107.2.1.2.2.2.2⟩,⟨Z3339,(R (zp false [17,27,51] [] 0 0 (by decide)) u92 92),Z3339,Z3339⟩⟩,⟨⟨(R Z748 u16 16),(R (zp true [11,13,21] [] 0 0 (by decide)) u78 78),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1590,(zp true [26,31,37] [] 0 0 (by decide)),Z1590,Z1590⟩,⟨bk113.1.1.1.2.2.2,(zp false [5,9,29] [] 0 0 (by decide)),bk113.1.1.1.2.2.2,bk113.1.1.1.2.2.2⟩,⟨Z3620,(R (zp false [27,29,57] [] 0 0 (by decide)) u92 92),Z3620,Z3620⟩⟩⟩,⟨⟨⟨bk1.2.1.1.1.2.2,(zp true [7,35] [32] 0 1 (by decide)),bk1.2.1.1.1.2.2,bk1.2.1.1.1.2.2⟩,⟨(R u24 Z1099 24),(R (R (R (zp true [13,21,61] [] 0 0 (by decide)) u62 62) u78 78) u126 126),(R u24 Z1099 24),(R u24 Z1099 24)⟩,⟨Z1943,(zp false [3,57] [46] 0 1 (by decide)),Z1943,Z1943⟩,⟨(R (R Z2756 u56 56) u62 62),(zp false [6,20,53] [] 0 0 (by decide)),(R (R Z2756 u56 56) u62 62),(R (R Z2756 u56 56) u62 62)⟩⟩,⟨⟨(R Z297 u78 78),(R (R (zp true [26,61] [16] 1 0 (by decide)) u62 62) u126 126),(R Z297 u78 78),(R Z297 u78 78)⟩,⟨(R u93 Z1292 93),(zp true [14,31,35] [] 0 0 (by decide)),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2177,(zp false [17,29] [40] 1 0 (by decide)),Z2177,Z2177⟩,⟨bk107.2.2.2.2.2.1,(R (R (zp false [15,18,27] [] 0 0 (by decide)) u16 16) u92 92),bk107.2.2.2.2.2.1,bk107.2.2.2.2.2.1⟩⟩,⟨⟨bk43.1.1.1.1.1,(zp true [7,21,26] [] 0 0 (by decide)),bk43.1.1.1.1.1,bk43.1.1.1.1.1⟩,⟨Z1420,(R (zp true [22,31,38] [] 0 0 (by decide)) u87 87),Z1420,Z1420⟩,⟨bk109.1.2.2.2.2.2,(zp false [3,5,20] [] 0 0 (by decide)),bk109.1.2.2.2.2.2,bk109.1.2.2.2.2.2⟩,⟨Z3432,(zp false [18,20,57] [] 0 0 (by decide)),Z3432,Z3432⟩⟩,⟨⟨Z812,(zp true [11,21,38] [] 0 0 (by decide)),Z812,Z812⟩,⟨(R u64 Z1629 64),(R (R (zp true [26,59,61] [] 0 0 (by decide)) u62 62) u126 126),(R u64 Z1629 64),(R u64 Z1629 64)⟩,⟨bk49.1.2.1.2.2.1,(R (zp false [5,15,54] [] 0 0 (by decide)) u16 16),bk49.1.2.1.2.2.1,bk49.1.2.1.2.2.1⟩,(zb 38 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk1.1.1.2.2.2.1,(zb 47 2 (by decide)),bk1.1.1.2.2.2.1,bk1.1.1.2.2.2.1⟩,⟨Z883,(zp true [11,25,62] [] 0 0 (by decide)),Z883,Z883⟩,⟨Z1742,(R (R (zp true [31,59,61] [] 0 0 (by decide)) u62 62) u126 126),Z1742,Z1742⟩,⟨bk49.2.1.1.2.2.2,(zp false [5,20,54] [] 0 0 (by decide)),bk49.2.1.1.2.2.2,bk49.2.1.1.2.2.2⟩⟩,⟨⟨(R u84 Z175 84),(R (zp true [13,14] [32] 0 1 (by decide)) u78 78),(R u84 Z175 84),(R u84 Z175 84)⟩,⟨Z1139,(R (zp true [13,31,37] [] 0 0 (by decide)) u78 78),Z1139,Z1139⟩,⟨Z1996,(zp false [5,54] [46] 0 1 (by decide)),Z1996,Z1996⟩,⟨(R u120 Z2819 120),(R (zp false [9,15,53] [] 0 0 (by decide)) u16 16),(R u120 Z2819 120),(R u120 Z2819 120)⟩⟩,⟨⟨Z354,(zp true [37,62] [32] 0 0 (by decide)),Z354,Z354⟩,⟨Z1324,(R (zp true [21,22,38] [] 0 0 (by decide)) u87 87),Z1324,Z1324⟩,⟨bk107.1.2.2.2.1.2,(zp false [20,29] [46] 0 1 (by decide)),bk107.1.2.2.2.1.2,bk107.1.2.2.2.1.2⟩,⟨bk109.2.2.2.2.2.1,(R (R (zp false [15,27,57] [] 0 0 (by decide)) u16 16) u92 92),bk109.2.2.2.2.2.1,bk109.2.2.2.2.2.1⟩⟩,⟨⟨Z596,(zp true [7,26,31] [] 0 0 (by decide)),Z596,Z596⟩,⟨(R u93 Z1506 93),(zp true [25,26,37] [] 0 0 (by decide)),(R u93 Z1506 93),(R u93 Z1506 93)⟩,⟨bk45.2.1.2.1.1,(zp false [3,18,29] [] 0 0 (by decide)),bk45.2.1.2.1.1,bk45.2.1.2.1.1⟩,⟨Z3496,(zp false [20,29,30] [] 0 0 (by decide)),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(zb 53 5 (by decide)),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z958 u20 20),(zp true [11,38,41] [] 0 0 (by decide)),(R Z958 u20 20),(R Z958 u20 20)⟩,⟨Z1784,(R (R (zp true [38,41,61] [] 0 0 (by decide)) u62 62) u126 126),Z1784,Z1784⟩,⟨(R (R Z2653 u20 20) u56 56),(zp false [5,29,53] [] 0 0 (by decide)),(R (R Z2653 u20 20) u56 56),(R (R Z2653 u20 20) u56 56)⟩⟩,⟨⟨bk65.2.2.1.1.2.2,(R (zp true [14,22] [32] 0 1 (by decide)) u87 87),bk65.2.2.1.1.2.2,bk65.2.2.1.1.2.2⟩,⟨(R u24 Z1157 24),(R (zp true [13,41,62] [] 0 0 (by decide)) u78 78),(R u24 Z1157 24),(R u24 Z1157 24)⟩,⟨(R u120 (R u104 Z2081 104) 120),(R (zp false [9,15] [40] 1 0 (by decide)) u16 16),(R u120 (R u104 Z2081 104) 120),(R u120 (R u104 Z2081 104) 120)⟩,⟨(R Z2968 u62 62),(zp false [9,20,57] [] 0 0 (by decide)),(R Z2968 u62 62),(R Z2968 u62 62)⟩⟩,⟨⟨bk1.2.2.2.2.1.2,(R (zp true [7,11,13] [] 0 0 (by decide)) u78 78),bk1.2.2.2.2.1.2,bk1.2.2.2.2.1.2⟩,⟨(R Z1354 u92 92),(zp true [21,35,38] [] 0 0 (by decide)),(R Z1354 u92 92),(R Z1354 u92 92)⟩,⟨bk43.2.1.2.1.1,(zp false [24,57] [40] 1 0 (by decide)),bk43.2.1.2.1.1,bk43.2.1.2.1.1⟩,⟨(R u64 Z3270 64),(zp false [17,20,51] [] 0 0 (by decide)),(R u64 Z3270 64),(R u64 Z3270 64)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(zp true [7,37,59] [] 0 0 (by decide)),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1547 93),(R (R (zp true [25,37,61] [] 0 0 (by decide)) u62 62) u126 126),(R u93 Z1547 93),(R u93 Z1547 93)⟩,⟨(R u104 Z2476 104),(zp false [5,6,18] [] 0 0 (by decide)),(R u104 Z2476 104),(R u104 Z2476 104)⟩,⟨Z3557,(zp false [24,30,57] [] 0 0 (by decide)),Z3557,Z3557⟩⟩⟩,⟨⟨⟨bk65.1.2.2.1.2.1,(m.conC 1 (by decide)),bk65.1.2.2.1.2.1,bk65.1.2.2.1.2.1⟩,⟨(R Z1063 u29 29),(R (zp true [13,14,38] [] 0 0 (by decide)) u78 78),(R Z1063 u29 29),(R Z1063 u29 29)⟩,⟨(R u104 Z1876 104),(zp false [3,5] [46] 0 1 (by decide)),(R u104 Z1876 104),(R u104 Z1876 104)⟩,⟨bk49.2.2.1.2.1,(R (R (zp false [6,15,27] [] 0 0 (by decide)) u16 16) u92 92),bk49.2.2.1.2.1,bk49.2.2.1.2.1⟩⟩,⟨⟨Z272,(R (R (R (zp true [22,61] [16] 1 0 (by decide)) u62 62) u87 87) u126 126),Z272,Z272⟩,⟨(R (R u24 Z1225 24) u56 56),(R (zp true [14,22,59] [] 0 0 (by decide)) u87 87),(R (R u24 Z1225 24) u56 56),(R (R u24 Z1225 24) u56 56)⟩,⟨Z2102,(R (zp false [15,29] [40] 1 0 (by decide)) u16 16),Z2102,Z2102⟩,⟨(R Z2998 u126 126),(zp false [9,33,53] [] 0 0 (by decide)),(R Z2998 u126 126),(R Z2998 u126 126)⟩⟩,⟨⟨Z495,(R (zp true [7,13,59] [] 0 0 (by decide)) u78 78),Z495,Z495⟩,⟨Z1403,(R (R (zp true [21,59,61] [] 0 0 (by decide)) u62 62) u126 126),Z1403,Z1403⟩,⟨bk107.2.2.1.1.1,(zp false [29,54] [46] 0 1 (by decide)),bk107.2.2.1.1.1,bk107.2.2.1.1.1⟩,⟨Z3357,(zp false [17,29,30] [] 0 0 (by decide)),Z3357,Z3357⟩⟩,⟨⟨Z756,(R (zp true [11,13,41] [] 0 0 (by decide)) u78 78),Z756,Z756⟩,⟨(R u93 Z1601 93),(zp true [26,31,59] [] 0 0 (by decide)),(R u93 Z1601 93),(R u93 Z1601 93)⟩,⟨bk113.1.1.2.2.1,(zp false [5,9,53] [] 0 0 (by decide)),bk113.1.1.2.2.1,bk113.1.1.2.2.1⟩,⟨Z3637,(R (zp false [27,53,57] [] 0 0 (by decide)) u92 92),Z3637,Z3637⟩⟩⟩,⟨⟨⟨bk65.2.1.2.1.2.1,(R (R (zp true [7,61] [32] 0 1 (by decide)) u62 62) u126 126),bk65.2.1.2.1.2.1,bk65.2.1.2.1.2.1⟩,⟨Z1105,(R (R (zp true [13,22,35] [] 0 0 (by decide)) u78 78) u87 87),Z1105,Z1105⟩,⟨(R Z1965 u40 40),(zp false [5,17] [40] 1 0 (by decide)),(R Z1965 u40 40),(R Z1965 u40 40)⟩,⟨(R u120 Z2763 120),(R (zp false [6,27,29] [] 0 0 (by decide)) u92 92),(R u120 Z2763 120),(R u120 Z2763 120)⟩⟩,⟨⟨Z304,(zp true [31,37] [32] 0 1 (by decide)),Z304,Z304⟩,⟨Z1308,(zp true [14,31,47] [] 0 0 (by decide)),Z1308,Z1308⟩,⟨Z2197,(zp false [17,53] [46] 0 1 (by decide)),Z2197,Z2197⟩,⟨(R u64 Z3063 64),(R (zp false [15,20,24] [] 0 0 (by decide)) u16 16),(R u64 Z3063 64),(R u64 Z3063 64)⟩⟩,⟨⟨bk107.1.1.1.1.1,(zp true [7,21,47] [] 0 0 (by decide)),bk107.1.1.1.1.1,bk107.1.1.1.1.1⟩,⟨Z1429,(R (zp true [22,35,38] [] 0 0 (by decide)) u87 87),Z1429,Z1429⟩,⟨bk109.1.2.2.1.2,(zp false [3,5,30] [] 0 0 (by decide)),bk109.1.2.2.1.2,bk109.1.2.2.1.2⟩,⟨Z3439,(zp false [18,29,33] [] 0 0 (by decide)),Z3439,Z3439⟩⟩,⟨⟨Z822,(R (R (zp true [11,21,61] [] 0 0 (by decide)) u62 62) u126 126),Z822,Z822⟩,⟨(R u24 Z1636 24),(zp true [31,35,41] [] 0 0 (by decide)),(R u24 Z1636 24),(R u24 Z1636 24)⟩,⟨bk49.1.2.2.1.2.1,(R (zp false [5,17,27] [] 0 0 (by decide)) u92 92),bk49.1.2.2.1.2.1,bk49.1.2.2.1.2.1⟩,(zb 41 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.2.1,(zb 48 0 (by decide)),bk65.1.1.1.2.2.1,bk65.1.1.1.2.2.1⟩,⟨(R Z907 u20 20),(zp true [11,26,59] [] 0 0 (by decide)),(R Z907 u20 20),(R Z907 u20 20)⟩,⟨Z1755,(zp true [35,38,62] [] 0 0 (by decide)),Z1755,Z1755⟩,⟨bk113.2.1.2.1.2.1,(zp false [5,24,33] [] 0 0 (by decide)),bk113.2.1.2.1.2.1,bk113.2.1.2.1.2.1⟩⟩,⟨⟨(R u84 Z184 84),(R (zp true [13,26] [32] 0 1 (by decide)) u78 78),(R u84 Z184 84),(R u84 Z184 84)⟩,⟨(R Z1143 u88 88),(R (R (R (zp true [13,31,61] [] 0 0 (by decide)) u62 62) u78 78) u126 126),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R Z2021 u40 40),(zp false [6,17] [46] 0 1 (by decide)),(R Z2021 u40 40),(R Z2021 u40 40)⟩,⟨(R u120 (R u104 Z2869 104) 120),(R (zp false [9,17,27] [] 0 0 (by decide)) u92 92),(R u120 (R u104 Z2869 104) 120),(R u120 (R u104 Z2869 104) 120)⟩⟩,⟨⟨(R (R Z375 u16 16) u40 40),(zp true [41,47] [32] 0 1 (by decide)),(R (R Z375 u16 16) u40 40),(R (R Z375 u16 16) u40 40)⟩,⟨Z1330,(zp true [21,25,37] [] 0 0 (by decide)),Z1330,Z1330⟩,⟨bk107.1.2.2.1.2.2,(zp false [20,51] [40] 1 0 (by decide)),bk107.1.2.2.1.2.2,bk107.1.2.2.1.2.2⟩,⟨Z3211,(R (zp false [15,29,53] [] 0 0 (by decide)) u16 16),Z3211,Z3211⟩⟩,⟨⟨Z613,(zp true [7,26,62] [] 0 0 (by decide)),Z613,Z613⟩,⟨(R u93 Z1515 93),(R (R (zp true [25,26,61] [] 0 0 (by decide)) u62 62) u126 126),(R u93 Z1515 93),(R u93 Z1515 93)⟩,⟨(R (R Z2381 u78 78) u126 126),(zp false [3,20,54] [] 0 0 (by decide)),(R (R Z2381 u78 78) u126 126),(R (R Z2381 u78 78) u126 126)⟩,⟨Z3506,(zp false [20,29,54] [] 0 0 (by decide)),Z3506,Z3506⟩⟩⟩,⟨⟨⟨bk1.1.2.1.1.2.2,(m.conC 3 (by decide)),bk1.1.2.1.1.2.2,bk1.1.2.1.1.2.2⟩,⟨(R u84 Z971 84),(R (R (zp true [11,41,61] [] 0 0 (by decide)) u62 62) u126 126),(R u84 Z971 84),(R u84 Z971 84)⟩,⟨Z1833,(zp true [41,47,59] [] 0 0 (by decide)),Z1833,Z1833⟩,⟨(R u84 Z2663 84),(zp false [5,30,53] [] 0 0 (by decide)),(R u84 Z2663 84),(R u84 Z2663 84)⟩⟩,⟨⟨bk65.2.2.2.1.1,(zp true [14,41] [32] 0 1 (by decide)),bk65.2.2.2.1.1,bk65.2.2.2.1.1⟩,⟨Z1161,(R (R (R (zp true [13,61,62] [] 0 0 (by decide)) u62 62) u78 78) u126 126),Z1161,Z1161⟩,⟨(R u120 (R u104 Z2085 104) 120),(zp false [9,29] [40] 1 0 (by decide)),(R u120 (R u104 Z2085 104) 120),(R u120 (R u104 Z2085 104) 120)⟩,⟨Z2975,(zp false [9,24,53] [] 0 0 (by decide)),Z2975,Z2975⟩⟩,⟨⟨bk65.2.2.2.2.1.2,(R (R (zp true [7,11,61] [] 0 0 (by decide)) u62 62) u126 126),bk65.2.2.2.2.1.2,bk65.2.2.2.2.1.2⟩,⟨Z1358,(zp true [21,37,41] [] 0 0 (by decide)),Z1358,Z1358⟩,⟨bk43.2.1.1.2.2.2,(R (zp false [27,30] [46] 0 1 (by decide)) u92 92),bk43.2.1.1.2.2.2,bk43.2.1.1.2.2.2⟩,⟨(R u64 (R (R Z3290 u56 56) u62 62) 64),(zp false [17,24,29] [] 0 0 (by decide)),(R u64 (R (R Z3290 u56 56) u62 62) 64),(R u64 (R (R Z3290 u56 56) u62 62) 64)⟩⟩,⟨⟨(R Z693 u16 16),(R (R (zp true [7,38,61] [] 0 0 (by decide)) u62 62) u126 126),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨Z1572,(zp true [25,38,62] [] 0 0 (by decide)),Z1572,Z1572⟩,⟨bk49.1.1.1.2.1,(zp false [5,6,51] [] 0 0 (by decide)),bk49.1.1.1.2.1,bk49.1.1.1.2.1⟩,⟨Z3572,(zp false [24,51,54] [] 0 0 (by decide)),Z3572,Z3572⟩⟩⟩,⟨⟨⟨bk65.1.2.2.2.1.1,(zb 62 3 (by decide)),bk65.1.2.2.2.1.1,bk65.1.2.2.2.1.1⟩,⟨(R u93 Z1076 93),(R (R (R (zp true [13,14,61] [] 0 0 (by decide)) u62 62) u78 78) u126 126),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨bk45.1.1.2.2.1,(zp false [3,17] [46] 0 1 (by decide)),bk45.1.1.2.2.1,bk45.1.1.2.2.1⟩,⟨bk113.2.2.1.1.1,(R (zp false [6,15,54] [] 0 0 (by decide)) u16 16),bk113.2.2.1.1.1,bk113.2.2.1.1.1⟩⟩,⟨⟨Z283,(R (R (zp true [25,61] [32] 0 1 (by decide)) u62 62) u126 126),Z283,Z283⟩,⟨(R Z1275 u29 29),(zp true [14,25,31] [] 0 0 (by decide)),(R Z1275 u29 29),(R Z1275 u29 29)⟩,⟨(R u109 bk107.1.2.1.1.2.1 109),(R (zp false [15,53] [46] 0 1 (by decide)) u16 16),(R u109 bk107.1.2.1.1.2.1 109),(R u109 bk107.1.2.1.1.2.1 109)⟩,⟨bk43.2.2.2.2.2.1,(R (zp false [15,17,24] [] 0 0 (by decide)) u16 16),bk43.2.2.2.2.2.1,bk43.2.2.2.2.2.1⟩⟩,⟨⟨Z505,(R (zp true [7,14,22] [] 0 0 (by decide)) u87 87),Z505,Z505⟩,⟨(R Z1409 u92 92),(R (zp true [22,25,38] [] 0 0 (by decide)) u87 87),(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨bk45.2.1.1.1.1,(zp false [33,57] [46] 0 1 (by decide)),bk45.2.1.1.1.1,bk45.2.1.1.1.1⟩,⟨Z3378,(zp false [17,29,54] [] 0 0 (by decide)),Z3378,Z3378⟩⟩,⟨⟨Z773,(zp true [11,14,26] [] 0 0 (by decide)),Z773,Z773⟩,⟨Z1608,(R (R (zp true [26,37,61] [] 0 0 (by decide)) u62 62) u126 126),Z1608,Z1608⟩,⟨bk113.1.1.2.2.2.1,(R (zp false [5,15,20] [] 0 0 (by decide)) u16 16),bk113.1.1.2.2.2.1,bk113.1.1.2.2.2.1⟩,⟨Z3653,(zp false [29,33,53] [] 0 0 (by decide)),Z3653,Z3653⟩⟩⟩,⟨⟨⟨bk65.2.1.1.1.2.1,(R (zp true [11,22] [32] 0 1 (by decide)) u87 87),bk65.2.1.1.1.2.1,bk65.2.1.1.1.2.1⟩,⟨(R u24 Z1109 24),(R (R (R (R (zp true [13,22,61] [] 0 0 (by decide)) u62 62) u78 78) u87 87) u126 126),(R u24 Z1109 24),(R u24 Z1109 24)⟩,⟨Z1975,(zp false [5,20] [46] 0 1 (by decide)),Z1975,Z1975⟩,⟨(R u120 Z2773 120),(zp false [6,29,51] [] 0 0 (by decide)),(R u120 Z2773 120),(R u120 Z2773 120)⟩⟩,⟨⟨Z310,(R (R (zp true [31,61] [16] 1 0 (by decide)) u62 62) u126 126),Z310,Z310⟩,⟨Z1312,(zp true [14,35,62] [] 0 0 (by decide)),Z1312,Z1312⟩,⟨Z2203,(zp false [18,20] [40] 1 0 (by decide)),Z2203,Z2203⟩,⟨(R u64 Z3070 64),(R (zp false [15,20,33] [] 0 0 (by decide)) u16 16),(R u64 Z3070 64),(R u64 Z3070 64)⟩⟩,⟨⟨bk107.1.1.1.2.1.2,(R (zp true [7,22,26] [] 0 0 (by decide)) u87 87),bk107.1.1.1.2.1.2,bk107.1.1.1.2.1.2⟩,⟨(R Z1439 u20 20),(R (zp true [22,38,41] [] 0 0 (by decide)) u87 87),(R Z1439 u20 20),(R Z1439 u20 20)⟩,⟨bk109.1.2.2.1.1,(zp false [3,6,20] [] 0 0 (by decide)),bk109.1.2.2.1.1,bk109.1.2.2.1.1⟩,⟨Z3455,(zp false [18,29,57] [] 0 0 (by decide)),Z3455,Z3455⟩⟩,⟨⟨(R Z826 u78 78),(R (zp true [11,22,31] [] 0 0 (by decide)) u87 87),(R Z826 u78 78),(R Z826 u78 78)⟩,⟨Z1654,(zp true [31,37,38] [] 0 0 (by decide)),Z1654,Z1654⟩,⟨bk113.1.2.2.1.1,(zp false [5,17,53] [] 0 0 (by decide)),bk113.1.2.2.1.1,bk113.1.2.2.1.1⟩,(zb 41 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.2.2,(zb 51 2 (by decide)),bk65.1.1.2.1.2.2,bk65.1.1.2.1.2.2⟩,⟨(R u84 Z923 84),(zp true [11,31,38] [] 0 0 (by decide)),(R u84 Z923 84),(R u84 Z923 84)⟩,⟨Z1774,(R (R (zp true [35,59,61] [] 0 0 (by decide)) u62 62) u126 126),Z1774,Z1774⟩,⟨bk113.2.1.1.1.2.2,(R (zp false [5,27,29] [] 0 0 (by decide)) u92 92),bk113.2.1.1.1.2.2,bk113.2.1.1.1.2.2⟩⟩,⟨⟨Z194,(R (zp true [13,41] [16] 1 0 (by decide)) u78 78),Z194,Z194⟩,⟨(R u24 Z1149 24),(R (R (R (zp true [13,35,61] [] 0 0 (by decide)) u62 62) u78 78) u126 126),(R u24 Z1149 24),(R u24 Z1149 24)⟩,⟨(R u104 Z2029 104),(zp false [6,24] [46] 0 1 (by decide)),(R u104 Z2029 104),(R u104 Z2029 104)⟩,⟨bk49.2.2.2.1.1,(zp false [9,17,57] [] 0 0 (by decide)),bk49.2.2.2.1.1,bk49.2.2.2.1.1⟩⟩,⟨⟨Z384,(R (R (zp true [47,61] [16] 1 0 (by decide)) u62 62) u126 126),Z384,Z384⟩,⟨Z1340,(zp true [21,26,35] [] 0 0 (by decide)),Z1340,Z1340⟩,⟨bk107.1.2.1.2.2.2,(zp false [20,54] [40] 1 0 (by decide)),bk107.1.2.1.2.2.2,bk107.1.2.1.2.2.2⟩,⟨Z3237,(R (zp false [15,51,57] [] 0 0 (by decide)) u16 16),Z3237,Z3237⟩⟩,⟨⟨(R Z617 u92 92),(zp true [7,31,47] [] 0 0 (by decide)),(R Z617 u92 92),(R Z617 u92 92)⟩,⟨Z1519,(zp true [25,31,41] [] 0 0 (by decide)),Z1519,Z1519⟩,⟨(R u45 bk43.2.2.1.2.1.1 45),(R (zp false [3,27,29] [] 0 0 (by decide)) u92 92),(R u45 bk43.2.2.1.2.1.1 45),(R u45 bk43.2.2.1.2.1.1 45)⟩,⟨Z3525,(zp false [20,30,57] [] 0 0 (by decide)),Z3525,Z3525⟩⟩⟩,⟨⟨⟨bk1.1.2.2.1.1,(zb 57 1 (by decide)),bk1.1.2.2.1.1,bk1.1.2.2.1.1⟩,⟨(R u84 Z1019 84),(R (R (zp true [11,59,61] [] 0 0 (by decide)) u62 62) u126 126),(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨Z1853,(R (R (zp true [41,61,62] [] 0 0 (by decide)) u62 62) u126 126),Z1853,Z1853⟩,⟨(R u120 Z2671 120),(zp false [5,53,57] [] 0 0 (by decide)),(R u120 Z2671 120),(R u120 Z2671 120)⟩⟩,⟨⟨Z247,(R (R (zp true [21,61] [32] 0 1 (by decide)) u62 62) u126 126),Z247,Z247⟩,⟨Z1167,(zp true [14,21,38] [] 0 0 (by decide)),Z1167,Z1167⟩,⟨(R u120 (R u104 Z2089 104) 120),(zp false [9,57] [46] 0 1 (by decide)),(R u120 (R u104 Z2089 104) 120),(R u120 (R u104 Z2089 104) 120)⟩,⟨Z2987,(R (zp false [9,27,33] [] 0 0 (by decide)) u92 92),Z2987,Z2987⟩⟩,⟨⟨Z471,(R (R (zp true [7,13,22] [] 0 0 (by decide)) u78 78) u87 87),Z471,Z471⟩,⟨Z1362,(zp true [21,38,41] [] 0 0 (by decide)),Z1362,Z1362⟩,⟨bk107.2.1.2.1.2.1,(R (zp false [27,57] [46] 0 1 (by decide)) u92 92),bk107.2.1.2.1.2.1,bk107.2.1.2.1.2.1⟩,⟨Z3324,(zp false [17,24,53] [] 0 0 (by decide)),Z3324,Z3324⟩⟩,⟨⟨(R Z697 u16 16),(zp true [7,47,62] [] 0 0 (by decide)),(R Z697 u16 16),(R Z697 u16 16)⟩,⟨Z1580,(R (R (zp true [25,47,61] [] 0 0 (by decide)) u62 62) u126 126),Z1580,Z1580⟩,⟨bk49.1.1.2.2.2.2,(zp false [5,9,17] [] 0 0 (by decide)),bk49.1.1.2.2.2.2,bk49.1.1.2.2.2.2⟩,⟨Z3585,(R (zp false [27,29,30] [] 0 0 (by decide)) u92 92),Z3585,Z3585⟩⟩⟩,⟨⟨⟨bk1.2.1.2.1.2.2,(zp true [7,14] [32] 0 1 (by decide)),bk1.2.1.2.1.2.2,bk1.2.1.2.1.2.2⟩,⟨Z1095,(R (zp true [13,21,37] [] 0 0 (by decide)) u78 78),Z1095,Z1095⟩,⟨bk109.1.1.2.2.2.2,(zp false [3,29] [40] 1 0 (by decide)),bk109.1.1.2.2.2.2,bk109.1.1.2.2.2.2⟩,⟨bk113.2.1.2.2.2.2,(zp false [6,18,29] [] 0 0 (by decide)),bk113.2.1.2.2.2.2,bk113.2.1.2.2.2.2⟩⟩,⟨⟨Z292,(zp true [26,41] [16] 1 0 (by decide)),Z292,Z292⟩,⟨(R u93 Z1281 93),(zp true [14,26,38] [] 0 0 (by decide)),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2155,(zp false [17,20] [46] 0 1 (by decide)),Z2155,Z2155⟩,⟨bk107.2.2.2.1.2.1,(R (zp false [15,17,51] [] 0 0 (by decide)) u16 16),bk107.2.2.2.1.2.1,bk107.2.2.2.1.2.1⟩⟩,⟨⟨Z509,(zp true [7,14,59] [] 0 0 (by decide)),Z509,Z509⟩,⟨Z1414,(R (zp true [22,26,31] [] 0 0 (by decide)) u87 87),Z1414,Z1414⟩,⟨bk45.1.2.1.2.2.1,(zp false [51,57] [46] 0 1 (by decide)),bk45.1.2.1.2.2.1,bk45.1.2.1.2.2.1⟩,⟨Z3412,(zp false [17,51,57] [] 0 0 (by decide)),Z3412,Z3412⟩⟩,⟨⟨Z808,(zp true [11,14,62] [] 0 0 (by decide)),Z808,Z808⟩,⟨Z1617,(R (R (zp true [26,41,61] [] 0 0 (by decide)) u62 62) u126 126),Z1617,Z1617⟩,⟨(R u113 Z2521 113),(R (zp false [5,15,30] [] 0 0 (by decide)) u16 16),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3671,(zp false [29,53,54] [] 0 0 (by decide)),Z3671,Z3671⟩⟩⟩,⟨⟨⟨Z159,(zp true [11,35] [32] 0 1 (by decide)),Z159,Z159⟩,⟨Z1114,(R (zp true [13,25,38] [] 0 0 (by decide)) u78 78),Z1114,Z1114⟩,⟨(R u104 Z1983 104),(zp false [5,29] [40] 1 0 (by decide)),(R u104 Z1983 104),(R u104 Z1983 104)⟩,⟨Z2787,(zp false [6,30,57] [] 0 0 (by decide)),Z2787,Z2787⟩⟩,⟨⟨Z335,(zp true [35,37] [32] 0 1 (by decide)),Z335,Z335⟩,⟨Z1316,(R (R (zp true [14,38,61] [] 0 0 (by decide)) u62 62) u126 126),Z1316,Z1316⟩,⟨bk43.1.2.2.2.1.2,(zp false [18,29] [46] 0 1 (by decide)),bk43.1.2.2.2.1.2,bk43.1.2.2.2.1.2⟩,⟨(R Z3099 u128 128),(R (zp false [15,20,57] [] 0 0 (by decide)) u16 16),(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩,⟨⟨Z573,(R (zp true [7,22,59] [] 0 0 (by decide)) u87 87),Z573,Z573⟩,⟨(R u93 Z1497 93),(R (R (R (zp true [22,41,61] [] 0 0 (by decide)) u62 62) u87 87) u126 126),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨bk109.2.1.2.1.1,(R (zp false [3,9,15] [] 0 0 (by decide)) u16 16),bk109.2.1.2.1.1,bk109.2.1.2.1.1⟩,⟨Z3463,(zp false [20,24,33] [] 0 0 (by decide)),Z3463,Z3463⟩⟩,⟨⟨(R u49 bk1.1.2.2.2.1.2 49),(zp true [11,25,31] [] 0 0 (by decide)),(R u49 bk1.1.2.2.2.1.2 49),(R u49 bk1.1.2.2.2.1.2 49)⟩,⟨(R (R Z1675 u88 88) u128 128),(zp true [31,38,47] [] 0 0 (by decide)),(R (R Z1675 u88 88) u128 128),(R (R Z1675 u88 88) u128 128)⟩,⟨bk113.1.2.2.2.2.1,(zp false [5,18,54] [] 0 0 (by decide)),bk113.1.2.2.2.2.1,bk113.1.2.2.2.2.1⟩,(zb 42 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.1.2.2.1,(m.conC 4 (by decide)),bk1.1.1.1.2.2.1,bk1.1.1.1.2.2.1⟩,⟨(R u113 bk65.1.2.2.2.2.1 113),(zp true [11,25,47] [] 0 0 (by decide)),(R u113 bk65.1.2.2.2.2.1 113),(R u113 bk65.1.2.2.2.2.1 113)⟩,⟨(R u113 bk65.2.1.2.2.1.2 113),(R (R (zp true [31,41,61] [] 0 0 (by decide)) u62 62) u126 126),(R u113 bk65.2.1.2.2.1.2 113),(R u113 bk65.2.1.2.2.1.2 113)⟩,⟨bk113.1.2.1.2.1,(zp false [5,20,33] [] 0 0 (by decide)),bk113.1.2.1.2.1,bk113.1.2.1.2.1⟩⟩,⟨⟨(R Z167 u20 20),(R (R (zp true [11,61] [16] 1 0 (by decide)) u62 62) u126 126),(R Z167 u20 20),(R Z167 u20 20)⟩,⟨Z1130,(R (zp true [13,26,47] [] 0 0 (by decide)) u78 78),Z1130,Z1130⟩,⟨Z1988,(zp false [5,51] [46] 0 1 (by decide)),Z1988,Z1988⟩,⟨(R u120 Z2815 120),(R (zp false [9,15,30] [] 0 0 (by decide)) u16 16),(R u120 Z2815 120),(R u120 Z2815 120)⟩⟩,⟨⟨(R Z351 u87 87),(zp true [37,41] [32] 0 1 (by decide)),(R Z351 u87 87),(R Z351 u87 87)⟩,⟨Z1321,(R (R (zp true [14,59,61] [] 0 0 (by decide)) u62 62) u126 126),Z1321,Z1321⟩,⟨(R u43 Z2225 43),(R (zp false [20,27] [40] 1 0 (by decide)) u92 92),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨(R (R Z3104 u92 92) u128 128),(R (R (zp false [15,27,33] [] 0 0 (by decide)) u16 16) u92 92),(R (R Z3104 u92 92) u128 128),(R (R Z3104 u92 92) u128 128)⟩⟩,⟨⟨(R Z590 u16 16),(zp true [7,25,59] [] 0 0 (by decide)),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R u93 Z1503 93),(R (R (R (zp true [22,59,61] [] 0 0 (by decide)) u62 62) u87 87) u126 126),(R u93 Z1503 93),(R u93 Z1503 93)⟩,⟨bk45.2.1.2.2.2.2,(R (zp false [3,15,29] [] 0 0 (by decide)) u16 16),bk45.2.1.2.2.2.2,bk45.2.1.2.2.2.2⟩,⟨Z3491,(R (zp false [20,27,51] [] 0 0 (by decide)) u92 92),Z3491,Z3491⟩⟩⟩,⟨⟨⟨bk65.1.1.2.2.1.2,(zb 53 1 (by decide)),bk65.1.1.2.2.1.2,bk65.1.1.2.2.1.2⟩,⟨Z936,(zp true [11,35,47] [] 0 0 (by decide)),Z936,Z936⟩,⟨Z1780,(R (R (zp true [37,47,61] [] 0 0 (by decide)) u62 62) u126 126),Z1780,Z1780⟩,⟨(R (R Z2650 u20 20) u56 56),(R (zp false [5,27,57] [] 0 0 (by decide)) u92 92),(R (R Z2650 u20 20) u56 56),(R (R Z2650 u20 20) u56 56)⟩⟩,⟨⟨bk1.2.2.1.2.2.2,(R (R (R (zp true [13,61] [32] 0 0 (by decide)) u62 62) u78 78) u126 126),bk1.2.2.1.2.2.2,bk1.2.2.1.2.2.2⟩,⟨(R u24 Z1154 24),(R (R (R (zp true [13,38,61] [] 0 0 (by decide)) u62 62) u78 78) u126 126),(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨(R u104 Z2077 104),(zp false [6,51] [46] 0 1 (by decide)),(R u104 Z2077 104),(R u104 Z2077 104)⟩,⟨Z2942,(zp false [9,20,33] [] 0 0 (by decide)),Z2942,Z2942⟩⟩,⟨⟨(R u104 Z394 104),(zp true [59,62] [16] 1 0 (by decide)),(R u104 Z394 104),(R u104 Z394 104)⟩,⟨Z1351,(zp true [21,26,62] [] 0 0 (by decide)),Z1351,Z1351⟩,⟨bk43.2.1.2.1.2.2,(zp false [24,29] [46] 0 1 (by decide)),bk43.2.1.2.1.2.2,bk43.2.1.2.1.2.2⟩,⟨(R Z3261 u128 128),(R (zp false [17,20,27] [] 0 0 (by decide)) u92 92),(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩,⟨⟨bk109.1.1.1.2.1,(R (R (zp true [7,35,61] [] 0 0 (by decide)) u62 62) u126 126),bk109.1.1.1.2.1,bk109.1.1.1.2.1⟩,⟨(R Z1540 u29 29),(zp true [25,35,41] [] 0 0 (by decide)),(R Z1540 u29 29),(R Z1540 u29 29)⟩,⟨(R u109 bk107.2.2.1.1.2.1 109),(zp false [3,29,57] [] 0 0 (by decide)),(R u109 bk107.2.2.1.1.2.1 109),(R u109 bk107.2.2.1.1.2.1 109)⟩,⟨Z3550,(R (zp false [24,27,53] [] 0 0 (by decide)) u92 92),Z3550,Z3550⟩⟩⟩,⟨⟨⟨bk65.1.2.1.2.2.1,(zb 59 2 (by decide)),bk65.1.2.1.2.2.1,bk65.1.2.1.2.2.1⟩,⟨(R (R u84 Z1038 84) u88 88),(R (zp true [13,14,31] [] 0 0 (by decide)) u78 78),(R (R u84 Z1038 84) u88 88),(R (R u84 Z1038 84) u88 88)⟩,⟨Z1867,(zp false [20] [40,46] 1 0 (by decide)),Z1867,Z1867⟩,⟨bk49.2.2.1.1.2.2,(R (zp false [6,15,17] [] 0 0 (by decide)) u16 16),bk49.2.2.1.1.2.2,bk49.2.2.1.1.2.2⟩⟩,⟨⟨Z267,(R (zp true [22,37] [32] 0 1 (by decide)) u87 87),Z267,Z267⟩,⟨(R u24 (R Z1222 u20 20) 24),(R (zp true [14,22,31] [] 0 0 (by decide)) u87 87),(R u24 (R Z1222 u20 20) 24),(R u24 (R Z1222 u20 20) 24)⟩,⟨(R u120 (R u104 Z2094 104) 120),(R (zp false [15,24] [46] 0 1 (by decide)) u16 16),(R u120 (R u104 Z2094 104) 120),(R u120 (R u104 Z2094 104) 120)⟩,⟨(R Z2995 u126 126),(zp false [9,29,53] [] 0 0 (by decide)),(R Z2995 u126 126),(R Z2995 u126 126)⟩⟩,⟨⟨Z484,(R (zp true [7,13,37] [] 0 0 (by decide)) u78 78),Z484,Z484⟩,⟨Z1385,(R (R (zp true [21,41,61] [] 0 0 (by decide)) u62 62) u126 126),Z1385,Z1385⟩,⟨bk107.2.1.2.2.1.2,(zp false [29,53] [40] 1 0 (by decide)),bk107.2.1.2.2.1.2,bk107.2.1.2.2.1.2⟩,⟨Z3351,(R (zp false [17,27,53] [] 0 0 (by decide)) u92 92),Z3351,Z3351⟩⟩,⟨⟨(R Z749 u16 16),(R (R (zp true [11,13,22] [] 0 0 (by decide)) u78 78) u87 87),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1591,(zp true [26,31,38] [] 0 0 (by decide)),Z1591,Z1591⟩,⟨bk113.1.1.1.1.2.2,(zp false [5,9,30] [] 0 0 (by decide)),bk113.1.1.1.1.2.2,bk113.1.1.1.1.2.2⟩,⟨Z3632,(R (zp false [27,33,51] [] 0 0 (by decide)) u92 92),Z3632,Z3632⟩⟩⟩,⟨⟨⟨bk65.2.1.2.1.2.2,(zp true [7,37] [32] 0 1 (by decide)),bk65.2.1.2.1.2.2,bk65.2.1.2.1.2.2⟩,⟨Z1101,(R (zp true [13,21,62] [] 0 0 (by decide)) u78 78),Z1101,Z1101⟩,⟨Z1950,(zp false [5,6] [46] 0 1 (by decide)),Z1950,Z1950⟩,⟨(R Z2757 u56 56),(zp false [6,24,29] [] 0 0 (by decide)),(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨(R Z298 u78 78),(R (R (zp true [26,61] [32] 0 1 (by decide)) u62 62) u126 126),(R Z298 u78 78),(R Z298 u78 78)⟩,⟨(R u93 Z1293 93),(zp true [14,31,37] [] 0 0 (by decide)),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2178,(zp false [17,29] [46] 0 1 (by decide)),Z2178,Z2178⟩,⟨bk107.2.2.1.2.2.1,(R (zp false [15,18,29] [] 0 0 (by decide)) u16 16),bk107.2.2.1.2.2.1,bk107.2.2.1.2.2.1⟩⟩,⟨⟨bk43.1.1.1.1.2.2,(zp true [7,21,35] [] 0 0 (by decide)),bk43.1.1.1.1.2.2,bk43.1.1.1.1.2.2⟩,⟨Z1423,(R (zp true [22,31,59] [] 0 0 (by decide)) u87 87),Z1423,Z1423⟩,⟨bk109.1.2.2.2.2.1,(zp false [3,5,24] [] 0 0 (by decide)),bk109.1.2.2.2.2.1,bk109.1.2.2.2.2.1⟩,⟨Z3433,(zp false [18,24,29] [] 0 0 (by decide)),Z3433,Z3433⟩⟩,⟨⟨Z813,(zp true [11,21,41] [] 0 0 (by decide)),Z813,Z813⟩,⟨(R u24 Z1630 24),(R (R (zp true [26,61,62] [] 0 0 (by decide)) u62 62) u126 126),(R u24 Z1630 24),(R u24 Z1630 24)⟩,⟨bk49.1.2.1.2.1,(R (zp false [5,15,57] [] 0 0 (by decide)) u16 16),bk49.1.2.1.2.1,bk49.1.2.1.2.1⟩,(zb 38 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(zb 47 3 (by decide)),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z904 u20 20),(zp true [11,26,31] [] 0 0 (by decide)),(R Z904 u20 20),(R Z904 u20 20)⟩,⟨Z1743,(R (R (zp true [31,61,62] [] 0 0 (by decide)) u62 62) u126 126),Z1743,Z1743⟩,⟨bk49.2.1.1.1.2.1,(zp false [5,20,57] [] 0 0 (by decide)),bk49.2.1.1.1.2.1,bk49.2.1.1.1.2.1⟩⟩,⟨⟨Z178,(R (R (zp true [13,22] [32] 0 1 (by decide)) u78 78) u87 87),Z178,Z178⟩,⟨Z1140,(R (zp true [13,31,38] [] 0 0 (by decide)) u78 78),Z1140,Z1140⟩,⟨(R Z2017 u40 40),(zp false [5,57] [40] 1 0 (by decide)),(R Z2017 u40 40),(R Z2017 u40 40)⟩,⟨(R u120 Z2821 120),(R (zp false [9,15,57] [] 0 0 (by decide)) u16 16),(R u120 Z2821 120),(R u120 Z2821 120)⟩⟩,⟨⟨(R u24 Z356 24),(zp true [37,62] [32] 0 1 (by decide)),(R u24 Z356 24),(R u24 Z356 24)⟩,⟨Z1325,(R (zp true [21,22,59] [] 0 0 (by decide)) u87 87),Z1325,Z1325⟩,⟨bk107.2.1.1.1.1,(zp false [20,30] [40] 1 0 (by decide)),bk107.2.1.1.1.1,bk107.2.1.1.1.1⟩,⟨(R u109 (R u93 Z3147 93) 109),(R (zp false [15,29,30] [] 0 0 (by decide)) u16 16),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨Z602,(zp true [7,26,37] [] 0 0 (by decide)),Z602,Z602⟩,⟨(R u93 Z1507 93),(zp true [25,26,38] [] 0 0 (by decide)),(R u93 Z1507 93),(R u93 Z1507 93)⟩,⟨bk109.2.2.1.1.1,(zp false [3,20,24] [] 0 0 (by decide)),bk109.2.2.1.1.1,bk109.2.2.1.1.1⟩,⟨Z3498,(zp false [20,29,33] [] 0 0 (by decide)),Z3498,Z3498⟩⟩⟩,⟨⟨⟨Z35,(zb 54 0 (by decide)),Z35,Z35⟩,⟨(R Z959 u20 20),(R (R (zp true [11,38,61] [] 0 0 (by decide)) u62 62) u126 126),(R Z959 u20 20),(R Z959 u20 20)⟩,⟨bk43.1.1.2.1.2.2,(R (R (zp true [38,47,61] [] 0 0 (by decide)) u62 62) u126 126),bk43.1.1.2.1.2.2,bk43.1.1.2.1.2.2⟩,⟨(R (R Z2654 u20 20) u56 56),(zp false [5,29,54] [] 0 0 (by decide)),(R (R Z2654 u20 20) u56 56),(R (R Z2654 u20 20) u56 56)⟩⟩,⟨⟨bk65.2.2.1.2.1.1,(zp true [14,31] [16] 1 0 (by decide)),bk65.2.2.1.2.1.1,bk65.2.2.1.2.1.1⟩,⟨(R u24 Z1158 24),(R (R (R (zp true [13,47,61] [] 0 0 (by decide)) u62 62) u78 78) u126 126),(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨(R u104 Z2082 104),(R (zp false [9,15] [46] 0 1 (by decide)) u16 16),(R u104 Z2082 104),(R u104 Z2082 104)⟩,⟨Z2970,(R (zp false [9,24,27] [] 0 0 (by decide)) u92 92),Z2970,Z2970⟩⟩,⟨⟨bk1.2.2.2.2.1.1,(zp true [7,11,21] [] 0 0 (by decide)),bk1.2.2.2.2.1.1,bk1.2.2.2.2.1.1⟩,⟨(R Z1355 u92 92),(zp true [21,35,59] [] 0 0 (by decide)),(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨bk43.2.1.2.2.2.1,(zp false [24,57] [46] 0 1 (by decide)),bk43.2.1.2.2.2.1,bk43.2.1.2.2.2.1⟩,⟨(R u64 Z3271 64),(zp false [17,20,53] [] 0 0 (by decide)),(R u64 Z3271 64),(R u64 Z3271 64)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R (zp true [7,37,61] [] 0 0 (by decide)) u62 62) u126 126),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1550 93),(zp true [25,37,62] [] 0 0 (by decide)),(R u93 Z1550 93),(R u93 Z1550 93)⟩,⟨(R u104 Z2479 104),(R (zp false [5,6,27] [] 0 0 (by decide)) u92 92),(R u104 Z2479 104),(R u104 Z2479 104)⟩,⟨Z3566,(zp false [24,33,51] [] 0 0 (by decide)),Z3566,Z3566⟩⟩⟩,⟨⟨⟨bk65.1.2.1.2.2.2,(m.conC 7 (by decide)),bk65.1.2.1.2.2.2,bk65.1.2.1.2.2.2⟩,⟨(R Z1064 u29 29),(R (zp true [13,14,41] [] 0 0 (by decide)) u78 78),(R Z1064 u29 29),(R Z1064 u29 29)⟩,⟨Z1878,(zp false [3,6] [46] 0 1 (by decide)),Z1878,Z1878⟩,⟨bk113.2.2.1.2.1,(R (zp false [6,15,29] [] 0 0 (by decide)) u16 16),bk113.2.2.1.2.1,bk113.2.2.1.2.1⟩⟩,⟨⟨Z273,(R (R (R (zp true [22,61] [32] 0 1 (by decide)) u62 62) u87 87) u126 126),Z273,Z273⟩,⟨(R (R u24 (R Z1226 u20 20) 24) u56 56),(R (R (R (zp true [14,22,61] [] 0 0 (by decide)) u62 62) u87 87) u126 126),(R (R u24 (R Z1226 u20 20) 24) u56 56),(R (R u24 (R Z1226 u20 20) 24) u56 56)⟩,⟨(R u45 bk43.1.2.1.1.2.1 45),(R (zp false [15,29] [46] 0 1 (by decide)) u16 16),(R u45 bk43.1.2.1.1.2.1 45),(R u45 bk43.1.2.1.1.2.1 45)⟩,⟨Z2999,(zp false [9,51,53] [] 0 0 (by decide)),Z2999,Z2999⟩⟩,⟨⟨Z499,(R (R (R (zp true [7,13,61] [] 0 0 (by decide)) u62 62) u78 78) u126 126),Z499,Z499⟩,⟨Z1404,(R (R (zp true [21,61,62] [] 0 0 (by decide)) u62 62) u126 126),Z1404,Z1404⟩,⟨Z2294,(zp false [29,57] [40] 1 0 (by decide)),Z2294,Z2294⟩,⟨Z3359,(zp false [17,29,33] [] 0 0 (by decide)),Z3359,Z3359⟩⟩,⟨⟨Z758,(R (R (R (zp true [11,13,61] [] 0 0 (by decide)) u62 62) u78 78) u126 126),Z758,Z758⟩,⟨(R u93 Z1602 93),(R (R (zp true [26,31,61] [] 0 0 (by decide)) u62 62) u126 126),(R u93 Z1602 93),(R u93 Z1602 93)⟩,⟨bk113.1.1.2.1.2.1,(zp false [5,9,54] [] 0 0 (by decide)),bk113.1.1.2.1.2.1,bk113.1.1.2.1.2.1⟩,⟨Z3639,(zp false [29,30,53] [] 0 0 (by decide)),Z3639,Z3639⟩⟩⟩,⟨⟨⟨bk65.2.1.1.2.1.1,(zp true [7,62] [32] 0 1 (by decide)),bk65.2.1.1.2.1.1,bk65.2.1.1.2.1.1⟩,⟨(R u24 Z1106 24),(R (R (zp true [13,22,37] [] 0 0 (by decide)) u78 78) u87 87),(R u24 Z1106 24),(R u24 Z1106 24)⟩,⟨(R Z1969 u40 40),(zp false [5,17] [46] 0 1 (by decide)),(R Z1969 u40 40),(R Z1969 u40 40)⟩,⟨(R u120 Z2764 120),(R (zp false [6,27,30] [] 0 0 (by decide)) u92 92),(R u120 Z2764 120),(R u120 Z2764 120)⟩⟩,⟨⟨Z307,(zp true [31,41] [16] 1 0 (by decide)),Z307,Z307⟩,⟨Z1309,(zp true [14,31,59] [] 0 0 (by decide)),Z1309,Z1309⟩,⟨Z2200,(zp false [17,54] [46] 0 1 (by decide)),Z2200,Z2200⟩,⟨(R u64 Z3064 64),(R (R (zp false [15,20,27] [] 0 0 (by decide)) u16 16) u92 92),(R u64 Z3064 64),(R u64 Z3064 64)⟩⟩,⟨⟨bk107.1.1.1.1.2.1,(zp true [7,21,59] [] 0 0 (by decide)),bk107.1.1.1.1.2.1,bk107.1.1.1.1.2.1⟩,⟨Z1432,(R (R (R (zp true [22,35,61] [] 0 0 (by decide)) u62 62) u87 87) u126 126),Z1432,Z1432⟩,⟨bk109.2.1.1.2.2.2,(zp false [3,5,33] [] 0 0 (by decide)),bk109.2.1.1.2.2.2,bk109.2.1.1.2.2.2⟩,⟨Z3451,(zp false [18,29,51] [] 0 0 (by decide)),Z3451,Z3451⟩⟩,⟨⟨Z823,(zp true [11,21,62] [] 0 0 (by decide)),Z823,Z823⟩,⟨(R u64 Z1638 64),(zp true [31,35,47] [] 0 0 (by decide)),(R u64 Z1638 64),(R u64 Z1638 64)⟩,⟨bk49.1.2.2.2.2.2,(zp false [5,17,29] [] 0 0 (by decide)),bk49.1.2.2.2.2.2,bk49.1.2.2.2.2.2⟩,(zb 41 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.1,(zb 48 4 (by decide)),bk65.1.1.1.1.1,bk65.1.1.1.1.1⟩,⟨(R u84 Z920 84),(R (R (zp true [11,26,61] [] 0 0 (by decide)) u62 62) u126 126),(R u84 Z920 84),(R u84 Z920 84)⟩,⟨Z1756,(zp true [35,41,47] [] 0 0 (by decide)),Z1756,Z1756⟩,⟨bk113.2.1.2.1.1,(zp false [5,24,51] [] 0 0 (by decide)),bk113.2.1.2.1.1,bk113.2.1.2.1.1⟩⟩,⟨⟨(R u84 Z186 84),(R (zp true [13,31] [32] 0 1 (by decide)) u78 78),(R u84 Z186 84),(R u84 Z186 84)⟩,⟨(R Z1144 u88 88),(R (zp true [13,35,37] [] 0 0 (by decide)) u78 78),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z2022,(zp false [6,18] [46] 0 1 (by decide)),Z2022,Z2022⟩,⟨(R u120 (R u104 Z2872 104) 120),(zp false [9,17,29] [] 0 0 (by decide)),(R u120 (R u104 Z2872 104) 120),(R u120 (R u104 Z2872 104) 120)⟩⟩,⟨⟨Z380,(R (R (zp true [41,61] [32] 0 1 (by decide)) u62 62) u126 126),Z380,Z380⟩,⟨Z1333,(zp true [21,25,38] [] 0 0 (by decide)),Z1333,Z1333⟩,⟨bk107.1.2.2.1.1,(zp false [20,51] [46] 0 1 (by decide)),bk107.1.2.2.1.1,bk107.1.2.2.1.1⟩,⟨(R u64 Z3213 64),(R (zp false [15,29,54] [] 0 0 (by decide)) u16 16),(R u64 Z3213 64),(R u64 Z3213 64)⟩⟩,⟨⟨(R Z614 u92 92),(zp true [7,31,35] [] 0 0 (by decide)),(R Z614 u92 92),(R Z614 u92 92)⟩,⟨(R u93 Z1516 93),(zp true [25,31,35] [] 0 0 (by decide)),(R u93 Z1516 93),(R u93 Z1516 93)⟩,⟨Z2382,(zp false [3,24,29] [] 0 0 (by decide)),Z2382,Z2382⟩,⟨Z3517,(zp false [20,29,57] [] 0 0 (by decide)),Z3517,Z3517⟩⟩⟩,⟨⟨⟨bk1.1.2.1.2.1.1,(zb 54 5 (by decide)),bk1.1.2.1.2.1.1,bk1.1.2.1.2.1.1⟩,⟨(R u84 Z972 84),(zp true [11,41,62] [] 0 0 (by decide)),(R u84 Z972 84),(R u84 Z972 84)⟩,⟨Z1837,(R (R (zp true [41,47,61] [] 0 0 (by decide)) u62 62) u126 126),Z1837,Z1837⟩,⟨(R u120 Z2665 120),(zp false [5,33,53] [] 0 0 (by decide)),(R u120 Z2665 120),(R u120 Z2665 120)⟩⟩,⟨⟨bk65.2.1.2.2.2.2,(R (R (zp true [14,61] [16] 1 0 (by decide)) u62 62) u126 126),bk65.2.1.2.2.2.2,bk65.2.1.2.2.2.2⟩,⟨Z1163,(R (zp true [14,21,22] [] 0 0 (by decide)) u87 87),Z1163,Z1163⟩,⟨(R u104 Z2086 104),(zp false [9,33] [46] 0 1 (by decide)),(R u104 Z2086 104),(R u104 Z2086 104)⟩,⟨Z2976,(zp false [9,24,57] [] 0 0 (by decide)),Z2976,Z2976⟩⟩,⟨⟨Z455,(zp true [7,11,62] [] 0 0 (by decide)),Z455,Z455⟩,⟨(R Z1359 u92 92),(zp true [21,37,59] [] 0 0 (by decide)),(R Z1359 u92 92),(R Z1359 u92 92)⟩,⟨bk43.2.1.1.2.2.1,(R (zp false [27,51] [40] 1 0 (by decide)) u92 92),bk43.2.1.1.2.2.1,bk43.2.1.1.2.2.1⟩,⟨Z3317,(zp false [17,24,30] [] 0 0 (by decide)),Z3317,Z3317⟩⟩,⟨⟨(R Z694 u16 16),(zp true [7,38,62] [] 0 0 (by decide)),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨Z1577,(zp true [25,41,59] [] 0 0 (by decide)),Z1577,Z1577⟩,⟨bk49.1.1.1.2.2.1,(zp false [5,6,53] [] 0 0 (by decide)),bk49.1.1.1.2.2.1,bk49.1.1.1.2.2.1⟩,⟨Z3575,(zp false [24,51,57] [] 0 0 (by decide)),Z3575,Z3575⟩⟩⟩,⟨⟨⟨bk65.1.2.1.1.2.1,(zb 63 3 (by decide)),bk65.1.2.1.1.2.1,bk65.1.2.1.1.2.1⟩,⟨(R u93 Z1077 93),(R (zp true [13,21,25] [] 0 0 (by decide)) u78 78),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨bk109.1.1.2.1.1,(zp false [3,18] [46] 0 1 (by decide)),bk109.1.1.2.1.1,bk109.1.1.2.1.1⟩,⟨bk113.2.2.2.1.1,(zp false [6,17,24] [] 0 0 (by decide)),bk113.2.2.2.1.1,bk113.2.2.2.1.1⟩⟩,⟨⟨Z285,(zp true [25,62] [32] 0 1 (by decide)),Z285,Z285⟩,⟨(R Z1276 u29 29),(zp true [14,25,38] [] 0 0 (by decide)),(R Z1276 u29 29),(R Z1276 u29 29)⟩,⟨(R u109 bk107.1.2.1.1.2.2 109),(R (zp false [15,54] [46] 0 1 (by decide)) u16 16),(R u109 bk107.1.2.1.1.2.2 109),(R u109 bk107.1.2.1.1.2.2 109)⟩,⟨bk107.2.2.2.2.1.1,(R (R (zp false [15,17,27] [] 0 0 (by decide)) u16 16) u92 92),bk107.2.2.2.2.1.1,bk107.2.2.2.2.1.1⟩⟩,⟨⟨(R Z506 u78 78),(zp true [7,14,26] [] 0 0 (by decide)),(R Z506 u78 78),(R Z506 u78 78)⟩,⟨(R Z1410 u92 92),(R (zp true [22,25,59] [] 0 0 (by decide)) u87 87),(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨bk45.1.2.2.1.2.2,(zp false [51,53] [46] 0 1 (by decide)),bk45.1.2.2.1.2.2,bk45.1.2.2.1.2.2⟩,⟨Z3392,(zp false [17,29,57] [] 0 0 (by decide)),Z3392,Z3392⟩⟩,⟨⟨Z774,(zp true [11,14,31] [] 0 0 (by decide)),Z774,Z774⟩,⟨(R u93 Z1610 93),(zp true [26,38,59] [] 0 0 (by decide)),(R u93 Z1610 93),(R u93 Z1610 93)⟩,⟨bk113.1.2.1.1.2.2,(R (zp false [5,15,24] [] 0 0 (by decide)) u16 16),bk113.1.2.1.1.2.2,bk113.1.2.1.1.2.2⟩,⟨Z3654,(zp false [29,33,54] [] 0 0 (by decide)),Z3654,Z3654⟩⟩⟩,⟨⟨⟨bk65.2.1.1.1.2.2,(zp true [11,26] [16] 1 0 (by decide)),bk65.2.1.1.1.2.2,bk65.2.1.1.1.2.2⟩,⟨(R u24 Z1110 24),(R (R (zp true [13,22,62] [] 0 0 (by decide)) u78 78) u87 87),(R u24 Z1110 24),(R u24 Z1110 24)⟩,⟨Z1979,(R (zp false [5,27] [40] 0 0 (by decide)) u92 92),Z1979,Z1979⟩,⟨(R u120 Z2776 120),(zp false [6,29,53] [] 0 0 (by decide)),(R u120 Z2776 120),(R u120 Z2776 120)⟩⟩,⟨⟨Z320,(R (R (zp true [31,61] [32] 0 1 (by decide)) u62 62) u126 126),Z320,Z320⟩,⟨Z1313,(R (R (zp true [14,37,61] [] 0 0 (by decide)) u62 62) u126 126),Z1313,Z1313⟩,⟨Z2204,(zp false [18,20] [46] 0 1 (by decide)),Z2204,Z2204⟩,⟨(R u64 Z3071 64),(R (zp false [15,20,51] [] 0 0 (by decide)) u16 16),(R u64 Z3071 64),(R u64 Z3071 64)⟩⟩,⟨⟨bk107.1.1.1.2.2.1,(R (zp true [7,22,31] [] 0 0 (by decide)) u87 87),bk107.1.1.1.2.2.1,bk107.1.1.1.2.2.1⟩,⟨(R u93 Z1493 93),(R (zp true [22,38,59] [] 0 0 (by decide)) u87 87),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨bk109.1.2.1.2.2.1,(R (zp false [3,6,27] [] 0 0 (by decide)) u92 92),bk109.1.2.1.2.2.1,bk109.1.2.1.2.2.1⟩,⟨Z3458,(zp false [18,54,57] [] 0 0 (by decide)),Z3458,Z3458⟩⟩,⟨⟨(R Z827 u78 78),(R (zp true [11,22,41] [] 0 0 (by decide)) u87 87),(R Z827 u78 78),(R Z827 u78 78)⟩,⟨(R (R Z1672 u88 88) u92 92),(zp true [31,37,59] [] 0 0 (by decide)),(R (R Z1672 u88 88) u92 92),(R (R Z1672 u88 88) u92 92)⟩,⟨bk113.1.2.2.1.2.1,(zp false [5,17,54] [] 0 0 (by decide)),bk113.1.2.2.1.2.1,bk113.1.2.2.1.2.1⟩,(zb 41 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.2.2,(zb 51 3 (by decide)),bk65.1.1.1.2.2.2,bk65.1.1.1.2.2.2⟩,⟨(R u84 Z924 84),(zp true [11,31,41] [] 0 0 (by decide)),(R u84 Z924 84),(R u84 Z924 84)⟩,⟨Z1775,(R (R (zp true [35,61,62] [] 0 0 (by decide)) u62 62) u126 126),Z1775,Z1775⟩,⟨bk113.2.1.1.2.2.2,(R (zp false [5,27,33] [] 0 0 (by decide)) u92 92),bk113.2.1.1.2.2.2,bk113.2.1.1.2.2.2⟩⟩,⟨⟨bk1.2.2.1.2.1.2,(R (zp true [13,41] [32] 0 1 (by decide)) u78 78),bk1.2.2.1.2.1.2,bk1.2.2.1.2.1.2⟩,⟨(R u24 Z1150 24),(R (zp true [13,37,38] [] 0 0 (by decide)) u78 78),(R u24 Z1150 24),(R u24 Z1150 24)⟩,⟨(R u104 Z2032 104),(R (zp false [6,27] [46] 0 1 (by decide)) u92 92),(R u104 Z2032 104),(R u104 Z2032 104)⟩,⟨bk49.2.2.2.2.2.2,(zp false [9,18,29] [] 0 0 (by decide)),bk49.2.2.2.2.2.2,bk49.2.2.2.2.2.2⟩⟩,⟨⟨(R u104 Z386 104),(R (R (zp true [47,61] [32] 0 0 (by decide)) u62 62) u126 126),(R u104 Z386 104),(R u104 Z386 104)⟩,⟨Z1341,(zp true [21,26,37] [] 0 0 (by decide)),Z1341,Z1341⟩,⟨bk107.1.2.1.2.2.1,(zp false [20,54] [46] 0 1 (by decide)),bk107.1.2.1.2.2.1,bk107.1.2.1.2.2.1⟩,⟨Z3252,(zp false [17,18,24] [] 0 0 (by decide)),Z3252,Z3252⟩⟩,⟨⟨Z618,(zp true [7,31,59] [] 0 0 (by decide)),Z618,Z618⟩,⟨Z1530,(zp true [25,31,47] [] 0 0 (by decide)),Z1530,Z1530⟩,⟨(R u45 bk43.2.2.1.1.2.1 45),(zp false [3,29,33] [] 0 0 (by decide)),(R u45 bk43.2.2.1.1.2.1 45),(R u45 bk43.2.2.1.1.2.1 45)⟩,⟨Z3545,(zp false [20,51,53] [] 0 0 (by decide)),Z3545,Z3545⟩⟩⟩,⟨⟨⟨bk1.1.2.2.1.2.2,(zb 57 3 (by decide)),bk1.1.2.2.1.2.2,bk1.1.2.2.1.2.2⟩,⟨(R u84 Z1025 84),(R (R (zp true [11,61,62] [] 0 0 (by decide)) u62 62) u126 126),(R u84 Z1025 84),(R u84 Z1025 84)⟩,⟨(R Z1858 u40 40),(R (R (zp true [47,59,61] [] 0 0 (by decide)) u62 62) u126 126),(R Z1858 u40 40),(R Z1858 u40 40)⟩,⟨(R u120 (R u84 Z2672 84) 120),(R (zp false [6,9,15] [] 0 0 (by decide)) u16 16),(R u120 (R u84 Z2672 84) 120),(R u120 (R u84 Z2672 84) 120)⟩⟩,⟨⟨Z258,(R (zp true [22,25] [32] 0 1 (by decide)) u87 87),Z258,Z258⟩,⟨(R u24 Z1203 24),(zp true [14,21,59] [] 0 0 (by decide)),(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨(R u104 Z2090 104),(R (zp false [15,17] [46] 0 1 (by decide)) u16 16),(R u104 Z2090 104),(R u104 Z2090 104)⟩,⟨Z2988,(R (zp false [9,27,51] [] 0 0 (by decide)) u92 92),Z2988,Z2988⟩⟩,⟨⟨Z472,(R (zp true [7,13,25] [] 0 0 (by decide)) u78 78),Z472,Z472⟩,⟨Z1364,(zp true [21,38,59] [] 0 0 (by decide)),Z1364,Z1364⟩,⟨bk107.2.1.2.2.1.1,(zp false [29,30] [46] 0 1 (by decide)),bk107.2.1.2.2.1.1,bk107.2.1.2.2.1.1⟩,⟨Z3325,(zp false [17,24,54] [] 0 0 (by decide)),Z3325,Z3325⟩⟩,⟨⟨Z724,(R (R (zp true [7,59,61] [] 0 0 (by decide)) u62 62) u126 126),Z724,Z724⟩,⟨Z1581,(R (R (zp true [25,59,61] [] 0 0 (by decide)) u62 62) u126 126),Z1581,Z1581⟩,⟨(R u49 Z2505 49),(zp false [5,9,20] [] 0 0 (by decide)),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3587,(R (zp false [27,29,33] [] 0 0 (by decide)) u92 92),Z3587,Z3587⟩⟩⟩,⟨⟨⟨bk1.2.1.2.1.1,(R (zp true [7,22] [32] 0 1 (by decide)) u87 87),bk1.2.1.2.1.1,bk1.2.1.2.1.1⟩,⟨(R u24 Z1096 24),(R (zp true [13,21,38] [] 0 0 (by decide)) u78 78),(R u24 Z1096 24),(R u24 Z1096 24)⟩,⟨bk109.1.1.2.2.2.1,(zp false [3,29] [46] 0 1 (by decide)),bk109.1.1.2.2.2.1,bk109.1.1.2.2.2.1⟩,⟨bk113.2.1.2.2.2.1,(R (zp false [6,20,27] [] 0 0 (by decide)) u92 92),bk113.2.1.2.2.2.1,bk113.2.1.2.2.2.1⟩⟩,⟨⟨(R Z294 u78 78),(zp true [26,41] [32] 0 1 (by decide)),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨Z1284,(zp true [14,26,41] [] 0 0 (by decide)),Z1284,Z1284⟩,⟨Z2172,(zp false [17,24] [40] 1 0 (by decide)),Z2172,Z2172⟩,⟨bk107.2.2.2.1.1,(R (zp false [15,17,53] [] 0 0 (by decide)) u16 16),bk107.2.2.2.1.1,bk107.2.2.2.1.1⟩⟩,⟨⟨(R Z510 u78 78),(R (R (zp true [7,14,61] [] 0 0 (by decide)) u62 62) u126 126),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨Z1416,(R (zp true [22,26,47] [] 0 0 (by decide)) u87 87),Z1416,Z1416⟩,⟨bk45.1.2.1.2.1,(zp false [53,57] [46] 0 1 (by decide)),bk45.1.2.1.2.1,bk45.1.2.1.2.1⟩,⟨Z3417,(zp false [17,53,57] [] 0 0 (by decide)),Z3417,Z3417⟩⟩,⟨⟨Z809,(zp true [11,21,25] [] 0 0 (by decide)),Z809,Z809⟩,⟨(R Z1623 u87 87),(zp true [26,41,62] [] 0 0 (by decide)),(R Z1623 u87 87),(R Z1623 u87 87)⟩,⟨Z2522,(R (zp false [5,15,33] [] 0 0 (by decide)) u16 16),Z2522,Z2522⟩,⟨Z3672,(zp false [29,53,57] [] 0 0 (by decide)),Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),(zp true [11,37] [32] 0 1 (by decide)),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z1126,(R (zp true [13,25,59] [] 0 0 (by decide)) u78 78),Z1126,Z1126⟩,⟨(R u104 Z1984 104),(zp false [5,29] [46] 0 0 (by decide)),(R u104 Z1984 104),(R u104 Z1984 104)⟩,⟨Z2801,(R (zp false [9,15,17] [] 0 0 (by decide)) u16 16),Z2801,Z2801⟩⟩,⟨⟨(R Z347 u87 87),(zp true [35,41] [32] 0 1 (by decide)),(R Z347 u87 87),(R Z347 u87 87)⟩,⟨Z1317,(zp true [14,38,62] [] 0 0 (by decide)),Z1317,Z1317⟩,⟨bk43.1.2.2.2.1.1,(zp false [18,30] [46] 0 1 (by decide)),bk43.1.2.2.2.1.1,bk43.1.2.2.2.1.1⟩,⟨(R (R Z3100 u92 92) u128 128),(R (R (zp false [15,24,27] [] 0 0 (by decide)) u16 16) u92 92),(R (R Z3100 u92 92) u128 128),(R (R Z3100 u92 92) u128 128)⟩⟩,⟨⟨Z579,(R (R (R (zp true [7,22,61] [] 0 0 (by decide)) u62 62) u87 87) u126 126),Z579,Z579⟩,⟨(R u93 Z1498 93),(R (zp true [22,41,62] [] 0 0 (by decide)) u87 87),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u109 Z2328 109),(zp false [3,9,20] [] 0 0 (by decide)),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3464,(zp false [20,24,51] [] 0 0 (by decide)),Z3464,Z3464⟩⟩,⟨⟨(R u49 bk1.1.2.2.2.2.1 49),(zp true [11,25,35] [] 0 0 (by decide)),(R u49 bk1.1.2.2.2.2.1 49),(R u49 bk1.1.2.2.2.2.1 49)⟩,⟨(R (R (R Z1676 u88 88) u92 92) u128 128),(zp true [31,38,59] [] 0 0 (by decide)),(R (R (R Z1676 u88 88) u92 92) u128 128),(R (R (R Z1676 u88 88) u92 92) u128 128)⟩,⟨bk113.1.2.2.2.1,(zp false [5,20,24] [] 0 0 (by decide)),bk113.1.2.2.2.1,bk113.1.2.2.2.1⟩,(zb 42 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.2.1.2.1,(zb 47 0 (by decide)),bk1.1.1.2.1.2.1,bk1.1.1.2.1.2.1⟩,⟨(R u113 bk65.1.2.2.2.2.2 113),(zp true [11,25,59] [] 0 0 (by decide)),(R u113 bk65.1.2.2.2.2.2 113),(R u113 bk65.1.2.2.2.2.2 113)⟩,⟨(R u113 bk65.2.1.2.2.2.1 113),(zp true [31,47,59] [] 0 0 (by decide)),(R u113 bk65.2.1.2.2.2.1 113),(R u113 bk65.2.1.2.2.2.1 113)⟩,⟨Z2575,(zp false [5,20,51] [] 0 0 (by decide)),Z2575,Z2575⟩⟩,⟨⟨Z172,(R (R (zp true [11,61] [32] 0 1 (by decide)) u62 62) u126 126),Z172,Z172⟩,⟨Z1131,(R (R (R (zp true [13,26,61] [] 0 0 (by decide)) u62 62) u78 78) u126 126),Z1131,Z1131⟩,⟨Z1989,(zp false [5,53] [40] 1 0 (by decide)),Z1989,Z1989⟩,⟨(R u120 Z2816 120),(R (zp false [9,15,33] [] 0 0 (by decide)) u16 16),(R u120 Z2816 120),(R u120 Z2816 120)⟩⟩,⟨⟨(R Z352 u87 87),(R (R (zp true [37,61] [32] 0 1 (by decide)) u62 62) u126 126),(R Z352 u87 87),(R Z352 u87 87)⟩,⟨Z1322,(R (R (zp true [14,61,62] [] 0 0 (by decide)) u62 62) u126 126),Z1322,Z1322⟩,⟨bk107.1.2.2.2.2.1,(R (zp false [20,27] [46] 0 1 (by decide)) u92 92),bk107.1.2.2.2.2.1,bk107.1.2.2.2.2.1⟩,⟨bk45.2.2.2.2.2.1,(R (R (zp false [15,27,51] [] 0 0 (by decide)) u16 16) u92 92),bk45.2.2.2.2.2.1,bk45.2.2.2.2.2.1⟩⟩,⟨⟨(R Z591 u16 16),(R (R (zp true [7,25,61] [] 0 0 (by decide)) u62 62) u126 126),(R Z591 u16 16),(R Z591 u16 16)⟩,⟨(R u93 Z1504 93),(R (R (R (zp true [22,61,62] [] 0 0 (by decide)) u62 62) u87 87) u126 126),(R u93 Z1504 93),(R u93 Z1504 93)⟩,⟨bk45.2.1.2.2.1,(zp false [3,17,24] [] 0 0 (by decide)),bk45.2.1.2.2.1,bk45.2.1.2.2.1⟩,⟨Z3493,(R (zp false [20,27,53] [] 0 0 (by decide)) u92 92),Z3493,Z3493⟩⟩⟩,⟨⟨⟨bk65.1.1.2.2.2.2,(zb 53 2 (by decide)),bk65.1.1.2.2.2.2,bk65.1.1.2.2.2.2⟩,⟨Z954,(R (R (zp true [11,35,61] [] 0 0 (by decide)) u62 62) u126 126),Z954,Z954⟩,⟨Z1781,(R (R (zp true [37,59,61] [] 0 0 (by decide)) u62 62) u126 126),Z1781,Z1781⟩,⟨(R (R Z2651 u20 20) u56 56),(zp false [5,29,33] [] 0 0 (by decide)),(R (R Z2651 u20 20) u56 56),(R (R Z2651 u20 20) u56 56)⟩⟩,⟨⟨bk65.2.2.1.2.1.2,(R (R (R (zp true [13,61] [32] 0 1 (by decide)) u62 62) u78 78) u126 126),bk65.2.2.1.2.1.2,bk65.2.2.1.2.1.2⟩,⟨(R u24 Z1155 24),(R (zp true [13,41,59] [] 0 0 (by decide)) u78 78),(R u24 Z1155 24),(R u24 Z1155 24)⟩,⟨(R u120 (R u104 Z2078 104) 120),(zp false [6,53] [46] 0 1 (by decide)),(R u120 (R u104 Z2078 104) 120),(R u120 (R u104 Z2078 104) 120)⟩,⟨Z2946,(zp false [9,20,51] [] 0 0 (by decide)),Z2946,Z2946⟩⟩,⟨⟨(R u104 Z397 104),(R (R (zp true [61,62] [16] 1 0 (by decide)) u62 62) u126 126),(R u104 Z397 104),(R u104 Z397 104)⟩,⟨Z1352,(R (R (zp true [21,31,61] [] 0 0 (by decide)) u62 62) u126 126),Z1352,Z1352⟩,⟨bk43.2.1.2.1.2.1,(zp false [24,33] [46] 0 1 (by decide)),bk43.2.1.2.1.2.1,bk43.2.1.2.1.2.1⟩,⟨(R Z3262 u128 128),(zp false [17,20,29] [] 0 0 (by decide)),(R Z3262 u128 128),(R Z3262 u128 128)⟩⟩,⟨⟨bk109.1.1.1.1.2,(zp true [7,35,62] [] 0 0 (by decide)),bk109.1.1.1.1.2,bk109.1.1.1.1.2⟩,⟨(R (R Z1541 u29 29) u62 62),(R (R (zp true [25,35,61] [] 0 0 (by decide)) u62 62) u126 126),(R (R Z1541 u29 29) u62 62),(R (R Z1541 u29 29) u62 62)⟩,⟨Z2435,(zp false [3,30,54] [] 0 0 (by decide)),Z2435,Z2435⟩,⟨Z3551,(R (zp false [24,27,57] [] 0 0 (by decide)) u92 92),Z3551,Z3551⟩⟩⟩,⟨⟨⟨bk65.1.2.1.1.2.2,(m.conC 8 (by decide)),bk65.1.2.1.1.2.2,bk65.1.2.1.1.2.2⟩,⟨(R (R (R u84 Z1040 84) u88 88) u92 92),(R (zp true [13,14,35] [] 0 0 (by decide)) u78 78),(R (R (R u84 Z1040 84) u88 88) u92 92),(R (R (R u84 Z1040 84) u88 88) u92 92)⟩,⟨(R u104 Z1870 104),(zp false [29] [40,46] 0 1 (by decide)),(R u104 Z1870 104),(R u104 Z1870 104)⟩,⟨bk49.2.1.2.2.2.2,(R (zp false [6,15,18] [] 0 0 (by decide)) u16 16),bk49.2.1.2.2.2.2,bk49.2.1.2.2.2.2⟩⟩,⟨⟨Z268,(R (zp true [22,41] [16] 1 0 (by decide)) u87 87),Z268,Z268⟩,⟨(R (R u24 (R Z1223 u20 20) 24) u56 56),(R (zp true [14,22,41] [] 0 0 (by decide)) u87 87),(R (R u24 (R Z1223 u20 20) 24) u56 56),(R (R u24 (R Z1223 u20 20) 24) u56 56)⟩,⟨(R u120 (R u104 Z2095 104) 120),(R (R (zp false [15,27] [40] 1 0 (by decide)) u16 16) u92 92),(R u120 (R u104 Z2095 104) 120),(R u120 (R u104 Z2095 104) 120)⟩,⟨Z2996,(zp false [9,29,54] [] 0 0 (by decide)),Z2996,Z2996⟩⟩,⟨⟨Z488,(R (zp true [7,13,38] [] 0 0 (by decide)) u78 78),Z488,Z488⟩,⟨Z1397,(zp true [21,41,62] [] 0 0 (by decide)),Z1397,Z1397⟩,⟨bk107.2.1.1.2.2.2,(zp false [29,53] [46] 0 1 (by decide)),bk107.2.1.1.2.2.2,bk107.2.1.1.2.2.2⟩,⟨Z3352,(R (zp false [17,27,54] [] 0 0 (by decide)) u92 92),Z3352,Z3352⟩⟩,⟨⟨Z750,(R (zp true [11,13,31] [] 0 0 (by decide)) u78 78),Z750,Z750⟩,⟨Z1592,(zp true [26,31,41] [] 0 0 (by decide)),Z1592,Z1592⟩,⟨bk113.1.1.1.1.2.1,(zp false [5,9,33] [] 0 0 (by decide)),bk113.1.1.1.1.2.1,bk113.1.1.1.1.2.1⟩,⟨Z3633,(R (zp false [27,51,54] [] 0 0 (by decide)) u92 92),Z3633,Z3633⟩⟩⟩,⟨⟨⟨bk65.2.1.1.2.2.2,(zp true [7,47] [32] 0 1 (by decide)),bk65.2.1.1.2.2.2,bk65.2.1.1.2.2.2⟩,⟨Z1102,(R (R (zp true [13,22,26] [] 0 0 (by decide)) u78 78) u87 87),Z1102,Z1102⟩,⟨Z1962,(zp false [5,9] [46] 0 1 (by decide)),Z1962,Z1962⟩,⟨(R (R Z2758 u56 56) u62 62),(zp false [6,24,53] [] 0 0 (by decide)),(R (R Z2758 u56 56) u62 62),(R (R Z2758 u56 56) u62 62)⟩⟩,⟨⟨(R Z299 u78 78),(zp true [26,62] [32] 0 1 (by decide)),(R Z299 u78 78),(R Z299 u78 78)⟩,⟨Z1304,(zp true [14,31,38] [] 0 0 (by decide)),Z1304,Z1304⟩,⟨Z2193,(zp false [17,51] [46] 0 1 (by decide)),Z2193,Z2193⟩,⟨Z3047,(R (zp false [15,18,30] [] 0 0 (by decide)) u16 16),Z3047,Z3047⟩⟩,⟨⟨bk43.1.1.1.2.2.1,(zp true [7,21,37] [] 0 0 (by decide)),bk43.1.1.1.2.2.1,bk43.1.1.1.2.2.1⟩,⟨Z1425,(R (R (R (zp true [22,31,61] [] 0 0 (by decide)) u62 62) u87 87) u126 126),Z1425,Z1425⟩,⟨bk109.1.2.2.2.1,(R (zp false [3,5,27] [] 0 0 (by decide)) u92 92),bk109.1.2.2.2.1,bk109.1.2.2.2.1⟩,⟨Z3434,(R (zp false [18,27,29] [] 0 0 (by decide)) u92 92),Z3434,Z3434⟩⟩,⟨⟨Z820,(zp true [11,21,47] [] 0 0 (by decide)),Z820,Z820⟩,⟨(R u64 Z1632 64),(zp true [31,35,37] [] 0 0 (by decide)),(R u64 Z1632 64),(R u64 Z1632 64)⟩,⟨bk49.1.2.2.2.1,(zp false [5,17,20] [] 0 0 (by decide)),bk49.1.2.2.2.1,bk49.1.2.2.2.1⟩,(zb 38 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.2.1,(m.conC 10 (by decide)),bk65.1.1.1.1.2.1,bk65.1.1.1.1.2.1⟩,⟨(R Z905 u20 20),(zp true [11,26,38] [] 0 0 (by decide)),(R Z905 u20 20),(R Z905 u20 20)⟩,⟨Z1744,(R (R (zp true [35,37,61] [] 0 0 (by decide)) u62 62) u126 126),Z1744,Z1744⟩,⟨bk49.2.1.1.1.1,(R (zp false [5,24,27] [] 0 0 (by decide)) u92 92),bk49.2.1.1.1.1,bk49.2.1.1.1.1⟩⟩,⟨⟨(R u84 Z179 84),(R (zp true [13,25] [32] 0 0 (by decide)) u78 78),(R u84 Z179 84),(R u84 Z179 84)⟩,⟨Z1141,(R (zp true [13,31,41] [] 0 0 (by decide)) u78 78),Z1141,Z1141⟩,⟨(R Z2018 u40 40),(zp false [5,57] [46] 0 1 (by decide)),(R Z2018 u40 40),(R Z2018 u40 40)⟩,⟨(R Z2839 u87 87),(zp false [9,17,20] [] 0 0 (by decide)),(R Z2839 u87 87),(R Z2839 u87 87)⟩⟩,⟨⟨(R u24 Z359 24),(zp true [38,41] [16] 1 0 (by decide)),(R u24 Z359 24),(R u24 Z359 24)⟩,⟨Z1326,(R (R (R (zp true [21,22,61] [] 0 0 (by decide)) u62 62) u87 87) u126 126),Z1326,Z1326⟩,⟨bk107.1.2.2.2.1.1,(zp false [20,33] [40] 1 0 (by decide)),bk107.1.2.2.2.1.1,bk107.1.2.2.2.1.1⟩,⟨(R u109 (R u93 Z3150 93) 109),(R (zp false [15,29,33] [] 0 0 (by decide)) u16 16),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨Z609,(zp true [7,26,59] [] 0 0 (by decide)),Z609,Z609⟩,⟨(R u93 Z1513 93),(zp true [25,26,47] [] 0 0 (by decide)),(R u93 Z1513 93),(R u93 Z1513 93)⟩,⟨bk109.2.1.2.2.2.2,(zp false [3,20,29] [] 0 0 (by decide)),bk109.2.1.2.2.2.2,bk109.2.1.2.2.2.2⟩,⟨Z3500,(zp false [20,29,51] [] 0 0 (by decide)),Z3500,Z3500⟩⟩⟩,⟨⟨⟨bk1.1.2.1.2.1.2,(zb 54 1 (by decide)),bk1.1.2.1.2.1.2,bk1.1.2.1.2.1.2⟩,⟨(R Z960 u20 20),(zp true [11,38,62] [] 0 0 (by decide)),(R Z960 u20 20),(R Z960 u20 20)⟩,⟨bk107.1.1.2.2.1.2,(R (R (zp true [38,59,61] [] 0 0 (by decide)) u62 62) u126 126),bk107.1.1.2.2.1.2,bk107.1.1.2.2.1.2⟩,⟨(R u120 Z2659 120),(zp false [5,29,57] [] 0 0 (by decide)),(R u120 Z2659 120),(R u120 Z2659 120)⟩⟩,⟨⟨bk65.2.2.1.2.2.1,(zp true [14,35] [32] 0 1 (by decide)),bk65.2.2.1.2.2.1,bk65.2.2.1.2.2.1⟩,⟨Z1159,(R (zp true [13,47,62] [] 0 0 (by decide)) u78 78),Z1159,Z1159⟩,⟨(R u120 (R u104 Z2083 104) 120),(zp false [9,20] [40] 1 0 (by decide)),(R u120 (R u104 Z2083 104) 120),(R u120 (R u104 Z2083 104) 120)⟩,⟨(R Z2971 u62 62),(zp false [9,24,29] [] 0 0 (by decide)),(R Z2971 u62 62),(R Z2971 u62 62)⟩⟩,⟨⟨bk65.2.2.2.2.2.1,(zp true [7,11,31] [] 0 0 (by decide)),bk65.2.2.2.2.2.1,bk65.2.2.2.2.2.1⟩,⟨(R Z1356 u92 92),(R (R (zp true [21,35,61] [] 0 0 (by decide)) u62 62) u126 126),(R Z1356 u92 92),(R Z1356 u92 92)⟩,⟨bk43.2.1.2.2.2.2,(R (zp false [27,29] [40] 1 0 (by decide)) u92 92),bk43.2.1.2.2.2.2,bk43.2.1.2.2.2.2⟩,⟨(R u64 Z3274 64),(zp false [17,20,57] [] 0 0 (by decide)),(R u64 Z3274 64),(R u64 Z3274 64)⟩⟩,⟨⟨Z688,(zp true [7,37,62] [] 0 0 (by decide)),Z688,Z688⟩,⟨Z1556,(zp true [25,38,41] [] 0 0 (by decide)),Z1556,Z1556⟩,⟨(R Z2484 u128 128),(zp false [5,6,29] [] 0 0 (by decide)),(R Z2484 u128 128),(R Z2484 u128 128)⟩,⟨Z3569,(zp false [24,33,53] [] 0 0 (by decide)),Z3569,Z3569⟩⟩⟩,⟨⟨⟨bk65.1.2.2.1.1,(zb 62 0 (by decide)),bk65.1.2.2.1.1,bk65.1.2.2.1.1⟩,⟨Z1065,(R (zp true [13,14,47] [] 0 0 (by decide)) u78 78),Z1065,Z1065⟩,⟨Z1879,(zp false [3,9] [46] 0 1 (by decide)),Z1879,Z1879⟩,⟨bk113.2.2.1.1.2.2,(R (zp false [6,15,30] [] 0 0 (by decide)) u16 16),bk113.2.2.1.1.2.2,bk113.2.2.1.1.2.2⟩⟩,⟨⟨Z276,(R (zp true [22,62] [32] 0 1 (by decide)) u87 87),Z276,Z276⟩,⟨(R (R u24 (R Z1227 u20 20) 24) u56 56),(R (zp true [14,22,62] [] 0 0 (by decide)) u87 87),(R (R u24 (R Z1227 u20 20) 24) u56 56),(R (R u24 (R Z1227 u20 20) 24) u56 56)⟩,⟨(R u45 bk43.1.2.1.2.1.1 45),(R (zp false [15,30] [40] 1 0 (by decide)) u16 16),(R u45 bk43.1.2.1.2.1.1 45),(R u45 bk43.1.2.1.2.1.1 45)⟩,⟨bk43.2.2.2.2.1.2,(zp false [9,53,57] [] 0 0 (by decide)),bk43.2.2.2.2.1.2,bk43.2.2.2.2.1.2⟩⟩,⟨⟨Z500,(R (zp true [7,13,62] [] 0 0 (by decide)) u78 78),Z500,Z500⟩,⟨(R Z1407 u92 92),(R (zp true [22,25,26] [] 0 0 (by decide)) u87 87),(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨bk45.1.2.2.2.2.1,(zp false [30,54] [46] 0 1 (by decide)),bk45.1.2.2.2.2.1,bk45.1.2.2.2.2.1⟩,⟨Z3373,(zp false [17,29,51] [] 0 0 (by decide)),Z3373,Z3373⟩⟩,⟨⟨Z767,(zp true [11,14,21] [] 0 0 (by decide)),Z767,Z767⟩,⟨Z1604,(R (R (zp true [26,35,61] [] 0 0 (by decide)) u62 62) u126 126),Z1604,Z1604⟩,⟨bk113.1.2.1.1.1,(zp false [5,9,57] [] 0 0 (by decide)),bk113.1.2.1.1.1,bk113.1.2.1.1.1⟩,⟨Z3641,(zp false [29,30,54] [] 0 0 (by decide)),Z3641,Z3641⟩⟩⟩,⟨⟨⟨bk65.2.1.1.2.1.2,(R (zp true [11,13] [32] 0 1 (by decide)) u78 78),bk65.2.1.1.2.1.2,bk65.2.1.1.2.1.2⟩,⟨(R u24 Z1107 24),(R (R (zp true [13,22,38] [] 0 0 (by decide)) u78 78) u87 87),(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨(R u104 Z1972 104),(zp false [5,18] [46] 0 1 (by decide)),(R u104 Z1972 104),(R u104 Z1972 104)⟩,⟨Z2770,(R (zp false [6,27,53] [] 0 0 (by decide)) u92 92),Z2770,Z2770⟩⟩,⟨⟨Z308,(zp true [31,41] [32] 0 1 (by decide)),Z308,Z308⟩,⟨Z1310,(R (R (zp true [14,31,61] [] 0 0 (by decide)) u62 62) u126 126),Z1310,Z1310⟩,⟨Z2201,(zp false [17,57] [40] 1 0 (by decide)),Z2201,Z2201⟩,⟨(R u64 Z3065 64),(R (zp false [15,20,29] [] 0 0 (by decide)) u16 16),(R u64 Z3065 64),(R u64 Z3065 64)⟩⟩,⟨⟨bk107.1.1.1.1.2.2,(R (R (zp true [7,21,61] [] 0 0 (by decide)) u62 62) u126 126),bk107.1.1.1.1.2.2,bk107.1.1.1.1.2.2⟩,⟨(R Z1434 u20 20),(R (R (R (zp true [22,37,61] [] 0 0 (by decide)) u62 62) u87 87) u126 126),(R Z1434 u20 20),(R Z1434 u20 20)⟩,⟨bk109.2.1.1.1.2,(zp false [3,5,54] [] 0 0 (by decide)),bk109.2.1.1.1.2,bk109.2.1.1.1.2⟩,⟨Z3452,(zp false [18,29,53] [] 0 0 (by decide)),Z3452,Z3452⟩⟩,⟨⟨(R Z824 u78 78),(R (zp true [11,22,25] [] 0 0 (by decide)) u87 87),(R Z824 u78 78),(R Z824 u78 78)⟩,⟨(R u64 (R u24 Z1640 24) 64),(zp true [31,35,59] [] 0 0 (by decide)),(R u64 (R u24 Z1640 24) 64),(R u64 (R u24 Z1640 24) 64)⟩,⟨bk49.1.2.2.2.2.1,(zp false [5,17,30] [] 0 0 (by decide)),bk49.1.2.2.2.2.1,bk49.1.2.2.2.2.1⟩,(zb 41 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.2.2,(zb 51 0 (by decide)),bk65.1.1.1.1.2.2,bk65.1.1.1.1.2.2⟩,⟨(R u84 Z921 84),(zp true [11,31,35] [] 0 0 (by decide)),(R u84 Z921 84),(R u84 Z921 84)⟩,⟨Z1768,(R (R (zp true [35,41,61] [] 0 0 (by decide)) u62 62) u126 126),Z1768,Z1768⟩,⟨bk113.2.1.1.2.2.1,(zp false [5,24,53] [] 0 0 (by decide)),bk113.2.1.1.2.2.1,bk113.2.1.1.2.2.1⟩⟩,⟨⟨(R u84 Z187 84),(R (zp true [13,35] [32] 0 1 (by decide)) u78 78),(R u84 Z187 84),(R u84 Z187 84)⟩,⟨(R Z1145 u88 88),(R (zp true [13,35,38] [] 0 0 (by decide)) u78 78),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R u104 Z2026 104),(zp false [6,20] [40] 1 0 (by decide)),(R u104 Z2026 104),(R u104 Z2026 104)⟩,⟨(R u120 (R u104 Z2878 104) 120),(zp false [9,17,33] [] 0 0 (by decide)),(R u120 (R u104 Z2878 104) 120),(R u120 (R u104 Z2878 104) 120)⟩⟩,⟨⟨Z381,(zp true [41,62] [32] 0 1 (by decide)),Z381,Z381⟩,⟨Z1338,(zp true [21,25,41] [] 0 0 (by decide)),Z1338,Z1338⟩,⟨bk107.2.1.1.2.1.1,(zp false [20,53] [40] 1 0 (by decide)),bk107.2.1.1.2.1.1,bk107.2.1.1.2.1.1⟩,⟨(R u64 Z3218 64),(R (zp false [15,30,53] [] 0 0 (by decide)) u16 16),(R u64 Z3218 64),(R u64 Z3218 64)⟩⟩,⟨⟨(R Z615 u92 92),(zp true [7,31,37] [] 0 0 (by decide)),(R Z615 u92 92),(R Z615 u92 92)⟩,⟨(R u93 Z1517 93),(zp true [25,31,37] [] 0 0 (by decide)),(R u93 Z1517 93),(R u93 Z1517 93)⟩,⟨(R u45 bk43.2.2.1.2.1.2 45),(zp false [3,24,53] [] 0 0 (by decide)),(R u45 bk43.2.2.1.2.1.2 45),(R u45 bk43.2.2.1.2.1.2 45)⟩,⟨Z3519,(zp false [20,30,51] [] 0 0 (by decide)),Z3519,Z3519⟩⟩⟩,⟨⟨⟨bk1.1.2.2.1.2.1,(m.conC 9 (by decide)),bk1.1.2.2.1.2.1,bk1.1.2.2.1.2.1⟩,⟨(R Z988 u87 87),(R (R (zp true [11,47,61] [] 0 0 (by decide)) u62 62) u126 126),(R Z988 u87 87),(R Z988 u87 87)⟩,⟨Z1841,(zp true [41,47,62] [] 0 0 (by decide)),Z1841,Z1841⟩,⟨(R u120 (R u84 Z2667 84) 120),(zp false [5,33,54] [] 0 0 (by decide)),(R u120 (R u84 Z2667 84) 120),(R u120 (R u84 Z2667 84) 120)⟩⟩,⟨⟨bk65.2.2.1.1.1,(R (R (zp true [14,61] [32] 0 1 (by decide)) u62 62) u126 126),bk65.2.2.1.1.1,bk65.2.2.1.1.1⟩,⟨Z1164,(zp true [14,21,26] [] 0 0 (by decide)),Z1164,Z1164⟩,⟨(R u120 (R u104 Z2087 104) 120),(zp false [9,51] [46] 0 1 (by decide)),(R u120 (R u104 Z2087 104) 120),(R u120 (R u104 Z2087 104) 120)⟩,⟨Z2982,(R (zp false [9,27,29] [] 0 0 (by decide)) u92 92),Z2982,Z2982⟩⟩,⟨⟨Z459,(R (zp true [7,13,14] [] 0 0 (by decide)) u78 78),Z459,Z459⟩,⟨Z1360,(R (R (zp true [21,37,61] [] 0 0 (by decide)) u62 62) u126 126),Z1360,Z1360⟩,⟨bk43.2.2.1.1.1,(R (zp false [27,53] [46] 0 1 (by decide)) u92 92),bk43.2.2.1.1.1,bk43.2.2.1.1.1⟩,⟨Z3318,(zp false [17,24,33] [] 0 0 (by decide)),Z3318,Z3318⟩⟩,⟨⟨(R Z695 u16 16),(R (R (zp true [7,41,61] [] 0 0 (by decide)) u62 62) u126 126),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨Z1578,(R (R (zp true [25,41,61] [] 0 0 (by decide)) u62 62) u126 126),Z1578,Z1578⟩,⟨bk49.1.1.2.1.2.1,(zp false [5,6,54] [] 0 0 (by decide)),bk49.1.1.2.1.2.1,bk49.1.1.2.1.2.1⟩,⟨Z3581,(zp false [24,53,54] [] 0 0 (by decide)),Z3581,Z3581⟩⟩⟩,⟨⟨⟨Z87,(zp true [7,11] [32] 0 1 (by decide)),Z87,Z87⟩,⟨(R u93 Z1088 93),(R (zp true [13,21,26] [] 0 0 (by decide)) u78 78),(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨bk109.1.1.2.2.1,(zp false [3,20] [40] 1 0 (by decide)),bk109.1.1.2.2.1,bk109.1.1.2.2.1⟩,⟨bk113.2.2.1.2.2.2,(zp false [6,17,29] [] 0 0 (by decide)),bk113.2.2.1.2.2.2,bk113.2.2.1.2.2.2⟩⟩,⟨⟨Z286,(zp true [26,35] [32] 0 1 (by decide)),Z286,Z286⟩,⟨Z1278,(R (R (zp true [14,25,61] [] 0 0 (by decide)) u62 62) u126 126),Z1278,Z1278⟩,⟨(R u109 bk107.1.2.1.2.1.1 109),(zp false [17,18] [46] 0 1 (by decide)),(R u109 bk107.1.2.1.2.1.1 109),(R u109 bk107.1.2.1.2.1.1 109)⟩,⟨bk107.2.2.2.2.1.2,(R (zp false [15,17,29] [] 0 0 (by decide)) u16 16),bk107.2.2.2.2.1.2,bk107.2.2.2.2.1.2⟩⟩,⟨⟨(R Z507 u78 78),(zp true [7,14,31] [] 0 0 (by decide)),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨(R Z1411 u92 92),(R (R (R (zp true [22,25,61] [] 0 0 (by decide)) u62 62) u87 87) u126 126),(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨bk45.1.2.2.1.1,(zp false [51,54] [46] 0 1 (by decide)),bk45.1.2.2.1.1,bk45.1.2.2.1.1⟩,⟨Z3395,(zp false [17,30,53] [] 0 0 (by decide)),Z3395,Z3395⟩⟩,⟨⟨Z775,(zp true [11,14,59] [] 0 0 (by decide)),Z775,Z775⟩,⟨(R u93 Z1611 93),(R (R (zp true [26,38,61] [] 0 0 (by decide)) u62 62) u126 126),(R u93 Z1611 93),(R u93 Z1611 93)⟩,⟨bk113.1.2.1.1.2.1,(R (R (zp false [5,15,27] [] 0 0 (by decide)) u16 16) u92 92),bk113.1.2.1.1.2.1,bk113.1.2.1.1.2.1⟩,⟨Z3656,(zp false [29,51,53] [] 0 0 (by decide)),Z3656,Z3656⟩⟩⟩,⟨⟨⟨Z141,(zp true [11,31] [16] 1 0 (by decide)),Z141,Z141⟩,⟨(R u24 Z1111 24),(R (zp true [13,25,31] [] 0 0 (by decide)) u78 78),(R u24 Z1111 24),(R u24 Z1111 24)⟩,⟨(R u104 Z1981 104),(R (zp false [5,27] [40] 1 0 (by decide)) u92 92),(R u104 Z1981 104),(R u104 Z1981 104)⟩,⟨Z2779,(zp false [6,29,54] [] 0 0 (by decide)),Z2779,Z2779⟩⟩,⟨⟨Z328,(zp true [31,62] [16] 1 0 (by decide)),Z328,Z328⟩,⟨Z1314,(zp true [14,38,47] [] 0 0 (by decide)),Z1314,Z1314⟩,⟨Z2205,(zp false [18,24] [46] 0 1 (by decide)),Z2205,Z2205⟩,⟨Z3076,(R (zp false [15,20,53] [] 0 0 (by decide)) u16 16),Z3076,Z3076⟩⟩,⟨⟨Z559,(R (zp true [7,22,37] [] 0 0 (by decide)) u87 87),Z559,Z559⟩,⟨(R u93 Z1494 93),(R (R (R (zp true [22,38,61] [] 0 0 (by decide)) u62 62) u87 87) u126 126),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨bk109.1.2.1.2.1,(zp false [3,6,29] [] 0 0 (by decide)),bk109.1.2.1.2.1,bk109.1.2.1.2.1⟩,⟨Z3460,(R (zp false [20,24,27] [] 0 0 (by decide)) u92 92),Z3460,Z3460⟩⟩,⟨⟨Z828,(R (R (R (zp true [11,22,61] [] 0 0 (by decide)) u62 62) u87 87) u126 126),Z828,Z828⟩,⟨(R (R (R Z1673 u88 88) u92 92) u128 128),(R (R (zp true [31,37,61] [] 0 0 (by decide)) u62 62) u126 126),(R (R (R Z1673 u88 88) u92 92) u128 128),(R (R (R Z1673 u88 88) u92 92) u128 128)⟩,⟨bk113.1.2.1.2.2.2,(zp false [5,17,57] [] 0 0 (by decide)),bk113.1.2.1.2.2.2,bk113.1.2.1.2.2.2⟩,(zb 42 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.1,(zb 51 4 (by decide)),bk65.1.1.2.1.1,bk65.1.1.2.1.1⟩,⟨Z926,(zp true [11,31,59] [] 0 0 (by decide)),Z926,Z926⟩,⟨Z1777,(R (R (zp true [37,38,61] [] 0 0 (by decide)) u62 62) u126 126),Z1777,Z1777⟩,⟨bk113.2.1.1.1.2.1,(R (zp false [5,27,51] [] 0 0 (by decide)) u92 92),bk113.2.1.1.1.2.1,bk113.2.1.1.1.2.1⟩⟩,⟨⟨bk1.2.2.1.1.2.1,(R (zp true [13,47] [32] 0 1 (by decide)) u78 78),bk1.2.2.1.1.2.1,bk1.2.2.1.1.2.1⟩,⟨(R u24 Z1151 24),(R (zp true [13,37,47] [] 0 0 (by decide)) u78 78),(R u24 Z1151 24),(R u24 Z1151 24)⟩,⟨Z2035,(zp false [6,29] [40] 1 0 (by decide)),Z2035,Z2035⟩,⟨bk113.2.2.2.1.2.2,(zp false [9,20,24] [] 0 0 (by decide)),bk113.2.2.2.1.2.2,bk113.2.2.2.1.2.2⟩⟩,⟨⟨(R u104 Z388 104),(R (R (zp true [47,61] [32] 0 1 (by decide)) u62 62) u126 126),(R u104 Z388 104),(R u104 Z388 104)⟩,⟨Z1342,(zp true [21,26,38] [] 0 0 (by decide)),Z1342,Z1342⟩,⟨bk107.2.1.1.2.1.2,(zp false [20,57] [40] 1 0 (by decide)),bk107.2.1.1.2.1.2,bk107.2.1.1.2.1.2⟩,⟨Z3255,(zp false [17,18,29] [] 0 0 (by decide)),Z3255,Z3255⟩⟩,⟨⟨bk45.1.1.1.1.1,(R (R (zp true [7,31,61] [] 0 0 (by decide)) u62 62) u126 126),bk45.1.1.1.1.1,bk45.1.1.1.1.1⟩,⟨Z1531,(zp true [25,31,59] [] 0 0 (by decide)),Z1531,Z1531⟩,⟨(R u109 bk107.2.2.1.2.1.2 109),(zp false [3,29,51] [] 0 0 (by decide)),(R u109 bk107.2.2.1.2.1.2 109),(R u109 bk107.2.2.1.2.1.2 109)⟩,⟨Z3546,(zp false [20,53,57] [] 0 0 (by decide)),Z3546,Z3546⟩⟩⟩,⟨⟨⟨bk1.1.2.2.2.1.1,(zb 57 4 (by decide)),bk1.1.2.2.2.1.1,bk1.1.2.2.2.1.1⟩,⟨(R u84 Z1031 84),(R (R (zp true [13,14,22] [] 0 0 (by decide)) u78 78) u87 87),(R u84 Z1031 84),(R u84 Z1031 84)⟩,⟨(R Z1859 u40 40),(zp true [47,59,62] [] 0 0 (by decide)),(R Z1859 u40 40),(R Z1859 u40 40)⟩,⟨(R u120 (R u84 Z2673 84) 120),(zp false [6,9,17] [] 0 0 (by decide)),(R u120 (R u84 Z2673 84) 120),(R u120 (R u84 Z2673 84) 120)⟩⟩,⟨⟨Z261,(R (zp true [22,26] [32] 0 1 (by decide)) u87 87),Z261,Z261⟩,⟨(R u24 Z1204 24),(R (R (zp true [14,21,61] [] 0 0 (by decide)) u62 62) u126 126),(R u24 Z1204 24),(R u24 Z1204 24)⟩,⟨(R u120 (R u104 Z2091 104) 120),(R (zp false [15,18] [46] 0 1 (by decide)) u16 16),(R u120 (R u104 Z2091 104) 120),(R u120 (R u104 Z2091 104) 120)⟩,⟨Z2992,(R (zp false [9,27,53] [] 0 0 (by decide)) u92 92),Z2992,Z2992⟩⟩,⟨⟨Z475,(R (zp true [7,13,26] [] 0 0 (by decide)) u78 78),Z475,Z475⟩,⟨Z1365,(R (R (zp true [21,38,61] [] 0 0 (by decide)) u62 62) u126 126),Z1365,Z1365⟩,⟨bk107.2.1.2.1.1,(zp false [29,33] [40] 1 0 (by decide)),bk107.2.1.2.1.1,bk107.2.1.2.1.1⟩,⟨Z3326,(zp false [17,24,57] [] 0 0 (by decide)),Z3326,Z3326⟩⟩,⟨⟨(R Z746 u16 16),(R (R (zp true [7,61,62] [] 0 0 (by decide)) u62 62) u126 126),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1582,(R (R (zp true [25,61,62] [] 0 0 (by decide)) u62 62) u126 126),Z1582,Z1582⟩,⟨bk113.1.1.1.2.1,(zp false [5,9,24] [] 0 0 (by decide)),bk113.1.1.1.2.1,bk113.1.1.1.2.1⟩,⟨Z3602,(R (zp false [27,29,53] [] 0 0 (by decide)) u92 92),Z3602,Z3602⟩⟩⟩,⟨⟨⟨bk1.2.1.1.2.1.2,(zp true [7,26] [32] 0 1 (by decide)),bk1.2.1.1.2.1.2,bk1.2.1.1.2.1.2⟩,⟨(R u24 Z1097 24),(R (zp true [13,21,41] [] 0 0 (by decide)) u78 78),(R u24 Z1097 24),(R u24 Z1097 24)⟩,⟨bk109.1.2.1.1.1,(zp false [3,53] [46] 0 1 (by decide)),bk109.1.2.1.1.1,bk109.1.2.1.1.1⟩,⟨Z2731,(zp false [6,20,29] [] 0 0 (by decide)),Z2731,Z2731⟩⟩,⟨⟨(R Z295 u78 78),(zp true [26,47] [16] 1 0 (by decide)),(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R u93 Z1286 93),(R (R (zp true [14,26,61] [] 0 0 (by decide)) u62 62) u126 126),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2175,(zp false [17,24] [46] 0 1 (by decide)),Z2175,Z2175⟩,⟨bk107.2.2.1.2.2.2,(R (zp false [15,17,57] [] 0 0 (by decide)) u16 16),bk107.2.2.1.2.2.2,bk107.2.2.1.2.2.2⟩⟩,⟨⟨(R Z511 u78 78),(zp true [7,14,62] [] 0 0 (by decide)),(R Z511 u78 78),(R Z511 u78 78)⟩,⟨Z1417,(R (R (R (zp true [22,26,61] [] 0 0 (by decide)) u62 62) u87 87) u126 126),Z1417,Z1417⟩,⟨bk45.2.1.1.2.2.2,(zp false [3,5,9] [] 0 0 (by decide)),bk45.2.1.1.2.2.2,bk45.2.1.1.2.2.2⟩,⟨Z3418,(zp false [17,54,57] [] 0 0 (by decide)),Z3418,Z3418⟩⟩,⟨⟨Z810,(zp true [11,21,26] [] 0 0 (by decide)),Z810,Z810⟩,⟨Z1625,(R (R (zp true [26,47,61] [] 0 0 (by decide)) u62 62) u126 126),Z1625,Z1625⟩,⟨bk49.1.2.1.2.2.2,(R (zp false [5,15,51] [] 0 0 (by decide)) u16 16),bk49.1.2.1.2.2.2,bk49.1.2.1.2.2.2⟩,⟨Z3675,(zp false [29,54,57] [] 0 0 (by decide)),Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),(zp true [11,41] [16] 1 0 (by decide)),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z1127,(R (R (R (zp true [13,25,61] [] 0 0 (by decide)) u62 62) u78 78) u126 126),Z1127,Z1127⟩,⟨(R u104 Z1985 104),(zp false [5,29] [46] 0 1 (by decide)),(R u104 Z1985 104),(R u104 Z1985 104)⟩,⟨Z2807,(R (zp false [9,15,20] [] 0 0 (by decide)) u16 16),Z2807,Z2807⟩⟩,⟨⟨Z348,(zp true [35,47] [32] 0 1 (by decide)),Z348,Z348⟩,⟨Z1318,(R (R (zp true [14,41,61] [] 0 0 (by decide)) u62 62) u126 126),Z1318,Z1318⟩,⟨bk43.1.2.2.1.2.1,(zp false [18,53] [46] 0 1 (by decide)),bk43.1.2.2.1.2.1,bk43.1.2.2.1.2.1⟩,⟨(R (R Z3101 u92 92) u128 128),(R (zp false [15,24,57] [] 0 0 (by decide)) u16 16),(R (R Z3101 u92 92) u128 128),(R (R Z3101 u92 92) u128 128)⟩⟩,⟨⟨(R Z586 u16 16),(R (zp true [7,22,62] [] 0 0 (by decide)) u87 87),(R Z586 u16 16),(R Z586 u16 16)⟩,⟨(R u93 Z1499 93),(R (zp true [22,47,59] [] 0 0 (by decide)) u87 87),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨Z2329,(zp false [3,9,53] [] 0 0 (by decide)),Z2329,Z2329⟩,⟨Z3467,(zp false [20,24,53] [] 0 0 (by decide)),Z3467,Z3467⟩⟩,⟨⟨(R u49 bk1.1.2.2.2.2.2 49),(zp true [11,25,37] [] 0 0 (by decide)),(R u49 bk1.1.2.2.2.2.2 49),(R u49 bk1.1.2.2.2.2.2 49)⟩,⟨(R (R (R Z1677 u88 88) u92 92) u128 128),(R (R (zp true [31,38,61] [] 0 0 (by decide)) u62 62) u126 126),(R (R (R Z1677 u88 88) u92 92) u128 128),(R (R (R Z1677 u88 88) u92 92) u128 128)⟩,⟨bk113.1.2.2.1.2.2,(R (zp false [5,20,27] [] 0 0 (by decide)) u92 92),bk113.1.2.2.1.2.2,bk113.1.2.2.1.2.2⟩,(zb 44 0 (by decide))⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (splice4 (n:=217) (p:=part0) (a:=tab0) (depth:=6) (init4 good) check0) part1 check1)
