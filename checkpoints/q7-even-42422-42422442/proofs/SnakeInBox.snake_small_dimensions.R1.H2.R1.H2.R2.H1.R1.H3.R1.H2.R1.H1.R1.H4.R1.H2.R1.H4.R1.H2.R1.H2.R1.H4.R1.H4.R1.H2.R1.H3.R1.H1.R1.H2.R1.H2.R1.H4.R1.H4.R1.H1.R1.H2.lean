import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H4_R1_H4_R1_H1_R1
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
private def s27436 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 927851485340483656) (lf 90119) (lf 90119)) (node (lf 1089971177395601554) (lf 1144046255204073518) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 1777815) (lf 6272532573176966791180) (lf 1777815) (lf 1777815)) (lf 2056381)) (node (node (lf 109962438189188) (lf 131948911902744) (lf 109962438189188) (lf 109962438189188)) (node (lf 4094124077) (lf 918844280247222336) (lf 4094124077) (lf 4094124077)) (node (lf 8929278100447367282850) (lf 7674728318260832927758) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3375413)) (node (node (lf 1261056275853262868) (lf 837761893560336424) (lf 1261056275853262868) (lf 1261056275853262868)) (node (lf 99135754527523827993837576) (lf 1117009263874277460) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 1925291) (lf 6936777503711955402790) (lf 1925291) (lf 1925291)) (lf 3187075)) (node (node (lf 128105521160329) (lf 1144008871808335916) (lf 128105521160329) (lf 128105521160329)) (node (lf 1071971074416656582) (lf 5239505895649074839560) (lf 1071971074416656582) (lf 1071971074416656582)) (node (lf 16846315699) (lf 1153055656971763762) (lf 16846315699) (lf 16846315699)) (lf 10939531310))) (node (node (node (lf 7158066364012550996100) (lf 1117004870861127756) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 11437260579116744491030) (lf 1144014369366474806) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 8120901705) (lf 7674611223571009454092) (lf 8120901705) (lf 8120901705)) (lf 1153061709118619886)) (node (node (lf 9887797121270128132100) (lf 102261024309272) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 69823216705583) (lf 1144027563506122816) (lf 69823216705583) (lf 69823216705583)) (node (lf 15369543845) (lf 140749300727828) (lf 15369543845) (lf 15369543845)) (lf 3547567)) (node (node (lf 417827) (lf 900812289283194920) (lf 417827) (lf 417827)) (node (lf 128107668906121) (lf 116010289053710) (lf 128107668906121) (lf 128107668906121)) (node (lf 15369609389) (lf 1153019372550635562) (lf 15369609389) (lf 15369609389)) (lf 4295254040)) (node (node (lf 8633913990596238000266) (lf 9371900847131911159852) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 53331750395977) (lf 8559928836122088685576) (lf 53331750395977) (lf 53331750395977)) (node (lf 8523800631) (lf 7674728343549600366652) (lf 8523800631) (lf 8523800631)) (lf 100066497658934))) (node (node (node (lf 11074183301) (lf 136350381572192) (lf 11074183301) (lf 11074183301)) (node (lf 9076653869361651826838) (lf 1144014369366736950) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 2056403) (lf 7010609501709550452748) (lf 2056403) (lf 2056403)) (lf 3514795)) (node (node (lf 5435940873) (lf 1117002666804314136) (lf 5435940873) (lf 5435940873)) (node (lf 1630403) (lf 927851480844189768) (lf 1630403) (lf 1630403)) (node (lf 66528037642343) (lf 1153012775078117412) (lf 66528037642343) (lf 66528037642343)) (lf 3359067)) (node (node (lf 88859811120685952419553314) (lf 837764092583591980) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 1679437) (lf 950362886877184042) (lf 1679437) (lf 1679437)) (node (lf 140203773485263) (lf 104465954111550) (lf 140203773485263) (lf 140203773485263)) (lf 139651063988248)) (node (node (lf 12685025453) (lf 927843783054671918) (lf 12685025453) (lf 12685025453)) (node (lf 131955422773452) (lf 1153014972222357512) (lf 131955422773452) (lf 131955422773452)) (node (lf 1693419988130267224) (lf 8781695128555888640080) (lf 1693419988130267224) (lf 1693419988130267224)) (lf 927848738104918074))) (node (node (node (lf 7305658333200028598407) (lf 837764092583575576) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 94905178124558541550665770) (lf 9371846811632964010042) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 876647) (lf 8560054940210190172174) (lf 876647) (lf 876647)) (lf 3473689)) (node (node (lf 5704458261) (lf 139646433230872) (lf 5704458261) (lf 5704458261)) (node (lf 8412670172895966150788) (lf 9371873843126332932172) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 128108608430249) (lf 936849888569327652) (lf 128108608430249) (lf 128108608430249)) (lf 3162479)) (node (node (lf 101716168335525) (lf 9371765739143089799212) (lf 101716168335525) (lf 101716168335525)) (node (lf 936861435992506508) (lf 114361557999696) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 16175194289) (lf 140750643134532) (lf 16175194289) (lf 16175194289)) (lf 94568939520044)) (node (node (lf 132503030833321) (lf 109957605818414) (lf 132503030833321) (lf 132503030833321)) (node (lf 134704470204565) (lf 7231970428395444469768) (lf 134704470204565) (lf 134704470204565)) (lf 9445854496202495295672) (lf 113262784528448)))) (node (node (node (node (lf 1204357) (lf 109964249792584) (lf 1204357) (lf 1204357)) (node (lf 4094058517) (lf 7600896327959819272246) (lf 4094058517) (lf 4094058517)) (node (lf 2023623) (lf 7010402336126691033100) (lf 2023623) (lf 2023623)) (lf 2007229)) (node (node (lf 2885804043) (lf 900819985864507416) (lf 2885804043) (lf 2885804043)) (node (lf 12685107373) (lf 1080973869248479296) (lf 12685107373) (lf 12685107373)) (node (lf 7852564549) (lf 792723704303091732) (lf 7852564549) (lf 7852564549)) (lf 3359035)) (node (node (lf 1220749) (lf 92365419561000) (lf 1220749) (lf 1220749)) (node (lf 128106595147973) (lf 1144046255204073568) (lf 128106595147973) (lf 128106595147973)) (node (lf 16846250155) (lf 8781587019075087368230) (lf 16846250155) (lf 16846250155)) (lf 3383707)) (node (node (lf 8560118009301034107016) (lf 7822338316140471222316) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 1071970524325265550) (lf 6936606350433440595976) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 7852679253) (lf 140750106329148) (lf 7852679253) (lf 7852679253)) (lf 136352529055790))) (node (node (node (lf 4630585349) (lf 113262784675918) (lf 4630585349) (lf 4630585349)) (node (lf 105015777091763) (lf 9371846809433940754486) (lf 105015777091763) (lf 105015777091763)) (node (lf 16711885013) (lf 846773496364630028) (lf 16711885013) (lf 16711885013)) (lf 1148555360443678910)) (node (node (lf 13758472325) (lf 109955995140120) (lf 13758472325) (lf 13758472325)) (node (lf 17114325179) (lf 131948912312384) (lf 17114325179) (lf 17114325179)) (node (lf 7449927719) (lf 1153019371074240532) (lf 7449927719) (lf 7449927719)) (lf 3293509)) (node (node (lf 1466531) (lf 7600959370658021179432) (lf 1466531) (lf 1466531)) (node (lf 8560262138234951729288) (lf 950362885400789012) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 62129856929839) (lf 1153024870108856362) (lf 62129856929839) (lf 62129856929839)) (lf 109962102112280)) (node (node (lf 24741897609229) (lf 9372026947921477763116) (lf 24741897609229) (lf 24741897609229)) (node (lf 6510223437) (lf 792723703497785352) (lf 6510223437) (lf 6510223437)) (node (lf 16712130743) (lf 8781587031169715273788) (lf 16712130743) (lf 16712130743)) (lf 1080971125167358006))) (node (node (node (lf 2617319431) (lf 1117024659922944112) (lf 2617319431) (lf 2617319431)) (node (lf 136351858475176) (lf 918836583665762362) (lf 136351858475176) (lf 136351858475176)) (node (lf 6510321741) (lf 1153029266142167052) (lf 6510321741) (lf 6510321741)) (lf 3244301)) (node (node (lf 149538950201352) (lf 112156629106712) (lf 149538950201352) (lf 149538950201352)) (node (lf 97926681079912863791333380) (lf 954873078608461896) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 62129453998121) (lf 1153014974101405732) (lf 62129453998121) (lf 62129453998121)) (lf 3440993)) (node (node (lf 100616656707719) (lf 1080958476085477420) (lf 100616656707719) (lf 100616656707719)) (node (lf 12249052440094493458444) (lf 1098994318964588586) (lf 12249052440094493458444) (lf 12249052440094493458444)) (node (lf 1080995317913796814) (lf 17181376688) (lf 1080995317913796814) (lf 1080995317913796814)) (lf 878304193193394216)) (node (node (lf 34637770743847) (lf 1116994970222805038) (lf 34637770743847) (lf 34637770743847)) (node (lf 679955) (lf 882802293115224072) (lf 679955) (lf 679955)) (node (lf 136905775456441) (lf 1153052362060709992) (lf 136905775456441) (lf 136905775456441)) (lf 107214866743354))) (node (node (node (lf 2751668233) (lf 954857684640038936) (lf 2751668233) (lf 2751668233)) (node (lf 103916399648939) (lf 9150503897146556252218) (lf 103916399648939) (lf 103916399648939)) (node (lf 1990885) (lf 882802293517877262) (lf 1990885) (lf 1990885)) (lf 3195173)) (node (node (lf 1237015) (lf 6715389554328785485864) (lf 1237015) (lf 1237015)) (node (lf 13893181639) (lf 9371900864724097204300) (lf 13893181639) (lf 13893181639)) (node (lf 136905372803241) (lf 9002857874867945439268) (lf 136905372803241) (lf 136905372803241)) (lf 3375473)) (node (node (lf 128104984289447) (lf 7822257251347178405932) (lf 128104984289447) (lf 128104984289447)) (node (lf 100949364644900102929465358) (lf 950373883201585212) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 17248952553) (lf 140753059053672) (lf 17248952553) (lf 17248952553)) (lf 1144021519279570988)) (node (node (lf 16107577516) (lf 927853678659469358) (lf 16107577516) (lf 16107577516)) (node (lf 1098995421161226388) (lf 1153024867827154952) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 2089211) (lf 10939531328)))) (node (node (node (node (lf 1204359) (lf 1144024269602144328) (lf 1204359) (lf 1204359)) (node (lf 7852154901) (lf 9371783759039157452854) (lf 7852154901) (lf 7852154901)) (node (lf 1777753) (lf 792723703766220812) (lf 1777753) (lf 1777753)) (lf 14093884496544902398014)) (node (node (lf 11476787339) (lf 1080963973643681816) (lf 11476787339) (lf 11476787339)) (node (lf 35738356244535) (lf 954875276826345536) (lf 35738356244535) (lf 35738356244535)) (node (lf 16443580645) (lf 9002749779680795328532) (lf 16443580645) (lf 16443580645)) (lf 3277117)) (node (node (lf 12617678988) (lf 7822239234749645635624) (lf 12617678988) (lf 12617678988)) (node (lf 128106595147913) (lf 950362884595482632) (lf 128106595147913) (lf 128106595147913)) (node (lf 1925293) (lf 846773498377895978) (lf 1925293) (lf 1925293)) (lf 3539327)) (node (node (lf 90068884532267570048622626) (lf 9371864818334892130348) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 62127843434573) (lf 8781280757807751200776) (lf 62127843434573) (lf 62127843434573)) (node (lf 16712114405) (lf 140750643200068) (lf 16712114405) (lf 16712114405)) (lf 878304194132918326))) (node (node (node (lf 4630814725) (lf 116561319559252) (lf 4630814725) (lf 4630814725)) (node (lf 135802505339063) (lf 9150503894947532996662) (lf 135802505339063) (lf 135802505339063)) (node (lf 1007709) (lf 1071953477733564428) (lf 1007709) (lf 1007709)) (lf 17249018097)) (node (node (lf 3154239499) (lf 6442975256) (lf 3154239499) (lf 3154239499)) (node (lf 175926223028284) (lf 1144046255204073536) (lf 175926223028284) (lf 175926223028284)) (node (lf 15638257831) (lf 140749837598740) (lf 15638257831) (lf 15638257831)) (lf 3457353)) (node (node (lf 774711505958748292) (lf 8855355982071061905448) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 5302231115) (lf 950357388916310052) (lf 5302231115) (lf 5302231115)) (node (lf 62129856700463) (lf 8560226092389193351210) (lf 62129856700463) (lf 62129856700463)) (lf 10939531288)) (node (node (lf 11879686315) (lf 900819985864507438) (lf 11879686315) (lf 11879686315)) (node (lf 7583965257) (lf 6272640657369000624136) (lf 7583965257) (lf 7583965257)) (node (lf 17114783927) (lf 1153055657642852412) (lf 17114783927) (lf 17114783927)) (lf 1144021519950659638))) (node (node (node (lf 10134560903) (lf 1144050655733727352) (lf 10134560903) (lf 10134560903)) (node (lf 1531963) (lf 1080966172667019322) (lf 1531963) (lf 1531963)) (node (lf 1040479) (lf 1153055654421626892) (lf 1040479) (lf 1040479)) (lf 3440913)) (node (node (lf 10134659219) (lf 113256140750872) (lf 10134659219) (lf 10134659219)) (node (lf 125907840344261) (lf 1117002666804510792) (lf 125907840344261) (lf 125907840344261)) (node (lf 108807456308923179341512744) (lf 1044931881579905060) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (lf 3539297)) (node (node (lf 1035920284480454790) (lf 819749694476828716) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 114912724082829) (lf 116011228856382) (lf 114912724082829) (lf 114912724082829)) (node (lf 62129856913489) (lf 1044938479454978108) (lf 62129856913489) (lf 62129856913489)) (lf 92369916264488)) (node (node (lf 61026049810447) (lf 113254932676654) (lf 61026049810447) (lf 61026049810447)) (node (lf 1728659) (lf 6936777487219280986120) (lf 1728659) (lf 1728659)) (lf 141303956185305) (lf 1116999922454822970))) (node (node (node (lf 79791760605869319544422404) (lf 1144008871808172056) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 855787295844221098) (lf 954865382027067450) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 1892547) (lf 140749300678670) (lf 1892547) (lf 1892547)) (lf 3326245)) (node (node (lf 3691175943) (lf 7527046293573482151976) (lf 3691175943) (lf 3691175943)) (node (lf 13893165191) (lf 9150666036628746534988) (lf 13893165191) (lf 13893165191)) (node (lf 9150666052579048063144) (lf 1153035864822644772) (lf 9150666052579048063144) (lf 9150666052579048063144)) (lf 3252619)) (node (node (lf 97318121808009) (lf 9371783753541599313964) (lf 97318121808009) (lf 97318121808009)) (node (lf 131405666967755) (lf 950373883335802942) (lf 131405666967755) (lf 131405666967755)) (node (lf 17248952497) (lf 1098979476094484530) (lf 17248952497) (lf 17248952497)) (lf 107214866432046)) (node (node (lf 3959873587) (lf 1117004865827602478) (lf 3959873587) (lf 3959873587)) (node (lf 778263) (lf 7674728314962298044424) (lf 778263) (lf 778263)) (lf 17114816755) (lf 131954482479168)))) (node (node (node (node (lf 1335435) (lf 112161125564492) (lf 1335435) (lf 1335435)) (node (lf 7852040213) (lf 954863182198341686) (lf 7852040213) (lf 7852040213)) (node (lf 5973385241) (lf 792724803277864972) (lf 5973385241) (lf 5973385241)) (lf 141304358985975)) (node (node (lf 1155085) (lf 900822184887795736) (lf 1155085) (lf 1155085)) (node (lf 69823350956087) (lf 1144026463994478656) (lf 69823350956087) (lf 69823350956087)) (node (lf 1876165) (lf 6567806583544469602324) (lf 1876165) (lf 1876165)) (lf 3440961)) (node (node (lf 12751913102) (lf 837761893963087912) (lf 12751913102) (lf 12751913102)) (node (lf 128107668906181) (lf 950352989259120652) (lf 128107668906181) (lf 128107668906181)) (node (lf 1974445) (lf 140749300908074) (lf 1974445) (lf 1974445)) (lf 13086605336)) (node (node (lf 129205167038635) (lf 9150512896649229615148) (lf 129205167038635) (lf 129205167038635)) (node (lf 5436465225) (lf 792711608869699592) (lf 5436465225) (lf 5436465225)) (node (lf 1117027414004498644) (lf 140753059119208) (lf 1117027414004498644) (lf 1117027414004498644)) (lf 918834390481076278))) (node (node (node (lf 13221568645) (lf 1144030864524427348) (lf 13221568645) (lf 13221568645)) (node (lf 7010591510958326464662) (lf 954863183003811894) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1007691) (lf 1153019370537369612) (lf 1007691) (lf 1007691)) (lf 3227907)) (node (node (lf 13892706439) (lf 918844280247222296) (lf 13892706439) (lf 13892706439)) (node (lf 21475369020) (lf 8855355999663247949896) (lf 21475369020) (lf 21475369020)) (node (lf 16577781927) (lf 1153049057888632852) (lf 16577781927) (lf 16577781927)) (lf 3490127)) (node (node (lf 1026915284114751620) (lf 1144006672785342504) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 13758980235) (lf 950362886608748582) (lf 13758980235) (lf 13758980235)) (node (lf 132507192090831) (lf 1153055656434892842) (lf 132507192090831) (lf 132507192090831)) (lf 131954482479128)) (node (node (lf 11611234445) (lf 1144014369366392878) (lf 11611234445) (lf 11611234445)) (node (lf 132505178595529) (lf 792727002032717832) (lf 132505178595529) (lf 132505178595529)) (node (lf 13872496543863466164312) (lf 8781587032269226901566) (lf 13872496543863466164312) (lf 13872496543863466164312)) (lf 900822190994817082))) (node (node (node (lf 11208351879) (lf 92365419511832) (lf 11208351879) (lf 11208351879)) (node (lf 33539064487963) (lf 7822320309438543102010) (lf 33539064487963) (lf 33539064487963)) (node (lf 1585320401457348688) (lf 8781388847497343172622) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 3424531)) (node (node (lf 1220629) (lf 1080980466318344216) (lf 1220629) (lf 1220629)) (node (lf 8412670172896167502018) (lf 9372062992111659581512) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 136905372803303) (lf 6936777502612443775012) (lf 136905372803303) (lf 136905372803303)) (lf 3211625)) (node (node (lf 57727112241189) (lf 7822239236948668891180) (lf 57727112241189) (lf 57727112241189)) (node (lf 14027432133) (lf 17181597872) (lf 14027432133) (lf 14027432133)) (node (lf 202317723664464) (lf 936853187909517374) (lf 202317723664464) (lf 202317723664464)) (lf 107213926957100)) (node (node (lf 11142112669538808283150) (lf 136347495432238) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 102762089264516544363790356) (lf 1044936277747367944) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 9445854497302812360888) (lf 109964249595968))) (node (node (node (lf 109960357789828) (lf 109955994992664) (lf 109960357789828) (lf 109960357789828)) (node (lf 1126004372998078634) (lf 1144016568389992506) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 1925283) (lf 936849887092932622) (lf 1925283) (lf 1925283)) (lf 3162411)) (node (node (lf 1499287) (lf 8855211866882985787432) (lf 1499287) (lf 1499287)) (node (lf 57729259970569) (lf 1117005965339394126) (lf 57729259970569) (lf 57729259970569)) (node (lf 7449960491) (lf 846773498109460518) (lf 7449960491) (lf 7449960491)) (lf 3449251)) (node (node (lf 128104447385737) (lf 954857684640202796) (lf 128104447385737) (lf 128104447385737)) (node (lf 131405532717255) (lf 140751447679056) (lf 131405532717255) (lf 131405532717255)) (node (lf 141303419117745) (lf 9002857882564526833714) (lf 141303419117745) (lf 141303419117745)) (lf 112161125400622)) (node (node (lf 133602945163411) (lf 131948912312366) (lf 133602945163411) (lf 133602945163411)) (node (lf 103367511432038938879508502) (lf 9002947931467330224136) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (lf 16846250171) (lf 136352529055808))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 927851487487967304) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1089973376418857106) (lf 837769590544482358) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 1728711) (lf 792711609138135052) (lf 1728711) (lf 1728711)) (lf 2105589)) (node (node (lf 1138699) (lf 139646432821272) (lf 1138699) (lf 1138699)) (node (lf 4362575917) (lf 927851479636181056) (lf 4362575917) (lf 4362575917)) (node (lf 7852597349) (lf 8781587005880947834894) (lf 7852597349) (lf 7852597349)) (lf 3359031)) (node (node (lf 1261056275853262856) (lf 92363272077352) (lf 1261056275853262856) (lf 1261056275853262856)) (node (lf 99135754527527676485877768) (lf 1144030862041153620) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 16846282987) (lf 936849888703545382) (lf 16846282987) (lf 16846282987)) (lf 3219847)) (node (node (lf 8560118009301034123428) (lf 7822320301741961707564) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 936862535504150670) (lf 6272523563778688778248) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 9224480056519836713138) (lf 855787295641944124) (lf 9224480056519836713138) (lf 9224480056519836713138)) (lf 13087014958))) (node (node (node (lf 1089541) (lf 1144026466477916236) (lf 1089541) (lf 1089541)) (node (lf 11437512784544503578662) (lf 7600959378354602573878) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 5973286937) (lf 8560054939110678544396) (lf 5973286937) (lf 5973286937)) (lf 1153061709118619838)) (node (node (lf 11610988683) (lf 1080966172666970136) (lf 11610988683) (lf 11610988683)) (node (lf 69823216672815) (lf 116554675683392) (lf 69823216672815) (lf 69823216672815)) (node (lf 1892455) (lf 828760197903564820) (lf 1892455) (lf 1892455)) (lf 3178821)) (node (node (lf 1351843) (lf 92365419708456) (lf 1351843) (lf 1351843)) (node (lf 8560262142083443769540) (lf 950349691261059092) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 1679533) (lf 846777896424407082) (lf 1679533) (lf 1679533)) (lf 10939269144)) (node (node (lf 1053944578863022218) (lf 1080958476085887020) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 62127843418185) (lf 8781289765007005958152) (lf 62127843418185) (lf 62127843418185)) (node (lf 16712130803) (lf 8560172059089269456956) (lf 16712130803) (lf 16712130803)) (lf 100062001127478))) (node (node (node (lf 13221666949) (lf 136352529055840) (lf 13221666949) (lf 13221666949)) (node (lf 9076653868811560468630) (lf 9150666024534118629430) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 2056395) (lf 7674692288364302270476) (lf 2056395) (lf 2056395)) (lf 3547567)) (node (node (lf 5435924489) (lf 1144024264971190296) (lf 5435924489) (lf 5435924489)) (node (lf 1663171) (lf 8855365006862502707272) (lf 1663171) (lf 1663171)) (node (lf 66528037642341) (lf 792727003911766052) (lf 66528037642341) (lf 66528037642341)) (lf 3318163)) (node (node (lf 88859811084653856798556166) (lf 94562295332908) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 44535388872717) (lf 950367284923760682) (lf 44535388872717) (lf 44535388872717)) (node (lf 140203773452495) (lf 114361558761552) (lf 140203773452495) (lf 140203773452495)) (lf 774711505823563816)) (node (node (lf 11879686285) (lf 954865381221548078) (lf 11879686285) (lf 11879686285)) (node (lf 131955422773448) (lf 101166882029576) (lf 131955422773448) (lf 131955422773448)) (node (lf 141303956300021) (lf 1153049061915164752) (lf 141303956300021) (lf 141303956300021)) (lf 954865386523361338))) (node (node (node (lf 1122313) (lf 94562295316504) (lf 1122313) (lf 1122313)) (node (lf 94905178124558541550665754) (lf 7822338323837052616762) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 106994141370981130044981282) (lf 8781415869095107444750) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3490073)) (node (node (lf 14295408787) (lf 1117024657037197336) (lf 14295408787) (lf 14295408787)) (node (lf 1630279) (lf 954875277631717452) (lf 1630279) (lf 1630279)) (node (lf 136904835899561) (lf 1098979475154960420) (lf 136904835899561) (lf 136904835899561)) (lf 3244399)) (node (node (lf 92919941079177) (lf 837764092986343468) (lf 92919941079177) (lf 92919941079177)) (node (lf 61028331806735) (lf 116012436881488) (lf 61028331806735) (lf 61028331806735)) (node (lf 141303419363537) (lf 1044949474571255888) (lf 141303419363537) (lf 141303419363537)) (lf 107213927219244)) (node (node (lf 11879678120) (lf 1080973869248479278) (lf 11879678120) (lf 11879678120)) (node (lf 1098997070630109380) (lf 7674692286165279014920) (lf 1098997070630109380) (lf 1098997070630109380)) (lf 2056315) (lf 116559171977280)))) (node (node (node (node (lf 1335429) (lf 1080973874818842696) (lf 1335429) (lf 1335429)) (node (lf 7852236851) (lf 837769592691966006) (lf 7852236851) (lf 7852236851)) (node (lf 1630359) (lf 8559928838321111941132) (lf 1630359) (lf 1630359)) (lf 140754267570364)) (node (node (lf 9597722763) (lf 918834384642424856) (lf 9597722763) (lf 9597722763)) (node (lf 1548475) (lf 1117002666804314176) (lf 1548475) (lf 1548475)) (node (lf 7852564517) (lf 6567779561946705330196) (lf 7852564517) (lf 7852564517)) (lf 3391803)) (node (node (lf 1548437) (lf 1080956277062221864) (lf 1548437) (lf 1548437)) (node (lf 110514274869385) (lf 1144050653250650208) (lf 110514274869385) (lf 110514274869385)) (node (lf 15772246187) (lf 1153049059096592422) (lf 15772246187) (lf 15772246187)) (lf 3441023)) (node (node (lf 1400875) (lf 918828888426643500) (lf 1400875) (lf 1400875)) (node (lf 1712209) (lf 7010393326728413020168) (lf 1712209) (lf 1712209)) (node (lf 8121131093) (lf 1044939579503476798) (lf 8121131093) (lf 8121131093)) (lf 139648916504622))) (node (node (node (lf 2483134469) (lf 1117005970372755534) (lf 2483134469) (lf 2483134469)) (node (lf 101717107957927) (lf 7822338321638029361206) (lf 101717107957927) (lf 101717107957927)) (node (lf 16711885001) (lf 882802293383659532) (lf 16711885001) (lf 16711885001)) (lf 17249067257)) (node (node (lf 13758734477) (lf 112155286831128) (lf 13758734477) (lf 13758734477)) (node (lf 17114325175) (lf 136347495694400) (lf 17114325175) (lf 17114325175)) (node (lf 16040927463) (lf 846777894948012052) (lf 16040927463) (lf 16040927463)) (lf 3342661)) (node (node (lf 1351717) (lf 900812290893873192) (lf 1351717) (lf 1351717)) (node (lf 8560262142083443769480) (lf 140751649538068) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 62129856897071) (lf 1153025969620500522) (lf 62129856897071) (lf 62129856897071)) (lf 112161125400600)) (node (node (lf 33538124898317) (lf 9372062976718496792620) (lf 33538124898317) (lf 33538124898317)) (node (lf 7583965261) (lf 828752500516749320) (lf 7583965261) (lf 7583965261)) (node (lf 17114783987) (lf 1153035866433257532) (lf 17114783987) (lf 17114783987)) (lf 1116992774085738550))) (node (node (node (lf 4764803079) (lf 1117024662070427760) (lf 4764803079) (lf 4764803079)) (node (lf 16644513974) (lf 927843783054721082) (lf 16644513974) (lf 16644513974)) (node (lf 6241820749) (lf 8781587004781436207116) (lf 6241820749) (lf 6241820749)) (lf 3293453)) (node (node (lf 149538950184968) (lf 1080976068271767576) (lf 149538950184968) (lf 149538950184968)) (node (lf 97926681115941660810297348) (lf 8855392028460266979400) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 66527500509225) (lf 101166882258980) (lf 66527500509225) (lf 66527500509225)) (lf 3473761)) (node (node (lf 127005875314855) (lf 1116987273641312300) (lf 127005875314855) (lf 127005875314855)) (node (lf 12249052440094493409292) (lf 140751649718314) (lf 12249052440094493409292) (lf 12249052440094493409292)) (node (lf 1144046262788374734) (lf 855787295105073212) (lf 1144046262788374734) (lf 1144046262788374734)) (lf 92369916002344)) (node (node (lf 25841409253391) (lf 1144016568389681198) (lf 25841409253391) (lf 25841409253391)) (node (lf 1745107) (lf 936845488643768328) (lf 1745107) (lf 1745107)) (node (lf 141303956283625) (lf 1153055660595642472) (lf 141303956283625) (lf 141303956283625)) (lf 1080966176089964602))) (node (node (node (lf 4899151881) (lf 94564442800152) (lf 4899151881) (lf 4899151881)) (node (lf 105015911276715) (lf 9371864826031473524794) (lf 105015911276715) (lf 105015911276715)) (node (lf 1876163) (lf 936845489046421518) (lf 1876163) (lf 1876163)) (lf 3227941)) (node (node (lf 1677910035) (lf 6862963506918730334248) (lf 1677910035) (lf 1677910035)) (node (lf 15503794375) (lf 1080976068271931468) (lf 15503794375) (lf 15503794375)) (node (lf 132506789159081) (lf 1153024869706203172) (lf 132506789159081) (lf 132506789159081)) (lf 3457393)) (node (node (lf 101716168335497) (lf 837764095133827116) (lf 101716168335497) (lf 101716168335497)) (node (lf 100949364644900102929432590) (lf 1044951124644003900) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 16175145169) (lf 140753461706862) (lf 16175145169) (lf 16175145169)) (lf 100066497314862)) (node (node (lf 16107577512) (lf 954875276826345518) (lf 16107577512) (lf 16107577512)) (node (lf 729159) (lf 7231979435594699227144) (lf 729159) (lf 729159)) (lf 2056435) (lf 6442999872)))) (node (node (node (node (lf 1335431) (lf 927853686511222860) (lf 1335431) (lf 1335431)) (node (lf 4093943829) (lf 900819985864589366) (lf 4093943829) (lf 4093943829)) (node (lf 6510288981) (lf 828752500785184780) (lf 6510288981) (lf 6510288981)) (lf 14093884496544365527102)) (node (node (lf 13624270987) (lf 1116992771199516696) (lf 13624270987) (lf 13624270987)) (node (lf 35738356244527) (lf 112156629106752) (lf 35738356244527) (lf 35738356244527)) (node (lf 15638241477) (lf 1153011674492731412) (lf 15638241477) (lf 15638241477)) (lf 3350935)) (node (node (lf 1237135) (lf 819747497601056808) (lf 1237135) (lf 1237135)) (node (lf 119311039013061) (lf 950363984107126792) (lf 119311039013061) (lf 119311039013061)) (node (lf 1974501) (lf 855780697632653354) (lf 1974501) (lf 1974501)) (lf 92369915805720)) (node (node (lf 90068884478223274941366282) (lf 7822347323339725979692) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 5436465229) (lf 6051171642093026263048) (lf 5436465229) (lf 5436465229)) (node (lf 16712114389) (lf 1044949475108126800) (lf 16712114389) (lf 16712114389)) (lf 100066497396790))) (node (node (node (lf 9463472261) (lf 1080980469741125716) (lf 9463472261) (lf 9463472261)) (node (lf 101717107859607) (lf 9371864823832450269238) (lf 101717107859607) (lf 101717107859607)) (node (lf 761883) (lf 1098975075497836556) (lf 761883) (lf 761883)) (lf 141304291852528)) (node (node (lf 3154239495) (lf 131948912050200) (lf 3154239495) (lf 3154239495)) (node (lf 175926223028284) (lf 1144050653250650176) (lf 175926223028284) (lf 175926223028284)) (node (lf 16577847527) (lf 9002857866071852417044) (lf 16577847527) (lf 16577847527)) (lf 3391821)) (node (node (lf 1026915284316102818) (lf 927833888658145320) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 7181279307) (lf 950362886474530852) (lf 7181279307) (lf 7181279307)) (node (lf 69826438094895) (lf 8781587021274110623786) (lf 69826438094895) (lf 69826438094895)) (lf 6442999832)) (node (node (lf 95119232770189) (lf 918834384642424878) (lf 95119232770189) (lf 95119232770189)) (node (lf 7584096337) (lf 792724803009429512) (lf 7584096337) (lf 7584096337)) (node (lf 16577781943) (lf 7674728344649111994430) (lf 16577781943) (lf 16577781943)) (lf 102258876825635))) (node (node (node (lf 11208302727) (lf 1144050657881211000) (lf 11208302727) (lf 11208302727)) (node (lf 34638710399027) (lf 1116994970222854202) (lf 34638710399027) (lf 34638710399027)) (node (lf 12986944728738600517712) (lf 6567707501054132387854) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3457297)) (node (node (lf 12013707411) (lf 1080977167783411736) (lf 12013707411) (lf 12013707411)) (node (lf 125908377215173) (lf 1144024264971386952) (lf 125908377215173) (lf 125908377215173)) (node (lf 108807751456828358694338600) (lf 1098975077108449316) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (lf 3228003)) (node (node (lf 1035927981061849222) (lf 7379517379178834346028) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 13758980293) (lf 116012436815952) (lf 13758980293) (lf 13758980293)) (node (lf 1657386792662138960) (lf 1071960077219250236) (lf 1657386792662138960) (lf 1657386792662138960)) (lf 107213926809644)) (node (node (lf 34637770711055) (lf 116553870213166) (lf 34637770711055) (lf 34637770711055)) (node (lf 1744981) (lf 7674647250169005228040) (lf 1744981) (lf 1744981)) (lf 141303956185273) (lf 1144016570873266234))) (node (node (node (lf 110512261111943) (lf 100059182383128) (lf 110512261111943) (lf 110512261111943)) (node (lf 1126004373065261234) (lf 9371900854828492554298) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 1892515) (lf 6936777490517815869454) (lf 1892515) (lf 1892515)) (lf 3162407)) (node (node (lf 1237139) (lf 7600833269868454576168) (lf 1237139) (lf 1237139)) (node (lf 1646665) (lf 9372026965513663807564) (lf 1646665) (lf 1646665)) (node (lf 8855486620552901755048) (lf 1153049058962374692) (lf 8855486620552901755048) (lf 8855486620552901755048)) (lf 3375481)) (node (node (lf 128104984289445) (lf 900814488306450476) (lf 128104984289445) (lf 128104984289445)) (node (lf 114912858300559) (lf 140751649882174) (lf 114912858300559) (lf 114912858300559)) (node (lf 16174948529) (lf 140749837844530) (lf 16174948529) (lf 16174948529)) (lf 10939269166)) (node (node (lf 32439284424723) (lf 1144026463994478638) (lf 32439284424723) (lf 32439284424723)) (node (lf 974919) (lf 1153029265873731592) (lf 974919) (lf 974919)) (lf 17114816747) (lf 136347495432227)))) (node (node (node (node (lf 1597579) (lf 112163273048140) (lf 1597579) (lf 1597579)) (node (lf 1387172460931465252) (lf 100062001102902) (lf 1387172460931465252) (lf 1387172460931465252)) (node (lf 6510288969) (lf 8560036924712169029644) (lf 6510288969) (lf 6510288969)) (lf 141304358985967)) (node (node (lf 5167489035) (lf 918836583665713176) (lf 5167489035) (lf 5167489035)) (node (lf 69823350956079) (lf 113256140750912) (lf 69823350956079) (lf 69823350956079)) (node (lf 1876133) (lf 1153014973027663892) (lf 1876133) (lf 1876133)) (lf 3473729)) (node (node (lf 303139) (lf 837761896110571560) (lf 303139) (lf 303139)) (node (lf 128106595131529) (lf 116010289037324) (lf 128106595131529) (lf 128106595131529)) (node (lf 16174915757) (lf 828760199379959850) (lf 16174915757) (lf 16174915757)) (lf 100066497314840)) (node (node (lf 837764100167843978) (lf 954857685445673004) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 62128917192783) (lf 6936615357632695353352) (lf 62128917192783) (lf 62128917192783)) (node (lf 2023543) (lf 140753864425588) (lf 2023543) (lf 2023543)) (lf 954863187500105782))) (node (node (node (lf 10000375941) (lf 1144030866671910996) (lf 10000375941) (lf 10000375941)) (node (lf 9076653869361651925158) (lf 8855392018564662329398) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1007643) (lf 846777894411141132) (lf 1007643) (lf 1007643)) (lf 3252619)) (node (node (lf 113259295359110) (lf 927851479636181016) (lf 113259295359110) (lf 113259295359110)) (node (lf 565315) (lf 9150503904843137646664) (lf 565315) (lf 565315)) (node (lf 15503777959) (lf 1153055654958497812) (lf 15503777959) (lf 15503777959)) (lf 3391829)) (node (node (lf 1368103) (lf 9150666016837537234984) (lf 1368103) (lf 1368103)) (node (lf 15772278987) (lf 116010289283114) (lf 15772278987) (lf 15772278987)) (node (lf 140203907735783) (lf 101167016575026) (lf 140203907735783) (lf 140203907735783)) (lf 136350381572120)) (node (node (lf 103915728511141) (lf 102258876825646) (lf 103915728511141) (lf 103915728511141)) (node (lf 132505178579145) (lf 6936741458422261956616) (lf 132505178579145) (lf 132505178579145)) (node (lf 1693419988264583256) (lf 1153035866567475262) (lf 1693419988264583256) (lf 1693419988264583256)) (lf 900827140340645946))) (node (node (node (lf 13355835527) (lf 1144006672784883736) (lf 13355835527) (lf 13355835527)) (node (lf 67624059232307) (lf 900822186498523194) (lf 67624059232307) (lf 67624059232307)) (node (lf 1585320401457315920) (lf 8560036925811680657422) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3375385)) (node (node (lf 46730922074131) (lf 1117009263874179096) (lf 46730922074131) (lf 46730922074131)) (node (lf 7822338331541218279556) (lf 7822347340931912024140) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 132506789404841) (lf 9002812838871671652388) (lf 132506789404841) (lf 132506789404841)) (lf 3228009)) (node (node (lf 57727112241161) (lf 819749696624312364) (lf 57727112241161) (lf 57727112241161)) (node (lf 114912724033677) (lf 950362887414054962) (lf 114912724033677) (lf 114912724033677)) (node (lf 16175194345) (lf 140750240481342) (lf 16175194345) (lf 16175194345)) (lf 900827139401121836)) (node (node (lf 11142328842320922066958) (lf 139646432968750) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 102762974726248130400632852) (lf 1098979473275912200) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 9445854497302812229816) (lf 112161125400640))) (node (node (node (lf 900812293645844612) (lf 112155286683672) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 1548349) (lf 9150666026733141884986) (lf 1548349) (lf 1548349)) (node (lf 1990851) (lf 7674692289463813898254) (lf 1990851) (lf 1990851)) (lf 3195179)) (node (node (lf 12282159239) (lf 9150359772062875484200) (lf 12282159239) (lf 12282159239)) (node (lf 57729796874249) (lf 1144027563506270286) (lf 57729796874249) (lf 57729796874249)) (node (lf 1958123) (lf 855780697364217894) (lf 1958123) (lf 1958123)) (lf 3473785)) (node (node (lf 101716705222793) (lf 94564442964012) (lf 101716705222793) (lf 101716705222793)) (node (lf 113813078204559) (lf 140751650029648) (lf 113813078204559) (lf 113813078204559)) (node (lf 16443662515) (lf 1153024870645727282) (lf 16443662515) (lf 16443662515)) (lf 112163272884270)) (node (node (lf 133603213598867) (lf 136347495694382) (lf 133603213598867) (lf 133603213598867)) (node (lf 1777875) (lf 1153035862943596552) (lf 1777875) (lf 1777875)) (lf 17249034485) (lf 139648916504640))))) (node (node (node (node (node (lf 1106053) (lf 954873085252239432) (lf 1106053) (lf 1106053)) (node (lf 8929061901273685835922) (lf 7379535399074901999670) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 2023635) (lf 828740406157099020) (lf 2023635) (lf 2023635)) (lf 17248985277)) (node (node (lf 1006739467) (lf 837769590141796376) (lf 1006739467) (lf 1006739467)) (node (lf 1423172670715281452) (lf 954873077803057216) (lf 1423172670715281452) (lf 1423172670715281452)) (node (lf 7047258181) (lf 1153035863346249742) (lf 7047258181) (lf 7047258181)) (lf 3424567)) (node (node (lf 1261056275853246472) (lf 900812289283047464) (lf 1261056275853246472) (lf 1261056275853246472)) (node (lf 99135754527527676485861384) (lf 9150666041026793046100) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 16040943819) (lf 140749837746214) (lf 16040943819) (lf 16040943819)) (lf 3416479)) (node (node (lf 8560081976655523119240) (lf 9150485875051465343020) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 1071971074416656526) (lf 792710509358055432) (lf 1071971074416656526) (lf 1071971074416656526)) (node (lf 2007157) (lf 936852088934760508) (lf 2007157) (lf 2007157)) (lf 131954482479150))) (node (node (node (lf 872488965) (lf 1144026468625399884) (lf 872488965) (lf 872488965)) (node (lf 11437512784544503578646) (lf 900819987475267638) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 8120901657) (lf 1153014972490792972) (lf 8120901657) (lf 8120901657)) (lf 1153061709118554302)) (node (node (lf 13758472331) (lf 1116994970222805016) (lf 13758472331) (lf 13758472331)) (node (lf 12819325111) (lf 1080980466318344256) (lf 12819325111) (lf 12819325111)) (node (lf 7449944167) (lf 6936777493816350752788) (lf 7449944167) (lf 7449944167)) (lf 3195205)) (node (node (lf 1368227) (lf 1080956277062369320) (lf 1368227) (lf 1368227)) (node (lf 7969930299079227113608) (lf 950352989795991572) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 1080992568731861164) (lf 140749837778986) (lf 1080992568731861164) (lf 1080992568731861164)) (lf 4496818200)) (node (node (lf 1417261) (lf 1116987273641721900) (lf 1417261) (lf 1417261)) (node (lf 5436448841) (lf 7674512142180183867400) (lf 5436448841) (lf 5436448841)) (node (lf 17114800375) (lf 1153029269363392572) (lf 17114800375) (lf 17114800375)) (lf 107214598307894))) (node (node (node (lf 13221798021) (lf 139648916504672) (lf 13221798021) (lf 13221798021)) (node (lf 136901614297257) (lf 9372026953419035902006) (lf 136901614297257) (lf 136901614297257)) (node (lf 16778936522) (lf 1153024868095590412) (lf 16778936522) (lf 16778936522)) (lf 3211529)) (node (node (lf 1225023080049508360) (lf 927853678659469336) (lf 1225023080049508360) (lf 1225023080049508360)) (node (lf 1613893) (lf 9150512912042392404040) (lf 1613893) (lf 1613893)) (node (lf 66528037642313) (lf 828755800930730020) (lf 66528037642313) (lf 66528037642313)) (lf 3375457)) (node (node (lf 88859811120682653817520134) (lf 954857684640055340) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 12249052440094493458500) (lf 950373881993625642) (lf 12249052440094493458500) (lf 12249052440094493458500)) (node (lf 9372026984762366017742) (lf 127555698294888) (lf 9372026984762366017742) (lf 9372026984762366017742)) (lf 92369915854888)) (node (node (lf 11611185293) (lf 102261024309294) (lf 11611185293) (lf 11611185293)) (node (lf 131955422757064) (lf 846773496096194568) (lf 131955422757064) (lf 131955422757064)) (node (lf 141303956300009) (lf 1153052360450097232) (lf 141303956300009) (lf 141303956300009)) (lf 954870335869190202))) (node (node (node (lf 1677795335) (lf 900814488306286616) (lf 1677795335) (lf 1677795335)) (node (lf 94905178124558541550600218) (lf 918836585008037946) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1892581) (lf 101166882078734) (lf 1892581) (lf 1892581)) (lf 3522841)) (node (node (lf 14295408773) (lf 1144046255204073496) (lf 14295408773) (lf 14295408773)) (node (lf 5302198343) (lf 8855392030659290234956) (lf 5302198343) (lf 5302198343)) (node (lf 128108474212521) (lf 140749837729828) (lf 128108474212521) (lf 128108474212521)) (lf 3285391)) (node (node (lf 101716705222823) (lf 7379535393577343860780) (lf 101716705222823) (lf 101716705222823)) (node (lf 100949364644900102929465414) (lf 950363987596787772) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 141303419363505) (lf 1071971072335528016) (lf 141303419363505) (lf 141303419363505)) (lf 1116987276527599660)) (node (node (lf 131953275011240) (lf 1117002666804314158) (lf 131953275011240) (lf 131953275011240)) (node (lf 972894631594852500) (lf 8560136001704948105224) (lf 972894631594852500) (lf 972894631594852500)) (lf 8523833451) (lf 116561319460928)))) (node (node (node (node (lf 1597573) (lf 1117002671837872200) (lf 1597573) (lf 1597573)) (node (lf 3422855189) (lf 8855274924974350483510) (lf 3422855189) (lf 3422855189)) (node (lf 2023575) (lf 8781289767206029213708) (lf 2023575) (lf 2023575)) (lf 2089087)) (node (node (lf 11476770955) (lf 954863182198259736) (lf 11476770955) (lf 11476770955)) (node (lf 1548461) (lf 1144024264971190336) (lf 1548461) (lf 1548461)) (node (lf 6778560549) (lf 828752501322055700) (lf 6778560549) (lf 6778560549)) (lf 3178813)) (node (node (lf 1548429) (lf 6863008542915004121128) (lf 1548429) (lf 1548429)) (node (lf 128107132035271) (lf 950352988990685192) (lf 128107132035271) (lf 128107132035271)) (node (lf 1974507) (lf 1153055656166457382) (lf 1974507) (lf 1974507)) (lf 3473791)) (node (node (lf 32438747504683) (lf 8855355984270085161004) (lf 32438747504683) (lf 32438747504683)) (node (lf 44535523156041) (lf 7674476113383164837896) (lf 44535523156041) (lf 44535523156041)) (node (lf 16712114419) (lf 140750240546878) (lf 16712114419) (lf 16712114419)) (lf 139651063988270))) (node (node (node (lf 4630618117) (lf 1144027568137027662) (lf 4630618117) (lf 4630618117)) (node (lf 101717107957911) (lf 918834385984782390) (lf 101717107957911) (lf 101717107957911)) (node (lf 136354006204616) (lf 936845488912203788) (lf 136354006204616) (lf 136354006204616)) (lf 17249067249)) (node (node (lf 918828891447050372) (lf 113254932676632) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 139650796044470) (lf 139646433230912) (lf 139650796044470) (lf 139650796044470)) (node (lf 16577798375) (lf 936849887495585812) (lf 16577798375) (lf 16577798375)) (lf 3293511)) (node (node (lf 88255274378863047984037892) (lf 9371846801737359360040) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 8560262142083443753096) (lf 950352990869733412) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 69826572574799) (lf 7674728333653995716650) (lf 69826572574799) (lf 69826572574799)) (lf 116559171977240)) (node (node (lf 33538124849165) (lf 837769590141796398) (lf 33538124849165) (lf 33538124849165)) (node (lf 62128917192777) (lf 7674584199774221926408) (lf 62128917192777) (lf 62128917192777)) (node (lf 16577880247) (lf 1153049060572987452) (lf 16577880247) (lf 16577880247)) (lf 1116999922186387510))) (node (node (node (lf 2617368583) (lf 1144046257687216240) (lf 2617368583) (lf 2617368583)) (node (lf 136351858475176) (lf 954865381221597242) (lf 136351858475176) (lf 136351858475176)) (node (lf 794719) (lf 1153035863212032012) (lf 794719) (lf 794719)) (lf 3326221)) (node (node (lf 1204243) (lf 1117004865827602456) (lf 1204243) (lf 1204243)) (node (lf 97926681115943859833552900) (lf 9371900862525073948744) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 108807751488355205487820872) (lf 846773497975242788) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (lf 3490145)) (node (node (lf 819747502366670982) (lf 1144008871808188460) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 114912724082885) (lf 14161477808) (lf 114912724082885) (lf 114912724082885)) (node (lf 1144046262788341966) (lf 882808892869345340) (lf 1144046262788341966) (lf 1144046262788341966)) (lf 107213658521640)) (node (node (lf 61026049810471) (lf 109955995140142) (lf 61026049810471) (lf 61026049810471)) (node (lf 1728707) (lf 1044931879700856840) (lf 1728707) (lf 1728707)) (lf 136905641238745) (lf 1080971125435793466))) (node (node (node (lf 4899282953) (lf 1080958476085461016) (lf 4899282953) (lf 4899282953)) (node (lf 138001528610987) (lf 927843784262795322) (lf 138001528610987) (lf 138001528610987)) (node (lf 1925351) (lf 1044931880103510030) (lf 1925351) (lf 1925351)) (lf 3260709)) (node (node (lf 3691192343) (lf 774711499179786280) (lf 3691192343) (lf 3691192343)) (node (lf 13490512007) (lf 1117004865827766348) (lf 13490512007) (lf 13490512007)) (node (lf 136904835670185) (lf 1153029267752779812) (lf 136904835670185) (lf 136904835670185)) (lf 3482023)) (node (node (lf 128104447402121) (lf 8855274919476792344620) (lf 128104447402121) (lf 128104447402121)) (node (lf 100949364644899552838074382) (lf 1071972722408276028) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 16175145137) (lf 140753864360052) (lf 16175145137) (lf 16175145137)) (lf 107214597963822)) (node (node (lf 131953275011240) (lf 112156629106734) (lf 131953275011240) (lf 131953275011240)) (node (lf 974937) (lf 7674701293364533772296) (lf 974937) (lf 974937)) (lf 2056427) (lf 13087014976)))) (node (node (node (node (lf 1597575) (lf 954875282128011340) (lf 1597575) (lf 1597575)) (node (lf 7852236837) (lf 918834384642506806) (lf 7852236837) (lf 7852236837)) (node (lf 5973385289) (lf 7674584201973245181964) (lf 5973385289) (lf 5973385289)) (lf 14093884494345342271550)) (node (node (lf 13624500363) (lf 1144014369366392856) (lf 13624500363) (lf 13624500363)) (node (lf 69823350956091) (lf 1080976068271767616) (lf 69823350956091) (lf 69823350956091)) (node (lf 15638241445) (lf 6567788569145960087572) (lf 15638241445) (lf 15638241445)) (lf 3375425)) (node (node (lf 1564823) (lf 9150404808059149271080) (lf 1564823) (lf 1564823)) (node (lf 128107132035269) (lf 950373879711924232) (lf 128107132035269) (lf 128107132035269)) (node (lf 16175112397) (lf 936845490925469738) (lf 16175112397) (lf 16175112397)) (lf 94568939094040)) (node (node (lf 90068884532267569981440010) (lf 927836087681400876) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 53331750412361) (lf 6124958618387998687240) (lf 53331750412361) (lf 53331750412361)) (node (lf 136905641205973) (lf 1071971072872398928) (lf 136905641205973) (lf 136905641205973)) (lf 107214598045750))) (node (node (node (lf 10000343173) (lf 1080980471888609364) (lf 10000343173) (lf 10000343173)) (node (lf 135802102669479) (lf 927841585239539766) (lf 135802102669479) (lf 135802102669479)) (node (lf 778315) (lf 140749300662284) (lf 778315) (lf 778315)) (lf 3195139)) (node (node (lf 5301985295) (lf 136347495432216) (lf 5301985295) (lf 5301985295)) (node (lf 175926223028284) (lf 7822338331533634011208) (lf 175926223028284) (lf 175926223028284)) (node (lf 16040911047) (lf 1153024868632461332) (lf 16040911047) (lf 16040911047)) (lf 3359055)) (node (node (lf 8412490009117514285188) (lf 8855364989270316662824) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 13893214411) (lf 950373881590972452) (lf 13893214411) (lf 13893214411)) (node (lf 110620845065368920025317422) (lf 1153035865225297962) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (lf 13087014936)) (node (node (lf 11611234469) (lf 100062001020974) (lf 11611234469) (lf 11611234469)) (node (lf 114912858317001) (lf 7674593206973476683784) (lf 114912858317001) (lf 114912858317001)) (node (lf 9372063017957968363702) (lf 8560172060188781084734) (lf 9372063017957968363702) (lf 9372063017957968363702)) (lf 102265520652346))) (node (node (node (lf 13355786375) (lf 774711497837576216) (lf 13355786375) (lf 13355786375)) (node (lf 34638710399019) (lf 1144016568389730362) (lf 34638710399019) (lf 34638710399019)) (node (lf 12986944728738600517712) (lf 792723703900438542) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3490065)) (node (node (lf 12013723795) (lf 1144027563506122776) (lf 12013723795) (lf 12013723795)) (node (lf 117111478853765) (lf 9150666034429723279432) (lf 117111478853765) (lf 117111478853765)) (node (lf 108807751488355205487591464) (lf 140749300858916) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (lf 3309923)) (node (node (lf 1384489) (lf 7527091331768779194412) (lf 1384489) (lf 1384489)) (node (lf 112713566560397) (lf 127557510234216) (lf 112713566560397) (lf 112713566560397)) (node (lf 202317723713616) (lf 1098981674983522364) (lf 202317723713616) (lf 202317723713616)) (lf 837764099630121004)) (node (node (lf 61027123585063) (lf 6442975278) (lf 61027123585063) (lf 61027123585063)) (node (lf 64327135043605) (lf 846777894142705672) (lf 64327135043605) (lf 64327135043605)) (lf 141303956054201) (lf 1144021520219095098))) (node (node (node (lf 110512261111941) (lf 102258474074136) (lf 110512261111941) (lf 110512261111941)) (node (lf 1126004373065261226) (lf 1080966172667281466) (lf 1126004373065261226) (lf 1126004373065261226)) (node (lf 1990891) (lf 7674647253467540111374) (lf 1990891) (lf 1990891)) (lf 3211559)) (node (node (lf 12282159251) (lf 7822194198753371848744) (lf 12282159251) (lf 12282159251)) (node (lf 57729796874309) (lf 9372062994310682837068) (lf 57729796874309) (lf 57729796874309)) (node (lf 9150666052579047833768) (lf 1153052357497307172) (lf 9150666052579047833768) (lf 9150666052579047833768)) (lf 3408249)) (node (node (lf 101716168319113) (lf 918828887084367916) (lf 101716168319113) (lf 101716168319113)) (node (lf 114912858267791) (lf 950373883738456132) (lf 114912858267791) (lf 114912858267791)) (node (lf 141303419314353) (lf 7010609522600271380530) (lf 141303419314353) (lf 141303419314353)) (lf 13086752814)) (node (node (lf 102816619585683) (lf 113256140750894) (lf 102816619585683) (lf 102816619585683)) (node (lf 581655) (lf 8560226073697495678984) (lf 581655) (lf 581655)) (lf 17114816699) (lf 136350381572160)))) (node (node (node (node (lf 1335443) (lf 1080976073842098252) (lf 1335443) (lf 1335443)) (node (lf 1499191) (lf 1080963973643763766) (lf 1499191) (lf 1499191)) (node (lf 8120967257) (lf 792727002301153292) (lf 8120967257) (lf 8120967257)) (lf 141304358953151)) (node (node (lf 5167489029) (lf 927843783054671896) (lf 5167489029) (lf 5167489029)) (node (lf 34638576148527) (lf 1080977167783411776) (lf 34638576148527) (lf 34638576148527)) (node (lf 16443547845) (lf 101166882127892) (lf 16443547845) (lf 16443547845)) (lf 3506497)) (node (node (lf 319523) (lf 8855274917277769089064) (lf 319523) (lf 319523)) (node (lf 119311039013001) (lf 950362884863918092) (lf 119311039013001) (lf 119311039013001)) (node (lf 1876173) (lf 6936777505910978658346) (lf 1876173) (lf 1876173)) (lf 102265520603160)) (node (node (lf 1053944578930204834) (lf 8855392013067104190508) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 6510223439) (lf 7010402333927667777544) (lf 6510223439) (lf 6510223439)) (node (lf 8523817079) (lf 7674701321951836094524) (lf 8523817079) (lf 8523817079)) (lf 954870335600754742))) (node (node (node (lf 11074117765) (lf 131952334995552) (lf 11074117765) (lf 11074117765)) (node (lf 9076653869361651925142) (lf 1080963973644025910) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 104576584825608356753915930) (lf 1071957875780075532) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 3293443)) (node (node (lf 1006739465) (lf 109957605818392) (lf 1006739465) (lf 1006739465)) (node (lf 614467) (lf 9371864833728054919240) (lf 614467) (lf 614467)) (node (lf 9076870068535266164902) (lf 792724804888477732) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3473749)) (node (node (lf 30239724216359) (lf 9372026945722454507560) (lf 30239724216359) (lf 30239724216359)) (node (lf 13893197963) (lf 950357389318963242) (lf 13893197963) (lf 13893197963)) (node (lf 132507192058063) (lf 140749435174962) (lf 132507192058063) (lf 132507192058063)) (lf 136352529055768)) (node (node (lf 97318390243469) (lf 900822184887795758) (lf 97318390243469) (lf 97318390243469)) (node (lf 114912791199944) (lf 7231889363602151653384) (lf 114912791199944) (lf 114912791199944)) (node (lf 13872496543863466164312) (lf 8781587035567761784900) (lf 13872496543863466164312) (lf 13872496543863466164312)) (lf 918836589504331834))) (node (node (node (lf 11208417415) (lf 94561087356952) (lf 11208417415) (lf 11208417415)) (node (lf 34638576115755) (lf 8855337977568157040698) (lf 34638576115755) (lf 34638576115755)) (node (lf 843877) (lf 792727002435371022) (lf 843877) (lf 843877)) (lf 3408153)) (node (node (lf 5704425491) (lf 131948912312344) (lf 5704425491) (lf 5704425491)) (node (lf 8412634141899923931268) (lf 927853679867445324) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 136904835915977) (lf 1153019372147982372) (lf 136904835915977) (lf 136904835915977)) (lf 3309929)) (node (node (lf 57727112224777) (lf 8855256905078282829868) (lf 57727112224777) (lf 57727112224777)) (node (lf 14027432077) (lf 140751649783858) (lf 14027432077) (lf 14027432077)) (node (lf 17248952559) (lf 936856486444400708) (lf 17248952559) (lf 17248952559)) (lf 954857689941966892)) (node (node (lf 11142328850567594852366) (lf 918844280247222318) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 102762974708232082422267924) (lf 140749837500424) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (lf 9187586568371679461560) (lf 112163272884288))) (node (node (node (lf 900812293645844612) (lf 116553870065688) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 4362575931) (lf 9372026955618059157562) (lf 4362575931) (lf 4362575931)) (node (lf 1990819) (lf 1153024868229808142) (lf 1990819) (lf 1990819)) (lf 3244331)) (node (node (lf 1261021641035644936) (lf 9371720700947792756776) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 99135754527527676485877828) (lf 9150666037728258162766) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 2056427) (lf 1044931881714122790) (lf 2056427) (lf 2056427)) (lf 3506553)) (node (node (lf 128105521225897) (lf 1080958476085624876) (lf 128105521225897) (lf 128105521225897)) (node (lf 131405532717199) (lf 140753059340392) (lf 131405532717199) (lf 131405532717199)) (node (lf 16846348531) (lf 1153025970157371442) (lf 16846348531) (lf 16846348531)) (lf 116559171977262)) (node (node (lf 837769598262853778) (lf 139646433230894) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 1777863) (lf 1153049057083326472) (lf 1777863) (lf 1777863)) (lf 2105595) (lf 139651063988288))))) (node (node (node (node (node (lf 1138821) (lf 109962102308936) (lf 1138821) (lf 1138821)) (node (lf 4094058533) (lf 7527109351664846848054) (lf 4094058533) (lf 4094058533)) (node (lf 1728663) (lf 6936615359831718608908) (lf 1728663) (lf 1728663)) (lf 2105533)) (node (node (lf 2885787659) (lf 100059853537304) (lf 2885787659) (lf 2885787659)) (node (lf 12685107373) (lf 109957605818432) (lf 12685107373) (lf 12685107373)) (node (lf 7047258149) (lf 8781695092272004923406) (lf 7047258149) (lf 7047258149)) (lf 3522871)) (node (node (lf 3959644179) (lf 954855485616799784) (lf 3959644179) (lf 3959644179)) (node (lf 114912455614661) (lf 1117024657037197408) (lf 114912455614661) (lf 114912455614661)) (node (lf 16040943787) (lf 1153024869840420902) (lf 16040943787) (lf 16040943787)) (lf 3359103)) (node (node (lf 8560118009301034123400) (lf 9371846803936382615596) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 1071971074416623758) (lf 828739306377019400) (lf 1071971074416623758) (lf 1071971074416623758)) (node (lf 66528306159701) (lf 1098981675520393276) (lf 66528306159701) (lf 66528306159701)) (lf 136350381572142))) (node (node (node (lf 2483101701) (lf 954876383787122766) (lf 2483101701) (lf 2483101701)) (node (lf 11437512784544503480342) (lf 8855337975369133785142) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 14564368585) (lf 101166882062348) (lf 14564368585) (lf 14564368585)) (lf 1153061708850118846)) (node (node (lf 11610988677) (lf 1144016568389681176) (lf 11610988677) (lf 11610988677)) (node (lf 140200551866551) (lf 1144030862041055296) (lf 140200551866551) (lf 140200551866551)) (node (lf 7047274535) (lf 9002812830075578630164) (lf 7047274535) (lf 7047274535)) (lf 3227973)) (node (node (lf 1400995) (lf 1144006672785080360) (lf 1400995) (lf 1400995)) (node (lf 8560226109437932765320) (lf 950357387842568212) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 1957999) (lf 7674692304856976687146) (lf 1957999) (lf 1957999)) (lf 13086752792)) (node (node (lf 33538124898341) (lf 1144008871808598060) (lf 33538124898341) (lf 33538124898341)) (node (lf 62128917192781) (lf 1153002877594271752) (lf 62128917192781) (lf 62128917192781)) (node (lf 16712130791) (lf 8560226102284798001212) (lf 16712130791) (lf 16712130791)) (lf 1080963977066709046))) (node (node (node (lf 7231862348606289805445) (lf 139651063988320) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 12416630952) (lf 900822184887844922) (lf 12416630952) (lf 12416630952)) (node (lf 6510321749) (lf 7674701295563557027852) (lf 6510321749) (lf 6510321749)) (lf 3178765)) (node (node (lf 149538950201356) (lf 954875276826345496) (lf 149538950201356) (lf 149538950201356)) (node (lf 46734412161093) (lf 9371873840927309676616) (lf 46734412161093) (lf 46734412161093)) (node (lf 66528037642281) (lf 7674611236765148987428) (lf 66528037642281) (lf 66528037642281)) (lf 3408225)) (node (node (lf 88859811120685952352403462) (lf 94564442816556) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 12248998395249496195084) (lf 1044951123436044330) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 1144046262788374758) (lf 134152768061556) (lf 1144046262788374758) (lf 1144046262788374758)) (lf 819747502097350696)) (node (node (lf 6936768500368374268044) (lf 1080966172666970158) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 696403) (lf 855780695350951944) (lf 696403) (lf 696403)) (node (lf 141303956299961) (lf 1153055658985029712) (lf 141303956299961) (lf 141303956299961)) (lf 102265520914490))) (node (node (node (lf 1677795333) (lf 918828887084204056) (lf 1677795333) (lf 1677795333)) (node (lf 105016045559987) (lf 8855355991966666555450) (lf 105016045559987) (lf 105016045559987)) (node (lf 1925349) (lf 846773496498847758) (lf 1925349) (lf 1925349)) (lf 3178789)) (node (node (lf 116558232961156) (lf 774711497971826728) (lf 116558232961156) (lf 116558232961156)) (node (lf 98531217785703672605851654) (lf 9150539935839179931724) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 136905372803273) (lf 7674692301558441803812) (lf 136905372803273) (lf 136905372803273)) (lf 3342703)) (node (node (lf 97318121824393) (lf 7527109346167288709164) (lf 97318121824393) (lf 97318121824393)) (node (lf 100948774286038799349235726) (lf 950367286131720252) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 132507191877809) (lf 140751448440912) (lf 132507191877809) (lf 132507191877809)) (lf 1116999921515298860)) (node (node (lf 131953275011240) (lf 1144024264971190318) (lf 131953275011240) (lf 131953275011240)) (node (lf 1098997070630109332) (lf 8781496930589865377800) (lf 1098997070630109332) (lf 1098997070630109332)) (lf 8523833403) (lf 6442975267)))) (node (node (node (node (lf 1138823) (lf 1144024267454660680) (lf 1138823) (lf 1138823)) (node (lf 7852154917) (lf 9150422830154240180278) (lf 7852154917) (lf 7852154917)) (node (lf 1108004269683425430) (lf 1153002877862707212) (lf 1108004269683425430) (lf 1108004269683425430)) (lf 14093884496544902529118)) (node (node (lf 13624254603) (lf 100062001020952) (lf 13624254603) (lf 13624254603)) (node (lf 1564735) (lf 927853678659469376) (lf 1564735) (lf 1564735)) (node (lf 1908965) (lf 6936714443421567451156) (lf 1908965) (lf 1908965)) (lf 3244349)) (node (node (lf 12684796045) (lf 819747495453573160) (lf 12684796045) (lf 12684796045)) (node (lf 114912455614601) (lf 116010289004552) (lf 114912455614601) (lf 114912455614601)) (node (lf 1925325) (lf 101166882308138) (lf 1925325) (lf 1925325)) (lf 3506559)) (node (node (lf 90067113590792198824411146) (lf 9150503889449974857772) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 53331750412365) (lf 8559919828922833928200) (lf 53331750412365) (lf 53331750412365)) (node (lf 16443662549) (lf 936856486981271620) (lf 16443662549) (lf 16443662549)) (lf 837769597188259894))) (node (node (node (lf 2483200005) (lf 116559172075604) (lf 2483200005) (lf 2483200005)) (node (lf 105015777091751) (lf 8855355989767643299894) (lf 105015777091751) (lf 105015777091751)) (node (lf 761931) (lf 1044931879969292300) (lf 761931) (lf 761931)) (lf 141304358969585)) (node (node (lf 1171471) (lf 116553870213144) (lf 1171471) (lf 1171471)) (node (lf 175926223028284) (lf 1117024657037197376) (lf 175926223028284) (lf 175926223028284)) (node (lf 15638257863) (lf 1098979474081218580) (lf 15638257863) (lf 15638257863)) (lf 3424585)) (node (node (lf 125905692598437) (lf 918826689403387944) (lf 125905692598437) (lf 125905692598437)) (node (lf 1663051) (lf 116010289233956) (lf 1663051) (lf 1663051)) (node (lf 69826572574767) (lf 1153029268155433002) (lf 69826572574767) (lf 69826572574767)) (lf 116561319460888)) (node (node (lf 97318390292621) (lf 100059853537326) (lf 97318390292621) (lf 97318390292621)) (node (lf 6510223433) (lf 1153011673687425032) (lf 6510223433) (lf 6510223433)) (node (lf 17114783975) (lf 1153052359107919932) (lf 17114783975) (lf 17114783975)) (lf 1144014371850010678))) (node (node (node (lf 9597689991) (lf 1144046259834699888) (lf 9597689991) (lf 9597689991)) (node (lf 16644513960) (lf 102261024358458) (lf 16644513960) (lf 16644513960)) (node (lf 778319) (lf 1153052355886694412) (lf 778319) (lf 778319)) (lf 3375377)) (node (node (lf 82814444134824463330082835) (lf 1144026463994478616) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 117111747322053) (lf 1080973869248675912) (lf 117111747322053) (lf 117111747322053)) (node (lf 108807751488355205487820840) (lf 936845490522816548) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (lf 3514795)) (node (node (lf 1035927981128999074) (lf 6863008545114027376684) (lf 1035927981128999074) (lf 1035927981128999074)) (node (lf 14027432139) (lf 116011094638652) (lf 14027432139) (lf 14027432139)) (node (lf 1974385) (lf 936852088397889596) (lf 1974385) (lf 1974385)) (lf 918826693899681832)) (node (node (lf 61027123585067) (lf 112155286831150) (lf 61027123585067) (lf 61027123585067)) (node (lf 1990867) (lf 140749300629512) (lf 1990867) (lf 1990867)) (lf 136905641238713) (lf 1116994973108994106))) (node (node (node (lf 40134926082057) (lf 1116987273641295896) (lf 40134926082057) (lf 40134926082057)) (node (lf 138001260109995) (lf 8855364999165921312826) (lf 138001260109995) (lf 138001260109995)) (node (lf 1990887) (lf 1071953477867782158) (lf 1990887) (lf 1990887)) (lf 3309861)) (node (node (lf 3691175955) (lf 7379472340983537303592) (lf 3691175955) (lf 3691175955)) (node (lf 15503843527) (lf 1144026463994642508) (lf 15503843527) (lf 15503843527)) (node (lf 9150666052579048063176) (lf 8781587017975575740452) (lf 9150666052579048063176) (lf 9150666052579048063176)) (lf 3506545)) (node (node (lf 101716705222821) (lf 9150422824656682041388) (lf 101716705222821) (lf 101716705222821)) (node (lf 114912858300615) (lf 140751649865788) (lf 114912858300615) (lf 114912858300615)) (node (lf 17248952529) (lf 846777896961278002) (lf 17248952529) (lf 17248952529)) (lf 102265520603182)) (node (node (lf 1466419) (lf 1080976068271767598) (lf 1466419) (lf 1466419)) (node (lf 729111) (lf 8560145008904202862600) (lf 729111) (lf 729111)) (lf 2056379) (lf 131952334995520)))) (node (node (node (node (lf 1204363) (lf 954875284275494988) (lf 1204363) (lf 1204363)) (node (lf 7852236821) (lf 927841584031465526) (lf 7852236821) (lf 7852236821)) (node (lf 8120901717) (lf 1153011673955860492) (lf 8120901717) (lf 8120901717)) (lf 115457101795695841518534718)) (node (node (lf 909820592747806859) (lf 102258876825624) (lf 909820592747806859) (lf 909820592747806859)) (node (lf 35738356211759) (lf 1117004865827602496) (lf 35738356211759) (lf 35738356211759)) (node (lf 2007269) (lf 1153012774004375572) (lf 2007269) (lf 2007269)) (lf 3408193)) (node (node (lf 1564815) (lf 9371765736944066543656) (lf 1564815) (lf 1564815)) (node (lf 114912455598217) (lf 140751649439752) (lf 114912455598217) (lf 114912455598217)) (node (lf 1974477) (lf 1044931881982558250) (lf 1974477) (lf 1974477)) (lf 107213926793240)) (node (node (lf 102815948431499) (lf 8855364991469339918380) (lf 102815948431499) (lf 102815948431499)) (node (lf 62127843434569) (lf 6272532570977943535624) (lf 62127843434569) (lf 62127843434569)) (node (lf 16443547861) (lf 140751448506448) (lf 16443547861) (lf 16443547861)) (lf 900819991971561526))) (node (node (node (lf 11074084997) (lf 1117009268907638868) (lf 11074084997) (lf 11074084997)) (node (lf 105015642742935) (lf 8855364996966898057270) (lf 105015642742935) (lf 105015642742935)) (node (lf 680011) (lf 7674647252368028483596) (lf 680011) (lf 680011)) (lf 3219847)) (node (node (lf 13892706443) (lf 139646432968728) (lf 13892706443) (lf 13892706443)) (node (lf 21475369022) (lf 918844281589432392) (lf 21475369022) (lf 21475369022)) (node (lf 16040911015) (lf 1153035863748902932) (lf 16040911015) (lf 16040911015)) (lf 3457359)) (node (node (lf 1026913085091496068) (lf 1080956277062631464) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 15772262603) (lf 140751649669156) (lf 15772262603) (lf 15772262603)) (node (lf 140203907735787) (lf 1153052357899960362) (lf 140203907735787) (lf 140203907735787)) (lf 131952334995480)) (node (node (lf 12684992683) (lf 1080963973643681838) (lf 12684992683) (lf 12684992683)) (node (lf 132505178595533) (lf 1153012773199069192) (lf 132505178595533) (lf 132505178595533)) (node (lf 2039929) (lf 8560226103384309628990) (lf 2039929) (lf 2039929)) (lf 107214866481210))) (node (node (node (lf 10134610055) (lf 819747494782369816) (lf 10134610055) (lf 10134610055)) (node (lf 33539064487979) (lf 7600959380553625829434) (lf 33539064487979) (lf 33539064487979)) (node (lf 1585320401457348696) (lf 8560027918612425900046) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 3522833)) (node (node (lf 945853788350218387) (lf 116554675683352) (lf 945853788350218387) (lf 945853788350218387)) (node (lf 125908377247941) (lf 9372026963314640552008) (lf 125908377247941) (lf 125908377247941)) (node (lf 108807751488355205353373736) (lf 828760198977306660) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (lf 3178857)) (node (node (lf 22542605918217) (lf 7600878308063751618604) (lf 22542605918217) (lf 22542605918217)) (node (lf 13758980237) (lf 134154580000884) (lf 13758980237) (lf 13758980237)) (node (lf 1657386792662138960) (lf 140750106263612) (lf 1657386792662138960) (lf 1657386792662138960)) (lf 94568939257900)) (node (node (lf 61026049777679) (lf 131948912050222) (lf 61026049777679) (lf 61026049777679)) (node (lf 102762974726248130400632900) (lf 936849886690279432) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 9445854497302812360920) (lf 109962102112320))) (node (node (node (lf 92368171745412) (lf 4295344152) (lf 92368171745412) (lf 92368171745412)) (node (lf 1126003273486450858) (lf 1116994970223116346) (lf 1126003273486450858) (lf 1126003273486450858)) (node (lf 1925315) (lf 846777894545358862) (lf 1925315) (lf 1925315)) (lf 3326247)) (node (node (lf 1237127) (lf 774711501327269928) (lf 1237127) (lf 1237127)) (node (lf 44535120437257) (lf 1080977167783559246) (lf 44535120437257) (lf 44535120437257)) (node (lf 9150666052578913616040) (lf 1153055656032239652) (lf 9150666052578913616040) (lf 9150666052578913616040)) (lf 3424633)) (node (node (lf 128105521160357) (lf 927836086473326636) (lf 128105521160357) (lf 128105521160357)) (node (lf 131405666967695) (lf 1071972723750453328) (lf 131405666967695) (lf 131405666967695)) (node (lf 132506789224625) (lf 8781496953679609561138) (lf 132506789224625) (lf 132506789224625)) (lf 109964249595950)) (node (node (lf 133603213631667) (lf 1080980466318344238) (lf 133603213631667) (lf 133603213631667)) (node (lf 974871) (lf 8781587002582412951560) (lf 974871) (lf 974871)) (lf 16846315707) (lf 136347495456832)))) (node (node (node (node (lf 1597587) (lf 1117004868713644108) (lf 1597587) (lf 1597587)) (node (lf 34638307680295) (lf 1116992771199598646) (lf 34638307680295) (lf 34638307680295)) (node (lf 6510288921) (lf 828755799320117260) (lf 6510288921) (lf 6510288921)) (lf 141304358887615)) (node (node (lf 5167751181) (lf 954865381221548056) (lf 5167751181) (lf 5167751181)) (node (lf 69823216705591) (lf 1117005965339246656) (lf 69823216705591) (lf 69823216705591)) (node (lf 16443547813) (lf 846773496901500948) (lf 16443547813) (lf 16443547813)) (lf 3522881)) (node (node (lf 352291) (lf 9371783751342576058408) (lf 352291) (lf 352291)) (node (lf 128107132035209) (lf 140751649472524) (lf 128107132035209) (lf 128107132035209)) (node (lf 1876141) (lf 8560090984400371990570) (lf 1876141) (lf 1876141)) (lf 107214866432024)) (node (node (lf 1053936882281627786) (lf 9150539918246993887276) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 7583965263) (lf 7674485120582419595272) (lf 7583965263) (lf 7583965263)) (node (lf 8121147447) (lf 1153025970828460092) (lf 8121147447) (lf 8121147447)) (lf 100062001020963))) (node (node (node (lf 13221601413) (lf 131954482479200) (lf 13221601413) (lf 13221601413)) (node (lf 9076626847213796245654) (lf 1116992771199860790) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1728715) (lf 140749837533196) (lf 1728715) (lf 1728715)) (lf 3326211)) (node (node (lf 5435940877) (lf 1080973869248479256) (lf 5435940877) (lf 5435940877)) (node (lf 1614019) (lf 7822347338732888768584) (lf 1614019) (lf 1614019)) (node (lf 1908841) (lf 6936723459416915230756) (lf 1908841) (lf 1908841)) (lf 3359063)) (node (node (lf 30239724199943) (lf 819749693805674540) (lf 30239724199943) (lf 30239724199943)) (node (lf 8634004080183119200394) (lf 116010826154026) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 140203907735759) (lf 103366442483772) (lf 140203907735759) (lf 140203907735759)) (lf 139648916504600)) (node (node (lf 11879686309) (lf 918836583665713198) (lf 11879686309) (lf 11879686309)) (node (lf 1080978823360118984) (lf 7674611221371986198536) (lf 1080978823360118984) (lf 1080978823360118984)) (node (lf 1693419988264484952) (lf 1153035866970128452) (lf 1693419988264484952) (lf 1693419988264484952)) (lf 918841538850160698))) (node (node (node (lf 13356032135) (lf 819749693805658136) (lf 13356032135) (lf 13356032135)) (node (lf 94902964506261946789871642) (lf 9150485882748046737466) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 876645) (lf 7674611224670521081870) (lf 876645) (lf 876645)) (lf 3424537)) (node (node (lf 46730922074117) (lf 136347495694360) (lf 46730922074117) (lf 46730922074117)) (node (lf 8412670170696942895236) (lf 8855365009061525962828) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 136904835915945) (lf 846777896021753892) (lf 136904835915945) (lf 136904835915945)) (lf 3342697)) (node (node (lf 97318121824421) (lf 9150404810258172526636) (lf 97318121824421) (lf 97318121824421)) (node (lf 13758931085) (lf 116011228921918) (lf 13758931085) (lf 13758931085)) (node (lf 16175194321) (lf 1044942877501489220) (lf 16175194321) (lf 16175194321)) (lf 954870334929666092)) (node (node (lf 11142328850567594819598) (lf 927851479636181038) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 134704738771093) (lf 7010609499510527197192) (lf 134704738771093) (lf 134704738771093)) (lf 9445854497302006923448) (lf 113260637044800))) (node (node (node (lf 109962438189190) (lf 6442827800) (lf 109962438189190) (lf 109962438189190)) (node (lf 35738222026797) (lf 9372062984415078187066) (lf 35738222026797) (lf 35738222026797)) (node (lf 1597603) (lf 7674701296663068655630) (lf 1597603) (lf 1597603)) (lf 3359023)) (node (node (lf 10330573011789929414664) (lf 819747494782418984) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 99135164195684672269221896) (lf 1080980466318442580) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 1925323) (lf 140749300875302) (lf 1925323) (lf 1925323)) (lf 3539321)) (node (node (lf 128104984289417) (lf 1116987273641459756) (lf 128104984289417) (lf 128104984289417)) (node (lf 131405532684431) (lf 140753864646772) (lf 131405532684431) (lf 131405532684431)) (node (lf 16577880243) (lf 1153035865762168882) (lf 16577880243) (lf 16577880243)) (lf 116561319460910)) (node (node (lf 1089973376620322978) (lf 1117024657037197358) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 2023641) (lf 1153055654153191432) (lf 2023641) (lf 2023641)) (lf 2056437) (lf 918844288233209928))))))
set_option maxRecDepth 524288 in
private def p27436 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2f5a2e7c5010339122e2b6848f096205a4278445d8252393a133c4f903a202240c9422d896205a472b41c980ae103a0e0c6e50d21063e2558546828f02240e58192828316a421584ed0bb9043e048819e805f043c0178e2b1c2d00be0878be304ce08ac5da822917da08745e58e2b175a046c01781a50362070c5df8b8d0392051c380822c805f043c5f1802f179638ac5d68b15031e2fc42e78bbf034e2c545e5802f021e063c5f885cf177e099c1158bb504522fb45f1821d1c562eb408d81470e02199c31b81c108ba122c5fa814117f118de71586371759173e021849904de14047318e030a4a15c430541c1821e2f8c71581c11759063e0878be304ce08ac5da822917da00bc0fb821d179638ac5d6811b058a1234018867b177e069c0c786670e02051e3398679028d063e5f18e2b175a046c096845d042a05545fa8bf90b9e15b4247818e8cf704a4017826f0a022c54709819e8383046c096845d042a05547168bf4831f166427884f507be12bc192410f84ce08ac5da822917da00bc1288bcb025219ec1348bbf03921b4c7158bad023607045cf810f171a00ac73c818f0cfa1bc4335812d02b22fd42b681e8973f38ac5cf8bac8da700bc3698e7e974b38dc3334267974a099a734c1290af608025d2cba51c8304a42c0820084cf2e940178bcb025238ac5d68b151c820d047318e7317e22e3424680311cf21b4c13346a98d861aa2369ce2b175a06a40d686d284cf09440948e2b175a046c05086490c8e1bc4380866b0cf204b40aa8e6904022f8c237826904ce2efc5f6818f0392053c5da4e798106021c5df81b11c8539065d28bcb1c8207045f18e69825238ac5d682151cd2080273bce4d0ccd11767158bad090e046c22e45e1825211a4100445d825a178422e4e41974a2f2c094820108d211d472085249ce70d5c2224ba59c56034c5d28e169cab0bac1954ba59c562eb40698b9f974a0864739445d82b22ed20a0c17d08b900be73b81291c562eb408d8e81043a08a41158bed176a00bc73c8bf5090e129c0ac812d0cce1c043398145028201340e481d5173e2efc72a8bf69cf32f2c0be8e789c5b11745fc402f825238ac5d6802f00562e945c680d3021e38b45f1821517f10d561aa84449d0304a47158bad03fe07f42bd80d317f208645d24e779c562eb40948bcb1cee2efc0d38be3035239fe0868b8c9cef069458a8e211cee2f8c73ec601088939de7158bad035a2e340c8c1af011a066a0a3c1c904aa06440c784610002051a738c2ed004138d604380a09ba313e46e8467b9c562eb42458e728c6f00ac71a422d810e38ac5d68bed023608b40c782551ced08b67388bb50cf618dc33a86671c562eb4015822d17d939e612785d317f511762e7824e845b38ac5d6811b1cf22fe41168dcd08ba050410e821f17a604a42bd8dcf03fe0a2470b422d892e38ac5d68b1502aa05645e58bd717ea15b40e085cf17c6385c27884f5040e11bc23984af095a2f4c6e78599045a39ee213840e9cf338ac5d682151cef2f8c0e08bca9ceb156c2794e738c122fe2738cbcb17ae07042f04e6f8a9e07aa736c0431c0517860928e2b175a2f8c70b8207042a2f4c5fc822b0af6373a2ecc5d907fe178236dc6f10db539ae23a85468c6b18d40014e698af62fe2733c6f10d1d3996284844485c30afc1af82e09ba7048c6e94e6386a61112332c1030c87190c33241378246125409b4e618936397e09181369cbb0afc1704e5b80be103a72cc4ab09e5395e02c81509cab02442a64e53829a053c007846d0345394624f8133824604ca70dc1231c35393e0698e2c9c9b1c043394e4b8246011425081369c5738ac5e54e4986fa1112369c6d3177d391e27e84ff088938ae0df8e2b17ad391633a87030cf5390e280819e8273048c09c4e418ae22fea71fc2bf008a128416e4e3d8c3e18ca71dc2bf008a128416f4e39824612540994e378e0219e271ac109171938ce00880e68c971b0c3254e31884e0f9a717c6490d4f1bc43534e2d8af6080a715c16f1c53048c24d81329c4f048c0984e258246011425081349c471bc43354e218a1602540d046d384d22f8a31dc63b0da6118a70fc0911c3b141c0cf4e1b83fa07fc00484690271386608f804d0396050a70bcbad17c6084c5d24e158092129c0a14e13812a1112708c3fb1c1f024c2224e0d812214040d14e0b856e382637b86f90d3113de37686b089eb13dc23284f4863315e40f5430986320c242074e078a0e1522702cdfd0a8915f620784450afa12042f985b48bf309dc196c5f90bee1202193c32d07fa0c9a701c2bf07c212741704e018246128409c4dff8c3a18ca6fec5050a0611126fdc33b088a140c1c446b98d7218ca6fcc6c709af1c1435d44d589ae117426a4df7867a0e2235cc40f088a169c2d185ed0901186620786190889190632086b887e30fdc1f886109beb0ba419a83b5070537ce17483869be317d43124def8bea1604101454d8a0e068a2a5c54d08da152a6f6c19f0a12142c2224deb894a13e429a4de981e604626f3c27d05651476287851d09013796288851f0901378e0f882249bc310942dd4ddf889a104c22384569bbb11241d484589bb711341d9841f08b53766224844d0752375e20f84529bab023c2224dd3808204e26e8c11f039e09540c84dcf81a608026e6c11b0259) (q (ReplayFast.packedGroup 6 0x3b435d46b181da2542331c13d1a0d198636686c90d9e1be437e865f1e150c061e5806f084a3cb41fb83f30206198433186ed0d9e1ac437e83010b820b142c283e29e17109403784cb1e153cbe22684569e5b0f2c21284cb1e5a16fc1fa86fb0dfa1bb436786b10cc60c0407e82c501b20f92796c42500de132c08186d30b7d3aae2df85c107ee16147554f2b97f20ada794c0d91d5d3c9e2f685eb09011abe37c86ae9e4b3a7407e4f218a263c82791c65f0df21a641594f0b9e16040a790c50d09013c7e2df86f30e0f1c2422887070c213c76149894c9e37179c228829f0b42184278cc8fd12f13c5e29889429e2b167c2df46e585561b921ecc3c707b13c4e1f18ead05a61492788cef505713c3e2c586ba9e1b10fc2074f0b87ee16fa784c6b50c9d3c1e06c8f05885223f2781c62b1e0316942ed4eff8c563baa31ec0030d8618f270ec1271c393bf624784809c8701a408146a185d23ada32bc6a10cad1ad638486b4820b049c72140fd820a0fbc07e4efb8bb6176420285a70b46123c77cc44509fe120247ac2a311e93bde47986949deb0404779ce830d3123f61e588fc9de30fbc1f682269d5b0f2c7564eef87962ed2776c69f05711bae37686ea9dd3169c26c85d69dcf0b4c1f14e7f8c56387e2d2862291d316c44748eb0971b0a6c15b48fd8b260f9a47dc5130a1a3a0247cc063065523de34f82b691eb04f411348ed877237ca474c5f5054e387c0f2423b884a08ea473cedb0b7521562288e7e83cb03e408c408191ee23b40f2885511fa23a42d8827b0bd2239c311862d11f20204477c6cd0d9e1a7415c4081810223ec20e844d1bbe116c47a83a707360f2c47748eb866a1112473c2ab11d121560f288f711da113413d808111f60a2c47585e71dcd079647b8eed1dd2079447588e90b6223b42f486230c5a23e44738ee510a91d0e34e86cf0d9a376a0f2c08111d23ba42fa8eed0b6218a413a8507171a18b41278743033e079404a8b4d08893ba604088fb11ee23b422688fd0b3a3bbc47585e7052a3ba2777c8fd1dda23dc04088fb0b3a1d0c2f782751dbe23d41e58445012a37b276fc41d1dbd3bb64748eed055623f2776c28f010223ec47b88ed089a167477688eb0bce3ba677486109ddb0a94474423b82021b4c2dd42398472103411d4ec59d8a16e2775c2a717193ba638387090d2a379a773c59d052a39fa76dc4d70de938c61e58e308d171c143454ebd806602b2479c7090d051afe74386f287f31c2435f83f891e316ac2d7848091df1114479833511e123a647b8ebd11d221540768081049a23ec20e88ed0b3e23bc148829911d623f4145862d11f207b46ed8d3f0d9a1b2436786f90dfa197c6f08217020123be47488ed10aa23bc38486831d7a03b404088fb0b3e08940f78edb11fa18b447c8ee59db2376a76dc8e911da215447787090e0e020447d859f1db63a142f185e711d62e7e145827291df03b404088fb083a167c379865b0d8a37845cf81011bbe161403580d911ea3abc21388ee9d7b02041268ebc9dc71bdc22486f90d92115a770c4470b16393a34fc6a10d3d3b7e6ef86cd0d9e1bf476ec58b0b753b6e04088fb083a113414786110862115c76cc6cd0d9e1a7415b4ed78e1a1ade37686b69dab01ac0814ed38b3e378a70fce1f04e93b462108ecf898a16fa766c099018d114e20d83ad08a53b2e1e784449d9312c42794ec78bd6182a762c3f306053b0e03580fe9d830b8c1814ebf88360ebc22a4ebd83c63522759c21519b91a1637c86849d3f040474ec6c91d071be432f4e818b4e168c240408191da020447e88f710aa3a0c31888f91bb61b34367869d1d020ada741c41f010223f47418e9d1d7623ac2f3829505661a5434c869d0e121be436787070cbe1b341f881011d3e3aca75dc5ef0516182a74ec27d1d3a17bc4754eb9853239e47424bf997f21c1a040c08111d93ade29f83809d6703640708eb28be717cc2f884809d6b0f3c2f885829aa707446a94eb39d5e23d2758c5f5055218a2757c3cb07cd3ab616783e29d570f9c06c81009d530f2c1f14ea78d9e1b32752c0d303f9020631580809d430324186c0af023102060f1830d0b4a3a0c75085d709ce0202186c5a51d0623e40f68b591d42175c752840f061a0202752c11501f2188c6ad88e90bea0a44475430d861a0ba46b3839f11e53a8e176840e9d4310ac040c85511de01ac5e7807f80fe00140404e9f885210ac42a88f511ee23bc2268447075e375a73ac4ab091e39d274ec27b0c15239e14988e69d3701ac17f4e99878e3a5e07083da9d2b18bc2d2858d0b2217a474a4d7583e235d274ac6211d2714dc29d84808d7710641e386ba8d0f1a843434e919bbe3a3e1598e8d8d9a1b3c34e4e8b8856139c2ef4e898d8a3a1e38487069d0723dc2c988f50b0a3a0a742c4510b420a643084e83888e21540708e4e9d030a6c4734e7f8c2239e638387090d2a0aca733c2e9065538b620c83c7088e03847164e4f878e104c716c3db1bf2377a35dc3db0202197635d87050cb9385e2c685910901380e36686cf0df92fe63848694825b00c40964bf5884e0f925dac2cf07c92e7e2128102897712ec25c840e971b17d4372c5b10c451b4e37e86918d9e198a33dc48f09e119e624785248ce7140404681b9034119ae733866a8c6f10ac207402f805e) (ReplayFast.packedGroup 6 0x10a41678e531dde01d4039810911e91c0e36384d70e06218a798c42b1c2a0cac16284091e620f5a7afcf5f12ed3dee07481029d8b13147624f7983d2359a7bbc0af01913dd60f48bca9ee737d46428e9992ee02d44a146ed885616942ee85851d3103ee07d86ec9bf337e41eb4f719d123cba7b7ced706c93db676989629ebb111c7ae4f6b86d63b5c3094f6987b2135c36384548c8319043774f6781e600827b2c41f03253c4e21584ed1e260ca27b1c49d05b93d8619a83809ebf0cc41b347018e02111c431841f1ebb115436384d71e593d6e22a8df907b53d666fe8548887b218c20f844701c2115474e868084b7096c21e4f578c7a118a7aac49305b90bf617e85b89e8f131418245c18d663d1c2e082c51ea716141f44f4d9e9a040a700c0451c013d367418f4c9ea317a43114f4f9c06064a17ec3f305f9170626285c09e9b1b240c94f4b8d8a064a7a4c5ef173d3d1e35786b3098a0bf41f985be9e8b17a43104f3d9e82188279dcf1706c93ce619883649e5b162c1ed4f1388121772340c06f10c609143404ebf8a5e0a8c30a4e53859e3852727c34f0889385627683269bdb164c7544ddd858a1c0a47ac36101c60ce401047098b521772382c2c70e0703841ec470181c2218a37cc2e906451bde4b982c50072126417f82dd05c60b941a9838312ed015602a840e8de3184c307828f0b42046407c89508ddb03d401046b98c321ae2373c3cb1e251b862268ddc8dbf049c6f646d58b4223d2367c4471c9d1b0e10b8f2c8d430ee435046c1889a3afa096c48d0259173e09285ce8c23049c729445b824e173a0a3c11d028d0f760ad8e148327113422d4143823a050a08fc11f0325065608f819485930aec16442cb85760b2a166c2bb05990f1e1e383dc86cf113c1b343db878e0f6a1ebc3c707ad1166226845888a31144308461388a2184a307c4510c1d185e228861686db113c1b6436b889e0daa1b2c44f06c90da622783688cab1b3c32a46398de218e231ac7030c691a9638186a48cd31c0c33446538dda194a067c6f9019d1ace37c86f68d5b1c14359443d8e1210f2344c7090d1119fe384867e8d271a4c37346ab8d261b7a32cc6930d550b9e36182e68c7f1c0437044638daa118a21ec6c108790b9e35682e6819f196406740038c7e000a31cc63900053cd62538145823a0512229c44d08a53c6620f8455889a1152756c4271d59185622886149d6b167c6f04ea582523a925fac3cb17e9099e08f8266821f049c0874141848a050272bc1251cad38360938e0c9c0f12dc7034def825237ba2a6c1270a990b6615f82d885bf0afc16f4583879e160a06bc3d101ad04d6091813482a704940a9419b824e066a0a8c12502a1053e092814e829b04940a643e987960fa21f2c3cb07c90cfe161833e85b70afc16d42dd857e0b720d1c12703450676093819c8343049c0d0419f824e067a5d6ce2b17592f4e0178bd2840704a4101420582520812100c129040107f609481fc83ff04a40ff4dcf8252373a0f2c2a503c939fe2f48e7e9c4316ac75a4673824e19ca116c1250459375e0938e2087c710a41f148fd815e1ac615581e48d031ac4080413185d6103a037c97b00de04c2332c0ed0cc3107c22681031d3a375a32fc41f0cca377a1f1c3cb0b2623f41f185d701ca124c22bc51705b901be34088630102115c4b9806f1e32107c22680fd0cc2197a340c42912f2218c34080808ccb19943684f1981b2038478c4ee7885618c474bc4e70bad1b3620f85850b2625e41e384471d2d115e2158863083e1134040868112f2164c47e8ead01b225d42248bb508ad1a066ef80e1176913d62f4862b0c1504c6127813089971afc2dd4301806601da098c97b02620ffc1808863010225cc4bf84cb09ea3cd4366868113011b362f486210a7e25dc1ca855b0abe364a27ac863010225cc037897f09961a044c0862d09ea01fc5ec46818996107c226859d0b7e1bdc330c6f90d920ebc22d430192fe25ec180842712f2111c33088628603109c4bc897b0102218c4bf841f1bbe1b3436786fd1e162604316897d098e3cea098c86312f60c04098808112fe1a044bc8ee712fa131c755c3cb083e376c36686c90d9e1be437e865f1d553b9e3168981083e11341f380d9176a115c2248ee38a2e25d25dac6c90df2197c341c06901f91a06431897b060204c44bf868112fe02044be84c7088e107c2268f3d08ad1a0631689810b3a3b7c4bd45bd85c623e2098c97f026207b46a4421b8796165c77341319e7225e4040841f0eae086c4c0859d07ce0394071810b026236243408ce50bde17ac10382031ae50f9e2ce83cb089a2ed42de83e68d03113430585170b7b16144ba8ee30b75086e1e5841f0eae1d642f48f450c4218942cd85b1051e25440768f4704f60a2c4b18ed303e21a0c384810b0d021bcc32d83e70206161410d815d0b793d1e2f4860b0b2e3cda7a2c5e907961d5c3ac8f4107ce3d0e085860a9e83165c2c78e929e7f16742cf898112a217a43724f3d8d9a1b3c37e8f3b8b161702787c0e11e1d3ce622386618cc22604785c59d1dbd19862f480e10b163c2c372895086030204431897f12f625cc2658661060225e2330c97312fe218c04086611bbd3cde28688f09e6b25fc0408973099613d46cc4f3385d2103a798c5850bb93cb610c8cde9e17))) (q (q (ReplayFast.packedGroup 6 0x1ac47c897f078a0cd44bd841f071618ac0c989810d8a1b1c36486d10d963a1c26b86af1d06195c37586cd0dee3ddc4bc843d0d720fec1fe8401088a0e2408c85e30a4e0a3c30946b98d7211142f789631e3625442d480f90bba103c25f8ec08d7325f420284030bba0e2425f85270aad0b46431897b018a0e2c35c82d08e03182c222849709fe1492168c2d110c625ec20f80c5071623d44bf8f3f03261b243598ddd0e0225e410d85bb0b0a3abc085860b0bda149247cc97b018a0e2c431841f03261b4432b86c91d061b1474388f89bbb0e2c20f81930d923a0c35988fd12f23bbc75680d90b0a3bea47ec38b069923d6062838b00de1d5c3ac84ed11ea17642eb843d0b4e25e410d8f051e4e3d0a47ac0c50716164c798897885a3218c4bd841f018a0e2c0c986c90da23a0c32b8ddd05a2018c47a86331ca6254447e80c891eb03141c58863083e064c3648e830d8e135c03786cd11e93c4e1ae80ac9bbb25ec062838b10c61ae6215842712fe25e41a6c41f01c23d72168c97b018a0e2c431841f03261b2474186b30d8a3a1c36382d1078225d41748449069a25fc31985e91bba25440768eb51e2a04042c284bf01b20ca475782c50d7225e26eecf5f055616c41bb86288d73135c2c583d6869b031416883c105d225ec1c58863083e064c36384d70d8a3a1c03784ed0c561b3419489810282254478d8963051617bc24c852509fe140427d8275022e0e22168c97b018a0e2c431841f03261b2c37586c709ae1b1435a897d076a25dc16886330bd23cec1a68329059e25e42238ddc869b12fc78b855685a325ec062838b10c6107c0c986c709ae01bc3ab87590d9a3ab4168843d12f10b462768f130bba0c1c168834d081a101435c4f538a5e184a77dc1011d570fdc2dd4e998cba03f270ec4390c1d2d866ea80ac8a730cec29c838092871adc1b4470584de1112369ce530da63c5219cc03500f102960528338889b024470e40c590c625ec20f844d12e601ac1d780c512ea112436086c50d921b4474386af1d06195c38289790dee25fc47cce5312a23ddc7af470588921b043648e830d5e0ebc431806b083e0b1c381c2ff07ea040a062c51701891a06037863109d23cc2062c97b089a25cc1d7886300d6107c4be80c512ea112436086c70d92135c35986af1d061c144bc86f712fe131434046f788523c142c980d91d5203fc16286ed87ea0bfa2dec033015a003c03c40c592fa25ec2268973075e218c035841f0b7a25e4062897f098a064c36486b30d5e3a0c340c30506060b141fa83f301fe16e406c8f52818b16f44bc8863089a25cc035897b075e3dd420f87570eb2064c2148f050b261b2436880d91d521abc74186570d02031437b45bd90c625ec226897300d60ebc4be84470d821b2435986af1d061bb42de897e8ddb107c262830506060fd41f980ff07aa16e2062c0af009e031403c8099006a00e41b08111088618243038efa8b7b25ec223844d12e60ebc38186c0889b218c4bd841f00de1bb44bf894309d63aac4ba83a90892115436286c90d6a3a0c7bc89790796109c47c844d1d320cac20780630b6203f44c080d907cd1136431897f083e11344a8824b01da167c7298b610b7a0fe27bcc97b1d5625d42248863083e0ea422a86c709ae1bb44bf80e11e593d7e07c811903ca0a3c155896313023ca62f38ee38b3a114274cc2e91d323d7a755c5171285384636886570191250e376897f10c625ec20f897d0766064c36286c90d6a1acc7418ee312ea38444bc8427128612fc755494390c6109c1e588f91286103c195859b00c616ec07e8ef98b0a3ca247cc40b11f23dea708c97b12fa0ecc431841f12fe064c36486b30d8e135c36286b500de1d5c3ac8f7d1f0212fc27284e11e4e3cec77c832507f60ffc20084451e2a25447bf81191c223e0c3148f789f0737f41be833e9df31d5c3ac8f2712f625f41d98863083e064c3648e8300de018c0c0816d1ca6254407c8f7f048210142d68ef89f0325ec4be83b310c6107c0c986d10cae1b24741832700c6394c4a880f91d423dfe4bd897d07660aac7bcc6331ef1250e4be82e905d63d7c79d80af0bda250a7bec9750892218c20f8ddc9dd30ba41c14ee392f625f41d98863083e1bb44bf81930d921acc77189791d5a16143018f3f0b753b8e4bd897d0766218c20f86ed03261b1c26b86c50d6a01bc3ab8759088e3ba477184e509c23c9c6ee8f3b064a0fec1ff8445065e0cdc19a8977128602bc08b83690a4e14b43148980928725dc4be89430a923dce29880b519053cee171840305d211144bb832f1e753b8e4bd8447083e3b8a774c97b12fa0ecc431841f03261b4432b86c91d06018c72989511eee03e44bd897d076604647b982ab0c653b8e6ee83268ddb25ec03787570eb213b437686311dd225e479883a91dc53ba6318842b04363c142c9810b1dd23c9c3054f3190c6107c223843d08aa176436384d70d991bb6431897b083e25f41d986ed12ea1124381845491eb050472989508e071b2c375897d12863de431589810de314bc2aa46ed92f60ecc03784ed10c6107c3ab875911ea25e4223843d08aa1b1c36884d70cae1bb4798898100c63ddc3628e870d6a10ac03784ed1bea25dc78b86f108720d941718323058a1c0a7afc2e305d23d7a19cc33906c1394e076810291eb) (ReplayFast.packedGroup 6 0x1340eb90638952050a830c5190c65417e70c8e4504cd4176048854c9f2f104c7cb505b8286416626890578d5619da82ac54f0a95088e25b8e568443088c1fb8220a0a705745e1407d885601f2828c0271b99413e28081b1021d41360158dcca0970c5c71f4ca3a096328c1098cd6a09708241038c8ca09314cc309504785ca0e541b350458a620e6c1b45043902e20540104ded885237b229ec53d05de0e02820c0b7012d40fe20d81929ea7179c7a9503d80b23d3a81dc0ab022140e6386870f0d6e3a9c1b283eb08a940de01c849306360b7235fc59d0d7d40ae20e8193197b401c3654bb3997a05740ac8bb29a2f345c6ab4cbd997a2ea268bccd5035a30d2619ccd3035a30ca673cd5119a2069c68b4c2599ce332461281ad1a51339e67381ab034e305a673d02b19d5305660a8ce70352310a60ac1ab034e3052663cd27184206b4663503582b23332819c55b0cf540c642184c5101134ae12b8d2a9eb7104c7ad502f819640b632b86d0a05731140d48d28a05300f4713502783e235ca812c123024e332265dc20f1975408e283819c997b056c65e502182e2389a80fc1f1147d407624d8dd2a03735c4651821919ad40661d483b31195405e20e8f2e9f6713ac7d9501588921152809c449074e1152808c0b9016e0082807c41f075e01ac0c98e9d1ca540363648dd8a017010402283e4a01311c423b85489e9f054c2d784b70c513be621b860a9ddf1acc7418ef89d9f10741d68f4f1d9d08ee2138ead1dde161406c823aa00f1bac2aa5005884e3eca801c42502013e4e2128f929df3109477c8eb4a00310e41b24ef99df2040211dc59f04751afe2dd86bf0c1d3ffe25d81529ffb37a408c840b01ee0e0c19e80209ff7109c7774fcb89fe0cfa7b7c42706553cf606b80208d0314cc17283311ede185a21bc5e91e623cf21fcc2750d0209c2199c03d1f950b9e04580ba809710dc198833307f2118c02582e69ff31aac3384ff78bce3eb27fac40108160ca27f9c4871b9a39dc0a14ff188ea16627f7cf7d05913fb61bb83c09fd70e3c7f4c33106d13d9e07b8f669fcf01ac07e46bb8b0a1aea7f2c4750a493f8e19f84449fc3388c3244fdf9c1a071a661ccc31fbe34440d68c1c9fbf069c0d48c289987333460881ab19853f7623785989c6700147194fdb893e04e27ecc007002e039a7e9c41d1fa53f5e0218e5c9fab10c47974fd3882e109446b44af88960f6a256c4af095a103a7e8c44707b5236e46d841f16013f3e1da83609d67069c68c4d819b023f3c7598d7a9f9f082c1078cea9b0333dc6c08db09f9b145c28c80ac9f5b3eb422a4fcb8936071409c4fc981da3b4a7e3ce9f1bb13f1607681009f8717bc13947598b16112c3ac4fc1858e0f627dfc4250d663a0c2df83f702013ef62bf8dce9f7715ec6e74fb98bde09dc7dbc1b902093ed62f782769b03081c6c046878d0e1c4211dc0ed04753e6e14f85a11f353ece17483b906553ec61d984589c07380c7974faf85aa03945fa4fad8e0e1b127d5c42b09ce0c8a7d4c00700f13e9e29786149f4b14bc2ab4fa3812200827d0c081028225927cfc5e7054211427cec0e10201067e046819e9f3707c4080822511e6196a7ccc0530601000e35580029f2f111c22a4f95881a04627c9c06b098a1b4a7a9c2a11ea53e4622282751f1f142c04a819e9f1b00f409c4f8b8b3a16ea7c4c4e109ca12027c3c4971f0b13ec2404e039c063ad27c0c5f504e53dfe27685de8ccb01a43324f7d8cb219c27bdcd6107aa32827bcc4e90bb13dde2a1854109013dd624c82dc9edb14c42aa4f699d4e3cba7afc5170a260b727a1c5f50c513d063ab81109e7f10241954f3b85d20e0279bcea708b13cc62898f369e2f0b9479c4edf888e104c1d082c71ed13b0615386289bbb16942ef49818c5617a44bfc5a50c4125ee0fb858292f3138c24049778b0a3aea4b9c3350711250e2508e5c91f7167c76f48f98d6e1b2a47ac2e90781239e27d852490c712ac2a4475991ce0f6a3abc03f05b91a062c08dce87cf250c38643e3811602b2062c3b91dd101be4bd886307ce25cc21180c50716064c47c806f12fe3cfc1f1897910c60f9c4b9842300d603141c586c90d661abc74180fd01b223f42dd43e392f601bc47a897e80df0f9c47c806f0eae1d64340897911f60f8a340c06f018a0e2c340897a847b03e42d882ab047925d616280d907c9254606c80fc91fb108c2c283e9058a1c0a47ac86311fa03121f3c8f900de03141c5886307720eec4bd897712ea107c198844908aa1b1436488f30d6a3a1c74188f512fe37744bc83e701b204041fa80ed06ce25440578f5e87cf109c20f87570eb23abc1f389810bd23d04372862512a20a3c15480ed1ed9377647a8ddd12fd3a8e0a585b3097923d64bd88f9085623d26eec0c512f623f4431497d8b52177a47cc06f0ade0312380c5b1055618a2366c4ed09c60b7235cc28b0bde1c0221ec2a90bea188a168c0571d4501be062838b00de218c4bd841f05a225cc1e183c500d60cd447c897f0d7225f41fd83fd085211144bc85ed0bd2111c21e84550d8e1b4426b86570d9a3ddc2ec838909be151a4bec0c512fa25e42c983591d5125f6431841f018a0e2c03787570eb2111c21e84550d8e135c36685d90bb6137c271840512c73c9c22246b9818a0b441e1886312e6)) (q (ReplayFast.packedGroup 6 0x3842c590d6a2bf126472e4ec18b623b028aec69d1d4e40fa8adc3ad0325450637991410df91a4e34986769ec70f947b18eaea2b33da434e4f1f8b3a3c7a8abc0411c4d454e20e9152a2ab3a346ef51538d2a1a748a0ce871d4e45028a8c129024a090a265c59d099640028a7c24f02fa0caa8a6c58f12f5452e85c8e30a29304a40938270a28f010486e51458932125c7545143a2860eb41ca8a6ea287295c1cd8a5c8393016c0e4419583a206528a0cfd51dc544fe06c8fbe82a312ec0a8513d9de60ae289dcdd5067d3c5e1c68f16a273100c2225103859e3fec776c0a51f5e440c85c46ff9dda1bfa755c3ef1d5544de1978348a2430fbc89042fd87460bf289ac28f056d0bf622582c7098a0bf2899d127088944c64fc853f13e944be61a8bcf017a31c2896c5b3026143860d990e0a25706945b051299cda3aea37ac28702210bf621082fc8d7b0a2c08843d78d3e379a17ec3d70d7a135c27b86f505f9382e70585baa24f17d4865912584ea448e285833ea2431acc7554d4184ea06bc6a0511f856e3bcc8014e71858239c288ec3a5019519061d58640a21f3c9c887511b82fa093a88cc699056d445e3568344a22b16c431051139c261b7a21bc62d086e3aea888c59f084a1a5434c88f30d663a0c1128eb504220402887c60b0b1e3792886d1050889440e07d91029947328c66f8d6f041a32aa885c43f071144260a982ef096e0e22277c46b08e213ba818c471058211dc16190308ac70e242b18382928701144a142d989320b62876c0d304053d061f48e3121da3d02883c5b30b5a37920a7c14d029e017425d5105812a068a881c2ed1cf53f962348fe4a203048c09381c6a1ff081c671434b884e3aa21a3c347085e0d2a87ec4c51b8534ee69f82091a751b4e03484c70da53d5618a8f54a1f717d413a50f98a02068a87bc04101cd43d60278076a193361c1098ce28313060c8648188a1e706bc87050f1893a00fc72e50ef8b62189a876c49709320fa2875c41708422b2281cc331071e14cc81c8614a1d30bb419550e79cf616b424050e5871e4052871c49b0271438604680aca1bf065c13a50dd893e397a86dcdd51f99431e71890c6a13f063468c4fad842633c2706c0b51909380e29f85e91e6218823acc3a91f59198655488b30eb210742248a89074211543648e8300d625445448449074201ac7018aa5083a11543648e830d5e1acc33088fd1d55380e20e84490742115436486af058e0bfc1fa86608eb32aa420e88b31c1a28743ac80d921b11d662cf841d08921d645528e310b0a380a706caa9083a112445983410b6e3cbc3628e8721b63c3c06c8aa521ae161484f810b1c19427e2f78ebb054a427c31990958b623ac2706ca5101f22aa422483410752425408c89d71c1a2ac42ce8f9e9c1b16c42f486291fda426c7068b4516e209545b450db81f2107422487f10fde0d047978f0f0d922a943598e3117ea161424e85bb0b36167473d8ab105d60aac793909f0c51425620e828f0556425455850d981da3f1a86bc41d1e5e1b243598e831df523d619488f5064d43561b883c0a1a712647eb50d18b3e16ea867c2c71b7d37e61d082c71bf21152866c38507120ba41e250cb8bea384c13a50c980a6054a863ce3f07d143161d49014a187063413246e7884e1b9a320c5311fd219042aa4f0f8eb20fdc78750c18b3a14bc83fc29b20fd3fa62988fe8a17f0adc77b8224a17b0a0c15c50bb8406090a787c44b1e1d42e607180e5004142de14a8f2b200142d616083cd081d3f8e00b83d11fc5011e0bb8315008d42ce19e8096a16304a4092823ea15f35346aa83d5193d42b66cd8cb107aa3642855c04f006601ea854cd351afe095c6d54edd882e3b7276bc6151dae3fa27f8c4671fe1429e2d885ab04011d6621280e10eb13f062258fc0a0db049483646d3884a1b4a843c501210d3afe2d08ebe9eb7111c7ad48db9fa6236a852c4251e290f262128e52819f0f2406750a382ce3e62819c4ab2065410619e9040a04300dc810419b8122066a096c11b0259173e0d885ce8323049c0c850a18afe11d423785490b0218a210dc427043540062f382951dc53a4e29690010c25114e22983ad0d961bac2ac45af8b5e16ac2f98e930c4939ee1e58e7aa13f03e408c909d8796426e2228f8381263e0a823c331208d42663b68775053a1e523b6c29305221db284bc41f083220c27aec41d1eb942562ce8ff6a063151c1c4413582e204d2663d031107d305660a8cc6a12701a4330509185860f34409c5ef0889200e1c58fab0a2e204c1c783a11005204e40983950ffd423e2f48cfd85860f342224cd185860b0475b4bb397662f34668815719f93eae15f82c11f5542360b9907aa11710a41f2508981f20902843c1b10a4925fe4128811058e20ea37cc62f12fd10ee1dc86f884c3164c75d425f84c210ec12f497989be25e2281c4ab0a061202842c005001e02b2170c03f09320b82841ca93074a2a1a840c129024e09da7dbc08d1f6d0f7608e83dca0ff0adc5fc86148343049c0d08477004141f6046819aa0f7125401e8134a0f312c40a7507788da149283ac4b10cf715a433d5061a0c2182a839c4b7029d41c602c814ca0df0d8c6f5425b8962054212cc25904b541b60a88015090141ae0249062a0d3059c02984b702a1419e0248144a0cb) (ReplayFast.packedGroup 6 0x291431990b7141a0a2c6c485230506257266ccc79147a224450e85db1486458451d83cb0bd223ac8b88e1d0da21a7c15c82b7217a09ec13e828f12ba28347c0919d207531e651e8891143a176c521916114760f2c1258a2f07521b84368869f05720adc85e827b04fa0a3c4ae8a0d0bde26dc22282750536065c5228f431b0e426c8fc8c7903a6340a2edca1d147a224466c8a3b01c2478c8c58a0d04fa445c52285e90c460a3c157889101c2111c20f86970d321a7426b8e831d4e3f041ec80fd1f2e1614162806307160bdc513842b1c2a091c2ed5117a2aa445a8c5ca3d23163aea8f1ca1d147a18ac6ef8a450da21a7c90882b71439445e13e91e299b328744488a3d083e1e9c3d483cb1bda3c1406c92130c56291488b85e30bde283413e829519b1445e1628a3d083e11141978353145e112479786c70752445a66cc85519b20aca909cf051bda010c2c984290796176c2eb82470926137c3668f271cc5484614d89b6a41f141419f51199d06446232ac6550d3948362158f32a363027c4ae505792162474150893c9c3304a4092823889e712148d844618bea0aa413a4001895213e40e68000828f393471b8e1908c2051a188c3fd0816100c256817f062213ca0a1c14320ae133a696cd2d05f22efa905c2a91cfd48266d78d29039a341a2a6c54d034614248d95207a31a373c2c08444a40b0a4c89f52039e4a3cba900c3c11d5a0f0a8ffc293128d47f61e78202a3f7024c05d461b8c3637548fc84449c5f38bc050517b881e37f48bd51f99bfa0dc419f51f78b3a3b728fac26d2225432614d8295128132ae8a982b489e313cc27885a90c6d1b0e65586c32191335e10a8cd6a3e7082c6b851f199be083c6b751ef82e638e28f6d0df004139de01390671cee3732647c16f191d47ae0dd9020a3d300d40bd90f487cf14cc05a83e70c1d479e1d384589e633cc42b08f44a3cb456415a4f6987da3da28f1c29505650db61f9836c9e2b3a5475d4e8d8b3a21526bcc41f1d1a0aca674c0d101cd336e14588e899b30fdc77a4cb396a2187c5ac4ca79f2a18a2652c2a11e2932460d28524991f06ec099407b801e001c03d4c8b991635e46528215040e329a645cc8b191e33a41088cd8991f082410b8cda9917322c647820b192132966bc8ca5041e32ca6bcc219042608346bc51e1801e001c03b40018286000408f51df88463b528eec6c51d0e3d4a74cce99082918862f4909b0c41476e658820d1ae547668e788f5078932a68ec8ca91926082466e4ca98426081c65451d999d632d41068d7aa3af2fa417c8da4a3ab0bac19451d38036003405640198032002c05651d1893a1d5a8e7c42b0789473619d8388a397004400b80baa393392c72f84950651471e370902da05a031a8e2cd690aa2359a8e1c57b03fd47062f4862d0dc946fe24283dd237b0b243528674a37705ec03b51338122068a87fc2a9207b17d489943efa1363e52181c3ef07ea0c0a7a7c5f51d62113413a4d879e9e40f407b81189ae335c487f8d86a34f0e748d351b9a31a2d728dbce1d1d124002383c3f70e0d387620e8192991b1ad47438e1c8df314fc2f486f88ddf00dc09b46e9991a084467143eb8a1206721b2c6e90dde1ad47538459032610bc1f583649f4f0a6c7d35165875e45928dac297056d46ce2d886289c3b0dac1b483f31c3941fe299907ea3630be416451af836a438a8d6cf371d7d32ae6558caf042a32328d5c8ef1f613e461458f90a35309d4087c501021d4416076911105653e462f78f90a1d70a2c13a4fe98c623a2a7e8c3911fd13f062098fd092f716b44bd4efb883a43aa20ac4151f8110d62859104809710d40254681884a3bea1c6c38d0d01469e1d983af1585469626e85d6a3470b3c6f6451d8bde0a2c84085a70b46424428e51a1875e40fa8cfc0e11eb546768508dce9d3f3a7c0c947078e0e1a527eacfd507e1466e12285dca33339840e351978d8a11628cac01f001a039a8c9c0d321ed464674f8ddaa31f038474f518d87a20f3c1004fad9f5a36aa749c61507e63a4a780c62f0b4a3c042eb84e9048d462e2c286cea303175420751399bfa151a893c4291d5d3cde79b870ea197104c8c045f9866a0edc89c8f60886f0a2c2f49081212218b421b85f89e5b10747964ec18bd20f2c222828b2102424415385b11d8209d48659127229a3ddc28f86de9d1b3a340c951898b0a16ea8a0c41d22810d1e04c8346a30f364417c8d989e8f0b1c7a35185842208928c1c1ab1a3146062c28fd0a2ff0e74541517d875e0ecc544517b896a15225a2cb69034e2d128bcc3cf0b310e1619a8384a2ef0ecc0c951758b164342796c4471e5945ce19a9139071145c61d9839d146d44fe13f82b492e7149c17189729e9b45844fb45c1875e01ac7a643ad883a13148ad83ad0d9244fc2e0516fa2c2270a1abc35d06ae0e028b6c6a50db13b160358ec4a2d7095468a516980da0c0a8b3c335076a3cea8b2c06b01913b2e1db83350a7a0ba429c8515066f12041968eca85af0b5c19b4eb7866a0edc75b46a1866a1a8219bc33711e117e675d9091210214648b2851308de0f3c2bd91130bf1459630585130b31035e0fa80d688a7131422942fd8b160bf28b1c53313ad40e6177840e9e3f112481c4f158bce3c7a263c4c71e2916be2f4862d0a2616bc3115161888e)))) (q (q (q (ReplayFast.packedGroup 6 0x183c1cc873500d61e0c14980b50192195415b460f82061fe43e087ed211e1ff41ce8e1d0d8a3a1c3ba85e70b3a14cc3074caf816a0322416c4131bf1040e41681030fd920b60818727003e003415f8ded01ce1f0408187e5073a3e5c3648e83083e007c128847b0406003423580e1233e1614416828d02721ba408080fd01da01a43ca82450e9920b600f825108f6080c088833319151ba6657901b041e1ba2401cd7119ae47c228ecf371e35040e28e81030e69190e14a919c8a3b423c08187c1057e37b43a0872f0bce0a5428e8f970d8a3a1c82487188a3b1f041cd88030e710e3615f8ded1069040e15f8ded105a0a542f387c1212e040c38886d120923c6c8ce838d0a3a1e94404842b2169147615f8ded1bbe463c0c9438d857e37b484b87c10f060e540c941038c861f0415f8ded105a0a542f3851d02060e344028ddf0d8a3a1c8248776871b0afc6f687c1212e0a542f3839503261b1474383f11da9040e416851d0d3e1f04404806b02060fdc3c182950bce48141c687630a46206a081c643057e37b484b81028a3b190c15f8ded212e0a5421590b50a3a45543d2451d857e37b414a85e70f82423c8f1851d0e1e3a9c6ef8193073620d228ecf1b233a14728f1c42b057e0b0440184e703260ca436280631d0e0fc4081482da11e20b44238ddf0da21a7c84791b19bce0a4c3c6519d8bce14b4309518f900620d2416c2bf1bda20ea415c2bf1bda20c2414c0bd17d1209e1558e7e8edb1db43f0c2ab0036005407c8ce28f83423c41687e1105242443e0882b222e209a415c7e1211e20b484887c1057e37b485b882a99c702ec08c4cafa03632bc1068ce28ddf05e437750b58b5203e485a518ba05a11528c4c9fd052629e28bacaa10a62276a8b8c5a90b6218ca86ec17521b945760df91eea19703648655017882e45d274ec0ed20063a7480b51198bce3b8c74490168cb7196c4798de2a04b0afc6f64fd5824604a466e812319d6095c812470ba1420802342c41f05661a5434c869d1d0e3a0c7538fd502010a7e78d870b0d0a0a7c88c44578c62115a8aacf1b0e161a1488cc5a11bc51bee076869180d6108c27bd11902050b4e03584c507623b4437d86fd09ee1a441694e9980d63a6289cc24f044609026f1c0ed1bc5394e0318e529d370b1c74d4fb388563eca749ce870d6a14b41cf8e92a2230a64877c367056d439e7d389469e87426c7a14e799cf2184a35fc52d0d7d3b0e2118ec2a0170aac8774fdba0163f6a861c31f07891b5607686d48b5716ac0ff44f3805213ca78acf15086d3c2603582e5016a0e640648f0906d5418667c8c670396344282dc03501cd3a660708e9888af10a46f685931e0a175c2498ee701ca115a7e0c41f01da390a7bfc3b91e7519961d486649aeb0a446ba4ef98bd23be27aac4fb0ac214921adc35b1ea93df622285e91c090f7625284d10dae39340e683dc86ab00fc1aa8b609ed700441014e27834a389a7b0c1a51c013c7e02484a702b60512779c1a5006e389a777c05100ed3b260ac84a7009a416a72ec1691d91377601f82dd1c62397233cc56d0cf1050e2538142826b00dc09a4d8780723dd2681c49b1ba6431a66cc2f300f117b629285ed1ba92b862c08202948b1064412c0ed0a73463c6ef421b84362bba181c06b0762131415b86990d5e3a0c169c30323bd086e4f988cf084a209441182d30326376c8d08ddf07160e745798abd15d22b84213821b07960ba429c8a4514d60a4c13e9105146603e489690e6948b233c1698ddb15e6377c57483cb148a31e628c8f90948b233c14782a5056e28cc1b3c0ed22210b4e3648e830d5e1acc8b08ae905a62af403583af23be176c75542d3884e0f2c368869f0d923a0c3598a99084a16dc412882306ce03648018fc50d0203a45198585217a44b4754899105a63c9c146906086cf1b243598a991c622fd42c2849d1d6a3784519859b07e6109c1e586d10d3e1b1435a8825104603e489a912d1e66046457080af073a0d9c1978962948703b47774a3d84fe430a51dc62b1bb928de21585a9048a3dfa517c48d05963df40964a27a1723c1250ecf67081d28362998f6a8873179c309436d88720db24dbd153056d25768ae82b692a3013c18048fd8b3a3e9a448c3cb1e0a37b40218e631ee91ea677980fc8f4f169421e45db92a223f22dac5270c25142e816845885af176c202851d0bd2111444885a5148610942cd87a70f5228f48b08a3b05ae16142cb8de111e21bf419d8ea722e2064a16bca3d1122176c28e85a5148628748b08a3b0a16283413e84050bd211141ff87a70f523aa42da82d7145d16d64778dd88a1714743d385db0f5210142f484450516118428588f105523e042d28a43112216ac1ff8dcf22c228ec2cb8eae8a3b28f452285db0b3628742da8a4312ba26dc28e8a0d052a179c228870f1d4e377c81f8a3b2346289a4dbc5db0b46169c50e859b080a1e9c3d48a2f0892116436286c71d0e1ab451b89b70536114421c85e3088a0cec240851f23620d2251bca2f143a176c2cd8a37136e0a6c78f495d8bb6169c1c585db081210141d49171145e44e47b045b5948a16dc31985b5083a28742ed859b1c3a46dc3648a0d0d66462475d45b5a2e20e2c2ed85b5075228ba2dac409080a3d8447584b30bd616d22edca1d0bb6290c1258c7919b2) (ReplayFast.packedGroup 6 0x2d2c8ab8b2c86c32d2c5968b3f02de0d845a3849520f6323c0884361964a2d2c5968b3f02de38945a183d51f562c3420183fb097e0be4194836120522c621b0c3cb130610fc04c809f156a0d847e3c57303d93eae5a58b2d20422d2c5968f85037a06ec0884f85806e3e0e1e583d101cd3dee01c915e9ee7121c0ac84a709a13d3e179807e9e8f12ac7a34b4b969608547a78b409dab0be476a4b4b9692180c5a54f4f879e0f441078b3d0516080a7a3c3cf079a123c7c2469387f6111229ac4a920ca1a4c29a4e45a28e3aa23c2c785153135c637091a115692bd62bc83c495731194233854690070ebc1d98ab88f1b0f2c222478987560ecc55b437b88060dec222478584362bd23c1c2b717f2184a3bfc1090d851dee3bd91f11ae11dee8f988028eef022c088477585e63dd23b8c4f9039a41ac722811e84db09b4222471985ea1e421ddc78307761dd438c87890716423c848878d236e1dc238cc1030f0a0eec1dc8777076e1dec15f8ded0efe0b1c318800d002a1c6403c874980d62fca1ddc3bb0f0a1e0c28b83a90ef50eee3c28cd10f1a1e0c3ba85170ef611241dd8789083a11543628e8720021d221ddc7850a2e1dec15f8ded0c623eac3bf83bb1b7d1e163a487830f0a3d1c3c48f4f1ee6376c38c4f7388561dd4368869f216a426415b4f4f8f061e141d9810305860b043bb8c190da21b2c32b86eb1e9e0e247b7c5270aa93d3e05791650e313d1e3c2878307661dd470e86d10d3e09f415c87749e6f0be41654f318ace3fb278bc62d1e613bee1548f4e9dab00a48df4dc9874637222e0c4230b811e4601887909d8b10947e2466588921992517c031145d20b6224882c859b1234166497b8bee25ea755d0310205396e21f8f829ca700dc86e4e03837a42326fcc1c52051025604a912299a3334408142bd88960d12025c2bd009510862108ec48def108c37b4dd18a0e44326e4c4171e8d331e20f8fc6997718b47014c93883e4362023c181008d190605a86409833106c8ad4ba5851a40ea4bdc5ad22990b3601882cc9097054c02e8e5a8fc30ea48e347c19d4e3ec23d8c5f712f51e462468fef02591db601f82e106be3dbc7ba475b841a084467b47419ef635b235fccbb19250e5680c88dd0756232217fcab500d6231a172cc191862075c6014259890e069c0ae8dd1174a4142081c1030e82424408187b70f820964172841d05fe3cbc3628e87211e1d6c3ea42ff883a10c422484470f7e1f147568517211e16143e686bf0fa90b9638f87bb072a40fc3648e830d5e1acc172841d00d6170417f80fd1d560f542ed87c48eb716743b887538a660a6c30a4749a1221dc212cc25902061d0684887c88d0b32348cb43bb858e1dda12cc2590776424484781030f6e040c3df84490f820e7438f8f190d8a3a1c3ea86850c620afc6f687c50e821e4485a842b0f760ef486747419d0a178c67e468582060afc00682c1002a0f0434287bb08560c9419184ed00ed183e21583288777096484881030f820e741dd86850f76183c3648e830e3e107c21582bf058242d43c88fc10e9213b472983288d0b1f041ce82f30786040c3e687c1003600543b880bb20123dca1ddc1030f820eec3dd87410d0a1c7a3a0c39d0c1f0afc30746858da2195c8b280b50ee10eee1dd8faa8c1f3e5c6f687c48a8b1694317843c889f01a40644259820642443e84103889e0964081860f216e1f8442342598206183c3e082590206183c3e0839d236e15143b6860f020610743e0839b03261b4434f86250fc21e322a2c7c10c1e040c2278545083a470428b90b704364394368869f2361189614982b68a8b040c30787c10c4a15144234625a382113a2a2c59d20fe1e0a227c60f089e1e9439a84ef8522423c8aa8846889f040c30787c104b309641ce91b7211e1ec212cc39d0522167c20e8193236e1b1436488f30d663a0c868865501da46147e241038206183c42187c104b2113c41b8ddf0d8a3a1c84788530bce0a548248788889f210c39e844f01b209f48478853052a1a12227c2bf17e9096630781030f8209642a284ef1086203420d844f22b513be307825909de1d4c3e081030a8a10741cd81930f82040c2a286c51d0e40043128655a11e1d02312c3ad16f11516405884b107e0e548db876c89df183c12c8625020613bc3e0847708e21d6c4028835098a423c2a286330caa20ea3adc60f04b218943e0875b1012202c1cd8f970d8a3a1c8008b79a11e20423adc60f04b2189477d81030f821d4c223839508aa1b1474390010eb51db6847884e8eb713bc1e1908f0c6643f44274753820609642778cc7211e11dc238883f0f82211c2a286330cab14b46e4462582061f04421884b106e0e6c7cb844f8d8a3a1c321908f10a5096630781030f8209644068809083a423c408829520021c3c3888ea70d3e43943ff851b227e1d6a12cc6550ea61f041a0860f02060ef420d90e50d8a1ad48238259016a1e2212cc41b21ca1b1474390010d6a411c23d801f016a1e3420d90e50d8a1ad41ca83311e2e149c368869f0892094422785e90c5a2de43129115051e08146bf825905651d4e3e08655072a183c0818753104246dc847821a8ea719543e083950836183c28d87530206064c368869f240a1e248db913f0eda1e323a9c7c1072a1d4c149895c99af0a4c51e46558f82)) (q (ReplayFast.packedGroup 6 0x382a5fccfa717f24452837c29710e91bfe2cf86ff0b753cde14d89c69c130acc7048de09e2b18b478a4e7782ae39da647c4851e6d2d262a8906e84f317d413c4027804e323a29dc5a316910d6e01f835a8a6f260429b853b0df2040c70b45ed814617b2210c3b108410f760ad83dca2a70a6c4db47538ea64622764c4871d9141be0e8906ea29f39c4195514d83ae14d28a3c5f503ca426c84a50398b6640e278bc375081d334678b857319a13be63168ef893d70b0416189ea9eb323ac7ac4f69960e3da45854ee78b263c142868ee6938714bc4e14f2b85323caa7f5d1cb1bd13d0e2b38daa9d1f3a3c37048f98b523d0a1c7c38f11f23faa8a1c9c51def3afc5fc91b49deb215415983f707da3bd2778cef71de123e647c8458a27b0e0c081512380d21ea45c649c985360a544e44f698bce43724e5c52f1ed126e64e58a11052626e24e5c2971395446614b82b4a22b0a6c15a504989ce10ac21d4f79848a3de23a9c29b22290db614d85330ea60db48244f439e860792702c4b51c090efe8e683bea22b0a544e249cb8522272a7decfbd081d44365748880a1cb0a6c14c8872a1bb14bc14d8e78a1b314fc47650cfa27a3f12844c5b10556422285fc5b105563e5285dd0bb1d613e562f486289e8b3d1428888f09aa7319c6a98d109be30aa46f846279f2a189a85dc2a91f2909e6154827888df11bc85d5045816a41121cbd14314ea450c52d9143072e29b285dc4750a91426614b89f8a11b1a5c1574f239e463f1283dc425052e03b42cf82b719ba382c34c8e8304223f1283bc2990df5410e2f38e78898f04f477884c69f0314c41cf85549e87411c2074e95815e1f8223cc47308f2152272dc44304e535c6221860a967b12ac2ef4ae7852209f40f88ae70561205e20e8816967746ac159843308622b9a574c29305692b9e59d826295c70ddc08c483b9d1e3ec241cc83b1072008256dc2a122312a4614b813d056e1a5434e88f31d4e3bc47974a2b9a2e3edc69d49eb8712040a4c4c3b32359231e539829b138520561cd8c8c8c6f47746ed42ff952220545488a2b05fe2ba4571863720ee09ec1418adb03ca0a944c480b9016e231c2f789eb083e09cc823829b03ea0adc821869d22a6029c7538ae70d7a35c40c98043006a0e2c59e4a2b93d628ac17f8ae905462b8c54888c715cb107c531cf2b056e28f62189158902f3b648bb42ff95220bfc40aca6304fa18da17fc8c7241617d45718817145642540f280af1cb647045728fed102a426c34983b31c222d8c5a98063229e0bfa40bca9124162b9c2cf80ed055218dc13d8f8103de33744f54815855217d4205840908063d0c08c43ef8bea0aa421e83ef1be118de57189eb20f6298c149863715d20ad434a869d0d123a9c6b8881515ce10747979177086610c45728a3d0a32262240ac817102a3a545728ddb118d41ee31b8ae9118e482c21b8ae315ca1d0e3a182b88c6f2b8c31b8a2b05323a3c31b8a2b1d7210c4797841f118d18de83d8a6301f20a940f28ae320ee2b6c4f5829b056a32ac34e85ef05162b9c753837b16ca16a431b8d70a0ef2b8c463841f03ca02bc1ce81930d8a41dc646507b852a41ec56d8ae3073a35e4463507b8bce2b8c75c8a2b052a179c7478d7101f227ac6558e7915ce149c297842b0b522b94799843f1efd3cae7958e84a0ef14cc4f55059812a09b2823c05b080611141bd91faa07f08046455031874240fa816cbe919d605746d650298dd218148045021883e480a669c29b0edd30ce6198d549913322410b8cd29a2b345466781a71a9d406e6b98ce5041e366a773c5130a2e37b474080431dce3dd280ccbc5034e2ee2759c3fd07fe12f261acd57230630d269dcd571d663352687c2c105860e04081444d870211347c78382993b34fc68781a7199516b62f5858f0c1511f669d8c9c83f311f42d6802103f2160a7f8c46f0b6642ea22ac41d08a93f6e7008fdb1d51156e7f88cd4831f13ec2ad818ea013476c6724ff19a3206a461a4fef89b2385a7e9cd9b1f5732c410c8ce4893f127c7c6419d9bae06743c68ff09c230ecc7088dda9f0f0ecc8168dda9ed3062c0ee4f358766156276dce891d7d37de05b8df69cd711bc7354e4184e2390413a493187660ea44984e97842e4342506c0b514193a5674a8e9699bb0a5c85f458b987233740d48d20878f162c76e8edb078d0fbe20283ee9dfb426c08c4e97885616943178e968e07108c3578e830e0539461548f809c4b024405d4c8f890e05746e64bd188ca41da5ddc08702ae06a43b84b4b959e0b1c57f4b498b1a160a5a3c5231ef52d0e21482de968310a42074b3f875227ba59ec42b0649236e46d8fd30826106446f425d97be2eec12e8bd08b2b367c6bd825d1a51052e0a58240892710a424985950bad124e24984911d51212e25d884a96771a2434a4b2d87a247f2592c5e7052a0acc42a8f690d3906de0db845a96330a5c14c8a00961b049c1e783cd0a023bf255ac3cb08060fec8af82d900720caa1b0c3cf079a3e1a114d16d09a1082e82c8f34826f05dc09b41bb96762d2c5968b0d16962cb41b081bb08820f3c1e88b3f0416080c100822904e9082e5a58b2d06c206ec5a08b3d16962cb4104820b164a451c5a4436196962cb41b08e5116962c34596436196962cb45a48361156a2c360b78b3e956b) (ReplayFast.packedGroup 6 0x395c8388d9f046e12ea2c4cdaf09f2123408d8c45005a0aec63e82670cfa0444353863b01b20b2c2c486ce8be33cc48348c7d1a0e05640a38667025914fe0d8853e8acf00b471782c88a8b355c2678b6f06de06fc24d85450ae6465a2a2c1bf058a47bc193436f97d231145b78ceb018636ac2b9836f034a06a4694853f8d72116a1b7c08506de36b401386671c6e02f463e8f31209e36bc694811709f2367c0e7811e86df15cc24790871a5202f41e08c7d06ee08b41b744cf899e355a284c1a521c513a617a82c8899f133c274807e899f31145f484cf0ae60ef2042c087010a14fc69444cf97d231141e283bd818636aa1bfc4990ead0dbe6d78bbb1a0d0a8e5f48ceb205a055c2478e5d1a0d054e1b7840e828b286c4ea813d124501b61bf806d028a08746ab8d8902aa153c0be816502f605bc6d68d0717d233ac25390670cee1aac7b982fb0c45050e17983bc80db0dfc0a98143143627541518509124631f409e80b500da341c54d907311d90a8e4ea91dd0a8a2ab45498a1b0546168476b8a9b1162355c26784e982f63622267cbe900d63ecc543414386fe054c8ee8143028b355c28c81e2828736242748dad0b6e153c28c8d5702aa2dbc0b2817b02de341c5f48ceb094e012424384cf02861b5c7268145052e367c08b8c7d039647d4694437f82a617c42b3821d06fe06946ab8d8902f605bc0be816517d233ac6d68d07090e129c73b45f182a60dfc0d2856723ba16dc6ab8d8902aa05ec0b7817d02ca2fa46758dad1a0e009c24384a70ce21aac26982f305f6471a2b3c1eb1aad14fe8278c7c874700cc088437f96de1ae210fc1a5015901b6036807f17d201a449541539aae087c0a9837f0ea606421bfc3a3155a293c1508191822e367a0a9c153043e0e8c1bf80f9023217c463e853f0c4e07843318dab0ace36bc0e881d71a52341c0c8816710523112331c0bf018231142de8be88c4f478c03f8dab17d2159c05e8daf188a07448fe453f98fa02d414782b50d2a3a1c29f8afb14da40042f38f9f15f239e42cd8e8b03ae47c22f8cc7d152622c405a8a9b0a7e2a1c8c4806b03c22fa48fc806e8a7f31f406283b9086a36ac69480bf0182072c6228be92146341a1d1c37f138a27f44ea82950bce275443f82b51d1a1a5434c89fb1d0e3a0c22883f707da0e8c51b8e4312110e8e34889e0843f054c2a7821f05561ac48058d9f0a7e0e8c2f88dab1e62355a2f8c5f1052629941c98a6c8be327b41c9913087472a4c54d83931e86355a10fc1530be2087c08b8d9f06d245b44da421f9aae17c410f8c7d074645b405a862711a228d437d8ac08c4f31f429f8daf03a2075c6948d07086a0e241789108874727144f089b5074621fa10fcc7d0be24364179854f0c4e45b405a8d9f14da04546c4866303c2059410f8d07031a075c69490231b5d198e51a8b6f23e624cc2d2842b027a212c683462793da27d41c986238ae636aa2f8c8b113aa293c50d829d1b3e045c63e80b5153614fc86c8daf150e46240eb806b1aae341c0b38be880db01fc42c806d17d1142650d89d520e2198c49144b7a3ae36b21d1c2910df508c6284913282a746fc0a98aeb1aae07ac0f481a5074636ac1d282308747054c6ab81e9034a07ac1e282f30463087c6c44153846236ac1d1862705d217c40a987531aae367c0f58a37056a045c34a8c7d1be60e0c743833b086a188c2a38d29096e476a1d1c3a3156d189e0a9837e87470e8c3c445f187562a4a118c3c502a62dbc1bf80f9046216a48e78f3284630dfc1e282e90be21d4c15a8d9f0d2a3a1c311862715c623f46c482311cf62c0c787821a95c73da453b462791423d4c470462393fa271480089fa8be30e2c52789d5155a3d4c29790070e190dfe1568d9f0ea647ec8c189d482a7054c5758d5703d607a40d28d89043e0bcc1d291c6843f05540be817b02de05946d68be919d6341c24390511ff23dca0a9cb6f043e16940a98dab0be203e4155900b02320dfc20783ab08562ada2f8cb6f0be22a4c4f68ab722da10ac6cf81151e6517c61d58daa82a7087c2d28b6f078a473c79980f9022a044c0a9421f843e36ac8ee82ab1b3e0eac5498a65052627b210fd1dd03a703e485f82ab15c5054e6cf81190c4e31f46f4840d01ee150c31181530be2341c10281d3043e35ea8fec1911a5114b68fe852f0a5947f657d853113f946fe1e08dab237e2bac1c98af6a37f0f046d583ab237d47ee53c8a41053a27f28fcc09f0b7a31128c4c07f23122fa28f9c24d1b1147c61178d06a3c701fc0608be8925701ac495406d80da22f28eec24b1b11476e0e58d06895f038420c84aea3ab10d422251c7878a36aa8dfc3c115ba0e7c6d54ab7878a2adc1d88daa9ccb10d473246ed80d6108c3578e830dd946c624c91b099bf30ec66f81a91a4546c67319196a33b06940f4421f843e26d2296c52d13e9465e7238524a31f0744309518980d601a44905163a2c64616297852d13a1458e8b18a9c8d0f1a1c36a518385420a8c50546ed8dda3b0a1bcc379081d3b5e2998393016a3b5a8b6c3690526282a0a5c5b3029538261598e090d320fdc7419002a2b72f1405e8c6686d30a4414b89c4827f0e7c1b440f1827e03c28acd1b510b92056296881481e303c411351578a4e3a8a7c4c5111bca3e248ea5155851245246f251158b3e))) (q (q (ReplayFast.packedGroup 6 0x1b603684bc845308a467c44b18a3e3d12252c3ab15dd017602e9078891b41c4245d0731aa5096e6668bc502ba35420f6c1ed1789017e1508aac80bb12c412d805f00b907b60f68d4e88b736740618c4080ab0bcc1e2405180a20152114c2291999017602e84f0877b12ac2a58547157214147748e5886df0ec43c443438942011472f81e102710c4612891c2859b0b346d182fb17c10b3617a82f717c90b2616882e685770f2c5a042a3875e0e6456e42678bd6123c28142378a0e218a114c157178908168ad8c2883db030463341e79ece04620d7d13b0889046e137858104090376122897c819b0ea46ec8069205d02862d48246810b1014222406d87fa175a000ce370001013617982dc8063355c0268031037e0372018c04d1aae1584036834116de33ac05081551b1203345f490691a0e05646d6848f062239d481982f306420c6c2e48da5081e0214018848d059234a432c864d023631140cfc1a90a69046e0198eee819b33ac27d856100c6055c81682a31a0e12ac1168236814333ac0268d5700da0d040508be9010a34a40668c45005606a429a86491c46373409684871b4a36b40bf831b1ce903762b081e8814301346ab80a11b5603340618c44819b15840e181e8814333ac036834106b20d746d28c45091a021469481a90a6a3f8482840859aae2dbc0d880838ace116a029c507033d01366ab806d068236bc026834317d2014c6d680831a0e056c0428c45017a31f482792091daa36941ac83bc810b12945f4834106ba0d7c6d58da523ae1544242822909e5020e6ab804d06862fa40df815f1bf231140618fc71b55014e6ab915d009b36bc6ab806d19d6014c0418dad0142341c0268c7d209e34a40d48c4506ba0d7c06e8dab1b4a1aa42a882f50dba3dca026cceb010636b40508d0702b2046c6d78d5700da0d0402690650cea1a9406e8c45010a00ac41480bf1b560d646d282bb059a033431a40dd890e0d041ae835f1b56369401884e8814336bc0418dad094a33ac24380531aae01b41a080a11a5206a4622835d06be36ac6d2855100620bd416486a30d5218fc36e8b4909a231f40d7902c814333ac2a28d57209e31f47db8c451052059c7e380dc8107014c67585451b5e355c03683410ada020c68384bb1a5248240d48c4506ba0d7c6d58da5014207b45f440a1891a00c40ab804905ee46f48314083891e15b41168e5d18fa459c08180831a5206a4622835d1b5603048518be88107122c2588169024a123c28085cf20da41e470b87b080a733ac036834103ce36b424380831a52014c683815901423114117c5351fc24132050c34106ba0d7c1b78daa80a702845f48daf09f2355c036834102ce36240298c45010a14d43238e3704ce047c63e81cf045e41c2029c053006646ea050c06d0682009c337864b0d5214d427980a0810733ac0f38545010502866d2835f1889020e6758dad090e355c03683411f6e0414622800f000e020c01580a10c92388c6e6902d237636220f3cceb0a8a355c036856d097615240aa81e68a9334a46d7808102fe05a45f48d0724122eec8358c450cea0d7c334812d1b4912ee6ab856d19d6151425d81ed82fe07b206ec0bf1b5503361e980cd01ba416c65a44bb9aae413c63e8be90976355c8278c7d00da0d740608daa8a8b36bc6ab806d068206940e181b10a363114694808509f214d432486471c4638dc08f8267241231f41168dad090e41340aa81ea87bb0bec1ee4535805638d20d7c167009e0b9c8b390aa833f06bc0cf4191832231f21b7c7191b4908de6fa8548826b0c5471f407b80b23892036c06d026a0dbc6ab807b19d605c46fc407b96de355c0e1836f006602b42a28dad011e022c8798d29046e36ac03d856103ae2f447748f7c80f7121c6d58c7d1b5e15441b184f903a237ac37186db00f605548f0407b894a14d42688d0705e6059c03d45458ada123c2f644cf8ad6430a1b7cb6f1aae070c1b7803d1bf2380c24d815502be36b47aa8daf099e36ac2a88daf1a0e00f487080ad1a52482404584f918fa0d8c29a44cf838615cc2f680ac86df33ac2678dad090e40b41b78dab17d2355c0e18b6f23a600642a28327007e12643b68b6105d63c9a2a2c2fb03ae0dfc3c485611b4a36bc25284d10db21a941d484f2899f355c0e18b6f1c8e19e21b7cceb046f355c0e1857307822f4411b84fb1eaa125c30585e90a8d08de0e18237092e36c43058443219a022c056803b043232d211bc1c316de465a117c22f1b3d08d611a840e83af0ea44014135846e369424c836f03ae04d46ab41d7846e36941b790371b5a133c18b8dab09320bcc6228b6f19d615140d28d1703523d546948daf209e154463e85891a0e075c76445898b9e159e2f791128a8b08dc6d2836f206e36b426783171b5600e40368d57090e311401580850a8a19247118dcd02b236246838053237515161d480a086df355c11b8da506de06fc700436f86de355a29fc0910dbd12ee05e8c44846f355c11b85450687126c09ac1bf026908de6ab8c4519d62dbc11b81a91a52413c63e80bf1b5615cc29f4237988a133c2a2808519d61234179806d16de159c1a18dab0ae60c7c18e8dad0a7e34a42f88daf094a16245b7804f046e05540ac8d891a0e395c0a68233097508de27c8b6f025a199c7268e370002047c68381cf02ce) (ReplayFast.packedGroup 6 0x1b2474185db81da3e721f0c41f00d60ebc8d086c90d661abc74185db1f150d3e03783e10c9a1d941a7836d0e2e217443090b704fa179c43790dd0b52115c436464d8c9a1d9603783e1069e0db409f886910ba454c43746bb86da0f2c7c8464d80de0f8442f876110c10f861f0864d00de04fc86489b68c9b01bc1f0834f06da0f2c09f8f91051e26da1f0c7650ece25bc037813f069e0db41e5828b0bde204c197894707c21934371899907ce252a326c34f06da0f2c145813f131e193406c8c9312be0a947c8464d827e263c6ec86d10cae0d3c1b6811117ea0264326898487c30f2c1f086ba928f0a2c1a7836d0c1a04fc75d86330a2e263c7a084491bb20ea406c90210d8e01ac3568985068a0b141a54767869e0db409f8ded0b263c1416280d910d21bb43b3896501020b3c034896708924082434cded079609842f7863123611d9e09f896502820b3c4a78c9312cd1d96037876510d201ba376c3af0dda46823b2c2950bce0d3c1b6813f0eca1d9c795827d1af2257c42a8e8f07160ebc2cd898f220626121a3c3470d7925162098447133d0d3e4a38959128a04fc20984471e5e1b2474186c709ae256c522894f01c23c2c07e86cf07b2257c031806b0b0a0b1475d863112a610ac2768e15065223d41a784031025256e4a2813f0826111c79786d10d3e1b24741806f171a020409f8fc1127d256609f911700dd25164a28947027e104c2238f2f0d923a0c03780e11e16445c36780fd12de161403586831f41251e09f8413088e3cbc368869f00de2e3442e494583ca0a9414585ef235121ae0708fe68ec736048658ca88d770d54088413f827e01bc35d91ff12d504fe03786bb12d609f4435813f12b60acc34a836711e626946f183ed0ebe3c8a09fc06f0d7604fc4b547618bce09f475c46bb90d61aec4a389a48d771aec90589a68d7701bc4a2895b01da1d843b18969131625644d18ee70c620db475d80e108961aea4acc2990b4225624b4c06f128a256c14c85a10a2e268c4acc2b70d2a3a1c8734947928a256c037907b128d25163b0806f12b2336c4a2495992b20db44c189a492b325644b481e512d5260e41389a710d601bc09f896b054a03844c18245128e3e4414d8b5e9307209c4d3886b00de0204891894692d301bc07c87610ec625644b58969128a26942d482bb00b60f2c4098093144d25a64ac896b0ec2336a4acc13f00dd25164d38947053642dc15b896b0d320a947c886b3079647dc1b6413f827e209c4d3886b10d30a542f3827d1dea1d7e06c80e11e0a0db209fc9a5027e470485b89a6827f269485b89a723fe268c07c82ab0bd242fc08c8527015e07a415b8cb30d2a111477e86b5065e0cd409f89948ebb10cc2188262885f0e7420f8c8d1e950f9e1ce829b0cde10c42178a0d07e60f9a354c06b23420ebc35446a19f5e39c473d436d93361d74350896912b20db466d89a086db1a844b4895903ca02bc434841f00de1d7c3ae894505360adc34a869b0d3a1ad474386531d4e0db48b28f2f1bb6264c4c1897d1d9626724b4c869083e01bc4b489a114c70a64531499f9db23cba4b4c06f10d2107c350875d24161b6c4cf899d22ee1b2436886b31d061a7c7e28e9705711a864b4806f0d420a4c4a246a190d2107c6f386950d3a3a1c7538dd91bb646840c98f2f05fe26744c1839d0862264c35091670b6a26820abcbfd02ae342a5a0d1c51ad52cf62b8863288db11b481c833e9607065c7da4afb9e1a0e220ffd1c31d8e07fa31cc5a716790dbe76d917683af075c1b78acf074a2baa06fc0a702123d8a06dc0df01b618e2571ce6503452ade3bd8ea50d852a3e16082bf0645299603990e8946f0ecc064465d8cba3b0a098c42b0261088e8449095044607924c4cd3d04ae34624bec449088e0bfa499c0e1204124ae2888de51d02469247ccd2b1af9218e89086c890b345248f646ed8dda1b22425c2a5229120a64e68989142519be05a866e900703c47ab41318b4e04c23c4d0911bc91d5e0348e108e33018c70840f3a29203cc7b381971c811c2e1dc83268dc70f2c47546859fd61c2a337c39d0a661a12245c48b20c118461d4866e891b184424646278a9e189a1eec55107b9041e2828ffc819f041c06746dd87a2111236dd0911e290dfe1af837e8a7717ac29d441781f223e20cec3eb03390f1e20b83c6871f11241c741f988f607e236cc27d1ae91ae62138a428d171a2c84646a98e061b22025c04b06890896112821120051a9e7b88f1a83e70e7454740cf83e6033a348c4330862335a33ec1271f4604622f8c1e30be119c614882b28cdf112404f918a8cd30ebc1d48a8088430ec403586b30d5e3a0c2ed842088cb11947ee466382b22eda32cc5e71de91936035911c8c9714c4784463f852a410a132c5e704c918ee5a98b0f01862c6a313d16322e9188e83d89c68be306345dc45ed8186300a2e7c5cf181a030c64145cf818202f462545c98b9230840608c008b9302f40618c5e8b13002401d903e8a8b391c24042cd859a151211ac0a302123cf2119c2330469160e1ae83c4805300a4647458187260ea454d4567837213c22a4c0d503f915166d38be305f2368229acf270b063792283c0371cbd141616082c32279140e0078fa889e70dcc04a44f1811a3af2274c1c501163c4a268c251040512ee005801d01cd)) (q (ReplayFast.packedGroup 6 0x202440d838d1d3220aa1f9c29b022e2f1a0d1c1a30476145c006801508ae01e41c68103057e37b437c863112fe1d2440841a38476145c15f8ded071a107c4be8f2f0d923a0c11d845703461ffc43582fe83470fcc1c6841f12fa3cbc36886570d8a3a1c00680150476115c03c847700360ea422c8805212201ac3188cfd0f8a068c1dd8bc10bc60a548c780c888b30ea41c6800d002a08ec22b8079057e116403582c717e22fcc57a8bc888b30fcc11d8457222e105222bc103057e412220ad0910f750fce1c6841f04760afc6f6851707761f943ee90910752431467e87b70d8a1b242f182a11d0e1abc20a85270c2e0fcc2d08795216a10ac74d87d8882b107c86286d10cae040c16189eb1efe02bc8b287d8871b1c9c15f8ded21221954397871f222e1cd211dc2bf04761ce46f690910caa1cbc38f87351bbe1b147438f5307750b3e17a8bee847708ec22b883f059e0ea41d7881d082a202a167c457071a115c41f82cf088e42443e690b5211e0b5c28e884e88af08ec291845908ae10648bb86cb0dd60ecc15f8f350aaa12fc2938d0f13d64764057871888b31fb416183cd08b21e9427788130f91116616790b488af20ac167841f22ee1b1474382bf001a007c00d80151bda1f9485a8cfd211e1e742f18e851071105608182bf058602ac7e7435781c21052167c23b0a4611dc23891cf1a1e423c2a3423ba04a003423d801f08d604e48ca823b0e4e1fc43f287ed212e0ecc0708f97233e1b242c28e832122176c34182030f2a1d3412286e8847708ec13d9025079a0b0416787351062425c07090cf05723c443d2869901d216a4741840f01fa10ac0358808859f409411d827b06ae1ce4167883486af409411d827b06ae1cbc22391aa86af08ec13d8742859f111c20c88ef1e5d08ee037810308ee0b04235852504760d741ab852703d2026428280af059e424422b87c904fe355c31f862b108d115e04c8505015e0b3c848836d0f9a09fc6ab863f0c56213a1b6c2c3079a0ecc6b3834f8bfa1112167c7270fe23e1c3f6423ba04a086e8ca8110828315cc2b08d0e827f0a34037412192fa1162040c1031d560edc282406f810209ec1a7813f04760b3c0378121083e05041b6835312e21d544b79105051e16bc10d436d810209ec03788ef027e048422b82cf12be45841b683cb069e25842f4841f1e5e064c224895511d60e744ab4457827e048420f84570326124c2f4813f1bbe0db41e5808123820aac07c87010f1a042c77e83351ff6469a249c13f0242107c7978449069e26448bb893e88af020413d88ef00dd0486040806f04f623bc1a78871027e020413d806f059e21bc11d886107ae217c2d8841d1bbe3cbc0c9836d08920e2c4338121075e21921ebc41d06a70a4433881f10d2a1a743448ea70eba3cba167c06f04760d3c1a982cf12e10d4e3158352859f0b3c1a78f1d010209ec1a7813f1af23a4474783af06da26448d1898686a7020413d813f0b4a39fc4c0828f1d220db41e585931e0a37b4214849301ca175c73e835311ce139c7af42cf810208ec0a0827b069e04fc43888610bd218ac2d28e7f1302209c147885f03e23a448dc836d1bfa164c22b86e7112108ee145808082830d3c84787688103020409f823b211e1c54167836d079613d477c886f10da10748bb86cb0dd605047238f350dce13144324141827e020411d82cf06da13d4437841d0e2a423c77c886d22ee1b4434f86c90d6601bc2c290d110be23a40a082b8859f0f5c09f823b1bbe1b4434f806f010217a430186e5059d0f5e1eb813f1bbe1b243598413047617a4040860b0c5618b4437886d21a20ecc42f902b0a4e1c021ebc13f04760f5c0888099088e17a403780810b0a182c315862d10de21b41d9850b205602bc2938817051e329a1ebc13f1bbe1b4434f8081047617a403780d90d9e1614305862b0c5a21bc43683b32056149c85f82cfa2b2217a11dc081069e21c20a0c27d10c104867fd82cf0e2e1c54776408182420f5c152823b0d760d3c09f84471bbe1b24741916101c240844d586cf0d0601ac2c280810282261a11dc3d70242094411d88e887af01bc42e876507ae09f409f841f069e0ad48f2869d08923a9c4c88ddb127f145c4d443d78eca217449f83d70da124fe090813f083e377c0c98ddb0dc20db41ce85e92382265c371898c89eb164c27a4765869e25c409082ab0ec92176147876505260d3c4a6812123820a4c4a4813f083e45dc368869f104b09f415c476582420d3c4b8813f0b621d944b683b3104e25bc7ca87678a4e40aa3b2c34f238225c23afc6992369086e076813f12da25bc2e08ddb22c2259436486b906d9048603781210ebe086c3b28941093f0a446f3421b843617a4090813f083e1a6434e8e831d4e3f146ef80d906da04441e58f0506aa0fa424f824b2386328a3b2d1b500dd1d7e090821b027e107c2fa84611f1e1e343b24121843604844a782a91f22101c2028efb02310486037813f0ebe25540908dd88ebf01bc09f851705ae376c090c6d10d3e189449f411d823a0484110423b8252049c3aa85f504ed086e1a78961069e086c4d580ed027e08ec4c8875f198d08ee1a7821b13560d3c09f80ed0b82261c20f91a30ec9086e037813f043645841b6421b869e04fc8078987084e08ec521900d04351d96412836c8c9b) (ReplayFast.packedGroup 6 0x1ba0c0c10303421c8c0c091610fc5060608187230b6e0684091821b0302098c110824b047209ec55b42638b6e048c09487fb07c21f5c718810b02da2cf46c04239830216dc091812904960db437441818206086c3da85850302040c0d0841d04421fec2ce8f8b0de63a1c7cf8772830316140818723034210742db812702521e4c12590d103e2346c3798d7311e618147e482551add040e10d81030586098c3e781a1075a01bc1418cd31955040e13182390206086c3e9828d0c5a0602081c3ad00de0a0c13182c30472040c3e9862d23824772131c239069642f40d082bf04f2098c20f86950d3a1a247538f2f0d221e2a131c1a1057e0b0c13e8123024a42dc2f38295164a3bd415984330d2a1a24743826504c6184c3c3818d041a0734037828d197d09e613e82c3047218b48e0824b1b120db413c42c38472048c0948631058612ec654828d03030604037434b8a3201ba15fc34b057e08e41c686310342048c09483ad00de44fc16186970e5a135c3b18181821604343048180875b146411c438d8e76086c38e8239071a18b409491c10e36092c813438d869642dc39f434b84361c72161c2390c62048c09485931e0a042c6c042bf85220a4c14a873f04421daa0c0c127024604a40c0858a84f3048c0949028847309e411c821b0fa6068415f84310e3a107c797876f05831b4414d88f6857f09e411c821b0fa60b0c3b7829b0a5e1e0a13cc27904fa08e40d082bf0bce0a54159885505821a741f688491d4e45da160c2950bce09f45928e910566215422486990d3a0fdc1f68e831d4e0b0478280d902021cdc3958c1923461ca2160c83321ba1df215fc84d10a21cfc13e841f06a61ebc07c85a922a20a3c1d98d7884f309f411c81a1083a42dc426823b91de45da11cc1a1057e08e411d827d04420f5c16b423b84720b0415f827904fa08841a581a1024604a4125871b075a1e5c213836d1d5e4024302823a86db048c094810b1b12180c3bd434b84fa0f5c0d042398582068415f860d0586086c11c859f083a45dc76786c90f721ae438e42c1857e0b0430681a104361f0c47d82388587086c3e542c1857e09f40d0841d04420b0c16083530f350b0e14882930ed50b0674881a0857f09e40d08849057e086c3e7827d23550afe10d87cf086610c41108ae70f5509e60d0862b1cfe0a3c13c821b003e1f2c3e18413088e4794209821b024604a413d82830ec601bc29184d70f7a1b1c8094279857e0b0413e8278858318ac093828d07e601ba15fce7f051e068410d876f04fa3a4400f877c84f318ac01842398fa608843c7421b8516040a0d0c1a104361e84110c5b1024a04a415580f90485086e11081a10bd2086c3e387e90472049c092812903e209e4037828d0a3234746808d7b0db238f46bb81cd0f0109e60d085e904361fa43e3829103e208e43c0818d04bf1a2c12f422183421fa473f828f0472049c094811704f2209c3e387810f4207c4157869511e61a24110825f0396063409f8c72850f17d4840423b824604a465141a18fd221140d0829b0f0106863f48845034208e613d827d02061f1a0d0c23905621a5474381a08473178c2f387c704370a2c84041a19dc621043988ef501b20384782882e83031d6c35f416d8216042409381232202330c03741038bde4202056c52300dd020620f91b5147a3caa00fc5e9079613d42c988911c8e0a34373401b801a049c7d14015850e01ba006c01b002a107400680ad057e4244081908f0f6e1c9c3fe83e107761f646528637084e12fc21d87f0802b1fb4006d091001a1f24006801b211e086a006d091003602b408182bf010216140d0823b001a1eec5fa80d921ae11243df85170a460ed43e681e906d9003600d80810b0a107426582bf015a02042c281a1003608ec5bc8bf501b2109c23d9091003e080c00682c1002a09f41eb88ef1c3a376c1c58325151e01dc0c08e0902da13ac147823905ad08ee00d91a110c617020d0d0910342006a040d091003602040d0c71f216e1952040c0ad057e0fa406c834b0036020420a90b716f102068d0806b1e49006e0408843015a020400f847f003642443e8873d083e1fe413e83530f5a423c67e80f910a6178c14a88551af2166c1d786a11019050614d8612815b02b429181410132423c040810305860b041dd83cd047606841c686330ac6210c74a8820879b33f42f19091211e02043fe87f90f6e1fb43ee859d054210744be8758834342441dd8cfd211e020415f810903420e3441b85ff0e810e3604088db19fa178c848908f071a25f479786c50da23a1c34f83cd0c4a1f521e6c29b1dc50e3610d87c8847705040e180ac843742dc42341a181021ff43fc87b70fda25f456d4141815a0a3410d40ad99fa08ec2fe801b001a02b400a801f2122068403782c308ee0f342358e7d0a4a050461a423b8a2e02048478015003e424400d800d034208ec3e4863308ad08ee28b8081211e18cc11d8099002a007c848801b001a06841c6845780de0eec1f9c1e9213d0e360818517212202043e887c50f9a111c1d9850b08a602bc6fa84148477145c00a801f2122006c00681a100de33f416183cd1cfa17f40f48c348347179c2da408182060034160801504760e3422b8079034620243f6806b08b23adc1db8081108e343c1dd856107e5116611d84570346))))) (q (q (q (ReplayFast.packedGroup 6 0xf8e0d283e2846b08d403744bb897601ba33cc1a52109020e0d2808289e306942784493892601ba240c48100dd11ee23d806e820b0694082444d834a113233bc1a51fb506760d2819c8ce32d1c0374659834a41f232ac1a51c71043e0d2810e8c4306946814617834a19e2309c1a51ea90d560d283548c0b06948f745f7834a3e322f9c1a51df50fae0d283ea8be3466403745bd834a3e3a2dac1a51f2100660d280188b5f1bd4037458b974a01ba2becd4100dd158e0d291128a8b069480e4535834a3f921f9c3f300dd14960d290228a4740ec0374521834a38a20cdc1a50335147e0d285bc8a3b0694474451b834a374a28cc1a51bad14460d28e1a89ab144403741c5838a01ba0dfc1bf00dd04e60d28138836706cc03741bd837a01ba0e1c1c300dd06e60dc806e815702ac03740a7814e01ba0dac1b500dd06c60d8806e8333066403740a3814601ba099c1a50265078e0d281e283c3078403744b58a3601ba161c52100dd0ace28f806e825f04bc03741c7838e01ba157c1a50dbd065e0cb806e851b17ac2ff82ae83d303e489641d9858601ba09dc1e916120a3453a88dd027601bc4fc82b3160e2aa483d82d709de076457f428d955209f414642b3851a07a45848aa9241609f453a428d907a04ec03781e916120a34159828f096a0b5c07c811909de17a4380852315d63bf47f68f47156a0fec2018b6706462d2a159c13b00de07a4584828d0bd20acc16b8701055603e45b284d485670acc57f8aa911ba10640708f22856704ec03781e916122aa400f88dd160e0acc34c8e8309de0b5c0768a4323be109c56744ef8bd20f2c38082ab01f213562918efc896b426455442af8a3e13ba12fc0ed19b907a646e81e914ea2aa413e829f05ae0a542f390b71dea2c1c070851d15fd07a62f78aa903d2183409d806f107a27e414d825f05ae03e415281e504ea3f0c0ec904703ee2bfc3c4851f0b660aec3198523210e356a12fcaa911ba04ec03789f90bde07a441e85a101da146457f83cb0a3e1e3483d907719ba41fc5838acf03de2bdc2158faf05d22c0c19d8475096107a609f813b95520a0c157828b034a04ec15281e9169e3e4209dcaa902762aa44fc82d7052e097c58381a505060a2c15886990d66405c57f83cb1f22092c15486331b11097e4fc8aa909aa2c2414d825f096a0aba26ace7f104e0a3c12f44b5834a0a940f48b511f21097e16b8aa9034a146457f8869155227e41418a75031a07c412f42af82762aa20efc4b5057d04ee53a827d11ba27e414982af02760b5c28c8367053e2bfc583801f161104ee53a827d11ba27e414982af0d323a0c35986951d0e19fc07c84d515fe0f2c28e8b0720022c242f482ab0e021e3408c85271dfa0df405781df1eb2472c09d8ff08a3b209c7828b0901b2196226ac41901c204041fb8edd1f3e2c1c4138b0883b3146416b82a513f2237441e828b03b20a6c58488e91cfe2c1c787852315d5076616b82a50bde0a2c13a818b03ca02bc070841913f20adc34a86990cfe1acc74181dd03b2040407e868309520fdc0359067126e3b745678677160e13b4355824509aa362a28cc8dd01c210644fc8fc51d061d7a282c1bb169e069c59740019c9a000207dc0fb04810036006910e89df003449544e7801a4042265c00d10b11316006867c846b003411a44bb801a14d2133c00d04cd12c60068a1c83cf00340f34493801a4552240c00d1f1111fe0068ee688f700342584477801a3fba23ac00d1d0111c60068f2088d7003477c4459801a3d9a22bc00d144d10ee006914a866f003419b4415801a32ea1f9c00d220d0fa600690b881f7003407d43e1801a25e21ebc00d12c50f360068f768777003479343ad801a385a1c9c00d11e10e3600685f2865b0034196436d801a15f2161c00d1bc90afe006848080430034010428997c615445f2426b9b3233940ae8bdc84d3187c55c4239991233320fec26b0c0e1804203901b1fa6339406981fd04d2373c1448d251fca01bc739823884d72adc361877b1b9e11d4079800704d60afc2fb8407022a09d416185230dbd0b0e55b86c30ef6373c2fb827508d2421c69f8d47042a332a15fc40b080e15742b788130a2e0cfc089838684d7362467282151b3503ce361877b1b9e034c0738ab70bee101c2008ea91cc63dd408182790f1a16b415f80f30362045413a40f38d861dec6e78ab70bee034c073878d080e10047548e631eea040c13c85ad057e1dfc0e3800d0ef61b0c55b80d301ce373c2fb878d020609e420384011d52398c7ba85ad057e09ac07942bf9b9e11d4234806f0a4a15c42ae88ed012a327213cc00d080e015c707802084c700341e5897b0a89025e006840f143a044c04b423f99ee06a46284239835230fa0e5cb35088906060d0818107260e7457541a1873e0eac1d98adc83032bdc1d48ade8207040c0d087e304721e4c10d87b503e206043fa8127024a04a439184bb01c2326464a8b27047e1694315877303960634629806f0a46188211fc7930f6a0a7c3fd41a18206068410d87b504721e4c0c087f51e0a1c8c131823f0ff5098e08181810fea10a42c982391e02007a11fc0ed083e03647cd4239820608e410d87b48473040c0c087f50e4616a40d08127001604940948013044203e43fd823f048a1d2c3b980770c6e01a43f785190be2) (q (ReplayFast.packedGroup 6 0x1b0c3038fd28efb330410c8d0c859f0b3c5f68db305f236da167c2cf17d60bec6da42cf85ee0b3a2cbc58f0b2e0afa3bdca850ed703844544769806e14223b2c42923350a8615090e513711d8e20f8e9e8b031604549442f816a10ba3aec41f23211d6e5ec905317551d662d48ded0852466c7254353883e0d4a3a9c6312339017e3a989d500be293a3aaca51053e2ac23a6c17b03c51d261e5917883f3024c02d81f884870aac1214739872618a21bcc379088916ae31491b30b55090e07c82428e6f174c88d465587961b8c8a3422b843a3c7a0bbc1770ca904ce1158161026514f6222873904322caa150c877112e0a8445b406f80de182a28ad125088908fe11f8d3887af1cdc61643b787960edc19a85150a7a0f5a3a1c2ab217e03e477e41af9c8e39cc0d7473f99e206b462645bd9f9a16f466f473d8752032c32986cb0dc1176622389328baf19a4841415b99e633040ad8bae8143175c05085d88e770ebc8bf420d81c21a0a0d4ccf51a6e06a46274209841a0824593821316610826104820716451c6e58d8b4f035a2cba106cb5b166608345944577809e0082291c2830695089620e8297044912562b9919c890301047c1427582de078a023c04704ea3d8409f42758796011c02283d101ce011c7b083cb0a46250a100c0a30041011e2bb80470e361aec5a6413988820f3c1e8827504ee0a94100404787f6100c1948495064a12042bb83330e3604e432a804716991c6e1998481027e0442240c123079e100c1fd80411f0a0ca48e48495027212022bbc3cb07a243dc20183fb0e360ca4192857702e607aa38dc33323d604422dec5bd03561c6a39ccb3708891cde6a781ad199d1cd636180d30ef51cbe7238c910e5b17f4739472998c631842a88c5e8b7b16f461d464985f619246c74727926204ec1d5892e8e470fec20183228e3f014403b471b998a307c0d68d228e3315cc37945bd983e069c60943eb8b7a0fac22245e1802e002410f41339c4e04cc00485e08e2f1c5c69d4533820a001c8d7442f8a6610ba38bc33318691c56048810506951bfe0ae8b368dd31ba4305422581da0adc88a86950d3223cc74182248df3025428c462f809e01e229bc62f0bd214dc30541dd8cfe077231cc62b13023c0c31c854107591bd622491e6898b1ea415b427381f20a940f2827504e6013c0fa84c48d7f3c14538402b835200aa117c1a9045d01b62d3806c81bf02ac06f446d887e11b22c4c39f195d00f601e85888c8f398437945db8182191a20cc4190bb51476110851c8a7f049435f40ef802a14fa067c0ef019d13a601e84e882d705ac7cc46db84361b6a379ccc3038d04a6094857b057d08d6053823489770acc25d46e98bd611c2373c2950bce038413e8ef48dbf15c40e346d9937602d452546cfa0322ea20e7c1d5039e2ec22f6c571198513be1c08387022e396a226cc2718ca02fc6a143a386720e8c71542af8b7a0abc201844c8747191c5cc433989de17b203cc339074601e227cc17f03d5065627c808903291afe045805900411aee0ba8ef286a709f41a9466786e2483a330c6610ef5193607c85488c930be417a8bd68c8f02fc5c244ef818213ba2f6c5ed18d5117e6798cb90432372a107ccc91936086469c419f965a2d7459b820f16fd047e6a2815d1995021e3268f18805700ac04340018002199a043c087033e19243238e231c6e373422f811e848716c412146b999e2371c10c8cb68d5707c46bf46a187520eac09d466182161ba22d9c62f1c3d149614791e48a3317bc87544ef98d602f4616441788ea0aea1cac56d0ae2176213dcc39181e08446284263994234f41088d6c833734bc62481a919d9027e04f813f04f6098c472813b1166066c46586e10da21a7c1ca88a308c206c44408b4f2232451c16b439584f604ec459819b082e232a0cdc0ad013f098c47288b304f61cdc09d809f0516147490582d711c6107437f82b90b0a1a7475391a10dc2377c45f88cb1d5a236204fc26311ca22cc4518881052606342f4827b233a066c05780b511a60e5468881bb021a23ac60e809f11950e5628c85250cc243320cdc39503362c842b143959a26045c62e427b84f60a0c459427b84f6098c47288b3072a09f445184ef04c6239427a88e305ae167c45985e905660f2c39b8e5108c20aa40f7868503322204475839319ba3ac40748efc872b02b446c827b072a1a842d980a31fb20442350c26311ca09ec09d88b3014e044406c827d1eba228c90588e28b670e5413d88b30276377c368869f088e1cdc2d981110132142c057913503cd16ce13188e5027617a406c86cf0b0a182c3158f5d11c5077629381dc84c704ec45988810536098c2d982d68cc323ac8b9811716a1098e4a282628b6722cc1f388d30536168415b86950d3a3a1c753861523421b8429388bf22ce232a20bc6e10da21a7c886426391b204ec1e586ab114617bc1318429082d098e30686ab11460a2c2f782a504e607d413a81e5012203e439b88e30c66107475d85850b2e098c7c585b30dfa1a8475386608d5722cc07c827d216e238c2d482bb11022ba41f3869d11a63a9c1748661a34222fa2d1c5a30b4e0762146ca950cc22aba037c28d00dd13be277806e8a7f2c0c03741a5834a14fa006c00d00dd037e06f806e8d173f7c037467da1be01ba265c4cb00dd) (ReplayFast.packedGroup 6 0x1f044ef47d9854a43aa3dec701213a1ac2351c4c9076245a22c0c10308fd088e12782228ad715a42b58580835306a435146cf8f9e1ef417d86ce84731f6410a82388b031ea41eb82f708bd07ce2c083a903e51d1e0818536849318ac406401f9226243c3a382491022243400f847f1222377c368869f0c4a23fa00fc2d712262044486801f122e0ecc487829504fa35e442b401f8492244c48787471cfe14dc00f828f1039204612488112416245a408c90f1036078c1418810903b2514488481b921e0d2c16b891311fe1f0614d852f056e1e0c34e84310f81092640d82d70696078c4878249050613a240dc913121e245420e91770da21a7c85e8249015a244c48a890f102e0a3c1d9854f11fe07ac149829b169a350c48689170fca204c28c84f306e242ea408c24709d120364c085e90c16125c2c681030799202e7ec81109013045c1c148058662411210bc82d042e3b7a3ffcfb704210b3620883e511b5005600a82cc8e33005438c4209802a082239ac0150e691b3e00a86ce8e37005438d4139802a04e228ac0150a2916f600a85bc80df00540374273802a09ca29bc0150a6d13be00a84ee80f3005403c41ed802a07b2317c0150c5d1ba600a86e88bdb00542f646df802a1b7a2bec0150af9141600a8504896f005425b425d802a0972143c015050d03ce00a80f2851300541444239802a08e23fec015109513d600a84f4832300540c841ff802a07fa006c01500191fe600a90fa8d170054345467d802a19f2265c0150995122e00a848a891b0054246403d802a00f23f8c0151ae1116e00a845a84b7005412d4205802a08123f6c015215d1f9600a903c8fc7005461a47dd802a3ed22d6c0150b591f6600a8c3288fb005423e4647802a191a2cac0150b291dde00a87768fab005472847d1802a3f523e7c0151a2911ae00a846a88c3005423047cd802a32a23e5c01521fd17c600a85f08f9300547d647c5802a45223e1c0151e811efe00a90a88f7b005467347bb802a30521fcc01507f11bce00a86f28f6f00547dc451d802a14723d7c01516391eb600a8b388f5700545b5460b802a182a3d4c0151b491e9600a8d4c8f3b00546d0479b802a31ea3cbc01516d91e5600a8da88f2700545f3478b802a36ba3c4c01516651e1e00a8c9e8efb00545a7475b802a352a3a0c01516d11c5e00a8b108ddf00545b246bb802a2dba088c0150221071e00a81c68d7300545ef46a5802a3552351c01519f119d600a8ccc8c1300546a74607802a310a302c0151711180600a8be28bef00546c245f3802a30a22bbc0151789156e00a8c0684ef005413b4271802a09c229ec0151a4d144600a8d288a1f00546914509802a344227fc015173513f600a8c7689d3005469f4491802a30ea244c01517a911a600a8d8288cf0054622445f802a36aa1f1c0151b590f7600a8d8887af00545f443bf802a35ea1a0c01518f90b2e00a8d9e8517005438b4281802a0a046d88ceb1b0208648768cb4835734d40d58c4c84f700546ab42759a5a34c2112c59f044908fe21584dd1ca90846108823e84c7145c8ce423f802a08fc00a80ad0bfa084437985051ce5047e08f81ba847f34ec056422b802a02b410886f30a0a17a47394229802a3092108c517233a02b2107cce1002a084c6c241b7802a28aa018c015006106a600a90351aa1069e00a8228810b17d40428eb0833f00fc1f1419b892204a20afc0150552101c20285f3023104fe00a83d68267005469d410d8076436a085c103057d0286050850f09aa14042868e47021a042a08fc015166e069c5b7410b802a042a086c40309f613a402383be8217467428240a18a1e13fc26a84fb0a1a119c0508f3b0bee060427f850109fa072c72380151689028619980a10a1e143427e84ff08ce135428081d700fa1cbc0e581a70375028600a850f0a1a13f427f81d716d2111203ec01519e236ac0d38d34805300545708c8a8047047c3ad4015827e182400a80230052043411f402984ea181c3048d6c8047181c00a86091b3500563038023027e042c6a486071f5618147b0858505160054290815f17ba34146588d91215a366410880291ae61a8c2888e4d0455008e09f810d0c0e0a2c2c28023033e00540db855b0216180403e820f0a7a02840b2817d08be120c09982630352158413d86b905960d044758e6303360c9c76a818d072d0b2e30381b70ab6158400a861309320c9c0eb427b8ac2393c86a42638216181c0db855b01420594099817d08be083c03e83dd092a1ae2099c60704c6325a050c607036e078c2ad402384ea15140bb8f610b0a0a2c30380a10a1214440998023043a09ec234857709120b2c6b44577802a181c5e742cb85f23c7c3a086750d4a0b2a234c60719fd09ee3038d6084c7181c3be40a18c0e098a03ec0150c0e2ebc5d3821917fd005608687890f0e043400a40378066022c2bb401582161e24303878b0f2600dc37786bb0a0e394c234827b049e028400a8f6b00f91e4e3c4810b0c0e303c60b82190c1231423c5c1b70c0e05ec0ba855b027d1e263c4813e847f06dc303823e8f13181c3c481b70132156c0f1817b0c12042c7e94789806e142409f47878c0e30fa283c1750a0d06de14581b6810f111c209808686a30d4433340a18c0e0282383c4f70e0e0ada3c0c1b10a311dfe1ff8f3e8d87))) (q (q (ReplayFast.packedGroup 6 0xaa423087d51cfe057c1258685231a23ac1e281b11a85057e23085f502be158a0e8c10d0526037c08680811dca2222080c0df00b6230c02d810d010228a46ed86d10d3e46d44f34081821a016c040810114c2203c2a780f903ca0a9406f88c3015e376c20f87571f0e1b24496809904761acc7418111050603640a58ad90c6625dc340410180b6020406f810d13ce230c6ed80a98da21a7c312408181be0ecc04085e9104e1c043b388c08103037c6ed86cb0dd60ecc2f48f6f0e0101ee1cd86431d123d9202dc103020201ec086808100b602a443c82a503ca03e406f80af083e08ec3ab8283120a052e7a48245029607dc0ec4101821a020408088890b420a6415b86950d3a3a1c753845108623ec406f4101821a016c06f841f14c626c2040c07b00b606344f1405b80f6043402d8081032a027a040c10d00b6037c16c828301021bd405688b881030b04086405b821a0a6c06f841f0102016c29782b7147a1e0a02dc0df083e0434081807b01520adc34a86990d3a3a1c7418ea71e5e377c21883f1020203640c682d700b62b2a0c6c195021901ee086807b04fa26f444c80df031a29740c8c3b31bb614bc65e418d821a1ee4054847f0562296203dc10d01be02a403d87b91132107c4de829b05b2479452e844708fe296203dc10d01be02a42f382950c7e0ad434a869d0d123a1c753845107da47940c98433089209940c6807b01be0ecc4f1407b8716149c31882cb0322045c1b189dd070a01ea0c6c10d052a02a40c681d1032218c405681d6844f038426240a98c1a043406f80a9044e2b543e089e485b30a6c5fc90dd07da10c48f24281880610fc4048b70821b043406f88a9083e2a248bb86cb0dd645f416c8a8d0de22732086c0df05b21f5c1df8a8508fe22a41db8f650d921acc1408a8b083e2a347c585850a2e0f2c2b7834b0ae217f43e18621021a04fa1dbc73b076e19a2140c0df05b21f5c1df8a8508fe2a2c454841f151a0a042c28f8b0dfa3a9c70e85170cd10a061df8a850b5a3aec1a58517148e188414043bf81be104c22383d31bbe1b1c26b83bf0b0a1dec1ed43bf877e2a2c06f844705b22a341f18a471d7618c45448829077e2a2c1f18a470fae037c6ef88a90bde1b2474180f9054a07943ec87b1012208344908245029604140ec43e3877e2a2c06f8ddf0d923a0c3628e870826111c16c8a8d0d4e284c4e68f53151218c47bc88a9041a24821dfc0df1bbe1b1c26b876b1e590d9608b8e0c85b30b641b2807b01be45f44548f650d961bac5448f8113990d9606f82d922fa22a41248a8b06ca0f2c1a68a8486cb17a44758365148e273406f82d922fa22a47b286c511e61d0c4548a1301da0a74769436581be0b648be88a91eca1b2474184612416451c5458a131d8a03647db811085b31f5c20a807b01be22a420f85170696273454080b50c2109fe2c2860a815342dc2db860d01be02a42a7863304fe43044de427f84fe16746ed86c90d6625dc6f0427f883a45dc3628e8711fa21e2054c5b70152037c85b89b7053626f2054c60d04fe18cc13f80df083a3aec2c28f8b22820a6c4f1405b83ca03e42d482bb00b6449c06b87772116044401080a923a10ac614d8944832b17bc13f854f04a2086c36d82270a2e11fc318834b05b23aec2868477075a128c14186bb0f520f8c2da8563090a1334288828b0dae158471b878b032a045c1a0427f81be08ac13f88c322c22b341e582b1054a31e2158c8c3145241ec4f3427f81be17bc13f81e50e2a1f6213fc27f22a626c213fc41d14c508ae2db8436844f2b64113829b13c9089e06f82b70d3a145c75386e11575037e06f8a5b100e08ac2fa87d50db604ec11387010a3a07dc1b282b30799089e06f8a5b04562a1c3ea81ef044e2b4445e8a250b3e097c4f0422b81be296c1158a25150e0a940f2822715a22b4c28c89e121821c5409d422b950e089c56888bd20f62782113c8bd04fe28940768a8704562b4c2d089e1053641fc15b8f2b0d2a17944798e870daa089c75f8615027645343188523032109fe543822b15a6278414d80df14b6079415280af056e1a5433f827f069614644e5813a84ff0a0c3ad8469048a078a115c0df2416296a06fc9e1150e037c569827f0c562b4413e85e904a20a4c158869511e60efc51280f9055616c435887010dde11a482e909b04561d6c0b79138877f3f2445e427f950e09f406f8ad30bd2094437281ff144a07c41df40df950e037c85b8ad081bf2a1c45e85e7052a278413e86e715923bd421480d90222037c5438251031a09fc32c85110ea61422235c0d902210806053820086cb42fc29386b1015e0f0c03d8365137a278428e838f015a27721b2c6b10c5e0d9452d851d08c202b48a381b1037218ea1b2c52700f60e6c1b28f6c80f72b0403d8ac515061074400880d157e0f2c40d846b158608ec40b827d05060a3c52b80ad0fc9206e4068abf079601ec5628a83083a2b1c85b8a6314ae288c2f788130fb2025440d85851d76145c319481b950601ec562841d0b3a382c14d89de901b22ec03d9161158901ee45d880d157e2a0c03d8a571036288c41386e7158d206e4068a45157d20463648e83083101ee4068abf1bbe1b2474185ef00f62914511407b83ca0a9407c85a90fb201ec1068241048a24a2406c801150613d423f8ac71586) (ReplayFast.packedGroup 6 0x64014832706aa00fc1e5915e8053078c0b8874d00ea13c4361912b0c06047a00cc019021217848ce81e3088617bc06281f3059e05c42ff8028803300642f0867903c6467427582e7033e00dc38542cf8506003a07dd17101f50b26211865d07b10a7e741870312ea03f2145cf950c662d02132ca9b0a6227520e4c09f03e204ea03fc8b1053e286a036c533036900ee01d806d069618c42c98111101615140828228807701b4081850d08ee164423a858d08e2145c1a586310b260ccc8788fb7036e184c2b9807d00763fa402d851f039100ee0f181650e9a01fc01d824d8506175a036c6310696144c28b824d00320ccc37481b709b2078c309839502ca01b2126c6310a2e144c1a5824d03c6184c1ca856d02ca040c03686e8849b18c41a5824d036d096e199824d8a661f8a10cc3a90892462a102c2cf033907b6307805a8393461c5ee41a99aba0be46b1408f885207241f4403b89ba0992009c08f06a1003e009800f007615cc2b68014834f0304061855a81171804045879a80a70a9c84a811100a61fe2087c08b07621e6a009c0130075022e06080bd0c0d00ee8ce800e8027004c00785730115004e24c800f06be004c20e85730ada1db2009c37f06be126400782ed05d20c1c20e857105ce004a007c10f00760d7c24c841d06fe0b8421383cb02060ccc0db8569001e15bc2fe860314ca375421d41598652016a01dc03b002a123c0ac8031021e1df439741598ad209ea01dc1a9034e043c33a835d0142324424b86a502b2087c01d82190f0d0566087877d000e056413d41a98666043e13d80df021e1df42fe8e4e821f0814087877d093606a47238c908353037c0d3c56f04f505661ae85fd2255054604983bb0f19037e2bb8609018617ca03fc01503c2145c03f819f011715c414583d680ff15c4009c3d708be03041a04011894e05647f9400f801e15a42478109082a37e4008835d0b060d6c26782f3034e1df433a87a50e5e28bc30187ec8023003c2b4848f082a1df4304872f01561c9c0eb81a7064206a2007c00f082a0044009877d0e59004e20a85670a110046009800f082a069c06f807f06ba00441fd842b0c66186c85f8fb7049a143a03fc41503da0054045835f007e087c39381b90a79004e009856f082a037c20981ed0efe0d7c3b68ab507fa0ba41644013806647847e6400f9bf2062c007803302a20fec4a8830123c201fc009842b063a079c7e68e3d042237cc1f84151801e01fc007841502a20d742b7877d035300cc723871f0bfa040c89582b30b4605ae1c9863282a3003c019815106461024201871e82a3003c084835f04b63dea007c0df082a37e400781a9031604243be81510856109c170801506ba15bc1e086330c0617f430d87ed088a1c0448383730915054606f801103da1dfc73382c8802304241ae856f086623d2007c18b021210543be816b01be00440078ff506be10ca008c0df082a069c3be842b084e0b8400a835d0ade18cc30d84610c0642fc3f6848d120d003e06f8e47024a0544002800f00220bb48a78329081e15bc24c839308ea18ca0b5c41502d613a2219c2e104b7180c3e140df80b60dfc06f85830029069e6fc81a704b641d42e984e8883b0284648441583c6070a209c19d01bf15ac06f4015864e005402d43f19f960d3a1f1c6f30e36020a1edcddf0d8e1ab476f80d9068d0e8675d834b0c650d1e1d082c7068d0f1615586b10e02139c1e88efc877f11641c98efd0c510ede0dd8b7104aa1d021d6c07300b5080e15580d304062cb46f790a11c921c021cdc2e900b50e5e906805a870b0e6c40a86c51ec90d8e6fa805a80b30014007805903cd0cfe3248d9285b30cfc40942b5975a18041038bd2821f043c379428b88ce030c22f42659d66395211dc42b1685011e1e580471c7508ae38c87ba844b164c30541d18d9e0676193805a832b0eb4305418d8b86171c23a84a10e69057e79d805a821b18045f6825317a5040608b84fc81bf12dc2b7801481030ec487e405b8102016c08080df0f7217a4316834b19a214dc305819d0515037e02d8081021a09f43a3862d2382092c1ee40818102057c56a810d00b6037c0c685e9056e1a747538ddf1c3a2b2c0eb86e3234d0636040810d0202297414989e282bf043406f8081020229740af82d706a6027a0afc82700b7037c02d88c3021a107c0808a6101022b5c4f38293056e1a5434e86891d4e43147978abd0d2212d2080c18d0102016c56b815f0102016c08082a9031a2b5a080c5ef0102016c08088c3013e08ac2d988c082030434040805b0202065456b410182020d2c905810d01be020456a822505ae458456580ad0f790406040805b13ce278c11585b313c90206080808104ca08ec0e885f505b203b406f83630cfa1d7406c86bd01320ad21b1c10d05b2037c1478ee485b304040e882a905b222e41d58081021a21e414b854f01be0f1440b8dbb0c56230216cc23b0159074606f81d1113204340408ddb0da21a7c8da89bc85970444160c09901460ad60538f87050f02bc0f3426583a2040414387b884770744080854f021a08ec06f8e7f241609241478899072e0a0c6bc423b8202057c08680df0102074452f8899044a26f20e8c1d101bd07c676c8f6483a30434040829104fa07c459d408181be02041d981010a9e26c40e88a050bea)) (q (ReplayFast.packedGroup 6 0x294404f875505ae0bb42d482f3154a03846ef8e2d0d8a1b242c28e871d060834492824513ae3e7c1fb8ec304490bce0a5828d013e1d5416b82ed0b5203e409d8ab11bda3c1415d82c501b2275c2178a9d0dda0e6a146c28d154a13d4176428d8276027c2f491611c5a2abc2c2862b0c15098604c846a844b04fc08f85dc82970bb40a5809f027617bc05082251d762a5455285850d42467a0a5c28d1562098404f813b03ca03e415287ef22e218cc01485ef13ae10bc0a58a9d124a0dec03482bb0bb22a92130c28d04c218cc16b82f3154a027c522813a85e7027c16b8f0501b204ec0508c93152909860508a9505da0b5c179826115490bce04f813b10221b82146c5f505e610f43d38df1080a12cc7ac828c85e718ac176c0a1051907661cd83828017002c0ec42eb867e0672077c0ef0f6d0ba601483a0831b00740c642e78bea195216fc98904f50b7601484ba85b700a424942d58b521d92168c0290f010b3e2f686de857f00a433840ef805203ba159c02909a90a0e014834a84f300a4159426385e60f0a12dc2f30859093617982de848f0bcc16d405b8656016a11fc32300b508e6192805a84570b5402d4211876a016a0fcc3b900b507ce18a805a83d30c5c02d41e3861e016a0ebc30b00b50746183805a838f13ac02d407580ea016a0dbc4e100b506d6272805a8357137402d41a98636016a0cfc31f00b5061e189805a82ef0c7402d416b884e016a0adc2ed00b5055e175805a827f10ac02d41378052168a09ac02908f503160628bfa8267056c07ac15702ba198a06bc0f501ad04c6260852b0aa504ae201910a823f13b402d4105a14e3ac2050c029015901ce6498a6680af015c5c580bf1739015e06080c31811011e63f8c47017a2fb2022cfd70221003601e80290246011402389431c7e0034725813700ae164c78285a30eb201cc752853b00f206d40b0813705d612f411f85930b02048c0148131038a3fb408f407980520762039c029008a250c02b8593036a07142f7800d026e048c2d18e4b0b023c140b78e3f007a01cc1838e7b01a209e408f4057801a092c4a180450942392c0b781371c7e011c01e8057060e092c09180a080af00a40e284d5084e048c72a832b07460eec0ec859703f21112006c1231c7e015c0068e4b09c200a44a1858f03b1003602b813500f201142508e3f1286048c01e80291c961b3427584e1001a13540e283a302d601147258e3f0942250c09184e10776431c213804706120b440688e0f0041015e03c89430942048c01e802900ae003408287f1038a06d44a18e3f05d6109c02380450246392c0c384b9012d041671f84a11286048c0148057001a0bac022842700f2011c01e8e6d1c96061c25c81230209015e02b8e6d06660442082c0290222028c2584057824612844a18e3f084e041402b8123005213541a5816a80af00f402289431c7e01e486385fd00ae01ce01481c5084e048c72a832b09760bb406980210f1a024c1d140579286011486381231c7e0c1c73d80d10256015c03980208257250c71f83071cf600a40da81c506960114091811fa40242cc22c41058052164c2d185dc80f300a40df407381261e32037c20f195900f66c3830b00723dec01e806f0c0639b403983dd19ca084c65840738052135408185970b26109c1e581e9049501be0828103005201e42138eaf02060f2c01482b309aa092c123806f00e605ec2fe841701a20084100811e820b109c75783cb020a03ce33080f31f79047e70981c6820b040c050c02900f100f601c80290942011c4a18e3f20960c2c0df81c5036a17c42838073007901e61f980f91cf500f601481bf038a113401e81131cf500f601481bf038a11341a584d5084e048c20683f308ea04441f48093088a0db42fe84b3070206046cb402980521da400c83e31f6e00a401e8769042100f60148033043e006405080788053028400c81b7020a02840148019007a1ffc7db841d0932123c0e891d908c218ca01ec5fd020a02840148673007a0844247841c807b041405080290032180c33982110a0a44ac29a803f03a24764319861b0e0200f2082c0a100320f8a050c3330a8a0442014c00f0506028428b8019036e15a42b78029020a3edc3e741058bae07cc193900505c100a600c85170142003c0db856f0ad2180c2898239010604fc021802905b9028600c80a1020a15bc12d41059ec2006404140a18ad2048c2868513003214840bb851b09b60afc374857b08f9023669682f505f62ef2041c32700b6020c04681a91795023617a82fb1791020e193805b1ac62f3417b8d5e80f314146ea85fd0265006603c8083011a0064115919c811b020c03c801903c646740b8800f0ae215cc0d540838a6601e400c919d0ae215cc03ec73f08bd01e603c808d020901e603c81e3092a0064041807d0ae24672041c0a10c2e006409581710106126c5d6805b1c7e10742b880c59b860be46df40798666084200cc0790032016c1d883af0a2e04ea03cc01900b60e641d283af03c60e2c56e81d7018a003c3a6817100f2140c00282af0b790316126801984c60062041ce031ec20c9a01bcf950c6500661c581e3233a13ac00c8111005205c403a80830e4600da041d19d22be0f2c01bc571010608a2014c38b001e0c9c021915f200a0a0c0f94019a33a078c275838b0212) (ReplayFast.packedGroup 6 0xa0c00581011d9e012c526816b14861b248bb404b8282167c76780ed084a1ecc6ef84470cbe1b1436386c91d3a1ab435990a51d6a130c260858707aa028452483a7009508960b08101044a295452989bb051b0ecc297902a844b08940804261847e00f402d42258282107c04f82250fa629fc508826102220364146806900d6247c0508785218a0ea466386c907ee1acc7df8de1097e1614141800b0c66182c2f580792056055c8ab428d8282408422480a114d50986112802901561e140a0841f218a1b4434f8099056e050420f90c50da2195c1d4809f142203e41478119015e031a121ce4b1c8a0f92112c225139202840a08a69075207c2112c14122a6167420f816105a6376c40b86c9051e1acc7c58585044a45bc0a04225828205ac7548eaf0206010c06c80e30eba03a408c80af09ce0e144e0422182020ecc7b742198072091a108c5270e71082e2ba81ea841312d4005414182c2028444d8141113a0cc408084491f621b1435a904510e9050608080a111360e9c104889f1f2e1b147438897013e221438e88750282082c15888a684171ac4380909b0a86082a104c0a1113604042248fb10d8a3a1c44b809f110a21d40a080a102021ef43e088a68283225c2f185e9114e14bc0a040db81b61a3a0facf071499072e24e824c827700ec005409f8506040404f800b0276229c0e588a520de205a0e5c4f51cfe227c0a4c28f128904ee08087c110e904064508101149e0524505813b11410586141800a8293072c48d81f50f8e03e43588029050617a485f8209047a090c0a4816102ca08d434542098d620aac07c8b2d0406162c77e41cb83ea22840e58a770506002c3698a0b0b62055407c82ab0d6244e485f41f78d321a6c741865301fa0984065418b852e46d409e8ef1031504060808a7683eb22845278a79039629dc212805f0b3a382c15b85850d2a3a1c77185e30c16076e14186328397040445041c982ae08fa0a5c62b0bd2182a080c03b149e072415b814b0d2a018c0358069027e246c08f81cb14f218ac08080dd1415072e08f813f0076002c7498a6d0736056402d8211001a076c0e58a0a83b7450c52741cb8b52091407c840f0e122cb4736820883930a3c73f805e8297293c262822701b21afa080c09f029629dc4e291b50d323a0c080414b813e04ee1b490ee820313d420c8a70815b0e6c1c3409f8052002c1d981f105220a5c147809f0ede0b0204fc00b01da11ac3ae407380520b2a005c00b05ae04ec04f814b03920284039814b00160b5c58c809f02760b9c579400b805201cc07c80ad054a17bc7a485190cfa07dc0cc800b05d2028416d849708ca06e43a4811105b20f7c81c400b813e02b401482a51e9207dc0fa81e5015e1ff409d841f0b52002c35e858b1e0a0264053897d0432142c27381ca801700a42f7867d01b2023c71980e7017600d4021800b01420bbc4be902100d604fc0d58158811f0f2c04740ad80e6027c09d814b044a02b40f883a901422bca056c22503b6027c09d814b051a040405681f104420e2c1d78063023e0bb609f839b00b5040614681db048a089404f814b027609f40f8822108d20304080428d844a04ec04f814b051a42dc0508af105cf1a840f8428d8276052c4e3915314f508961128073051a052a0edc073013e052c0ed806904420894146ca01052629f2112c14b052a3cda110c13b00e6027c20f802902960adc0f884c50d3a0ea406c8ea70b163cbc57984310e0d076e039809f029607ac07c813b1216247449e9057085e454c13e81f1126a24ec3be827b09d20ebc1cd85a92301072614c8ae4815b01cc09d8a7d138e10bc5374073813e0724056843f0bd201cc0d741cb873a2b7a056c5e90052052c056809f0276107c147878d039602ac4be899e8397027c0e4c11101b202840e5407380e607220e5c0ad05560b5c0a5813b083e03b47e287631d061d7c0ed41c9815a0aac16b828f029604ec04f811701da17041cd8387071607c2039c2490bd200a40568e3d0a861504050860b04f204a40398111038a1f32039c0d9015a0aac16b82a90276027c0e58072815b072411086b10bd21c04056837d0a861114105c3cf00f102b605681ef81420f02056c1c90d6202b42f487010a4e02bc09d80a103de299c1c78a6e83df072435885e90e0202b482e80a1213607bc35083b683df072435885e90e0204ec0a580a115be27bc84d839d05262dc20edcb3f027507260e4814b013e0b5c0568e7f0c4629ea0e4c14b013e072416b41cb813e052c0e4c3530275062e076806909ed02b604f814b039217d438085270d6202bc28e821d08c2062c3ea813b083e482c111815503de0fd41fb80ad1eca1b1436486d10cfe1ad4359869f0cae0dac15c80c7013216bc0e582250b7e16ec24180a103b61ef44fb41db83b60324253806500d6082a112cafd05ce2c120e5c09f02760f4c8b08e2d23262bf410a837d06ee072a056d20b013e04ec1d480ad22c2028457841ef813e1ac4057813b083e07bc29c80ac83df3d943b186d101b2195c76686bc815b14740f780ad1d8107be09d83a903bb028417f41c988c2062c3ea81ef0bea04ec04f841f02960b5c076920b044a0a5c12f91b5039213dc2cd8695018207743144225827627fc7a6813b01da17040b58a430d921b8405089ee82970a34558813b0296)))) (q (q (q (ReplayFast.packedGroup 6 0x2cdc58f8139035a06c45ac40f58232023c0038009006a028405b8043009a043c1418f4900520664005826f0e0a13cc07a860b033611942e6846d1f75043e04780070012146405b40f58392067205bc10f006202dc07a845d0c15043e00f844115c203d4571859481eb007c57180e581ca23e205bc01f165a02da047c0a1011d039612a82531a41023e026808f01cd031600f8295137102de5ae825316e5024e00586a107662062047c08f016e046404980b9009a00741e880d304e2007c06282df04e2007c2ca91bb021d031613c8271003e16540728fd704e2007c2ca80c502fa043a062c271003e165401481e10016031402a837706e60dd40ac8445027e0eec751824b021d03163df83b10339023e08c8093021243d407a84e707a2054404780c481eb04940b687c503d6007c3e881570ada03d20abc7c5003e1d443a587450e26065414981f082a302dc0848647069607aa05bc119012602dc05c814380360f44069813b9e922b8a097c3e1036e096c256410f9b1a095469240e59ab6094c69e40938232472c03ec0e7009b042408c83cb01c6039408184e7009a028414183c10302024c678807d025e37146b3810f03d504be77e854b0bea37bc11887bf003d043e6dd845f1b2e47a40be8bfb1b8609640d88d34812706041e08d670126467409781ea81270f0472f800d02e605c4049819c818b146c0d282288127050c06283a50545023e0d2849b0451013602680e30232040c07284e7050618cc05085e90f1a024c7e5404d823210a408180e5014237b48a28137009a0aec047815702a1030603183b1021e011c1298c75017a30da05fc13b00290176161824c80570e2c00583b1073e0eac1d980c102d200ac05f82090aa202b40d481eb185e2c6c247805d05ca27d20d4c155042230bc0d4817918560734608421182aa46740b381b102fe306c61184a920bd082605f8c3103d605ec61e402b8716002c0608169075600ac6068c6f03d646740b8815502fe31646438487045e06c4394402b801615441c583b1018205a41d5802b03d631b4638844d0ba6093a015c155005631b40d4817918d231540e6c0290f2100ae0aa800b233a059c0b881b102fe1ca462b8c0b0056316a060c00b0716030c06083390b9e07ac2a88c0b02fa30120b4c00b042215440b480bf0bb62e3c0f5817d170d05a6005855107562e645c08ba103d646740d881bf02d205541048b93172a00ae0e6802a84232e4405f8ba2841b181405f84fe84132e0c05f8b9680af007c0458bd3162a095c2228435177d011e02b8046840700a40e1413b833a08141d8813b04e907d61d8874083930ec406241958ea20ea43a74191874a0ebc54941418a32007a09dc28f04aa04063fc801e8197095400f405182b6014402d409fa0ba0e02025c271003d00ee1dd8194806706ac0e4401f813e012c0a081910066032c034801f020200ec0058827123e1f0448040cb809604ec0a08101083e064404f81f5003e00cc6ed83b30d8a1b243688e111d0e3a0c32b80af01960264358891f12023e9c1fb846b01fd07d60a08033020207d41d980e883eb04ec02540e9883e3d940f886c90da20a3c74186571c86113c074830c806700cc1018a4c806700cc0fa8a490282040420f90c50d923a0c1d4844903222464034804b013e280c2d4842921261a0c07480d9053e422c0e882ba840704040fa8a490282107c86286c91d0606441068918806707d4524814102020ea40c8891900d20ad4025819102823d3c09f81f51492040420f90c50da2195c1d4891900d2027c50185a90066292c65789ba8067080c01a80330221080e7a7839b21ea01dc1c1843f00a107d608080290282107c0c8891900d207d47a783af23421b2436586af0dd6082425a800b03d6080c5e54209a3421b4432b80af22c9080e2a784c90d46098c4b9855683eb064448c814103ea1d5c10441f5815e0d8c36c4191809607d4014803b042209141108a490b1606441018a54832300ec0058221137605040c881008443028411042038d62080c11e42218096084441381f50076002c08089bf0f8229aa108c09f03ea0284503403b8076012a0fac029009607d4108811f04420914025813f0e1216140a08101075228ec2c9919f118e07c2110c1010752012c10881f5013e05044d68221001607843a38a11055a10bc14d8a0903f23562110c09f03ea0504080841f218a1b14368869f0d6a012c5c68a11100a0924504421184223a0c364903102010846025813b074a05042118101218a1b2436586af0dd6155410882c70a4e0504035804b0dee26044e18a7284231aa40a041f5809607d425f811f074a050403584230096040437086c90d5e3a0c37b8305058e29320fac04b028207d403583a502021b8436386c909ae1abc74186f706ae29320fac04b013e280c12285a9027e177c2ee858500960504318859302021a848cf8a4c813f012c01d809f001604040258141083e0ecc7b286c91d06021c0fa8fc48097012c1588221044a0b2c3c782830bd2002c08083b3102e0a3c13c82b3042240aa165c09f00950b0604c80a701460a1c28542b18442012c04f8a0e8443089408081410506002c85f8ddb0d961bac110404b844a17a402587b505561ac485f80a101f2040405785271dfa29241c783cf149609e41e6404b8282294c501859f084a) (ReplayFast.packedGroup 6 0x1c00781090a0244cc07c80d1081a102c203840107d647540d8811b0bfa006a007c015001e007a00ac00701f20fe2007c251002a004400380f9081a102c20081030a92042482084590086010401a82cf0de607ac00e8159001e00960508054803b040c247801d09f612ac0c7810b0c06388200ec0370b96137c16e4015800e03e41fc8549002a007a008c00701f2007400883f9003d004600e810900220094167800704a2193400a40258022009400384010092090c33b81e0809301046744015802a1652023c113000d00460038113004a02841e0800701ee102c2008011006a13e466c82608023028408483c10302002c00e800701f2102c2008011008e010c11c920707f2007c060810c808f042400e8007081a102c20384010206025a008c0470116110c37c80570022007a012c109003a028400380f708161004379804105060f0408986f3074601dc66c817904c1007600380f71c4a04240508095000e03e4068840d0816101c20084450236007400d80290361006e093827b225e34f46ad803504a6006c258401d800e101c0508095069d006e00f8029032d0056072804a802309542e44007823204240038009006a013c87a8cd9002205d48f486f3002a006c2b7855d01a6023c1cd84ef013d005608c8009006a43d40088175004a013c66c800702121bcc00d83d101a6005409f85c7081e075c0f1801c802b0244319824b1e921532008c025002a0042012c1190012013c01a8cd921ea001c08481c7023e06d40bf8179036e18cc0b686f301420eec0488501161a0efa00ac1190012013c01a90f50212058c0b386f30122050a008c283009a00440048119006a43d40b8804f19b2001c82d83d1002a0124012839b2395012600583ff027e18cc14580a10bd23bf2012c23f0142250a00ac03503c605dc091801707a212c40f783730c3204dc319401182320024027803521ea001c08481830022040c00a804907a200948e540158232002401a90f503060424003804f00220054162801d001200d403e401d803a017200ac1190212001c0048035009e43d40c18011009a0054081808320b60afc02e408382060464004804f006a336403180af0716078c0bb80c90ca61b2c0248009006a001c0268017003a0f4407d840f0106028409040838b36036446b80f3078e170c46f40158232002403180af01b200541c580c90ca23a0c07e404989ce07ba00ac0d90012018c08c803521ea060c0578109000e013c008800b1c220054024805d09ce008405281811b1d017608c8009009e00d466c800707a2005c8e5839b047e04fc7238633014217f413c83be802315e400840498012013415f40158f8a38643f4801f0f420a442624011859e0784048801b055e472a007c19d040a005412a8253011a347a004c28300ba00240268e331fb2001c0848119001e02ec37980110c062d5c10a8b2e802343e4280810300920dec5cf88eb088a034c77e90d306e60414319827908ea103c2e88082801f01347ec9193090204ec08c808f090201348c980410212001c004805d050609c4323801f014217f41bd844506e6003c008405d800e15c400385fd0142046404781eb000e01341bd805d06e60ddc02a84450d261b7420280e70c52010c319811f02b101768ce81b100b9027e21a809e80bb023c08c837b03d60174007c0090142146400f800f000e013486980b6801f003c00540b78c06146400f80a10016040c1db8efd016e02fc2bf85ab081e18cc2e885d505d502fe29d8e210c6502de159851900f204bc0ce80bf040a3a8c03582a0811f01347198fd919c5017600385fd009a38cc7ec811901760024003810901b20dec02e85790aca15d42fc8381087e023c57182af173e0784069802f020a039c021819d03220ebc1d2892f119227b48918aee811f15d42bc82cf21d60d0c715801f033a09f40c8405d809a38cc7ec8119017600248ce805d088a2c4c82790eb019606ea02ec00902320cd41b98011003e06c4875401180160434007c6a1076609f45494009809a38cc7ec80070232004438b86b9001e02ec2fe844506f623ac1be837306761e4c300800900161a8414483b3045a27b482781ce801338cc7ec85750012005402e8043031a039a024c5ef15c5003e008810901be1c5c0268e331fb2046405d8373088a17bc38b800f003e2b8c345919304b900460268e331fb2001c08481190022037c3be80bb004b0dcc1a74011809a38cc7ec8103000e042408c808f002202ec012804908b601741fe837b05de0e6c03580b7002a177402181ca816f08b410584e304820cb41c682a080bb003c02e80150aea082c08f85d1001607d4207405d8086039c1e8840f027e08ec161824680930464003804d1c66023c00880251fb202ec2bc831906ea028402a813f023e056473685dc804b040c09b4011811e003c0268e331fb2001c08481190ba6171c2ea805d01760c641bb8f1702de05943d787970dde1eb43d58789004a01240ea801080bb003c0268e331fb2046400a804301ce0f4420780bb07360174123408f809a38cc7ec8103000e042408c80090c6602842f480bb016e023c39b824b002a010c1e240b786e63cc422284051f29023e24880c30bed002600781030af215d40f080150176392c1278043096a139c7368734800f00c4084808f000e002402080b701ea)) (q (ReplayFast.packedGroup 6 0x28454c4195814223220c9c0a115d906460508aee831f0284466418d81421caa0c5c0a11115061e0508a968307028450a418181422a4a0bfc0a10fb505f61c8816082f70e9c0b04179875605820bac3b302c105ce05088c482bf15540b0415b814224ba097c0a1115503de05088ce81eb15640b040df814226ca06ec0a110f502fe05089ec80f702844e74073807201ec03980a102c2054405f89ed2182074c3c240bf82c2205c147807d82060122039c0a102c22bb440f804913e20aac02286370f090126039816080730284015803900921e1403d80a1217e0aac00380f90bd23bf4088820316a501ee05081610f3228b45188817051e01ce0038072809305840508039009228c486089b280930584050802b0c1a01246b3807b00fa27b48db8045025d01f605089f080f702840b0860d009200ac14d90c11b762bb431b80448073028401c83fd082204fc21482ff017e028403d8093136501ee0b080a100d6037403d864b01822b7203dc0a102c227b44f48e1100f601f206ec0a102c200ac06a89ed0326384436280af1d0e020c1c382950345035614d82268183058431b807d1c2100e601c80bf8142030405f80b709ea209c14982ff128a28b205fc0a102c200ac5778823017e28ca060c0a113e6209c4d9403981420584015803913da26cc3bc80bf883e064c368869f104a020c022800900e500e60b0802b0c1a0a6c29780930b5203e401c81031cde359c5a98d591aca103c08680df1bfa077a049c0a102c21f04516403982c214bc14d802b0c1a16a407c8245216200e404987090bf602fc82a828106f102fe0b0852f1b29024e0b0852f0c1a00ac2e584df00f2037c060827d0f2900e60b08b7b1b8a037406f8dfd07c100ae0148161014202fc01583b307620eac1c580d50342024c5498a2d11922bb41cd813f0b4a27b414b818b125e047c0ab823f00b600e4031815b08d6131206ac161014202fc1d983ab152628b4464907b13d902fe0508161005616c41d8838b03420e6c2f4824901aa0aac7a891b30a8602fc33d826081ab0aac0b080a10bd20ec40d0839b012616c41c591b3017e09840da83cd079e03e420740bf81420fec2008efc809b01340b0402b82c202841d983b107560e2c0d08093094a0e6c0ba826102be01242e5811f0b8a06ac03c83cf017e103c0b080d5071603dc089820101ea00aa0afc16101422a4c0af81730b1a06ac03c417582c202841d583b315260ec409f817395da43044f6415f8fe2182c133815e82df05ac1f2416d81ae08020b4c9af0cca240a0b3c5850271002e125800a82b7028c25883d10401055e09f83ad02b6055c000805a815302a43704165858202420a7c0a113e501f60578082803f028400f804f00fa3eec0a7416381421dd2020c041216505760bd8d968117022c0d3820c82af047c0ad8158805f153c11b401f805e007a05fc54f017d031612880c482a3153c1e040938a9e024a015c54f0055053e13b801e80a7014c00f4143868e007a09dc3db003d04e6174801e8267088c00f4085810a007a02fc25100bd04be168801e824f145400f41238a9e45ea090c54f1c09046e2a78478823309cc00f40d781ae007a087c57d003d04362a782688217153c23741058436007a07ec25103fd03ee33e801e81eb153c1de40f384a24752077c7dd003d039e1f7801e81cb416400f40e38a9e2ae206fc54f1cd503462a78e3c8197094489940c384a24172060c7b1003d02de905801e8157118400f40a58f96007a04fcec1003d025e19b801e812b1f1400f40918d7a007a047c2511ba10236077801e81133bfc00f408383ca007a03eceeb003d0186128845c80bb153c70340578bde007a02ac1fb003d013e2fa801e809b153c2a340498a9e18ca023c25105590116152801e8083065c00f402389320f2c1708044802737740884009822e011a000c02506b20134000800903f212640e88187079608ac72386030bfa1e347578103067a001c25884751bfd000600083590013434c170811080030094026849903a207a40c383cb045600040d881c30012410400985ad0222040c08583e908b212c425c8060802713ec8e640098002070c01281e900120442000c025045601341ac8499004607cc0e881e9030e003402081b900260dcc02580010a7e038c3c685ff1d5d000668c8d69179e335467f8d6b0002009a009c0a303720f2c0848dfb1d5e16b42ff810302161e3400980491a322f3c6388cff1ad602243b8404987960122020c02506b207a4006912f00821a2a026c35905060f02025c55f1fd9012625c84b0804700940f981e9001a0554026802503e607440f48187001a012c006802503d207cc011815503a2061c0248b55165e0574587404d97660c64099404b82aa07ac2bc826b00922df437f8b16809308cc0a7404587960112020d1290b5d00961418024807f00fc0558246806f013c05d402f812a09b43f240098226045c004401d8552007a007c2a7003d002e0148bc3037e003c005400d8142003200dc813003d003e3018bdc80172f6c24482151755001e00d8047002a007c00781090022001c07b80f901a210342058407080200a47a488130bde065c7dd833509960a0c0218041006a06c4005801d00aa199c0ac80370ba607f200ec33904720ec4017401b802a007c00380f91d763eec7a4401584a2) (ReplayFast.packedGroup 6 0x12fc24781b700b601b43f489d5038e06d40458a1a80db003c30681db02f2107c80a86c90d961acc37581bb0ee627641dd859d04fe16e202dc00f02f21c3438786eb1d4e06ec7b289d4804f016c0008158801b003c0208179027e047c014800d00e21c34387822d05da1adc75382e31eca2a6c1158f38801b003c036828f023e04fc02081790c1a00a4038819d045a0bb40068403024207fc5fb84390f2a370467782850cd6009a036c11f0082001c014807102ae044417680d7014602ea020c00f0c1a0eb403180830192035c08a802902aa05e4023801702a206a403d81f50f2a2ddc0ed8c83050a039409f868d1a663ffc0a38d08802f003c1d680d7008e0414014807502f20374084804107d2008406980ef002e076c12581391b2e11940d8806d033e062200bc39b027e005c1e880d3096214ec06f40dd875a035c0238105022a00a40888201046a0f4402a80dd072e037e2d3807881bb003c014817903b6092c09c8d97092e02e42cc40d78052001c6f480dd0221032600781790226045c06f864f0ca63a1c3658f651436071c4ea4083801e00a41d6806302f203c43f489d5010602bc00480c90222193c1008e87036a035a041c00f00c603c44ea819b02f2020c07bc1b50e1a1bac0af40f1801e03e40bc8449083e405436286d11d0e195c06080df051e045c02281e31e5210e47fb89d113b2149c2cd839b027e2bea06fc00f02f23a8203dc00f02f218340a881f503523712007c00f025e060420f80df032e03c40c1821b00f503c600780df032e0604097817f00f603a60f480450091037e0078181025e05fc06f80e18556012206fc00f025e06040d086c902ea060c07680870b8207740b584f51486061a06ec1030401035687288828087010c11740c39d5200940b540b9804a00040b74071804a01c201dc2b30075018622f812d042a19b410982071b8e070465b8d7f00c20a12055c43f02a60882050c1fd179501c60a88001073607b201cc39b02a1002e0508039043a00a405c800b0156011c24f81c90d36194c42280148017028405c8291007200a4007802b01aa167c24f86950d2e1a6434d836711e61ab435986530dd604740f980f103861cc400a80bf0c3a034408b811501ba026c04e800b013211ac067400b8e66167c0e1821d005618d43228071041623441cd80c30256103c0bb800a81bb00ac06380b511a20e6c0958389081e0cbc0b588d708960d2206ac8df043a46d434c8e8301aa03647e283ed203e097a06ac029108246d434d8653002a00ac37580bf01a2187434c8e8305221bec08881170132029c05180c7016a2be41cd80c300020b347e2812b096205ac0708b00817f02fc09a40c3815a02fe293815e802b00ac00a81110132029c0518287018d02e601c89fb00720284148849f06ce21fa055c7611615028601c80ab13f602844fe911110fd02ae8da86951d0e071c055829700ae08740148b0b003a001c048824b021d02ae14b859f03920284470842502ce382a050c029013f02ac00e800700e500e6007802b089200e41478291012b0254014800702c9024e00a82c1022100e676c86e0801f00ac00780390126028404f81e5053202e2050c29106a6028204fc09f052e02e60f880a1844a063a04fc01d020a012406e4093801e00e410e802b012609242f480b70c56052c0a8831116f603cc3df40938056024c0a7829703e203da049c02b053207c411180dc8073003c01580390326024c0c88229017d024e10e8249016e18ac0a5815106221aaa01cc19521de0a5c05f400f8072065401c818b0072003a039c1b90121003e0158073001e012e2f480f9217e1ac415581f90186012c1db400f80e60634014802b0112003c04f818f03ba084477080d902c901ce0c680f700e603741f38173011700a40418009017205b4048407381ee00a401591b7031e01cc0ee8ded1e0a00f40008009021209f404540739bbe1b1474381b501b900e601c8073004a054401480010126040c2d48ded03ba04fc1cd802b01aa0284122811f0bbe18e40ac870900ea16142fd8063233e089c0c88295023103564138069005603a40c880d5017d0286081815b02920122049c2490332024c06f402f805e0582011c0a10045004e0508012809702840254233851a0582098c13102c1087e050821e82a305840508150846320140b0422f8142091a10cc0a1043108b60508260807b028401e422b84ca0582114cef702c1089640b816084471f040b0408181020582093c0a1024d048e0918160824304840b0411b82360582110c0a11f95043608681608217042c0b0421b86de0582108c0a112f9083651b8160841716240b042099e6a0582102c42102c107fe313816083fb39bc0b041fb8a5a05820fcc0a11df907d68c2816083e7131c0b041ef91fa0582073c0a101cd07ae41d816081cb028407241e98c6e0582071c0e302c10346068816083cb02843c241e39d2605820f0c30302c1029605080a483bf46b40b041d79b92058204fc0a1013d075617e816083a7114c0b041d18c8205820e7c0a10f8507360508fe283973f440b041c9a18205820e3cebf02c1070e7688160837f3e4c0b041bb9f4a05820dacf5302c106b67d8816080bb01740b041a9a0aa05820d3c52b02c1069629481608347130c0b041a19bb605820cdc52f02c106660508a32832f))) (q (q (ReplayFast.packedGroup 6 0xc006802d0ff622dc0d0804900261b24023806b004a1abc741824517ae1bdc0b88aa7041e3b7a016c00f02f2008400f8003049218ac4138151036203f43df4021801e007c0018021130209242f4862b09f6042c0e684d1005a05ec0a88b7b011e1efa016c02f001d00860068aad001e0034010844900261b0436486af1d0622dc007817b00060034012806b0c121bdc10b8aa68027003c006817b0006047c0098aa71e0a164c06c88b705aa1d8c0768a208027003c0bd800d0ff63e5c36384d7006600b42c280128067003c0bd8003001a09145108087116d00b6001811f027e04dc2ee4027804a047c0384021804e008400682ab155a009c010800f001a0aac493802d0132033445b402d801e00341558927022203643708bb5116d009e001800d005239fc3fd8aad000e0444011c00f02f611241604021801e0084011814502f6000c315824902a20102010c01f0006008402380270c5633fa013c00320e62602010c021024a01640a64021800639fc0104023801a276c493813d1441008600f800d13b6011c510829d19f5007e00f8003016e0034556401f801e008c010817b000618ac124814b003e05445bd40238042013c00182b301220224124814b039a39a40464021801e00840bd800d0046000c01b908b154e3e5c36386ad005a04fc3fd8029089209e4159809101320d2401c832f012e06ac01380630e7900860078037000600b409f8023001a1fec014817b006609e415980790076024423a83cf0a76071405380a300aa008403785d300a100de011803705c2024201bcf05000500b60118029005a058c0538110805b003c22486c10d8e1ab40118003001a422c0a18aa68047003c06c800d000e01145108c93116d004e25788b68007003c011800d00262aac3f987f70fea2acc224817b00b617a450f89d9116a03b4332841f0342012436386c90d9600743568e830dd602fc08b861f02561114197820902be0d141a48485034e026404e809b022203640678ec301fe134c03280028027008c01b803f0c06003c01180370206016c014817904f20acc1c9809f002622c443b88870892115414e86c70d921b2c0e986ad0dd60e6c0af85271f2a045c1c4832f0692026408880d9019e003c06c88b10892074c1cd817908aa1b2c375815f0a4e37dc0d28209034604c436386ad0d8a23cc2cf87210e4a002408a8389015a0cbc0558345069205ac016809b115e3d6c2c38802802700a401b8023013e040c02d801313aa286c2cf829d0086036432d8ec48087003c0e7806c8027008c01b82790206016c2f480130085016e00781790096022a021c00f02f2112401b8103056609e41c98023007e01240e9861f022e04541cd812b081e05ac1a68a188027003c0bc844908aa1b2474186b30d8e1ab474e900f214a0f2406c839b097e018c088801302b2026489b8692807f003c0bc80e702060acc13c85e90c1604d42a183610252111407983710f7d00de00781790046003455687fb03b6112422a86c9116e00dc01f83cb02d616b45218a2101f240e403c403f801e003455688b702f20d345534037801e1abc006806b040a075c5534023801e008c017ca9b03a22752011c00f006e1b8436286b504621b2474186b308920544017800d13b626bc43b89d9037e17a48528e9d079212fc06c80630222067401181ae806f003c0178a17153e00fc147803702f2112422a86c511e6167c6f188ac807f003c01b8179089200a43ef8092806f1f7c0068aa1003a0124456402f801a00bc4568aa10fbe038454d402f801e05f401f82ab0d6242fc01485e90096001c07d810102660244029803700ba00bc0d98184807f003c0068aad0dc21b1435a823113b500e60128038807b00fc01e400d801e010c00688b10dc21b1474381b510ed010e0078105001a21dc458844902f6077c443808b0cde22b2020c1fd1acd00f60218110801b003c0bc800d00d6009415a800f001a009401e821900b60b1c0bc8f4f0c1a01ac020806103b609146c7406197f608646df405b807a0104006806b154603044e9403d801e18340bc800d004a01ac02d806103ea00f2030c05b0c1a06a202dc00f0796010407c800d004a01ac0bc860d00b600f40718dfd009a11cc17784ab082e076c0408aab0182276201ecdc517ee076c01e8dec80b7003c006806b084605e40cd89d5202a1b243578e83040a1bdc4ec4041801e0034211804100b611240f486a7135d016e03f8041801a0094014806b0082003c0bc81551e9e0282020c00f00820034012806b02f2183402d81db00c200f415a4061801e003401281791bda0184225813b058e1f9c3f589d514361e7464080b1016603b414280db0591018600684231546274c10d8a1880b7003c0bc8bfb1e9e00f46df806119e205c46b34041801a01ac064400d801a010402d80f100d21d2c074890280b7003c0b4800f02f2107c80a86cb0dd6066c0af4041801a2754491804114361a1c0e340418c1a00340fe89d50336016c3f4804080b7003c0bc815103523592020c00f033605e407b808a801b003c01480410c1a00340ed817900f60e6c02d8027082205ac03a90150d8a3a1c041860d03b601ec3fa89d9038e07a40458a1e810708cc1a689d280eb003c02080290c1a00340ed807b0736016c013816b155601b67878aa280b7183400681db00f6) (ReplayFast.packedGroup 5 0x2d451a800507360e2405c832f147200d401b401780121a6c375800b0492260408d801680270034018400f80260074015800f10fe007c47082490c5639fc0a8836511a1007e44781c70e221a7c020400f802600740818033035a1b2c3758017001e21cc02e8894802f00ac03a400f8026007401981ad0da21a7c00780730011003e0148033035a1b4432b86c50d6a00ac02a81df001e216c46a8005004a009c0318017015e083200ec0130016223c4398893006606b43628e8700b2225400f80330056007404a40138206004c03c808b0042004c03c810300a2022a010c00d0041004e014810300ee0a3c0038111004621fc00988e080f300a403b81a902a2040c0158079000e36e4088802303f501e603b81a902a200ac0228079008a01dc0fd8051806600340284079801a1e5203bc0290056012c04f40758c5602fa001d11f000501ce06a80028017002c001406f818a000a007c231001d01b60f8800280c32094001405d8446000a02cc1ef00050156548800280a307ac001404f8f06000a026c1e10005010e0e48002808346d4001403f857a003a01ec1d1001d00ee0e5800e8073026c00740378692003a01ac44b001d00ce224800e805f0a4c001402d852e000a00dc2950005004e14d800280130adc0014005801e001408b8179002635645a980af001202643f0802900360cec01681b9028100b60078005022e05e40098d590c12032c8b5401b888a006c2f4805e8027080c00440058012001401480a6800b00140ec833d0012087c009833b087e02b4081810708b200b4068827908ea0e5a016c00f02f2359c65b81bd0f91004e0848009801e00140bc8013189a00240168c85017a2fec1d68040805b003c0bc8013189a359c0048c85022202f45fd803502ba01da009c005002600240564013800a0e6c00481d9087e0444003811500260342004c009022100160078003005205e4002806b03ee0ae415b827d00330a3c00380730281001600c800f000600a40818179000a09f40108449083614940494021800621fc57486951d0e06d4470824900b6002c447400580060f2c081808b003609e419e833b0042223c0058457085211d400282f109610086007800302f2112404a828f12b9006600780030206006446b8449035a1b4434f887d003e022c8da888c803f003c05480028033040c00c800f0006112c01481790276251414780928033003c00181d5058e00a4081817911be21fc12488e1007a066c14d8b751b7e36f46d9810d1bfa013408a847505de103c2ea8d8e802704fc1cb85c50459003613e8003804200640068003005a2ab2001c00f004207f400c8179003e)) (q (ReplayFast.packedGroup 4 0x403680090d3607dc375806301ea057c25f81fb00e20012005c0290031001e001824b0002076c1ee800d001e00ac082800b0022001c02440118006000452089b5008628fa001c00f0026000c0084013802200cc0ba804501290046014801100ae011407d81050002022c093802b02a206a40fd8b768023004400080131272006c2f3804f000224e40cd89088027003c015800100d207dc02f800880230004008800f005200ac07c80010b52091402f800903ee018c0358027027e00145b1812303f63652008c1db0025000e0d086d10d3e0182000c001001e00ac0018007851e01b2001c07d001d00060008e7f000e000c00589b4800700040158002800f000401580070007012c01581050005001e0148011000200ac3d080070222026405380a303ce02bc063864f0ca61ad434d803b001228d4017800506ee0dcc0424011805a005a001c05b014a0044029815116a50006155828f002e000451f8249136a00f451a40018052003c14780170f3e1e8c3d0802b009a002434b869b0d5a1bac05f81f7136a045c30f806500ce00742c2803d0262057c07a8a35034a120c002839b0712000419780c3147200d42c3803f006e118c1ea80390c7a03ac001401d8052003c01580090d36194c34c8e830d661a5c356804d0d0203640888099018e) (ReplayFast.packedGroup 1 0x520004001800500de011c004869b0ca6040c00a40058016003c014802b000e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27436 : (runProg 6 (evenMask 217) (s27436,get4 s27436 0) p27436).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H4_R1_H4_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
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
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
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
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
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
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1472 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1473 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1524 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1543 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1554 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1555 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1565 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1581 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1583 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1585 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1587 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1590 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1611 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1697 := (m.upC 32 0 [36, 48, 0] (by decide))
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
  have Z1807 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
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
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1874 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1881 := (m.upC 35 1 [39, 43, 3] (by decide))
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
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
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
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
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
  have Z2061 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2062 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2063 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2064 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2065 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2066 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2067 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2068 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2069 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2078 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2087 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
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
  have Z2179 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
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
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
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
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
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
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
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
  have Z2575 := (m.sepC 50 (by decide))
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
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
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
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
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
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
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
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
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
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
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
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3238 := (m.upC 62 1 [63, 60, 58] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4081 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4083 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4090 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4098 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4400 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4493 := (m.poolC true [26, 47] [16] 0 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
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
  have Z4534 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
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
  have Z4569 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4571 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4577 := (m.poolC true [31, 59] [16] 0 0 (by decide))
  have Z4578 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4579 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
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
  have Z5334 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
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
  have Z5547 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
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
  have Z5567 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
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
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [40] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 30] [40] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [40] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [40] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [40] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 24] [40] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 63] [40] 1 0 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6326 := (m.poolC false [17, 39] [40] 1 0 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 30] [40] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 51] [40] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6530 := (m.poolC false [24, 63] [40] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 30] [40] 1 0 (by decide))
  have Z6545 := (m.poolC false [27, 39] [40] 0 0 (by decide))
  have Z6546 := (m.poolC false [27, 39] [40] 1 0 (by decide))
  have Z6570 := (m.poolC false [29, 30] [40] 1 0 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6590 := (m.poolC false [29, 54] [40] 1 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6606 := (m.poolC false [30, 39] [40] 1 0 (by decide))
  have Z6626 := (m.poolC false [30, 63] [40] 1 0 (by decide))
  have Z6630 := (m.poolC false [33, 39] [40] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 54] [40] 1 0 (by decide))
  have Z6669 := (m.poolC false [39, 63] [40] 0 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [40] 1 0 (by decide))
  have Z6686 := (m.poolC false [51, 63] [40] 1 0 (by decide))
  have Z6710 := (m.poolC false [57, 63] [40] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 30] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 20, 23] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 29] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 39] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 54, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 24, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 29, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 39, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  intro h8 h16 h24 h26 h28 h64 h78 h79 h80 h87 h90 h118 h126
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
  have u72 := (R u8 Z353 8)
  have u14 := (R u78 Z671 78)
  have u76 := (R u80 (R u79 (R u78 Z804 78) 79) 80)
  have u96 := (R u80 (R u79 (R u78 Z806 78) 79) 80)
  have u112 := (R u80 (R u79 (R u78 Z807 78) 79) 80)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u110 := (R u126 (R u109 (R u78 Z2365 78) 109) 126)
  have u111 := (R u109 (R u107 (R u79 Z2421 79) 107) 109)
  have u49 := Z2488
  have u113 := Z2489
  have u54 := (R u118 Z2734 118)
  have u62 := (R u126 Z3158 126)
  have u77 := (R u109 (R u79 (R u78 Z648 78) 79) 109)
  have good : Claims4 f s27436 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z4594,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R Z1304 u90 90),(R Z5583 u87 87),(R Z1304 u90 90),(R Z1304 u90 90)⟩,⟨(R u107 Z2230 107),Z6888,(R u107 Z2230 107),(R u107 Z2230 107)⟩,(R u126 (R u118 Z3193 118) 126)⟩,⟨⟨(R (R Z193 u72 72) u76 76),(R (R Z4975 u76 76) u87 87),(R (R Z193 u72 72) u76 76),(R (R Z193 u72 72) u76 76)⟩,⟨(R u26 Z1524 26),(R Z5753 u96 96),(R u26 Z1524 26),(R u26 Z1524 26)⟩,⟨(R u113 Z2521 113),Z7152,(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3563⟩,⟨⟨(R (R Z588 u16 16) u28 28),(R Z5329 u87 87),(R (R Z588 u16 16) u28 28),(R (R Z588 u16 16) u28 28)⟩,⟨Z1861,(R Z5854 u112 112),Z1861,Z1861⟩,⟨(R u118 (R u113 Z2714 113) 118),Z7513,(R u118 (R u113 Z2714 113) 118),(R u118 (R u113 Z2714 113) 118)⟩,Z3866⟩,⟨⟨Z1035,(R Z5472 u96 96),Z1035,Z1035⟩,⟨(R Z2043 u111 111),Z6713,(R Z2043 u111 111),(R Z2043 u111 111)⟩,⟨(R u113 Z2937 113),(R Z7732 u64 64),(R u113 Z2937 113),(R u113 Z2937 113)⟩,(R (R Z4402 u87 87) u112 112)⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4640,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z1381 u28 28),(R Z5671 u96 96),(R Z1381 u28 28),(R Z1381 u28 28)⟩,⟨(R u43 Z2250 43),Z6965,(R u43 Z2250 43),(R u43 Z2250 43)⟩,(R Z3258 u111 111)⟩,⟨⟨(R Z272 u14 14),(R (R Z5007 u76 76) u112 112),(R Z272 u14 14),(R Z272 u14 14)⟩,⟨Z1587,(R Z5773 u96 96),Z1587,Z1587⟩,⟨(R u113 Z2558 113),(R (R Z7237 u24 24) u64 64),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3620⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z5373 u96 96),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1883,(R Z6122 u24 24),Z1883,Z1883⟩,⟨(R u118 Z2779 118),(R Z7587 u64 64),(R u118 Z2779 118),(R u118 Z2779 118)⟩,(R (R Z4081 u76 76) u96 96)⟩,⟨⟨Z1093,Z5498,Z1093,Z1093⟩,⟨Z2060,Z6743,Z2060,Z2060⟩,⟨(R u43 Z3018 43),Z7776,(R u43 Z3018 43),(R u43 Z3018 43)⟩,(R Z4494 u112 112)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4698 u112 112),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1411,(R Z5701 u112 112),Z1411,Z1411⟩,⟨(R u109 Z2323 109),Z7001,(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3337⟩,⟨⟨(R u8 Z360 8),(R Z5026 u76 76),(R u8 Z360 8),(R u8 Z360 8)⟩,⟨(R u113 (R u65 Z1720 65) 113),(R Z5797 u112 112),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨Z2633,(R Z7410 u64 64),Z2633,Z2633⟩,Z3733⟩,⟨⟨Z958,(R Z5420 u87 87),Z958,Z958⟩,⟨Z1943,Z6414,Z1943,Z1943⟩,⟨Z2827,(R (R Z7644 u24 24) u28 28),Z2827,Z2827⟩,(R Z4120 u76 76)⟩,⟨⟨(R u118 Z1136 118),(R Z5535 u87 87),(R u118 Z1136 118),(R u118 Z1136 118)⟩,⟨(R (R Z2099 u72 72) u112 112),(R Z6817 u64 64),(R (R Z2099 u72 72) u112 112),(R (R Z2099 u72 72) u112 112)⟩,⟨(R (R Z3078 u28 28) u64 64),Z7834,(R (R Z3078 u28 28) u64 64),(R (R Z3078 u28 28) u64 64)⟩,Z4528⟩⟩,⟨⟨⟨Z139,(R Z4955 u76 76),Z139,Z139⟩,⟨Z1488,Z5724,Z1488,Z1488⟩,⟨(R u49 Z2495 49),Z7102,(R u49 Z2495 49),(R u49 Z2495 49)⟩,Z3436⟩,⟨⟨(R u26 Z475 26),(R (R Z5050 u76 76) u112 112),(R u26 Z475 26),(R u26 Z475 26)⟩,⟨Z1782,Z5822,Z1782,Z1782⟩,⟨Z2664,(R Z7447 u28 28),Z2664,Z2664⟩,Z3818⟩,⟨⟨Z1017,Z5453,Z1017,Z1017⟩,⟨(R Z1991 u110 110),(R Z6545 u28 28),(R Z1991 u110 110),(R Z1991 u110 110)⟩,⟨(R u118 Z2870 118),(R (R Z7672 u24 24) u64 64),(R u118 Z2870 118),(R u118 Z2870 118)⟩,(R Z4350 u112 112)⟩,⟨⟨Z1240,(R (R Z5554 u87 87) u112 112),Z1240,Z1240⟩,⟨Z2201,Z6849,Z2201,Z2201⟩,Z3104,(R Z4564 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4604 u112 112),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u26 Z1313 26),Z5656,(R u26 Z1313 26),(R u26 Z1313 26)⟩,⟨(R u107 Z2238 107),Z6893,(R u107 Z2238 107),(R u107 Z2238 107)⟩,(R u126 (R u118 Z3202 118) 126)⟩,⟨⟨(R u1 Z206 1),(R Z4993 u76 76),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u126 Z1554 126),(R Z5757 u96 96),(R u126 Z1554 126),(R u126 Z1554 126)⟩,⟨(R u49 Z2530 49),(R Z7190 u24 24),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3589⟩,⟨⟨(R u80 (R u78 Z708 78) 80),(R (R Z5335 u87 87) u112 112),(R u80 (R u78 Z708 78) 80),(R u80 (R u78 Z708 78) 80)⟩,⟨Z1866,(R Z5865 u112 112),Z1866,Z1866⟩,⟨(R u113 Z2725 113),Z7554,(R u113 Z2725 113),(R u113 Z2725 113)⟩,Z3881⟩,⟨⟨Z1041,Z5482,Z1041,Z1041⟩,⟨(R Z2048 u111 111),Z6722,(R Z2048 u111 111),(R Z2048 u111 111)⟩,⟨(R u26 Z2956 26),(R (R Z7740 u28 28) u64 64),(R u26 Z2956 26),(R u26 Z2956 26)⟩,(R Z4412 u87 87)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4656 u112 112),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1387,Z5679,Z1387,Z1387⟩,⟨(R u107 Z2271 107),(R Z6973 u24 24),(R u107 Z2271 107),(R u107 Z2271 107)⟩,(R Z3263 u111 111)⟩,⟨⟨(R u78 Z291 78),(R (R Z5012 u76 76) u96 96),(R u78 Z291 78),(R u78 Z291 78)⟩,⟨(R u79 Z1614 79),(R (R Z5779 u96 96) u112 112),(R u79 Z1614 79),(R u79 Z1614 79)⟩,⟨(R u49 Z2588 49),(R Z7247 u64 64),(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3639⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z5383,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1887,Z6198,Z1887,Z1887⟩,⟨Z2791,(R Z7604 u64 64),Z2791,Z2791⟩,(R Z4086 u76 76)⟩,⟨⟨Z1101,Z5505,Z1101,Z1101⟩,⟨(R u8 Z2064 8),(R Z6781 u24 24),(R u8 Z2064 8),(R u8 Z2064 8)⟩,⟨(R u107 Z3035 107),Z7784,(R u107 Z3035 107),(R u107 Z3035 107)⟩,Z4500⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4710,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R (R Z1461 u90 90) u96 96),(R Z5709 u96 96),(R (R Z1461 u90 90) u96 96),(R (R Z1461 u90 90) u96 96)⟩,⟨(R u45 Z2331 45),(R Z7021 u64 64),(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3375⟩,⟨⟨(R (R (R u8 Z378 8) u16 16) u24 24),(R (R Z5031 u76 76) u112 112),(R (R (R u8 Z378 8) u16 16) u24 24),(R (R (R u8 Z378 8) u16 16) u24 24)⟩,⟨Z1754,(R Z5802 u112 112),Z1754,Z1754⟩,⟨Z2647,(R Z7422 u64 64),Z2647,Z2647⟩,Z3760⟩,⟨⟨Z970,(R Z5427 u87 87),Z970,Z970⟩,⟨(R Z1967 u54 54),Z6442,(R Z1967 u54 54),(R Z1967 u54 54)⟩,⟨(R Z2836 u87 87),(R (R (R Z7651 u24 24) u28 28) u64 64),(R Z2836 u87 87),(R Z2836 u87 87)⟩,Z4272⟩,⟨⟨Z1159,(R Z5539 u87 87),Z1159,Z1159⟩,⟨(R u45 (R u43 Z2115 43) 45),(R Z6822 u24 24),(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,⟨Z3087,(R Z7847 u64 64),Z3087,Z3087⟩,(R Z4536 u112 112)⟩⟩,⟨⟨⟨(R u8 Z158 8),(R Z4960 u76 76),(R u8 Z158 8),(R u8 Z158 8)⟩,⟨Z1497,Z5729,Z1497,Z1497⟩,⟨(R u113 Z2508 113),(R Z7111 u24 24),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3489⟩,⟨⟨Z512,Z5315,Z512,Z512⟩,⟨(R u107 Z1815 107),Z5827,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨Z2672,Z7459,Z2672,Z2672⟩,Z3826⟩,⟨⟨Z1022,Z5458,Z1022,Z1022⟩,⟨Z2020,Z6578,Z2020,Z2020⟩,⟨(R u118 Z2877 118),(R (R Z7681 u24 24) u64 64),(R u118 Z2877 118),(R u118 Z2877 118)⟩,Z4368⟩,⟨⟨(R (R (R Z1251 u72 72) u87 87) u96 96),(R Z5559 u87 87),(R (R (R Z1251 u72 72) u87 87) u96 96),(R (R (R Z1251 u72 72) u87 87) u96 96)⟩,⟨(R Z2206 u110 110),(R Z6855 u64 64),(R Z2206 u110 110),(R Z2206 u110 110)⟩,(R u126 (R u109 Z3134 109) 126),(R (R Z4570 u96 96) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4620,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u26 Z1317 26),Z5662,(R u26 Z1317 26),(R u26 Z1317 26)⟩,⟨Z2242,(R Z6934 u24 24),Z2242,Z2242⟩,(R Z3234 u64 64)⟩,⟨⟨(R u65 Z232 65),(R Z4998 u76 76),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1573,(R Z5762 u96 96),Z1573,Z1573⟩,⟨(R u113 Z2550 113),Z7200,(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3602⟩,⟨⟨(R (R u78 (R Z722 u77 77) 78) u110 110),Z5357,(R (R u78 (R Z722 u77 77) 78) u110 110),(R (R u78 (R Z722 u77 77) 78) u110 110)⟩,⟨Z1873,Z5994,Z1873,Z1873⟩,⟨(R u126 (R u118 Z2769 118) 126),(R Z7569 u24 24),(R u126 (R u118 Z2769 118) 126),(R u126 (R u118 Z2769 118) 126)⟩,Z3886⟩,⟨⟨Z1064,Z5487,Z1064,Z1064⟩,⟨Z2052,Z6728,Z2052,Z2052⟩,⟨(R u126 Z2983 126),(R (R Z7753 u28 28) u64 64),(R u126 Z2983 126),(R u126 Z2983 126)⟩,Z4472⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4676 u112 112),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1393,Z5684,Z1393,Z1393⟩,⟨(R u45 Z2300 45),(R Z6979 u24 24),(R u45 Z2300 45),(R u45 Z2300 45)⟩,(R u126 Z3301 126)⟩,⟨⟨(R u8 Z303 8),(R (R (R Z5016 u76 76) u96 96) u112 112),(R u8 Z303 8),(R u8 Z303 8)⟩,⟨(R (R (R Z1647 u24 24) u28 28) u64 64),(R Z5785 u96 96),(R (R (R Z1647 u24 24) u28 28) u64 64),(R (R (R Z1647 u24 24) u28 28) u64 64)⟩,⟨(R u113 Z2605 113),(R (R Z7256 u28 28) u64 64),(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3656⟩,⟨⟨(R Z930 u90 90),Z5393,(R Z930 u90 90),(R Z930 u90 90)⟩,⟨(R u45 Z1892 45),Z6306,(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨Z2797,Z7618,Z2797,Z2797⟩,(R (R Z4102 u76 76) u112 112)⟩,⟨⟨(R u118 Z1125 118),(R Z5523 u87 87),(R u118 Z1125 118),(R u118 Z1125 118)⟩,⟨(R u8 Z2068 8),Z6793,(R u8 Z2068 8),(R u8 Z2068 8)⟩,⟨(R u107 Z3044 107),(R Z7796 u64 64),(R u107 Z3044 107),(R u107 Z3044 107)⟩,Z4512⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4726,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1466,(R Z5713 u96 96),Z1466,Z1466⟩,⟨(R u45 (R u43 Z2394 43) 45),(R Z7036 u64 64),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,Z3394⟩,⟨⟨(R u65 Z434 65),(R (R Z5037 u76 76) u112 112),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1769,(R Z5808 u112 112),Z1769,Z1769⟩,⟨Z2651,(R Z7429 u24 24),Z2651,Z2651⟩,Z3764⟩,⟨⟨(R Z985 u87 87),(R Z5444 u96 96),(R Z985 u87 87),(R Z985 u87 87)⟩,⟨Z1973,(R Z6462 u24 24),Z1973,Z1973⟩,⟨Z2846,(R Z7655 u24 24),Z2846,Z2846⟩,(R Z4294 u112 112)⟩,⟨⟨Z1164,(R (R Z5544 u87 87) u96 96),Z1164,Z1164⟩,⟨(R u109 (R u107 Z2141 107) 109),Z6830,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,Z3095,Z4544⟩⟩,⟨⟨⟨Z165,(R Z4965 u76 76),Z165,Z165⟩,⟨(R Z1513 u77 77),(R Z5738 u112 112),(R Z1513 u77 77),(R Z1513 u77 77)⟩,⟨(R u113 Z2513 113),(R (R Z7117 u24 24) u64 64),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3496⟩,⟨⟨(R u43 Z532 43),Z5319,(R u43 Z532 43),(R u43 Z532 43)⟩,⟨(R u107 Z1828 107),Z5832,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨Z2676,(R Z7478 u64 64),Z2676,Z2676⟩,Z3854⟩,⟨⟨Z1027,Z5463,Z1027,Z1027⟩,⟨Z2025,Z6606,Z2025,Z2025⟩,⟨(R u118 Z2881 118),(R Z7695 u28 28),(R u118 Z2881 118),(R u118 Z2881 118)⟩,(R Z4380 u87 87)⟩,⟨⟨(R u26 Z1255 26),(R Z5563 u87 87),(R u26 Z1255 26),(R u26 Z1255 26)⟩,⟨(R u43 Z2221 43),Z6863,(R u43 Z2221 43),(R u43 Z2221 43)⟩,(R u109 Z3143 109),(R Z4576 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4630 u112 112),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u26 Z1327 26),(R Z5666 u96 96),(R u26 Z1327 26),(R u26 Z1327 26)⟩,⟨(R u43 Z2246 43),(R Z6947 u24 24),(R u43 Z2246 43),(R u43 Z2246 43)⟩,Z3238⟩,⟨⟨Z247,(R Z5003 u76 76),Z247,Z247⟩,⟨Z1579,(R Z5767 u96 96),Z1579,Z1579⟩,⟨(R u118 (R u113 Z2554 113) 118),Z7216,(R u118 (R u113 Z2554 113) 118),(R u118 (R u113 Z2554 113) 118)⟩,Z3616⟩,⟨⟨(R (R u79 (R Z776 u77 77) 79) u111 111),(R Z5363 u96 96),(R (R u79 (R Z776 u77 77) 79) u111 111),(R (R u79 (R Z776 u77 77) 79) u111 111)⟩,⟨Z1877,Z6050,Z1877,Z1877⟩,⟨(R u126 (R u118 Z2775 118) 126),(R (R Z7577 u24 24) u64 64),(R u126 (R u118 Z2775 118) 126),(R u126 (R u118 Z2775 118) 126)⟩,(R (R Z4068 u76 76) u87 87)⟩,⟨⟨Z1077,Z5491,Z1077,Z1077⟩,⟨(R u8 Z2056 8),(R Z6736 u24 24),(R u8 Z2056 8),(R u8 Z2056 8)⟩,⟨(R Z2996 u90 90),(R (R Z7762 u28 28) u64 64),(R Z2996 u90 90),(R Z2996 u90 90)⟩,Z4482⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4690,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1407,(R Z5693 u112 112),Z1407,Z1407⟩,⟨(R u45 Z2309 45),(R Z6991 u64 64),(R u45 Z2309 45),(R u45 Z2309 45)⟩,Z3321⟩,⟨⟨(R u79 Z344 79),(R Z5021 u76 76),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R (R (R (R Z1651 u16 16) u24 24) u28 28) u64 64),Z5792,(R (R (R (R Z1651 u16 16) u24 24) u28 28) u64 64),(R (R (R (R Z1651 u16 16) u24 24) u28 28) u64 64)⟩,⟨(R u113 Z2616 113),(R Z7286 u64 64),(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3686⟩,⟨⟨(R Z934 u90 90),(R Z5411 u112 112),(R Z934 u90 90),(R Z934 u90 90)⟩,⟨(R u109 Z1925 109),Z6366,(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨Z2816,(R Z7632 u64 64),Z2816,Z2816⟩,(R Z4108 u76 76)⟩,⟨⟨(R u118 Z1131 118),(R Z5531 u87 87),(R u118 Z1131 118),(R u118 Z1131 118)⟩,⟨Z2081,(R Z6806 u24 24),Z2081,Z2081⟩,⟨(R Z3073 u64 64),Z7805,(R Z3073 u64 64),(R Z3073 u64 64)⟩,Z4518⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z4947 u76 76) u112 112),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1472,Z5719,Z1472,Z1472⟩,⟨(R (R Z2459 u16 16) u64 64),Z7079,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,Z3405⟩,⟨⟨Z459,(R Z5043 u76 76),Z459,Z459⟩,⟨Z1778,Z5815,Z1778,Z1778⟩,⟨Z2659,Z7435,Z2659,Z2659⟩,Z3794⟩,⟨⟨Z993,Z5448,Z993,Z993⟩,⟨(R u118 Z1981 118),(R (R Z6490 u24 24) u64 64),(R u118 Z1981 118),(R u118 Z1981 118)⟩,⟨(R (R (R Z2866 u24 24) u54 54) u64 64),(R Z7661 u24 24),(R (R (R Z2866 u24 24) u54 54) u64 64),(R (R (R Z2866 u24 24) u54 54) u64 64)⟩,(R Z4332 u96 96)⟩,⟨⟨(R Z1169 u24 24),(R (R Z5548 u87 87) u96 96),(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨Z2177,(R Z6843 u28 28),Z2177,Z2177⟩,Z3100,(R Z4556 u96 96)⟩⟩,⟨⟨⟨(R (R Z189 u72 72) u76 76),(R (R Z4970 u76 76) u87 87),(R (R Z189 u72 72) u76 76),(R (R Z189 u72 72) u76 76)⟩,⟨(R Z1518 u77 77),(R Z5746 u112 112),(R Z1518 u77 77),(R Z1518 u77 77)⟩,⟨(R u113 Z2517 113),(R Z7131 u28 28),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3517⟩,⟨⟨(R u107 (R u79 Z557 79) 107),Z5323,(R u107 (R u79 Z557 79) 107),(R u107 (R u79 Z557 79) 107)⟩,⟨Z1853,(R Z5844 u112 112),Z1853,Z1853⟩,⟨(R u49 Z2694 49),(R Z7503 u24 24),(R u49 Z2694 49),(R u49 Z2694 49)⟩,Z3861⟩,⟨⟨Z1031,(R Z5467 u96 96),Z1031,Z1031⟩,⟨Z2034,(R Z6669 u64 64),Z2034,Z2034⟩,⟨Z2886,Z7703,Z2886,Z2886⟩,(R Z4390 u87 87)⟩,⟨⟨Z1296,(R (R Z5577 u87 87) u112 112),Z1296,Z1296⟩,⟨(R u43 Z2225 43),Z6872,(R u43 Z2225 43),(R u43 Z2225 43)⟩,(R u109 Z3151 109),(R Z4580 u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z4596,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z1305 u90 90),(R Z5653 u96 96),(R Z1305 u90 90),(R Z1305 u90 90)⟩,⟨(R u107 Z2232 107),(R Z6889 u24 24),(R u107 Z2232 107),(R u107 Z2232 107)⟩,(R u126 (R u118 Z3195 118) 126)⟩,⟨⟨Z194,(R (R Z4978 u76 76) u87 87),Z194,Z194⟩,⟨(R u26 Z1530 26),(R Z5754 u96 96),(R u26 Z1530 26),(R u26 Z1530 26)⟩,⟨(R u49 Z2524 49),Z7160,(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3572⟩,⟨⟨(R (R Z590 u16 16) u28 28),(R (R Z5330 u87 87) u96 96),(R (R Z590 u16 16) u28 28),(R (R Z590 u16 16) u28 28)⟩,⟨Z1862,(R Z5856 u112 112),Z1862,Z1862⟩,⟨(R u113 Z2718 113),(R Z7525 u28 28),(R u113 Z2718 113),(R u113 Z2718 113)⟩,Z3868⟩,⟨⟨Z1037,Z5475,Z1037,Z1037⟩,⟨(R Z2044 u111 111),Z6718,(R Z2044 u111 111),(R Z2044 u111 111)⟩,⟨Z2942,(R Z7733 u28 28),Z2942,Z2942⟩,(R (R Z4404 u87 87) u112 112)⟩⟩,⟨⟨⟨Z35,Z4646,Z35,Z35⟩,⟨(R Z1382 u28 28),Z5673,(R Z1382 u28 28),(R Z1382 u28 28)⟩,⟨(R u43 Z2251 43),Z6966,(R u43 Z2251 43),(R u43 Z2251 43)⟩,(R Z3260 u111 111)⟩,⟨⟨(R u78 Z281 78),(R Z5008 u76 76),(R u78 Z281 78),(R u78 Z281 78)⟩,⟨Z1590,(R (R Z5774 u96 96) u112 112),Z1590,Z1590⟩,⟨Z2575,(R Z7238 u28 28),Z2575,Z2575⟩,Z3632⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z5377 u96 96) u112 112),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1884,Z6174,Z1884,Z1884⟩,⟨(R u126 (R u118 Z2780 118) 126),(R Z7588 u28 28),(R u126 (R u118 Z2780 118) 126),(R u126 (R u118 Z2780 118) 126)⟩,(R (R Z4082 u76 76) u96 96)⟩,⟨⟨(R Z1094 u87 87),(R Z5499 u112 112),(R Z1094 u87 87),(R Z1094 u87 87)⟩,⟨Z2061,Z6745,Z2061,Z2061⟩,⟨(R u107 Z3028 107),Z7777,(R u107 Z3028 107),(R u107 Z3028 107)⟩,(R Z4495 u112 112)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4700 u112 112),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1412,Z5702,Z1412,Z1412⟩,⟨(R u109 Z2325 109),Z7003,(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3339⟩,⟨⟨(R u8 Z366 8),(R Z5028 u76 76),(R u8 Z366 8),(R u8 Z366 8)⟩,⟨(R u113 (R u65 Z1723 65) 113),Z5798,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨Z2639,(R Z7411 u24 24),Z2639,Z2639⟩,Z3756⟩,⟨⟨Z959,(R (R Z5421 u87 87) u96 96),Z959,Z959⟩,⟨Z1956,Z6422,Z1956,Z1956⟩,⟨Z2830,(R (R Z7646 u24 24) u28 28),Z2830,Z2830⟩,Z4254⟩,⟨⟨(R u118 Z1137 118),(R Z5536 u87 87),(R u118 Z1137 118),(R u118 Z1137 118)⟩,⟨(R (R Z2100 u72 72) u112 112),(R (R Z6819 u24 24) u28 28),(R (R Z2100 u72 72) u112 112),(R (R Z2100 u72 72) u112 112)⟩,⟨Z3079,(R Z7836 u64 64),Z3079,Z3079⟩,Z4530⟩⟩,⟨⟨⟨Z141,(R (R Z4956 u76 76) u96 96),Z141,Z141⟩,⟨Z1489,Z5726,Z1489,Z1489⟩,⟨(R u49 Z2505 49),Z7104,(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3437⟩,⟨⟨(R u78 Z492 78),(R Z5051 u76 76),(R u78 Z492 78),(R u78 Z492 78)⟩,⟨Z1784,(R Z5823 u112 112),Z1784,Z1784⟩,⟨Z2669,(R Z7451 u28 28),Z2669,Z2669⟩,Z3821⟩,⟨⟨Z1018,(R Z5454 u96 96),Z1018,Z1018⟩,⟨Z2006,(R Z6546 u28 28),Z2006,Z2006⟩,⟨Z2874,(R Z7673 u24 24),Z2874,Z2874⟩,(R Z4352 u112 112)⟩,⟨⟨(R (R (R Z1248 u72 72) u87 87) u96 96),(R Z5555 u87 87),(R (R (R Z1248 u72 72) u87 87) u96 96),(R (R (R Z1248 u72 72) u87 87) u96 96)⟩,⟨(R Z2202 u110 110),Z6850,(R Z2202 u110 110),(R Z2202 u110 110)⟩,Z3105,(R Z4566 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4608,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u26 Z1314 26),(R Z5658 u112 112),(R u26 Z1314 26),(R u26 Z1314 26)⟩,⟨(R u107 Z2239 107),Z6896,(R u107 Z2239 107),(R u107 Z2239 107)⟩,(R u126 (R Z3207 u110 110) 126)⟩,⟨⟨(R u65 Z221 65),(R Z4994 u76 76),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u126 (R u78 Z1555 78) 126),(R Z5758 u96 96),(R u126 (R u78 Z1555 78) 126),(R u126 (R u78 Z1555 78) 126)⟩,⟨(R u49 Z2531 49),Z7191,(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3591⟩,⟨⟨(R u80 (R u78 Z709 78) 80),(R Z5336 u87 87),(R u80 (R u78 Z709 78) 80),(R u80 (R u78 Z709 78) 80)⟩,⟨Z1867,(R Z5867 u112 112),Z1867,Z1867⟩,⟨(R u113 Z2726 113),(R Z7560 u64 64),(R u113 Z2726 113),(R u113 Z2726 113)⟩,Z3883⟩,⟨⟨Z1042,(R Z5483 u112 112),Z1042,Z1042⟩,⟨Z2049,Z6723,Z2049,Z2049⟩,⟨(R u26 Z2962 26),(R Z7743 u28 28),(R u26 Z2962 26),(R u26 Z2962 26)⟩,(R Z4418 u87 87)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4664,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1388,Z5681,Z1388,Z1388⟩,⟨(R u107 Z2276 107),(R Z6975 u24 24),(R u107 Z2276 107),(R u107 Z2276 107)⟩,(R u126 Z3291 126)⟩,⟨⟨(R u78 Z293 78),(R (R Z5013 u76 76) u96 96),(R u78 Z293 78),(R u78 Z293 78)⟩,⟨(R u79 Z1617 79),(R (R Z5780 u96 96) u112 112),(R u79 Z1617 79),(R u79 Z1617 79)⟩,⟨(R u113 Z2602 113),(R Z7248 u28 28),(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3641⟩,⟨⟨Z883,(R Z5385 u112 112),Z883,Z883⟩,⟨Z1888,(R Z6230 u64 64),Z1888,Z1888⟩,⟨Z2794,(R Z7611 u64 64),Z2794,Z2794⟩,(R Z4090 u76 76)⟩,⟨⟨Z1103,Z5507,Z1103,Z1103⟩,⟨(R u8 Z2065 8),(R Z6783 u28 28),(R u8 Z2065 8),(R u8 Z2065 8)⟩,⟨(R u107 Z3037 107),(R Z7786 u64 64),(R u107 Z3037 107),(R u107 Z3037 107)⟩,Z4502⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4712,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R (R (R Z1462 u76 76) u90 90) u96 96),(R Z5710 u96 96),(R (R (R Z1462 u76 76) u90 90) u96 96),(R (R (R Z1462 u76 76) u90 90) u96 96)⟩,⟨(R u45 Z2334 45),Z7024,(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3378⟩,⟨⟨(R (R (R u8 Z379 8) u16 16) u24 24),(R Z5032 u76 76),(R (R (R u8 Z379 8) u16 16) u24 24),(R (R (R u8 Z379 8) u16 16) u24 24)⟩,⟨Z1755,Z5803,Z1755,Z1755⟩,⟨Z2648,(R (R Z7424 u24 24) u28 28),Z2648,Z2648⟩,Z3761⟩,⟨⟨Z971,(R Z5428 u87 87),Z971,Z971⟩,⟨(R Z1969 u54 54),(R Z6446 u64 64),(R Z1969 u54 54),(R Z1969 u54 54)⟩,⟨(R Z2837 u87 87),(R Z7652 u24 24),(R Z2837 u87 87),(R Z2837 u87 87)⟩,(R Z4274 u96 96)⟩,⟨⟨Z1160,(R Z5541 u87 87),Z1160,Z1160⟩,⟨(R u109 (R u107 Z2129 107) 109),(R Z6823 u24 24),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨Z3089,(R Z7848 u64 64),Z3089,Z3089⟩,Z4538⟩⟩,⟨⟨⟨(R u8 Z159 8),(R (R Z4961 u76 76) u112 112),(R u8 Z159 8),(R u8 Z159 8)⟩,⟨Z1503,Z5731,Z1503,Z1503⟩,⟨(R u113 Z2509 113),(R Z7112 u24 24),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3491⟩,⟨⟨(R u43 Z516 43),Z5316,(R u43 Z516 43),(R u43 Z516 43)⟩,⟨(R u107 Z1818 107),(R Z5828 u112 112),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨Z2673,(R Z7460 u64 64),Z2673,Z2673⟩,Z3829⟩,⟨⟨Z1023,(R Z5459 u112 112),Z1023,Z1023⟩,⟨Z2021,Z6582,Z2021,Z2021⟩,⟨(R u118 Z2878 118),(R (R Z7686 u24 24) u64 64),(R u118 Z2878 118),(R u118 Z2878 118)⟩,(R Z4374 u87 87)⟩,⟨⟨(R (R (R Z1252 u72 72) u87 87) u96 96),(R Z5560 u87 87),(R (R (R Z1252 u72 72) u87 87) u96 96),(R (R (R Z1252 u72 72) u87 87) u96 96)⟩,⟨(R u43 Z2212 43),Z6856,(R u43 Z2212 43),(R u43 Z2212 43)⟩,(R u126 (R u109 Z3137 109) 126),(R (R Z4571 u96 96) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4624,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u26 Z1324 26),(R Z5663 u96 96),(R u26 Z1324 26),(R u26 Z1324 26)⟩,⟨(R u43 Z2243 43),(R Z6936 u28 28),(R u43 Z2243 43),(R u43 Z2243 43)⟩,(R Z3235 u64 64)⟩,⟨⟨(R u65 Z233 65),(R Z4999 u76 76),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1574,(R (R Z5763 u96 96) u112 112),Z1574,Z1574⟩,⟨(R u113 Z2551 113),(R Z7201 u64 64),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3613⟩,⟨⟨(R u80 (R u79 Z755 79) 80),(R Z5358 u112 112),(R u80 (R u79 Z755 79) 80),(R u80 (R u79 Z755 79) 80)⟩,⟨Z1874,Z5998,Z1874,Z1874⟩,⟨(R u126 (R u118 Z2771 118) 126),(R Z7570 u24 24),(R u126 (R u118 Z2771 118) 126),(R u126 (R u118 Z2771 118) 126)⟩,(R Z4058 u76 76)⟩,⟨⟨Z1065,Z5488,Z1065,Z1065⟩,⟨(R u8 Z2053 8),Z6733,(R u8 Z2053 8),(R u8 Z2053 8)⟩,⟨(R u126 Z2984 126),(R Z7754 u28 28),(R u126 Z2984 126),(R u126 Z2984 126)⟩,(R Z4474 u96 96)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4678,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1394,Z5686,Z1394,Z1394⟩,⟨(R u45 Z2301 45),(R Z6980 u24 24),(R u45 Z2301 45),(R u45 Z2301 45)⟩,(R (R Z3315 u96 96) u112 112)⟩,⟨⟨(R u8 Z306 8),(R (R Z5017 u76 76) u96 96),(R u8 Z306 8),(R u8 Z306 8)⟩,⟨(R (R (R Z1648 u16 16) u28 28) u64 64),(R Z5787 u96 96),(R (R (R Z1648 u16 16) u28 28) u64 64),(R (R (R Z1648 u16 16) u28 28) u64 64)⟩,⟨(R u113 Z2612 113),Z7263,(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3672⟩,⟨⟨(R Z931 u90 90),(R Z5398 u112 112),(R Z931 u90 90),(R Z931 u90 90)⟩,⟨(R u45 Z1898 45),Z6314,(R u45 Z1898 45),(R u45 Z1898 45)⟩,⟨Z2807,Z7620,Z2807,Z2807⟩,(R (R Z4103 u76 76) u112 112)⟩,⟨⟨Z1127,(R Z5524 u87 87),Z1127,Z1127⟩,⟨(R u8 Z2069 8),(R Z6794 u24 24),(R u8 Z2069 8),(R u8 Z2069 8)⟩,⟨(R u107 Z3045 107),Z7797,(R u107 Z3045 107),(R u107 Z3045 107)⟩,(R Z4513 u96 96)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4728,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1467,(R Z5714 u96 96),Z1467,Z1467⟩,⟨(R Z2456 u64 64),Z7042,(R Z2456 u64 64),(R Z2456 u64 64)⟩,Z3395⟩,⟨⟨(R u65 Z440 65),(R Z5038 u76 76),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1771,(R Z5810 u112 112),Z1771,Z1771⟩,⟨Z2652,(R Z7432 u24 24),Z2652,Z2652⟩,Z3769⟩,⟨⟨(R Z988 u87 87),Z5445,(R Z988 u87 87),(R Z988 u87 87)⟩,⟨(R u118 Z1975 118),(R Z6470 u24 24),(R u118 Z1975 118),(R u118 Z1975 118)⟩,⟨(R (R Z2861 u54 54) u64 64),(R Z7657 u24 24),(R (R Z2861 u54 54) u64 64),(R (R Z2861 u54 54) u64 64)⟩,(R Z4316 u87 87)⟩,⟨⟨Z1165,(R (R Z5545 u87 87) u96 96),Z1165,Z1165⟩,⟨Z2155,Z6833,Z2155,Z2155⟩,Z3096,Z4550⟩⟩,⟨⟨⟨Z177,(R (R Z4967 u76 76) u87 87),Z177,Z177⟩,⟨(R Z1515 u77 77),Z5742,(R Z1515 u77 77),(R Z1515 u77 77)⟩,⟨(R u113 Z2514 113),Z7119,(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3498⟩,⟨⟨(R u107 (R u79 Z551 79) 107),Z5320,(R u107 (R u79 Z551 79) 107),(R u107 (R u79 Z551 79) 107)⟩,⟨Z1837,Z5834,Z1837,Z1837⟩,⟨Z2677,(R Z7482 u64 64),Z2677,Z2677⟩,Z3858⟩,⟨⟨Z1028,(R Z5464 u96 96),Z1028,Z1028⟩,⟨Z2026,(R Z6626 u64 64),Z2026,Z2026⟩,⟨(R u118 Z2882 118),(R (R Z7696 u28 28) u64 64),(R u118 Z2882 118),(R u118 Z2882 118)⟩,(R (R Z4382 u87 87) u96 96)⟩,⟨⟨Z1266,(R Z5565 u87 87),Z1266,Z1266⟩,⟨(R u43 Z2222 43),(R Z6868 u64 64),(R u43 Z2222 43),(R u43 Z2222 43)⟩,(R u109 Z3145 109),(R Z4577 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z4632 u112 112),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R (R u26 Z1329 26) u28 28),(R (R Z5667 u96 96) u112 112),(R (R u26 Z1329 26) u28 28),(R (R u26 Z1329 26) u28 28)⟩,⟨(R u43 Z2247 43),Z6954,(R u43 Z2247 43),(R u43 Z2247 43)⟩,Z3239⟩,⟨⟨(R u8 Z251 8),(R Z5004 u76 76),(R u8 Z251 8),(R u8 Z251 8)⟩,⟨Z1581,(R (R Z5769 u96 96) u112 112),Z1581,Z1581⟩,⟨(R u118 (R u113 Z2555 113) 118),(R Z7226 u64 64),(R u118 (R u113 Z2555 113) 118),(R u118 (R u113 Z2555 113) 118)⟩,Z3617⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z5368 u112 112),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1879,(R Z6054 u24 24),Z1879,Z1879⟩,⟨(R u118 Z2776 118),(R Z7578 u28 28),(R u118 Z2776 118),(R u118 Z2776 118)⟩,(R Z4074 u76 76)⟩,⟨⟨(R Z1089 u87 87),(R Z5494 u112 112),(R Z1089 u87 87),(R Z1089 u87 87)⟩,⟨Z2057,Z6739,Z2057,Z2057⟩,⟨Z2999,(R (R Z7768 u28 28) u64 64),Z2999,Z2999⟩,Z4490⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4692,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1408,Z5694,Z1408,Z1408⟩,⟨(R u45 Z2311 45),(R Z6992 u28 28),(R u45 Z2311 45),(R u45 Z2311 45)⟩,Z3322⟩,⟨⟨(R (R Z349 u72 72) u87 87),(R Z5022 u76 76),(R (R Z349 u72 72) u87 87),(R (R Z349 u72 72) u87 87)⟩,⟨(R u49 (R u1 Z1688 1) 49),Z5793,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u113 Z2617 113),(R Z7292 u64 64),(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3708⟩,⟨⟨Z936,Z5412,Z936,Z936⟩,⟨(R u109 Z1930 109),(R Z6402 u24 24),(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨Z2818,(R (R Z7633 u24 24) u28 28),Z2818,Z2818⟩,(R Z4110 u76 76)⟩,⟨⟨Z1132,(R (R Z5532 u87 87) u96 96),Z1132,Z1132⟩,⟨Z2087,Z6809,Z2087,Z2087⟩,⟨(R (R Z3075 u28 28) u64 64),(R Z7807 u64 64),(R (R Z3075 u28 28) u64 64),(R (R Z3075 u28 28) u64 64)⟩,Z4520⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4951 u76 76),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1473,(R Z5720 u112 112),Z1473,Z1473⟩,⟨(R (R Z2460 u16 16) u64 64),Z7090,(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,Z3432⟩,⟨⟨Z463,(R Z5044 u76 76),Z463,Z463⟩,⟨Z1779,Z5817,Z1779,Z1779⟩,⟨Z2661,Z7442,Z2661,Z2661⟩,Z3795⟩,⟨⟨Z999,(R Z5449 u112 112),Z999,Z999⟩,⟨Z1982,Z6498,Z1982,Z1982⟩,⟨(R u118 Z2867 118),(R (R Z7666 u24 24) u64 64),(R u118 Z2867 118),(R u118 Z2867 118)⟩,Z4336⟩,⟨⟨(R Z1171 u24 24),(R (R Z5550 u87 87) u96 96),(R Z1171 u24 24),(R Z1171 u24 24)⟩,⟨Z2178,(R Z6846 u28 28),Z2178,Z2178⟩,Z3101,(R Z4558 u96 96)⟩⟩,⟨⟨⟨(R Z190 u72 72),(R (R Z4971 u76 76) u87 87),(R Z190 u72 72),(R Z190 u72 72)⟩,⟨Z1519,Z5747,Z1519,Z1519⟩,⟨(R u113 Z2518 113),Z7139,(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3519⟩,⟨⟨(R u107 Z558 107),Z5324,(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1856,(R Z5846 u112 112),Z1856,Z1856⟩,⟨(R u118 (R u113 Z2708 113) 118),(R Z7504 u24 24),(R u118 (R u113 Z2708 113) 118),(R u118 (R u113 Z2708 113) 118)⟩,Z3862⟩,⟨⟨Z1032,(R (R Z5468 u96 96) u112 112),Z1032,Z1032⟩,⟨Z2035,(R Z6670 u64 64),Z2035,Z2035⟩,⟨(R u113 Z2928 113),(R Z7704 u64 64),(R u113 Z2928 113),(R u113 Z2928 113)⟩,(R Z4392 u87 87)⟩,⟨⟨Z1299,(R (R Z5578 u87 87) u112 112),Z1299,Z1299⟩,⟨(R u107 Z2226 107),(R Z6873 u64 64),(R u107 Z2226 107),(R u107 Z2226 107)⟩,(R u126 Z3185 126),(R Z4586 u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4600,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1306,Z5654,Z1306,Z1306⟩,⟨(R u107 Z2233 107),(R Z6891 u28 28),(R u107 Z2233 107),(R u107 Z2233 107)⟩,(R u126 Z3197 126)⟩,⟨⟨(R u1 Z195 1),(R Z4991 u76 76),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R (R Z1543 u14 14) u62 62),(R Z5755 u96 96),(R (R Z1543 u14 14) u62 62),(R (R Z1543 u14 14) u62 62)⟩,⟨(R u49 Z2525 49),(R Z7162 u64 64),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3575⟩,⟨⟨(R (R Z591 u16 16) u28 28),(R Z5331 u87 87),(R (R Z591 u16 16) u28 28),(R (R Z591 u16 16) u28 28)⟩,⟨Z1863,Z5857,Z1863,Z1863⟩,⟨(R u113 Z2719 113),(R (R Z7530 u28 28) u64 64),(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z3875⟩,⟨⟨Z1038,Z5478,Z1038,Z1038⟩,⟨(R Z2046 u111 111),(R Z6719 u24 24),(R Z2046 u111 111),(R Z2046 u111 111)⟩,⟨Z2946,(R Z7735 u28 28),Z2946,Z2946⟩,(R Z4408 u87 87)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4648,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z1383 u28 28),(R Z5675 u112 112),(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨(R u43 Z2252 43),(R Z6970 u64 64),(R u43 Z2252 43),(R u43 Z2252 43)⟩,(R Z3261 u111 111)⟩,⟨⟨(R u78 Z282 78),(R Z5009 u76 76),(R u78 Z282 78),(R u78 Z282 78)⟩,⟨(R u79 Z1610 79),(R Z5775 u96 96),(R u79 Z1610 79),(R u79 Z1610 79)⟩,⟨(R u49 Z2576 49),Z7239,(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3633⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z5378 u96 96),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1885,Z6182,Z1885,Z1885⟩,⟨(R u118 Z2783 118),(R (R Z7596 u28 28) u64 64),(R u118 Z2783 118),(R u118 Z2783 118)⟩,(R (R Z4083 u76 76) u96 96)⟩,⟨⟨Z1095,(R Z5500 u112 112),Z1095,Z1095⟩,⟨(R u8 Z2062 8),Z6758,(R u8 Z2062 8),(R u8 Z2062 8)⟩,⟨(R u107 Z3031 107),(R Z7781 u64 64),(R u107 Z3031 107),(R u107 Z3031 107)⟩,(R Z4496 u112 112)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4706 u112 112),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1448,Z5704,Z1448,Z1448⟩,⟨(R (R (R u109 (R Z2328 u77 77) 109) u110 110) u111 111),(R Z7008 u64 64),(R (R (R u109 (R Z2328 u77 77) 109) u110 110) u111 111),(R (R (R u109 (R Z2328 u77 77) 109) u110 110) u111 111)⟩,Z3352⟩,⟨⟨(R (R u8 Z375 8) u16 16),(R Z5029 u76 76),(R (R u8 Z375 8) u16 16),(R (R u8 Z375 8) u16 16)⟩,⟨Z1731,Z5799,Z1731,Z1731⟩,⟨Z2645,(R Z7413 u28 28),Z2645,Z2645⟩,Z3758⟩,⟨⟨Z960,(R Z5425 u87 87),Z960,Z960⟩,⟨(R Z1964 u54 54),Z6426,(R Z1964 u54 54),(R Z1964 u54 54)⟩,⟨Z2834,(R (R Z7647 u24 24) u28 28),Z2834,Z2834⟩,(R Z4258 u87 87)⟩,⟨⟨(R u118 Z1140 118),(R (R Z5537 u87 87) u112 112),(R u118 Z1140 118),(R u118 Z1140 118)⟩,⟨(R (R Z2101 u72 72) u112 112),(R Z6820 u24 24),(R (R Z2101 u72 72) u112 112),(R (R Z2101 u72 72) u112 112)⟩,⟨Z3083,(R Z7841 u64 64),Z3083,Z3083⟩,Z4532⟩⟩,⟨⟨⟨(R u8 Z146 8),(R Z4957 u76 76),(R u8 Z146 8),(R u8 Z146 8)⟩,⟨Z1490,(R Z5727 u112 112),Z1490,Z1490⟩,⟨(R u113 Z2506 113),(R (R Z7108 u24 24) u28 28),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3439⟩,⟨⟨(R u78 Z503 78),(R Z5053 u76 76),(R u78 Z503 78),(R u78 Z503 78)⟩,⟨(R u43 Z1789 43),Z5824,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨Z2670,(R (R Z7452 u28 28) u64 64),Z2670,Z2670⟩,Z3823⟩,⟨⟨Z1020,Z5455,Z1020,Z1020⟩,⟨Z2017,Z6570,Z2017,Z2017⟩,⟨Z2875,(R Z7675 u24 24),Z2875,Z2875⟩,Z4358⟩,⟨⟨(R (R Z1249 u87 87) u96 96),(R Z5556 u87 87),(R (R Z1249 u87 87) u96 96),(R (R Z1249 u87 87) u96 96)⟩,⟨(R Z2203 u110 110),Z6851,(R Z2203 u110 110),(R Z2203 u110 110)⟩,(R u45 Z3119 45),(R Z4568 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4612,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u26 Z1315 26),Z5659,(R u26 Z1315 26),(R u26 Z1315 26)⟩,⟨(R u107 Z2240 107),Z6898,(R u107 Z2240 107),(R u107 Z2240 107)⟩,Z3211⟩,⟨⟨(R u65 Z226 65),(R Z4996 u76 76),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u126 (R u78 Z1565 78) 126),(R Z5760 u96 96),(R u126 (R u78 Z1565 78) 126),(R u126 (R u78 Z1565 78) 126)⟩,⟨(R u49 Z2532 49),(R Z7192 u28 28),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3598⟩,⟨⟨(R u80 (R u78 Z711 78) 80),Z5352,(R u80 (R u78 Z711 78) 80),(R u80 (R u78 Z711 78) 80)⟩,⟨Z1869,Z5978,Z1869,Z1869⟩,⟨(R u126 (R u118 Z2762 118) 126),(R Z7566 u64 64),(R u126 (R u118 Z2762 118) 126),(R u126 (R u118 Z2762 118) 126)⟩,Z3884⟩,⟨⟨Z1044,Z5484,Z1044,Z1044⟩,⟨Z2050,Z6725,Z2050,Z2050⟩,⟨(R u126 Z2973 126),(R (R Z7747 u28 28) u64 64),(R u126 Z2973 126),(R u126 Z2973 126)⟩,(R Z4420 u87 87)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4672,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1389,(R Z5682 u112 112),Z1389,Z1389⟩,⟨(R (R Z2294 u76 76) u112 112),(R Z6976 u24 24),(R (R Z2294 u76 76) u112 112),(R (R Z2294 u76 76) u112 112)⟩,(R u126 Z3292 126)⟩,⟨⟨(R Z296 u72 72),(R (R Z5014 u76 76) u96 96),(R Z296 u72 72),(R Z296 u72 72)⟩,⟨(R (R Z1620 u87 87) u96 96),(R (R Z5782 u96 96) u112 112),(R (R Z1620 u87 87) u96 96),(R (R Z1620 u87 87) u96 96)⟩,⟨(R u113 Z2603 113),(R Z7251 u28 28),(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3649⟩,⟨⟨Z906,Z5389,Z906,Z906⟩,⟨Z1889,Z6298,Z1889,Z1889⟩,⟨Z2795,Z7612,Z2795,Z2795⟩,(R Z4098 u76 76)⟩,⟨⟨Z1112,(R Z5521 u87 87),Z1112,Z1112⟩,⟨Z2066,Z6787,Z2066,Z2066⟩,⟨(R u107 Z3041 107),(R Z7790 u64 64),(R u107 Z3041 107),(R u107 Z3041 107)⟩,Z4504⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4718,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R (R Z1464 u76 76) u96 96),(R Z5711 u96 96),(R (R Z1464 u76 76) u96 96),(R (R Z1464 u76 76) u96 96)⟩,⟨(R u45 (R u43 Z2383 43) 45),(R Z7026 u64 64),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,Z3380⟩,⟨⟨Z406,(R Z5033 u76 76),Z406,Z406⟩,⟨Z1756,Z5806,Z1756,Z1756⟩,⟨Z2649,(R Z7425 u24 24),Z2649,Z2649⟩,Z3762⟩,⟨⟨(R Z983 u87 87),(R Z5430 u87 87),(R Z983 u87 87),(R Z983 u87 87)⟩,⟨Z1970,(R (R Z6454 u24 24) u28 28),Z1970,Z1970⟩,⟨(R Z2838 u87 87),(R Z7653 u24 24),(R Z2838 u87 87),(R Z2838 u87 87)⟩,(R Z4276 u96 96)⟩,⟨⟨Z1161,(R (R Z5542 u87 87) u96 96),Z1161,Z1161⟩,⟨(R u109 (R u107 Z2139 107) 109),(R Z6824 u24 24),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,Z3092,Z4540⟩⟩,⟨⟨⟨(R u8 Z160 8),(R Z4962 u76 76),(R u8 Z160 8),(R u8 Z160 8)⟩,⟨Z1507,(R Z5733 u112 112),Z1507,Z1507⟩,⟨(R u113 Z2511 113),(R Z7113 u24 24),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3493⟩,⟨⟨(R u43 Z522 43),(R Z5317 u96 96),(R u43 Z522 43),(R u43 Z522 43)⟩,⟨(R u107 Z1819 107),(R Z5829 u112 112),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨Z2674,(R Z7473 u64 64),Z2674,Z2674⟩,Z3830⟩,⟨⟨Z1025,Z5460,Z1025,Z1025⟩,⟨Z2022,Z6590,Z2022,Z2022⟩,⟨(R u118 Z2879 118),(R (R Z7687 u24 24) u64 64),(R u118 Z2879 118),(R u118 Z2879 118)⟩,(R Z4376 u87 87)⟩,⟨⟨(R (R Z1253 u72 72) u96 96),(R (R Z5561 u87 87) u112 112),(R (R Z1253 u72 72) u96 96),(R (R Z1253 u72 72) u96 96)⟩,⟨(R u43 Z2213 43),Z6857,(R u43 Z2213 43),(R u43 Z2213 43)⟩,(R u126 (R u109 Z3139 109) 126),(R (R Z4572 u96 96) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4626,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u26 Z1325 26),(R Z5664 u96 96),(R u26 Z1325 26),(R u26 Z1325 26)⟩,⟨(R u43 Z2244 43),Z6940,(R u43 Z2244 43),(R u43 Z2244 43)⟩,(R Z3236 u64 64)⟩,⟨⟨(R u65 Z239 65),(R Z5001 u76 76),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1576,(R Z5764 u96 96),Z1576,Z1576⟩,⟨(R u113 Z2552 113),Z7204,(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3614⟩,⟨⟨(R u80 (R u79 Z756 79) 80),Z5360,(R u80 (R u79 Z756 79) 80),(R u80 (R u79 Z756 79) 80)⟩,⟨Z1875,Z6006,Z1875,Z1875⟩,⟨(R u118 Z2772 118),(R Z7572 u24 24),(R u118 Z2772 118),(R u118 Z2772 118)⟩,(R Z4062 u76 76)⟩,⟨⟨Z1068,(R Z5489 u112 112),Z1068,Z1068⟩,⟨Z2054,Z6734,Z2054,Z2054⟩,⟨Z2986,(R Z7756 u28 28),Z2986,Z2986⟩,(R Z4476 u96 96)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4680,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1395,(R Z5688 u112 112),Z1395,Z1395⟩,⟨(R u45 Z2303 45),(R (R Z6981 u24 24) u64 64),(R u45 Z2303 45),(R u45 Z2303 45)⟩,Z3319⟩,⟨⟨(R u8 Z310 8),(R (R Z5018 u76 76) u96 96),(R u8 Z310 8),(R u8 Z310 8)⟩,⟨(R (R (R Z1649 u16 16) u24 24) u64 64),Z5790,(R (R (R Z1649 u16 16) u24 24) u64 64),(R (R (R Z1649 u16 16) u24 24) u64 64)⟩,⟨(R u113 Z2613 113),(R Z7264 u64 64),(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3680⟩,⟨⟨Z932,Z5399,Z932,Z932⟩,⟨(R u109 Z1918 109),Z6326,(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨Z2810,(R Z7622 u64 64),Z2810,Z2810⟩,(R (R Z4104 u76 76) u112 112)⟩,⟨⟨(R u118 Z1128 118),(R (R Z5527 u87 87) u112 112),(R u118 Z1128 118),(R u118 Z1128 118)⟩,⟨Z2076,Z6800,Z2076,Z2076⟩,⟨Z3047,Z7798,Z3047,Z3047⟩,(R Z4514 u96 96)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4937 u76 76),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1468,(R Z5716 u96 96),Z1468,Z1468⟩,⟨(R Z2457 u16 16),(R Z7070 u24 24),(R Z2457 u16 16),(R Z2457 u16 16)⟩,Z3397⟩,⟨⟨(R u65 Z446 65),(R Z5041 u76 76),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1772,Z5811,Z1772,Z1772⟩,⟨Z2653,(R (R Z7433 u24 24) u64 64),Z2653,Z2653⟩,Z3773⟩,⟨⟨Z989,Z5446,Z989,Z989⟩,⟨Z1976,(R Z6474 u24 24),Z1976,Z1976⟩,⟨(R (R (R Z2864 u24 24) u54 54) u64 64),(R Z7658 u24 24),(R (R (R Z2864 u24 24) u54 54) u64 64),(R (R (R Z2864 u24 24) u54 54) u64 64)⟩,Z4326⟩,⟨⟨Z1166,(R (R (R Z5546 u87 87) u96 96) u112 112),Z1166,Z1166⟩,⟨Z2175,(R Z6839 u28 28),Z2175,Z2175⟩,Z3097,Z4552⟩⟩,⟨⟨⟨Z183,(R (R Z4968 u76 76) u87 87),Z183,Z183⟩,⟨(R Z1516 u77 77),(R Z5743 u112 112),(R Z1516 u77 77),(R Z1516 u77 77)⟩,⟨(R u113 Z2515 113),Z7122,(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3500⟩,⟨⟨(R u107 Z554 107),Z5321,(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1849,Z5836,Z1849,Z1849⟩,⟨Z2679,(R Z7487 u64 64),Z2679,Z2679⟩,Z3859⟩,⟨⟨Z1029,(R Z5465 u96 96),Z1029,Z1029⟩,⟨Z2029,Z6630,Z2029,Z2029⟩,⟨Z2884,Z7697,Z2884,Z2884⟩,(R (R Z4384 u87 87) u96 96)⟩,⟨⟨Z1292,(R (R Z5567 u87 87) u112 112),Z1292,Z1292⟩,⟨(R u43 Z2223 43),Z6869,(R u43 Z2223 43),(R u43 Z2223 43)⟩,(R u109 Z3147 109),(R Z4578 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4636,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1360,(R Z5668 u96 96),Z1360,Z1360⟩,⟨(R u43 Z2248 43),(R Z6959 u24 24),(R u43 Z2248 43),(R u43 Z2248 43)⟩,Z3244⟩,⟨⟨(R u8 Z260 8),(R Z5005 u76 76),(R u8 Z260 8),(R u8 Z260 8)⟩,⟨Z1583,(R Z5770 u96 96),Z1583,Z1583⟩,⟨(R u113 Z2556 113),(R (R Z7228 u24 24) u28 28),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3618⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z5369,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1881,Z6066,Z1881,Z1881⟩,⟨(R u126 (R u118 Z2777 118) 126),Z7579,(R u126 (R u118 Z2777 118) 126),(R u126 (R u118 Z2777 118) 126)⟩,(R Z4078 u76 76)⟩,⟨⟨(R Z1090 u87 87),Z5495,(R Z1090 u87 87),(R Z1090 u87 87)⟩,⟨(R u8 Z2058 8),Z6740,(R u8 Z2058 8),(R u8 Z2058 8)⟩,⟨(R u43 Z3005 43),Z7770,(R u43 Z3005 43),(R u43 Z3005 43)⟩,Z4492⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4694 u112 112),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1409,(R Z5698 u112 112),Z1409,Z1409⟩,⟨(R u45 Z2312 45),(R Z6998 u28 28),(R u45 Z2312 45),(R u45 Z2312 45)⟩,Z3325⟩,⟨⟨(R u8 Z354 8),(R (R Z5024 u76 76) u112 112),(R u8 Z354 8),(R u8 Z354 8)⟩,⟨(R u49 (R u1 Z1697 1) 49),Z5795,(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,⟨Z2626,(R Z7399 u24 24),Z2626,Z2626⟩,Z3712⟩,⟨⟨Z941,Z5414,Z941,Z941⟩,⟨(R u109 Z1931 109),Z6406,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨Z2819,(R (R Z7642 u24 24) u64 64),Z2819,Z2819⟩,(R Z4112 u76 76)⟩,⟨⟨Z1133,(R Z5533 u87 87),Z1133,Z1133⟩,⟨(R (R Z2097 u72 72) u112 112),Z6811,(R (R Z2097 u72 72) u112 112),(R (R Z2097 u72 72) u112 112)⟩,⟨(R Z3076 u28 28),Z7820,(R Z3076 u28 28),(R Z3076 u28 28)⟩,Z4522⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z4952 u76 76) u87 87),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1477,Z5721,Z1477,Z1477⟩,⟨(R u49 Z2490 49),(R Z7095 u24 24),(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3433⟩,⟨⟨(R u26 Z469 26),(R (R Z5047 u76 76) u112 112),(R u26 Z469 26),(R u26 Z469 26)⟩,⟨Z1780,(R Z5818 u112 112),Z1780,Z1780⟩,⟨Z2662,(R Z7443 u64 64),Z2662,Z2662⟩,Z3799⟩,⟨⟨Z1005,Z5450,Z1005,Z1005⟩,⟨(R u118 Z1985 118),(R Z6530 u64 64),(R u118 Z1985 118),(R u118 Z1985 118)⟩,⟨(R u118 Z2868 118),(R Z7667 u24 24),(R u118 Z2868 118),(R u118 Z2868 118)⟩,Z4346⟩,⟨⟨(R Z1172 u24 24),(R Z5551 u87 87),(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨Z2179,(R (R Z6847 u28 28) u64 64),Z2179,Z2179⟩,Z3102,(R Z4560 u96 96)⟩⟩,⟨⟨⟨(R Z191 u76 76),(R (R Z4973 u76 76) u87 87),(R Z191 u76 76),(R Z191 u76 76)⟩,⟨(R u26 Z1520 26),Z5749,(R u26 Z1520 26),(R u26 Z1520 26)⟩,⟨(R u113 Z2519 113),(R Z7144 u64 64),(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3521⟩,⟨⟨(R (R Z586 u16 16) u28 28),Z5326,(R (R Z586 u16 16) u28 28),(R (R Z586 u16 16) u28 28)⟩,⟨Z1858,Z5847,Z1858,Z1858⟩,⟨(R u118 (R u113 Z2712 113) 118),(R Z7507 u24 24),(R u118 (R u113 Z2712 113) 118),(R u118 (R u113 Z2712 113) 118)⟩,Z3863⟩,⟨⟨Z1033,(R Z5469 u96 96),Z1033,Z1033⟩,⟨Z2038,(R Z6686 u64 64),Z2038,Z2038⟩,⟨(R u113 Z2930 113),(R Z7711 u64 64),(R u113 Z2930 113),(R u113 Z2930 113)⟩,(R Z4398 u87 87)⟩,⟨⟨(R Z1301 u90 90),(R (R Z5580 u87 87) u112 112),(R Z1301 u90 90),(R Z1301 u90 90)⟩,⟨(R u107 Z2228 107),(R Z6877 u64 64),(R u107 Z2228 107),(R u107 Z2228 107)⟩,(R u126 (R u118 Z3186 118) 126),(R Z4588 u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),(R Z4602 u112 112),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u26 Z1312 26),Z5655,(R u26 Z1312 26),(R u26 Z1312 26)⟩,⟨(R u107 Z2234 107),Z6892,(R u107 Z2234 107),(R u107 Z2234 107)⟩,(R u126 (R u118 Z3199 118) 126)⟩,⟨⟨(R u1 Z200 1),(R (R Z4992 u76 76) u96 96),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u78 Z1553 78),(R (R Z5756 u96 96) u112 112),(R u78 Z1553 78),(R u78 Z1553 78)⟩,⟨(R u49 Z2526 49),Z7164,(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3579⟩,⟨⟨(R u45 Z637 45),(R Z5334 u87 87),(R u45 Z637 45),(R u45 Z637 45)⟩,⟨Z1864,(R Z5863 u112 112),Z1864,Z1864⟩,⟨(R u113 Z2720 113),(R Z7538 u64 64),(R u113 Z2720 113),(R u113 Z2720 113)⟩,Z3880⟩,⟨⟨Z1040,Z5480,Z1040,Z1040⟩,⟨(R Z2047 u111 111),(R Z6721 u28 28),(R Z2047 u111 111),(R Z2047 u111 111)⟩,⟨Z2949,(R Z7739 u28 28),Z2949,Z2949⟩,(R Z4410 u87 87)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4652,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z1385 u28 28),Z5676,(R Z1385 u28 28),(R Z1385 u28 28)⟩,⟨(R u107 Z2270 107),(R (R Z6972 u24 24) u28 28),(R u107 Z2270 107),(R u107 Z2270 107)⟩,(R Z3262 u111 111)⟩,⟨⟨(R u78 Z290 78),(R Z5011 u76 76),(R u78 Z290 78),(R u78 Z290 78)⟩,⟨Z1611,(R Z5778 u96 96),Z1611,Z1611⟩,⟨(R u49 Z2579 49),Z7246,(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3635⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z5381 u96 96),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1886,Z6190,Z1886,Z1886⟩,⟨Z2787,Z7599,Z2787,Z2787⟩,(R (R Z4084 u76 76) u96 96)⟩,⟨⟨Z1100,(R Z5502 u112 112),Z1100,Z1100⟩,⟨Z2063,(R Z6763 u64 64),Z2063,Z2063⟩,⟨(R u107 Z3033 107),Z7782,(R u107 Z3033 107),(R u107 Z3033 107)⟩,Z4498⟩⟩,⟨⟨⟨Z87,(R Z4708 u112 112),Z87,Z87⟩,⟨(R (R (R Z1460 u76 76) u90 90) u96 96),(R Z5708 u96 96),(R (R (R Z1460 u76 76) u90 90) u96 96),(R (R (R Z1460 u76 76) u90 90) u96 96)⟩,⟨(R u45 Z2330 45),Z7010,(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3372⟩,⟨⟨(R (R (R u8 Z377 8) u16 16) u24 24),(R Z5030 u76 76),(R (R (R u8 Z377 8) u16 16) u24 24),(R (R (R u8 Z377 8) u16 16) u24 24)⟩,⟨Z1742,Z5801,Z1742,Z1742⟩,⟨Z2646,Z7417,Z2646,Z2646⟩,Z3759⟩,⟨⟨Z962,(R (R Z5426 u87 87) u112 112),Z962,Z962⟩,⟨(R Z1966 u54 54),Z6430,(R Z1966 u54 54),(R Z1966 u54 54)⟩,⟨(R Z2835 u87 87),(R (R Z7650 u24 24) u28 28),(R Z2835 u87 87),(R Z2835 u87 87)⟩,Z4266⟩,⟨⟨Z1142,(R Z5538 u87 87),Z1142,Z1142⟩,⟨(R u45 (R u43 Z2103 43) 45),(R Z6821 u24 24),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨Z3085,(R Z7842 u64 64),Z3085,Z3085⟩,(R Z4534 u112 112)⟩⟩,⟨⟨⟨(R u8 Z152 8),(R Z4958 u76 76),(R u8 Z152 8),(R u8 Z152 8)⟩,⟨Z1493,Z5728,Z1493,Z1493⟩,⟨(R u113 Z2507 113),(R Z7109 u24 24),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3488⟩,⟨⟨(R (R Z509 u76 76) u90 90),(R Z5313 u87 87),(R (R Z509 u76 76) u90 90),(R (R Z509 u76 76) u90 90)⟩,⟨Z1807,Z5825,Z1807,Z1807⟩,⟨Z2671,Z7455,Z2671,Z2671⟩,Z3825⟩,⟨⟨Z1021,Z5456,Z1021,Z1021⟩,⟨Z2018,Z6574,Z2018,Z2018⟩,⟨Z2876,(R (R Z7677 u24 24) u64 64),Z2876,Z2876⟩,Z4360⟩,⟨⟨(R (R Z1250 u72 72) u87 87),(R Z5558 u87 87),(R (R Z1250 u72 72) u87 87),(R (R Z1250 u72 72) u87 87)⟩,⟨(R Z2204 u110 110),Z6853,(R Z2204 u110 110),(R Z2204 u110 110)⟩,(R u45 Z3121 45),(R (R Z4569 u96 96) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4618,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u26 Z1316 26),Z5660,(R u26 Z1316 26),(R u26 Z1316 26)⟩,⟨(R (R u107 Z2241 107) u111 111),(R Z6916 u64 64),(R (R u107 Z2241 107) u111 111),(R (R u107 Z2241 107) u111 111)⟩,(R Z3232 u64 64)⟩,⟨⟨(R u65 Z227 65),(R (R Z4997 u76 76) u112 112),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1572,(R Z5761 u96 96),Z1572,Z1572⟩,⟨(R u118 (R u113 Z2549 113) 118),Z7193,(R u118 (R u113 Z2549 113) 118),(R u118 (R u113 Z2549 113) 118)⟩,Z3601⟩,⟨⟨(R u78 Z714 78),(R Z5353 u96 96),(R u78 Z714 78),(R u78 Z714 78)⟩,⟨Z1870,(R Z5982 u24 24),Z1870,Z1870⟩,⟨(R u126 (R u118 Z2768 118) 126),(R (R Z7568 u24 24) u28 28),(R u126 (R u118 Z2768 118) 126),(R u126 (R u118 Z2768 118) 126)⟩,Z3885⟩,⟨⟨Z1063,Z5485,Z1063,Z1063⟩,⟨Z2051,Z6726,Z2051,Z2051⟩,⟨(R u126 Z2978 126),(R Z7748 u28 28),(R u126 Z2978 126),(R u126 Z2978 126)⟩,Z4470⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4674 u112 112),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1391,Z5683,Z1391,Z1391⟩,⟨(R u45 Z2299 45),(R Z6977 u24 24),(R u45 Z2299 45),(R u45 Z2299 45)⟩,Z3295⟩,⟨⟨Z300,(R (R Z5015 u76 76) u96 96),Z300,Z300⟩,⟨(R (R (R Z1646 u16 16) u24 24) u28 28),(R Z5783 u96 96),(R (R (R Z1646 u16 16) u24 24) u28 28),(R (R (R Z1646 u16 16) u24 24) u28 28)⟩,⟨(R u113 Z2604 113),(R Z7255 u28 28),(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3654⟩,⟨⟨Z922,(R Z5392 u112 112),Z922,Z922⟩,⟨Z1890,(R Z6302 u24 24),Z1890,Z1890⟩,⟨Z2796,(R Z7617 u64 64),Z2796,Z2796⟩,(R Z4100 u76 76)⟩,⟨⟨Z1124,(R (R Z5522 u87 87) u96 96),Z1124,Z1124⟩,⟨(R u8 Z2067 8),(R Z6792 u64 64),(R u8 Z2067 8),(R u8 Z2067 8)⟩,⟨(R u107 Z3042 107),(R Z7795 u64 64),(R u107 Z3042 107),(R u107 Z3042 107)⟩,Z4510⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4720,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R (R (R Z1465 u76 76) u90 90) u96 96),(R (R Z5712 u96 96) u112 112),(R (R (R Z1465 u76 76) u90 90) u96 96),(R (R (R Z1465 u76 76) u90 90) u96 96)⟩,⟨(R u45 (R u43 Z2393 43) 45),(R Z7035 u64 64),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,Z3392⟩,⟨⟨Z429,(R Z5035 u76 76),Z429,Z429⟩,⟨Z1768,(R Z5807 u112 112),Z1768,Z1768⟩,⟨Z2650,(R Z7428 u24 24),Z2650,Z2650⟩,Z3763⟩,⟨⟨(R Z984 u87 87),Z5443,(R Z984 u87 87),(R Z984 u87 87)⟩,⟨(R u118 Z1972 118),(R Z6458 u24 24),(R u118 Z1972 118),(R u118 Z1972 118)⟩,⟨Z2840,(R Z7654 u24 24),Z2840,Z2840⟩,Z4282⟩,⟨⟨Z1163,(R (R Z5543 u87 87) u96 96),Z1163,Z1163⟩,⟨(R u109 (R u107 Z2140 107) 109),(R (R Z6828 u24 24) u64 64),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,Z3093,Z4542⟩⟩,⟨⟨⟨Z161,(R Z4963 u76 76),Z161,Z161⟩,⟨Z1510,Z5734,Z1510,Z1510⟩,⟨(R u113 Z2512 113),(R Z7115 u24 24),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3495⟩,⟨⟨(R u43 Z528 43),Z5318,(R u43 Z528 43),(R u43 Z528 43)⟩,⟨(R u107 Z1827 107),(R Z5831 u112 112),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨Z2675,Z7476,Z2675,Z2675⟩,Z3831⟩,⟨⟨Z1026,Z5461,Z1026,Z1026⟩,⟨Z2023,(R Z6598 u64 64),Z2023,Z2023⟩,⟨(R u118 Z2880 118),(R Z7688 u28 28),(R u118 Z2880 118),(R u118 Z2880 118)⟩,(R Z4378 u87 87)⟩,⟨⟨Z1254,(R Z5562 u87 87),Z1254,Z1254⟩,⟨(R u43 Z2214 43),Z6858,(R u43 Z2214 43),(R u43 Z2214 43)⟩,(R u126 (R u109 Z3141 109) 126),(R Z4574 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4628,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u26 Z1326 26),(R Z5665 u96 96),(R u26 Z1326 26),(R u26 Z1326 26)⟩,⟨(R u43 Z2245 43),(R Z6945 u64 64),(R u43 Z2245 43),(R u43 Z2245 43)⟩,Z3237⟩,⟨⟨(R Z244 u77 77),(R (R Z5002 u76 76) u96 96),(R Z244 u77 77),(R Z244 u77 77)⟩,⟨Z1577,(R Z5765 u96 96),Z1577,Z1577⟩,⟨(R u118 (R u113 Z2553 113) 118),(R Z7214 u64 64),(R u118 (R u113 Z2553 113) 118),(R u118 (R u113 Z2553 113) 118)⟩,Z3615⟩,⟨⟨(R u80 (R u79 Z758 79) 80),Z5362,(R u80 (R u79 Z758 79) 80),(R u80 (R u79 Z758 79) 80)⟩,⟨Z1876,(R Z6026 u64 64),Z1876,Z1876⟩,⟨(R u126 (R u118 Z2774 118) 126),(R Z7573 u24 24),(R u126 (R u118 Z2774 118) 126),(R u126 (R u118 Z2774 118) 126)⟩,(R Z4064 u76 76)⟩,⟨⟨Z1076,Z5490,Z1076,Z1076⟩,⟨Z2055,Z6735,Z2055,Z2055⟩,⟨(R u126 Z2989 126),(R (R Z7758 u28 28) u64 64),(R u126 Z2989 126),(R u126 Z2989 126)⟩,Z4478⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4684,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1403,Z5689,Z1403,Z1403⟩,⟨(R u45 Z2306 45),Z6986,(R u45 Z2306 45),(R u45 Z2306 45)⟩,Z3320⟩,⟨⟨(R u79 Z341 79),(R (R Z5020 u76 76) u96 96),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R (R (R (R Z1650 u16 16) u24 24) u28 28) u64 64),(R Z5791 u112 112),(R (R (R (R Z1650 u16 16) u24 24) u28 28) u64 64),(R (R (R (R Z1650 u16 16) u24 24) u28 28) u64 64)⟩,⟨(R u113 Z2614 113),(R Z7282 u64 64),(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3684⟩,⟨⟨(R Z933 u90 90),(R Z5408 u112 112),(R Z933 u90 90),(R Z933 u90 90)⟩,⟨(R u109 Z1924 109),(R Z6346 u64 64),(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨Z2815,(R Z7631 u64 64),Z2815,Z2815⟩,(R Z4106 u76 76)⟩,⟨⟨(R u118 Z1130 118),(R Z5528 u87 87),(R u118 Z1130 118),(R u118 Z1130 118)⟩,⟨Z2078,(R Z6805 u64 64),Z2078,Z2078⟩,⟨Z3052,Z7803,Z3052,Z3052⟩,(R Z4516 u96 96)⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z4940 u76 76),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1471,Z5718,Z1471,Z1471⟩,⟨(R (R Z2458 u16 16) u64 64),Z7077,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,Z3399⟩,⟨⟨(R Z455 u77 77),(R (R Z5042 u76 76) u112 112),(R Z455 u77 77),(R Z455 u77 77)⟩,⟨Z1774,Z5813,Z1774,Z1774⟩,⟨Z2654,(R Z7434 u28 28),Z2654,Z2654⟩,Z3793⟩,⟨⟨Z992,Z5447,Z992,Z992⟩,⟨(R u118 Z1979 118),(R Z6486 u24 24),(R u118 Z1979 118),(R u118 Z1979 118)⟩,⟨(R (R Z2865 u24 24) u64 64),(R (R Z7659 u24 24) u64 64),(R (R Z2865 u24 24) u64 64),(R (R Z2865 u24 24) u64 64)⟩,(R Z4330 u96 96)⟩,⟨⟨Z1167,(R (R Z5547 u87 87) u96 96),Z1167,Z1167⟩,⟨Z2176,(R Z6842 u28 28),Z2176,Z2176⟩,Z3099,(R Z4554 u96 96)⟩⟩,⟨⟨⟨(R (R Z188 u72 72) u76 76),(R (R (R Z4969 u76 76) u87 87) u96 96),(R (R Z188 u72 72) u76 76),(R (R Z188 u72 72) u76 76)⟩,⟨(R Z1517 u77 77),(R Z5744 u112 112),(R Z1517 u77 77),(R Z1517 u77 77)⟩,⟨(R u113 Z2516 113),(R Z7128 u28 28),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3506⟩,⟨⟨(R u107 (R u79 Z556 79) 107),(R Z5322 u112 112),(R u107 (R u79 Z556 79) 107),(R u107 (R u79 Z556 79) 107)⟩,⟨Z1850,(R Z5843 u112 112),Z1850,Z1850⟩,⟨Z2680,(R Z7488 u64 64),Z2680,Z2680⟩,Z3860⟩,⟨⟨Z1030,(R Z5466 u96 96),Z1030,Z1030⟩,⟨Z2032,Z6662,Z2032,Z2032⟩,⟨Z2885,Z7702,Z2885,Z2885⟩,(R Z4388 u87 87)⟩,⟨⟨Z1293,(R Z5573 u87 87),Z1293,Z1293⟩,⟨(R u43 Z2224 43),Z6871,(R u43 Z2224 43),(R u43 Z2224 43)⟩,(R u109 Z3150 109),(R Z4579 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4638,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1371,(R Z5669 u96 96),Z1371,Z1371⟩,⟨(R u43 Z2249 43),(R Z6961 u28 28),(R u43 Z2249 43),(R u43 Z2249 43)⟩,Z3246⟩,⟨⟨(R u8 Z263 8),(R Z5006 u76 76),(R u8 Z263 8),(R u8 Z263 8)⟩,⟨Z1585,(R Z5771 u96 96),Z1585,Z1585⟩,⟨(R u113 Z2557 113),(R Z7229 u24 24),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3619⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z5372,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1882,(R Z6098 u64 64),Z1882,Z1882⟩,⟨(R u126 (R u118 Z2778 118) 126),Z7583,(R u126 (R u118 Z2778 118) 126),(R u126 (R u118 Z2778 118) 126)⟩,(R Z4080 u76 76)⟩,⟨⟨(R Z1091 u87 87),Z5496,(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨(R u8 Z2059 8),Z6742,(R u8 Z2059 8),(R u8 Z2059 8)⟩,⟨(R u43 Z3009 43),(R Z7775 u64 64),(R u43 Z3009 43),(R u43 Z3009 43)⟩,(R Z4493 u112 112)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4696 u112 112),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1410,(R Z5699 u112 112),Z1410,Z1410⟩,⟨(R u109 Z2322 109),(R (R Z7000 u28 28) u64 64),(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3327⟩,⟨⟨(R u8 Z357 8),(R Z5025 u76 76),(R u8 Z357 8),(R u8 Z357 8)⟩,⟨(R u113 (R u65 Z1714 65) 113),Z5796,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨Z2628,Z7402,Z2628,Z2628⟩,Z3716⟩,⟨⟨Z953,(R Z5419 u87 87),Z953,Z953⟩,⟨Z1939,(R Z6410 u28 28),Z1939,Z1939⟩,⟨Z2821,(R (R Z7643 u24 24) u28 28),Z2821,Z2821⟩,(R Z4118 u76 76)⟩,⟨⟨(R u118 Z1134 118),(R Z5534 u87 87),(R u118 Z1134 118),(R u118 Z1134 118)⟩,⟨(R Z2098 u72 72),Z6812,(R Z2098 u72 72),(R Z2098 u72 72)⟩,⟨(R (R Z3077 u28 28) u64 64),(R Z7822 u64 64),(R (R Z3077 u28 28) u64 64),(R (R Z3077 u28 28) u64 64)⟩,Z4524⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4954 u76 76),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1487,Z5722,Z1487,Z1487⟩,⟨(R u49 Z2491 49),Z7101,(R u49 Z2491 49),(R u49 Z2491 49)⟩,Z3434⟩,⟨⟨Z474,(R (R Z5048 u76 76) u112 112),Z474,Z474⟩,⟨Z1781,Z5819,Z1781,Z1781⟩,⟨Z2663,(R Z7444 u28 28),Z2663,Z2663⟩,Z3800⟩,⟨⟨Z1016,Z5451,Z1016,Z1016⟩,⟨(R u118 Z1988 118),(R Z6538 u28 28),(R u118 Z1988 118),(R u118 Z1988 118)⟩,⟨(R u118 Z2869 118),(R Z7668 u24 24),(R u118 Z2869 118),(R u118 Z2869 118)⟩,Z4348⟩,⟨⟨(R Z1173 u24 24),(R Z5552 u87 87),(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨Z2197,Z6848,Z2197,Z2197⟩,Z3103,(R Z4562 u96 96)⟩⟩,⟨⟨⟨(R (R Z192 u72 72) u76 76),(R (R (R Z4974 u76 76) u87 87) u112 112),(R (R Z192 u72 72) u76 76),(R (R Z192 u72 72) u76 76)⟩,⟨Z1521,Z5751,Z1521,Z1521⟩,⟨(R u113 Z2520 113),Z7146,(R u113 Z2520 113),(R u113 Z2520 113)⟩,Z3536⟩,⟨⟨(R Z587 u16 16),(R Z5328 u87 87),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1859,(R Z5853 u112 112),Z1859,Z1859⟩,⟨(R u118 (R u113 Z2713 113) 118),(R (R Z7511 u24 24) u64 64),(R u118 (R u113 Z2713 113) 118),(R u118 (R u113 Z2713 113) 118)⟩,Z3864⟩,⟨⟨Z1034,(R Z5470 u96 96),Z1034,Z1034⟩,⟨Z2041,(R Z6710 u64 64),Z2041,Z2041⟩,⟨(R u113 Z2934 113),(R Z7722 u64 64),(R u113 Z2934 113),(R u113 Z2934 113)⟩,(R Z4400 u87 87)⟩,⟨⟨(R Z1302 u90 90),(R Z5581 u87 87),(R Z1302 u90 90),(R Z1302 u90 90)⟩,⟨(R u107 Z2229 107),(R Z6883 u64 64),(R u107 Z2229 107),(R u107 Z2229 107)⟩,(R u126 (R u118 Z3189 118) 126),Z4592⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27436 ok27436)
