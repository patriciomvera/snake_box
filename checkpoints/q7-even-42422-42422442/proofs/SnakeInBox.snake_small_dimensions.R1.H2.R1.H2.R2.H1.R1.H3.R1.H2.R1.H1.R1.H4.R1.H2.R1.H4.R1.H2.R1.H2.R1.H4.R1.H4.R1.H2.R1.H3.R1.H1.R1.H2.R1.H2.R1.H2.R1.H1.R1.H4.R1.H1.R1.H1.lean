import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1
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
private def s34394 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3195139) (lf 6789194534027151147028) (lf 57349)) (node (lf 57728185999369) (lf 900827140072210486) (lf 57728185999369) (lf 57728185999369)) (node (lf 35738356228145) (lf 837756396002197534) (lf 35738356228145) (lf 35738356228145)) (node (lf 1826975) (lf 116009885581324) (lf 1826975) (lf 1826975))) (node (node (lf 110512261111941) (lf 3424565) (lf 1044938478649671716) (lf 110512261111941)) (node (lf 130304812916909) (lf 837753103238774808) (lf 130304812916909) (lf 130304812916909)) (node (lf 57730333745161) (lf 1080956277062221864) (lf 57730333745161) (lf 57730333745161)) (node (lf 66528037642281) (lf 129756533588076) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 2080579607) (lf 3309933) (lf 1098981674580869162) (lf 2080579607)) (node (lf 837769598262853778) (lf 100065222787126) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 8781650092016033906830) (lf 102261024309294) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 140203907735787) (lf 936852085713534984) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 1302681) (lf 927848735823216664) (lf 8560172056890246201400) (lf 1302681)) (node (lf 101717107875993) (lf 6862963498122637312024) (lf 101717107875993) (lf 101717107875993)) (node (lf 2023641) (lf 927843785873408058) (lf 2023641) (lf 2023641)) (node (lf 958549) (lf 882803388063301644) (lf 958549) (lf 958549)))) (node (node (node (lf 1335435) (lf 3244301) (lf 8707691946493453205524) (lf 1335435)) (node (lf 128104447385737) (lf 102265521111098) (lf 128104447385737) (lf 128104447385737)) (node (lf 12953559225) (lf 7084387480700872769566) (lf 12953559225) (lf 12953559225)) (node (lf 1990887) (lf 950352990869733412) (lf 1990887) (lf 1990887))) (node (node (lf 13624270987) (lf 3522881) (lf 8707628905994274553894) (lf 13624270987)) (node (lf 61027123601455) (lf 900806796556959774) (lf 61027123601455) (lf 61027123601455)) (node (lf 7969930299079227113608) (lf 7600977385056530694184) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 1049465172316979368) (lf 846754804398145544) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 10330573011789929414664) (lf 3219847) (lf 8560118009296671146032) (lf 10330573011789929414664)) (node (lf 1387172460663029796) (lf 1080969473349779520) (lf 1387172460663029796) (lf 1387172460663029796)) (node (lf 132505178595533) (lf 1144024264971190318) (lf 132505178595533) (lf 132505178595533)) (node (lf 62129856913489) (lf 765693303332175884) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 1400995) (lf 918821190502735902) (lf 1098982775300456510) (lf 1400995)) (node (lf 105015911211163) (lf 7527091320773662916632) (lf 105015911211163) (lf 105015911211163)) (node (lf 6510288969) (lf 918839885153534016) (lf 6510288969) (lf 6510288969)) (node (lf 17114783975) (lf 134153036005388) (lf 17114783975) (lf 17114783975)))) (node (node (node (lf 10000343173) (lf 3440927) (lf 7674593222366639472676) (lf 10000343173)) (node (lf 90068884532267570048622626) (lf 109962102308936) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 46734412161093) (lf 7600959365160463040542) (lf 46734412161093) (lf 46734412161093)) (node (lf 7852564549) (lf 950356289807319082) (lf 7852564549) (lf 7852564549))) (node (node (lf 113810124972175) (lf 3375445) (lf 882808892198256678) (lf 113810124972175)) (node (lf 62125695688745) (lf 92368641196072) (lf 62125695688745) (lf 62125695688745)) (node (lf 44535388872717) (lf 819749698234925100) (lf 44535388872717) (lf 44535388872717)) (node (lf 9224444023324234301610) (lf 8560027915313891016712) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 119309428007049) (lf 107212988088350) (lf 8560226095687728234544) (lf 119309428007049)) (node (lf 135802102669479) (lf 113259362123854) (lf 135802102669479) (lf 135802102669479)) (node (lf 696403) (lf 7084387493895012302902) (lf 696403) (lf 696403)) (node (lf 132507192074417) (lf 1062939679260966924) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 88859811120685952419553314) (lf 92369916461096) (lf 9003074061943710777406) (lf 88859811120685952419553314)) (node (lf 35738356244535) (lf 900803496411463704) (lf 35738356244535) (lf 35738356244535)) (node (lf 104576584825608356753915930) (lf 927851480844189768) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 17114816755) (lf 846777894545326094) (lf 17114816755) (lf 17114816755)))) (node (node (node (lf 11208351879) (lf 3195179) (lf 6789203550022498926628) (lf 11208351879)) (node (lf 59926672416811) (lf 1144030864524427348) (lf 59926672416811) (lf 59926672416811)) (node (lf 1630279) (lf 86869472444446) (lf 1630279) (lf 1630279)) (node (lf 7047274567) (lf 1098994319367241776) (lf 7047274567) (lf 7047274567))) (node (node (lf 3422724115) (lf 3514795) (lf 6789203553321033809962) (lf 3422724115)) (node (lf 132504104607889) (lf 105562780467246) (lf 132504104607889) (lf 132504104607889)) (node (lf 1695823) (lf 9371864818334892130348) (lf 1695823) (lf 1695823)) (node (lf 1080994218402152652) (lf 846773496096096264) (lf 1080994218402152652) (lf 1080994218402152652))) (node (node (lf 1548443) (lf 113262785069134) (lf 8781532982476628590642) (lf 1548443)) (node (lf 8120639543) (lf 6715326495137909162008) (lf 8120639543) (lf 8120639543)) (node (lf 9003002018649834406084) (lf 9371900852629469298742) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 7852679219) (lf 882798990016725004) (lf 7852679219) (lf 7852679219))) (node (node (lf 57727112241189) (lf 107214866432046) (lf 57727112241189) (lf 57727112241189)) (node (lf 34638307647519) (lf 7084306415907579953182) (lf 34638307647519) (lf 34638307647519)) (node (lf 1810525) (lf 1144027563506466894) (lf 1810525) (lf 1810525)) (node (lf 14093884494345342271550) (lf 6789140490831622602772) (lf 14093884494345342271550) (lf 14093884494345342271550))))) (node (node (node (node (lf 548871) (lf 3285391) (lf 9002803822876323872788) (lf 548871)) (node (lf 128104447402149) (lf 107214598307894) (lf 128104447402149) (lf 128104447402149)) (node (lf 175926223028272) (lf 954849988058660894) (lf 175926223028272) (lf 175926223028272)) (node (lf 1585320401457348688) (lf 14966816780) (lf 1585320401457348688) (lf 1585320401457348688))) (node (node (lf 6198790635083801870468) (lf 3506487) (lf 9002866882067200196644) (lf 6198790635083801870468)) (node (lf 1062946280693907620) (lf 927825095786348568) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 99135754527527676485877768) (lf 7084369471799921393704) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 108807456308923179341512744) (lf 1098994320709419076) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 10268893331) (lf 3342703) (lf 8707746001783609655338) (lf 10268893331)) (node (lf 8929061901273685835922) (lf 918836588229263418) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 62127843434573) (lf 918839882200645678) (lf 62127843434573) (lf 62127843434573)) (node (lf 140203907735759) (lf 1098981672299167752) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 12953313433) (lf 89620399194136) (lf 8560226100085774745656) (lf 12953313433)) (node (lf 864792845495894168) (lf 9371720692151699734552) (lf 864792845495894168) (lf 864792845495894168)) (node (lf 1728663) (lf 1080966173204283450) (lf 1728663) (lf 1728663)) (node (lf 134706416615636) (lf 855785088431357964) (lf 134706416615636) (lf 134706416615636)))) (node (node (node (lf 7158066364012550996100) (lf 3211535) (lf 1062952876085444628) (lf 7158066364012550996100)) (node (lf 128105521160329) (lf 900825489529700416) (lf 128105521160329) (lf 128105521160329)) (node (lf 1581245) (lf 7822257243650597011486) (lf 1581245) (lf 1581245)) (node (lf 1925283) (lf 1004400584444756004) (lf 1925283) (lf 1925283))) (node (node (lf 1206988890263601156) (lf 3227973) (lf 8560081975002093977638) (lf 1206988890263601156)) (node (lf 61026049810471) (lf 86871083057182) (lf 61026049810471) (lf 61026049810471)) (node (lf 8560262142083443753096) (lf 954855486422417448) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 7449976939) (lf 6567707497755597504520) (lf 7449976939) (lf 7449976939))) (node (node (lf 10268893321) (lf 3441021) (lf 855787295105073200) (lf 10268893321)) (node (lf 34638441930803) (lf 927851484065415240) (lf 34638441930803) (lf 34638441930803)) (node (lf 132505178595473) (lf 112158239719470) (lf 132505178595473) (lf 132505178595473)) (node (lf 62129722695729) (lf 103364025286668) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 88255274378863047984037892) (lf 954870333990141982) (lf 1071964476071067716) (lf 88255274378863047984037892)) (node (lf 7010609527555859234970) (lf 837753100017549336) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 5973286937) (lf 927847084408291392) (lf 5973286937) (lf 5973286937)) (node (lf 66528306077753) (lf 1062957271447273484) (lf 66528306077753) (lf 66528306077753)))) (node (node (node (lf 13221666949) (lf 3178789) (lf 6789167521225479897124) (lf 13221666949)) (node (lf 102815948431499) (lf 954875284275494988) (lf 102815948431499) (lf 102815948431499)) (node (lf 117111747322053) (lf 900806794946347038) (lf 117111747322053) (lf 117111747322053)) (node (lf 16443580645) (lf 950363986388828202) (lf 16443580645) (lf 16443580645))) (node (node (lf 927828394321764486) (lf 3490133) (lf 1071960076548161574) (lf 927828394321764486)) (node (lf 62126769446953) (lf 94567664042028) (lf 62126769446953) (lf 62126769446953)) (node (lf 100344827939109294114947084) (lf 837764096744439852) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 7584194605) (lf 6789149491433807593480) (lf 7584194605) (lf 7584194605))) (node (node (lf 2080595979) (lf 9664225326) (lf 9003074054247129382960) (lf 2080595979)) (node (lf 105015642742935) (lf 1080980468466057300) (lf 105015642742935) (lf 105015642742935)) (node (lf 1990867) (lf 7527136373262611120182) (lf 1990867) (lf 1990867)) (node (lf 16175177961) (lf 828753594659684364) (lf 16175177961) (lf 16175177961))) (node (node (lf 100616656707719) (lf 837764099630121004) (lf 9003074071839315427408) (lf 100616656707719)) (node (lf 35738356211759) (lf 918817894920978456) (lf 35738356211759) (lf 35738356211759)) (node (lf 2056413) (lf 1080973869785677896) (lf 2056413) (lf 2056413)) (node (lf 16846250171) (lf 882808890587643918) (lf 16846250171) (lf 16846250171)))) (node (node (node (lf 1122313) (lf 3457325) (lf 8707664933691781955620) (lf 1122313)) (node (lf 26941055082509) (lf 10939727968) (lf 26941055082509) (lf 26941055082509)) (node (lf 15503794375) (lf 6862963506918730334248) (lf 15503794375) (lf 15503794375)) (node (lf 16577798375) (lf 1062965522482430002) (lf 16577798375) (lf 16577798375))) (node (node (lf 7748434236364146507923) (lf 3228003) (lf 9002812842170206535722) (lf 7748434236364146507923)) (node (lf 1080969475564830864) (lf 116557896908846) (lf 1080969475564830864) (lf 1080969475564830864)) (node (lf 100949364644900102929465358) (lf 837769590141796398) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 1067481769849749676) (lf 8707655911099364409352) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 1810621) (lf 131954482741360) (lf 855787295641944120) (lf 1810621)) (node (lf 66524279136281) (lf 7526983234382605828120) (lf 66524279136281) (lf 66524279136281)) (node (lf 729159) (lf 1080963974181027894) (lf 729159) (lf 729159)) (node (lf 16577880243) (lf 801737494051029004) (lf 16577880243) (lf 16577880243))) (node (node (lf 31338833174537) (lf 112155286855726) (lf 31338833174537) (lf 31338833174537)) (node (lf 96114251522628260181950494) (lf 756691605259616286) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 6241820749) (lf 139646433427552) (lf 6241820749) (lf 6241820749)) (node (lf 17114783983) (lf 7674584206371291693076) (lf 17114783983) (lf 17114783983))))) (node (node (node (node (lf 1204357) (lf 3547567) (lf 7674647256766074994708) (lf 1204357)) (node (lf 101716168335497) (lf 900827140340645946) (lf 101716168335497) (lf 101716168335497)) (node (lf 12953575613) (lf 6863008537417445982238) (lf 12953575613) (lf 12953575613)) (node (lf 876647) (lf 134154579509260) (lf 876647) (lf 876647))) (node (node (lf 7379454317793767399558) (lf 3506491) (lf 9002947946860493013028) (lf 7379454317793767399558)) (node (lf 26941189349415) (lf 83572548370456) (lf 26941189349415) (lf 26941189349415)) (node (lf 114912455614601) (lf 9371783751342576058408) (lf 114912455614601) (lf 114912455614601)) (node (lf 132506789404873) (lf 765686706262343688) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 10671546515) (lf 3375481) (lf 846774598292095024) (lf 10671546515)) (node (lf 3422855189) (lf 1080966174814896186) (lf 3422855189) (lf 3422855189)) (node (lf 53331750395977) (lf 1080969471201902638) (lf 53331750395977) (lf 53331750395977)) (node (lf 1080995317913796814) (lf 8560226073697495678984) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 1581201) (lf 107212987285534) (lf 8781695115361749106744) (lf 1581201)) (node (lf 11585104751532957909018) (lf 918817891967942680) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 2023623) (lf 900825485033406528) (lf 2023623) (lf 2023623)) (node (lf 8121147507) (lf 1062950674377408524) (lf 8121147507) (lf 8121147507)))) (node (node (node (lf 2483101701) (lf 3375385) (lf 9002893894868871446548) (lf 2483101701)) (node (lf 8560118005452542083208) (lf 954868685058244672) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 1581233) (lf 9371783745845017919518) (lf 1581233) (lf 1581233)) (node (lf 1876069) (lf 122608164306980) (lf 1876069) (lf 1876069))) (node (node (lf 9887797121270128132100) (lf 3457353) (lf 846777896155938854) (lf 9887797121270128132100)) (node (lf 34637770711055) (lf 774711504548495400) (lf 34637770711055) (lf 34637770711055)) (node (lf 15772262603) (lf 837764092583591980) (lf 15772262603) (lf 15772262603)) (node (lf 16846266603) (lf 9002677715489687502856) (lf 16846266603) (lf 16846266603))) (node (node (lf 12416393365) (lf 3383707) (lf 1062952877964492848) (lf 12416393365)) (node (lf 93694038668630720082395158) (lf 109960827437128) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 132505178546321) (lf 116554675683374) (lf 132505178546321) (lf 132505178546321)) (node (lf 13577312605488510795824) (lf 747687700647411724) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 774711505958748292) (lf 89620801847326) (lf 1098992670905106512) (lf 774711505958748292)) (node (lf 9224218816401005428890) (lf 7527136356769936703512) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 14564270233) (lf 105561170116672) (lf 14564270233) (lf 14564270233)) (node (lf 13872496543862660726840) (lf 846766899428884494) (lf 13872496543862660726840) (lf 13872496543862660726840)))) (node (node (node (lf 2617319431) (lf 3326245) (lf 9002776810074652622884) (lf 2617319431)) (node (lf 837764100167843978) (lf 954876383787122766) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 125908377247941) (lf 918821193455861790) (lf 125908377247941) (lf 125908377247941)) (node (lf 15906676933) (lf 1062965521945559082) (lf 15906676933) (lf 15906676933))) (node (node (lf 11879456911) (lf 3359067) (lf 6567833617236861780010) (lf 11879456911)) (node (lf 11216124835161333678120) (lf 918828891647868972) (lf 11216124835161333678120) (lf 11216124835161333678120)) (node (lf 130306960662733) (lf 7822284272944942678060) (lf 130306960662733) (lf 130306960662733)) (node (lf 110016382146554406048989228) (lf 8560036922513145774088) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 1269899) (lf 107214867136570) (lf 7674674294856513683506) (lf 1269899)) (node (lf 9076653869361651925142) (lf 9664659552) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 102762974726248130400632900) (lf 864791192066850870) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 16175177905) (lf 936839987327189004) (lf 16175177905) (lf 16175177905))) (node (node (lf 1035927981128999074) (lf 107213927219244) (lf 1035927981128999074) (lf 1035927981128999074)) (node (lf 69823350956079) (lf 954846691940007960) (lf 69823350956079) (lf 69823350956079)) (node (lf 1826971) (lf 954875279242330188) (lf 1826971) (lf 1826971)) (node (lf 208915397509212) (lf 1071960074937548814) (lf 208915397509212) (lf 208915397509212)))) (node (node (node (lf 79791760605869319544422404) (lf 3309873) (lf 7674674287159932289060) (lf 79791760605869319544422404)) (node (lf 11068532859376786243596) (lf 131954482544752) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 8486430125394151096454) (lf 774711501327269928) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16040911015) (lf 1062965522885083192) (lf 16040911015) (lf 16040911015))) (node (node (lf 5704458261) (lf 3178857) (lf 8707691958588081111082) (lf 5704458261)) (node (lf 7717969971) (lf 139647641436206) (lf 7717969971) (lf 7717969971)) (node (lf 131405666967695) (lf 100062001020974) (lf 131405666967695) (lf 131405666967695)) (node (lf 69826572574799) (lf 7010591485112017682440) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 10551960965571011592206) (lf 878288798956634136) (lf 1062952878501363768) (lf 10551960965571011592206)) (node (lf 3825541145) (lf 711652312061558808) (lf 3825541145) (lf 3825541145)) (node (lf 778263) (lf 7822284280641524072506) (lf 778263) (lf 778263)) (node (lf 66528306159701) (lf 882802288551657484) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 26940786647049) (lf 131954482479150) (lf 26940786647049) (lf 26940786647049)) (node (lf 105015911309471) (lf 6862963501421172195358) (lf 105015911309471) (lf 105015911309471)) (node (lf 1810645) (lf 1004399483054063624) (lf 1810645) (lf 1810645)) (node (lf 17114734785) (lf 6789149498030877360148) (lf 17114734785) (lf 17114734785))))) (node (node (node (node (lf 1204359) (lf 3293449) (lf 7010591491709087449108) (lf 1204359)) (node (lf 97318121808009) (lf 954870335869190202) (lf 97318121808009) (lf 97318121808009)) (node (lf 12953575601) (lf 819742000042917918) (lf 12953575601) (lf 12953575601)) (node (lf 1990885) (lf 950356288330924052) (lf 1990885) (lf 1990885))) (node (node (lf 2885787659) (lf 3408193) (lf 6789167522324991524902) (lf 2885787659)) (node (lf 34637904994343) (lf 86871082647582) (lf 34637904994343) (lf 34637904994343)) (node (lf 119310502109321) (lf 864783493874843688) (lf 119310502109321) (lf 119310502109321)) (node (lf 132506789159081) (lf 882780298318807048) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 12282159239) (lf 3473785) (lf 846777896827027504) (lf 12282159239)) (node (lf 7852204069) (lf 918839886764146752) (lf 7852204069) (lf 7852204069)) (node (lf 12396716465226540220488) (lf 927851479636181038) (lf 12396716465226540220488) (lf 12396716465226540220488)) (node (lf 1974385) (lf 792711602964119564) (lf 1974385) (lf 1974385))) (node (node (lf 352291) (lf 878304192522305566) (lf 936853188714823742) (lf 352291)) (node (lf 103916399648939) (lf 83570937151512) (lf 103916399648939) (lf 103916399648939)) (node (lf 1777753) (lf 7600977398250670227520) (lf 1777753) (lf 1777753)) (node (lf 8523800679) (lf 114361826410508) (lf 8523800679) (lf 8523800679)))) (node (node (node (lf 4630618117) (lf 3490073) (lf 9003074038853966594068) (lf 4630618117)) (node (lf 32438747504683) (lf 1080971125838446656) (lf 32438747504683) (lf 32438747504683)) (node (lf 1614019) (lf 7822284265248361283614) (lf 1614019) (lf 1614019)) (node (lf 7047258149) (lf 1099000915631702052) (lf 7047258149) (lf 7047258149))) (node (node (lf 9961448981879698046982) (lf 3440975) (lf 8560118003799113007142) (lf 9961448981879698046982)) (node (lf 1450033) (lf 900812294115098664) (lf 1450033) (lf 1450033)) (node (lf 8634004080183119200394) (lf 94564442816556) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 16040943819) (lf 6789140484234552836104) (lf 16040943819) (lf 16040943819))) (node (node (lf 119309428007061) (lf 83572547674136) (lf 8560145030894435418160) (lf 119309428007061)) (node (lf 105015777091763) (lf 1080976070419546188) (lf 105015777091763) (lf 105015777091763)) (node (lf 1080978823360118928) (lf 8053850158) (lf 1080978823360118928) (lf 1080978823360118928)) (node (lf 132507192107217) (lf 828752495148040204) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 1026915284114751620) (lf 774711505823563816) (lf 1099008064067895404) (lf 1026915284114751620)) (node (lf 12685107373) (lf 8855301930079440338968) (lf 12685107373) (lf 12685107373)) (node (lf 761883) (lf 7822338331533634011208) (lf 761883) (lf 761883)) (node (lf 1007731) (lf 846770197963816974) (lf 1007731) (lf 1007731)))) (node (node (node (lf 10134560903) (lf 3260711) (lf 7674638258362913259556) (lf 10134560903)) (node (lf 1053944578863022218) (lf 116554675683363) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 7822338331541218279556) (lf 8855392005370522796062) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 15369543845) (lf 1004403883784994864) (lf 15369543845) (lf 15369543845))) (node (node (lf 14026940553) (lf 3408225) (lf 7674638261661448142890) (lf 14026940553)) (node (lf 132503030833321) (lf 94567664648236) (lf 132503030833321) (lf 132503030833321)) (node (lf 1062963875027697860) (lf 9371810775139363586092) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 132507057823949) (lf 7010528434717234380808) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 12550660251) (lf 109964250185800) (lf 855787295239290930) (lf 12550660251)) (node (lf 1515577) (lf 139647641436280) (lf 1515577) (lf 1515577)) (node (lf 119311307415701) (lf 918834385984782390) (lf 119311307415701) (lf 119311307415701)) (node (lf 132506789224625) (lf 801734195516096524) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 1384489) (lf 107214597963822) (lf 1384489) (lf 1384489)) (node (lf 69823216705591) (lf 1143997876692516888) (lf 69823216705591) (lf 69823216705591)) (node (lf 2056395) (lf 1080976068808933452) (lf 2056395) (lf 2056395)) (node (lf 2089087) (lf 9002947934765865107470) (lf 2089087) (lf 2089087)))) (node (node (node (lf 110510650499207) (lf 3277107) (lf 9002839860469435924516) (lf 110510650499207)) (node (lf 130303739125925) (lf 756688309945958424) (lf 130303739125925) (lf 130303739125925)) (node (lf 57729796874309) (lf 837761893560336424) (lf 57729796874309) (lf 57729796874309)) (node (lf 1908841) (lf 116011631607876) (lf 1908841) (lf 1908841))) (node (node (lf 14295441557) (lf 3342697) (lf 936852087995236394) (lf 14295441557)) (node (lf 102816619585683) (lf 918834389206007862) (lf 102816619585683) (lf 102816619585683)) (node (lf 8781650092566125297862) (lf 900822184887795758) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 110621361578709332567834670) (lf 8707691939896383438856) (lf 110621361578709332567834670) (lf 110621361578709332567834670))) (node (node (lf 10671546511) (lf 864780748853870616) (lf 7674701319752812838968) (lf 10671546511)) (node (lf 66524816023577) (lf 7527028270378879615000) (lf 66524816023577) (lf 66524816023577)) (node (lf 103367511432038938879508502) (lf 900822186498523194) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 991349) (lf 1071953475719790604) (lf 991349) (lf 991349))) (node (node (lf 57727112224777) (lf 139651063988270) (lf 57727112224777) (lf 57727112224777)) (node (lf 864796144299327646) (lf 774706003769131038) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 1040479) (lf 950373879711924232) (lf 1040479) (lf 1040479)) (node (lf 17047617728) (lf 846770198366470164) (lf 17047617728) (lf 17047617728)))))) (node (node (node (node (node (lf 90117) (lf 3219847) (lf 846773496901402644) (lf 90117)) (node (lf 97318121824421) (lf 918841538581725238) (lf 97318121824421) (lf 97318121824421)) (node (lf 1441187619047669808) (lf 864777994169073694) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 12986944728738600517712) (lf 116010422517772) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 110511187435657) (lf 3506485) (lf 1062952877159186468) (lf 110511187435657)) (node (lf 130304812884133) (lf 864774701003046936) (lf 130304812884133) (lf 130304812884133)) (node (lf 99135754527527676485877828) (lf 92367030173736) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 66527500509225) (lf 129757338894444) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 1677910023) (lf 3342701) (lf 7674701312056231444522) (lf 1677910023)) (node (lf 1089973376620322978) (lf 1144014370574942262) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 1712209) (lf 102262634922030) (lf 1712209) (lf 1712209)) (node (lf 132507192090831) (lf 1044938476770623496) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 1302673) (lf 954852741401444376) (lf 8707746009480191049784) (lf 1302673)) (node (lf 864792845495894168) (lf 7084324427007554584600) (lf 864792845495894168) (lf 864792845495894168)) (node (lf 1777815) (lf 954865383637680186) (lf 1777815) (lf 1777815)) (node (lf 134706416615636) (lf 1062947375842476044) (lf 134706416615636) (lf 134706416615636)))) (node (node (node (lf 1597579) (lf 3293453) (lf 8781478922788425629716) (lf 1597579)) (node (lf 101716705222793) (lf 102262634995770) (lf 101716705222793) (lf 101716705222793)) (node (lf 12953559225) (lf 7379535385880762466334) (lf 12953559225) (lf 12953559225)) (node (lf 1892547) (lf 950356289404665892) (lf 1892547) (lf 1892547))) (node (node (lf 11476885643) (lf 3547567) (lf 6789194543922755797030) (lf 11476885643)) (node (lf 61026184060943) (lf 918821195066474526) (lf 61026184060943) (lf 61026184060943)) (node (lf 8560226109437932765320) (lf 7822338313941447966760) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 1080992019110232232) (lf 7674485120582419595272) (lf 1080992019110232232) (lf 1080992019110232232))) (node (node (lf 10330573028832560988180) (lf 3375485) (lf 8707691961886615994416) (lf 10330573028832560988180)) (node (lf 1387172460663029780) (lf 105562780926016) (lf 1387172460663029780) (lf 1387172460663029780)) (node (lf 114912858316945) (lf 927853678659469358) (lf 114912858316945) (lf 114912858316945)) (node (lf 62129856913457) (lf 792714901499052044) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 1466531) (lf 918821190502998046) (lf 936856487249707076) (lf 1466531)) (node (lf 138001528610987) (lf 819738701508034584) (lf 138001528610987) (lf 138001528610987)) (node (lf 8120967257) (lf 9371864829330008408128) (lf 8120967257) (lf 8120967257)) (node (lf 17114783927) (lf 1044939574134423564) (lf 17114783927) (lf 17114783927)))) (node (node (node (lf 11074084997) (lf 3473695) (lf 8560036937906308562980) (lf 11074084997)) (node (lf 90068884478223274941366282) (lf 109964249792584) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 97926681079912863791333380) (lf 7822320294045380313118) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7852564517) (lf 950357389318963242) (lf 7852564517) (lf 7852564517))) (node (node (lf 711647915559436422) (lf 3391829) (lf 936852087726800934) (lf 711647915559436422)) (node (lf 62126769446959) (lf 1080956279210246184) (lf 62126769446959) (lf 62126769446959)) (node (lf 59928820162573) (lf 9371765739143089799212) (lf 59928820162573) (lf 59928820162573)) (node (lf 1941613) (lf 9002749773083725561864) (lf 1941613) (lf 1941613))) (node (node (lf 7969822186296669536392) (lf 94568939913260) (lf 8707800048277673082928) (lf 7969822186296669536392)) (node (lf 105015642841255) (lf 1080977169931173966) (lf 105015642841255) (lf 105015642841255)) (node (lf 680003) (lf 837769592691966006) (lf 680003) (lf 680003)) (node (lf 16175194321) (lf 1098968476816801804) (lf 16175194321) (lf 16175194321))) (node (node (lf 88859811084653856798556166) (lf 1144006675268616232) (lf 8707800059272789360708) (lf 88859811084653856798556166)) (node (lf 35738356244527) (lf 9371846792941266337816) (lf 35738356244527) (lf 35738356244527)) (node (lf 1827037) (lf 927851482454802504) (lf 1827037) (lf 1827037)) (node (lf 17114816747) (lf 7010591488410552565774) (lf 17114816747) (lf 17114816747)))) (node (node (node (lf 13355835527) (lf 3244331) (lf 846774597486788644) (lf 13355835527)) (node (lf 24741897609229) (lf 1144030866671910996) (lf 24741897609229) (lf 24741897609229)) (node (lf 5302198343) (lf 1144001175227203614) (lf 5302198343) (lf 5302198343)) (node (lf 7047274535) (lf 950360688390766642) (lf 7047274535) (lf 7047274535))) (node (node (lf 10134659219) (lf 3539297) (lf 846774597889441834) (lf 10134659219)) (node (lf 864788446778294416) (lf 109960827043886) (lf 864788446778294416) (lf 864788446778294416)) (node (lf 61028331806735) (lf 954857685445673004) (lf 61028331806735) (lf 61028331806735)) (node (lf 1080994218402152620) (lf 7010555456314998652936) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 12684845205) (lf 10939924576) (lf 9002947954557074407474) (lf 12684845205)) (node (lf 35737953558553) (lf 6862900447727854010392) (lf 35737953558553) (lf 35737953558553)) (node (lf 8117540287063797563540) (lf 1080963973644025910) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 16577896691) (lf 1044928579017981964) (lf 16577896691) (lf 16577896691))) (node (node (lf 31339370061863) (lf 107215269134382) (lf 31339370061863) (lf 31339370061863)) (node (lf 69823216672815) (lf 7379454321087469649950) (lf 69823216672815) (lf 69823216672815)) (node (lf 6510321749) (lf 116556286394452) (lf 6510321749) (lf 6510321749)) (node (lf 17114816759) (lf 846766899831537684) (lf 17114816759) (lf 17114816759))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3293443) (lf 6789203541226405904404) (lf 77978150488493595035746308)) (node (lf 101716705222823) (lf 107214598504502) (lf 101716705222823) (lf 101716705222823)) (node (lf 1441187619047669808) (lf 86867861422110) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 1585320401457315920) (lf 116011630624780) (lf 1585320401457315920) (lf 1585320401457315920))) (node (node (lf 7379382255801213173892) (lf 3359035) (lf 9002893903664964468772) (lf 7379382255801213173892)) (node (lf 1062952877965025450) (lf 954846693550620696) (lf 1062952877965025450) (lf 1062952877965025450)) (node (lf 99135754527527676485861384) (lf 819747499211669544) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 108807751456828358694338600) (lf 1062965524495695952) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 10671562903) (lf 3457393) (lf 8707908131370195288106) (lf 10671562903)) (node (lf 3825623077) (lf 927843787484020794) (lf 3825623077) (lf 3825623077)) (node (lf 53331750412361) (lf 927847081589604398) (lf 53331750412361) (lf 53331750412361)) (node (lf 140203773452495) (lf 7674701293364533772296) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 12953313425) (lf 107212585238552) (lf 8707800052675719594040) (lf 12953313425)) (node (lf 105565532782744) (lf 819738698689396760) (lf 105565532782744) (lf 105565532782744)) (node (lf 1827015) (lf 1144016568390189114) (lf 1827015) (lf 1827015)) (node (lf 134706416615636) (lf 882806686598234124) (lf 134706416615636) (lf 134706416615636)))) (node (node (node (lf 1089541) (lf 3244303) (lf 1098981673104474132) (lf 1089541)) (node (lf 6789194545579406164104) (lf 900827140743299136) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 12953526449) (lf 837756398552432670) (lf 12953526449) (lf 12953526449)) (node (lf 1990851) (lf 950360687451242532) (lf 1990851) (lf 1990851))) (node (node (lf 1207006482449645572) (lf 3293509) (lf 8707655927592038826022) (lf 1207006482449645572)) (node (lf 34637770743823) (lf 1080950781652107294) (lf 34637770743823) (lf 34637770743823)) (node (lf 1663051) (lf 954855488033030184) (lf 1663051) (lf 1663051)) (node (lf 7315742763) (lf 6789068426640514777096) (lf 7315742763) (lf 7315742763))) (node (node (lf 12416393367) (lf 3506557) (lf 882808892869345328) (lf 12416393367)) (node (lf 31339772796967) (lf 954873081829687368) (lf 31339772796967) (lf 31339772796967)) (node (lf 132505178579145) (lf 1144026463994478638) (lf 132505178579145) (lf 132505178579145)) (node (lf 62129722499121) (lf 882786895388639244) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 95119098552453) (lf 89620801650718) (lf 1044949475376562256) (lf 95119098552453)) (node (lf 9224227824150620029098) (lf 837753101628162072) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 8120901657) (lf 954868680561950784) (lf 8120901657) (lf 8120901657)) (node (lf 13872496543863466164312) (lf 1062977062656868364) (lf 13872496543863466164312) (lf 13872496543863466164312)))) (node (node (node (lf 13221798021) (lf 3195173) (lf 846770199440212004) (lf 13221798021)) (node (lf 129205167038635) (lf 112163273048140) (lf 129205167038635) (lf 129205167038635)) (node (lf 125907840344261) (lf 9371846796239801221150) (lf 125907840344261) (lf 125907840344261)) (node (lf 15638241477) (lf 950367284923760682) (lf 15638241477) (lf 15638241477))) (node (node (lf 927828394254614662) (lf 3359063) (lf 7674701309857208188966) (lf 927828394254614662)) (node (lf 11215908654132681343016) (lf 819749699845537836) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 130305886871749) (lf 7379562415175108132908) (lf 130305886871749) (lf 130305886871749)) (node (lf 62129722466349) (lf 846767998537875464) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 3959676955) (lf 13087408174) (lf 846777896961245234) (lf 3959676955)) (node (lf 135802505322663) (lf 116557897203796) (lf 135802505322663) (lf 135802505322663)) (node (lf 1728659) (lf 7600923349557583544374) (lf 1728659) (lf 1728659)) (node (lf 132507057856721) (lf 103365233393676) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 127005875314855) (lf 864785690750451747) (lf 127005875314855) (lf 127005875314855)) (node (lf 35738356211743) (lf 927825092565123096) (lf 35738356211743) (lf 35738356211743)) (node (lf 1810587) (lf 1144024264971583560) (lf 1810587) (lf 1810587)) (node (lf 1144052310303654074) (lf 936852086116188174) (lf 1144052310303654074) (lf 1144052310303654074)))) (node (node (node (lf 40134926082057) (lf 3178801) (lf 9002812838871671652388) (lf 40134926082057)) (node (lf 59926672416805) (lf 8053850179) (lf 59926672416805) (lf 59926672416805)) (node (lf 13490512007) (lf 7084324435803647606824) (lf 13490512007) (lf 13490512007)) (node (lf 15638257831) (lf 1098994319501459506) (lf 15638257831) (lf 15638257831))) (node (node (lf 1220629) (lf 3260771) (lf 846777896424374314) (lf 1220629)) (node (lf 1466419) (lf 9664462894) (lf 1466419) (lf 1466419)) (node (lf 100949364644899552838074382) (lf 864791188308672558) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 1080994217999302828) (lf 7674647250169005228040) (lf 1080994217999302828) (lf 1080994217999302828))) (node (node (lf 14832607381) (lf 9664659523) (lf 882808893406216248) (lf 14832607381)) (node (lf 4362543145) (lf 7822131139562495524888) (lf 4362543145) (lf 4362543145)) (node (lf 974937) (lf 7379562422871689527354) (lf 974937) (lf 974937)) (node (lf 16846315699) (lf 828759092217905164) (lf 16846315699) (lf 16846315699))) (node (node (lf 57728185999399) (lf 112163272884270) (lf 57728185999399) (lf 57728185999399)) (node (lf 106115691405495) (lf 756691606870229022) (lf 106115691405495) (lf 106115691405495)) (node (lf 761941) (lf 116009886015530) (lf 761941) (lf 761941)) (node (lf 17114783935) (lf 8707601874500905631764) (lf 17114783935) (lf 17114783935))))) (node (node (node (node (lf 1335429) (lf 3178761) (lf 8707664924895688933396) (lf 1335429)) (node (lf 128105521160359) (lf 918841538850160698) (lf 128105521160359) (lf 128105521160359)) (node (lf 12953575613) (lf 7084369466302363254814) (lf 12953575613) (lf 12953575613)) (node (lf 106994141370981130044981282) (lf 950352989393338382) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 7379454317793767399556) (lf 3244351) (lf 9003074047650059616292) (lf 7379454317793767399556)) (node (lf 34637904994347) (lf 1143997877900525592) (lf 34637904994347) (lf 34637904994347)) (node (lf 128107132035269) (lf 7527136365566029725736) (lf 128107132035269) (lf 128107132035269)) (node (lf 132506789404841) (lf 792708304429219848) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 12282159251) (lf 3408249) (lf 7231925414389403238448) (lf 12282159251)) (node (lf 7852154917) (lf 102264246042682) (lf 7852154917) (lf 7852154917)) (node (lf 62127843418185) (lf 105561169854510) (lf 62127843418185) (lf 62127843418185)) (node (lf 1144046262788374734) (lf 8707800026287440527368) (lf 1144046262788374734) (lf 1144046262788374734))) (node (node (lf 105563720712336) (lf 819744752982736926) (lf 9003056044246666379320) (lf 105563720712336)) (node (lf 11585104751532957843482) (lf 927825091356901400) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 1630359) (lf 8855337980866691924032) (lf 1630359) (lf 1630359)) (node (lf 8523817079) (lf 1098979471933243404) (lf 8523817079) (lf 8523817079)))) (node (node (node (lf 4630585349) (lf 3408153) (lf 8560226080294565445652) (lf 4630585349)) (node (lf 8560118009301034123400) (lf 954870336271843392) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 565315) (lf 7379562407478526738462) (lf 565315) (lf 565315)) (node (lf 7315726437) (lf 1044957720103157796) (lf 7315726437) (lf 7315726437))) (node (node (lf 1207006484530044932) (lf 3391821) (lf 7010591501604692099110) (lf 1207006484530044932)) (node (lf 61027123585063) (lf 92368640786472) (lf 61027123585063) (lf 61027123585063)) (node (lf 13758980235) (lf 918828887084220460) (lf 13758980235) (lf 13758980235)) (node (lf 15906726091) (lf 6125057697579801018376) (lf 15906726091) (lf 15906726091))) (node (node (lf 14563877013) (lf 3408255) (lf 1071960077219250224) (lf 14563877013)) (node (lf 93696104730989123407855654) (lf 1144024266179592264) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1080978823360118984) (lf 1080980466318344238) (lf 1080978823360118984) (lf 1080978823360118984)) (node (lf 13577312605488242360368) (lf 765702099425329164) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 1026915284316102818) (lf 107212987891742) (lf 1062977068025610344) (lf 1026915284316102818)) (node (lf 9224227823600260169882) (lf 7600923333064909127704) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 119311240331416) (lf 1144019866924875840) (lf 119311240331416) (lf 119311240331416)) (node (lf 13872496542763149099064) (lf 6789149494732342476814) (lf 13872496542763149099064) (lf 13872496542763149099064)))) (node (node (node (lf 4764803079) (lf 3162407) (lf 6567833613938326896676) (lf 4764803079)) (node (lf 1053944578930204834) (lf 113262784675918) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 117111747289221) (lf 9371864810638310735902) (lf 117111747289221) (lf 117111747289221)) (node (lf 15906676901) (lf 1071972721200316458) (lf 15906676901) (lf 15906676901))) (node (node (lf 14026940559) (lf 3391835) (lf 6789194546121779052586) (lf 14026940559)) (node (lf 11216124835161333661736) (lf 927836090902626348) (lf 11216124835161333661736) (lf 11216124835161333661736)) (node (lf 130306960629957) (lf 864785692898099244) (lf 130306960629957) (lf 130306960629957)) (node (lf 132507057873101) (lf 6494019600652427411464) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 1532059) (lf 105562780491840) (lf 8707691962986127622194) (lf 1532059)) (node (lf 9076626847213796245654) (lf 139647641436256) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 102762089264516544363790356) (lf 9371810780636921724982) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 132507057660081) (lf 1044926379994693644) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 1035920284480454790) (lf 1144008871808172067) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 69823350956063) (lf 83570937561112) (lf 69823350956063) (lf 69823350956063)) (node (lf 1728715) (lf 1080976068271931468) (lf 1728715) (lf 1728715)) (node (lf 208915397443676) (lf 1098981672701820942) (lf 208915397443676) (lf 208915397443676)))) (node (node (node (lf 9740205152083657170950) (lf 3326257) (lf 8560118002699601379364) (lf 9740205152083657170950)) (node (lf 97318390292645) (lf 139648916504696) (lf 97318390292645) (lf 97318390292645)) (node (lf 1646665) (lf 774711502937882664) (lf 1646665) (lf 1646665)) (node (lf 16577781927) (lf 1098979471933464632) (lf 16577781927) (lf 16577781927))) (node (node (lf 5704425477) (lf 3211625) (lf 9002839863767970807850) (lf 5704425477)) (node (lf 3959840787) (lf 837769595913191478) (lf 3959840787) (lf 3959840787)) (node (lf 113813078204559) (lf 100063611633710) (lf 113813078204559) (lf 113813078204559)) (node (lf 69826572574767) (lf 7231952413996934955016) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 10551960982613777399830) (lf 107212584632344) (lf 1071960077756121144) (lf 10551960982613777399830)) (node (lf 8120639529) (lf 6346436649659320827928) (lf 8120639529) (lf 8120639529)) (node (lf 974919) (lf 864793389479493690) (lf 974919) (lf 974919)) (node (lf 8121131123) (lf 936845484885409804) (lf 8121131123) (lf 8121131123))) (node (node (lf 57727649128485) (lf 10939727918) (lf 57727649128485) (lf 57727649128485)) (node (lf 140200551866551) (lf 7084324430306089467934) (lf 140200551866551) (lf 140200551866551)) (node (lf 1810637) (lf 1004403881100640264) (lf 1810637) (lf 1810637)) (node (lf 2081008) (lf 6494019607249497178132) (lf 2081008) (lf 2081008))))) (node (node (node (node (lf 1335431) (lf 3326217) (lf 7231952420594004721684) (lf 1335431)) (node (lf 128104984289445) (lf 102265520914490) (lf 128104984289445) (lf 128104984289445)) (node (lf 12953575601) (lf 8855256897381701435422) (lf 12953575601) (lf 12953575601)) (node (lf 1876163) (lf 950367283447365652) (lf 1876163) (lf 1876163))) (node (node (lf 2885804043) (lf 3440961) (lf 846770199574429734) (lf 2885804043)) (node (lf 26941189316623) (lf 819742003264143390) (lf 26941189316623) (lf 26941189316623)) (node (lf 128106595131529) (lf 864783495485456424) (lf 128106595131529) (lf 128106595131529)) (node (lf 1080992019110461640) (lf 936823494652559368) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 1253401) (lf 3506553) (lf 7010591507102250238000) (lf 1253401)) (node (lf 7852204053) (lf 927847086018904128) (lf 7852204053) (lf 7852204053)) (node (lf 12396716473473078771784) (lf 109957605818414) (lf 12396716473473078771784) (lf 12396716473473078771784)) (node (lf 62129856946281) (lf 103363622584332) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 417827) (lf 864780749256523806) (lf 1044939579771912254) (lf 417827)) (node (lf 103916399583387) (lf 1143997876691910680) (lf 103916399583387) (lf 103916399583387)) (node (lf 6510288981) (lf 7822338327135587500096) (lf 6510288981) (lf 6510288981)) (node (lf 8523800631) (lf 127555966140428) (lf 8523800631) (lf 8523800631)))) (node (node (node (lf 2483200005) (lf 3522841) (lf 6494001601647080685604) (lf 2483200005)) (node (lf 25841543503883) (lf 105564055994432) (lf 25841543503883) (lf 25841543503883)) (node (lf 1630403) (lf 864777996316704798) (lf 1630403) (lf 1630403)) (node (lf 7852630117) (lf 950352991003951142) (lf 7852630117) (lf 7852630117))) (node (node (lf 9961593105863866925062) (lf 3457359) (lf 8707691956389057855526) (lf 9961593105863866925062)) (node (lf 35737416622125) (lf 918826692624613416) (lf 35737416622125) (lf 35737416622125)) (node (lf 1679437) (lf 94566053429292) (lf 1679437) (lf 1679437)) (node (lf 16040943787) (lf 846766899026231304) (lf 16040943787) (lf 16040943787))) (node (node (lf 12416393353) (lf 83572547936280) (lf 8707718983484380266544) (lf 12416393353)) (node (lf 101717107957927) (lf 112159850692684) (lf 101717107957927) (lf 101717107957927)) (node (lf 1080978823360086160) (lf 139646433230894) (lf 1080978823360086160) (lf 1080978823360086160)) (node (lf 132507192107185) (lf 103365099159564) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 1368103) (lf 107213658374184) (lf 8707746012778725933118) (lf 1368103)) (node (lf 12953559213) (lf 864774699392434200) (lf 12953559213) (lf 12953559213)) (node (lf 1007691) (lf 918844281589432392) (lf 1007691) (lf 1007691)) (node (lf 1007723) (lf 8707628892800135020558) (lf 1007723) (lf 1007723)))) (node (node (node (lf 11208302727) (lf 3309863) (lf 8560081973902582349860) (lf 11208302727)) (node (lf 1417261) (lf 116554675683395) (lf 1417261) (lf 1417261)) (node (lf 8412634141899923931268) (lf 954849990474891294) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1892455) (lf 116011094638640) (lf 1892455) (lf 1892455))) (node (node (lf 114910844559497) (lf 3440993) (lf 8560081977201117233194) (lf 114910844559497)) (node (lf 132504104607917) (lf 1144008873016803372) (lf 132504104607917) (lf 132504104607917)) (node (lf 1062970472298815690) (lf 7527172396562072010796) (lf 1062970472298815690) (lf 1062970472298815690)) (node (lf 132507057823917) (lf 7674611221371986198536) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 12550627475) (lf 112159850332227) (lf 1062952878098710578) (lf 12550627475)) (node (lf 4362543159) (lf 6198817661073102192664) (lf 4362543159) (lf 4362543159)) (node (lf 134704738771093) (lf 8855355989767643299894) (lf 134704738771093) (lf 134704738771093)) (node (lf 16174948529) (lf 828755793682972684) (lf 16174948529) (lf 16174948529))) (node (node (lf 26940786663461) (lf 102258474074147) (lf 26940786663461) (lf 26940786663461)) (node (lf 34638576082975) (lf 6346436652957855711262) (lf 34638576082975) (lf 34638576082975)) (node (lf 1663131) (lf 1144026463994839116) (lf 1663131) (lf 1663131)) (node (lf 14093884496544902529118) (lf 6272631656766815633428) (lf 14093884496544902529118) (lf 14093884496544902529118)))) (node (node (node (lf 110511187370119) (lf 3326259) (lf 855787294299766820) (lf 110511187370119)) (node (lf 130304812884139) (lf 774702708455473176) (lf 130304812884139) (lf 130304812884139)) (node (lf 44535120437257) (lf 864783491727212584) (lf 44535120437257) (lf 44535120437257)) (node (lf 66528037642343) (lf 122608701374532) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 14295408773) (lf 3178861) (lf 1044938479052324906) (lf 14295408773)) (node (lf 133603213631667) (lf 954863186225037366) (lf 133603213631667) (lf 133603213631667)) (node (lf 8191291231262545068174) (lf 918836583665713198) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 110620845065368920025317422) (lf 9002839845076273135624) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 12819095695) (lf 878307490654584856) (lf 8560145035292481929272) (lf 12819095695)) (node (lf 66524279021593) (lf 7822176175558769311768) (lf 66524279021593) (lf 66524279021593)) (node (lf 1777875) (lf 900822188109135930) (lf 1777875) (lf 1777875)) (node (lf 66528306045013) (lf 1098975073886666764) (lf 66528306045013) (lf 66528306045013))) (node (node (lf 31339370061833) (lf 837769597188259894) (lf 31339370061833) (lf 31339370061833)) (node (lf 1144019871287689374) (lf 774706005379743774) (lf 1144019871287689374) (lf 1144019871287689374)) (node (lf 778271) (lf 1004417075240370184) (lf 778271) (lf 778271)) (node (lf 1966272) (lf 8707628896098669903892) (lf 1966272) (lf 1966272)))))) (node (node (node (node (node (lf 90119) (lf 3227907) (lf 7674638249566820237332) (lf 90119)) (node (lf 101716168335525) (lf 954870335600754742) (lf 101716168335525) (lf 101716168335525)) (node (lf 1441187619047669808) (lf 900806791724908574) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 12986944728738600517712) (lf 116010825220108) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 110512261177481) (lf 3359031) (lf 1071960076413943844) (lf 110512261177481)) (node (lf 846773498580123812) (lf 900803498022076440) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 99135164195684672269221896) (lf 1144006672784932904) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 108807751488355205487820872) (lf 950373883738456132) (lf 108807751488355205487820872) (lf 108807751488355205487820872))) (node (node (lf 3691192343) (lf 3162479) (lf 8560145027595900534826) (lf 3691192343)) (node (lf 1089971177395601554) (lf 864793392700719162) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 44535523156041) (lf 1144016568389681198) (lf 44535523156041) (lf 44535523156041)) (node (lf 140203907735783) (lf 1062952875280138248) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 1581215) (lf 954870333587488792) (lf 8781532985775163473976) (lf 1581215)) (node (lf 105565532897448) (lf 774702705234247704) (lf 105565532897448) (lf 105565532897448)) (node (lf 1728711) (lf 102262635233338) (lf 1728711) (lf 1728711)) (node (lf 16443654372) (lf 1098976173398310924) (lf 16443654372) (lf 16443654372)))) (node (node (node (lf 1335443) (lf 3326221) (lf 9002839851673342902292) (lf 1335443)) (node (lf 128105521225897) (lf 107214866939962) (lf 128105521225897) (lf 128105521225897)) (node (lf 12953559217) (lf 7527109338470707314718) (lf 12953559217) (lf 12953559217)) (node (lf 1990891) (lf 1004399484933111844) (lf 1990891) (lf 1990891))) (node (node (lf 13624500363) (lf 3178821) (lf 846773498109362214) (lf 13624500363)) (node (lf 34637770743847) (lf 927828394321231902) (lf 34637770743847) (lf 34637770743847)) (node (lf 8560262138234951729288) (lf 918826689403387944) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 1080992018976014504) (lf 9002650693891923230728) (lf 1080992018976014504) (lf 1080992018976014504))) (node (node (lf 10330573028832560988168) (lf 3391869) (lf 8781478938181588418608) (lf 10330573028832560988168)) (node (lf 1387172460662915092) (lf 1144019868133081152) (lf 1387172460662915092) (lf 1387172460662915092)) (node (lf 132505178595529) (lf 112156629106734) (lf 132505178595529) (lf 132505178595529)) (node (lf 62129856716849) (lf 801722100888010764) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 1351717) (lf 918841536971112478) (lf 1044942878306795588) (lf 1351717)) (node (lf 102816351084699) (lf 819738703118647320) (lf 102816351084699) (lf 102816351084699)) (node (lf 6510288921) (lf 7822347334334842257472) (lf 6510288921) (lf 6510288921)) (node (lf 16577781943) (lf 1062953972912341004) (lf 16577781943) (lf 16577781943)))) (node (node (node (lf 13221568645) (lf 3490079) (lf 6494019616045590200356) (lf 13221568645)) (node (lf 90068884532266470469812234) (lf 109964249989192) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 97926681115941660810297348) (lf 900806793335734302) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 6778560549) (lf 950360687853895722) (lf 6778560549) (lf 6778560549))) (node (node (lf 927820697673220230) (lf 3424597) (lf 1044938478783889446) (lf 927820697673220230)) (node (lf 35737416605737) (lf 92368641392680) (lf 35737416605737) (lf 35737416605737)) (node (lf 59928551661581) (lf 7084387488397454164012) (lf 59928551661581) (lf 59928551661581)) (node (lf 62129722712141) (lf 6272640657369000624136) (lf 62129722712141) (lf 62129722712141))) (node (node (lf 1269787) (lf 107213927612460) (lf 9002947953457562779696) (lf 1269787)) (node (lf 105015642841239) (lf 113259362320462) (lf 105015642841239) (lf 105015642841239)) (node (lf 1745107) (lf 837769594302578742) (lf 1745107) (lf 1745107)) (node (lf 16175194289) (lf 765703198936973324) (lf 16175194289) (lf 16175194289))) (node (node (lf 88859811120682653817520134) (lf 94561087356963) (lf 9002947964452679057476) (lf 88859811120682653817520134)) (node (lf 35738356244511) (lf 918817893310365720) (lf 35738356244511) (lf 35738356244511)) (node (lf 1810643) (lf 109959216627784) (lf 1810643) (lf 1810643)) (node (lf 17114816699) (lf 7674674275065304383502) (lf 17114816699) (lf 17114816699)))) (node (node (node (lf 11208417415) (lf 3309867) (lf 7010564478907416199204) (lf 11208417415)) (node (lf 59926403964965) (lf 131954482479200) (lf 59926403964965) (lf 59926403964965)) (node (lf 6912860231) (lf 774711497971826728) (lf 6912860231) (lf 6912860231)) (node (lf 7449927719) (lf 1004403883919212594) (lf 7449927719) (lf 7449927719))) (node (node (lf 12013707411) (lf 3162467) (lf 7231925411090868355114) (lf 12013707411)) (node (lf 1080969475564863656) (lf 112159850332206) (lf 1080969475564863656) (lf 1080969475564863656)) (node (lf 100949364644900102929465414) (lf 954857687056285740) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 8855504637150434525356) (lf 7674638242969750470664) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 1548437) (lf 9664462915) (lf 9003056040948131495986) (lf 1548437)) (node (lf 66524816023607) (lf 7084261376612771282968) (lf 66524816023607) (lf 66524816023607)) (node (lf 9003002018649834406036) (lf 100063611977782) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 16846332147) (lf 1062942977795899404) (lf 16846332147) (lf 16846332147))) (node (node (lf 26940786663433) (lf 109964249595950) (lf 26940786663433) (lf 26940786663433)) (node (lf 69823216672799) (lf 7527028273677414498334) (lf 69823216672799) (lf 69823216672799)) (node (lf 6510321741) (lf 1144030862041153620) (lf 6510321741) (lf 6510321741)) (node (lf 17114816751) (lf 7010501419716539875348) (lf 17114816751) (lf 17114816751))))) (node (node (node (node (lf 1106053) (lf 3318163) (lf 846774596413046804) (lf 1106053)) (node (lf 97318121824393) (lf 1144014371850010678) (lf 97318121824393) (lf 97318121824393)) (node (lf 175926222979120) (lf 86869472034846) (lf 175926222979120) (lf 175926222979120)) (node (lf 843877) (lf 116012436029452) (lf 843877) (lf 843877))) (node (node (lf 7379454313395251101828) (lf 3391803) (lf 8560226089090658467876) (lf 7379454313395251101828)) (node (lf 1062952877763674276) (lf 83572548173848) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 128106595147973) (lf 9371765736944066543656) (lf 128106595147973) (lf 128106595147973)) (node (lf 108807751488355205487591464) (lf 1099008065611399276) (lf 108807751488355205487591464) (lf 108807751488355205487591464))) (node (node (lf 10268893319) (lf 3482023) (lf 9003074050948594499626) (lf 10268893319)) (node (lf 3825623061) (lf 954865385248292922) (lf 3825623061) (lf 3825623061)) (node (lf 62127843434569) (lf 954868679756480558) (lf 62127843434569) (lf 62127843434569)) (node (lf 9372026984762366017742) (lf 8707718961494147710984) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 1253521) (lf 1144003925751349272) (lf 9002947957855609290808) (lf 1253521)) (node (lf 1531963) (lf 837753097467314200) (lf 1531963) (lf 1531963)) (node (lf 2023647) (lf 7600959383852160712768) (lf 2023647) (lf 2023647)) (node (lf 16443539668) (lf 936849882931986444) (lf 16443539668) (lf 16443539668)))) (node (node (node (lf 872488965) (lf 3293455) (lf 9002866873271107174420) (lf 872488965)) (node (lf 8560118009301034123428) (lf 918841539252813888) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 12953526449) (lf 8855274911780210950174) (lf 12953526449) (lf 12953526449)) (node (lf 1990819) (lf 1004403882979688484) (lf 1990819) (lf 1990819))) (node (node (lf 9887797121270128132100) (lf 3342661) (lf 6789203551122010554406) (lf 9887797121270128132100)) (node (lf 61027123585067) (lf 86871083253790) (lf 61027123585067) (lf 61027123585067)) (node (lf 5302231115) (lf 92367030583336) (lf 5302231115) (lf 5302231115)) (node (lf 7449960491) (lf 846758102933078024) (lf 7449960491) (lf 7449960491))) (node (node (lf 101715094462601) (lf 3539325) (lf 936852088397889584) (lf 101715094462601)) (node (lf 34638441930791) (lf 109960827240520) (lf 34638441930791) (lf 34638441930791)) (node (lf 114912724066449) (lf 954876376337989678) (lf 114912724066449) (lf 114912724066449)) (node (lf 62129454063665) (lf 1062930883167813644) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 125905692598437) (lf 107212987695134) (lf 1062963873886077008) (lf 125905692598437)) (node (lf 9224227824150620029082) (lf 9371783742546483036184) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 14564368585) (lf 954868682172563520) (lf 14564368585) (lf 14564368585)) (node (lf 13872496543863466164280) (lf 1099008059235991564) (lf 13872496543863466164280) (lf 13872496543863466164280)))) (node (node (node (lf 1105927) (lf 3227941) (lf 7674611236765148987428) (lf 1105927)) (node (lf 129204227498123) (lf 112163273244748) (lf 129204227498123) (lf 129204227498123)) (node (lf 125908377215173) (lf 7822338308443889827870) (lf 125908377215173) (lf 125908377215173)) (node (lf 15638241445) (lf 950373881993625642) (lf 15638241445) (lf 15638241445))) (node (node (lf 9731956873) (lf 3424599) (lf 8560145025396877279270) (lf 9731956873)) (node (lf 91882494649641645491191848) (lf 837764098355052588) (lf 91882494649641645491191848) (lf 91882494649641645491191848)) (node (lf 121510062301381) (lf 7527136367765052981292) (lf 121510062301381) (lf 121510062301381)) (node (lf 7315693645) (lf 7010510420318724866056) (lf 7315693645) (lf 7315693645))) (node (node (lf 1302683) (lf 100065222352950) (lf 7010591508201761865778) (lf 1302683)) (node (lf 7010591510958326464662) (lf 1144030863249358932) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1744981) (lf 7822284278442500816950) (lf 1744981) (lf 1744981)) (node (lf 132507057856689) (lf 855775192826560524) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 127005875298439) (lf 864785690951942188) (lf 127005875298439) (lf 127005875298439)) (node (lf 69823350956087) (lf 927825094175735832) (lf 69823350956087) (lf 69823350956087)) (node (lf 1827019) (lf 927853681478058060) (lf 1827019) (lf 1827019)) (node (lf 1711434936395595868) (lf 1044938477173276686) (lf 1711434936395595868) (lf 1711434936395595868)))) (node (node (node (lf 9740061028098481635332) (lf 3211569) (lf 846777896021721124) (lf 9740061028098481635332)) (node (lf 59926672416781) (lf 13087211616) (lf 59926672416781) (lf 59926672416781)) (node (lf 15503843527) (lf 7600833269868454576168) (lf 15503843527) (lf 15503843527)) (node (lf 16577847527) (lf 1099000916571226162) (lf 16577847527) (lf 16577847527))) (node (node (lf 1677893651) (lf 3309923) (lf 7231952432688632627242) (lf 1677893651)) (node (lf 3959873587) (lf 131951059927086) (lf 3959873587) (lf 3959873587)) (node (lf 131405666967751) (lf 918834384642424878) (lf 131405666967751) (lf 131405666967751)) (node (lf 1957999) (lf 9002812823478508863496) (lf 1957999) (lf 1957999))) (node (node (lf 120958896783508) (lf 13087408248) (lf 936852088934760504) (lf 120958896783508)) (node (lf 4362543129) (lf 711652310450946072) (lf 4362543129) (lf 4362543129)) (node (lf 729111) (lf 7527136375461634375738) (lf 729111) (lf 729111)) (node (lf 9224480056519836713138) (lf 103365904564236) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 57727112241161) (lf 113262784528430) (lf 57727112241161) (lf 57727112241161)) (node (lf 140200686117051) (lf 774706000413687838) (lf 140200686117051) (lf 140200686117051)) (node (lf 761933) (lf 1004392885984198664) (lf 761933) (lf 761933)) (node (lf 17114718399) (lf 8781388850795878055956) (lf 17114718399) (lf 17114718399))))) (node (node (node (node (lf 1597573) (lf 3211529) (lf 9002812830075578630164) (lf 1597573)) (node (lf 128104447402121) (lf 927848738104918074) (lf 128104447402121) (lf 128104447402121)) (node (lf 106115691389105) (lf 7379517371482252951582) (lf 106115691389105) (lf 106115691389105)) (node (lf 1892581) (lf 950349691261059092) (lf 1892581) (lf 1892581))) (node (node (lf 1138699) (lf 3350935) (lf 9003083054849314373668) (lf 1138699)) (node (lf 26941189349391) (lf 756691608480841758) (lf 26941189349391) (lf 26941189349391)) (node (lf 114912455598217) (lf 7600923341861002149928) (lf 114912455598217) (lf 114912455598217)) (node (lf 132506789388489) (lf 828737101985054728) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 10671546503) (lf 3424633) (lf 8707664940288851722288) (lf 10671546503)) (node (lf 7852154901) (lf 1144016569598197818) (lf 7852154901) (lf 7852154901)) (node (lf 62128917192781) (lf 1144019866924613678) (lf 62128917192781) (lf 62128917192781)) (node (lf 1144046262788341966) (lf 8781587002582412951560) (lf 1144046262788341966) (lf 1144046262788341966))) (node (node (lf 303139) (lf 878301993499017246) (lf 9003074058645175894072) (lf 303139)) (node (lf 105016045559987) (lf 83569326538776) (lf 105016045559987) (lf 105016045559987)) (node (lf 2023575) (lf 900825486644019264) (lf 2023575) (lf 2023575)) (node (lf 8121147495) (lf 104466221613068) (lf 8121147495) (lf 8121147495)))) (node (node (node (lf 1409392645) (lf 3424537) (lf 9002947938064399990804) (lf 1409392645)) (node (lf 8560118009301034107016) (lf 105564055797824) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 581699) (lf 7527136360068471586846) (lf 581699) (lf 581699)) (node (lf 7852597349) (lf 1062965521542905892) (lf 7852597349) (lf 7852597349))) (node (node (lf 1171471) (lf 3359055) (lf 7231952430489609371686) (lf 1171471)) (node (lf 61026049777679) (lf 819747500822282280) (lf 61026049777679) (lf 61026049777679)) (node (lf 15772278987) (lf 927836086473179180) (lf 15772278987) (lf 15772278987)) (node (lf 15906726059) (lf 6493992579054663139336) (lf 15906726059) (lf 15906726059))) (node (node (lf 101715094446217) (lf 3441023) (lf 1098981674983522352) (lf 101715094446217)) (node (lf 93696104730989123407855638) (lf 927853683088670796) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 941365585509941392) (lf 116556286296110) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 132507192107241) (lf 792723697592205324) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 8412490009117514285188) (lf 1144003926154002462) (lf 1071984267280367720) (lf 8412490009117514285188)) (node (lf 106115557187757) (lf 7822284261949826400280) (lf 106115557187757) (lf 106115557187757)) (node (lf 761931) (lf 1080969471739166784) (lf 761931) (lf 761931)) (node (lf 2056315) (lf 846767998940528654) (lf 2056315) (lf 2056315)))) (node (node (node (lf 2617368583) (lf 3211559) (lf 6789194542823244169252) (lf 2617368583)) (node (lf 1053936882281627786) (lf 113262784872526) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 125907840311429) (lf 927828391100006430) (lf 125907840311429) (lf 125907840311429)) (node (lf 16443547845) (lf 1098994318964588586) (lf 16443547845) (lf 16443547845))) (node (node (lf 114910844559503) (lf 3318163) (lf 846773498377797674) (lf 114910844559503)) (node (lf 106114751766697) (lf 94567664451628) (lf 106114751766697) (lf 106114751766697)) (node (lf 8707854109071898132676) (lf 8855301941074556616748) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 132507057873069) (lf 6789167505832317108232) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 10671579283) (lf 107215269789760) (lf 8781478939281100046386) (lf 10671579283)) (node (lf 9076653869361651826838) (lf 131951059992688) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 102762974726248130400632852) (lf 900819987475267638) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 16175145169) (lf 1062940778772611084) (lf 16175145169) (lf 16175145169))) (node (node (lf 8486322021408760414342) (lf 1144008871808360492) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 34638576148527) (lf 1143997876692320280) (lf 34638576148527) (lf 34638576148527)) (node (lf 2056403) (lf 112158239883340) (lf 2056403) (lf 2056403)) (node (lf 1711434936395595868) (lf 7674701296663068655630) (lf 1711434936395595868) (lf 1711434936395595868)))) (node (node (node (lf 9740205152083657170948) (lf 3195187) (lf 8707691955289546227748) (lf 9740205152083657170948)) (node (lf 130304007577771) (lf 139651063988344) (lf 130304007577771) (lf 130304007577771)) (node (lf 40136939708425) (lf 9371720700947792756776) (lf 40136939708425) (lf 40136939708425)) (node (lf 15503777959) (lf 1098994319904112696) (lf 15503777959) (lf 15503777959))) (node (node (lf 117108257235091) (lf 3228009) (lf 855787294702420010) (lf 117108257235091)) (node (lf 7718002739) (lf 864791193677463606) (lf 7718002739) (lf 7718002739)) (node (lf 131405532717199) (lf 1144014369366392878) (lf 131405532717199) (lf 131405532717199)) (node (lf 69826438094895) (lf 7674674271766769500168) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 10551960982613777399822) (lf 819744752580083736) (lf 1098981675520393272) (lf 10551960982613777399822)) (node (lf 8120639513) (lf 756688303369289752) (lf 8120639513) (lf 8120639513)) (node (lf 581655) (lf 864793391090106426) (lf 581655) (lf 581655)) (node (lf 958579) (lf 1044931877552914444) (lf 958579) (lf 958579))) (node (node (lf 31338833158153) (lf 8053612590) (lf 31338833158153) (lf 31338833158153)) (node (lf 140200551866527) (lf 7600833264370896437278) (lf 140200551866527) (lf 140200551866527)) (node (lf 794719) (lf 116011094310920) (lf 794719) (lf 794719)) (node (lf 2080960) (lf 6567806583544469602324) (lf 2080960) (lf 2080960))))) (node (node (node (node (lf 1597575) (lf 3178765) (lf 7674674278363839266836) (lf 1597575)) (node (lf 101716168319113) (lf 107214866743354) (lf 101716168319113) (lf 101716168319113)) (node (lf 1581247) (lf 819742001653530654) (lf 1581247) (lf 1581247)) (node (lf 1876131) (lf 1062965520469164052) (lf 1876131) (lf 1876131))) (node (node (lf 10403045515) (lf 3473729) (lf 7674611237864660615206) (lf 10403045515)) (node (lf 61026184060967) (lf 837756401773658142) (lf 61026184060967) (lf 61026184060967)) (node (lf 128107132035209) (lf 7600959370658021179432) (lf 128107132035209) (lf 128107132035209)) (node (lf 1080992019110461608) (lf 1044909887320064008) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 31337759285257) (lf 3539321) (lf 7231952435987167510576) (lf 31337759285257)) (node (lf 7852040213) (lf 954868683783176256) (lf 7852040213) (lf 7852040213)) (node (lf 12396716473473078755400) (lf 1080973869248479278) (lf 12396716473473078755400) (lf 12396716473473078755400)) (node (lf 62129856946257) (lf 855761998686830604) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 1351843) (lf 878307491057238046) (lf 1062953978281427006) (lf 1351843)) (node (lf 138001394393259) (lf 7084369463003828371480) (lf 138001394393259) (lf 138001394393259)) (node (lf 8120901717) (lf 918839883542921280) (lf 8120901717) (lf 8120901717)) (node (lf 17114783987) (lf 129754989428748) (lf 17114783987) (lf 17114783987)))) (node (node (node (lf 4630683653) (lf 3359007) (lf 6789149506826970382372) (lf 4630683653)) (node (lf 58827026571307) (lf 107215269593152) (lf 58827026571307) (lf 58827026571307)) (node (lf 1663171) (lf 864777997927317534) (lf 1663171) (lf 1663171)) (node (lf 7315693637) (lf 1004399485067329574) (lf 7315693637) (lf 7315693637))) (node (node (lf 113809185431691) (lf 3211601) (lf 8781478932684030279718) (lf 113809185431691)) (node (lf 62125695688749) (lf 927833891879370792) (lf 62125695688749) (lf 62125695688749)) (node (lf 59928551710789) (lf 6863008545114027376684) (lf 59928551710789) (lf 59928551710789)) (node (lf 16846250155) (lf 7231862342004387381256) (lf 16846250155) (lf 16846250155))) (node (node (lf 14563877001) (lf 107212585435160) (lf 9002866888664269963312) (lf 14563877001)) (node (lf 105015777091751) (lf 1144026465202847820) (lf 105015777091751) (lf 105015777091751)) (node (lf 1080978823225868432) (lf 131949449314350) (lf 1080978823225868432) (lf 1080978823225868432)) (node (lf 16175194345) (lf 882795691481792524) (lf 16175194345) (lf 16175194345))) (node (node (lf 30239724216359) (lf 819747502097350696) (lf 9002947961154144174142) (lf 30239724216359)) (node (lf 105565801365676) (lf 9371810764144247308312) (lf 105565801365676) (lf 105565801365676)) (node (lf 614427) (lf 8855355999663247949896) (lf 614427) (lf 614427)) (node (lf 1007675) (lf 846773496498749454) (lf 1007675) (lf 1007675)))) (node (node (node (lf 13355786375) (lf 3326247) (lf 8707655926492527198244) (lf 13355786375)) (node (lf 26941055131685) (lf 116561319559252) (lf 26941055131685) (lf 26941055131685)) (node (lf 8412670170696942895236) (lf 9371900839435329765406) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7449944167) (lf 122608164405296) (lf 7449944167) (lf 7449944167))) (node (node (lf 14027202705) (lf 3473761) (lf 8707655929791062081578) (lf 14027202705)) (node (lf 132503030833297) (lf 100065222246446) (lf 132503030833297) (lf 132503030833297)) (node (lf 1062970472097464516) (lf 7822320301741961707564) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 132507057627309) (lf 8707628889501600137224) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 12550627467) (lf 112163273441356) (lf 1098981675117740082) (lf 12550627467)) (node (lf 3825655849) (lf 6346391613663047041048) (lf 3825655849) (lf 3825655849)) (node (lf 134705007206597) (lf 954863183003811894) (lf 134705007206597) (lf 134705007206597)) (node (lf 8892402629997261095088) (lf 103365501861900) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 31338833174565) (lf 102265520603182) (lf 31338833174565) (lf 31338833174565)) (node (lf 69823216705583) (lf 756691601904173086) (lf 69823216705583) (lf 69823216705583)) (node (lf 2056347) (lf 113257751511118) (lf 2056347) (lf 2056347)) (node (lf 14093884496544902398014) (lf 6493992585651732906004) (lf 14093884496544902398014) (lf 14093884496544902398014)))) (node (node (node (lf 110512261111943) (lf 3375413) (lf 882808892064038948) (lf 110512261111943)) (node (lf 103915728511141) (lf 83572547764248) (lf 103915728511141) (lf 103915728511141)) (node (lf 57729259970569) (lf 918826688060964904) (lf 57729259970569) (lf 57729259970569)) (node (lf 66528037642341) (lf 127557510332520) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 954846693886673028) (lf 3195245) (lf 1062952877561839658) (lf 954846693886673028)) (node (lf 133602945163411) (lf 100065222590518) (lf 133602945163411) (lf 133602945163411)) (node (lf 8781650092566125297806) (lf 927843783054671918) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 110621361578709332567638062) (lf 855787292420718600) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 105014032031887) (lf 900827138058944536) (lf 9002866893062316474424) (lf 105014032031887)) (node (lf 106115288719529) (lf 756688306724732952) (lf 106115288719529) (lf 106115288719529)) (node (lf 1827033) (lf 918836585008037946) (lf 1827033) (lf 1827033)) (node (lf 8121131093) (lf 828760191729549324) (lf 8121131093) (lf 8121131093))) (node (node (lf 57728186064937) (lf 900819985864507427) (lf 57728186064937) (lf 57728186064937)) (node (lf 1144019871287656606) (lf 9371720695450234617886) (lf 1144019871287656606) (lf 1144019871287656606)) (node (lf 1827023) (lf 116008409006092) (lf 1827023) (lf 1827023)) (node (lf 3162371) (lf 9002776801278559600660) (lf 3162371) (lf 3162371)))))) (node (node (node (node (node (lf 155655) (lf 3252619) (lf 8707655917696434176020) (lf 155655)) (node (lf 92919941079177) (lf 100066497658934) (lf 92919941079177) (lf 92919941079177)) (node (lf 175926223028280) (lf 918821190502826014) (lf 175926223028280) (lf 175926223028280)) (node (lf 1585320401457348696) (lf 14161510412) (lf 1585320401457348696) (lf 1585320401457348696))) (node (node (lf 110512261243017) (lf 3408183) (lf 1098981674178215972) (lf 110512261243017)) (node (lf 8707709976289488486564) (lf 918817896531591192) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 99135754527523827993837576) (lf 6863008542915004121128) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 108807751488355205487820840) (lf 1062965523690389572) (lf 108807751488355205487820840) (lf 108807751488355205487820840))) (node (node (lf 3691241495) (lf 3211631) (lf 8707718980185845383210) (lf 3691241495)) (node (lf 1089973376418857106) (lf 900822189719748666) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 53331750412365) (lf 900825483422728238) (lf 53331750412365) (lf 53331750412365)) (node (lf 132507192058063) (lf 1071960074534895624) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 10671562897) (lf 107212585041944) (lf 9002893914660080746552) (lf 10671562897)) (node (lf 105565532897432) (lf 774702706844860440) (lf 105565532897432) (lf 105565532897432)) (node (lf 2023635) (lf 1144016568389992506) (lf 2023635) (lf 2023635)) (node (lf 16443654356) (lf 103366441500684) (lf 16443654356) (lf 16443654356)))) (node (node (node (lf 1597587) (lf 3162383) (lf 855787293226024980) (lf 1597587)) (node (lf 128104984289417) (lf 1144016570873266234) (lf 128104984289417) (lf 128104984289417)) (node (lf 12953559217) (lf 7600896314765679738910) (lf 12953559217) (lf 12953559217)) (node (lf 1925315) (lf 950357388916310052) (lf 1925315) (lf 1925315))) (node (node (lf 909820593553129611) (lf 3195205) (lf 7674638259462424887334) (lf 909820593553129611)) (node (lf 25841409253391) (lf 954849992085504030) (lf 25841409253391) (lf 25841409253391)) (node (lf 8560262142083443769480) (lf 918826691014000680) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 1925227) (lf 6051198663690790535176) (lf 1925227) (lf 1925227))) (node (node (lf 10330573028832560971784) (lf 3416479) (lf 9002839867066505691184) (lf 10330573028832560971784)) (node (lf 1499191) (lf 918844284810657864) (lf 1499191) (lf 1499191)) (node (lf 114912858284177) (lf 1080976068271767598) (lf 114912858284177) (lf 114912858284177)) (node (lf 62129722695761) (lf 828743699054886924) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 3020234789) (lf 927848736225869854) (lf 1062957276816310340) (lf 3020234789)) (node (lf 138001260109995) (lf 7084387477402337886232) (lf 138001260109995) (lf 138001260109995)) (node (lf 8120901705) (lf 927847082797678656) (lf 8120901705) (lf 8120901705)) (node (lf 66528440393785) (lf 1098982770468175884) (lf 66528440393785) (lf 66528440393785)))) (node (node (node (lf 11074183301) (lf 3522847) (lf 6567806592340562624548) (lf 11074183301)) (node (lf 90068884532267569981440010) (lf 1144024269602144328) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 97926681115943859833552900) (lf 8855337962174994251806) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 15906709733) (lf 116011094589482) (lf 15906709733) (lf 15906709733))) (node (node (lf 927828394321764490) (lf 3473749) (lf 1062952877293404198) (lf 927828394321764490)) (node (lf 62126769446957) (lf 1144006673993547816) (lf 62126769446957) (lf 62126769446957)) (node (lf 100344827939109294114947140) (lf 8855274919476792344620) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 7584194637) (lf 6494001586253917896712) (lf 7584194637) (lf 7584194637))) (node (node (lf 2080595987) (lf 9664053283) (lf 8707908134668730171440) (lf 2080595987)) (node (lf 100617327796375) (lf 116557897007188) (lf 100617327796375) (lf 100617327796375)) (node (lf 1728707) (lf 7379562420672666271798) (lf 1728707) (lf 1728707)) (node (lf 132507191877809) (lf 792724797103849484) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 88859811120685952352403462) (lf 94562496659500) (lf 9003056057440805912656) (lf 88859811120685952352403462)) (node (lf 69823350956091) (lf 8855355973274968883224) (lf 69823350956091) (lf 69823350956091)) (node (lf 1810635) (lf 1144024264971386952) (lf 1810635) (lf 1810635)) (node (lf 16846315707) (lf 855787292823371790) (lf 16846315707) (lf 16846315707)))) (node (node (node (lf 13356032135) (lf 3326251) (lf 7674647265562168016932) (lf 13356032135)) (node (lf 59926403964941) (lf 8053850147) (lf 59926403964941) (lf 59926403964941)) (node (lf 13893181639) (lf 6715389554328785485864) (lf 13893181639) (lf 13893181639)) (node (lf 16040927463) (lf 950367285460631602) (lf 16040927463) (lf 16040927463))) (node (node (lf 12013723795) (lf 3195235) (lf 8707664936990316838954) (lf 12013723795)) (node (lf 1080969475564863632) (lf 113259361976366) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 100948774286038799349235726) (lf 94566053838892) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 1080994218401956012) (lf 8560081958509419560968) (lf 1080994218401956012) (lf 1080994218401956012))) (node (node (lf 1810581) (lf 13087408224) (lf 9003074055346641010738) (lf 1810581)) (node (lf 66524279136297) (lf 7379409281792660979736) (lf 66524279136297) (lf 66524279136297)) (node (lf 9003002017000365523092) (lf 1144014369366736950) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 16443662515) (lf 1098971775351734284) (lf 16443662515) (lf 16443662515))) (node (node (lf 57727649128487) (lf 112155286683683) (lf 57727649128487) (lf 57727649128487)) (node (lf 69823216607263) (lf 7822176178857304195102) (lf 69823216607263) (lf 69823216607263)) (node (lf 794717) (lf 1144030862041350228) (lf 794717) (lf 794717)) (node (lf 17114816703) (lf 7231862348601457147924) (lf 17114816703) (lf 17114816703))))) (node (node (node (node (lf 1138821) (lf 3350935) (lf 7010564470111323176980) (lf 1138821)) (node (lf 128104984289447) (lf 864793393975787578) (lf 128104984289447) (lf 128104984289447)) (node (lf 106115691421881) (lf 1144001175226794014) (lf 106115691421881) (lf 106115691421881)) (node (lf 876645) (lf 129756532932620) (lf 876645) (lf 876645))) (node (node (lf 7379454317793297612932) (lf 3440955) (lf 8781587017975575740452) (lf 7379454317793297612932)) (node (lf 1062952877965025444) (lf 1080947483117223960) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 110514274869385) (lf 7084387486198430908456) (lf 110514274869385) (lf 110514274869385)) (node (lf 108807751488355205353373736) (lf 747672307484426248) (lf 108807751488355205353373736) (lf 108807751488355205353373736))) (node (node (lf 12282175639) (lf 3252619) (lf 6789203556619568693296) (lf 12282175639)) (node (lf 7852204083) (lf 102264245846074) (lf 7852204083) (lf 7852204083)) (node (lf 62128917192783) (lf 105559559241774) (lf 62128917192783) (lf 62128917192783)) (node (lf 1144046262788374758) (lf 7674728314962298044424) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 1581209) (lf 89620801241118) (lf 8707908139066776682552) (lf 1581209)) (node (lf 34638576115755) (lf 864774695634190360) (lf 34638576115755) (lf 34638576115755)) (node (lf 1826967) (lf 7822320312737077985344) (lf 1826967) (lf 1826967)) (node (lf 2023543) (lf 1044936275599491084) (lf 2023543) (lf 2023543)))) (node (node (node (lf 1409359877) (lf 3326223) (lf 8781532965983954173972) (lf 1409359877)) (node (lf 8560081976655523119240) (lf 927848738507571264) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 1581241) (lf 837756400163045406) (lf 1581241) (lf 1581241)) (node (lf 8929278100447367282850) (lf 116011094540324) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 1207006484530044938) (lf 3424585) (lf 846774597621006374) (lf 1207006484530044938)) (node (lf 61026049810447) (lf 1144001176435408926) (lf 61026049810447) (lf 61026049810447)) (node (lf 13893214411) (lf 819749693805674540) (lf 13893214411) (lf 13893214411)) (node (lf 16040960235) (lf 7674512142180183867400) (lf 16040960235) (lf 16040960235))) (node (node (lf 10268876937) (lf 3359103) (lf 1044938479454978096) (lf 10268876937)) (node (lf 34638307680295) (lf 1080973871396290632) (lf 34638307680295) (lf 34638307680295)) (node (lf 132505178579089) (lf 113257751363630) (lf 132505178579089) (lf 132505178579089)) (node (lf 13577312605488510992464) (lf 1098959680723648524) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 125905424130181) (lf 1080971123556745246) (lf 1071971073140834384) (lf 125905424130181)) (node (lf 9224227824150619963546) (lf 7379562404179991855128) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 14564368537) (lf 9371900858127027437632) (lf 14564368537) (lf 14564368537)) (node (lf 13872496543863466033208) (lf 6789068429939049660430) (lf 13872496543863466033208) (lf 13872496543863466033208)))) (node (node (node (lf 1006706695) (lf 3309861) (lf 8707628904894762926116) (lf 1006706695)) (node (lf 129205167022219) (lf 1144026468625399884) (lf 129205167022219) (lf 129205167022219)) (node (lf 117111478853765) (lf 918821191845249054) (lf 117111478853765) (lf 117111478853765)) (node (lf 16443613413) (lf 1044951123436044330) (lf 16443613413) (lf 16443613413))) (node (node (lf 97316511015049) (lf 3490135) (lf 8560226090190170095654) (lf 97316511015049)) (node (lf 11216124826914795126824) (lf 864785696119324716) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 130306155323589) (lf 7600923344060025405484) (lf 130306155323589) (lf 130306155323589)) (node (lf 7315497005) (lf 7674593206973476683784) (lf 7315497005) (lf 7315497005))) (node (node (lf 1269907) (lf 102264245608506) (lf 7231952437086679138354) (lf 1269907)) (node (lf 9076653869361651925158) (lf 131951059927136) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 64327135043605) (lf 864791190456238134) (lf 64327135043605) (lf 64327135043605)) (node (lf 16175177937) (lf 882796790993436684) (lf 16175177937) (lf 16175177937))) (node (node (lf 819747502366670982) (lf 918828892922937388) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 35738356146207) (lf 954846690329395224) (lf 35738356146207) (lf 35738356146207)) (node (lf 2056415) (lf 954875277631717452) (lf 2056415) (lf 2056415)) (node (lf 208915397509228) (lf 1062952875682791438) (lf 208915397509228) (lf 208915397509228)))) (node (node (node (lf 9740205152082650513412) (lf 3244337) (lf 7010591500505180471332) (lf 9740205152082650513412)) (node (lf 59926403915789) (lf 139651063988320) (lf 59926403915789) (lf 59926403915789)) (node (lf 13893165191) (lf 7822194198753371848744) (lf 13893165191) (lf 13893165191)) (node (lf 16040911047) (lf 1044957721445335096) (lf 16040911047) (lf 16040911047))) (node (node (lf 1677893637) (lf 3342691) (lf 8560118005998136262698) (lf 1677893637)) (node (lf 3691405331) (lf 9664659502) (lf 3691405331) (lf 3691405331)) (node (lf 114912858267791) (lf 954863182198259758) (lf 114912858267791) (lf 114912858267791)) (node (lf 62129856929871) (lf 846777894142672904) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 1302559) (lf 139647641436227) (lf 1044938479991849016) (lf 1302559)) (node (lf 8120705081) (lf 8855148807692109463576) (lf 8120705081) (lf 8120705081)) (node (lf 974931) (lf 7600923351756606799930) (lf 974931) (lf 974931)) (node (lf 2007157) (lf 855780690384781324) (lf 2007157) (lf 2007157))) (node (node (lf 31339370061861) (lf 13087014958) (lf 31339370061861) (lf 31339370061861)) (node (lf 140200686117047) (lf 6715389548831227346974) (lf 140200686117047) (lf 140200686117047)) (node (lf 14832804045) (lf 950352988990685192) (lf 14832804045) (lf 14832804045)) (node (lf 9408965512754617893054) (lf 9002749779680795328532) (lf 9408965512754617893054) (lf 9408965512754617893054))))) (node (node (node (node (lf 1138823) (lf 3227913) (lf 846777894947979284) (lf 1138823)) (node (lf 101716705222821) (lf 954865386523361338) (lf 101716705222821) (lf 101716705222821)) (node (lf 12953575609) (lf 7822239229252087496734) (lf 12953575609) (lf 12953575609)) (node (lf 1925349) (lf 950352989795991572) (lf 1925349) (lf 1925349))) (node (node (lf 1006739467) (lf 3375425) (lf 6494019617145101828134) (lf 1006739467)) (node (lf 61026184060971) (lf 774706006990356510) (lf 61026184060971) (lf 61026184060971)) (node (lf 128107668906181) (lf 7822284270745919422504) (lf 128107668906181) (lf 128107668906181)) (node (lf 132506789388457) (lf 103363219914760) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 12282224791) (lf 3449251) (lf 9002812845468741419056) (lf 12282224791)) (node (lf 3825508373) (lf 900825488254632000) (lf 3825508373) (lf 3825508373)) (node (lf 62128917192777) (lf 918844280247222318) (lf 62128917192777) (lf 62128917192777)) (node (lf 1144045712696983758) (lf 9002947931467330224136) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 319523) (lf 837759151492251678) (lf 9003083065844430651448) (lf 319523)) (node (lf 105016045559979) (lf 1080947480969199640) (lf 105016045559979) (lf 105016045559979)) (node (lf 9076798002143725928598) (lf 9371846814931498893376) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 8121147447) (lf 107764756545548) (lf 8121147447) (lf 8121147447)))) (node (node (node (lf 2483134469) (lf 3473689) (lf 9003056024455457079316) (lf 2483134469)) (node (lf 1400875) (lf 107215269396544) (lf 1400875) (lf 1400875)) (node (lf 614467) (lf 7600923336363444011038) (lf 614467) (lf 614467)) (node (lf 7047258181) (lf 1098994318561935396) (lf 7047258181) (lf 7047258181))) (node (node (lf 43433863667727) (lf 3408207) (lf 7674674288259443916838) (lf 43433863667727)) (node (lf 61027123585039) (lf 864783497096069160) (lf 61027123585039) (lf 61027123585039)) (node (lf 13893197963) (lf 954857684640055340) (lf 13893197963) (lf 13893197963)) (node (lf 16846282987) (lf 6567779555349635563528) (lf 16846282987) (lf 16846282987))) (node (node (lf 119307280490633) (lf 3506559) (lf 7674701315354766327856) (lf 119307280490633)) (node (lf 93696104730989123407757334) (lf 112159850496076) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 8855378520966094717072) (lf 1144030862041055278) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 16175194349) (lf 801730896981164044) (lf 16175194349) (lf 16175194349))) (node (node (lf 1026913085091496068) (lf 1144021518340046878) (lf 1071986466303623276) (lf 1026913085091496068)) (node (lf 12953559227) (lf 864774697781821464) (lf 12953559227) (lf 12953559227)) (node (lf 1007709) (lf 1144019866925072448) (lf 1007709) (lf 1007709)) (node (lf 1040507) (lf 6789167509130851991566) (lf 1040507) (lf 1040507)))) (node (node (node (lf 9597689991) (lf 3227943) (lf 846773497975144484) (lf 9597689991)) (node (lf 8633913990596238000266) (lf 1144027568137027662) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 8412670172896167502018) (lf 954849988864278558) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 16443547813) (lf 950360688256548912) (lf 16443547813) (lf 16443547813))) (node (node (lf 11879456905) (lf 3375457) (lf 7231916403891613597738) (lf 11879456905)) (node (lf 97318390276241) (lf 1080958478233501740) (lf 97318390276241) (lf 97318390276241)) (node (lf 990906280989769924) (lf 864785694508711980) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 130307900154029) (lf 846770197561163784) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 10671579275) (lf 109960827043907) (lf 9002839868166017318962) (lf 10671579275)) (node (lf 9076653868811560468630) (lf 1144046256412147824) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 134704738771141) (lf 7600977392753112088630) (lf 134704738771141) (lf 134704738771141)) (node (lf 16175145137) (lf 792726996127137804) (lf 16175145137) (lf 16175145137))) (node (node (lf 1035927981061849222) (lf 100066497314862) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 34638576148511) (lf 1080947481506611224) (lf 34638576148511) (lf 34638576148511)) (node (lf 1728667) (lf 1144026463994642508) (lf 1728667) (lf 1728667)) (node (lf 208914994790492) (lf 8707718964792682594318) (lf 208914994790492) (lf 208914994790492)))) (node (node (node (lf 92918464454791) (lf 3227955) (lf 8781478931584518651940) (lf 92918464454791)) (node (lf 103915460059301) (lf 711652313672171544) (lf 103915460059301) (lf 103915460059301)) (node (lf 57729259986953) (lf 819747494782418984) (lf 57729259986953) (lf 57729259986953)) (node (lf 9076870068535266164902) (lf 1099000916973879352) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 14295408787) (lf 3309929) (lf 882808892466692138) (lf 14295408787)) (node (lf 92487031319406406267060242) (lf 900819990696493110) (lf 92487031319406406267060242) (lf 92487031319406406267060242)) (node (lf 131405532684431) (lf 864793387331960878) (lf 131405532684431) (lf 131405532684431)) (node (lf 110621361578709332567834702) (lf 8560117987306438590472) (lf 110621361578709332567834702) (lf 110621361578709332567834702))) (node (node (lf 10551960982613777367054) (lf 837759151089598488) (lf 7231979461982978293816) (lf 10551960982613777367054)) (node (lf 66524816023593) (lf 7084306412609045069848) (lf 66524816023593) (lf 66524816023593)) (node (lf 974871) (lf 9371810782835944980538) (lf 974871) (lf 974871)) (node (lf 8121131093) (lf 1062946276330831884) (lf 8121131093) (lf 8121131093))) (node (node (lf 57728185999397) (lf 13087211566) (lf 57728185999397) (lf 57728185999397)) (node (lf 140200551833759) (lf 7822194193255813709854) (lf 140200551833759) (lf 140200551833759)) (node (lf 778319) (lf 122608164077576) (lf 778319) (lf 778319)) (node (lf 17047617728) (lf 6789167512429386874900) (lf 17047617728) (lf 17047617728))))) (node (node (node (node (lf 1204363) (lf 3195149) (lf 8560117993903508357140) (lf 1204363)) (node (lf 128105521160357) (lf 102262634922019) (lf 128105521160357) (lf 128105521160357)) (node (lf 106115557171377) (lf 9371765731446508404766) (lf 106115557171377) (lf 106115557171377)) (node (lf 1925351) (lf 1004393987374891044) (lf 1925351) (lf 1925351))) (node (node (lf 11476787339) (lf 3506497) (lf 8560054953404329705510) (lf 11476787339)) (node (lf 34637904994319) (lf 864777999537930270) (lf 34637904994319) (lf 34637904994319)) (node (lf 8560262142083443769540) (lf 7822320299542938452008) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 8855486620552901755048) (lf 1062924286097981448) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 10330428896601853558792) (lf 3187075) (lf 7674674293757002055728) (lf 10330428896601853558792)) (node (lf 1387139474911428628) (lf 105562780729408) (lf 1387139474911428628) (lf 1387139474911428628)) (node (lf 114912858317001) (lf 109959216431150) (lf 114912858317001) (lf 114912858317001)) (node (lf 62129856946225) (lf 738671705165299724) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 1368227) (lf 900827138461597726) (lf 1071961177536184382) (lf 1368227)) (node (lf 105015911276715) (lf 7379517368183718068248) (lf 105015911276715) (lf 105015911276715)) (node (lf 5973385241) (lf 8855355995265201438784) (lf 5973385241) (lf 5973385241)) (node (lf 16577880247) (lf 130854501072908) (lf 16577880247) (lf 16577880247)))) (node (node (node (lf 4630814725) (lf 3408159) (lf 846768000416923684) (lf 4630814725)) (node (lf 90067113590792198824411146) (lf 954873085252239432) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 1613893) (lf 9371810767442782191646) (lf 1613893) (lf 1613893)) (node (lf 7315693605) (lf 1004403883113906214) (lf 7315693605) (lf 7315693605))) (node (node (lf 113809185431687) (lf 3293521) (lf 855787294433984550) (lf 113809185431687)) (node (lf 35737416622121) (lf 954855489643642920) (lf 35737416622121) (lf 35737416622121)) (node (lf 59928820162629) (lf 7084369473998944649260) (lf 59928820162629) (lf 59928820162629)) (node (lf 15772246187) (lf 7674584199774221926408) (lf 15772246187) (lf 15772246187))) (node (node (lf 14564139161) (lf 86871082819614) (lf 8707746005082144538672) (lf 14564139161)) (node (lf 101717107859607) (lf 954876380364570702) (lf 101717107859607) (lf 101717107859607)) (node (lf 1728595) (lf 139646433427502) (lf 1728595) (lf 1728595)) (node (lf 132507192074449) (lf 936838887815544844) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 88858040197222780681601030) (lf 837761900606865448) (lf 8707908142365311565886) (lf 88858040197222780681601030)) (node (lf 1564735) (lf 900803494800850968) (lf 1564735) (lf 1564735)) (node (lf 1007643) (lf 918844283200045128) (lf 1007643) (lf 1007643)) (node (lf 8523833403) (lf 8707655914397899292686) (lf 8523833403) (lf 8523833403)))) (node (node (node (lf 10134610055) (lf 3162411) (lf 9002803831672416895012) (lf 10134610055)) (node (lf 26941055131661) (lf 116561319755860) (lf 26941055131661) (lf 26941055131661)) (node (lf 8412670172895966150788) (lf 1080950779504492574) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 7986815079) (lf 1044957720908464176) (lf 7986815079) (lf 7986815079))) (node (node (lf 936845489248256136) (lf 3490145) (lf 9002803834970951778346) (lf 936845489248256136)) (node (lf 132503030800529) (lf 102264245534766) (lf 132503030800529) (lf 132503030800529)) (node (lf 1062970472298815684) (lf 918828890037256236) (lf 1062970472298815684) (lf 1062970472298815684)) (node (lf 130307497500845) (lf 6789194527430081380360) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 1269909) (lf 113259361976387) (lf 9002866889763781591090) (lf 1269909)) (node (lf 3825655833) (lf 711652307095502872) (lf 3825655833) (lf 3825655833)) (node (lf 134704470204565) (lf 954863184614424630) (lf 134704470204565) (lf 134704470204565)) (node (lf 1990771) (lf 855777391849848844) (lf 1990771) (lf 1990771))) (node (node (lf 22542605918217) (lf 102259078152238) (lf 22542605918217) (lf 22542605918217)) (node (lf 69823216705567) (lf 6862945487022662680606) (lf 69823216705567) (lf 69823216705567)) (node (lf 9224371956932425629850) (lf 1080977168320561230) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 14093884496544365527102) (lf 6567779561946705330196) (lf 14093884496544365527102) (lf 14093884496544365527102)))) (node (node (node (lf 92918464454789) (lf 3391797) (lf 936852087592583204) (lf 92918464454789)) (node (lf 130304007577765) (lf 819738704729260056) (lf 130304007577765) (lf 130304007577765)) (node (lf 57729796874249) (lf 927833887449923624) (lf 57729796874249) (lf 57729796874249)) (node (lf 66528037642313) (lf 127558315638888) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 1237015) (lf 3244397) (lf 1071960076816597034) (lf 1237015)) (node (lf 133603213598867) (lf 1080963975791640630) (lf 133603213598867) (lf 133603213598867)) (node (lf 8781650092566125265038) (lf 954865381221548078) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 110621361578709332299202606) (lf 882808890184990728) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 8191210140077751713934) (lf 918841536568459288) (lf 7674728341350577111096) (lf 8191210140077751713934)) (node (lf 106115288719513) (lf 756688308335345688) (lf 106115288719513) (lf 106115288719513)) (node (lf 1777863) (lf 918836586618650682) (lf 1777863) (lf 1777863)) (node (lf 958565) (lf 103366038798348) (lf 958565) (lf 958565))) (node (node (lf 57727649128457) (lf 900819985864613942) (lf 57727649128457) (lf 57727649128457)) (node (lf 1581121) (lf 819741997224280094) (lf 1581121) (lf 1581121)) (node (lf 2089183) (lf 116009482878988) (lf 2089183) (lf 2089183)) (node (lf 3187075) (lf 6567833605142233874452) (lf 3187075) (lf 3187075)))))))
set_option maxRecDepth 524288 in
private def p34394 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x49742008ef4a5371c6494cc7ed0e1d4a5e37092958d621acc2ef5293a5260ee47805231848e48c477252919db64a447725293a50e3b6c12d84df1d5e03941238ee5033a0c0419392411e020a0c74d8f1301321aac122885f10c21ffc401886b10aa4a3c948c6a505260d0c785528f9dea03940ce83070ed618ac180804703b2091c772928f04120d0c7888f0b0e521004166528f864e37e46fd8ecf037e013402a80291d46028404e928d82d6177a920d2411db54a2e429891f10d507363178029039a18bc01487a5251304641aa44df89be3b6c941928784ee3c02942c01f04920c1a941c19d2506185c30c8f0107320c1c00f8256a50706740dc800f002248f4183862504ad49fe2f8816c89bf091c77284df24eb097c74d44df89be0c9c93a927d1e2e0c6c77a821f1e2208dc12382050d4a3b3c0ec8ee524fe194c78986ab0e52090442f92818ffe21ac167527f8cc606740dc80110056012c1828e9b1e1e189491984bb098a1ba4789527d833a195c3b381b900220c1293ac23703b2091c772825b035a49f477a8205043e3b3c3528f110cc648dc78986ab0c661ca4120885f0ffe23c4343877924e948de1418f0089bf08dc0ec82471dca137c93e92371de949f60d6831b24eb3c5c932c7670f09137e92e8ef506363c0426f8f16a4bb08dc920c1d9048e3b9491bc205043e3b3c3528f110cc6070442a880310c248c674d922b8132097c11f44df83b2091c772819d0cae1d9c0dc8011002a00ac02592471d363c3c1ca809904be3c2c149823f10be21843ff880310d6215426f8ecf040a082477a8f1108020b3491887190e5212ec93244df8382196c33292310c5e3c5426286af1e25091e0ce925d24823bd426f8eaf061a48dc18d92751dd63b6c7808f1703b2080c10d87670332195c7678f110372198c0089247060a3a6c1c68395064e3c2c91581c1048e49ee42a92799242218292fc203033a49dc0da86150c2e497a93bc00d001e074c30f8254a4eb4974922cebf1e1e06740d99245036149ce35a8254848f026412386a70d5a1aac78a8f130e761b8a915c2a524563b6a43cc7510dc520264048878a4e3054c1d6522b85660ac4915526f833a06e2936d261103948860ce9220a4d710e4025865908b549a63f687f8a4cf10e4025865908b949963738f12a4c7067432681b2a4c3247c42f44dfa4ba067402384df1e26194c0dc44df9d3649740ce84df246e3b6a92fc1d3002e095226fc2670d86011c92e92411dea06740dc864d0cb2195c7888f0f1e2e13143d48cdf09b3137c2e384d8a4bb09f4780525b8966136a92cd20702d9495e05892559202494e46a8822a4a316b4927c5f10ac949361229249a492217a925c8211153243c45452498ffe48c2923c767060d490610b819d1d7e3c3c92081b3248b011c7578e9b0056003c219819d0c2e18c432986571e263c5c262854f088e22a4403882104aa3b6c921c09904ce02c2920c217247f06740d84ebf833a012c32c81b491ff23fc426c90f1099273e4e7830d06223bd475f923703663b941028cb2a4771afc0528256a46f48dc757923b1dea085c0d981b10c2e195c0078f1704ae0c54775923d87323c0291dc30d06363c047758f17073248e632b8767060e00440dc5237808e06c40dc82170c32195c77a8f17061e3c04775839901ca0c1a91ac09f139e06e430b8254a467026491887ff10a6217c0e0823f064e0bb41c683011dd548c640e80b0a45f201c474861299673b3c4e782b9196648b6352829b053a48ae7518f152453027c913c6bb04a94896368922390be247c47d5221872a2b461808303002218640dc46eb8572037c56846e78dce185c375521f8332015415381c2819324c441e40c7818e005c064450da43e143428985051685487e2868b2f0a122ca2771c7811695143659a8b390a1a2c9a76cc0510cc6070a766cd9506da2f02762cecd1d8a3b4c14c8ed89d9b3b8c76682931d8d3b8e15282911dc548760a8921b814a177a90cc0a10bbd485e04f86b504b1485648a8917113547f648688b08d4b3b3c77282911db51a8e35286150d453b0e3ad82e89d83079c0ed8ec09d4f3a9c75883111d853a9e18a83131d4d125e2fe91fc891b125c2468596a4271aec388521183460e7c183862504a5483e35e8254a41b4834396872b231d48368908727224512a63e487c70c5d128e254857f0945482e21c855f0caa117a35cc19d0cb206e235bc6b90d6e177a904c5b10285481e0a781510051481646c868f924e230a346c68f0c1a1a32901c92711b148062ff85970fc6177a2b8c5770ae21f728ffc5fd08ce12bc28f84faa3fb119c27f51fb895e13528fcc7c50ed60c1a8fbcec71dbe07ac77347158d760962389c7150c3e1c4a8fac12523e720f44988830a3e31f7442288e1126d22f6128825502a61af435f85de87370e6c05182568757229c49088bc87530eac2ee83a8a3df003c12a51ed8cba1ab437d51eb822205540bf51e98c921a6a8f3c36f080d47961ad83c123c70bb419a51e18866145c28a8442a3bf16ac1b487aea3bb0f2c8ea51db8e421c748d951d98bea166c2f18606a3af475c1b6835f1aa1475e5dd835b174947560838172a3a73c54789871f1dc947462d28602a39f18a430b91cd808e06e28e5c0e506093af60ca81a89d333af401b80311d313af679e802d1d79) (ReplayFast.packedGroup 6 0x96c0038f17246e0022003c1b9033a06c40db80471d5e3a6c01580110696096c4068f0f10b2001c1c68247062a3bac780830104ee0a0c9488edb1e2606bc04c84c52492090a0d8ce9b0696096c0dc865303623b6c1238ee50c9a3c447898729035e18c44068f0f0072026426292570da10d2e92281b990b2001c1c6819d069606e477a929d1dd60bd478b831b10050bd60ce923883730d2c42c8007071a067417a8657037200449238eeb1e020df476d838f1e16103c1de437d833a2164003838d0cae06e400892471dd6011c7578e9b0096003c1238ee504ae1ad4789826d11dd0bd678b82f51dd60df478042f5843e3c4431a82051d9e198c1a581d910b2001c123819d05ea0bb418a8eaf008e06e432986591e263c3c21986eb1db61a9435581c10c26215449088e68dd7473c0238859000e0e340ce825725461baa1bec34b10b2001c1c6837d0ffd200e757804701ca06e430c830686fb0d2c42c8007071a0df41de47ff833a2b421a5c1d910b2001c1c682471dca067412d92871db60d2c77588031dea081410f8ecf0d4a3c443318f0105063a6c78980990d5618cc394887704860c9c42f83030ffe1d9c4788f170ef21a1a401c803246e3c4a430c0e5248d200e1ac834b1dd64a1c76d825b10b2001c1c68247033a1aac7808e9b013223a478b831b1d5e039418092910486217c43087ff100621ac42a928e91d30d2c77581ad24c90d2e9438edb04b6216400382ed1e020a0c74d8f1301321aac43b8ef5061e3c5c1868eaf10b2096c943800705da3b6c7808e9b01320a0c78986ab071e3c2c0d581ad048e3b940ce8df91bf64a8447482091e2218cc39486d111f61ffc42f8243052a0a5c7518f1500c219c40eb834906964a4c3c648e99db61aac0ec8ecf0d4a090c42f88610ffe200c47d88550f0a070431086250c1a1994368929b1e2921de76d81d9048e081410f8ecf0d4a3c4433181c124f6090a407c80f120521d648f885290b3066476d928703363bac0cc92831db506c694381b0800f091c772819d000e216412d922d03652166003819d10b2194c91b81b290b3001c4068f0f033a3c4c0d781b1250e3b6c42c81b700563a6c04c84c52499216600380091e2e06c49438edb035e3c4c31d880d1e1e091c772864d1e221ca474d8099098a4894122480d833a012c32c81b6900f18ec2198039098a1e0422341b180123c5c78982471dca067475f81b303623c3c30a800d008e3a6c26c8eaf098a0c5418d8cb31dd63bd419d81d6835f3c4c0ce86a70d563b6c94391ef036100267898247033a195c0d981b70056012c74d8f0f100e06bc3558008900f3c4c77287190e52474c78884df8cce1a720d7cf130c7a13143688901101a208c058809900134a1c76d4007848e3b940ec84df1dd648440048ef5061a0c3c94f929d1e023abc78b8edb04b606b40d5828324623a6c789885f10c2218c35587ff1006201c43588fb10aa21dc9508007059a1b441ad860d0c66070478882091d9d001e0ec82471dca1ca478882090f0a3b3c3af832b05ee001c0df4009835e4a1c004476191f61b42120d28110a5002642c821f1e22081476786632422137c77581d91db6490491882f110c2200c42a81c300121d84789863304811d8691b81af90b2087c78882051d9e198c90884df1dd607641238ee5033a1d8400780110056012c0d780471d363c3c75784330c6e0c547808f1710ea3b6c92e922b24660bc443184bb098a201c78988e90c261a9c374487581c23c3c31b84330cc623bc35a82570dd20e5c25d8f0b065e070442988550ffe200c4528875088e0bdc2a6875f0f1123be7878e9b1e26136426289ce8ec3216410f8f11040a3b3c331921109be3bac0ce81b90c62194c32c86571e263c3c78b84330ec209043758eda90af201c42b46eb833a06e432c8f0f0ca63c4c1238ee51d36136426292350dd5090612086ab10ce184c40788ee90b3091c772885924ea3b6a42cc25b043e3c441028ecf0cc6484426f8eeb03b2067495192a51e2a21640dc86170c62194c32c865704ae3c4c7878f170d5210cc3b08f010c260e5c4738f0b10060cbc42a81c090b34a8c12d821f1e22081476786632422137c77581d9048e3b940ce81af008e3a6c757826d062a03847898f011e2e1ad412b83971e160cbc3c281c10ebe216440482f6a54b4a8c12d819d244d4a8e12d82471dca067400781b9245b3a6c329826d1e25484626f8eeb048e3b940ce921104b64a7477a8205245a3b3a94ec19d061a0c3c757929d1e2d484626f8eeb048e3b940ce92111db61a9410282091dea3c44186830f1e023abc78b80470cae06e41418e9b1e26026431987290d56091442f87ff11f61b44950c4bb098a482c7875211848e3b940ce92111e164a7c77a82051d9e0a7414d8f151d461aec04f8259072e3c0294fc19d061a0c3c7808eaf1e2e09dc94ec0470cae06e2949c55b0abe165c251923d8876018c27b866f08e148461238ee5033a0a8414f8f151d461aec04f928704a9137e1238ee5033a137c757804701ca4a4c8e781b90c32193432991cb060e3c447898729253a48f494f929104aa484404f8f0b053e3a8a91ec26124794a7e0ec82cd10d61ffc42f8241247b48f476d42418d56090294ec4df1d5e06740239293037218648e5832701ca0c1c1238ee51e020e641ca8edb1e16)) (q (ReplayFast.packedGroup 6 0x47da8f8c525092d31d62fd9282924b1ebc1a7c34f124931ce1e2810118e3101c94092ae98df479c99e8c6da5622262635c7c507e6056491489b898d317e48f84c678ef231962d5933e96e74cc43d74ab18bf24b022b2cab10ac926e6300811702b205fa2b2cc7318e2168c2fa8c6b137205a40b285e70c0e236446f892711c2249444f8c6518d24b843b7877718de15142b285af16e531966398c7118d6168c2fa92c718ea179c30388df11c2246c44f88d7126222d463387a30bfe0fcc3e287ef0ff61bb4384836f0ef23194636840d080e4a749a287aea69312bc2ef53438f6e2f6a4dccc7318e226e463492e58f7a2f6e3bc929c96e72dcc1bc92e49373319c9a187a30bfe2f6c6398c7118d6168c2fa89b90f8a1fbc0a983af0d760dbc3fd85e70e0a181c632825511be005c04f88e103a6227c203840d053e4d1e14c8fb4a68b15cc2dd829f09d54d0e63a92c798e231ac9638c7325371e4c2d1932097b731c46358c67077e4d0c63a83f717b631cc2d185f525362dcc080930d23cd4d0e6388c730b460efc3c993218bea179c3db9320a68316ac1ba81010ef24cfe09192370f5d0d3e4938912869b0d342ca834ea67b1ef499dc7790fa147c68f88172a67315043bb8554a66f4a04205533589e2031a972d2e5080d4cce38d87cca6631a3c489532f8f264a9294ec5f50b46179c94e4c679562319a928c54524a1221e19a8391110e2236493888c95a32b4419a488592622212996c9130f5d4cae176914c95a32b444425329a59e2442465c931119615e2987c79d0f4218ba633cc6718e61e5c63885f50b464c3c5b985e70c0e237c470891b0ef2477a993d2d508154c3e63985a30bea319c635836503022f6c08383cb261d493e2a2924e914716fc96448a191462282992c77d0f5d22ee48688baa6471de43d751e38f2e0d848f153218fba4b443035229a4520eba98fc67f0f614b762fc83e725b94c7618d81208c07168428b8602a63715242ef53198cd61a7a973c52909fd20f644b889f1262238441e88df25ce05ca423d2c30202238c0b988a3108d4c5e46d9315922e20d2941d28302e54c4e49389250fa54c4617583aca61f101c986c897113e24c4470883d11be05cc2dc8606a57f0f3495f92cca6171c2427c529f8bea052c30288d7126204041ed929ea5b74b6c41e530989e21c42983c7c30f8218ba969c5490f821db2422c84525a61022982c2af22654c0e2ff87c507ea1fba980c0c109f54bfe3c092a6a5fb15142b252fb8892158297cc5f30a4612bc26b52f78c8e1b8a97ac4ab09b94bce0758122a5e315142b052ef91c2237a976c0e5060147ce8f981228127040495740918122003404952eb8f8a0ef2974c363080d4b9e2b68606a5cb0f0c63252e38586102a970c7bd0fa14b7e38087050c5d4b7637987de925f17e449752db9262235a94fc83d02e524be30388d7126220f4497929ea57317e495c52a38b3e150495152d9a3b24b5e20392d591be4b4e470889ea5a3235c967c931125d4b362fc879b079a1f72965c8d723b14b262fc879b07ca1f72963c3d118c94b162dc87d0a587169430352c18fba4afe4978931257b225c20352bb87a617ec95cc5e724ba4a94492856b124e236430352b782961ef42fd810705da0f5c1c8888d124e20fc0b952b588ce129a959d2030fa14ac64938924a54f167c2a085e3254d4abe2fd83c5029605ca558c19115614a9e07892a6a55b2324470892b0fa14aae3e8920323b1231648b88c4a55315042cd92a78aaa48148ec52a58bf21edc92e87dd124a249c49952a38aaa048c950c8c3124e20ca94fc1730aee1f7294ec7d10c0e480e9018924a5370634558529987964a641ad8406a53317ec44b88991262249c41e892523ba4a4e2df87d0a5232384422528f8f5e4a1e46f88e112354a0e2039281907a24c444b5275821e1e8c1a8525d8f6e1f420d4c03f0351495e2d685f10ac549362f784490ac549261bc85ab0249491e037885390a6247c40946738cea19cc2cb52458d761c3a751c19f0cea3a8a8e7c19f070a0d042cb8675239d4906314861f00b6074a91cc1a10736486c12a5237923648d647088389d5f1954757448d8c96123435041b98372212a659c66b196548ce05185dea4631ad4129522d8c4a1b8a430c1a310c148ae35682af0136090a912c66b041e0d2a908c05f0b2d482e04d82a7048547be3a2841b05d1474e0bd83f8a39f019c0e951cd813e0952411c8d5104602a2455c8d511553c5e43a88489e2b068c30c83049e2311a42534f0f813202a2334c6690c5d105620a82e89e1711ac0144eeb8866153c2224ee5834600641824edb812e02a2767c5ad0b2d3abe2af878c9d47019c0ea4e9b8092482a47ac90f11e937ee35786e29bf305740ad8028996701840eb481f9242207a568c93112211ff63fe800a939f018412a861f03ad240e333873d253123ee429891f10d60b2a400c801001523be32986e291d31c8c34348778d7a177a42fd28b05a120ee21986410a9e111a269c19d2399132e26984cb0bbd20460928811107521662ec84da836f067432681b69007194c3ffc19d036d117e21c845e8dd7019c2cb46a58cce1a7a1bec1b911f906be3558199013213140d7434b80c2074a123c81f0373248443641b38cae06c60ce81b2835f48941214009903a02a2003c1b90696) (ReplayFast.packedGroup 6 0x16ac30288d711b2236c45a92b111ce1ec46628cd4890715cc2414cc58be2151499e87af198a1e3c2b9879302a633642ff93608f6319fc3d9447780d24a1466583590be215145c1818317e604046698cd70b560dec97e85670afa160421f84770b724a7c66a87b125514a7e16f80df016a05c4064929e88ef332c1ac8b8319a6335c2d5860511ae236446d88b52562239c23b47b1915e239c33f84830ae61ec223bccd70ef21ecc99e8477198a1fec3fa815326c31f141f985df0fde12ac376870909ca333a942c3590be216b492b928325fa10fc2268b8319ae16ac6698ccd0bca181446d88e711ae22d43b7837b0f0a4a1431287af0f66335437485730cf20b7c3ae88df0dda333c986c4ad09c948c65c18cd319ae16ac66885e30c0a2364347933924623342973c04908b54b763db92dca50b17949b088d9256222cc94252ab8c96115a954c8db05ed002e0058820a53f235c17b52858d8e49de26385bb0fa549ce0788552a46303c45c1520b88ce127a8e8c041008a158a76cc1191d8301742cb49cf88924b0426c876f0d861f32498c1130051249e2fb91d09243179c955491f8bea4c3241ec5f5107922f60d088bc922f169494f49158bc64aa20d7c267035d243e2929272921b17f497341a98c8a06a2484c1a1139d24160d0923091fb065c90548f983ca3b02476c021250923860f68ed88c17068493b41758bf605d20dfc197037d0bde2fa860a8337066c17b41c3832e070a0e3c197038d07060cb81c084870664121423f833208fa122c1990489110e2198442888b10cc22244478866111a273c5f709cd15562a085548aa315042a846098bea18223eec5f90fb905c62fd817082ef17ec0bb47df8bf21f7a3edc5f90fb513ae2fb84ea89cb17dc27244e98bee13a2402c8e11009002e487800a902f243c40b48cf9242233a400c9211001229e49088a69097248442548eb924223f2434c90d10d115e648b857891cf245c48a4881922e2202466c927119922ce49388b290ff249c43f45c192621702445c9311115225644a890891ab225447c48ad912a22b245fc8d5117d20b646a882c9033235440c48d3923e234a3fec91f0ff9239648f8904904f247c413461391d6184a469c8e50c2523464768612919f239c30945c191a21702466c8d30b8115e64668578900b233c2bc400b900a002a9b3c663038b065c0e246038bea180a9b2c6490f094d8e08381738bf605ca9b0c5a50c0b17d4302535f873e094c312825126bb007c18352c18b5a17bc96047e18bf21f828efc79723bd47762fd91dca5db068c97652578a8a495a41dc03d107532ce0cf8cb2a457066491551cd834247321a5c19f0695485e0d09216a6b719c4909520f8342483a8fcc1a323f11c560d0871488af10e422b445d887211723b6c5490ed90e6e0d0839a81d3152c07441b5833a06d20eac19f03a9075e0cf81d684a3068412841d3833e074a0e8c19f03a1073e0cf81ce8acf15142b345638a8a158a25cc43d0971116621c845888b710e422d44fb8bfa13ea238c43b08e109660d0825884a7068412942578342095a12ac1a104a913f62fe84fc89f317f427c44ff8bfa13fa280c5fd0a011fbe2ff87ee860f068c183430983460c22182c1a306090c060d183008607068c18151cb8346472a4dcc3f113714b4e3ce92d2a44b067c912523b834248ea92fc27324bd47ae30091ea82ff18040bf535782a605b29a7c0f102454d2e2348596a49b03ac091810103062fca8e8c1710b7a139a46fc4670a4e129a461c01901f920d62d285f5024a4c5c8e84811895e136a2b2c81111c50dee1c5837a890f4ca43d7437b8aca2e0c66b8cd306f6121c66585e7106d181e06c8090890f16b46688cd719a62e0c2b288c30ff50dee2b28b8319ae334c24387fb0bce230c66885f10ef215142b2837b0b4a17d430388df11b6238448b891b106a1ebc3d985770cf2048c09280eb00d207e49268563159e333475f853120e2129c283934a918715042f385a523b2236446f88db124e238448b88c3123620d41bd87770aa21ebc3d9843f0aee19e4092806926ae128a2b0c0f1269d121e2b28b8319ae334c66586830ac233442f884868ac3332c66b8b830aca15848ec53598bfa119c2cb52c386360c748364919911a20fa464c3f1022e0d42458c43f0d86136241cc8c9125520de2fa92c30ac3237c46d88e1122e246c41a934c890f151403585ab06f624642bb8573024a20dc41c890d11c222c448d84870f6610fc3b78560a6af14c4567534d8b560dec035868326994d562fa8606a46f0d9c3cb87ae923315142d5837b0d0648dc3d885751232246c48688e1116220e4243811f087e03ac2b152378b560dec0358683024a48dc3d853538bf604040b944898a1612229a8d215080922be48b88aea69b4d340924c698f7e17e41ec879b0fb924be497856d0ad631a297ac6c325e94c0630084670a4e4c022a9c5410aa54bee97d840ca69f1df4951534d8aee1ec2244c46309114d2e2338cce9017002c46a880aa68b0f3c65d48478bf6211a913c1a1244d4cfe0808122a3ab17ec1f291d4a61717ec1f091d4a4e7119c98548c991c2232245ac9311169049e0d09272823f049c2b6811ea5f7048c963d31511354b062a292faa5071514926522991c62284206490b921a242a635c7a318d64c0a8fbd0a90402))) (q (q (ReplayFast.packedGroup 6 0x1b12a22c19115194a3e9479354a8871a240379441903223daa1fc4f10a7150f628391e3895a13a2444d1e311122b3a951c0f1254530760828c1c822304540884b738eee2dcaa1dc6c70f7a1f4a402c46310092dce5b98550a3c7041c8f153dd81e24f72a1cc14f0972177a444d291111150de3de929ca54717ac95152ada55a1552a1ac7c30fdd50ce7bd826321bd50c64268820918b167c2f587810b52231449492e0a85f1b3c3e9542d850a485c147542b8d3214c425149258ef22492a12d425285a50ac86a542d84ba09a47ae542b84c63db2a12d057284a412aa14c25d04d643f2a13c2652261509612f8f3aa84709741348f66918700344615421808e507e32b926ea83b003c00f80fca7d74fac091541b810a128aa0ac5a3282947ce08091f326a55066024845ea82f16dc9aa52d1a5a21812a0ac59d0b562f3aa09c5e90aa950462f18554a81f2f442d28de2a81b195c3c444c991661322a05c2ed15f950260828122a80f179c9aa54058efa17a49bd52c98f6e1de496444878ef21edc24387dca8071ebc9438604a8031e4c3cb8d66a78316ac9e053ff8ece472a9fec3ad241e0ea29fdc00f04a930760808c1ca7bb17ac9ee53f9849618ba9fbc59d27eb1ddc2f5937a924b249499e5279a4f221b29f9c4670a4a129a9f8c3cb020e4fbe48f8406a7db054c9df53c18bce1de49e09354889f113c07d9256a7d74c5446d91d8a7bb04143c093dca7d314bc06f53e7a56220fa9f2c2fb0f154f8e95887d0a7c3027c0144909813e24229efc77926d923be35a88eea7bb0d7c95151d5a3aa235a9edc52109f94f6621e85dea6fb1de49be53d7998a4a1c8ec53d58bc618129e9c70909f14f4696d91d8a7634ec402953cf8f024b829e6c59502fd4f2e35f80a504a924d60a583db02e9228e49a88a2a793052c1ef87bf125d4f1e1ba93c58f261eba9e1c6af0c5d4f0694391dea77b003c9de53bf8f8a0eb29dec5f324b11f6e3db87930f9a1eac38d87daa777492c22153b98be6177a9dbc5f309ad4ed60da800d03a54ece0c88185152d4ec60c88ad4a75f194422d53ad88e2165a2e0c7bd0b812016402891aa75710fc26e51e98c9247a49d4c6210f094e9e25984dca74b4bbc9aa53a38eca1e129d0c7c50fdd4e7e1b087aea73b1644253539b88ce13e29c1c68127054e6647388af08e933663638cd9098d4e5e29784daa72b176c26d53938caa11729c8c46326194e3e22e865109b54e3603081d6a3f714848fd476191a61d829c5c3f30fdd4e2617d876ca70f15fc2c98142a70b196422f538386e61eca9c0c8bb11b94dfe283930c959f0f5c0a5936280a72b3c0c68052a3c70f5c8f1537d86ea1eba9bdcb730aa94de641c87cca6eb132466cc5bb0f9916a62f580f126e9122e08b87a307ee0d42242c5a90ede159c21f848b19b212129bbc1cb0f4a19da9bac7810aa94dce3d183f70fdd022e02b808aa6e324d40828578a6df22ec42146ef8b4a03c4377536d86ea048c9b5c5770f5d4a8602284d8823f4a8408f53698b7e1f728eac0c9259e228e45191d4a6c312d438184f891d71aa431986890da223ac479405380a62b3a9a7c7b70f261f6a998c3a70bbd4b26964932923bd4cb60ac817ea5531f142ef529f8c421e0a939c09f244d33662ba87a90249335e3c987dc89eb1adc27a84b899ab119c27d4cd388824a22668c4b309ad333e23184e6999b233c4794ccb887e03ac92b4bf38b0605fa5c1c64f0dc524c608c893086f74a440bb405380a6334c5f98ccd0a22332c281837b010a335434c8507199e2e0c2d284a3087e237c2d68cd1199a17949aa88d90d1e49ca5f9c05319a64a7c665850b199e335466b8b830a0612bc2d281830be62fcc26d81010d86179c9aa88d711b2032495892a909fa1c243bc8cd90f6e1f32954c0b502e216fc3e9529f86f6335466b8cd300a6140c5c180850d32128c21f844919a21694944c5e30eee4764902d2050aa1335666980530a06335428b85150a1e332c6668ccf08ce12bc27c85f325f2136c2258dfaa50b22148f14111822200a2926c793197f1edc3ee49cd8b4a0bda4e5c65508b5202e99885508f1b12bc27c47878f1a18643c347a78b3e1ddc2f5855525461a3c2bb932c83733af40dc82d28ef712b427347718c723af2377c5e30eee181490285548d8b044407445538d6e1c42241c80b11a111de0e4928888eb120c3d544658d8e1cba029cb8319ae0dd40298cd119a62e0c66b85ab0bce4d5446b88d911b622d495888e70ef232fa029cb8303062fcc0808cd319ae178c02983751069014e5c18cd70b56334c2f1860511ba242c46c868f11ae150423b818317e604042fd837b03b227344e5924d023a154c2aa80330f4e1dc43bd87a91196014c23a8ccb00de14c4293852d102633546678ccd08ca234c36286ef0e5d49365c18cd70b56334c2f1860511b64c540c18bf3246304049a74cc58eee477a23bcb8319ae0dd423b923119a62e0c66b85ab249a0bdc3b78b8311b6239c46c92b111ae22d46698cd70b56179c65fd1df0ff6331465f524d9706060c5f9810119a6335c2d59285231a17c492681230ace0c7483886b980961ae223bcb8303062fcc0808cd319ae16ac1ac929f024a11dc091529f9706335c2d59285a62a4aa223bd23119a603ac1c385e708ee1dbc5c18069250a332c1ac8cd319ae) (ReplayFast.packedGroup 6 0x50ee2f6943a99a71684669531f8b424c7a238c5c708e11ec62d087b092431e044904e2587ce3892a56c25f295955a632484de9e57010479554c38d6a530a72fc31b1cbd509e12e9426a81f5054a0752898b364a229cbc5f3272d1f5e32a87d6a59b1edc966506180864182ab3c09f04a155962f98cd08b53167c2d4490f8bfe243a0d4c19503511da63b486250c421c443b587ee925f1edc1e9892eaac721140ba545189fe13f423794509d9f151476744e58a16118c27255618a8a17c427ac5df08e3028427a405d80ba123c2385553887218ac30d85f12aa5557e8cc840122d955768b88f87098a45aaaadd17123720c648415559887210f42f9852f09ad4ab63c092acaaaf0edc0a983ed277d41ae2f8906aaaab10e4315861b0b5e554e3c292f08aab1ddc2aa5551887210f426e554f8a5a135a7f7cfdf204a0c2c7f7554d8e1e1402a9ac21903695206a408a649d6714c4a9d48f99d6654d447c904303e23b42a41d48321f1552e3ee95498aee05ca1d0c3a10bbd551eaa290f104d6434aaa2c25d04ca448aaa1d48d050d55060789024aa7f17fc2a3843b2a631e8ca98553da2563f2414a90f6a0d716bc83544c98bca141c25684c927a954ee21c843b010616c425055399ed63e441308f5aaa6f10f421d93d2aa6b3acc773905b03be42a2a99c5f10ac554c60878596aa5f045c1aa537986f2516205ec0bd096e13ea2aac5eb26f21552905c52524151f5e2af845c8f9f1f3c2db87d6aa5b16dc2df8846aa57133c93555298bfa1804a93c00d001e032a9dac66b040619349da550d9b6e1bd46d44e09aa1a3822a92c1a303420ec2a91c6c10c5d52ce02a94b291c3065c470552180b60222a8fc61f04a9547691491d8aa3303440634e319c125464718551b802e0952a8cc2691cb9545e335833d03a154560a59352aa231934a885513903e02b2a88c2212a1f010c0da550d9c6209bc741550b80de542640c884ea4f3097c93c55078bfe1fd266dc4c519b5541624e808ca9eb00e476d51ed955e0f1458a41af8c7a06ba72cc67103a138fe03081ce9c7b0f9c6bb4e338d521b42712c3d307ca33aa70fc4e323d937ce020808c9be319aca7a4ded9c6637b46f98e5903ba07d46f84ded9c6607647128e2d03c607ec70f94ff1bd937ce0ec81db03de07c471f94ff1be537c60ec8e331c7a53fc6f8550380b6074aa80c05b039d53fe02d94fd8cd6074aa7dc04f00d953e643a94dca9ef11cc25d85329047208c42754f583a6007431754f380a25362a78c20d29df016ca76c67103a553ae19681c0a9d321b416754e78556026c12154e580a20712a71c6ad0485538639194df8cba1a22a6ec055056a5362a6dc05b0051536633281c28daf1b5c31754d58d765352a6bc09f0e294f562cd93d4a5b74b6c0bb54d58ce21c5aa69cc99192a141c64954d18386533e34488d510b9533655e85071575532e338834a9cdf027c03080ca9c6738cc7378e5903e638b272fc317210d38ce7198e5f03ee3892719c1ef03fa38ca199d079232607cc8934331866615dc19854c98072110c92580aaa98f00c475e54c580ce018427d54c38ca609e437454c18c7e52f447fc8ff0da152fe32e94bea4f3026493c54bf8c72512ca5e53098d5e19c439c9308a97b00dc75e54bba4d6116c0228234a973125493552798d5a0a5c1679279048552d602a94b4a96f0b3c12380aca96b198ca59c29b059e4a2c0e1460d8c1a184436854b180de52be456881aa95b02641488242a9571bd43ef54a988c6142c27354a5a94a4074838831122a1529e18b830d20a55296a529011062e419aa52c30b061a3fa2a51d4a3062e0c3483454a3a0ea0c448a954a18d5e1b82a4fc70708da13e2a4ec5ef095e148436c845109a9526e2d0850b0c0952662d082f6a92f14a416e875ca92b0184a3054938ad215d430292db02e552462f9816ca733169c33f9398a91f3db482b826f226152361478252a9170114325849b08b552268c5911f0e524622a43c36106ea2e8a835c0f90ac53ad615289dc9d673ad40f981e703fe3aca75aceb503f207847634eb5a0d63ad2a42d0811f3609a48975483a0fe098c7cc547ba90651ec7ae82651e7551ee133947aa9073e74841826321f95206536867f14853cae0978088807f00ec01f80371e5551fea0189b2a8fb41fc7cc8269225951ee137904aa20f09b4883547984be3df2a3bd0512126098482f54759e86424c136905ea8e71aec129506b83da40ea830c219247d411e823906104ca098c7c15061a0d2099c79b5047a1ce411c1378f58a02b4054830911504ba41a2830c26104ca414a80ad0e721a209ac823500b8ca6134a7efd00b202a41ac18d8fdea02b0c6418b9014a017455c805831d20c151c6a388f3704ba3da2a38c26304be414aa37cf5921a209a4823546d8ca606c29c6c671271951ae5478515150d51a62da8604a7e71a649f954678bca1812666cccd0d115196023804b0ac5518e30b8710a8c3075c3d086710fdd517e2f892f0a8bb1124a1551d5a3aa4d52264c4c911b1516e2d693f2a8b316ac09154578ece51563278784a8a71e1432a8562a8a312dc01452838b5a4a0a359c6b30971053e0a8814f289f01fc03b8028a89b16949aa544b8d12512646a8850a7a34f449b154478c4a1e22a15c0852855246648c83908d8b1e0448a415582aa)) (q (ReplayFast.packedGroup 6 0x24ac08092350241574e0b29174a943054c3e283aea52f528494b87bd0aaa357294bd4a106d21ef42aa8bcea39310bc66380f701f617c42a28bad0d8e1c6425d87f3032205940af841d252e521caee87a308ee578c8e485ad2aa64bc4ae9844d2b6e5752af1d4870f46577423b80f701f617c42a28719097657342ad95532baa574e9f695b3034600a294bc5ff0be2151436387190976578c8ca95d30b5a4bc42269296aba71c6425d853d2ba5578e38c84bb1d365734aae51c98e3212ec29e95e70cfe144c8e495e3238d579e1ba8bbeaba7574c8c655e58d6a1b82af1c6470d36187c37055e1808e03f2956c7bd2559577e2c0858306a12eb61ff816f1759576630b86250f095736ae69454ab7b015c0444cc7885e331c0c884292b7a5762aeec37506e62df2aedc34d06aa044c18355d98ef245d2aebc62103a5569611695a50469331e6638786aba7144c59654a3a94640847f5830b202552865d483691a854d5e2be85de998f10bc66387f308520ffc0b79341083a17c49ab84bb2942574caeac6c706ea2ea48ce83db1729574e25d94a10d8e45c2ae8c76718b152862f895cf0dc21f0ca5055cf8c9e19442b354a1ab9a1e14a50924f0b021fbaae6c6190c4a1b82adec3751519331e1ff816f0e322eb22e0c5fb0b812eb65d69341198e56f2ae5c46b094d331e66380eb0bca1de4ad454678a0e519aadac3e506c2121aac5c65324dd4d065d693412b6a2d243bc958b0fe2064454955b58b4603acacc88db262a56d2a22c249075d4d069a09444ab8315d4275534196921fc45d680eb2b821e4c9a055c98cae1ffa243c793090d571e29484fcab8b17c4ad0d2512b41570e1f08d3aab8306445a948a39082228aaddd25108b6159a5d6cbad2b7656f2adfc5f10bbd56f60c88aa8ab772eb4a228bad169206443f88b5306ea1e4c2d58aeb07ce121aa60c5f128a7514c927539fa4a2495c22695bc90171a0c2f4844110152eb65d685a30bca1de49aa88db11ce1e5c2d1939ea86f17c42b34c5d8a222a125d6c19116922eb462e85a30bca2d2454285110c0a2364958877924ba1fc45494c5d83222d24a6085f118b94f1e1ed951498bb168cacc88db06ea239c46c92b10bca1de497087af0f261fc458a83b726ad2eb65d68c5d198d4f1690192e0998f064453b4c5d975a4f1c62e925124ae1134ade876f0b4617943f88375198e50dc6184c5d8fe21de41ba85a30bca4d54ad388db18ba239c9e253c783222a6a5d6c19117593586078877d28252eb62f28d612b76494492b844d2b7a4f1c3b787f10b464d5446b88d9259e4ac45d693c9249a0f9c5c64bada5c22eb29e3d59911b24ac43b785e50fe24f1c9708b14a78f4f1cacc55bd876e054c1f595a2ab7753043f887790b4617949aa88d92562497454954c18ef256643f893c72b32236434794c0a78f236c47385a3278d53062d48b4c9ac3358492b844d24a21dbc2f285a326aa236495888d7259e1e149d1876725c22bcc1db81530fe20eb41df94c09ac329fc2f285a326aa1de446d88e711b21a3c2d193c70b521fc46b055b98daa18ba41ac06910692d265a4818503062c82ad4c5a326aa236c473931526d9562e3db929ca51f239c62f4b498ff6063c5a452058ca2506205ec4670179317e3cb939e8c27016c04644bda5621a3c2f6859d0eee154425e8612985b144422092050c092d265a48c2d18bd331e3c9928e985b30b45b74c598cae1e12616c3750ef216ac2f693552b16236446d8c592562239c98a8cc7267a4db461680eb2b512d265a48191169d56dea5094350dc12d262d185ed26aa236c98a8b492b6203acadac375267d56ce2ff87c524360eba5a4cb492b6306445474b498bda168c9aa88d92562331c5a455ab8ef24f1a663c3b7077656ac66395af8ef256b636787ceab5717b499e4b49832217b42d1935511b24ac499e8b49162256a62f89356969317b42d1935511b21a3c2d48b48ab4f0dd4ac544bd897a1f32ad2c05b03ad568e9d1878505f60eb2ad0d26b0acd567e2888b2eab3b1dbcacdc5af2ae108e611c83928fbb54b43ee55998bca5132acbd33f262f4c5ca2655958ef2560c1a7c34f0f59564e2038c75113216fcac8d2b12675563e202958d98da1f3aac5d4050aee1582ac4cc6d08115606006800f01854dbe9b784e6a57b0f4c95e80c9259e5602ac3c30706ad4af61bc92bc8ac317a42b0558581ee03ec01455838ef21b1c3e7558187a6335e66b85bf26a555fe3498697260d354e3cb87931aa555f68ce90fd071e456aabdc545283950e600f854b2871202e2ce880aaaf341ac2d789cb2ae151dea3b957904d609748865579a292099486f50d7a1ae09b412f9108a1af44fc13390d6aaef185c30f86a0aaeb042407453259e5a3c7c1358f22a54b068c0cf8352a20f097c8834933a25644d42a79002919b167499245098a2a14245a04809926622341c846138a8217a446640759012184a039c073000201d23d6c7ad0ad61eca4cac7930bda1de4952480b90161eca2e0c14b0b8115562ce85549327264c4ca8028aae7169cab5557181f2493aa23c617288d55be3c983d3254933562938cd4aadb1e8c3ce8304aad717b42208b72a80b16ac0789404907317b43bb844125c220e42a854c1a49a2c0a6f8c19f1be152d613794c0a913079ca5a520da41a5222951c7812545) (q (ReplayFast.packedGroup 6 0x2e2aab5c5a3280d0b562f582d4a8731a0c3d654038b0a177a03cc4490b5a3c2c03c84a0a7e7113caf99584a7070ef49b5c6dd09b516d62dd85b526754d662d1940288c311843fd534b81e21e9a93bc77906de101c44d88e7246e564c2dc8c74a46f15b49b551fd81d64cfa8bec5ed24ed44f62b6960c9f4f48f42cb4b7386de4cf45b9840688eb144c23a4b73879e33fa3bdc5070ef5265639b93a092c7168c1b293f0923b1c2419b491386e6585a2f4c36115e911d62f484410cfe11d2460c78f274120e6b0a85de8f671d1417445fb8be203e40b6459d810e4fca25ec7a5269511863fa8743066f1e8c1f993a082430484b0e8b1f10722d1c2ce877708c22b041bb84bd15fa1e5c1e58107246e24444428337037a2baa25ec1212c3a118456088390f6626543d18b470eee2c7c3c384bd161e0fcc3fd93a1227a2baa25ec7770b3a15042f684bd25c2244c49193830b822d3c25584ad121e2d02230d61d10722d1c3bb859d0a8217b446087b30b62048458f89950bf6021c48e8afd0f2e0d9408387af16e6244421f88cb08c2129433c86992b2a2d3a48ecb470eee45f48fe8b0e90730484b0e8b1f10722b041bb88c10f66265425d891d2c3e2bf248ec5b12ae241ac32a87850ece259c4b195d9261e4e8c3b7844f0be215142ff810f2b9e4d64903943923fa177c0148b0f014a0fcc1d94839ac3a23043d980f92c362bf40838121163e0f2c1b28fa69017194422b45a78f2e0d94ab944758b4e11d23d9d61d165a048458f88c110722b041bb86830f662d1c3bb880a8f672cb42d385f10b5e03e4ab8876f0f66244c9589619161e054c0b683b90f9e1b3c56a4839ac3a2cb42d38121163e2654460891d168e20e4587917d2ad62bf28becb470eee0e041f98aeb0f0e0f3c1b7917c923b587459685a702422c7c46084bb0be216bc07c95712af21dbc8e8962115fa1e5c1b283cb0f5e24744508406ac43043c1c08142a27b0f3c15f87452279587e1e581071f4d58760c688c0ac37043c0438381241150be2f6942eac3317b49704995918258640c6899516a5586609088c1031a2c7a8fec36f02960f148fe856d18e947f61e2814b06de479c63a960d1135231e42b882088eb1544463868f23fa244c23a56178d021eb2b05c3d32c1558563e295b3075e12e635f84b8ac274a040bb56118952177aab5c79706ca55aab07c3d324995836473936aac170f3c5cd499587a6265244ed24d07ce2e3a434c869113958261dc816cac0f03ac0b64f0b88763c2ab02d2b10f9d580e163840cac030f3c15d840aa6231ed41df9310abfb569c69b537591664ac49ba55f584920a2aaf7c165249d564605b8adeaadf207c40a5487ab22244aa02d33b0b7e05c268ac3db1a29486e90d88bca6271e5c1b287aea617191c34d529391c2014492351c1903201ba7ebc5c92bf93f563bb87d09f7f17b4367840718ea3eee44c85bf262534ee1e98d3a9e3b1e843f74b858bb605b2460c8c1170a2e8c0838121176e0f2ca438fa69b6717c43c34b859182521c5c281011f4e2f2e1e783cb19e12e162d581211a9e1e5c2f687790f5e244448980c92562343c949930a918357d409088c1176e054c2f687792ade2f542ff83f30f461f149d087fb0e121cdc3a18b9517960f3c05b8f1d0f0e47048d086cf07722e12460c12111821fea69dc3cf1a75230646081212bde57d40808db31f4f17b4ac94db3a57a569c080815309760efc1e78d3b1a621de42ff87a30f8a4e842a285f12ac2177c3a287430e021c2425c95b3077232e4ad6892b246a492403480df15d5230609087fb024257bc46095f499af03249678cd6918316ac0a981210ef223042438db30bfe0fcc3d187c527421cdc3a187091a1e369c05b8f1d0f0e47048de84c31f4d3c7625d95611fae3f542618f1c918304841df96010f464e843a287370dda1c043848d0f1b4e12b405b8fbb1b5650142d48573118222d42754fbb8f8a17fc1df8153097615142f895610bbe12e4ad980a50772014c3678fbf05263eeab00cdb307ce343aaffc7970b56225c44d888511ce4c5419a91df062a048aafcc527092d506e293941a82a31c54ae981510bbd57d609095f5024257e2ae3c7092b8d57f62ee816cabf357e4afdc3cf078a3402afcd5f71ae557d62f695f4abef0f6c68755f58ef257bcafa8bb71ae654549f392e0a75318549d455f5abea31bc5d455f58202564aaf9c9312b9d57c61bc8c72abdf0dbc1ba8bb6ab8741b48a58311202d32ce30d862b0f0908d61158cb304695536311843b0c4e10f4aa6537b8b3a4dea6b3d5c31acd457e188915e897b17ec0a587bd097957b602b80c28243063c090538580964e12af5c45908ae49ac022864b046957a602387feabcf039418355e3839e07440328672abab465489387292325574e0528258ab9f11ac76755bba476177aadbc6b504ad4a5e0ce81a1050947260d182f90399331e92b853c975b573cadd41218ef204822aac65909a50b562ce9338824347246638121085e05943c395dd22e90486663816523922eb436387872372331c5d691c90f0e10bc0af816503221c6425d86e705aa1fcc20e81210f8a4fb41d781a301ca09e435a82490dc2186c323822d046a0104a6d41218e3212ec36380eb0bda574c94b87a32b6e194c323823500d204843de8b0e824350542aa87cd179e) (ReplayFast.packedGroup 6 0x5904b16456f8b46501c46d88e72c82020457a4485810205bc08d8193127a2a1c3d580eb090a0de4af89604890b168ca0388d90f2e14bc242856e91631b74b15456f9a9a35043bb88b0890b4a0c2d1940711b64c5445788e711b24ac446b80c90bce1e5c2b7852f020217cc6a98d471a824d340a587bd0b8232240b884ab05be02d49cb80df2b8e1b0c0348d4b0f9a142c2424a878a5e24f43cb8153020217cc2d185e7280e1eac46b88d911b6238c07580c92562239c98a88a102da0ee457b8375254635342a29283150d2bde08083792492103403482b901be02d4a024a8782360e1c0a983752c8a014c6a995070ef20b7c3e287cf2436589a040c191031e020454387930b464c841f38a7c950f020453cc793127b168ca0388db11ce4df23d8c4af27b50206040818f03221ec454949398a8a17f42578521293e4d823edc5fd26911eae2d19620810306440c783ff02de020438c93410f622cf42f985a30bce501c46b80c9259e2bc43d58153076e1de4b0395a88f631fc4040c7b1010206442d185e7280e23649588b570ef2497228fc4af0a3e58923d8c7b10102063c0c885a31526179ca03877911ae236446d92cf2562239c3ed47b1810206442d1940711b6239c46c92b111ae4b3c2f387b127821de43ed8b028f63168ca0388db11ce2364958868f11ae4b3c2f387790b520dd497095a90fb61ec458a80eb169a4e7c59948d18be62342489d1ff0d3523462ed84dc8f571f749e38b148cfb1a24221867b914e23ca19ad3ed05f61f149c587a30be6054c1d795250bfe1514ad985df087a12bc9ad83550b060464ac294c08103063c0c88335010229fc274c5a3280e4a3c46d40818322063c19a8a8f127224ec49e85a3280e237448588db11ce2364958868f1166179c2748153076e1f141f683af27da54941ff816f0f464e2c17c842f0dda1de44898a7908ee1eac543946b0d8e4dd466c95ad0f9a1cbc01c8a7b0f761ee433f867b0cfa092454288d1018600a49298819089e020476d80730f0e3a923d5c7a308ee1f1449e81532a4a17cc39980eb26722c24545433589d2063c0c883ff02de2c4466387ab032213a45888cc70b46501c46d931511ce2364958868f1166235c44283b707da4fb4175877923be2be428a8cd9087e16a41ba936d066a1ec4075925715ed331e66393c115fd331e2d1940711b64c5447388d90d1e235c44283b707da4fb4175877923be16a41ba936d066a1ec4075928315ed0cd60808afb0f2e0da419a83e115d12c462d1940711b613a41db818f03220ffc0b7842f08622c443d585a3076e0fb4a0388db16224c5447381530ef20dd49b687ad01d619e48ba95a32b9a1e1c32a8cc724192c4698a88e70ef24db4075873296131514ad995848e67054ca4844e9831e06442d184e92cf62a02274c18f03220ffc0b784e90e661eae9a08b388e6713a40c892e516121de436385a32b26501a274d2e50b46501c46e890b03222c4427480b52b222c2c25791ff160e19fc28b87ab2a5a2b7c15b829f0e6513a62f985a3280e236495888d70192179c080819102e216fc2748b0b095e1eac583851f2c4a2c343bb92890f9a10fcb1f47ab8be6168ca0388db11b24ac42f385170ef21f349cc86c3275513a62d1940711ae03240b885bf0b7a236c47388d9256222d42f3850f124e52a42748573160e1eac3b7877725822c32b3dd333280d59e617b933391b24ac4b3a47aba6661eaab3bc3db108d59d62f3933cac2312bc28f939aa8d3210c06488bb11ae51a4273549d8bfa527c98d5361a93a58428fdc521095e527c2fe846726c24c6c36c844b23f54c6e31784a9263559ce2dc8604ac4b17ccb1256718a524f4a5c2cb8509ad15861ba856081d30be4074566fa5a64b7ab36c0eb0acd59ae6b583db1a0d59a62f180f10efa56a251cd5591471599e328845eaccb054ca92566386ea0dcc5bb5661a47e203407d8566a7171e8c9c547d780921f5ab2fc2c7081153a628b94e8acbb20f420454e991ae52628f9d1f3267e16e498b528b859e4a2c0df49cb912a21722b1c56313964bf2467c8cf29d1596e231949911ae22d49bf4ca5824232929d2d3a5113d5966023923eacaf041c1e58176acab068c0cf835699d30f2c674565383ca53ca5c5c3cb17151a0634082c90e6559460d181a10751593e15c840ca5c70f3c97148b18f7a17ac34792b10aa222c43e6564d889658d2947c779251d4aa6259815d2551592e36e82dd051d5926325869c913b22745de5647816e13aab22c77918be3224a1c8d46ac872e74b20c77918bd58fe36184d4ac7b1944371563b9b4a02dc68656399b2e0f9c68347dd8f260f9c3ee56379766478e28380b723c558d63d183f325be4e82b19c3d7108d58c630f86e2a8730dcca1c562f8e123662b16d33d1a814dd62f385a302de4d0436385150c0a4dd446c562b8bb64e5ab14c80d09b9589e361953904ce09b486956258892135ab11c0eb2c430dd4acb521180c64842b0fc5071765211e2f38846ac3b1d5c3fd55978bce565a23ac77708e933662f68cd8a71f4e3c26b561b8bd61ddc97056178a5e1362b06d2550da158162d1940711c622844b1840719d30f3c67455f388a2159aae7c8b10f9d5656257852309b5564eb0288d8a58f4b1c20655738d921f3aab8c061018521164228172a72314149c84b8b879e))))) (q (q (q (ReplayFast.packedGroup 6 0x1d14ab080de8fbb168c040805d280e236c47388d92562235c9678ae7031a29e43ee889d02a633a493f8a290f26365c66b4d6d8fde1fec376870919ee478c6b74d4187b635023eecd0917621f746d14cffa67a35b253cd6751aee29e45d34ce9877256bc0294ae780ba020467485a3280e258c97288d711b622d496788e72c1e4c8c2d18add15ca2bc456f87c527161fec49e86ed0e1215cc9bf8ae699d31de42d1940711b6239c46c92b111ae4b3c45a85e716322b8499e8c5f160a2bd465b8b250f8a4e2c3fd86ed0e12478c58d4cb787ce4932348d33d19ed1216348862e80bb32dc0c6848523fe01740408ce901d605940af8cff25ca33f267fc4610ff6556467c4cfd8b462e341bc959699f31f14a928ea523f61e1c97a4ce9a5ca168c67c87b5280e23649588ce899f302043fd8cb7031a47fc02e84850102168c8f38161280e479c29788d90d1e33e43c38455077a1b7426c843f251e4c8c67f4455aab214bc3d185ff0be60fcc9c58cc727121d1439b939709b2174c259921b0766068c17c9635089611542d9893100523b642cb923d01bd33e68f395590a5e17fc2f985452506177c25584af24060ef416e8cf9171b4c8c5c64cf991c6228446d931511ae22d42d1810106f204942038069079e037c67c8cfd016a52a2901c5450bfe17cc1f9938b198e1cdc90d84d9076611440d182fb2c69479e3d185f302da479c90153498a5e4e0a053c4b3014d32de97285a3280e020465b87faa3cf0efc93b4ce98bce4cea65bc8d90d1e12140b780810326043c8ff87a300ba32dc07580f902ca04c40af81330f0e4a94a9f91e725ea4c8c67453418dba136c26c84b12ba60a3414582d9101933a62d18ce919fd4bd636e87a307e61f14230938927421364b1a87450cb20a3a8f3d3411d4b1e8c2ff85f307e61f1423093a1075e1cdc90d85d309b532de47188a102de02040c991ff00ba12142f9934902da32dc1dc8ea515bd32de2f9816d11c6228446c868f021e1e8c2ff83bd07e61f1423093a12caa1cdc3a284db09b2174c21e84b3087e22f41d982fb2c6a4bd432a8659196e3a961e791e6996f168c7528cb70ef251da9a4c8db11ce235c06485a3028a054c56f83cf02e615dc49e534195be4c8e1e79276a5eb16bca60528f8b463a9291bc54727b1483615d8408a407176c2ee93970e6e1fba3d8c7090f613a963be8af880bb168c02e9406947319fc39745c189ba1364257853a8a83142c58d405d947217040c688db11ce236495888d7019212142f9808123fe01743bc85411a97179c6a545418a822c1202ec7a30bfe043c2f985452b3616bc83580f92aaa1144229876f275253042cb93a30c5a1d9c02e8145240e019c752835280bb1e8c2ff810f0bbe55d425984af00522c1402e806702964e1c752c35706b20efc91b81729aa7186c31587889473054c51c84850b82043c46d88e711ae22d446c85f3010247fc3d183f308c21fec9d096550dda1c2439b84d909b610e425584b309ca3a943bc94391b4a325407c8453070211dc6a98028a3ff02043fa4d6b8bce49726a9c2f92ae928e60408a390ff52346468816c9a974b846b84a398bce020424288d9256217040c68a390ef21e1c0878d4b1aa61e8c3e283f308c24e2c9c496550e6e3a9426c8a332c9a363a6a9d2e11ad6480c6b84d4b8102236495885c1031a1de42f3925d164928e68358449162d28c638487fa8b83236495885e7267a02044e7808102de064c3fa88d70192236424287fb0a5e17047528d4b176a04046a98bda8b8305bc0408193090a17043fa87fb0a5e28e446d85a30a8a28c4075816502be342c8fdc7c507e659449c58737075a1c1438084d905f611443174d0ba62a239c9ef8ba6946317fc2f388db262a239c46c92b111ae22d406485f30b4614bc51891fb0dda1c245ed85bf0b7613946858bb31ade0dd43bc81012a5a054c66381250f5a05c4155829f0e8a486c23f90d8a3f71e8c3f7938b077e2e9c6d7d52d17b528c63da85d914624e5a6cbc3e71b274df45c74a318d861f4a2e0c0810b82273e38c87fa8b8302040b78193139e235c45a88d9090a17cc2d18a390b8247fc6a5920d02a615cc51484610ff63a946c78a310f8a4e2c8fd8737272e34343768da50956591a6a9c7fb0b7e1ed40b8938b0e1258ea514c8db262a239c9ef80f11b5d17060b7819314721704296928325821124b12956509b2173432787850c5a1e7c9f945c18a8a28e446d88e711ae22d42f98d531452364c2e08d9702a624e42b985ff0f8a4e2c2ef8d8d0dda12acb238d06939f179c46d88e711b24ac42d187930f6e170429689cf241b23642d188db11ce4df48ff45c1a6fa2eba2a0c7bd0bce236495888d70a821ddc94485c10f9a10fc97a52038a563a928ffcbaf176a14b4752d2b10eee573c9444d5391ae03246b58baf2cd654526a5cd712cd22e9a6a3c77d18bd33a62f19338890b020424287fa998f054cb044b5782024de258ac7bd1623179ca038b09a4061f4a57cc5e30aa12bde1e28ce88adf1b243e94485810212142b7818d15ee2e2c93b4af78b46501c46d88e72c8515be2b789630ade168ca0388d92562179c57b836f267a581257bc5a3280e15bc47188a102de02040c9815315ee0ee4a4880f902621e1c3bc836f22e92bde565836f2c022b72543c8db11ce24f61b793228f57) (ReplayFast.packedGroup 6 0xcd40c887330bce513446c868f0b5236b41b68603079e34d2399c33503221fec19a81910a3e0174297873302ca14bc2f987c502a6179ca2688d90bfe4a0c2a285df0d1e16a446b88b5246e1eac1b689df0c060f3c9018cf28f5712ac3e285ff246e36545b994a9016e344a399c5a50be6054c3e285ff246e05b48fd80eb23ae565a19ac5e7289a236434785a90a3e01740b78193076e0fb43f88b4b0b4a054c2f9805d02da03acacb835906be0cd4580456f81924b3c3ef87e10b7e552228fc51f0e66147c0b783ff032615bc3d5805d17b1247e1e98897113e247c96792ef282e15c23d5c51f02de0ffc0c9856f00ba1edc49087ab17a125e63db835b257d1eae28f816f07fe064caac856f02a617cc02e8989196915be2b7873387fe1fda2b7c05d0add180e2d2810127dd15be297836d0b4a04042f394072b2e4a8c46b88d911b6238c07580c9116a4ac498a88a1024a1034203806905720f3c1e980df016a05c42de85bf0fa61b0c9cb84af1a6e4a0c6e594a91bc1147e3d58733177a25e45dc85f30bce1edc28f8bb523b21b1446c80eb256215ba28fc5e712f22ee45c792dd13ce24dc5d992ef0a3e180c5d749798bce25e45da91d90f022364958925c92f325e44bd81530be624e45d989e7171d1cce3d58191199a1ccc54280eb19ad2a160c88a930bce0644ad88a8511ae4b3c96e8a7c950b1824301850f150a147c5444ced84da3cea674c7812ae533363d58ccc99af1b145454ccd80ba2f6439980eb199a1b145e84ccd9312262c0a985f3196b24e45e689e7173132be07295e0974319342694b9d872a0d525c9c64f0f152e46a0f95f324dd1eae3d587f28e670edc3994b8d85f64722573c7b70fa51eae3d59559032216940a985f300ba501c46c868f0b522b9c5b9ca3b1b5a24e46d44ae79b6e279c6894a79a63a04923d5c16f03260edc2d2940711b21a3c2d487ab07d659440a985f300ba29e45a2896d12722d2a53ccaef16b2279e1f389e68f5701743d54a298a96152418249e98bfe1f1491b84db09ae194498d4691816e1a424f3c7b729560dec49b856d25de501a1bdc37b2955277e2d2836327e10dee49b80b706f5276e9c084e693ab4bbc948944d0b724d4a2b7ccc70ade014a4e9c5a52b2d1f263e487030f21233e00e80230876030c27d489d820205da3d5ca9116b21eac58047dd8b4a501a3d5c5e70b4a47523c8c5fd095e1484a01878c8d9b0dd41b08b9c8ac34b5417b44858af615f490d40bd8a4e02f2191c695090901762b080eb0b46179ca0388d911c61a3c95888a12672017419192e519fa03e45b9432380ba179c2d1856101d6501c46c868f26724ac4040832301f21de46a543238b46501c46c92b10bce236c075933d1a1501762f385a30ac203aca0388d9256221fc0af816500ba49dc99d931106de1de4191405d8bce168c2b080eb280e2364347933911b6239c46b92cf02be05940b3805d01021b343c8818d176a590c2a2889d0bfe1f141f9938b0bbe1fec38496148f2302042b085e70b4603aca0388d90d1e4ce40b7819301f22c72366c5a32c451a461e781768ac31584573818d00ba168c2f3940725ca236446d88e32562239c98a88a10d9a2e34080837924921e4499189df13b61de449e933b2b0656b434887ac8f234c8c67d46918f2a1e4434846cd8b46501c46d88e711ae22d42b08ae7031a017404086cd0f561f7493b87c50b460f3c5c5938b127a1fec37687090ae64dfc5c947dd81020174573818d0ac21b343d5896326461f143ee938b0ff61bb4384877906f2168ca0388db11ce236495888d7116a56b43d7857326fe32d4b348cc70be234b23eec5a3280e236495887792b5a59a46578cef0be2331a3d5c7c50b46501c47188a111b64c5446b80c912c61eac9c587fb0dda1c2438c87dd26462e423eec5a3280e236c98a810106f2492499185a3280e238c45088db11ce236495888d7116a179c4f389e91a461de449e85b5267613943d687950f2210343e787bb03fe18cc66646cd8b46501c46b92cf2c1e1f74366960b24ed1b362d1940711ae4b3cb0788db262a0404924932306f21b34afe47dda64634aa3d5cba119da04041bc83cf249205dc971840b00d202d405b8d5b0572355c29480de8d9b168ca0388e31142236c47388d92562179c2f88cc70ef21ebc3d687950f2256b44ea89d32676560c348c40d0f9e1eec0ff86cd119d15862d1808100ba501c46d88e711b24ac446b88b515ce06342f387dd0ac21eac67f87a30d2236bc99e8ba68d23179c34883bf07b61de46b687b5253915863ee85a301020174a0388d92562235c45a80c911b62b9c0c687c5145229e467483f308c24e2c66b87fb0dda1e1c3bc8709237a1584b0f4ce991ce168cb218ce90ef2477cb348d4c99d317c43bc95ad198e014a53cc7c51a122ec49e081011a9205dc9c580b72c5e1fea514c7dd0f8a168c040805d280e236c47388d92562235c45a8ae7031a0efc5148a7927161fec376870919ae1584b1b8b8e8ac304042b091e32cd236922b0c5611a19335e3e2938b0ff61c240a985ff0b46501c46c92b10a8a17c42ef8ce92c2929e62d1964314f20f843bc95ad00a6331cb3485f11a9929e667587971b2528a63e281530bfe168c040805d280e236c98a818d1a122ec41f083752cd204046a481251b3611849c580690ff6)) (q (ReplayFast.packedGroup 6 0x174090532f8bd61ddc997520d878648329bdc77d06ea4dea679c77919e5565e0a59562ab27006c01080c4a50b12cc062513d834606841d949258a920c1a447c7bd0ef20dbc1768797111e16e499d8925124615b4942488f8f2e0e44443913d111d548e3bc9522ab230dbc1ad8b00ab07028406255738ef21e0462d43098c4a0c2257bcaf72ad230441e18bfeaad30f041e48c00a497492c058556588fa5322a98c5ff2a61558626294c8a08b099c82255558c2a58c2771cee32a5b1df455355258ef21e046d655238f02297a675ccf718060f5c6755519821e042c1fc55098eb60b9aa14c1530746486aa13c68f0b514b0e96191db23561c6c8d652c3a35e46d439391b6a0af415ca14942721a9415e82b908304c2412a8fad1f52a29405e80b92c322e953aea75830f0632418aa75d06d0626452aa57c21b24c551160148df928891c0e381939aa93705eca8c5411805e18d423e854f088a19ec34553d9827e04ac2cb4b47826a2d1a78bc03129ca3c5c75e51cf82a60e7490d4c69842e4f625a5c27d20c12d1e0208223019e56f258ed1cf2bc52bee31f826f29792a9e5a58afb163a0614553805d168d2d3628a8608961b083ca7e4ae9829659da545cafb163a50445748afb163a2c340a583db169a063c5454b4d908e2d1a404c2ed101231a211cc7bd04712bee57d8b4d15d20f445a3929b169552569d28408a82f179c9e0c5a526aa238c4508d4895f72bec914c3ff0ff52cfe2d2836d2452501a57dd417154e2d2c5a381812ad62a2c471837911422bec586948f15d12bee5a58b472ad6236c47388d92562235c45a9417154e060454585a327822bec4dc8337016a1bb43848b3f127a16d4a49c57309d54f069e08b46a91f0f0c2035417a82e2d1aa35c3cb24ed51a62b78896a8c3019c0e954398792100c940844e9a9b179c2d293a51a99505e02e8b4a923f225c48f883d259e4da62b59368a823061455352bf86c64afaa05c79306f22ac22b0c36d0b4a158420353cda79a1fba9b1c35b266e4d8aa04c6d90c5d158e8e88562a80b59443e287a3075e11dc6fc54038fda1c4a9f1c66b06952cae2a385490ba61754a914abf95162afc0358b2aa7bf192c22e53db897e11ec22141d58b060cfc0ea51cf867e473a25ec10f0b6212f29ecc27d036109163558244a78b00343ff4ea38dba13620eacea303aa01942cb53ad802e003c046515da2ba3f8c843831520c545768ae900d062640aa8aec31d062245729d5c4e316694e7e00b800f01114e6638e8e32a67300cc99c806ea717026c91580bb105a21929c4c1171b2e17740bf4d4d86c635329bcc3632811113e05b810702ed01e6296844f25061124ab280f700f25612956c5eb25594dbe0a6817e823f03c408f85a882eb02dc1e7817529264dba28fc5b90a3d103e2078386a6eb502c587536d95da0b2457053618032007c062534d98ae04846e75339aa1206a2994c80d0ffe1934252531d8c6e11f4039931ba95e110a988c803051648fa97ac92b25de4f5296ec5f3095e14849b552d5809e4a66016806ea51f18cc331847f0e4e1a2293fc63711c2110c4538854a493088c91ec13b01113a9604f825899db3a9467648398f8a17fc41c4115a8c2525408a817ea473078ca755203a2ba421c1859174a3ff18040a69236a3f70db495151e78b560de43d7446f89f213f423780c2a3c7489c00b81d2a3bf010c0db51dd80aa0a6c0e14f3d80b6081c047403f807e477478f803d1e79477601a80391fcd472682a907303ce40f27f0cfe1062a41e2752cea5291e09a47ce4ea584de09ac7b64ceda10633b4a474de18ce64eb26dbc423071536be1ff836f23ad368e35e82529b3715142a4878a9b2f1e8c3f74d5b867a356a6c9c02d0c6613146b7c47d088535b613c958a9ab708140e74d5786020c0c00c862103ad35361e084069a970f4c6a4c36d080d34de35a91cc9a5b4ca4966411982320d422b8c3d3259e03242b84d2b82ee05d42b696729a170f3c6814cff885e0e1a639c36d18e511c62ed847099fb166ca084af98b362be267dc79f271133e639e956899eb1afcae94cf38b564db2497c5e7125d33beb1e84d699af12c43604ccd8bce4f14a034cb58ece1e2a5dcc5e716112dce338924493d3027cab84335866a063c3fd8bb90be6054c5b987c50bfe48dc19a818f031a017465a87a3021e0fcc9c584612caa1cdc3a287050e0227a467c84d90ba605941dc923924060ecc3c382fb2c6a196456c8ee328ed32d62f385f302a61f143c88b01168a041c1e58cb51696476446b80c902ee02dc5774cb5ab361dbc94c47918e121e425dec3cb079e33ca5dcc335031e06345d7c05d16452e3e10782e897171b7426e457182ea05dc2df857096e70cd40c787f4950b1d543a484d893cf1b7429584da92f7054c1dc9490924f0f2c1e78cf48f57235ca3488b5124d1da61ad93f08e671da48e5460398ea101c28fc5bf27c6226219ac3350c0611560c887fa866b180c0c883350a3e017439987c502a62eec5e8878723b2248436288d70b7e03ac06491dd08aa2e92399c51f0f8a17cc0a985ff0a8a177c25786030a5e064419a923700ba2eec5e6873302ca47ec5d291d717322e2c08380b72c26101a399c7c50bfe15142ef84af179a12ac2f392831782526c46b88b5295202dc5cc4603866a0174548433580ba) (q (ReplayFast.packedGroup 6 0x269446b88b50dde054c21e85472aa617c42be85ad0bbe267c3e28609272123362d1837f2b5626da377c6ef13511c36386818f0ff51c36049899912c226b44d7850f02ea25c438687f3002a009c011801d066e264c3cb836911991c364b089ad135e143c31381750126266431186ed0e1a0dfc4d2895506ea23324c2c19112cd25f64b989f11d6627924aac5070bca15ac2b9860527024c32304c609136d245e2d09391116a28ba304c6f5132105d64b6933302ea024c512833514d90dfe3e285ff087a151c0a993b882eb25b40c68a4d12c225b4536898b0b4a06440c19467147a26cc46b810101921a444fb409382ea024c304837f02ea29b44b0814b122e262c42383db13ed245e21c906b12aa4bd452f437f92c205d45368a7101260dfc304c18513650dfe28785e7071a18249e488d714ea03245678a0b06fe262c48b89f692ab142c4b68eb3148908e621c897f12fa26142828777088247120bac955251a261c0ba814b13da42f49a9883f111a04845258a5713a208e44f749ed93da4a3602e817493db05d4090928d13da5202946c17512aa261c94693c713dd4a364aa89871082239c3bc83750f5948363bb8a6286ff18ac013837f07de0c1c93a50bd87b627ba4a0c507128255644d2417582ea25560c7809282eb05d44aa896112e216ac4a09559135a48344d24fefa24a0a4485e4a8b843e57a24aac96102ea26b44d7850f0b4659e2466c9af0b46179c30288db11ce10e4a3f931f119a1dbc4cf8945135105d60c2809392aa024c0ba8a8b135a060c4b34a8b824227b64b38a5114952556049817500ba1ef41c68439253a1dbc3bb89451352060c54549458b5a517a378c5b12a61024e4aa8a6d12c205d46168a5f23b2235c967809314ea1efc1e394ab13ed024e4aa8a6d12c205d4378898b185a297c8ec88d70192024c4d98d4d1302282a378cc2d14be16c43788a711d6625b2378ca6d0a1e4f5446b92cf0de229d4a9f8a0b128a06044d94945878227b2445c9ad0242292a0bac7fb02ea290c9728a4482eb222c4a289610bca12b428589551fde4a340ba9333830626ca0bac14b02ea27da946c5a1241b4ccca334fef911625144b085a128ce2364958967512d93f7e08b936e928b25844458fdf12ba25844458fdf12c2142c2d0895514ae251417b88e3114248344a54fdf8a16179ca4c88d92562556499e8a4c91173f7c4458a4a9d4714bc7514fdf9fbe259a7f0c547087616bca984fdf94da04840c189ac92ab255451b8183133a017451e4c2d8b5a554a5c5c3f72711295e2f98439087a2e2a52ac59b1859294e7f78fdf061e0c4c7f04a51887210f42f9954e945f235ca334a1582c64a32445d55912cd1bc61e386f0872320f450a84070ada501c46b88d911160e4250ac5e70f7a0f140a58c75255e20fc4468391a5620e4418792e08de31efc37887de93db052c9e849a7887210f42f984d493030fdc011801d022e59ea447c3c1111d25864b08a572cee260452985a5280e236495887b70bce4cec52a4961934e59dc4c08961145e29541bc8a530b4a501c47188a114a227b450a4a51acee26043e290790be259a452849eda91e27b24d3ca5514a601744d3567b830603149b7567794a6295402e8181134d59ce3db8920a0f318040ac92369fdf3f7c7f7830d062241e28efc22123bd4fae078810506be4faa4b0c19112c112262d084888dff3ce47ad82651f211bf61db83a88c231bf430886feacd709f40d9458d8b1a161c0b48161252956e636d95b8acc32254433564d8f461fe23fec6a90ff9591e31a847d1dd532d632b8cb4ac8b05ecaf65643843a5722a56c6ab29594f3e37386af0dc6185432892f90e214bd62f392f5279d351e9ea88db11ce351ab1fc27f295d3dae7b58f3904ba3d6aa14d4070ad632fa8e8d42907613b6676c91d1011158f60ee9120a597573c965400b801602a2918c36d246158eea32941e9bc30d6ca1c46eb8dd63782443c107110d42b681e8311215958de3ce83029adf00cc6b7563187de0d52b17d0b903e6428a227c3e1089d58b68528fbd054e435272cc33d1cb158ae02080fc927317bc49c488785da052c44356258a4a4e6ab11c6210d4152d60d996608dcb130ca5a4685872a0c0a05cc0b9105a216a33dc63708f21c84221867b0d0905f6357873b0dc902760be809d08df11bc0635621823a00bc038482f8cba1a244788875055223823fec71d0cca138c05d86fb112a20ba04dc1990136013c3fe561f8b5e4bc2a67c75b0ff549fe0f6866308fa00cc31e927f11c21b2ca67561591aa1a22b09c25b247d3bae01e8eeaac1f096c35c560b80a2198c0f681c4ac13096c021923e825b01640968088a9a30784331805529a14c661079318aa6b010ca9a5605808a4ebab00c02d098235baaffc68b288201c2afed5d90dd157ce2608b26abe3194c26995c4abc318943744c53820a57fa59ecdd700ba314c0c18b3caba71ef449055cf87a615baae6d57908b1571e2d68090a66304442cb4d6981f216bc0a14d638b76524a60dc3a52661100e15f840295ff2bfc6b18183183601746b455b1a5c2248c49580c925de4abcad7c56d280d51a60a58846a84f509c46c434d8346067c1a64d6f8c6e35ba90fc1590f8a0fd41d748fd90ea498490f861111f93a660198e989e3b074472c8f1c8de71bcca3492e2ab47) (ReplayFast.packedGroup 6 0x16641df8ddb1a66102444f92ef2ad534ce02e8d331679376e2f3935511c622842048b22813b13e404e89e49b2b354c068949b08321fd43fd87e70fda12bc3ad809d0f21355e3278d9a8b4f03445a8817b083203446ab8ddb166e3654ad18c1918ae169c61d4e738c2a185c3874d579aae0fcc20c87f49b2b36546e24e5f89863a1a6edc17b01a2560420c95790325355e0bd841901a20ae41df80b515522c7cacb8b0e9aa710643fd817b01a2171ca4d875b0e8a4e6c6ab8d529b2b568c6224d578be217cc6ab8d95167601745514d95954e3b8c52a4d578be62cc459395a31541354e2f98b371552568c5a84d478a8a56fa699cc3519a630e259ecd911b2a01746194a39a7364ad425b95ec93f314445a849f7a5b22a9a4f8c7790f02378a4f7c5b1010e4ad24f5c47b2be527962fe858509e6177a4f1cb3d1bb5278604f80c292fb3e344be8f9093b317cc26d49bba02e397c7f1831920552646a75920292fb12fc7c5497388321fea4a5c5d70b8a05b249bc4192c391ff6185915a87471ab415494f324f6090a1d0c3a307411cbe02a82b5012e1ff2334c79f0cd11bce1a18d568dc33dac370905504be4122370c26904c6434a340c159277d061e1e986f282e305c404081870a52252a0c3c681030e252a340c171146e27e44f78081087610f427c86ed0d01188e2f386228d03179c4fb86238b464b449a7418793ee27bc0b88a3713f2179c040843d087613e4376871908724d3c49b92ef289a25f497c851113d505c64f88081087a189c21d862313de252c4dd89e302e21c3c51f89f909f202d40608527132227942b894e882e326ec4f1894b0c36189c4f889ef010210f421d817113220304980850109f6279437685030a46351c2d0949913d61b8446c88db11ba22cc9589315121650ec397873113c205640c383f51aa605fc4b98d3308fa03fc200812482e3252c040843902e24be44f541718c36189c4f889ef129626ec4f1817113ca145ca4c88dd1216236495888d70192020421e843b097650ec36386e113c228e44ec85010dda1a044fb4d538d8e45f24ecc081016a13c4b2b833713b128e60408439087a10ec27d84f923861bb4066872f08fa3c4a0b8c5e7010210e421e852719aa54ec05a89730202513446b80c925f205c44f585bf0d8e2ee24ddc191129525a60c280c28d0327c434089bb010210e43978731147219e44b4941b13c9351e040843d087659c429189f10d8e27aa467c185119d25a64b482c3129534ce21c91bb087a020421d84fb19aa34cc89d8d4708fa03647864d4793ca0b0c5154d33810210f421d80dd09f534b623e84448e8f1d1ca1f491f87a6247a0eac59503a933ee157938a99d72bdc6754cc580664c7262ec05d1971314e01694fa972f027cb224b918c7a4f6a567c3cb2ad1294606b924880f3294403c4a558bca29524e8c02313a123be13c88ee8d0b0ce4342470380d23a6225ac4b50e0529c63208eea94df010c79e4a578426545a524c76326c9233e21e88ce947f553404044718ba611c225cc0432c85029605284b8946f54dc0404a2f8696187c8e641cd869a07320a8c6bb02a128961b08c52943b17bc5c84a0b8b564df2504c5a523e527b60ae95b293a300849de48cf919e02024d7c5a5267d26b61b79662935308b409d822e933b052c2f3965c93331f1c67d4987823a01c24c0c5f30be2117a4bfc96128622bea4b0c037098602b24aacd33172e4f7457f495192a2255482c81e7211925560f081db2281254686790a703e64102466d07504da3ce2402c805119a47dc0fe81fb1da123364028ec9214607fc85c4805900a23340f281e71ded23364028edf03da4482402c1e303d607a477341ef83de20148e481e303d6416a0f7c8cd2c5e07bc0fb90a8919b40f481d81fd208520160ed81e12c791bbe2838b428c57458c81a830d2319182677d8eb1061a3bb22fbcc5d15190dee7938f2f061e3c9211cc63f298d05d67a38f79056a3c620abc1570e29024e3db83e706f50206049823902ea06440408966812717dc51b85f7012608e40ba812114960dfc53783d324ed024e0498a1d0bef05d402e8239812617dc11c8a1c8bef18240c282390c1205d446689870b56258451b83790dde28243cb85f70c56297407893f48c5710e42f8856720f21dbc3e293131a5a29ba2fbc987141204143cb8a3706f216ac2fb84390c56186c075878527ee29744a283870ef2290c49e8e7310091bbe3048023003a1bba11cc609030a08e24a0c797020a232a11cc609012608e40c18950919b060430447e183062a9a11cc2390fe91c3637a83d10fc11bbe38689b884731f1483c85f106fe18ac0ba861b0f061f1483c85e10b464d544c088db11ce258421c843b03021bbc28388cd0b06165498187fb0dda1d0c39e965b093e08e451f8cc5140123361fa8159004600740bf870d83060312377ca0312fe4f5c524460982ea009c00a801d00461bbc4c986090e1a25844d685a3087241ac4a08d4713511bbe304870d135a05d44b088cd133a25544b08093133226b43868609119a1bbc011801d08c20cdc1f9953f1fc2032c4c887450b6255cc4cf850b237a3f6414f914492ab26dc3c9843920d625041b789a90bc61df49ac48cd831e1822377c43920d6354a304c96102ea024c4cc870d135a25c42f385a31282181446d88e7119a)))) (q (q (ReplayFast.packedGroup 6 0x5b22a3ce17020638841098e45042e3afc725854f0a8e15142bcc18d154d151e2c2857b026a19e42528def1c9611f42e985450b8a2afc06e8e011c9a135c2608db8842704d46f78e17005e040c71085450b1215ec1ac811d0286084c0ec8203043638ec72780510cc618d43d494111c96499c23995fe842704d46f7811d020638842a28ebf1c96153c5bd81e9040238ec9da8e4e826b040c7108219026a59640818e21042309f47234135820638842eb85c50422385c09a8e450206388410c85452a6a544475f86150cae393c7258e550a9e1ea465581eb2a0638ea09ac1031c4241840818e21026a175c2e2821184fa05b209ac0430a8a152c09a80fc820715142a58e851c8a040c1088ee71c2d0846108803b0426393c31c81031d0a391409d85470446035c215809108e615e471d81e10cc63cbc42888d50d121c6417445798206035c7428e450276088c21585d70b1254040c9833d02fd151e18e8e550d0a06942a344d58cc64772108c31d1caa1a140d282110a8e3a14722810302760694342857900ae084c2bd822308564e7c04880c524160ba2108ce851c8a040c18e8e5500ae00ec2a28045272611cc52882131c9e18e40818e851c8a39040f98f2f10a2135446a8e3b29c2084445c4579819e151e6ab828889e30114b3344d58426393c081804510a2235434281a50a8a390426a845d08e6125420f872d1c9913563288288883f18e40f086630d11084e1098e170f120c7472a4213820615147428eeb1c89040e2e985850b8a15ec6f78213083e39342a381030c8e192c72884d51c96128425f847b164d040e1098def09e2077c71d866b033e107c0818e411d0a39141128f250e9a1d0459544f18a8e107c7268def09e2384c02785850ba613ec0818e411d0a3914109822500623cbc55e8ac1109e142c8e045479bde13c4709804f0062151c23985792a163cba2bcc213083e1a140818e4105ba3a1472282251e49151e34281031c820b747428e45042614fe11286a289e3040c72080d109e1146e0248e3489e337bc10981031c82489471d81df09e200c47978851101e213c455841f1c9a3a1472282250d0a096c2ea85d30a92151c2a2858505d21d343a08e511ca613e4360863f17224e64ac983231c9612ec95544f182063c4c720441f820639047428e450856084c0818e410eb23a14722822505d2040c06e8e408427393c7428e451bde00c40818e410c7207e4797884f1032214446a82131c9a1a140d284f11e660a3420f94ce89e3084c726806f009e01447098e3b01aa082c2168ec2842711fc037804f00a2384c71d820b0696532c32d8e530e421a22081cdef00621a1412d8e851c8a07c4797884910a2212c43a88d510da084c72681031ca61c9428e82cf1c760a847248a571c9e18e423f94e0820737bc1098e4d006207c4797884b10da214446a884f117e2064342825b1d0a39146f5853f09e2393c31c872d08fe146c344868d05a63ac403780730b4a198c330865f1c26040c71d88cb271a2444418833b23ce516418a8e4289e337bc1098e4d006207c4797884f1032151433384f11dbe067c0098e3b00a201bc239847b27be392a278c2b90d0a069414442139bde00c40f88f2f109621b44278819109221d415c821308e63cf4727857909e2384c027806d0e7e1a7c71d473f82361a1412d8e851c8a0a6c0df82cb064e0ffc1c344f19bde0ae41098f3d1c9e15e439f847309e2034c29d45799bde0ae41098f3d1c9e11cc2bc8e52842737bc01881f11e5e213c40c82b90d0a3a1472281a51d62384c144806f00a238ec7b58e4f0c8e1d2c1098fd98cd61a727bcc05100dd3dae720868504b6069470082892612394c39194be9e7b1a140d28f33051122e6a658e528d3f1cfc7428e4504261a8a2bcc03103e23cbc425886d109221d4342825b1d0a391428e8e3b042619ac2bc8e510e3e0b3c151834b1c2515e6323874b0d3d147614e96528a3707c401886390e5a11fc75886890d1a146c03780730a3a1974330865f0b5612b40818579117213aa799c54508e611f472584cf10153cbe342825b1d7a190c31c8e550f12393a792cdef0b0a15ec0fc81df1c9e38ec351866b2c921282786c5451dd7152c773c1352c551a167868e471d0a39147758f250baa15242c387fb0fea1d143f786851dcd3c967758f139d0a10ac72247898a92151432487889e1b39542a287869dd7151477587871ca93bae7208eeb04d23802775c5450f021de46724ee78626390a76fc5490a8e191c9e14ed18e761abc3884ec981aa3b0a759c3f50fe93ac6027806e8d0f18343434e99841a53fa742c3171d0a391a743c12f01f938d62e985450b8a38d2742c1651c2d38d69c784589bb715ec9ab43ab88860eac28c4d958bde136a37dc66529ba272c37d4d5389c634cea6e885b105a02ea51cc47b09822aec34c8b2693df096c13084d31e4125ce8988f6d04ce435249bd6272a72097c87847ebac4e448a12ec25d04d209b412f904e84bb169c7a0825d1ec9169e130826b1e6513ce134826d1c69106632e803103f211fca258ebc813b05ec06884190326526c04e893702f6034420c94cf0b6227bc8f78a38896f1d6c29e40c3898a3a1204ec4190fea05ec06895811b2a10642d381932af2354ca4d85fd05721fac3f687e712e61d6c04e85d3096e13cc061805f0b2e) (ReplayFast.packedGroup 6 0x51c4a374cef8dc233bc185830f1c853c367d683151f05392e49b8e4a9dd7014433194429dcf43fc1518fb89c0310f47004edf84be43ea74ec82d10e13a2e21d843d09f20202743d1191f0e09b48b847178d761c5a700c43b1c020202742d1351f42097c8804e5f9cbe079c0f28e9c9cbf3a3c0ff8f529caf3a4c7a381ed1ee9395688c9003061a44424b9c9731caa395c12f8f9c9caf43f472ac26d04c23d72729c29b2135390631087a52b0d380629484fa9b273904700905484bb09746c94e5184be3ffc804830f2001393e13690d09c9b39347fb90f3062a4382726ce4d1ffa0c348744e4d86360c3c7fa4e4b9ff63fcc1368f209c93437c7b3826d221924de49b825f04ce401a49bcf2304c23cb23f5c9370fd5391eb1d92f09b27364c722ce4504de4112722cf3504ca3d5a720d5471c81390e7a1825f20a13906824826120e938ee71d8e4120020c448874e41862e0c2c7ff4e3ba0aa529c7ee4e35861e389a719c26d1cad233646690549c43097c7ed4e178c2e18649ae825691d3385c474900e9c2f0c2c1868fe49c270c0c1808625003e095a700d54521a537be30a929e9923054c1d74c8d8f821d8c3f74c878ce6540a08cc1d103a61e8c08c4c8586c24caa1ecd16920f60f6418c83172342218481343d9a2d241ec185915887ab0f5463b8c7907b232121eacc8707ba0f546464c87990e0f8c64847618c761d826f5c5ef274d365636e8ea30a5e592c145926719ea3652232c51508c936e63e283b29b27097482e90dd04c63dda6a0c409112e227c675d2cf25de50a20aec2552796094c0ae85de87370e5c1cd95ba92ff09bc4bf4af795ee33ac6a083d507c230826a0cd411825363e37f826704de41226a7c25313da0952690c4f502fd33be6778d21222e0c2c82f4d2186320c3c8294cefa24e4154189910e99bf052c1e2883d080d100e1b58402824b4b1c092468187ea1a0266ec71b1c65336e31e8039088523ae38d88ea818b027c0624cc5998a0f441e98c04998b34841e78c4a997f1d143f7485380da214ca794cab902a328e40f80aa8d5b18e40fc8ebc84871ab41548242993f02640ef8263074531a60169292973b17bc3ed4b7b8bde20425bcc05111c211fc0179246957f1664a298a51a81e50542cd859f17a505cead78172930f0f54606473f8e7e3b2a492c1cb06a9244608786eb06ad0bb61768d4e91f7052cb1948e9862e4192465c37528b122e6008808c915716b4a29473f8e7e431244acc2f07863032433c5af28a520ee02381b6906333bc373474183da44ba39fc1f9207d1ca62a589248d830dac88c4635aa9232fa061c63501863a2a357c13b01211a8e15182ce8d3f09b47404143853a050a26ac1e709a91a1614c92388cc31abc5c146358982397a2a3c65d0c6a07f43d488e88657081ca8141c18822474a0a1c1e3065619940e041358d5a040c391865d10ce225437c4103852e538a038c1031c4204d48ef81031c4204d402180711c82174c2a485450a96171472781431c96380432f8e550a8e3c3410e8e171006153c72884dd098a328c0f383151c76390c19d83048a8f151c0818e210cbe39547278e450f5201c472081fd1c02050c72585d30b8a194c72884dd04da131465381ad19bd151e0818e211c8e04d432f8e551c8a010c3ff82070a8e0c3c721465f8a921514a0645558086087491e41438a8a040c7109267026a12549c28e470ba6171426d82830d7104d672380711c82040c71085d30a9215142e28def0cbe046c09a8e4f0aaa07fc1418e011ca21ca40a18e4b270a499c26d852b0a5a50345aa8aa70efa39520a1c4c5198904d60818e211c8e050c09a8e448cbf040c7108e470286391432f81358c9a1e2410f81351caa498c40695e90056380412d82831c96385c72884c5107622b441280b28cbf040c7108e471bde01c47208e4f03fe38042aa825b0506394431987290cbe392c23e8d93098a22ac48088f70c1a1a2232fc1031c42174c2a2854b0b8a4e14933804b09b603f4295852d1c2e2a3c0788aa68aab393c0818e211bde16142bd86b91c96129423e865f1aae402c72a85551c2d197e7258e0100e239042e985c51ca213741368cda8aab37bc0818e210286391435c8e4b08fa01c472081ff0a8a153cb238c9f19ba2294217820510ea363c71d82bb11c1050e70085551c9e37bc0818e211c8e0d640b28e17023a15ec2c4814300e239042a285850cbe4e1493386b9094e0a0c295852d1ca21ca4547465f80e239046f785551c9e391c0b28e17023a07ec7258cc5098a394418d8d571ca915566f781031c42391c1ac81651c2e04742bd8589028601c472081fb0aaa08247008e47020638842e985c524c620341418e4b09ba39442628b788aab0d647238547061a390a2a3c5490a96161c2c48307173a0c12109c8750a39084628e829d03ca23ea0e2c5450a96010c7434135843e06da038c1031c4208440818e2100e206cc09a8def0206388403894211c2e00bc0ec8203042e086c71d8e451c9e014433182131c9611f44c3881310ea0714193832b24fa390a109c1030d723882038c1350206388472a82130a8e07641018217043638ec7228e4f0c6a1ea42aa8e4f0cc637bc0288e4b006611f434588f111ee21d440c81c506be01c22a3c1032cb23882109c1031c42175c2e282131c8a151c727864d18d2)) (q (ReplayFast.packedGroup 6 0x19944e540af903e000e057800301651bee35486faa7ab215c9de53d183ce3b2a9e1c17b03254efe9df8f0303f645ba9dfc1ff03fa3bba773cee7052e0a547e853bd853a53629ddc65d0cca431247fc63f11fe08e29dcc47308b54e2623e9388a76b089421582e8918f00b446353af809e02ea417c47f105d4e662f987daa447488c9cc48c7a9ba231c055526d813249b40584215842a4f8a1bec72b053652cc167837d0c1932ae016809719564b52388c0bb09c21c429d3c29103854e9601888230d59124e249926aa7270184062538b8e122cca9c4c0330c6e3ac4a2094e0a70f0d042cb53818c2a074a377c6ef16711c6e38d94dea6db00b49b6537d9db655bc758537ba5aa5104344536da4a62064054800500dd4dae04b9350a49700e426093bb0165110e01c924b08854d8e26094c8a6bb096cac55359840e53ba92ed25d0a2a567a9a8c47926a14d5e059925527314d46260863729914a1631984c52ac91b9e12d86e6a4bb2ce428b8b26a2970cb49b34c3387fe4a125ffc36f2295249eb1c8c32879b2ffc49383cca0b70db482d52318b3e48c2636c14724ba31b46a5534f86de0dac65653338d7a3a92289c513166d2c6e54f8ae1016e2c6a652cca519594cb66eb81211bd135666ac81211ac90bb61768d72a38b052c8e24aab95422ab433f8aaaa65703c42cf9412a63f568c59b434f8eee0d3a98ec3c715394c4654f8b25261b0f7c582487799ea21da984c0570aa949b69368102978b2f145b6812117a548b630c922ca60b1af43e542e784b60b9a6e9c6c90d9e374a97ec6192bc14bc62d786b92c76587a5e3c6c90d9e2f1a7a0cf4106263e0a3fec7fd21054b7e36486cf1b3d4b468428f9f04c643fa90ac42f242947ce2d791f325f9485620e9168a1bf12a490a48c98f3e0bec4644925a23209a483647a58f4a2492690c2bb0819267669d90df18c5232e3008d2083930724117457786f2101c4ce889b0aee4c5446552c78dda365a95fd49312794ad6104875ca3d7072c4d44a3f810203047008a3ea09f47ac827522f85762aca4e5c1c313961be2449d2b515f90fa69d7828e86631eec3dc83e90f2a1eb43e788930c6648ba0dec1bd06614ad64478b0ea5671d0c06f45b5912e226444d88b52562239c2da84eb0ad215cc49e529f89d22d82949d38709414a3e1b2935126254a36b0d8a9ca50b0afc9b65215a7f20eba4cec407242a479a443c3c513390f5e1eb88869e2f077c78b45e986de17a293dce8b28a12dfe1ff8b7e99bb18cc66e4e459c8a169e13685a69a5b10b4b0e497f8c6e34b24b0c09712fd1d1e137896081ab03543a3525b8f4658c270fc7211c3d07562c481d4a49307b4947505d8f8a4172356c0310d59336e2628cda8cc31cdc3304b97819a2e5a5c8c0331721356e0308d5a93a3005c4e844b58a4a12d2238c5cd08e148f638287010e1202043175239805a491a91bc3f3280920be0f6882e910f1ef444351cf8772473a4a0c5ab1281258604b8960a41718e4a6852038c9e57f270fc2af1c3d47de078937a91d719744754f0b9e16129a8f9c76710cd1bee27182b50df547ae1e083c915bd474e0ac87c5137213d419b51c98a5e496a3bac7750ec1333e2568cce9ba31e8c08b83f72caa37422a9c7db0aa547161e28844a387112426c51c186da26ba8dec3d1153146ee04085291d15464e297936a9c4b38942b850bd82020db463a4ccf8a0a333a1e6d0bd079a0f246074ed98a8a3b62440c881113545f69b091ea89ef018c27b80c481eb03d4aba51658096128a8a6c4fb0101452e1b68b70a2830f3c15d94948b3b16c42ce512387a20f1c6005101872e0e641a850e98ce60d5286fc3d107a6302a5ffc3d117fd43461e883cd15b9433e56d82bb15e1358e346944100e51c361e886f50e1a358ca554e258546573a5ffc3ff079a38945ff480986c62022339c5970ce6518285ecc1f07a22ffa856c70923e11b7e05a87b11b011b5e36f86d6a1372bbc15d8ad8a10f2c4c1e18aeea0f31e8c3e283f3197d41be112820f20d31e8c1fb952e8b2b165498150619f7a4c1486a459587ea1654996505d87ea05641d9467b8cba19ea82dc35b174541469599406a09f2bcc1e18adc865f452c858832f22d1411606d84d8a0870f2c9b1504185862b7281ec6dd0eb940ee14b8392a06f409c27c502b885e3e1a813c5d90bb60eb2531ca6314c200a26e8c6972afe4b7c6cb4dcf8da65022626c573053e13aa48cd287262520261e685a5080e246495f47bf87be052c3df880894f3064455349198b6e4e923ccc14b07b624649e3414982921f84626477f86da10320a4cdcf00ba37420a3c10107a61edc6a587750efe0db444b889911362ac463a80c92b9e4ac498a856b0f32051c0a4889d15ce29e499f86a9009e00bc2415019a5de1f7280bd1b3210209bc7cd49e580c616142ef89e52b05400694285de9feb3fd406f804326213fd60ce944f01bd3fc60f788050086200a7f0c51129313be61338ef89f6742b47f84f6b898625f27b3d01920de0c448a64f3da002449c18a910e9e6f0a4414a8fb296ff26b41b6836b16fd363e8c99165061a40da37fcd8f21e21bfc13190749e6726b48eb45fd810217f491b4f2fa10e44d41348fa09c4f0c7488b4e219e3e38847ee4e159c2a389c18a8e369e5b3cdc829826d20d13c9630c96229e27) (q (ReplayFast.packedGroup 6 0x4d5446c868f1abe55cc6288b712656316a6afd35511b21a3ca2985a91bce47546af4cfd92f60cd4075957319fa316a6acc05d253e59a42748c1698bf317c0c2818f077610bca7d93710f0e0174ab9929f18cb0dd48ba4c5f831e054caab87f107da1ccc0c28a5118be2f146ac81051dca04143bc879706d23194078934c98bf06146c3935511b2236c34788e718be40ec5484c5f80ba55cc62f929f0b52305a399ca290f8a17cc4bd87db0e653b961af8ee490ef21dc12c50dfa7fe409c26b44a980fa572a17fc4a91bf200a41d682ff21bd470e2d28ccc9acf14ac8e143e5900a4fec0f743e39ace0f8c1f28c0a9acf359c63143b5876a0fb43e291fca5934cb46314d878bca178c0a44b3996922ce26accd591831350e98f8aa88f7f1efc6c38d43259236129a5c617035a4d2aa86c5e70ac91efe5d48bd50f7e2e8aa7dd4fb16a135f66c28d7d18555356a6a8101183135f60908d7caa174b9454e488997522db45d1888917a553ee5878aa911122bf2a77c04907d153a6267828ea9ab4a8c6ae4ee5a546378a0e7c1d1039e18847725317831e2a32652cca517d14a1ea039287288926be98b89aea88b1e4c50551fd8046005c007801f288940de23390369baf054c1da8dd723fa5242979d2f3198d2b463cb964107c22b4266cc51519b14a7e94f8b70a98b1d0ca6a94c529d937c63268df0a9c70c144c85445aca251122b2c5a502021594a265371a6e22ab2a6dc26d225922e600c88b8a8a72e948ea8bd8a8472d8cb348c2ea82b164498143f187e259422a0c541162d4f5e67a85dea71316043ce9452973b15145ce536388a2585a1f4d26b07d14d2e36d9542a5c744a415b8fbca59b4b34971529186ea4d2a417c721105d49b60ec9414a45f11ec9b14daf84be49b22d3c26d0b4d1b366d786cca3a700b476d514d83fe4e2238dc6330e353fd6162922e9fe3081c9eb41d58b1e0752775d14d1fe936560f68eea93df0b746ca45a793de169a72bc60123a527962c589e49c87397c72b4d8b83b23fc2634c1ed18d12de60f68b7886cf508c7214135852e04d20dec367037916de1e985b69a030aec6804ceb80ba362a48fc92319d624aa1eec3c707b916de44b891f01924b3c2dc85b72a9532c61e78cb082e74bbc9488172941f068c0d0905d141d41462f390508aa717cc2a946738b5a19caa43c25b21353f7e1fb8fde9613179c3de8b092ad54f9e95b8baaa6e32c4c95b8b00a63b0e1c36686fe9fab0e1c6d786fe8fab1ef47ea87d4a61b1ef41a752a5a54a536c4e551f7843a29bc1a9512387a6448a8ebc7b5076542e61ba8da89def3bdc5414fd5a7ce4f1a366c6cd23ad3bde1ba8b22993f3bdc8c88f8f21de41cc64f90b887bf17ac8fb434f869e3f521eec3df07b94b8e9868a9ea5034f1c6894fbb879e1b22422d2e325021a42364c6c9058e597c42285b91f75303e1e18c0ea59b0f4c98e503b8b522a9a636c3d318da16e485e4ef984b60ef276ac5850f1935862d58d6087bb0f74601479b911a40ea2fcc5f90f364dc4966493d8f6e1e4ca43893c9d2b3a5477c8ed49fab17ac7ea41258b560de40808124a9b3543468954d1986e30fc37a8c02a9932cc40358a90a6af130c9ab4ed188fe542c3564913957247c455e417d8c8e05f433389131da152fe0639571014213e28d1d00d2345529e13c8d368c3f185430f549ba6de064a9c3c33f270d1bbe3778b4e93f32cc44fc8b3aa92751446ce461f8c3e1ba27dccfb904c63ec2a3fd47f1d2d5146a2885110a0e36324bfc03312fd52060738300a34746ac780847d234551fe76b82631d7551c602187fea8df097c7cc546182f60ff25c2c5f31709453621d843d229938be7178e5b04d2381aa2fcf291f2e153c7d054599e520c347bf54519b2214146d3544f82da05340c94607893a181a9e2c2090c9a3f62830c1d1039e18549e24ee79dce41829dfd3bf225e44641008ee0a89705ec4f45449841212740218612a3c719c48f154438c2a185ca8d81d2897b010c02d93d7097a023270fd6611c3d510612d8254a8770ad435480b2a85308e4028950a90bf0a7442f851ca83708e4a2492489d8302748ce405980b23b0214ac2952c594fee02195c8a48b544c40a51b180a24a62389d3cb0e26491493991b0a47f06c491f861727f521662e48858a72b172c9ca54138be65652352c64d0d49501676b8f0504ce3a5a99ac0c7266a20429c0c1dd22e146c633784fa9ca70c648d849d18c2a394a45ec5f302da27442eb88bca16342c4a02916f03ba42028d2c00d2701403680691a508fe3bfa806c47908f63c0a7f1d00d20c60c347f1500d86160c5c8065405a80a42c2836d41321023aec100906ca827504c0fa81f71e0550564d68b7f06e22eeaa09d16f03f23bbaa02c1eb03c241b239fd4050e7d50467e78f1b04de3ec2a07c26f1f2950260e781d1002e547aa02d40503c207b475d5405a1023c0c0ef90c4a163431481f81f7216125a69e5809f12d2018c27c8185018d4a168d6907f04de3e62221c097250904f62628442825304f40948596a7f349ac5bd9266a7ef4f641c34c33958630cc590425384b6094a9fac13103254f7e08091faa66318049984111822205fa729c8c303a529c64548a70852b0a547dc82911f690a5614a8e52a7b7351c3c353d7808654824e5c93106a5231e04b88c68167) (ReplayFast.packedGroup 6 0x55aa2fed2e5170117ae6a3941c8bc31f140a985ff23a24fb20a2c80515b205142f086c70bd6060c5fe8551066a3384acc88db262a054c0c880532c0e47022f0c6c70bd6060c5fe8551066a3384acc88d90d1e17c43f041458aa216940a285e10be24d54a138540828b17ac0a9838d0dae1f140a283f3023617f44448017001e27b4abd9258911317ac0a2833707e6489ca5048058d8e1544402805d03062ff42a885eb02a605142ff83f30f8a5284b3485410a8a17c490d48058bd60514363855112862b6c63588048fc316a42a047cd81d60fb22f5c5eb00a61f843e6819115991f862f593b300a51f362a885a5280e235c06493c703222b222f5c5eb282e15423dfd2d7280d17ae2f583c5196117ae2f583c30f7e060c5f647bf8bd60f0c56445eb97e2060c5664145828a1f8408d81930fc217ac0a287bf00a615446a68acc8f7f05342f587bf0bfe15442d287c5243e4f2c6a388888bd72b2c0a2c7e1028a17ac65e87cd03062fba3e6cc7300a517ae0a287e100a615440a9818317de17ac2a085f106da1f320a2c5510b4a4fac0a246d7834606844e487c5076105162a085f10fc2014c2a885a50dae4de4075816d028a054c0a688b30796211a459c7e100a615446a68bf08daf1b5c2a847bf8fc2014c3638cc30f7e0d8c2a885a50d8e4fc4451c18317f922269f585408fc31f840c893b3159606442a888fb1599201602e8a968fc34ecc2a885a5280e236434785a90a8217c40a9805d19820d7c3e6d60713a51efe3638ada8f5716dc1e984068d8f1b1c3df87ab152d1efe2a8805d15b21eae2a887bf0b4a064402987ab0d8e179c49e8bfa8f7f1b1c3d5818d16b91eae2a8805d0f5606345c347ab8322014c2a885b71a951cce1b68a088daf4c5446d94068d8f060c363818114f51b1e0c2805315b215442d285e712791ae62758bf48cff166c2f1935511b64c5491845eba5fe15462f58bf90aa24ec22f5c18315a915462a88ce68adf179c66f455394621fd22a8d3231971150667185410fc22fda2a0c05d19c9118e231850b0b4204043d594988a2b317465d448f891e12642cb45139faa4c72263cfc11f9a1ea47e944b79ae657dc61d448781ba12da242c5412925119661a805d1b410fbe79d9083098641fa1f3c81f0e8d0f8e04f93cb241e177a1ddc6b92c2d0ed61d2848486ff1ae4723437180d615921b4c52f20790d3621c92f90101024e0c8809285f349745968513169d04f631e813c85b708cc40642d58b5e2034a3295c92c3d03eeafa8930812703ec0498185155903fe1f58c9081f703ec0498b5081f703ec07f809316b2179c9e48b13066a2cec1b483eb0f6e51341dd8bb90d8e2d5416d8aef0bce513446b80c907ce22742b780b505464b8a07fc0fb0126179ca2688d90d1e235c064842f06d20fbc3f887a312da2d542d48aa701fe2b1423b82d516264f1c57742d58be210bc1f7834d076a561466340ff8bce513446c868f0b522a9c95888b302360dc44e9856501d65324941925724a22cec21f876f19b103ee049818f1521024e0c280fb0126350a07dc5a3280e236c473805d07c6024c0c28d43030a179c02e85a3280e236495880fb267a2a7207dc5a3280e2364347805d06d21fc42ff8093031e06141ff81530f8a0cdc3768a7701f6351c25585a3280e237448588d91166179c59c8aa30a2a1b1c23287792b52131c6658aaa81f72a8c6b08aa6812703ec0c28aa901fe03ec17c810105aa4b745a98aeb01262d0216ac7f301ff0be41b480ff085e0fbc1a683bb0fe203ec16a8b4f165a19fc1ba877918ca47a48b742d5a58232cc16a42f981f64c5a16ac5450f4617fc2f992c108924a0c9f9815f096637ac2ef87c128a903fe07d818f030a03fc115cb6d2522315a07fc36901f603fc0c78a5107762a345878aa70f7a08ac41f93c715d508ae3bb85eb0be61a3c95882d481ff10bc1f7834d031e0eecaab897b066e0dfc21882fb05f203f40208047051e1b5c338866724b608ac40280ff2bba2df49518ca881f703ec2d1940711b6239c02e83e3830a0f8a1f6d31511ce33ca1f1c3e3288a2aba07dc05d06d20fb407d81852a1503ee2a283bb0fe20fbc2ff842f02a6555c3e283b5294225ec19b837f049603ec2a9861517190fb602e818f030a121c2d1940711b21a3c2f3897b01d60fb2243d2e50aa10b5624382d48aa301740c78185284630a2243c5510f9a03ac21f86c311a10fb616a87792b522daa1f1c18f07bf061453b4369830a0da21ebc8a329210da61b48b5106d22c040c7836907be0f5c1f1835f0776485458988fb130d0f8e5d293e716e10f5e54885a5183a501c46d9315160217c41af92f286d306143998afd0e660fb444483d718c60f8c2d58369090d0f5e444873307da063ca00891b0f7e0da41eb491b824216ac1b496412b6a246c91a8dd691134c5c399c5a307da13a45b0805d250e307a1f6cc5b15fa316c55487f1031e316c44481050b560da4a7d812102a6555c1f682eb0e662b446924889978a22240a995570fe20fb43994c5b89d2017454d4b61831e01745b048a38dba4e521efcc5f030a063c5288c5b07be35946f193dd17a50f7e0c78a51030a317c62d94011146315c1ef8b6c9147500467e8a0b06ea4a4447394d51146379267ecba32b6a2f5262dcd590bce4d5446c868f18b633f49b84c5b8bce)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x27542bc8982877306740d1841b07e20ee220dc1a103460efc1e98a61144e24840a991d686530a1c20d83d306520174539432983460674143842700ba0ca220dc1a3033a0a1c213927707e20ee4194c32914410fc62db92bb080e0f563b7835914a50ee693b8a7286530f540d181a102a636e41f983290772014c14381cd0c52067430e83350dd2144a1eac5f10c5a219a197c16506530f54194828708360fc40c0828706520f54075843925ca26242d2836d280e238c450964f065d10e64bb85a5280e236c1f68a20883703ac0ce81a3084e1b1420b8a1713a603e44bb43f18836265a1eac62d033a18740d1878522b90ca614383292ca20efc0d0819d08790ca6b3287b507aa59441df8329136a0fc4506835b065226d4203889f03024bbc3ee898c865310e4490836d0652298407c898c81030aec05b8081081110f648f85e715ce350436182b904a910ee4cb805d144110e62f380250026008400d840725b2226444f883d14c64ac44ea85bf0fa256744c6442d87b2275a213c56f06b222243b794eb08470594529441ba5ca26c220bc36f1441104e0c0898c869b289c1ec89fa850f068c0d08287069a104c4d5905d14360f64503888f14d1104e0d081a3082e286c0a987c507660efc2094417878a104e93b8a6887b31e8c0cf81a307ee045c1ab43d58f8a59921a6c1cd14690cbe0b28264865306740d18fe2850f07343fa42658342067494b841a84ab0a1c82b8052839b073431482550846187431684270126014c0d0819d03461fc437187851b2640541879476839b0054314802504aa108c00980210c3a18b420981cd084e024c0ce819f03460edc13286e30e9208b46c589c1137e0f5464289bc84cb0954213809300a606840ce825c84ab024c02981a10346105c314819d0c3a10ec1948255069a418c13288792af90ca600a81a103460ea43168629033a00940098021033e187421c842d07b207344fd8329065d10ee0d0819d0126106ea128052882f024c029862d034206740d1841b20ae105ca2a8990887306840d183a9033e45648718eb5215d0d3612a81a103460ea40ce838f085a0f6212ac1a1033a068c871904b061610b4875418ba476368c2f5825082e3226c98a8897259e03249a99369267d030630a94628103225c44f80c925de56bc0bb4027802a06849f04023a8da0a2a00ec3b900a5005600e8967004e00542f891ff0f6a2f6c0114027803a005421c906b0182064a00ec015185a05c48dd86ed0876020421e9671147e009c01186b900ba267c4db86230a220072013c02702e303043fd402781024b7401340c1930a008c00a843920d60614060805d12e1030600a85f1004610e406088db19661f342b340c1aad6008a013c015010210e421e86270c3617bc26b4023804628f40c8896c804700542f884391966159c0758a6d20d6262c1b689d31366060c4b64015810210f40c580c104aa005451e8a33145a1ddc52a8a2b069a243c3fa4015802a05c200eca4d00ba269200ac34d08ea0954060801502921ddc2d18081280e1b5c46b88d914064b3c95885fd2c36293c48e8a12802b0d3406084750b46179c040843d0a423a2cb1285030c0a235c96785fd002a548c06085e70b463a2c281860511b6239c46c92b12c324c4c00e8a5514320cdc502401d94220cdc5004015818200540138023003a298c9068a55148d17f61e8924c8a43062c2a9808088eb062c3fd80c114be166c12a8a4d010210f4a0388d7259e11d4b128a452a46295223ac0810dda1c2453a87b707a21f7a12ac081069a148412a89a6869b062c3fd40c194ba03044b3425583161fd43a78a36818329b4040843d069a1ae452580c126023804521847514c9062e12a85fd069a062c35c45fd92ce095604982550046189c30d86e30862180a12ac1910126186c040843d0c4e008c3f0962504aa1b1c37485fc8fc31b1c4ac896d154e334c4ae45fd8e8a17f2363c0810a42233a35cc88b14d9180e12a85fd8126014c00a861b24de09722b9c2e92261135eaa884d70a421b8a145c9730516014a2a8d05320be0c547ee45418f022952146c28d28f6014a28ac515180234141e98cf68a2b14541e78e3c8a2b30c41e88c20877b0f1460740538fc2014a0a2c3cb0c05014e0a28053077a014c2a885150bfa2e1a28ac55100a6061428a8cc900ba2fc228ac1850aa21694a0388d701924b945fd93c70a29014e35c8145076e064c35c8805114605141db805306da15442d2940711c62284206840711b6239c46c868f11ae22d43e2860102de054c1c685a90a82351c255909b0d8e282c150829f058615cc56b84eb15a613a448e8aca8d8f0db42a885a5280e238c450840d0d8e426c4e389c50661228e35c8a7a900b1ae42a88145076e014c3638b890b4a0db4a0388e31142433c206433186da1694a0388e31142101c46d88e711b24ac42f38a0b0ef24cec27483308d731b1c40288b3114605142a885a5280e238c45083b700a60db420383bf081a236c47388d90d1e235c45a81530bfe1f142d485411a8e12ac0c18bfb14161e3c2b993a117da1bb42a9829f0d7122ce402818316b920160a283b70aa201742f38053100a513447188a106da4d142034805900a1542444c5e72b6105163f0814514f615440c18b5d100b01745c347e1831a060454b855100ba2b6236bc5a31232) (ReplayFast.packedGroup 6 0x1f149b989831b7101d62d185e7280e1de446c88db20a256a495888e70f761ee407687cf14161eb40cd86330f2a01d251ac3f50fce4f5a519c6330cc607b43444a31aade46c2517d137214e0a9486c4a2da27642ac15290dc945739248a482671ef5289e326875c8cfb18dc23c865d0cf9288631b847d1b29219e510886716dd288622a805d17ad219e0c18a8e89df152c9b084ef10cd1ac66cf8b491b69096e12d86b08047096c01141cd84b607322c7c25b0b1d062e12d818a943b096c6fd4a1b84b64bf22f0c25b0bc10f8e12d83e2876b096ca5a436984b60ed2029c36900a50eee12d83ba802b0054029437f84b60dfa50cd4ef00a5279e4f3805285ff0bfc0294a17a696014a1ebc3d700a5284ea1680529423464c0294a0fa9d2014a049c09300a50fa61f480528c3f096c30f48b19162014a506c25b2aa905f612d817c8e27096c3894a0984b6478a503c25b247d281612d94429407096ca874a0184b6502245ec25b117925a612d896893f7096c91649f384b64bc2093c25b024d27be12d8e1693db096c5d0415d84b605724eec9ef00a5275e12d8e128737096c1cd49d584b6353a4e5c25b25ed198612d86609063096c41849c984b628ba4e3c25b2b6d1f7e3ef8052938b096cb2c49c384b6498a4e0c25b1a6d26fe7518052937b096caf849b784b6480a4dac25b295d06ce12d81b29367096c97549b184b654224d6c25b1b4526ae96e8052934f096c9e549a5ac96014a4cfc25b1439266e12d941e932f096c5c1499384b64ff24c7d34100a525ee4bd8052931b331c029498b84b6486a4c4c25b2015241612d8904930f096ca88498584b651ca4c1c25b24e525de12d922692eb525c029497384b651b24b8c25b2acd25b612d942092cf096c9af495d84b631aa484c25b1211134e12d84d292b3096c8e6494384b63afa476c8ed00a524e612d923a9267096c910460b84b6182a17ac25b05e924c612d927c924f096c90742838506014a13fc27f00a506ae0d58052923f096c93742818502014a13ec27d00a509ee13d805284f309e4029427784ee014a139c27300a509d613a80528497092c029424d849a014a0d8c25b036106d612d81b485c7096c17142e584b60b92128c25b04a11b5636a805285bb0b7402942d985b2014a36ec6dd00a51ba612d86e884af096c12b428f851e014a144c28900a506b60d680528db71b6c0294285850a014a16bc2d700a50926124805288ab11545a7491b8fda3f1a48cc1470fa11ac62f994130a4612bc48c86b1106124662f994130a461f6c9e78ed491f70f1499b92ae91a312cc01448cfa28a401418e905891670a6493f48a3a2e21ea48d9434d9d0a24cca2f825f1ff2153c87b432f9266517c1369029234e153c8dc4023a47e008a07dc34d065d005600a80fa85ff005417f488b802a4a9243cc0151395219e00a933082230054088483d802a3742402c0152cdd1f8600a8dce8cd3005433447df802a56e2377c015246d0c8e00a83228dc70054a4e46c7802a24e20a7c015029d1b1600a96348d7300545c6462f802a55fa316c0152b0918a600a89308c4f00549874623802a4c1a30ec01524b1186e00a92068c0b00543174029802a00a2301c7ed1ce517ae19494748b4f53b43ae437398ae04846f1435d86ba0dcc6a8458fa44e0a322bcce5320fd15be00a858f0b12017c6fc921900510f761ee8d15187d144e4d68b7f193510f621e8e2b1cea0c4c731443d887a38d471b443d86160c6473542879c9a0a1c29041cd8dc200840e6831b0632472c289843d1fb915b62f794550acd15ae870904906223fda23acf131c761b84185830d08e90a1e18d8315050d1486728837a8a27472c1828ff71ffa004418c958b1fb51426662892689e700c40ef942889af0c6c71044759fb610f612f8f1e885b10b421c830d0b4e3fca21cce4f1eb110b649b826104ce0c347b4442788fa31a220bc7eb084e0c3420b4413882610b48a98315232910b6209831b061a459a213d1151f06097c873441b853231a220bc9371ff5104e81c9013061e40821f8cf2d222a09a47c14329865209bc8a4826906510f5618c831d20410f061078fd887733f6c7f582671e3d0d9e71184f31bfd0d36134826f22920c4c88a432f86523d04189826b1ed10ca67d6826b1ef50a1ea3c910e839b33bc78941a38dde14240d1850f166d068e2848b34833f425c1368f44804b435c7b0402186ce50cc82f40138026073451d81cd00260a1c02e92e51336283c3fa4013865e004a00dc5e70b4624f2009c2870652004c00d83bf00424d0c1e889f2804326d40a68181131a1694010877914e500860d081a3199a41448eb8a268037004c14385e7033a068c9e0801b0ad600843db92b907aa2ac2010c0130652104c4da401b8bce18b40ce819f03464d54a4a88e305722284203835906d6294c3b79365257208b44e1401386520a1c1a6801325ca26c41ec818125ca006c1b689888037101c3df88970ada15ac2d2888523ca25d2009c28706520094009802100360ee44cb841b07e6264c27489b087730a1c194834d0342068c82e8417080e227c0c092ef0fba25da1a6c7d9077e106c1dc8997069a0f244ee43b987820f0c216898e86530a1c316819d0c3a068c21383290f16294c1ac83b907e20efc1e789dd083706840d181531b710fc696c8407113e)) (q (ReplayFast.packedGroup 6 0x4bbc450956b112a1f423efcc3d25ca3082359c19328aa1e1c3b786c301be11c40508c8d0d661d241df945b0ac616fcac687d1187a2c2461047d197fe101a2dfcc3b18c230ac0d385bd8bda31ba2b1c081167a158c6d88121034d158e02e85a1199a35d22a8c093003a06340b8855101022eba2a8d50b1559142e5218a9482ab024c0b8850b0a22141c594413f933a004c04982830fea4b4c3ef8a5304f604fc82e815503020e1c1c5811707ee072c720413f8506267400980930fea4b4c3ef86db0daa189c402828114a61b74361801d0aa204fc1df833d0ac604ecacd818d07020d643a487b10cee23e4236840313ee534a2b1c16914a60d641c5869326ee08bc2bf846d08d201a444d85630a2e16f408fc11f28a211922dec081080e55ccac6413f8bfe1fbc3a787490baa1764a4f813f031a0e2c9bb81cb0b260d5a09fc193081204fc23489108aa30fe457b85bc862315441888fff06264022188c3111c4d16f62df85bc823f2edc08f8daa8f631ec44a8889b0fa1208e4118ebc948b0cec0e74a4381022ada51dcc3314172acc1618ab693e33ae4755831d1df5274e11681ef0f6126ce80d8f27203e4dac7d749af8ec651524cec0930ff525e689290d30552428a490d1c7063a40ca48cd43100051f4611787d091f723ec7f49091063641c247dc8fb206a0c6480e48fb862e0c748c648ab8be20c0497680111759226e09d80d90325220679f904d20b24234847809902691f4647c87b08bc7178c4d746c98d922d923d8c4030f62020464b92f5191d1ec65f392f517bd1da606981928d9330844628c388cff2f9c5ef88c516b518d63d183568b7f16fc844831520c916fe18e915e8b7b403c7f283132059145e28b909120ce0c547f445178a2e458c18890348a2f0c4c18e90108a1716f436e850b165e143c594450b8a2e142c5a145bd966a142c5934409a7b2064a201cbe9010232621c8cc7b156602040c18bdc84b731540408da6834f313c0408d9c82e32aa40408b1e828f3a9c75b410fa1de463c1338f8e8103043c040814b078a1ef42f38390821f02041e29277021e02046398bd2821f06345a840818812043c9a780810812051c2df810f02a6007412d85bd195a069c0b88de907e60ca469c82eb079e100c440832082e3051c00e8409021e16f465682c5010216fc1e987b702e210122dfc76f2b3627c22dec409010206342dcd32315d50ca619b87a3141636e2087c147003a020412d810f07fe0e042dc83370f461fec39b874522020ca41b787ea8653096c0a385b907fe0cdc2a986ed003a102469c8ddd079e0aec19445b987fe1fd2204c081028e102400e82bb031a0174577459b8086266a204c14704b602041ff92290fea0cdc48e86ed00ba10240c68aee881301741e78329031a2d12194c0b70812558c44b85bd019222d4ae0869084b70ca412d87b104b601745804147810206340a3805d16250ca60c6808082e3225c44c80c9259e4ac49628634828f02040c68b0e81031da40a3817106521b241e7808100ba34d2194c08102e201745e8408182e200742cd85e3228259cc33f8081173505c612d81711746357482d8cf1020203c42cf801d05764bea0b8c17108aa0074194810106da580c44d931524623eec698432982e2115400e82c7179e2e5467483cf2b1105c619487d102de26740b88bcf265e2f4a0b8c36d217a101c2dc85bf113205c495880f114b6296448c47d197aa4f7c6f24329866e41e439b89f10f0e05bc1ff8193003a0ca4a3a960f2c2e2f1408091fb0f570dcc0a441478ed205bc1ff80130a8a1eac91488ab028e0efc1e78d3b0bfe0cdc0a985f1239e1cdc69c8db902420bec692819326c61b120a3c769115648a43d581470f5649dc5e94147802604041b690bd080e16e42df889911364ac498a92770fa229ac533876f028e00742f889992bde37a4a1786c50b323754228966d024522ae3d5825b0f632f2c93b8d648f5722ac3d8805d06da1b241e787ab1a7d22ae3d887dd11ae22d41b689d301d6017436483cf077e15142ff87c524522ef419b891d0dda1c04697801d02a617c46a3815d09560ecc27282fb1156347a3d8c3ff0fea02061ff805d003a096c5d283370aa62e645e683cf01011e4694a86510dd11da63b48d852bf649da3b4c05d1756342c364c5a502020db49f7425b84b600743b489630f221b244ef8baa8d931e443b4896304b600741ad83cb25b2360c1e581070d9231d23c8c35b020e0f2c6384769a56e096c00e946b1b091b262dc8978889f269c9cb425b84b624843c8896306b6277c3d5818d17b1096e1ff8ef90f220f2c1ad8407112e0324b2b80b5020e1da42d0825b12c61b247df83351b9a113c69446c98f6242b47df8dbe84b724843c8896306b6041c1e588fb0d9234f40a982bb2872377c7df825b1bb11b2608383cb0d9123ee490879112c60d6c08389b31a7a362415d88fa93670b1c4ef91c5031a2eaa4bcd59b0ede0512490c9b30f2225e482185bf0b72041c1ad8145124228ea4d9c79112c6277c54849798f22258ca434791a8d61e444bc8de88f2351ac1ad810707961e447df8dd48f230f2c08386c908aa0ffc4d98ef902a651ac2f987911bba34e415d8de0947f06b416c828893573be44d54a3da032227a51dd59d154d28de3b7959b2ae5282e087927506ae0e0450447959372) (ReplayFast.packedGroup 6 0x233c8b44921a2e207ac8634919a3663c1410091708a6f3ee478d450d8a6e143494243a1934e0e84474c9a7135a48cc1284811941a4c2a3e4d6130362004478a44af824e003c6b644ad90221f24257413f895a141c1e780b7027e05dc695857513b5233e3d4919a917717945a6467d8e4219f2194c3f306511e561fb879486d30e9c1b448b985b2285a459d48d04a922060198a20908707ac8a5405385ba014a417c2091be10f661ec895c8ad71dac2b5480b84ba0a2239dc9b7011d0a16a128284897b25a4049417d8e7605f20e5c1cb09791f56383846c8f630f4c8de478585720a3e676828e8ec750943a8828c8de70a2c4c494248de326fc93389a48d8f1b7426c467789b624e4a3d457d8ec61e122b5c3a7260915a602b80268a27125c45c927a89e306ac14744af895e1b64371446d88da1a4c9bb442d9f123bc48bc89eb22ed10863298a26882f247c9ae8a268823027c4c9897087670144923851c87370eccb078787073610a4216439bac1e25b43c395330afa17c483586572746576462c95d11b3610841d983591336010c007800d033a577c1cd841709e226dc2088ef902a623243638568884310844cd800f0ced10b683586cc88431b0c1d9896d0cae574421643b39336003caec9441084231643b387651df2144c2b5816107660e1c1f987f48d67238442d881900a211f40374687a156109c8a344218842144e4cd800f0a261fac33bd5d9288116fe7028e331ce115aeb07906b0f0d144e2b5851313e61e1a2b5c16102d2316450d87651aae1f6c3b184f11336010c007800d0cc210a43fa8ef9260615a60c980cb27d1144e2f989b6804b09840cf80251ebe3d8c4598e9089e357644cb44b7843a5822207cd751ae601746104391a4da144a189cef706de2a42180c9c101bd0a0e40a8281903e474a13dc4c30006208441288f5101e1a1a0f7c1ef06320c2c73641ef9c720c3c71441cf884626420dcce77062638b209fc0c911ae210c45d94670ad21dea08fc8e91ecd023e09f9457039e246409f899d0db61b5414182810126023c00e811f0fea004c31387370fde1dac31191eb0605047e00e81ef011e07640e78919027e267436d86dd0daa1c6413d828305021b0c0098093023e05943fa87d90c4e1d3c39b888111f6233c3f789210c720e1c19d8623045e19dc2bf8469249e581401f83010371047e0b285030d86004c3fa87370c4e1fbc2ec876b23f2188ca4f830302264ddc0c9822d0f4a15fc23480df06b2493c034811f06030204ab985be83df073c09f899d0db61b54009801d03de060c9b789510c4e1d3c39b87ef0bb247e4311949f26c1023e00e808e82ab189c4ca408f839e246409f899d0db61b5414182810026024c394874f0e6e25442ff86270fde17643b591f90c46527c181822d1716023c0c9959b06020cec20487b108d20552180c99d012604fc0e780130db61b5431387ef0ed60c0c8fc86230bb2527c1168b8b0326579c39482832bb623ec33a86f102a9023e4ce8737027e073c00986db0daa254431387ef0ed60c0c04991f90c461d3c2ec949f045a2e2c08980110032579c2ff8729123209ec1418281031a037c1c5808f11f64944247867f24da0ccc417831d136508b600f80190196060c9b041ef822e52020e7c13f0126073c19c8385027e073c19c8283072a1bcc48c82811352103a0e7c13f072a1bcc48c8283050208b409f891905060a040e781ef0601073e1a181ce860325443f3899d0e6e024c09f839506020e446478c9b25ca32621c8c36f06b60e449b98c8a872302041b78bea8603267436e86db07220c0409f839501265464278874f123209ec1418281105e1f544e984b7080513c6a0c880b09e2482225bc6dd0e3215ac25b86b3083e144423c8c7d223a0a4487647d583020c061c889510fce267439b874f027e0e5448c86dd0e3209ec14182810126144c417867f26e60c0400c80112cce15ac25b86b30faa107c455c473011d19fe201867f0102017464d439192a2267409f945701260e5448c86dd04f60a0c140959b0be222ac1a183f72bde16b4289882f072258140b28566872316b42f8899d0e6e1d3c48c86db0dba1c6413d82830502024c1c8816511f6159c22d802b193e25e44f8863908fe06e40408be292a3024c3fa49198e922672417c82f20e50eae23c80390c6e0eaa33dc4c10cf5226e3bc89f4875713041d54441954e2c5c2208b18905f024c82490551e721cdc3fa809920ee1f6409a47dfa22645847c0927921c91f563598639096e107c39c917f230a3bcc41790ec8e7311f423c8ef4896f42dc85a84b71e911ace31c88f111e621d442581a9297a3af43598f4f1ec2000433193a68d6706a4a5e8f708ad744848c08f8f21de06a404c84b71092462493087390206464225bc4c1123206a209fc165027d074623c8637249504fe25b813f133a1b6c13d82830502024c9d493a3003a06040e885518e6e4dcc3fa41d1870e1b3471d856b0aa207447d982910e9207bc63b8c7918f6223c64145518e92569225bc99d0e9e024c3fa8093133a541c09f87870db64e8c00e876f0dba0a0436181611a8e154435980690b7e020425b805d08ca2eec6ba8d130bca1f5225bc0811b622edc6b984b706ea16ac08091f48b7f1f7c61d8c0b18560f0c2df47df91361f7a47cc5e52781226e3e7892b125a))) (q (q (ReplayFast.packedGroup 6 0x3b742a589c30f92442c193833b2c8e4284452866303da21d4a72454b8072076410f8205042e442c85090dd08fa198c359854b057a1a2231ac6290c69197e1df8d9715ed17e688c830f222109560ce81a104a9171658f8af509d22c8a2dfcb230b7e17122fac5bf1645171659183df0b562c7ca0388db11ce0f7ca228b248b7f060454f805d163d165655c8511158115ee02191648af33f5c648456ba59a47b498844838eb61d44942446588ca36721b5c38506d5110e2f98676876b3f5c938436b8fc2538a1b0c26f09864eac84242f585ea517a1aec9f91a862a9c8ec805d11b24ac494642f585ea3bfc3a8875712ba469a17ac9eb09823c24756854f02910bc63ad907e85df3d2c7cf86fb1f3908ee8ce940f20f5074e0e9836b06de0d6c64541d386ba326c1b08c88832f17c41da410f8dfe043c3f581d3032e3a545a58f8704ce43aa0cbc1d305e21fac37f81970476099c84c8203036218541a584431f6d08ee7a4820303624694b09419783a60bc401984330c661bfc0cb866300a249fc11e960b064e0bd47ad86ab054a08ec7c38f8912660bbc7be42f583a60bc402881ed08fa00cca588cda85e31fac37f82f104ce43b417a90ea85e31fac37f8f8b1eb60bd44a8423d90ba235442a88a708fa35bc3658a3283a71fac37f90f11f2202648b88b4b05ea3a548c1847d005a10cc31b81d3232a59ac0ec82032176014491c80510cc60664b0588e1064e08f4498915305df0bbc178848283a745c417a91830c6e1dbc2b589c50362584c81084130c2a0034b2387c9114a0c9c43a960b03a642ea2b5c47d086606640ec82032176198c2a5868b0efa1dcc4bf88a510ea234c11e88e08a9711f447b8819236115267f195c28a873b847b69131225e3ef4221912a87bf139c54983df150610dc54643df951a2a442738a9314fa150c49192cf196e0f7a2a1c7791ad5139e2738543030a2a0a2a1ca9109ce29f42a183f515220ffc18987790a9229fc1c383c922d2007454682bb0b464a3a2a4ca910ef20ffc19b89b9151a1bb42a980b50b464a74ab58a890b76235c46d88b511ce4afa2a1ca8125ca2a32273ca771522017454644378a86139c21a84368a870604273ca9125360f4453e44378f624ae221ac76f0a950f1e1e3896500ba25aa1e3c9650a8610d449f856b12be15e44a9843712de0f1c4a784e7127616943ee85f911ae253445a92cf137202d43868948878f0f1c273893a878f15e44a9843712de0f1c3db89650ad6257c3ee88d7259e52ac4a444e7830224fa21bc93f0a9225943ee88d925621a3c46b88b50bce15ac4af893f086610d421b857b016a1dec27394a909d6256c28189570dda17cc2ca876f15f24b84553894f250611241fa833702ca437a2cac96508664b044b59289154d15ee2bc895312ca1f7446b893f0af6253c6a68fdf129915ee4b285f50a8610d44dc896b128225322bcc185127d15ae49f896b0af225bc2b5854912ca25242d183790af6253c2c2c3c30f7d15ee4b2814d0bea10cc2a184350f8a1f7494488d7154e25042a285f1173a395c4a6457992d6259449f81850036254a2b5c18512a5152eacd8ee28a93060449d44bf84060ba2061c0c31c16383c25f8e0c884b10943fd44a5886600f44bf809b114901c6038804b0cb216542a293850ba61714b0789e70ff50bd6b07827c838b381c34f8e5a80e30bd40e284a5008601c44cd935d096e0ede2df87a90cf637f418d8e1080e3071423985490a9617142bc865f011e09dc038898d060e0edc2b5813d094115e60e2894a894b15ec2c284a5038a175c2e2816d0af2270c34c84290ff51ea62df8e1d06363a3233dc6c304da16fc70c831b1cc115e62e285d7038a05b42bd8585094a193423985490a8a152c4c6808f04ee0c1c3c58071076e128431e856b013255822b5cdfd1c220c5470144a19c3a3a3418a8e68876f3a2470d83151ccd07162c2857b008e071425293290d3219341a6c91f13390bd62a2854b05ea011c07e812f05ea011c2c2857b094a086c99442f58b0a15ec17a84a509421d644da821b01260374174413d813204f217ac5d70b8a2d2c0b640ff886203fc04982f5076e241217ac42f01fe1ad404986e70dd2194c32789bb031e059c39b87f10e9e1ad43748653124a193c7978647290a1ea4718865105ea0c642bc802b1e76421433d907c85eb1ad437486530c9e26ec3f080fd132215142b540ff85ea10a42188285069a024c4b68fd701fe3d7487189a9085e0c3487542f5885210c4142834d012625b47eb80ff13263dfc794830d205503fe04982f501fe24c24c9c429012610c4142834d12da3f5c12f842f083a324417a8e548cfb00e43a787490e6e264c3d090fb0cfa43fa4c9c03904be1e84899867d225d0d36049843108521bcc218842901260a144de9385069a29e2290c42f1f0e0c6c7944287850e3934290899304be445c186912693270a1c4c98f9293533fe412f9002932b44ac12f90f693270a1c1bd830d1f0924964928f868fc326ec07289908cfb130433e47a1a1f251bc8964595923e024a2c6c47f1b2907362ca89c1243e1f140ac83f5227a4c0c3d0879d066e1fec3f0858d0e7606043138cff0ca607324bcc2bb057a2c824b4c43108520a122b5c6b50ad605724aec069098640345934951a2e2099c7c3473988fe1ce48bf48cfa342) (ReplayFast.packedGroup 6 0x17fc09593650ff61cf464683bf0ede05ac047801d029a122c51a86cd051206942e283df080e226444f887f25de0c843ee93748257040c21487f50ff61cf401f93a302560e1c9b981928257040c07984290fea4d943fd873d191a17fc52493a90f0e1e2400e906b030204ac246838107f1040e189842901e6040c1ac801d0cf20c447718aa7254e09148ec83df010223649588181251a2ab2189c16501ce10a408187f525a617fc3fd85450be2566c927938907160e1c2bf883d08110c4607380f30852040c3fa92d30ff60d6400e8679161e05c458f8b510f7a223c1a78afd154e20f4acd838a848b2c149868b228207059408141af8c7a131436892550005040e21487fb01ce0d749698311007e004c0b18623020618120b1c0e701e6294c0f782771c9a05ac34f808f08261cf438c866b0d2606dc406802b092613140d78daf1fdd040e07980e714a6091413b8e4d02d60c4421487fb0e7a1d54047841303de040c1c7835d027a1a7c0b191df0e3255dc66b82092b8a57ac216849327863cdc0d7413d81ce4b4c2ff80f3011e004c23983230d321f0c1898a53082609dc406813c862705ac07980e71076023c21e82890d7e285209ece4d03de04f424943118622039c214842323be1fec3aa8699072220342d8816525250c46188842906250d7621487f48623039c2118163830203ccacd842906360d7207dd5910b8900fe0b2864b0c92193430b80f30852039c5298d2d0ff61d5439e86950d2e0e2c0c6803f011e0a24529838b2b36145c188801d04b24eb40c081470636142c0f8882481e7039c07986ff136a0e6c4f681ef050e1a7c13684130e9223ba079c42901e61d243fd40f388520d9c07986490f124e8c3c395d92a0e17c40ae40f386ce03cc0738a5302c603ec2f587b106210d9e0b5880a81e703cc0b5c4292c39058e3ab8429044a0b92079c0e701e603ec1b3816b02c610a477c87f50f8a1dca079c16b02c610a43c486492746541c4c540e788521fd407380f307320e54b0e87fb0eaa1cf43a493a12ada004420b880a863b05941dc43038c9a247a079cef901cf201c181959b031a3b8c18e88070606566c3fa801d0ff61cf40738755011e2a9c0b2818102e224548ec80f311b21a3c57c843f0ac6477c904835c8ac723ec470882486bb05c455387fb0eaa007493386c70ac60d7497a8a9c863b0c0c3fd873d0fea004c18e83850c5e060400e88d2863b201c181959b0ff61cf43aa801d0fea004c19c877b030217242ec87c10f864e0c191818d0636158c54e8aad25ca05c218dca3701025492181c7fb0e7a00743fa801306060e2c1c383390c5e1dea181c31b029a1fd400e87fb0e7a039cb0e808f02d2060c181936f17160efc36683df0b8a101c44f92ef0fba224c5a843038e7a05ec18e877b0606202a417cbbb174e4b945db431b8fea0074047961d0ff61d5439e82eb02d205840c9831b01be0c7414481a506061dec1df882f119a02045dd805d176d23365b88b6325ca2db2417c82f01022ffc3f1482f881e1e64a3492e518791e6661d87bd0f32343a3f1c0810fa2226444f887f25de0c843ee877918c10c0e3f187c10fce1f0c181882f2bb50c76009831d0fc61f043f3862f06064f8caed431d8e5217fc9eb431b832605840b488070fea0074047961d0ff61d5439e81650e5217fc00991df051223ec49284bb291600fc18d88cd063a02941c8862f0bbd2496047816523be23ec0c989252916119401f831b01022ffc18e4925803a023c8ef828919ea4e5a491cbc5179201745b448f7976e02045b648e1862e0c72469c3f90ef50d166b988c51b55039e0739481068a47e46cb48cd901603640668cf509f918ee8838fa504c23d7a1eac08117fd0c7618e91951f26465c31f9356863b190c18e83d520464d5c793431b807e209418d8f3920ee41d431d9356904b3d0c84a9093211618f49ab431b807e0c6c78f8fe71fd63fb4320935686273bdc1b68312828f051c7538eed063a3aa2403c76726c91fae3ab82e68fc3096414447a9a43a0a223bec6270fdd0d161a294808ef71fbc6cb96368c1300b40364353ac9a0d4a249d18720360c548a741038132443c8ab915122aa18ec261922302050916047827723be07bc2098e4d0132091443188651152494c3bd86091d5640940168807015a406c25d84c309264072304c08f082609dc72681ef0132477c304830f1d5200b405446098c1200b405684bb09861314315849320611dee0f782771c9a00d4787469f8f523cf21f8c39b0fd61a7c3be437b87e238ea0f7c77b06f506e60f781b91cc914fe3ab853e8c1b17cc26e41c79042209442b880f0c1a071a1f8c3f129462334796826d061a4c921f8c26904d63e4418583f08f933be41cc825c8f633cb418a932504da3faa3d4c7a906360c3488b47a9a0120c3c7ff477d94560c6c49b8ff28ef71dec7c2830d1f251dee18d83151ef91dce2ff898a8e1b4524803831522291a7eb07839b0a961a7c49b82611e1a3ea47d68395007a0c6c7d287eb052612dc74f86cb1eaa07943598fab0dff087c4e146cb867608143e4469f8736152cb078f651c923c8418a831b1eb21fac1ca84b70d3e270c3e4833b00491a7e10f82050049152e12f826d0a9519ee23f8caa8cef06041ef454ba21a152c0b28ffa8a97583c884864106360c5487890e7096e)) (q (ReplayFast.packedGroup 6 0x3d60b5803f01e9043e50380f58722043a077c13d005f1094003816b05be064a012c0250ea21092012c00702d610940c980251df20e5c1ca816b05be59ac4e2838b02550096003816b03260094212816b05be36da012cef9072e0e54823803f021e0c2c186831c800f03d40b5838701ea05ac1c580251df203d43fd816b0fea3f7c003933302ad001e0b481831fbe0fdc3d182d903b2023c08b814d06b2004c144821d040a06b41ab80070fca47e4311846d0459001e047828907ee045c3d183572ba21ca417581a5016a0c9c38c8601002600fc9b989e50bbe1bb43848743247a232c133859709561d7c25d804d0b32048c0bf80ef000e00bc0de909d1ea2432c04c8293296d06f694581c70522440a077c4bb0e3206f438c83df01e203bc5538d67037e3b149458e8e837f06fc0e38f451ea60a4c23f8ae2838f0a6494541bf9f463d3423f80f2837b000c410881d24a6205c9308871059e3b1494c847f037a44148df94ad219906f614c8293213d05fe38c83df01de06f40bf81bf038d05fe0bf8f6e837f000c4108857102e4a6423f90a921b644e415281be837b28bc8a190a721b206f47b941c79d8a3b4c7638ee9037b071c921417f9eee3d5c7a38f751ef6066435582a50cc6226c3b04123863e21f444188b5246a0f7c091857509d62c2c5a292e5168100960a680f50ff600fc00e89b902ca1fd43e29079066e1e542a889830f925744012413d82d60e2a012c25d1c96009409e40f581ea1fd209ad2b12b5a007208fc18307bd0456265879081eb1fec0b5801302fe151407a86cd07221e8c1fb811708ee1e940a685f103063f7c13383370fde3be49998623011e28fa07ac0f50ff605fc0b48165271209c40b085450c02045451a87ef0f824ccc5f994c0822b03d43fd817f02d205949c482711df2023c0c1816b007e04541df83f7023e1d7416c83df0b8a101c44b889f110a4bbc3ee937515d62bf45a881bd1581047e0b5850307be17142b0840715fa28945a8411581ea1fec0bf816902ca4e241388ef9011e060c3ec8719002600fc3f787c1298215fc2d681150a061d6c4058c590ace571432c84bb1356188c8be865b23f207bc7268413013206643558135078e1dd208ac5d9011e1d7427c885904fa45f48fc848b294a047c827848481eb1fec0bf816902ca4e241388ef9011e060c0b085450e32180401f87e50fda1d140a8880b01ea05e408b81150b8a413c88d8fc322f6522485940f58e861d143f687e50c0200fc9b7826701ea015c03082da84e31514300803f003a4c0c8e78737021d07362a28d670946157427a417f85aa09c41fa87c502b21fec300803f003a05a40e6817f279a162439b83130bbd07360b48271003a0b540ac87fb007e05e418893030b02161c2c8920106261d440e64313934e043a188c7371306043a16ac16b0ff609c41fa87c502b21e1c3668391030626e43d1833720f2045c2a8801d02d2059423b83b704cd09c60c18ef90ff605ac16a83f7022e122c394827085ab05940b586cd05a904d652982771c9a09f434f803f1b1e18ac09a8743232d0b563c383df1dc655045534271a6de41a403087a302d205340478601002600fc13387ef0bb247e400f8011045a243c2d984ef21d20b643ae42678c021f943849001119509862e2836d07bd09160d5880a847b1fa47d3422988a226fa0cfc08f007e154c4ba41718b4655ac94e88d711b6238c2dd88b511ce22843d7840d189a101a0b5c18102d606340b8416b82c606340cf816b0fea1fec0408229003a054c19b907906521cdc17587c9034a2ab40a3c36f2ad6051c46c42298102542c0408aac833f06340cf41c18b46333436b8c10833f020454d808109d22ab20b5c76f2b360c6a0b1c18d0be9055e08b83f726e6535c0ab817e81cf3e4c87980e7230d051e43f8320807b49140394025864e583c25b83390d9600f4012816304ce435c0cf90db1da607b40a341639e8e390c7ba8f711d26051e028823d26cd00961368024807b583c0a3854b1cbe18ec7b28fab1f523a7c7aa8293007a1aca09ece4b027a1c342a58f0c827b392c0b1826704c204f20b1ce49062a10e20a3cf77227e3ba45168686827b3da47bd83151e4504ae0f78e4d04ce104a086c27110d21012081c22305c503d626c84f50eb903ce02892472c15039e35581ae8187188430c82dd05ae1a7201fc16102d2059406180f301ea05ac01f808f003a10a407380130fea1fec2ff87190eaa1cf408691df04ee037c08181d90d3208240d586930c5e2cac2ef80a102564d945248c8d10f20702095c08f0026104c34f81ef25a6393430286ab24f2335c0d7845b09261f7c186902e820710a43fd80c3020600fc1c8880d02563c943508c5902c504ae21487fb0fea030c09e92570f0d043621480f30fea17fc0b0816902ca030c0b5803f011e00740738a5305121e249d193d68187040c07980f502d6023c00e842901ce004c1c587f50ff6076410f82292a0e1a6431787190eaa0a240b280df19ea3a940b481611a8e4e5c35394470bbe4aac0a38e150942030c47f4103831a03d60b0810301e61e1c122812b08521fd43fd85ff0be2576401f93a30f1205ac047801d01ce177c07a831120d617c400991df05aa012c6b486992b9a043446843118f521f82122c4290326039c21480f302061e243c385f10fea) (q (ReplayFast.packedGroup 6 0x1c00f828d037e0704003828d04a600840e781bd038f1fd434093f48383001c146801f037e073c01086170d7a1aec1278007051a028c14789a71c12351c3ad8443001e117c003828f05c6089480b820b051a027ca08801f001e07640d087190eb6120c93d82ef26d60d848d341bf873e0c2412941bd800e0a348ae89bb037a0e7c19c89d6837b001c010828d051e38240dc87f51fae269c6a388bd000e3f5c65f89bb02060b8c112915d0eb6120c0ab8aa7000e55b4008845905e906e62e585d702a623a20a4cdab1b4a141c0a441a791fa20748e9419f88e64b9a0cdc2af2456138cb30861082ff387c915416b827608741c54169843a51c20b2c037104505860188ed082b7494c8e941578b024e720a8c32f154d051e00f89a711d2249c0ad85de827b260c9594135800e26ea095c21d1405048e89a826d1f41046635d8902822b024c4b883eb1211043e3aa853a81e345c4814830d22b503be89891b30e4646da047cf9b1dbe44ba040c093004a03fc040960f131225cc0ec808f13f612bc2188093000e3a14290867d1329023e012809326ba00444c48007060e0c141f58579095e024a040c96d0ece5034b07856c80f317bc0ae40758e4e1cb4898403f8bee248a012c969012600fc04980210d6a03fc2f98431000e009201fc3a7135900967188e2f02b90086218801d851e001e214803f004205ac003816902ca00943fa8db1177630f42f3944d11ae2364064868f256216a46d6801d2502103a00ec5450bfe36c40b0801d066a1f146d091cf2b5a1dbcae28567022a202a01fc02102d6001c0408b7118c2179c3ee93c111c622843bf803f003a0aec606403f81022252010c7f50bfe1fec0b5800702d205940c98021004a004c01f807500f211940778ef9269226ac207882f011e014c4df85d30bb212cc97287990fda1fa40a8834505d60bb412292830452201431a86290aae1baa077c16b000e064c3fd807500f2119429787f50bfe05a40b28161004a004c01f801d0f8a12b40778bb7252236ac6a389a701e21cdcb0b960f101503c62a287c50bfe1d7419b84cb070e055c2b340ef80f211943bc8165066a55ac94e84e916ca30dc46b85bb18264a9c45a833718721bb494184e5167901e63bc95a3187655ac97288d9026a103a03ac7790fea1fec0b5800702d205940b081930042009401f808107aa03bc03c8b69034e268c4d0956b0dae4b9403a88d911c630940a392b1114200743e7826b081901e603c83d501021de400980f12712043c08c86c3011e1b4c36c87cf1df2055449683bf11421f4208cc08116da03c42a2852f07aa17fc009875d272e4724a0996170dda096c2298c0b0232202c0d2960f003a30ac44783c3291e30643f185b50c520bac05a91f727d104668e78cf4821f14bc3bc85ff0e3255ac36b929d25ca236446d88e30f6a1eec3dc887f2562239c4508d470f9e1eb420684b30d8618cc3ae961708a6043c192832101c2066c43d880f0da2267c4bb8e44821f1b0c0d2826b0512007467a40f181021de43c3822b2ad6236495880f10f9e1b0cb0b40f1a5ca02043bc843f24ce4a240878c290ca217ac00e407981021de42ff8013010a50ac29880df087e03c403c844b0f0e08ac087c0810ef2004c36b92e52512305c61489990d8903c65b481a7021e4a9c0a440ef81021fd42ff87fb02d6001c0b4816502c2064c0108025007e12ec07880ef010a50ac29880df021e4e141178e6f2a4e599c405410fa4a2113439d93a3039a1d72078c4bb0ef21fd43fd816b000e05a40b28193004a00fc0cf85290aa63be4ad6875d066e24ac4948a1b25de239c55f956b2c823062077c3d501021de4077956b253a4b9446c88e30f6a4ac445095ad080e00741df81c1184e308c963891681df17b425d83d501021de45b68c4504b64a4462b938901de22dc958933d2b5a00746be40ef8bda12ec04087792722333c37680ef1afa00749d086cf18160efc151958e81df020463783c31815039e021935c805f096438a94348043001c0b580e70ede03c40108403005e02045ad91c317bd0086073813d004a00fc1f280ef01e217c42a280e70042023c09e8025021e37b40b0828919ea177c3b286bd0f9609643f388ed27520462087d5c918b20034aeb40f180420072077c78701cf008409e8025000e05ac01f80e7003a0e44087867f01e203bc199410f8be2023c012828919ea0594529924f02c2376c3fa87c30ed623b412c40e7901a0594a1b801d0722203413b808f0cfe03c407380ef81de020415f810f1801039eaea80e72329043e04082bf16be231408740ef8f0204ac5da4021827a009477c80ef0042281c4b989c507e1008609180210dc2059418c84d682470e640dc812281df009409e81571df20e5c1cc8025073605941bd866101dd055e1cd880b0c9e0594932847481e303c447b815701022ed4ae98ba682af1b24a8e8b6a81e304ac078859f02ae1b24a8e92ad1855055e07880810bc60d12095c10f02560d140408c568257169409586c90b0a30a2095c08115d235c2087cc0901023432017cc8f16ee31ec5748be0804b0094003816b005e1fea07ac97d09823dac8c1402f85ba064a012c165005e3be401284250e8a03be3fa8787274217c49c4402f807e05ac2128751005e03bc0878ef92a0e03d4091c39d0732269c529843d1429) (ReplayFast.packedGroup 6 0xb2c140886c821b001c03c807501be477c1474079800e01e414540f384d60b3a03cc007236603cc78286bb226201d47e784d510ea21ac0f3829b1d023a0c06c91ad1f3a0a3c39682cf26d6469c32c894302560214a5d926710b201e2079c007226201d47e784d510b6206442a881f03ce0a6c7ce828f005a025c96a842708e6469c93580cf897602aa03ac0d300e902fe0f28051053a214a03ac007235a3e7407991a709820334782847b09b20644068828b013e0a3c8988255006201d46928d271a2e3424287872509460b1c1648d23236e193463e80bf29ae199c08c84f105fd01d600391ad1f3a03cc8d384c1019a3c1423d84d903220344145809f051e44c412a810d0e4a01d415e82c1058646dc8d98c9329ae04f433381190c9a13c4067410d800e46b48d384c11e0a11ec0188dbd1b3e128c15d82bf278a000c51890c681e7001c0668f051f3a00b4068828b051e46b489880311d0604342398211236e1c9407990c7278a46cc0ff8213054246740bd8e6f2c22119c46f858302ad084e0038191006232046888205031a45c41b688668423001c086847301a20a3c32c804b0516027c12a80311306535c049813d017e49a4100c2ff0e161fe209ec00701a20a2c7ce80cd1e0a44c4018921328064d6c333919d218e106c8d9410d800e0344145828f1f3a033478291ad226200c49fc810d236e484ca01935b0cce467486391b3053211fc634410d800e0344145828f24d612ec9fc8f9d019a3c148d69131021a431c0c18e6e821b1c9401681e52c1e00ca079c1e50765033e05f82fe8063001c100913101a2001c01880f3021a080489894ed236e04f40678b0d2366469c8d687191f9e138c1d58f9c8403033c086803101e653f415c85a6819f001c09e91a7019e3c143aa91b30eb61d0c89891b7229a034c7e7410d800e04f48d380cf1e0a00c40308fcf021a1d548d9875b0e860914898410d819e00c403080df000e033c782813d234e46b423d803100c23f3c03380f30e320ae417082dd0eae1d148d984a3236e243427183ab193a34646c681f904020adc0864157a4d64e140ab8ece827b001c067803101e6084409e91b30eae4f8c06f4211800e08ac298926b049d04f60038679006203cc09e8fcf29961d7416e894313920a3209ec007019e3c148d6847f1f3a00b401880f30e3202d402780df05ba250c841828d03f218e4504806f236e206c32e9614819f035c06c80cf0062016c07994fd0eb9033e018805b01e653b2018c0070456431c0188f05027a469ca4580cf236644c40f3866301e61c64147894329660842067c0070456431c0188f05027a469ca4591b301e60b7406780db12863f3c8d69083051a07844d38745236e13f427182b518fd04f600390c700623c1409e80d7000e46cc0188f052262084400381e70c6e198c0188f050e32135442e88d50d1211e406c91ac827b001c1098007218e00c48ef8f0480670a74a5b82cf000a4f544374031800e00c40f281ed22621d5c8d94031800e03cc1158031027a11cc01991a724d608ec8d9847f235a093e3ad828e8477001c115926b04271d5c1474033800e1c64440847b23661d548d64031800e00cc0188212827b001c02880f30e3201bc40d88d5027a46cc440841f0427469c4069082827b1d5c003913107660972079c00705be0a3c003871901e609d47828213236604f4102826b218d084e00382751e0a03cc16f828b1f3a44c40ec822b0d32082493590c7234e1d548d680df08f6260c8d891b70426204a09ec00704ea3c1407982df051644c41158679046608ec7e780df0a6249ac09e824e8477260c11d4275800e3e741158085044249ac8d991a7000e033406c8fcf26d646b2079c00705be44c438c80f31e0a081c11090c723665224108c0cd1f9d03ce00381ad05be13c47ce913103b208ac38c80f305a621bc47a881704e245c413a8211236509d612d807306ea1a32138c00703b2087c10291b3218e096c8d840f3800e3e7401681ad05be13c4049913103b208ac38c827122e2087c10291b3218e096ca4480f318d23f3c19383c9053a46748db87ed28c109c600381ad03b21c641b6836f042246cc12d8d6284d7001c133d1b31102583c8d3425d8e7a46da12dc00708e611f422d91a6849f469c122d14d236d08ee00382df01a64ad4147422b800e08ac4d2844f051908ae003819d077626fc458804b0cb21ffc2f99491239208ac04280770c5a1bc2115c00709760eec7ce818305ba44c40018821102e504c4df804b0cb21ffc0ec828b0a5e46b478293e9042239bc8d990c708fe46c2114c00703ca07fc86393e32365084600381d90e321cf410f8209236e45c48638211053a01441ad928a83df0e344c24123800e048c8dc41cd800e51f20e3c00712da0a1435a89970e9e193c3748e2f1c6217cc4d381b913164edc3b2855f172507060098604837f165455d41bd800e11fc390850304ea0fbc8418cdd0a3222fc480418b800e33b2010c007051a00840c5823b037a26141288971135a028c3fa93cd0cbd06f6003818b037a0a3414789a7004238240df83a7074a1fd465f858702ce177a0dfc00727da1fd20c5c007037a0a34010818b04a20e7c0e381ce8317001c0de8021051e0b8c704828d037e07040c58967039d062e05183810315070600381bf051e008483c87f4837f))))) (q (q (q (ReplayFast.packedGroup 6 0x1c7ce91ad0012469c26c89eb0982125c59a4065800e46b4325806503b2077c86387571fb101960038fcf09c61bb40048035218e083c4898fd8806318e432e872103f211fc9bd4009800e01d47e7806d1f3a00248418065236618e403380c31e0a03748d6847f25aa206c46a8031236e4b0ca6f4031800e00c40618f05032201b403380652366002484180751f9e013c06e91ad02c20b9414689a71f3a00dc31c8079234e3a04741858f130a1c4c00780a30f8a177c04d90c704164d6caad8cd50caa157422e409b800e019c03291b30012420c03a8fcf01863c14027806d01ba46b40b0828d00621c4c7ce847f25aa204c4138097013602ec15887ed2339026e00380c31e0a01d47e78f9d00ce01948d9806d01ba46b423f92d5102621d40278009210600c40c8816105ca0a347408e8309c2138c8db935b2426431c118866d0cde582c9ec8327070d019e003806523660024841806d03f2026a032c0070012420c03680671e0a01940fa8d2d22e10196003806500da01d400480671e0a192c8d386311f3a420c01b8fcf023201e623d84c126364b52033c0070012420c03a8fcf1f3a025c03680db1d3246b48638079236e00d4033938080f3001c03a8fcf00da3a64863805501b646b4032864b208a469c3188f9d0012420c01b80310182138403c82b10c06467203cc4c1012e349c05d882b115247846924067800e019432591a71f3a01b406d91ad09823a64863904500ea3f3c37682b509c6348cafc853e80cb001c004828d00da00c41e090c700ca076416b8067236e199c2c79213017a1a6a033c00700ea3f3c7ce809700ce01b2032c00700da026c00380751f9e00c403683c1218e00248418f9d012e077c03291b700cf00d408c40658062137a005c055056a34ca004c0070062002432693c500ca431a004c00700f2019c7ce80c31e0a00b403a8fcf009e00248148047001601b48d980ad00ca431c10181b5021a469c078806f08e6096c9fc84cd2b2903c604b80f0821b00b404b847d25aa03c640a881f015102b600380751f9e030c782800b1f3a01b432c91a708fa4b5440a88a72c02046203cc007236e030c7828f9d00ea3f3c03c90c700ca0ad432c864d234e109c8d94079800e46dc0618f051f3a01b403a8fcf0062080c92f90fd08620b94915815b10c9019e00380092052011c03680310182019486382030ffd019600380c31e0a002c7ce806d00ea3f3c0328273034e43f2032c007001204aa01ac055056a354a004c06d01ae001c03680090406497c03c91b321fa3e7401a800b00ea3f3c04b80311d063c1421880dd05ca46b40bf847f236e4b54a76881500ca019c40f88a7015a580425d80e182ae469a004c00700da046400390c71f3a00d400580751f9e025c03680e104e643f447e800881c3001c86380c31e0a01b403a843101d63f3c01882e5042e086c8d98b7901e20a9c15a82b121fa46dc8ce839f1309030e06b806c8017001c036800b0137035c782400b800e002c8d981d900da026c07080c318b10386003880d234e01b403a8fcf1f3a025c8dc8641245e046204dc007001646cc4da806c80f319340188fd88017001c7ce802d00d2076403a8fcf012e01b433c81ed1232431c92f90fd00f20434522915b101a469c219863708fa002c22288a524c2026c179823e8017001c40691a7086601b403a8fcf24be43f474180931d022c74522915b03323e74016804f012e1534005902902722744af4400b81c2002a08cc0dd235904360038943036627148d391b92052153c25280e10d96456a03cc007055e0a9c15591b7218e39648ce406d800e01b4863810d03b201e2036c007021a076403a8fcf226201b48db82a300623a0474181191e0a084400e93c5040a46cc8b8914d234e012c32c81911a2226042008f9d0516467404b802d074202a412386a28423001c086806d01de08241474119821a081c00e410d800e01d47e7913100da46dc1518031021a46cc0778c8103e6079c0ff81fd2106431c7829171065618540b4410d800e44c40188119218e0434782821103b6420c326804306990846003807980f20a3a086c00700ea3f3c02a913100da46dc151803100d20794a798c8110aa216c392881f103220b40864119800e00c49e2828e80f3001c03a8fcf00aa44c403691b729ba215442d881f103220b403c8725235a0364086c0071e0a46b403a8fcf226201b48db82a300623e7404b802d25aa02ec23984e1019e14ca03cc00700ea3f3c03691b729ba216c41680550cca44c415194b31f3a025c05d84e3235a01e408680d91e090436003913100ea3f3c03691b70cca09aca594079800e01d47e7806d236e44c4151805529ba216c4168f9d012e02ec27191ad09c2206401889871e0a4b54a7b88c680db001c018806d218e00749e28007003a01b4863913100ea3f3c01891b303224d64782804f03fe3e7406f828b16e64d6c293852324d61fb48d3919d08fa0a7c94c8d071a3a0b1c141406d800e01e433380751f9e44c414d805500623e7414580970d7601b440988270e2101b6003811900f20434147864d1f3a0364782802d2262079403a8fcf00aa00c4758806d08e61a9410f9171027b0474095c4d320510466003810d1f3a0364782802d2262079403a8fcf051e01e414d805500620a0c758806d08e61a9410f917106da) (ReplayFast.packedGroup 6 0x25c42a881f0159036e0049308819f001c0188043007644c405586ed00123a04741820700b63fc430994490b6211cc24a91b301de469c31b94e111aa21cc3518fcf004e042464340c3800e02c47ce803b0186215440f80cf1f9e025c05640cf800e00ec01880b1018621d44359131053a45c402180ab0dda002402b8b97233a100416680ef04425412061c007226219948b880ab0d0a53748ce8b971f9d02c60038031008600ec898898723661974058821d040e45c486380c31f9e033c8dc854711e221d43428143233a456c1cf8970819f166c01840c3800e00c426a885d11aa151c4cd91b88163582401840678432026a01dc03100ce00ec1394067800e02ac01890fd00ce085c10c821b040645c478291b3218e4eec02882a9013253cc42d885d1032235405891a70c6e11f43459621114640a44b691b88163583c01840ad800e02b40184099800e02ac1d180991f3902b60548003007212eca5c91a68157001c0558fcf03b20024056843105c600c47ce827321fa02c405ed22b10ca494c04b84e30152000467d40b1a35a076403340ad800e44c40ec80ad1e0a02c48b881fd03c646cca7f90c68163001c01880ad1e0a05a4003803101563f3c89880ad1e0a02c437680090c9a46cc0779489218e016c2aa40b183b25822056c0072262076401881fb03fe07948b891b3218e19343358a57151606c4003919d03b2075405586ed0012024c0038a45076a3f5c9b7865f0ad502ae00381d901563c140568229226102b600380ab1e0a076400480ad244a431c0f491710856030a056c00701563c1401881d9001246cc48c81ed218e497c6ad8a4521fa46741d4957d055a2b7a055c00703b200c40048e811d0602b40038f9d006202ac05e81d9001210c4171827321fa02648d680432b7a015c04690c704862194929813b124246cc24d91a70072130405840bd800e00240ec80432b7a015c04685b11d023a0c898828b004e042464390c703ce477c8d940ab800e3e7400481d90062010cade8057011a16c47408e83093a12448d980ab226207f40f39171218e4e1c71f40ab800e076401880091d023a0c21882e304e643f404c80ab015b0d2c0e58e3e8157001c01881d9001210c4171827321fa015c021808d092a469c24e91b308e6431c490824309722d1c43191b914e240a2033c4310155011609d91708063001c14780310076024ca678030807710c40334031800e00c484186ed001246b40568f0500ae02f406d801d08622d1c11180cf020640a48d992c3007618e432e877110a22354344847308f2023402291a681b7001c84180db226207cc0ed91b3042a431a06dc00703b2420c0048e811d06033c8d981e1218e0d2c71f92410cea0cf419d938702820a340489393206e3a92067c4310012030e3ab82e8817b001c01880ad1e0a45c4003805721061ff418b902900820394013828c80cb001c8b8908303521dc48d391b32ab60c5c24d8064815b001c0189083015a44c405e80cf244a030c86391710cca036c31886450c86469c8dc87fd062e1d9c81488612396157c9f240db800e3c5c1968ec0819f001c8d686ed23664b0c31c84188187001c056913100121d5c9da40bd800e02b489880310dda00247408e83017a030404f8971134e11bc0ac83e3018645c411284bd05c5030e003800901860f7c08e81672051030e00481890fd50306003828c817b001c0569131210646b401886ed23664b0c31c865d03f211fc34488f3114e0a340038431236600247408e83013e25644b882e7134e185c312802108de05641f1878b0a9a15744bf91a6815b001c3c2407589c64eba033c009136100c60038fcf21063e74147828d0062019c03a8f050862001c3ac800905ce0ba45c781d9218e5374140885480eb001c14780670eb20024113843105d1019e003828f0012019c0ec80ac80cf001c03391a72366197484186391f3a0a3c00480751e0a013c23e92d52672206c46a84310d121c641734075800e0a3c0048075041a02b62188ec2815700247614075800e420c8d98f9d006e0a3c00490c729ba21544258771086226c2033c00723660a3c004806700ea3c1424a82230d5d01d60039083051e00240fc80751026205443a884b29ba1ab4863820b013710c41714075800e00247ce83c7210607e40278097051e314c03a90290856026c863820b05c64e9204dc037012e0654a6e885501da200203ac007210607e47ce804f006e01bc2398009012e1f5c03a90c729ba002c42a84e11096207c3568021019e143203ac007210607e47ce8097051e00241058ab3056e467420a80212749019e003908323663e7401b917103ee019c782804f062e40a404d806f08e601d43eb91b88137001c8419171051a3a04741881510961ab4aad87fd1d3621841d384cd02a6262a03ac007063245c2033c00722e2420c24a83172ab601963eb90288063001c0d08fcf1f3a025c3768009235a138c0188f0500ca46cc96183ab234e0114033917103ee00d4863820d00db144c55e4067800e01140048e811d06088c0968513157a07848638c870932184a032c00700623c147e78f9d235a138c01b80971d32431c02a8035056a077405d91711052207c03291a7098202aa032c49b0a7d00c60038fcf235a138c7ce80970dda00c48d980670c96019423987572632431c0ef803480cf)) (q (ReplayFast.packedGroup 6 0x431c9d28051012e05847e780d5235900c60038009005600c4814944f0be22a9c9c291a70a9e1e1c8dc4031800e3e74782814d005600048db8e811d06059c018882123a63f3c27a87e50fe900c60038001236e3a047418009029a059c35b8f051f3a00ac40b80310e8a12fc86391b108e6121c01d4031800e205c02380eb1e0a3e7400483df000246dc145803123661cf40db8209218e46c4239853d00770be48d64031800e205c42b8f05000246dc0048031156e2b0455d85e50b4a4d5446d931526f22ad4b0590c70ce2532c7ef89b90e1e33d4a624031800e19e40ce8f05000246dc0d6825b04e24b541198fcf0ce24e34a6b88c90c0900ae0038001236e00247408e83097600ac23980310be63e740018821109a215c4548817007600d4841819d00da064ca27814d0d6e019c7828cab1ade46c47e791a7218e112c224867129964e34102860504062324a0e88770515019e00380091fe2431c331808b009a015c03e81c31f9e019c14d91308117001c0048f2b0aaa08648b8913123ba1a1403dc0ad1f9d01b6003819d08e6046c0398f05025e010c03d861c8077001c0188001236e00240ec806d032600ec022c00703fe07f40228f0480db001c0ec80090302019c898828f03fe079c7828ff1218d019e0038001236e00243d9403b8f6644c2018c007000200c48db402b800e00048db80090056076400385f30076170440682e9051d00ee00387450e860a3c40686c6806b00dc3b8402b800e00048db802b22621d143fd402b800e00048db802b006346cc39e87fa8057001c15c802b1f9e001c00091b7097600247408e830be63e74147828b0006535c410897b266a22a402381790302022c7828d6f234e499c2ac823d0fe900ae00382b9097600048db8f9d051e000c4108857102e1354863867106563c1496a847f235a1d0c3fd400b800246dc004874505cd00060058001006200240158203013500ae003800b00020024898802b006a0a8c14b82a112f23f3c87e8115233900d6003803b235a44c4392800b015600c4376800900d900ae003800b000200ec8d680ab00621bb4004875d130e082478289431f3a2a1451c91a68017001c000803b235a02ac01890c7001644c4392802b00ce3c1442f8035233a10048b8821f04d500d60038035007646b4863800b22621c9405580671e0a217c1ff80010dda002404c80a9800e0a2a04cc09f12e2269c759846e806b001c863803b235a02ac7e78035012e3e72033c007218e002c898829d007646b4392800100621bb400489870eba2bb2015c007006200044a191a7007646b400591310e4a02ac376800915861d742108987036a3c14015847b0765002e00080090136001c000803100163c1401d91ad0436476c133400b800200c400480668003001c005803100123a0474180991e0a010c00090c7040e3fc4309834b0b62072caf14001800e00c404c8f05015600240008273043243f41548ab28003001c7ce803b235a02ac8988725053a0b3c437886d10ae207c9de8001000a02a204cc0071f3a00ec8d680ab006201a401680b1218e02648988725076600cc239847b097649ac8d34099800e00c4139809921f902c6003800b1f3a00ec05580310dda0024058913104e6080c912834b21fa2acc71f8675055a52fc8ce811701760fdc37a8ac68177001c01d91ad23b646cc05580310dda00247418abd07561e3407040b1800e002c01d91ad015600c4376800905721c9414589e900da0a84056c17b233901b655992b515d9002e0038f9d007646b405580310dda00247e7809709c6002c863806d1e0a013c67d90fd04e644c439282a3059e3a749d7406d833a010c103806c8077001c01d9131017645c405580b10012033c55b8401233a02b486380c31f9e0a8c55940ad800e00ec89880bb22e202ac0588009019e2adc0768ac30eaa46cc0568f051f3a00b4018829d00a2220405f91a706c6250c94540ed800e00ec89880ab016200240678a0a81b70b0c55940cf800e02ec058803b226200c43768009019e036c10490c7053a2b8206dc007001216fc58f8b230b46228c66685c5066e2c12067c007017645c405880ad1e0a00ec89880ab00621bb4200919d019e03bc1638209218e1474028885510b6207c40c8f9d000e00248e986091f9e046c9e140cf800e00ec89880310012033c3aa8209218e0a7457640cf800e00ec89880bb22e210048ce80ad1e0a02ac0188009236608cc0618fcf229a469c02586590546001c8988e811d063e74145802d13020e8416782471db5030e003944b051502ee00380ad1e0a00ec89880ab00621bb405d821f040a03bc863829d0a3a21d443580f28177001c055800901622adc1ac803b2262140c56080bb07be169417b88e31142101c1508ab2817702ac0048181152a017456240b1800e02ec058818507fe02b4782803b226202ac004885f218e27a414540bb800e10bc8b8818f012602b4782803b00621bb400480ef0c9a04f41ef40b1800e00ec898841d233a0a842179171031e024c1ff80ad1e0a02ac01886ed00123f3c1ef811d2052011c4b691b91f3a02c4168830301dd02c60038097015a3c1401d9131009e02ac004886f10d623d440b88270a8e4b5405d91b308e6138408740ad800e00ec1458007007644c4055803101623e7406790c70cca030c06d8fcf23ba) (q (ReplayFast.packedGroup 6 0x1c6a01dc00703f20b8c027803b02c246ba01dc2e30d5a214446a880f109223940fc82b90d52197466e871b0df217b424082b7156e52545604037800e18fc7e691b523561aa47cd874709865832018c0050062016c01b94ed007500c6003803100121f64000903f1f6a1fc400e80070e3258743a294cf218a4324861865d0d52138c37b890707ce3d2a01bc5ff2a02540c3d186150c4219d40228cbf0b92175401b8c87270e54c41a381cf1db21e0a01bc00700b601940368def006d01b62d795c680cb010409b8088808b001c02d8349067a0d0c2a481cf1be63b3c3c1403b800e54049208337116500c6003803b051e001c0dd80090fb21c6400087450fe2533c02280311fa246bc4b082ee8063001c35480311f961b9478d4045800e3ec40189084807700743a280070eae00240028001008a024ca67803b03c20bc47d890850e5e3cea01dc0071f9a46d48d5872f1f35002600380090e8a0a3a004c007051e001c0048005008a1d5c146809f007601b400380930e7e42c4af69373070900260028719003a0194022809300123b240038001051a00ec026806d9c7e4dcc4f4404d800e40fc86490c300f63d2a022c7f105c5002600e875b000e0024032801d0fb21c640008757010e01cc026804505e23aec840847f00d9011603e80070d5202cc159823911fe21244728045011602748cc408b8a0a13ca043c007210a46bc8da941b1e0d01ce003800900ca00743ec871900020a3406284e100ce01cc42488e500fa01148d7941b23690116354804480fb001c7838f011d2e01ee35486e480e7001c31f8afb298e3a5a033c00705e23aec84281bd210100260038065003a0014000805700120bc4842850300ce1d5c239908100db0fbc4754009803a1d6c003805700ca1f6438c8001001246bc3548665051a3e640628afb09c2212447286f68013001c02b809300ca00740028757051a03144f08067121e171c2e980091e56513a033c08d254206fa004c007021600ec9b9809f034217fc2d884b508ce127c24780090f3a19541b540658e8a0072022c6650ded00ee3e29332806f457419d89ba806b18a41a8403180aa50ea010c3f50221002612c862726050016003828f051a0b644d387450eb6001427e84f912e2027ca0a846e800b001c14782d900420a344d385ff000a031c4b8895902b21f146a39446800b001c14782d900420a344d381d90bfe001412989ad04a2511c0518d46800b001ca08828f09061d6c3a28021051a269c2ff871900021f1483c81b91a8e511c6f79441002e075c17789d906c100060008005030a0024015caef15d6017454c4001800e001420e919d086244c40498001236e0a7c1498fcf130643f2005c3df086e06045574005800e00ac0059131000a0024018818107be00d45708aeb0b4a00dc57887b7162100de0038009226206041ef8aeb0b4a251c1e387d9290e2c541984035800e0024002800b226200ac018818107be0aec2df8b1f0b4a2c542e283d9160900c654f82bb153100ae003800b2262001400091b7001205bc0c9802b233a1fb42df82bb07f62bc45758153259617ec553402b800e00240b78193001644c4002802b02c6001c00482bb1fea100456e838122e100ae004832707961712005c007001600160038009000a076401b857300620604003800503b200dc0158001236e00d48d98cf900763c140f281f1218e4f14841403b800e46e400486070122522c8d68473234e19049258f9c806b001c00481f303fe079c01a4037800e00048db80090e8a1cf489891b303fe079c0f98045006b3c148638ff1210500c60038005000246dc004819300621d1439e9131008a46ca018c00903261fdc003800503b200ac00091b700123a0474187ed0fca1fa401a91ad05f2068c2d88467006100d60038001236e1fa43f287ed000a076401580091d023a0c29e85390b6213b4018d53102520ba478e8f05226207948634005800e00ac00091b7001200d48d68743000a2adc5608abb158622ec46e890b01b61cc2002c007001200048db802b006a46b40188fcf0e8600140c9853d08e6046c0438f0500e6205440f91d31f3900d63fd8007001200140c9802b000246dc3a2873d236600d40df84f12b9a55e48d38aa7088211e40e88aa1164e2cb426492cb27162ca201ac007000246dc39e91b30e3200240c9811b08e600d401b8ac11a86021c6b18f04806f001c239811b001253340438f051ac601745528507154500d60c9811b0e1216742df8ac1086e2b1a002c181000900c63a1943e800b001c004814d02de00ac00091b71f3a00c4002825522620a3c1458ff10d76431c01b87430e7a46b48d981d1006a469c7e793850cb2015c23894d70be21b8c0624037800e0024018814d000a0a3c7f890c700860a2c89882551f3a05bc00091b7147606b411091b3006a3f3c0bd8057013e535c10080c4806b025c02a829b01721352002c007000246dc0048745000a067402182192b7a4e7c8f78110800b001c00091b729e2431c7ce8009210600dc1748223044e45c403291b3109218e443a8165000a025c421807a8063001c7ce8009005600048db8f050062420c147874505d200ec8b88067235a0be4239936d109e1fe401a91b320de0982033c007000246dc3a2802d0012035429e8fcf08e64df201dc007000246dc112820b2366) (ReplayFast.packedGroup 6 0xa840b8400580220d9419384e9111e35e40ca83870ef202ac3fd818328ae5744002423b8786301211ccdc1047231040c18b28847301746e1414d8022064c0a68db3017d08ce051808908f60462118c47d02a108ae09184c5013108a6021801c844f00443e287f4844b00443fa42238022064a10cc01105c9085e1e985b70815074e00881d2842b00441c1421384da0074298926b0eaa036406981fc8423176c05f420f80220fe2012d17f231613144be4011804a10c40084007800e468a106c0071709080e00394048403001c29b41ff800e4b420fec0070a85023e003808e83f7001c12a41f9800e1cfa0fbc007090507d600387a083e3001c17741ed800e49c20f5c00709e107a6003941083c7001ca3f41e1800e1bca0efc0070ec50776003832e83b7001c4ee4023800e008a0ebc00713490756003906c83a3001c94241cb800e099200ac0070029071e0038a18838b001c17f41c3800e22e20dfc00707ad06f60038a128377001c50741b9800e0fa20dbc0071c5d06d60038ee68367001c41c41a9800e405a0d3c0071d0d068e0038eea8337001c4ea4199800e1b020cac0070d0106460038294831f001caae4189800e1bba0c2c0071fad05fe003965082f7001c2a44179800e38c20b7c0072a7905b60038e0882cb001ca424163800e520a0b0c00727d9056e003861c82b3001c7a54157800e40fa0a8c0071f35051e0038e7e8287001c73e4141800e431209ec007233504e60038f94826f001c85f412f800e39ea096c0071f2d04ae0038fc88253001c8b54123800e3bfa08ec00721ed0466003912a822f001c8604115800e39e2088c0072351043e00391ae821b001c899410b800e3c1a084c0072369040e0038f9e81ff001c8cf40f3800e45ca078c007210903be003904a81db001c83e40e1800e3aea06dc0071cb503560038e5c819f001c89440c7800e4662062c0071be9030e0038df6817f001c0b640bb800e0eba05cc007075902ce00391108163001c78140af800e44ba056c00722dd02ae00391748147001c896409d800e3e6204cc0071d2d024e0038f008123001c765408d800e45b2045c0071ed902260038ee0810f001c7d84081800e3c6a03ec007076101ee00390f480e7001c875406d800e4352033c0071dad01960038ea080af001c88c4055800e3e1a022c0071ddd00fe00391688063001c7de402b84da0002008c007012600440158153006210bc0c7841d032201140b3805524e2173c01d80472c1e06142f09027007e051c07e403f800e059c26e896d1d0e0dfc4a2857f2bbe1fcc01f803d0e8614d42088500807f00fc1ba835f1601015602380e501fa0da41bf4045800e054cb07816d076a17c465a81508063001c04980ff13125242015c0070516020420e86fc8023001c04980252c1e10bc218801101fe02049ae8989001e2e144e3874f050e27ec62c4011800e00041458011006227bc48f4025885e10c404980250056062a01ec001000e536c7cc403b800e071201bc0071f3609b489740318022266c0038e87024617e4187826d1efd0046003800f0022011c1458e8704ae18941838e5504da5162015c0070a92071c4c84021800e0a1200bc007077e0ea457b400d8c461fd2004c007000a06742ff87010e1200243f8873d0fd202a400680c7272600c44c18ea509ee08cc0d68681247a0bec51493f6801b001c38c85ff000a1c043828709001207643f8873d0e861f943f680a9002e00040068fcb235646647cc829f04da2b84a44955f040a430a006c007000a000401580211e963c6c7cd800d09aa087442e8e9711aa4922010c007000a07640ce800104da130c0d58021006e4d1c48d4037800e0df414f90be8057001c002819d00020814006826d098600ac0d5919b1f9a0a7c010400d800e3c6c7c3800d1f2900ae00380010c6600141028705065607640ce871904da130c0d5827b004200ac48d8fc1098e10042f495d124ea3bda015c007012e0a7c77e9169005a11fc1ba803c8043001c57293950be6263c01582490041005e00380011cb644bc89691291eda130c00b8fbd006e4294195867b1dc100de15880550cc62b940e185f310aa05740574017800e00043198f6d225a4e4c01890a51dc200b42c6400d853e100457040098fe21c24004800d299600c400b8007006e07fc9e84037800e00dc0f2873d218900de003873d1e05005e00390a51dc21cf43a0400d800e00243848705000a1cf43a187e50fda00348978017214a07b40f58ee12232010c096813b2935005e00387050e120034894912f1f7a0caca7693bf002e00dc52282ab21aa49c438a400d801a07fc0f38037057e171401d8fdf163500ee0038fb506563a8201bcaeb033a2bbc341805d15c62a642bd936f0302053408885830b264e7c253400d800e3f348cd829f15de2b84575837700ba45bc54c81811fbe0e22004c709000a1cf43f680092996001c063828b018a2adc5628ab3001a0604ae4838b119e41a41e48ab48063001c02b80c5051500260038ab7158a2b04559805d152a06047ef8f3307122ad41e49168800b001c3ec8001000a002401887f1051e001c38c961d0e8a533c171803705e23ec4842819b09c6019c8254037800e0b8c01b803b1e0e3a8478086a90cba138c37b890707ce3a5a01dc00705c607e4356885111aa00ec7e88fcb08fe)))) (q (q (ReplayFast.packedGroup 6 0x1ec02e85e70b46501c00588d925624b8454e83370012093a067c02f023501ee07d802f052a017414c402f80f60514017407b805e06041ef810506c603ec3cb807b01d6319a03dc0fb030200bc19383df06c633fc3bc814d015500be017829b15fa179c03d8b03086e43449e0407b80f600bc14d8afd01f61de4ab592e50302236c57983df11ce0fd48f38009118101ee017867715fe0a6c57e9041167d00be01785e703020f7c3ee88d9256203ec99d87b504860892017c02f161e01ec5a987c5048501ee3ec8224805f0a6457583c30f7a0e340c083df01f60de4a058b5307ee3f7c3d18243005e00fc3f2807b01fe0aa414b8137019e082c13e42e5a64e2732126c467000900be4b8802f049a3a9216ac76f0446566ca96429f82ba1b7211acc750a3e101a0d2c5ab01d62d5c1f692fb106624a415c887f0f9e0c9436181a50039051619382d481f72d4414f82e701f610dc5ac40fb85ce0f7c1728aad048a2d545a8829f0bce10d44448b13046a2c0407d810702890b9e172811b8236088a172c24516aa0b94580867705ce2c4c11a822485cf0e345a885e716a20a7c84393c085cb0a7c5a882e516b2060457784e7147a006a172c809086d08d600483368267092c12486b882631ce48c4406392f60cdc0318235026233fa031c3370f8a054c0d580630ba628a4038807d1ada1832031c1ad03561f142ff897b02a6072c2f993990bbe08b425880290ade189c0318597260604cc16780fd0ab203d6363824e804b03d4012425385ba034412941498eba260c0544011802205220b5c01102d50036008800c802f004400b40fb802203ea171c01106a50b86008865e85b7004423242d580221712168c01107210b3e0088768859b004435842cb80220f72164c0110a290b1e00886cc8587004485c42c18022534215ec01129b10ad600894d28567004496f42b180221182157c0111b310ab60088c34854b00446ce429f80222c8a14dc01115e90a660088b1e852b004454f4293802236a2148c01117650a3e0088c94851b004461b428b80222ed2144c011192d0a1e0088bb0850b00445dd4283802235d2140c0111ae509f6008838a84f700443fb42778022342213ac0111a1d09ce0088c3c84e3004461d426b8022304a133c011187109960088c2084c30044601425d80220ff212dc0111aa1095e0088db084ab00446bb4253934e13f20f6c01107160e1c117833b067a07b20efc6b528822704007801f24f505760ef85cb0bae17442ee823904a61b4cb07815d0041094e11c823bac1e007211cc0110ea2077c9ca852f1361089eb07802083bf583c11c87510476089c0ef4239ac1e03044d389d9002208e400e82df136108e60088943047214bc26782e3003908e64a1823904761d440ef8251934e276211dc179003a06dc265423990b21d444a1802110b2089e113890480e3151403892668107020c0024195894600120c9c3cf126a221c0a587bd0f3620fa0c3c74f000d05c60088d1280131cdc004411f8fda033a00dc3c925d10016002811f0472006a08fc23b030e179c0b883c32782047a0b8c18725ca347a08fc01b02e2047a00dc01b189205c400d8b670476061c3ee88e3114200146118379291e30120b8c1710037061c02e8b31030e001400d805d1af5006e0c6818700ba08ec1e2818728d22f02002c23b04a2006c0c98c490476006c0c980051a3e08ec1e7836d04a5006e11d8005030e09441228c47066a34746de83cf11f100161288245030e0014623805d1b91001600d823b000a06545e0401b80362f0c0c68b3284a708ec0c392d70fb909460c1801b16660914597823b000a2cc2122c011139d05c60c08250803708ec1228171003631246bd814b125e061a00dc01b047505c611d801b0fb205c411d42458476060c00d8b308477004411d8183162d08ee0088b3c8473060c583401b8036061a0c9c0050326061c2d18b3315c61e4c1e89320800b08ec11c81870b46001438493032ad61e3c543423b8472061c002823b09d2305211cc05d030d064e0b881870306064c0c38171030609120c9c05d189505c66e5819302e206560c68b3082e300446248bc11d9a061c10b8b3102e236fcacc88d71c4a347a0c9c1831661061e0088d91030e35e40ca8c45047237140908dbb02e2064a11dc011123a1fea0c3cb2d030e060c6224187802236440c38239831a2cb20c3cc73177d05c60a983350be629040c68bbf030e0cd40b88454830f14bc25682391a3604040a985f3017e03ac3488841262a2d5c6e24171866a06345df836d066a346c19a8153031a2efc08085f3017e061c4228dc704721f1497c85230a361f6a07cc01105cd001611c800501f2310c3bb8c45048a312cab586d711b23054958961b18460cdc60286ed06de05c207cc005188a091462585ff0a8a17c412a83bf0476566c07c85af0ede1b5c60a87a323e6244211dc00516ce001462287dd11b61f3412a85f104a608ec6114255988a168c1288b6706f21efa129c153017d09460c68aa0848b4a6c00887d90a110016002819583062cb2002c0050036060c5994005830208e40028195030609149728b2c849f00443fd424583061de412187b50f8a4a746bc424380224dcc3fd855100131d1400441958fb235545cf89ff13fa179c1bc87dd11b2238c95888a12cea1de49e0877f0662) (ReplayFast.packedGroup 6 0x18e6528be500ba329a02fc4af04f1014e0ae81be809f05fc0e2404784e2141c288828d23e2001201cc2dd01ae00b2018c5f302ba334200bc01705960b2200bd123077a0b22001c0030a5e093a001c24f0006083402384d926ba1b72001c225101a000c00b85f309b6583c12782dd27d212cc029873d0d32018c0ed401780964d7436e824e800706740218003029e200c0ce8003029e176c2f996288007010c0ce85f3017e03640018d6d09b2136c40684b3010a01dc3169266800717cc0c680d7015202fc06680a7006229bc32980d90086060c0b481a323be038c07b80e5271e176403e80a913121b7400182e3041e00e400b813c8073064400b89550e5a031a018c043010a200a001c27904fe12ec06a80db0062022c051806d04f6025c00180bd1042207408688a924c2047c3f294e70556132c307823f02320e3c01c80b3088e153465740378042007449c86b5106100b6016808900be1c0c04d80c3009e01bc03380ed010e01e40778099000e058c323803702ae0a9c50e81ff0982025c03a8ca3105100de01680990186001c323809b078200da03cc009006e037406186b5005a026c4e5800680cf019c03c80c3013600b404e800701221b9a04ec07901861ad404d89ca81231ad401684d10a5a001407e8091009a045a03cc09b006e0304027808900de017c100800904c600b408e86450e0600dc03c80dd02c501be0378036809f00dc027808100df026c06880f8809f00dc00480dd0112017c016812d0186026c3818037000e027423d8647009e02d410c83c103b20564037817d102653e408140c381360224016805f0e0600dc00080c30132001c0e88b9108f622b440d80c5019607a402780c100dd032e912821902b207647bc40c580022e44456881b08f609bc06281e9244a08640ab81d92361031631e80c100f1026604d8099006d019e033809b806e1d6c04d40c3825a09bc076409b806e00b43ab800680bf00b402f8037000e026c04c40c183b2086204dc02d00be001c3ad803680bf00dc3ab805f006d026606e80f88113026404481e3040600b401b80dd2c7e001a04cc08903c6080c01680370136086c04c4089806e022435a80c10e9a272a060c089006e00b400387530186031409389050dce09ec26892a88133001c3a980f881130264016803700020224003875b01f200dc04c8001005a022406e8006811300dc13789b501c1017e10d8218805b002401b808905be250c11c805f01821d5c01680f103f200ca016c089006e0b7c4a1805f03ee1d143ad8757018205b411c8545020a00b43058a0513020e8400080cb01820b7c068825303d2138c6508c7f09860adc09c41058a8a00dc04482df1286017c3ab816d018208e40fc81d51402182c5028341067e19cc22d40f18c16281422f40cb820609bc078408980be000401b82b901ba0634b0780c104a20acc6e98b3f178d019e07c803680bf093c3a88037801200dc00080cb00be019c0028089049e585c1098755046204b2044c067000a017c01b8001019600f4119847b04da04b2033c037003a017c03380070c9a022434c81b0811300dc004806701be02a402f8007000213644c18107031a219c00e86ff034e0db41664067801214c4127405f847600de02f802101120444a958111000a017c085808f006e041423e806682230224004852d0a621b9a085c08902161d2c004852d0dcd042e044874b1021022602f80212c1e022402f802113120832044c0890e921b9a033c09904be019a082c12d04be0472044c007044e017e004830100be23bc04440fd828e04bc23e80c28123031408a847d0285022602f8089036e09ec35a84d102f20132044c6e700bf017c004874f0121017e35a80091382037c3a589ca80a314ac0024037811204140574033805a1d3c00087430eb6007401b80090e3214bc298926b000a01ec067805101120264091822b007200ca028c05100be02bc440811880bf0a7412093bc806f00b43a7875b003a000401b805f000a032c23e80090a5e084c935812c81970224136809880bf14c4004402d800e00b4004805f044e024606f89c10291017e003802d0012017c048822f24d64e142d684a70b1612a4788804b0cb2037c0e589810c36056c31680a1001a351a048c007005a002402f80df039602443ae880d0042027c06581c7240a012407b85591e15032e0168009000e037c02f80910eba194440681830222024e4c685c70be2260422b939b2a4d024639b8065901a007202fc15d03ae2034029c15d00a61b7405480df013e21640eb804b00e2017c45881bf2732063411680fc80bf05740eb818300e21b74a2e85ef16f6284406585cd00be06fc2ac823d044900b60168008809b0e840cd402d85be0b7400389430e321d143a881f703520344000804d0c6601940f4847f03e200b46ca40658122042c04986fb00c9045e3a7827a8223007490b8020820f041c395871d0219041e08380a28213189c11241078e3e043a082c47d023102b6094808d08f202b207dc749030d033e085811108fa042203dc091022e11f40a040078946001c002402f8a620012005c1110982040a004c0cf07be03ec005800900f600bc02e8a9b05aa1b5a07fc01d2bca0082005c02f1552002457e810700f60f2c1ad8435046900260178009155203ec2dc807a801303ec01780cf05aa)) (q (ReplayFast.packedGroup 6 0xcc000948903ca02c207dc0dd01f602a2088c21d01d900ae018801d08f200ac32c93b880a304ec10a403d806207d40e694c30079005e02880168097012c00b4027804e005a044c089002d0196032824e8007000c12740dd81ba093a049c093002d02f605e8016808f011c127410d9836005a019c033049d03ee07d824e821707b400b41098faa093a057c24f015e005a043c087002d005600a8016809f013c00b41078366005a082c24f123a005a053c38d014d040e4cc801681ff062400b40fd931a005a07ac0170d8a093a077c2b1002d03961c6890481c7058400b40d58f8e005a069c7c5002d032e36a824e818b1d3c12740b98e86093a052c737049d028639a824e813b1c2412740998e0e093a048c6db049d023605c801680eb054c00b4073873e005a030c2fb002d015e1ad805680a302f443c403181de00c201bc24b002d00c601c85f300a200c405f820d02a60574b0780368063014403081e100a217cc35a9441134e00c44184071839a01bc23c816480c308ec26c405181ea0014028801c80ab092400b4051853e093a01ac08500f100be328864b01b1003e0e7855f02f50026007802f0012001401a400f819600140dd801d0042194435a93b9014a003c02485f1131a0962025c005003a2634328819e806b032c00e865101fd009e0c48249017a0fcc01a40138f460892006c24705a5001632c804b00264ee440680df049e009c00993850cb2012c9dc808d13022034038819d001a0014ad0815b135e00bc071400d8b16021407e400582be004c013827f033a012c32c8981270a02449dc808d101a0144017804b0cb201c40ce800500aa01e40398029014200342ef4051a7720212013c80d018a02a4028819d009619644c08013270a02449dc8075004e01cc03080df019a039203ac6590096203400993b900a2031403a4091803203dc0ad40518026196402593b900a1004e127801300fa035446180990cb2012c04e86dd101a0b6405480130032260403e80710ab202442b480c1059e27642e681030449024640682d9002601dc0698078802719640258981033a056c009809d0c5a12cc12786dd01a62762028c0851019004e0258659130206740ad824f00fa0264657865900962604406819d05b21b7402880910152036400988590d760424757876c8207004c03c879d2421004e00984db0962070207ec02f000900e601c824e813f02a404f807881f30fcc00b40818e92093a02dc08100f2016ca7694ff01b203b413c4081a996529c9f180d880030004040812b0d5206ba032c2d9035a007202cc059242201e2009c24f0072188430a801300ca036491e822480cb1a4c03284d881db194c501405580aa0012074c38d037903960028195045e02349c240e380e6016400240e184f2088406c40df8122093a068c0d1049d03663ae824e81ab034c0df409b842e15c415c80b500eb036c03c40538b8601d200bc01701d2014a00bc0e301aa005c0608c1080a7038c00b80d51a89005e0608017185e038c68183cf00a603ac06f873301b1014e00b8d0301b2030400b8c2f01c60f3c06f810100a635fc07085e5027e51346c088d7019205dc05a80f1049e1c2406884fc802f036402e80df01c60304070824f01b2039407885ab280e235c45a85e700a630941bc80ed0136309c2838039005e005c376943d26fe02d42ba883500f1005e06080df01c603640728185002d026e126809b27a503c62e3821081db038412780c101be038c1bc80d90b56501c47188a11802348446b88b50bce014c612843b106e2f7c0e180ed184e1f543848623002f005ca0b40ed8a22245c66782a3056e0b92029c0d901da03bc12780e500a60832077c0d3049d03b606f80c1185e040407185a501c2501c12788d70192340c1e786910dbe05da074c05d01b1038606080e901b203840768a1f01be288c6368c2e81db037c06c87dd11ae4b3c02e85fd180103a6141825501be16ac94380d881cb037c2d594070f9a236a071c0d90506030402e826481c333ac61840df80fa2eac06c805d01822d8a06ec02f0329036e017824e81ab030406c807d01aa01f406c89df12c62eaa06ac0d516c5036606c80c11b0a30ac14080db005a01a4680812481b7093c1408d85018230ac1bc81011afa034c0df87790349036603e8ba881af093427f40d581822b3ca0b4097849a13ea004c097001100be0178008810b0214004408381060022069c52f001103462948008819b034c00440cb81ba0022063c0d9001101fe03f8008818b0b5c004407780ee0022061c0cd001103060c18008807300e400440bd873e04ca05dc131032901362ff804c816706840ef40af82fe0552053c89504e502962398456813b11cc22e4005894e001204dc525000902662248004812f14b400240918d320012042c085000902362d6800480e711ac002405588d2001200ac1fb0029000e03e80550006088a02acc4f04e20b640d581d916da0db41118073043a0152039c2d90356076404880558e32015402b808d04f21cdc039927901e5023602a8001031e130c0dc853101190246102821f006502262ec85db014a02ea043c11301d101f60c6800880f3037c00440758ba202fa037c12d01da09a408c402b825a00ac08c406d815e00ac0a8406785460a8444e401f8f3e010c00f82fd02d221e200bc2e1002d) (q (ReplayFast.packedGroup 6 0x3d40848013122e0b0402e82bc80270a3402e82928023001c00681ab035a000c01c81cb044a1e8c013400d800600e40038033003a0244008400b800e002c0488003007200cc0068011844a03e4057400f80fa09f2006c07d19fe00c400480c10002001c16d800b00fa003c0428511012201fc9dc81d9058e030c0638007000200e48bf911f1f1a3f1400694f4801f030c063806900020024a8081d300a2003c05285070a22179402380d70aca0a42007c0070072447c85b8fc5291202048c4400b80fa003c00580390452030c06381cb01820044455801924f602741124011801e001c001803901520154114801d018e00cc0e5807700ca081c0708029013a02640e0804f003e0972007c00b000e00e4054801d000a031c0008009018201f40078011043a038401286ed122e0b0c148401180020024007801111b63f82008c0090002003c2f280c700d200e4457801105220a3c41b82928023245c24486ed0cf20362007c031050e0ab413b82af016e118a005c0850106001c01c801d000a031c0008031018209f416d82d10049001e0008039000e00b406380c3045200f400e80a90076269c4c380d900da1aec01580851406185432b80970e2e0134018801d1286065c008816703b9001e0168031000e187c0008039018e030c088803d0102008405281650d6a049c05986e9012a00bc038806f010a4d44a8182b5001e079c0f98f30800f00040048003007200b406380c3007a004c01880ed130e530c0218653010a023c9dc851108f205bc13b4001800200b4003800b0002000c01c80e7002700c40bc8021036e269c35a86e90c9e073c09a81670219001e01880010016187c03e80c1001200e41ac800700d2031c061803d0222008404080a50d6a049c0b286e9012a00bc038806f006a4d44a81800f058a0aec5ee950d16e9003e0ba8f191e8e482c79a400b8072000400380c7018608a400e803d130e01b401580350045001e01680018062000c03e80c1001200e40e580330002006c0098079001e005400e80a9013e00dc003864d0cd2005c16887ff008a0094a93892300c604143ee800b00d6278c46b809b180d005e32681eb0412005a01bc039002a007400180c100fa000400d801300f2003c01b403f81f2089201bc27d043e001a00ac0390006030403e80010036004c03c800f0102001a007c0310396001400e802101220154007827d002a059ca0c804b0c5a037c0e440158062001400e8091030a024c050810a801f001403a800f009254a401b400f80620244b3380bd001d004e00080390026001400a801c802700040018013002a017c0b58043100603fc1124015812200e40e5800300ea01f40108055002a09f403b807f0052021c07b8787020603d4112401580ea00540208053006f061407893db0269005602a80910c5202f40e7817b0afa1e1c07b888a8027030c00d8001000600e400e80a9045205ac8ef8015006e004c112803501f2016c1aa40378036000403e8003002602b4168803903960074054806503d6001402a8017040e001a00dc00301de000601b8039000600240e5803300fa0b1c06280db0a06526406680c70036001411292d7077e00fc32681ad20c202e4000403f81a602e43be4037806e00c401f801b000a01f41638cff0182002400180251246015c1e6941680af00c407195d1282e02ac3bc8bbd18a100fe018801b000a01f41638cff018200241df8037004a505c49140378036001403e82c719fe0244040800700861ffc0568084803701f467f8039000600cc0e5801d0042089404880550bfe02bc3138073018a073c0bd87871b36156c02c862c801300c400d80c118c2313c03e8b6d000601d400480bf0be2569c3d540098062030400d8c4f000601f400485ed16da31841bc85ab00ea03ac0b387a706e615143bc893d181615dc63183bf0792041c0828c18803700c403e80c10012006c5e292c9257a299c5358c6c806700dc06580a8803700c4019800300fa0304004803917a63754080807b1aca34e41b183cb19fe015c00d803f112e1fb4064806701e501ee01880d30bfe01d408280f9011247ec6a38372806700c400495a326463492005c2bf0331002606082710062029c152400380620024063803900f601f406087bd001600cc0588271189e2db41e185ed019e226495887d30d8600740018be9057e022c26180a2819f352413840b18066030403e80cf001500ce01c80c100fa002400587bd0186052c1ed80b102e6224401940b180622f143de93c7107e223401940a78242095a019c3db02960e4c11b802103224d640da400b814e052c058814b0015002603e80c1001200cc053cc0b01ca4b9405340e596be505c130403380fa00240a5803301632e5413a83c5217900ce0a5807d0012002e02e800b108e2e62005c3c502e1002601880c1001600241388c4f18c20f0c2de40098062002c03e80c1178a1ef401c807b0012052c1ed9515107e22341c982370152020407d400980120014019400b8062179c03d807d018200e4067805d02960f6c9e480b1108e248c5ec813f179a034404e803300f2001405a81930016043a067c0cf07864b94a0b8b70819f4b9413940b180ba052c1ed8847050901ee01c802d018e02c40c580a9130e01ea058c0e501ce008203dc0e503de0362019c0e900f100060fe80cf00f6) (ReplayFast.packedGroup 3 0x48a00c401c800b000a01e405a800300020024060807d05b6001c13584e904e5001e02e828502e2096cacc810107c24b6a002c03101b60024281949911b6239c46b88b501a2000c00080c105b6004c667800504e602dc0b840058b420174b20826a800700c400580070002002400180c100fa00340028011001e0b6c1688045002a036c06e80810049005616880050a22150400a85f101fa20ec07780ba802b00c46c3828904ce0dc41454011800e0034002800300ea030400580390066072c0008009035a004410f80dd007e005406a80610119005601882db0c0a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34394 : (runProg 6 (evenMask 217) (s34394,get4 s34394 0) p34394).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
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
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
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
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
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
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1078 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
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
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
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
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1257 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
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
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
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
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1548 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1553 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1567 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1581 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1583 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1584 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1585 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1586 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1587 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1588 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1589 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1590 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1591 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1592 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1598 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1611 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1654 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1655 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1656 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1658 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1659 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1660 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1661 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1662 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1663 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1664 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1665 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1666 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1667 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1668 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1669 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1670 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1671 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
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
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1776 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1801 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1857 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1861 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1878 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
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
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1980 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1983 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1986 := (m.upC 37 1 [33, 45, 53] (by decide))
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
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2029 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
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
  have Z2060 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2061 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2063 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2066 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2072 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2074 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2075 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2078 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2085 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2087 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2088 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2091 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2094 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2102 := (m.sepC 40 (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2113 := (m.upC 40 0 [42, 44, 32] (by decide))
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
  have Z2198 := (m.upC 41 1 [45, 33, 57] (by decide))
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
  have Z2217 := (m.upC 42 0 [40, 58] (by decide))
  have Z2221 := (m.upC 42 0 [46, 10] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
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
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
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
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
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
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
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
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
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
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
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
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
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
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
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
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3238 := (m.upC 62 1 [63, 60, 58] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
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
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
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
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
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
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3973 := (m.poolC true [7, 11] [16] 0 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3993 := (m.poolC true [7, 22] [16] 0 0 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4007 := (m.poolC true [7, 28] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4011 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4015 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4019 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4023 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4221 := (m.poolC true [14, 37] [16] 0 0 (by decide))
  have Z4223 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4313 := (m.poolC true [21, 22] [16] 0 0 (by decide))
  have Z4315 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4329 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4331 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4338 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4365 := (m.poolC true [21, 62] [16] 0 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4377 := (m.poolC true [22, 28] [16] 0 0 (by decide))
  have Z4378 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 28] [32] 0 0 (by decide))
  have Z4380 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4389 := (m.poolC true [22, 37] [16] 0 0 (by decide))
  have Z4391 := (m.poolC true [22, 37] [32] 0 0 (by decide))
  have Z4392 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4411 := (m.poolC true [22, 59] [32] 0 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4477 := (m.poolC true [26, 35] [16] 0 0 (by decide))
  have Z4479 := (m.poolC true [26, 35] [32] 0 0 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4541 := (m.poolC true [28, 59] [16] 0 0 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [28, 59] [32] 0 0 (by decide))
  have Z4544 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4673 := (m.poolC true [41, 47] [16] 0 0 (by decide))
  have Z4675 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4697 := (m.poolC true [47, 59] [16] 0 0 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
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
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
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
  have Z5561 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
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
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5903 := (m.poolC false [20] [40, 46] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 17] [40] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 24] [40] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [40] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 33] [40] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 39] [40] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 33] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6308 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [17, 27] [40] 1 0 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6342 := (m.poolC false [17, 57] [40] 1 0 (by decide))
  have Z6344 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6364 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6418 := (m.poolC false [20, 30] [40] 1 0 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6494 := (m.poolC false [24, 27] [40] 1 0 (by decide))
  have Z6496 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6506 := (m.poolC false [24, 33] [40] 1 0 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6526 := (m.poolC false [24, 57] [40] 1 0 (by decide))
  have Z6528 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6561 := (m.poolC false [27, 57] [40] 0 0 (by decide))
  have Z6562 := (m.poolC false [27, 57] [40] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6576 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6584 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6630 := (m.poolC false [33, 39] [40] 1 0 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6646 := (m.poolC false [33, 57] [40] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 53] [40] 1 0 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 30, 53] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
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
  have Z6982 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 30, 57] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 20, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 29, 57] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 30, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 30] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 30, 57] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [17, 24, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [17, 30, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [20, 30, 39] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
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
  have Z7665 := (m.poolC false [23, 30, 57] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 27, 30] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 27, 54] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 30, 57] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [24, 33, 54] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 30, 57] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 54, 57] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [29, 30, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [29, 30, 57] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [30, 33, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [30, 39, 57] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [30, 51, 53] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [30, 53, 57] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  intro h8 h16 h26 h30 h62 h64 h70 h78 h80 h87 h90 h112 h124 h126 h128
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s34394 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3319,Z7228,(R u1 Z3 1)⟩,⟨Z1009,Z4480,Z1009,Z1009⟩,⟨Z1630,(R Z5224 u87 87),Z1630,Z1630⟩,⟨(R u109 (R u107 Z2421 107) 109),(R Z6050 u70 70),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩⟩,⟨⟨Z183,Z3566,(R Z7456 u30 30),Z183⟩,⟨Z1136,(R Z4740 u8 8),Z1136,Z1136⟩,⟨Z1857,(R Z5336 u87 87),Z1857,Z1857⟩,⟨Z2646,(R Z6586 u30 30),Z2646,Z2646⟩⟩,⟨⟨(R u43 Z519 43),Z3816,(R Z7603 u30 30),(R u43 Z519 43)⟩,⟨(R Z1301 u90 90),(R (R Z4846 u8 8) u124 124),(R Z1301 u90 90),(R Z1301 u90 90)⟩,⟨Z2048,(R (R Z5537 u87 87) u112 112),Z2048,Z2048⟩,⟨Z2815,(R Z6850 u30 30),Z2815,Z2815⟩⟩,⟨⟨(R u80 (R u78 Z804 78) 80),Z4096,Z7749,(R u80 (R u78 Z804 78) 80)⟩,⟨Z1447,Z4955,Z1447,Z1447⟩,⟨(R u107 Z2229 107),(R Z5735 u124 124),(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨(R u62 (R u26 Z2965 26) 62),(R Z6985 u70 70),(R u62 (R u26 Z2965 26) 62),(R u62 (R u26 Z2965 26) 62)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3375,Z7253,(R u65 Z29 65)⟩,⟨Z1031,(R Z4542 u124 124),Z1031,Z1031⟩,⟨(R u80 Z1663 80),Z5258,(R u80 Z1663 80),(R u80 Z1663 80)⟩,⟨(R u113 Z2512 113),Z6298,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3619,Z7497,(R u65 Z233 65)⟩,⟨Z1157,(R Z4775 u8 8),Z1157,Z1157⟩,⟨Z1885,Z5390,Z1885,Z1885⟩,⟨(R Z2678 u124 124),(R Z6739 u30 30),(R Z2678 u124 124),(R Z2678 u124 124)⟩⟩,⟨⟨(R Z587 u16 16),Z3868,Z7647,(R Z587 u16 16)⟩,⟨(R (R u26 Z1329 26) u30 30),(R Z4864 u8 8),(R (R u26 Z1329 26) u30 30),(R (R u26 Z1329 26) u30 30)⟩,⟨Z2078,(R Z5558 u87 87),Z2078,Z2078⟩,⟨Z2846,(R Z6904 u70 70),Z2846,Z2846⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4221,(R Z7774 u30 30),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1506,Z4994,Z1506,Z1506⟩,⟨(R u43 Z2247 43),(R Z5765 u124 124),(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨(R u107 Z3042 107),(R (R Z7007 u30 30) u70 70),(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3463,Z7405,(R u65 Z63 65)⟩,⟨Z1064,(R Z4602 u112 112),Z1064,Z1064⟩,⟨Z1742,Z5278,Z1742,Z1742⟩,⟨(R u49 Z2530 49),Z6402,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z335,Z3707,(R Z7532 u30 30),Z335⟩,⟨Z1208,(R (R Z4794 u8 8) u112 112),Z1208,Z1208⟩,⟨Z1956,(R Z5451 u124 124),Z1956,Z1956⟩,⟨Z2731,Z6788,Z2731,Z2731⟩⟩,⟨⟨Z611,(R Z3984 u8 8),Z7673,Z611⟩,⟨Z1395,(R (R Z4884 u8 8) u112 112),Z1395,Z1395⟩,⟨(R u45 (R u43 Z2103 43) 45),Z5653,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨Z2873,(R Z6942 u70 70),Z2873,Z2873⟩⟩,⟨⟨Z958,(R Z4302 u124 124),Z7813,Z958⟩,⟨Z1573,(R Z5026 u124 124),Z1573,Z1573⟩,⟨(R u45 Z2312 45),(R Z5797 u112 112),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R u109 Z3143 109),(R Z7128 u30 30),(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3519,Z7434,(R u65 Z126 65)⟩,⟨Z1099,Z4690,Z1099,Z1099⟩,⟨Z1784,(R (R Z5304 u112 112) u124 124),Z1784,Z1784⟩,⟨(R u49 Z2578 49),Z6486,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R u1 Z414 1),Z3763,Z7578,(R u1 Z414 1)⟩,⟨Z1247,(R (R Z4816 u8 8) u87 87),Z1247,Z1247⟩,⟨Z1996,Z5487,Z1996,Z1996⟩,⟨(R Z2781 u126 126),(R Z6820 u30 30),(R Z2781 u126 126),(R Z2781 u126 126)⟩⟩,⟨⟨(R u80 (R u78 Z700 78) 80),(R Z4024 u8 8),Z7715,(R u80 (R u78 Z700 78) 80)⟩,⟨(R u26 Z1417 26),Z4925,(R u26 Z1417 26),(R u26 Z1417 26)⟩,⟨Z2202,Z5697,Z2202,Z2202⟩,⟨(R u49 Z2902 49),(R Z6964 u70 70),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨Z993,(R Z4380 u87 87),Z993,Z993⟩,⟨Z1589,Z5198,Z1589,Z1589⟩,⟨Z2329,(R Z5851 u124 124),Z2329,Z2329⟩,⟨(R Z3236 u64 64),Z7192,(R Z3236 u64 64),(R Z3236 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3324,Z7236,(R u1 Z11 1)⟩,⟨Z1019,(R Z4496 u112 112),Z1019,Z1019⟩,⟨(R (R (R Z1649 u16 16) u30 30) u64 64),(R Z5229 u87 87),(R (R (R Z1649 u16 16) u30 30) u64 64),(R (R (R Z1649 u16 16) u30 30) u64 64)⟩,⟨(R (R Z2459 u16 16) u64 64),(R (R Z6068 u30 30) u70 70),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩⟩,⟨⟨Z188,Z3578,Z7466,Z188⟩,⟨(R Z1144 u70 70),(R Z4744 u8 8),(R Z1144 u70 70),(R Z1144 u70 70)⟩,⟨Z1862,Z5353,Z1862,Z1862⟩,⟨Z2651,Z6646,Z2651,Z2651⟩⟩,⟨⟨(R u107 Z542 107),Z3825,Z7614,(R u107 Z542 107)⟩,⟨Z1306,(R Z4851 u8 8),Z1306,Z1306⟩,⟨Z2052,(R Z5543 u87 87),Z2052,Z2052⟩,⟨Z2821,(R Z6854 u30 30),Z2821,Z2821⟩⟩,⟨⟨(R u80 Z809 80),(R Z4110 u124 124),Z7754,(R u80 Z809 80)⟩,⟨(R Z1464 u124 124),Z4965,(R Z1464 u124 124),(R Z1464 u124 124)⟩,⟨(R u107 Z2234 107),(R Z5747 u124 124),(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R (R Z2996 u90 90) u124 124),(R Z6993 u70 70),(R (R Z2996 u90 90) u124 124),(R (R Z2996 u90 90) u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3384,(R Z7261 u30 30),(R u65 Z34 65)⟩,⟨Z1035,Z4554,Z1035,Z1035⟩,⟨(R u128 (R u80 Z1667 80) 128),Z5262,(R u128 (R u80 Z1667 80) 128),(R u128 (R u80 Z1667 80) 128)⟩,⟨(R u113 Z2517 113),Z6308,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R (R Z268 u8 8) u14 14),Z3635,Z7507,(R (R Z268 u8 8) u14 14)⟩,⟨Z1161,(R (R Z4779 u8 8) u112 112),Z1161,Z1161⟩,⟨Z1889,(R Z5403 u112 112),Z1889,Z1889⟩,⟨(R u49 Z2682 49),Z6753,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u80 Z596 80),Z3876,(R Z7652 u30 30),(R u80 Z596 80)⟩,⟨Z1361,(R Z4869 u8 8),Z1361,Z1361⟩,⟨Z2085,(R (R Z5563 u87 87) u124 124),Z2085,Z2085⟩,⟨Z2853,(R (R Z6908 u30 30) u70 70),Z2853,Z2853⟩⟩,⟨⟨Z906,Z4232,(R Z7779 u30 30),Z906⟩,⟨Z1513,(R Z5007 u112 112),Z1513,Z1513⟩,⟨(R u43 Z2251 43),(R Z5771 u124 124),(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨Z3067,(R Z7018 u70 70),Z3067,Z3067⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3488,Z7413,(R u65 Z70 65)⟩,⟨Z1076,Z4628,Z1076,Z1076⟩,⟨Z1768,(R Z5282 u124 124),Z1768,Z1768⟩,⟨(R u113 Z2550 113),Z6418,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R Z351 u87 87),Z3713,(R Z7536 u30 30),(R Z351 u87 87)⟩,⟨Z1219,(R (R Z4799 u8 8) u87 87),Z1219,Z1219⟩,⟨Z1967,(R Z5461 u124 124),Z1967,Z1967⟩,⟨(R u62 Z2749 62),Z6796,(R u62 Z2749 62),(R u62 Z2749 62)⟩⟩,⟨⟨(R u45 Z633 45),(R (R Z3995 u8 8) u87 87),Z7683,(R u45 Z633 45)⟩,⟨Z1403,(R Z4890 u8 8),Z1403,Z1403⟩,⟨(R u109 (R u107 Z2140 107) 109),Z5664,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨(R u128 Z2877 128),(R Z6949 u70 70),(R u128 Z2877 128),(R u128 Z2877 128)⟩⟩,⟨⟨Z970,Z4326,Z7838,Z970⟩,⟨Z1577,(R Z5033 u124 124),Z1577,Z1577⟩,⟨(R u109 Z2316 109),(R Z5811 u124 124),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R u109 Z3151 109),(R Z7138 u30 30),(R u109 Z3151 109),(R u109 Z3151 109)⟩⟩⟩,⟨⟨⟨Z141,Z3531,Z7440,Z141⟩,⟨Z1107,(R (R Z4698 u112 112) u124 124),Z1107,Z1107⟩,⟨(R u107 Z1818 107),Z5316,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u113 Z2603 113),Z6518,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z455,Z3769,Z7586,Z455⟩,⟨(R Z1252 u87 87),(R (R Z4820 u8 8) u87 87),(R Z1252 u87 87),(R Z1252 u87 87)⟩,⟨Z2020,(R Z5521 u87 87),Z2020,Z2020⟩,⟨(R Z2785 u126 126),Z6825,(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩,⟨⟨(R u80 (R u78 Z713 78) 80),(R Z4036 u8 8),(R Z7733 u30 30),(R u80 (R u78 Z713 78) 80)⟩,⟨Z1423,Z4929,Z1423,Z1423⟩,⟨(R u43 Z2212 43),(R Z5702 u124 124),(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨(R u113 Z2934 113),(R Z6971 u70 70),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z997,(R Z4391 u87 87),Z997,Z997⟩,⟨Z1598,(R Z5203 u112 112),Z1598,Z1598⟩,⟨(R u45 Z2334 45),(R (R Z5867 u112 112) u124 124),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨(R u128 Z3242 128),Z7196,(R u128 Z3242 128),(R u128 Z3242 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3339,Z7242,(R u65 Z21 65)⟩,⟨Z1023,Z4520,Z1023,Z1023⟩,⟨(R u80 Z1654 80),Z5247,(R u80 Z1654 80),(R u80 Z1654 80)⟩,⟨(R u49 Z2495 49),(R Z6094 u70 70),(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨Z192,Z3595,Z7477,Z192⟩,⟨Z1149,(R (R Z4748 u8 8) u124 124),Z1149,Z1149⟩,⟨Z1870,Z5372,Z1870,Z1870⟩,⟨Z2660,(R Z6718 u70 70),Z2660,Z2660⟩⟩,⟨⟨(R u107 Z551 107),Z3858,(R Z7634 u30 30),(R u107 Z551 107)⟩,⟨(R u26 Z1315 26),(R Z4855 u8 8),(R u26 Z1315 26),(R u26 Z1315 26)⟩,⟨Z2060,(R Z5547 u87 87),Z2060,Z2060⟩,⟨(R Z2836 u87 87),Z6869,(R Z2836 u87 87),(R Z2836 u87 87)⟩⟩,⟨⟨(R u80 (R u78 Z817 78) 80),(R Z4200 u87 87),Z7760,(R u80 (R u78 Z817 78) 80)⟩,⟨(R Z1489 u30 30),(R Z4971 u87 87),(R Z1489 u30 30),(R Z1489 u30 30)⟩,⟨(R u107 Z2238 107),(R Z5756 u112 112),(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R u43 Z3002 43),(R Z6997 u70 70),(R u43 Z3002 43),(R u43 Z3002 43)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3432,Z7276,(R u1 Z38 1)⟩,⟨Z1039,Z4566,Z1039,Z1039⟩,⟨(R u128 (R u80 Z1671 80) 128),Z5267,(R u128 (R u80 Z1671 80) 128),(R u128 (R u80 Z1671 80) 128)⟩,⟨Z2522,(R Z6316 u30 30),Z2522,Z2522⟩⟩,⟨⟨(R Z272 u14 14),Z3656,(R Z7522 u30 30),(R Z272 u14 14)⟩,⟨Z1165,(R Z4784 u8 8),Z1165,Z1165⟩,⟨(R u109 Z1924 109),(R Z5420 u87 87),(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R u113 Z2712 113),Z6762,(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨(R u80 Z603 80),Z3881,(R Z7656 u30 30),(R u80 Z603 80)⟩,⟨Z1381,(R (R Z4873 u8 8) u124 124),Z1381,Z1381⟩,⟨Z2094,(R (R Z5572 u87 87) u112 112),Z2094,Z2094⟩,⟨(R Z2864 u64 64),(R Z6932 u70 70),(R Z2864 u64 64),(R Z2864 u64 64)⟩⟩,⟨⟨(R Z930 u90 90),(R Z4242 u124 124),(R Z7785 u30 30),(R Z930 u90 90)⟩,⟨Z1517,Z5013,Z1517,Z1517⟩,⟨(R u107 Z2277 107),(R (R Z5780 u112 112) u124 124),(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨(R Z3077 u64 64),(R Z7073 u30 30),(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3496,Z7421,(R u1 Z91 1)⟩,⟨(R Z1089 u87 87),Z4652,(R Z1089 u87 87),(R Z1089 u87 87)⟩,⟨Z1774,(R Z5289 u124 124),Z1774,Z1774⟩,⟨(R u113 Z2554 113),Z6434,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R u80 Z387 80),Z3733,Z7567,(R u80 Z387 80)⟩,⟨(R Z1226 u8 8),(R Z4805 u8 8),(R Z1226 u8 8),(R Z1226 u8 8)⟩,⟨Z1983,Z5467,Z1983,Z1983⟩,⟨Z2757,Z6801,Z2757,Z2757⟩⟩,⟨⟨(R u109 (R u78 Z653 78) 109),(R Z4008 u8 8),Z7691,(R u109 (R u78 Z653 78) 109)⟩,⟨Z1409,(R (R (R Z4895 u8 8) u112 112) u124 124),Z1409,Z1409⟩,⟨Z2176,(R Z5669 u124 124),Z2176,Z2176⟩,⟨(R u128 Z2881 128),(R Z6953 u70 70),(R u128 Z2881 128),(R u128 Z2881 128)⟩⟩,⟨⟨(R Z984 u87 87),(R Z4352 u112 112),(R Z984 u87 87),(R Z984 u87 87)⟩,⟨Z1581,(R Z5044 u124 124),Z1581,Z1581⟩,⟨(R u109 Z2321 109),(R Z5825 u124 124),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R (R u62 (R Z3181 u30 30) 62) u64 64),(R Z7142 u30 30),(R (R u62 (R Z3181 u30 30) 62) u64 64),(R (R u62 (R Z3181 u30 30) 62) u64 64)⟩⟩⟩,⟨⟨⟨Z165,Z3550,Z7447,Z165⟩,⟨(R Z1121 u30 30),(R Z4712 u124 124),(R Z1121 u30 30),(R Z1121 u30 30)⟩,⟨Z1833,(R Z5322 u112 112),Z1833,Z1833⟩,⟨(R u113 Z2614 113),Z6554,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u26 Z475 26),Z3793,Z7593,(R u26 Z475 26)⟩,⟨(R u26 Z1258 26),(R (R Z4825 u8 8) u87 87),(R u26 Z1258 26),(R u26 Z1258 26)⟩,⟨Z2032,(R (R Z5527 u87 87) u112 112),Z2032,Z2032⟩,⟨Z2795,Z6840,Z2795,Z2795⟩⟩,⟨⟨(R Z746 u16 16),Z4056,(R Z7737 u30 30),(R Z746 u16 16)⟩,⟨(R u26 Z1427 26),(R Z4934 u124 124),(R u26 Z1427 26),(R u26 Z1427 26)⟩,⟨(R u43 Z2221 43),Z5711,(R u43 Z2221 43),(R u43 Z2221 43)⟩,⟨Z2949,(R Z6975 u70 70),Z2949,Z2949⟩⟩,⟨⟨Z1001,(R Z4408 u87 87),Z1001,Z1001⟩,⟨Z1610,Z5211,Z1610,Z1610⟩,⟨(R u109 (R u78 Z2362 78) 109),Z5984,(R u109 (R u78 Z2362 78) 109),(R u109 (R u78 Z2362 78) 109)⟩,⟨(R u128 Z3299 128),Z7205,(R u128 Z3299 128),(R u128 Z3299 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3357,Z7249,(R u65 Z25 65)⟩,⟨Z1027,Z4532,Z1027,Z1027⟩,⟨(R u80 Z1659 80),(R Z5253 u112 112),(R u80 Z1659 80),(R u80 Z1659 80)⟩,⟨(R u113 Z2508 113),Z6186,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨(R u1 Z200 1),Z3615,Z7491,(R u1 Z200 1)⟩,⟨Z1153,(R (R Z4770 u8 8) u87 87),Z1153,Z1153⟩,⟨Z1878,(R Z5377 u112 112),Z1878,Z1878⟩,⟨Z2673,(R Z6724 u70 70),Z2673,Z2673⟩⟩,⟨⟨(R u107 Z558 107),Z3862,(R Z7643 u30 30),(R u107 Z558 107)⟩,⟨(R u26 Z1322 26),(R Z4860 u8 8),(R u26 Z1322 26),(R u26 Z1322 26)⟩,⟨(R Z2072 u8 8),(R Z5552 u87 87),(R Z2072 u8 8),(R Z2072 u8 8)⟩,⟨Z2840,(R Z6889 u70 70),Z2840,Z2840⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4212,(R Z7770 u30 30),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1497,(R (R Z4976 u87 87) u124 124),Z1497,Z1497⟩,⟨Z2242,Z5761,Z2242,Z2242⟩,⟨(R u43 Z3016 43),(R (R Z7003 u30 30) u70 70),(R u43 Z3016 43),(R u43 Z3016 43)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3437,Z7288,(R u1 Z42 1)⟩,⟨Z1044,Z4576,Z1044,Z1044⟩,⟨(R u113 (R u65 Z1714 65) 113),Z5271,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u49 Z2526 49),Z6344,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R Z321 u8 8),Z3683,Z7526,(R Z321 u8 8)⟩,⟨Z1201,(R Z4790 u8 8),Z1201,Z1201⟩,⟨Z1939,(R (R Z5426 u87 87) u112 112),Z1939,Z1939⟩,⟨(R u113 Z2719 113),Z6783,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z607,(R Z3973 u8 8),Z7662,Z607⟩,⟨Z1387,(R Z4879 u8 8),Z1387,Z1387⟩,⟨(R Z2099 u112 112),(R (R (R Z5578 u87 87) u112 112) u124 124),(R Z2099 u112 112),(R Z2099 u112 112)⟩,⟨Z2869,(R Z6936 u70 70),Z2869,Z2869⟩⟩,⟨⟨(R Z934 u90 90),Z4254,(R Z7792 u30 30),(R Z934 u90 90)⟩,⟨(R u78 Z1553 78),Z5017,(R u78 Z1553 78),(R u78 Z1553 78)⟩,⟨(R u45 Z2301 45),Z5790,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R u62 (R u45 Z3111 45) 62),(R Z7098 u30 30),(R u62 (R u45 Z3111 45) 62),(R u62 (R u45 Z3111 45) 62)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3503,Z7428,(R u65 Z116 65)⟩,⟨(R Z1094 u87 87),(R Z4673 u112 112),(R Z1094 u87 87),(R Z1094 u87 87)⟩,⟨Z1779,Z5299,Z1779,Z1779⟩,⟨(R u113 Z2558 113),Z6456,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R u80 Z397 80),Z3759,Z7572,(R u80 Z397 80)⟩,⟨Z1240,(R (R Z4810 u8 8) u124 124),Z1240,Z1240⟩,⟨(R Z1992 u70 70),Z5472,(R Z1992 u70 70),(R Z1992 u70 70)⟩,⟨Z2772,Z6810,Z2772,Z2772⟩⟩,⟨⟨(R u109 Z660 109),(R Z4016 u8 8),(R Z7697 u30 30),(R u109 Z660 109)⟩,⟨Z1413,(R (R Z4902 u8 8) u124 124),Z1413,Z1413⟩,⟨Z2196,(R Z5682 u112 112),Z2196,Z2196⟩,⟨Z2885,(R Z6960 u70 70),Z2885,Z2885⟩⟩,⟨⟨Z989,(R Z4376 u87 87),Z989,Z989⟩,⟨Z1585,(R Z5055 u124 124),Z1585,Z1585⟩,⟨(R u109 Z2325 109),(R Z5832 u124 124),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3211,Z7161,Z3211,Z3211⟩⟩⟩,⟨⟨⟨Z174,Z3559,Z7451,Z174⟩,⟨Z1128,(R Z4735 u8 8),Z1128,Z1128⟩,⟨Z1849,(R Z5329 u87 87),Z1849,Z1849⟩,⟨Z2628,(R Z6574 u30 30),Z2628,Z2628⟩⟩,⟨⟨(R u78 Z498 78),Z3800,(R Z7599 u30 30),(R u78 Z498 78)⟩,⟨Z1292,(R Z4841 u8 8),Z1292,Z1292⟩,⟨Z2043,(R Z5533 u87 87),Z2043,Z2043⟩,⟨Z2809,Z6844,Z2809,Z2809⟩⟩,⟨⟨(R u80 Z755 80),Z4082,Z7742,(R u80 Z755 80)⟩,⟨Z1432,Z4944,Z1432,Z1432⟩,⟨(R u43 Z2225 43),(R Z5720 u112 112),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨(R u62 (R u26 Z2959 26) 62),(R Z6979 u70 70),(R u62 (R u26 Z2959 26) 62),(R u62 (R u26 Z2959 26) 62)⟩⟩,⟨⟨Z1005,(R Z4420 u87 87),Z1005,Z1005⟩,⟨(R Z1619 u87 87),(R Z5217 u112 112),(R Z1619 u87 87),(R Z1619 u87 87)⟩,⟨(R u45 (R u43 Z2394 43) 45),Z6006,(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,⟨(R u128 (R (R Z3315 u112 112) u124 124) 128),(R Z7218 u30 30),(R u128 (R (R Z3315 u112 112) u124 124) 128),(R u128 (R (R Z3315 u112 112) u124 124) 128)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3320,(R Z7229 u30 30),(R u1 Z4 1)⟩,⟨Z1016,Z4484,Z1016,Z1016⟩,⟨(R (R Z1646 u16 16) u30 30),(R Z5225 u87 87),(R (R Z1646 u16 16) u30 30),(R (R Z1646 u16 16) u30 30)⟩,⟨(R Z2456 u64 64),(R Z6058 u70 70),(R Z2456 u64 64),(R Z2456 u64 64)⟩⟩,⟨⟨Z185,Z3569,(R Z7457 u30 30),Z185⟩,⟨Z1139,(R Z4741 u8 8),Z1139,Z1139⟩,⟨Z1858,(R (R Z5337 u87 87) u124 124),Z1858,Z1858⟩,⟨Z2648,(R Z6588 u30 30),Z2648,Z2648⟩⟩,⟨⟨(R u43 Z521 43),Z3817,Z7606,(R u43 Z521 43)⟩,⟨(R Z1302 u90 90),(R Z4848 u8 8),(R Z1302 u90 90),(R Z1302 u90 90)⟩,⟨Z2049,(R (R Z5539 u87 87) u124 124),Z2049,Z2049⟩,⟨Z2816,(R Z6851 u30 30),Z2816,Z2816⟩⟩,⟨⟨(R u80 (R u78 Z805 78) 80),Z4098,Z7750,(R u80 (R u78 Z805 78) 80)⟩,⟨(R Z1460 u90 90),Z4956,(R Z1460 u90 90),(R Z1460 u90 90)⟩,⟨(R u107 Z2230 107),(R Z5740 u124 124),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R (R Z2993 u124 124) u126 126),(R Z6988 u70 70),(R (R Z2993 u124 124) u126 126),(R (R Z2993 u124 124) u126 126)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3378,Z7254,(R u65 Z30 65)⟩,⟨Z1032,(R Z4543 u124 124),Z1032,Z1032⟩,⟨(R u128 Z1664 128),Z5259,(R u128 Z1664 128),(R u128 Z1664 128)⟩,⟨(R u113 Z2513 113),Z6302,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R u65 Z237 65),Z3620,Z7502,(R u65 Z237 65)⟩,⟨Z1158,(R Z4776 u8 8),Z1158,Z1158⟩,⟨Z1886,Z5391,Z1886,Z1886⟩,⟨(R Z2679 u124 124),Z6742,(R Z2679 u124 124),(R Z2679 u124 124)⟩⟩,⟨⟨(R Z588 u16 16),Z3873,Z7648,(R Z588 u16 16)⟩,⟨(R (R u26 Z1330 26) u30 30),(R (R Z4865 u8 8) u124 124),(R (R u26 Z1330 26) u30 30),(R (R u26 Z1330 26) u30 30)⟩,⟨Z2079,(R Z5559 u87 87),Z2079,Z2079⟩,⟨Z2847,(R Z6905 u70 70),Z2847,Z2847⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4223,(R Z7776 u30 30),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1507,(R Z4997 u112 112),Z1507,Z1507⟩,⟨(R u43 Z2248 43),Z5767,(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨(R u107 Z3044 107),(R Z7011 u70 70),(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3464,Z7406,(R u65 Z64 65)⟩,⟨Z1065,(R Z4604 u112 112),Z1065,Z1065⟩,⟨Z1754,Z5279,Z1754,Z1754⟩,⟨(R u49 Z2531 49),Z6406,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R Z347 u87 87),Z3708,(R Z7533 u30 30),(R Z347 u87 87)⟩,⟨Z1210,(R Z4795 u8 8),Z1210,Z1210⟩,⟨Z1959,Z5453,Z1959,Z1959⟩,⟨Z2734,Z6791,Z2734,Z2734⟩⟩,⟨⟨Z615,(R Z3990 u8 8),Z7674,Z615⟩,⟨Z1397,(R Z4885 u8 8),Z1397,Z1397⟩,⟨(R u45 (R u43 Z2113 43) 45),(R Z5658 u112 112),(R u45 (R u43 Z2113 43) 45),(R u45 (R u43 Z2113 43) 45)⟩,⟨(R u128 Z2874 128),(R Z6944 u70 70),(R u128 Z2874 128),(R u128 Z2874 128)⟩⟩,⟨⟨Z959,Z4310,Z7819,Z959⟩,⟨Z1574,Z5028,Z1574,Z1574⟩,⟨(R u109 Z2313 109),(R Z5799 u124 124),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R u109 Z3145 109),Z7129,(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3521,(R Z7435 u30 30),(R u65 Z127 65)⟩,⟨Z1101,Z4692,Z1101,Z1101⟩,⟨(R u43 Z1789 43),(R Z5306 u112 112),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u49 Z2579 49),Z6494,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u65 Z434 65),Z3764,(R Z7579 u30 30),(R u65 Z434 65)⟩,⟨(R Z1248 u87 87),(R (R Z4817 u8 8) u87 87),(R Z1248 u87 87),(R Z1248 u87 87)⟩,⟨Z2006,(R Z5494 u112 112),Z2006,Z2006⟩,⟨(R Z2782 u126 126),Z6821,(R Z2782 u126 126),(R Z2782 u126 126)⟩⟩,⟨⟨(R u78 Z703 78),(R (R Z4030 u8 8) u112 112),Z7721,(R u78 Z703 78)⟩,⟨Z1419,Z4926,Z1419,Z1419⟩,⟨Z2203,(R Z5698 u112 112),Z2203,Z2203⟩,⟨(R u113 Z2921 113),(R Z6966 u70 70),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z994,(R Z4384 u87 87),Z994,Z994⟩,⟨Z1590,Z5199,Z1590,Z1590⟩,⟨(R u45 Z2330 45),(R (R Z5854 u112 112) u124 124),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R u128 Z3238 128),(R Z7193 u30 30),(R u128 Z3238 128),(R u128 Z3238 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3325,Z7238,(R u1 Z18 1)⟩,⟨Z1020,(R Z4504 u124 124),Z1020,Z1020⟩,⟨(R (R Z1650 u16 16) u64 64),(R (R Z5230 u87 87) u112 112),(R (R Z1650 u16 16) u64 64),(R (R Z1650 u16 16) u64 64)⟩,⟨(R (R Z2460 u16 16) u64 64),(R Z6074 u70 70),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩⟩,⟨⟨Z189,Z3589,Z7472,Z189⟩,⟨(R Z1145 u70 70),(R Z4745 u8 8),(R Z1145 u70 70),(R Z1145 u70 70)⟩,⟨Z1863,(R Z5360 u124 124),Z1863,Z1863⟩,⟨Z2652,Z6658,Z2652,Z2652⟩⟩,⟨⟨(R u107 Z545 107),Z3829,Z7623,(R u107 Z545 107)⟩,⟨(R u26 Z1309 26),(R Z4852 u8 8),(R u26 Z1309 26),(R u26 Z1309 26)⟩,⟨Z2054,(R Z5544 u87 87),Z2054,Z2054⟩,⟨Z2830,Z6857,Z2830,Z2830⟩⟩,⟨⟨(R u80 Z811 80),(R Z4112 u124 124),Z7755,(R u80 Z811 80)⟩,⟨(R (R Z1465 u90 90) u124 124),(R Z4967 u87 87),(R (R Z1465 u90 90) u124 124),(R (R Z1465 u90 90) u124 124)⟩,⟨(R u107 Z2235 107),(R Z5751 u124 124),(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨(R (R Z2997 u90 90) u126 126),(R Z6994 u70 70),(R (R Z2997 u90 90) u126 126),(R (R Z2997 u90 90) u126 126)⟩⟩⟩,⟨⟨⟨Z35,Z3385,(R Z7263 u30 30),Z35⟩,⟨Z1036,Z4556,Z1036,Z1036⟩,⟨(R u80 Z1668 80),(R Z5263 u112 112),(R u80 Z1668 80),(R u80 Z1668 80)⟩,⟨(R u113 Z2518 113),Z6310,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R (R Z269 u8 8) u14 14),Z3639,Z7508,(R (R Z269 u8 8) u14 14)⟩,⟨Z1162,(R Z4780 u8 8),Z1162,Z1162⟩,⟨Z1890,(R Z5405 u124 124),Z1890,Z1890⟩,⟨(R u49 Z2688 49),Z6754,(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨(R u80 Z597 80),Z3878,(R Z7653 u30 30),(R u80 Z597 80)⟩,⟨Z1362,(R Z4870 u8 8),Z1362,Z1362⟩,⟨Z2087,(R Z5565 u87 87),Z2087,Z2087⟩,⟨Z2856,(R Z6910 u70 70),Z2856,Z2856⟩⟩,⟨⟨Z921,(R Z4234 u112 112),(R Z7782 u30 30),Z921⟩,⟨Z1514,(R Z5009 u124 124),Z1514,Z1514⟩,⟨(R u43 Z2252 43),(R Z5774 u112 112),(R u43 Z2252 43),(R u43 Z2252 43)⟩,⟨(R Z3073 u64 64),(R Z7027 u70 70),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3489,(R Z7414 u30 30),(R u65 Z71 65)⟩,⟨Z1077,(R Z4632 u112 112),Z1077,Z1077⟩,⟨Z1769,Z5284,Z1769,Z1769⟩,⟨(R u113 Z2551 113),Z6422,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R Z352 u87 87),Z3716,Z7540,(R Z352 u87 87)⟩,⟨(R Z1222 u8 8),(R Z4801 u8 8),(R Z1222 u8 8),(R Z1222 u8 8)⟩,⟨Z1975,Z5464,Z1975,Z1975⟩,⟨Z2750,(R Z6797 u30 30),Z2750,Z2750⟩⟩,⟨⟨(R u45 Z634 45),(R (R Z3996 u8 8) u87 87),(R Z7688 u30 30),(R u45 Z634 45)⟩,⟨Z1404,(R (R Z4891 u8 8) u124 124),Z1404,Z1404⟩,⟨(R u109 (R u107 Z2141 107) 109),Z5665,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨Z2878,(R (R Z6950 u30 30) u70 70),Z2878,Z2878⟩⟩,⟨⟨Z971,Z4329,Z971,Z971⟩,⟨Z1578,(R Z5037 u112 112),Z1578,Z1578⟩,⟨(R u109 Z2317 109),(R Z5815 u124 124),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R Z3153 u126 126),(R Z7139 u30 30),(R Z3153 u126 126),(R Z3153 u126 126)⟩⟩⟩,⟨⟨⟨Z161,Z3545,Z7442,Z161⟩,⟨Z1108,(R (R Z4699 u112 112) u124 124),Z1108,Z1108⟩,⟨(R u107 Z1819 107),Z5317,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u113 Z2605 113),Z6526,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z459,Z3771,(R Z7588 u30 30),Z459⟩,⟨Z1254,(R (R (R Z4821 u8 8) u87 87) u112 112),Z1254,Z1254⟩,⟨Z2022,(R Z5522 u87 87),Z2022,Z2022⟩,⟨(R Z2786 u126 126),Z6833,(R Z2786 u126 126),(R Z2786 u126 126)⟩⟩,⟨⟨(R u78 Z716 78),(R (R Z4039 u8 8) u124 124),(R Z7734 u30 30),(R u78 Z716 78)⟩,⟨(R u26 Z1424 26),Z4931,(R u26 Z1424 26),(R u26 Z1424 26)⟩,⟨(R u43 Z2213 43),Z5708,(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨(R u113 Z2937 113),(R Z6972 u70 70),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨Z998,(R Z4392 u87 87),Z998,Z998⟩,⟨Z1599,(R Z5205 u124 124),Z1599,Z1599⟩,⟨(R u62 (R u45 Z2335 45) 62),Z5903,(R u62 (R u45 Z2335 45) 62),(R u62 (R u45 Z2335 45) 62)⟩,⟨(R u128 Z3244 128),Z7198,(R u128 Z3244 128),(R u128 Z3244 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3351,Z7244,(R u65 Z22 65)⟩,⟨Z1024,Z4524,Z1024,Z1024⟩,⟨(R u128 Z1655 128),Z5248,(R u128 Z1655 128),(R u128 Z1655 128)⟩,⟨(R u49 Z2505 49),Z6118,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z193,Z3609,Z7484,Z193⟩,⟨Z1150,(R Z4750 u8 8),Z1150,Z1150⟩,⟨Z1875,Z5374,Z1875,Z1875⟩,⟨Z2661,(R Z6719 u70 70),Z2661,Z2661⟩⟩,⟨⟨(R u107 Z554 107),Z3859,Z7636,(R u107 Z554 107)⟩,⟨(R u26 Z1316 26),(R (R Z4856 u8 8) u124 124),(R u26 Z1316 26),(R u26 Z1316 26)⟩,⟨Z2061,(R (R Z5548 u87 87) u124 124),Z2061,Z2061⟩,⟨(R Z2837 u87 87),Z6870,(R Z2837 u87 87),(R Z2837 u87 87)⟩⟩,⟨⟨(R (R u80 Z828 80) u112 112),Z4206,Z7761,(R (R u80 Z828 80) u112 112)⟩,⟨(R Z1490 u30 30),(R Z4972 u87 87),(R Z1490 u30 30),(R Z1490 u30 30)⟩,⟨(R u107 Z2239 107),Z5757,(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R u43 Z3005 43),(R Z6999 u70 70),(R u43 Z3005 43),(R u43 Z3005 43)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3433,Z7278,(R u1 Z39 1)⟩,⟨Z1040,Z4568,Z1040,Z1040⟩,⟨(R u49 (R u1 Z1688 1) 49),Z5268,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u49 Z2523 49),Z6332,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R (R Z273 u8 8) u14 14),Z3672,Z7523,(R (R Z273 u8 8) u14 14)⟩,⟨Z1166,(R (R Z4785 u8 8) u87 87),Z1166,Z1166⟩,⟨(R u109 Z1925 109),(R Z5423 u87 87),(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨(R u113 Z2713 113),Z6779,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u80 Z604 80),Z3882,(R Z7657 u30 30),(R u80 Z604 80)⟩,⟨Z1382,(R Z4875 u8 8),Z1382,Z1382⟩,⟨(R Z2096 u112 112),(R Z5573 u87 87),(R Z2096 u112 112),(R Z2096 u112 112)⟩,⟨(R Z2865 u64 64),(R Z6933 u70 70),(R Z2865 u64 64),(R Z2865 u64 64)⟩⟩,⟨⟨(R Z931 u90 90),(R Z4244 u124 124),(R Z7787 u30 30),(R Z931 u90 90)⟩,⟨Z1518,Z5014,Z1518,Z1518⟩,⟨(R (R Z2294 u112 112) u124 124),(R Z5782 u112 112),(R (R Z2294 u112 112) u124 124),(R (R Z2294 u112 112) u124 124)⟩,⟨(R Z3078 u64 64),Z7085,(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3498,Z7423,(R u1 Z92 1)⟩,⟨(R Z1090 u87 87),(R Z4656 u112 112),(R Z1090 u87 87),(R Z1090 u87 87)⟩,⟨Z1775,Z5291,Z1775,Z1775⟩,⟨(R u113 Z2555 113),Z6438,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R u80 Z388 80),Z3735,Z7568,(R u80 Z388 80)⟩,⟨(R Z1227 u8 8),(R Z4806 u8 8),(R Z1227 u8 8),(R Z1227 u8 8)⟩,⟨Z1986,(R Z5468 u112 112),Z1986,Z1986⟩,⟨Z2763,Z6806,Z2763,Z2763⟩⟩,⟨⟨(R u109 (R u78 Z654 78) 109),(R Z4011 u8 8),Z7693,(R u109 (R u78 Z654 78) 109)⟩,⟨Z1410,(R (R Z4897 u8 8) u112 112),Z1410,Z1410⟩,⟨Z2177,Z5671,Z2177,Z2177⟩,⟨Z2882,(R Z6954 u70 70),Z2882,Z2882⟩⟩,⟨⟨(R Z985 u87 87),Z4365,(R Z985 u87 87),(R Z985 u87 87)⟩,⟨Z1582,(R (R Z5048 u112 112) u124 124),Z1582,Z1582⟩,⟨(R u109 Z2322 109),(R Z5828 u112 112),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R (R u62 (R Z3182 u30 30) 62) u64 64),(R Z7143 u30 30),(R (R u62 (R Z3182 u30 30) 62) u64 64),(R (R u62 (R Z3182 u30 30) 62) u64 64)⟩⟩⟩,⟨⟨⟨(R Z166 u8 8),Z3551,Z7448,(R Z166 u8 8)⟩,⟨Z1122,(R Z4726 u124 124),Z1122,Z1122⟩,⟨Z1837,(R Z5324 u124 124),Z1837,Z1837⟩,⟨(R u113 Z2616 113),Z6561,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u26 Z479 26),Z3794,Z7595,(R u26 Z479 26)⟩,⟨(R u26 Z1260 26),(R Z4838 u8 8),(R u26 Z1260 26),(R u26 Z1260 26)⟩,⟨Z2035,(R (R Z5529 u87 87) u124 124),Z2035,Z2035⟩,⟨Z2796,Z6841,Z2796,Z2796⟩⟩,⟨⟨(R Z747 u16 16),(R Z4068 u87 87),(R Z7738 u30 30),(R Z747 u16 16)⟩,⟨(R u26 Z1428 26),Z4937,(R u26 Z1428 26),(R u26 Z1428 26)⟩,⟨(R u43 Z2222 43),(R Z5712 u112 112),(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨(R u26 Z2950 26),(R Z6976 u70 70),(R u26 Z2950 26),(R u26 Z2950 26)⟩⟩,⟨⟨Z1002,(R (R Z4410 u87 87) u124 124),Z1002,Z1002⟩,⟨Z1611,Z5212,Z1611,Z1611⟩,⟨(R u109 (R u78 Z2364 78) 109),Z5992,(R u109 (R u78 Z2364 78) 109),(R u109 (R u78 Z2364 78) 109)⟩,⟨(R u128 (R (R (R Z3311 u112 112) u124 124) u126 126) 128),Z7215,(R u128 (R (R (R Z3311 u112 112) u124 124) u126 126) 128),(R u128 (R (R (R Z3311 u112 112) u124 124) u126 126) 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3359,Z7250,(R u65 Z26 65)⟩,⟨Z1028,(R Z4534 u112 112),Z1028,Z1028⟩,⟨(R u128 Z1660 128),Z5254,(R u128 Z1660 128),(R u128 Z1660 128)⟩,⟨(R u113 Z2509 113),Z6206,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨(R u1 Z206 1),Z3616,(R Z7492 u30 30),(R u1 Z206 1)⟩,⟨Z1154,(R Z4772 u8 8),Z1154,Z1154⟩,⟨Z1879,(R Z5379 u124 124),Z1879,Z1879⟩,⟨(R Z2675 u124 124),(R Z6725 u70 70),(R Z2675 u124 124),(R Z2675 u124 124)⟩⟩,⟨⟨Z565,Z3863,Z7644,Z565⟩,⟨(R u26 Z1323 26),(R Z4861 u8 8),(R u26 Z1323 26),(R u26 Z1323 26)⟩,⟨(R Z2074 u8 8),(R (R Z5554 u87 87) u112 112),(R Z2074 u8 8),(R Z2074 u8 8)⟩,⟨Z2841,(R (R Z6892 u30 30) u70 70),Z2841,Z2841⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4214,(R Z7771 u30 30),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1500,(R Z4978 u87 87),Z1500,Z1500⟩,⟨(R u43 Z2243 43),Z5762,(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨(R u43 Z3018 43),(R (R Z7004 u30 30) u70 70),(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3439,Z7399,(R u1 Z43 1)⟩,⟨Z1045,(R Z4578 u124 124),Z1045,Z1045⟩,⟨(R u113 (R u65 Z1720 65) 113),(R Z5272 u112 112),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u49 Z2527 49),Z6350,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨(R Z323 u8 8),Z3684,Z7527,(R Z323 u8 8)⟩,⟨Z1203,(R Z4791 u8 8),Z1203,Z1203⟩,⟨Z1943,(R (R Z5428 u87 87) u124 124),Z1943,Z1943⟩,⟨(R u113 Z2720 113),(R Z6784 u30 30),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u80 Z608 80),(R Z3975 u8 8),Z7663,(R u80 Z608 80)⟩,⟨Z1388,(R (R Z4880 u8 8) u124 124),Z1388,Z1388⟩,⟨(R Z2100 u112 112),(R (R Z5580 u87 87) u112 112),(R Z2100 u112 112),(R Z2100 u112 112)⟩,⟨Z2870,(R (R Z6937 u30 30) u70 70),Z2870,Z2870⟩⟩,⟨⟨Z936,(R Z4260 u87 87),Z7799,Z936⟩,⟨(R u78 Z1559 78),(R Z5018 u124 124),(R u78 Z1559 78),(R u78 Z1559 78)⟩,⟨(R u45 Z2309 45),(R Z5791 u112 112),(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨(R u62 (R u45 Z3113 45) 62),Z7103,(R u62 (R u45 Z3113 45) 62),(R u62 (R u45 Z3113 45) 62)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3505,Z7429,(R u65 Z117 65)⟩,⟨Z1095,(R Z4675 u112 112),Z1095,Z1095⟩,⟨Z1780,(R Z5300 u124 124),Z1780,Z1780⟩,⟨Z2575,(R Z6458 u30 30),Z2575,Z2575⟩⟩,⟨⟨Z398,Z3760,Z7573,Z398⟩,⟨Z1242,(R Z4812 u8 8),Z1242,Z1242⟩,⟨(R Z1993 u70 70),Z5473,(R Z1993 u70 70),(R Z1993 u70 70)⟩,⟨Z2773,Z6812,Z2773,Z2773⟩⟩,⟨⟨(R u109 Z663 109),(R Z4019 u8 8),(R Z7701 u30 30),(R u109 Z663 109)⟩,⟨(R u26 Z1414 26),Z4921,(R u26 Z1414 26),(R u26 Z1414 26)⟩,⟨Z2197,Z5683,Z2197,Z2197⟩,⟨(R u128 Z2886 128),(R Z6961 u70 70),(R u128 Z2886 128),(R u128 Z2886 128)⟩⟩,⟨⟨Z990,(R Z4377 u87 87),Z990,Z990⟩,⟨Z1586,Z5193,Z1586,Z1586⟩,⟨(R u109 Z2326 109),(R Z5836 u124 124),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R Z3232 u64 64),Z7189,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩⟩,⟨⟨⟨Z176,Z3561,(R Z7453 u30 30),Z176⟩,⟨Z1130,(R Z4736 u8 8),Z1130,Z1130⟩,⟨Z1850,(R Z5330 u87 87),Z1850,Z1850⟩,⟨Z2633,(R Z6576 u30 30),Z2633,Z2633⟩⟩,⟨⟨(R u78 Z503 78),Z3810,(R Z7600 u30 30),(R u78 Z503 78)⟩,⟨Z1293,(R Z4843 u8 8),Z1293,Z1293⟩,⟨Z2044,(R Z5534 u87 87),Z2044,Z2044⟩,⟨Z2810,Z6846,Z2810,Z2810⟩⟩,⟨⟨(R u80 Z758 80),Z4084,Z7743,(R u80 Z758 80)⟩,⟨Z1433,Z4946,Z1433,Z1433⟩,⟨(R u107 Z2226 107),(R Z5722 u124 124),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z2960,(R Z6980 u70 70),Z2960,Z2960⟩⟩,⟨⟨Z1006,Z4470,Z1006,Z1006⟩,⟨(R Z1622 u87 87),(R Z5219 u124 124),(R Z1622 u87 87),(R Z1622 u87 87)⟩,⟨(R u45 (R u43 Z2395 43) 45),Z6008,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,⟨(R u128 (R (R (R Z3316 u112 112) u124 124) u126 126) 128),Z7223,(R u128 (R (R (R Z3316 u112 112) u124 124) u126 126) 128),(R u128 (R (R (R Z3316 u112 112) u124 124) u126 126) 128)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3321,Z7232,(R u1 Z8 1)⟩,⟨Z1017,Z4492,Z1017,Z1017⟩,⟨(R (R Z1647 u30 30) u64 64),(R Z5226 u87 87),(R (R Z1647 u30 30) u64 64),(R (R Z1647 u30 30) u64 64)⟩,⟨(R Z2457 u16 16),(R Z6062 u70 70),(R Z2457 u16 16),(R Z2457 u16 16)⟩⟩,⟨⟨Z186,Z3572,(R Z7458 u30 30),Z186⟩,⟨(R Z1142 u70 70),(R Z4742 u8 8),(R Z1142 u70 70),(R Z1142 u70 70)⟩,⟨Z1859,(R Z5339 u87 87),Z1859,Z1859⟩,⟨Z2649,Z6630,Z2649,Z2649⟩⟩,⟨⟨(R u43 Z522 43),Z3818,Z7607,(R u43 Z522 43)⟩,⟨(R Z1304 u90 90),(R Z4849 u8 8),(R Z1304 u90 90),(R Z1304 u90 90)⟩,⟨Z2050,(R Z5541 u87 87),Z2050,Z2050⟩,⟨Z2818,(R Z6852 u30 30),Z2818,Z2818⟩⟩,⟨⟨(R u80 (R u78 Z806 78) 80),Z4100,Z7751,(R u80 (R u78 Z806 78) 80)⟩,⟨(R (R Z1461 u90 90) u124 124),(R Z4961 u112 112),(R (R Z1461 u90 90) u124 124),(R (R Z1461 u90 90) u124 124)⟩,⟨(R u107 Z2232 107),(R (R Z5744 u112 112) u124 124),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R (R (R Z2994 u90 90) u124 124) u126 126),(R Z6990 u70 70),(R (R (R Z2994 u90 90) u124 124) u126 126),(R (R (R Z2994 u90 90) u124 124) u126 126)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3380,Z7255,(R u65 Z31 65)⟩,⟨Z1033,(R Z4544 u124 124),Z1033,Z1033⟩,⟨(R u80 Z1665 80),Z5260,(R u80 Z1665 80),(R u80 Z1665 80)⟩,⟨(R u113 Z2515 113),Z6304,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R u65 Z239 65),Z3632,(R Z7503 u30 30),(R u65 Z239 65)⟩,⟨Z1159,(R Z4777 u8 8),Z1159,Z1159⟩,⟨Z1887,(R Z5392 u112 112),Z1887,Z1887⟩,⟨(R Z2680 u124 124),Z6746,(R Z2680 u124 124),(R Z2680 u124 124)⟩⟩,⟨⟨(R Z590 u16 16),Z3874,Z7649,(R Z590 u16 16)⟩,⟨(R (R u26 Z1333 26) u30 30),(R Z4867 u8 8),(R (R u26 Z1333 26) u30 30),(R (R u26 Z1333 26) u30 30)⟩,⟨Z2081,(R (R Z5561 u87 87) u112 112),Z2081,Z2081⟩,⟨Z2850,(R Z6906 u70 70),Z2850,Z2850⟩⟩,⟨⟨Z883,Z4224,(R Z7777 u30 30),Z883⟩,⟨Z1509,(R Z4999 u124 124),Z1509,Z1509⟩,⟨(R u43 Z2249 43),Z5768,(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨(R u107 Z3045 107),(R Z7012 u70 70),(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3465,Z7411,(R u65 Z65 65)⟩,⟨Z1067,(R Z4612 u124 124),Z1067,Z1067⟩,⟨Z1755,(R Z5280 u112 112),Z1755,Z1755⟩,⟨(R u49 Z2532 49),Z6410,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R Z349 u87 87),Z3710,(R Z7534 u30 30),(R Z349 u87 87)⟩,⟨Z1212,(R (R Z4796 u8 8) u124 124),Z1212,Z1212⟩,⟨Z1962,Z5454,Z1962,Z1962⟩,⟨Z2737,Z6793,Z2737,Z2737⟩⟩,⟨⟨Z618,(R Z3992 u8 8),Z7676,Z618⟩,⟨Z1398,(R (R Z4886 u8 8) u124 124),Z1398,Z1398⟩,⟨(R u109 (R u107 Z2129 107) 109),(R Z5660 u124 124),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨(R u128 Z2875 128),(R Z6946 u70 70),(R u128 Z2875 128),(R u128 Z2875 128)⟩⟩,⟨⟨Z960,(R Z4313 u87 87),Z7821,Z960⟩,⟨Z1575,(R Z5031 u112 112),Z1575,Z1575⟩,⟨(R u109 Z2314 109),(R (R Z5808 u112 112) u124 124),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R u109 Z3147 109),Z7131,(R u109 Z3147 109),(R u109 Z3147 109)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3524,Z7436,(R u65 Z128 65)⟩,⟨Z1102,(R Z4696 u112 112),Z1102,Z1102⟩,⟨(R u43 Z1801 43),(R Z5313 u87 87),(R u43 Z1801 43),(R u43 Z1801 43)⟩,⟨(R u49 Z2588 49),Z6496,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u65 Z440 65),Z3765,Z7581,(R u65 Z440 65)⟩,⟨(R Z1249 u87 87),(R (R Z4818 u8 8) u87 87),(R Z1249 u87 87),(R Z1249 u87 87)⟩,⟨Z2017,(R Z5496 u124 124),Z2017,Z2017⟩,⟨Z2783,Z6823,Z2783,Z2783⟩⟩,⟨⟨(R u80 (R u78 Z709 78) 80),(R (R Z4031 u8 8) u112 112),Z7725,(R u80 (R u78 Z709 78) 80)⟩,⟨Z1420,Z4927,Z1420,Z1420⟩,⟨Z2204,(R (R Z5699 u112 112) u124 124),Z2204,Z2204⟩,⟨(R u113 Z2924 113),(R Z6967 u70 70),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨Z995,(R Z4388 u87 87),Z995,Z995⟩,⟨Z1591,Z5200,Z1591,Z1591⟩,⟨(R u45 Z2331 45),(R Z5856 u112 112),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R u128 Z3239 128),Z7194,(R u128 Z3239 128),(R u128 Z3239 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3326,(R Z7239 u30 30),(R u65 Z19 65)⟩,⟨Z1021,Z4510,Z1021,Z1021⟩,⟨(R (R (R Z1651 u16 16) u30 30) u64 64),(R (R Z5232 u87 87) u124 124),(R (R (R Z1651 u16 16) u30 30) u64 64),(R (R (R Z1651 u16 16) u30 30) u64 64)⟩,⟨(R u49 Z2490 49),(R Z6078 u70 70),(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨Z190,Z3591,Z7474,Z190⟩,⟨(R Z1146 u70 70),(R (R Z4746 u8 8) u112 112),(R Z1146 u70 70),(R Z1146 u70 70)⟩,⟨Z1866,Z5362,Z1866,Z1866⟩,⟨Z2653,Z6694,Z2653,Z2653⟩⟩,⟨⟨(R u107 Z547 107),Z3830,Z7628,(R u107 Z547 107)⟩,⟨(R u26 Z1310 26),(R Z4853 u8 8),(R u26 Z1310 26),(R u26 Z1310 26)⟩,⟨Z2055,(R Z5545 u87 87),Z2055,Z2055⟩,⟨Z2834,Z6859,Z2834,Z2834⟩⟩,⟨⟨(R u80 (R u78 Z814 78) 80),Z4118,Z7757,(R u80 (R u78 Z814 78) 80)⟩,⟨Z1466,(R Z4968 u87 87),Z1466,Z1466⟩,⟨(R u107 Z2236 107),Z5754,(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨(R (R (R Z2998 u90 90) u124 124) u126 126),(R Z6995 u70 70),(R (R (R Z2998 u90 90) u124 124) u126 126),(R (R (R Z2998 u90 90) u124 124) u126 126)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3388,Z7270,(R u1 Z36 1)⟩,⟨Z1037,Z4560,Z1037,Z1037⟩,⟨(R u128 Z1669 128),Z5264,(R u128 Z1669 128),(R u128 Z1669 128)⟩,⟨(R u113 Z2519 113),Z6312,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R Z270 u8 8),Z3641,Z7512,(R Z270 u8 8)⟩,⟨Z1163,(R (R Z4781 u8 8) u124 124),Z1163,Z1163⟩,⟨(R u45 Z1892 45),(R (R Z5409 u112 112) u124 124),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u49 Z2694 49),(R Z6755 u30 30),(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨Z599,Z3879,(R Z7654 u30 30),Z599⟩,⟨Z1365,(R (R Z4871 u8 8) u112 112),Z1365,Z1365⟩,⟨Z2088,(R Z5566 u87 87),Z2088,Z2088⟩,⟨Z2859,(R Z6913 u70 70),Z2859,Z2859⟩⟩,⟨⟨Z922,(R Z4236 u112 112),(R Z7783 u30 30),Z922⟩,⟨Z1515,Z5011,Z1515,Z1515⟩,⟨(R u107 Z2270 107),(R Z5776 u124 124),(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨(R Z3074 u64 64),(R Z7032 u70 70),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩⟩,⟨⟨⟨Z88,Z3491,Z7417,Z88⟩,⟨Z1078,(R Z4640 u124 124),Z1078,Z1078⟩,⟨Z1771,Z5286,Z1771,Z1771⟩,⟨(R u113 Z2552 113),Z6426,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R u80 Z384 80),Z3719,Z7541,(R u80 Z384 80)⟩,⟨Z1223,(R Z4802 u8 8),Z1223,Z1223⟩,⟨Z1980,Z5465,Z1980,Z1980⟩,⟨(R u62 Z2751 62),Z6798,(R u62 Z2751 62),(R u62 Z2751 62)⟩⟩,⟨⟨(R u109 (R u78 Z648 78) 109),(R Z4003 u8 8),Z7689,(R u109 (R u78 Z648 78) 109)⟩,⟨Z1407,(R Z4893 u8 8),Z1407,Z1407⟩,⟨Z2155,Z5666,Z2155,Z2155⟩,⟨Z2879,(R Z6951 u70 70),Z2879,Z2879⟩⟩,⟨⟨Z982,Z4331,Z982,Z982⟩,⟨Z1579,(R Z5039 u124 124),Z1579,Z1579⟩,⟨(R u109 Z2319 109),(R Z5820 u124 124),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R (R u62 Z3179 62) u64 64),(R Z7140 u30 30),(R (R u62 Z3179 62) u64 64),(R (R u62 Z3179 62) u64 64)⟩⟩⟩,⟨⟨⟨(R Z162 u8 8),Z3546,(R Z7444 u30 30),(R Z162 u8 8)⟩,⟨Z1111,(R (R Z4700 u112 112) u124 124),Z1111,Z1111⟩,⟨(R u107 Z1827 107),Z5320,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u113 Z2612 113),Z6528,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R u26 Z462 26),Z3773,Z7590,(R u26 Z462 26)⟩,⟨(R u26 Z1255 26),(R (R Z4822 u8 8) u87 87),(R u26 Z1255 26),(R u26 Z1255 26)⟩,⟨Z2028,(R Z5524 u87 87),Z2028,Z2028⟩,⟨Z2787,Z6837,Z2787,Z2787⟩⟩,⟨⟨(R u78 (R Z722 u70 70) 78),(R (R Z4040 u8 8) u124 124),(R Z7735 u30 30),(R u78 (R Z722 u70 70) 78)⟩,⟨(R u26 Z1425 26),(R Z4932 u112 112),(R u26 Z1425 26),(R u26 Z1425 26)⟩,⟨(R u43 Z2214 43),Z5709,(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨Z2942,(R (R Z6973 u30 30) u70 70),Z2942,Z2942⟩⟩,⟨⟨Z999,(R Z4396 u87 87),Z999,Z999⟩,⟨Z1602,(R Z5208 u87 87),Z1602,Z1602⟩,⟨(R u62 (R u45 Z2337 45) 62),Z5972,(R u62 (R u45 Z2337 45) 62),(R u62 (R u45 Z2337 45) 62)⟩,⟨(R u128 Z3246 128),Z7199,(R u128 Z3246 128),(R u128 Z3246 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3352,Z7246,(R u65 Z23 65)⟩,⟨Z1025,Z4528,Z1025,Z1025⟩,⟨Z1656,Z5249,Z1656,Z1656⟩,⟨(R u113 Z2506 113),Z6174,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z194,Z3613,Z7486,Z194⟩,⟨Z1151,(R Z4768 u8 8),Z1151,Z1151⟩,⟨Z1876,Z5375,Z1876,Z1876⟩,⟨Z2666,(R Z6721 u70 70),Z2666,Z2666⟩⟩,⟨⟨(R u107 Z556 107),Z3860,Z7639,(R u107 Z556 107)⟩,⟨(R u26 Z1317 26),(R Z4858 u8 8),(R u26 Z1317 26),(R u26 Z1317 26)⟩,⟨Z2063,(R Z5550 u87 87),Z2063,Z2063⟩,⟨(R Z2838 u87 87),Z6871,(R Z2838 u87 87),(R Z2838 u87 87)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4208,Z7764,(R u49 (R u1 Z840 1) 49)⟩,⟨Z1493,(R (R Z4974 u87 87) u112 112),Z1493,Z1493⟩,⟨(R u107 Z2240 107),(R Z5758 u124 124),(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R u43 Z3007 43),(R (R Z7001 u30 30) u70 70),(R u43 Z3007 43),(R u43 Z3007 43)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3434,Z7281,(R u1 Z40 1)⟩,⟨Z1041,(R Z4570 u112 112),Z1041,Z1041⟩,⟨(R u49 (R u1 Z1694 1) 49),Z5269,(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨(R u49 Z2524 49),Z6334,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z300,Z3680,Z7524,Z300⟩,⟨Z1167,(R Z4787 u8 8),Z1167,Z1167⟩,⟨(R u109 Z1930 109),(R Z5424 u87 87),(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R u113 Z2714 113),Z6781,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z605,Z3883,(R Z7658 u30 30),Z605⟩,⟨Z1383,(R Z4876 u8 8),Z1383,Z1383⟩,⟨(R Z2097 u112 112),(R (R Z5574 u87 87) u124 124),(R Z2097 u112 112),(R Z2097 u112 112)⟩,⟨Z2867,(R Z6934 u70 70),Z2867,Z2867⟩⟩,⟨⟨Z932,Z4250,(R Z7788 u30 30),Z932⟩,⟨Z1547,Z5015,Z1547,Z1547⟩,⟨(R u45 Z2299 45),(R Z5783 u124 124),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3105,(R Z7086 u30 30),Z3105,Z3105⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3500,Z7424,(R u1 Z100 1)⟩,⟨(R Z1091 u87 87),(R Z4664 u124 124),(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨Z1776,(R Z5293 u112 112),Z1776,Z1776⟩,⟨(R u113 Z2556 113),Z6442,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z389,Z3756,(R Z7569 u30 30),Z389⟩,⟨Z1238,(R (R Z4808 u8 8) u112 112),Z1238,Z1238⟩,⟨Z1990,Z5469,Z1990,Z1990⟩,⟨Z2764,Z6808,Z2764,Z2764⟩⟩,⟨⟨(R u109 Z657 109),(R Z4012 u8 8),Z7694,(R u109 Z657 109)⟩,⟨Z1411,(R (R Z4898 u8 8) u124 124),Z1411,Z1411⟩,⟨Z2178,(R Z5675 u112 112),Z2178,Z2178⟩,⟨(R u128 Z2883 128),(R Z6955 u70 70),(R u128 Z2883 128),(R u128 Z2883 128)⟩⟩,⟨⟨Z986,Z4367,Z986,Z986⟩,⟨Z1583,(R Z5050 u112 112),Z1583,Z1583⟩,⟨(R u109 Z2323 109),(R (R Z5829 u112 112) u124 124),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R u62 (R Z3183 u30 30) 62),Z7146,(R u62 (R Z3183 u30 30) 62),(R u62 (R Z3183 u30 30) 62)⟩⟩⟩,⟨⟨⟨(R Z167 u8 8),Z3555,Z7449,(R Z167 u8 8)⟩,⟨Z1125,(R Z4728 u124 124),Z1125,Z1125⟩,⟨Z1841,Z5326,Z1841,Z1841⟩,⟨(R u113 Z2617 113),Z6562,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z489,Z3795,(R Z7597 u30 30),Z489⟩,⟨(R u26 Z1261 26),(R Z4839 u8 8),(R u26 Z1261 26),(R u26 Z1261 26)⟩,⟨Z2038,(R Z5531 u87 87),Z2038,Z2038⟩,⟨Z2807,Z6842,Z2807,Z2807⟩⟩,⟨⟨(R Z748 u16 16),Z4074,(R Z7739 u30 30),(R Z748 u16 16)⟩,⟨(R u26 Z1429 26),(R Z4938 u87 87),(R u26 Z1429 26),(R u26 Z1429 26)⟩,⟨(R u43 Z2223 43),(R Z5714 u124 124),(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨(R u62 (R u26 Z2953 26) 62),(R Z6977 u70 70),(R u62 (R u26 Z2953 26) 62),(R u62 (R u26 Z2953 26) 62)⟩⟩,⟨⟨Z1003,(R (R Z4411 u87 87) u124 124),Z1003,Z1003⟩,⟨Z1614,Z5215,Z1614,Z1614⟩,⟨(R u45 (R u43 Z2383 43) 45),(R Z5994 u30 30),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨(R u128 (R (R (R Z3313 u112 112) u124 124) u126 126) 128),Z7216,(R u128 (R (R (R Z3313 u112 112) u124 124) u126 126) 128),(R u128 (R (R (R Z3313 u112 112) u124 124) u126 126) 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3372,Z7251,(R u65 Z27 65)⟩,⟨Z1029,(R Z4536 u112 112),Z1029,Z1029⟩,⟨(R u128 (R u80 Z1661 80) 128),(R Z5255 u124 124),(R u128 (R u80 Z1661 80) 128),(R u128 (R u80 Z1661 80) 128)⟩,⟨(R u113 Z2510 113),Z6218,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨(R u65 Z231 65),Z3617,Z7495,(R u65 Z231 65)⟩,⟨Z1155,(R Z4773 u8 8),Z1155,Z1155⟩,⟨Z1882,Z5383,Z1882,Z1882⟩,⟨(R Z2676 u124 124),(R Z6726 u70 70),(R Z2676 u124 124),(R Z2676 u124 124)⟩⟩,⟨⟨Z579,Z3864,Z7645,Z579⟩,⟨(R u26 Z1327 26),(R Z4862 u8 8),(R u26 Z1327 26),(R u26 Z1327 26)⟩,⟨(R Z2075 u8 8),(R Z5555 u87 87),(R Z2075 u8 8),(R Z2075 u8 8)⟩,⟨Z2843,(R Z6893 u70 70),Z2843,Z2843⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4216,(R Z7772 u30 30),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1501,Z4992,Z1501,Z1501⟩,⟨(R u43 Z2245 43),(R Z5763 u112 112),(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨(R u107 Z3037 107),(R (R Z7005 u30 30) u70 70),(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3460,Z7401,(R u1 Z44 1)⟩,⟨Z1046,(R Z4580 u124 124),Z1046,Z1046⟩,⟨(R u113 (R u65 Z1723 65) 113),(R Z5274 u124 124),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u49 Z2528 49),Z6356,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z330,Z3690,Z7528,Z330⟩,⟨Z1205,(R Z4792 u8 8),Z1205,Z1205⟩,⟨Z1949,Z5443,Z1949,Z1949⟩,⟨(R u113 Z2725 113),Z6786,(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨(R u80 Z609 80),(R Z3976 u8 8),Z7665,(R u80 Z609 80)⟩,⟨Z1391,(R Z4882 u8 8),Z1391,Z1391⟩,⟨(R Z2101 u112 112),(R (R Z5581 u87 87) u124 124),(R Z2101 u112 112),(R Z2101 u112 112)⟩,⟨(R u128 Z2871 128),(R Z6939 u70 70),(R u128 Z2871 128),(R u128 Z2871 128)⟩⟩,⟨⟨Z941,Z4266,Z7806,Z941⟩,⟨(R (R Z1567 u90 90) u126 126),Z5020,(R (R Z1567 u90 90) u126 126),(R (R Z1567 u90 90) u126 126)⟩,⟨(R u45 Z2310 45),Z5792,(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨(R u62 (R u45 Z3115 45) 62),(R Z7109 u30 30),(R u62 (R u45 Z3115 45) 62),(R u62 (R u45 Z3115 45) 62)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3506,Z7430,(R u65 Z118 65)⟩,⟨Z1096,(R Z4676 u112 112),Z1096,Z1096⟩,⟨Z1781,Z5302,Z1781,Z1781⟩,⟨(R u49 Z2576 49),(R Z6460 u30 30),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R u80 Z399 80),Z3761,Z7574,(R u80 Z399 80)⟩,⟨Z1243,(R (R Z4814 u8 8) u87 87),Z1243,Z1243⟩,⟨(R Z1994 u70 70),Z5475,(R Z1994 u70 70),(R Z1994 u70 70)⟩,⟨Z2776,Z6814,Z2776,Z2776⟩⟩,⟨⟨(R u109 Z664 109),(R Z4020 u8 8),(R Z7703 u30 30),(R u109 Z664 109)⟩,⟨(R u26 Z1415 26),Z4922,(R u26 Z1415 26),(R u26 Z1415 26)⟩,⟨Z2198,(R Z5693 u112 112),Z2198,Z2198⟩,⟨Z2889,(R (R Z6962 u30 30) u70 70),Z2889,Z2889⟩⟩,⟨⟨Z991,(R Z4378 u87 87),Z991,Z991⟩,⟨Z1587,(R Z5194 u87 87),Z1587,Z1587⟩,⟨(R u109 Z2327 109),(R (R Z5844 u112 112) u124 124),(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨(R Z3234 u64 64),Z7190,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩⟩,⟨⟨⟨Z177,Z3563,(R Z7454 u30 30),Z177⟩,⟨Z1132,(R (R Z4737 u8 8) u87 87),Z1132,Z1132⟩,⟨Z1853,(R Z5332 u87 87),Z1853,Z1853⟩,⟨Z2639,(R Z6582 u30 30),Z2639,Z2639⟩⟩,⟨⟨(R Z509 u90 90),Z3811,(R Z7601 u30 30),(R Z509 u90 90)⟩,⟨Z1296,(R (R Z4844 u8 8) u112 112),Z1296,Z1296⟩,⟨Z2046,(R Z5535 u87 87),Z2046,Z2046⟩,⟨Z2811,(R Z6848 u30 30),Z2811,Z2811⟩⟩,⟨⟨Z764,Z4088,Z7746,Z764⟩,⟨Z1444,(R Z4947 u112 112),Z1444,Z1444⟩,⟨(R u107 Z2227 107),(R Z5727 u112 112),(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨(R u26 Z2962 26),(R Z6982 u70 70),(R u26 Z2962 26),(R u26 Z2962 26)⟩⟩,⟨⟨Z1007,Z4477,Z1007,Z1007⟩,⟨(R Z1623 u87 87),Z5221,(R Z1623 u87 87),(R Z1623 u87 87)⟩,⟨(R u109 (R u107 Z2419 107) 109),(R Z6034 u70 70),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨Z3317,Z7225,Z3317,Z3317⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3322,Z7234,(R u1 Z9 1)⟩,⟨Z1018,(R Z4494 u112 112),Z1018,Z1018⟩,⟨(R (R (R Z1648 u16 16) u30 30) u64 64),(R Z5227 u87 87),(R (R (R Z1648 u16 16) u30 30) u64 64),(R (R (R Z1648 u16 16) u30 30) u64 64)⟩,⟨(R (R Z2458 u16 16) u64 64),(R (R Z6066 u30 30) u70 70),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩⟩,⟨⟨Z187,Z3574,(R Z7459 u30 30),Z187⟩,⟨Z1143,(R Z4743 u8 8),Z1143,Z1143⟩,⟨Z1861,Z5352,Z1861,Z1861⟩,⟨Z2650,Z6638,Z2650,Z2650⟩⟩,⟨⟨(R u43 Z531 43),Z3820,Z7608,(R u43 Z531 43)⟩,⟨(R Z1305 u90 90),(R Z4850 u8 8),(R Z1305 u90 90),(R Z1305 u90 90)⟩,⟨Z2051,(R Z5542 u87 87),Z2051,Z2051⟩,⟨Z2819,(R Z6853 u30 30),Z2819,Z2819⟩⟩,⟨⟨(R u80 Z808 80),(R Z4104 u112 112),Z7752,(R u80 Z808 80)⟩,⟨(R (R Z1462 u90 90) u124 124),(R Z4963 u124 124),(R (R Z1462 u90 90) u124 124),(R (R Z1462 u90 90) u124 124)⟩,⟨(R u107 Z2233 107),(R Z5746 u112 112),(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R (R (R Z2995 u90 90) u124 124) u126 126),(R (R Z6992 u30 30) u70 70),(R (R (R Z2995 u90 90) u124 124) u126 126),(R (R (R Z2995 u90 90) u124 124) u126 126)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3382,(R Z7257 u30 30),(R u65 Z32 65)⟩,⟨Z1034,Z4550,Z1034,Z1034⟩,⟨(R u128 Z1666 128),Z5261,(R u128 Z1666 128),(R u128 Z1666 128)⟩,⟨(R u113 Z2516 113),Z6306,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R Z244 u70 70),Z3633,Z7506,(R Z244 u70 70)⟩,⟨Z1160,(R Z4778 u8 8),Z1160,Z1160⟩,⟨Z1888,(R Z5394 u124 124),Z1888,Z1888⟩,⟨Z2681,Z6749,Z2681,Z2681⟩⟩,⟨⟨(R Z591 u16 16),Z3875,Z7650,(R Z591 u16 16)⟩,⟨Z1360,(R Z4868 u8 8),Z1360,Z1360⟩,⟨Z2082,(R Z5562 u87 87),Z2082,Z2082⟩,⟨Z2852,(R Z6907 u70 70),Z2852,Z2852⟩⟩,⟨⟨(R u26 Z894 26),Z4228,(R Z7778 u30 30),(R u26 Z894 26)⟩,⟨Z1510,Z5002,Z1510,Z1510⟩,⟨(R u43 Z2250 43),(R Z5769 u112 112),(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨Z3056,(R Z7014 u70 70),Z3056,Z3056⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3467,Z7412,(R u65 Z69 65)⟩,⟨Z1068,Z4620,Z1068,Z1068⟩,⟨Z1756,Z5281,Z1756,Z1756⟩,⟨(R u113 Z2549 113),(R Z6414 u30 30),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R Z350 u87 87),Z3712,(R Z7535 u30 30),(R Z350 u87 87)⟩,⟨Z1216,(R Z4798 u8 8),Z1216,Z1216⟩,⟨Z1964,Z5460,Z1964,Z1964⟩,⟨(R u62 Z2748 62),Z6794,(R u62 Z2748 62),(R u62 Z2748 62)⟩⟩,⟨⟨(R u45 Z631 45),(R (R Z3993 u8 8) u87 87),Z7678,(R u45 Z631 45)⟩,⟨Z1400,(R (R Z4889 u8 8) u112 112),Z1400,Z1400⟩,⟨(R u109 (R u107 Z2139 107) 109),Z5663,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨Z2876,(R Z6947 u70 70),Z2876,Z2876⟩⟩,⟨⟨Z962,(R Z4315 u87 87),Z7835,Z962⟩,⟨Z1576,Z5032,Z1576,Z1576⟩,⟨(R u109 Z2315 109),(R Z5810 u112 112),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u109 Z3150 109),(R Z7137 u30 30),(R u109 Z3150 109),(R u109 Z3150 109)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3525,Z7438,(R u65 Z130 65)⟩,⟨Z1105,(R (R Z4697 u112 112) u124 124),Z1105,Z1105⟩,⟨(R u107 Z1815 107),Z5315,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u113 Z2602 113),Z6506,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u65 Z446 65),Z3767,Z7584,(R u65 Z446 65)⟩,⟨(R Z1251 u87 87),(R (R Z4819 u8 8) u87 87),(R Z1251 u87 87),(R Z1251 u87 87)⟩,⟨Z2018,(R (R Z5500 u112 112) u124 124),Z2018,Z2018⟩,⟨(R Z2784 u126 126),Z6824,(R Z2784 u126 126),(R Z2784 u126 126)⟩⟩,⟨⟨(R u80 (R u78 Z710 78) 80),(R (R Z4032 u8 8) u112 112),Z7728,(R u80 (R u78 Z710 78) 80)⟩,⟨Z1422,Z4928,Z1422,Z1422⟩,⟨Z2206,(R Z5701 u112 112),Z2206,Z2206⟩,⟨(R u113 Z2928 113),(R Z6969 u70 70),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z996,(R Z4389 u87 87),Z996,Z996⟩,⟨Z1592,Z5202,Z1592,Z1592⟩,⟨(R u62 (R u45 Z2332 45) 62),(R Z5861 u124 124),(R u62 (R u45 Z2332 45) 62),(R u62 (R u45 Z2332 45) 62)⟩,⟨(R u128 Z3241 128),Z7195,(R u128 Z3241 128),(R u128 Z3241 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3328,Z7240,(R u65 Z20 65)⟩,⟨Z1022,Z4514,Z1022,Z1022⟩,⟨Z1652,(R Z5234 u87 87),Z1652,Z1652⟩,⟨(R u49 Z2491 49),(R Z6086 u70 70),(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨Z191,Z3593,Z7476,Z191⟩,⟨(R Z1147 u70 70),(R Z4747 u8 8),(R Z1147 u70 70),(R Z1147 u70 70)⟩,⟨Z1867,Z5363,Z1867,Z1867⟩,⟨Z2654,(R Z6717 u70 70),Z2654,Z2654⟩⟩,⟨⟨(R u107 Z548 107),Z3854,Z7633,(R u107 Z548 107)⟩,⟨(R u26 Z1311 26),(R (R Z4854 u8 8) u112 112),(R u26 Z1311 26),(R u26 Z1311 26)⟩,⟨Z2057,(R (R Z5546 u87 87) u112 112),Z2057,Z2057⟩,⟨(R Z2835 u87 87),Z6863,(R Z2835 u87 87),(R Z2835 u87 87)⟩⟩,⟨⟨(R u80 (R u78 Z815 78) 80),(R Z4198 u87 87),Z7759,(R u80 (R u78 Z815 78) 80)⟩,⟨Z1477,(R Z4969 u87 87),Z1477,Z1477⟩,⟨(R u107 Z2237 107),Z5755,(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨Z2999,(R Z6996 u70 70),Z2999,Z2999⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3390,Z7275,(R u1 Z37 1)⟩,⟨Z1038,Z4564,Z1038,Z1038⟩,⟨(R u128 (R u80 Z1670 80) 128),(R Z5265 u124 124),(R u128 (R u80 Z1670 80) 128),(R u128 (R u80 Z1670 80) 128)⟩,⟨(R u113 Z2521 113),(R Z6314 u30 30),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R (R Z271 u8 8) u14 14),Z3654,(R Z7513 u30 30),(R (R Z271 u8 8) u14 14)⟩,⟨Z1164,(R Z4783 u8 8),Z1164,Z1164⟩,⟨(R u109 Z1918 109),(R Z5419 u87 87),(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R u113 Z2708 113),Z6758,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u80 Z602 80),Z3880,(R Z7655 u30 30),(R u80 Z602 80)⟩,⟨Z1371,(R Z4872 u8 8),Z1371,Z1371⟩,⟨Z2091,(R (R Z5569 u87 87) u124 124),Z2091,Z2091⟩,⟨(R Z2861 u64 64),(R Z6915 u70 70),(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩,⟨⟨Z925,Z4240,(R Z7784 u30 30),Z925⟩,⟨Z1516,Z5012,Z1516,Z1516⟩,⟨(R u107 Z2272 107),Z5778,(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨(R Z3075 u64 64),Z7043,(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3495,Z7419,(R u1 Z89 1)⟩,⟨Z1088,Z4648,Z1088,Z1088⟩,⟨Z1772,(R Z5287 u112 112),Z1772,Z1772⟩,⟨(R u113 Z2553 113),Z6430,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z385,Z3722,Z7552,Z385⟩,⟨(R Z1224 u8 8),(R Z4803 u8 8),(R Z1224 u8 8),(R Z1224 u8 8)⟩,⟨Z1981,Z5466,Z1981,Z1981⟩,⟨(R u62 Z2754 62),Z6800,(R u62 Z2754 62),(R u62 Z2754 62)⟩⟩,⟨⟨(R u109 (R u78 Z651 78) 109),(R Z4007 u8 8),Z7690,(R u109 (R u78 Z651 78) 109)⟩,⟨Z1408,(R (R Z4894 u8 8) u112 112),Z1408,Z1408⟩,⟨Z2175,(R Z5667 u112 112),Z2175,Z2175⟩,⟨(R u128 Z2880 128),(R Z6952 u70 70),(R u128 Z2880 128),(R u128 Z2880 128)⟩⟩,⟨⟨(R Z983 u87 87),Z4338,(R Z983 u87 87),(R Z983 u87 87)⟩,⟨Z1580,(R Z5042 u112 112),Z1580,Z1580⟩,⟨(R u109 Z2320 109),(R Z5823 u112 112),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R (R u62 (R Z3180 u30 30) 62) u64 64),(R Z7141 u30 30),(R (R u62 (R Z3180 u30 30) 62) u64 64),(R (R u62 (R Z3180 u30 30) 62) u64 64)⟩⟩⟩,⟨⟨⟨(R Z164 u8 8),Z3547,Z7445,(R Z164 u8 8)⟩,⟨Z1114,(R Z4708 u112 112),Z1114,Z1114⟩,⟨(R u107 Z1828 107),Z5321,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u113 Z2613 113),Z6552,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R u26 Z473 26),Z3774,Z7592,(R u26 Z473 26)⟩,⟨(R u26 Z1257 26),(R (R (R Z4823 u8 8) u87 87) u124 124),(R u26 Z1257 26),(R u26 Z1257 26)⟩,⟨Z2029,(R Z5526 u87 87),Z2029,Z2029⟩,⟨Z2790,(R Z6839 u30 30),Z2790,Z2790⟩⟩,⟨⟨Z724,(R Z4047 u8 8),(R Z7736 u30 30),Z724⟩,⟨(R u26 Z1426 26),Z4933,(R u26 Z1426 26),(R u26 Z1426 26)⟩,⟨(R u43 Z2217 43),Z5710,(R u43 Z2217 43),(R u43 Z2217 43)⟩,⟨Z2946,(R Z6974 u70 70),Z2946,Z2946⟩⟩,⟨⟨Z1000,(R (R Z4404 u87 87) u112 112),Z1000,Z1000⟩,⟨Z1605,Z5210,Z1605,Z1605⟩,⟨(R u109 Z2360 109),Z5978,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3263,Z7200,Z3263,Z3263⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3353,(R Z7248 u30 30),(R u65 Z24 65)⟩,⟨Z1026,Z4530,Z1026,Z1026⟩,⟨(R u128 Z1658 128),Z5252,(R u128 Z1658 128),(R u128 Z1658 128)⟩,⟨(R u113 Z2507 113),Z6182,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨(R u1 Z195 1),Z3614,Z7489,(R u1 Z195 1)⟩,⟨Z1152,(R Z4769 u8 8),Z1152,Z1152⟩,⟨Z1877,Z5376,Z1877,Z1877⟩,⟨Z2667,(R (R Z6722 u30 30) u70 70),Z2667,Z2667⟩⟩,⟨⟨(R u107 Z557 107),Z3861,Z7641,(R u107 Z557 107)⟩,⟨(R u26 Z1321 26),(R Z4859 u8 8),(R u26 Z1321 26),(R u26 Z1321 26)⟩,⟨Z2066,(R Z5551 u87 87),Z2066,Z2066⟩,⟨(R Z2839 u87 87),Z6872,(R Z2839 u87 87),(R Z2839 u87 87)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4210,Z7766,(R u49 (R u1 Z846 1) 49)⟩,⟨Z1494,(R Z4975 u87 87),Z1494,Z1494⟩,⟨(R u107 Z2241 107),Z5760,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R u43 Z3009 43),(R (R Z7002 u30 30) u70 70),(R u43 Z3009 43),(R u43 Z3009 43)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3436,Z7285,(R u1 Z41 1)⟩,⟨Z1042,(R Z4572 u112 112),Z1042,Z1042⟩,⟨(R u49 (R u1 Z1697 1) 49),Z5270,(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,⟨(R u49 Z2525 49),Z6342,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z320,Z3682,Z7525,Z320⟩,⟨Z1168,(R Z4789 u8 8),Z1168,Z1168⟩,⟨(R u109 Z1931 109),(R Z5425 u87 87),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R u113 Z2718 113),Z6782,(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨Z606,Z3885,Z7661,Z606⟩,⟨Z1385,(R (R Z4878 u8 8) u112 112),Z1385,Z1385⟩,⟨Z2098,(R Z5576 u87 87),Z2098,Z2098⟩,⟨(R u128 Z2868 128),(R Z6935 u70 70),(R u128 Z2868 128),(R u128 Z2868 128)⟩⟩,⟨⟨(R Z933 u90 90),Z4252,(R Z7791 u30 30),(R Z933 u90 90)⟩,⟨(R u78 Z1548 78),(R Z5016 u112 112),(R u78 Z1548 78),(R u78 Z1548 78)⟩,⟨(R u45 Z2300 45),(R Z5787 u124 124),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R u62 (R u45 Z3108 45) 62),Z7097,(R u62 (R u45 Z3108 45) 62),(R u62 (R u45 Z3108 45) 62)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3501,(R Z7425 u30 30),(R u65 Z115 65)⟩,⟨Z1093,Z4672,Z1093,Z1093⟩,⟨Z1778,(R Z5298 u112 112),Z1778,Z1778⟩,⟨(R u113 Z2557 113),Z6454,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R u80 Z396 80),Z3758,Z7571,(R u80 Z396 80)⟩,⟨Z1239,(R Z4809 u8 8),Z1239,Z1239⟩,⟨(R Z1991 u70 70),(R Z5470 u124 124),(R Z1991 u70 70),(R Z1991 u70 70)⟩,⟨Z2770,(R Z6809 u30 30),Z2770,Z2770⟩⟩,⟨⟨(R u109 Z659 109),(R Z4015 u8 8),Z7695,(R u109 Z659 109)⟩,⟨Z1412,(R Z4900 u8 8),Z1412,Z1412⟩,⟨Z2195,Z5680,Z2195,Z2195⟩,⟨(R u128 Z2884 128),(R Z6959 u70 70),(R u128 Z2884 128),(R u128 Z2884 128)⟩⟩,⟨⟨(R Z988 u87 87),(R Z4374 u87 87),(R Z988 u87 87),(R Z988 u87 87)⟩,⟨Z1584,(R Z5051 u124 124),Z1584,Z1584⟩,⟨(R u109 Z2324 109),(R Z5831 u112 112),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R (R u62 (R Z3184 u30 30) 62) u64 64),Z7148,(R (R u62 (R Z3184 u30 30) 62) u64 64),(R (R u62 (R Z3184 u30 30) 62) u64 64)⟩⟩⟩,⟨⟨⟨Z173,Z3557,Z7450,Z173⟩,⟨Z1126,(R Z4734 u8 8),Z1126,Z1126⟩,⟨Z1847,(R Z5328 u87 87),Z1847,Z1847⟩,⟨Z2626,Z6564,Z2626,Z2626⟩⟩,⟨⟨(R u78 Z492 78),Z3799,(R Z7598 u30 30),(R u78 Z492 78)⟩,⟨Z1280,(R Z4840 u8 8),Z1280,Z1280⟩,⟨Z2041,(R Z5532 u87 87),Z2041,Z2041⟩,⟨Z2808,Z6843,Z2808,Z2808⟩⟩,⟨⟨(R Z749 u16 16),Z4078,Z7741,(R Z749 u16 16)⟩,⟨Z1431,Z4942,Z1431,Z1431⟩,⟨(R u43 Z2224 43),Z5716,(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨(R u62 Z2958 62),(R Z6978 u70 70),(R u62 Z2958 62),(R u62 Z2958 62)⟩⟩,⟨⟨Z1004,(R (R Z4412 u87 87) u124 124),Z1004,Z1004⟩,⟨Z1617,Z5216,Z1617,Z1617⟩,⟨(R u45 (R u43 Z2393 43) 45),(R Z5996 u30 30),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨(R u128 (R (R Z3314 u112 112) u126 126) 128),Z7217,(R u128 (R (R Z3314 u112 112) u126 126) 128),(R u128 (R (R Z3314 u112 112) u126 126) 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3373,Z7252,(R u65 Z28 65)⟩,⟨Z1030,(R Z4541 u124 124),Z1030,Z1030⟩,⟨Z1662,Z5257,Z1662,Z1662⟩,⟨(R u113 Z2511 113),Z6296,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3618,Z7496,(R u65 Z232 65)⟩,⟨Z1156,(R Z4774 u8 8),Z1156,Z1156⟩,⟨Z1884,Z5384,Z1884,Z1884⟩,⟨Z2677,(R Z6727 u70 70),Z2677,Z2677⟩⟩,⟨⟨(R Z586 u16 16),Z3866,Z7646,(R Z586 u16 16)⟩,⟨(R (R u26 Z1328 26) u30 30),(R (R Z4863 u8 8) u112 112),(R (R u26 Z1328 26) u30 30),(R (R u26 Z1328 26) u30 30)⟩,⟨Z2076,(R (R Z5556 u87 87) u124 124),Z2076,Z2076⟩,⟨Z2844,(R Z6902 u70 70),Z2844,Z2844⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4220,(R Z7773 u30 30),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1503,Z4993,Z1503,Z1503⟩,⟨(R u43 Z2246 43),Z5764,(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨(R u107 Z3041 107),(R (R Z7006 u30 30) u70 70),(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3462,(R Z7402 u30 30),(R u1 Z45 1)⟩,⟨Z1063,Z4600,Z1063,Z1063⟩,⟨Z1731,Z5276,Z1731,Z1731⟩,⟨(R u49 Z2529 49),Z6364,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z333,Z3694,(R Z7531 u30 30),Z333⟩,⟨Z1206,(R Z4793 u8 8),Z1206,Z1206⟩,⟨Z1955,Z5444,Z1955,Z1955⟩,⟨(R u113 Z2726 113),Z6787,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R u80 Z610 80),(R Z3983 u8 8),Z7669,(R u80 Z610 80)⟩,⟨Z1394,(R Z4883 u8 8),Z1394,Z1394⟩,⟨Z2102,(R (R Z5585 u87 87) u124 124),Z2102,Z2102⟩,⟨Z2872,(R Z6940 u70 70),Z2872,Z2872⟩⟩,⟨⟨Z957,Z4270,Z7808,Z957⟩,⟨Z1572,(R Z5024 u112 112),Z1572,Z1572⟩,⟨(R u45 Z2311 45),(R Z5793 u124 124),(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨(R u45 Z3121 45),Z7114,(R u45 Z3121 45),(R u45 Z3121 45)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3517,Z7432,(R u65 Z125 65)⟩,⟨Z1098,(R Z4684 u124 124),Z1098,Z1098⟩,⟨Z1782,(R Z5303 u112 112),Z1782,Z1782⟩,⟨(R u49 Z2577 49),Z6476,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨(R Z402 u70 70),Z3762,Z7576,(R Z402 u70 70)⟩,⟨Z1246,(R (R Z4815 u8 8) u87 87),Z1246,Z1246⟩,⟨(R Z1995 u70 70),(R Z5485 u124 124),(R Z1995 u70 70),(R Z1995 u70 70)⟩,⟨Z2779,Z6819,Z2779,Z2779⟩⟩,⟨⟨(R u80 (R u78 Z698 78) 80),(R Z4023 u8 8),Z7710,(R u80 (R u78 Z698 78) 80)⟩,⟨(R u26 Z1416 26),(R Z4923 u87 87),(R u26 Z1416 26),(R u26 Z1416 26)⟩,⟨Z2201,(R Z5695 u124 124),Z2201,Z2201⟩,⟨Z2893,(R Z6963 u70 70),Z2893,Z2893⟩⟩,⟨⟨Z992,(R Z4379 u87 87),Z992,Z992⟩,⟨Z1588,Z5197,Z1588,Z1588⟩,⟨(R u109 Z2328 109),(R Z5847 u124 124),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R Z3235 u64 64),Z7191,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩⟩,⟨⟨⟨Z179,Z3564,(R Z7455 u30 30),Z179⟩,⟨Z1134,(R Z4739 u8 8),Z1134,Z1134⟩,⟨Z1856,(R Z5333 u87 87),Z1856,Z1856⟩,⟨Z2645,(R Z6584 u30 30),Z2645,Z2645⟩⟩,⟨⟨Z512,Z3813,(R Z7602 u30 30),Z512⟩,⟨Z1299,(R Z4845 u8 8),Z1299,Z1299⟩,⟨Z2047,(R Z5536 u87 87),Z2047,Z2047⟩,⟨Z2812,(R Z6849 u30 30),Z2812,Z2812⟩⟩,⟨⟨Z776,Z4092,Z7748,Z776⟩,⟨Z1445,(R Z4949 u124 124),Z1445,Z1445⟩,⟨(R u107 Z2228 107),(R Z5729 u124 124),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R u62 (R u26 Z2964 26) 62),(R (R Z6983 u30 30) u70 70),(R u62 (R u26 Z2964 26) 62),(R u62 (R u26 Z2964 26) 62)⟩⟩,⟨⟨Z1008,Z4479,Z1008,Z1008⟩,⟨Z1625,(R Z5223 u87 87),Z1625,Z1625⟩,⟨(R u109 (R u107 Z2420 107) 109),(R Z6042 u70 70),(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,⟨Z3318,Z7227,Z3318,Z3318⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34394 ok34394)
